#include "chc/engines/ice/chc_ice_sfa.hpp"

#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "sat/cadical_solver.hpp"

#include <algorithm>
#include <cstdint>
#include <deque>
#include <limits>
#include <map>
#include <numeric>
#include <unordered_set>

namespace helix::chc {

namespace {

using namespace helix::strings;
using namespace helix::chc::ice_detail;

bool is_timed_out(const TimeoutHandler* t) noexcept {
    return t && t->is_termination_requested();
}

static bool extract_ustr(Term* t, UString& out) {
    t = strip_annotations(t);
    if (!t || !t->is_constant() || !t->as_const()->is_string()) return false;
    out = from_utf8(t->as_const()->raw_string());
    return true;
}

static Term* mk_str_in_re(Theory& th, Term* s, Term* re) {
    Term* args[2] = {s, re};
    return th.term(smtlib::STR_IN_RE, args);
}

uint32_t minterm_of(uint32_t cp, const std::vector<CharSet>& minterms) {
    for (uint32_t i = 0; i < minterms.size(); ++i) {
        if (minterms[i].contains(cp)) return i;
    }
    return 0u;
}

std::vector<uint32_t> abstract_word(const UString& w, const std::vector<CharSet>& minterms) {
    std::vector<uint32_t> out;
    out.reserve(w.size());
    for (uint32_t cp : w) {
        out.push_back(minterm_of(cp, minterms));
    }
    return out;
}

// Detect whether Horn rules on `rel_id` exhibit strict length growth (heuristic for CFL diagnosis).
bool looks_growing_cfl(const ChcProblem& prob, const IceData& data, uint32_t rel_id) {
    uint32_t self_growth_rules = 0;
    uint32_t sample_growth = 0;
    for (const HornClause& c : prob.clauses) {
        if (!c.head.has_value() || c.head->rel_id != rel_id) continue;
        bool has_self = false;
        for (const RelApp& b : c.body) {
            if (b.rel_id == rel_id) { has_self = true; break; }
        }
        if (!has_self || !c.constraint) continue;
        std::vector<Term*> stk{c.constraint};
        uint32_t concat_count = 0;
        while (!stk.empty()) {
            Term* t = strip_annotations(stk.back());
            stk.pop_back();
            if (!t || !t->is_application()) continue;
            auto* a = t->as_app();
            if (a->function()->name() == smtlib::STR_CONCAT && a->num_params() >= 3) {
                ++concat_count;
            }
            for (Term* p : a->parameters()) stk.push_back(p);
        }
        if (concat_count > 0) ++self_growth_rules;
    }
    // Check sample length spread across positive/negative words.
    size_t max_len = 0;
    for (SampleId sid : data.pos_of(rel_id)) {
        UString u;
        if (!data.sample(sid).vals.empty() && extract_ustr(data.sample(sid).vals[0], u)) {
            max_len = std::max(max_len, u.size());
        }
    }
    for (const auto& gr : data.ground_rules()) {
        if (gr.head_sample == INVALID_SAMPLE) continue;
        if (data.sample(gr.head_sample).rel_id != rel_id) continue;
        for (SampleId bsid : gr.body_samples) {
            if (data.sample(bsid).rel_id != rel_id) continue;
            UString ub, uh;
            if (!data.sample(bsid).vals.empty() && !data.sample(gr.head_sample).vals.empty() &&
                extract_ustr(data.sample(bsid).vals[0], ub) &&
                extract_ustr(data.sample(gr.head_sample).vals[0], uh)) {
                if (uh.size() > ub.size() + 1) ++sample_growth;
            }
        }
    }
    return (self_growth_rules > 0 || sample_growth > 0) && max_len >= 4;
}

// Per-relation Augmented Prefix Tree (APT) over abstract minterm symbols.
struct AptNode {
    int32_t parent = -1;
    uint32_t sym = 0;
    std::map<uint32_t, uint32_t> children;
};

struct RelApt {
    uint32_t rel_id = 0;
    std::vector<AptNode> nodes; // node 0 = epsilon

    RelApt() { nodes.push_back(AptNode{}); }

    uint32_t insert(const std::vector<uint32_t>& w) {
        uint32_t cur = 0;
        for (uint32_t sym : w) {
            auto it = nodes[cur].children.find(sym);
            if (it == nodes[cur].children.end()) {
                uint32_t nxt = static_cast<uint32_t>(nodes.size());
                nodes[cur].children.emplace(sym, nxt);
                AptNode nd;
                nd.parent = static_cast<int32_t>(cur);
                nd.sym = sym;
                nodes.push_back(std::move(nd));
                cur = nxt;
            } else {
                cur = it->second;
            }
        }
        return cur;
    }
};

// Concrete sample entry mapped to its abstract word.
struct AbsEntry {
    uint32_t rel_idx = 0;
    UString concrete;
    std::vector<uint32_t> abs_w;
    uint32_t apt_node = 0;
};

// Check for abstract Horn contradiction using simple Dowling-Gallier forward closure.
// If contradictory, tries to return a colliding pair of concrete words (same rel_idx,
// identical abs_w, distinct concrete strings) so we can split a minterm!
struct AbsHornCheck {
    bool sat = true;
    bool has_collision = false;
    UString col_a;
    UString col_b;
};

struct AbsConstraint {
    std::vector<uint32_t> lhs; // pairs of (rel_idx, apt_node) encoded as indices into `node_id_map`
    uint32_t rhs = UINT32_MAX; // UINT32_MAX for query
};

AbsHornCheck check_abstract_horn_consistency(
    uint32_t num_abs_atoms,
    const std::vector<uint32_t>& pos_atoms,
    const std::vector<uint32_t>& neg_atoms,
    const std::vector<AbsConstraint>& cstrs,
    const std::vector<std::vector<UString>>& atom_concretes) {
    AbsHornCheck res;
    std::vector<uint8_t> val(num_abs_atoms, 0); // 0=unk, 1=pos, 2=neg
    std::deque<uint32_t> q;

    auto find_collision_in = [&](uint32_t aid) -> bool {
        if (aid >= atom_concretes.size() || atom_concretes[aid].size() < 2) return false;
        const auto& ws = atom_concretes[aid];
        for (size_t i = 0; i < ws.size(); ++i) {
            for (size_t j = i + 1; j < ws.size(); ++j) {
                if (ws[i] != ws[j]) {
                    res.has_collision = true;
                    res.col_a = ws[i];
                    res.col_b = ws[j];
                    return true;
                }
            }
        }
        return false;
    };

    for (uint32_t p : pos_atoms) {
        if (val[p] == 0) { val[p] = 1; q.push_back(p); }
    }
    for (uint32_t n : neg_atoms) {
        if (val[n] == 1) {
            res.sat = false;
            find_collision_in(n);
            return res;
        }
        val[n] = 2;
    }

    // Track remaining unknown LHS atoms per constraint.
    std::vector<uint32_t> rem(cstrs.size(), 0);
    std::vector<std::vector<uint32_t>> watches(num_abs_atoms);
    std::vector<uint8_t> dead(cstrs.size(), 0);

    for (uint32_t cid = 0; cid < cstrs.size(); ++cid) {
        const auto& c = cstrs[cid];
        uint32_t unk = 0;
        bool has_neg = false;
        for (uint32_t a : c.lhs) {
            if (val[a] == 2) { has_neg = true; break; }
            if (val[a] == 0) { ++unk; watches[a].push_back(cid); }
        }
        if (has_neg) { dead[cid] = 1; continue; }
        rem[cid] = unk;
        if (unk == 0) {
            if (c.rhs == UINT32_MAX) {
                res.sat = false;
                for (uint32_t a : c.lhs) if (find_collision_in(a)) return res;
                return res;
            }
            if (val[c.rhs] == 2) {
                res.sat = false;
                if (find_collision_in(c.rhs)) return res;
                for (uint32_t a : c.lhs) if (find_collision_in(a)) return res;
                return res;
            }
            if (val[c.rhs] == 0) { val[c.rhs] = 1; q.push_back(c.rhs); }
            dead[cid] = 1;
        }
    }

    while (!q.empty()) {
        uint32_t a = q.front();
        q.pop_front();
        for (uint32_t cid : watches[a]) {
            if (dead[cid]) continue;
            if (--rem[cid] == 0) {
                const auto& c = cstrs[cid];
                if (c.rhs == UINT32_MAX) {
                    res.sat = false;
                    for (uint32_t la : c.lhs) if (find_collision_in(la)) return res;
                    return res;
                }
                if (val[c.rhs] == 2) {
                    res.sat = false;
                    if (find_collision_in(c.rhs)) return res;
                    for (uint32_t la : c.lhs) if (find_collision_in(la)) return res;
                    return res;
                }
                if (val[c.rhs] == 0) { val[c.rhs] = 1; q.push_back(c.rhs); }
                dead[cid] = 1;
            }
        }
    }

    // Also look for any general concrete collision even when no direct Horn contradiction yet?
    // No — keeping abstract states merged until a real contradiction occurs is what drives
    // *minimal* adaptive minterm splitting!
    return res;
}

// Find a distinguishing character CharSet to split the minterm partition for two colliding words.
bool refine_minterms_for_pair(const UString& a, const UString& b,
                              std::vector<CharSet>& basis,
                              std::vector<CharSet>& minterms,
                              uint32_t max_minterms) {
    if (minterms.size() >= max_minterms) return false;
    if (a.size() != b.size()) return false;
    for (size_t i = 0; i < a.size(); ++i) {
        if (a[i] != b[i]) {
            CharSet split_cs = CharSet::singleton(a[i]);
            std::vector<CharSet> trial = basis;
            trial.push_back(split_cs);
            auto new_mt = CharSet::partition_minterms(trial);
            if (new_mt.size() > minterms.size() && new_mt.size() <= max_minterms) {
                basis = std::move(trial);
                minterms = std::move(new_mt);
                return true;
            }
            // Fallback: try splitting b[i].
            trial = basis;
            trial.push_back(CharSet::singleton(b[i]));
            new_mt = CharSet::partition_minterms(trial);
            if (new_mt.size() > minterms.size() && new_mt.size() <= max_minterms) {
                basis = std::move(trial);
                minterms = std::move(new_mt);
                return true;
            }
            return false;
        }
    }
    return false;
}

// Enumerate state allocations (k_0, ..., k_{m-1}) summing to `total_K` with 1 <= k_i <= max_per_rel.
// Orders tuples so relations with higher `weights[i]` receive larger state budgets first.
void enumerate_allocations(uint32_t m, uint32_t total_K, uint32_t max_per_rel,
                           const std::vector<uint32_t>& weights,
                           size_t limit,
                           std::vector<std::vector<uint32_t>>& out) {
    std::vector<uint32_t> order(m);
    std::iota(order.begin(), order.end(), 0u);
    std::stable_sort(order.begin(), order.end(),
                     [&](uint32_t a, uint32_t b) { return weights[a] > weights[b]; });

    std::vector<uint32_t> cur(m, 1u);
    auto dfs = [&](auto&& self, uint32_t pos, uint32_t rem) -> void {
        if (out.size() >= limit) return;
        if (pos == m) {
            if (rem == 0) out.push_back(cur);
            return;
        }
        const uint32_t left_slots = m - pos - 1;
        const uint32_t min_k = (rem > left_slots * max_per_rel)
                                   ? (rem - left_slots * max_per_rel)
                                   : 1u;
        const uint32_t max_k = std::min(max_per_rel, rem - left_slots);
        if (min_k > max_k) return;
        const uint32_t ri = order[pos];
        for (uint32_t k = max_k; k >= min_k; --k) {
            cur[ri] = k;
            self(self, pos + 1, rem - k);
            if (out.size() >= limit || k == min_k) break;
        }
    };
    if (total_K >= m && total_K <= m * max_per_rel) {
        dfs(dfs, 0u, total_K);
    }
}

// Helper to add clauses cleanly to CadicalSolver.
struct SatBuilder {
    CadicalSolver sat;

    int32_t nv() { return sat.new_var(); }
    void cl1(int32_t a) { sat.add(a); sat.add(0); }
    void cl2(int32_t a, int32_t b) { sat.add(a); sat.add(b); sat.add(0); }
    void cl3(int32_t a, int32_t b, int32_t c) { sat.add(a); sat.add(b); sat.add(c); sat.add(0); }
    void cl(const std::vector<int32_t>& lits) {
        for (int32_t l : lits) sat.add(l);
        sat.add(0);
    }
    void add_amo_pairwise(const std::vector<int32_t>& lits) {
        for (size_t i = 0; i < lits.size(); ++i) {
            for (size_t j = i + 1; j < lits.size(); ++j) {
                cl2(-lits[i], -lits[j]);
            }
        }
    }
};

struct RelEncoding {
    uint32_t k = 1;
    uint32_t M = 1;
    std::vector<int32_t> d;   // [q][a][q']
    std::vector<int32_t> acc; // [q]
    std::vector<int32_t> x;   // [u][q]
    std::unordered_map<uint32_t, int32_t> b; // apt_node -> acceptance proxy var

    int32_t dvar(uint32_t q, uint32_t a, uint32_t qp) const noexcept {
        return d[(q * M + a) * k + qp];
    }
    int32_t xvar(uint32_t u, uint32_t q) const noexcept {
        return x[u * k + q];
    }
};

RelEncoding encode_automaton(SatBuilder& sb,
                             const RelApt& apt,
                             uint32_t k,
                             uint32_t M,
                             const std::unordered_set<uint32_t>& used_nodes,
                             const SfaLearnerConfig& cfg) {
    RelEncoding enc;
    enc.k = k;
    enc.M = M;
    const uint32_t N = static_cast<uint32_t>(apt.nodes.size());

    enc.d.resize(static_cast<size_t>(k) * M * k);
    for (uint32_t q = 0; q < k; ++q) {
        for (uint32_t a = 0; a < M; ++a) {
            std::vector<int32_t> row;
            row.reserve(k);
            for (uint32_t qp = 0; qp < k; ++qp) {
                int32_t v = sb.nv();
                enc.d[(q * M + a) * k + qp] = v;
                row.push_back(v);
                if (cfg.use_dontcare_selfloop_hints && q == qp) {
                    sb.sat.set_phase(v); // Generalize unconstrained transitions as self-loops
                }
            }
            sb.cl(row); // ALO
            sb.add_amo_pairwise(row); // AMO
        }
    }

    enc.acc.resize(k);
    for (uint32_t q = 0; q < k; ++q) enc.acc[q] = sb.nv();

    enc.x.resize(static_cast<size_t>(N) * k);
    for (uint32_t u = 0; u < N; ++u) {
        std::vector<int32_t> row;
        row.reserve(k);
        for (uint32_t q = 0; q < k; ++q) {
            int32_t v = sb.nv();
            enc.x[u * k + q] = v;
            row.push_back(v);
        }
        sb.cl(row);
        sb.add_amo_pairwise(row);
    }

    // Root pinned to state 0.
    sb.cl1(enc.xvar(0, 0));
    for (uint32_t q = 1; q < k; ++q) sb.cl1(-enc.xvar(0, q));

    // APT transition propagation.
    for (uint32_t u = 1; u < N; ++u) {
        const uint32_t p = static_cast<uint32_t>(apt.nodes[u].parent);
        const uint32_t a = apt.nodes[u].sym;
        for (uint32_t q = 0; q < k; ++q) {
            for (uint32_t qp = 0; qp < k; ++qp) {
                sb.cl3(-enc.xvar(p, q), -enc.dvar(q, a, qp), enc.xvar(u, qp));
            }
        }
    }

    // Acceptance proxy vars for nodes appearing in Horn constraints.
    for (uint32_t u : used_nodes) {
        int32_t bv = sb.nv();
        enc.b[u] = bv;
        for (uint32_t q = 0; q < k; ++q) {
            sb.cl3(-enc.xvar(u, q), -enc.acc[q], bv);
            sb.cl3(-enc.xvar(u, q), enc.acc[q], -bv);
        }
    }

    // Ulyantsev-Zakirzyanov-Shalyto BFS canonical symmetry breaking (cuts k! permutations).
    if (cfg.use_bfs_symmetry_breaking && k >= 2) {
        std::vector<std::vector<int32_t>> t(k, std::vector<int32_t>(k, 0));
        for (uint32_t q = 0; q < k; ++q) {
            for (uint32_t qp = q + 1; qp < k; ++qp) {
                int32_t tv = sb.nv();
                t[q][qp] = tv;
                std::vector<int32_t> alts;
                alts.reserve(M + 1);
                alts.push_back(-tv);
                for (uint32_t a = 0; a < M; ++a) {
                    int32_t dv = enc.dvar(q, a, qp);
                    sb.cl2(-dv, tv);
                    alts.push_back(dv);
                }
                sb.cl(alts);
            }
        }
        std::vector<std::vector<int32_t>> p(k, std::vector<int32_t>(k, 0));
        for (uint32_t qp = 1; qp < k; ++qp) {
            std::vector<int32_t> has_par;
            has_par.reserve(qp);
            for (uint32_t q = 0; q < qp; ++q) {
                int32_t pv = sb.nv();
                p[q][qp] = pv;
                has_par.push_back(pv);
                sb.cl2(-pv, t[q][qp]);
                std::vector<int32_t> def_cl;
                def_cl.reserve(q + 2);
                def_cl.push_back(-t[q][qp]);
                def_cl.push_back(pv);
                for (uint32_t i = 0; i < q; ++i) {
                    sb.cl2(-pv, -t[i][qp]);
                    def_cl.push_back(t[i][qp]);
                }
                sb.cl(def_cl);
            }
            sb.cl(has_par);
        }
        for (uint32_t qp = 1; qp < k; ++qp) {
            for (uint32_t qpp = qp + 1; qpp < k; ++qpp) {
                for (uint32_t j = 1; j < qp; ++j) {
                    for (uint32_t i = 0; i < j; ++i) {
                        sb.cl2(-p[j][qp], -p[i][qpp]);
                    }
                }
            }
        }
    }

    return enc;
}

SymNfa extract_nfa(const SatBuilder& sb,
                   const RelEncoding& enc,
                   const std::vector<CharSet>& minterms) {
    SymNfa nfa;
    nfa.num_states = enc.k;
    nfa.start_state = 0u;
    nfa.accepting.resize(enc.k, 0u);
    for (uint32_t q = 0; q < enc.k; ++q) {
        nfa.accepting[q] = (sb.sat.value(enc.acc[q]) > 0) ? 1u : 0u;
    }
    for (uint32_t q = 0; q < enc.k; ++q) {
        // Merge parallel minterms going to the same destination state `qp`.
        std::vector<CharSet> by_dst(enc.k);
        for (uint32_t a = 0; a < enc.M; ++a) {
            for (uint32_t qp = 0; qp < enc.k; ++qp) {
                if (sb.sat.value(enc.dvar(q, a, qp)) > 0) {
                    by_dst[qp] = by_dst[qp].unite(minterms[a]);
                    break;
                }
            }
        }
        for (uint32_t qp = 0; qp < enc.k; ++qp) {
            if (!by_dst[qp].empty()) {
                nfa.edges.push_back(SymNfaEdge{q, qp, std::move(by_dst[qp])});
            }
        }
    }
    return nfa;
}

} // namespace

// =========================================================================
// JointSfaIceLearner
// =========================================================================

std::vector<CharSet> JointSfaIceLearner::collect_seed_charsets(const ChcProblem& prob) {
    std::vector<CharSet> sets;
    std::unordered_set<uint32_t> seen_chars;
    std::unordered_set<const Term*> vis;

    auto add_char = [&](uint32_t cp) {
        if (seen_chars.size() < 24u && seen_chars.insert(cp).second) {
            sets.push_back(CharSet::singleton(cp));
        }
    };

    auto scan = [&](Term* root) {
        if (!root) return;
        std::vector<Term*> stk{root};
        while (!stk.empty()) {
            Term* t = strip_annotations(stk.back());
            stk.pop_back();
            if (!t || !vis.insert(t).second) continue;
            if (t->is_constant() && t->as_const()->is_string()) {
                UString u = from_utf8(t->as_const()->raw_string());
                for (uint32_t cp : u) add_char(cp);
            } else if (t->is_application()) {
                auto* app = t->as_app();
                if (app->function()->name() == smtlib::RE_RANGE && app->num_params() == 2) {
                    UString lo, hi;
                    if (extract_ustr(app->param(0), lo) && extract_ustr(app->param(1), hi) &&
                        lo.size() == 1 && hi.size() == 1 && lo[0] <= hi[0]) {
                        sets.push_back(CharSet::range(lo[0], hi[0]));
                        continue;
                    }
                }
                for (Term* p : app->parameters()) stk.push_back(p);
            } else if (t->is_let()) {
                for (Term* v : t->as_let()->values()) stk.push_back(v);
                stk.push_back(t->as_let()->subterm());
            }
        }
    };

    for (const HornClause& c : prob.clauses) {
        scan(c.constraint);
        if (c.head.has_value()) {
            for (Term* a : c.head->args) scan(a);
        }
        for (const RelApp& b : c.body) {
            for (Term* a : b.args) scan(a);
        }
    }
    return sets;
}

bool JointSfaIceLearner::is_semantically_redundant(
    SymbolicDerive& derive,
    const std::vector<ReId>& existing,
    ReId cand,
    uint32_t state_budget) {
    if (cand == kInvalidRe) return true;
    for (ReId ex : existing) {
        if (ex == cand) return true;
        if (auto eq = derive.check_equiv(ex, cand, state_budget); eq.has_value() && *eq) {
            return true;
        }
    }
    return false;
}

SfaLearnResult JointSfaIceLearner::solve_joint(
    const ChcProblem& prob,
    const IceData& data,
    const std::vector<uint32_t>& rel_ids,
    const std::vector<CharSet>& seed_charsets,
    SymbolicDerive& derive,
    const SfaLearnerConfig& cfg,
    const TimeoutHandler* timeout) {
    SfaLearnResult res;
    Theory& th = *prob.th;
    const uint32_t m = static_cast<uint32_t>(rel_ids.size());
    if (m == 0) {
        res.status = SfaLearnResult::Status::Inapplicable;
        return res;
    }

    std::unordered_map<uint32_t, uint32_t> rid_to_idx;
    for (uint32_t i = 0; i < m; ++i) {
        const uint32_t rid = rel_ids[i];
        if (rid >= prob.rels.size() || prob.rels[rid].arg_sorts.size() != 1 ||
            !prob.rels[rid].arg_sorts[0]->real_sort()->is_string_sort()) {
            res.status = SfaLearnResult::Status::Inapplicable;
            return res;
        }
        rid_to_idx[rid] = i;
    }

    // Collect relevant concrete samples (pos, neg, and samples referenced in active Horn constraints).
    std::unordered_set<SampleId> active_sids;
    std::vector<SampleId> pos_sids, neg_sids;
    for (uint32_t rid : rel_ids) {
        for (SampleId sid : data.pos_of(rid)) {
            if (active_sids.insert(sid).second) pos_sids.push_back(sid);
        }
        for (SampleId sid : data.neg_of(rid)) {
            if (active_sids.insert(sid).second) neg_sids.push_back(sid);
        }
    }

    struct RawConstraint {
        std::vector<SampleId> lhs;
        SampleId rhs = INVALID_SAMPLE;
    };
    std::vector<RawConstraint> active_cstrs;
    for (const auto& c : data.constraints()) {
        if (c.tautology) continue;
        bool all_in = true;
        for (SampleId s : c.lhs) {
            if (!rid_to_idx.count(data.sample(s).rel_id)) { all_in = false; break; }
        }
        if (c.rhs != INVALID_SAMPLE && !rid_to_idx.count(data.sample(c.rhs).rel_id)) {
            all_in = false;
        }
        if (!all_in) continue;
        RawConstraint rc;
        rc.lhs = c.lhs;
        rc.rhs = c.rhs;
        for (SampleId s : rc.lhs) active_sids.insert(s);
        if (rc.rhs != INVALID_SAMPLE) active_sids.insert(rc.rhs);
        active_cstrs.push_back(std::move(rc));
    }

    // Map each active SampleId to its concrete UString & rel_idx.
    std::unordered_map<SampleId, std::pair<uint32_t, UString>> sid_info;
    std::vector<uint32_t> weights(m, 1u);
    for (SampleId sid : active_sids) {
        const IceSample& smp = data.sample(sid);
        UString u;
        if (smp.vals.empty() || !extract_ustr(smp.vals[0], u)) {
            res.status = SfaLearnResult::Status::Inapplicable;
            return res;
        }
        uint32_t ridx = rid_to_idx[smp.rel_id];
        sid_info.emplace(sid, std::make_pair(ridx, std::move(u)));
        if (data.classification(sid) != SampleClass::Unclassified) weights[ridx] += 2u;
        else weights[ridx] += 1u;
    }

    // Initialize adaptive minterm partition (bounded by max_minterms).
    std::vector<CharSet> basis = seed_charsets;
    std::vector<CharSet> minterms = CharSet::partition_minterms(basis);
    if (minterms.size() > cfg.max_minterms) {
        // Fallback: keep only singletons from actual sample characters up to budget.
        basis.clear();
        std::unordered_set<uint32_t> sc;
        for (const auto& [_, pr] : sid_info) {
            for (uint32_t cp : pr.second) {
                if (sc.size() + 1 < cfg.max_minterms && sc.insert(cp).second) {
                    basis.push_back(CharSet::singleton(cp));
                }
            }
        }
        minterms = CharSet::partition_minterms(basis);
    }

    // Adaptive refinement loop: build APTs + check abstract Horn consistency; split on collision!
    std::vector<RelApt> apts;
    std::unordered_map<SampleId, uint32_t> sid_to_node;
    std::vector<std::unordered_set<uint32_t>> used_nodes;

    while (true) {
        if (is_timed_out(timeout)) {
            res.status = SfaLearnResult::Status::BudgetLimit;
            res.minterm_count = static_cast<uint32_t>(minterms.size());
            return res;
        }

        apts.assign(m, RelApt{});
        for (uint32_t i = 0; i < m; ++i) apts[i].rel_id = rel_ids[i];
        sid_to_node.clear();
        used_nodes.assign(m, {});

        // Assign contiguous abstract atom IDs per (rel_idx, apt_node).
        std::vector<std::map<uint32_t, uint32_t>> node_to_atom(m);
        std::vector<std::vector<UString>> atom_concretes;
        auto get_atom = [&](uint32_t ridx, uint32_t u, const UString& concrete) -> uint32_t {
            auto it = node_to_atom[ridx].find(u);
            if (it == node_to_atom[ridx].end()) {
                uint32_t aid = static_cast<uint32_t>(atom_concretes.size());
                node_to_atom[ridx].emplace(u, aid);
                atom_concretes.push_back({concrete});
                return aid;
            }
            atom_concretes[it->second].push_back(concrete);
            return it->second;
        };

        for (const auto& [sid, pr] : sid_info) {
            auto aw = abstract_word(pr.second, minterms);
            uint32_t u = apts[pr.first].insert(aw);
            sid_to_node[sid] = u;
        }

        std::vector<uint32_t> pos_atoms, neg_atoms;
        for (SampleId sid : pos_sids) {
            const auto& pr = sid_info[sid];
            pos_atoms.push_back(get_atom(pr.first, sid_to_node[sid], pr.second));
        }
        for (SampleId sid : neg_sids) {
            const auto& pr = sid_info[sid];
            neg_atoms.push_back(get_atom(pr.first, sid_to_node[sid], pr.second));
        }

        std::vector<AbsConstraint> abs_cstrs;
        abs_cstrs.reserve(active_cstrs.size());
        for (const auto& rc : active_cstrs) {
            AbsConstraint ac;
            ac.lhs.reserve(rc.lhs.size());
            for (SampleId sid : rc.lhs) {
                const auto& pr = sid_info[sid];
                uint32_t u = sid_to_node[sid];
                used_nodes[pr.first].insert(u);
                ac.lhs.push_back(get_atom(pr.first, u, pr.second));
            }
            if (rc.rhs != INVALID_SAMPLE) {
                const auto& pr = sid_info[rc.rhs];
                uint32_t u = sid_to_node[rc.rhs];
                used_nodes[pr.first].insert(u);
                ac.rhs = get_atom(pr.first, u, pr.second);
            }
            abs_cstrs.push_back(std::move(ac));
        }

        AbsHornCheck hc = check_abstract_horn_consistency(
            static_cast<uint32_t>(atom_concretes.size()),
            pos_atoms, neg_atoms, abs_cstrs, atom_concretes);
        if (!hc.sat) {
            if (hc.has_collision &&
                refine_minterms_for_pair(hc.col_a, hc.col_b, basis, minterms, cfg.max_minterms)) {
                ++res.minterm_splits;
                continue;
            }
            res.status = SfaLearnResult::Status::Unsat;
            res.attribution = hc.has_collision ? SfaLearnResult::Attribution::AlphabetCollision
                                               : SfaLearnResult::Attribution::NonStringColumn;
            res.minterm_count = static_cast<uint32_t>(minterms.size());
            return res;
        }
        break;
    }

    res.minterm_count = static_cast<uint32_t>(minterms.size());
    const uint32_t M = static_cast<uint32_t>(minterms.size());
    const uint32_t max_K = std::min(cfg.max_total_states, m * cfg.max_states_per_rel);
    bool hit_budget = false;

    for (uint32_t K = m; K <= max_K; ++K) {
        if (is_timed_out(timeout)) { hit_budget = true; break; }
        std::vector<std::vector<uint32_t>> allocs;
        enumerate_allocations(m, K, cfg.max_states_per_rel, weights, 24u, allocs);
        for (const auto& alloc : allocs) {
            if (is_timed_out(timeout)) { hit_budget = true; break; }
            SatBuilder sb;
            sb.sat.set_conflict_limit(static_cast<int64_t>(cfg.conflict_limit));

            std::vector<RelEncoding> encs;
            encs.reserve(m);
            for (uint32_t i = 0; i < m; ++i) {
                encs.push_back(encode_automaton(sb, apts[i], alloc[i], M, used_nodes[i], cfg));
            }

            // Positive & negative labels.
            for (SampleId sid : pos_sids) {
                const auto& pr = sid_info[sid];
                const auto& e = encs[pr.first];
                const uint32_t u = sid_to_node[sid];
                for (uint32_t q = 0; q < e.k; ++q) {
                    sb.cl2(-e.xvar(u, q), e.acc[q]);
                }
            }
            for (SampleId sid : neg_sids) {
                const auto& pr = sid_info[sid];
                const auto& e = encs[pr.first];
                const uint32_t u = sid_to_node[sid];
                for (uint32_t q = 0; q < e.k; ++q) {
                    sb.cl2(-e.xvar(u, q), -e.acc[q]);
                }
            }

            // Joint non-linear multi-predicate Horn implications.
            for (const auto& rc : active_cstrs) {
                std::vector<int32_t> cl;
                cl.reserve(rc.lhs.size() + 1);
                for (SampleId sid : rc.lhs) {
                    const auto& pr = sid_info[sid];
                    cl.push_back(-encs[pr.first].b.at(sid_to_node[sid]));
                }
                if (rc.rhs != INVALID_SAMPLE) {
                    const auto& pr = sid_info[rc.rhs];
                    cl.push_back(encs[pr.first].b.at(sid_to_node[rc.rhs]));
                }
                sb.cl(cl);
            }

            ++res.sat_calls;
            const int sr = sb.sat.solve();
            if (sr == 10) {
                res.status = SfaLearnResult::Status::Found;
                res.total_states = K;
                for (uint32_t i = 0; i < m; ++i) {
                    const uint32_t rid = rel_ids[i];
                    SymNfa nfa = extract_nfa(sb, encs[i], minterms);
                    ReId re_id = sym_nfa_to_regex(nfa, derive, cfg.max_states_per_rel + 2u, cfg.max_re_nodes);
                    res.rel_nfas.emplace(rid, std::move(nfa));
                    if (re_id != kInvalidRe) {
                        res.rel_regexes.emplace(rid, re_id);
                        if (re_id == kReAll) {
                            res.rel_quals.emplace(rid, th.true_term());
                        } else if (re_id == kReNone) {
                            res.rel_quals.emplace(rid, th.false_term());
                        } else if (Term* rt = derive.to_term(re_id, th)) {
                            res.rel_quals.emplace(rid, mk_str_in_re(th, prob.rels[rid].canonical_params[0], rt));
                        }
                    }
                }
                return res;
            }
            if (sr == 0) {
                hit_budget = true;
            }
        }
    }

    if (hit_budget) {
        res.status = SfaLearnResult::Status::BudgetLimit;
        res.attribution = SfaLearnResult::Attribution::StateBudgetExhausted;
        return res;
    }

    res.status = SfaLearnResult::Status::Unsat;
    bool suspected_cfl = false;
    for (uint32_t rid : rel_ids) {
        if (looks_growing_cfl(prob, data, rid)) {
            suspected_cfl = true;
            break;
        }
    }
    res.attribution = suspected_cfl ? SfaLearnResult::Attribution::SuspectedNonRegular
                                    : SfaLearnResult::Attribution::StateBudgetExhausted;
    if (suspected_cfl) {
        res.note = "non_regular_hint";
    }
    return res;
}

SfaLearnResult JointSfaIceLearner::solve_column(
    const ChcProblem& prob,
    const IceData& data,
    const IceCData& cdata,
    uint32_t rel_id,
    uint32_t col,
    const std::vector<CharSet>& seed_charsets,
    SymbolicDerive& derive,
    const SfaLearnerConfig& cfg,
    const TimeoutHandler* timeout) {
    SfaLearnResult res;
    Theory& th = *prob.th;
    if (rel_id >= prob.rels.size() || col >= prob.rels[rel_id].arg_sorts.size() ||
        !prob.rels[rel_id].arg_sorts[col]->real_sort()->is_string_sort()) {
        res.status = SfaLearnResult::Status::Inapplicable;
        return res;
    }

    std::vector<UString> pos_ws, neg_ws;
    std::unordered_set<UString, UStringHash> pos_set;
    for (SampleId sid : cdata.pos) {
        UString u;
        const auto& smp = data.sample(sid);
        if (col < smp.vals.size() && extract_ustr(smp.vals[col], u)) {
            pos_set.insert(u);
            pos_ws.push_back(std::move(u));
        }
    }
    for (SampleId sid : cdata.neg) {
        UString u;
        const auto& smp = data.sample(sid);
        if (col < smp.vals.size() && extract_ustr(smp.vals[col], u)) {
            // Immediate regime-aware attribution: identical concrete string has BOTH + and - labels!
            if (pos_set.count(u)) {
                res.status = SfaLearnResult::Status::Unsat;
                res.attribution = SfaLearnResult::Attribution::NonStringColumn;
                res.note = "pos_neg_same_string_collision";
                return res;
            }
            neg_ws.push_back(std::move(u));
        }
    }
    if (pos_ws.empty() || neg_ws.empty()) {
        res.status = SfaLearnResult::Status::Inapplicable;
        return res;
    }

    // Build adaptive minterm alphabet.
    std::vector<CharSet> basis = seed_charsets;
    std::vector<CharSet> minterms = CharSet::partition_minterms(basis);
    if (minterms.size() > cfg.max_minterms) {
        basis.clear();
        std::unordered_set<uint32_t> sc;
        auto add_from = [&](const std::vector<UString>& ws) {
            for (const auto& w : ws) {
                for (uint32_t cp : w) {
                    if (sc.size() + 1 < cfg.max_minterms && sc.insert(cp).second) {
                        basis.push_back(CharSet::singleton(cp));
                    }
                }
            }
        };
        add_from(pos_ws);
        add_from(neg_ws);
        minterms = CharSet::partition_minterms(basis);
    }

    RelApt apt;
    std::vector<uint32_t> pos_nodes, neg_nodes;
    while (true) {
        if (is_timed_out(timeout)) {
            res.status = SfaLearnResult::Status::BudgetLimit;
            return res;
        }
        apt = RelApt{};
        apt.rel_id = rel_id;
        pos_nodes.clear();
        neg_nodes.clear();

        std::unordered_map<uint32_t, UString> pos_node_word;
        for (const auto& w : pos_ws) {
            uint32_t u = apt.insert(abstract_word(w, minterms));
            pos_node_word.emplace(u, w);
            pos_nodes.push_back(u);
        }
        bool collided = false;
        UString ca, cb;
        for (const auto& w : neg_ws) {
            uint32_t u = apt.insert(abstract_word(w, minterms));
            if (auto it = pos_node_word.find(u); it != pos_node_word.end()) {
                collided = true;
                ca = it->second;
                cb = w;
                break;
            }
            neg_nodes.push_back(u);
        }
        if (collided) {
            if (refine_minterms_for_pair(ca, cb, basis, minterms, cfg.max_minterms)) {
                ++res.minterm_splits;
                continue;
            }
            res.status = SfaLearnResult::Status::Unsat;
            res.attribution = SfaLearnResult::Attribution::AlphabetCollision;
            res.minterm_count = static_cast<uint32_t>(minterms.size());
            return res;
        }
        break;
    }

    res.minterm_count = static_cast<uint32_t>(minterms.size());
    const uint32_t M = static_cast<uint32_t>(minterms.size());
    std::unordered_set<uint32_t> no_proxies;
    bool hit_budget = false;

    for (uint32_t k = 1; k <= cfg.max_states_per_rel; ++k) {
        if (is_timed_out(timeout)) { hit_budget = true; break; }
        SatBuilder sb;
        sb.sat.set_conflict_limit(static_cast<int64_t>(cfg.conflict_limit));
        RelEncoding enc = encode_automaton(sb, apt, k, M, no_proxies, cfg);
        for (uint32_t u : pos_nodes) {
            for (uint32_t q = 0; q < k; ++q) sb.cl2(-enc.xvar(u, q), enc.acc[q]);
        }
        for (uint32_t u : neg_nodes) {
            for (uint32_t q = 0; q < k; ++q) sb.cl2(-enc.xvar(u, q), -enc.acc[q]);
        }
        ++res.sat_calls;
        int sr = sb.sat.solve();
        if (sr == 10) {
            res.status = SfaLearnResult::Status::Found;
            res.total_states = k;
            SymNfa nfa = extract_nfa(sb, enc, minterms);
            ReId re_id = sym_nfa_to_regex(nfa, derive, cfg.max_states_per_rel + 2u, cfg.max_re_nodes);
            res.rel_nfas.emplace(rel_id, std::move(nfa));
            if (re_id != kInvalidRe) {
                res.rel_regexes.emplace(rel_id, re_id);
                if (Term* rt = derive.to_term(re_id, th)) {
                    res.rel_quals.emplace(rel_id, mk_str_in_re(th, prob.rels[rel_id].canonical_params[col], rt));
                }
            }
            return res;
        }
        if (sr == 0) hit_budget = true;
    }

    if (hit_budget) {
        res.status = SfaLearnResult::Status::BudgetLimit;
        res.attribution = SfaLearnResult::Attribution::StateBudgetExhausted;
        return res;
    }
    res.status = SfaLearnResult::Status::Unsat;
    if (prob.rels[rel_id].arg_sorts.size() == 1 && looks_growing_cfl(prob, data, rel_id)) {
        res.attribution = SfaLearnResult::Attribution::SuspectedNonRegular;
        res.note = "non_regular_hint";
    } else {
        res.attribution = SfaLearnResult::Attribution::StateBudgetExhausted;
    }
    return res;
}

} // namespace helix::chc
