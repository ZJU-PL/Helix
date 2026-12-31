#include "chc/engines/symabs/chc_symabs_wto.hpp"

#include "convert/smt_affine_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <climits>
#include <map>
#include <numeric>
#include <unordered_map>
#include <unordered_set>

namespace helix::chc {

namespace {

bool is_num_sort(const Sort* s) noexcept {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    return rs->is_int_sort() || rs->is_real_sort();
}

bool is_bool_sort(const Sort* s) noexcept {
    return s && s->real_sort()->is_bool_sort();
}

bool rational_reasonable(const Rational& r) noexcept {
    if (!r.is_rational()) return false;
    if (r.is_small()) return true;
    return r.numerator().bit_length() <= 128 && r.denominator().bit_length() <= 128;
}

void add_threshold_neighborhood(std::vector<Rational>& dst, const Rational& c, bool add_unit_neighbors) {
    if (!rational_reasonable(c)) return;
    dst.push_back(c);
    dst.push_back(c.negate());
    if (add_unit_neighbors && c.is_integral()) {
        Rational cm1 = c.sub(Rational::one());
        Rational cp1 = c.add(Rational::one());
        if (rational_reasonable(cm1)) {
            dst.push_back(cm1);
            dst.push_back(cm1.negate());
        }
        if (rational_reasonable(cp1)) {
            dst.push_back(cp1);
            dst.push_back(cp1.negate());
        }
    }
}

void finalize_thresholds(std::vector<Rational>& v, uint32_t max_cap) {
    if (v.empty()) return;
    std::sort(v.begin(), v.end());
    v.erase(std::unique(v.begin(), v.end()), v.end());
    if (v.size() <= max_cap) return;
    // Keep smallest extremes, values around 0, and largest extremes up to max_cap.
    std::vector<Rational> kept;
    kept.reserve(max_cap);
    const size_t n = v.size();
    const size_t edge = max_cap / 4;
    for (size_t i = 0; i < edge && i < n; ++i) kept.push_back(v[i]);
    for (size_t i = n > edge ? n - edge : 0; i < n; ++i) kept.push_back(v[i]);
    // Fill remaining slots from entries closest to 0.
    auto zero_it = std::lower_bound(v.begin(), v.end(), Rational::zero());
    size_t mid = static_cast<size_t>(zero_it - v.begin());
    size_t lo = mid, hi = mid;
    while (kept.size() < max_cap && (lo > 0 || hi < n)) {
        if (hi < n) kept.push_back(v[hi++]);
        if (kept.size() < max_cap && lo > 0) kept.push_back(v[--lo]);
    }
    std::sort(kept.begin(), kept.end());
    kept.erase(std::unique(kept.begin(), kept.end()), kept.end());
    if (kept.size() > max_cap) kept.resize(max_cap);
    v = std::move(kept);
}

// Extract a clean linear expression from `t` mapped through `var_to_param` into
// canonical_params of a relation. Returns false if `t` contains unmapped vars or non-linear ops.
bool extract_rel_affine(const Term* t,
                        const std::unordered_map<TermVariable*, uint32_t>& var_to_param,
                        std::map<uint32_t, Rational>& out_coeffs,
                        Rational& out_const) {
    if (!t || !is_num_sort(t->sort())) return false;
    SMTAffineTerm aff = SMTAffineTerm::from_term(const_cast<Term*>(t));
    if (!rational_reasonable(aff.constant())) return false;
    out_coeffs.clear();
    out_const = aff.constant();
    for (const auto& entry : aff.summands()) {
        Term* summand = entry.key;
        const Rational& coeff = entry.value;
        if (coeff.is_zero()) continue;
        if (!rational_reasonable(coeff)) return false;
        if (!summand || !summand->is_variable()) return false;
        auto it = var_to_param.find(summand->as_var());
        if (it == var_to_param.end()) return false;
        auto [mit, ins] = out_coeffs.emplace(it->second, coeff);
        if (!ins) {
            mit->second = mit->second.add(coeff);
            if (mit->second.is_zero()) out_coeffs.erase(mit);
        }
    }
    return true;
}

bool is_already_octagonal(const std::map<uint32_t, Rational>& coeffs) noexcept {
    if (coeffs.empty()) return true;
    if (coeffs.size() == 1) return true; // Unary template is already in Interval/Zone/Octagon
    if (coeffs.size() == 2) {
        auto it = coeffs.begin();
        const Rational& c0 = it->second;
        ++it;
        const Rational& c1 = it->second;
        if (c0.abs() == c1.abs()) return true; // c*(x +/- y) is already an Octagon constraint
    }
    return false;
}

bool normalize_extra_template(const RelSym& rs,
                              const std::map<uint32_t, Rational>& raw_coeffs,
                              ExtraTemplateSpec& pos_spec,
                              ExtraTemplateSpec& neg_spec) {
    if (raw_coeffs.empty() || raw_coeffs.size() > 6) return false;
    if (is_already_octagonal(raw_coeffs)) return false;

    // Clear denominators and divide by GCD of numerators so coefficients stay small & canonical.
    BigInt lcm_den(1);
    for (const auto& [idx, c] : raw_coeffs) {
        (void)idx;
        if (!rational_reasonable(c)) return false;
        BigInt d = c.denominator();
        BigInt g = BigInt::gcd(lcm_den, d);
        lcm_den = (lcm_den / g) * d;
        if (lcm_den.bit_length() > 32) return false;
    }
    std::vector<std::pair<uint32_t, BigInt>> scaled;
    scaled.reserve(raw_coeffs.size());
    BigInt g_num(0);
    for (const auto& [idx, c] : raw_coeffs) {
        BigInt n = c.numerator() * (lcm_den / c.denominator());
        if (n.is_zero()) continue;
        g_num = g_num.is_zero() ? n.abs() : BigInt::gcd(g_num, n.abs());
        scaled.emplace_back(idx, std::move(n));
    }
    if (scaled.size() < 2 || g_num.is_zero()) return false;

    pos_spec.var_idxs.clear();
    pos_spec.coeffs.clear();
    pos_spec.is_int_only = true;
    neg_spec.var_idxs.clear();
    neg_spec.coeffs.clear();
    neg_spec.is_int_only = true;

    for (const auto& [idx, n] : scaled) {
        BigInt cn = n / g_num;
        if (cn.abs() > BigInt(16)) return false; // Keep extra templates numerically clean
        if (idx >= rs.arity()) return false;
        const bool is_int = rs.arg_sorts[idx]->real_sort()->is_int_sort();
        if (!is_int) {
            pos_spec.is_int_only = false;
            neg_spec.is_int_only = false;
        }
        Rational rc = Rational::value_of(cn);
        pos_spec.var_idxs.push_back(idx);
        pos_spec.coeffs.push_back(rc);
        neg_spec.var_idxs.push_back(idx);
        neg_spec.coeffs.push_back(rc.negate());
    }
    return true;
}

bool template_exists(const std::vector<ExtraTemplateSpec>& list, const ExtraTemplateSpec& cand) {
    for (const auto& e : list) {
        if (e.var_idxs == cand.var_idxs && e.coeffs == cand.coeffs) return true;
    }
    return false;
}

// Map clause variables to parameter indices of a specific RelApp (direct variable args).
std::unordered_map<TermVariable*, uint32_t> build_app_var_map(const RelApp& app) {
    std::unordered_map<TermVariable*, uint32_t> m;
    for (uint32_t i = 0; i < app.args.size(); ++i) {
        Term* a = app.args[i];
        if (a && a->is_variable()) {
            m.emplace(a->as_var(), i);
        }
    }
    return m;
}

void collect_arith_atoms(const Term* root, std::vector<const ApplicationTerm*>& out) {
    if (!root) return;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* cur = stk.back();
        stk.pop_back();
        if (!cur || !vis.insert(cur).second) continue;
        if (cur->is_annotated()) {
            stk.push_back(cur->as_annot()->subterm());
        } else if (cur->is_let()) {
            for (Term* v : cur->as_let()->values()) stk.push_back(v);
            stk.push_back(cur->as_let()->subterm());
        } else if (cur->is_application()) {
            const auto* app = cur->as_app();
            std::string_view fn = app->function()->name();
            if ((fn == smtlib::LEQ || fn == smtlib::LT || fn == smtlib::GEQ ||
                 fn == smtlib::GT || fn == smtlib::EQUALS || fn == smtlib::DISTINCT) &&
                app->num_params() == 2 && is_num_sort(app->param(0)->sort())) {
                out.push_back(app);
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        }
    }
}

} // namespace

// =========================================================================
// Bourdoncle WTO Construction
// =========================================================================

SymAbsWto SymAbsWto::build(const ChcProblem& prob) {
    SymAbsWto wto;
    const uint32_t R = static_cast<uint32_t>(prob.rels.size());
    wto.is_wto_head.assign(R, false);
    wto.has_self_loop.assign(R, false);
    wto.incoming.resize(R);
    wto.outgoing.resize(R);

    std::vector<std::vector<uint32_t>> adj(R);
    std::vector<bool> is_fact_head(R, false);
    std::vector<bool> active(R, false);

    for (uint32_t ci = 0; ci < prob.clauses.size(); ++ci) {
        const HornClause& c = prob.clauses[ci];
        if (c.is_query()) {
            wto.query_clauses.push_back(ci);
            for (const RelApp& b : c.body) {
                if (b.rel_id < R) {
                    wto.outgoing[b.rel_id].push_back(ci);
                    active[b.rel_id] = true;
                }
            }
            continue;
        }
        uint32_t h = c.head->rel_id;
        if (h < R) {
            wto.incoming[h].push_back(ci);
            active[h] = true;
        }
        if (c.body.empty()) {
            wto.fact_clauses.push_back(ci);
            if (h < R) is_fact_head[h] = true;
        } else {
            std::unordered_set<uint32_t> seen_b;
            for (const RelApp& b : c.body) {
                if (b.rel_id >= R) continue;
                active[b.rel_id] = true;
                if (seen_b.insert(b.rel_id).second) {
                    wto.outgoing[b.rel_id].push_back(ci);
                    if (h < R) {
                        adj[b.rel_id].push_back(h);
                        if (b.rel_id == h) wto.has_self_loop[h] = true;
                    }
                }
            }
        }
    }
    for (uint32_t r = 0; r < R; ++r) {
        auto& a = adj[r];
        std::sort(a.begin(), a.end());
        a.erase(std::unique(a.begin(), a.end()), a.end());
    }

    // Precompute SCC IDs (Tarjan) so Bourdoncle DFS enters every SCC via a genuine
    // standalone entry predicate (all body atoms outside the SCC) rather than an internal
    // node that merely happens to share a side-condition edge with an outer predicate.
    std::vector<int> scc_id(R, -1);
    {
        std::vector<int> idx(R, -1);
        std::vector<int> low(R, 0);
        std::vector<bool> on_stk(R, false);
        std::vector<uint32_t> sstk;
        int cur_idx = 0;
        int num_sccs = 0;
        std::function<void(uint32_t)> tarjan = [&](uint32_t v) {
            idx[v] = low[v] = cur_idx++;
            sstk.push_back(v);
            on_stk[v] = true;
            for (uint32_t w : adj[v]) {
                if (idx[w] == -1) {
                    tarjan(w);
                    low[v] = std::min(low[v], low[w]);
                } else if (on_stk[w]) {
                    low[v] = std::min(low[v], idx[w]);
                }
            }
            if (low[v] == idx[v]) {
                while (true) {
                    uint32_t w = sstk.back();
                    sstk.pop_back();
                    on_stk[w] = false;
                    scc_id[w] = num_sccs;
                    if (w == v) break;
                }
                ++num_sccs;
            }
        };
        for (uint32_t r = 0; r < R; ++r) {
            if (active[r] && idx[r] == -1) tarjan(r);
        }
    }
    wto.scc_id = scc_id;

    // A clause `body => h` is a pure SCC entry for `h` iff every body predicate lies in a
    // different SCC than `h` (including 0-body fact clauses). Prioritize such entry edges
    // when ordering adjacency lists so loop headers are invariant to declaration order.
    std::vector<bool> is_pure_entry_node(R, false);
    std::vector<std::unordered_set<uint32_t>> pure_entry_targets(R);
    for (const HornClause& c : prob.clauses) {
        if (c.is_query() || !c.head.has_value()) continue;
        const uint32_t h = c.head->rel_id;
        if (h >= R || scc_id[h] < 0) continue;
        bool all_outside = true;
        for (const RelApp& b : c.body) {
            if (b.rel_id < R && scc_id[b.rel_id] == scc_id[h]) {
                all_outside = false;
                break;
            }
        }
        if (all_outside) {
            is_pure_entry_node[h] = true;
            for (const RelApp& b : c.body) {
                if (b.rel_id < R) pure_entry_targets[b.rel_id].insert(h);
            }
        }
    }

    for (uint32_t r = 0; r < R; ++r) {
        auto& a = adj[r];
        const auto& pent = pure_entry_targets[r];
        std::sort(a.begin(), a.end(), [&](uint32_t x, uint32_t y) -> bool {
            const bool px = pent.count(x) != 0;
            const bool py = pent.count(y) != 0;
            if (px != py) return px;
            if (is_pure_entry_node[x] != is_pure_entry_node[y]) return static_cast<bool>(is_pure_entry_node[x]);
            if (is_fact_head[x] != is_fact_head[y]) return static_cast<bool>(is_fact_head[x]);
            return x < y;
        });
    }

    // Bourdoncle (1993) recursive Tarjan WTO algorithm.
    std::vector<int> dfn(R, 0);
    std::vector<uint32_t> stk;
    int num = 0;

    std::function<std::vector<WtoElement>(uint32_t)> build_component;
    std::function<int(uint32_t, std::vector<WtoElement>&)> visit;

    visit = [&](uint32_t vertex, std::vector<WtoElement>& part) -> int {
        stk.push_back(vertex);
        int head = dfn[vertex] = ++num;
        bool loop = false;
        for (uint32_t succ : adj[vertex]) {
            int min_val = (dfn[succ] == 0) ? visit(succ, part) : dfn[succ];
            if (min_val <= head) {
                head = min_val;
                loop = true;
            }
        }
        if (head == dfn[vertex]) {
            dfn[vertex] = INT_MAX;
            uint32_t elem = stk.back();
            stk.pop_back();
            if (loop) {
                while (elem != vertex) {
                    dfn[elem] = 0;
                    elem = stk.back();
                    stk.pop_back();
                }
                WtoElement comp;
                comp.is_component = true;
                comp.head = vertex;
                comp.body = build_component(vertex);
                wto.is_wto_head[vertex] = true;
                part.push_back(std::move(comp));
            } else {
                WtoElement v;
                v.is_component = false;
                v.head = vertex;
                part.push_back(std::move(v));
            }
        }
        return head;
    };

    build_component = [&](uint32_t head_v) -> std::vector<WtoElement> {
        std::vector<WtoElement> sub;
        for (uint32_t succ : adj[head_v]) {
            if (dfn[succ] == 0) {
                visit(succ, sub);
            }
        }
        std::reverse(sub.begin(), sub.end());
        return sub;
    };

    // Visit fact-head entry points first, then other pure SCC entries, then remaining nodes.
    for (uint32_t r = 0; r < R; ++r) {
        if (active[r] && is_fact_head[r] && dfn[r] == 0) {
            visit(r, wto.elements);
        }
    }
    for (uint32_t r = 0; r < R; ++r) {
        if (active[r] && is_pure_entry_node[r] && dfn[r] == 0) {
            visit(r, wto.elements);
        }
    }
    for (uint32_t r = 0; r < R; ++r) {
        if (active[r] && dfn[r] == 0) {
            visit(r, wto.elements);
        }
    }
    std::reverse(wto.elements.begin(), wto.elements.end());
    return wto;
}

// =========================================================================
// Threshold Mining
// =========================================================================

SymAbsThresholds SymAbsThresholds::mine(const ChcProblem& prob,
                                        const std::vector<RelAffineInvariant>* karr_invs,
                                        uint32_t max_per_slot) {
    SymAbsThresholds out;
    const uint32_t R = static_cast<uint32_t>(prob.rels.size());
    out.unary.resize(R);
    out.relational.resize(R);
    for (uint32_t r = 0; r < R; ++r) {
        out.unary[r].resize(prob.rels[r].arity());
    }

    // Seed universal small thresholds.
    out.global.push_back(Rational::mone());
    out.global.push_back(Rational::zero());
    out.global.push_back(Rational::one());

    // Track small constant increment/decrement steps per relation (e.g. x' = x + 2 -> step 2)
    // so guard boundaries `x <= c` also seed step-aligned exit landmarks `c +/- step`.
    std::vector<std::vector<int64_t>> rel_steps(R);

    for (const HornClause& c : prob.clauses) {
        std::vector<const ApplicationTerm*> atoms;
        collect_arith_atoms(c.constraint, atoms);

        // Mine small constant loop steps from self-loops (`head_arg[p] - body_arg[p] = k`).
        if (c.head.has_value() && c.head->rel_id < R) {
            const uint32_t hr = c.head->rel_id;
            for (const RelApp& b : c.body) {
                if (b.rel_id != hr) continue;
                for (uint32_t p = 0; p < c.head->args.size() && p < b.args.size(); ++p) {
                    if (!is_num_sort(prob.rels[hr].arg_sorts[p])) continue;
                    SMTAffineTerm d = SMTAffineTerm::from_term(c.head->args[p]);
                    d.add(Rational::mone(), SMTAffineTerm::from_term(b.args[p]));
                    if (d.is_constant() && d.constant().is_integral() && d.constant().is_small()) {
                        int64_t k = std::abs(d.constant().small_num());
                        if (k >= 2 && k <= 16) rel_steps[hr].push_back(k);
                    }
                }
            }
        }

        // Map clause variables to all (rel_id, param_idx) slots they appear in.
        std::unordered_map<TermVariable*, std::vector<std::pair<uint32_t, uint32_t>>> var_slots;
        std::unordered_set<uint32_t> touched_rels;
        auto record_app = [&](const RelApp& app) {
            if (app.rel_id >= R) return;
            touched_rels.insert(app.rel_id);
            for (uint32_t p = 0; p < app.args.size(); ++p) {
                Term* a = app.args[p];
                if (!a) continue;
                if (a->is_variable()) {
                    var_slots[a->as_var()].emplace_back(app.rel_id, p);
                } else if (is_num_sort(a->sort())) {
                    // Also mine direct constant arguments (e.g., `Inv(0, 100)`)!
                    SMTAffineTerm aff = SMTAffineTerm::from_term(a);
                    if (aff.is_constant() && rational_reasonable(aff.constant())) {
                        const bool is_int = a->sort()->real_sort()->is_int_sort();
                        add_threshold_neighborhood(out.unary[app.rel_id][p], aff.constant(), is_int);
                        add_threshold_neighborhood(out.relational[app.rel_id], aff.constant(), is_int);
                        add_threshold_neighborhood(out.global, aff.constant(), is_int);
                    }
                }
            }
        };
        if (c.head.has_value()) record_app(*c.head);
        for (const RelApp& b : c.body) record_app(b);

        for (const ApplicationTerm* atom : atoms) {
            Term* lhs = atom->param(0);
            Term* rhs = atom->param(1);
            const bool is_int = lhs->sort()->real_sort()->is_int_sort();
            SMTAffineTerm diff = SMTAffineTerm::from_term(lhs);
            SMTAffineTerm r_aff = SMTAffineTerm::from_term(rhs);
            diff.add(Rational::mone(), r_aff);
            // Constraint is (sum c_i * s_i + k) op 0  <=>  sum c_i * s_i op (-k).
            Rational bound = diff.constant().negate();
            if (!rational_reasonable(bound)) continue;

            if (diff.summands().size() == 1) {
                const auto& entry = *diff.summands().begin();
                Term* sym = entry.key;
                const Rational& coeff = entry.value;
                if (!coeff.is_zero()) {
                    Rational norm_b = bound.div(coeff);
                    if (rational_reasonable(norm_b)) {
                        add_threshold_neighborhood(out.global, norm_b, is_int);
                        if (sym && sym->is_variable()) {
                            if (auto it = var_slots.find(sym->as_var()); it != var_slots.end()) {
                                for (const auto& [rid, pidx] : it->second) {
                                    add_threshold_neighborhood(out.unary[rid][pidx], norm_b, is_int);
                                    add_threshold_neighborhood(out.relational[rid], norm_b, is_int);
                                }
                            }
                        } else {
                            for (uint32_t rid : touched_rels) {
                                add_threshold_neighborhood(out.relational[rid], norm_b, is_int);
                            }
                        }
                    }
                }
            } else if (!diff.summands().empty()) {
                // Relational constraint (e.g. x - y <= k, 2*x + y <= k): normalize by min |coeff|.
                Rational min_abs = Rational::zero();
                for (const auto& entry : diff.summands()) {
                    Rational a = entry.value.abs();
                    if (min_abs.is_zero() || a < min_abs) min_abs = a;
                }
                Rational norm_b = (!min_abs.is_zero()) ? bound.div(min_abs) : bound;
                if (rational_reasonable(norm_b)) {
                    add_threshold_neighborhood(out.global, norm_b, is_int);
                    for (uint32_t rid : touched_rels) {
                        add_threshold_neighborhood(out.relational[rid], norm_b, is_int);
                    }
                }
                if (norm_b != bound) {
                    add_threshold_neighborhood(out.global, bound, is_int);
                    for (uint32_t rid : touched_rels) {
                        add_threshold_neighborhood(out.relational[rid], bound, is_int);
                    }
                }
            }
            // Also detect equality step `v' = v + k` inside constraints for step-aligned landmarks.
            if (atom->function()->name() == smtlib::EQUALS && diff.summands().size() == 2 &&
                bound.is_integral() && bound.is_small()) {
                int64_t k = std::abs(bound.small_num());
                if (k >= 2 && k <= 16) {
                    auto it = diff.summands().begin();
                    Rational c0 = it->value;
                    ++it;
                    Rational c1 = it->value;
                    if ((c0.is_one() && c1.is_mone()) || (c0.is_mone() && c1.is_one())) {
                        for (uint32_t rid : touched_rels) {
                            if (rid < R) rel_steps[rid].push_back(k);
                        }
                    }
                }
            }
        }
    }

    // Add step-aligned landmarks `c +/- step` and pairwise relational sums/differences `c1 +/- c2`.
    for (uint32_t r = 0; r < R; ++r) {
        auto& steps = rel_steps[r];
        std::sort(steps.begin(), steps.end());
        steps.erase(std::unique(steps.begin(), steps.end()), steps.end());
        if (steps.size() > 4) steps.resize(4);

        if (!steps.empty()) {
            for (auto& uv : out.unary[r]) {
                std::vector<Rational> base = uv;
                std::sort(base.begin(), base.end());
                base.erase(std::unique(base.begin(), base.end()), base.end());
                if (base.size() > 16) base.resize(16);
                for (const Rational& c : base) {
                    if (!c.is_integral()) continue;
                    for (int64_t st : steps) {
                        Rational sr = Rational::value_of(st);
                        Rational cp = c.add(sr);
                        Rational cm = c.sub(sr);
                        if (rational_reasonable(cp)) {
                            uv.push_back(cp);
                            uv.push_back(cp.negate());
                            out.relational[r].push_back(cp);
                            out.relational[r].push_back(cp.negate());
                        }
                        if (rational_reasonable(cm)) {
                            uv.push_back(cm);
                            uv.push_back(cm.negate());
                            out.relational[r].push_back(cm);
                            out.relational[r].push_back(cm.negate());
                        }
                    }
                }
            }
        }

        // Pairwise sums/differences of prominent unary thresholds for Zone/Octagon widening.
        std::vector<Rational> prominent;
        for (const auto& uv : out.unary[r]) {
            for (const Rational& c : uv) {
                if (rational_reasonable(c) && !c.is_zero()) prominent.push_back(c.abs());
            }
        }
        std::sort(prominent.begin(), prominent.end());
        prominent.erase(std::unique(prominent.begin(), prominent.end()), prominent.end());
        if (prominent.size() > 8) {
            std::vector<Rational> trimmed;
            for (size_t i = 0; i < 4; ++i) trimmed.push_back(prominent[i]);
            for (size_t i = prominent.size() - 4; i < prominent.size(); ++i) trimmed.push_back(prominent[i]);
            prominent = std::move(trimmed);
        }
        for (size_t i = 0; i < prominent.size(); ++i) {
            for (size_t j = i; j < prominent.size(); ++j) {
                Rational s = prominent[i].add(prominent[j]);
                Rational d = prominent[j].sub(prominent[i]);
                if (rational_reasonable(s)) {
                    out.relational[r].push_back(s);
                    out.relational[r].push_back(s.negate());
                }
                if (rational_reasonable(d)) {
                    out.relational[r].push_back(d);
                    out.relational[r].push_back(d.negate());
                }
            }
        }
    }

    if (karr_invs) {
        for (const auto& ri : *karr_invs) {
            if (ri.rel_id >= R) continue;
            for (const auto& eq : ri.equalities) {
                if (!rational_reasonable(eq.rhs)) continue;
                add_threshold_neighborhood(out.relational[ri.rel_id], eq.rhs, true);
                add_threshold_neighborhood(out.global, eq.rhs, true);
                if (eq.arg_indices.size() == 1 && !eq.coeffs.empty() && !eq.coeffs[0].is_zero()) {
                    Rational v = eq.rhs.div(eq.coeffs[0]);
                    uint32_t pidx = eq.arg_indices[0];
                    if (pidx < out.unary[ri.rel_id].size()) {
                        add_threshold_neighborhood(out.unary[ri.rel_id][pidx], v, true);
                    }
                }
            }
        }
    }

    finalize_thresholds(out.global, max_per_slot);
    for (uint32_t r = 0; r < R; ++r) {
        out.relational[r].push_back(Rational::zero());
        finalize_thresholds(out.relational[r], max_per_slot);
        for (auto& uv : out.unary[r]) {
            uv.push_back(Rational::zero());
            finalize_thresholds(uv, max_per_slot);
        }
    }
    return out;
}

std::optional<Rational> SymAbsThresholds::next_threshold_geq(const std::vector<Rational>& primary,
                                                             const std::vector<Rational>& secondary,
                                                             const Rational& val) {
    std::optional<Rational> best;
    auto it1 = std::lower_bound(primary.begin(), primary.end(), val);
    if (it1 != primary.end()) best = *it1;
    auto it2 = std::lower_bound(secondary.begin(), secondary.end(), val);
    if (it2 != secondary.end()) {
        if (!best.has_value() || *it2 < *best) best = *it2;
    }
    return best;
}

bool SymAbsThresholds::add_landmark(uint32_t rel_id,
                                    uint32_t param_idx,
                                    const Rational& val,
                                    uint32_t max_per_slot) {
    if (!rational_reasonable(val)) return false;
    auto insert_sorted = [&](std::vector<Rational>& vec, const Rational& v) -> bool {
        auto it = std::lower_bound(vec.begin(), vec.end(), v);
        if (it != vec.end() && *it == v) return false;
        vec.insert(it, v);
        if (vec.size() > max_per_slot) finalize_thresholds(vec, max_per_slot);
        return true;
    };
    bool added = false;
    if (rel_id < unary.size() && param_idx != UINT32_MAX && param_idx < unary[rel_id].size()) {
        added |= insert_sorted(unary[rel_id][param_idx], val);
    }
    if (rel_id < relational.size()) {
        added |= insert_sorted(relational[rel_id], val);
    }
    return added;
}

// =========================================================================
// Variable Packing & Dynamic Template Mining
// =========================================================================

void SymAbsPacking::add_extra_templates_from_term(
    const ChcProblem& prob,
    uint32_t rel_id,
    Term* expr,
    const std::unordered_map<TermVariable*, uint32_t>& var_to_param,
    std::vector<ExtraTemplateSpec>& out,
    uint32_t max_extra_templates) {
    if (!expr || rel_id >= prob.rels.size() || out.size() >= max_extra_templates) return;
    const RelSym& rs = prob.rels[rel_id];
    std::vector<const ApplicationTerm*> atoms;
    collect_arith_atoms(expr, atoms);
    for (const ApplicationTerm* atom : atoms) {
        if (out.size() >= max_extra_templates) break;
        std::map<uint32_t, Rational> lc, rc;
        Rational lk = Rational::zero(), rk = Rational::zero();
        if (!extract_rel_affine(atom->param(0), var_to_param, lc, lk)) continue;
        if (!extract_rel_affine(atom->param(1), var_to_param, rc, rk)) continue;
        for (const auto& [idx, c] : rc) {
            auto [it, ins] = lc.emplace(idx, c.negate());
            if (!ins) {
                it->second = it->second.sub(c);
                if (it->second.is_zero()) lc.erase(it);
            }
        }
        ExtraTemplateSpec pos, neg;
        if (normalize_extra_template(rs, lc, pos, neg)) {
            if (out.size() < max_extra_templates && !template_exists(out, pos)) {
                out.push_back(std::move(pos));
            }
            if (out.size() < max_extra_templates && !template_exists(out, neg)) {
                out.push_back(std::move(neg));
            }
        }
    }
}

SymAbsPacking SymAbsPacking::build(const ChcProblem& prob,
                                   uint32_t max_oct_cluster,
                                   uint32_t max_extra_templates,
                                   const std::vector<RelAffineInvariant>* karr_invs) {
    SymAbsPacking packing;
    const uint32_t R = static_cast<uint32_t>(prob.rels.size());
    packing.rels.resize(R);
    const uint32_t cap = std::max<uint32_t>(1u, max_oct_cluster);

    // Track per-relation weighted co-occurrence graph among numeric parameter indices.
    std::vector<std::map<std::pair<uint32_t, uint32_t>, uint32_t>> cooccur(R);

    for (uint32_t r = 0; r < R; ++r) {
        const RelSym& rs = prob.rels[r];
        auto& rp = packing.rels[r];
        for (uint32_t i = 0; i < rs.arity(); ++i) {
            if (is_num_sort(rs.arg_sorts[i])) rp.num_params.push_back(i);
            else if (is_bool_sort(rs.arg_sorts[i])) rp.bool_params.push_back(i);
        }
    }

    auto add_clique = [&](uint32_t rid, const std::vector<uint32_t>& params, uint32_t weight) {
        if (rid >= R || params.size() < 2 || params.size() > 16) return;
        auto& g = cooccur[rid];
        for (size_t i = 0; i < params.size(); ++i) {
            for (size_t j = i + 1; j < params.size(); ++j) {
                uint32_t a = std::min(params[i], params[j]);
                uint32_t b = std::max(params[i], params[j]);
                if (a != b) g[{a, b}] += weight;
            }
        }
    };

    // Scan clauses for co-occurrence and non-octagonal linear expressions.
    for (const HornClause& c : prob.clauses) {
        const uint32_t base_w = c.is_query() ? 4u : 1u;
        std::vector<const ApplicationTerm*> atoms;
        collect_arith_atoms(c.constraint, atoms);

        auto scan_app = [&](const RelApp& app) {
            if (app.rel_id >= R) return;
            auto vmap = build_app_var_map(app);
            if (vmap.empty()) return;

            for (const ApplicationTerm* atom : atoms) {
                std::vector<uint32_t> ps;
                for (Term* side : atom->parameters()) {
                    for (TermVariable* fv : side->free_vars()) {
                        if (auto it = vmap.find(fv); it != vmap.end()) {
                            if (is_num_sort(prob.rels[app.rel_id].arg_sorts[it->second])) {
                                ps.push_back(it->second);
                            }
                        }
                    }
                }
                std::sort(ps.begin(), ps.end());
                ps.erase(std::unique(ps.begin(), ps.end()), ps.end());
                add_clique(app.rel_id, ps, base_w);
            }

            if (max_extra_templates > 0) {
                add_extra_templates_from_term(prob, app.rel_id, c.constraint, vmap,
                                              packing.rels[app.rel_id].extra_templates,
                                              max_extra_templates);
            }
        };
        if (c.head.has_value()) scan_app(*c.head);
        for (const RelApp& b : c.body) scan_app(b);

        // Also record co-occurrence between head arg `j` and body arg `k` in self-loops.
        if (c.head.has_value()) {
            uint32_t h = c.head->rel_id;
            for (const RelApp& b : c.body) {
                if (b.rel_id != h) continue;
                auto bmap = build_app_var_map(b);
                for (uint32_t j = 0; j < c.head->args.size(); ++j) {
                    if (!is_num_sort(prob.rels[h].arg_sorts[j])) continue;
                    std::vector<uint32_t> ps{j};
                    for (TermVariable* fv : c.head->args[j]->free_vars()) {
                        if (auto it = bmap.find(fv); it != bmap.end()) {
                            if (is_num_sort(prob.rels[h].arg_sorts[it->second])) {
                                ps.push_back(it->second);
                            }
                        }
                    }
                    std::sort(ps.begin(), ps.end());
                    ps.erase(std::unique(ps.begin(), ps.end()), ps.end());
                    add_clique(h, ps, 2u);
                }
            }
        }
    }

    // Seed co-occurrence and extra templates from Karr affine invariants.
    if (karr_invs) {
        for (const auto& ri : *karr_invs) {
            if (ri.rel_id >= R) continue;
            for (const auto& eq : ri.equalities) {
                add_clique(ri.rel_id, eq.arg_indices, 8u);
                if (max_extra_templates > 0 && eq.arg_indices.size() >= 2) {
                    std::map<uint32_t, Rational> cm;
                    for (size_t k = 0; k < eq.arg_indices.size() && k < eq.coeffs.size(); ++k) {
                        cm[eq.arg_indices[k]] = eq.coeffs[k];
                    }
                    ExtraTemplateSpec pos, neg;
                    if (normalize_extra_template(prob.rels[ri.rel_id], cm, pos, neg)) {
                        auto& ext = packing.rels[ri.rel_id].extra_templates;
                        if (ext.size() < max_extra_templates && !template_exists(ext, pos)) {
                            ext.push_back(std::move(pos));
                        }
                        if (ext.size() < max_extra_templates && !template_exists(ext, neg)) {
                            ext.push_back(std::move(neg));
                        }
                    }
                }
            }
        }
    }

    // Build clusters of size <= cap via greedy heaviest-edge union-find.
    for (uint32_t r = 0; r < R; ++r) {
        auto& rp = packing.rels[r];
        const size_t n = rp.num_params.size();
        if (n == 0) continue;
        // Adaptively tighten cluster cap on wide predicates so Zone/Octagon templates stay compact.
        uint32_t eff_cap = cap;
        if (n > 24) eff_cap = std::min(eff_cap, 4u);
        else if (n > 12) eff_cap = std::min(eff_cap, 6u);
        if (n <= eff_cap) {
            rp.clusters.push_back(rp.num_params);
            continue;
        }

        std::unordered_map<uint32_t, size_t> param_to_local;
        for (size_t i = 0; i < n; ++i) param_to_local[rp.num_params[i]] = i;

        std::vector<size_t> parent(n), sz(n, 1);
        std::iota(parent.begin(), parent.end(), 0);
        std::function<size_t(size_t)> find = [&](size_t x) -> size_t {
            return parent[x] == x ? x : (parent[x] = find(parent[x]));
        };

        struct Edge {
            size_t u, v;
            uint32_t w;
        };
        std::vector<Edge> edges;
        for (const auto& [uv, w] : cooccur[r]) {
            auto itu = param_to_local.find(uv.first);
            auto itv = param_to_local.find(uv.second);
            if (itu != param_to_local.end() && itv != param_to_local.end()) {
                edges.push_back({itu->second, itv->second, w});
            }
        }
        std::stable_sort(edges.begin(), edges.end(), [](const Edge& a, const Edge& b) {
            if (a.w != b.w) return a.w > b.w;
            if (a.u != b.u) return a.u < b.u;
            return a.v < b.v;
        });

        for (const Edge& e : edges) {
            size_t ru = find(e.u), rv = find(e.v);
            if (ru == rv) continue;
            if (sz[ru] + sz[rv] <= eff_cap) {
                if (ru > rv) std::swap(ru, rv);
                parent[rv] = ru;
                sz[ru] += sz[rv];
            }
        }

        std::map<size_t, std::vector<uint32_t>> groups;
        for (size_t i = 0; i < n; ++i) {
            groups[find(i)].push_back(rp.num_params[i]);
        }
        for (auto& [root, grp] : groups) {
            (void)root;
            std::sort(grp.begin(), grp.end());
            rp.clusters.push_back(std::move(grp));
        }
    }

    return packing;
}

} // namespace helix::chc
