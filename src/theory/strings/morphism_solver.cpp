#include "theory/strings/morphism_solver.hpp"

#include "logic/smtlib_constants.hpp"
#include "theory/strings/string_rewriter.hpp"

#include <algorithm>
#include <deque>
#include <queue>
#include <unordered_set>

namespace helix::strings {

namespace {

constexpr size_t kMaxPreimageLen = 16384;
constexpr size_t kMaxChainLen = 128;
constexpr size_t kMaxPcpAlphabet = 32;
constexpr size_t kMaxPcpBwdStates = 60000;
constexpr size_t kMaxPcpFwdBfsStates = 60000;
constexpr size_t kMaxPcpAstarExpansions = 220000;
constexpr size_t kMaxPcpAstarRemLen = 80;
constexpr uint32_t kMaxWitnessGuessesPerTerm = 2;

// Extract a finite character set from a union/range/singleton RegLan term.
bool extract_char_union(Term* r, std::vector<uint32_t>& out, uint32_t depth = 0) {
    if (!r || depth > 32) return false;
    while (r->is_annotated()) r = r->as_annot()->subterm();
    if (!r->is_application() || !r->as_app()->function()->is_intern()) return false;
    const auto* app = r->as_app();
    std::string_view fn = StringRewriter::canonical_op_name(app->function()->name());

    if (fn == smtlib::STR_TO_RE && app->num_params() == 1) {
        Term* s = app->param(0);
        if (!StringState::is_string_const(s)) return false;
        UString u = from_utf8(s->as_const()->raw_string());
        if (u.size() != 1) return false;
        out.push_back(u[0]);
        return out.size() <= kMaxPcpAlphabet;
    }
    if (fn == smtlib::RE_RANGE && app->num_params() == 2) {
        if (!StringState::is_string_const(app->param(0)) ||
            !StringState::is_string_const(app->param(1))) {
            return false;
        }
        UString lo = from_utf8(app->param(0)->as_const()->raw_string());
        UString hi = from_utf8(app->param(1)->as_const()->raw_string());
        if (lo.size() != 1 || hi.size() != 1 || lo[0] > hi[0]) return false;
        if (hi[0] - lo[0] + 1 > kMaxPcpAlphabet) return false;
        for (uint32_t cp = lo[0]; cp <= hi[0]; ++cp) {
            out.push_back(cp);
            if (out.size() > kMaxPcpAlphabet) return false;
        }
        return true;
    }
    if (fn == smtlib::RE_UNION) {
        for (Term* ch : app->parameters()) {
            if (!extract_char_union(ch, out, depth + 1)) return false;
        }
        return !out.empty();
    }
    return false;
}

UString apply_replace_all_char(const UString& s, uint32_t from_cp, const UString& to_str) {
    std::vector<uint32_t> out;
    out.reserve(s.size() + 4);
    for (uint32_t cp : s) {
        if (cp == from_cp) {
            for (uint32_t t : to_str) out.push_back(t);
        } else {
            out.push_back(cp);
        }
    }
    return UString(std::move(out));
}

// Compact key for PCP remainder state: side (0=top ahead, 1=bot ahead) + remainder codepoints.
struct PcpStateKey {
    uint8_t side = 0;
    std::vector<uint32_t> rem;

    bool operator==(const PcpStateKey& o) const noexcept {
        return side == o.side && rem == o.rem;
    }
};

struct PcpStateKeyHash {
    size_t operator()(const PcpStateKey& k) const noexcept {
        uint64_t h = 14695981039346656037ULL ^ static_cast<uint64_t>(k.side);
        for (uint32_t cp : k.rem) {
            h ^= static_cast<uint64_t>(cp) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return static_cast<size_t>(h);
    }
};

struct PcpNode {
    int32_t parent = -1;
    uint16_t tile_idx = 0;
    uint16_t depth = 0;
    uint8_t side = 0;
    std::vector<uint32_t> rem;
};

// Advance a forward PCP state `(side, rem)` by appending `tile`.
// Returns false on character mismatch; sets `out_matched = true` iff remainders cancel completely.
bool step_pcp_forward(uint8_t side,
                      const std::vector<uint32_t>& rem,
                      const UString& u,
                      const UString& v,
                      uint8_t& out_side,
                      std::vector<uint32_t>& out_rem,
                      bool& out_matched) {
    const size_t top_len = (side == 0 ? rem.size() : 0u) + u.size();
    const size_t bot_len = (side == 1 ? rem.size() : 0u) + v.size();
    const size_t min_len = std::min(top_len, bot_len);

    auto get_top = [&](size_t i) noexcept -> uint32_t {
        if (side == 0) {
            return (i < rem.size()) ? rem[i] : u[i - rem.size()];
        }
        return u[i];
    };
    auto get_bot = [&](size_t i) noexcept -> uint32_t {
        if (side == 1) {
            return (i < rem.size()) ? rem[i] : v[i - rem.size()];
        }
        return v[i];
    };

    for (size_t i = 0; i < min_len; ++i) {
        if (get_top(i) != get_bot(i)) return false;
    }
    if (top_len == bot_len) {
        out_matched = true;
        out_side = 0;
        out_rem.clear();
        return true;
    }
    out_matched = false;
    out_rem.clear();
    if (top_len > bot_len) {
        out_side = 0;
        out_rem.reserve(top_len - bot_len);
        for (size_t i = min_len; i < top_len; ++i) out_rem.push_back(get_top(i));
    } else {
        out_side = 1;
        out_rem.reserve(bot_len - top_len);
        for (size_t i = min_len; i < bot_len; ++i) out_rem.push_back(get_bot(i));
    }
    return true;
}

// Advance a backward PCP state `(side, rem)` by prepending `tile` on the left.
// Here `side == 0` means Top has an unmatched prefix `rem` to the left of the matched suffix
// (i.e. Top = rem ++ S, Bot = S); `side == 1` means Bot = rem ++ S, Top = S.
bool step_pcp_backward(uint8_t side,
                       const std::vector<uint32_t>& rem,
                       const UString& u,
                       const UString& v,
                       uint8_t& out_side,
                       std::vector<uint32_t>& out_rem,
                       bool& out_matched) {
    const size_t top_len = u.size() + (side == 0 ? rem.size() : 0u);
    const size_t bot_len = v.size() + (side == 1 ? rem.size() : 0u);
    const size_t min_len = std::min(top_len, bot_len);

    auto get_top = [&](size_t i) noexcept -> uint32_t {
        return (i < u.size()) ? u[i] : rem[i - u.size()];
    };
    auto get_bot = [&](size_t i) noexcept -> uint32_t {
        return (i < v.size()) ? v[i] : rem[i - v.size()];
    };

    for (size_t k = 1; k <= min_len; ++k) {
        if (get_top(top_len - k) != get_bot(bot_len - k)) return false;
    }
    if (top_len == bot_len) {
        out_matched = true;
        out_side = 0;
        out_rem.clear();
        return true;
    }
    out_matched = false;
    out_rem.clear();
    if (top_len > bot_len) {
        out_side = 0;
        const size_t diff = top_len - bot_len;
        out_rem.reserve(diff);
        for (size_t i = 0; i < diff; ++i) out_rem.push_back(get_top(i));
    } else {
        out_side = 1;
        const size_t diff = bot_len - top_len;
        out_rem.reserve(diff);
        for (size_t i = 0; i < diff; ++i) out_rem.push_back(get_bot(i));
    }
    return true;
}

} // namespace

MorphismSolver::MorphismSolver(StringState& state) : state_(state) {}

void MorphismSolver::dedup_lits(std::vector<Literal>& lits) {
    if (lits.size() <= 1) return;
    std::unordered_set<Literal, LiteralHash> seen;
    seen.reserve(lits.size() * 2);
    size_t w = 0;
    for (Literal l : lits) {
        if (!l.is_null() && seen.insert(l).second) {
            lits[w++] = l;
        }
    }
    lits.resize(w);
}

void MorphismSolver::append_lits(std::vector<Literal>& dst, const std::vector<Literal>& src) {
    dst.insert(dst.end(), src.begin(), src.end());
}

uint32_t MorphismSolver::pick_nice_char(const CharSet& cs) {
    for (uint32_t ch = 'a'; ch <= 'z'; ++ch) {
        if (cs.contains(ch)) return ch;
    }
    for (uint32_t ch = 'A'; ch <= 'Z'; ++ch) {
        if (cs.contains(ch)) return ch;
    }
    for (uint32_t ch = '0'; ch <= '9'; ++ch) {
        if (cs.contains(ch)) return ch;
    }
    if (auto m = cs.min_char()) return *m;
    return 'a';
}

bool MorphismSolver::emit_tautology_witness(Term* target, const UString& w) {
    if (!target) return false;
    Term* wt = state_.mk_string_const_utf8(to_utf8(w));
    if (state_.are_equal(target, wt) || state_.are_disequal(target, wt)) {
        return false;
    }
    uint32_t& count = witness_budget_[target];
    if (count >= kMaxWitnessGuessesPerTerm) {
        return false;
    }
    Term* eq = state_.th().mk_eq(target, wt);
    Term* taut = state_.th().mk_or(eq, state_.th().mk_not(eq));
    if (!state_.emit_global_lemma(taut, /*is_split=*/true)) {
        return false;
    }
    ++count;
    Literal eq_lit = state_.clausifier().find_literal(eq);
    if (!eq_lit.is_null() && state_.engine().is_undecided(eq_lit)) {
        state_.engine().set_preferred_sign(eq_lit.get_atom(), eq_lit.is_negated());
        state_.engine().bump_atom_activity(eq_lit.get_atom());
        state_.suggest_decision_term(eq);
    }
    return true;
}

bool MorphismSolver::has_replace_all() const {
    if (!state_.config().strings_exp) return false;
    for (CCAppTerm* app : state_.extf_terms()) {
        if (!app || !app->flat_term() || !app->flat_term()->is_application()) continue;
        if (app->num_args() != 3) continue;
        if (StringRewriter::canonical_op_name(app->func()->name()) == smtlib::STR_REPLACE_ALL) {
            return true;
        }
    }
    return false;
}

Clause* MorphismSolver::check_morphisms() {
    if (!state_.config().strings_exp || state_.extf_terms().empty()) return nullptr;

    // Fast O(N) scan: collect active str.replace_all applications with constant (from, to).
    std::unordered_map<CCTerm*, std::vector<ReplaceAllEdge>> by_rep;
    std::vector<EqualLenEdge> eq_edges;
    bool has_any_replace_all = false;

    for (CCAppTerm* app : state_.extf_terms()) {
        if (!app || !app->flat_term() || !app->flat_term()->is_application()) continue;
        if (app->num_args() != 3) continue;
        std::string_view op = StringRewriter::canonical_op_name(app->func()->name());
        if (op != smtlib::STR_REPLACE_ALL) continue;
        has_any_replace_all = true;

        std::vector<Literal> cexp;
        Term* from_c = state_.explain_const_eqc(app->arg(1), cexp);
        if (!from_c) continue;
        Term* to_c = state_.explain_const_eqc(app->arg(2), cexp);
        if (!to_c) continue;

        UString ufrom = from_utf8(from_c->as_const()->raw_string());
        UString uto = from_utf8(to_c->as_const()->raw_string());
        if (ufrom.empty()) continue;

        // Sound non-shrinking empty-output propagation:
        // If |to| >= |from| >= 1, then replace_all(src, from, to) == "" implies src == "".
        if (uto.size() >= ufrom.size() && state_.is_equal_empty(app) &&
            !state_.is_equal_empty(app->arg(0))) {
            std::vector<Literal> eexp = cexp;
            state_.explain_empty(app, eexp);
            Term* emp = state_.mk_empty_string();
            if (state_.are_disequal(app->arg(0)->flat_term(), emp)) {
                state_.explain_diseq(app->arg(0)->flat_term(), emp, eexp);
                dedup_lits(eexp);
                return state_.emit_conflict(eexp);
            }
            LenBounds slb = state_.get_len_bounds(app->arg(0));
            if (slb.has_lb && slb.lb > BigInt(0)) {
                if (slb.len_arg && slb.len_arg != app->arg(0)) {
                    state_.explain_eq(app->arg(0), slb.len_arg, eexp);
                }
                append_lits(eexp, slb.lb_reasons);
                dedup_lits(eexp);
                return state_.emit_conflict(eexp);
            }
            dedup_lits(eexp);
            state_.emit_lemma(eexp, state_.th().mk_eq(app->arg(0)->flat_term(), emp),
                              /*is_split=*/false);
            if (state_.has_conflict()) return state_.take_conflict();
            if (state_.sent_lemma()) return nullptr;
        }

        if (ufrom.size() == uto.size()) {
            eq_edges.push_back(EqualLenEdge{app, app->arg(0), cexp});
        }
        if (ufrom.size() == 1) {
            ReplaceAllEdge edge;
            edge.app = app;
            edge.src = app->arg(0);
            edge.from_cp = ufrom[0];
            edge.to_str = std::move(uto);
            edge.is_char_map = (edge.to_str.size() == 1);
            edge.const_exp = std::move(cexp);
            by_rep[app->rep()].push_back(std::move(edge));
        }
    }

    if (!has_any_replace_all) return nullptr;

    // 1. Exact equal-length propagation across equal-length replace_all chains.
    if (!eq_edges.empty()) {
        if (Clause* c = check_equal_len_chains(eq_edges)) return c;
        if (state_.has_conflict()) return state_.take_conflict();
        if (state_.sent_lemma()) return nullptr;
    }

    if (by_rep.empty()) return nullptr;

    // 2. Exact positional CharSet pre-image propagation for constant-output 1-char chains (RNA).
    if (Clause* c = check_char_map_preimages(by_rep)) return c;
    if (state_.has_conflict()) return state_.take_conflict();
    if (state_.sent_lemma()) return nullptr;

    // 3. Position-wise str.at(chain(base), idx) projection for 1-char chains (transducer-plus).
    if (Clause* c = check_char_map_at_projections(by_rep)) return c;
    if (state_.has_conflict()) return state_.take_conflict();
    if (state_.sent_lemma()) return nullptr;

    // 4. Finite-alphabet homomorphism equality h_1(x) = h_2(x) (PCP-string & equivalence).
    if (Clause* c = check_homomorphism_equalities(by_rep)) return c;
    if (state_.has_conflict()) return state_.take_conflict();

    return nullptr;
}

Clause* MorphismSolver::check_equal_len_chains(const std::vector<EqualLenEdge>& eq_edges) {
    // Map each EQC to one outgoing equal-length replace_all parent edge for chain compression.
    std::unordered_map<CCTerm*, const EqualLenEdge*> by_out;
    by_out.reserve(eq_edges.size() * 2);
    for (const auto& e : eq_edges) {
        if (e.app->rep() != e.src->rep()) {
            by_out.try_emplace(e.app->rep(), &e);
        }
    }

    // For every EQC that has a registered length_term (or is at the top of an equal-length chain),
    // walk down to the first ancestor EQC that ALSO has a registered length_term and link them directly!
    for (const auto& [top_rep, first_edge] : by_out) {
        const EqcInfo* top_info = state_.get_eqc_info(top_rep);
        if (!top_info || !top_info->length_term || !top_info->length_arg) continue;

        std::vector<Literal> exp;
        CCTerm* cur_member = top_info->length_arg;
        CCTerm* cur_rep = top_rep;
        std::unordered_set<CCTerm*> vis;
        vis.insert(cur_rep);

        for (size_t steps = 0; steps < kMaxChainLen; ++steps) {
            auto it = by_out.find(cur_rep);
            if (it == by_out.end()) break;
            const EqualLenEdge* e = it->second;
            if (cur_member != e->app) {
                state_.explain_eq(cur_member, e->app, exp);
            }
            append_lits(exp, e->const_exp);
            cur_member = e->src;
            cur_rep = e->src->rep();
            if (!vis.insert(cur_rep).second) break;

            const EqcInfo* base_info = state_.get_eqc_info(cur_rep);
            if (base_info && base_info->length_term && base_info->length_arg) {
                if (state_.are_len_equal(top_info->length_arg, base_info->length_arg)) {
                    break;
                }
                if (cur_member != base_info->length_arg) {
                    state_.explain_eq(cur_member, base_info->length_arg, exp);
                }
                dedup_lits(exp);
                Term* eq_len = state_.th().mk_eq(top_info->length_term->flat_term(),
                                                 base_info->length_term->flat_term());
                if (state_.are_disequal(top_info->length_term, base_info->length_term)) {
                    state_.explain_diseq(top_info->length_term, base_info->length_term, exp);
                    dedup_lits(exp);
                    return state_.emit_conflict(exp);
                }
                state_.emit_lemma(exp, eq_len, /*is_split=*/false);
                if (state_.has_conflict()) return state_.take_conflict();
                break;
            }
        }
    }
    return nullptr;
}

Clause* MorphismSolver::check_char_map_preimages(
    const std::unordered_map<CCTerm*, std::vector<ReplaceAllEdge>>& by_rep) {
    // Find constant-valued EQCs with incoming 1-char replace_all edges.
    for (const auto& [top_rep, edges] : by_rep) {
        std::vector<Literal> base_const_exp;
        Term* top_const = state_.explain_const_eqc(top_rep, base_const_exp);
        if (!top_const) continue;

        UString W = from_utf8(top_const->as_const()->raw_string());
        if (W.size() > kMaxPreimageLen) continue;
        const size_t L = W.size();

        for (const ReplaceAllEdge& first_edge : edges) {
            if (!first_edge.is_char_map) continue;

            std::vector<CharSet> pos_cs(L);
            for (size_t i = 0; i < L; ++i) {
                pos_cs[i] = CharSet::singleton(W[i]);
            }

            std::vector<Literal> chain_exp = base_const_exp;
            CCTerm* cur_member = top_rep;
            CCTerm* cur_rep = top_rep;
            const ReplaceAllEdge* edge_ptr = &first_edge;
            std::unordered_set<CCTerm*> vis;
            vis.insert(top_rep);

            size_t steps = 0;
            while (edge_ptr && steps < kMaxChainLen) {
                if (cur_member != edge_ptr->app) {
                    state_.explain_eq(cur_member, edge_ptr->app, chain_exp);
                }
                append_lits(chain_exp, edge_ptr->const_exp);

                const uint32_t c_from = edge_ptr->from_cp;
                const uint32_t c_to = edge_ptr->to_str[0];
                if (c_from != c_to) {
                    const CharSet from_set = CharSet::singleton(c_from);
                    for (size_t i = 0; i < L; ++i) {
                        const bool has_to = pos_cs[i].contains(c_to);
                        if (pos_cs[i].contains(c_from) && !has_to) {
                            pos_cs[i] = pos_cs[i].diff(from_set);
                            if (pos_cs[i].empty()) {
                                dedup_lits(chain_exp);
                                return state_.emit_conflict(chain_exp);
                            }
                        } else if (has_to && !pos_cs[i].contains(c_from)) {
                            pos_cs[i] = pos_cs[i].unite(from_set);
                        }
                    }
                }

                cur_member = edge_ptr->src;
                cur_rep = edge_ptr->src->rep();
                ++steps;

                // If this intermediate EQC is already a concrete constant, validate immediately!
                std::vector<Literal> mid_cexp;
                if (Term* mid_c = state_.explain_const_eqc(cur_member, mid_cexp)) {
                    UString um = from_utf8(mid_c->as_const()->raw_string());
                    bool ok = (um.size() == L);
                    for (size_t i = 0; ok && i < L; ++i) {
                        if (!pos_cs[i].contains(um[i])) ok = false;
                    }
                    if (!ok) {
                        append_lits(chain_exp, mid_cexp);
                        dedup_lits(chain_exp);
                        return state_.emit_conflict(chain_exp);
                    }
                    break; // Already concrete & valid — stop walking.
                }

                if (!vis.insert(cur_rep).second) break;

                // Continue walking if cur_rep is itself defined by a 1-char replace_all.
                edge_ptr = nullptr;
                if (auto nit = by_rep.find(cur_rep); nit != by_rep.end()) {
                    for (const ReplaceAllEdge& ne : nit->second) {
                        if (ne.is_char_map && !vis.count(ne.src->rep())) {
                            edge_ptr = &ne;
                            break;
                        }
                    }
                }
            }

            if (steps == 0 || state_.get_const_eqc(cur_rep) != nullptr) continue;

            // Validate length bounds on root `cur_rep`.
            LenBounds lb = state_.get_len_bounds(cur_rep);
            if (lb.has_lb && lb.lb > BigInt(static_cast<uint64_t>(L))) {
                if (lb.len_arg && lb.len_arg != cur_member) {
                    state_.explain_eq(cur_member, lb.len_arg, chain_exp);
                }
                append_lits(chain_exp, lb.lb_reasons);
                dedup_lits(chain_exp);
                return state_.emit_conflict(chain_exp);
            }
            if (lb.has_ub && lb.ub < BigInt(static_cast<uint64_t>(L))) {
                if (lb.len_arg && lb.len_arg != cur_member) {
                    state_.explain_eq(cur_member, lb.len_arg, chain_exp);
                }
                append_lits(chain_exp, lb.ub_reasons);
                dedup_lits(chain_exp);
                return state_.emit_conflict(chain_exp);
            }

            // Collect active prefixof / suffixof / contains constraints on `cur_rep`.
            struct NeedleInfo {
                UString u;
                Literal lit;
                CCTerm* str_cc = nullptr;
                std::vector<Literal> cexp;
            };
            std::vector<NeedleInfo> pos_contains;
            std::vector<UString> neg_contains;

            for (const ActivePred& ap : state_.active_preds()) {
                if (!ap.term || !ap.cc_app || ap.cc_app->num_args() != 2) continue;
                std::string_view op = StringRewriter::canonical_op_name(ap.term->function()->name());

                if (op == smtlib::STR_CONTAINS && ap.cc_app->arg(0)->rep() == cur_rep) {
                    std::vector<Literal> nexp;
                    Term* nc = state_.explain_const_eqc(ap.cc_app->arg(1), nexp);
                    if (!nc) continue;
                    UString un = from_utf8(nc->as_const()->raw_string());
                    if (ap.polarity) {
                        pos_contains.push_back(NeedleInfo{std::move(un), ap.lit, ap.cc_app->arg(0), std::move(nexp)});
                    } else {
                        neg_contains.push_back(std::move(un));
                    }
                } else if (ap.polarity && op == smtlib::STR_PREFIXOF &&
                           ap.cc_app->arg(1)->rep() == cur_rep) {
                    std::vector<Literal> pexp;
                    Term* pc = state_.explain_const_eqc(ap.cc_app->arg(0), pexp);
                    if (!pc) continue;
                    UString up = from_utf8(pc->as_const()->raw_string());
                    if (up.size() > L) {
                        chain_exp.push_back(ap.lit);
                        append_lits(chain_exp, pexp);
                        if (ap.cc_app->arg(1) != cur_member) {
                            state_.explain_eq(cur_member, ap.cc_app->arg(1), chain_exp);
                        }
                        dedup_lits(chain_exp);
                        return state_.emit_conflict(chain_exp);
                    }
                    for (size_t i = 0; i < up.size(); ++i) {
                        if (!pos_cs[i].contains(up[i])) {
                            chain_exp.push_back(ap.lit);
                            append_lits(chain_exp, pexp);
                            if (ap.cc_app->arg(1) != cur_member) {
                                state_.explain_eq(cur_member, ap.cc_app->arg(1), chain_exp);
                            }
                            dedup_lits(chain_exp);
                            return state_.emit_conflict(chain_exp);
                        }
                        pos_cs[i] = CharSet::singleton(up[i]);
                    }
                    chain_exp.push_back(ap.lit);
                    append_lits(chain_exp, pexp);
                    if (ap.cc_app->arg(1) != cur_member) {
                        state_.explain_eq(cur_member, ap.cc_app->arg(1), chain_exp);
                    }
                } else if (ap.polarity && op == smtlib::STR_SUFFIXOF &&
                           ap.cc_app->arg(1)->rep() == cur_rep) {
                    std::vector<Literal> sexp;
                    Term* sc = state_.explain_const_eqc(ap.cc_app->arg(0), sexp);
                    if (!sc) continue;
                    UString us = from_utf8(sc->as_const()->raw_string());
                    if (us.size() > L) {
                        chain_exp.push_back(ap.lit);
                        append_lits(chain_exp, sexp);
                        if (ap.cc_app->arg(1) != cur_member) {
                            state_.explain_eq(cur_member, ap.cc_app->arg(1), chain_exp);
                        }
                        dedup_lits(chain_exp);
                        return state_.emit_conflict(chain_exp);
                    }
                    const size_t off = L - us.size();
                    for (size_t i = 0; i < us.size(); ++i) {
                        if (!pos_cs[off + i].contains(us[i])) {
                            chain_exp.push_back(ap.lit);
                            append_lits(chain_exp, sexp);
                            if (ap.cc_app->arg(1) != cur_member) {
                                state_.explain_eq(cur_member, ap.cc_app->arg(1), chain_exp);
                            }
                            dedup_lits(chain_exp);
                            return state_.emit_conflict(chain_exp);
                        }
                        pos_cs[off + i] = CharSet::singleton(us[i]);
                    }
                    chain_exp.push_back(ap.lit);
                    append_lits(chain_exp, sexp);
                    if (ap.cc_app->arg(1) != cur_member) {
                        state_.explain_eq(cur_member, ap.cc_app->arg(1), chain_exp);
                    }
                }
            }

            // Check every positive str.contains(root, needle) via exact O(L * |needle|) window match.
            std::vector<size_t> first_needle_offsets;
            for (size_t ni = 0; ni < pos_contains.size(); ++ni) {
                const auto& nd = pos_contains[ni];
                const size_t nlen = nd.u.size();
                bool found_any = false;
                if (nlen == 0) {
                    found_any = true;
                    if (ni == 0) first_needle_offsets.push_back(0);
                } else if (nlen <= L) {
                    for (size_t pos = 0; pos + nlen <= L; ++pos) {
                        bool ok = true;
                        for (size_t j = 0; j < nlen; ++j) {
                            if (!pos_cs[pos + j].contains(nd.u[j])) {
                                ok = false;
                                break;
                            }
                        }
                        if (ok) {
                            found_any = true;
                            if (ni == 0) {
                                first_needle_offsets.push_back(pos);
                            } else {
                                break;
                            }
                        }
                    }
                }
                if (!found_any) {
                    std::vector<Literal> cfl = chain_exp;
                    cfl.push_back(nd.lit);
                    append_lits(cfl, nd.cexp);
                    if (nd.str_cc && nd.str_cc != cur_member) {
                        state_.explain_eq(cur_member, nd.str_cc, cfl);
                    }
                    dedup_lits(cfl);
                    return state_.emit_conflict(cfl);
                }
            }

            // Synthesize a valid concrete witness U of length L matching pos_cs + all contains.
            auto check_witness = [&](const UString& cand) -> bool {
                for (const auto& nd : pos_contains) {
                    if (!cand.contains(nd.u)) return false;
                }
                for (const auto& ng : neg_contains) {
                    if (cand.contains(ng)) return false;
                }
                return true;
            };

            std::vector<uint32_t> base_word(L);
            for (size_t i = 0; i < L; ++i) {
                base_word[i] = pick_nice_char(pos_cs[i]);
            }

            std::optional<UString> witness;
            if (!pos_contains.empty()) {
                const UString& primary = pos_contains[0].u;
                for (size_t pos : first_needle_offsets) {
                    std::vector<uint32_t> w = base_word;
                    for (size_t j = 0; j < primary.size(); ++j) {
                        w[pos + j] = primary[j];
                    }
                    UString cand(std::move(w));
                    if (check_witness(cand)) {
                        witness = std::move(cand);
                        break;
                    }
                }
            } else {
                UString cand(base_word);
                if (check_witness(cand)) {
                    witness = std::move(cand);
                }
            }

            if (witness.has_value()) {
                if (emit_tautology_witness(cur_member->flat_term(), *witness)) {
                    return nullptr;
                }
            }
        }
    }
    return nullptr;
}

Clause* MorphismSolver::check_char_map_at_projections(
    const std::unordered_map<CCTerm*, std::vector<ReplaceAllEdge>>& by_rep) {
    // Collect all active str.at(s, idx) applications indexed by s->rep().
    std::unordered_map<CCTerm*, std::vector<CCAppTerm*>> at_by_str;
    for (CCAppTerm* app : state_.extf_terms()) {
        if (!app || app->num_args() != 2) continue;
        if (StringRewriter::canonical_op_name(app->func()->name()) != smtlib::STR_AT) continue;
        at_by_str[app->arg(0)->rep()].push_back(app);
    }
    if (at_by_str.empty()) return nullptr;

    // For each str.at(s_top, i_top) whose s_top->rep() sits on top of a 1-char replace_all chain,
    // compose the chain to every ancestor EQC that also has a str.at(_, i_base) with equal index.
    for (const auto& [top_rep, top_ats] : at_by_str) {
        if (by_rep.find(top_rep) == by_rep.end()) continue;

        // Walk down the unique/first 1-char replace_all chain from top_rep.
        struct StepRec {
            const ReplaceAllEdge* edge = nullptr;
            CCTerm* prev_member = nullptr;
        };
        std::vector<StepRec> chain;
        std::unordered_set<CCTerm*> vis;
        vis.insert(top_rep);

        CCTerm* cur_rep = top_rep;
        CCTerm* cur_member = top_ats[0]->arg(0);
        for (size_t depth = 0; depth < kMaxChainLen; ++depth) {
            auto it = by_rep.find(cur_rep);
            if (it == by_rep.end()) break;
            const ReplaceAllEdge* picked = nullptr;
            for (const ReplaceAllEdge& e : it->second) {
                if (e.is_char_map && !vis.count(e.src->rep())) {
                    picked = &e;
                    break;
                }
            }
            if (!picked) break;
            chain.push_back(StepRec{picked, cur_member});
            cur_member = picked->src;
            cur_rep = picked->src->rep();
            vis.insert(cur_rep);

            auto bit = at_by_str.find(cur_rep);
            if (bit == at_by_str.end()) continue;

            // Compose character map from base (cur_rep) up to top_rep.
            std::unordered_map<uint32_t, uint32_t> cmap;
            for (size_t k = chain.size(); k-- > 0;) {
                const uint32_t cf = chain[k].edge->from_cp;
                const uint32_t ct = chain[k].edge->to_str[0];
                if (cf == ct) continue;
                for (auto& [src_c, dst_c] : cmap) {
                    if (dst_c == cf) dst_c = ct;
                }
                cmap.try_emplace(cf, ct);
            }
            auto apply_cmap = [&](uint32_t ch) -> uint32_t {
                auto ci = cmap.find(ch);
                return (ci != cmap.end()) ? ci->second : ch;
            };

            for (CCAppTerm* at_top : top_ats) {
                for (CCAppTerm* at_base : bit->second) {
                    if (at_top->arg(1)->rep() != at_base->arg(1)->rep()) continue;

                    // Case A: at_base resolves to a concrete constant ("" or 1-char).
                    std::vector<Literal> b_exp;
                    if (Term* bc = state_.explain_const_eqc(at_base, b_exp)) {
                        UString ub = from_utf8(bc->as_const()->raw_string());
                        if (ub.size() > 1) continue;
                        UString mapped = ub.empty() ? UString{} : UString::from_char(apply_cmap(ub[0]));
                        Term* mapped_t = state_.mk_string_const_utf8(to_utf8(mapped));

                        if (!state_.are_equal(at_top->flat_term(), mapped_t)) {
                            std::vector<Literal> exp = b_exp;
                            if (at_top->arg(0) != chain[0].edge->app) {
                                state_.explain_eq(at_top->arg(0), chain[0].edge->app, exp);
                            }
                            for (size_t k = 0; k < chain.size(); ++k) {
                                if (k > 0 && chain[k - 1].edge->src != chain[k].edge->app) {
                                    state_.explain_eq(chain[k - 1].edge->src, chain[k].edge->app, exp);
                                }
                                append_lits(exp, chain[k].edge->const_exp);
                            }
                            if (chain.back().edge->src != at_base->arg(0)) {
                                state_.explain_eq(chain.back().edge->src, at_base->arg(0), exp);
                            }
                            if (at_top->arg(1) != at_base->arg(1)) {
                                state_.explain_eq(at_top->arg(1), at_base->arg(1), exp);
                            }
                            dedup_lits(exp);

                            if (state_.are_disequal(at_top->flat_term(), mapped_t)) {
                                state_.explain_diseq(at_top->flat_term(), mapped_t, exp);
                                dedup_lits(exp);
                                return state_.emit_conflict(exp);
                            }
                            std::vector<Literal> t_cexp;
                            if (Term* tc = state_.explain_const_eqc(at_top, t_cexp)) {
                                if (tc->as_const()->raw_string() != mapped_t->as_const()->raw_string()) {
                                    append_lits(exp, t_cexp);
                                    dedup_lits(exp);
                                    return state_.emit_conflict(exp);
                                }
                            }
                            state_.emit_lemma(exp, state_.th().mk_eq(at_top->flat_term(), mapped_t),
                                              /*is_split=*/false);
                            if (state_.has_conflict()) return state_.take_conflict();
                            if (state_.sent_lemma()) return nullptr;
                        }

                        // If at_base == 1-char constant `ub` and `at_top == mapped` already holds
                        // (e.g. SAT branch of transducer-plus Duality), try a 1-char tautology witness
                        // `base = ub` whenever `base` isn't forced longer than 1!
                        if (ub.size() == 1 && !state_.get_const_eqc(cur_rep)) {
                            LenBounds blb = state_.get_len_bounds(cur_rep);
                            if (!blb.has_lb || blb.lb <= BigInt(1)) {
                                if (emit_tautology_witness(at_base->arg(0)->flat_term(), ub)) {
                                    return nullptr;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    return nullptr;
}

bool MorphismSolver::extract_finite_alphabet(CCTerm* root_rep,
                                             std::vector<uint32_t>& out_syms,
                                             bool& out_nonempty,
                                             CCTerm*& out_str_term,
                                             Literal& out_mem_lit) const {
    const EqcInfo* info = state_.get_eqc_info(root_rep);
    if (!info) return false;

    for (const ActiveMembership& m : info->memberships) {
        if (!m.polarity || !m.re_term || !m.str_term) continue;
        Term* r = m.re_term;
        while (r && r->is_annotated()) r = r->as_annot()->subterm();
        if (!r || !r->is_application() || !r->as_app()->function()->is_intern()) continue;
        const auto* app = r->as_app();
        std::string_view fn = StringRewriter::canonical_op_name(app->function()->name());

        bool nonempty = false;
        std::vector<uint32_t> syms;
        if (fn == smtlib::RE_PLUS && app->num_params() == 1) {
            nonempty = true;
            if (!extract_char_union(app->param(0), syms) || syms.empty()) continue;
        } else if (fn == smtlib::RE_STAR && app->num_params() == 1) {
            nonempty = false;
            if (!extract_char_union(app->param(0), syms) || syms.empty()) continue;
        } else if (fn == smtlib::RE_CONCAT && app->num_params() >= 2) {
            // StringRewriter rewrites (re.+ C) into (re.++ C (re.* C))!
            // Recognize any concat of one or more copies of char-set C and one (re.* C).
            bool saw_star = false;
            bool ok = true;
            std::vector<uint32_t> base_syms;
            for (Term* part : app->parameters()) {
                Term* p = part;
                while (p && p->is_annotated()) p = p->as_annot()->subterm();
                std::vector<uint32_t> cur_syms;
                if (p && p->is_application() && p->as_app()->function()->is_intern() &&
                    StringRewriter::canonical_op_name(p->as_app()->function()->name()) == smtlib::RE_STAR &&
                    p->as_app()->num_params() == 1) {
                    if (saw_star) { ok = false; break; }
                    saw_star = true;
                    if (!extract_char_union(p->as_app()->param(0), cur_syms) || cur_syms.empty()) {
                        ok = false;
                        break;
                    }
                } else {
                    nonempty = true;
                    if (!extract_char_union(p, cur_syms) || cur_syms.empty()) {
                        ok = false;
                        break;
                    }
                }
                std::sort(cur_syms.begin(), cur_syms.end());
                cur_syms.erase(std::unique(cur_syms.begin(), cur_syms.end()), cur_syms.end());
                if (base_syms.empty()) {
                    base_syms = std::move(cur_syms);
                } else if (base_syms != cur_syms) {
                    ok = false;
                    break;
                }
            }
            if (!ok || !saw_star || base_syms.empty()) continue;
            // For k >= 2 copies of C plus C*, require exact min_len == 1 (only (re.+ C) == C ++ C*).
            if (app->num_params() != 2) continue;
            syms = std::move(base_syms);
        } else {
            continue;
        }
        std::sort(syms.begin(), syms.end());
        syms.erase(std::unique(syms.begin(), syms.end()), syms.end());

        out_syms = std::move(syms);
        out_nonempty = nonempty;
        out_str_term = m.str_term;
        out_mem_lit = m.lit;
        return true;
    }
    return false;
}

MorphismSolver::PcpResult MorphismSolver::solve_homomorphism_eq(
    const std::vector<PcpTile>& tiles_in, bool nonempty) {
    if (!nonempty) {
        return {PcpStatus::Sat, UString{}};
    }
    if (tiles_in.empty()) {
        return {PcpStatus::Unsat, {}};
    }

    // Check immediate single-tile solution `u_i == v_i`.
    for (const auto& t : tiles_in) {
        if (t.top == t.bot) {
            return {PcpStatus::Sat, UString::from_char(t.sym)};
        }
    }

    // Exact iterative tile elimination (length & Parikh letter-count dominance):
    // If for some character `ch` (or total length), every active tile satisfies
    // diff(top, bot) >= 0, then no tile with diff(top, bot) > 0 can ever appear in a solution!
    std::vector<PcpTile> tiles = tiles_in;
    bool pruned = true;
    while (pruned && !tiles.empty()) {
        pruned = false;
        // 1. Length dominance
        bool all_ge = true, all_le = true;
        for (const auto& t : tiles) {
            if (t.top.size() < t.bot.size()) all_ge = false;
            if (t.top.size() > t.bot.size()) all_le = false;
        }
        if (all_ge || all_le) {
            std::vector<PcpTile> kept;
            for (const auto& t : tiles) {
                if (t.top.size() == t.bot.size()) kept.push_back(t);
            }
            if (kept.size() < tiles.size()) {
                tiles = std::move(kept);
                pruned = true;
                continue;
            }
        }
        // 2. Per-character Parikh dominance
        std::unordered_set<uint32_t> chars;
        for (const auto& t : tiles) {
            for (uint32_t cp : t.top) chars.insert(cp);
            for (uint32_t cp : t.bot) chars.insert(cp);
        }
        for (uint32_t ch : chars) {
            bool c_ge = true, c_le = true;
            std::vector<int64_t> diffs(tiles.size(), 0);
            for (size_t i = 0; i < tiles.size(); ++i) {
                int64_t d = 0;
                for (uint32_t cp : tiles[i].top) if (cp == ch) ++d;
                for (uint32_t cp : tiles[i].bot) if (cp == ch) --d;
                diffs[i] = d;
                if (d < 0) c_ge = false;
                if (d > 0) c_le = false;
            }
            if (c_ge || c_le) {
                std::vector<PcpTile> kept;
                for (size_t i = 0; i < tiles.size(); ++i) {
                    if (diffs[i] == 0) kept.push_back(tiles[i]);
                }
                if (kept.size() < tiles.size()) {
                    tiles = std::move(kept);
                    pruned = true;
                    break;
                }
            }
        }
    }
    if (tiles.empty()) {
        return {PcpStatus::Unsat, {}};
    }

    // Quick start-tile and end-tile existence checks (100% sound!).
    auto has_start = [&]() -> bool {
        for (const auto& t : tiles) {
            const size_t m = std::min(t.top.size(), t.bot.size());
            bool ok = true;
            for (size_t i = 0; i < m; ++i) {
                if (t.top[i] != t.bot[i]) { ok = false; break; }
            }
            if (ok) return true;
        }
        return false;
    };
    auto has_end = [&]() -> bool {
        for (const auto& t : tiles) {
            const size_t m = std::min(t.top.size(), t.bot.size());
            bool ok = true;
            for (size_t k = 1; k <= m; ++k) {
                if (t.top[t.top.size() - k] != t.bot[t.bot.size() - k]) { ok = false; break; }
            }
            if (ok) return true;
        }
        return false;
    };
    if (!has_start() || !has_end()) {
        return {PcpStatus::Unsat, {}};
    }

    // ------------------------------------------------------------------------
    // Sound Abstract Interpretation UNSAT Refuter (Binary-Codomain K-Prefix +
    // (M-1)-Suffix + M-gram Tail Bitmask, forward & reversed).
    //
    // Over-approximates every reachable PCP remainder `rem`:
    //   - Exact state when |rem| <= K: (side, rem, suf=0, gmask=0).
    //   - Abstract state when |rem| > K: (side, rem[0..K-1], rem[|rem|-S..|rem|-1], gmask)
    //     where S = M - 1 and `gmask` contains every M-gram in rem[K-S..|rem|-1].
    // If no concrete match is reachable in this finite over-approximation, then
    // the homomorphism equality is 100% mathematically UNSAT.
    // ------------------------------------------------------------------------
    auto check_pcp_gram_unsat = [&](uint32_t K, uint32_t M, bool reverse, size_t state_limit) -> bool {
        if (M < 2 || M > 5 || K > 12 || K < M - 1) return false;
        const uint32_t S = M - 1;
        const uint32_t s_mask = (1u << S) - 1u;
        const uint32_t m_mask = (1u << M) - 1u;

        // Collect output alphabet; applies to any 2-symbol (binary) codomain.
        uint32_t cp0 = 0, cp1 = 0;
        int alpha_sz = 0;
        size_t max_tile_len = 0;
        for (const auto& t : tiles) {
            max_tile_len = std::max(max_tile_len, std::max(t.top.size(), t.bot.size()));
            for (const UString* s : {&t.top, &t.bot}) {
                for (uint32_t cp : *s) {
                    if (alpha_sz == 0) { cp0 = cp; alpha_sz = 1; }
                    else if (cp != cp0) {
                        if (alpha_sz == 1) { cp1 = cp; alpha_sz = 2; }
                        else if (cp != cp1) return false;
                    }
                }
            }
        }
        if (alpha_sz != 2 || max_tile_len > K) return false;

        struct BinStr { uint32_t bits = 0; uint8_t len = 0; };
        auto encode = [&](const UString& u) -> BinStr {
            uint32_t b = 0;
            if (!reverse) {
                for (size_t i = 0; i < u.size(); ++i) b = (b << 1) | (u[i] == cp1 ? 1u : 0u);
            } else {
                for (size_t i = u.size(); i-- > 0;) b = (b << 1) | (u[i] == cp1 ? 1u : 0u);
            }
            return BinStr{b, static_cast<uint8_t>(u.size())};
        };
        std::vector<std::pair<BinStr, BinStr>> btiles;
        btiles.reserve(tiles.size());
        for (const auto& t : tiles) {
            btiles.emplace_back(encode(t.top), encode(t.bot));
        }

        auto calc_grams = [&](uint32_t bits, uint32_t len) noexcept -> uint32_t {
            if (len < M) return 0u;
            uint32_t mask = 0u;
            for (uint32_t i = 0; i <= len - M; ++i) {
                uint32_t val = (bits >> (len - M - i)) & m_mask;
                mask |= (1u << val);
            }
            return mask;
        };

        auto pack = [](uint8_t side, uint32_t pref_bits, uint32_t pref_len,
                       uint32_t suf_bits, uint32_t gmask) noexcept -> uint64_t {
            return (static_cast<uint64_t>(gmask) << 21) |
                   (static_cast<uint64_t>(suf_bits) << 17) |
                   (static_cast<uint64_t>(pref_bits) << 5) |
                   (static_cast<uint64_t>(pref_len) << 1) |
                   static_cast<uint64_t>(side & 1u);
        };

        auto make_state = [&](uint8_t side, uint32_t bits, uint32_t len) noexcept -> uint64_t {
            if (len <= K) {
                return pack(side, bits, len, 0u, 0u);
            }
            uint32_t pref = bits >> (len - K);
            uint32_t suf = bits & s_mask;
            uint32_t tail_len = len - (K - S);
            uint32_t tail_bits = bits & ((1u << tail_len) - 1u);
            uint32_t gm = calc_grams(tail_bits, tail_len);
            return pack(side, pref, K, suf, gm);
        };

        std::unordered_set<uint64_t> vis;
        vis.reserve(4096);
        std::deque<uint64_t> q;

        auto push_state = [&](uint64_t st) {
            if (vis.insert(st).second) q.push_back(st);
        };

        for (const auto& [u, v] : btiles) {
            const uint32_t m = std::min<uint32_t>(u.len, v.len);
            if (m > 0 && (u.bits >> (u.len - m)) != (v.bits >> (v.len - m))) continue;
            if (u.len == v.len) return false;
            if (u.len > v.len) {
                uint32_t d = u.len - v.len;
                push_state(make_state(0u, u.bits & ((1u << d) - 1u), d));
            } else {
                uint32_t d = v.len - u.len;
                push_state(make_state(1u, v.bits & ((1u << d) - 1u), d));
            }
        }

        std::vector<std::pair<uint32_t, uint32_t>> frontier, next_frontier;
        frontier.reserve(64);
        next_frontier.reserve(64);

        while (!q.empty()) {
            if (vis.size() > state_limit) return false;
            uint64_t cur = q.front();
            q.pop_front();

            const uint8_t side = static_cast<uint8_t>(cur & 1u);
            const uint32_t pref_len = static_cast<uint32_t>((cur >> 1) & 0xFu);
            const uint32_t pref = static_cast<uint32_t>((cur >> 5) & 0xFFFu);
            const uint32_t suf = static_cast<uint32_t>((cur >> 17) & 0xFu);
            const uint32_t gmask = static_cast<uint32_t>((cur >> 21) & 0xFFFFFFFFu);

            for (const auto& [u, v] : btiles) {
                if (gmask == 0u) {
                    const uint32_t top_len = (side == 0u ? pref_len : 0u) + u.len;
                    const uint32_t bot_len = (side == 1u ? pref_len : 0u) + v.len;
                    const uint32_t top_bits = (side == 0u) ? ((pref << u.len) | u.bits) : u.bits;
                    const uint32_t bot_bits = (side == 1u) ? ((pref << v.len) | v.bits) : v.bits;
                    const uint32_t m = std::min(top_len, bot_len);
                    if (m > 0 && (top_bits >> (top_len - m)) != (bot_bits >> (bot_len - m))) continue;
                    if (top_len == bot_len) return false;
                    if (top_len > bot_len) {
                        uint32_t d = top_len - bot_len;
                        push_state(make_state(0u, top_bits & ((1u << d) - 1u), d));
                    } else {
                        uint32_t d = bot_len - top_len;
                        push_state(make_state(1u, bot_bits & ((1u << d) - 1u), d));
                    }
                } else {
                    const BinStr& other = (side == 0u) ? v : u;
                    const BinStr& own = (side == 0u) ? u : v;
                    if (other.len > 0 && (pref >> (K - other.len)) != other.bits) continue;

                    const uint32_t suf_own_len = S + own.len;
                    const uint32_t suf_own_bits = (suf << own.len) | own.bits;
                    const uint32_t new_suf = suf_own_bits & s_mask;
                    const uint32_t new_gmask = gmask | calc_grams(suf_own_bits, suf_own_len);

                    if (other.len == 0) {
                        push_state(pack(side, pref, K, new_suf, new_gmask));
                        continue;
                    }

                    const uint32_t rem_pref_len = K - other.len;
                    const uint32_t rem_pref =
                        (rem_pref_len == 0) ? 0u : (pref & ((1u << rem_pref_len) - 1u));
                    const uint32_t need = other.len;

                    frontier.clear();
                    frontier.emplace_back(pref & s_mask, 0u);
                    for (uint32_t t = 1; t <= need; ++t) {
                        next_frontier.clear();
                        for (const auto& [c, w] : frontier) {
                            for (uint32_t b = 0; b <= 1; ++b) {
                                if ((gmask >> ((c << 1) | b)) & 1u) {
                                    uint32_t nc = ((c << 1) | b) & s_mask;
                                    uint32_t nw = (w << 1) | b;
                                    next_frontier.emplace_back(nc, nw);
                                    if (nc == suf) {
                                        uint32_t full_len = rem_pref_len + t + own.len;
                                        uint32_t full_bits =
                                            (((rem_pref << t) | nw) << own.len) | own.bits;
                                        push_state(make_state(side, full_bits, full_len));
                                    }
                                }
                            }
                        }
                        frontier.swap(next_frontier);
                        if (frontier.empty()) break;
                    }
                    for (const auto& [c, w] : frontier) {
                        uint32_t new_pref = (rem_pref << need) | w;
                        push_state(pack(side, new_pref, K, new_suf, new_gmask));
                    }
                }
            }
        }
        return true;
    };

    // Run 2-tier abstract UNSAT refutation (fast M=4 then sharper M=5, both directions).
    {
        uint32_t max_len = 0;
        for (const auto& t : tiles) {
            max_len = std::max<uint32_t>(max_len, static_cast<uint32_t>(std::max(t.top.size(), t.bot.size())));
        }
        if (max_len <= 10) {
            const uint32_t k4 = std::max<uint32_t>(6u, max_len);
            if (check_pcp_gram_unsat(k4, 4u, false, 45000) ||
                check_pcp_gram_unsat(k4, 4u, true, 45000)) {
                return {PcpStatus::Unsat, {}};
            }
            const uint32_t k5 = std::max<uint32_t>(8u, max_len);
            if (check_pcp_gram_unsat(k5, 5u, false, 120000) ||
                check_pcp_gram_unsat(k5, 5u, true, 120000)) {
                return {PcpStatus::Unsat, {}};
            }
        }
    }

    auto verify_witness = [&](const std::vector<uint32_t>& seq) -> std::optional<UString> {
        if (seq.empty()) return std::nullopt;
        std::vector<uint32_t> top_all, bot_all;
        for (uint32_t ti : seq) {
            for (uint32_t cp : tiles[ti].top) top_all.push_back(cp);
            for (uint32_t cp : tiles[ti].bot) bot_all.push_back(cp);
        }
        if (top_all != bot_all) return std::nullopt;
        std::vector<uint32_t> syms;
        syms.reserve(seq.size());
        for (uint32_t ti : seq) syms.push_back(tiles[ti].sym);
        return UString(std::move(syms));
    };

    // ------------------------------------------------------------------------
    // Phase 0: Exact Backward BFS (prepending tiles from the right end).
    // ------------------------------------------------------------------------
    std::vector<PcpNode> bwd_nodes;
    bwd_nodes.reserve(4096);
    std::unordered_map<PcpStateKey, int32_t, PcpStateKeyHash> bwd_map;
    bwd_map.reserve(4096);
    std::deque<int32_t> bwd_q;

    const std::vector<uint32_t> empty_rem;
    for (size_t i = 0; i < tiles.size(); ++i) {
        uint8_t nside = 0;
        std::vector<uint32_t> nrem;
        bool matched = false;
        if (!step_pcp_backward(0, empty_rem, tiles[i].top, tiles[i].bot, nside, nrem, matched)) {
            continue;
        }
        if (matched) {
            if (auto w = verify_witness({static_cast<uint32_t>(i)})) {
                return {PcpStatus::Sat, std::move(*w)};
            }
        }
        PcpStateKey key{nside, nrem};
        if (bwd_map.find(key) == bwd_map.end()) {
            int32_t idx = static_cast<int32_t>(bwd_nodes.size());
            bwd_nodes.push_back(PcpNode{-1, static_cast<uint16_t>(i), 1, nside, std::move(nrem)});
            bwd_map.emplace(std::move(key), idx);
            bwd_q.push_back(idx);
        }
    }

    auto reconstruct_bwd = [&](int32_t bidx, std::vector<uint32_t>& out_seq) {
        // In backward tree, parent is to the RIGHT (closer to the end of the string),
        // so walking bidx -> parent yields tiles from left to right!
        int32_t cur = bidx;
        while (cur >= 0) {
            out_seq.push_back(bwd_nodes[cur].tile_idx);
            cur = bwd_nodes[cur].parent;
        }
    };

    bool bwd_budget_hit = false;
    while (!bwd_q.empty()) {
        int32_t cur_idx = bwd_q.front();
        bwd_q.pop_front();
        const uint8_t cside = bwd_nodes[cur_idx].side;
        const uint16_t cdepth = bwd_nodes[cur_idx].depth;
        const std::vector<uint32_t> crem = bwd_nodes[cur_idx].rem;

        for (size_t i = 0; i < tiles.size(); ++i) {
            uint8_t nside = 0;
            std::vector<uint32_t> nrem;
            bool matched = false;
            if (!step_pcp_backward(cside, crem, tiles[i].top, tiles[i].bot, nside, nrem, matched)) {
                continue;
            }
            if (matched) {
                std::vector<uint32_t> seq;
                seq.push_back(static_cast<uint32_t>(i));
                reconstruct_bwd(cur_idx, seq);
                if (auto w = verify_witness(seq)) {
                    return {PcpStatus::Sat, std::move(*w)};
                }
            }
            if (bwd_nodes.size() >= kMaxPcpBwdStates) {
                bwd_budget_hit = true;
                break;
            }
            PcpStateKey key{nside, nrem};
            if (bwd_map.find(key) == bwd_map.end()) {
                int32_t nidx = static_cast<int32_t>(bwd_nodes.size());
                bwd_nodes.push_back(PcpNode{cur_idx, static_cast<uint16_t>(i),
                                            static_cast<uint16_t>(cdepth + 1), nside, std::move(nrem)});
                bwd_map.emplace(std::move(key), nidx);
                bwd_q.push_back(nidx);
            }
        }
        if (bwd_budget_hit) break;
    }

    if (!bwd_budget_hit) {
        // Exhausted ALL reachable backward states with zero matches -> 100% proven UNSAT!
        return {PcpStatus::Unsat, {}};
    }

    // ------------------------------------------------------------------------
    // Phase 1: Exact Forward BFS with Meet-in-the-Middle against `bwd_map`.
    // ------------------------------------------------------------------------
    std::vector<PcpNode> fwd_nodes;
    fwd_nodes.reserve(4096);
    std::unordered_map<PcpStateKey, int32_t, PcpStateKeyHash> fwd_map;
    fwd_map.reserve(4096);
    std::deque<int32_t> fwd_q;

    auto reconstruct_fwd = [&](int32_t fidx, std::vector<uint32_t>& out_seq) {
        std::vector<uint32_t> rev;
        int32_t cur = fidx;
        while (cur >= 0) {
            rev.push_back(fwd_nodes[cur].tile_idx);
            cur = fwd_nodes[cur].parent;
        }
        for (size_t k = rev.size(); k-- > 0;) out_seq.push_back(rev[k]);
    };

    auto check_meet = [&](int32_t parent_idx, uint16_t tile_i,
                          uint8_t nside, const std::vector<uint32_t>& nrem) -> std::optional<UString> {
        // Forward (nside, nrem) joins with Backward (1 - nside, nrem)!
        PcpStateKey mkey{static_cast<uint8_t>(1u - nside), nrem};
        auto mit = bwd_map.find(mkey);
        if (mit == bwd_map.end()) return std::nullopt;
        std::vector<uint32_t> seq;
        if (parent_idx >= 0) reconstruct_fwd(parent_idx, seq);
        seq.push_back(tile_i);
        reconstruct_bwd(mit->second, seq);
        return verify_witness(seq);
    };

    for (size_t i = 0; i < tiles.size(); ++i) {
        uint8_t nside = 0;
        std::vector<uint32_t> nrem;
        bool matched = false;
        if (!step_pcp_forward(0, empty_rem, tiles[i].top, tiles[i].bot, nside, nrem, matched)) {
            continue;
        }
        if (matched) {
            if (auto w = verify_witness({static_cast<uint32_t>(i)})) {
                return {PcpStatus::Sat, std::move(*w)};
            }
        }
        if (auto w = check_meet(-1, static_cast<uint16_t>(i), nside, nrem)) {
            return {PcpStatus::Sat, std::move(*w)};
        }
        PcpStateKey key{nside, nrem};
        if (fwd_map.find(key) == fwd_map.end()) {
            int32_t idx = static_cast<int32_t>(fwd_nodes.size());
            fwd_nodes.push_back(PcpNode{-1, static_cast<uint16_t>(i), 1, nside, std::move(nrem)});
            fwd_map.emplace(std::move(key), idx);
            fwd_q.push_back(idx);
        }
    }

    bool fwd_budget_hit = false;
    while (!fwd_q.empty()) {
        int32_t cur_idx = fwd_q.front();
        fwd_q.pop_front();
        const uint8_t cside = fwd_nodes[cur_idx].side;
        const uint16_t cdepth = fwd_nodes[cur_idx].depth;
        const std::vector<uint32_t> crem = fwd_nodes[cur_idx].rem;

        for (size_t i = 0; i < tiles.size(); ++i) {
            uint8_t nside = 0;
            std::vector<uint32_t> nrem;
            bool matched = false;
            if (!step_pcp_forward(cside, crem, tiles[i].top, tiles[i].bot, nside, nrem, matched)) {
                continue;
            }
            if (matched) {
                std::vector<uint32_t> seq;
                reconstruct_fwd(cur_idx, seq);
                seq.push_back(static_cast<uint32_t>(i));
                if (auto w = verify_witness(seq)) {
                    return {PcpStatus::Sat, std::move(*w)};
                }
            }
            if (auto w = check_meet(cur_idx, static_cast<uint16_t>(i), nside, nrem)) {
                return {PcpStatus::Sat, std::move(*w)};
            }
            if (fwd_nodes.size() >= kMaxPcpFwdBfsStates) {
                fwd_budget_hit = true;
                break;
            }
            PcpStateKey key{nside, nrem};
            if (fwd_map.find(key) == fwd_map.end()) {
                int32_t nidx = static_cast<int32_t>(fwd_nodes.size());
                fwd_nodes.push_back(PcpNode{cur_idx, static_cast<uint16_t>(i),
                                            static_cast<uint16_t>(cdepth + 1), nside, std::move(nrem)});
                fwd_map.emplace(std::move(key), nidx);
                fwd_q.push_back(nidx);
            }
        }
        if (fwd_budget_hit) break;
    }

    if (!fwd_budget_hit) {
        // Exhausted ALL reachable forward states -> 100% proven UNSAT!
        return {PcpStatus::Unsat, {}};
    }

    // ------------------------------------------------------------------------
    // Phase 2: Best-First A* Search (SAT-only, prioritizes short remainders).
    // Seed from the remaining frontier of Phase 1!
    // ------------------------------------------------------------------------
    using PqItem = std::pair<uint32_t, int32_t>; // (score, fwd_node_idx)
    std::priority_queue<PqItem, std::vector<PqItem>, std::greater<PqItem>> pq;
    while (!fwd_q.empty()) {
        int32_t idx = fwd_q.front();
        fwd_q.pop_front();
        if (fwd_nodes[idx].rem.size() <= kMaxPcpAstarRemLen) {
            uint32_t score = static_cast<uint32_t>(fwd_nodes[idx].rem.size() * 6u + fwd_nodes[idx].depth);
            pq.push({score, idx});
        }
    }

    size_t expansions = 0;
    while (!pq.empty() && expansions < kMaxPcpAstarExpansions) {
        int32_t cur_idx = pq.top().second;
        pq.pop();
        ++expansions;

        const uint8_t cside = fwd_nodes[cur_idx].side;
        const uint16_t cdepth = fwd_nodes[cur_idx].depth;
        if (cdepth >= 1000) continue;
        const std::vector<uint32_t> crem = fwd_nodes[cur_idx].rem;

        for (size_t i = 0; i < tiles.size(); ++i) {
            uint8_t nside = 0;
            std::vector<uint32_t> nrem;
            bool matched = false;
            if (!step_pcp_forward(cside, crem, tiles[i].top, tiles[i].bot, nside, nrem, matched)) {
                continue;
            }
            if (matched) {
                std::vector<uint32_t> seq;
                reconstruct_fwd(cur_idx, seq);
                seq.push_back(static_cast<uint32_t>(i));
                if (auto w = verify_witness(seq)) {
                    return {PcpStatus::Sat, std::move(*w)};
                }
            }
            if (auto w = check_meet(cur_idx, static_cast<uint16_t>(i), nside, nrem)) {
                return {PcpStatus::Sat, std::move(*w)};
            }
            if (nrem.size() > kMaxPcpAstarRemLen) continue;
            PcpStateKey key{nside, nrem};
            if (fwd_map.find(key) == fwd_map.end()) {
                int32_t nidx = static_cast<int32_t>(fwd_nodes.size());
                uint32_t score = static_cast<uint32_t>(nrem.size() * 6u + cdepth + 1u);
                fwd_nodes.push_back(PcpNode{cur_idx, static_cast<uint16_t>(i),
                                            static_cast<uint16_t>(cdepth + 1), nside, std::move(nrem)});
                fwd_map.emplace(std::move(key), nidx);
                pq.push({score, nidx});
            }
        }
    }

    return {PcpStatus::Unknown, {}};
}

Clause* MorphismSolver::check_homomorphism_equalities(
    const std::unordered_map<CCTerm*, std::vector<ReplaceAllEdge>>& by_rep) {
    // Trace a replace_all chain from `start_edge` down to its root EQC.
    struct TracedChain {
        std::vector<const ReplaceAllEdge*> edges; // top-down order (edges[0] produces output)
        CCTerm* root_member = nullptr;
        CCTerm* root_rep = nullptr;
        std::vector<Literal> exp;
    };

    auto trace_chain = [&](const ReplaceAllEdge& first) -> TracedChain {
        TracedChain tc;
        std::unordered_set<CCAppTerm*> vis_apps;
        std::unordered_set<CCTerm*> vis_reps;
        vis_reps.insert(first.app->rep());

        const ReplaceAllEdge* cur = &first;
        while (cur && tc.edges.size() < kMaxChainLen) {
            if (!vis_apps.insert(cur->app).second) break;
            if (!tc.edges.empty() && tc.edges.back()->src != cur->app) {
                state_.explain_eq(tc.edges.back()->src, cur->app, tc.exp);
            }
            append_lits(tc.exp, cur->const_exp);
            tc.edges.push_back(cur);
            tc.root_member = cur->src;
            tc.root_rep = cur->src->rep();
            if (!vis_reps.insert(tc.root_rep).second) break;

            // Follow next replace_all edge defining tc.root_rep (if unique/unvisited).
            const ReplaceAllEdge* next = nullptr;
            if (auto it = by_rep.find(tc.root_rep); it != by_rep.end()) {
                for (const ReplaceAllEdge& cand : it->second) {
                    if (!vis_apps.count(cand.app) && !vis_reps.count(cand.src->rep())) {
                        next = &cand;
                        break;
                    }
                }
            }
            cur = next;
        }
        return tc;
    };

    // Look for any EQC `eq_rep` defined by >= 2 distinct replace_all chains sharing the SAME root EQC.
    for (const auto& [eq_rep, edges] : by_rep) {
        if (edges.size() < 2) continue;

        std::vector<TracedChain> chains;
        chains.reserve(edges.size());
        for (const auto& e : edges) {
            chains.push_back(trace_chain(e));
        }

        for (size_t a = 0; a < chains.size(); ++a) {
            for (size_t b = a + 1; b < chains.size(); ++b) {
                const TracedChain& ca = chains[a];
                const TracedChain& cb = chains[b];
                if (!ca.root_rep || ca.root_rep != cb.root_rep) continue;
                if (state_.get_const_eqc(ca.root_rep) != nullptr) continue;

                std::vector<uint32_t> syms;
                bool nonempty = false;
                CCTerm* mem_str = nullptr;
                Literal mem_lit;
                if (!extract_finite_alphabet(ca.root_rep, syms, nonempty, mem_str, mem_lit)) {
                    continue;
                }

                // Compose each homomorphism on every symbol `c in syms`.
                auto eval_chain = [](const TracedChain& tc, uint32_t sym) -> UString {
                    UString cur = UString::from_char(sym);
                    // Edges are top-down; apply bottom-up from root to output!
                    for (size_t k = tc.edges.size(); k-- > 0;) {
                        cur = apply_replace_all_char(cur, tc.edges[k]->from_cp, tc.edges[k]->to_str);
                    }
                    return cur;
                };

                std::vector<PcpTile> tiles;
                tiles.reserve(syms.size());
                for (uint32_t s : syms) {
                    tiles.push_back(PcpTile{s, eval_chain(ca, s), eval_chain(cb, s)});
                }

                PcpResult res = solve_homomorphism_eq(tiles, nonempty);
                if (res.status == PcpStatus::Unsat) {
                    std::vector<Literal> cfl;
                    append_lits(cfl, ca.exp);
                    append_lits(cfl, cb.exp);
                    if (ca.edges[0]->app != cb.edges[0]->app) {
                        state_.explain_eq(ca.edges[0]->app, cb.edges[0]->app, cfl);
                    }
                    if (ca.root_member != cb.root_member) {
                        state_.explain_eq(ca.root_member, cb.root_member, cfl);
                    }
                    cfl.push_back(mem_lit);
                    if (mem_str != ca.root_member) {
                        state_.explain_eq(mem_str, ca.root_member, cfl);
                    }
                    dedup_lits(cfl);
                    return state_.emit_conflict(cfl);
                }
                if (res.status == PcpStatus::Sat) {
                    if (emit_tautology_witness(mem_str->flat_term(), res.witness)) {
                        return nullptr;
                    }
                }
            }
        }
    }
    return nullptr;
}

} // namespace helix::strings
