#include "theory/bv/bv_quant.hpp"
#include "logic/bigint.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "theory/bv/aig.hpp"
#include "theory/bv/fast_bv.hpp"

#include <algorithm>
#include <array>
#include <functional>

namespace smtinterpol::bv {

namespace {

bool is_bv_or_bool(const Sort* s) noexcept {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    return rs->is_bool_sort() || rs->is_bitvec_sort();
}

bool is_supported_sort(const Sort* s) {
    if (!s) return false;
    std::vector<const Sort*> st{s};
    while (!st.empty()) {
        const Sort* cur = st.back()->real_sort();
        st.pop_back();
        if (cur->is_int_sort() || cur->is_real_sort() || cur->is_datatype_sort()) return false;
        if (cur->is_bool_sort() || cur->is_bitvec_sort()) continue;
        if (cur->is_array_sort()) {
            for (const Sort* a : cur->args()) st.push_back(a);
            continue;
        }
        if (cur->symbol()->is_internal()) return false;
    }
    return true;
}

bool is_internal_bv_aux_name(std::string_view nm) noexcept {
    // Allow `@bqsk_*` Skolem constants into ground_terms_ (crucial for nested9 / soft_float!),
    // while excluding Bool proxies (`@bq_`), MBQI counterexample vars (`@bqic_`),
    // Skolem functions (`@bqskf_`), and model tokens (`@bv*`).
    if (nm.rfind("@bqsk_", 0) == 0) return false;
    return nm.rfind("@bq", 0) == 0 || nm.rfind("@bv", 0) == 0;
}

bool is_unsupported_bv_op(std::string_view fn) noexcept {
    return fn == smtlib::UBV_TO_INT || fn == smtlib::SBV_TO_INT ||
           fn == smtlib::INT_TO_BV || fn == smtlib::NAT2BV || fn == smtlib::BV2NAT;
}

bool term_uses_var(Term* root, TermVariable* target) {
    std::unordered_set<Term*> vis;
    std::vector<Term*> st{root};
    while (!st.empty()) {
        Term* t = st.back(); st.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t == target) return true;
        if (t->is_application()) for (Term* p : t->as_app()->parameters()) st.push_back(p);
        else if (t->is_annotated()) st.push_back(t->as_annot()->subterm());
        else if (t->is_let()) {
            st.push_back(t->as_let()->subterm());
            for (Term* v : t->as_let()->values()) st.push_back(v);
        } else if (t->is_quantified()) {
            auto* q = t->as_quant();
            bool shadowed = false;
            for (TermVariable* v : q->variables()) if (v == target) { shadowed = true; break; }
            if (!shadowed) st.push_back(q->subformula());
        }
    }
    return false;
}

std::vector<TermVariable*> collect_target_vars(
    Term* root, const std::unordered_set<TermVariable*>& targets) {
    std::vector<TermVariable*> out;
    if (targets.empty() || !root) return out;
    std::unordered_set<TermVariable*> seen_v;
    std::unordered_set<Term*> vis;
    std::vector<Term*> st{root};
    while (!st.empty()) {
        Term* t = st.back(); st.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_variable()) {
            TermVariable* tv = t->as_var();
            if (targets.count(tv) && seen_v.insert(tv).second) out.push_back(tv);
            continue;
        }
        if (t->is_application()) for (Term* p : t->as_app()->parameters()) st.push_back(p);
        else if (t->is_quantified()) st.push_back(t->as_quant()->subformula());
        else if (t->is_let()) {
            st.push_back(t->as_let()->subterm());
            for (Term* v : t->as_let()->values()) st.push_back(v);
        } else if (t->is_annotated()) st.push_back(t->as_annot()->subterm());
    }
    return out;
}

size_t term_dag_size(Term* root, size_t limit = 128) {
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
    std::vector<Term*> st{root};
    while (!st.empty()) {
        Term* t = st.back(); st.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (vis.size() > limit) return vis.size();
        if (t->is_application()) for (Term* p : t->as_app()->parameters()) st.push_back(p);
    }
    return vis.size();
}

bool is_bv_cmp(std::string_view fn) noexcept {
    return fn == smtlib::BVULT || fn == smtlib::BVULE || fn == smtlib::BVUGT || fn == smtlib::BVUGE ||
           fn == smtlib::BVSLT || fn == smtlib::BVSLE || fn == smtlib::BVSGT || fn == smtlib::BVSGE;
}

bool contains_quant_fast(Term* root) {
    std::unordered_set<Term*> vis;
    std::vector<Term*> st{root};
    while (!st.empty()) {
        Term* t = st.back(); st.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_quantified()) return true;
        if (t->is_application()) for (Term* p : t->as_app()->parameters()) st.push_back(p);
        else if (t->is_let()) {
            st.push_back(t->as_let()->subterm());
            for (Term* v : t->as_let()->values()) st.push_back(v);
        } else if (t->is_annotated()) st.push_back(t->as_annot()->subterm());
    }
    return false;
}

Term* bv_const_of(Theory& th, const BigInt& v, uint32_t w) {
    BigInt m = BigInt::smt_mod(v, BigInt::pow2(w));
    return th.bitvec_const(m, w);
}

bool is_u_sort(const Sort* s) noexcept {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    return !rs->is_bool_sort() && !rs->is_bitvec_sort() && !rs->is_array_sort();
}

void flatten_op(Term* root, std::string_view op, std::vector<Term*>& out) {
    std::vector<Term*> st{root};
    while (!st.empty()) {
        Term* t = st.back(); st.pop_back();
        if (!t) continue;
        if (t->is_application() && t->as_app()->function()->name() == op &&
            t->as_app()->num_params() >= 1) {
            auto ps = t->as_app()->parameters();
            for (size_t i = ps.size(); i > 0; --i) st.push_back(ps[i - 1]);
        } else {
            out.push_back(t);
        }
    }
}

} // namespace

BvQuantSolver::BvQuantSolver(Theory& th, LogProxy& logger, TerminationRequest* term_req)
    : th_(th), logger_(logger), term_req_(term_req), rewriter_(th) {}

BvQuantSolver::~BvQuantSolver() = default;

void BvQuantSolver::reset() {
    parent_.reset();
    rewriter_.clear_cache();
    quants_.clear();
    quant_to_idx_.clear();
    lemmas_.clear();
    lemma_names_.clear();
    emitted_lemmas_.clear();
    user_consts_.clear();
    unsat_core_names_.clear();
    unsat_assumptions_.clear();
    ground_terms_.clear();
    ground_seen_.clear();
    sel_count_.clear();
    boundary_widths_done_.clear();
    inv_tried_quants_.clear();
    bvnot_tried_quants_.clear();
    alpha_var_pool_.clear();
    fresh_ctr_ = 0;
}

bool BvQuantSolver::can_handle(const Theory& th,
                               std::span<Term* const> assertions,
                               std::span<Term* const> assumptions) {
    if (!th.logic().is_bit_vector()) return false;
    bool saw_quant = false;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> st;
    for (Term* a : assertions) if (a) st.push_back(a);
    for (Term* a : assumptions) if (a) st.push_back(a);
    while (!st.empty()) {
        const Term* cur = st.back(); st.pop_back();
        if (!cur || !vis.insert(cur).second) continue;
        if (!is_supported_sort(cur->sort())) return false;
        if (cur->is_quantified()) {
            saw_quant = true;
            auto* q = cur->as_quant();
            for (TermVariable* v : q->variables()) {
                if (!is_supported_sort(v->sort())) return false;
            }
            st.push_back(q->subformula());
        } else if (cur->is_annotated()) {
            st.push_back(cur->as_annot()->subterm());
        } else if (cur->is_let()) {
            st.push_back(cur->as_let()->subterm());
            for (Term* v : cur->as_let()->values()) st.push_back(v);
        } else if (cur->is_application()) {
            const auto* app = cur->as_app();
            FunctionSymbol* fn = app->function();
            if (is_unsupported_bv_op(fn->name())) return false;
            if (fn->is_defined()) st.push_back(fn->definition());
            if (fn->is_uninterpreted()) {
                if (!is_supported_sort(fn->return_sort())) return false;
                for (Sort* ps : fn->param_sorts()) {
                    if (!is_supported_sort(ps)) return false;
                }
            }
            for (Term* p : app->parameters()) st.push_back(p);
        } else if (cur->is_match() || cur->is_lambda()) {
            return false;
        }
    }
    return saw_quant;
}

void BvQuantSolver::ensure_boundary_terms(uint32_t w) {
    if (w == 0 || !boundary_widths_done_.insert(w).second) return;
    Sort* s = th_.get_bitvec_sort(w);
    auto add = [&](Term* t) {
        if (ground_seen_.insert(t).second) ground_terms_[s].push_back(t);
    };
    add(bv_const_of(th_, BigInt(0), w));
    add(bv_const_of(th_, BigInt::pow2(w) - BigInt(1), w));
    if (w >= 2) {
        add(bv_const_of(th_, BigInt(1), w));
        add(bv_const_of(th_, BigInt::pow2(w - 1), w));             // INT_MIN
        add(bv_const_of(th_, BigInt::pow2(w - 1) - BigInt(1), w)); // INT_MAX
    }
}

void BvQuantSolver::collect_ground_terms(Term* root, bool skip_quant_subtrees) {
    if (!root) return;
    std::unordered_set<Term*> vis;
    std::vector<Term*> st{root};
    while (!st.empty()) {
        Term* t = st.back(); st.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_quantified()) {
            if (!skip_quant_subtrees) st.push_back(t->as_quant()->subformula());
            continue;
        }
        if (t->is_variable()) continue;
        if (t->is_annotated()) { st.push_back(t->as_annot()->subterm()); continue; }
        if (t->is_let()) {
            st.push_back(t->as_let()->subterm());
            for (Term* v : t->as_let()->values()) st.push_back(v);
            continue;
        }
        bool is_aux = false;
        if (t->is_application() && t->as_app()->num_params() == 0 &&
            t->as_app()->function()->is_uninterpreted()) {
            is_aux = is_internal_bv_aux_name(t->as_app()->function()->name());
        }
        if (!t->is_constant() && t->free_vars().empty() && is_supported_sort(t->sort()) && !is_aux) {
            if (t->sort()->is_bitvec_sort()) ensure_boundary_terms(t->sort()->bitvec_width());
            bool is_proxy = quant_to_idx_.count(t) > 0;
            if (!is_proxy && ground_seen_.insert(t).second) {
                ground_terms_[t->sort()->real_sort()].push_back(t);
            }
            if (t->is_application() && t->as_app()->num_params() == 0 &&
                t->as_app()->function()->is_uninterpreted() && !is_proxy) {
                user_consts_.insert(t);
            }
        }
        if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) st.push_back(p);
        }
    }
}

Term* BvQuantSolver::push_negations(Term* root) {
    // Push Boolean NOT inward across not/and/or/implies/ite (capped to avoid blowup).
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
    size_t work = 0;
    std::function<Term*(Term*, bool)> go = [&](Term* t, bool neg) -> Term* {
        if (term_req_ && (++work & 1023u) == 0 && term_req_->is_termination_requested()) throw BvTimeout{};
        if (!t || work > 20000) return neg ? th_.mk_not(t) : t;
        while (t->is_annotated()) t = t->as_annot()->subterm();
        if (t == th_.true_term()) return neg ? th_.false_term() : th_.true_term();
        if (t == th_.false_term()) return neg ? th_.true_term() : th_.false_term();
        if (!neg) {
            if (auto it = memo.find(t); it != memo.end()) return it->second;
        }
        Term* res = nullptr;
        if (t->is_application()) {
            auto* a = t->as_app();
            std::string_view fn = a->function()->name();
            size_t n = a->num_params();
            if (fn == smtlib::NOT && n == 1) {
                res = go(a->param(0), !neg);
            } else if (fn == smtlib::AND && n >= 1) {
                std::vector<Term*> nps;
                nps.reserve(n);
                for (Term* p : a->parameters()) nps.push_back(go(p, neg));
                res = neg ? th_.mk_or(nps) : th_.mk_and(nps);
            } else if (fn == smtlib::OR && n >= 1) {
                std::vector<Term*> nps;
                nps.reserve(n);
                for (Term* p : a->parameters()) nps.push_back(go(p, neg));
                res = neg ? th_.mk_and(nps) : th_.mk_or(nps);
            } else if (fn == smtlib::IMPLIES && n == 2) {
                if (neg) res = th_.mk_and(go(a->param(0), false), go(a->param(1), true));
                else res = th_.mk_or(go(a->param(0), true), go(a->param(1), false));
            } else if (fn == smtlib::ITE && n == 3 && t->sort()->is_bool_sort()) {
                Term* c = go(a->param(0), false);
                res = th_.mk_ite(c, go(a->param(1), neg), go(a->param(2), neg));
            } else {
                res = neg ? th_.mk_not(t) : t;
            }
        } else {
            res = neg ? th_.mk_not(t) : t;
        }
        if (!neg) memo[t] = res;
        return res;
    };
    return go(root, false);
}

Term* BvQuantSolver::eliminate_der_and_inverses(const std::vector<TermVariable*>& vars,
                                                 Term* body,
                                                 std::vector<TermVariable*>& out_vars) {
    // Port of Bitwuzla PassQuant::eliminate() (src/preprocess/pass/quant.cpp:474-688):
    // Generalized DER + exact bijective inverse elimination (underdet = false!) with
    // DFS cycle breaking and fixpoint rewriting.
    out_vars = vars;
    std::unordered_set<TermVariable*> eliminated;
    // underdet=false is MANDATORY here: DER must preserve logical equivalence!
    BvInverter exact_inv(th_, fresh_ctr_, /*underdet=*/false);

    for (int round = 0; round < 32; ++round) {
        if (term_req_ && term_req_->is_termination_requested()) throw BvTimeout{};
        if (term_dag_size(body, 4096) > 4096) break;
        std::unordered_set<TermVariable*> remaining;
        for (TermVariable* v : out_vars) {
            if (!eliminated.count(v)) remaining.insert(v);
        }
        if (remaining.empty()) break;

        std::unordered_map<TermVariable*, Term*> invs;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_pos;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_neg;
        std::vector<std::pair<Term*, bool>> st{{body, true}}; // start negated = true!
        while (!st.empty() && !remaining.empty()) {
            auto [cur, neg] = st.back();
            st.pop_back();
            if (!cur) continue;
            while (cur->is_annotated()) cur = cur->as_annot()->subterm();
            while (cur->is_application() && cur->as_app()->function()->name() == smtlib::NOT &&
                   cur->as_app()->num_params() == 1) {
                cur = cur->as_app()->param(0);
                neg = !neg;
            }
            if (neg) {
                if (!seen_neg.insert(cur).second) continue;
                if (cur->is_application()) {
                    auto* a = cur->as_app();
                    std::string_view fn = a->function()->name();
                    if (fn == smtlib::OR) {
                        for (Term* p : a->parameters()) st.emplace_back(p, true);
                    } else if (fn == smtlib::IMPLIES && a->num_params() == 2) {
                        st.emplace_back(a->param(0), false);
                        st.emplace_back(a->param(1), true);
                    }
                }
                continue;
            }
            if (!seen_pos.insert(cur).second) continue;
            if (!cur->is_application()) continue;
            auto* a = cur->as_app();
            std::string_view fn = a->function()->name();
            if (fn == smtlib::AND) {
                for (Term* p : a->parameters()) st.emplace_back(p, false);
            } else if (fn == smtlib::EQUALS && a->num_params() == 2) {
                Term* lhs = a->param(0);
                Term* rhs = a->param(1);
                auto cands = collect_target_vars(cur, remaining);
                for (TermVariable* v : cands) {
                    Term* inv = nullptr;
                    if (lhs == v && !term_uses_var(rhs, v)) {
                        inv = rhs;
                    } else if (rhs == v && !term_uses_var(lhs, v)) {
                        inv = lhs;
                    } else if (is_bv_or_bool(v->sort()) && term_dag_size(cur, 48) <= 48) {
                        Term* prep = exact_inv.prepare_for_invert(cur);
                        auto [it, conds] = exact_inv.invert(prep, v);
                        if (it && conds.empty() && !term_uses_var(it, v)) {
                            inv = it;
                        }
                    }
                    if (inv) {
                        invs.emplace(v, inv);
                        remaining.erase(v);
                    }
                }
            }
        }
        if (invs.empty()) break;

        // Innermost-first order + DFS back-edge cycle breaking (matching Bitwuzla quant.cpp!)
        std::vector<std::pair<TermVariable*, Term*>> ordered;
        std::unordered_set<TermVariable*> cand_set;
        for (size_t i = out_vars.size(); i > 0; --i) {
            TermVariable* v = out_vars[i - 1];
            if (auto it = invs.find(v); it != invs.end()) {
                ordered.emplace_back(v, it->second);
                cand_set.insert(v);
            }
        }
        std::unordered_map<TermVariable*, std::vector<TermVariable*>> deps;
        for (const auto& [v, inv] : ordered) deps[v] = collect_target_vars(inv, cand_set);

        std::unordered_set<TermVariable*> dropped;
        std::unordered_map<TermVariable*, uint8_t> mark;
        for (const auto& [start_v, _] : ordered) {
            if (mark.count(start_v)) continue;
            mark[start_v] = 1;
            std::vector<std::pair<TermVariable*, size_t>> dst{{start_v, 0}};
            while (!dst.empty()) {
                auto& [cv, di] = dst.back();
                const auto& cd = deps[cv];
                if (di == cd.size() || dropped.count(cv)) {
                    mark[cv] = 2;
                    dst.pop_back();
                    continue;
                }
                TermVariable* dv = cd[di++];
                if (dropped.count(dv)) continue;
                uint8_t m = mark[dv];
                if (m == 1) dropped.insert(cv);
                else if (m == 0) { mark[dv] = 1; dst.emplace_back(dv, 0); }
            }
        }

        std::unordered_map<TermVariable*, Term*> subst;
        for (const auto& [v, inv] : ordered) {
            if (!dropped.count(v)) subst.emplace(v, inv);
        }
        if (subst.empty()) break;
        // Apply acyclic substitution sequentially in topological order (since substitute_term is simultaneous)
        std::unordered_set<TermVariable*> sub_keys;
        for (const auto& [v, _] : subst) sub_keys.insert(v);
        for (int k = 0; k < 16; ++k) {
            bool any_dep = false;
            std::unordered_map<TermVariable*, Term*> next_s;
            for (const auto& [v, rhs] : subst) {
                if (!collect_target_vars(rhs, sub_keys).empty()) {
                    Term* nr = substitute_term(th_, rhs, subst);
                    if (nr != rhs) any_dep = true;
                    next_s[v] = nr;
                } else {
                    next_s[v] = rhs;
                }
            }
            subst = std::move(next_s);
            if (!any_dep) break;
        }
        body = substitute_term(th_, body, subst);
        body = push_negations(rewriter_.rewrite(body, {}, term_req_));
        for (const auto& [v, _] : subst) eliminated.insert(v);
    }

    std::vector<TermVariable*> kept;
    for (TermVariable* v : out_vars) {
        if (!eliminated.count(v) && term_uses_var(body, v)) kept.push_back(v);
    }
    out_vars = std::move(kept);
    return body;
}

Term* BvQuantSolver::miniscope_forall(const std::vector<TermVariable*>& vars, Term* body) {
    if (vars.empty()) return body;
    std::unordered_set<TermVariable*> vset(vars.begin(), vars.end());
    std::vector<TermVariable*> used;
    for (TermVariable* v : vars) if (term_uses_var(body, v)) used.push_back(v);
    if (used.empty()) return body;
    if (!body->is_application()) return th_.quantified_formula(QuantifiedFormula::FORALL, used, body);

    auto* app = body->as_app();
    std::string_view fn = app->function()->name();

    // 1. (forall X (and c1 ... ck)) <=> (and (forall X_1 c1) ... (forall X_k ck))
    if (fn == smtlib::AND && app->num_params() >= 1) {
        std::vector<Term*> parts;
        flatten_op(body, smtlib::AND, parts);
        std::vector<Term*> out;
        out.reserve(parts.size());
        for (Term* p : parts) {
            out.push_back(miniscope_forall(used, p));
        }
        return th_.mk_and(out);
    }

    // 2. (forall X (ite c A B)) <=> (ite c (forall X_A A) (forall X_B B)) when c uses no X
    if (fn == smtlib::ITE && app->num_params() == 3 && body->sort()->is_bool_sort()) {
        std::unordered_set<TermVariable*> uset(used.begin(), used.end());
        if (collect_target_vars(app->param(0), uset).empty()) {
            return th_.mk_ite(app->param(0),
                              miniscope_forall(used, app->param(1)),
                              miniscope_forall(used, app->param(2)));
        }
    }

    // 3. Connected-component OR miniscoping (crucial for Alive2 multi-undef formulas!):
    //    (forall (u1, u2) (or P(u1) Q(u2) R)) <=> (or R (forall u1 P(u1)) (forall u2 Q(u2)))
    if (fn == smtlib::OR && app->num_params() >= 2) {
        std::vector<Term*> parts;
        flatten_op(body, smtlib::OR, parts);
        if (parts.size() >= 2) {
            std::unordered_set<TermVariable*> uset(used.begin(), used.end());
            size_t m = parts.size();
            std::vector<uint32_t> parent(m);
            for (size_t i = 0; i < m; ++i) parent[i] = static_cast<uint32_t>(i);
            auto find = [&](uint32_t x) {
                while (parent[x] != x) { parent[x] = parent[parent[x]]; x = parent[x]; }
                return x;
            };
            std::unordered_map<TermVariable*, uint32_t> first_owner;
            std::vector<Term*> indep;
            std::vector<size_t> dep_idxs;
            for (size_t i = 0; i < m; ++i) {
                auto pvars = collect_target_vars(parts[i], uset);
                if (pvars.empty()) {
                    indep.push_back(parts[i]);
                    continue;
                }
                dep_idxs.push_back(i);
                for (TermVariable* v : pvars) {
                    auto [it, ins] = first_owner.emplace(v, static_cast<uint32_t>(i));
                    if (!ins) {
                        uint32_t ra = find(static_cast<uint32_t>(i));
                        uint32_t rb = find(it->second);
                        if (ra != rb) parent[ra] = rb;
                    }
                }
            }
            if (!indep.empty() || !dep_idxs.empty()) {
                std::unordered_map<uint32_t, std::vector<Term*>> comps;
                for (size_t i : dep_idxs) comps[find(static_cast<uint32_t>(i))].push_back(parts[i]);
                if (!indep.empty() || comps.size() >= 2) {
                    std::vector<Term*> out = std::move(indep);
                    for (auto& [_, cparts] : comps) {
                        Term* sub = (cparts.size() == 1) ? cparts[0] : th_.mk_or(cparts);
                        out.push_back(miniscope_forall(used, sub));
                    }
                    return (out.size() == 1) ? out[0] : th_.mk_or(out);
                }
            }
        }
    }

    return th_.quantified_formula(QuantifiedFormula::FORALL, used, body);
}

Term* BvQuantSolver::preprocess_quant(Term* root, bool allow_func_skolem) {
    // Polarity-aware recursive preprocessor:
    //   - Converts `exists vars B` -> `(not (forall vars (not B)))`
    //   - Pushes negations + rewrites quantifier bodies with BvRewriter
    //   - Applies functional Skolemization for positive nested existentials (`pol == -1` inside `forall`)
    //   - Applies Bitwuzla generalized DER + bijective inverse elimination (`underdet = false`)
    //   - Applies connected-component miniscoping (`and` / `ite` / `or`)
    std::vector<TermVariable*> outer_foralls;

    std::function<Term*(Term*, int)> go = [&](Term* t, int pol) -> Term* {
        if (term_req_ && term_req_->is_termination_requested()) throw BvTimeout{};
        if (!t) return t;
        while (t->is_annotated()) t = t->as_annot()->subterm();
        if (t == th_.true_term() || t == th_.false_term() || t->is_constant() || t->is_variable()) {
            return t;
        }
        if (t->is_quantified()) {
            auto* q = t->as_quant();
            std::vector<TermVariable*> vars(q->variables().begin(), q->variables().end());
            Term* raw_body = q->is_exists() ? th_.mk_not(q->subformula()) : q->subformula();
            int body_pol = q->is_exists() ? -pol : pol;

            // Flatten consecutive forall layers of the same polarity
            if (!q->is_exists()) {
                while (raw_body->is_quantified() && raw_body->as_quant()->is_forall()) {
                    auto* inn = raw_body->as_quant();
                    for (TermVariable* v : inn->variables()) vars.push_back(v);
                    raw_body = inn->subformula();
                }
            }

            // Functional Skolemization: positive nested `exists` (i.e. `not (forall vars B)` with pol == -1)
            // inside an enclosing `forall`! Note: if `q` itself was `exists`, the outer caller wraps `not`
            // only if we return `(not q_res)`, so track `was_exists` cleanly:
            const bool is_pos_exists = q->is_exists() ? (pol == 1) : (pol == -1);
            if (allow_func_skolem && is_pos_exists && !outer_foralls.empty()) {
                // Compute minimal dependency set = free_vars(q) ∩ outer_foralls
                std::unordered_set<TermVariable*> outer_set(outer_foralls.begin(), outer_foralls.end());
                std::unordered_set<TermVariable*> q_fvs;
                auto fvs = t->free_vars();
                std::vector<TermVariable*> deps;
                for (TermVariable* fv : fvs) {
                    if (outer_set.count(fv)) deps.push_back(fv);
                }
                std::sort(deps.begin(), deps.end(), [](TermVariable* a, TermVariable* b) { return a->id() < b->id(); });
                std::vector<Sort*> dep_sorts;
                dep_sorts.reserve(deps.size());
                for (TermVariable* dv : deps) dep_sorts.push_back(dv->sort());
                std::vector<Term*> dep_terms(deps.begin(), deps.end());

                std::unordered_map<TermVariable*, Term*> sk_map;
                for (TermVariable* v : vars) {
                    FunctionSymbol* sf = th_.get_or_create_fresh_aux_fun(
                        "@bqskf_" + std::to_string(fresh_ctr_++), dep_sorts, v->sort());
                    Term* skt = dep_terms.empty() ? th_.term(sf) : th_.term(sf, dep_terms);
                    sk_map[v] = skt;
                }
                Term* sk_body = substitute_term(th_, q->subformula(), sk_map);
                // Recursively preprocess the Skolemized body with the TRUE polarity `pol`!
                return go(sk_body, pol);
            }

            // Otherwise, recurse into body of `(forall vars raw_body)` with `outer_foralls` extended!
            size_t saved_n = outer_foralls.size();
            if (body_pol == 1) {
                for (TermVariable* v : vars) outer_foralls.push_back(v);
            }
            Term* pbody = go(raw_body, body_pol);
            outer_foralls.resize(saved_n);

            // Rewrite quantifier body with BvRewriter + push negations!
            pbody = rewriter_.rewrite(pbody, {}, term_req_);
            pbody = push_negations(pbody);

            // Generalized DER + exact bijective inverse elimination (Bitwuzla quant.cpp)
            std::vector<TermVariable*> kept_vars;
            pbody = eliminate_der_and_inverses(vars, pbody, kept_vars);
            pbody = rewriter_.rewrite(pbody, {}, term_req_);
            pbody = push_negations(pbody);

            // Connected-component miniscoping (`and` / `ite` / `or`)
            Term* res = miniscope_forall(kept_vars, pbody);
            if (q->is_exists()) res = th_.mk_not(res);
            return res;
        }
        if (t->is_application()) {
            auto* app = t->as_app();
            std::string_view fn = app->function()->name();
            size_t n = app->num_params();
            if (!contains_quant_fast(t)) {
                return rewriter_.rewrite(t, {}, term_req_);
            }
            std::vector<Term*> nps;
            nps.reserve(n);
            bool ch = false;
            if (fn == smtlib::NOT && n == 1) {
                Term* np = go(app->param(0), -pol);
                return th_.mk_not(np);
            } else if (fn == smtlib::AND || fn == smtlib::OR) {
                for (Term* p : app->parameters()) {
                    Term* np = go(p, pol);
                    if (np != p) ch = true;
                    nps.push_back(np);
                }
                return ch ? (fn == smtlib::AND ? th_.mk_and(nps) : th_.mk_or(nps)) : t;
            } else if (fn == smtlib::IMPLIES && n == 2) {
                Term* a = go(app->param(0), -pol);
                Term* b = go(app->param(1), pol);
                return th_.mk_implies(a, b);
            } else if (fn == smtlib::ITE && n == 3) {
                Term* c = go(app->param(0), 0);
                Term* t1 = go(app->param(1), pol);
                Term* t2 = go(app->param(2), pol);
                return th_.mk_ite(c, t1, t2);
            } else {
                for (Term* p : app->parameters()) {
                    Term* np = go(p, 0);
                    if (np != p) ch = true;
                    nps.push_back(np);
                }
                return ch ? th_.term(app->function(), nps) : t;
            }
        }
        return t;
    };

    Term* res = go(root, 1);
    return push_negations(rewriter_.rewrite(res, {}, term_req_));
}

Term* BvQuantSolver::alpha_canon_forall(const std::vector<TermVariable*>& vars, Term* body) {
    // Only alpha-canonicalize closed flat quantifiers to avoid inner binder-shadowing edge cases.
    if (contains_quant_fast(body)) {
        return th_.quantified_formula(QuantifiedFormula::FORALL, vars, body);
    }
    if (!body->free_vars().empty()) {
        std::unordered_set<TermVariable*> vset(vars.begin(), vars.end());
        bool has_outer_fv = false;
        for (TermVariable* fv : body->free_vars()) {
            if (!vset.count(fv)) { has_outer_fv = true; break; }
        }
        if (has_outer_fv) {
            return th_.quantified_formula(QuantifiedFormula::FORALL, vars, body);
        }
    }
    std::unordered_map<Sort*, size_t> used_idx;
    std::unordered_map<TermVariable*, Term*> ren;
    std::vector<TermVariable*> cvars;
    cvars.reserve(vars.size());
    for (TermVariable* v : vars) {
        Sort* rs = v->sort()->real_sort();
        size_t k = used_idx[rs]++;
        auto& pool = alpha_var_pool_[rs];
        while (pool.size() <= k) {
            pool.push_back(th_.create_term_variable(
                "@qa_" + std::to_string(rs->id()) + "_" + std::to_string(pool.size()), rs));
        }
        cvars.push_back(pool[k]);
        ren[v] = pool[k];
    }
    Term* cbody = substitute_term(th_, body, ren);
    return th_.quantified_formula(QuantifiedFormula::FORALL, cvars, cbody);
}

Term* BvQuantSolver::preprocess_for_test(Term* root) {
    auto should_cancel = [this]() -> bool {
        return term_req_ && term_req_->is_termination_requested();
    };
    Term* expanded = expand_definitions(th_, root, should_cancel);
    if (!expanded) return nullptr;
    Term* unlet = strip_annotations(formula_unlet(expanded));
    return preprocess_quant(unlet, true);
}

Term* BvQuantSolver::normalize_and_abstract(Term* root, bool allow_func_skolem) {
    if (!root) return th_.true_term();
    auto should_cancel = [this]() -> bool {
        return term_req_ && term_req_->is_termination_requested();
    };
    Term* expanded = expand_definitions(th_, root, should_cancel);
    if (!expanded) throw BvTimeout{};
    Term* unlet = strip_annotations(formula_unlet(expanded));
    Term* pre = preprocess_quant(unlet, allow_func_skolem);

    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
    std::function<Term*(Term*)> abs_rec = [&](Term* t) -> Term* {
        if (term_req_ && term_req_->is_termination_requested()) throw BvTimeout{};
        while (t->is_annotated()) t = t->as_annot()->subterm();
        if (auto it = memo.find(t); it != memo.end()) return it->second;
        if (t->is_quantified()) {
            auto* q = t->as_quant();
            bool is_exists = q->is_exists();
            std::vector<TermVariable*> vars(q->variables().begin(), q->variables().end());
            Term* body = q->subformula();
            if (is_exists) body = th_.mk_not(body);

            while (body->is_quantified() && body->as_quant()->is_forall()) {
                auto* inner = body->as_quant();
                for (TermVariable* v : inner->variables()) vars.push_back(v);
                body = inner->subformula();
            }

            std::vector<TermVariable*> used;
            bool has_opaque_bv = false;
            for (TermVariable* v : vars) {
                if (term_uses_var(body, v)) {
                    used.push_back(v);
                    if (!is_bv_or_bool(v->sort())) has_opaque_bv = true;
                }
            }
            if (used.empty()) {
                Term* res = abs_rec(body);
                if (is_exists) res = th_.mk_not(res);
                memo[t] = res;
                return res;
            }
            for (TermVariable* v : used) {
                if (v->sort()->is_bitvec_sort()) ensure_boundary_terms(v->sort()->bitvec_width());
            }
            Term* canon_q = alpha_canon_forall(used, body);
            Term* proxy = nullptr;
            if (auto qit = quant_to_idx_.find(canon_q); qit != quant_to_idx_.end()) {
                proxy = quants_[qit->second].proxy;
            } else {
                FunctionSymbol* pf = th_.get_or_create_fresh_aux_fun(
                    "@bq_" + std::to_string(fresh_ctr_++), {}, th_.bool_sort());
                proxy = th_.term(pf);
                QuantInfo qi;
                qi.proxy = proxy;
                qi.vars = std::move(used);
                qi.body = body;
                qi.has_nested_quant = contains_quant_fast(body);
                qi.has_opaque_bound_var = has_opaque_bv;
                size_t idx = quants_.size();
                quants_.push_back(std::move(qi));
                quant_to_idx_[canon_q] = idx;
                quant_to_idx_[proxy] = idx;
                collect_ground_terms(body, true);
            }
            Term* res = is_exists ? th_.mk_not(proxy) : proxy;
            memo[t] = res;
            return res;
        }
        if (t->is_application()) {
            auto* app = t->as_app();
            std::vector<Term*> nps;
            nps.reserve(app->num_params());
            bool ch = false;
            for (Term* p : app->parameters()) {
                Term* np = abs_rec(p);
                if (np != p) ch = true;
                nps.push_back(np);
            }
            Term* res = ch ? th_.term(app->function(), nps) : t;
            memo[t] = res;
            return res;
        }
        memo[t] = t;
        return t;
    };
    Term* res = abs_rec(pre);
    collect_ground_terms(res, true);
    return res;
}

Term* BvQuantSolver::replace_model_terms(Term* root, BvTheory& parent_bv,
                                         std::unordered_set<Term*, TermPtrHash, TermPtrEq>& u_tokens,
                                         bool& ok) {
    const auto& tables = parent_bv.model_uf_tables();
    std::unordered_map<FunctionSymbol*, std::vector<std::pair<std::vector<Term*>, Term*>>> uniq_tables;
    auto get_uniq_table = [&](FunctionSymbol* fn) -> const std::vector<std::pair<std::vector<Term*>, Term*>>* {
        auto it = tables.find(fn);
        if (it == tables.end()) return nullptr;
        auto uit = uniq_tables.find(fn);
        if (uit != uniq_tables.end()) return &uit->second;
        if (it->second.size() > 512) { ok = false; return nullptr; }
        std::vector<std::pair<std::vector<Term*>, Term*>> uniq;
        for (const auto& [args, rv] : it->second) {
            bool seen = false;
            for (const auto& [pa, _] : uniq) {
                if (pa == args) { seen = true; break; }
            }
            if (!seen) uniq.emplace_back(args, rv);
        }
        return &uniq_tables.emplace(fn, std::move(uniq)).first->second;
    };
    auto note_u_tokens = [&](Term* v) {
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
        std::vector<Term*> st{v};
        while (!st.empty()) {
            Term* x = st.back(); st.pop_back();
            if (!x || !vis.insert(x).second) continue;
            if (is_u_sort(x->sort()) && x->is_application() && x->as_app()->num_params() == 0) {
                u_tokens.insert(x);
            } else if (x->is_application()) {
                for (Term* p : x->as_app()->parameters()) st.push_back(p);
            }
        }
    };

    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
    std::function<Term*(Term*)> rep = [&](Term* t) -> Term* {
        if (!ok) return t;
        if (term_req_ && term_req_->is_termination_requested()) throw BvTimeout{};
        while (t->is_annotated()) t = t->as_annot()->subterm();
        if (auto it = memo.find(t); it != memo.end()) return it->second;
        if (t->is_quantified()) {
            auto* q = t->as_quant();
            Term* nb = rep(q->subformula());
            Term* res = (nb == q->subformula())
                            ? t
                            : th_.quantified_formula(q->is_exists() ? QuantifiedFormula::EXISTS : QuantifiedFormula::FORALL,
                                                     q->variables(), nb);
            memo[t] = res;
            return res;
        }
        if (!t->is_application()) { memo[t] = t; return t; }
        auto* app = t->as_app();
        FunctionSymbol* fn = app->function();

        if (app->num_params() == 0 && fn->is_uninterpreted()) {
            Sort* rs = t->sort()->real_sort();
            if (rs->is_array_sort() || is_u_sort(rs)) {
                Term* mv = parent_bv.evaluate(t);
                if (!mv) { ok = false; return t; }
                note_u_tokens(mv);
                memo[t] = mv;
                return mv;
            }
            memo[t] = t;
            return t;
        }

        std::vector<Term*> nps;
        nps.reserve(app->num_params());
        for (Term* p : app->parameters()) nps.push_back(rep(p));
        if (!ok) return t;

        if (fn->is_uninterpreted() && app->num_params() > 0) {
            Term* def = parent_bv.default_value_for(fn->return_sort());
            note_u_tokens(def);
            const auto* uniq = get_uniq_table(fn);
            if (!ok) return t;
            if (!uniq) {
                memo[t] = def;
                return def;
            }
            // Smart UF macro synthesis for MBQI:
            //   1) Most-frequent return value (mode) as default -> constant functions converge in 1 round!
            //   2) Projection f(..., x_i, ...) = x_i or affine offset f(..., x_i, ...) = x_i + delta
            //      when strictly more entries agree than mode -> identity/offset Skolem functions converge in 1-2 rounds!
            std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> rv_freq;
            Term* mode_val = def;
            size_t mode_cnt = 0;
            for (const auto& [args, rv] : *uniq) {
                (void)args;
                size_t c = ++rv_freq[rv];
                if (c > mode_cnt ||
                    (c == mode_cnt && rv == def) ||
                    (c == mode_cnt && mode_val != def && rv->id() < mode_val->id())) {
                    mode_cnt = c;
                    mode_val = rv;
                }
            }
            int proj_idx = -1;
            size_t proj_cnt = mode_cnt;
            bool proj_has_delta = false;
            BigInt proj_delta(0);
            const auto& psorts = fn->param_sorts();
            Sort* ret_s = fn->return_sort()->real_sort();
            for (size_t i = 0; i < psorts.size(); ++i) {
                if (!psorts[i]->real_sort()->equals_sort(ret_s)) continue;
                size_t id_c = 0;
                for (const auto& [args, rv] : *uniq) {
                    if (i < args.size() && args[i] == rv) ++id_c;
                }
                if (id_c > proj_cnt) {
                    proj_cnt = id_c;
                    proj_idx = static_cast<int>(i);
                    proj_has_delta = false;
                    proj_delta = BigInt(0);
                }
                if (ret_s->is_bitvec_sort() && uniq->size() >= 2) {
                    uint32_t w = ret_s->bitvec_width();
                    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> dfreq;
                    for (const auto& [args, rv] : *uniq) {
                        if (i >= args.size() || !args[i]->is_constant() || !rv->is_constant()) continue;
                        FastBv fb_r = FastBv::from_bigint(rv->as_const()->rational().numerator(), w);
                        FastBv fb_a = FastBv::from_bigint(args[i]->as_const()->rational().numerator(), w);
                        BigInt d = fb_r.bv_sub(fb_a).to_bigint();
                        Term* dt = bv_const_of(th_, d, w);
                        size_t dc = ++dfreq[dt];
                        if (dc > proj_cnt) {
                            proj_cnt = dc;
                            proj_idx = static_cast<int>(i);
                            proj_has_delta = !d.is_zero();
                            proj_delta = d;
                        }
                    }
                }
            }
            Term* chosen_def = mode_val;
            Term* delta_term = nullptr;
            if (proj_idx >= 0) {
                chosen_def = nps[static_cast<size_t>(proj_idx)];
                if (proj_has_delta && ret_s->is_bitvec_sort()) {
                    uint32_t w = ret_s->bitvec_width();
                    delta_term = bv_const_of(th_, proj_delta, w);
                    Sort* s2[2] = {ret_s, ret_s};
                    chosen_def = th_.term(th_.get_function(smtlib::BVADD, s2), chosen_def, delta_term);
                }
            }
            note_u_tokens(chosen_def);
            Term* acc = chosen_def;
            for (size_t k = uniq->size(); k > 0; --k) {
                const auto& [args, rv] = (*uniq)[k - 1];
                note_u_tokens(rv);
                for (Term* a : args) note_u_tokens(a);
                if (proj_idx >= 0 && static_cast<size_t>(proj_idx) < args.size()) {
                    Term* ai = args[static_cast<size_t>(proj_idx)];
                    if (!proj_has_delta && rv == ai) continue;
                    if (proj_has_delta && ret_s->is_bitvec_sort() && ai->is_constant() && rv->is_constant()) {
                        uint32_t w = ret_s->bitvec_width();
                        FastBv fb_a = FastBv::from_bigint(ai->as_const()->rational().numerator(), w);
                        FastBv fb_d = FastBv::from_bigint(proj_delta, w);
                        FastBv fb_r = FastBv::from_bigint(rv->as_const()->rational().numerator(), w);
                        if (fb_a.bv_add(fb_d) == fb_r) continue;
                    }
                } else if (proj_idx < 0 && rv == mode_val) {
                    continue;
                }
                std::vector<Term*> eqs;
                eqs.reserve(args.size());
                for (size_t i = 0; i < args.size(); ++i) {
                    eqs.push_back(th_.mk_eq(nps[i], args[i]));
                }
                Term* cond = (eqs.size() == 1) ? eqs[0] : th_.mk_and(eqs);
                acc = th_.mk_ite(cond, rv, acc);
            }
            memo[t] = acc;
            return acc;
        }
        Term* res = (nps.empty()) ? t : th_.term(fn, nps);
        memo[t] = res;
        return res;
    };
    return rep(root);
}

bool BvQuantSolver::emit_inst_lemma(size_t qi_idx,
                                    const std::unordered_map<TermVariable*, Term*>& sm,
                                    const std::vector<Term*>& extra_conds) {
    Term* proxy = quants_[qi_idx].proxy;
    Term* body = quants_[qi_idx].body;
    Term* inst = substitute_term(th_, body, sm);
    Term* abs_inst = normalize_and_abstract(inst, /*allow_func_skolem=*/true);
    Term* lem = th_.mk_implies(proxy, abs_inst);
    if (!emitted_lemmas_.insert(lem).second) return false;
    for (Term* c : extra_conds) {
        Term* cl = th_.mk_implies(proxy, c);
        if (emitted_lemmas_.insert(cl).second) {
            lemmas_.push_back(cl);
            lemma_names_.emplace_back();
        }
    }
    lemmas_.push_back(lem);
    lemma_names_.emplace_back();
    return true;
}

bool BvQuantSolver::try_finite_expand(size_t qi_idx) {
    if (quants_[qi_idx].fully_expanded || quants_[qi_idx].has_opaque_bound_var) return false;
    const auto vars = quants_[qi_idx].vars;
    uint64_t prod = 1;
    for (TermVariable* v : vars) {
        Sort* rs = v->sort()->real_sort();
        uint64_t dom = 0;
        if (rs->is_bool_sort()) dom = 2;
        else if (rs->is_bitvec_sort()) {
            uint32_t w = rs->bitvec_width();
            if (w > 4) return false;
            dom = 1ULL << w;
        } else return false;
        if (prod > 16 / dom) return false;
        prod *= dom;
    }
    if (prod == 0 || prod > 16) return false;
    if (term_dag_size(quants_[qi_idx].body, 200) > 200) return false;

    quants_[qi_idx].fully_expanded = true;
    std::vector<std::vector<Term*>> domains;
    domains.reserve(vars.size());
    for (TermVariable* v : vars) {
        Sort* rs = v->sort()->real_sort();
        std::vector<Term*> d;
        if (rs->is_bool_sort()) {
            d = {th_.false_term(), th_.true_term()};
        } else {
            uint32_t w = rs->bitvec_width();
            uint64_t n = 1ULL << w;
            d.reserve(n);
            for (uint64_t k = 0; k < n; ++k) d.push_back(bv_const_of(th_, BigInt(k), w));
        }
        domains.push_back(std::move(d));
    }

    std::unordered_map<TermVariable*, Term*> sm;
    bool added = false;
    std::function<void(size_t)> dfs = [&](size_t idx) {
        if (idx == vars.size()) {
            if (emit_inst_lemma(qi_idx, sm)) added = true;
            return;
        }
        for (Term* val : domains[idx]) {
            sm[vars[idx]] = val;
            dfs(idx + 1);
        }
    };
    dfs(0);
    return added;
}

Term* BvQuantSolver::project_ic_bounds(Term* pred, TermVariable* var, BvInverter& inv,
                                       const std::unordered_map<TermVariable*, Term*>& var_vals) {
    auto path = inv.compute_path(pred, var);
    if (path.empty()) return pred;
    std::vector<Term*> work;
    Term* cur = pred;
    while (cur != var && cur->is_application()) {
        work.push_back(cur);
        std::string_view fn = cur->as_app()->function()->name();
        if ((fn == smtlib::BVULT || fn == smtlib::BVSLT) && cur->as_app()->num_params() == 2) {
            break;
        }
        auto pit = path.find(cur);
        if (pit == path.end()) return pred;
        cur = cur->as_app()->param(pit->second);
    }
    if (cur == var || !cur->is_application()) return pred;
    std::string_view fn = cur->as_app()->function()->name();
    if (fn != smtlib::BVULT && fn != smtlib::BVSLT) return pred;

    Term* c0 = cur->as_app()->param(0);
    Term* c1 = cur->as_app()->param(1);
    if (!c0->sort()->is_bitvec_sort() || !c1->sort()->is_bitvec_sort()) return pred;
    Term* e0 = parent_->evaluate(substitute_term(th_, c0, var_vals));
    Term* e1 = parent_->evaluate(substitute_term(th_, c1, var_vals));
    if (!e0 || !e1 || !e0->is_constant() || !e1->is_constant()) return pred;

    uint32_t w = c0->sort()->bitvec_width();
    BigInt mod = BigInt::pow2(w);
    BigInt u0 = BigInt::smt_mod(e0->as_const()->rational().numerator(), mod);
    BigInt u1 = BigInt::smt_mod(e1->as_const()->rational().numerator(), mod);
    int cmp = 0;
    if (fn == smtlib::BVSLT) {
        BigInt half = BigInt::pow2(w - 1);
        BigInt s0 = (u0 >= half) ? (u0 - mod) : u0;
        BigInt s1 = (u1 >= half) ? (u1 - mod) : u1;
        cmp = (s0 < s1) ? -1 : ((s0 > s1) ? 1 : 0);
    } else {
        cmp = (u0 < u1) ? -1 : ((u0 > u1) ? 1 : 0);
    }
    Sort* s2[2] = {c0->sort(), c0->sort()};
    FunctionSymbol* add_f = th_.get_function(smtlib::BVADD, s2);
    Term* one = bv_const_of(th_, BigInt(1), w);
    Term* res = nullptr;
    if (cmp == 0) res = th_.mk_eq(c0, c1);
    else if (cmp < 0) res = th_.mk_eq(th_.term(add_f, c0, one), c1);
    else res = th_.mk_eq(c0, th_.term(add_f, c1, one));

    work.pop_back();
    while (!work.empty()) {
        Term* par = work.back();
        work.pop_back();
        auto* pa = par->as_app();
        size_t idx = path.at(par);
        std::vector<Term*> args(pa->num_params());
        for (size_t i = 0; i < pa->num_params(); ++i) {
            args[i] = (i == idx) ? res : pa->param(i);
        }
        res = th_.term(pa->function(), args);
    }
    return res;
}

bool BvQuantSolver::emit_inverter_lemmas(size_t qi_idx, Term* body,
                                         const std::vector<TermVariable*>& vars,
                                         const std::unordered_map<TermVariable*, Term*>& ce_vals,
                                         const std::unordered_map<TermVariable*, Term*>& sym_vals) {
    Term* proxy = quants_[qi_idx].proxy;
    if (!inv_tried_quants_.insert(proxy).second) return false;

    BvInverter inverter(th_, fresh_ctr_, /*underdet=*/true);
    Term* neg_body = inverter.prepare_for_invert(th_.mk_not(body));

    std::vector<Term*> preds;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
    std::vector<Term*> st{neg_body};
    while (!st.empty() && preds.size() < 12) {
        Term* cur = st.back(); st.pop_back();
        if (!cur || !vis.insert(cur).second) continue;
        if (!cur->is_application()) continue;
        auto* a = cur->as_app();
        std::string_view fn = a->function()->name();
        if ((fn == smtlib::AND || fn == smtlib::OR) && a->num_params() >= 1) {
            for (Term* p : a->parameters()) st.push_back(p);
            continue;
        }
        if (fn == smtlib::NOT && a->num_params() == 1) {
            Term* inn = a->param(0);
            if (inn->is_application()) {
                std::string_view infn = inn->as_app()->function()->name();
                if ((infn == smtlib::EQUALS || infn == smtlib::DISTINCT || is_bv_cmp(infn)) &&
                    inn->as_app()->num_params() == 2) {
                    preds.push_back(cur);
                    continue;
                }
                if (infn == smtlib::OR || infn == smtlib::AND) {
                    for (Term* p : inn->as_app()->parameters()) st.push_back(th_.mk_not(p));
                    continue;
                }
            }
        }
        if ((fn == smtlib::EQUALS || fn == smtlib::DISTINCT || is_bv_cmp(fn)) &&
            a->num_params() == 2) {
            preds.push_back(cur);
        }
    }
    if (preds.empty()) return false;

    bool any_added = false;
    int emitted = 0;

    for (Term* raw_pred : preds) {
        if (emitted >= 4) break;
        if (term_req_ && term_req_->is_termination_requested()) throw BvTimeout{};

        std::unordered_map<TermVariable*, Term*> sm;
        std::vector<Term*> all_conds;
        bool found_any_inv = false;
        std::unordered_map<TermVariable*, Term*> var_vals = ce_vals;

        for (size_t i = 0; i < vars.size(); ++i) {
            TermVariable* tv = vars[i];
            if (!tv->sort()->is_bitvec_sort() || !term_uses_var(raw_pred, tv)) {
                sm[tv] = sym_vals.at(tv);
                continue;
            }
            std::unordered_map<TermVariable*, Term*> pin;
            for (size_t j = 0; j < vars.size(); ++j) {
                if (j < i) pin[vars[j]] = sm.at(vars[j]);
                else if (j > i) pin[vars[j]] = sym_vals.at(vars[j]);
            }
            Term* pinned_pred = pin.empty() ? raw_pred : inverter.prepare_for_invert(substitute_term(th_, raw_pred, pin));
            Term* proj = project_ic_bounds(pinned_pred, tv, inverter, var_vals);
            auto [inv_t, conds] = inverter.invert(proj, tv);
            if (!inv_t) {
                auto [inv2, conds2] = inverter.invert(pinned_pred, tv);
                inv_t = inv2;
                conds = std::move(conds2);
            }
            if (!inv_t) {
                sm[tv] = sym_vals.at(tv);
                continue;
            }
            bool too_big = term_dag_size(inv_t, 64) > 64;
            for (Term* c : conds) {
                if (term_dag_size(c, 64) > 64) { too_big = true; break; }
            }
            if (too_big || term_uses_var(inv_t, tv) || !inv_t->free_vars().empty()) {
                sm[tv] = sym_vals.at(tv);
                continue;
            }
            bool cond_has_fv = false;
            for (Term* c : conds) {
                if (!c->free_vars().empty()) { cond_has_fv = true; break; }
            }
            if (cond_has_fv) {
                sm[tv] = sym_vals.at(tv);
                continue;
            }
            sm[tv] = inv_t;
            all_conds.insert(all_conds.end(), conds.begin(), conds.end());
            found_any_inv = true;
        }
        if (found_any_inv) {
            if (emit_inst_lemma(qi_idx, sm, all_conds)) {
                any_added = true;
                ++emitted;
            }
        }
    }
    return any_added;
}

BvResult BvQuantSolver::solve(std::span<Term* const> assertions,
                              std::span<Term* const> assumptions,
                              std::string_view backend) {
    return solve(assertions, {}, {}, assumptions, backend, false, false);
}

BvResult BvQuantSolver::solve(std::span<Term* const> assertions,
                              std::span<const size_t> assertion_marks,
                              std::span<const std::string> assertion_names,
                              std::span<Term* const> assumptions,
                              std::string_view backend,
                              bool track_cores,
                              bool track_assumptions) {
    (void)assertion_marks;
    if (!can_handle(th_, assertions, assumptions)) {
        return BvResult::UNSUPPORTED;
    }
    reset();
    try {
        for (size_t i = 0; i < assertions.size(); ++i) {
            Term* a = assertions[i];
            if (!a) continue;
            Term* norm = normalize_and_abstract(a, /*allow_func_skolem=*/true);
            std::string nm = (i < assertion_names.size()) ? assertion_names[i] : std::string();
            if (!nm.empty() || emitted_lemmas_.insert(norm).second) {
                emitted_lemmas_.insert(norm);
                lemmas_.push_back(norm);
                lemma_names_.push_back(std::move(nm));
            }
        }

        std::vector<Term*> norm_assumps;
        std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> norm_to_orig_assump;
        norm_assumps.reserve(assumptions.size());
        for (Term* a : assumptions) {
            if (!a) continue;
            Term* norm = normalize_and_abstract(a, /*allow_func_skolem=*/true);
            norm_assumps.push_back(norm);
            norm_to_orig_assump[norm].push_back(a);
        }

        parent_ = std::make_unique<BvTheory>(th_, logger_, term_req_);
        const int max_rounds = 256;

        for (int round = 0; round < max_rounds; ++round) {
            if (term_req_ && term_req_->is_termination_requested()) return BvResult::UNKNOWN;

            BvResult pres = parent_->solve(lemmas_, {}, lemma_names_, norm_assumps, backend,
                                           track_cores, track_assumptions);
            if (pres == BvResult::UNSAT) {
                if (track_cores) unsat_core_names_ = parent_->unsat_core_names();
                if (track_assumptions) {
                    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
                    for (Term* na : parent_->unsat_assumptions()) {
                        auto it = norm_to_orig_assump.find(na);
                        if (it != norm_to_orig_assump.end()) {
                            for (Term* oa : it->second) {
                                if (seen.insert(oa).second) unsat_assumptions_.push_back(oa);
                            }
                        }
                    }
                }
                return BvResult::UNSAT;
            }
            if (pres != BvResult::SAT) return pres;

            bool emitted_skolem = false;
            std::vector<size_t> active_foralls;
            for (size_t i = 0; i < quants_.size(); ++i) {
                Term* pv = parent_->evaluate(quants_[i].proxy);
                if (pv == th_.false_term()) {
                    if (quants_[i].skolemized) continue;
                    quants_[i].skolemized = true;
                    std::unordered_map<TermVariable*, Term*> sm;
                    for (TermVariable* v : quants_[i].vars) {
                        FunctionSymbol* sf = th_.get_or_create_fresh_aux_fun(
                            "@bqsk_" + std::to_string(fresh_ctr_++), {}, v->sort());
                        sm[v] = th_.term(sf);
                    }
                    Term* sk_proxy = quants_[i].proxy;
                    Term* inst = substitute_term(th_, quants_[i].body, sm);
                    Term* abs_inst = normalize_and_abstract(inst, /*allow_func_skolem=*/false);
                    // Wait: (not (forall X B)) => exists X (not B); after Skolemization of X,
                    // any nested positive `forall` inside `(not B)` stays clean under `not`.
                    Term* sk_lem = th_.mk_implies(th_.mk_not(sk_proxy), th_.mk_not(abs_inst));
                    if (emitted_lemmas_.insert(sk_lem).second) {
                        lemmas_.push_back(sk_lem);
                        lemma_names_.emplace_back();
                        emitted_skolem = true;
                    }
                } else {
                    active_foralls.push_back(i);
                }
            }
            if (emitted_skolem) continue;
            if (active_foralls.empty()) return BvResult::SAT;

            // Build model-value -> ground-term map, preferring non-constant user terms on ties!
            std::unordered_map<Term*, std::vector<Term*>> val_to_gterms;
            for (const auto& [s, ts] : ground_terms_) {
                (void)s;
                for (Term* gt : ts) {
                    Term* gv = parent_->evaluate(gt);
                    val_to_gterms[gv].push_back(gt);
                }
            }
            for (auto& [_, ts] : val_to_gterms) {
                std::sort(ts.begin(), ts.end(), [&](Term* a, Term* b) {
                    uint32_t ca = sel_count_[a], cb = sel_count_[b];
                    if (ca != cb) return ca < cb;
                    bool ac = a->is_constant(), bc = b->is_constant();
                    if (ac != bc) return !ac; // prefer non-constant user ground terms!
                    return a->id() < b->id();
                });
            }

            bool added_lemma = false;
            bool mbqi_complete = true;
            size_t num_satisfied = 0;

            for (size_t qi_idx : active_foralls) {
                if (term_req_ && term_req_->is_termination_requested()) return BvResult::UNKNOWN;

                if (quants_[qi_idx].fully_expanded) {
                    ++num_satisfied;
                    continue;
                }
                if (!quants_[qi_idx].has_opaque_bound_var && !quants_[qi_idx].has_nested_quant) {
                    if (try_finite_expand(qi_idx)) {
                        added_lemma = true;
                        mbqi_complete = false;
                        continue;
                    }
                }

                const QuantInfo qi = quants_[qi_idx];

                // Opaque bound variables (U / Array): ground/default instantiation only.
                if (qi.has_opaque_bound_var) {
                    mbqi_complete = false;
                    std::unordered_map<TermVariable*, Term*> sm;
                    for (TermVariable* v : qi.vars) {
                        Sort* rs = v->sort()->real_sort();
                        auto it = ground_terms_.find(rs);
                        if (it != ground_terms_.end() && !it->second.empty()) {
                            Term* best = it->second[0];
                            for (Term* c : it->second) {
                                if (sel_count_[c] < sel_count_[best]) best = c;
                            }
                            sm[v] = best;
                            ++sel_count_[best];
                        } else {
                            sm[v] = parent_->default_value_for(rs);
                        }
                    }
                    if (emit_inst_lemma(qi_idx, sm)) added_lemma = true;
                    continue;
                }

                // Exact child MBQI check (using BvQuantSolver recursively up to depth 2 if nested quants remain!)
                bool model_ok = true;
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> u_tokens;
                Term* body_model = replace_model_terms(qi.body, *parent_, u_tokens, model_ok);
                if (!model_ok) {
                    mbqi_complete = false;
                    continue;
                }

                std::vector<Term*> mbqi_asserts;
                std::unordered_map<Sort*, std::vector<Term*>> u_by_sort;
                for (Term* ut : u_tokens) u_by_sort[ut->sort()->real_sort()].push_back(ut);
                for (const auto& [s, uts] : u_by_sort) {
                    (void)s;
                    if (uts.size() >= 2) mbqi_asserts.push_back(th_.mk_distinct(uts));
                }
                std::unordered_set<Term*> vis;
                std::vector<Term*> st{body_model};
                while (!st.empty()) {
                    Term* t = st.back(); st.pop_back();
                    if (!t || !vis.insert(t).second) continue;
                    if (t->is_quantified()) {
                        st.push_back(t->as_quant()->subformula());
                    } else if (t->is_application()) {
                        auto* a = t->as_app();
                        if (a->num_params() == 0 && a->function()->is_uninterpreted() &&
                            is_bv_or_bool(t->sort())) {
                            Term* mv = parent_->evaluate(t);
                            mbqi_asserts.push_back(th_.mk_eq(t, mv));
                        } else {
                            for (Term* p : a->parameters()) st.push_back(p);
                        }
                    }
                }
                std::vector<Term*> ics;
                std::unordered_map<TermVariable*, Term*> ic_map;
                ics.reserve(qi.vars.size());
                for (TermVariable* v : qi.vars) {
                    FunctionSymbol* icf = th_.get_or_create_fresh_aux_fun(
                        "@bqic_" + std::to_string(fresh_ctr_++), {}, v->sort());
                    Term* ic = th_.term(icf);
                    ics.push_back(ic);
                    ic_map[v] = ic;
                }
                Term* neg_inst = th_.mk_not(substitute_term(th_, body_model, ic_map));
                mbqi_asserts.push_back(neg_inst);

                BvResult cres = BvResult::UNKNOWN;
                std::function<Term*(Term*)> eval_child;
                std::unique_ptr<BvTheory> child_qf;
                std::unique_ptr<BvQuantSolver> child_q;
                if (qi.has_nested_quant) {
                    if (depth_ < 2) {
                        child_q = std::make_unique<BvQuantSolver>(th_, logger_, term_req_);
                        child_q->depth_ = depth_ + 1;
                        cres = child_q->solve(mbqi_asserts, {}, backend);
                        eval_child = [&](Term* t) { return child_q->evaluate(t); };
                    } else {
                        mbqi_complete = false;
                        continue;
                    }
                } else {
                    child_qf = std::make_unique<BvTheory>(th_, logger_, term_req_);
                    cres = child_qf->solve(mbqi_asserts, {}, backend);
                    eval_child = [&](Term* t) { return child_qf->evaluate(t); };
                }

                if (cres == BvResult::UNSAT) {
                    ++num_satisfied;
                    continue;
                }
                if (cres != BvResult::SAT) {
                    mbqi_complete = false;
                    // For nested quantifiers where recursive MBQI timed out/was unknown, still emit ground inst!
                    if (qi.has_nested_quant) {
                        std::unordered_map<TermVariable*, Term*> sm;
                        for (TermVariable* v : qi.vars) {
                            auto it = ground_terms_.find(v->sort()->real_sort());
                            if (it != ground_terms_.end() && !it->second.empty()) {
                                Term* best = it->second[0];
                                for (Term* c : it->second) if (sel_count_[c] < sel_count_[best]) best = c;
                                sm[v] = best;
                                ++sel_count_[best];
                            } else {
                                sm[v] = parent_->default_value_for(v->sort()->real_sort());
                            }
                        }
                        if (emit_inst_lemma(qi_idx, sm)) added_lemma = true;
                    }
                    continue;
                }

                std::unordered_map<TermVariable*, Term*> ce_vals;
                std::unordered_map<TermVariable*, Term*> sym_vals;
                for (size_t k = 0; k < qi.vars.size(); ++k) {
                    Term* mv = eval_child(ics[k]);
                    if (!mv) mv = parent_->default_value_for(qi.vars[k]->sort()->real_sort());
                    ce_vals[qi.vars[k]] = mv;
                    auto git = val_to_gterms.find(mv);
                    if (git != val_to_gterms.end() && !git->second.empty()) {
                        sym_vals[qi.vars[k]] = git->second.front();
                        ++sel_count_[git->second.front()];
                    } else {
                        sym_vals[qi.vars[k]] = mv;
                    }
                }

                // 1) Bitwuzla symbolic value matching (non-constant user terms preferred!)
                bool this_added = emit_inst_lemma(qi_idx, sym_vals);

                // 2) Bitwuzla BvInverter (Tables 3-7 + underdet + quant_ic_bounds + acyclic inv_deps)
                if (!qi.has_nested_quant && round >= 1 && round <= 12) {
                    if (emit_inverter_lemmas(qi_idx, qi.body, qi.vars, ce_vals, sym_vals)) {
                        this_added = true;
                    }
                }

                // 2b) Direct & bitwise-complement matching for masked undef refinement (Alive2):
                //     for each BV var, try both `gt` and `(bvnot gt)` for free ground constants in qi.body.
                if (!qi.has_nested_quant && round >= 1 && bvnot_tried_quants_.insert(qi.proxy).second) {
                    std::unordered_map<uint32_t, std::vector<Term*>> body_bv_consts;
                    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_t;
                    std::vector<Term*> bst{qi.body};
                    bool has_bitwise = false;
                    while (!bst.empty()) {
                        Term* cur = bst.back(); bst.pop_back();
                        if (!cur || !seen_t.insert(cur).second) continue;
                        if (cur->is_application()) {
                            auto* ca = cur->as_app();
                            std::string_view fn = ca->function()->name();
                            if (fn == smtlib::BVAND || fn == smtlib::BVOR || fn == smtlib::BVXOR) has_bitwise = true;
                            if (ca->num_params() == 0 && ca->function()->is_uninterpreted() &&
                                cur->sort()->is_bitvec_sort() &&
                                !is_internal_bv_aux_name(fn)) {
                                body_bv_consts[cur->sort()->bitvec_width()].push_back(cur);
                            } else {
                                for (Term* p : ca->parameters()) bst.push_back(p);
                            }
                        }
                    }
                    if (has_bitwise && !body_bv_consts.empty()) {
                        std::unordered_map<TermVariable*, Term*> nsm = sym_vals;
                        int emitted_n = 0;
                        for (TermVariable* tv : qi.vars) {
                            if (!tv->sort()->is_bitvec_sort()) continue;
                            uint32_t tw = tv->sort()->bitvec_width();
                            auto bit = body_bv_consts.find(tw);
                            if (bit == body_bv_consts.end()) continue;
                            Sort* s1[1] = {tv->sort()};
                            FunctionSymbol* notf = th_.get_function(smtlib::BVNOT, s1);
                            for (size_t gi = 0; gi < bit->second.size() && emitted_n < 8; ++gi) {
                                nsm[tv] = bit->second[gi];
                                if (emit_inst_lemma(qi_idx, nsm)) {
                                    this_added = true;
                                    ++emitted_n;
                                }
                                if (emitted_n < 8) {
                                    nsm[tv] = th_.term(notf, bit->second[gi]);
                                    if (emit_inst_lemma(qi_idx, nsm)) {
                                        this_added = true;
                                        ++emitted_n;
                                    }
                                }
                            }
                            nsm[tv] = sym_vals.at(tv);
                        }
                    }
                }

                // 3) Fall back to concrete counterexample value if symbolic instantiation was a duplicate
                if (!this_added) {
                    this_added = emit_inst_lemma(qi_idx, ce_vals);
                }

                if (this_added) added_lemma = true;
                else mbqi_complete = false;
            }

            if (mbqi_complete && num_satisfied == active_foralls.size()) {
                return BvResult::SAT;
            }
            if (!added_lemma) return BvResult::UNKNOWN;
        }
        return BvResult::UNKNOWN;
    } catch (const BvTimeout&) {
        reset();
        return BvResult::UNKNOWN;
    }
}

Term* BvQuantSolver::evaluate(Term* term) {
    if (!parent_) return nullptr;
    return parent_->evaluate(term);
}

std::string BvQuantSolver::format_model(std::span<Term* const> assertions) {
    if (!parent_) return "()";
    (void)assertions;
    std::string raw = parent_->format_model(assertions);
    std::string out = "(\n";
    size_t pos = 0;
    while (pos < raw.size()) {
        size_t nl = raw.find('\n', pos);
        std::string_view line = (nl == std::string::npos) ? std::string_view(raw).substr(pos)
                                                          : std::string_view(raw).substr(pos, nl - pos);
        if (line.find("(define-fun @bq") == std::string_view::npos &&
            line.find("(define-fun |@bq") == std::string_view::npos &&
            line != "(" && line != ")" && !line.empty()) {
            out.append(line);
            out.push_back('\n');
        }
        if (nl == std::string::npos) break;
        pos = nl + 1;
    }
    out.push_back(')');
    return out;
}

} // namespace smtinterpol::bv
