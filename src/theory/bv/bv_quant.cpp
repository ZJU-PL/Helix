#include "theory/bv/bv_quant.hpp"
#include "convert/lambda_lift.hpp"
#include "logic/bigint.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "theory/bv/aig.hpp"
#include "theory/bv/fast_bv.hpp"
#include "theory/fp/fp_rewriter.hpp"

#include <algorithm>
#include <array>
#include <functional>
#include <map>

namespace helix::bv {

struct GroundPatternIndex {
    std::unordered_map<FunctionSymbol*, std::vector<Term*>> by_fn;
    std::unordered_map<Term*, std::unordered_set<Term*, TermPtrHash, TermPtrEq>, TermPtrHash, TermPtrEq> eq_linked_syms;
    size_t total_terms = 0;
    bool built = false;
};

namespace {

bool is_comm_bv_binop(std::string_view fn) noexcept {
    return fn == smtlib::BVADD || fn == smtlib::BVMUL ||
           fn == smtlib::BVAND || fn == smtlib::BVOR || fn == smtlib::BVXOR ||
           fn == smtlib::BVNAND || fn == smtlib::BVNOR || fn == smtlib::BVXNOR;
}

bool is_data_term(const Term* t) noexcept {
    if (!t || !t->is_application()) return false;
    if (t->as_app()->num_params() == 0) return false;
    Sort* rs = t->sort() ? t->sort()->real_sort() : nullptr;
    return rs && !rs->is_bool_sort();
}

void collect_user_syms(Term* root, std::unordered_set<Term*, TermPtrHash, TermPtrEq>& out, size_t limit = 64) {
    if (!root || out.size() >= limit) return;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
    std::vector<Term*> st{root};
    while (!st.empty() && out.size() < limit) {
        Term* t = st.back(); st.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_quantified()) continue;
        if (t->is_annotated()) { st.push_back(t->as_annot()->subterm()); continue; }
        if (!t->is_application()) continue;
        auto* a = t->as_app();
        if (a->num_params() == 0 && a->function()->is_uninterpreted()) {
            std::string_view nm = a->function()->name();
            if (nm.rfind("@bq", 0) != 0 && nm.rfind("@bv", 0) != 0) {
                out.insert(t);
            }
            continue;
        }
        for (Term* p : a->parameters()) st.push_back(p);
    }
}

bool has_disallowed_aux_const(Term* root) {
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
    std::vector<Term*> st{root};
    while (!st.empty()) {
        Term* t = st.back(); st.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (!t->free_vars().empty()) return true;
        if (!t->is_application()) continue;
        auto* a = t->as_app();
        if (a->num_params() == 0 && a->function()->is_uninterpreted()) {
            std::string_view nm = a->function()->name();
            if (nm.rfind("@bqsk_", 0) != 0 && (nm.rfind("@bq", 0) == 0 || nm.rfind("@bv", 0) == 0)) {
                return true;
            }
        } else {
            for (Term* p : a->parameters()) st.push_back(p);
        }
    }
    return false;
}

bool match_pattern_rec(Term* pat, Term* gnd,
                       const std::unordered_set<TermVariable*>& bvars,
                       std::unordered_map<TermVariable*, Term*>& binding,
                       int depth, int& budget) {
    if (depth > 12 || --budget <= 0 || !pat || !gnd) return false;
    if (pat->sort() != gnd->sort()) return false;
    if (pat->is_variable()) {
        TermVariable* tv = pat->as_var();
        if (bvars.count(tv)) {
            if (has_disallowed_aux_const(gnd)) return false;
            auto it = binding.find(tv);
            if (it != binding.end()) return it->second == gnd;
            binding.emplace(tv, gnd);
            return true;
        }
        return pat == gnd;
    }
    if (pat->is_constant() || gnd->is_constant()) return pat == gnd;
    if (!pat->is_application() || !gnd->is_application()) return pat == gnd;
    auto* pa = pat->as_app();
    auto* ga = gnd->as_app();
    if (pa->function() != ga->function() || pa->num_params() != ga->num_params()) return false;
    size_t n = pa->num_params();
    if (n == 0) return pat == gnd;
    auto saved = binding;
    bool ok = true;
    for (size_t i = 0; i < n; ++i) {
        if (!match_pattern_rec(pa->param(i), ga->param(i), bvars, binding, depth + 1, budget)) {
            ok = false;
            break;
        }
    }
    if (ok) return true;
    binding = std::move(saved);
    if (n == 2 && is_comm_bv_binop(pa->function()->name())) {
        saved = binding;
        if (match_pattern_rec(pa->param(0), ga->param(1), bvars, binding, depth + 1, budget) &&
            match_pattern_rec(pa->param(1), ga->param(0), bvars, binding, depth + 1, budget)) {
            return true;
        }
        binding = std::move(saved);
    }
    return false;
}

bool is_bv_or_bool(const Sort* s) noexcept {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    return rs->is_bool_sort() || rs->is_bitvec_sort();
}

bool is_bitblasted_sort(const Sort* s) noexcept {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    return rs->is_bool_sort() || rs->is_bitvec_sort() ||
           rs->is_fp_sort() || rs->is_rm_sort();
}

bool is_supported_sort(const Sort* s) {
    if (!s) return false;
    std::vector<const Sort*> st{s};
    while (!st.empty()) {
        const Sort* cur = st.back()->real_sort();
        st.pop_back();
        if (cur->is_int_sort() || cur->is_real_sort() || cur->is_datatype_sort()) return false;
        if (cur->is_bool_sort() || cur->is_bitvec_sort() ||
            cur->is_fp_sort() || cur->is_rm_sort()) continue;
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
    // Skolem functions (`@bqskf_`), FP internal helpers (`@fp`), and model tokens (`@bv*`).
    if (nm.rfind("@bqsk_", 0) == 0) return false;
    return nm.rfind("@bq", 0) == 0 || nm.rfind("@bv", 0) == 0 || nm.rfind("@fp", 0) == 0;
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
    return !rs->is_bool_sort() && !rs->is_bitvec_sort() &&
           !rs->is_array_sort() && !rs->is_fp_sort() && !rs->is_rm_sort();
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
    source_lemmas_.clear();
    lemma_names_.clear();
    emitted_lemmas_.clear();
    user_consts_.clear();
    skolem_consts_.clear();
    skolem_set_.clear();
    skolem_def_syms_.clear();
    unsat_core_names_.clear();
    unsat_assumptions_.clear();
    ground_terms_.clear();
    ground_seen_.clear();
    sel_count_.clear();
    ic_inst_count_.clear();
    boundary_widths_done_.clear();
    inv_tried_quants_.clear();
    bvnot_tried_quants_.clear();
    skolem_tried_count_.clear();
    pat_tried_.clear();
    alpha_var_pool_.clear();
    lam_aliases_.clear();
    fp_ieee_bv_map_.clear();
    pending_fp_bv_axioms_.clear();
    fresh_ctr_ = 0;
}

bool BvQuantSolver::can_handle(const Theory& th,
                               std::span<Term* const> assertions,
                               std::span<Term* const> assumptions) {
    if (!th.logic().is_bit_vector() && !th.logic().is_floating_point()) return false;
    auto scan = fp::scan_pure_bv_fp(assertions, assumptions,
                                    /*allow_quant=*/true, /*allow_lambda=*/true);
    return scan.supported && scan.saw_quant;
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
            Sort* ts = t->sort()->real_sort();
            if (ts->is_bitvec_sort()) {
                ensure_boundary_terms(ts->bitvec_width());
            } else if (ts->is_fp_sort()) {
                uint32_t eb = ts->fp_exp_width();
                uint32_t sb = ts->fp_sig_width();
                for (Term* bc : {static_cast<Term*>(th_.fp_pos_zero(eb, sb)),
                                 static_cast<Term*>(th_.fp_neg_zero(eb, sb)),
                                 static_cast<Term*>(th_.fp_pos_inf(eb, sb)),
                                 static_cast<Term*>(th_.fp_neg_inf(eb, sb)),
                                 static_cast<Term*>(th_.fp_nan(eb, sb))}) {
                    if (ground_seen_.insert(bc).second) ground_terms_[ts].push_back(bc);
                }
            } else if (ts->is_rm_sort()) {
                for (fp::RoundingMode rm : {fp::RoundingMode::RNE, fp::RoundingMode::RNA,
                                            fp::RoundingMode::RTP, fp::RoundingMode::RTN,
                                            fp::RoundingMode::RTZ}) {
                    Term* rc = th_.rm_const(rm);
                    if (ground_seen_.insert(rc).second) ground_terms_[ts].push_back(rc);
                }
            }
            bool is_proxy = quant_to_idx_.count(t) > 0;
            if (!is_proxy && ground_seen_.insert(t).second) {
                ground_terms_[ts].push_back(t);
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
    if (term_req_ && term_req_->is_termination_requested()) throw BvTimeout{};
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

    // 2. (forall X (ite c A B)) <=> (forall X_dep (ite c (forall X_indep A) (forall X_indep B)))
    //    where X_indep are variables in X that do not appear in condition c.
    if (fn == smtlib::ITE && app->num_params() == 3 && body->sort()->is_bool_sort()) {
        std::unordered_set<TermVariable*> uset(used.begin(), used.end());
        auto c_vars_vec = collect_target_vars(app->param(0), uset);
        std::unordered_set<TermVariable*> c_vars(c_vars_vec.begin(), c_vars_vec.end());
        std::vector<TermVariable*> dep, indep;
        for (TermVariable* v : used) {
            if (c_vars.count(v)) dep.push_back(v);
            else indep.push_back(v);
        }
        if (!indep.empty()) {
            Term* ite_pushed = th_.mk_ite(app->param(0),
                                          miniscope_forall(indep, app->param(1)),
                                          miniscope_forall(indep, app->param(2)));
            if (dep.empty()) return ite_pushed;
            return th_.quantified_formula(QuantifiedFormula::FORALL, dep, ite_pushed);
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
                std::map<uint32_t, std::vector<Term*>> comps;
                std::map<uint32_t, std::unordered_set<TermVariable*>> comp_vsets;
                for (size_t i : dep_idxs) {
                    uint32_t r = find(static_cast<uint32_t>(i));
                    comps[r].push_back(parts[i]);
                    for (TermVariable* v : collect_target_vars(parts[i], uset)) {
                        comp_vsets[r].insert(v);
                    }
                }
                if (!indep.empty() || comps.size() >= 2) {
                    std::vector<Term*> out = std::move(indep);
                    for (auto& [r, cparts] : comps) {
                        Term* sub = (cparts.size() == 1) ? cparts[0] : th_.mk_or(cparts);
                        std::vector<TermVariable*> comp_vars;
                        const auto& cvs = comp_vsets[r];
                        for (TermVariable* v : used) {
                            if (cvs.count(v)) comp_vars.push_back(v);
                        }
                        out.push_back(miniscope_forall(comp_vars, sub));
                    }
                    return (out.size() == 1) ? out[0] : th_.mk_or(out);
                }
            }
        }
    }

    // Deduplicate n-ary `=` and detect duplicate args in `distinct` before trivial falsehood checks.
    if (fn == smtlib::DISTINCT && app->num_params() >= 2) {
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_d;
        for (Term* p : app->parameters()) {
            if (!seen_d.insert(p).second) return th_.false_term();
        }
    }
    if (fn == smtlib::EQUALS && app->num_params() >= 2) {
        std::vector<Term*> uniq;
        uniq.reserve(app->num_params());
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_e;
        for (Term* p : app->parameters()) {
            if (seen_e.insert(p).second) uniq.push_back(p);
        }
        if (uniq.size() == 1) return th_.true_term();
        if (uniq.size() < app->num_params()) {
            return miniscope_forall(used, th_.term(app->function(), uniq));
        }
    }
    if (fn == smtlib::NOT && app->num_params() == 1 && app->param(0)->is_application()) {
        auto* ia = app->param(0)->as_app();
        std::string_view ifn = ia->function()->name();
        if (ifn == smtlib::DISTINCT && ia->num_params() >= 2) {
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_d;
            for (Term* p : ia->parameters()) {
                if (!seen_d.insert(p).second) return th_.true_term();
            }
        }
        if (ifn == smtlib::EQUALS && ia->num_params() >= 2) {
            std::vector<Term*> uniq;
            uniq.reserve(ia->num_params());
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_e;
            for (Term* p : ia->parameters()) {
                if (seen_e.insert(p).second) uniq.push_back(p);
            }
            if (uniq.size() == 1) return th_.false_term();
            if (uniq.size() < ia->num_params()) {
                return miniscope_forall(used, th_.mk_not(th_.term(ia->function(), uniq)));
            }
        }
    }

    // Trivial universal falsehoods over a non-singleton BV domain (width >= 1):
    //   (forall ((v BVw)) (= v t))  /  (forall ((v BVw)) (distinct v t))  (v not free in t)
    //   (forall ((v BVw)) (not (= v t)))  (v not free in t)
    if (used.size() == 1 && used[0]->sort()->real_sort()->is_bitvec_sort() &&
        used[0]->sort()->real_sort()->bitvec_width() >= 1) {
        TermVariable* v = used[0];
        if ((fn == smtlib::EQUALS || fn == smtlib::DISTINCT) && app->num_params() == 2) {
            if ((app->param(0) == v && !term_uses_var(app->param(1), v)) ||
                (app->param(1) == v && !term_uses_var(app->param(0), v))) {
                return th_.false_term();
            }
        }
        if (fn == smtlib::NOT && app->num_params() == 1 && app->param(0)->is_application()) {
            auto* ia = app->param(0)->as_app();
            if (ia->function()->name() == smtlib::EQUALS && ia->num_params() == 2) {
                if ((ia->param(0) == v && !term_uses_var(ia->param(1), v)) ||
                    (ia->param(1) == v && !term_uses_var(ia->param(0), v))) {
                    return th_.false_term();
                }
            }
        }
    }

    return th_.quantified_formula(QuantifiedFormula::FORALL, used, body);
}

Term* BvQuantSolver::get_or_create_fp_ieee_bv(Term* fp_term) {
    if (auto it = fp_ieee_bv_map_.find(fp_term); it != fp_ieee_bv_map_.end()) {
        return it->second;
    }
    Sort* rs = fp_term->sort()->real_sort();
    uint32_t eb = rs->fp_exp_width();
    uint32_t sb = rs->fp_sig_width();
    uint32_t w = eb + sb;
    if (fp_term->is_constant()) {
        Term* bv_c = th_.bitvec_const(fp_term->as_const()->as_bigint(), w);
        fp_ieee_bv_map_.emplace(fp_term, bv_c);
        return bv_c;
    }
    Sort* bv_s = th_.get_bitvec_sort(w);
    FunctionSymbol* fn = th_.get_or_create_fresh_aux_fun(
        "@bqfpbv_" + std::to_string(fresh_ctr_++), {}, bv_s);
    Term* bv_x = th_.term(fn);
    fp_ieee_bv_map_.emplace(fp_term, bv_x);

    // Conservative definitional extension:
    //   (=> (not (fp.isNaN X)) (= ((_ to_fp eb sb) bv_X) X))
    // Every non-NaN FP value has a unique IEEE bit-vector representation, so this
    // preserves SAT/UNSAT identically across all polarities.
    std::string ebs = std::to_string(eb);
    std::string sbs = std::to_string(sb);
    std::string_view idx[2] = {ebs, sbs};
    Term* bv_arg[1] = {bv_x};
    Term* to_fp_bv = th_.term(smtlib::TO_FP, idx, nullptr, bv_arg);
    Term* fp_arg[1] = {fp_term};
    Term* is_nan = th_.term(smtlib::FP_IS_NAN, fp_arg);
    Term* ax = th_.mk_or(is_nan, th_.mk_eq(to_fp_bv, fp_term));
    pending_fp_bv_axioms_.push_back(ax);
    return bv_x;
}

void BvQuantSolver::drain_fp_bv_axioms() {
    while (!pending_fp_bv_axioms_.empty()) {
        std::vector<Term*> batch;
        batch.swap(pending_fp_bv_axioms_);
        for (Term* ax : batch) {
            if (emitted_lemmas_.insert(ax).second) {
                lemmas_.push_back(ax);
                source_lemmas_.push_back(ax);
                lemma_names_.emplace_back();
            }
        }
    }
}

Term* BvQuantSolver::preprocess_quant(Term* root, bool allow_func_skolem) {
    // Polarity-aware recursive preprocessor:
    //   - Converts `exists vars B` -> `(not (forall vars (not B)))`
    //   - Pushes negations + rewrites quantifier bodies with BvRewriter
    //   - Applies functional Skolemization for positive nested existentials (`pol == -1` inside `forall`)
    //   - Applies Bitwuzla generalized DER + bijective inverse elimination (`underdet = false`)
    //   - Applies connected-component miniscoping (`and` / `ite` / `or`)
    std::vector<TermVariable*> outer_foralls;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> closed_memo[3]; // indexed by pol + 1
    int fp_split_budget = 16;

    std::function<Term*(Term*, int)> go = [&](Term* t, int pol) -> Term* {
        if (term_req_ && term_req_->is_termination_requested()) throw BvTimeout{};
        if (!t) return t;
        while (t->is_annotated()) t = t->as_annot()->subterm();
        if (t == th_.true_term() || t == th_.false_term() || t->is_constant() || t->is_variable()) {
            return t;
        }
        const bool can_memo = outer_foralls.empty();
        if (can_memo) {
            auto& cm = closed_memo[pol + 1];
            if (auto it = cm.find(t); it != cm.end()) return it->second;
        }
        auto store_memo = [&](Term* r) -> Term* {
            if (can_memo) closed_memo[pol + 1][t] = r;
            return r;
        };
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

            // Array-quantifier preprocessing:
            //   1) Expand read-over-write & push select through ite for terms referencing bound array vars.
            //   2) Lift ite out of Boolean predicates (so miniscoping & scalarization expose pure BV branches).
            //   3) Eliminate bound array vars pinned by `target = store(... (store base k a) ...)` (array DER).
            //   4) Scalarize bound array vars appearing only as `select(a, i_1..i_k)` into fresh element vars.
            std::vector<TermVariable*> cur_vars = vars;
            bool has_arr_var = false;
            for (TermVariable* v : cur_vars) {
                if (v->sort()->real_sort()->is_array_sort()) { has_arr_var = true; break; }
            }
            if (has_arr_var) {
                std::unordered_set<TermVariable*> arr_vset;
                for (TermVariable* v : cur_vars) {
                    if (v->sort()->real_sort()->is_array_sort()) arr_vset.insert(v);
                }
                auto is_bv_pred = [](std::string_view fn) noexcept {
                    return fn == smtlib::EQUALS || fn == smtlib::DISTINCT ||
                           fn == smtlib::BVULT || fn == smtlib::BVULE ||
                           fn == smtlib::BVUGT || fn == smtlib::BVUGE ||
                           fn == smtlib::BVSLT || fn == smtlib::BVSLE ||
                           fn == smtlib::BVSGT || fn == smtlib::BVSGE;
                };
                auto has_any_var = [](Term* root, const std::unordered_set<TermVariable*>& vs) -> bool {
                    return !collect_target_vars(root, vs).empty();
                };
                // 1) Read-over-write + push select through ite (bounded)
                int row_budget = 48;
                for (int round = 0; round < 6 && row_budget > 0; ++round) {
                    bool changed = false;
                    std::unordered_set<TermVariable*> bset(cur_vars.begin(), cur_vars.end());
                    Term* next = transform_term(th_, pbody, [&](Term* u) -> Term* {
                        if (row_budget <= 0 || !u->is_application()) return u;
                        auto* a = u->as_app();
                        if (a->function()->name() != smtlib::SELECT || a->num_params() != 2) return u;
                        Term* base = a->param(0);
                        Term* idx = a->param(1);
                        if (!base->is_application()) return u;
                        auto* ba = base->as_app();
                        std::string_view bfn = ba->function()->name();
                        if (bfn == smtlib::STORE && ba->num_params() == 3) {
                            if (!has_any_var(base, arr_vset) && !has_any_var(idx, arr_vset) &&
                                !has_any_var(base, bset)) {
                                return u;
                            }
                            Term* eq = rewriter_.rewrite(th_.mk_eq(ba->param(1), idx), {}, term_req_);
                            --row_budget;
                            changed = true;
                            if (eq == th_.true_term()) return ba->param(2);
                            if (eq == th_.false_term()) return th_.term(a->function(), ba->param(0), idx);
                            return th_.mk_ite(eq, ba->param(2), th_.term(a->function(), ba->param(0), idx));
                        }
                        if (bfn == smtlib::ITE && ba->num_params() == 3) {
                            --row_budget;
                            changed = true;
                            Term* s_then = th_.term(a->function(), ba->param(1), idx);
                            Term* s_else = th_.term(a->function(), ba->param(2), idx);
                            return th_.mk_ite(ba->param(0), s_then, s_else);
                        }
                        return u;
                    }, [&]() { return term_req_ && term_req_->is_termination_requested(); });
                    if (!next) return nullptr;
                    pbody = rewriter_.rewrite(next, {}, term_req_);
                    if (!changed) break;
                }
                pbody = push_negations(pbody);

                // 2) Lift ite out of Boolean predicates / negation (bounded)
                int lift_budget = 24;
                for (int round = 0; round < 4 && lift_budget > 0; ++round) {
                    bool changed = false;
                    Term* next = transform_term(th_, pbody, [&](Term* u) -> Term* {
                        if (lift_budget <= 0 || !u->is_application()) return u;
                        auto* a = u->as_app();
                        std::string_view fn = a->function()->name();
                        if (fn == smtlib::NOT && a->num_params() == 1 && a->param(0)->is_application() &&
                            a->param(0)->as_app()->function()->name() == smtlib::ITE &&
                            a->param(0)->as_app()->num_params() == 3) {
                            auto* ia = a->param(0)->as_app();
                            --lift_budget;
                            changed = true;
                            return th_.mk_ite(ia->param(0), th_.mk_not(ia->param(1)), th_.mk_not(ia->param(2)));
                        }
                        if (!is_bv_pred(fn) || a->num_params() != 2) return u;
                        for (size_t i = 0; i < 2; ++i) {
                            if (a->param(i)->is_application() &&
                                a->param(i)->as_app()->function()->name() == smtlib::ITE &&
                                a->param(i)->as_app()->num_params() == 3) {
                                auto* ia = a->param(i)->as_app();
                                Term* l_then = (i == 0) ? ia->param(1) : a->param(0);
                                Term* r_then = (i == 1) ? ia->param(1) : a->param(1);
                                Term* l_else = (i == 0) ? ia->param(2) : a->param(0);
                                Term* r_else = (i == 1) ? ia->param(2) : a->param(1);
                                --lift_budget;
                                changed = true;
                                return th_.mk_ite(ia->param(0),
                                                  th_.term(a->function(), l_then, r_then),
                                                  th_.term(a->function(), l_else, r_else));
                            }
                        }
                        return u;
                    }, [&]() { return term_req_ && term_req_->is_termination_requested(); });
                    if (!next) return nullptr;
                    pbody = rewriter_.rewrite(next, {}, term_req_);
                    if (!changed) break;
                }
                pbody = push_negations(pbody);

                // 2b) Existential store-chain elimination (before single-var Array DER):
                //     (forall v1..vk. D | store^k(A, i_r -> e_r) != B)
                //       <=> D | store^k(A, i_r -> (e_r is v_r ? select(B, i_r) : e_r)) != B
                //     Works even when store indices alias or some outer values are non-variable terms.
                {
                    std::vector<Term*> disj;
                    flatten_op(pbody, smtlib::OR, disj);
                    bool sc_changed = false;
                    for (size_t di = 0; di < disj.size() && !sc_changed; ++di) {
                        Term* d = disj[di];
                        Term *lhs = nullptr, *rhs = nullptr;
                        if (d->is_application() && d->as_app()->function()->name() == smtlib::DISTINCT &&
                            d->as_app()->num_params() == 2) {
                            lhs = d->as_app()->param(0);
                            rhs = d->as_app()->param(1);
                        } else if (d->is_application() && d->as_app()->function()->name() == smtlib::NOT &&
                                   d->as_app()->num_params() == 1 && d->as_app()->param(0)->is_application() &&
                                   d->as_app()->param(0)->as_app()->function()->name() == smtlib::EQUALS &&
                                   d->as_app()->param(0)->as_app()->num_params() == 2) {
                            lhs = d->as_app()->param(0)->as_app()->param(0);
                            rhs = d->as_app()->param(0)->as_app()->param(1);
                        } else {
                            continue;
                        }
                        if (!lhs->sort()->real_sort()->is_array_sort()) continue;
                        auto try_chain = [&](Term* chain, Term* target) -> Term* {
                            struct Step { Term* idx; Term* val; bool elim; };
                            std::vector<Step> steps;
                            std::unordered_set<TermVariable*> elim_vs;
                            std::unordered_set<TermVariable*> seen_vs;
                            Term* cur = chain;
                            while (cur && cur->is_application() &&
                                   cur->as_app()->function()->name() == smtlib::STORE &&
                                   cur->as_app()->num_params() == 3) {
                                Term* idx = cur->as_app()->param(1);
                                Term* val = cur->as_app()->param(2);
                                bool is_ev = false;
                                if (val->is_variable() && arr_vset.count(val->as_var()) &&
                                    !seen_vs.count(val->as_var())) {
                                    is_ev = true;
                                    seen_vs.insert(val->as_var());
                                    elim_vs.insert(val->as_var());
                                }
                                steps.push_back({idx, val, is_ev});
                                cur = cur->as_app()->param(0);
                            }
                            if (elim_vs.empty()) return nullptr;
                            for (TermVariable* tv : elim_vs) {
                                if (term_uses_var(cur, tv) || term_uses_var(target, tv)) return nullptr;
                            }
                            for (const auto& s : steps) {
                                for (TermVariable* tv : elim_vs) {
                                    if (term_uses_var(s.idx, tv)) return nullptr;
                                    if (!s.elim && term_uses_var(s.val, tv)) return nullptr;
                                }
                            }
                            for (size_t dj = 0; dj < disj.size(); ++dj) {
                                if (dj == di) continue;
                                for (TermVariable* tv : elim_vs) {
                                    if (term_uses_var(disj[dj], tv)) return nullptr;
                                }
                            }
                            Sort* asort = target->sort()->real_sort();
                            FunctionSymbol* sel_f = th_.get_select_fun(asort);
                            FunctionSymbol* st_f = chain->as_app()->function();
                            Term* acc = cur;
                            for (auto it = steps.rbegin(); it != steps.rend(); ++it) {
                                Term* nv = it->elim ? th_.term(sel_f, target, it->idx) : it->val;
                                acc = th_.term(st_f, std::array<Term*, 3>{acc, it->idx, nv});
                            }
                            return th_.mk_not(th_.mk_eq(acc, target));
                        };
                        Term* rep = try_chain(lhs, rhs);
                        if (!rep) rep = try_chain(rhs, lhs);
                        if (rep) {
                            disj[di] = rep;
                            sc_changed = true;
                        }
                    }
                    if (sc_changed) {
                        pbody = push_negations(rewriter_.rewrite(th_.mk_or(disj), {}, term_req_));
                        std::vector<TermVariable*> kept;
                        for (TermVariable* v : cur_vars) {
                            if (term_uses_var(pbody, v)) kept.push_back(v);
                        }
                        cur_vars = std::move(kept);
                    }
                }

                // 3) Array DER: in (forall a ... (not (= target (store ... (store base k a) ...))) ...),
                //    if every outer store index is provably distinct from k and a is not in target,
                //    substitute a := (select target k).
                {
                    std::vector<Term*> disj;
                    flatten_op(pbody, smtlib::OR, disj);
                    std::unordered_map<TermVariable*, Term*> arr_der;
                    auto match_store_var = [&](Term* target, Term* store_expr) -> std::pair<TermVariable*, Term*> {
                        std::vector<Term*> outer_idxs;
                        Term* cur = store_expr;
                        while (cur->is_application() && cur->as_app()->function()->name() == smtlib::STORE &&
                               cur->as_app()->num_params() == 3) {
                            auto* sa = cur->as_app();
                            Term* idx = sa->param(1);
                            Term* val = sa->param(2);
                            if (val->is_variable() && arr_vset.count(val->as_var()) &&
                                !term_uses_var(idx, val->as_var()) && !term_uses_var(target, val->as_var())) {
                                bool distinct_from_outer = true;
                                for (Term* oidx : outer_idxs) {
                                    Term* eq = rewriter_.rewrite(th_.mk_eq(oidx, idx), {}, term_req_);
                                    if (eq != th_.false_term()) { distinct_from_outer = false; break; }
                                }
                                if (distinct_from_outer) {
                                    Sort* asort = target->sort()->real_sort();
                                    return {val->as_var(), th_.term(th_.get_select_fun(asort), target, idx)};
                                }
                            }
                            outer_idxs.push_back(idx);
                            cur = sa->param(0);
                        }
                        return {nullptr, nullptr};
                    };
                    for (Term* d : disj) {
                        if (!d->is_application() || d->as_app()->function()->name() != smtlib::NOT ||
                            d->as_app()->num_params() != 1) continue;
                        Term* inner = d->as_app()->param(0);
                        if (!inner->is_application() || inner->as_app()->function()->name() != smtlib::EQUALS ||
                            inner->as_app()->num_params() != 2) continue;
                        Term* lhs = inner->as_app()->param(0);
                        Term* rhs = inner->as_app()->param(1);
                        if (!lhs->sort()->real_sort()->is_array_sort()) continue;
                        auto [v1, r1] = match_store_var(lhs, rhs);
                        if (v1 && !arr_der.count(v1)) { arr_der[v1] = r1; continue; }
                        auto [v2, r2] = match_store_var(rhs, lhs);
                        if (v2 && !arr_der.count(v2)) { arr_der[v2] = r2; }
                    }
                    if (!arr_der.empty()) {
                        // DFS back-edge cycle breaking so acyclic array DER chains both eliminate.
                        std::unordered_set<TermVariable*> keys;
                        for (const auto& [v, _] : arr_der) keys.insert(v);
                        std::unordered_map<TermVariable*, std::vector<TermVariable*>> deps;
                        for (const auto& [v, rhs] : arr_der) deps[v] = collect_target_vars(rhs, keys);
                        std::unordered_map<TermVariable*, uint8_t> color; // 0=unvisited, 1=visiting, 2=done
                        std::unordered_set<TermVariable*> dropped;
                        auto dfs_cyc = [&](auto& self, TermVariable* v) -> void {
                            color[v] = 1;
                            for (TermVariable* d : deps[v]) {
                                if (dropped.count(d)) continue;
                                uint8_t c = color[d];
                                if (c == 1) {
                                    dropped.insert(v);
                                    return;
                                }
                                if (c == 0) self(self, d);
                            }
                            color[v] = 2;
                        };
                        for (const auto& [v, _] : arr_der) {
                            if (color[v] == 0) dfs_cyc(dfs_cyc, v);
                        }
                        std::unordered_map<TermVariable*, Term*> safe_der;
                        for (const auto& [v, rhs] : arr_der) {
                            if (!dropped.count(v)) safe_der[v] = rhs;
                        }
                        if (!safe_der.empty()) {
                            for (int pass = 0; pass < 8; ++pass) {
                                Term* nb = substitute_term(th_, pbody, safe_der);
                                if (nb == pbody) break;
                                pbody = nb;
                            }
                            pbody = push_negations(rewriter_.rewrite(pbody, {}, term_req_));
                            std::vector<TermVariable*> kept;
                            for (TermVariable* v : cur_vars) {
                                if (term_uses_var(pbody, v)) kept.push_back(v);
                            }
                            cur_vars = std::move(kept);
                        }
                    }
                }

                // 4) Quantified-array scalarization (fixpoint for nested arrays):
                //    if bound array var `a` occurs only as `select(a, i_1..i_k)` (k <= 6),
                //    replace each read with ite-chained fresh element vars v_1..v_k.
                const int max_spass = static_cast<int>(std::min<size_t>(cur_vars.size() + 2, 16));
                for (int spass = 0; spass < max_spass; ++spass) {
                    std::unordered_set<TermVariable*> cand_arr;
                    for (TermVariable* v : cur_vars) {
                        if (v->sort()->real_sort()->is_array_sort()) cand_arr.insert(v);
                    }
                    if (cand_arr.empty()) break;

                    std::unordered_map<TermVariable*, std::vector<Term*>> reads_of;
                    std::unordered_set<TermVariable*> bad_arr;
                    // Iterative traversal tracking inner-bound variables so index terms cannot escape scope.
                    struct Frame { Term* t; bool enter; };
                    std::vector<TermVariable*> inner_bvars;
                    std::vector<size_t> scope_marks;
                    std::vector<Frame> st{{pbody, true}};
                    while (!st.empty()) {
                        auto [u, enter] = st.back();
                        st.pop_back();
                        if (!u) continue;
                        if (!enter) {
                            inner_bvars.resize(scope_marks.back());
                            scope_marks.pop_back();
                            continue;
                        }
                        if (u->is_variable()) {
                            TermVariable* tv = u->as_var();
                            if (cand_arr.count(tv)) bad_arr.insert(tv);
                            continue;
                        }
                        if (u->is_quantified()) {
                            auto* iq = u->as_quant();
                            scope_marks.push_back(inner_bvars.size());
                            st.push_back({u, false});
                            for (TermVariable* bv : iq->variables()) {
                                if (cand_arr.count(bv)) bad_arr.insert(bv);
                                inner_bvars.push_back(bv);
                            }
                            st.push_back({iq->subformula(), true});
                            continue;
                        }
                        if (u->is_let()) {
                            auto* lt = u->as_let();
                            for (Term* lv : lt->values()) st.push_back({lv, true});
                            scope_marks.push_back(inner_bvars.size());
                            st.push_back({u, false});
                            for (TermVariable* bv : lt->variables()) {
                                if (cand_arr.count(bv)) bad_arr.insert(bv);
                                inner_bvars.push_back(bv);
                            }
                            st.push_back({lt->subterm(), true});
                            continue;
                        }
                        if (u->is_annotated()) {
                            st.push_back({u->as_annot()->subterm(), true});
                            continue;
                        }
                        if (u->is_lambda() || u->is_match()) {
                            bad_arr.insert(cand_arr.begin(), cand_arr.end());
                            break;
                        }
                        if (!u->is_application()) continue;
                        auto* a = u->as_app();
                        if (a->function()->name() == smtlib::SELECT && a->num_params() == 2 &&
                            a->param(0)->is_variable() && cand_arr.count(a->param(0)->as_var())) {
                            TermVariable* av = a->param(0)->as_var();
                            Term* idx = a->param(1);
                            bool ok = !term_uses_var(idx, av);
                            if (ok && !inner_bvars.empty()) {
                                std::unordered_set<TermVariable*> ib(inner_bvars.begin(), inner_bvars.end());
                                if (!collect_target_vars(idx, ib).empty()) ok = false;
                            }
                            if (!ok) {
                                bad_arr.insert(av);
                            } else {
                                auto& vec = reads_of[av];
                                if (std::find(vec.begin(), vec.end(), idx) == vec.end()) {
                                    vec.push_back(idx);
                                    if (vec.size() > 6) bad_arr.insert(av);
                                }
                            }
                            st.push_back({idx, true});
                            continue;
                        }
                        for (Term* p : a->parameters()) st.push_back({p, true});
                    }

                    std::unordered_set<TermVariable*> pending_arr;
                    std::vector<TermVariable*> pending_order;
                    for (TermVariable* av : cur_vars) {
                        if (!cand_arr.count(av) || bad_arr.count(av)) continue;
                        auto rit = reads_of.find(av);
                        if (rit == reads_of.end() || rit->second.empty()) continue;
                        pending_arr.insert(av);
                        pending_order.push_back(av);
                    }
                    if (pending_order.empty()) break;

                    // Pick only vars whose index terms mention NO variable in pending_arr so that
                    // post-order transform_term never mutates an index before visiting its parent select.
                    // If every pending var depends on another (rare cycle), peel just one var in this pass.
                    std::vector<TermVariable*> batch;
                    for (TermVariable* av : pending_order) {
                        bool dep_on_pending = false;
                        for (Term* idx : reads_of.at(av)) {
                            if (!collect_target_vars(idx, pending_arr).empty()) {
                                dep_on_pending = true;
                                break;
                            }
                        }
                        if (!dep_on_pending) batch.push_back(av);
                    }
                    if (batch.empty()) batch.push_back(pending_order.front());

                    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> sel_repl;
                    std::unordered_set<TermVariable*> elim_arr;
                    std::vector<TermVariable*> new_vars;
                    for (TermVariable* av : batch) {
                        const auto& idxs = reads_of.at(av);
                        Sort* asort = av->sort()->real_sort();
                        Sort* esort = asort->args()[1]->real_sort();
                        FunctionSymbol* sf = th_.get_select_fun(asort);
                        std::vector<TermVariable*> fvs;
                        fvs.reserve(idxs.size());
                        for (size_t k = 0; k < idxs.size(); ++k) {
                            TermVariable* fv = th_.create_fresh_term_variable("@bqas_" + std::to_string(fresh_ctr_++), esort);
                            fvs.push_back(fv);
                            new_vars.push_back(fv);
                        }
                        for (size_t k = 0; k < idxs.size(); ++k) {
                            Term* acc = fvs[k];
                            for (size_t m = k; m > 0; --m) {
                                Term* eq = rewriter_.rewrite(th_.mk_eq(idxs[k], idxs[m - 1]), {}, term_req_);
                                if (eq == th_.true_term()) { acc = fvs[m - 1]; break; }
                                if (eq == th_.false_term()) continue;
                                acc = th_.mk_ite(eq, fvs[m - 1], acc);
                            }
                            sel_repl[th_.term(sf, av, idxs[k])] = acc;
                        }
                        elim_arr.insert(av);
                    }
                    if (elim_arr.empty()) break;
                    pbody = transform_term(th_, pbody, [&](Term* u) -> Term* {
                        auto it = sel_repl.find(u);
                        return (it != sel_repl.end()) ? it->second : u;
                    }, [&]() { return term_req_ && term_req_->is_termination_requested(); });
                    if (!pbody) return nullptr;
                    std::vector<TermVariable*> next_vars;
                    for (TermVariable* v : cur_vars) {
                        if (term_uses_var(pbody, v)) next_vars.push_back(v);
                    }
                    for (TermVariable* v : new_vars) {
                        if (term_uses_var(pbody, v)) next_vars.push_back(v);
                    }
                    cur_vars = std::move(next_vars);
                    pbody = push_negations(rewriter_.rewrite(pbody, {}, term_req_));
                }
            }

            // Exact NaN-aware lowering of `(= X ((_ to_fp eb sb) U))` inside quantifier bodies
            // when `X` is a closed FP term and `U` is a BV expression mentioning `cur_vars`:
            //   (= X ((_ to_fp eb sb) U)) <=>
            //     (ite (fp.isNaN X) (and (= exp(U) all1) (distinct sig(U) 0)) (= U bv_X))
            // Splits a top-level negated `ite` disjunct into 2 conjunctive quantifiers so the
            // non-NaN branch immediately triggers pure-BV DER `U = bv_X` while the NaN branch
            // becomes pure BV (zero FP ops inside the quantifier!).
            if (!cur_vars.empty()) {
                std::unordered_set<TermVariable*> cur_vset(cur_vars.begin(), cur_vars.end());
                auto match_to_fp_bv = [](Term* t, Term*& out_bv) -> bool {
                    if (!t || !t->is_application()) return false;
                    auto* a = t->as_app();
                    if (a->function()->is_intern() && a->function()->name() == smtlib::TO_FP &&
                        a->num_params() == 1 && a->param(0)->sort()->real_sort()->is_bitvec_sort()) {
                        out_bv = a->param(0);
                        return true;
                    }
                    return false;
                };
                bool fp_lowered = false;
                Term* lowered = transform_term(th_, pbody, [&](Term* u) -> Term* {
                    if (!u || !u->is_application()) return u;
                    auto* a = u->as_app();
                    if (a->function()->name() != smtlib::EQUALS || a->num_params() != 2) return u;
                    Term* lhs = a->param(0);
                    Term* rhs = a->param(1);
                    if (!lhs->sort()->real_sort()->is_fp_sort()) return u;
                    Term* fp_x = nullptr;
                    Term* bv_u = nullptr;
                    if (lhs->free_vars().empty() && match_to_fp_bv(rhs, bv_u) &&
                        !collect_target_vars(bv_u, cur_vset).empty()) {
                        fp_x = lhs;
                    } else if (rhs->free_vars().empty() && match_to_fp_bv(lhs, bv_u) &&
                               !collect_target_vars(bv_u, cur_vset).empty()) {
                        fp_x = rhs;
                    } else {
                        return u;
                    }
                    Sort* frs = fp_x->sort()->real_sort();
                    uint32_t eb = frs->fp_exp_width();
                    uint32_t sb = frs->fp_sig_width();
                    uint32_t w = eb + sb;
                    if (bv_u->sort()->bitvec_width() != w || eb < 2 || sb < 2) return u;
                    std::string e_hi = std::to_string(w - 2);
                    std::string e_lo = std::to_string(sb - 1);
                    std::string_view e_idx[2] = {e_hi, e_lo};
                    std::string s_hi = std::to_string(sb - 2);
                    std::string s_lo = "0";
                    std::string_view s_idx[2] = {s_hi, s_lo};
                    Term* all1_eb = th_.bitvec_const(BigInt::pow2(eb) - BigInt(1), eb);
                    Term* zero_sig = th_.bitvec_const(BigInt(0), sb - 1);
                    auto mk_bv_is_nan = [&](Term* bv) -> Term* {
                        Term* arg[1] = {bv};
                        Term* exp_b = th_.term(smtlib::EXTRACT, e_idx, nullptr, arg);
                        Term* sig_b = th_.term(smtlib::EXTRACT, s_idx, nullptr, arg);
                        return th_.mk_and(th_.mk_eq(exp_b, all1_eb),
                                          th_.mk_not(th_.mk_eq(sig_b, zero_sig)));
                    };
                    Term* bv_x = nullptr;
                    Term* is_nan = nullptr;
                    Term* fp_x_bv = nullptr;
                    if (match_to_fp_bv(fp_x, fp_x_bv) && fp_x_bv->sort()->bitvec_width() == w) {
                        bv_x = fp_x_bv;
                        is_nan = mk_bv_is_nan(fp_x_bv);
                    } else {
                        bv_x = get_or_create_fp_ieee_bv(fp_x);
                        Term* fp_arg[1] = {fp_x};
                        is_nan = th_.term(smtlib::FP_IS_NAN, fp_arg);
                    }
                    Term* nan_cond = mk_bv_is_nan(bv_u);
                    fp_lowered = true;
                    return th_.mk_ite(is_nan, nan_cond, th_.mk_eq(bv_u, bv_x));
                }, [&]() { return term_req_ && term_req_->is_termination_requested(); });
                if (fp_lowered && lowered) {
                    pbody = push_negations(rewriter_.rewrite(lowered, {}, term_req_));
                    // If `pbody` has a top-level disjunct `(ite c A' B')` or `(not (ite c A B))`
                    // where `c` is closed (e.g. `(fp.isNaN X)`), and this is an actual universal
                    // quantifier (`body_pol == 1`), split `(or (ite c A' B') Rest)` into
                    // `(and (forall vars (or (not c) A' Rest)) (forall vars (or c B' Rest)))`
                    // so the non-NaN branch immediately triggers DER on `B' = (not (= U bv_X))`.
                    // Do NOT split negative polarity (`body_pol == -1`, existential), as splitting
                    // `not (forall ...)` into `(or (not Q1) (not Q2))` creates a spurious active
                    // universal branch.
                    if (body_pol == 1 && fp_split_budget > 0) {
                        std::vector<Term*> disjs;
                        flatten_op(pbody, smtlib::OR, disjs);
                        int split_di = -1;
                        Term *sp_c = nullptr, *sp_a = nullptr, *sp_b = nullptr;
                        for (size_t di = 0; di < disjs.size(); ++di) {
                            Term* d = disjs[di];
                            if (d->is_application() && d->as_app()->function()->name() == smtlib::ITE &&
                                d->as_app()->num_params() == 3 &&
                                d->as_app()->param(0)->free_vars().empty()) {
                                sp_c = d->as_app()->param(0);
                                sp_a = d->as_app()->param(1);
                                sp_b = d->as_app()->param(2);
                                split_di = static_cast<int>(di);
                                break;
                            }
                            if (d->is_application() && d->as_app()->function()->name() == smtlib::NOT &&
                                d->as_app()->num_params() == 1) {
                                Term* inn = d->as_app()->param(0);
                                if (inn->is_application() && inn->as_app()->function()->name() == smtlib::ITE &&
                                    inn->as_app()->num_params() == 3 &&
                                    inn->as_app()->param(0)->free_vars().empty()) {
                                    sp_c = inn->as_app()->param(0);
                                    sp_a = th_.mk_not(inn->as_app()->param(1));
                                    sp_b = th_.mk_not(inn->as_app()->param(2));
                                    split_di = static_cast<int>(di);
                                    break;
                                }
                            }
                        }
                        if (split_di >= 0) {
                            --fp_split_budget;
                            std::vector<Term*> d1, d2;
                            d1.reserve(disjs.size() + 1);
                            d2.reserve(disjs.size() + 1);
                            d1.push_back(th_.mk_not(sp_c));
                            d1.push_back(sp_a);
                            d2.push_back(sp_c);
                            d2.push_back(sp_b);
                            for (size_t di = 0; di < disjs.size(); ++di) {
                                if (static_cast<int>(di) == split_di) continue;
                                d1.push_back(disjs[di]);
                                d2.push_back(disjs[di]);
                            }
                            Term* q1 = th_.quantified_formula(QuantifiedFormula::FORALL, cur_vars, th_.mk_or(d1));
                            Term* q2 = th_.quantified_formula(QuantifiedFormula::FORALL, cur_vars, th_.mk_or(d2));
                            Term* r1 = go(q1, body_pol);
                            Term* r2 = go(q2, body_pol);
                            Term* comb = th_.mk_and(r1, r2);
                            if (q->is_exists()) comb = th_.mk_not(comb);
                            return store_memo(comb);
                        }
                    }
                }
            }

            // Multi-round quantifier preprocessing fixpoint: re-run DER/inverse elimination
            // whenever disjunct/conjunct simplifications shrink `kept_vars` or simplify `pbody`.
            std::vector<TermVariable*> kept_vars = cur_vars;
            for (int outer_q = 0; outer_q < 3; ++outer_q) {
                Term* prev_body = pbody;
                size_t prev_nv = kept_vars.size();
                std::vector<TermVariable*> next_vars;
                pbody = eliminate_der_and_inverses(kept_vars, pbody, next_vars);
                kept_vars = std::move(next_vars);
                pbody = rewriter_.rewrite(pbody, {}, term_req_);
                pbody = push_negations(pbody);

                // Exact disjunct/conjunct-level quantifier simplifications on `forall kept_vars pbody`:
                //   (a) Compound equality-to-constant substitution inside sibling QF disjuncts/conjuncts:
                //       (or (not (= e c)) P(e)) <=> (or (not (= e c)) P(c))
                //       (and (= e c) P(e))      <=> (and (= e c) P(c))
                //   (b) Existential shifted-slice equality elimination:
                //       (forall v. D | (A +- concat(v[h..l], 0^k)) != B)
                //         <=> D | extract(k-1, 0, B - A) != 0^k
                for (int qround = 0; qround < 16; ++qround) {
                if (term_req_ && term_req_->is_termination_requested()) throw BvTimeout{};
                if (term_dag_size(pbody, 4096) > 4096) break;

                auto as_eq = [](Term* d, Term*& lhs, Term*& rhs) -> bool {
                    if (!d || !d->is_application()) return false;
                    auto* a = d->as_app();
                    if (a->function()->name() == smtlib::EQUALS && a->num_params() == 2) {
                        lhs = a->param(0);
                        rhs = a->param(1);
                        return true;
                    }
                    return false;
                };
                auto as_neq = [](Term* d, Term*& lhs, Term*& rhs) -> bool {
                    if (!d || !d->is_application()) return false;
                    auto* a = d->as_app();
                    std::string_view fn = a->function()->name();
                    if (fn == smtlib::DISTINCT && a->num_params() == 2) {
                        lhs = a->param(0);
                        rhs = a->param(1);
                        return true;
                    }
                    if (fn == smtlib::NOT && a->num_params() == 1 && a->param(0)->is_application()) {
                        auto* eq = a->param(0)->as_app();
                        if (eq->function()->name() == smtlib::EQUALS && eq->num_params() == 2) {
                            lhs = eq->param(0);
                            rhs = eq->param(1);
                            return true;
                        }
                    }
                    return false;
                };

                // (a1) AND-conjunct compound equality-to-constant substitution
                if (pbody->is_application() && pbody->as_app()->function()->name() == smtlib::AND) {
                    std::vector<Term*> conjs;
                    flatten_op(pbody, smtlib::AND, conjs);
                    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> c_eq_subst;
                    for (Term* c : conjs) {
                        Term *lhs = nullptr, *rhs = nullptr;
                        if (!as_eq(c, lhs, rhs)) continue;
                        bool lc = lhs->is_constant() || lhs == th_.true_term() || lhs == th_.false_term();
                        bool rc = rhs->is_constant() || rhs == th_.true_term() || rhs == th_.false_term();
                        if (lc == rc) continue;
                        Term* expr = lc ? rhs : lhs;
                        Term* cval = lc ? lhs : rhs;
                        if (contains_quant_fast(expr)) continue;
                        c_eq_subst.try_emplace(expr, cval);
                    }
                    bool ach = false;
                    if (!c_eq_subst.empty()) {
                        for (size_t ci = 0; ci < conjs.size(); ++ci) {
                            if (contains_quant_fast(conjs[ci])) continue;
                            Term *lhs = nullptr, *rhs = nullptr;
                            Term* self_expr = nullptr;
                            if (as_eq(conjs[ci], lhs, rhs)) {
                                bool lc = lhs->is_constant() || lhs == th_.true_term() || lhs == th_.false_term();
                                bool rc = rhs->is_constant() || rhs == th_.true_term() || rhs == th_.false_term();
                                if (lc != rc) self_expr = lc ? rhs : lhs;
                            }
                            std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> local;
                            for (const auto& [e, cv] : c_eq_subst) {
                                if (e != self_expr) local.emplace(e, cv);
                            }
                            if (local.empty()) continue;
                            Term* nc = transform_term(th_, conjs[ci], [&](Term* u) -> Term* {
                                auto it = local.find(u);
                                return (it != local.end()) ? it->second : u;
                            }, [&]() { return term_req_ && term_req_->is_termination_requested(); });
                            if (nc && nc != conjs[ci]) {
                                conjs[ci] = nc;
                                ach = true;
                            }
                        }
                    }
                    if (ach) {
                        pbody = push_negations(rewriter_.rewrite(th_.mk_and(conjs), {}, term_req_));
                        std::vector<TermVariable*> nxt;
                        for (TermVariable* v : kept_vars) if (term_uses_var(pbody, v)) nxt.push_back(v);
                        kept_vars.swap(nxt);
                        continue;
                    }
                    break;
                }

                std::vector<Term*> disjs;
                flatten_op(pbody, smtlib::OR, disjs);
                // Deduplicate exact disjuncts
                {
                    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_d;
                    std::vector<Term*> uniq_d;
                    uniq_d.reserve(disjs.size());
                    for (Term* d : disjs) {
                        if (seen_d.insert(d).second) uniq_d.push_back(d);
                    }
                    disjs.swap(uniq_d);
                }
                bool qch = false;

                // (a2) OR-disjunct compound equality-to-constant substitution
                std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> c_eq_subst;
                for (Term* d : disjs) {
                    Term *lhs = nullptr, *rhs = nullptr;
                    if (!as_neq(d, lhs, rhs)) continue;
                    bool lc = lhs->is_constant() || lhs == th_.true_term() || lhs == th_.false_term();
                    bool rc = rhs->is_constant() || rhs == th_.true_term() || rhs == th_.false_term();
                    if (lc == rc) continue;
                    Term* expr = lc ? rhs : lhs;
                    Term* cval = lc ? lhs : rhs;
                    if (contains_quant_fast(expr)) continue;
                    c_eq_subst.try_emplace(expr, cval);
                }
                if (!c_eq_subst.empty()) {
                    for (size_t di = 0; di < disjs.size(); ++di) {
                        if (contains_quant_fast(disjs[di])) continue;
                        Term *lhs = nullptr, *rhs = nullptr;
                        bool is_n = as_neq(disjs[di], lhs, rhs);
                        Term* self_expr = nullptr;
                        if (is_n) {
                            bool lc = lhs->is_constant() || lhs == th_.true_term() || lhs == th_.false_term();
                            bool rc = rhs->is_constant() || rhs == th_.true_term() || rhs == th_.false_term();
                            if (lc != rc) self_expr = lc ? rhs : lhs;
                        }
                        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> local;
                        for (const auto& [e, cv] : c_eq_subst) {
                            if (e != self_expr) local.emplace(e, cv);
                        }
                        if (local.empty()) continue;
                        Term* nd = transform_term(th_, disjs[di], [&](Term* u) -> Term* {
                            auto it = local.find(u);
                            return (it != local.end()) ? it->second : u;
                        }, [&]() { return term_req_ && term_req_->is_termination_requested(); });
                        if (nd && nd != disjs[di]) {
                            disjs[di] = nd;
                            qch = true;
                        }
                    }
                    if (qch) {
                        pbody = push_negations(rewriter_.rewrite(th_.mk_or(disjs), {}, term_req_));
                        std::vector<TermVariable*> nxt;
                        for (TermVariable* v : kept_vars) if (term_uses_var(pbody, v)) nxt.push_back(v);
                        kept_vars.swap(nxt);
                        continue;
                    }
                }

                if (kept_vars.empty()) break;
                std::unordered_set<TermVariable*> kset(kept_vars.begin(), kept_vars.end());

                // (c) Existential shifted-slice equality elimination:
                //     forall v. D | (sum != 0) where v appears solely as +- concat(extract(hi,lo,v), 0^k)
                for (size_t di = 0; di < disjs.size() && !qch; ++di) {
                    Term *lhs = nullptr, *rhs = nullptr;
                    if (!as_neq(disjs[di], lhs, rhs)) continue;
                    Sort* rs = lhs->sort()->real_sort();
                    if (!rs->is_bitvec_sort()) continue;
                    uint32_t w = rs->bitvec_width();
                    if (w < 2) continue;

                    std::vector<std::pair<Term*, bool>> lin; // (term, neg_sign)
                    auto collect_lin = [&](auto&& self, Term* t, bool neg, int depth) -> void {
                        if (!t || depth > 24) { lin.emplace_back(t, neg); return; }
                        if (t->is_application()) {
                            auto* a = t->as_app();
                            std::string_view fn = a->function()->name();
                            if (fn == smtlib::BVADD && a->num_params() >= 1) {
                                for (Term* p : a->parameters()) self(self, p, neg, depth + 1);
                                return;
                            }
                            if (fn == smtlib::BVNEG && a->num_params() == 1) {
                                self(self, a->param(0), !neg, depth + 1);
                                return;
                            }
                            if (fn == smtlib::BVSUB && a->num_params() == 2) {
                                self(self, a->param(0), neg, depth + 1);
                                self(self, a->param(1), !neg, depth + 1);
                                return;
                            }
                        }
                        lin.emplace_back(t, neg);
                    };
                    collect_lin(collect_lin, lhs, false, 0);
                    collect_lin(collect_lin, rhs, true, 0);

                    auto match_shifted_var = [&](Term* t, TermVariable*& out_v, uint32_t& out_k) -> bool {
                        if (!t || !t->is_application()) return false;
                        auto* a = t->as_app();
                        std::string_view fn = a->function()->name();
                        if (fn == smtlib::CONCAT && a->num_params() == 2 &&
                            a->param(1)->is_constant() &&
                            a->param(1)->as_const()->rational().numerator().is_zero()) {
                            uint32_t k = a->param(1)->sort()->bitvec_width();
                            if (k == 0 || k >= w) return false;
                            Term* hi_p = a->param(0);
                            if (hi_p->is_application() &&
                                hi_p->as_app()->function()->name() == smtlib::EXTRACT &&
                                hi_p->as_app()->num_params() == 1 &&
                                hi_p->as_app()->param(0)->is_variable()) {
                                TermVariable* tv = hi_p->as_app()->param(0)->as_var();
                                if (kset.count(tv)) { out_v = tv; out_k = k; return true; }
                            }
                        }
                        if (fn == smtlib::BVSHL && a->num_params() == 2 &&
                            a->param(0)->is_variable() && a->param(1)->is_constant()) {
                            BigInt kb = a->param(1)->as_const()->rational().numerator();
                            if (kb > BigInt(0) && kb < BigInt(w)) {
                                TermVariable* tv = a->param(0)->as_var();
                                if (kset.count(tv)) {
                                    out_v = tv;
                                    out_k = static_cast<uint32_t>(kb.to_u64());
                                    return true;
                                }
                            }
                        }
                        return false;
                    };

                    for (size_t li = 0; li < lin.size(); ++li) {
                        TermVariable* tv = nullptr;
                        uint32_t k = 0;
                        if (!match_shifted_var(lin[li].first, tv, k)) continue;
                        bool unique = true;
                        for (size_t lj = 0; lj < lin.size() && unique; ++lj) {
                            if (lj != li && term_uses_var(lin[lj].first, tv)) unique = false;
                        }
                        for (size_t dj = 0; dj < disjs.size() && unique; ++dj) {
                            if (dj != di && term_uses_var(disjs[dj], tv)) unique = false;
                        }
                        if (!unique) continue;
                        // Build rest = sum_{lj != li} (+- lin[lj]) mod 2^w; low k bits must be 0.
                        Sort* s1[1] = {rs};
                        Sort* s2[2] = {rs, rs};
                        FunctionSymbol* addf = th_.get_function(smtlib::BVADD, s2);
                        FunctionSymbol* negf = th_.get_function(smtlib::BVNEG, s1);
                        Term* rest = nullptr;
                        for (size_t lj = 0; lj < lin.size(); ++lj) {
                            if (lj == li) continue;
                            Term* term_j = lin[lj].second ? th_.term(negf, lin[lj].first) : lin[lj].first;
                            rest = rest ? th_.term(addf, rest, term_j) : term_j;
                        }
                        if (!rest) {
                            disjs[di] = th_.false_term();
                        } else {
                            std::string sh = std::to_string(k - 1);
                            std::string sl = "0";
                            std::array<std::string_view, 2> svs{sh, sl};
                            std::array<Sort*, 1> es1{rs};
                            Term* ext = th_.term(th_.get_function_with_result(smtlib::EXTRACT, svs, nullptr, es1), rest);
                            disjs[di] = th_.mk_not(th_.mk_eq(ext, th_.bitvec_const(BigInt(0), k)));
                        }
                        qch = true;
                        break;
                    }
                }
                if (qch) {
                    pbody = push_negations(rewriter_.rewrite(th_.mk_or(disjs), {}, term_req_));
                    std::vector<TermVariable*> nxt;
                    for (TermVariable* v : kept_vars) if (term_uses_var(pbody, v)) nxt.push_back(v);
                    kept_vars.swap(nxt);
                    continue;
                }
                break;
                }
                if (pbody == prev_body && kept_vars.size() == prev_nv) break;
                if (kept_vars.empty()) break;
            }

            // Connected-component miniscoping (`and` / `ite` / `or`)
            Term* res = miniscope_forall(kept_vars, pbody);
            if (q->is_exists()) res = th_.mk_not(res);
            return store_memo(res);
        }
        if (t->is_application()) {
            auto* app = t->as_app();
            std::string_view fn = app->function()->name();
            size_t n = app->num_params();
            if (!contains_quant_fast(t)) {
                return store_memo(rewriter_.rewrite(t, {}, term_req_));
            }
            std::vector<Term*> nps;
            nps.reserve(n);
            bool ch = false;
            if (fn == smtlib::NOT && n == 1) {
                Term* np = go(app->param(0), -pol);
                return store_memo(th_.mk_not(np));
            } else if (fn == smtlib::AND || fn == smtlib::OR) {
                for (Term* p : app->parameters()) {
                    Term* np = go(p, pol);
                    if (np != p) ch = true;
                    nps.push_back(np);
                }
                return store_memo(ch ? (fn == smtlib::AND ? th_.mk_and(nps) : th_.mk_or(nps)) : t);
            } else if (fn == smtlib::IMPLIES && n == 2) {
                Term* a = go(app->param(0), -pol);
                Term* b = go(app->param(1), pol);
                return store_memo(th_.mk_implies(a, b));
            } else if (fn == smtlib::ITE && n == 3) {
                Term* c = go(app->param(0), 0);
                Term* t1 = go(app->param(1), pol);
                Term* t2 = go(app->param(2), pol);
                return store_memo(th_.mk_ite(c, t1, t2));
            } else {
                for (Term* p : app->parameters()) {
                    Term* np = go(p, 0);
                    if (np != p) ch = true;
                    nps.push_back(np);
                }
                return store_memo(ch ? th_.term(app->function(), nps) : t);
            }
        }
        return store_memo(t);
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
                    if (!is_bitblasted_sort(v->sort())) has_opaque_bv = true;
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

BvQuantSolver::ModelUfCache BvQuantSolver::build_model_uf_cache(BvTheory& parent_bv) {
    struct TermVecHash {
        size_t operator()(const std::vector<Term*>& v) const noexcept {
            size_t h = v.size() * 0x9e3779b97f4a7c15ULL;
            for (Term* t : v) {
                h ^= std::hash<Term*>{}(t) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            }
            return h;
        }
    };
    ModelUfCache cache;
    const auto& tables = parent_bv.model_uf_tables();
    cache.reserve(tables.size());
    for (const auto& [fn, rows] : tables) {
        ModelUfEntry entry;
        std::unordered_set<std::vector<Term*>, TermVecHash> seen_args;
        seen_args.reserve(rows.size() * 2 + 1);
        for (const auto& [args, rv] : rows) {
            if (seen_args.insert(args).second) {
                entry.uniq.emplace_back(args, rv);
                if (entry.uniq.size() > 512) break;
            }
        }
        // Cache mode + projection / affine-delta synthesis once per function symbol per round.
        Term* def = parent_bv.default_value_for(fn->return_sort());
        std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> rv_freq;
        Term* mode_val = def;
        size_t mode_cnt = 0;
        for (const auto& [args, rv] : entry.uniq) {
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
            for (const auto& [args, rv] : entry.uniq) {
                if (i < args.size() && args[i] == rv) ++id_c;
            }
            if (id_c > proj_cnt) {
                proj_cnt = id_c;
                proj_idx = static_cast<int>(i);
                proj_has_delta = false;
                proj_delta = BigInt(0);
            }
            if (ret_s->is_bitvec_sort() && entry.uniq.size() >= 2) {
                uint32_t w = ret_s->bitvec_width();
                std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> dfreq;
                for (const auto& [args, rv] : entry.uniq) {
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
        entry.mode_val = mode_val;
        entry.proj_idx = proj_idx;
        entry.proj_has_delta = proj_has_delta;
        entry.proj_delta = std::move(proj_delta);
        cache.emplace(fn, std::move(entry));
    }
    return cache;
}

Term* BvQuantSolver::replace_model_terms(Term* root, BvTheory& parent_bv,
                                         const ModelUfCache& uf_cache,
                                         std::unordered_set<Term*, TermPtrHash, TermPtrEq>& u_tokens,
                                         bool& ok) {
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
            auto uit = uf_cache.find(fn);
            if (uit == uf_cache.end()) {
                memo[t] = def;
                return def;
            }
            const ModelUfEntry& entry = uit->second;
            if (entry.uniq.size() > 512) { ok = false; return t; }
            const auto& uniq = entry.uniq;
            Term* mode_val = entry.mode_val;
            int proj_idx = entry.proj_idx;
            bool proj_has_delta = entry.proj_has_delta;
            const BigInt& proj_delta = entry.proj_delta;
            Sort* ret_s = fn->return_sort()->real_sort();

            Term* chosen_def = mode_val;
            if (proj_idx >= 0) {
                chosen_def = nps[static_cast<size_t>(proj_idx)];
                if (proj_has_delta && ret_s->is_bitvec_sort()) {
                    uint32_t w = ret_s->bitvec_width();
                    Term* delta_term = bv_const_of(th_, proj_delta, w);
                    Sort* s2[2] = {ret_s, ret_s};
                    chosen_def = th_.term(th_.get_function(smtlib::BVADD, s2), chosen_def, delta_term);
                }
            }
            note_u_tokens(chosen_def);
            Term* acc = chosen_def;
            for (size_t k = uniq.size(); k > 0; --k) {
                const auto& [args, rv] = uniq[k - 1];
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
        // Fix unspecified values of partial FP operators to parent_bv's model interpretation
        // so child MBQI checks do not produce spurious counterexamples (e.g. fp.min(+0,-0),
        // fp.to_sbv/fp.to_ubv on NaN/Inf/out-of-range).
        if (fn->is_intern() && (fn->name() == smtlib::FP_MIN || fn->name() == smtlib::FP_MAX) &&
            nps.size() == 2) {
            Sort* fps = t->sort()->real_sort();
            uint32_t eb = fps->fp_exp_width();
            uint32_t sb = fps->fp_sig_width();
            Term* pz = th_.fp_pos_zero(eb, sb);
            Term* nz = th_.fp_neg_zero(eb, sb);
            Term* v_pn = parent_bv.evaluate(th_.term(fn, pz, nz));
            Term* v_np = parent_bv.evaluate(th_.term(fn, nz, pz));
            Term* base = th_.term(fn, nps);
            Term* acc = th_.mk_ite(
                th_.mk_and(th_.mk_eq(nps[0], pz), th_.mk_eq(nps[1], nz)), v_pn,
                th_.mk_ite(th_.mk_and(th_.mk_eq(nps[0], nz), th_.mk_eq(nps[1], pz)), v_np, base));
            memo[t] = acc;
            return acc;
        }
        if (fn->is_intern() && (fn->name() == smtlib::FP_TO_SBV || fn->name() == smtlib::FP_TO_UBV) &&
            nps.size() == 2) {
            bool is_signed = (fn->name() == smtlib::FP_TO_SBV);
            Sort* fps = nps[1]->sort()->real_sort();
            uint32_t eb = fps->fp_exp_width();
            uint32_t sb = fps->fp_sig_width();
            uint32_t bv_w = t->sort()->real_sort()->bitvec_width();
            Term* base = th_.term(fn, nps);
            Term* def_bv = parent_bv.default_value_for(t->sort());
            Term* is_nan = th_.term(smtlib::FP_IS_NAN, std::span<Term* const>(&nps[1], 1));
            Term* is_inf = th_.term(smtlib::FP_IS_INFINITE, std::span<Term* const>(&nps[1], 1));
            std::vector<Term*> oob_disj{is_nan, is_inf};
            // Exact SMT-LIB 2.6 unspecified condition for finite out-of-range inputs:
            // let r = (fp.roundToIntegral rm x). Since r is an integer,
            //   signed m-bit:   r < -2^(m-1) or r >= 2^(m-1)
            //   unsigned m-bit: r < 0        or r >= 2^m
            // Note that 2^k is an exact normal float iff k <= max_norm_exp = 2^(eb-1) - 1;
            // if k > max_norm_exp then every finite float has |r| < 2^k.
            Term* rti_args[2] = {nps[0], nps[1]};
            Term* rti = th_.term(smtlib::FP_RTI, rti_args);
            uint64_t k_exp = is_signed ? static_cast<uint64_t>(bv_w - 1) : static_cast<uint64_t>(bv_w);
            uint64_t max_norm_exp = (eb <= 62) ? ((uint64_t{1} << (eb - 1)) - 1ULL) : UINT64_MAX;
            if (!is_signed) {
                Term* lt_args[2] = {rti, th_.fp_pos_zero(eb, sb)};
                oob_disj.push_back(th_.term(smtlib::FP_LT, lt_args));
            }
            if (k_exp <= max_norm_exp) {
                BigInt bias = BigInt::pow2(eb - 1) - BigInt::one();
                BigInt biased = BigInt(k_exp) + bias;
                Term* pos_lim = fp::mk_fp_constant(
                    th_, fp::FpValue::from_components(false, eb, biased, sb - 1, BigInt::zero()));
                Term* geq_args[2] = {rti, pos_lim};
                oob_disj.push_back(th_.term(smtlib::FP_GEQ, geq_args));
                if (is_signed) {
                    Term* neg_lim = fp::mk_fp_constant(
                        th_, fp::FpValue::from_components(true, eb, biased, sb - 1, BigInt::zero()));
                    Term* lt_args[2] = {rti, neg_lim};
                    oob_disj.push_back(th_.term(smtlib::FP_LT, lt_args));
                }
            }
            Term* acc = th_.mk_ite(th_.mk_or(oob_disj), def_bv, base);
            if (FunctionSymbol* uf = parent_bv.fp_word_blaster().lookup_sbv_ubv_uf(is_signed, eb, sb, bv_w)) {
                const auto& uft = parent_bv.model_uf_tables();
                if (auto uit = uft.find(uf); uit != uft.end()) {
                    for (const auto& [uargs, rv] : uit->second) {
                        if (uargs.size() != 2 || !uargs[0]->is_constant() || !uargs[1]->is_constant()) continue;
                        uint64_t rcode = uargs[0]->as_const()->as_bigint().fits_u64()
                                             ? uargs[0]->as_const()->as_bigint().to_u64() : 99ULL;
                        if (rcode >= static_cast<uint64_t>(fp::RoundingMode::NUM_RM)) continue;
                        auto rm_e = static_cast<fp::RoundingMode>(rcode);
                        fp::FpValue fv(eb, sb, uargs[1]->as_const()->as_bigint());
                        if (fv.to_bv(rm_e, bv_w, is_signed).has_value()) continue;
                        Term* rm_c = th_.rm_const(rm_e);
                        Term* fp_c = fp::mk_fp_constant(th_, fv);
                        acc = th_.mk_ite(th_.mk_and(th_.mk_eq(nps[0], rm_c), th_.mk_eq(nps[1], fp_c)),
                                         rv, acc);
                    }
                }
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
    drain_fp_bv_axioms();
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
        else if (rs->is_rm_sort()) dom = 5;
        else if (rs->is_bitvec_sort()) {
            uint32_t w = rs->bitvec_width();
            if (w > 4) return false;
            dom = 1ULL << w;
        } else if (rs->is_fp_sort()) {
            uint32_t eb = rs->fp_exp_width();
            uint32_t sb = rs->fp_sig_width();
            if (eb + sb > 4) return false;
            dom = (1ULL << (eb + sb)) - (1ULL << sb) + 3ULL;
            if (dom > 16) return false;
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
        } else if (rs->is_rm_sort()) {
            d = {
                th_.rm_const(fp::RoundingMode::RNA),
                th_.rm_const(fp::RoundingMode::RNE),
                th_.rm_const(fp::RoundingMode::RTN),
                th_.rm_const(fp::RoundingMode::RTP),
                th_.rm_const(fp::RoundingMode::RTZ),
            };
        } else if (rs->is_fp_sort()) {
            uint32_t eb = rs->fp_exp_width();
            uint32_t sb = rs->fp_sig_width();
            uint64_t tot = 1ULL << (eb + sb);
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_fp;
            for (uint64_t k = 0; k < tot; ++k) {
                Term* fc = th_.fp_const(BigInt(k), eb, sb);
                if (seen_fp.insert(fc).second) d.push_back(fc);
            }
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

bool BvQuantSolver::emit_skolem_const_lemmas(
    size_t qi_idx,
    const QuantInfo& qi,
    const std::unordered_map<TermVariable*, Term*>& sym_vals) {
    if (skolem_consts_.empty()) return false;
    size_t& tried_cnt = skolem_tried_count_[qi.proxy];
    if (tried_cnt >= skolem_consts_.size()) return false;
    tried_cnt = skolem_consts_.size();

    std::unordered_set<Term*, TermPtrHash, TermPtrEq> body_syms;
    collect_user_syms(qi.body, body_syms);

    struct RankedSk {
        Term* term;
        int overlap;
        size_t idx;
    };
    bool any_added = false;
    int emitted = 0;
    std::unordered_map<TermVariable*, Term*> sm = sym_vals;

    for (TermVariable* tv : qi.vars) {
        if (emitted >= 8) break;
        Sort* rs = tv->sort()->real_sort();
        std::vector<RankedSk> cands;
        for (size_t i = 0; i < skolem_consts_.size(); ++i) {
            Term* sk = skolem_consts_[i];
            if (sk->sort()->real_sort() != rs) continue;
            int ov = 0;
            if (auto dit = skolem_def_syms_.find(sk); dit != skolem_def_syms_.end()) {
                for (Term* ds : dit->second) {
                    if (body_syms.count(ds)) ++ov;
                }
            }
            cands.push_back({sk, ov, i});
        }
        if (cands.empty()) continue;
        std::sort(cands.begin(), cands.end(), [](const RankedSk& a, const RankedSk& b) {
            if (a.overlap != b.overlap) return a.overlap > b.overlap;
            return a.idx > b.idx;
        });
        for (size_t ci = 0; ci < cands.size() && ci < 4 && emitted < 8; ++ci) {
            sm[tv] = cands[ci].term;
            if (emit_inst_lemma(qi_idx, sm)) {
                any_added = true;
                ++emitted;
            }
        }
        sm[tv] = sym_vals.at(tv);
    }
    return any_added;
}

static void ensure_ground_pattern_index(const std::vector<Term*>& source_lemmas,
                                        GroundPatternIndex& idx) {
    if (idx.built) return;
    idx.built = true;
    constexpr size_t kMaxSourceLemmas = 512;
    constexpr size_t kMaxTotalTerms = 1024;
    constexpr size_t kMaxPerFn = 32;

    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> indexed;
    std::vector<Term*> st;
    for (size_t i = 0; i < source_lemmas.size() && i < kMaxSourceLemmas; ++i) {
        if (source_lemmas[i]) st.push_back(source_lemmas[i]);
    }
    while (!st.empty()) {
        Term* t = st.back(); st.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_quantified()) continue;
        if (t->is_annotated()) { st.push_back(t->as_annot()->subterm()); continue; }
        if (!t->is_application()) continue;
        auto* a = t->as_app();
        std::string_view fn = a->function()->name();
        if (fn == smtlib::EQUALS && a->num_params() == 2) {
            Term* lhs = a->param(0);
            Term* rhs = a->param(1);
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> lsyms, rsyms;
            collect_user_syms(lhs, lsyms, 16);
            collect_user_syms(rhs, rsyms, 16);
            if (!rsyms.empty() && is_data_term(lhs)) {
                idx.eq_linked_syms[lhs].insert(rsyms.begin(), rsyms.end());
            }
            if (!lsyms.empty() && is_data_term(rhs)) {
                idx.eq_linked_syms[rhs].insert(lsyms.begin(), lsyms.end());
            }
        }
        if (is_data_term(t) && t->free_vars().empty() &&
            idx.total_terms < kMaxTotalTerms && !has_disallowed_aux_const(t)) {
            if (term_dag_size(t, 32) <= 32) {
                auto& bucket = idx.by_fn[a->function()];
                if (bucket.size() < kMaxPerFn && indexed.insert(t).second) {
                    bucket.push_back(t);
                    ++idx.total_terms;
                }
            }
        }
        for (Term* p : a->parameters()) st.push_back(p);
    }
}

bool BvQuantSolver::emit_joint_pattern_lemmas(
    size_t qi_idx,
    const QuantInfo& qi,
    const std::unordered_map<TermVariable*, Term*>& sym_vals,
    GroundPatternIndex& pat_idx) {
    if (qi.vars.empty() || qi.vars.size() > 8) return false;
    auto& [runs, last_sk] = pat_tried_[qi.proxy];
    if (runs >= 2 || (runs > 0 && skolem_consts_.size() <= last_sk)) return false;
    ++runs;
    last_sk = skolem_consts_.size();

    ensure_ground_pattern_index(source_lemmas_, pat_idx);
    if (pat_idx.by_fn.empty()) return false;

    std::unordered_set<TermVariable*> bvars(qi.vars.begin(), qi.vars.end());
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> body_syms;
    collect_user_syms(qi.body, body_syms);

    std::vector<std::pair<Term*, size_t>> pats;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_p;
    std::vector<Term*> st{qi.body};
    while (!st.empty() && pats.size() < 64) {
        Term* t = st.back(); st.pop_back();
        if (!t || !seen_p.insert(t).second) continue;
        if (t->is_quantified()) continue;
        if (t->is_annotated()) { st.push_back(t->as_annot()->subterm()); continue; }
        if (!t->is_application()) continue;
        auto* a = t->as_app();
        if (is_data_term(t) && pat_idx.by_fn.count(a->function()) &&
            !collect_target_vars(t, bvars).empty()) {
            size_t sz = term_dag_size(t, 25);
            if (sz <= 24) pats.emplace_back(t, sz);
        }
        for (Term* p : a->parameters()) st.push_back(p);
    }
    if (pats.empty()) return false;
    std::sort(pats.begin(), pats.end(), [](const auto& a, const auto& b) {
        if (a.second != b.second) return a.second > b.second;
        return a.first->id() < b.first->id();
    });

    struct PartialBind {
        std::vector<std::pair<TermVariable*, Term*>> binds;
        int score = 0;
        bool has_eq_link = false;
    };
    auto canonical_eq = [](const PartialBind& x, const PartialBind& y) {
        return x.binds == y.binds;
    };

    std::vector<PartialBind> partials;
    for (const auto& [pat, _] : pats) {
        auto bit = pat_idx.by_fn.find(pat->as_app()->function());
        if (bit == pat_idx.by_fn.end()) continue;
        for (Term* gnd : bit->second) {
            std::unordered_map<TermVariable*, Term*> bmap;
            int budget = 128;
            if (!match_pattern_rec(pat, gnd, bvars, bmap, 0, budget) || bmap.empty()) continue;
            PartialBind pb;
            pb.binds.reserve(bmap.size());
            bool has_sk = false;
            for (TermVariable* v : qi.vars) {
                auto it = bmap.find(v);
                if (it != bmap.end()) {
                    pb.binds.emplace_back(v, it->second);
                    if (skolem_set_.count(it->second)) has_sk = true;
                }
            }
            if (auto eit = pat_idx.eq_linked_syms.find(gnd); eit != pat_idx.eq_linked_syms.end()) {
                for (Term* bs : body_syms) {
                    if (eit->second.count(bs)) { pb.has_eq_link = true; break; }
                }
            }
            pb.score = (pb.has_eq_link ? 100 : 0) +
                       static_cast<int>(pb.binds.size()) * 10 +
                       (has_sk ? 2 : 0);
            bool dup = false;
            for (auto& ex : partials) {
                if (canonical_eq(ex, pb)) {
                    if (pb.score > ex.score) { ex.score = pb.score; ex.has_eq_link = pb.has_eq_link; }
                    dup = true;
                    break;
                }
            }
            if (!dup) partials.push_back(std::move(pb));
            if (partials.size() >= 64) break;
        }
        if (partials.size() >= 64) break;
    }
    if (partials.empty()) return false;

    std::sort(partials.begin(), partials.end(), [](const PartialBind& a, const PartialBind& b) {
        if (a.score != b.score) return a.score > b.score;
        return a.binds.size() > b.binds.size();
    });
    if (partials.size() > 16) partials.resize(16);

    bool any_added = false;
    int emitted = 0;
    size_t seeds = std::min<size_t>(partials.size(), 6);
    for (size_t si = 0; si < seeds && emitted < 8; ++si) {
        std::unordered_map<TermVariable*, Term*> merged;
        for (const auto& [v, t] : partials[si].binds) merged[v] = t;
        for (size_t j = 0; j < partials.size() && merged.size() < qi.vars.size(); ++j) {
            if (j == si) continue;
            bool compat = true;
            bool adds_new = false;
            for (const auto& [v, t] : partials[j].binds) {
                auto it = merged.find(v);
                if (it != merged.end()) {
                    if (it->second != t) { compat = false; break; }
                } else {
                    adds_new = true;
                }
            }
            if (compat && adds_new) {
                for (const auto& [v, t] : partials[j].binds) merged.emplace(v, t);
            }
        }
        // Only emit if it covers >= 2 vars or binds to a Skolem / equality-linked term
        bool has_sk = false;
        for (const auto& [_, t] : merged) if (skolem_set_.count(t)) { has_sk = true; break; }
        if (merged.size() < 2 && !has_sk && !partials[si].has_eq_link) continue;

        std::unordered_map<TermVariable*, Term*> sm_zero;
        std::unordered_map<TermVariable*, Term*> sm_sym;
        bool differs = false;
        for (TermVariable* v : qi.vars) {
            auto it = merged.find(v);
            if (it != merged.end()) {
                sm_zero[v] = it->second;
                sm_sym[v] = it->second;
            } else if (v->sort()->is_bitvec_sort()) {
                Term* z = bv_const_of(th_, BigInt(0), v->sort()->bitvec_width());
                sm_zero[v] = z;
                Term* sv = sym_vals.at(v);
                sm_sym[v] = sv;
                if (sv != z) differs = true;
            } else {
                Term* sv = sym_vals.at(v);
                sm_zero[v] = sv;
                sm_sym[v] = sv;
            }
        }
        if (emit_inst_lemma(qi_idx, sm_zero)) {
            any_added = true;
            ++emitted;
        }
        if (differs && emitted < 8) {
            if (emit_inst_lemma(qi_idx, sm_sym)) {
                any_added = true;
                ++emitted;
            }
        }
    }
    return any_added;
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
        // Optional static alias substitution for top-level `(= a (lambda ...))` definitions
        // when any assertion/assumption contains a lambda (disabled under track_cores).
        auto should_cancel = [this]() -> bool {
            return term_req_ && term_req_->is_termination_requested();
        };
        bool any_lam_in = false;
        for (Term* a : assertions) if (a && term_contains_lambda(a)) { any_lam_in = true; break; }
        if (!any_lam_in) {
            for (Term* a : assumptions) if (a && term_contains_lambda(a)) { any_lam_in = true; break; }
        }
        std::vector<Term*> pre_asserts(assertions.begin(), assertions.end());
        std::vector<bool> skip_pre(pre_asserts.size(), false);
        std::vector<Term*> pre_assumps(assumptions.begin(), assumptions.end());
        if (any_lam_in && !track_cores) {
            auto subst_aliases_rec = [&](Term* root) -> Term* {
                if (!root || lam_aliases_.empty()) return root;
                return transform_term(th_, root, [&](Term* u) -> Term* {
                    auto it = lam_aliases_.find(u);
                    return (it != lam_aliases_.end()) ? it->second : u;
                }, should_cancel);
            };
            for (size_t i = 0; i < pre_asserts.size(); ++i) {
                if (!pre_asserts[i]) continue;
                Term* ea = expand_definitions(th_, pre_asserts[i], should_cancel);
                if (!ea) throw BvTimeout{};
                pre_asserts[i] = strip_annotations(formula_unlet(ea));
            }
            for (int pass = 0; pass < 8; ++pass) {
                bool ch = false;
                for (size_t i = 0; i < pre_asserts.size(); ++i) {
                    if (skip_pre[i] || !pre_asserts[i]) continue;
                    Term* t = pre_asserts[i];
                    while (t && t->is_annotated()) t = t->as_annot()->subterm();
                    if (!t || !t->is_application() ||
                        t->as_app()->function()->name() != smtlib::EQUALS ||
                        t->as_app()->num_params() != 2) continue;
                    Term* a = t->as_app()->param(0);
                    Term* b = t->as_app()->param(1);
                    auto is_arr_sym = [&](Term* x) {
                        return x && x->is_application() && x->as_app()->num_params() == 0 &&
                               x->as_app()->function()->is_uninterpreted() &&
                               !x->as_app()->function()->is_defined() && !lam_aliases_.count(x);
                    };
                    Term *var = nullptr, *rhs = nullptr;
                    if (is_arr_sym(a) && term_contains_lambda(b)) { var = a; rhs = b; }
                    else if (is_arr_sym(b) && term_contains_lambda(a)) { var = b; rhs = a; }
                    if (var && !BvRewriter::occurs_in_with_subst(var, rhs, lam_aliases_)) {
                        lam_aliases_.emplace(var, rhs);
                        skip_pre[i] = true;
                        ch = true;
                    }
                }
                if (!ch) break;
                for (size_t i = 0; i < pre_asserts.size(); ++i) {
                    if (!skip_pre[i] && pre_asserts[i]) {
                        pre_asserts[i] = subst_aliases_rec(pre_asserts[i]);
                        if (!pre_asserts[i]) throw BvTimeout{};
                    }
                }
            }
            if (!lam_aliases_.empty()) {
                for (size_t i = 0; i < pre_assumps.size(); ++i) {
                    if (pre_assumps[i]) {
                        Term* ea = expand_definitions(th_, pre_assumps[i], should_cancel);
                        if (!ea) throw BvTimeout{};
                        pre_assumps[i] = subst_aliases_rec(strip_annotations(formula_unlet(ea)));
                        if (!pre_assumps[i]) throw BvTimeout{};
                    }
                }
            }
        }

        for (size_t i = 0; i < pre_asserts.size(); ++i) {
            if (skip_pre[i]) continue;
            Term* a = pre_asserts[i];
            if (!a) continue;
            Term* norm = normalize_and_abstract(a, /*allow_func_skolem=*/true);
            if (term_contains_lambda(norm)) return BvResult::UNSUPPORTED;
            std::string nm = (i < assertion_names.size()) ? assertion_names[i] : std::string();
            if (!nm.empty() || emitted_lemmas_.insert(norm).second) {
                emitted_lemmas_.insert(norm);
                lemmas_.push_back(norm);
                source_lemmas_.push_back(norm);
                lemma_names_.push_back(std::move(nm));
            }
        }

        std::vector<Term*> norm_assumps;
        std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> norm_to_orig_assump;
        norm_assumps.reserve(pre_assumps.size());
        for (size_t i = 0; i < pre_assumps.size(); ++i) {
            Term* a = pre_assumps[i];
            if (!a) continue;
            Term* norm = normalize_and_abstract(a, /*allow_func_skolem=*/true);
            if (term_contains_lambda(norm)) return BvResult::UNSUPPORTED;
            norm_assumps.push_back(norm);
            norm_to_orig_assump[norm].push_back(assumptions[i]);
        }
        drain_fp_bv_axioms();

        parent_ = std::make_unique<BvTheory>(th_, logger_, term_req_);
        const int max_rounds = 384;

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
                    std::vector<Term*> created_sk;
                    created_sk.reserve(quants_[i].vars.size());
                    for (TermVariable* v : quants_[i].vars) {
                        FunctionSymbol* sf = th_.get_or_create_fresh_aux_fun(
                            "@bqsk_" + std::to_string(fresh_ctr_++), {}, v->sort());
                        Term* skt = th_.term(sf);
                        sm[v] = skt;
                        created_sk.push_back(skt);
                        skolem_consts_.push_back(skt);
                        skolem_set_.insert(skt);
                    }
                    Term* sk_proxy = quants_[i].proxy;
                    Term* inst = substitute_term(th_, quants_[i].body, sm);
                    Term* abs_inst = normalize_and_abstract(inst, /*allow_func_skolem=*/false);
                    drain_fp_bv_axioms();
                    std::unordered_set<Term*, TermPtrHash, TermPtrEq> dsyms;
                    collect_user_syms(abs_inst, dsyms, 32);
                    std::vector<Term*> dvec(dsyms.begin(), dsyms.end());
                    for (Term* skt : created_sk) skolem_def_syms_[skt] = dvec;
                    // Wait: (not (forall X B)) => exists X (not B); after Skolemization of X,
                    // any nested positive `forall` inside `(not B)` stays clean under `not`.
                    Term* sk_lem = th_.mk_implies(th_.mk_not(sk_proxy), th_.mk_not(abs_inst));
                    if (emitted_lemmas_.insert(sk_lem).second) {
                        lemmas_.push_back(sk_lem);
                        source_lemmas_.push_back(sk_lem);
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
                if (ts.size() <= 1) continue;
                struct SortItem {
                    uint32_t sel;
                    bool not_skolem;
                    bool is_const;
                    uint64_t id;
                    Term* t;
                };
                std::vector<SortItem> items;
                items.reserve(ts.size());
                for (Term* t : ts) {
                    auto it = sel_count_.find(t);
                    uint32_t cnt = (it != sel_count_.end()) ? it->second : 0u;
                    items.push_back({cnt, skolem_set_.count(t) == 0, t->is_constant(), t->id(), t});
                }
                std::sort(items.begin(), items.end(), [](const SortItem& a, const SortItem& b) {
                    if (a.sel != b.sel) return a.sel < b.sel;
                    if (a.not_skolem != b.not_skolem) return a.not_skolem < b.not_skolem;
                    if (a.is_const != b.is_const) return a.is_const < b.is_const;
                    return a.id < b.id;
                });
                for (size_t i = 0; i < ts.size(); ++i) ts[i] = items[i].t;
            }

            // Build deduplicated UF cache + macro metadata ONCE per parent SAT model round.
            const ModelUfCache uf_cache = build_model_uf_cache(*parent_);
            constexpr uint32_t kQuantIcValueLimit = 16;

            bool added_lemma = false;
            bool mbqi_complete = true;
            size_t num_satisfied = 0;
            GroundPatternIndex pat_idx;

            auto try_ground_fallback = [&](size_t qidx, const QuantInfo& qi_ref) -> bool {
                std::unordered_map<TermVariable*, Term*> sm;
                std::vector<Term*> used_terms;
                used_terms.reserve(qi_ref.vars.size());
                for (TermVariable* v : qi_ref.vars) {
                    Sort* rs = v->sort()->real_sort();
                    auto it = ground_terms_.find(rs);
                    if (it != ground_terms_.end() && !it->second.empty()) {
                        Term* best = it->second[0];
                        uint32_t best_c = sel_count_.count(best) ? sel_count_.at(best) : 0u;
                        for (Term* c : it->second) {
                            uint32_t cc = sel_count_.count(c) ? sel_count_.at(c) : 0u;
                            if (cc < best_c) { best = c; best_c = cc; }
                        }
                        sm[v] = best;
                        used_terms.push_back(best);
                    } else {
                        sm[v] = parent_->default_value_for(rs);
                    }
                }
                if (emit_inst_lemma(qidx, sm)) {
                    for (Term* ut : used_terms) ++sel_count_[ut];
                    return true;
                }
                // Try rotating one variable through alternative ground terms to avoid stalling on duplicates.
                for (TermVariable* v : qi_ref.vars) {
                    Sort* rs = v->sort()->real_sort();
                    auto it = ground_terms_.find(rs);
                    if (it == ground_terms_.end()) continue;
                    Term* orig = sm[v];
                    size_t tried = 0;
                    for (Term* c : it->second) {
                        if (c == orig) continue;
                        sm[v] = c;
                        if (emit_inst_lemma(qidx, sm)) {
                            ++sel_count_[c];
                            return true;
                        }
                        if (++tried >= 32) break;
                    }
                    sm[v] = orig;
                }
                return false;
            };

            auto is_safe_model_term = [&](Term* mv,
                                          const std::unordered_set<Term*, TermPtrHash, TermPtrEq>& known_u) -> bool {
                if (!mv) return false;
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
                std::vector<Term*> st{mv};
                while (!st.empty()) {
                    Term* x = st.back(); st.pop_back();
                    if (!x || !vis.insert(x).second) continue;
                    if (x->is_constant()) continue;
                    if (x->is_application()) {
                        auto* xa = x->as_app();
                        std::string_view xn = xa->function()->name();
                        if (xa->num_params() == 0 && xa->function()->is_uninterpreted()) {
                            if (is_u_sort(x->sort())) {
                                if (!known_u.count(x)) return false;
                            } else if (is_internal_bv_aux_name(xn)) {
                                return false;
                            }
                            continue;
                        }
                        for (Term* p : xa->parameters()) st.push_back(p);
                    } else {
                        return false;
                    }
                }
                return true;
            };

            // Reusable incremental MBQI child solver for all non-nested foralls without U-tokens
            // in this round (fixes parent's model equalities at level 0 and passes each forall's
            // negated body as a per-call assumption, avoiding per-forall solver re-initialization).
            std::unique_ptr<BvTheory> shared_qf;
            std::vector<Term*> shared_base_asserts;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> shared_base_seen;

            auto is_partial_fp_op = [](std::string_view fn) noexcept {
                return fn == smtlib::FP_MIN || fn == smtlib::FP_MAX ||
                       fn == smtlib::FP_TO_SBV || fn == smtlib::FP_TO_UBV;
            };

            for (size_t qi_idx : active_foralls) {
                if (term_req_ && term_req_->is_termination_requested()) return BvResult::UNKNOWN;

                if (quants_[qi_idx].fully_expanded) {
                    ++num_satisfied;
                    continue;
                }
                if (!quants_[qi_idx].has_opaque_bound_var) {
                    if (try_finite_expand(qi_idx)) {
                        added_lemma = true;
                        mbqi_complete = false;
                        continue;
                    }
                }

                const QuantInfo qi = quants_[qi_idx];

                // Nested quantifiers with opaque bound vars fall back directly to ground inst.
                if (qi.has_opaque_bound_var && qi.has_nested_quant) {
                    mbqi_complete = false;
                    if (try_ground_fallback(qi_idx, qi)) added_lemma = true;
                    continue;
                }

                // Exact child MBQI check (also enabled for Array/U bound vars when non-nested!).
                bool model_ok = true;
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> u_tokens;
                Term* body_model = replace_model_terms(qi.body, *parent_, uf_cache, u_tokens, model_ok);
                if (!model_ok) {
                    mbqi_complete = false;
                    if (qi.has_opaque_bound_var && try_ground_fallback(qi_idx, qi)) added_lemma = true;
                    continue;
                }

                std::vector<Term*> base_model_asserts;
                std::unordered_map<Sort*, std::vector<Term*>> u_by_sort;
                for (Term* ut : u_tokens) u_by_sort[ut->sort()->real_sort()].push_back(ut);
                for (const auto& [s, uts] : u_by_sort) {
                    (void)s;
                    if (uts.size() >= 2) base_model_asserts.push_back(th_.mk_distinct(uts));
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
                            is_bitblasted_sort(t->sort())) {
                            Term* mv = parent_->evaluate(t);
                            base_model_asserts.push_back(th_.mk_eq(t, mv));
                        } else {
                            if (a->function()->is_intern() && is_partial_fp_op(a->function()->name()) &&
                                t->free_vars().empty()) {
                                Term* mv = parent_->evaluate(t);
                                if (mv) base_model_asserts.push_back(th_.mk_eq(t, mv));
                            }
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

                BvResult cres = BvResult::UNKNOWN;
                std::function<Term*(Term*)> eval_child;
                std::unique_ptr<BvTheory> child_qf;
                std::unique_ptr<BvQuantSolver> child_q;
                if (qi.has_nested_quant) {
                    if (depth_ < 6) {
                        std::vector<Term*> mbqi_asserts = std::move(base_model_asserts);
                        mbqi_asserts.push_back(neg_inst);
                        child_q = std::make_unique<BvQuantSolver>(th_, logger_, term_req_);
                        child_q->depth_ = depth_ + 1;
                        cres = child_q->solve(mbqi_asserts, {}, backend);
                        eval_child = [&](Term* t) { return child_q->evaluate(t); };
                    } else {
                        mbqi_complete = false;
                        continue;
                    }
                } else if (u_tokens.empty() && active_foralls.size() >= 2 &&
                           !qi.has_opaque_bound_var &&
                           term_dag_size(neg_inst, 256) < 256) {
                    bool pure_bb_base = true;
                    for (Term* ba : base_model_asserts) {
                        if (ba->is_application() && ba->as_app()->num_params() == 2) {
                            Sort* s0 = ba->as_app()->param(0)->sort()->real_sort();
                            if (!s0->is_bool_sort() && !s0->is_bitvec_sort() &&
                                !s0->is_fp_sort() && !s0->is_rm_sort()) {
                                pure_bb_base = false;
                                break;
                            }
                        }
                    }
                    if (pure_bb_base) {
                        if (!shared_qf) shared_qf = std::make_unique<BvTheory>(th_, logger_, term_req_);
                        for (Term* ba : base_model_asserts) {
                            if (shared_base_seen.insert(ba).second) shared_base_asserts.push_back(ba);
                        }
                        Term* assump_arr[1] = {neg_inst};
                        cres = shared_qf->solve(shared_base_asserts, assump_arr, backend);
                        eval_child = [&](Term* t) { return shared_qf->evaluate(t); };
                    } else {
                        std::vector<Term*> mbqi_asserts = std::move(base_model_asserts);
                        mbqi_asserts.push_back(neg_inst);
                        child_qf = std::make_unique<BvTheory>(th_, logger_, term_req_);
                        cres = child_qf->solve(mbqi_asserts, {}, backend);
                        eval_child = [&](Term* t) { return child_qf->evaluate(t); };
                    }
                } else {
                    std::vector<Term*> mbqi_asserts = std::move(base_model_asserts);
                    mbqi_asserts.push_back(neg_inst);
                    child_qf = std::make_unique<BvTheory>(th_, logger_, term_req_);
                    cres = child_qf->solve(mbqi_asserts, {}, backend);
                    eval_child = [&](Term* t) { return child_qf->evaluate(t); };
                }

                // UNSAT is 100% sound even for Array/U bound vars: no assignment in any extension
                // of parent_'s model falsifies body_model.
                if (cres == BvResult::UNSAT) {
                    ++num_satisfied;
                    continue;
                }
                if (cres != BvResult::SAT) {
                    mbqi_complete = false;
                    // Adaptive quant_ic_value_limit fallback for both nested and non-nested quants.
                    if (try_ground_fallback(qi_idx, qi)) added_lemma = true;
                    continue;
                }

                uint32_t& ic_cnt = ic_inst_count_[qi.proxy];
                ++ic_cnt;
                std::unordered_map<TermVariable*, Term*> ce_vals;
                std::unordered_map<TermVariable*, Term*> sym_vals;
                std::vector<Term*> picked_gterms;
                for (size_t k = 0; k < qi.vars.size(); ++k) {
                    Sort* vrs = qi.vars[k]->sort()->real_sort();
                    Term* mv = eval_child(ics[k]);
                    if (!mv || (qi.has_opaque_bound_var && !is_bitblasted_sort(vrs) &&
                                !is_safe_model_term(mv, u_tokens))) {
                        auto git = ground_terms_.find(vrs);
                        if (git != ground_terms_.end() && !git->second.empty()) {
                            Term* best = git->second[0];
                            uint32_t best_c = sel_count_.count(best) ? sel_count_.at(best) : 0u;
                            for (Term* c : git->second) {
                                uint32_t cc = sel_count_.count(c) ? sel_count_.at(c) : 0u;
                                if (cc < best_c) { best = c; best_c = cc; }
                            }
                            mv = best;
                        } else {
                            mv = parent_->default_value_for(vrs);
                        }
                    }
                    ce_vals[qi.vars[k]] = mv;
                    auto git = val_to_gterms.find(mv);
                    if (git != val_to_gterms.end() && !git->second.empty()) {
                        sym_vals[qi.vars[k]] = git->second.front();
                        picked_gterms.push_back(git->second.front());
                    } else {
                        sym_vals[qi.vars[k]] = mv;
                    }
                }

                // 1) Symbolic value matching (non-constant user/Skolem terms preferred)
                bool this_added = emit_inst_lemma(qi_idx, sym_vals);
                if (this_added) {
                    for (Term* gt : picked_gterms) ++sel_count_[gt];
                }

                // 1b) Direct Skolem constant instantiation (@bqsk_*) before derived terms
                //     (skip for nested quantifiers with opaque/many vars so instantiating does not
                //      multiply inner array/FP quantifiers across rounds).
                if ((!qi.has_nested_quant || (!qi.has_opaque_bound_var && qi.vars.size() <= 2 && quants_.size() < 8)) &&
                    round >= 1 && !skolem_consts_.empty()) {
                    if (emit_skolem_const_lemmas(qi_idx, qi, sym_vals)) {
                        this_added = true;
                    }
                }

                // 1c) Joint structural pattern matching
                if (!qi.has_nested_quant && round >= 1) {
                    if (emit_joint_pattern_lemmas(qi_idx, qi, sym_vals, pat_idx)) {
                        this_added = true;
                    }
                }

                // 2) BvInverter (only for non-opaque bound vars under quant_ic_value_limit)
                if (!qi.has_nested_quant && !qi.has_opaque_bound_var &&
                    round >= 1 && round <= 12 && ic_cnt <= kQuantIcValueLimit) {
                    if (emit_inverter_lemmas(qi_idx, qi.body, qi.vars, ce_vals, sym_vals)) {
                        this_added = true;
                    }
                }

                // 2b) Direct & bitwise-complement matching for masked undef refinement
                if (!qi.has_nested_quant && !qi.has_opaque_bound_var &&
                    round >= 1 && bvnot_tried_quants_.insert(qi.proxy).second) {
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
                        // Pass 1: direct ground constants first
                        for (TermVariable* tv : qi.vars) {
                            if (emitted_n >= 8) break;
                            if (!tv->sort()->is_bitvec_sort()) continue;
                            uint32_t tw = tv->sort()->bitvec_width();
                            auto bit = body_bv_consts.find(tw);
                            if (bit == body_bv_consts.end()) continue;
                            for (size_t gi = 0; gi < bit->second.size() && emitted_n < 8; ++gi) {
                                nsm[tv] = bit->second[gi];
                                if (emit_inst_lemma(qi_idx, nsm)) {
                                    this_added = true;
                                    ++emitted_n;
                                }
                            }
                            nsm[tv] = sym_vals.at(tv);
                        }
                        // Pass 2: derived (bvnot gt) terms
                        for (TermVariable* tv : qi.vars) {
                            if (emitted_n >= 8) break;
                            if (!tv->sort()->is_bitvec_sort()) continue;
                            uint32_t tw = tv->sort()->bitvec_width();
                            auto bit = body_bv_consts.find(tw);
                            if (bit == body_bv_consts.end()) continue;
                            Sort* s1[1] = {tv->sort()};
                            FunctionSymbol* notf = th_.get_function(smtlib::BVNOT, s1);
                            for (size_t gi = 0; gi < bit->second.size() && emitted_n < 8; ++gi) {
                                nsm[tv] = th_.term(notf, bit->second[gi]);
                                if (emit_inst_lemma(qi_idx, nsm)) {
                                    this_added = true;
                                    ++emitted_n;
                                }
                            }
                            nsm[tv] = sym_vals.at(tv);
                        }
                    }
                }

                // 3) Fall back to concrete counterexample value (or ground fallback under quant_ic_value_limit).
                if (!this_added) {
                    this_added = emit_inst_lemma(qi_idx, ce_vals);
                }
                if (!this_added && (qi.has_opaque_bound_var || ic_cnt >= kQuantIcValueLimit)) {
                    this_added = try_ground_fallback(qi_idx, qi);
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
    if (!lam_aliases_.empty() && term) {
        Term* sub = transform_term(th_, term, [&](Term* u) -> Term* {
            auto it = lam_aliases_.find(u);
            return (it != lam_aliases_.end()) ? it->second : u;
        });
        if (sub) term = sub;
    }
    return parent_->evaluate(term);
}

bool BvQuantSolver::check_assertions(std::span<Term* const> assertions, std::string& out_error) {
    if (!parent_) return true;
    auto has_any_quant = [](Term* root) -> bool {
        std::unordered_set<Term*> vis;
        std::vector<Term*> st{root};
        while (!st.empty()) {
            Term* t = st.back();
            st.pop_back();
            if (!t || !vis.insert(t).second) continue;
            if (t->is_quantified()) return true;
            if (t->is_annotated()) st.push_back(t->as_annot()->subterm());
            else if (t->is_let()) {
                st.push_back(t->as_let()->subterm());
                for (Term* v : t->as_let()->values()) st.push_back(v);
            } else if (t->is_application()) {
                auto* app = t->as_app();
                if (app->function()->is_defined() && app->function()->definition()) {
                    st.push_back(app->function()->definition());
                }
                for (Term* p : app->parameters()) st.push_back(p);
            }
        }
        return false;
    };
    auto strip_vacuous = [&](Term* t) -> Term* {
        while (t) {
            while (t->is_annotated()) t = t->as_annot()->subterm();
            if (!t->is_quantified()) break;
            auto* q = t->as_quant();
            std::unordered_set<TermVariable*> targets(q->variables().begin(), q->variables().end());
            if (!collect_target_vars(q->subformula(), targets).empty()) break;
            t = q->subformula();
        }
        return t;
    };
    std::vector<Term*> work;
    work.reserve(assertions.size());
    for (Term* a : assertions) work.push_back(a);
    while (!work.empty()) {
        Term* cur = strip_vacuous(work.back());
        work.pop_back();
        if (!cur) continue;
        if (cur->is_application() && cur->as_app()->function()->name() == smtlib::AND) {
            for (Term* p : cur->as_app()->parameters()) work.push_back(p);
            continue;
        }
        if (has_any_quant(cur)) continue;
        if (evaluate(cur) != th_.true_term()) {
            out_error = "BV quant model check failed on assertion: " + cur->to_string();
            return false;
        }
    }
    return true;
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

} // namespace helix::bv
