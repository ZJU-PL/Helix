#include "convert/clausifier.hpp"
#include "logic/pb_utils.hpp"
#include "convert/core_preproc.hpp"
#include "convert/ite_flattener.hpp"
#include "convert/lambda_lift.hpp"
#include "logic/exceptions.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "proof/proof_tracker.hpp"
#include "proof/resolute_rules.hpp"
#include "theory/quant/quantifier_theory.hpp"
#include "theory/strings/string_rewriter.hpp"
#include "theory/strings/string_state.hpp"
#include "theory/strings/string_theory.hpp"

#include <algorithm>
#include <functional>
#include <map>

namespace helix {

Clausifier::Clausifier(DPLLEngine& engine, CClosure& cc, ArrayTheory& arr,
                       DataTypeTheory& dt, LinArSolve& linar)
    : engine_(engine), th_(engine.smt_theory()), cc_(cc), arr_(arr),
      dt_(dt), linar_(linar), bv2int_(engine.smt_theory()) {
    true_atom_ = engine_.create_bool_var(th_.true_term());
    true_lit_ = true_atom_->get_pos_lit();
    false_lit_ = true_atom_->get_neg_lit();
    engine_.add_formula_clause({true_lit_}, engine_.own_annotation<TautologyAnnotation>("true"));
}

Literal Clausifier::make_bool_const(bool val) {
    return val ? true_lit_ : false_lit_;
}

Literal Clausifier::find_literal(Term* t) const {
    if (t == th_.true_term()) return true_lit_;
    if (t == th_.false_term()) return false_lit_;
    auto it = lit_cache_.find(t);
    return it == lit_cache_.end() ? Literal() : it->second;
}

namespace {

Term* unwrap_annot_local(Term* t) {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

bool is_app_named_local(Term* t, std::string_view name) {
    t = unwrap_annot_local(t);
    return t && t->is_application() && t->as_app()->function()->name() == name;
}

bool is_eq_pair_local(Term* t, Term*& lhs, Term*& rhs) {
    t = unwrap_annot_local(t);
    if (!t || !t->is_application() || t->as_app()->function()->name() != smtlib::EQUALS ||
        t->as_app()->num_params() != 2) {
        return false;
    }
    lhs = unwrap_annot_local(t->as_app()->param(0));
    rhs = unwrap_annot_local(t->as_app()->param(1));
    return true;
}

Term* strip_neg_local(Term* t, bool& out_neg) {
    t = unwrap_annot_local(t);
    out_neg = false;
    while (is_app_named_local(t, smtlib::NOT) && t->as_app()->num_params() == 1) {
        out_neg = !out_neg;
        t = unwrap_annot_local(t->as_app()->param(0));
    }
    return t;
}

bool term_has_bv_local(Term* root) {
    if (!root) return false;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (BvToIntUtils::sort_has_bv(t->sort())) return true;
        if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_quantified()) {
            for (TermVariable* tv : t->as_quant()->variables()) {
                if (BvToIntUtils::sort_has_bv(tv->sort())) return true;
            }
            stk.push_back(t->as_quant()->subformula());
        } else if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) stk.push_back(p);
        } else if (t->is_match()) {
            stk.push_back(t->as_match()->data_term());
            for (const auto& c : t->as_match()->cases()) stk.push_back(c.body);
        }
    }
    return false;
}

bool is_int_affine_local(const SMTAffineTerm& t) {
    if (!t.constant().is_integral()) return false;
    for (const auto& ent : t.summands()) {
        if (!ent.key || !ent.key->sort()->real_sort()->is_int_sort() || !ent.value.is_integral()) {
            return false;
        }
    }
    return true;
}

bool negated_arith_to_affine_ex_local(Term* lit, SMTAffineTerm& out_aff, bool& out_strict,
                                      bool allow_int_tighten) {
    bool neg = false;
    Term* atom = strip_neg_local(lit, neg);
    if (!atom || !atom->is_application() || atom->as_app()->num_params() != 2) return false;
    std::string_view fn = atom->as_app()->function()->name();
    Term* a = atom->as_app()->param(0);
    Term* b = atom->as_app()->param(1);
    if (!a->sort()->real_sort()->is_numeric_sort() || !b->sort()->real_sort()->is_numeric_sort()) return false;
    SMTAffineTerm aa = SMTAffineTerm::from_term(a);
    SMTAffineTerm bb = SMTAffineTerm::from_term(b);
    bool is_int = allow_int_tighten &&
                  a->sort()->real_sort()->is_int_sort() && b->sort()->real_sort()->is_int_sort() &&
                  is_int_affine_local(aa) && is_int_affine_local(bb);
    out_strict = false;
    if (fn == smtlib::LEQ) {
        if (neg) { out_aff = aa; out_aff.add(Rational::mone(), bb); }
        else     { out_aff = bb; out_aff.add(Rational::mone(), aa); if (is_int) out_aff.add(Rational::one()); else out_strict = true; }
        return true;
    }
    if (fn == smtlib::LT) {
        if (neg) { out_aff = aa; out_aff.add(Rational::mone(), bb); if (is_int) out_aff.add(Rational::one()); else out_strict = true; }
        else     { out_aff = bb; out_aff.add(Rational::mone(), aa); }
        return true;
    }
    if (fn == smtlib::GEQ) {
        if (neg) { out_aff = bb; out_aff.add(Rational::mone(), aa); }
        else     { out_aff = aa; out_aff.add(Rational::mone(), bb); if (is_int) out_aff.add(Rational::one()); else out_strict = true; }
        return true;
    }
    if (fn == smtlib::GT) {
        if (neg) { out_aff = bb; out_aff.add(Rational::mone(), aa); if (is_int) out_aff.add(Rational::one()); else out_strict = true; }
        else     { out_aff = aa; out_aff.add(Rational::mone(), bb); }
        return true;
    }
    return false;
}

bool negated_arith_to_affine_local(Term* lit, SMTAffineTerm& out_aff, bool& out_strict) {
    return negated_arith_to_affine_ex_local(lit, out_aff, out_strict, false);
}

bool is_la_equiv_pair_scaled_local(Term* target_lit, Term* neg_base_lit,
                                   bool allow_int_tighten, std::string& out_params,
                                   Rational* out_slack = nullptr) {
    SMTAffineTerm a1, a2;
    bool s1 = false, s2 = false;
    if (!negated_arith_to_affine_ex_local(target_lit, a1, s1, allow_int_tighten)) return false;
    if (!negated_arith_to_affine_ex_local(neg_base_lit, a2, s2, allow_int_tighten)) return false;
    SMTAffineTerm sum = a1;
    sum.add(Rational::one(), a2);
    if (sum.is_constant()) {
        int sg = sum.constant().signum();
        if (sg > 0 || (sg == 0 && (s1 || s2))) {
            out_params = "1,1";
            if (out_slack) *out_slack = sum.constant();
            return true;
        }
    }
    if (a1.summands().empty() || a2.summands().empty() || a1.summands().size() != a2.summands().size()) {
        return false;
    }
    const auto& fe = *a1.summands().begin();
    const Rational* b1 = a2.summands().find_ptr(fe.key);
    if (!b1 || b1->is_zero() || fe.value.is_zero()) return false;
    Rational k = fe.value.negate().div(*b1);
    if (k.signum() <= 0) return false;
    SMTAffineTerm scaled = a1;
    scaled.add(k, a2);
    if (!scaled.is_constant()) return false;
    int sg = scaled.constant().signum();
    if (sg > 0 || (sg == 0 && (s1 || s2))) {
        out_params = "1," + k.to_string();
        if (out_slack) *out_slack = scaled.constant();
        return true;
    }
    return false;
}

} // namespace

Term* Clausifier::mk_raw_not(Term* t) {
    return th_.term(th_.not_fun(), unwrap_annot_local(t));
}

Term* Clausifier::mk_raw_eq(Term* a, Term* b) {
    a = unwrap_annot_local(a);
    b = unwrap_annot_local(b);
    if (a == b) return th_.term(th_.get_equals_fun(a->sort()->real_sort()), a, b);
    return th_.mk_eq(a, b);
}

Term* Clausifier::mk_res_assume(Term* f) {
    if (!res_assume_fn_) {
        Sort* bs = th_.bool_sort();
        Sort* p1[1] = {bs};
        res_assume_fn_ = th_.get_or_create_instantiated_fun("assume", {}, p1, bs, FunctionSymbol::INTERNAL);
    }
    return th_.term(res_assume_fn_, unwrap_annot_local(f));
}

Term* Clausifier::mk_res_axiom(ResoluteRule rule, const std::vector<Term*>& lits, std::string_view param) {
    if (!res_axiom_fn_) {
        Sort* bs = th_.bool_sort();
        Sort* p1[1] = {bs};
        res_axiom_fn_ = th_.get_or_create_instantiated_fun("axiom", {}, p1, bs, FunctionSymbol::INTERNAL);
    }
    Term* ct = nullptr;
    if (lits.empty()) ct = th_.false_term();
    else if (lits.size() == 1) ct = unwrap_annot_local(lits[0]);
    else {
        std::vector<Term*> raw;
        raw.reserve(lits.size());
        for (Term* l : lits) raw.push_back(unwrap_annot_local(l));
        ct = th_.term(th_.or_fun(), raw);
    }
    std::vector<Annotation> anns;
    Annotation a;
    a.key = th_.intern_string(resolute_rule_name(rule));
    if (!param.empty()) a.value = th_.intern_string(param);
    else a.value = std::monostate{};
    anns.push_back(a);
    return th_.term(res_axiom_fn_, th_.annotated_term(anns, ct));
}

Term* Clausifier::mk_res_step(Term* piv, Term* p1, Term* p2) {
    if (!res_res_fn_) {
        Sort* bs = th_.bool_sort();
        Sort* p3[3] = {bs, bs, bs};
        res_res_fn_ = th_.get_or_create_instantiated_fun("res", {}, p3, bs, FunctionSymbol::INTERNAL);
    }
    return th_.term(res_res_fn_, unwrap_annot_local(piv), p1, p2);
}

Term* Clausifier::try_bridge_clause_proof(Term* pf, std::span<Term* const> raw_lits,
                                          const std::vector<Literal>& filtered) {
    if (!pf || raw_lits.empty()) return nullptr;

    std::vector<Term*> tgt_lits;
    tgt_lits.reserve(filtered.size());
    for (Literal l : filtered) tgt_lits.push_back(unwrap_annot_local(l.get_smt_formula(th_)));

    auto is_double_not_of = [](Term* outer, Term* inner) -> bool {
        Term* cur = unwrap_annot_local(outer);
        inner = unwrap_annot_local(inner);
        int pairs = 0;
        while (cur && cur != inner && is_app_named_local(cur, smtlib::NOT) && cur->as_app()->num_params() == 1) {
            Term* mid = unwrap_annot_local(cur->as_app()->param(0));
            if (!is_app_named_local(mid, smtlib::NOT) || mid->as_app()->num_params() != 1) break;
            cur = unwrap_annot_local(mid->as_app()->param(0));
            ++pairs;
        }
        return pairs > 0 && cur == inner;
    };

    auto is_flipped_eq = [](Term* a, Term* b) -> bool {
        a = unwrap_annot_local(a); b = unwrap_annot_local(b);
        bool na = is_app_named_local(a, smtlib::NOT) && a->as_app()->num_params() == 1;
        bool nb = is_app_named_local(b, smtlib::NOT) && b->as_app()->num_params() == 1;
        if (na != nb) return false;
        if (na) {
            a = unwrap_annot_local(a->as_app()->param(0));
            b = unwrap_annot_local(b->as_app()->param(0));
        }
        Term *a0 = nullptr, *a1 = nullptr, *b0 = nullptr, *b1 = nullptr;
        return is_eq_pair_local(a, a0, a1) && is_eq_pair_local(b, b0, b1) &&
               a0 != a1 && a0 == b1 && a1 == b0;
    };

    auto is_bool_proxy_of = [&](Term* tgt, Term* raw, bool& out_eq_true, bool& out_const_first,
                                bool& out_neg_proxy, bool& out_raw_neg, Term*& out_atom) -> bool {
        out_raw_neg = is_app_named_local(raw, smtlib::NOT) && raw->as_app()->num_params() == 1;
        Term* ratom = out_raw_neg ? unwrap_annot_local(raw->as_app()->param(0)) : unwrap_annot_local(raw);
        if (!ratom || ratom == th_.true_term() || ratom == th_.false_term()) return false;
        out_neg_proxy = is_app_named_local(tgt, smtlib::NOT) && tgt->as_app()->num_params() == 1;
        Term* tatom = out_neg_proxy ? unwrap_annot_local(tgt->as_app()->param(0)) : unwrap_annot_local(tgt);
        Term *a = nullptr, *b = nullptr;
        if (!is_eq_pair_local(tatom, a, b)) return false;
        Term* other = nullptr;
        if (a == th_.true_term() && b->sort()->real_sort()->is_bool_sort()) {
            other = b; out_eq_true = true; out_const_first = true;
        } else if (b == th_.true_term() && a->sort()->real_sort()->is_bool_sort()) {
            other = a; out_eq_true = true; out_const_first = false;
        } else if (a == th_.false_term() && b->sort()->real_sort()->is_bool_sort()) {
            other = b; out_eq_true = false; out_const_first = true;
        } else if (b == th_.false_term() && a->sort()->real_sort()->is_bool_sort()) {
            other = a; out_eq_true = false; out_const_first = false;
        } else {
            return false;
        }
        bool eff_neg = out_eq_true ? out_neg_proxy : !out_neg_proxy;
        if (eff_neg != out_raw_neg || other != ratom) return false;
        out_atom = ratom;
        return true;
    };

    auto strip_double_nots = [](Term* t) -> Term* {
        t = unwrap_annot_local(t);
        while (is_app_named_local(t, smtlib::NOT) && t->as_app()->num_params() == 1) {
            Term* mid = unwrap_annot_local(t->as_app()->param(0));
            if (!is_app_named_local(mid, smtlib::NOT) || mid->as_app()->num_params() != 1) break;
            t = unwrap_annot_local(mid->as_app()->param(0));
        }
        return t;
    };
    auto emit_strip_double_nots = [&](Term*& cur_pf_ref, Term* rl, Term* target_s) -> bool {
        Term* cur_l = rl;
        while (cur_l != target_s && is_app_named_local(cur_l, smtlib::NOT) && cur_l->as_app()->num_params() == 1) {
            Term* mid = unwrap_annot_local(cur_l->as_app()->param(0));
            if (!is_app_named_local(mid, smtlib::NOT) || mid->as_app()->num_params() != 1) return false;
            Term* next_l = unwrap_annot_local(mid->as_app()->param(0));
            Term* ax = mk_res_axiom(ResoluteRule::NOT_MINUS, {mk_raw_not(cur_l), next_l});
            cur_pf_ref = mk_res_step(cur_l, cur_pf_ref, ax);
            cur_l = next_l;
        }
        return cur_l == target_s;
    };

    // Lazily build proxy lookup & recursive term equality prover (`:expand` + `:cong` + `:symm` + `:poly+`)
    // so literals lifted to `@ite.*` / `@to_int.*` / `@div.*` bridge soundly instead of dropping `pf`.
    bool proxy_map_built = false;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> raw_to_proxy;
    auto ensure_proxy_map = [&]() {
        if (proxy_map_built) return;
        proxy_map_built = true;
        auto maybe_add = [&](Term* orig, Term* proxy) {
            if (!orig || !proxy || !proxy->is_application()) return;
            auto* app = proxy->as_app();
            if (app->num_params() != 0) return;
            std::string_view nm = app->function()->name();
            if (nm.empty() || nm[0] != '@') return;
            raw_to_proxy.emplace(unwrap_annot_local(orig), proxy);
        };
        for (const auto& [orig, proxy] : ite_proxy_map_) maybe_add(orig, proxy);
        for (const auto& [orig, proxy] : arith_aux_map_) maybe_add(orig, proxy);
    };

    auto mk_trans_pf = [&](Term* a, Term* b, Term* c, Term* pf_ab, Term* pf_bc) -> Term* {
        if (a == b) return pf_bc;
        if (b == c) return pf_ab;
        Term* eq_ab = mk_raw_eq(a, b);
        Term* eq_bc = mk_raw_eq(b, c);
        Term* eq_ac = mk_raw_eq(a, c);
        Term* ax = mk_res_axiom(ResoluteRule::TRANS, {mk_raw_not(eq_ab), mk_raw_not(eq_bc), eq_ac});
        return mk_res_step(eq_bc, pf_bc, mk_res_step(eq_ab, pf_ab, ax));
    };

    std::function<Term*(Term*, Term*, int)> prove_term_eq =
        [&](Term* tr, Term* tt, int depth) -> Term* {
        if (depth > 20 || !tr || !tt) return nullptr;
        tr = unwrap_annot_local(tr);
        tt = unwrap_annot_local(tt);
        if (tr == tt) return mk_res_axiom(ResoluteRule::REFL, {mk_raw_eq(tr, tr)});
        if (tr->sort()->real_sort() != tt->sort()->real_sort()) return nullptr;
        ensure_proxy_map();
        if (auto it = raw_to_proxy.find(tr); it != raw_to_proxy.end() && it->second == tt) {
            return mk_res_axiom(ResoluteRule::EXPAND, {mk_raw_eq(tr, tt)});
        }
        if (auto it = raw_to_proxy.find(tt); it != raw_to_proxy.end() && it->second == tr) {
            return mk_res_axiom(ResoluteRule::EXPAND, {mk_raw_eq(tr, tt)});
        }
        // Check nested proxy congruence: if `tt` is a known proxy for `orig` (e.g. `@ite.1.1` for `(abs @ite.0.0)`
        // and `tr` is `(abs (abs r6))`), prove `tr = orig` via `:cong` then `:expand` `orig = tt`.
        if (tt->is_application() && tt->as_app()->num_params() == 0 &&
            tt->as_app()->function()->name().rfind("@", 0) == 0) {
            auto match_proxy_table = [&](const auto& tbl) -> Term* {
                for (const auto& [orig, proxy] : tbl) {
                    if (proxy != tt || orig == tr) continue;
                    Term* uo = unwrap_annot_local(orig);
                    if (!uo || !uo->is_application() || !tr->is_application()) continue;
                    auto* ar = tr->as_app();
                    auto* ao = uo->as_app();
                    if (ar->function() != ao->function() || ar->num_params() != ao->num_params()) continue;
                    std::vector<Term*> cl;
                    std::vector<std::pair<Term*, Term*>> ch_pfs;
                    bool ok = true;
                    for (size_t k = 0; k < ar->num_params(); ++k) {
                        Term* c1 = unwrap_annot_local(ar->param(k));
                        Term* c2 = unwrap_annot_local(ao->param(k));
                        if (c1 == c2) continue;
                        Term* cpf = prove_term_eq(c1, c2, depth + 1);
                        if (!cpf) { ok = false; break; }
                        Term* eq_k = mk_raw_eq(c1, c2);
                        cl.push_back(mk_raw_not(eq_k));
                        ch_pfs.emplace_back(eq_k, cpf);
                    }
                    if (!ok) continue;
                    cl.push_back(mk_raw_eq(tr, uo));
                    Term* pf_c = mk_res_axiom(ResoluteRule::CONG, cl);
                    for (const auto& [eq_k, cpf] : ch_pfs) pf_c = mk_res_step(eq_k, cpf, pf_c);
                    Term* exp_pf = mk_res_axiom(ResoluteRule::EXPAND, {mk_raw_eq(uo, tt)});
                    return mk_trans_pf(tr, uo, tt, pf_c, exp_pf);
                }
                return nullptr;
            };
            if (Term* pf = match_proxy_table(arith_aux_map_)) return pf;
            if (Term* pf = match_proxy_table(ite_proxy_map_)) return pf;
        }
        if (tr->is_application() && tt->is_application()) {
            auto* ar = tr->as_app();
            auto* at = tt->as_app();
            if (ar->function() == at->function() && ar->num_params() == at->num_params()) {
                auto try_cong = [&](const std::vector<Term*>& targs) -> Term* {
                    std::vector<Term*> cl;
                    std::vector<std::pair<Term*, Term*>> ch_pfs;
                    for (size_t k = 0; k < ar->num_params(); ++k) {
                        Term* c1 = unwrap_annot_local(ar->param(k));
                        Term* c2 = unwrap_annot_local(targs[k]);
                        if (c1 == c2) continue;
                        Term* cpf = prove_term_eq(c1, c2, depth + 1);
                        if (!cpf) return nullptr;
                        Term* eq_k = mk_raw_eq(c1, c2);
                        cl.push_back(mk_raw_not(eq_k));
                        ch_pfs.emplace_back(eq_k, cpf);
                    }
                    Term* mid = (ar->function()->name() == smtlib::EQUALS && targs.size() == 2 &&
                                 (targs[0] != at->param(0) || targs[1] != at->param(1)))
                        ? mk_raw_eq(targs[0], targs[1]) : tt;
                    cl.push_back(mk_raw_eq(tr, mid));
                    Term* pf_c = mk_res_axiom(ResoluteRule::CONG, cl);
                    for (const auto& [eq_k, cpf] : ch_pfs) {
                        pf_c = mk_res_step(eq_k, cpf, pf_c);
                    }
                    if (mid != tt) {
                        return mk_trans_pf(tr, mid, tt, pf_c,
                                           mk_res_axiom(ResoluteRule::CONG, {mk_raw_not(mk_raw_eq(targs[1], targs[0])),
                                                                             mk_raw_eq(mid, tt)}));
                    }
                    return pf_c;
                };
                std::vector<Term*> direct(at->parameters().begin(), at->parameters().end());
                if (Term* pc = try_cong(direct)) return pc;
                if (ar->function()->name() == smtlib::EQUALS && ar->num_params() == 2) {
                    Term* a0 = unwrap_annot_local(ar->param(0));
                    Term* a1 = unwrap_annot_local(ar->param(1));
                    Term* b0 = unwrap_annot_local(at->param(0));
                    Term* b1 = unwrap_annot_local(at->param(1));
                    if (Term* p0 = prove_term_eq(a0, b1, depth + 1)) {
                        if (Term* p1 = prove_term_eq(a1, b0, depth + 1)) {
                            std::vector<Term*> cl;
                            std::vector<std::pair<Term*, Term*>> ch_pfs;
                            if (a0 != b1) { Term* e = mk_raw_eq(a0, b1); cl.push_back(mk_raw_not(e)); ch_pfs.emplace_back(e, p0); }
                            if (a1 != b0) { Term* e = mk_raw_eq(a1, b0); cl.push_back(mk_raw_not(e)); ch_pfs.emplace_back(e, p1); }
                            Term* flipped = mk_raw_eq(b1, b0);
                            cl.push_back(mk_raw_eq(tr, flipped));
                            Term* pf_c = mk_res_axiom(ResoluteRule::CONG, cl);
                            for (const auto& [ek, cpf] : ch_pfs) pf_c = mk_res_step(ek, cpf, pf_c);
                            // Wait: (= flipped tt) for Bool equality needs iff/equiv; only do term equality for non-Bool sorts
                            // or directly rely on ResoluteChecker's norm_lit_term!
                            if (!flipped->sort()->real_sort()->is_bool_sort()) {
                                return mk_trans_pf(tr, flipped, tt, pf_c,
                                                   mk_res_axiom(ResoluteRule::REFL, {mk_raw_eq(flipped, tt)}));
                            }
                            return nullptr;
                        }
                    }
                }
            }
        }
        if (tr->sort()->is_numeric_sort() && tt->sort()->is_numeric_sort()) {
            if (SMTAffineTerm::from_term(tr) == SMTAffineTerm::from_term(tt)) {
                return mk_res_axiom(ResoluteRule::POLY_PLUS, {mk_raw_eq(tr, tt)});
            }
        }
        return nullptr;
    };

    // Recursively substitute known `@ite.*`/`@to_int.*`/`@div.*` proxies and constant-divisor `(mod x k)`
    // into `tr`, returning `{lifted_term, eq_proof}` so LA equivalence checks (`kind == 4`) can run
    // on lifted arithmetic atoms (fixing `uf_6754`, `mod-simp`, `arith-min-max-static-learn*`).
    std::function<std::pair<Term*, Term*>(Term*, int)> lift_raw_with_proof =
        [&](Term* t, int depth) -> std::pair<Term*, Term*> {
        t = unwrap_annot_local(t);
        if (!t || depth > 20) return {t, nullptr};
        ensure_proxy_map();
        if (auto it = raw_to_proxy.find(t); it != raw_to_proxy.end()) {
            Term* p = it->second;
            return {p, mk_res_axiom(ResoluteRule::EXPAND, {mk_raw_eq(t, p)})};
        }
        if (!t->is_application()) return {t, nullptr};
        auto* app = t->as_app();
        std::string_view fn = app->function()->name();
        if ((fn == smtlib::DIV || fn == smtlib::MOD) && app->num_params() > 2) {
            Sort* int_s = th_.int_sort();
            Sort* i2[2] = {int_s, int_s};
            FunctionSymbol* bin_fn = th_.get_function(fn, i2);
            Term* acc = unwrap_annot_local(app->param(0));
            for (size_t i = 1; i < app->num_params(); ++i) {
                acc = th_.term(bin_fn, acc, unwrap_annot_local(app->param(i)));
            }
            Term* exp_pf = mk_res_axiom(ResoluteRule::EXPAND, {mk_raw_eq(t, acc)});
            auto [lifted, l_pf] = lift_raw_with_proof(acc, depth + 1);
            if (l_pf && lifted != acc) {
                return {lifted, mk_trans_pf(t, acc, lifted, exp_pf, l_pf)};
            }
            return {acc, exp_pf};
        }
        if (fn == smtlib::DIVISIBLE && app->num_params() == 1 && !app->function()->indices().empty()) {
            BigInt k(std::string(app->function()->indices()[0]));
            Term* raw_a = unwrap_annot_local(app->param(0));
            Sort* int_s = th_.int_sort();
            Sort* i2[2] = {int_s, int_s};
            Term* zero_i = th_.numeral(0, int_s);
            Term* expanded = nullptr;
            if (k.is_zero()) expanded = mk_raw_eq(raw_a, zero_i);
            else if (k.is_one()) expanded = th_.true_term();
            else expanded = mk_raw_eq(th_.term(th_.get_function(smtlib::MOD, i2), raw_a, th_.numeral(k, int_s)), zero_i);
            Term* exp_pf = mk_res_axiom(ResoluteRule::EXPAND, {mk_raw_eq(t, expanded)});
            auto [lifted, l_pf] = lift_raw_with_proof(expanded, depth + 1);
            if (l_pf && lifted != expanded) {
                return {lifted, mk_trans_pf(t, expanded, lifted, exp_pf, l_pf)};
            }
            return {expanded, exp_pf};
        }
        if ((fn == smtlib::DIV || fn == smtlib::MOD) && app->num_params() == 2) {
            Term* orig_a = unwrap_annot_local(app->param(0));
            Term* orig_b = unwrap_annot_local(app->param(1));
            Term* raw_a = orig_a;
            Term* raw_b = orig_b;
            Term* pre_pf = nullptr;
            SMTAffineTerm aa = SMTAffineTerm::from_term(raw_a);
            SMTAffineTerm ba = SMTAffineTerm::from_term(raw_b);
            if (!aa.is_constant() || !ba.is_constant()) {
                auto [la, lpa] = lift_raw_with_proof(orig_a, depth + 1);
                auto [lb, lpb] = lift_raw_with_proof(orig_b, depth + 1);
                if ((la != orig_a && lpa) || (lb != orig_b && lpb)) {
                    SMTAffineTerm aa2 = SMTAffineTerm::from_term(la);
                    SMTAffineTerm ba2 = SMTAffineTerm::from_term(lb);
                    if (aa2.is_constant() && ba2.is_constant() && !ba2.constant().is_zero() &&
                        aa2.constant().is_integral() && ba2.constant().is_integral()) {
                        Term* nt = th_.term(app->function(), la, lb);
                        std::vector<Term*> cl;
                        std::vector<std::pair<Term*, Term*>> ch;
                        if (la != orig_a) { Term* e = mk_raw_eq(orig_a, la); cl.push_back(mk_raw_not(e)); ch.emplace_back(e, lpa); }
                        if (lb != orig_b) { Term* e = mk_raw_eq(orig_b, lb); cl.push_back(mk_raw_not(e)); ch.emplace_back(e, lpb); }
                        cl.push_back(mk_raw_eq(t, nt));
                        pre_pf = mk_res_axiom(ResoluteRule::CONG, cl);
                        for (const auto& [ek, cpf] : ch) pre_pf = mk_res_step(ek, cpf, pre_pf);
                        raw_a = la; raw_b = lb;
                        aa = aa2; ba = ba2;
                    }
                }
            }
            if (aa.is_constant() && ba.is_constant() && !ba.constant().is_zero() &&
                aa.constant().is_integral() && ba.constant().is_integral()) {
                BigInt ai = aa.constant().numerator();
                BigInt bi = ba.constant().numerator();
                BigInt qval = BigInt::smt_div(ai, bi);
                BigInt rval = BigInt::smt_mod(ai, bi);
                Sort* int_s = th_.int_sort();
                Sort* i2[2] = {int_s, int_s};
                Term* div_t = th_.term(th_.get_function(smtlib::DIV, i2), raw_a, raw_b);
                Term* qval_t = th_.numeral(qval, int_s);
                Term* zero_i = th_.numeral(0, int_s);
                Term* abs_b_t = th_.numeral(bi.abs(), int_s);
                Term* bq_t = th_.term(th_.get_function(smtlib::MUL, i2), raw_b, div_t);
                Term* rem_t = th_.term(th_.get_function(smtlib::MINUS, i2), raw_a, bq_t);
                Term* c_lo = th_.term(th_.get_function(smtlib::GEQ, i2), rem_t, zero_i);
                Term* c_hi = th_.term(th_.get_function(smtlib::LT, i2), rem_t, abs_b_t);
                Term* lo_pf = mk_res_axiom(ResoluteRule::DIV_LOW, {c_lo});
                Term* hi_pf = mk_res_axiom(ResoluteRule::DIV_HIGH, {c_hi});
                Term* lt_d = th_.term(th_.get_function(smtlib::LT, i2), div_t, qval_t);
                Term* gt_d = th_.term(th_.get_function(smtlib::GT, i2), div_t, qval_t);
                Term* eq_d = mk_raw_eq(div_t, qval_t);
                Term* tr = mk_res_axiom(ResoluteRule::TRICHOTOMY, {lt_d, eq_d, gt_d});
                std::string b_abs = bi.abs().to_string();
                Term* f_lt = mk_res_axiom(ResoluteRule::FARKAS, {mk_raw_not(bi.is_negative() ? c_lo : c_hi), mk_raw_not(lt_d)}, "1," + b_abs);
                Term* f_gt = mk_res_axiom(ResoluteRule::FARKAS, {mk_raw_not(bi.is_negative() ? c_hi : c_lo), mk_raw_not(gt_d)}, "1," + b_abs);
                Term* s1 = mk_res_step(bi.is_negative() ? c_lo : c_hi, bi.is_negative() ? lo_pf : hi_pf, f_lt);
                Term* s2 = mk_res_step(bi.is_negative() ? c_hi : c_lo, bi.is_negative() ? hi_pf : lo_pf, f_gt);
                Term* pf_div = mk_res_step(gt_d, mk_res_step(lt_d, tr, s1), s2);
                if (fn == smtlib::DIV) {
                    if (pre_pf) pf_div = mk_trans_pf(t, div_t, qval_t, pre_pf, pf_div);
                    return {qval_t, pf_div};
                }
                Term* mod_t = th_.term(th_.get_function(smtlib::MOD, i2), raw_a, raw_b);
                Term* rval_t = th_.numeral(rval, int_s);
                Term* sum_t = th_.term(th_.get_function(smtlib::PLUS, i2), bq_t, mod_t);
                Term* eq_md = mk_res_axiom(ResoluteRule::MOD_DEF, {mk_raw_eq(raw_a, sum_t)});
                Term* lt_m = th_.term(th_.get_function(smtlib::LT, i2), mod_t, rval_t);
                Term* gt_m = th_.term(th_.get_function(smtlib::GT, i2), mod_t, rval_t);
                Term* eq_m = mk_raw_eq(mod_t, rval_t);
                Term* eq_a_sum = mk_raw_eq(raw_a, sum_t);
                std::string c_eq_d = (div_t->id() < qval_t->id()) ? bi.to_string() : (-bi).to_string();
                std::string c_eq_a = (raw_a->id() < sum_t->id()) ? "1" : "-1";
                Term* tr_m = mk_res_axiom(ResoluteRule::TRICHOTOMY, {lt_m, eq_m, gt_m});
                std::string c_eq_d_neg = (div_t->id() < qval_t->id()) ? (-bi).to_string() : bi.to_string();
                std::string c_eq_a_neg = (raw_a->id() < sum_t->id()) ? "-1" : "1";
                Term* fm1 = mk_res_axiom(ResoluteRule::FARKAS,
                                         {mk_raw_not(eq_a_sum), mk_raw_not(eq_d), mk_raw_not(lt_m)},
                                         c_eq_a + "," + c_eq_d + ",1");
                Term* fm2 = mk_res_axiom(ResoluteRule::FARKAS,
                                         {mk_raw_not(eq_a_sum), mk_raw_not(eq_d), mk_raw_not(gt_m)},
                                         c_eq_a_neg + "," + c_eq_d_neg + ",1");
                Term* sm1 = mk_res_step(eq_d, pf_div, mk_res_step(eq_a_sum, eq_md, fm1));
                Term* sm2 = mk_res_step(eq_d, pf_div, mk_res_step(eq_a_sum, eq_md, fm2));
                Term* pf_mod = mk_res_step(gt_m, mk_res_step(lt_m, tr_m, sm1), sm2);
                if (pre_pf) pf_mod = mk_trans_pf(t, mod_t, rval_t, pre_pf, pf_mod);
                return {rval_t, pf_mod};
            }
        }
        if (fn == smtlib::MOD && app->num_params() == 2) {
            auto [a_l, a_pf] = lift_raw_with_proof(app->param(0), depth + 1);
            Term* b = unwrap_annot_local(app->param(1));
            SMTAffineTerm ba = SMTAffineTerm::from_term(b);
            if (ba.is_constant() && !ba.constant().is_zero() && ba.constant().is_integral()) {
                BigInt bi = ba.constant().numerator();
                BigInt abs_b = bi.abs();
                Sort* int_s = th_.int_sort();
                Sort* i2[2] = {int_s, int_s};
                Term* abs_b_t = th_.numeral(abs_b, int_s);
                Term* div_key = th_.term(th_.get_function(smtlib::DIV, i2), a_l, abs_b_t);
                auto qit = raw_to_proxy.find(div_key);
                if (qit != raw_to_proxy.end()) {
                    Term* q = qit->second;
                    Term* b_t = th_.numeral(bi, int_s);
                    Term* mod_l = th_.term(th_.get_function(smtlib::MOD, i2), a_l, b_t);
                    Term* bq = th_.term(th_.get_function(smtlib::MUL, i2), abs_b_t, q);
                    Term* rem = th_.term(th_.get_function(smtlib::MINUS, i2), a_l, bq);
                    Term* eq_dq = mk_res_axiom(ResoluteRule::EXPAND, {mk_raw_eq(div_key, q)});
                    Term* pf_ml_rem = nullptr;
                    if (bi.signum() > 0) {
                        Term* bq_o = th_.term(th_.get_function(smtlib::MUL, i2), abs_b_t, div_key);
                        Term* sum_o = th_.term(th_.get_function(smtlib::PLUS, i2), bq_o, mod_l);
                        Term* sum_q = th_.term(th_.get_function(smtlib::PLUS, i2), bq, mod_l);
                        Term* eq_aq = mk_res_axiom(ResoluteRule::MOD_DEF, {mk_raw_eq(a_l, sum_o)});
                        Term* eq_bq = mk_res_step(mk_raw_eq(div_key, q), eq_dq,
                                                  mk_res_axiom(ResoluteRule::CONG, {mk_raw_not(mk_raw_eq(div_key, q)), mk_raw_eq(bq_o, bq)}));
                        Term* eq_sum = mk_res_step(mk_raw_eq(bq_o, bq), eq_bq,
                                                   mk_res_axiom(ResoluteRule::CONG, {mk_raw_not(mk_raw_eq(bq_o, bq)),
                                                                                     mk_raw_eq(sum_o, sum_q)}));
                        Term* pf_a_eq_sq = mk_trans_pf(a_l, sum_o, sum_q, eq_aq, eq_sum);
                        Term* lt_mr = th_.term(th_.get_function(smtlib::LT, i2), mod_l, rem);
                        Term* gt_mr = th_.term(th_.get_function(smtlib::GT, i2), mod_l, rem);
                        Term* eq_mr = mk_raw_eq(mod_l, rem);
                        Term* eq_a_sq = mk_raw_eq(a_l, sum_q);
                        Term* tr = mk_res_axiom(ResoluteRule::TRICHOTOMY, {lt_mr, eq_mr, gt_mr});
                        Term* f1 = mk_res_axiom(ResoluteRule::FARKAS, {mk_raw_not(eq_a_sq), mk_raw_not(lt_mr)}, "1,1");
                        Term* f2 = mk_res_axiom(ResoluteRule::FARKAS, {mk_raw_not(eq_a_sq), mk_raw_not(gt_mr)}, "-1,1");
                        Term* step1 = mk_res_step(lt_mr, tr, f1);
                        Term* step2 = mk_res_step(gt_mr, step1, f2);
                        pf_ml_rem = mk_res_step(eq_a_sq, pf_a_eq_sq, step2);
                    } else {
                        // Negative constant divisor `b = -abs_b`: prove `d_neg + d_pos = 0` via
                        // `DIV_LOW`/`DIV_HIGH` + `TOTAL_INT` + `FARKAS` + `TRICHOTOMY`, then
                        // combine with `MOD_DEF` and `EXPAND(d_pos = q)`.
                        Term* d_neg = th_.term(th_.get_function(smtlib::DIV, i2), a_l, b_t);
                        Term* zero_i = th_.numeral(0, int_s);
                        Term* one_i = th_.numeral(1, int_s);
                        Term* mone_i = th_.numeral(-1, int_s);
                        Term* p_dp = th_.term(th_.get_function(smtlib::MUL, i2), abs_b_t, div_key);
                        Term* p_dn = th_.term(th_.get_function(smtlib::MUL, i2), b_t, d_neg);
                        Term* lo_pos = th_.term(th_.get_function(smtlib::LEQ, i2), p_dp, a_l);
                        Term* hi_pos = th_.term(th_.get_function(smtlib::LT, i2), a_l,
                                                th_.term(th_.get_function(smtlib::PLUS, i2), p_dp, abs_b_t));
                        Term* lo_neg = th_.term(th_.get_function(smtlib::LEQ, i2), p_dn, a_l);
                        Term* hi_neg = th_.term(th_.get_function(smtlib::LT, i2), a_l,
                                                th_.term(th_.get_function(smtlib::PLUS, i2), p_dn, abs_b_t));
                        Term* pf_lo_p = mk_res_axiom(ResoluteRule::DIV_LOW, {lo_pos});
                        Term* pf_hi_p = mk_res_axiom(ResoluteRule::DIV_HIGH, {hi_pos});
                        Term* pf_lo_n = mk_res_axiom(ResoluteRule::DIV_LOW, {lo_neg});
                        Term* pf_hi_n = mk_res_axiom(ResoluteRule::DIV_HIGH, {hi_neg});
                        Term* s_t = th_.term(th_.get_function(smtlib::PLUS, i2), d_neg, div_key);
                        std::string inv_b = Rational::value_of(BigInt(1), abs_b).to_string();
                        Term* le_m1 = th_.term(th_.get_function(smtlib::LEQ, i2), s_t, mone_i);
                        Term* ge_0 = th_.term(th_.get_function(smtlib::LEQ, i2), zero_i, s_t);
                        Term* fk_m1 = mk_res_axiom(ResoluteRule::FARKAS,
                                                   {mk_raw_not(le_m1), mk_raw_not(hi_pos), mk_raw_not(lo_neg)},
                                                   "1," + inv_b + "," + inv_b);
                        Term* pf_ge_0 = mk_res_step(lo_neg, pf_lo_n,
                                        mk_res_step(hi_pos, pf_hi_p,
                                        mk_res_step(le_m1, mk_res_axiom(ResoluteRule::TOTAL_INT, {le_m1, ge_0}), fk_m1)));
                        Term* le_0 = th_.term(th_.get_function(smtlib::LEQ, i2), s_t, zero_i);
                        Term* ge_1 = th_.term(th_.get_function(smtlib::LEQ, i2), one_i, s_t);
                        Term* fk_1 = mk_res_axiom(ResoluteRule::FARKAS,
                                                  {mk_raw_not(ge_1), mk_raw_not(lo_pos), mk_raw_not(hi_neg)},
                                                  "1," + inv_b + "," + inv_b);
                        Term* pf_le_0 = mk_res_step(hi_neg, pf_hi_n,
                                        mk_res_step(lo_pos, pf_lo_p,
                                        mk_res_step(ge_1, mk_res_axiom(ResoluteRule::TOTAL_INT, {le_0, ge_1}), fk_1)));
                        Term* lt_s = th_.term(th_.get_function(smtlib::LT, i2), s_t, zero_i);
                        Term* gt_s = th_.term(th_.get_function(smtlib::GT, i2), s_t, zero_i);
                        Term* eq_s = mk_raw_eq(s_t, zero_i);
                        Term* pf_eq_s = mk_res_step(ge_0, pf_ge_0,
                                        mk_res_step(le_0, pf_le_0,
                                        mk_res_step(gt_s,
                                            mk_res_step(lt_s,
                                                mk_res_axiom(ResoluteRule::TRICHOTOMY, {lt_s, eq_s, gt_s}),
                                                mk_res_axiom(ResoluteRule::FARKAS, {mk_raw_not(ge_0), mk_raw_not(lt_s)}, "1,1")),
                                            mk_res_axiom(ResoluteRule::FARKAS, {mk_raw_not(le_0), mk_raw_not(gt_s)}, "1,1"))));
                        Term* sum_o = th_.term(th_.get_function(smtlib::PLUS, i2), p_dn, mod_l);
                        Term* eq_a = mk_raw_eq(a_l, sum_o);
                        Term* pf_md = mk_res_axiom(ResoluteRule::MOD_DEF, {eq_a});
                        Term* eq_dq_t = mk_raw_eq(div_key, q);
                        Term* lt_mr = th_.term(th_.get_function(smtlib::LT, i2), mod_l, rem);
                        Term* gt_mr = th_.term(th_.get_function(smtlib::GT, i2), mod_l, rem);
                        Term* eq_mr = mk_raw_eq(mod_l, rem);
                        std::string ab_s = abs_b.to_string();
                        std::string mab_s = (-abs_b).to_string();
                        std::string ca1 = (a_l->id() < sum_o->id()) ? "1" : "-1";
                        std::string cs1 = (s_t->id() < zero_i->id()) ? mab_s : ab_s;
                        std::string cd1 = (div_key->id() < q->id()) ? ab_s : mab_s;
                        std::string ca2 = (a_l->id() < sum_o->id()) ? "-1" : "1";
                        std::string cs2 = (s_t->id() < zero_i->id()) ? ab_s : mab_s;
                        std::string cd2 = (div_key->id() < q->id()) ? mab_s : ab_s;
                        Term* f1 = mk_res_axiom(ResoluteRule::FARKAS,
                                                {mk_raw_not(eq_a), mk_raw_not(eq_s), mk_raw_not(eq_dq_t), mk_raw_not(lt_mr)},
                                                ca1 + "," + cs1 + "," + cd1 + ",1");
                        Term* f2 = mk_res_axiom(ResoluteRule::FARKAS,
                                                {mk_raw_not(eq_a), mk_raw_not(eq_s), mk_raw_not(eq_dq_t), mk_raw_not(gt_mr)},
                                                ca2 + "," + cs2 + "," + cd2 + ",1");
                        Term* s1 = mk_res_step(eq_dq_t, eq_dq, mk_res_step(eq_s, pf_eq_s, mk_res_step(eq_a, pf_md, f1)));
                        Term* s2 = mk_res_step(eq_dq_t, eq_dq, mk_res_step(eq_s, pf_eq_s, mk_res_step(eq_a, pf_md, f2)));
                        pf_ml_rem = mk_res_step(gt_mr, mk_res_step(lt_mr,
                                        mk_res_axiom(ResoluteRule::TRICHOTOMY, {lt_mr, eq_mr, gt_mr}), s1), s2);
                    }
                    Term* orig_a = unwrap_annot_local(app->param(0));
                    if (a_l == orig_a && b == b_t) {
                        return {rem, pf_ml_rem};
                    }
                    if (a_l == orig_a || a_pf) {
                        std::vector<Term*> cl;
                        std::vector<std::pair<Term*, Term*>> ch_pfs;
                        if (a_l != orig_a) {
                            Term* eq_a = mk_raw_eq(orig_a, a_l);
                            cl.push_back(mk_raw_not(eq_a));
                            ch_pfs.emplace_back(eq_a, a_pf);
                        }
                        if (b != b_t) {
                            Term* eq_b = mk_raw_eq(b, b_t);
                            Term* b_pf = mk_res_axiom(ResoluteRule::POLY_PLUS, {eq_b});
                            cl.push_back(mk_raw_not(eq_b));
                            ch_pfs.emplace_back(eq_b, b_pf);
                        }
                        cl.push_back(mk_raw_eq(t, mod_l));
                        Term* eq_m = mk_res_axiom(ResoluteRule::CONG, cl);
                        for (const auto& [ek, cpf] : ch_pfs) eq_m = mk_res_step(ek, cpf, eq_m);
                        return {rem, mk_trans_pf(t, mod_l, rem, eq_m, pf_ml_rem)};
                    }
                }
            }
        }
        std::vector<Term*> nps;
        std::vector<std::pair<Term*, Term*>> ch_pfs;
        std::vector<Term*> cl;
        bool changed = false;
        nps.reserve(app->num_params());
        for (Term* p : app->parameters()) {
            auto [np, npf] = lift_raw_with_proof(p, depth + 1);
            if (np != p) {
                changed = true;
                if (!npf) return {t, nullptr};
                Term* eq_p = mk_raw_eq(unwrap_annot_local(p), np);
                cl.push_back(mk_raw_not(eq_p));
                ch_pfs.emplace_back(eq_p, npf);
            }
            nps.push_back(np);
        }
        if (!changed) return {t, nullptr};
        Term* nt = th_.term(app->function(), nps);
        cl.push_back(mk_raw_eq(t, nt));
        Term* pf_c = mk_res_axiom(ResoluteRule::CONG, cl);
        for (const auto& [ek, cpf] : ch_pfs) pf_c = mk_res_step(ek, cpf, pf_c);
        if (auto it = raw_to_proxy.find(nt); it != raw_to_proxy.end()) {
            Term* p = it->second;
            Term* exp_pf = mk_res_axiom(ResoluteRule::EXPAND, {mk_raw_eq(nt, p)});
            return {p, mk_trans_pf(t, nt, p, pf_c, exp_pf)};
        }
        return {nt, pf_c};
    };

    auto peel_bool_proxy = [&](Term* tgt, bool& out_eq_true, bool& out_const_first,
                               bool& out_neg_proxy, Term*& out_atom) -> bool {
        out_neg_proxy = is_app_named_local(tgt, smtlib::NOT) && tgt->as_app()->num_params() == 1;
        Term* tatom = out_neg_proxy ? unwrap_annot_local(tgt->as_app()->param(0)) : unwrap_annot_local(tgt);
        Term *a = nullptr, *b = nullptr;
        if (!is_eq_pair_local(tatom, a, b)) return false;
        if (a == th_.true_term() && b->sort()->real_sort()->is_bool_sort()) {
            out_atom = b; out_eq_true = true; out_const_first = true; return true;
        }
        if (b == th_.true_term() && a->sort()->real_sort()->is_bool_sort()) {
            out_atom = a; out_eq_true = true; out_const_first = false; return true;
        }
        if (a == th_.false_term() && b->sort()->real_sort()->is_bool_sort()) {
            out_atom = b; out_eq_true = false; out_const_first = true; return true;
        }
        if (b == th_.false_term() && a->sort()->real_sort()->is_bool_sort()) {
            out_atom = a; out_eq_true = false; out_const_first = false; return true;
        }
        return false;
    };

    auto match_lit_by_proxy = [&](Term* rls, Term* tl) -> bool {
        bool rneg = is_app_named_local(rls, smtlib::NOT) && rls->as_app()->num_params() == 1;
        Term* ra = rneg ? unwrap_annot_local(rls->as_app()->param(0)) : unwrap_annot_local(rls);
        bool tneg = is_app_named_local(tl, smtlib::NOT) && tl->as_app()->num_params() == 1;
        Term* ta = tneg ? unwrap_annot_local(tl->as_app()->param(0)) : unwrap_annot_local(tl);
        bool eq_t = false, cf = false, np = false; Term* pat = nullptr;
        if (peel_bool_proxy(tl, eq_t, cf, np, pat)) {
            bool eff_neg = eq_t ? np : !np;
            if (eff_neg == rneg && pat != ra) {
                tneg = eff_neg;
                ta = pat;
            }
        }
        if (rneg != tneg) return false;
        if (ra == ta) return false;
        // Fast precheck: only bother if a proxy or numeric mismatch appears.
        ensure_proxy_map();
        if (raw_to_proxy.empty() && !ra->sort()->is_numeric_sort() &&
            !(is_app_named_local(ra, smtlib::EQUALS) && is_app_named_local(ta, smtlib::EQUALS))) {
            return false;
        }
        if (prove_term_eq(ra, ta, 0) != nullptr) return true;
        Term *a0 = nullptr, *a1 = nullptr, *b0 = nullptr, *b1 = nullptr;
        if (is_eq_pair_local(ra, a0, a1) && is_eq_pair_local(ta, b0, b1) && a0->sort()->real_sort() == b0->sort()->real_sort()) {
            if (prove_term_eq(a0, b1, 0) && prove_term_eq(a1, b0, 0)) return true;
        }
        return false;
    };

    // Match each raw_lits[i] to a distinct tgt_lits[j], or drop constant-false literals.
    std::vector<int> match(raw_lits.size(), -1);
    std::vector<int> kind(raw_lits.size(), 0); // 0=exact, 1=not_not, 2=symm, 3=bool_proxy, 4=la_equiv, 5=proxy_eq
    std::vector<std::string> la_params(raw_lits.size());
    std::vector<bool> used(tgt_lits.size(), false);
    Term* not_true_t = mk_raw_not(th_.true_term());

    for (size_t i = 0; i < raw_lits.size(); ++i) {
        Term* rl = unwrap_annot_local(raw_lits[i]);
        Term* rls = strip_double_nots(rl);
        int hit = -1, bk = 0;
        std::string lp;
        for (size_t j = 0; j < tgt_lits.size(); ++j) {
            if (!used[j] && tgt_lits[j] == rl) { hit = static_cast<int>(j); bk = 0; break; }
        }
        if (hit < 0) {
            for (size_t j = 0; j < tgt_lits.size(); ++j) {
                if (!used[j] && is_double_not_of(rl, tgt_lits[j])) { hit = static_cast<int>(j); bk = 1; break; }
            }
        }
        if (hit < 0) {
            for (size_t j = 0; j < tgt_lits.size(); ++j) {
                if (!used[j] && is_flipped_eq(rls, tgt_lits[j])) { hit = static_cast<int>(j); bk = 2; break; }
            }
        }
        if (hit < 0) {
            for (size_t j = 0; j < tgt_lits.size(); ++j) {
                if (used[j]) continue;
                bool eq_t = false, cf = false, np = false, rn = false; Term* at = nullptr;
                if (is_bool_proxy_of(tgt_lits[j], rls, eq_t, cf, np, rn, at)) {
                    hit = static_cast<int>(j); bk = 3; break;
                }
            }
        }
        if (hit < 0 && raw_lits.size() == 1 && tgt_lits.size() == 1) {
            Term *a = nullptr, *b = nullptr;
            if (is_eq_pair_local(tgt_lits[0], a, b) && a == b &&
                (a == th_.true_term() || a == th_.false_term()) &&
                rls == a) {
                return mk_res_axiom(ResoluteRule::REFL, {tgt_lits[0]});
            }
        }
        if (hit < 0 && raw_lits.size() <= 128) {
            bool rneg = is_app_named_local(rls, smtlib::NOT) && rls->as_app()->num_params() == 1;
            Term* ra = rneg ? unwrap_annot_local(rls->as_app()->param(0)) : unwrap_annot_local(rls);
            Term *a0 = nullptr, *a1 = nullptr;
            if (is_eq_pair_local(ra, a0, a1) &&
                a0->sort()->real_sort()->is_numeric_sort() && a1->sort()->real_sort()->is_numeric_sort()) {
                SMTAffineTerm da = SMTAffineTerm::from_term(a0);
                da.add(Rational::mone(), SMTAffineTerm::from_term(a1));
                if (!da.summands().empty()) {
                    for (size_t j = 0; j < tgt_lits.size(); ++j) {
                        if (used[j]) continue;
                        bool tneg = is_app_named_local(tgt_lits[j], smtlib::NOT) && tgt_lits[j]->as_app()->num_params() == 1;
                        if (tneg != rneg) continue;
                        Term* ta = tneg ? unwrap_annot_local(tgt_lits[j]->as_app()->param(0)) : unwrap_annot_local(tgt_lits[j]);
                        Term *b0 = nullptr, *b1 = nullptr;
                        if (!is_eq_pair_local(ta, b0, b1) ||
                            !b0->sort()->real_sort()->is_numeric_sort() || !b1->sort()->real_sort()->is_numeric_sort()) continue;
                        SMTAffineTerm db = SMTAffineTerm::from_term(b0);
                        db.add(Rational::mone(), SMTAffineTerm::from_term(b1));
                        if (db.summands().size() != da.summands().size()) continue;
                        const auto& fe = *da.summands().begin();
                        const Rational* bval = db.summands().find_ptr(fe.key);
                        if (!bval || bval->is_zero() || fe.value.is_zero()) continue;
                        Rational k = fe.value.div(*bval);
                        if (k.is_zero()) continue;
                        SMTAffineTerm diff = da;
                        diff.add(k.negate(), db);
                        if (diff.is_constant() && diff.constant().is_zero()) {
                            hit = static_cast<int>(j);
                            bk = 8;
                            lp = k.to_string();
                            break;
                        }
                    }
                }
            }
        }
        if (hit < 0 && raw_lits.size() <= 128) {
            bool rneg = is_app_named_local(rls, smtlib::NOT) && rls->as_app()->num_params() == 1;
            Term* nrl = rneg ? unwrap_annot_local(rls->as_app()->param(0)) : mk_raw_not(rls);
            // Pick the minimum-slack valid target literal so weaker bounds (e.g. `<= x 2`)
            // are never greedily stolen by stronger bounds (e.g. `<= x 0`).
            // Try integer-tightened semantics first: for Int bounds, Real slack=0 can
            // falsely prefer a weaker bound (e.g. `x < 1` matching `x <= 1` over `x <= 0`).
            for (int int_tight = 1; int_tight >= 0 && hit < 0; --int_tight) {
                Rational best_slack;
                std::string best_lp;
                int best_j = -1;
                for (size_t j = 0; j < tgt_lits.size(); ++j) {
                    if (used[j]) continue;
                    std::string cand_lp;
                    Rational cand_slack;
                    if (is_la_equiv_pair_scaled_local(tgt_lits[j], nrl, int_tight != 0, cand_lp, &cand_slack)) {
                        if (best_j < 0 || cand_slack < best_slack) {
                            best_j = static_cast<int>(j);
                            best_lp = std::move(cand_lp);
                            best_slack = std::move(cand_slack);
                        }
                    }
                }
                if (best_j >= 0) {
                    hit = best_j;
                    bk = 4;
                    lp = std::move(best_lp);
                }
            }
        }
        if (hit < 0 && raw_lits.size() <= 128) {
            for (size_t j = 0; j < tgt_lits.size(); ++j) {
                if (!used[j] && match_lit_by_proxy(rls, tgt_lits[j])) {
                    hit = static_cast<int>(j); bk = 5; break;
                }
            }
        }
        if (hit < 0 && raw_lits.size() <= 128) {
            bool rneg = is_app_named_local(rls, smtlib::NOT) && rls->as_app()->num_params() == 1;
            Term* ra = rneg ? unwrap_annot_local(rls->as_app()->param(0)) : unwrap_annot_local(rls);
            auto [la_r, la_pf] = lift_raw_with_proof(ra, 0);
            if (la_pf && la_r != ra) {
                Term* nrl = rneg ? la_r : mk_raw_not(la_r);
                for (size_t j = 0; j < tgt_lits.size(); ++j) {
                    if (!used[j] && is_la_equiv_pair_scaled_local(tgt_lits[j], nrl, false, lp)) {
                        hit = static_cast<int>(j); bk = 6; break;
                    }
                }
                if (hit < 0) {
                    for (size_t j = 0; j < tgt_lits.size(); ++j) {
                        if (!used[j] && is_la_equiv_pair_scaled_local(tgt_lits[j], nrl, true, lp)) {
                            hit = static_cast<int>(j); bk = 6; break;
                        }
                    }
                }
                if (hit < 0) {
                    Term* lit_l = rneg ? mk_raw_not(la_r) : la_r;
                    for (size_t j = 0; j < tgt_lits.size(); ++j) {
                        if (!used[j] && (tgt_lits[j] == lit_l || match_lit_by_proxy(lit_l, tgt_lits[j]))) {
                            hit = static_cast<int>(j); bk = 7; break;
                        }
                    }
                }
            }
        }
        if (hit >= 0) {
            used[static_cast<size_t>(hit)] = true;
            match[i] = hit;
            kind[i] = bk;
            la_params[i] = std::move(lp);
        } else if (rls == th_.false_term()) {
            match[i] = -2;
        } else if (rls == not_true_t) {
            match[i] = -3;
        } else if (is_app_named_local(rls, smtlib::NOT) && rls->as_app()->num_params() == 1) {
            Term *a = nullptr, *b = nullptr;
            Term* inner_eq = unwrap_annot_local(rls->as_app()->param(0));
            if (is_eq_pair_local(inner_eq, a, b) && a == b) {
                match[i] = -4;
            } else if (is_eq_pair_local(inner_eq, a, b) &&
                       a->sort()->real_sort()->is_numeric_sort() &&
                       b->sort()->real_sort()->is_numeric_sort() &&
                       SMTAffineTerm::from_term(a) == SMTAffineTerm::from_term(b)) {
                match[i] = -7;
            } else {
                SMTAffineTerm aff; bool st = false;
                if (negated_arith_to_affine_local(inner_eq, aff, st) &&
                    aff.is_constant() && (aff.constant().signum() > 0 || (aff.constant().signum() == 0 && st))) {
                    match[i] = -5;
                } else if (is_eq_pair_local(inner_eq, a, b) && raw_lits.size() <= 128 &&
                           a->sort()->real_sort()->is_numeric_sort() &&
                           b->sort()->real_sort()->is_numeric_sort()) {
                    auto [la_r, la_pf] = lift_raw_with_proof(inner_eq, 0);
                    Term *a2 = nullptr, *b2 = nullptr;
                    if (la_pf && la_r != inner_eq && is_eq_pair_local(la_r, a2, b2) &&
                        a2->sort()->real_sort()->is_numeric_sort() &&
                        b2->sort()->real_sort()->is_numeric_sort() &&
                        (a2 == b2 || SMTAffineTerm::from_term(a2) == SMTAffineTerm::from_term(b2))) {
                        match[i] = -10;
                    } else {
                        return nullptr;
                    }
                } else {
                    return nullptr;
                }
            }
        } else {
            Term *a = nullptr, *b = nullptr;
            SMTAffineTerm aff; bool st = false;
            if (is_eq_pair_local(rls, a, b) &&
                a->sort()->real_sort()->is_numeric_sort() && b->sort()->real_sort()->is_numeric_sort()) {
                SMTAffineTerm diff = SMTAffineTerm::from_term(a);
                diff.add(Rational::mone(), SMTAffineTerm::from_term(b));
                if (diff.is_constant() && !diff.constant().is_zero()) {
                    match[i] = -6;
                } else if (a->sort()->real_sort()->is_int_sort() && b->sort()->real_sort()->is_int_sort() &&
                           !diff.summands().empty() && diff.is_integral()) {
                    SMTAffineTerm norm = diff;
                    Rational g = norm.gcd_coeffs();
                    if (!g.is_zero() && !norm.constant().div(g).is_integral()) {
                        match[i] = -8;
                    } else if (raw_lits.size() <= 128) {
                        auto [la_r, la_pf] = lift_raw_with_proof(rls, 0);
                        Term *a2 = nullptr, *b2 = nullptr;
                        if (la_pf && la_r != rls && is_eq_pair_local(la_r, a2, b2) &&
                            a2->sort()->real_sort()->is_numeric_sort() && b2->sort()->real_sort()->is_numeric_sort()) {
                            SMTAffineTerm d2 = SMTAffineTerm::from_term(a2);
                            d2.add(Rational::mone(), SMTAffineTerm::from_term(b2));
                            if (d2.is_constant() && !d2.constant().is_zero()) {
                                match[i] = -9;
                            } else {
                                return nullptr;
                            }
                        } else {
                            return nullptr;
                        }
                    } else {
                        return nullptr;
                    }
                } else {
                    return nullptr;
                }
            } else if (negated_arith_to_affine_local(mk_raw_not(rls), aff, st) &&
                       aff.is_constant() && (aff.constant().signum() > 0 || (aff.constant().signum() == 0 && st))) {
                match[i] = -5;
            } else {
                return nullptr;
            }
        }
    }
    for (bool u : used) if (!u) return nullptr;

    Term* cur_pf = pf;
    for (size_t i = 0; i < raw_lits.size(); ++i) {
        if (match[i] >= 0 && kind[i] == 0) continue;
        Term* rl = unwrap_annot_local(raw_lits[i]);
        Term* rls = strip_double_nots(rl);
        if (match[i] == -2) {
            if (!emit_strip_double_nots(cur_pf, rl, rls)) return nullptr;
            Term* ax = mk_res_axiom(ResoluteRule::FALSE_MINUS, {mk_raw_not(th_.false_term())});
            cur_pf = mk_res_step(th_.false_term(), cur_pf, ax);
            continue;
        }
        if (match[i] == -3) {
            if (!emit_strip_double_nots(cur_pf, rl, rls)) return nullptr;
            Term* ax = mk_res_axiom(ResoluteRule::TRUE_PLUS, {th_.true_term()});
            cur_pf = mk_res_step(th_.true_term(), cur_pf, ax);
            continue;
        }
        if (match[i] == -4) {
            if (!emit_strip_double_nots(cur_pf, rl, rls)) return nullptr;
            Term* eq_aa = unwrap_annot_local(rls->as_app()->param(0));
            Term* ax = mk_res_axiom(ResoluteRule::REFL, {eq_aa});
            cur_pf = mk_res_step(eq_aa, cur_pf, ax);
            continue;
        }
        if (match[i] == -7) {
            if (!emit_strip_double_nots(cur_pf, rl, rls)) return nullptr;
            Term* eq_ab = unwrap_annot_local(rls->as_app()->param(0));
            Term* ax = mk_res_axiom(ResoluteRule::POLY_PLUS, {eq_ab});
            cur_pf = mk_res_step(eq_ab, cur_pf, ax);
            continue;
        }
        if (match[i] == -5) {
            if (!emit_strip_double_nots(cur_pf, rl, rls)) return nullptr;
            bool rneg = is_app_named_local(rls, smtlib::NOT) && rls->as_app()->num_params() == 1;
            Term* nrl = rneg ? unwrap_annot_local(rls->as_app()->param(0)) : mk_raw_not(rls);
            Term* ax = mk_res_axiom(ResoluteRule::FARKAS, {nrl}, "1");
            cur_pf = mk_res_step(rls, cur_pf, ax);
            continue;
        }
        if (match[i] == -6 || match[i] == -8) {
            if (!emit_strip_double_nots(cur_pf, rl, rls)) return nullptr;
            Term *a = nullptr, *b = nullptr;
            is_eq_pair_local(rls, a, b);
            SMTAffineTerm diff = SMTAffineTerm::from_term(a);
            diff.add(Rational::mone(), SMTAffineTerm::from_term(b));
            if (b->id() < a->id()) diff.negate();
            std::string_view coeff = (match[i] == -8) ? std::string_view("1")
                                   : (diff.constant().signum() > 0 ? std::string_view("1") : std::string_view("-1"));
            Term* ax = mk_res_axiom(ResoluteRule::FARKAS, {mk_raw_not(rls)}, coeff);
            cur_pf = mk_res_step(rls, cur_pf, ax);
            continue;
        }
        if (match[i] == -9) {
            if (!emit_strip_double_nots(cur_pf, rl, rls)) return nullptr;
            auto [la_r, la_pf] = lift_raw_with_proof(rls, 0);
            if (!la_pf || la_r == rls) return nullptr;
            Term *a2 = nullptr, *b2 = nullptr;
            if (!is_eq_pair_local(la_r, a2, b2)) return nullptr;
            Term* eq_rl = mk_raw_eq(rls, la_r);
            Term* iff_ax = mk_res_axiom(ResoluteRule::IFF_MINUS1, {mk_raw_not(eq_rl), mk_raw_not(rls), la_r});
            cur_pf = mk_res_step(rls, cur_pf, mk_res_step(eq_rl, la_pf, iff_ax));
            SMTAffineTerm d2 = SMTAffineTerm::from_term(a2);
            d2.add(Rational::mone(), SMTAffineTerm::from_term(b2));
            if (b2->id() < a2->id()) d2.negate();
            std::string_view coeff = d2.constant().signum() > 0 ? std::string_view("1") : std::string_view("-1");
            Term* ax = mk_res_axiom(ResoluteRule::FARKAS, {mk_raw_not(la_r)}, coeff);
            cur_pf = mk_res_step(la_r, cur_pf, ax);
            continue;
        }
        if (match[i] == -10) {
            if (!emit_strip_double_nots(cur_pf, rl, rls)) return nullptr;
            Term* inner_eq = unwrap_annot_local(rls->as_app()->param(0));
            auto [la_r, la_pf] = lift_raw_with_proof(inner_eq, 0);
            if (!la_pf || la_r == inner_eq) return nullptr;
            Term *a2 = nullptr, *b2 = nullptr;
            if (!is_eq_pair_local(la_r, a2, b2)) return nullptr;
            Term* eq_il = mk_raw_eq(inner_eq, la_r);
            Term* iff_ax = mk_res_axiom(ResoluteRule::IFF_MINUS2, {mk_raw_not(eq_il), inner_eq, mk_raw_not(la_r)});
            Term* poly_pf = (a2 == b2)
                ? mk_res_axiom(ResoluteRule::REFL, {la_r})
                : mk_res_axiom(ResoluteRule::POLY_PLUS, {la_r});
            Term* inner_pf = mk_res_step(la_r, poly_pf, mk_res_step(eq_il, la_pf, iff_ax));
            cur_pf = mk_res_step(inner_eq, inner_pf, cur_pf);
            continue;
        }
        Term* tl = tgt_lits[static_cast<size_t>(match[i])];
        if (kind[i] == 1) {
            if (!emit_strip_double_nots(cur_pf, rl, tl)) return nullptr;
        } else if (kind[i] == 2) {
            if (!emit_strip_double_nots(cur_pf, rl, rls)) return nullptr;
            Term* ax = mk_res_axiom(ResoluteRule::SYMM, {mk_raw_not(rls), tl});
            cur_pf = mk_res_step(rls, cur_pf, ax);
        } else if (kind[i] == 3) {
            if (!emit_strip_double_nots(cur_pf, rl, rls)) return nullptr;
            bool eq_t = false, cf = false, np = false, rn = false; Term* at = nullptr;
            if (!is_bool_proxy_of(tl, rls, eq_t, cf, np, rn, at)) return nullptr;
            Term* opp_rl = rn ? at : mk_raw_not(at);
            if (eq_t) {
                ResoluteRule r = np ? (cf ? ResoluteRule::IFF_MINUS2 : ResoluteRule::IFF_MINUS1)
                                    : ResoluteRule::IFF_PLUS1;
                std::vector<Term*> ax_lits = cf ? std::vector<Term*>{tl, not_true_t, opp_rl}
                                                : std::vector<Term*>{tl, opp_rl, not_true_t};
                Term* eq_ax = mk_res_axiom(r, ax_lits);
                Term* t_ax = mk_res_axiom(ResoluteRule::TRUE_PLUS, {th_.true_term()});
                Term* br = mk_res_step(th_.true_term(), eq_ax, t_ax);
                cur_pf = mk_res_step(rls, cur_pf, br);
            } else {
                ResoluteRule r = np ? (cf ? ResoluteRule::IFF_MINUS1 : ResoluteRule::IFF_MINUS2)
                                    : ResoluteRule::IFF_PLUS2;
                std::vector<Term*> ax_lits = cf ? std::vector<Term*>{tl, th_.false_term(), opp_rl}
                                                : std::vector<Term*>{tl, opp_rl, th_.false_term()};
                Term* eq_ax = mk_res_axiom(r, ax_lits);
                Term* f_ax = mk_res_axiom(ResoluteRule::FALSE_MINUS, {mk_raw_not(th_.false_term())});
                Term* br = mk_res_step(th_.false_term(), eq_ax, f_ax);
                cur_pf = mk_res_step(rls, cur_pf, br);
            }
        } else if (kind[i] == 4) {
            if (!emit_strip_double_nots(cur_pf, rl, rls)) return nullptr;
            bool rneg = is_app_named_local(rls, smtlib::NOT) && rls->as_app()->num_params() == 1;
            Term* nrl = rneg ? unwrap_annot_local(rls->as_app()->param(0)) : mk_raw_not(rls);
            Term* ax = mk_res_axiom(ResoluteRule::FARKAS, {tl, nrl}, la_params[i].empty() ? std::string_view("1,1") : std::string_view(la_params[i]));
            cur_pf = mk_res_step(rls, cur_pf, ax);
        } else if (kind[i] == 8) {
            if (!emit_strip_double_nots(cur_pf, rl, rls)) return nullptr;
            bool rneg = is_app_named_local(rls, smtlib::NOT) && rls->as_app()->num_params() == 1;
            Term* ra = rneg ? unwrap_annot_local(rls->as_app()->param(0)) : unwrap_annot_local(rls);
            Term* ta = rneg ? unwrap_annot_local(tl->as_app()->param(0)) : unwrap_annot_local(tl);
            Term *a0 = nullptr, *a1 = nullptr, *b0 = nullptr, *b1 = nullptr;
            if (!is_eq_pair_local(ra, a0, a1) || !is_eq_pair_local(ta, b0, b1)) return nullptr;
            // For rneg: prove (or eq_a (not eq_b)) via trichotomy(a0, a1) + 2*Farkas.
            // For !rneg: prove (or (not eq_a) eq_b) via trichotomy(b0, b1) + 2*Farkas.
            Term *p0 = rneg ? a0 : b0, *p1 = rneg ? a1 : b1;
            Term *q0 = rneg ? b0 : a0, *q1 = rneg ? b1 : a1;
            Term* eq_p = rneg ? ra : ta;
            Term* eq_q = rneg ? ta : ra;
            Sort* sr = p0->sort()->real_sort();
            Sort* s2[2] = {sr, sr};
            SMTAffineTerm dp = SMTAffineTerm::from_term(p0);
            dp.add(Rational::mone(), SMTAffineTerm::from_term(p1));
            Term* q_lo = (q0->id() <= q1->id()) ? q0 : q1;
            Term* q_hi = (q0->id() <= q1->id()) ? q1 : q0;
            SMTAffineTerm dq = SMTAffineTerm::from_term(q_lo);
            dq.add(Rational::mone(), SMTAffineTerm::from_term(q_hi));
            if (dp.summands().empty() || dq.summands().size() != dp.summands().size()) return nullptr;
            const auto& fe = *dp.summands().begin();
            const Rational* qv = dq.summands().find_ptr(fe.key);
            if (!qv || qv->is_zero() || fe.value.is_zero()) return nullptr;
            Rational k = fe.value.div(*qv);
            Term* lt_p = th_.term(th_.get_function(smtlib::LT, s2), p0, p1);
            Term* gt_p = th_.term(th_.get_function(smtlib::GT, s2), p0, p1);
            Term* tr = mk_res_axiom(ResoluteRule::TRICHOTOMY, {lt_p, eq_p, gt_p});
            Term* f_lt = mk_res_axiom(ResoluteRule::FARKAS,
                                      {mk_raw_not(lt_p), mk_raw_not(eq_q)},
                                      "1," + k.negate().to_string());
            Term* f_gt = mk_res_axiom(ResoluteRule::FARKAS,
                                      {mk_raw_not(gt_p), mk_raw_not(eq_q)},
                                      "1," + k.to_string());
            Term* br = mk_res_step(gt_p, mk_res_step(lt_p, tr, f_lt), f_gt);
            cur_pf = mk_res_step(rls, cur_pf, br);
        } else if (kind[i] == 6 || kind[i] == 7) {
            if (!emit_strip_double_nots(cur_pf, rl, rls)) return nullptr;
            bool rneg = is_app_named_local(rls, smtlib::NOT) && rls->as_app()->num_params() == 1;
            Term* ra = rneg ? unwrap_annot_local(rls->as_app()->param(0)) : unwrap_annot_local(rls);
            auto [la_r, la_pf] = lift_raw_with_proof(ra, 0);
            if (!la_pf || la_r == ra) return nullptr;
            Term* eq_rl = mk_raw_eq(ra, la_r);
            Term* lit_l = rneg ? mk_raw_not(la_r) : la_r;
            Term* iff_ax = rneg
                ? mk_res_axiom(ResoluteRule::IFF_MINUS2, {mk_raw_not(eq_rl), ra, mk_raw_not(la_r)})
                : mk_res_axiom(ResoluteRule::IFF_MINUS1, {mk_raw_not(eq_rl), mk_raw_not(ra), la_r});
            Term* br = mk_res_step(eq_rl, la_pf, iff_ax);
            cur_pf = mk_res_step(rls, cur_pf, br);
            if (kind[i] == 6) {
                Term* nrl = rneg ? la_r : mk_raw_not(la_r);
                Term* ax = mk_res_axiom(ResoluteRule::FARKAS, {tl, nrl}, la_params[i].empty() ? std::string_view("1,1") : std::string_view(la_params[i]));
                cur_pf = mk_res_step(lit_l, cur_pf, ax);
            } else if (lit_l != tl) {
                bool tneg = is_app_named_local(tl, smtlib::NOT) && tl->as_app()->num_params() == 1;
                Term* ta = tneg ? unwrap_annot_local(tl->as_app()->param(0)) : unwrap_annot_local(tl);
                if (rneg != tneg) return nullptr;
                Term* eq_pf = prove_term_eq(la_r, ta, 0);
                if (!eq_pf) return nullptr;
                Term* eq_lt = mk_raw_eq(la_r, ta);
                Term* iff2 = rneg
                    ? mk_res_axiom(ResoluteRule::IFF_MINUS2, {mk_raw_not(eq_lt), la_r, mk_raw_not(ta)})
                    : mk_res_axiom(ResoluteRule::IFF_MINUS1, {mk_raw_not(eq_lt), mk_raw_not(la_r), ta});
                cur_pf = mk_res_step(lit_l, cur_pf, mk_res_step(eq_lt, eq_pf, iff2));
            }
        } else if (kind[i] == 5) {
            if (!emit_strip_double_nots(cur_pf, rl, rls)) return nullptr;
            bool rneg = is_app_named_local(rls, smtlib::NOT) && rls->as_app()->num_params() == 1;
            Term* ra = rneg ? unwrap_annot_local(rls->as_app()->param(0)) : unwrap_annot_local(rls);
            bool eq_t = false, cf = false, np = false; Term* pat = nullptr;
            bool is_bp = false;
            bool tneg = is_app_named_local(tl, smtlib::NOT) && tl->as_app()->num_params() == 1;
            Term* ta = tneg ? unwrap_annot_local(tl->as_app()->param(0)) : unwrap_annot_local(tl);
            if (peel_bool_proxy(tl, eq_t, cf, np, pat)) {
                bool eff_neg = eq_t ? np : !np;
                if (eff_neg == rneg && pat != ra) {
                    is_bp = true;
                    tneg = eff_neg;
                    ta = pat;
                }
            }
            if (rneg != tneg) return nullptr;
            Term* eq_pf = prove_term_eq(ra, ta, 0);
            Term* mid_lit = rneg ? mk_raw_not(ta) : ta;
            if (!eq_pf) {
                Term *a0 = nullptr, *a1 = nullptr, *b0 = nullptr, *b1 = nullptr;
                if (!is_eq_pair_local(ra, a0, a1) || !is_eq_pair_local(ta, b0, b1)) return nullptr;
                Term* p0 = prove_term_eq(a0, b1, 0);
                Term* p1 = prove_term_eq(a1, b0, 0);
                if (!p0 || !p1) return nullptr;
                Term* flipped = mk_raw_eq(b1, b0);
                std::vector<Term*> cl;
                std::vector<std::pair<Term*, Term*>> ch_pfs;
                if (a0 != b1) { Term* e = mk_raw_eq(a0, b1); cl.push_back(mk_raw_not(e)); ch_pfs.emplace_back(e, p0); }
                if (a1 != b0) { Term* e = mk_raw_eq(a1, b0); cl.push_back(mk_raw_not(e)); ch_pfs.emplace_back(e, p1); }
                cl.push_back(mk_raw_eq(ra, flipped));
                eq_pf = mk_res_axiom(ResoluteRule::CONG, cl);
                for (const auto& [ek, cpf] : ch_pfs) eq_pf = mk_res_step(ek, cpf, eq_pf);
                Term* eq_rf = mk_raw_eq(ra, flipped);
                Term* fl_lit = rneg ? mk_raw_not(flipped) : flipped;
                Term* iff_ax = rneg
                    ? mk_res_axiom(ResoluteRule::IFF_MINUS2, {mk_raw_not(eq_rf), ra, mk_raw_not(flipped)})
                    : mk_res_axiom(ResoluteRule::IFF_MINUS1, {mk_raw_not(eq_rf), mk_raw_not(ra), flipped});
                Term* br = mk_res_step(eq_rf, eq_pf, iff_ax);
                cur_pf = mk_res_step(rls, cur_pf, br);
                Term* sym_ax = mk_res_axiom(ResoluteRule::SYMM, {mk_raw_not(fl_lit), mid_lit});
                cur_pf = mk_res_step(fl_lit, cur_pf, sym_ax);
            } else {
                Term* eq_rt = mk_raw_eq(ra, ta);
                Term* iff_ax = rneg
                    ? mk_res_axiom(ResoluteRule::IFF_MINUS2, {mk_raw_not(eq_rt), ra, mk_raw_not(ta)})
                    : mk_res_axiom(ResoluteRule::IFF_MINUS1, {mk_raw_not(eq_rt), mk_raw_not(ra), ta});
                Term* br = mk_res_step(eq_rt, eq_pf, iff_ax);
                cur_pf = mk_res_step(rls, cur_pf, br);
            }
            if (is_bp) {
                Term* opp_rl = rneg ? ta : mk_raw_not(ta);
                if (eq_t) {
                    ResoluteRule r = np ? (cf ? ResoluteRule::IFF_MINUS2 : ResoluteRule::IFF_MINUS1)
                                        : ResoluteRule::IFF_PLUS1;
                    std::vector<Term*> ax_lits = cf ? std::vector<Term*>{tl, not_true_t, opp_rl}
                                                    : std::vector<Term*>{tl, opp_rl, not_true_t};
                    Term* eq_ax = mk_res_axiom(r, ax_lits);
                    Term* t_ax = mk_res_axiom(ResoluteRule::TRUE_PLUS, {th_.true_term()});
                    Term* br = mk_res_step(th_.true_term(), eq_ax, t_ax);
                    cur_pf = mk_res_step(mid_lit, cur_pf, br);
                } else {
                    ResoluteRule r = np ? (cf ? ResoluteRule::IFF_MINUS1 : ResoluteRule::IFF_MINUS2)
                                        : ResoluteRule::IFF_PLUS2;
                    std::vector<Term*> ax_lits = cf ? std::vector<Term*>{tl, th_.false_term(), opp_rl}
                                                    : std::vector<Term*>{tl, opp_rl, th_.false_term()};
                    Term* eq_ax = mk_res_axiom(r, ax_lits);
                    Term* f_ax = mk_res_axiom(ResoluteRule::FALSE_MINUS, {mk_raw_not(th_.false_term())});
                    Term* br = mk_res_step(th_.false_term(), eq_ax, f_ax);
                    cur_pf = mk_res_step(mid_lit, cur_pf, br);
                }
            }
        }
    }
    return cur_pf;
}

void Clausifier::add_clause(std::vector<Literal> lits, const SourceAnnotation* source,
                            Term* orig, Term* pf, std::span<Term* const> raw_lits) {
    // Strip false_lit_, skip if true_lit_ present
    std::vector<Literal> filtered;
    filtered.reserve(lits.size());
    for (Literal l : lits) {
        if (l == true_lit_) return;
        if (l == false_lit_) continue;
        filtered.push_back(l);
    }
    const IAnnotation* annot = source;
    if (pf && engine_.is_proof_generation_enabled() && !raw_lits.empty()) {
        if (Term* bridged = try_bridge_clause_proof(pf, raw_lits, filtered)) {
            annot = engine_.own_annotation<ResoluteProofAnnotation>(bridged);
        }
    }
    engine_.add_formula_clause(std::move(filtered), annot, source, orig);
}

void Clausifier::add_taut_clause(std::vector<Literal> lits, const SourceAnnotation* source,
                                 Term* orig, std::string_view rule,
                                 Term* pf, std::span<Term* const> raw_lits) {
    std::vector<Literal> filtered;
    filtered.reserve(lits.size());
    for (Literal l : lits) {
        if (l == true_lit_) return;
        if (l == false_lit_) continue;
        filtered.push_back(l);
    }
    const IAnnotation* ann = nullptr;
    if (pf && engine_.is_proof_generation_enabled() && !raw_lits.empty()) {
        if (Term* bridged = try_bridge_clause_proof(pf, raw_lits, filtered)) {
            ann = engine_.own_annotation<ResoluteProofAnnotation>(bridged);
        }
    }
    if (!ann) ann = engine_.own_annotation<TautologyAnnotation>(rule);
    engine_.add_formula_clause(std::move(filtered), ann, source, orig);
}

bool Clausifier::is_pure_arith_app(const Term* t) const noexcept {
    if (t->is_constant()) return t->sort()->is_numeric_sort();
    if (!t->is_application()) return false;
    std::string_view fn = t->as_app()->function()->name();
    if (fn == smtlib::PLUS || fn == smtlib::MINUS || fn == smtlib::TO_REAL) return true;
    if (fn == smtlib::MUL) {
        // Linear iff at most one non-constant argument
        int non_const = 0;
        for (Term* p : t->as_app()->parameters()) {
            if (!SMTAffineTerm::from_term(p).is_constant()) ++non_const;
        }
        return non_const <= 1;
    }
    if (fn == smtlib::DIVIDE) {
        for (size_t i = 1; i < t->as_app()->num_params(); ++i) {
            SMTAffineTerm d = SMTAffineTerm::from_term(t->as_app()->param(i));
            if (!d.is_constant() || d.constant().is_zero()) return false;
        }
        return true;
    }
    return false;
}

Term* Clausifier::lower_match(Term* root) {
    return transform_term(th_, root, [&](Term* t) -> Term* {
        if (!t->is_match()) return t;
        auto* mt = t->as_match();
        Term* d = mt->data_term();
        Sort* ds = d->sort()->real_sort();
        auto cases = mt->cases();
        // Build nested ite from back to front
        auto make_ctor_subst = [&](const MatchTerm::Case& c) {
            std::unordered_map<TermVariable*, Term*> sub;
            if (!c.constructor) {
                if (!c.vars.empty()) sub[c.vars[0]] = d;
                return sub;
            }
            const DataTypeConstructor* found = nullptr;
            for (const auto& dc : ds->symbol()->dt_constructors()) {
                if (dc.name == c.constructor->name()) { found = &dc; break; }
            }
            if (found) {
                for (size_t k = 0; k < c.vars.size() && k < found->selectors.size(); ++k) {
                    Sort* ss = found->selector_sorts[k]->map_sort(ds->args())->real_sort();
                    Sort* p1[1] = {ds};
                    FunctionSymbol* sf = th_.get_function_with_result(found->selectors[k], {}, ss, p1);
                    sub[c.vars[k]] = th_.term(sf, d);
                }
            }
            return sub;
        };
        Term* acc = substitute_term(th_, cases.back().body, make_ctor_subst(cases.back()));
        for (size_t i = cases.size() - 1; i > 0; --i) {
            const auto& c = cases[i - 1];
            if (!c.constructor) {
                acc = substitute_term(th_, c.body, make_ctor_subst(c));
                continue;
            }
            Term* body = substitute_term(th_, c.body, make_ctor_subst(c));
            std::string_view idx[1] = {c.constructor->name()};
            Sort* p1[1] = {ds};
            FunctionSymbol* tf = th_.get_function_with_result(smtlib::IS, idx, th_.bool_sort(), p1);
            Term* cond = th_.term(tf, d);
            acc = th_.mk_ite(cond, body, acc);
        }
        return acc;
    });
}

Term* Clausifier::preprocess(Term* t) {
    t = expand_definitions(th_, t);
    t = formula_unlet(t);
    t = strip_annotations(t);
    if (term_contains_lambda(t)) {
        std::vector<Term*> axs;
        t = lift_lambdas(th_, t, axs);
        if (!axs.empty()) {
            if (!th_.logic().is_quantified()) {
                throw SMTLIBException("lambda terms that cannot be beta-reduced require a logic with quantifiers");
            }
            for (Term* ax : axs) lambda_axioms_.push_back(ax);
        }
    }
    if (term_contains_datatype(t)) {
        t = lower_match(t);
    }
    if (th_.logic().is_string() && !skip_string_rewrite_) {
        bool has_str = false;
        std::unordered_set<const Term*> vis_s;
        std::vector<const Term*> stk_s{t};
        while (!stk_s.empty() && !has_str) {
            const Term* cur = stk_s.back();
            stk_s.pop_back();
            if (!cur || !vis_s.insert(cur).second) continue;
            Sort* rs = cur->sort()->real_sort();
            if (rs->is_string_sort() || rs->is_reglan_sort()) { has_str = true; break; }
            if (cur->is_constant() && cur->as_const()->is_string()) { has_str = true; break; }
            if (cur->is_application()) {
                auto* a = cur->as_app();
                if (!a->function()->is_uninterpreted() &&
                    strings::StringState::is_string_or_regex_op_name(a->function()->name())) {
                    has_str = true;
                    break;
                }
                for (Term* p : a->parameters()) stk_s.push_back(p);
            } else if (cur->is_quantified()) {
                for (TermVariable* tv : cur->as_quant()->variables()) {
                    Sort* ts = tv->sort()->real_sort();
                    if (ts->is_string_sort() || ts->is_reglan_sort()) { has_str = true; break; }
                }
                stk_s.push_back(cur->as_quant()->subformula());
            } else if (cur->is_annotated()) {
                stk_s.push_back(cur->as_annot()->subterm());
            }
        }
        if (has_str) {
            strings::RegexMatchFn rfn = strings_ ? strings_->regex_match_fn() : nullptr;
            strings::StringRewriter rw(th_, std::move(rfn));
            t = rw.rewrite(t);
        }
    }
    if (th_.logic().is_bit_vector()) {
        bv2int_.clear_axioms();
        // Top-down BV lowering so BvToIntUtils always sees original BitVec sorts!
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
        std::function<Term*(Term*)> lower_td = [&](Term* cur) -> Term* {
            if (auto it = memo.find(cur); it != memo.end()) return it->second;
            Term* res = cur;
            if (BvToIntUtils::sort_has_bv(cur->sort())) {
                res = bv2int_.lower_term(cur);
            } else if (cur->is_application()) {
                auto* app = cur->as_app();
                std::string_view fn = app->function()->name();
                auto ps = app->parameters();
                bool has_bv_arg = false;
                for (Term* p : ps) {
                    if (BvToIntUtils::sort_has_bv(p->sort())) { has_bv_arg = true; break; }
                }
                if (has_bv_arg) {
                    res = bv2int_.lower_term(cur);
                } else if (fn == smtlib::AND || fn == smtlib::OR || fn == smtlib::NOT ||
                           fn == smtlib::IMPLIES || fn == smtlib::XOR || fn == smtlib::ITE ||
                           fn == smtlib::EQUALS || fn == smtlib::DISTINCT ||
                           fn == smtlib::LEQ || fn == smtlib::LT || fn == smtlib::GEQ || fn == smtlib::GT ||
                           fn == smtlib::PLUS || fn == smtlib::MINUS || fn == smtlib::MUL ||
                           fn == smtlib::DIV || fn == smtlib::MOD || fn == smtlib::SELECT || fn == smtlib::STORE ||
                           app->function()->is_uninterpreted()) {
                    std::vector<Term*> nps;
                    nps.reserve(ps.size());
                    bool changed = false;
                    for (Term* p : ps) {
                        Term* np = lower_td(p);
                        if (np != p) changed = true;
                        nps.push_back(np);
                    }
                    if (changed) res = th_.term(app->function(), nps);
                }
            } else if (cur->is_quantified()) {
                // Do not run BvToIntUtils inside quantified formulas: BvToIntUtils creates
                // global @bvbit constants and free-variable range axioms, which are unsound
                // for bound BV variables. Keep quantified BV subformulas unlowered and mark
                // non-quantifier incompleteness so MBQI cannot certify a bogus SAT result.
                auto* q = cur->as_quant();
                bool has_bv = false;
                for (TermVariable* v : q->variables()) {
                    if (BvToIntUtils::sort_has_bv(v->sort())) { has_bv = true; break; }
                }
                if (!has_bv) {
                    std::unordered_set<Term*> vis;
                    std::vector<Term*> st{q->subformula()};
                    while (!st.empty() && !has_bv) {
                        Term* x = st.back(); st.pop_back();
                        if (!x || !vis.insert(x).second) continue;
                        if (BvToIntUtils::sort_has_bv(x->sort())) { has_bv = true; break; }
                        if (x->is_application()) for (Term* p : x->as_app()->parameters()) st.push_back(p);
                        else if (x->is_quantified()) st.push_back(x->as_quant()->subformula());
                        else if (x->is_let()) {
                            st.push_back(x->as_let()->subterm());
                            for (Term* v : x->as_let()->values()) st.push_back(v);
                        } else if (x->is_annotated()) st.push_back(x->as_annot()->subterm());
                    }
                }
                if (has_bv) {
                    saw_incomplete_ = true;
                    saw_nonquant_incomplete_ = true;
                    res = cur;
                } else {
                    Term* nb = lower_td(q->subformula());
                    if (nb != q->subformula()) res = th_.quantified_formula(q->quantifier(), q->variables(), nb);
                }
            }
            memo[cur] = res;
            return res;
        };
        t = lower_td(t);
    }
    return t;
}

Term* Clausifier::lift_term_ites_and_aux(Term* t, const SourceAnnotation* source) {
    if (t->is_constant() || t->is_variable()) return t;
    if (t->is_quantified()) return t;
    if (!t->is_application()) return t;
    if (!t->sort()->is_bool_sort()) {
        if (auto it = lift_cache_.find(t); it != lift_cache_.end()) {
            return it->second;
        }
    }

    auto* app = t->as_app();
    FunctionSymbol* fn = app->function();
    std::string_view name = fn->name();

    // Non-boolean term ITE: introduce fresh proxy variable p with c => p=then, !c => p=else
    if (!fn->is_uninterpreted() && name == smtlib::ITE && !t->sort()->is_bool_sort() && app->num_params() == 3) {
        if (auto it = ite_proxy_map_.find(t); it != ite_proxy_map_.end()) {
            return it->second;
        }
        std::string pname = "@ite." + std::to_string(ite_ctr_++);
        FunctionSymbol* pfun = th_.get_or_create_fresh_aux_fun(pname, {}, t->sort());
        Term* p = th_.term(pfun);
        ite_proxy_map_[t] = p;
        ite_proxy_order_.push_back(t);

        // Flatten nested non-Boolean ITE trees directly into
        // branch clauses (pruning dead branches and skipping shared inner ITE nodes).
        if (ite_flattening_ && !engine_.is_proof_generation_enabled()) {
            std::vector<IteBranch> branches;
            if (flatten_nested_ite(th_, t, shared_terms_, branches, 32) && branches.size() >= 2) {
                for (const auto& br : branches) {
                    std::vector<Literal> cl;
                    cl.reserve(br.conds.size() + 1);
                    bool taut = false;
                    for (const auto& [cond, req] : br.conds) {
                        Literal clit = get_literal(cond, true, true, source);
                        Literal guard = req ? clit.negate() : clit;
                        if (guard == true_lit_) { taut = true; break; }
                        if (guard != false_lit_) cl.push_back(guard);
                    }
                    if (taut) continue;
                    Term* leaf_lifted = lift_term_ites_and_aux(br.leaf, source);
                    cl.push_back(encode_eq(p, leaf_lifted, source));
                    add_clause(std::move(cl), source, t);
                }
                return p;
            }
        }

        Literal c_lit = get_literal(app->param(0), true, true, source);
        Term* then_t = lift_term_ites_and_aux(app->param(1), source);
        Term* else_t = lift_term_ites_and_aux(app->param(2), source);
        Literal eq_t = encode_eq(p, then_t, source);
        Literal eq_e = encode_eq(p, else_t, source);
        add_taut_clause({c_lit.negate(), eq_t}, source, t, "ite1");
        add_taut_clause({c_lit, eq_e}, source, t, "ite2");
        return p;
    }

    // Recurse on children first for non-boolean applications (fast iterative path for deep unary
    // chains like f^10000(x) and deep left/right-skewed +/- chains like (+ (+ x 0) 0)...!).
    if (!t->sort()->is_bool_sort()) {
        if ((app->num_params() == 1 && name != smtlib::ABS && name != smtlib::TO_INT) ||
            ((name == smtlib::PLUS || name == smtlib::MINUS) && app->num_params() == 2)) {
            struct ChainFrame {
                ApplicationTerm* app;
                uint32_t follow_idx;
            };
            std::vector<ChainFrame> chain;
            Term* cur = t;
            while (cur->is_application() && !cur->sort()->is_bool_sort()) {
                auto* ca = cur->as_app();
                std::string_view cn = ca->function()->name();
                if (ca->num_params() == 1 && cn != smtlib::ITE && cn != smtlib::ABS && cn != smtlib::TO_INT) {
                    chain.push_back({ca, 0});
                    cur = ca->param(0);
                } else if ((cn == smtlib::PLUS || cn == smtlib::MINUS) && ca->num_params() == 2) {
                    bool p0_leaf = ca->param(0)->is_constant() || ca->param(0)->is_variable();
                    bool p1_leaf = ca->param(1)->is_constant() || ca->param(1)->is_variable();
                    if (p1_leaf && !p0_leaf) {
                        chain.push_back({ca, 0});
                        cur = ca->param(0);
                    } else if (p0_leaf && !p1_leaf) {
                        chain.push_back({ca, 1});
                        cur = ca->param(1);
                    } else {
                        break;
                    }
                } else {
                    break;
                }
            }
            if (chain.size() >= 8) {
                Term* lifted = lift_term_ites_and_aux(cur, source);
                bool ch = (lifted != cur);
                for (size_t i = chain.size(); i > 0; --i) {
                    const ChainFrame& cf = chain[i - 1];
                    if (!ch) {
                        lifted = cf.app;
                    } else if (cf.app->num_params() == 1) {
                        lifted = th_.term(cf.app->function(), lifted);
                    } else if (cf.follow_idx == 0) {
                        lifted = th_.term(cf.app->function(), lifted, cf.app->param(1));
                    } else {
                        lifted = th_.term(cf.app->function(), cf.app->param(0), lifted);
                    }
                }
                if (lift_cache_.find(t) == lift_cache_.end()) {
                    lift_cache_[t] = lifted;
                    lift_cache_order_.push_back(t);
                }
                return lifted;
            }
        }
        std::vector<Term*> nps;
        nps.reserve(app->num_params());
        bool changed = false;
        for (Term* p : app->parameters()) {
            Term* np = lift_term_ites_and_aux(p, source);
            if (np != p) changed = true;
            nps.push_back(np);
        }
        Term* cur = changed ? th_.term(fn, nps) : t;

        // Normalize special integer/real operators via defining axioms
        if (!fn->is_uninterpreted() && name == smtlib::ABS && nps.size() == 1) {
            if (auto it = arith_aux_map_.find(cur); it != arith_aux_map_.end()) return it->second;
            Term* a = nps[0];
            if (a->is_constant()) {
                return th_.constant(a->as_const()->rational().abs(), a->sort());
            }
            Term* zero = th_.constant(Rational::zero(), a->sort());
            Sort* s2[2] = {a->sort(), a->sort()};
            Term* ge0 = th_.term(th_.get_function(smtlib::GEQ, s2), a, zero);
            Term* neg_a = th_.term(th_.get_function(smtlib::MINUS, std::array<Sort*, 1>{a->sort()}), a);
            Term* ite = th_.mk_ite(ge0, a, neg_a);
            Term* res = lift_term_ites_and_aux(ite, source);
            arith_aux_map_[cur] = res;
            arith_aux_order_.push_back(cur);
            return res;
        }
        if (name == smtlib::TO_INT && nps.size() == 1) {
            if (auto it = arith_aux_map_.find(cur); it != arith_aux_map_.end()) return it->second;
            Term* r = nps[0];
            if (r->is_constant()) {
                return th_.numeral(r->as_const()->rational().floor().numerator(), th_.int_sort());
            }
            if (r->is_application() && r->as_app()->function()->name() == smtlib::TO_REAL &&
                r->as_app()->num_params() == 1 && r->as_app()->param(0)->sort()->is_int_sort()) {
                return r->as_app()->param(0);
            }
            SMTAffineTerm ra = SMTAffineTerm::from_term(r);
            if (ra.is_integral()) {
                bool all_int_vars = true;
                for (const auto& e : ra.summands()) {
                    if (!e.key->sort()->is_int_sort()) { all_int_vars = false; break; }
                }
                if (all_int_vars) {
                    return ra.to_term(th_, th_.int_sort());
                }
            }
            FunctionSymbol* qfun = th_.get_or_create_fresh_aux_fun("@to_int", {}, th_.int_sort());
            Term* q = th_.term(qfun);
            arith_aux_map_[cur] = q;
            arith_aux_order_.push_back(cur);
            Term* qr = th_.promote_to_real(q);
            Sort* r2[2] = {th_.real_sort(), th_.real_sort()};
            // qr <= r < qr + 1
            Term* c1 = th_.term(th_.get_function(smtlib::LEQ, r2), qr, r);
            Term* qr1 = th_.term(th_.get_function(smtlib::PLUS, r2), qr, th_.constant(Rational::one(), th_.real_sort()));
            Term* c2 = th_.term(th_.get_function(smtlib::LT, r2), r, qr1);
            if (engine_.is_proof_generation_enabled()) {
                ProofTracker pt(th_, true);
                Term* cur_r = th_.promote_to_real(cur);
                Term* c1_o = th_.term(th_.get_function(smtlib::LEQ, r2), cur_r, r);
                Term* cur_r1 = th_.term(th_.get_function(smtlib::PLUS, r2), cur_r, th_.constant(Rational::one(), th_.real_sort()));
                Term* c2_o = th_.term(th_.get_function(smtlib::LT, r2), r, cur_r1);
                Term* eq_cq = pt.rewrite_rule(ResoluteRule::EXPAND, cur, q);
                Term* eq_tr = (cur_r != qr)
                    ? pt.congruence(cur_r, qr, std::array<Term*, 1>{cur}, std::array<Term*, 1>{q}, std::array<Term*, 1>{eq_cq})
                    : eq_cq;
                Term* ax1 = pt.axiom(ResoluteRule::TO_INT_HIGH, std::array<Term*, 1>{c1_o});
                Term* eq_c1 = pt.congruence(c1_o, c1, std::array<Term*, 2>{cur_r, r}, std::array<Term*, 2>{qr, r},
                                            std::array<Term*, 2>{eq_tr, nullptr});
                Term* pf1 = pt.modus_ponens(ax1, c1_o, c1, eq_c1);
                Term* ax2 = pt.axiom(ResoluteRule::TO_INT_LOW, std::array<Term*, 1>{c2_o});
                Term* eq_p = pt.congruence(cur_r1, qr1,
                                           std::array<Term*, 2>{cur_r, th_.constant(Rational::one(), th_.real_sort())},
                                           std::array<Term*, 2>{qr, th_.constant(Rational::one(), th_.real_sort())},
                                           std::array<Term*, 2>{eq_tr, nullptr});
                Term* eq_c2 = pt.congruence(c2_o, c2, std::array<Term*, 2>{r, cur_r1}, std::array<Term*, 2>{r, qr1},
                                            std::array<Term*, 2>{nullptr, eq_p});
                Term* pf2 = pt.modus_ponens(ax2, c2_o, c2, eq_c2);
                assert_pos(c1, source, pf1);
                assert_pos(c2, source, pf2);
            } else {
                assert_pos(c1, source);
                assert_pos(c2, source);
            }
            return q;
        }
        if ((name == smtlib::DIV || name == smtlib::MOD) && nps.size() >= 2) {
            if (auto it = arith_aux_map_.find(cur); it != arith_aux_map_.end()) return it->second;
            Term* a = nps[0];
            Term* b = nps[1];
            // Support chained left-assoc div
            for (size_t i = 2; i < nps.size(); ++i) {
                a = lift_term_ites_and_aux(th_.term(fn, a, b), source);
                b = nps[i];
            }
            SMTAffineTerm ba = SMTAffineTerm::from_term(b);
            SMTAffineTerm aa = SMTAffineTerm::from_term(a);
            if (aa.is_constant() && ba.is_constant() && !ba.constant().is_zero()) {
                BigInt ai = aa.constant().numerator();
                BigInt bi = ba.constant().numerator();
                BigInt val = (name == smtlib::DIV) ? BigInt::smt_div(ai, bi) : BigInt::smt_mod(ai, bi);
                return th_.numeral(val, th_.int_sort());
            }
            if (ba.is_constant() && !ba.constant().is_zero()) {
                BigInt bi = ba.constant().numerator();
                BigInt abs_b = bi.abs();
                // Canonicalize negative divisors: Euclidean division satisfies
                // div(a, -b) = -div(a, |b|) and mod(a, -b) = mod(a, |b|).
                Sort* i2[2] = {th_.int_sort(), th_.int_sort()};
                Term* abs_b_term = th_.numeral(abs_b, th_.int_sort());
                Term* div_key = th_.term(th_.get_function(smtlib::DIV, i2), a, abs_b_term);
                Term* q = nullptr;
                if (auto qit = arith_aux_map_.find(div_key); qit != arith_aux_map_.end()) {
                    q = qit->second;
                } else {
                    FunctionSymbol* qfun = th_.get_or_create_fresh_aux_fun("@div", {}, th_.int_sort());
                    q = th_.term(qfun);
                    arith_aux_map_[div_key] = q;
                    arith_aux_order_.push_back(div_key);
                    // a - |b|*q >= 0  and  a - |b|*q < |b|
                    Term* bq = th_.term(th_.get_function(smtlib::MUL, i2), abs_b_term, q);
                    Term* rem = th_.term(th_.get_function(smtlib::MINUS, i2), a, bq);
                    Term* zero_i = th_.numeral(0, th_.int_sort());
                    Term* c_lo = th_.term(th_.get_function(smtlib::GEQ, i2), rem, zero_i);
                    Term* c_hi = th_.term(th_.get_function(smtlib::LT, i2), rem, abs_b_term);
                    if (engine_.is_proof_generation_enabled()) {
                        ProofTracker pt(th_, true);
                        Term* bq_o = th_.term(th_.get_function(smtlib::MUL, i2), abs_b_term, div_key);
                        Term* rem_o = th_.term(th_.get_function(smtlib::MINUS, i2), a, bq_o);
                        Term* lo_o = th_.term(th_.get_function(smtlib::GEQ, i2), rem_o, zero_i);
                        Term* hi_o = th_.term(th_.get_function(smtlib::LT, i2), rem_o, abs_b_term);
                        Term* eq_dq = pt.rewrite_rule(ResoluteRule::EXPAND, div_key, q);
                        Term* eq_bq = pt.congruence(bq_o, bq, std::array<Term*, 2>{abs_b_term, div_key},
                                                    std::array<Term*, 2>{abs_b_term, q}, std::array<Term*, 2>{nullptr, eq_dq});
                        Term* eq_rm = pt.congruence(rem_o, rem, std::array<Term*, 2>{a, bq_o},
                                                    std::array<Term*, 2>{a, bq}, std::array<Term*, 2>{nullptr, eq_bq});
                        Term* eq_lo = pt.congruence(lo_o, c_lo, std::array<Term*, 2>{rem_o, zero_i},
                                                    std::array<Term*, 2>{rem, zero_i}, std::array<Term*, 2>{eq_rm, nullptr});
                        Term* eq_hi = pt.congruence(hi_o, c_hi, std::array<Term*, 2>{rem_o, abs_b_term},
                                                    std::array<Term*, 2>{rem, abs_b_term}, std::array<Term*, 2>{eq_rm, nullptr});
                        Term* pf_lo = pt.modus_ponens(pt.axiom(ResoluteRule::DIV_LOW, std::array<Term*, 1>{lo_o}), lo_o, c_lo, eq_lo);
                        Term* pf_hi = pt.modus_ponens(pt.axiom(ResoluteRule::DIV_HIGH, std::array<Term*, 1>{hi_o}), hi_o, c_hi, eq_hi);
                        assert_pos(c_lo, source, pf_lo);
                        assert_pos(c_hi, source, pf_hi);
                    } else {
                        assert_pos(c_lo, source);
                        assert_pos(c_hi, source);
                    }
                }
                if (name == smtlib::DIV) {
                    if (bi.is_negative()) {
                        Term* neg_q = th_.term(th_.get_function(smtlib::MINUS, std::array<Sort*, 1>{th_.int_sort()}), q);
                        arith_aux_map_[cur] = neg_q;
                        arith_aux_order_.push_back(cur);
                        return neg_q;
                    }
                    return q;
                }
                Term* bq = th_.term(th_.get_function(smtlib::MUL, i2), abs_b_term, q);
                Term* rem = th_.term(th_.get_function(smtlib::MINUS, i2), a, bq);
                arith_aux_map_[cur] = rem;
                arith_aux_order_.push_back(cur);
                return rem;
            }
            // Non-constant divisor -> nonlinear arithmetic (emit exact Euclidean div/mod axioms & register with NonlinearSolve)
            if (ba.is_constant() && ba.constant().is_zero()) {
                return (nps.size() > 2) ? th_.term(fn, a, b) : cur;
            }
            Sort* int_s = th_.int_sort();
            Sort* i2[2] = {int_s, int_s};
            Term* a_can = aa.to_term(th_, int_s);
            Term* b_can = ba.to_term(th_, int_s);
            Term* div_term = th_.term(th_.get_function(smtlib::DIV, i2), a_can, b_can);
            Term* mod_term = th_.term(th_.get_function(smtlib::MOD, i2), a_can, b_can);
            linar_.register_nl_divmod(a_can, b_can, div_term, name == smtlib::MOD ? mod_term : nullptr);
            Term* out = (name == smtlib::DIV) ? div_term : mod_term;
            if (!arith_aux_map_.count(div_term)) {
                arith_aux_map_[div_term] = div_term;
                arith_aux_order_.push_back(div_term);
                Term* zero = th_.numeral(0, int_s);
                Term* b_eq_0 = th_.mk_eq(b_can, zero);
                Term* b_le_0 = th_.term(th_.get_function(smtlib::LEQ, i2), b_can, zero);
                Term* b_ge_0 = th_.term(th_.get_function(smtlib::GEQ, i2), b_can, zero);
                Term* bq = lift_term_ites_and_aux(th_.term(th_.get_function(smtlib::MUL, i2), b_can, div_term), source);
                Term* bq_raw = th_.term(th_.get_function(smtlib::MUL, i2), b_can, div_term);
                // div-low: b = 0 \/ b * (div a b) <= a
                Term* lo_ineq = th_.term(th_.get_function(smtlib::LEQ, i2), bq, a_can);
                Term* lo_raw = th_.term(th_.get_function(smtlib::LEQ, i2), bq_raw, a_can);
                Term* lo_cl = th_.mk_or(b_eq_0, lo_ineq);
                // div-high (b > 0): b = 0 \/ b <= 0 \/ a < b * (div a b) + b
                Term* bq_plus_b = th_.term(th_.get_function(smtlib::PLUS, i2), bq, b_can);
                Term* bq_plus_b_raw = th_.term(th_.get_function(smtlib::PLUS, i2), bq_raw, b_can);
                Term* hip_ineq = th_.term(th_.get_function(smtlib::LT, i2), a_can, bq_plus_b);
                Term* hip_raw = th_.term(th_.get_function(smtlib::LT, i2), a_can, bq_plus_b_raw);
                Term* hip_cl = th_.mk_or(std::array<Term*, 3>{b_eq_0, b_le_0, hip_ineq});
                // div-high (b < 0): b = 0 \/ b >= 0 \/ a < b * (div a b) - b
                Term* bq_minus_b = th_.term(th_.get_function(smtlib::MINUS, i2), bq, b_can);
                Term* bq_minus_b_raw = th_.term(th_.get_function(smtlib::MINUS, i2), bq_raw, b_can);
                Term* hin_ineq = th_.term(th_.get_function(smtlib::LT, i2), a_can, bq_minus_b);
                Term* hin_raw = th_.term(th_.get_function(smtlib::LT, i2), a_can, bq_minus_b_raw);
                Term* hin_cl = th_.mk_or(std::array<Term*, 3>{b_eq_0, b_ge_0, hin_ineq});
                if (engine_.is_proof_generation_enabled() && bq == bq_raw) {
                    ProofTracker pt(th_, true);
                    Term* lo_pf = pt.axiom(ResoluteRule::DIV_LOW, std::array<Term*, 2>{b_eq_0, lo_raw});
                    Term* hip_pf = pt.axiom(ResoluteRule::DIV_HIGH, std::array<Term*, 3>{b_eq_0, b_le_0, hip_raw});
                    Term* hin_pf = pt.axiom(ResoluteRule::DIV_HIGH, std::array<Term*, 3>{b_eq_0, b_ge_0, hin_raw});
                    if (lo_cl != th_.term(th_.or_fun(), b_eq_0, lo_raw)) lo_pf = nullptr;
                    if (hip_cl != th_.term(th_.or_fun(), std::array<Term*, 3>{b_eq_0, b_le_0, hip_raw})) hip_pf = nullptr;
                    if (hin_cl != th_.term(th_.or_fun(), std::array<Term*, 3>{b_eq_0, b_ge_0, hin_raw})) hin_pf = nullptr;
                    assert_pos(lo_cl, source, lo_pf);
                    assert_pos(hip_cl, source, hip_pf);
                    assert_pos(hin_cl, source, hin_pf);
                } else {
                    assert_pos(lo_cl, source);
                    assert_pos(hip_cl, source);
                    assert_pos(hin_cl, source);
                }
            }
            if (name == smtlib::MOD && !arith_aux_map_.count(mod_term)) {
                arith_aux_map_[mod_term] = mod_term;
                arith_aux_order_.push_back(mod_term);
                Term* zero = th_.numeral(0, int_s);
                Term* b_eq_0 = th_.mk_eq(b_can, zero);
                Term* bq_raw = th_.term(th_.get_function(smtlib::MUL, i2), b_can, div_term);
                Term* bq = lift_term_ites_and_aux(bq_raw, source);
                Term* sum = th_.term(th_.get_function(smtlib::PLUS, i2), bq, mod_term);
                Term* eq_m = th_.mk_eq(a_can, sum);
                // mod-def: b = 0 \/ a = b * (div a b) + (mod a b)
                Term* mod_cl = th_.mk_or(b_eq_0, eq_m);
                Term* mod_pf = nullptr;
                if (engine_.is_proof_generation_enabled() && bq == bq_raw &&
                    mod_cl == th_.term(th_.or_fun(), b_eq_0, eq_m)) {
                    ProofTracker pt(th_, true);
                    mod_pf = pt.axiom(ResoluteRule::MOD_DEF, std::array<Term*, 2>{b_eq_0, eq_m});
                }
                assert_pos(mod_cl, source, mod_pf);
            }
            arith_aux_map_[cur] = out;
            arith_aux_order_.push_back(cur);
            if (t != cur && t != out && !arith_aux_map_.count(t)) {
                arith_aux_map_[t] = out;
                arith_aux_order_.push_back(t);
            }
            return out;
        }
        if (name == smtlib::MUL && nps.size() >= 2) {
            int non_const = 0;
            for (Term* p : nps) {
                if (!SMTAffineTerm::from_term(p).is_constant()) ++non_const;
            }
            if (non_const >= 2) {
                // Expand polynomial multiplication (bounded) & sort monomial factors canonically (poly*)
                Sort* s = cur->sort()->real_sort();
                Sort* s2[2] = {s, s};
                FunctionSymbol* mul_f = th_.get_function(smtlib::MUL, s2);
                auto to_monos = [&](Term* term) -> std::vector<std::pair<Rational, std::vector<Term*>>> {
                    SMTAffineTerm aff = SMTAffineTerm::from_term(term);
                    std::vector<std::pair<Rational, std::vector<Term*>>> out;
                    if (!aff.constant().is_zero()) out.push_back({aff.constant(), {}});
                    for (const auto& e : aff.summands()) {
                        std::vector<Term*> facs;
                        std::vector<Term*> st{e.key};
                        while (!st.empty()) {
                            Term* x = st.back(); st.pop_back();
                            if (x->is_application() && x->as_app()->function()->name() == smtlib::MUL) {
                                for (Term* xp : x->as_app()->parameters()) st.push_back(xp);
                            } else if (x->is_application() && x->as_app()->function()->name() == smtlib::TO_REAL && x->as_app()->num_params() == 1) {
                                st.push_back(x->as_app()->param(0));
                            } else if (x->is_constant()) {
                                // Handled below if needed
                                facs.push_back(x);
                            } else {
                                facs.push_back(x);
                            }
                        }
                        out.push_back({e.value, std::move(facs)});
                    }
                    return out;
                };
                std::vector<std::pair<Rational, std::vector<Term*>>> acc{{Rational::one(), {}}};
                bool ok = true;
                for (Term* p : nps) {
                    auto pm = to_monos(p);
                    if (acc.size() * pm.size() > 32) { ok = false; break; }
                    std::vector<std::pair<Rational, std::vector<Term*>>> next;
                    for (const auto& [c1, f1] : acc) {
                        for (const auto& [c2, f2] : pm) {
                            Rational nc = c1.mul(c2);
                            std::vector<Term*> nf;
                            nf.reserve(f1.size() + f2.size());
                            for (Term* x : f1) {
                                if (x->is_constant()) nc = nc.mul(x->as_const()->rational());
                                else nf.push_back(x);
                            }
                            for (Term* x : f2) {
                                if (x->is_constant()) nc = nc.mul(x->as_const()->rational());
                                else nf.push_back(x);
                            }
                            if (nc.is_zero()) continue;
                            std::sort(nf.begin(), nf.end(), [](Term* a, Term* b) {
                                return a->id() < b->id();
                            });
                            next.push_back({std::move(nc), std::move(nf)});
                        }
                    }
                    acc = std::move(next);
                }
                if (ok) {
                    SMTAffineTerm res;
                    for (const auto& [c, facs] : acc) {
                        if (facs.empty()) {
                            res.add(c);
                        } else if (facs.size() == 1) {
                            res.add(c, facs[0]);
                        } else {
                            Term* m = th_.term(mul_f, facs);
                            linar_.register_nl_mul(m, facs);
                            res.add(c, m);
                        }
                    }
                    return res.to_term(th_, s);
                }
                saw_incomplete_ = true;
                saw_nonquant_incomplete_ = true;
            }
        }
        if (name == smtlib::DIVIDE && nps.size() >= 2) {
            bool non_const_den = false;
            for (size_t i = 1; i < nps.size(); ++i) {
                if (!SMTAffineTerm::from_term(nps[i]).is_constant()) non_const_den = true;
            }
            if (non_const_den) {
                if (nps.size() == 2) {
                    Sort* rs = th_.real_sort();
                    Sort* r2[2] = {rs, rs};
                    Term* a_r = nps[0]->sort()->is_int_sort() ? th_.promote_to_real(nps[0]) : nps[0];
                    Term* b_r = nps[1]->sort()->is_int_sort() ? th_.promote_to_real(nps[1]) : nps[1];
                    Term* div_cur = (a_r != nps[0] || b_r != nps[1]) ? th_.term(fn, a_r, b_r) : cur;
                    linar_.register_nl_divide(a_r, b_r, div_cur);
                    if (!arith_aux_map_.count(div_cur)) {
                        arith_aux_map_[div_cur] = div_cur;
                        arith_aux_order_.push_back(div_cur);
                        Term* zero = th_.constant(Rational::zero(), rs);
                        Term* b_eq_0 = th_.mk_eq(b_r, zero);
                        Term* bq_raw = th_.term(th_.get_function(smtlib::MUL, r2), b_r, div_cur);
                        Term* bq = lift_term_ites_and_aux(bq_raw, source);
                        Term* eq_d = th_.mk_eq(bq, a_r);
                        Term* d_cl = th_.mk_or(b_eq_0, eq_d);
                        Term* d_pf = nullptr;
                        if (engine_.is_proof_generation_enabled() && bq == bq_raw &&
                            d_cl == th_.term(th_.or_fun(), b_eq_0, eq_d)) {
                            ProofTracker pt(th_, true);
                            d_pf = pt.axiom(ResoluteRule::DIVIDE_DEF, std::array<Term*, 2>{b_eq_0, eq_d});
                        }
                        assert_pos(d_cl, source, d_pf);
                    }
                    if (t != div_cur && !arith_aux_map_.count(t)) {
                        arith_aux_map_[t] = div_cur;
                        arith_aux_order_.push_back(t);
                    }
                    return div_cur;
                }
                saw_incomplete_ = true;
                saw_nonquant_incomplete_ = true;
            }
        }
        if (lift_cache_.find(t) == lift_cache_.end()) {
            lift_cache_[t] = cur;
            lift_cache_order_.push_back(t);
        }
        return cur;
    }
    return t;
}

CCTerm* Clausifier::create_cc_term(Term* t, const SourceAnnotation* source) {
    t = lift_term_ites_and_aux(t, source);
    if (CCTerm* existing = cc_.get_cc_term(t)) return existing;
    if (t == th_.true_term()) return cc_.true_cc();
    if (t == th_.false_term()) return cc_.false_cc();

    auto emit_bool_cc_bridge = [&](Term* orig_t, Literal flit, Literal eq_lit, bool want_true) {
        Literal side = want_true ? flit.negate() : flit;
        if (!engine_.is_proof_generation_enabled()) {
            add_clause({side, eq_lit}, source, orig_t);
            return;
        }
        Term* eq_term = unwrap_annot_local(eq_lit.get_smt_formula(th_));
        Term *ea = nullptr, *eb = nullptr;
        if (!is_eq_pair_local(eq_term, ea, eb)) {
            add_clause({side, eq_lit}, source, orig_t);
            return;
        }
        bool cf = (ea == th_.true_term() || ea == th_.false_term());
        Term* t_opp = want_true ? mk_raw_not(orig_t) : orig_t;
        Term* pf_b = nullptr;
        if (want_true) {
            Term* nt = mk_raw_not(th_.true_term());
            std::vector<Term*> ax_lits = cf ? std::vector<Term*>{eq_term, nt, t_opp}
                                            : std::vector<Term*>{eq_term, t_opp, nt};
            Term* eq_ax = mk_res_axiom(ResoluteRule::IFF_PLUS1, ax_lits);
            Term* t_ax = mk_res_axiom(ResoluteRule::TRUE_PLUS, {th_.true_term()});
            pf_b = mk_res_step(th_.true_term(), eq_ax, t_ax);
        } else {
            std::vector<Term*> ax_lits = cf ? std::vector<Term*>{eq_term, th_.false_term(), t_opp}
                                            : std::vector<Term*>{eq_term, t_opp, th_.false_term()};
            Term* eq_ax = mk_res_axiom(ResoluteRule::IFF_PLUS2, ax_lits);
            Term* f_ax = mk_res_axiom(ResoluteRule::FALSE_MINUS, {mk_raw_not(th_.false_term())});
            pf_b = mk_res_step(th_.false_term(), eq_ax, f_ax);
        }
        Term* raw2[2] = {t_opp, eq_term};
        add_clause({side, eq_lit}, source, orig_t, pf_b, raw2);
    };

    if (t->is_quantified()) {
        CCTerm* c = cc_.create_base_term(t);
        Literal flit = get_literal(t, true, true, source);
        CCEquality* eq_t = cc_.create_equality(c, cc_.true_cc());
        CCEquality* eq_f = cc_.create_equality(c, cc_.false_cc());
        if (eq_t) emit_bool_cc_bridge(t, flit, eq_t->get_pos_lit(), true);
        if (eq_f) emit_bool_cc_bridge(t, flit, eq_f->get_pos_lit(), false);
        return c;
    }

    if (t->is_constant()) {
        CCTerm* c = cc_.create_base_term(t);
        if (t->sort()->is_numeric_sort()) {
            linar_.add_shared_term(c, SMTAffineTerm::from_term(t));
        }
        if (strings_ && t->sort()->real_sort()->is_string_sort()) {
            strings_->register_term(t, c);
        }
        return c;
    }
    if (t->is_application()) {
        auto* app = t->as_app();
        FunctionSymbol* fn = app->function();
        std::string_view name = fn->name();

        // Boolean formulas used as arguments to uninterpreted functions / arrays / datatypes
        if (t->sort()->is_bool_sort() && !fn->is_uninterpreted() &&
            name != smtlib::IS && name != smtlib::SELECT &&
            !strings::StringState::is_string_predicate_name(name) &&
            !fn->is_constructor() && !fn->is_selector()) {
            CCTerm* c = cc_.create_base_term(t);
            Literal flit = get_literal(t, true, true, source);
            CCEquality* eq_t = cc_.create_equality(c, cc_.true_cc());
            CCEquality* eq_f = cc_.create_equality(c, cc_.false_cc());
            if (eq_t) emit_bool_cc_bridge(t, flit, eq_t->get_pos_lit(), true);
            if (eq_f) emit_bool_cc_bridge(t, flit, eq_f->get_pos_lit(), false);
            return c;
        }

        // Pure arithmetic expression appearing inside EUF/Array/DT -> treat as base term & share with LinAr!
        if (t->sort()->is_numeric_sort() && is_pure_arith_app(t)) {
            CCTerm* c = cc_.create_base_term(t);
            SMTAffineTerm aff = SMTAffineTerm::from_term(t);
            register_arith_shared_terms(aff, source);
            linar_.add_shared_term(c, aff);
            return c;
        }

        // Zero-arg constant/symbol
        if (app->num_params() == 0) {
            if (fn->is_constructor()) {
                // 0-ary constructor must be created as CCAppTerm (never CCBaseTerm)!
                CCAppTerm* ca = cc_.create_app_term(t, fn, {});
                dt_.register_constructor(ca);
                return ca;
            }
            CCTerm* c = cc_.create_base_term(t);
            if (t->sort()->is_bool_sort()) {
                CCEquality* eq_t = cc_.create_equality(c, cc_.true_cc());
                CCEquality* eq_f = cc_.create_equality(c, cc_.false_cc());
                if (eq_t && eq_f) {
                    add_taut_clause({eq_t->get_pos_lit(), eq_f->get_pos_lit()}, source, t, "not+");
                    if (!engine_.is_proof_generation_enabled()) {
                        add_taut_clause({eq_t->get_neg_lit(), eq_f->get_neg_lit()}, source, t, "not+");
                    }
                }
            }
            if (t->sort()->is_numeric_sort()) {
                linar_.add_shared_term(c, SMTAffineTerm::from_term(t));
            }
            if (t->sort()->is_array_sort()) {
                arr_.register_array_term(c);
            }
            if (t->sort()->is_datatype_sort()) {
                dt_.register_dt_term(c);
            }
            if (strings_ && (t->sort()->real_sort()->is_string_sort() ||
                             t->sort()->real_sort()->is_reglan_sort())) {
                strings_->register_term(t, c);
            }
            return c;
        }

        // Compound application: recurse on args and keep flat_term consistent
        // with lifted arg terms (Bool-sorted select/predicate/tester apps are
        // not rewritten by lift_term_ites_and_aux).
        std::vector<CCTerm*> arg_ccs;
        arg_ccs.reserve(app->num_params());
        std::vector<Term*> arg_terms;
        arg_terms.reserve(app->num_params());
        bool args_changed = false;
        for (Term* p : app->parameters()) {
            CCTerm* ac = create_cc_term(p, source);
            arg_ccs.push_back(ac);
            arg_terms.push_back(ac->flat_term());
            if (ac->flat_term() != p) args_changed = true;
        }
        Term* flat = args_changed ? th_.term(fn, arg_terms) : t;
        if (args_changed) {
            if (CCTerm* existing = cc_.get_cc_term(flat)) return existing;
        }
        CCAppTerm* c = cc_.create_app_term(flat, fn, std::move(arg_ccs));

        if (!fn->is_uninterpreted() && name == smtlib::SELECT && app->num_params() == 2) arr_.register_select(c);
        else if (!fn->is_uninterpreted() && name == smtlib::STORE && app->num_params() == 3) arr_.register_store(c);
        else if (!fn->is_uninterpreted() && name == smtlib::DIFF && app->num_params() == 2) arr_.register_diff(c);
        else if (!fn->is_uninterpreted() && name == smtlib::CONST_SYM && app->num_params() == 1 && flat->sort()->is_array_sort()) arr_.register_const(c);
        else if (fn->is_constructor()) dt_.register_constructor(c);
        else if (fn->is_selector()) dt_.register_selector(c);
        else if (fn->is_tester() && !fn->indices().empty()) dt_.register_tester(c, fn->indices()[0]);

        if (flat->sort()->is_bool_sort()) {
            CCEquality* eq_t = cc_.create_equality(c, cc_.true_cc(), flat);
            CCEquality* eq_f = cc_.create_equality(c, cc_.false_cc());
            if (eq_t && eq_f) {
                add_taut_clause({eq_t->get_pos_lit(), eq_f->get_pos_lit()}, source, flat, "not+");
            }
            if (strings_ && eq_t && !fn->is_uninterpreted() &&
                strings::StringState::is_string_predicate_name(name) && flat->is_application()) {
                strings_->register_predicate(eq_t->get_pos_lit(), c, flat->as_app());
            }
        }
        if (flat->sort()->is_array_sort()) arr_.register_array_term(c);
        if (flat->sort()->is_datatype_sort()) dt_.register_dt_term(c);
        if (flat->sort()->is_numeric_sort()) {
            linar_.add_shared_term(c, SMTAffineTerm(flat));
        }
        if (strings_ && (flat->sort()->real_sort()->is_string_sort() ||
                         flat->sort()->real_sort()->is_reglan_sort() ||
                         (!fn->is_uninterpreted() &&
                          strings::StringState::is_string_or_regex_op_name(name)))) {
            strings_->register_term(flat, c);
        }
        return c;
    }

    CCTerm* c = cc_.create_base_term(t);
    if (t->sort()->is_numeric_sort()) {
        linar_.add_shared_term(c, SMTAffineTerm(t));
    }
    if (strings_ && (t->sort()->real_sort()->is_string_sort() ||
                     t->sort()->real_sort()->is_reglan_sort())) {
        strings_->register_term(t, c);
    }
    return c;
}

void Clausifier::register_arith_shared_terms(const SMTAffineTerm& aff, const SourceAnnotation* source) {
    for (const auto& e : aff.summands()) {
        Term* t = e.key;
        if (t->is_application() && (!is_pure_arith_app(t))) {
            CCTerm* c = create_cc_term(t, source);
            linar_.add_shared_term(c, SMTAffineTerm(t));
        }
    }
}

Literal Clausifier::encode_eq(Term* a, Term* b, const SourceAnnotation* source) {
    if (a == b) return true_lit_;
    a = lift_term_ites_and_aux(a, source);
    b = lift_term_ites_and_aux(b, source);
    if (a == b) return true_lit_;

    Sort* s = a->sort()->real_sort();
    // Bool equality handled by caller as iff (or proxy here); bridge CC terms (e.g. select on Bool arrays!)
    if (s->is_bool_sort()) {
        Literal la = get_literal(a, true, true, source);
        Literal lb = get_literal(b, true, true, source);
        Term* eq_t = th_.mk_eq(a, b);
        Literal p = get_or_create_proxy(eq_t);
        if (engine_.is_proof_generation_enabled()) {
            Term* na = mk_raw_not(a);
            Term* nb = mk_raw_not(b);
            Term* neq = mk_raw_not(eq_t);
            Term* r1[3] = {neq, na, b};
            Term* r2[3] = {neq, a, nb};
            Term* r3[3] = {eq_t, a, b};
            Term* r4[3] = {eq_t, na, nb};
            add_taut_clause({p.negate(), la.negate(), lb}, source, eq_t, "=-1",
                            mk_res_axiom(ResoluteRule::IFF_MINUS1, {neq, na, b}), r1);
            add_taut_clause({p.negate(), la, lb.negate()}, source, eq_t, "=-2",
                            mk_res_axiom(ResoluteRule::IFF_MINUS2, {neq, a, nb}), r2);
            add_taut_clause({p, la, lb}, source, eq_t, "=+1",
                            mk_res_axiom(ResoluteRule::IFF_PLUS2, {eq_t, a, b}), r3);
            add_taut_clause({p, la.negate(), lb.negate()}, source, eq_t, "=+2",
                            mk_res_axiom(ResoluteRule::IFF_PLUS1, {eq_t, na, nb}), r4);
        } else {
            add_taut_clause({p.negate(), la.negate(), lb}, source, eq_t, "=-1");
            add_taut_clause({p.negate(), la, lb.negate()}, source, eq_t, "=-2");
            add_taut_clause({p, la, lb}, source, eq_t, "=+1");
            add_taut_clause({p, la.negate(), lb.negate()}, source, eq_t, "=+2");
        }
        // If either side is a non-nullary select/uninterpreted bool app, also bridge to CCEquality
        auto is_compound_cc_bool = [](Term* u) noexcept {
            return u->is_application() && u->as_app()->num_params() > 0 &&
                   (u->as_app()->function()->name() == smtlib::SELECT ||
                    u->as_app()->function()->is_uninterpreted());
        };
        if (is_compound_cc_bool(a) || is_compound_cc_bool(b)) {
            CCTerm* ca = create_cc_term(a, source);
            CCTerm* cb = create_cc_term(b, source);
            CCEquality* ceq = cc_.create_equality(ca, cb, th_.mk_eq(ca->flat_term(), cb->flat_term()));
            if (ceq) {
                add_taut_clause({p.negate(), ceq->get_pos_lit()}, source, eq_t, "not+");
                add_taut_clause({p, ceq->get_neg_lit()}, source, eq_t, "not+");
            }
        }
        return p;
    }

    // Numeric equality (Int / Real)
    if (s->is_numeric_sort()) {
        SMTAffineTerm diff = SMTAffineTerm::from_term(a);
        diff.add(Rational::mone(), SMTAffineTerm::from_term(b));
        if (diff.is_constant()) {
            return make_bool_const(diff.constant().is_zero());
        }
        bool is_int = s->is_int_sort();
        // Check if equation is of the form x = const where x is Int and const is non-integral
        if (is_int) {
            SMTAffineTerm norm = diff;
            Rational g = norm.gcd_coeffs();
            if (!g.is_zero() && norm.is_integral() && !norm.constant().div(g).is_integral()) {
                return false_lit_;
            }
        }
        register_arith_shared_terms(diff, source);
        Term* eq_t = th_.mk_eq(a, b);
        LAEquality* leq = linar_.create_equality(diff, is_int, eq_t);
        if (!leq) return true_lit_;

        // If either side contains EUF/array/dt terms or is already in CC, also bridge to CCEquality!
        bool need_cc = (a->is_application() && !is_pure_arith_app(a)) ||
                       (b->is_application() && !is_pure_arith_app(b)) ||
                       cc_.get_cc_term(a) != nullptr || cc_.get_cc_term(b) != nullptr;
        if (need_cc) {
            CCTerm* ca = create_cc_term(a, source);
            CCTerm* cb = create_cc_term(b, source);
            CCEquality* ceq = cc_.create_equality(ca, cb, th_.mk_eq(ca->flat_term(), cb->flat_term()));
            if (ceq) {
                auto* ann = engine_.own_annotation<TautologyAnnotation>("EQ");
                engine_.add_formula_clause({ceq->get_neg_lit(), leq->get_pos_lit()}, ann);
                engine_.add_formula_clause({ceq->get_pos_lit(), leq->get_neg_lit()}, ann);
                return ceq->get_pos_lit();
            }
        }
        return leq->get_pos_lit();
    }

    // String constant fast-path inequality
    if (s->is_string_sort() && !engine_.is_proof_generation_enabled() &&
        a->is_constant() && b->is_constant() &&
        a->as_const()->is_string() && b->as_const()->is_string()) {
        return make_bool_const(a->as_const()->raw_string() == b->as_const()->raw_string());
    }

    // EUF / Array / Datatype / String equality
    CCTerm* ca = create_cc_term(a, source);
    CCTerm* cb = create_cc_term(b, source);
    if (ca == cb) return true_lit_;
    Term* eq_t = th_.mk_eq(ca->flat_term(), cb->flat_term());
    CCEquality* ceq = cc_.create_equality(ca, cb, eq_t);
    return ceq ? ceq->get_pos_lit() : true_lit_;
}

Literal Clausifier::encode_ineq(std::string_view cmp, Term* a, Term* b, const SourceAnnotation* source) {
    a = lift_term_ites_and_aux(a, source);
    b = lift_term_ites_and_aux(b, source);
    SMTAffineTerm diff;
    bool strict = false;
    if (cmp == smtlib::LEQ) {
        diff = SMTAffineTerm::from_term(a);
        diff.add(Rational::mone(), SMTAffineTerm::from_term(b));
        strict = false;
    } else if (cmp == smtlib::LT) {
        diff = SMTAffineTerm::from_term(a);
        diff.add(Rational::mone(), SMTAffineTerm::from_term(b));
        strict = true;
    } else if (cmp == smtlib::GEQ) {
        diff = SMTAffineTerm::from_term(b);
        diff.add(Rational::mone(), SMTAffineTerm::from_term(a));
        strict = false;
    } else if (cmp == smtlib::GT) {
        diff = SMTAffineTerm::from_term(b);
        diff.add(Rational::mone(), SMTAffineTerm::from_term(a));
        strict = true;
    }
    if (diff.is_constant()) {
        int s = diff.constant().signum();
        return make_bool_const(strict ? (s < 0) : (s <= 0));
    }
    bool is_int = a->sort()->is_int_sort() && b->sort()->is_int_sort();
    register_arith_shared_terms(diff, source);
    Sort* s = is_int ? th_.int_sort() : th_.real_sort();
    Sort* s2[2] = {s, s};
    Term* orig = th_.term(th_.get_function(cmp, s2), a, b);
    Literal lit = linar_.create_bound_lit(diff, strict, is_int, orig);
    return lit.is_null() ? true_lit_ : lit;
}

Literal Clausifier::encode_pb(Term* f, const SourceAnnotation* source) {
    auto* app = f->as_app();
    std::vector<pb::NormalizedPbLe> ineqs;
    if (!pb::normalize_pb_to_le(app->function()->name(), app->function()->indices(), app->parameters(), ineqs)) {
        throw SMTLIBException("Invalid pseudo-Boolean constraint signature");
    }

    auto mk_aux = [&]() -> Literal {
        std::string nm = "@pb_aux." + std::to_string(aux_ctr_++);
        Term* t = th_.term(th_.get_or_create_fresh_aux_fun(nm, {}, th_.bool_sort()));
        return engine_.create_bool_var(t)->get_pos_lit();
    };
    auto emit_and = [&](Literal a, Literal b) -> Literal {
        if (a == false_lit_ || b == false_lit_) return false_lit_;
        if (a == true_lit_) return b;
        if (b == true_lit_) return a;
        if (a == b) return a;
        if (a == b.negate()) return false_lit_;
        Literal p = mk_aux();
        add_clause({p.negate(), a}, source, f);
        add_clause({p.negate(), b}, source, f);
        add_clause({p, a.negate(), b.negate()}, source, f);
        return p;
    };
    auto emit_or = [&](Literal a, Literal b) -> Literal {
        return emit_and(a.negate(), b.negate()).negate();
    };
    auto emit_xor = [&](Literal a, Literal b) -> Literal {
        if (a == false_lit_) return b;
        if (b == false_lit_) return a;
        if (a == true_lit_) return b.negate();
        if (b == true_lit_) return a.negate();
        if (a == b) return false_lit_;
        if (a == b.negate()) return true_lit_;
        Literal p = mk_aux();
        add_clause({p.negate(), a.negate(), b.negate()}, source, f);
        add_clause({p.negate(), a, b}, source, f);
        add_clause({p, a.negate(), b}, source, f);
        add_clause({p, a, b.negate()}, source, f);
        return p;
    };

    // Exact capped balanced binary-tree Totalizer returning outputs[0..cap-1]
    // where outputs[s-1] <=> (sum >= s).
    std::function<std::vector<Literal>(const std::vector<Literal>&, size_t, size_t, size_t)>
        build_tot = [&](const std::vector<Literal>& xs, size_t lo, size_t hi, size_t cap)
        -> std::vector<Literal> {
            const size_t n = hi - lo;
            if (n == 0 || cap == 0) return {};
            if (n == 1) return {xs[lo]};
            size_t mid = lo + n / 2;
            auto L = build_tot(xs, lo, mid, cap);
            auto R = build_tot(xs, mid, hi, cap);
            size_t nl = L.size(), nr = R.size();
            size_t out_len = std::min(nl + nr, cap);
            std::vector<Literal> out;
            out.reserve(out_len);
            for (size_t i = 0; i < out_len; ++i) out.push_back(mk_aux());
            // Forward: L(a) & R(b) => out(a + b) (1-indexed counts)
            for (size_t a = 0; a <= nl; ++a) {
                for (size_t b = 0; b <= nr; ++b) {
                    size_t s = a + b;
                    if (s == 0 || s > out_len) continue;
                    if (a == 0) add_clause({R[b - 1].negate(), out[s - 1]}, source, f);
                    else if (b == 0) add_clause({L[a - 1].negate(), out[s - 1]}, source, f);
                    else add_clause({L[a - 1].negate(), R[b - 1].negate(), out[s - 1]}, source, f);
                }
            }
            // Reverse: out(a + b + 1) => L(a + 1) | R(b + 1)
            for (size_t a = 0; a <= nl; ++a) {
                for (size_t b = 0; b <= nr; ++b) {
                    size_t s = a + b + 1;
                    if (s > out_len) continue;
                    if (a == nl && b < nr) add_clause({R[b], out[s - 1].negate()}, source, f);
                    else if (b == nr && a < nl) add_clause({L[a], out[s - 1].negate()}, source, f);
                    else if (a < nl && b < nr) add_clause({L[a], R[b], out[s - 1].negate()}, source, f);
                }
            }
            return out;
        };

    auto encode_le = [&](const pb::NormalizedPbLe& le) -> Literal {
        if (le.rhs.is_negative()) return false_lit_;
        if (le.total_weight <= le.rhs) return true_lit_;

        std::vector<Literal> lits;
        lits.reserve(le.lits.size());
        for (const auto& [t, neg] : le.lits) {
            Literal l = get_literal(t, true, true, source);
            lits.push_back(neg ? l.negate() : l);
        }

        if (le.unit_weights) {
            size_t n = lits.size();
            size_t k = static_cast<size_t>(le.rhs.to_u64());
            if (k == 0) {
                Literal acc = true_lit_;
                for (Literal l : lits) acc = emit_and(acc, l.negate());
                return acc;
            }
            if (k == n - 1) {
                Literal acc = false_lit_;
                for (Literal l : lits) acc = emit_or(acc, l.negate());
                return acc;
            }
            if (k <= n / 2) {
                auto out = build_tot(lits, 0, n, k + 1);
                return out[k].negate();
            }
            std::vector<Literal> neg_lits;
            neg_lits.reserve(n);
            for (Literal l : lits) neg_lits.push_back(l.negate());
            size_t need = n - k;
            auto out = build_tot(neg_lits, 0, n, need);
            return out[need - 1];
        }

        // General weighted PB: exact binary ripple-carry adder + constant comparator.
        std::vector<Literal> acc;
        for (size_t i = 0; i < lits.size(); ++i) {
            Literal li = lits[i];
            const BigInt& w = le.weights[i];
            size_t wbits = w.bit_length();
            Literal carry = false_lit_;
            size_t b = 0;
            while (b < wbits || carry != false_lit_) {
                Literal wb = (b < wbits && w.test_bit(b)) ? li : false_lit_;
                Literal ab = (b < acc.size()) ? acc[b] : false_lit_;
                Literal s1 = emit_xor(ab, wb);
                Literal sum = emit_xor(s1, carry);
                Literal next_c = emit_or(emit_and(ab, wb), emit_and(carry, s1));
                if (b < acc.size()) acc[b] = sum;
                else acc.push_back(sum);
                carry = next_c;
                ++b;
            }
        }
        size_t cmp_bits = std::max(acc.size(), le.rhs.bit_length());
        Literal le_lit = true_lit_;
        for (size_t b = 0; b < cmp_bits; ++b) {
            Literal ab = (b < acc.size()) ? acc[b] : false_lit_;
            if (le.rhs.test_bit(b)) le_lit = emit_or(ab.negate(), le_lit);
            else le_lit = emit_and(ab.negate(), le_lit);
        }
        return le_lit;
    };

    Literal res = true_lit_;
    for (const auto& ineq : ineqs) {
        res = emit_and(res, encode_le(ineq));
    }
    return res;
}

Literal Clausifier::encode_divisible(const std::string& k_str, Term* a, const SourceAnnotation* source) {
    a = lift_term_ites_and_aux(a, source);
    BigInt k(k_str);
    if (k.is_zero()) {
        return encode_eq(a, th_.numeral(0, th_.int_sort()), source);
    }
    if (k.is_one()) return true_lit_;
    // (exists ((q Int)) (= a (* k q))) -> use a = k * (a div k)
    Sort* i2[2] = {th_.int_sort(), th_.int_sort()};
    Term* k_term = th_.numeral(k, th_.int_sort());
    Term* mod_t = th_.term(th_.get_function(smtlib::MOD, i2), a, k_term);
    Literal lit = encode_eq(mod_t, th_.numeral(0, th_.int_sort()), source);

    // Emit sound number-theoretic divisibility axioms among atoms sharing `a`:
    //   k1 | a => k2 | a          when k2 | k1
    //   k1 | a && k2 | a => k3 | a when lcm(k1, k2) == k3
    auto& prev = div_atoms_[a];
    BigInt ak = k.abs();
    auto* div_ann = engine_.own_annotation<TautologyAnnotation>("divisibleLCM");
    for (size_t i = 0; i < prev.size(); ++i) {
        const auto& [k1, l1] = prev[i];
        if (k1 == ak) continue;
        BigInt lcm1 = BigInt::lcm(k1, ak);
        if (lcm1 == k1) {
            engine_.add_formula_clause({l1.negate(), lit}, div_ann);
        } else if (lcm1 == ak) {
            engine_.add_formula_clause({lit.negate(), l1}, div_ann);
        } else {
            for (size_t j = 0; j < prev.size(); ++j) {
                if (prev[j].first == lcm1) {
                    engine_.add_formula_clause({l1.negate(), lit.negate(), prev[j].second}, div_ann);
                }
            }
        }
    }
    for (size_t i = 0; i < prev.size(); ++i) {
        for (size_t j = i + 1; j < prev.size(); ++j) {
            if (BigInt::lcm(prev[i].first, prev[j].first) == ak) {
                engine_.add_formula_clause({prev[i].second.negate(), prev[j].second.negate(), lit}, div_ann);
            }
        }
    }
    prev.emplace_back(ak, lit);
    div_order_.push_back({a, ak, lit});
    return lit;
}

Literal Clausifier::encode_is_tester(Term* app_t, const SourceAnnotation* source) {
    CCTerm* c = create_cc_term(app_t, source);
    CCEquality* eq = cc_.create_equality(c, cc_.true_cc());
    return eq ? eq->get_pos_lit() : true_lit_;
}

Literal Clausifier::encode_predicate_app(Term* app_t, const SourceAnnotation* source) {
    CCTerm* c = create_cc_term(app_t, source);
    CCEquality* eq = cc_.create_equality(c, cc_.true_cc(), c->flat_term());
    if (strings_ && eq && c->is_app() && c->flat_term() && c->flat_term()->is_application()) {
        auto* fa = c->flat_term()->as_app();
        if (!fa->function()->is_uninterpreted() &&
            strings::StringState::is_string_predicate_name(fa->function()->name())) {
            strings_->register_predicate(eq->get_pos_lit(), c->as_app(), fa);
        }
    }
    return eq ? eq->get_pos_lit() : true_lit_;
}

Literal Clausifier::get_or_create_proxy(Term* f) {
    if (auto it = lit_cache_.find(f); it != lit_cache_.end()) return it->second;
    BooleanVarAtom* v = engine_.create_bool_var(f);
    Literal lit = v->get_pos_lit();
    lit_cache_[f] = lit;
    lit_cache_order_.push_back(f);
    return lit;
}

Term* Clausifier::skolemize(QuantifiedFormula* q, bool positive, const SourceAnnotation* /*source*/) {
    // Exists in positive position or Forall in negative position => Skolem constants!
    std::unordered_map<TermVariable*, Term*> subst;
    for (TermVariable* v : q->variables()) {
        std::string sname = "@skolem." + std::to_string(skolem_ctr_++);
        FunctionSymbol* sk = th_.get_or_create_fresh_aux_fun(sname, {}, v->sort());
        subst[v] = th_.term(sk);
    }
    Term* body = substitute_term(th_, q->subformula(), subst);
    return positive ? body : (engine_.is_proof_generation_enabled() ? mk_raw_not(body) : th_.mk_not(body));
}

void Clausifier::define_proxy(Literal p, Term* f, bool need_pos, bool need_neg,
                              const SourceAnnotation* source) {
    uint8_t& flags = def_flags_[f];
    bool do_pos = need_pos && ((flags & 1u) == 0);
    bool do_neg = need_neg && ((flags & 2u) == 0);
    if (!do_pos && !do_neg) return;
    def_flags_undo_.emplace_back(f, flags);
    if (do_pos) flags |= 1u;
    if (do_neg) flags |= 2u;

    auto* app = f->as_app();
    if (app->function()->is_uninterpreted() && !app->function()->is_tester()) {
        return;
    }
    std::string_view name = app->function()->name();
    auto ps = app->parameters();

    const bool want_pf = engine_.is_proof_generation_enabled();
    if (name == smtlib::AND) {
        std::vector<Literal> sub_lits;
        for (Term* sub : ps) sub_lits.push_back(get_literal(sub, do_pos, do_neg, source));
        if (do_pos) {
            for (size_t i = 0; i < sub_lits.size(); ++i) {
                if (want_pf) {
                    Term* r2[2] = {mk_raw_not(f), ps[i]};
                    add_taut_clause({p.negate(), sub_lits[i]}, source, f, "and-",
                                    mk_res_axiom(ResoluteRule::AND_MINUS, {r2[0], r2[1]}), r2);
                } else {
                    add_taut_clause({p.negate(), sub_lits[i]}, source, f, "and-");
                }
            }
        }
        if (do_neg) {
            std::vector<Literal> cl{p};
            std::vector<Term*> raw;
            if (want_pf) { raw.reserve(ps.size() + 1); raw.push_back(f); }
            for (size_t i = 0; i < sub_lits.size(); ++i) {
                cl.push_back(sub_lits[i].negate());
                if (want_pf) raw.push_back(mk_raw_not(ps[i]));
            }
            Term* ax = want_pf ? mk_res_axiom(ResoluteRule::AND_PLUS, raw) : nullptr;
            add_taut_clause(std::move(cl), source, f, "and+", ax, raw);
        }
    } else if (name == smtlib::OR) {
        std::vector<Literal> sub_lits;
        for (Term* sub : ps) sub_lits.push_back(get_literal(sub, do_pos, do_neg, source));
        if (do_pos) {
            std::vector<Literal> cl{p.negate()};
            std::vector<Term*> raw;
            if (want_pf) { raw.reserve(ps.size() + 1); raw.push_back(mk_raw_not(f)); }
            for (size_t i = 0; i < sub_lits.size(); ++i) {
                cl.push_back(sub_lits[i]);
                if (want_pf) raw.push_back(ps[i]);
            }
            Term* ax = want_pf ? mk_res_axiom(ResoluteRule::OR_MINUS, raw) : nullptr;
            add_taut_clause(std::move(cl), source, f, "or-", ax, raw);
        }
        if (do_neg) {
            for (size_t i = 0; i < sub_lits.size(); ++i) {
                if (want_pf) {
                    Term* r2[2] = {f, mk_raw_not(ps[i])};
                    add_taut_clause({p, sub_lits[i].negate()}, source, f, "or+",
                                    mk_res_axiom(ResoluteRule::OR_PLUS, {r2[0], r2[1]}), r2);
                } else {
                    add_taut_clause({p, sub_lits[i].negate()}, source, f, "or+");
                }
            }
        }
    } else if (name == smtlib::IMPLIES && ps.size() >= 2) {
        // Right-associative: (=> a1 a2 ... an) = (or (not a1) ... (not a_{n-1}) an)
        std::vector<Literal> sub_lits;
        std::vector<Term*> raw_subs;
        if (want_pf) raw_subs.reserve(ps.size());
        for (size_t i = 0; i + 1 < ps.size(); ++i) {
            sub_lits.push_back(get_literal(ps[i], do_neg, do_pos, source).negate());
            if (want_pf) raw_subs.push_back(mk_raw_not(ps[i]));
        }
        sub_lits.push_back(get_literal(ps.back(), do_pos, do_neg, source));
        if (want_pf) raw_subs.push_back(ps.back());
        if (do_pos) {
            std::vector<Literal> cl{p.negate()};
            std::vector<Term*> raw;
            if (want_pf) { raw.reserve(raw_subs.size() + 1); raw.push_back(mk_raw_not(f)); }
            for (size_t i = 0; i < sub_lits.size(); ++i) {
                cl.push_back(sub_lits[i]);
                if (want_pf) raw.push_back(raw_subs[i]);
            }
            Term* ax = want_pf ? mk_res_axiom(ResoluteRule::IMP_MINUS, raw) : nullptr;
            add_taut_clause(std::move(cl), source, f, "=>-", ax, raw);
        }
        if (do_neg) {
            for (size_t i = 0; i < sub_lits.size(); ++i) {
                if (want_pf) {
                    Term* opp = (i + 1 < ps.size()) ? ps[i] : mk_raw_not(ps.back());
                    Term* r2[2] = {f, opp};
                    add_taut_clause({p, sub_lits[i].negate()}, source, f, "=>+",
                                    mk_res_axiom(ResoluteRule::IMP_PLUS, {r2[0], r2[1]}), r2);
                } else {
                    add_taut_clause({p, sub_lits[i].negate()}, source, f, "=>+");
                }
            }
        }
    } else if (name == smtlib::XOR && !ps.empty()) {
        Literal acc = get_literal(ps[0], true, true, source);
        Term* acc_term = ps[0];
        for (size_t i = 1; i < ps.size(); ++i) {
            Literal b = get_literal(ps[i], true, true, source);
            bool is_last = (i + 1 == ps.size());
            Term* next_term = is_last ? f : th_.mk_xor(acc_term, ps[i]);
            Literal cur = is_last ? p : get_or_create_proxy(next_term);
            bool emit_pos = is_last ? do_pos : true;
            bool emit_neg = is_last ? do_neg : true;
            if (!is_last) {
                uint8_t& cf = def_flags_[next_term];
                emit_pos = (cf & 1u) == 0;
                emit_neg = (cf & 2u) == 0;
                if (emit_pos || emit_neg) {
                    def_flags_undo_.emplace_back(next_term, cf);
                    cf |= 3u;
                }
            }
            if (emit_pos) {
                if (want_pf) {
                    Term* nc = mk_raw_not(next_term);
                    Term* na = mk_raw_not(acc_term);
                    Term* nb = mk_raw_not(ps[i]);
                    Term* r1[3] = {nc, na, nb};
                    Term* r2[3] = {nc, acc_term, ps[i]};
                    add_taut_clause({cur.negate(), acc.negate(), b.negate()}, source, f, "xor-",
                                    mk_res_axiom(ResoluteRule::XOR_MINUS, {r1[0], r1[1], r1[2]}), r1);
                    add_taut_clause({cur.negate(), acc, b}, source, f, "xor-",
                                    mk_res_axiom(ResoluteRule::XOR_MINUS, {r2[0], r2[1], r2[2]}), r2);
                } else {
                    add_taut_clause({cur.negate(), acc.negate(), b.negate()}, source, f, "xor-");
                    add_taut_clause({cur.negate(), acc, b}, source, f, "xor-");
                }
            }
            if (emit_neg) {
                if (want_pf) {
                    Term* na = mk_raw_not(acc_term);
                    Term* nb = mk_raw_not(ps[i]);
                    Term* r1[3] = {next_term, na, ps[i]};
                    Term* r2[3] = {next_term, acc_term, nb};
                    add_taut_clause({cur, acc.negate(), b}, source, f, "xor+",
                                    mk_res_axiom(ResoluteRule::XOR_PLUS, {r1[0], r1[1], r1[2]}), r1);
                    add_taut_clause({cur, acc, b.negate()}, source, f, "xor+",
                                    mk_res_axiom(ResoluteRule::XOR_PLUS, {r2[0], r2[1], r2[2]}), r2);
                } else {
                    add_taut_clause({cur, acc.negate(), b}, source, f, "xor+");
                    add_taut_clause({cur, acc, b.negate()}, source, f, "xor+");
                }
            }
            acc = cur;
            acc_term = next_term;
        }
    } else if (name == smtlib::ITE && ps.size() == 3) {
        Literal c = get_literal(ps[0], true, true, source);
        Literal t = get_literal(ps[1], do_pos, do_neg, source);
        Literal e = get_literal(ps[2], do_pos, do_neg, source);
        if (do_pos) {
            if (want_pf) {
                Term* nf = mk_raw_not(f);
                Term* nc = mk_raw_not(ps[0]);
                Term* r1[3] = {nf, nc, ps[1]};
                Term* r2[3] = {nf, ps[0], ps[2]};
                add_taut_clause({p.negate(), c.negate(), t}, source, f, "ite1",
                                mk_res_axiom(ResoluteRule::ITE1, {r1[0], r1[1], r1[2]}), r1);
                add_taut_clause({p.negate(), c, e}, source, f, "ite2",
                                mk_res_axiom(ResoluteRule::ITE2, {r2[0], r2[1], r2[2]}), r2);
            } else {
                add_taut_clause({p.negate(), c.negate(), t}, source, f, "ite1");
                add_taut_clause({p.negate(), c, e}, source, f, "ite2");
            }
        }
        if (do_neg) {
            if (want_pf) {
                Term* nc = mk_raw_not(ps[0]);
                Term* nt = mk_raw_not(ps[1]);
                Term* ne = mk_raw_not(ps[2]);
                Term* r1[3] = {f, nc, nt};
                Term* r2[3] = {f, ps[0], ne};
                add_taut_clause({p, c.negate(), t.negate()}, source, f, "ite1",
                                mk_res_axiom(ResoluteRule::ITE1, {r1[0], r1[1], r1[2]}), r1);
                add_taut_clause({p, c, e.negate()}, source, f, "ite2",
                                mk_res_axiom(ResoluteRule::ITE2, {r2[0], r2[1], r2[2]}), r2);
            } else {
                add_taut_clause({p, c.negate(), t.negate()}, source, f, "ite1");
                add_taut_clause({p, c, e.negate()}, source, f, "ite2");
            }
        }
    } else if (name == smtlib::EQUALS && ps.size() >= 2) {
        std::vector<Literal> eq_lits;
        for (size_t i = 0; i + 1 < ps.size(); ++i) {
            eq_lits.push_back(encode_eq(ps[i], ps[i + 1], source));
        }
        if (do_pos) {
            for (size_t i = 0; i < eq_lits.size(); ++i) {
                if (want_pf) {
                    Term* eq_i = mk_raw_eq(ps[i], ps[i + 1]);
                    Term* r2[2] = {mk_raw_not(f), eq_i};
                    add_taut_clause({p.negate(), eq_lits[i]}, source, f, "=-",
                                    mk_res_axiom(ResoluteRule::EQ_MINUS, {r2[0], r2[1]}), r2);
                } else {
                    add_taut_clause({p.negate(), eq_lits[i]}, source, f, "=-");
                }
            }
        }
        if (do_neg) {
            std::vector<Literal> cl{p};
            std::vector<Term*> raw;
            if (want_pf) { raw.reserve(eq_lits.size() + 1); raw.push_back(f); }
            for (size_t i = 0; i < eq_lits.size(); ++i) {
                cl.push_back(eq_lits[i].negate());
                if (want_pf) raw.push_back(mk_raw_not(mk_raw_eq(ps[i], ps[i + 1])));
            }
            Term* ax = want_pf ? mk_res_axiom(ResoluteRule::EQ_PLUS, raw) : nullptr;
            add_taut_clause(std::move(cl), source, f, "=+", ax, raw);
        }
    } else if (name == smtlib::DISTINCT && ps.size() >= 2) {
        std::vector<Literal> neq_lits;
        std::vector<Term*> eq_terms;
        for (size_t i = 0; i < ps.size(); ++i) {
            for (size_t j = i + 1; j < ps.size(); ++j) {
                neq_lits.push_back(encode_eq(ps[i], ps[j], source).negate());
                if (want_pf) eq_terms.push_back(mk_raw_eq(ps[i], ps[j]));
            }
        }
        if (do_pos) {
            for (size_t k = 0; k < neq_lits.size(); ++k) {
                if (want_pf) {
                    Term* r2[2] = {mk_raw_not(f), mk_raw_not(eq_terms[k])};
                    add_taut_clause({p.negate(), neq_lits[k]}, source, f, "distinct-",
                                    mk_res_axiom(ResoluteRule::DISTINCT_MINUS, {r2[0], r2[1]}), r2);
                } else {
                    add_taut_clause({p.negate(), neq_lits[k]}, source, f, "distinct-");
                }
            }
        }
        if (do_neg) {
            std::vector<Literal> cl{p};
            std::vector<Term*> raw;
            if (want_pf) { raw.reserve(neq_lits.size() + 1); raw.push_back(f); }
            for (size_t k = 0; k < neq_lits.size(); ++k) {
                cl.push_back(neq_lits[k].negate());
                if (want_pf) raw.push_back(eq_terms[k]);
            }
            Term* ax = want_pf ? mk_res_axiom(ResoluteRule::DISTINCT_PLUS, raw) : nullptr;
            add_taut_clause(std::move(cl), source, f, "distinct+", ax, raw);
        }
    } else if ((name == smtlib::LEQ || name == smtlib::LT || name == smtlib::GEQ || name == smtlib::GT) && ps.size() > 2) {
        std::vector<Literal> cmp_lits;
        std::vector<Term*> cmp_terms;
        if (want_pf) cmp_terms.reserve(ps.size() - 1);
        for (size_t i = 0; i + 1 < ps.size(); ++i) {
            cmp_lits.push_back(encode_ineq(name, ps[i], ps[i + 1], source));
            if (want_pf) cmp_terms.push_back(th_.term(app->function(), ps[i], ps[i + 1]));
        }
        Term* conj = want_pf ? th_.term(th_.and_fun(), cmp_terms) : nullptr;
        Term* exp_pf = want_pf ? mk_res_axiom(ResoluteRule::EXPAND, {mk_raw_eq(f, conj)}) : nullptr;
        if (do_pos) {
            for (size_t i = 0; i < cmp_lits.size(); ++i) {
                if (want_pf) {
                    Term* eq_fc = mk_raw_eq(f, conj);
                    Term* iff_ax = mk_res_axiom(ResoluteRule::IFF_MINUS1,
                                                {mk_raw_not(eq_fc), mk_raw_not(f), conj});
                    Term* f_imp_c = mk_res_step(eq_fc, exp_pf, iff_ax);
                    Term* and_ax = mk_res_axiom(ResoluteRule::AND_MINUS,
                                                {mk_raw_not(conj), cmp_terms[i]});
                    Term* pf_i = mk_res_step(conj, f_imp_c, and_ax);
                    Term* r2[2] = {mk_raw_not(f), cmp_terms[i]};
                    add_taut_clause({p.negate(), cmp_lits[i]}, source, f, "and-", pf_i, r2);
                } else {
                    add_clause({p.negate(), cmp_lits[i]}, source, f);
                }
            }
        }
        if (do_neg) {
            std::vector<Literal> cl{p};
            std::vector<Term*> raw;
            if (want_pf) { raw.reserve(cmp_lits.size() + 1); raw.push_back(f); }
            for (size_t i = 0; i < cmp_lits.size(); ++i) {
                cl.push_back(cmp_lits[i].negate());
                if (want_pf) raw.push_back(mk_raw_not(cmp_terms[i]));
            }
            if (want_pf) {
                Term* eq_fc = mk_raw_eq(f, conj);
                Term* iff_ax = mk_res_axiom(ResoluteRule::IFF_MINUS2,
                                            {mk_raw_not(eq_fc), f, mk_raw_not(conj)});
                Term* c_imp_f = mk_res_step(eq_fc, exp_pf, iff_ax);
                std::vector<Term*> ax_lits{conj};
                for (size_t i = 1; i < raw.size(); ++i) ax_lits.push_back(raw[i]);
                Term* and_ax = mk_res_axiom(ResoluteRule::AND_PLUS, ax_lits);
                Term* pf_neg = mk_res_step(conj, and_ax, c_imp_f);
                add_taut_clause(std::move(cl), source, f, "and+", pf_neg, raw);
            } else {
                add_clause(std::move(cl), source, f);
            }
        }
    }
}

Literal Clausifier::get_literal(Term* f, bool need_pos, bool need_neg, const SourceAnnotation* source) {
    if (f == th_.true_term()) return true_lit_;
    if (f == th_.false_term()) return false_lit_;

    if (f->is_quantified()) {
        auto* q = f->as_quant();
        // Drop vacuous quantifiers (no bound variable appears free in body; SMT-LIB sorts are nonempty)
        auto fvs = q->subformula()->free_vars();
        std::vector<TermVariable*> used;
        for (TermVariable* bv : q->variables()) {
            for (TermVariable* fv : fvs) {
                if (bv == fv) { used.push_back(bv); break; }
            }
        }
        if (used.empty()) {
            if (!engine_.is_proof_generation_enabled()) {
                return get_literal(q->subformula(), need_pos, need_neg, source);
            }
            Literal p = get_or_create_proxy(f);
            if (lit_cache_.find(f) == lit_cache_.end()) {
                lit_cache_[f] = p;
                lit_cache_order_.push_back(f);
            }
            uint8_t& flags = def_flags_[f];
            bool do_pos = need_pos && !(flags & 1u);
            bool do_neg = need_neg && !(flags & 2u);
            if (do_pos || do_neg) {
                def_flags_undo_.emplace_back(f, flags);
                if (do_pos) flags |= 1u;
                if (do_neg) flags |= 2u;
                Term* body = q->subformula();
                Literal sub_lit = get_literal(body, do_pos, do_neg, source);
                ProofTracker pt(th_, true);
                if (do_pos) {
                    ResoluteRule r = q->is_forall() ? ResoluteRule::FORALL_MINUS : ResoluteRule::EXISTS_MINUS;
                    Term* r2[2] = {mk_raw_not(f), body};
                    add_clause({p.negate(), sub_lit}, source, f, pt.axiom(r, r2), r2);
                }
                if (do_neg) {
                    ResoluteRule r = q->is_forall() ? ResoluteRule::FORALL_PLUS : ResoluteRule::EXISTS_PLUS;
                    Term* r2[2] = {f, mk_raw_not(body)};
                    add_clause({p, sub_lit.negate()}, source, f, pt.axiom(r, r2), r2);
                }
            }
            return p;
        }
        saw_incomplete_ = true; // mark unless quantifier theory solves completely
        if (th_.logic().is_bit_vector() && term_has_bv_local(f)) saw_nonquant_incomplete_ = true;
        Literal p = get_or_create_proxy(f);
        if (lit_cache_.find(f) == lit_cache_.end()) {
            lit_cache_[f] = p;
            lit_cache_order_.push_back(f);
        }
        uint8_t& flags = def_flags_[f];
        bool do_pos = need_pos && !(flags & 1u);
        bool do_neg = need_neg && !(flags & 2u);
        if (do_pos || do_neg) {
            def_flags_undo_.emplace_back(f, flags);
            if (do_pos) flags |= 1u;
            if (do_neg) flags |= 2u;
        }
        if (quant_) {
            std::vector<std::vector<Term*>> pats;
            if (pattern_map_) {
                if (auto pit = pattern_map_->find(f); pit != pattern_map_->end()) pats = pit->second;
            }
            if (do_pos && q->is_forall()) {
                quant_->register_quantified(p, q, true, pats, source);
            } else if (do_pos && q->is_exists()) {
                Term* sk = skolemize(q, true, source);
                if (engine_.is_proof_generation_enabled()) {
                    ProofTracker pt(th_, true);
                    Term* r2[2] = {mk_raw_not(f), sk};
                    Term* sk_pf = pt.axiom(ResoluteRule::EXISTS_MINUS, std::span<Term* const>(r2, 2));
                    add_clause({p.negate(), get_literal(sk, true, false, source)}, source, f, sk_pf, r2);
                } else {
                    add_clause({p.negate(), get_literal(sk, true, false, source)}, source, f);
                }
            }
            if (do_neg && q->is_exists()) {
                quant_->register_quantified(p.negate(), q, false, pats, source);
            } else if (do_neg && q->is_forall()) {
                Term* sk = skolemize(q, false, source);
                if (engine_.is_proof_generation_enabled()) {
                    ProofTracker pt(th_, true);
                    Term* r2[2] = {f, sk};
                    Term* sk_pf = pt.axiom(ResoluteRule::FORALL_PLUS, std::span<Term* const>(r2, 2));
                    add_clause({p, get_literal(sk, true, false, source)}, source, f, sk_pf, r2);
                } else {
                    add_clause({p, get_literal(sk, true, false, source)}, source, f);
                }
            }
        }
        return p;
    }

    if (!f->is_application()) {
        return encode_predicate_app(f, source);
    }

    auto* app = f->as_app();
    if (app->function()->is_uninterpreted() && !app->function()->is_tester()) {
        if (auto it = lit_cache_.find(f); it != lit_cache_.end()) return it->second;
        Literal lit = encode_predicate_app(f, source);
        lit_cache_[f] = lit;
        lit_cache_order_.push_back(f);
        return lit;
    }
    std::string_view name = app->function()->name();
    auto ps = app->parameters();

    if (name == smtlib::NOT && ps.size() == 1) {
        bool neg_flip = true;
        Term* inner = ps[0];
        while (inner->is_application() && inner->as_app()->function()->name() == smtlib::NOT &&
               inner->as_app()->num_params() == 1) {
            neg_flip = !neg_flip;
            inner = inner->as_app()->param(0);
        }
        Literal inner_lit = neg_flip
            ? get_literal(inner, need_neg, need_pos, source).negate()
            : get_literal(inner, need_pos, need_neg, source);
        return inner_lit;
    }
    static thread_local uint32_t g_get_lit_depth = 0;
    struct GetLitDepthGuard {
        uint32_t& d;
        uint32_t saved;
        explicit GetLitDepthGuard(uint32_t& x) : d(x), saved(x) { ++d; }
        ~GetLitDepthGuard() { d = saved; }
    };
    auto is_bool_connective = [](Term* t) -> bool {
        if (!t || !t->is_application()) return false;
        auto* a = t->as_app();
        std::string_view n = a->function()->name();
        auto ap = a->parameters();
        if (n == smtlib::NOT && ap.size() == 1) return true;
        if (n == smtlib::AND || n == smtlib::OR) return !ap.empty();
        if (n == smtlib::IMPLIES && ap.size() >= 2) return true;
        if (n == smtlib::XOR && ap.size() == 2) return true;
        if (n == smtlib::ITE && ap.size() == 3) return true;
        if (n == smtlib::EQUALS && ap.size() == 2 && ap[0]->sort()->is_bool_sort()) {
            auto is_cc_b = [](Term* u) noexcept {
                return u->is_application() && u->as_app()->num_params() > 0 &&
                       (u->as_app()->function()->name() == smtlib::SELECT ||
                        u->as_app()->function()->is_uninterpreted());
            };
            return !is_cc_b(ap[0]) && !is_cc_b(ap[1]);
        }
        return false;
    };
    if (g_get_lit_depth >= 64 && is_bool_connective(f)) {
        // Iteratively pre-encode deep Boolean DAGs bottom-up so recursive
        // try_encode_cached_gate/define_proxy hits lit_cache_ in O(1) depth.
        std::vector<Term*> post;
        std::unordered_set<Term*> vis;
        std::vector<std::pair<Term*, bool>> st;
        st.emplace_back(f, false);
        while (!st.empty()) {
            auto [cur, exit] = st.back();
            st.pop_back();
            if (!cur) continue;
            if (exit) {
                post.push_back(cur);
                continue;
            }
            if (!vis.insert(cur).second) continue;
            auto df_it = def_flags_.find(cur);
            if (lit_cache_.count(cur) && df_it != def_flags_.end() && (df_it->second & 3u) == 3u) {
                continue;
            }
            if (!is_bool_connective(cur)) continue;
            st.emplace_back(cur, true);
            for (Term* sub : cur->as_app()->parameters()) {
                if (!vis.count(sub)) st.emplace_back(sub, false);
            }
        }
        uint32_t saved_depth = g_get_lit_depth;
        g_get_lit_depth = 0;
        for (Term* node : post) {
            (void)get_literal(node, true, true, source);
        }
        g_get_lit_depth = saved_depth;
    }
    GetLitDepthGuard depth_guard(g_get_lit_depth);
    if (!engine_.is_proof_generation_enabled() && !engine_.is_unsat_core_enabled()) {
        Literal cached_gate;
        if (try_encode_cached_gate(f, need_pos, need_neg, source, cached_gate)) {
            return cached_gate;
        }
    }
    if (name == smtlib::AND || name == smtlib::OR || name == smtlib::IMPLIES ||
        name == smtlib::XOR || name == smtlib::ITE ||
        (name == smtlib::EQUALS && ps.size() > 2) ||
        (name == smtlib::DISTINCT && ps.size() >= 2) ||
        ((name == smtlib::LEQ || name == smtlib::LT || name == smtlib::GEQ || name == smtlib::GT) && ps.size() > 2)) {
        Literal p = get_or_create_proxy(f);
        define_proxy(p, f, need_pos, need_neg, source);
        return p;
    }
    if (name == smtlib::EQUALS && ps.size() == 2) {
        if (ps[0]->sort()->is_bool_sort()) {
            Literal p = get_or_create_proxy(f);
            define_proxy(p, f, need_pos, need_neg, source);
            return p;
        }
        Literal lit = encode_eq(ps[0], ps[1], source);
        lit_cache_[f] = lit;
        lit_cache_order_.push_back(f);
        return lit;
    }
    if ((name == smtlib::LEQ || name == smtlib::LT || name == smtlib::GEQ || name == smtlib::GT) && ps.size() == 2) {
        Literal lit = encode_ineq(name, ps[0], ps[1], source);
        lit_cache_[f] = lit;
        lit_cache_order_.push_back(f);
        return lit;
    }
    if (name == smtlib::IS_INT && ps.size() == 1) {
        Term* arg = lift_term_ites_and_aux(ps[0], source);
        SMTAffineTerm ra = SMTAffineTerm::from_term(arg);
        if (ra.is_constant()) {
            return make_bool_const(ra.constant().is_integral());
        }
        if (ra.is_integral()) {
            bool all_int_vars = true;
            for (const auto& e : ra.summands()) {
                if (!e.key->sort()->is_int_sort()) { all_int_vars = false; break; }
            }
            if (all_int_vars) return true_lit_;
        }
        Term* ti = th_.term(th_.get_to_int_fun(), arg);
        Term* eq = th_.mk_eq(arg, th_.promote_to_real(ti));
        return get_literal(eq, need_pos, need_neg, source);
    }
    if (name == smtlib::DIVISIBLE && ps.size() == 1 && !app->function()->indices().empty()) {
        Literal lit = encode_divisible(std::string(app->function()->indices()[0]), ps[0], source);
        lit_cache_[f] = lit;
        lit_cache_order_.push_back(f);
        return lit;
    }
    if (pb::is_pb_op(name)) {
        if (auto it = lit_cache_.find(f); it != lit_cache_.end()) return it->second;
        Literal lit = encode_pb(f, source);
        lit_cache_[f] = lit;
        lit_cache_order_.push_back(f);
        uint8_t& flags = def_flags_[f];
        if ((flags & 3u) != 3u) {
            def_flags_undo_.emplace_back(f, flags);
            flags = 3u;
        }
        return lit;
    }
    if (name == smtlib::IS && app->function()->is_tester()) {
        Literal lit = encode_is_tester(f, source);
        lit_cache_[f] = lit;
        lit_cache_order_.push_back(f);
        return lit;
    }
    // Expand chained SMT-LIB 2.6 string comparisons `(str.< a b c)` -> `(and (str.< a b) (str.< b c))`
    if ((name == smtlib::STR_LT || name == smtlib::STR_LEQ) && ps.size() > 2) {
        std::vector<Term*> pairs;
        pairs.reserve(ps.size() - 1);
        for (size_t i = 0; i + 1 < ps.size(); ++i) {
            pairs.push_back(th_.term(app->function(), ps[i], ps[i + 1]));
        }
        return get_literal(th_.mk_and(pairs), need_pos, need_neg, source);
    }
    // Uninterpreted boolean predicate / constant / array-of-bool select
    if (auto it = lit_cache_.find(f); it != lit_cache_.end()) return it->second;
    Literal lit = encode_predicate_app(f, source);
    lit_cache_[f] = lit;
    lit_cache_order_.push_back(f);
    return lit;
}

void Clausifier::assert_pos(Term* f, const SourceAnnotation* source, Term* pf) {
    assert_worklist(f, true, source, pf);
}

void Clausifier::assert_neg(Term* f, const SourceAnnotation* source, Term* pf) {
    assert_worklist(f, false, source, pf);
}

void Clausifier::assert_worklist(Term* root, bool root_pos, const SourceAnnotation* source, Term* root_pf) {
    struct WorkItem {
        Term* f;
        Term* pf;
        bool pos;
    };
    std::vector<WorkItem> stack;
    stack.push_back({root, root_pf, root_pos});

    while (!stack.empty()) {
        const WorkItem cur = stack.back();
        stack.pop_back();
        Term* f = cur.f;
        Term* pf = cur.pf;

        if (cur.pos) {
            if (f == th_.true_term()) continue;
            if (f == th_.false_term()) {
                Term* raw1[1] = {f};
                add_clause({}, source, f, pf, raw1);
                continue;
            }
            if (f->is_quantified()) {
                auto* q = f->as_quant();
                auto fvs = q->subformula()->free_vars();
                bool any_used = false;
                for (TermVariable* bv : q->variables()) {
                    for (TermVariable* fv : fvs) {
                        if (bv == fv) { any_used = true; break; }
                    }
                    if (any_used) break;
                }
                if (!any_used) {
                    Term* sub_pf = nullptr;
                    if (pf) {
                        ProofTracker pt(th_, true);
                        ResoluteRule r = q->is_forall() ? ResoluteRule::FORALL_MINUS : ResoluteRule::EXISTS_MINUS;
                        sub_pf = pt.resolve(f, pf, pt.axiom(r, std::array<Term*, 2>{mk_raw_not(f), q->subformula()}));
                    }
                    stack.push_back({q->subformula(), sub_pf, true});
                    continue;
                }
                if (q->is_exists()) {
                    Term* sk = skolemize(q, true, source);
                    Term* sk_pf = nullptr;
                    if (pf) {
                        ProofTracker pt(th_, true);
                        sk_pf = pt.resolve(f, pf, pt.axiom(ResoluteRule::EXISTS_MINUS,
                                                           std::array<Term*, 2>{mk_raw_not(f), sk}));
                    }
                    stack.push_back({sk, sk_pf, true});
                    continue;
                }
                saw_incomplete_ = true;
                if (th_.logic().is_bit_vector() && term_has_bv_local(f)) saw_nonquant_incomplete_ = true;
                if (quant_) {
                    std::vector<std::vector<Term*>> pats;
                    if (pattern_map_) {
                        if (auto pit = pattern_map_->find(f); pit != pattern_map_->end()) pats = pit->second;
                    }
                    quant_->register_quantified(true_lit_, q, true, pats, source, pf);
                }
                continue;
            }
            if (f->is_application() && !f->as_app()->function()->is_uninterpreted()) {
                auto* app = f->as_app();
                std::string_view name = app->function()->name();
                auto ps = app->parameters();
                if (name == smtlib::NOT && ps.size() == 1) {
                    stack.push_back({ps[0], pf, false});
                    continue;
                }
                if (name == smtlib::AND) {
                    for (size_t i = ps.size(); i-- > 0;) {
                        Term* sub = ps[i];
                        Term* sub_pf = pf ? mk_res_step(f, pf, mk_res_axiom(ResoluteRule::AND_MINUS, {mk_raw_not(f), sub})) : nullptr;
                        stack.push_back({sub, sub_pf, true});
                    }
                    continue;
                }
                if (name == smtlib::OR) {
                    if (!engine_.is_proof_generation_enabled()) {
                        Term* factored = factor_common_conjuncts(th_, f);
                        if (factored != f) {
                            stack.push_back({factored, nullptr, true});
                            continue;
                        }
                    }
                    std::vector<Literal> cl;
                    cl.reserve(ps.size());
                    std::vector<Term*> raw_lits;
                    if (pf) raw_lits.reserve(ps.size());
                    for (Term* sub : ps) {
                        cl.push_back(get_literal(sub, true, false, source));
                        if (pf) raw_lits.push_back(sub);
                    }
                    Term* cl_pf = nullptr;
                    if (pf && !raw_lits.empty()) {
                        std::vector<Term*> ax{mk_raw_not(f)};
                        ax.insert(ax.end(), raw_lits.begin(), raw_lits.end());
                        cl_pf = mk_res_step(f, pf, mk_res_axiom(ResoluteRule::OR_MINUS, ax));
                    }
                    add_clause(std::move(cl), source, f, cl_pf, raw_lits);
                    continue;
                }
                if (name == smtlib::IMPLIES) {
                    std::vector<Literal> cl;
                    cl.reserve(ps.size());
                    std::vector<Term*> raw_lits;
                    if (pf) raw_lits.reserve(ps.size());
                    for (size_t i = 0; i + 1 < ps.size(); ++i) {
                        cl.push_back(get_literal(ps[i], false, true, source).negate());
                        if (pf) raw_lits.push_back(mk_raw_not(ps[i]));
                    }
                    cl.push_back(get_literal(ps.back(), true, false, source));
                    Term* cl_pf = nullptr;
                    if (pf) {
                        raw_lits.push_back(ps.back());
                        std::vector<Term*> ax{mk_raw_not(f)};
                        ax.insert(ax.end(), raw_lits.begin(), raw_lits.end());
                        cl_pf = mk_res_step(f, pf, mk_res_axiom(ResoluteRule::IMP_MINUS, ax));
                    }
                    add_clause(std::move(cl), source, f, cl_pf, raw_lits);
                    continue;
                }
                if (name == smtlib::EQUALS && ps.size() >= 2 && ps[0]->sort()->is_bool_sort()) {
                    for (size_t i = 0; i + 1 < ps.size(); ++i) {
                        Literal la = get_literal(ps[i], true, true, source);
                        Literal lb = get_literal(ps[i + 1], true, true, source);
                        if (pf) {
                            Term* n0 = mk_raw_not(ps[i]);
                            Term* n1 = mk_raw_not(ps[i + 1]);
                            Term* r1[2] = {n0, ps[i + 1]};
                            Term* r2[2] = {ps[i], n1};
                            Term* pf1 = mk_res_step(f, pf, mk_res_axiom(ResoluteRule::IFF_MINUS1, {mk_raw_not(f), n0, ps[i + 1]}));
                            Term* pf2 = mk_res_step(f, pf, mk_res_axiom(ResoluteRule::IFF_MINUS2, {mk_raw_not(f), ps[i], n1}));
                            add_clause({la.negate(), lb}, source, f, pf1, r1);
                            add_clause({la, lb.negate()}, source, f, pf2, r2);
                        } else {
                            add_clause({la.negate(), lb}, source, f);
                            add_clause({la, lb.negate()}, source, f);
                        }
                        bool a_cc = ps[i]->is_application() && ps[i]->as_app()->num_params() > 0 && (ps[i]->as_app()->function()->name() == smtlib::SELECT || ps[i]->as_app()->function()->is_uninterpreted());
                        bool b_cc = ps[i + 1]->is_application() && ps[i + 1]->as_app()->num_params() > 0 && (ps[i + 1]->as_app()->function()->name() == smtlib::SELECT || ps[i + 1]->as_app()->function()->is_uninterpreted());
                        if (a_cc || b_cc) {
                            CCTerm* ca = create_cc_term(ps[i], source);
                            CCTerm* cb = create_cc_term(ps[i + 1], source);
                            CCEquality* ceq = cc_.create_equality(ca, cb, th_.mk_eq(ca->flat_term(), cb->flat_term()));
                            if (ceq) {
                                Term* raw_eq = mk_raw_eq(ps[i], ps[i + 1]);
                                Term* eq_pf = pf ? mk_res_step(f, pf, mk_res_axiom(ResoluteRule::EQ_MINUS, {mk_raw_not(f), raw_eq})) : nullptr;
                                Term* r1[1] = {raw_eq};
                                add_clause({ceq->get_pos_lit()}, source, f, eq_pf, eq_pf ? std::span<Term* const>(r1, 1) : std::span<Term* const>{});
                            }
                        }
                    }
                    continue;
                }
                if (name == smtlib::EQUALS && ps.size() > 2) {
                    for (size_t i = 0; i + 1 < ps.size(); ++i) {
                        Term* raw_eq = mk_raw_eq(ps[i], ps[i + 1]);
                        Term* eq_pf = pf ? mk_res_step(f, pf, mk_res_axiom(ResoluteRule::EQ_MINUS, {mk_raw_not(f), raw_eq})) : nullptr;
                        Term* r1[1] = {raw_eq};
                        add_clause({encode_eq(ps[i], ps[i + 1], source)}, source, f, eq_pf,
                                   eq_pf ? std::span<Term* const>(r1, 1) : std::span<Term* const>{});
                    }
                    continue;
                }
                if (name == smtlib::DISTINCT && ps.size() >= 2) {
                    // O(k) first-class DistinctGroup fast path for large top-level (distinct ...)
                    // over uninterpreted sorts (avoids O(k^2) pairwise equality atoms & clauses).
                    if (!pf && !engine_.is_proof_generation_enabled() &&
                        !engine_.is_unsat_core_enabled() &&
                        (!source || source->name().empty()) && ps.size() >= 8) {
                        Sort* rs = ps[0]->sort()->real_sort();
                        const bool is_uninterpreted = rs && !rs->is_internal() &&
                            !rs->is_datatype_sort() && !rs->is_numeric_sort() &&
                            !rs->is_bool_sort() && !rs->is_array_sort() &&
                            !rs->is_bitvec_sort() && !rs->is_fp_sort() && !rs->is_rm_sort() &&
                            !rs->is_finite_field_sort() && !rs->is_string_sort() &&
                            !rs->is_reglan_sort() && rs->symbol()->cardinality() < 0;
                        if (is_uninterpreted) {
                            bool has_up = false;
                            for (ITheory* th : engine_.theories()) {
                                if (th->name() == "UserPropagator") {
                                    has_up = true;
                                    break;
                                }
                            }
                            if (!has_up) {
                                std::vector<CCTerm*> members;
                                members.reserve(ps.size());
                                for (Term* p : ps) {
                                    Term* lifted = lift_term_ites_and_aux(p, source);
                                    members.push_back(create_cc_term(lifted, source));
                                }
                                if (Clause* conflict = cc_.add_distinct_group(std::move(members))) {
                                    std::vector<Literal> clits(conflict->literals().begin(),
                                                               conflict->literals().end());
                                    add_clause(std::move(clits), source, f);
                                }
                                continue;
                            }
                        }
                    }
                    for (size_t i = 0; i < ps.size(); ++i) {
                        for (size_t j = i + 1; j < ps.size(); ++j) {
                            if (pf) {
                                Term* neq = mk_raw_not(mk_raw_eq(ps[i], ps[j]));
                                Term* r1[1] = {neq};
                                Term* pf_ij = mk_res_step(f, pf, mk_res_axiom(ResoluteRule::DISTINCT_MINUS, {mk_raw_not(f), neq}));
                                add_clause({encode_eq(ps[i], ps[j], source).negate()}, source, f, pf_ij, r1);
                            } else {
                                add_clause({encode_eq(ps[i], ps[j], source).negate()}, source, f);
                            }
                        }
                    }
                    continue;
                }
                if ((name == smtlib::LEQ || name == smtlib::LT || name == smtlib::GEQ || name == smtlib::GT) && ps.size() > 2) {
                    std::vector<Term*> cmp_terms;
                    if (pf) {
                        cmp_terms.reserve(ps.size() - 1);
                        for (size_t i = 0; i + 1 < ps.size(); ++i) cmp_terms.push_back(th_.term(app->function(), ps[i], ps[i + 1]));
                    }
                    Term* conj = pf ? th_.term(th_.and_fun(), cmp_terms) : nullptr;
                    Term* conj_pf = nullptr;
                    if (pf) {
                        Term* eq_fc = mk_raw_eq(f, conj);
                        Term* exp_pf = mk_res_axiom(ResoluteRule::EXPAND, {eq_fc});
                        Term* iff_ax = mk_res_axiom(ResoluteRule::IFF_MINUS1, {mk_raw_not(eq_fc), mk_raw_not(f), conj});
                        conj_pf = mk_res_step(f, pf, mk_res_step(eq_fc, exp_pf, iff_ax));
                    }
                    for (size_t i = 0; i + 1 < ps.size(); ++i) {
                        if (pf) {
                            Term* and_ax = mk_res_axiom(ResoluteRule::AND_MINUS, {mk_raw_not(conj), cmp_terms[i]});
                            Term* pf_i = mk_res_step(conj, conj_pf, and_ax);
                            Term* r1[1] = {cmp_terms[i]};
                            add_clause({encode_ineq(name, ps[i], ps[i + 1], source)}, source, f, pf_i, r1);
                        } else {
                            add_clause({encode_ineq(name, ps[i], ps[i + 1], source)}, source, f);
                        }
                    }
                    continue;
                }
                if (name == smtlib::ITE && ps.size() == 3) {
                    Literal c = get_literal(ps[0], true, true, source);
                    Literal t = get_literal(ps[1], true, false, source);
                    Literal e = get_literal(ps[2], true, false, source);
                    if (pf) {
                        Term* nc = mk_raw_not(ps[0]);
                        Term* r1[2] = {nc, ps[1]};
                        Term* r2[2] = {ps[0], ps[2]};
                        Term* pf1 = mk_res_step(f, pf, mk_res_axiom(ResoluteRule::ITE1, {mk_raw_not(f), nc, ps[1]}));
                        Term* pf2 = mk_res_step(f, pf, mk_res_axiom(ResoluteRule::ITE2, {mk_raw_not(f), ps[0], ps[2]}));
                        add_clause({c.negate(), t}, source, f, pf1, r1);
                        add_clause({c, e}, source, f, pf2, r2);
                    } else {
                        add_clause({c.negate(), t}, source, f);
                        add_clause({c, e}, source, f);
                    }
                    continue;
                }
                if (name == smtlib::XOR && ps.size() == 2) {
                    Literal la = get_literal(ps[0], true, true, source);
                    Literal lb = get_literal(ps[1], true, true, source);
                    if (pf) {
                        Term* n0 = mk_raw_not(ps[0]);
                        Term* n1 = mk_raw_not(ps[1]);
                        Term* r1[2] = {n0, n1};
                        Term* r2[2] = {ps[0], ps[1]};
                        Term* pf1 = mk_res_step(f, pf, mk_res_axiom(ResoluteRule::XOR_MINUS, {mk_raw_not(f), n0, n1}));
                        Term* pf2 = mk_res_step(f, pf, mk_res_axiom(ResoluteRule::XOR_MINUS, {mk_raw_not(f), ps[0], ps[1]}));
                        add_clause({la.negate(), lb.negate()}, source, f, pf1, r1);
                        add_clause({la, lb}, source, f, pf2, r2);
                    } else {
                        add_clause({la.negate(), lb.negate()}, source, f);
                        add_clause({la, lb}, source, f);
                    }
                    continue;
                }
            }
            Literal lit = get_literal(f, true, false, source);
            Term* raw1[1] = {f};
            add_clause({lit}, source, f, pf, raw1);
            continue;
        }

        if (f == th_.false_term()) continue;
        if (f == th_.true_term()) {
            Term* raw1[1] = {mk_raw_not(f)};
            add_clause({}, source, f, pf, raw1);
            continue;
        }
        if (f->is_quantified()) {
            auto* q = f->as_quant();
            auto fvs = q->subformula()->free_vars();
            bool any_used = false;
            for (TermVariable* bv : q->variables()) {
                for (TermVariable* fv : fvs) {
                    if (bv == fv) { any_used = true; break; }
                }
                if (any_used) break;
            }
            if (!any_used) {
                Term* sub_pf = nullptr;
                if (pf) {
                    ProofTracker pt(th_, true);
                    ResoluteRule r = q->is_exists() ? ResoluteRule::EXISTS_PLUS : ResoluteRule::FORALL_PLUS;
                    sub_pf = pt.resolve(f, pf, pt.axiom(r, std::array<Term*, 2>{f, mk_raw_not(q->subformula())}));
                }
                stack.push_back({q->subformula(), sub_pf, false});
                continue;
            }
            if (q->is_forall()) {
                Term* sk = skolemize(q, false, source);
                Term* sk_pf = nullptr;
                if (pf) {
                    ProofTracker pt(th_, true);
                    sk_pf = pt.resolve(f, pf, pt.axiom(ResoluteRule::FORALL_PLUS,
                                                       std::array<Term*, 2>{f, sk}));
                }
                stack.push_back({sk, sk_pf, true});
                continue;
            }
            saw_incomplete_ = true;
            if (th_.logic().is_bit_vector() && term_has_bv_local(f)) saw_nonquant_incomplete_ = true;
            if (quant_) {
                std::vector<std::vector<Term*>> pats;
                if (pattern_map_) {
                    if (auto pit = pattern_map_->find(f); pit != pattern_map_->end()) pats = pit->second;
                }
                quant_->register_quantified(true_lit_, q, false, pats, source, pf);
            }
            continue;
        }
        if (f->is_application() && !f->as_app()->function()->is_uninterpreted()) {
            auto* app = f->as_app();
            std::string_view name = app->function()->name();
            auto ps = app->parameters();
            if (name == smtlib::NOT && ps.size() == 1) {
                Term* inner_pf = nullptr;
                if (pf) {
                    Term* outer = mk_raw_not(f);
                    inner_pf = mk_res_step(outer, pf, mk_res_axiom(ResoluteRule::NOT_MINUS, {mk_raw_not(outer), ps[0]}));
                }
                stack.push_back({ps[0], inner_pf, true});
                continue;
            }
            if (name == smtlib::OR) {
                for (size_t i = ps.size(); i-- > 0;) {
                    Term* sub = ps[i];
                    Term* sub_pf = pf ? mk_res_step(f, pf, mk_res_axiom(ResoluteRule::OR_PLUS, {f, mk_raw_not(sub)})) : nullptr;
                    stack.push_back({sub, sub_pf, false});
                }
                continue;
            }
            if (name == smtlib::AND) {
                std::vector<Literal> cl;
                cl.reserve(ps.size());
                std::vector<Term*> raw_lits;
                if (pf) raw_lits.reserve(ps.size());
                for (Term* sub : ps) {
                    cl.push_back(get_literal(sub, false, true, source).negate());
                    if (pf) raw_lits.push_back(mk_raw_not(sub));
                }
                Term* cl_pf = nullptr;
                if (pf && !raw_lits.empty()) {
                    std::vector<Term*> ax{f};
                    ax.insert(ax.end(), raw_lits.begin(), raw_lits.end());
                    cl_pf = mk_res_step(f, pf, mk_res_axiom(ResoluteRule::AND_PLUS, ax));
                }
                add_clause(std::move(cl), source, f, cl_pf, raw_lits);
                continue;
            }
            if (name == smtlib::IMPLIES) {
                if (!ps.empty()) {
                    Term* last_pf = pf
                        ? mk_res_step(f, pf, mk_res_axiom(ResoluteRule::IMP_PLUS, {f, mk_raw_not(ps.back())}))
                        : nullptr;
                    stack.push_back({ps.back(), last_pf, false});
                    for (size_t i = ps.size() - 1; i-- > 0;) {
                        Term* sub_pf = pf
                            ? mk_res_step(f, pf, mk_res_axiom(ResoluteRule::IMP_PLUS, {f, ps[i]}))
                            : nullptr;
                        stack.push_back({ps[i], sub_pf, true});
                    }
                }
                continue;
            }
            if (name == smtlib::EQUALS && ps.size() == 2 && ps[0]->sort()->is_bool_sort()) {
                Literal la = get_literal(ps[0], true, true, source);
                Literal lb = get_literal(ps[1], true, true, source);
                if (pf) {
                    Term* n0 = mk_raw_not(ps[0]);
                    Term* n1 = mk_raw_not(ps[1]);
                    Term* r1[2] = {n0, n1};
                    Term* r2[2] = {ps[0], ps[1]};
                    Term* pf1 = mk_res_step(f, pf, mk_res_axiom(ResoluteRule::IFF_PLUS1, {f, n0, n1}));
                    Term* pf2 = mk_res_step(f, pf, mk_res_axiom(ResoluteRule::IFF_PLUS2, {f, ps[0], ps[1]}));
                    add_clause({la.negate(), lb.negate()}, source, f, pf1, r1);
                    add_clause({la, lb}, source, f, pf2, r2);
                } else {
                    add_clause({la.negate(), lb.negate()}, source, f);
                    add_clause({la, lb}, source, f);
                }
                bool a_cc = ps[0]->is_application() && (ps[0]->as_app()->function()->name() == smtlib::SELECT || ps[0]->as_app()->function()->is_uninterpreted());
                bool b_cc = ps[1]->is_application() && (ps[1]->as_app()->function()->name() == smtlib::SELECT || ps[1]->as_app()->function()->is_uninterpreted());
                if (a_cc || b_cc) {
                    CCTerm* ca = create_cc_term(ps[0], source);
                    CCTerm* cb = create_cc_term(ps[1], source);
                    CCEquality* ceq = cc_.create_equality(ca, cb, th_.mk_eq(ca->flat_term(), cb->flat_term()));
                    if (ceq) {
                        Term* r1[1] = {mk_raw_not(f)};
                        add_clause({ceq->get_neg_lit()}, source, f, pf, pf ? std::span<Term* const>(r1, 1) : std::span<Term* const>{});
                    }
                }
                continue;
            }
            if (name == smtlib::ITE && ps.size() == 3) {
                Literal c = get_literal(ps[0], true, true, source);
                Literal t = get_literal(ps[1], false, true, source);
                Literal e = get_literal(ps[2], false, true, source);
                if (pf) {
                    Term* nc = mk_raw_not(ps[0]);
                    Term* nt = mk_raw_not(ps[1]);
                    Term* ne = mk_raw_not(ps[2]);
                    Term* r1[2] = {nc, nt};
                    Term* r2[2] = {ps[0], ne};
                    Term* pf1 = mk_res_step(f, pf, mk_res_axiom(ResoluteRule::ITE1, {f, nc, nt}));
                    Term* pf2 = mk_res_step(f, pf, mk_res_axiom(ResoluteRule::ITE2, {f, ps[0], ne}));
                    add_clause({c.negate(), t.negate()}, source, f, pf1, r1);
                    add_clause({c, e.negate()}, source, f, pf2, r2);
                } else {
                    add_clause({c.negate(), t.negate()}, source, f);
                    add_clause({c, e.negate()}, source, f);
                }
                continue;
            }
        }
        Literal lit = get_literal(f, false, true, source);
        Term* raw1[1] = {mk_raw_not(f)};
        add_clause({lit.negate()}, source, f, pf, raw1);
    }
}

static bool term_contains_bv_sort(Term* root) {
    if (!root) return false;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
    std::vector<Term*> st{root};
    while (!st.empty()) {
        Term* t = st.back(); st.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (BvToIntUtils::sort_has_bv(t->sort())) return true;
        if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) st.push_back(p);
        } else if (t->is_quantified()) {
            for (TermVariable* v : t->as_quant()->variables()) {
                if (BvToIntUtils::sort_has_bv(v->sort())) return true;
            }
            st.push_back(t->as_quant()->subformula());
        } else if (t->is_let()) {
            st.push_back(t->as_let()->subterm());
            for (Term* v : t->as_let()->values()) st.push_back(v);
        } else if (t->is_annotated()) {
            st.push_back(t->as_annot()->subterm());
        }
    }
    return false;
}

void Clausifier::add_formula(Term* formula, const SourceAnnotation* source) {
    Term* raw = (source && source->orig_formula()) ? source->orig_formula() : formula;
    Term* p = nullptr;
    Term* root_pf = nullptr;
    const bool track_raw = engine_.is_proof_generation_enabled() &&
                           (!th_.logic().is_bit_vector() || !term_contains_bv_sort(raw));
    if (track_raw) {
        ProofTracker pt(th_, true);
        Term* raw_top = raw;
        while (raw_top && raw_top->is_annotated()) raw_top = raw_top->as_annot()->subterm();
        Term* cur = raw_top;
        Term* eq_pf = nullptr;
        for (int round = 0; round < 4; ++round) {
            Term* start = cur;
            auto [tu, pfu] = pt.unlet_with_proof(cur);
            if (pfu && cur != tu) {
                eq_pf = eq_pf ? pt.transitivity(raw_top, cur, tu, eq_pf, pfu) : pfu;
                cur = tu;
            }
            auto [te, pfe] = pt.expand_defs_with_proof(cur);
            if (pfe && cur != te) {
                eq_pf = eq_pf ? pt.transitivity(raw_top, cur, te, eq_pf, pfe) : pfe;
                cur = te;
            }
            if (cur == start) break;
        }
        auto [t3, pf3] = pt.strip_annotations_with_proof(cur);
        if (pf3 && cur != t3) {
            eq_pf = eq_pf ? pt.transitivity(raw_top, cur, t3, eq_pf, pf3) : pf3;
            cur = t3;
        }
        if (term_contains_datatype(cur)) {
            auto [tm, pfm] = pt.lower_match_with_proof(cur);
            if (pfm && cur != tm) {
                eq_pf = eq_pf ? pt.transitivity(raw_top, cur, tm, eq_pf, pfm) : pfm;
                cur = tm;
                t3 = tm;
            }
        }
        p = preprocess(t3);
        if (p == t3) {
            Term* a_pf = pt.asserted(raw);
            root_pf = (eq_pf && raw_top != p) ? pt.modus_ponens(a_pf, raw_top, p, eq_pf) : a_pf;
        } else if (p == th_.false_term()) {
            Term* a_pf = pt.asserted(raw);
            Term* t3_pf = (eq_pf && raw_top != t3) ? pt.modus_ponens(a_pf, raw_top, t3, eq_pf) : a_pf;
            Term* empty_raw[1] = {t3};
            if (Term* br = try_bridge_clause_proof(t3_pf, empty_raw, {})) {
                root_pf = br;
            } else {
                root_pf = mk_res_assume(p);
            }
        } else {
            root_pf = mk_res_assume(p);
        }
    } else {
        p = preprocess(formula);
        root_pf = engine_.is_proof_generation_enabled() ? mk_res_assume(p) : nullptr;
    }
    // Assert any BV-to-Int range axioms produced during lowering
    if (th_.logic().is_bit_vector()) {
        if (bv2int_.saw_incomplete()) { saw_incomplete_ = true; saw_nonquant_incomplete_ = true; }
        for (const auto& meta : bv2int_.bv_array_meta()) {
            arr_.set_bv_array_info(meta.lifted_arr, meta.idx_bw, meta.elem_bw);
        }
        auto axioms = bv2int_.range_axioms();
        bv2int_.clear_axioms();
        for (Term* ax : axioms) {
            assert_pos(ax, source);
        }
    }
    assert_pending_lambda_axioms(source);
    assert_pos(p, source, root_pf);
}

void Clausifier::assert_pending_lambda_axioms(const SourceAnnotation* source) {
    while (!lambda_axioms_.empty()) {
        auto pending = std::move(lambda_axioms_);
        lambda_axioms_.clear();
        for (Term* ax : pending) {
            Term* pax = preprocess(ax);
            if (th_.logic().is_bit_vector()) {
                if (bv2int_.saw_incomplete()) { saw_incomplete_ = true; saw_nonquant_incomplete_ = true; }
                for (const auto& meta : bv2int_.bv_array_meta()) {
                    arr_.set_bv_array_info(meta.lifted_arr, meta.idx_bw, meta.elem_bw);
                }
                auto axioms = bv2int_.range_axioms();
                bv2int_.clear_axioms();
                for (Term* bax : axioms) assert_pos(bax, source);
            }
            assert_pos(pax, source);
        }
    }
}

void Clausifier::add_derived_formula(Term* formula, const SourceAnnotation* source,
                                     ResoluteRule rule, std::string_view param) {
    Term* p = preprocess(formula);
    if (th_.logic().is_bit_vector()) {
        if (bv2int_.saw_incomplete()) { saw_incomplete_ = true; saw_nonquant_incomplete_ = true; }
        for (const auto& meta : bv2int_.bv_array_meta()) {
            arr_.set_bv_array_info(meta.lifted_arr, meta.idx_bw, meta.elem_bw);
        }
        auto axioms = bv2int_.range_axioms();
        bv2int_.clear_axioms();
        for (Term* ax : axioms) assert_pos(ax, source);
    }
    assert_pending_lambda_axioms(source);
    Term* pf = nullptr;
    if (engine_.is_proof_generation_enabled()) {
        ProofTracker pt(th_, true);
        pf = pt.axiom(rule, std::span<Term* const>(&p, 1), param);
    }
    assert_pos(p, source, pf);
}

void Clausifier::add_quant_inst(Literal guard_lit, QuantifiedFormula* q, bool positive,
                                Term* raw_pos_inst, const SourceAnnotation* source,
                                Term* guard_pf) {
    const bool use_native = engine_.is_proof_generation_enabled() && q && raw_pos_inst &&
                            (!th_.logic().is_bit_vector() ||
                             (!term_contains_bv_sort(q) && !term_contains_bv_sort(raw_pos_inst))) &&
                            (guard_lit != true_lit_ || guard_pf != nullptr);
    if (!use_native) {
        Term* inst = positive ? raw_pos_inst : th_.mk_not(raw_pos_inst);
        Term* guarded = th_.mk_implies(guard_lit.get_smt_formula(th_), inst);
        add_derived_formula(guarded, source, ResoluteRule::ORACLE, "quantInst");
        return;
    }
    ProofTracker pt(th_, true);
    if (guard_lit == true_lit_ && guard_pf) {
        if (positive) {
            Term* ax = pt.axiom(ResoluteRule::FORALL_MINUS, std::array<Term*, 2>{mk_raw_not(q), raw_pos_inst});
            Term* inst_pf = pt.resolve(q, guard_pf, ax);
            assert_pos(raw_pos_inst, source, inst_pf);
        } else {
            Term* ax = pt.axiom(ResoluteRule::EXISTS_PLUS, std::array<Term*, 2>{q, mk_raw_not(raw_pos_inst)});
            Term* inst_pf = pt.resolve(q, guard_pf, ax);
            assert_neg(raw_pos_inst, source, inst_pf);
        }
        return;
    }
    if (positive) {
        Term* r2[2] = {mk_raw_not(q), raw_pos_inst};
        Term* ax = pt.axiom(ResoluteRule::FORALL_MINUS, r2);
        add_clause({guard_lit.negate(), get_literal(raw_pos_inst, true, false, source)}, source, q, ax, r2);
    } else {
        Term* r2[2] = {q, mk_raw_not(raw_pos_inst)};
        Term* ax = pt.axiom(ResoluteRule::EXISTS_PLUS, r2);
        add_clause({guard_lit.negate(), get_literal(raw_pos_inst, false, true, source).negate()}, source, q, ax, r2);
    }
}

Literal Clausifier::to_literal(Term* formula, const SourceAnnotation* source) {
    Term* p = preprocess(formula);
    if (th_.logic().is_bit_vector()) {
        if (bv2int_.saw_incomplete()) { saw_incomplete_ = true; saw_nonquant_incomplete_ = true; }
        for (const auto& meta : bv2int_.bv_array_meta()) {
            arr_.set_bv_array_info(meta.lifted_arr, meta.idx_bw, meta.elem_bw);
        }
        auto axioms = bv2int_.range_axioms();
        bv2int_.clear_axioms();
        for (Term* ax : axioms) assert_pos(ax, source);
    }
    assert_pending_lambda_axioms(source);
    return get_literal(p, true, true, source);
}

Literal Clausifier::to_assumption_literal(Term* raw_assumption) {
    const bool track_raw = engine_.is_proof_generation_enabled() &&
                           (!th_.logic().is_bit_vector() || !term_contains_bv_sort(raw_assumption));
    if (!track_raw) return to_literal(raw_assumption, nullptr);

    Term* raw_top = unwrap_annot_local(raw_assumption);
    ProofTracker pt(th_, true);
    Term* cur = raw_top;
    Term* eq_pf = nullptr;
    for (int round = 0; round < 4; ++round) {
        Term* start = cur;
        auto [tu, pfu] = pt.unlet_with_proof(cur);
        if (pfu && cur != tu) {
            eq_pf = eq_pf ? pt.transitivity(raw_top, cur, tu, eq_pf, pfu) : pfu;
            cur = tu;
        }
        auto [te, pfe] = pt.expand_defs_with_proof(cur);
        if (pfe && cur != te) {
            eq_pf = eq_pf ? pt.transitivity(raw_top, cur, te, eq_pf, pfe) : pfe;
            cur = te;
        }
        if (cur == start) break;
    }
    auto [t3, pf3] = pt.strip_annotations_with_proof(cur);
    if (pf3 && cur != t3) {
        eq_pf = eq_pf ? pt.transitivity(raw_top, cur, t3, eq_pf, pf3) : pf3;
        cur = t3;
    }
    if (term_contains_datatype(cur)) {
        auto [tm, pfm] = pt.lower_match_with_proof(cur);
        if (pfm && cur != tm) {
            eq_pf = eq_pf ? pt.transitivity(raw_top, cur, tm, eq_pf, pfm) : pfm;
            t3 = tm;
        }
    }

    Literal lit = to_literal(t3, nullptr);
    if (lit != true_lit_ && lit != false_lit_ &&
        unwrap_annot_local(lit.get_smt_formula(th_)) == raw_top) {
        return lit;
    }
    // Create a fresh Bool atom representing the exact user assumption `raw_top`,
    // and bridge `(not raw_top) \/ lit` via ResoluteProofAnnotation.
    BooleanVarAtom* v = engine_.create_bool_var(raw_top);
    Literal la = v->get_pos_lit();
    if (lit == true_lit_) {
        return la;
    }
    Term* base_pf = nullptr;
    if (t3 == raw_top) {
        base_pf = pt.axiom(ResoluteRule::NOT_PLUS, std::array<Term*, 2>{mk_raw_not(raw_top), raw_top});
    } else if (eq_pf) {
        Term* eq_rt = th_.term(th_.get_equals_fun(th_.bool_sort()), raw_top, t3);
        Term* iff_ax = pt.axiom(ResoluteRule::IFF_MINUS1,
                                std::array<Term*, 3>{mk_raw_not(eq_rt), mk_raw_not(raw_top), t3});
        base_pf = pt.resolve(eq_rt, eq_pf, iff_ax);
    }

    std::function<Term*(Term*, int)> prove_false_term;
    std::function<Term*(Term*, int)> prove_true_term = [&](Term* t, int depth) -> Term* {
        if (!t || depth > 16) return nullptr;
        t = unwrap_annot_local(t);
        if (t == th_.true_term()) return pt.axiom(ResoluteRule::TRUE_PLUS, std::array<Term*, 1>{t});
        Term *a = nullptr, *b = nullptr;
        if (is_eq_pair_local(t, a, b)) {
            if (a == b) return pt.axiom(ResoluteRule::REFL, std::array<Term*, 1>{t});
            if (a->sort()->real_sort()->is_numeric_sort() && b->sort()->real_sort()->is_numeric_sort() &&
                SMTAffineTerm::from_term(a) == SMTAffineTerm::from_term(b)) {
                return pt.axiom(ResoluteRule::POLY_PLUS, std::array<Term*, 1>{t});
            }
        }
        if (t->is_application()) {
            auto* app = t->as_app();
            std::string_view fn = app->function()->name();
            if (fn == smtlib::NOT && app->num_params() == 1) {
                return prove_false_term(app->param(0), depth + 1);
            }
            if (fn == smtlib::AND) {
                std::vector<Term*> ax{t};
                std::vector<std::pair<Term*, Term*>> ch;
                for (Term* p : app->parameters()) {
                    Term* ppf = prove_true_term(p, depth + 1);
                    if (!ppf) return nullptr;
                    ax.push_back(mk_raw_not(p));
                    ch.emplace_back(p, ppf);
                }
                Term* cur_pf = pt.axiom(ResoluteRule::AND_PLUS, ax);
                for (const auto& [p, ppf] : ch) cur_pf = pt.resolve(p, ppf, cur_pf);
                return cur_pf;
            }
            if (fn == smtlib::OR) {
                for (Term* p : app->parameters()) {
                    if (Term* ppf = prove_true_term(p, depth + 1)) {
                        return pt.resolve(p, ppf, pt.axiom(ResoluteRule::OR_PLUS, std::array<Term*, 2>{t, mk_raw_not(p)}));
                    }
                }
            }
            if (fn == smtlib::IMPLIES && app->num_params() >= 2) {
                for (size_t i = 0; i + 1 < app->num_params(); ++i) {
                    Term* p = app->param(i);
                    if (Term* npf = prove_false_term(p, depth + 1)) {
                        return pt.resolve(p, npf, pt.axiom(ResoluteRule::IMP_PLUS, std::array<Term*, 2>{t, p}));
                    }
                }
                Term* last = app->param(app->num_params() - 1);
                if (Term* ppf = prove_true_term(last, depth + 1)) {
                    return pt.resolve(last, ppf, pt.axiom(ResoluteRule::IMP_PLUS, std::array<Term*, 2>{t, mk_raw_not(last)}));
                }
            }
            SMTAffineTerm aff; bool st = false;
            if (negated_arith_to_affine_local(mk_raw_not(t), aff, st) &&
                aff.is_constant() && (aff.constant().signum() > 0 || (aff.constant().signum() == 0 && st))) {
                return pt.axiom(ResoluteRule::FARKAS, std::array<Term*, 1>{t}, "1");
            }
            Term *ea = nullptr, *eb = nullptr;
            if (is_eq_pair_local(t, ea, eb) &&
                ea->sort()->real_sort()->is_numeric_sort() && eb->sort()->real_sort()->is_numeric_sort()) {
                if (SMTAffineTerm::from_term(ea) == SMTAffineTerm::from_term(eb)) {
                    return pt.axiom(ResoluteRule::POLY_PLUS, std::array<Term*, 1>{t});
                }
                using Mon = std::vector<Term*>;
                struct MonLess {
                    bool operator()(const Mon& x, const Mon& y) const noexcept {
                        if (x.size() != y.size()) return x.size() < y.size();
                        for (size_t i = 0; i < x.size(); ++i) {
                            if (x[i]->id() != y[i]->id()) return x[i]->id() < y[i]->id();
                        }
                        return false;
                    }
                };
                using Poly = std::map<Mon, Rational, MonLess>;
                auto add_p = [](Poly& dst, const Poly& src, const Rational& scale) {
                    if (scale.is_zero()) return;
                    for (const auto& [m, c] : src) {
                        Rational nv = dst[m].add(c.mul(scale));
                        if (nv.is_zero()) dst.erase(m);
                        else dst[m] = nv;
                    }
                };
                auto mul_p = [](const Poly& p1, const Poly& p2) {
                    Poly out;
                    for (const auto& [ma, ca] : p1) {
                        for (const auto& [mb, cb] : p2) {
                            Mon m;
                            m.reserve(ma.size() + mb.size());
                            m.insert(m.end(), ma.begin(), ma.end());
                            m.insert(m.end(), mb.begin(), mb.end());
                            std::sort(m.begin(), m.end(), [](Term* u, Term* v) { return u->id() < v->id(); });
                            Rational nv = out[m].add(ca.mul(cb));
                            if (nv.is_zero()) out.erase(m);
                            else out[m] = nv;
                        }
                    }
                    return out;
                };
                std::function<bool(Term*, Poly&, int)> expand_p = [&](Term* e, Poly& out, int depth) -> bool {
                    e = unwrap_annot_local(e);
                    if (!e || depth > 16) return false;
                    if (e->is_constant()) {
                        const Rational& r = e->as_const()->rational();
                        if (!r.is_zero()) out[{}] = r;
                        return true;
                    }
                    if (e->is_application()) {
                        auto* ap = e->as_app();
                        std::string_view fn2 = ap->function()->name();
                        if (fn2 == smtlib::PLUS) {
                            for (Term* ch : ap->parameters()) {
                                Poly sp; if (!expand_p(ch, sp, depth + 1)) return false;
                                add_p(out, sp, Rational::one());
                            }
                            return out.size() <= 64;
                        }
                        if (fn2 == smtlib::MINUS && ap->num_params() >= 1) {
                            if (ap->num_params() == 1) {
                                Poly sp; if (!expand_p(ap->param(0), sp, depth + 1)) return false;
                                add_p(out, sp, Rational::mone());
                                return out.size() <= 64;
                            }
                            Poly p0; if (!expand_p(ap->param(0), p0, depth + 1)) return false;
                            add_p(out, p0, Rational::one());
                            for (size_t i = 1; i < ap->num_params(); ++i) {
                                Poly sp; if (!expand_p(ap->param(i), sp, depth + 1)) return false;
                                add_p(out, sp, Rational::mone());
                            }
                            return out.size() <= 64;
                        }
                        if (fn2 == smtlib::MUL && ap->num_params() <= 6) {
                            Poly acc; acc[{}] = Rational::one();
                            for (Term* ch : ap->parameters()) {
                                Poly sp; if (!expand_p(ch, sp, depth + 1)) return false;
                                acc = mul_p(acc, sp);
                                if (acc.size() > 64) return false;
                            }
                            out = std::move(acc);
                            return true;
                        }
                    }
                    out[{e}] = Rational::one();
                    return true;
                };
                Poly pa, pb;
                if (expand_p(ea, pa, 0) && expand_p(eb, pb, 0) && pa == pb) {
                    return pt.axiom(ResoluteRule::POLY_MUL, std::array<Term*, 1>{t});
                }
            }
        }
        return nullptr;
    };
    prove_false_term = [&](Term* t, int depth) -> Term* {
        if (!t || depth > 16) return nullptr;
        t = unwrap_annot_local(t);
        if (t == th_.false_term()) return pt.axiom(ResoluteRule::FALSE_MINUS, std::array<Term*, 1>{mk_raw_not(t)});
        if (t->is_application()) {
            auto* app = t->as_app();
            std::string_view fn = app->function()->name();
            if (fn == smtlib::NOT && app->num_params() == 1) {
                return prove_true_term(app->param(0), depth + 1);
            }
            if (fn == smtlib::AND) {
                for (Term* p : app->parameters()) {
                    if (Term* npf = prove_false_term(p, depth + 1)) {
                        return pt.resolve(p, npf, pt.axiom(ResoluteRule::AND_MINUS, std::array<Term*, 2>{mk_raw_not(t), p}));
                    }
                }
            }
            if (fn == smtlib::OR) {
                std::vector<Term*> ax{mk_raw_not(t)};
                std::vector<std::pair<Term*, Term*>> ch;
                for (Term* p : app->parameters()) {
                    Term* npf = prove_false_term(p, depth + 1);
                    if (!npf) return nullptr;
                    ax.push_back(p);
                    ch.emplace_back(p, npf);
                }
                Term* cur_pf = pt.axiom(ResoluteRule::OR_MINUS, ax);
                for (const auto& [p, npf] : ch) cur_pf = pt.resolve(p, npf, cur_pf);
                return cur_pf;
            }
            if (fn == smtlib::IMPLIES && app->num_params() >= 2) {
                std::vector<Term*> ax{mk_raw_not(t)};
                std::vector<std::pair<Term*, Term*>> ch;
                for (size_t i = 0; i + 1 < app->num_params(); ++i) {
                    Term* p = app->param(i);
                    Term* ppf = prove_true_term(p, depth + 1);
                    if (!ppf) return nullptr;
                    ax.push_back(mk_raw_not(p));
                    ch.emplace_back(p, ppf);
                }
                Term* last = app->param(app->num_params() - 1);
                Term* npf = prove_false_term(last, depth + 1);
                if (!npf) return nullptr;
                ax.push_back(last);
                ch.emplace_back(last, npf);
                Term* cur_pf = pt.axiom(ResoluteRule::IMP_MINUS, ax);
                for (const auto& [p, cpf] : ch) cur_pf = pt.resolve(p, cpf, cur_pf);
                return cur_pf;
            }
        }
        Term *a = nullptr, *b = nullptr;
        if (is_eq_pair_local(t, a, b) &&
            a->sort()->real_sort()->is_numeric_sort() && b->sort()->real_sort()->is_numeric_sort()) {
            SMTAffineTerm d = SMTAffineTerm::from_term(a);
            d.add(Rational::mone(), SMTAffineTerm::from_term(b));
            if (d.is_constant() && !d.constant().is_zero()) {
                if (b->id() < a->id()) d.negate();
                return pt.axiom(ResoluteRule::FARKAS, std::array<Term*, 1>{mk_raw_not(t)},
                                d.constant().signum() > 0 ? "1" : "-1");
            }
        }
        SMTAffineTerm aff; bool st = false;
        if (negated_arith_to_affine_local(t, aff, st) &&
            aff.is_constant() && (aff.constant().signum() > 0 || (aff.constant().signum() == 0 && st))) {
            return pt.axiom(ResoluteRule::FARKAS, std::array<Term*, 1>{mk_raw_not(t)}, "1");
        }
        return nullptr;
    };

    Term* pf = nullptr;
    if (lit == false_lit_) {
        Term* r1 = mk_raw_not(raw_top);
        if (base_pf) {
            Term* raw2[2] = {r1, t3};
            pf = try_bridge_clause_proof(base_pf, raw2, {la.negate()});
            if (!pf) {
                if (Term* npf = prove_false_term(t3, 0)) {
                    pf = pt.resolve(t3, npf, base_pf);
                }
            }
        }
        if (!pf) {
            pf = pt.axiom(ResoluteRule::ORACLE, std::array<Term*, 1>{r1}, "assumptionPreproc");
        }
        add_clause({la.negate()}, nullptr, raw_top, pf, std::span<Term* const>(&r1, 1));
    } else {
        Term* l_term = unwrap_annot_local(lit.get_smt_formula(th_));
        Term* r2[2] = {mk_raw_not(raw_top), l_term};
        if (base_pf) {
            if (t3 == l_term) {
                pf = base_pf;
            } else {
                Term* raw2[2] = {mk_raw_not(raw_top), t3};
                pf = try_bridge_clause_proof(base_pf, raw2, {la.negate(), lit});
            }
        }
        if (!pf) {
            pf = pt.axiom(ResoluteRule::ORACLE, std::array<Term*, 2>{r2[0], r2[1]}, "assumptionPreproc");
        }
        add_clause({la.negate(), lit}, nullptr, raw_top, pf, r2);
    }
    return la;
}

Literal Clausifier::lookup_or_emit_gate(Term* orig, GateOp op, std::vector<Literal> norm_lits,
                                        bool flip, bool need_pos, bool need_neg,
                                        const SourceAnnotation* source) {
    GateKey key;
    key.op = op;
    key.lits.reserve(norm_lits.size());
    for (Literal l : norm_lits) key.lits.push_back(l.raw());

    bool eff_pos = flip ? need_neg : need_pos;
    bool eff_neg = flip ? need_pos : need_neg;

    auto it = gate_cache_.find(key);
    if (it != gate_cache_.end()) {
        ++gate_cache_hits_;
        Literal p = it->second.lit;
        uint8_t old_f = it->second.flags;
        bool do_pos = eff_pos && ((old_f & 1u) == 0);
        bool do_neg = eff_neg && ((old_f & 2u) == 0);
        if (do_pos || do_neg) {
            gate_cache_undo_.emplace_back(key, old_f);
            if (do_pos) it->second.flags |= 1u;
            if (do_neg) it->second.flags |= 2u;
            if (op == GateOp::AND) {
                if (do_pos) {
                    for (Literal sl : norm_lits) add_clause({p.negate(), sl}, source, orig);
                }
                if (do_neg) {
                    std::vector<Literal> cl{p};
                    for (Literal sl : norm_lits) cl.push_back(sl.negate());
                    add_clause(std::move(cl), source, orig);
                }
            } else if (op == GateOp::XOR2) {
                Literal a = norm_lits[0];
                Literal b = norm_lits[1];
                if (do_pos) {
                    add_clause({p.negate(), a.negate(), b.negate()}, source, orig);
                    add_clause({p.negate(), a, b}, source, orig);
                }
                if (do_neg) {
                    add_clause({p, a.negate(), b}, source, orig);
                    add_clause({p, a, b.negate()}, source, orig);
                }
            } else { // GateOp::ITE
                Literal c = norm_lits[0];
                Literal t = norm_lits[1];
                Literal e = norm_lits[2];
                if (do_pos) {
                    add_clause({p.negate(), c.negate(), t}, source, orig);
                    add_clause({p.negate(), c, e}, source, orig);
                }
                if (do_neg) {
                    add_clause({p, c.negate(), t.negate()}, source, orig);
                    add_clause({p, c, e.negate()}, source, orig);
                }
            }
        }
        Literal res = flip ? p.negate() : p;
        if (lit_cache_.find(orig) == lit_cache_.end()) {
            lit_cache_[orig] = res;
            lit_cache_order_.push_back(orig);
        }
        return res;
    }

    BooleanVarAtom* v = engine_.create_bool_var(orig);
    Literal p = v->get_pos_lit();
    uint8_t new_f = static_cast<uint8_t>((eff_pos ? 1u : 0u) | (eff_neg ? 2u : 0u));
    gate_cache_.emplace(key, GateEntry{p, new_f});
    gate_cache_undo_.emplace_back(std::move(key), static_cast<uint8_t>(0xFFu));

    if (op == GateOp::AND) {
        if (eff_pos) {
            for (Literal sl : norm_lits) add_clause({p.negate(), sl}, source, orig);
        }
        if (eff_neg) {
            std::vector<Literal> cl{p};
            for (Literal sl : norm_lits) cl.push_back(sl.negate());
            add_clause(std::move(cl), source, orig);
        }
    } else if (op == GateOp::XOR2) {
        Literal a = norm_lits[0];
        Literal b = norm_lits[1];
        if (eff_pos) {
            add_clause({p.negate(), a.negate(), b.negate()}, source, orig);
            add_clause({p.negate(), a, b}, source, orig);
        }
        if (eff_neg) {
            add_clause({p, a.negate(), b}, source, orig);
            add_clause({p, a, b.negate()}, source, orig);
        }
    } else { // GateOp::ITE
        Literal c = norm_lits[0];
        Literal t = norm_lits[1];
        Literal e = norm_lits[2];
        if (eff_pos) {
            add_clause({p.negate(), c.negate(), t}, source, orig);
            add_clause({p.negate(), c, e}, source, orig);
        }
        if (eff_neg) {
            add_clause({p, c.negate(), t.negate()}, source, orig);
            add_clause({p, c, e.negate()}, source, orig);
        }
    }

    Literal res = flip ? p.negate() : p;
    if (lit_cache_.find(orig) == lit_cache_.end()) {
        lit_cache_[orig] = res;
        lit_cache_order_.push_back(orig);
    }
    return res;
}

bool Clausifier::try_encode_cached_gate(Term* f, bool need_pos, bool need_neg,
                                        const SourceAnnotation* source, Literal& out_lit) {
    if (!f->is_application()) return false;
    uint8_t req = static_cast<uint8_t>((need_pos ? 1u : 0u) | (need_neg ? 2u : 0u));
    if (auto lit_it = lit_cache_.find(f); lit_it != lit_cache_.end()) {
        auto df_it = def_flags_.find(f);
        if (df_it != def_flags_.end() && (df_it->second & req) == req) {
            out_lit = lit_it->second;
            return true;
        }
        // Keep the already-cached literal for `f` instead of letting lookup_or_emit_gate
        // mint a second literal under a different gate key when polarities are upgraded.
        return false;
    }
    auto record_gate_lit = [&](Literal res) {
        if (lit_cache_.find(f) == lit_cache_.end()) {
            lit_cache_[f] = res;
            lit_cache_order_.push_back(f);
        }
        uint8_t& flags = def_flags_[f];
        if ((flags & req) != req) {
            def_flags_undo_.emplace_back(f, flags);
            flags |= req;
        }
    };
    auto* app = f->as_app();
    if (app->function()->is_uninterpreted() && !app->function()->is_tester()) {
        return false;
    }
    std::string_view name = app->function()->name();
    auto ps = app->parameters();

    auto is_cc_bool = [](Term* t) noexcept {
        return t->is_application() && t->as_app()->num_params() > 0 &&
               (t->as_app()->function()->name() == smtlib::SELECT ||
                t->as_app()->function()->is_uninterpreted());
    };

    auto lit_det_key = [](Literal l) noexcept -> uint64_t {
        DPLLAtom* a = l.get_atom();
        return a ? ((a->seq_id() << 1) | (l.is_negated() ? 1ULL : 0ULL))
                 : (l.is_negated() ? 1ULL : 0ULL);
    };

    auto canon_and = [&](std::vector<Literal> lits, bool flip) -> Literal {
        std::sort(lits.begin(), lits.end(), [&](Literal x, Literal y) {
            return lit_det_key(x) < lit_det_key(y);
        });
        std::vector<Literal> uniq;
        uniq.reserve(lits.size());
        for (Literal l : lits) {
            if (l == false_lit_) return flip ? true_lit_ : false_lit_;
            if (l == true_lit_) continue;
            if (!uniq.empty() && uniq.back() == l) continue;
            if (!uniq.empty() && uniq.back() == l.negate()) return flip ? true_lit_ : false_lit_;
            uniq.push_back(l);
        }
        if (uniq.empty()) return flip ? false_lit_ : true_lit_;
        if (uniq.size() == 1) return flip ? uniq[0].negate() : uniq[0];
        return lookup_or_emit_gate(f, GateOp::AND, std::move(uniq), flip, need_pos, need_neg, source);
    };

    auto canon_xor2 = [&](Literal a, Literal b, bool flip) -> Literal {
        bool neg_flip = false;
        if (a.is_negated()) { a = a.negate(); neg_flip = !neg_flip; }
        if (b.is_negated()) { b = b.negate(); neg_flip = !neg_flip; }
        bool eff_flip = flip ^ neg_flip;
        if (a == b) return eff_flip ? true_lit_ : false_lit_;
        if (a == true_lit_) return eff_flip ? b : b.negate();
        if (b == true_lit_) return eff_flip ? a : a.negate();
        if (a == false_lit_) return eff_flip ? b.negate() : b;
        if (b == false_lit_) return eff_flip ? a.negate() : a;
        if (lit_det_key(b) < lit_det_key(a)) std::swap(a, b);
        return lookup_or_emit_gate(f, GateOp::XOR2, {a, b}, eff_flip, need_pos, need_neg, source);
    };

    if (name == smtlib::AND && !ps.empty()) {
        std::vector<Literal> lits;
        lits.reserve(ps.size());
        for (Term* sub : ps) lits.push_back(get_literal(sub, need_pos, need_neg, source));
        out_lit = canon_and(std::move(lits), false);
        record_gate_lit(out_lit);
        return true;
    }
    if (name == smtlib::OR && !ps.empty()) {
        std::vector<Literal> lits;
        lits.reserve(ps.size());
        for (Term* sub : ps) lits.push_back(get_literal(sub, need_pos, need_neg, source).negate());
        out_lit = canon_and(std::move(lits), true);
        record_gate_lit(out_lit);
        return true;
    }
    if (name == smtlib::IMPLIES && ps.size() >= 2) {
        std::vector<Literal> lits;
        lits.reserve(ps.size());
        for (size_t i = 0; i + 1 < ps.size(); ++i) {
            lits.push_back(get_literal(ps[i], need_neg, need_pos, source));
        }
        lits.push_back(get_literal(ps.back(), need_pos, need_neg, source).negate());
        out_lit = canon_and(std::move(lits), true);
        record_gate_lit(out_lit);
        return true;
    }
    if (name == smtlib::XOR && ps.size() == 2) {
        Literal a = get_literal(ps[0], true, true, source);
        Literal b = get_literal(ps[1], true, true, source);
        out_lit = canon_xor2(a, b, false);
        record_gate_lit(out_lit);
        return true;
    }
    if (name == smtlib::EQUALS && ps.size() == 2 && ps[0]->sort()->is_bool_sort() &&
        !is_cc_bool(ps[0]) && !is_cc_bool(ps[1])) {
        Literal a = get_literal(ps[0], true, true, source);
        Literal b = get_literal(ps[1], true, true, source);
        out_lit = canon_xor2(a, b, true);
        record_gate_lit(out_lit);
        return true;
    }
    if (name == smtlib::ITE && ps.size() == 3) {
        Literal c = get_literal(ps[0], true, true, source);
        Literal t = get_literal(ps[1], need_pos, need_neg, source);
        Literal e = get_literal(ps[2], need_pos, need_neg, source);
        if (c == true_lit_) out_lit = t;
        else if (c == false_lit_) out_lit = e;
        else if (t == e) out_lit = t;
        else if (t == true_lit_) out_lit = canon_and({c.negate(), e.negate()}, true);
        else if (e == false_lit_) out_lit = canon_and({c, t}, false);
        else if (t == false_lit_) out_lit = canon_and({c.negate(), e}, false);
        else if (e == true_lit_) out_lit = canon_and({c, t.negate()}, true);
        else if (t == e.negate()) out_lit = canon_xor2(c, e, false);
        else if (c == t) out_lit = canon_and({c.negate(), e.negate()}, true);
        else if (c == t.negate()) out_lit = canon_and({c.negate(), e}, false);
        else if (c == e) out_lit = canon_and({c, t}, false);
        else if (c == e.negate()) out_lit = canon_and({c, t.negate()}, true);
        else {
            bool flip = false;
            if (c.is_negated()) { c = c.negate(); std::swap(t, e); }
            if (t.is_negated()) { t = t.negate(); e = e.negate(); flip = true; }
            out_lit = lookup_or_emit_gate(f, GateOp::ITE, {c, t, e}, flip, need_pos, need_neg, source);
        }
        record_gate_lit(out_lit);
        return true;
    }
    return false;
}

void Clausifier::push() {
    incomplete_marks_.emplace_back(saw_incomplete_, saw_nonquant_incomplete_);
    lit_cache_marks_.push_back(lit_cache_order_.size());
    def_flags_marks_.push_back(def_flags_undo_.size());
    gate_cache_marks_.push_back(gate_cache_undo_.size());
    ite_proxy_marks_.push_back(ite_proxy_order_.size());
    arith_aux_marks_.push_back(arith_aux_order_.size());
    lift_cache_marks_.push_back(lift_cache_order_.size());
    div_marks_.push_back(div_order_.size());
    bv2int_.push();
}

void Clausifier::pop() {
    bv2int_.pop();
    if (!incomplete_marks_.empty()) {
        auto [si, sni] = incomplete_marks_.back();
        incomplete_marks_.pop_back();
        saw_incomplete_ = si;
        saw_nonquant_incomplete_ = sni;
    }
    size_t gcm = gate_cache_marks_.back(); gate_cache_marks_.pop_back();
    while (gate_cache_undo_.size() > gcm) {
        auto [k, old_f] = std::move(gate_cache_undo_.back());
        gate_cache_undo_.pop_back();
        if (old_f == 0xFFu) {
            gate_cache_.erase(k);
        } else if (auto it = gate_cache_.find(k); it != gate_cache_.end()) {
            it->second.flags = old_f;
        }
    }
    size_t dfm = def_flags_marks_.back(); def_flags_marks_.pop_back();
    while (def_flags_undo_.size() > dfm) {
        auto [t, old_f] = def_flags_undo_.back();
        def_flags_undo_.pop_back();
        if (old_f == 0) def_flags_.erase(t);
        else def_flags_[t] = old_f;
    }
    size_t lm = lit_cache_marks_.back(); lit_cache_marks_.pop_back();
    while (lit_cache_order_.size() > lm) {
        Term* t = lit_cache_order_.back();
        lit_cache_order_.pop_back();
        lit_cache_.erase(t);
        def_flags_.erase(t);
    }
    size_t im = ite_proxy_marks_.back(); ite_proxy_marks_.pop_back();
    while (ite_proxy_order_.size() > im) {
        ite_proxy_map_.erase(ite_proxy_order_.back());
        ite_proxy_order_.pop_back();
    }
    size_t am = arith_aux_marks_.back(); arith_aux_marks_.pop_back();
    while (arith_aux_order_.size() > am) {
        arith_aux_map_.erase(arith_aux_order_.back());
        arith_aux_order_.pop_back();
    }
    size_t lfm = lift_cache_marks_.back(); lift_cache_marks_.pop_back();
    while (lift_cache_order_.size() > lfm) {
        lift_cache_.erase(lift_cache_order_.back());
        lift_cache_order_.pop_back();
    }
    size_t dm = div_marks_.back(); div_marks_.pop_back();
    while (div_order_.size() > dm) {
        Term* t = div_order_.back().term;
        div_order_.pop_back();
        auto it = div_atoms_.find(t);
        if (it != div_atoms_.end() && !it->second.empty()) {
            it->second.pop_back();
            if (it->second.empty()) div_atoms_.erase(it);
        }
    }
}

std::vector<std::pair<Term*, Term*>> Clausifier::aux_definitions() const {
    std::vector<std::pair<Term*, Term*>> out;
    auto push_if_nullary_aux = [&](Term* proxy, Term* orig) {
        if (!proxy || !orig || !proxy->is_application()) return;
        auto* app = proxy->as_app();
        if (app->num_params() != 0) return;
        std::string_view nm = app->function()->name();
        if (nm.empty() || nm[0] != '@') return;
        out.emplace_back(proxy, orig);
    };
    for (Term* orig : ite_proxy_order_) {
        if (auto it = ite_proxy_map_.find(orig); it != ite_proxy_map_.end()) {
            push_if_nullary_aux(it->second, orig);
        }
    }
    for (Term* orig : arith_aux_order_) {
        if (auto it = arith_aux_map_.find(orig); it != arith_aux_map_.end()) {
            push_if_nullary_aux(it->second, orig);
        }
    }
    return out;
}

void Clausifier::reset() {
    lit_cache_.clear();
    lit_cache_order_.clear();
    lit_cache_marks_.clear();
    def_flags_.clear();
    def_flags_undo_.clear();
    def_flags_marks_.clear();
    gate_cache_.clear();
    gate_cache_undo_.clear();
    gate_cache_marks_.clear();
    gate_cache_hits_ = 0;
    ite_proxy_map_.clear();
    ite_proxy_order_.clear();
    ite_proxy_marks_.clear();
    arith_aux_map_.clear();
    arith_aux_order_.clear();
    arith_aux_marks_.clear();
    lift_cache_.clear();
    lift_cache_order_.clear();
    lift_cache_marks_.clear();
    div_atoms_.clear();
    div_order_.clear();
    div_marks_.clear();
    quant_registered_.clear();
    bv2int_.reset();
    saw_incomplete_ = false;
    saw_nonquant_incomplete_ = false;
    incomplete_marks_.clear();
    skolem_ctr_ = ite_ctr_ = aux_ctr_ = 0;
}

} // namespace helix
