#include "convert/clausifier.hpp"
#include "convert/clausifier_internal.hpp"
#include "convert/core_preproc.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "proof/proof_tracker.hpp"
#include "proof/resolute_rules.hpp"

#include <algorithm>
#include <functional>

namespace helix {

namespace {

bool is_app_named_local(Term* t, std::string_view name) {
    t = unwrap_annot_local(t);
    return t && t->is_application() && t->as_app()->function()->name() == name;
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
