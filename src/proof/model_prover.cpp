#include "proof/model_prover.hpp"
#include "convert/smt_affine_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "proof/resolute_rules.hpp"

#include <functional>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix {

namespace {

bool is_reserved_meta_name(Theory& th, std::string_view name) {
    if (name == "true" || name == "false" || name == "not" || name == "and" ||
        name == "or" || name == "xor" || name == "=>" || name == "=" ||
        name == "distinct" || name == "ite" || name == "+" || name == "-" ||
        name == "*" || name == "/" || name == "div" || name == "mod" ||
        name == "<" || name == "<=" || name == ">" || name == ">=" ||
        name == "select" || name == "store" || name == "to_real" || name == "to_int") {
        return true;
    }
    (void)th;
    return false;
}

} // namespace

RewriteProofResult ModelProver::simplify_with_proof(Theory& th, Term* term) {
    if (!term) return {nullptr, nullptr};
    Sort* bs = th.bool_sort();
    Sort* p1[1] = {bs};
    Sort* p3[3] = {bs, bs, bs};
    FunctionSymbol* axiom_fn = th.get_or_create_instantiated_fun("axiom", {}, p1, bs, FunctionSymbol::INTERNAL);
    FunctionSymbol* res_fn = th.get_or_create_instantiated_fun("res", {}, p3, bs, FunctionSymbol::INTERNAL);

    auto mk_axiom = [&](std::string_view rule, Term* clause) -> Term* {
        Annotation ann{th.intern_string(rule), std::monostate{}};
        return th.term(axiom_fn, th.annotated_term({&ann, 1}, clause));
    };

    auto mk_or_raw = [&](const std::vector<Term*>& lits) -> Term* {
        if (lits.empty()) return th.false_term();
        if (lits.size() == 1) return lits[0];
        return th.term(th.or_fun(), lits);
    };

    auto mk_eq_term = [&](Term* a, Term* b) -> Term* {
        FunctionSymbol* eqf = th.get_equals_fun(a->sort()->real_sort());
        return th.term(eqf, a, b);
    };

    auto mk_eq_axiom = [&](std::string_view rule, Term* orig, Term* simp) -> Term* {
        return mk_axiom(rule, mk_eq_term(orig, simp));
    };

    auto mk_res = [&](Term* piv, Term* p1_pf, Term* p2_pf) -> Term* {
        return th.term(res_fn, piv, p1_pf, p2_pf);
    };

    auto mk_trans = [&](Term* a, Term* b, Term* c, Term* pf_ab, Term* pf_bc) -> Term* {
        if (a == b) return pf_bc;
        if (b == c) return pf_ab;
        Term* eq_ab = mk_eq_term(a, b);
        Term* eq_bc = mk_eq_term(b, c);
        Term* eq_ac = mk_eq_term(a, c);
        Term* ax = mk_axiom(":trans", mk_or_raw({th.term(th.not_fun(), eq_ab),
                                                 th.term(th.not_fun(), eq_bc),
                                                 eq_ac}));
        Term* s1 = mk_res(eq_ab, pf_ab, ax);
        return mk_res(eq_bc, pf_bc, s1);
    };

    auto mk_cong = [&](FunctionSymbol* fn,
                       const std::vector<Term*>& orig_args,
                       const std::vector<RewriteProofResult>& child_res,
                       Term* orig_t,
                       Term* simp_t) -> Term* {
        if (orig_t == simp_t) return mk_eq_axiom(":refl", orig_t, orig_t);
        std::vector<Term*> cl;
        std::vector<std::pair<Term*, Term*>> changed_pfs;
        for (size_t i = 0; i < orig_args.size(); ++i) {
            if (orig_args[i] != child_res[i].simplified) {
                Term* eq_i = mk_eq_term(orig_args[i], child_res[i].simplified);
                cl.push_back(th.term(th.not_fun(), eq_i));
                changed_pfs.emplace_back(eq_i, child_res[i].eq_proof);
            }
        }
        (void)fn;
        cl.push_back(mk_eq_term(orig_t, simp_t));
        Term* pf = mk_axiom(":cong", mk_or_raw(cl));
        for (const auto& [eq_i, ch_pf] : changed_pfs) {
            pf = mk_res(eq_i, ch_pf, pf);
        }
        return pf;
    };

    std::unordered_map<Term*, RewriteProofResult, TermPtrHash, TermPtrEq> memo;
    std::function<RewriteProofResult(Term*)> go = [&](Term* t) -> RewriteProofResult {
        if (!t) return {nullptr, nullptr};
        if (auto it = memo.find(t); it != memo.end()) return it->second;
        RewriteProofResult res{t, mk_eq_axiom(":refl", t, t)};

        if (t->is_annotated()) {
            Term* inner = t->as_annot()->subterm();
            auto sub = go(inner);
            Term* del_pf = mk_eq_axiom(":del!", t, inner);
            res = {sub.simplified, mk_trans(t, inner, sub.simplified, del_pf, sub.eq_proof)};
        } else if (t->is_application()) {
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            std::vector<Term*> orig_args;
            std::vector<Term*> new_args;
            std::vector<RewriteProofResult> child_res;
            orig_args.reserve(app->num_params());
            new_args.reserve(app->num_params());
            child_res.reserve(app->num_params());
            bool changed = false;
            for (Term* p : app->parameters()) {
                orig_args.push_back(p);
                auto sr = go(p);
                if (sr.simplified != p) changed = true;
                new_args.push_back(sr.simplified);
                child_res.push_back(sr);
            }
            Term* cur = changed ? th.term(fn, new_args) : t;
            Term* cong_pf = changed ? mk_cong(fn, orig_args, child_res, t, cur) : mk_eq_axiom(":refl", t, t);
            std::string_view name = fn->name();

            if (name == smtlib::ITE && new_args.size() == 3) {
                if (new_args[0] == th.true_term()) {
                    Term* outer_pf = mk_eq_axiom(":ite1", cur, new_args[1]);
                    res = {new_args[1], mk_trans(t, cur, new_args[1], cong_pf, outer_pf)};
                } else if (new_args[0] == th.false_term()) {
                    Term* outer_pf = mk_eq_axiom(":ite2", cur, new_args[2]);
                    res = {new_args[2], mk_trans(t, cur, new_args[2], cong_pf, outer_pf)};
                } else if (new_args[1] == new_args[2]) {
                    Term* c = new_args[0];
                    Term* eq_ct = mk_eq_term(cur, new_args[1]);
                    Term* pf1 = mk_axiom(":ite1", mk_or_raw({th.term(th.not_fun(), c), eq_ct}));
                    Term* pf2 = mk_axiom(":ite2", mk_or_raw({c, eq_ct}));
                    Term* outer_pf = mk_res(c, pf2, pf1);
                    res = {new_args[1], mk_trans(t, cur, new_args[1], cong_pf, outer_pf)};
                } else if (changed) {
                    res = {cur, cong_pf};
                }
            } else if (name == smtlib::NOT && new_args.size() == 1) {
                Term* s = new_args[0];
                if (s == th.true_term()) {
                    Term* outer_pf = mk_eq_axiom(":not-", cur, th.false_term());
                    res = {th.false_term(), mk_trans(t, cur, th.false_term(), cong_pf, outer_pf)};
                } else if (s == th.false_term()) {
                    Term* outer_pf = mk_eq_axiom(":not+", cur, th.true_term());
                    res = {th.true_term(), mk_trans(t, cur, th.true_term(), cong_pf, outer_pf)};
                } else if (changed) {
                    res = {cur, cong_pf};
                }
            } else if (name == smtlib::EQUALS && new_args.size() == 2 && new_args[0] == new_args[1]) {
                Term* eq_true = mk_eq_axiom(":=+", cur, th.true_term());
                // Prefer pure :refl proof if `cur` is directly (= x x) -> true
                (void)eq_true;
                Term* r_ax = mk_axiom(":refl", mk_eq_term(new_args[0], new_args[0]));
                Term* iff_ax = mk_axiom(":=+1", mk_or_raw({mk_eq_term(cur, th.true_term()),
                                                           th.term(th.not_fun(), cur)}));
                Term* outer_pf = mk_res(cur, r_ax, iff_ax);
                res = {th.true_term(), mk_trans(t, cur, th.true_term(), cong_pf, outer_pf)};
            } else if ((name == smtlib::PLUS || name == smtlib::MINUS || name == smtlib::MUL) &&
                       cur->sort()->is_numeric_sort()) {
                SMTAffineTerm aff = SMTAffineTerm::from_term(cur);
                if (!cur->sort()->is_int_sort() || aff.is_integral()) {
                    Term* norm = aff.to_term(th, cur->sort());
                    if (norm != cur) {
                        Term* outer_pf = mk_eq_axiom(":poly+", cur, norm);
                        res = {norm, mk_trans(t, cur, norm, cong_pf, outer_pf)};
                    } else if (changed) {
                        res = {cur, cong_pf};
                    }
                } else if (changed) {
                    res = {cur, cong_pf};
                }
            } else if (changed) {
                res = {cur, cong_pf};
            }
        }
        memo[t] = res;
        return res;
    };
    return go(term);
}

bool ModelProver::check_model_proof(Theory& th,
                                    const std::vector<Term*>& assertions,
                                    Term* proof_term,
                                    std::string& out_error) {
    if (!proof_term) {
        out_error = "Null model proof term";
        return false;
    }
    Term* cur = proof_term;
    std::unordered_set<std::string> seen_refine;
    while (cur && cur->is_annotated()) {
        bool is_refine = false;
        for (const auto& an : cur->as_annot()->annotations()) {
            if (an.key == ":refine-fun" || an.key == ":define-fun") {
                is_refine = true;
                if (std::holds_alternative<std::string_view>(an.value)) {
                    std::string fn_name(std::get<std::string_view>(an.value));
                    if (!fn_name.empty()) {
                        if (is_reserved_meta_name(th, fn_name)) {
                            out_error = std::string(an.key) + " attempts to shadow built-in symbol: " + fn_name;
                            return false;
                        }
                        if (!seen_refine.insert(fn_name).second) {
                            out_error = "Duplicate " + std::string(an.key) + " definition: " + fn_name;
                            return false;
                        }
                    }
                }
                break;
            }
        }
        if (!is_refine) break;
        cur = cur->as_annot()->subterm();
    }
    std::vector<Term*> conclusion;
    if (!ResoluteChecker::check_conclusion(th, proof_term, conclusion, out_error, nullptr, false)) {
        return false;
    }
    if (conclusion.size() != 1) {
        out_error = "Model proof must derive a unit equality clause";
        return false;
    }
    Term* body = conclusion[0];
    if (!body || !body->is_application() || body->as_app()->function()->name() != smtlib::EQUALS ||
        body->as_app()->num_params() != 2) {
        out_error = "Model proof must derive an equality (= assertions simplified)";
        return false;
    }
    Term* expected = assertions.empty() ? th.true_term()
                   : (assertions.size() == 1 ? assertions[0] : th.mk_and(assertions));
    Term* lhs = body->as_app()->param(0);
    Term* rhs = body->as_app()->param(1);
    if (lhs != expected && rhs != expected) {
        out_error = "Model proof equality does not match asserted conjunction";
        return false;
    }
    Term* simp = (lhs == expected) ? rhs : lhs;
    if (expected == th.true_term() && simp != th.true_term()) {
        out_error = "Model proof simplified `true` to non-true term";
        return false;
    }
    return true;
}

} // namespace helix
