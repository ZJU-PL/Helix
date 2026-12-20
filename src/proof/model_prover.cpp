#include "proof/model_prover.hpp"
#include "convert/smt_affine_term.hpp"
#include "logic/smtlib_constants.hpp"

#include <functional>
#include <unordered_map>
#include <vector>

namespace smtinterpol {

RewriteProofResult ModelProver::simplify_with_proof(Theory& th, Term* term) {
    if (!term) return {nullptr, nullptr};
    Sort* bs = th.bool_sort();
    Sort* p1[1] = {bs};
    FunctionSymbol* axiom_fn = th.get_or_create_instantiated_fun("axiom", {}, p1, bs, FunctionSymbol::INTERNAL);

    auto mk_eq_axiom = [&](std::string_view rule, Term* orig, Term* simp) -> Term* {
        Annotation ann{th.intern_string(rule), std::monostate{}};
        FunctionSymbol* eqf = th.get_equals_fun(orig->sort()->real_sort());
        return th.term(axiom_fn, th.annotated_term({&ann, 1}, th.term(eqf, orig, simp)));
    };

    std::unordered_map<Term*, RewriteProofResult, TermPtrHash, TermPtrEq> memo;
    std::function<RewriteProofResult(Term*)> go = [&](Term* t) -> RewriteProofResult {
        if (!t) return {nullptr, nullptr};
        if (auto it = memo.find(t); it != memo.end()) return it->second;
        RewriteProofResult res{t, mk_eq_axiom(":refl", t, t)};

        if (t->is_annotated()) {
            auto sub = go(t->as_annot()->subterm());
            res = {sub.simplified, mk_eq_axiom(":del!", t, sub.simplified)};
        } else if (t->is_application()) {
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            std::vector<Term*> new_args;
            bool changed = false;
            for (Term* p : app->parameters()) {
                auto sr = go(p);
                if (sr.simplified != p) changed = true;
                new_args.push_back(sr.simplified);
            }
            Term* cur = changed ? th.term(fn, new_args) : t;
            std::string_view name = fn->name();

            if (name == smtlib::ITE && new_args.size() == 3) {
                if (new_args[0] == th.true_term()) {
                    res = {new_args[1], mk_eq_axiom(":ite1", t, new_args[1])};
                } else if (new_args[0] == th.false_term()) {
                    res = {new_args[2], mk_eq_axiom(":ite2", t, new_args[2])};
                } else if (new_args[1] == new_args[2]) {
                    res = {new_args[1], mk_eq_axiom(":cong", t, new_args[1])};
                } else if (changed) {
                    res = {cur, mk_eq_axiom(":cong", t, cur)};
                }
            } else if (name == smtlib::NOT && new_args.size() == 1) {
                Term* s = new_args[0];
                if (s == th.true_term()) res = {th.false_term(), mk_eq_axiom(":not-", t, th.false_term())};
                else if (s == th.false_term()) res = {th.true_term(), mk_eq_axiom(":not+", t, th.true_term())};
                else if (changed) res = {cur, mk_eq_axiom(":cong", t, cur)};
            } else if (name == smtlib::EQUALS && new_args.size() == 2 && new_args[0] == new_args[1]) {
                res = {th.true_term(), mk_eq_axiom(":refl", t, th.true_term())};
            } else if ((name == smtlib::PLUS || name == smtlib::MINUS || name == smtlib::MUL) &&
                       cur->sort()->is_numeric_sort()) {
                SMTAffineTerm aff = SMTAffineTerm::from_term(cur);
                if (!cur->sort()->is_int_sort() || aff.is_integral()) {
                    Term* norm = aff.to_term(th, cur->sort());
                    if (norm != t) {
                        res = {norm, mk_eq_axiom(":poly+", t, norm)};
                    }
                }
            } else if (changed) {
                res = {cur, mk_eq_axiom(":cong", t, cur)};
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
    std::unordered_map<std::string, bool> seen_refine;
    while (cur && cur->is_annotated()) {
        bool is_refine = false;
        for (const auto& an : cur->as_annot()->annotations()) {
            if (an.key == ":refine-fun" || an.key == ":define-fun") {
                is_refine = true;
                if (std::holds_alternative<std::string_view>(an.value)) {
                    std::string fn_name(std::get<std::string_view>(an.value));
                    if (!fn_name.empty() && !seen_refine.emplace(fn_name, true).second) {
                        out_error = "Duplicate " + std::string(an.key) + " definition: " + fn_name;
                        return false;
                    }
                }
                break;
            }
        }
        if (!is_refine) break;
        cur = cur->as_annot()->subterm();
    }
    if (!cur || !cur->is_application() || cur->as_app()->function()->name() != "axiom" ||
        cur->as_app()->num_params() != 1) {
        out_error = "Malformed model proof root (expected axiom node)";
        return false;
    }
    Term* body = cur->as_app()->param(0);
    if (body->is_annotated()) {
        bool valid_rule = false;
        for (const auto& an : body->as_annot()->annotations()) {
            std::string_view k = an.key;
            if (k == ":refl" || k == ":del!" || k == ":ite1" || k == ":ite2" ||
                k == ":not+" || k == ":not-" || k == ":poly+" || k == ":cong" ||
                k == ":trans" || k == ":symm") {
                valid_rule = true;
                break;
            }
        }
        if (!valid_rule) {
            out_error = "Model proof axiom uses invalid simplification rule";
            return false;
        }
        body = body->as_annot()->subterm();
    } else {
        out_error = "Model proof axiom missing rule annotation";
        return false;
    }
    if (!body || !body->is_application() || body->as_app()->function()->name() != smtlib::EQUALS ||
        body->as_app()->num_params() != 2) {
        out_error = "Model proof axiom must derive an equality (= assertions simplified)";
        return false;
    }
    Term* expected = assertions.empty() ? th.true_term()
                   : (assertions.size() == 1 ? assertions[0] : th.mk_and(assertions));
    if (body->as_app()->param(0) != expected) {
        out_error = "Model proof LHS does not match asserted conjunction";
        return false;
    }
    if (expected == th.true_term() && body->as_app()->param(1) != th.true_term()) {
        out_error = "Model proof simplified `true` to non-true term";
        return false;
    }
    return true;
}

} // namespace smtinterpol
