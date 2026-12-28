#include "sygus/sygus_single_inv.hpp"

#include "convert/smt_affine_term.hpp"
#include "logic/exceptions.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_translator.hpp"
#include "logic/term_utils.hpp"
#include "model/mbp/lra_qe.hpp"
#include "model/mbp/mbp.hpp"
#include "smtlib2/helix_solver.hpp"
#include "sygus/sygus_solver.hpp"

#include <algorithm>
#include <unordered_map>
#include <unordered_set>
#include <utility>

namespace helix::sygus {

namespace {

bool contains_term_sub(const Term* root, const Term* needle) {
    if (!root || !needle) return false;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> st{root};
    while (!st.empty()) {
        const Term* t = st.back();
        st.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t == needle) return true;
        switch (t->kind()) {
            case TermKind::Application:
                for (Term* p : t->as_app()->parameters()) st.push_back(p);
                break;
            case TermKind::Let:
                for (Term* v : t->as_let()->values()) st.push_back(v);
                st.push_back(t->as_let()->subterm());
                break;
            case TermKind::Annotated:
                st.push_back(t->as_annot()->subterm());
                break;
            case TermKind::Quantified:
                st.push_back(t->as_quant()->subformula());
                break;
            case TermKind::Lambda:
                st.push_back(t->as_lambda()->subterm());
                break;
            case TermKind::Match:
                st.push_back(t->as_match()->data_term());
                for (const auto& c : t->as_match()->cases()) st.push_back(c.body);
                break;
            default:
                break;
        }
    }
    return false;
}

bool has_quantifier_si(const Term* root) {
    if (!root) return false;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> st{root};
    while (!st.empty()) {
        const Term* t = st.back();
        st.pop_back();
        if (!t || !vis.insert(t).second) continue;
        switch (t->kind()) {
            case TermKind::Quantified:
                return true;
            case TermKind::Application:
                for (Term* p : t->as_app()->parameters()) st.push_back(p);
                break;
            case TermKind::Let:
                for (Term* v : t->as_let()->values()) st.push_back(v);
                st.push_back(t->as_let()->subterm());
                break;
            case TermKind::Annotated:
                st.push_back(t->as_annot()->subterm());
                break;
            case TermKind::Lambda:
                st.push_back(t->as_lambda()->subterm());
                break;
            case TermKind::Match:
                st.push_back(t->as_match()->data_term());
                for (const auto& c : t->as_match()->cases()) st.push_back(c.body);
                break;
            default:
                break;
        }
    }
    return false;
}

bool contains_fn_si(const Term* root, const FunctionSymbol* fn) {
    if (!root || !fn) return false;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> st{root};
    while (!st.empty()) {
        const Term* t = st.back();
        st.pop_back();
        if (!t || !vis.insert(t).second) continue;
        switch (t->kind()) {
            case TermKind::Application: {
                const auto* app = t->as_app();
                if (app->function() == fn) return true;
                for (Term* p : app->parameters()) st.push_back(p);
                break;
            }
            case TermKind::Let:
                for (Term* v : t->as_let()->values()) st.push_back(v);
                st.push_back(t->as_let()->subterm());
                break;
            case TermKind::Annotated:
                st.push_back(t->as_annot()->subterm());
                break;
            case TermKind::Quantified:
                st.push_back(t->as_quant()->subformula());
                break;
            case TermKind::Lambda:
                st.push_back(t->as_lambda()->subterm());
                break;
            case TermKind::Match:
                st.push_back(t->as_match()->data_term());
                for (const auto& c : t->as_match()->cases()) st.push_back(c.body);
                break;
            default:
                break;
        }
    }
    return false;
}

bool parse_rational_const(Term* t, Rational& out) {
    if (!t) return false;
    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (t->is_constant()) {
        const auto* c = t->as_const();
        if (c->const_kind() == ConstantKind::Numeral ||
            c->const_kind() == ConstantKind::Decimal ||
            c->const_kind() == ConstantKind::RationalVal) {
            out = c->rational();
            return true;
        }
        return false;
    }
    if (t->is_application()) {
        auto* app = t->as_app();
        std::string_view nm = app->function()->name();
        if (nm == smtlib::MINUS && app->num_params() == 1) {
            Rational sub;
            if (parse_rational_const(app->param(0), sub)) {
                out = sub.negate();
                return true;
            }
        } else if (nm == smtlib::DIVIDE && app->num_params() == 2) {
            Rational a, b;
            if (parse_rational_const(app->param(0), a) &&
                parse_rational_const(app->param(1), b) && !b.is_zero()) {
                out = a.div(b);
                return true;
            }
        }
    }
    return false;
}

Term* mk_bin_si(Theory& th, std::string_view op, Term* a, Term* b) {
    Term* args[2] = {a, b};
    return th.term(op, args);
}

Term* mk_un_si(Theory& th, std::string_view op, Term* a) {
    Term* args[1] = {a};
    return th.term(op, args);
}

// Extracts ranked symbolic witness terms `w(formal_params)` for `sk_y` from a model-true
// implicant cube `cube` of `F(sk_y, sk_x)`.
// Every returned term is expressed over `formal_params` (no `sk_y` or `sk_x`).
std::vector<Term*> extract_witness_candidates(
    Theory& th,
    const std::vector<Term*>& cube,
    Term* sk_y,
    const std::unordered_map<Term*, TermVariable*, TermPtrHash, TermPtrEq>& sk_to_param,
    const mbp::EvalFn& eval_fn,
    Term* model_y_const,
    SygusRewriter& rewriter) {
    std::vector<Term*> out;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;

    auto map_sk_to_params = [&](Term* t) -> Term* {
        if (!t || contains_term_sub(t, sk_y)) return nullptr;
        Term* mapped = transform_term(th, t, [&](Term* sub) -> Term* {
            auto it = sk_to_param.find(sub);
            return (it != sk_to_param.end()) ? static_cast<Term*>(it->second) : sub;
        });
        return mapped;
    };

    auto push_cand = [&](Term* sk_expr) {
        Term* mapped = map_sk_to_params(sk_expr);
        if (!mapped) return;
        if (mapped->sort()->real_sort() != sk_y->sort()->real_sort()) return;
        Term* rw = rewriter.rewrite(mapped);
        Term* clean = rw ? rw : mapped;
        if (seen.insert(clean).second) out.push_back(clean);
    };

    Sort* y_sort = sk_y->sort()->real_sort();

    // Case 0: Bool sort has only two values; start with M(sk_y).
    if (y_sort->is_bool_sort()) {
        if (model_y_const) push_cand(model_y_const);
        push_cand(th.true_term());
        push_cand(th.false_term());
        return out;
    }

    // Check whether `sk_y` appears in `cube` at all.
    bool cube_mentions_y = false;
    for (Term* lit : cube) {
        if (contains_term_sub(lit, sk_y)) {
            cube_mentions_y = true;
            break;
        }
    }
    if (!cube_mentions_y) {
        if (model_y_const) push_cand(model_y_const);
        if (Term* def = default_term_value_for_sort(th, y_sort)) push_cand(def);
        return out;
    }

    // 1. Direct equalities `(= sk_y rhs)` / `(= rhs sk_y)`, linear equalities, and BV inversions.
    struct ArithBound {
        Term* sk_term = nullptr; // Bound term over `sk_x`
        Rational val_m = Rational::zero();
        bool strict = false;
    };
    std::vector<ArithBound> lower_bounds;
    std::vector<ArithBound> upper_bounds;
    std::vector<Term*> bv_bound_cands;

    auto eval_rat_term = [&](Term* t, Rational& r) -> bool {
        Term* v = eval_fn(t);
        return parse_rational_const(v, r);
    };

    Rational model_y_rat = Rational::zero();
    bool has_model_y_rat = y_sort->is_numeric_sort() && parse_rational_const(model_y_const, model_y_rat);

    for (Term* raw_lit : cube) {
        bool neg = false;
        Term* lit = strip_annotations(raw_lit);
        while (lit->is_application() && lit->as_app()->function()->is_intern() &&
               lit->as_app()->function()->name() == smtlib::NOT &&
               lit->as_app()->num_params() == 1) {
            neg = !neg;
            lit = strip_annotations(lit->as_app()->param(0));
        }
        if (!lit->is_application()) continue;
        auto* app = lit->as_app();
        std::string_view op = app->function()->name();
        auto ps = app->parameters();

        if (!neg && op == smtlib::EQUALS && ps.size() == 2) {
            Term* lhs = strip_annotations(ps[0]);
            Term* rhs = strip_annotations(ps[1]);
            if (lhs == sk_y && !contains_term_sub(rhs, sk_y)) {
                push_cand(rhs);
                continue;
            }
            if (rhs == sk_y && !contains_term_sub(lhs, sk_y)) {
                push_cand(lhs);
                continue;
            }

            // Linear arithmetic equality `a * sk_y + L(sk_x) = 0`.
            if (y_sort->is_numeric_sort() && lhs->sort()->real_sort() == y_sort) {
                SMTAffineTerm aff = SMTAffineTerm::from_term(lhs);
                aff.add(Rational::mone(), SMTAffineTerm::from_term(rhs));
                auto it_y = aff.summands().find(sk_y);
                if (it_y != aff.summands().end() && !it_y->value.is_zero()) {
                    Rational cy = it_y->value;
                    SMTAffineTerm rest;
                    rest.set_constant(aff.constant().negate());
                    bool linear_clean = true;
                    for (const auto& se : aff.summands()) {
                        if (se.key == sk_y) continue;
                        if (contains_term_sub(se.key, sk_y)) {
                            linear_clean = false;
                            break;
                        }
                        rest.add(se.value.negate(), se.key);
                    }
                    if (linear_clean) {
                        if (y_sort->is_real_sort()) {
                            rest.mul(cy.inverse());
                            push_cand(rest.to_term(th, y_sort));
                        } else if (y_sort->is_int_sort()) {
                            if (cy.is_one()) {
                                push_cand(rest.to_term(th, y_sort));
                            } else if (cy == Rational::mone()) {
                                rest.negate();
                                push_cand(rest.to_term(th, y_sort));
                            } else if (cy.is_integral()) {
                                BigInt a = cy.numerator();
                                if (a < BigInt(0)) {
                                    a = -a;
                                    rest.negate();
                                }
                                if (rest.is_integral()) {
                                    Term* num = rest.to_term(th, y_sort);
                                    Term* den = th.numeral(a.to_string());
                                    push_cand(mk_bin_si(th, smtlib::DIV, num, den));
                                }
                            }
                        }
                    }
                }
            }

            // Word-level BitVec algebraic inversions on `(= lhs rhs)`.
            if (y_sort->is_bitvec_sort() && lhs->sort()->real_sort() == y_sort) {
                auto try_bv_inv = [&](Term* expr_y, Term* other) {
                    if (contains_term_sub(other, sk_y) || !expr_y->is_application()) return;
                    auto* ea = expr_y->as_app();
                    std::string_view bop = ea->function()->name();
                    auto bps = ea->parameters();
                    if (bop == smtlib::BVNOT && bps.size() == 1 && bps[0] == sk_y) {
                        push_cand(mk_un_si(th, smtlib::BVNOT, other));
                    } else if (bop == smtlib::BVNEG && bps.size() == 1 && bps[0] == sk_y) {
                        push_cand(mk_un_si(th, smtlib::BVNEG, other));
                    } else if (bps.size() == 2) {
                        if (bop == smtlib::BVADD) {
                            if (bps[0] == sk_y && !contains_term_sub(bps[1], sk_y)) {
                                push_cand(mk_bin_si(th, smtlib::BVSUB, other, bps[1]));
                            } else if (bps[1] == sk_y && !contains_term_sub(bps[0], sk_y)) {
                                push_cand(mk_bin_si(th, smtlib::BVSUB, other, bps[0]));
                            }
                        } else if (bop == smtlib::BVSUB) {
                            if (bps[0] == sk_y && !contains_term_sub(bps[1], sk_y)) {
                                push_cand(mk_bin_si(th, smtlib::BVADD, other, bps[1]));
                            } else if (bps[1] == sk_y && !contains_term_sub(bps[0], sk_y)) {
                                push_cand(mk_bin_si(th, smtlib::BVSUB, bps[0], other));
                            }
                        } else if (bop == smtlib::BVXOR) {
                            if (bps[0] == sk_y && !contains_term_sub(bps[1], sk_y)) {
                                push_cand(mk_bin_si(th, smtlib::BVXOR, other, bps[1]));
                            } else if (bps[1] == sk_y && !contains_term_sub(bps[0], sk_y)) {
                                push_cand(mk_bin_si(th, smtlib::BVXOR, other, bps[0]));
                            }
                        }
                    }
                };
                try_bv_inv(lhs, rhs);
                try_bv_inv(rhs, lhs);
            }
            continue;
        }

        // 2. Linear arithmetic inequality bounds on `sk_y`.
        if (y_sort->is_numeric_sort() && ps.size() == 2 &&
            ps[0]->sort()->real_sort() == y_sort &&
            (op == smtlib::LEQ || op == smtlib::LT || op == smtlib::GEQ || op == smtlib::GT)) {
            // Normalize into `aff >= 0` (or `aff > 0` if strict).
            bool strict = false;
            SMTAffineTerm aff;
            if ((!neg && op == smtlib::GEQ) || (neg && op == smtlib::LT)) {
                aff = SMTAffineTerm::from_term(ps[0]);
                aff.add(Rational::mone(), SMTAffineTerm::from_term(ps[1]));
                strict = false;
            } else if ((!neg && op == smtlib::GT) || (neg && op == smtlib::LEQ)) {
                aff = SMTAffineTerm::from_term(ps[0]);
                aff.add(Rational::mone(), SMTAffineTerm::from_term(ps[1]));
                strict = true;
            } else if ((!neg && op == smtlib::LEQ) || (neg && op == smtlib::GT)) {
                aff = SMTAffineTerm::from_term(ps[1]);
                aff.add(Rational::mone(), SMTAffineTerm::from_term(ps[0]));
                strict = false;
            } else {
                // (!neg && LT) || (neg && GEQ): ps[1] - ps[0] > 0
                aff = SMTAffineTerm::from_term(ps[1]);
                aff.add(Rational::mone(), SMTAffineTerm::from_term(ps[0]));
                strict = true;
            }

            // Over Int: `aff > 0` <=> `aff - 1 >= 0` (assuming integral affine term).
            if (y_sort->is_int_sort() && strict) {
                aff.normalize_to_int();
                aff.add(Rational::mone());
                strict = false;
            }

            auto it_y = aff.summands().find(sk_y);
            if (it_y != aff.summands().end() && !it_y->value.is_zero()) {
                Rational cy = it_y->value;
                SMTAffineTerm rest;
                rest.set_constant(aff.constant().negate());
                bool clean = true;
                for (const auto& se : aff.summands()) {
                    if (se.key == sk_y) continue;
                    if (contains_term_sub(se.key, sk_y)) {
                        clean = false;
                        break;
                    }
                    rest.add(se.value.negate(), se.key);
                }
                if (clean) {
                    // cy * sk_y >= rest (if cy > 0 -> lower bound; if cy < 0 -> upper bound)
                    bool is_lower = (cy.signum() > 0);
                    Term* bound_term = nullptr;
                    if (y_sort->is_real_sort()) {
                        rest.mul(cy.inverse());
                        bound_term = rest.to_term(th, y_sort);
                    } else if (y_sort->is_int_sort()) {
                        if (cy.is_one()) {
                            bound_term = rest.to_term(th, y_sort);
                        } else if (cy == Rational::mone()) {
                            rest.negate();
                            bound_term = rest.to_term(th, y_sort);
                        } else if (cy.is_integral() && rest.is_integral()) {
                            BigInt a = cy.numerator();
                            if (a < BigInt(0)) {
                                a = -a;
                                rest.negate();
                            }
                            if (is_lower) {
                                // ceil(rest / a) = div(rest + a - 1, a)
                                rest.add(Rational::value_of(a - BigInt(1)));
                            }
                            Term* num = rest.to_term(th, y_sort);
                            Term* den = th.numeral(a.to_string());
                            bound_term = mk_bin_si(th, smtlib::DIV, num, den);
                        }
                    }
                    if (bound_term) {
                        Rational val_m = Rational::zero();
                        eval_rat_term(bound_term, val_m);
                        if (is_lower) lower_bounds.push_back({bound_term, val_m, strict});
                        else upper_bounds.push_back({bound_term, val_m, strict});
                    }
                }
            }
            continue;
        }

        // 3. BitVec inequality bounds on `sk_y`.
        if (y_sort->is_bitvec_sort() && ps.size() == 2 &&
            ps[0]->sort()->real_sort() == y_sort &&
            (op == smtlib::BVUGE || op == smtlib::BVUGT || op == smtlib::BVULE ||
             op == smtlib::BVULT || op == smtlib::BVSGE || op == smtlib::BVSGT ||
             op == smtlib::BVSLE || op == smtlib::BVSLT)) {
            uint32_t w = y_sort->bitvec_width();
            Term* one_bv = th.bitvec_const(BigInt(1), w);
            Term* a = strip_annotations(ps[0]);
            Term* b = strip_annotations(ps[1]);
            bool is_strict = (op == smtlib::BVUGT || op == smtlib::BVULT ||
                              op == smtlib::BVSGT || op == smtlib::BVSLT);
            bool eff_strict = neg ? !is_strict : is_strict;
            bool a_gt_b = (op == smtlib::BVUGE || op == smtlib::BVUGT ||
                           op == smtlib::BVSGE || op == smtlib::BVSGT);
            bool eff_a_ge_b = neg ? !a_gt_b : a_gt_b;

            if (a == sk_y && !contains_term_sub(b, sk_y)) {
                if (eff_a_ge_b) {
                    bv_bound_cands.push_back(eff_strict ? mk_bin_si(th, smtlib::BVADD, b, one_bv) : b);
                } else {
                    bv_bound_cands.push_back(eff_strict ? mk_bin_si(th, smtlib::BVSUB, b, one_bv) : b);
                }
            } else if (b == sk_y && !contains_term_sub(a, sk_y)) {
                if (!eff_a_ge_b) {
                    bv_bound_cands.push_back(eff_strict ? mk_bin_si(th, smtlib::BVADD, a, one_bv) : a);
                } else {
                    bv_bound_cands.push_back(eff_strict ? mk_bin_si(th, smtlib::BVSUB, a, one_bv) : a);
                }
            }
        }
    }

    // Rank arithmetic bounds: tightest lower bound & tightest upper bound first.
    if (!lower_bounds.empty()) {
        std::sort(lower_bounds.begin(), lower_bounds.end(),
                  [](const ArithBound& a, const ArithBound& b) {
                      if (a.val_m != b.val_m) return a.val_m > b.val_m; // Maximum lower bound first
                      return !a.strict && b.strict;
                  });
    }
    if (!upper_bounds.empty()) {
        std::sort(upper_bounds.begin(), upper_bounds.end(),
                  [](const ArithBound& a, const ArithBound& b) {
                      if (a.val_m != b.val_m) return a.val_m < b.val_m; // Minimum upper bound first
                      return !a.strict && b.strict;
                  });
    }

    if (!lower_bounds.empty() && !lower_bounds[0].strict) {
        push_cand(lower_bounds[0].sk_term);
    }
    if (!upper_bounds.empty() && !upper_bounds[0].strict) {
        push_cand(upper_bounds[0].sk_term);
    }

    // Midpoint for strict Real bounds `lb < y < ub`, or `lb + 1` / `ub - 1` when one-sided.
    if (y_sort->is_real_sort()) {
        if (!lower_bounds.empty() && !upper_bounds.empty() &&
            (lower_bounds[0].strict || upper_bounds[0].strict)) {
            Term* sum = mk_bin_si(th, smtlib::PLUS, lower_bounds[0].sk_term, upper_bounds[0].sk_term);
            Term* two = th.constant(Rational::value_of(2), y_sort);
            push_cand(mk_bin_si(th, smtlib::DIVIDE, sum, two));
        }
        if (!lower_bounds.empty() && lower_bounds[0].strict) {
            push_cand(mk_bin_si(th, smtlib::PLUS, lower_bounds[0].sk_term,
                                th.constant(Rational::one(), y_sort)));
        }
        if (!upper_bounds.empty() && upper_bounds[0].strict) {
            push_cand(mk_bin_si(th, smtlib::MINUS, upper_bounds[0].sk_term,
                                th.constant(Rational::one(), y_sort)));
        }
    }

    // Offset-shifted tightest lower/upper bounds to match M(sk_y) exactly (handles disequalities
    // like `y != x` or divisibility constraints `divisible(2, y)` cleanly!).
    if (has_model_y_rat && !lower_bounds.empty()) {
        Rational diff = model_y_rat.sub(lower_bounds[0].val_m);
        if (!diff.is_zero() && (!y_sort->is_int_sort() || diff.is_integral())) {
            push_cand(mk_bin_si(th, smtlib::PLUS, lower_bounds[0].sk_term,
                                th.constant(diff, y_sort)));
        }
    }
    if (has_model_y_rat && !upper_bounds.empty()) {
        Rational diff = model_y_rat.sub(upper_bounds[0].val_m);
        if (!diff.is_zero() && (!y_sort->is_int_sort() || diff.is_integral())) {
            push_cand(mk_bin_si(th, smtlib::PLUS, upper_bounds[0].sk_term,
                                th.constant(diff, y_sort)));
        }
    }

    // Additional bounds & BV bounds.
    for (size_t i = 1; i < lower_bounds.size() && i < 4; ++i) {
        if (!lower_bounds[i].strict) push_cand(lower_bounds[i].sk_term);
    }
    for (size_t i = 1; i < upper_bounds.size() && i < 4; ++i) {
        if (!upper_bounds[i].strict) push_cand(upper_bounds[i].sk_term);
    }
    for (Term* bvc : bv_bound_cands) push_cand(bvc);

    // Final fallback: concrete model constant `M(sk_y)`.
    if (model_y_const) push_cand(model_y_const);
    return out;
}

Term* build_decision_list(Theory& th,
                          const std::vector<std::pair<Term*, Term*>>& branches,
                          Sort* ret_sort) {
    if (branches.empty()) return default_term_value_for_sort(th, ret_sort);
    Term* acc = branches.back().second;
    for (size_t i = branches.size() - 1; i > 0; --i) {
        const auto& [guard, witness] = branches[i - 1];
        if (guard == th.true_term()) {
            acc = witness;
        } else if (guard == th.false_term()) {
            continue;
        } else if (witness == acc) {
            continue;
        } else {
            acc = th.mk_ite(guard, witness, acc);
        }
    }
    return acc;
}

void flatten_and_conjuncts_si(Term* t, std::vector<Term*>& out) {
    if (!t) return;
    t = strip_annotations(t);
    if (t->is_application() && t->as_app()->function()->is_intern() &&
        t->as_app()->function()->name() == smtlib::AND) {
        for (Term* p : t->as_app()->parameters()) {
            flatten_and_conjuncts_si(p, out);
        }
        return;
    }
    out.push_back(t);
}

// Builds a let-free forward-only ITE extremum over `terms`:
//   if `is_max`: ite(t_0 >= t_1 /\ ... /\ t_0 >= t_{k-1}, t_0, ite(t_1 >= t_2 /\ ..., t_1, ..., t_{k-1}))
//   if `!is_max`: same with `<=`.
// Has O(k^2) comparisons (zero `let` terms) and verifies in O(k) time in LIA/IDL.
Term* build_forward_extremum_ite(Theory& th, const std::vector<Term*>& terms, bool is_max) {
    if (terms.empty()) return nullptr;
    const std::string_view cmp_op = is_max ? smtlib::GEQ : smtlib::LEQ;
    Term* acc = terms.back();
    for (size_t i = terms.size() - 1; i > 0; --i) {
        const size_t idx = i - 1;
        std::vector<Term*> guards;
        guards.reserve(terms.size() - i);
        for (size_t j = i; j < terms.size(); ++j) {
            guards.push_back(mk_bin_si(th, cmp_op, terms[idx], terms[j]));
        }
        Term* cond = (guards.size() == 1) ? guards[0] : th.mk_and(guards);
        acc = th.mk_ite(cond, terms[idx], acc);
    }
    return acc;
}

// Extracts top-level clean lower/upper numeric bounds on `ret_var` from `matrix`:
//   `ret_var >= L` (or `ret_var > L` -> `L + 1` for Int) and `ret_var <= U` (or `U - 1` for Int).
void collect_top_numeric_bounds(Theory& th,
                                Term* matrix,
                                TermVariable* ret_var,
                                std::vector<Term*>& out_lowers,
                                std::vector<Term*>& out_uppers) {
    Sort* y_sort = ret_var->sort()->real_sort();
    if (!y_sort || !y_sort->is_numeric_sort()) return;

    std::vector<Term*> conjuncts;
    flatten_and_conjuncts_si(matrix, conjuncts);

    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_lo, seen_hi;

    for (Term* raw : conjuncts) {
        bool neg = false;
        Term* lit = strip_annotations(raw);
        while (lit->is_application() && lit->as_app()->function()->is_intern() &&
               lit->as_app()->function()->name() == smtlib::NOT &&
               lit->as_app()->num_params() == 1) {
            neg = !neg;
            lit = strip_annotations(lit->as_app()->param(0));
        }
        if (!lit->is_application()) continue;
        auto* app = lit->as_app();
        std::string_view op = app->function()->name();
        auto ps = app->parameters();
        if (ps.size() != 2 || ps[0]->sort()->real_sort() != y_sort) continue;
        if (op != smtlib::LEQ && op != smtlib::LT && op != smtlib::GEQ && op != smtlib::GT) {
            continue;
        }

        // Normalize into `aff >= 0` (or `aff > 0` if strict).
        bool strict = false;
        SMTAffineTerm aff;
        if ((!neg && op == smtlib::GEQ) || (neg && op == smtlib::LT)) {
            aff = SMTAffineTerm::from_term(ps[0]);
            aff.add(Rational::mone(), SMTAffineTerm::from_term(ps[1]));
            strict = false;
        } else if ((!neg && op == smtlib::GT) || (neg && op == smtlib::LEQ)) {
            aff = SMTAffineTerm::from_term(ps[0]);
            aff.add(Rational::mone(), SMTAffineTerm::from_term(ps[1]));
            strict = true;
        } else if ((!neg && op == smtlib::LEQ) || (neg && op == smtlib::GT)) {
            aff = SMTAffineTerm::from_term(ps[1]);
            aff.add(Rational::mone(), SMTAffineTerm::from_term(ps[0]));
            strict = false;
        } else {
            aff = SMTAffineTerm::from_term(ps[1]);
            aff.add(Rational::mone(), SMTAffineTerm::from_term(ps[0]));
            strict = true;
        }

        if (y_sort->is_int_sort() && strict) {
            aff.normalize_to_int();
            aff.add(Rational::mone());
            strict = false;
        }
        if (strict) continue;

        auto it_y = aff.summands().find(ret_var);
        if (it_y == aff.summands().end() || it_y->value.is_zero()) continue;
        Rational cy = it_y->value;
        SMTAffineTerm rest;
        rest.set_constant(aff.constant().negate());
        bool clean = true;
        for (const auto& se : aff.summands()) {
            if (se.key == ret_var) continue;
            if (contains_term_sub(se.key, ret_var)) {
                clean = false;
                break;
            }
            rest.add(se.value.negate(), se.key);
        }
        if (!clean) continue;

        bool is_lower = (cy.signum() > 0);
        Term* bnd = nullptr;
        if (y_sort->is_real_sort()) {
            rest.mul(cy.inverse());
            bnd = rest.to_term(th, y_sort);
        } else if (y_sort->is_int_sort()) {
            if (cy.is_one()) {
                bnd = rest.to_term(th, y_sort);
            } else if (cy == Rational::mone()) {
                rest.negate();
                bnd = rest.to_term(th, y_sort);
            }
        }
        if (!bnd) continue;
        if (is_lower) {
            if (seen_lo.insert(bnd).second) out_lowers.push_back(bnd);
        } else {
            if (seen_hi.insert(bnd).second) out_uppers.push_back(bnd);
        }
    }
}

// Attempts to linearly isolate `target_var` from an equality `lhs = rhs` (with coefficient ±1
// for Int, or any non-zero rational for Real), returning an expression free of `target_var`.
Term* try_isolate_linear_eq(Theory& th, Term* eq_term, TermVariable* target_var) {
    Term* t = strip_annotations(eq_term);
    if (!t || !t->is_application()) return nullptr;
    auto* app = t->as_app();
    if (!app->function()->is_intern() || app->function()->name() != smtlib::EQUALS ||
        app->num_params() != 2) {
        return nullptr;
    }
    Term* lhs = strip_annotations(app->param(0));
    Term* rhs = strip_annotations(app->param(1));
    if (lhs == target_var && !contains_term_sub(rhs, target_var)) return rhs;
    if (rhs == target_var && !contains_term_sub(lhs, target_var)) return lhs;

    Sort* vsort = target_var->sort()->real_sort();
    if (!vsort || !vsort->is_numeric_sort() || lhs->sort()->real_sort() != vsort) return nullptr;

    SMTAffineTerm aff = SMTAffineTerm::from_term(lhs);
    aff.add(Rational::mone(), SMTAffineTerm::from_term(rhs));
    auto it = aff.summands().find(target_var);
    if (it == aff.summands().end() || it->value.is_zero()) return nullptr;

    Rational cy = it->value;
    SMTAffineTerm rest;
    rest.set_constant(aff.constant().negate());
    for (const auto& se : aff.summands()) {
        if (se.key == target_var) continue;
        if (contains_term_sub(se.key, target_var)) return nullptr;
        rest.add(se.value.negate(), se.key);
    }
    if (vsort->is_real_sort()) {
        rest.mul(cy.inverse());
        return rest.to_term(th, vsort);
    }
    if (vsort->is_int_sort()) {
        if (cy.is_one()) return rest.to_term(th, vsort);
        if (cy == Rational::mone()) {
            rest.negate();
            return rest.to_term(th, vsort);
        }
    }
    return nullptr;
}

} // namespace

// =========================================================================
// SingleInvSolver
// =========================================================================

SingleInvSolver::SingleInvSolver(Theory& th, SingleInvOptions opts)
    : th_(th),
      opts_(std::move(opts)),
      rewriter_(th, opts_.rewrite_level),
      evaluator_(th, /*default_on_unspecified_fp=*/false) {}

bool SingleInvSolver::is_timed_out() const noexcept {
    return opts_.timeout && opts_.timeout->is_termination_requested();
}

int64_t SingleInvSolver::effective_step_timeout_ms() const noexcept {
    int64_t ms = opts_.step_timeout_ms;
    if (opts_.timeout && opts_.timeout->has_timeout()) {
        int64_t rem = opts_.timeout->remaining_ms();
        ms = (ms > 0) ? std::min(ms, rem) : rem;
    }
    return ms;
}

SingleInvAnalysis SingleInvSolver::analyze(Theory& th,
                                           const SynthConjecture& conj,
                                           bool enable_qe_preproc) {
    SingleInvAnalysis out;
    if (conj.synth_funs.size() != 1 || !conj.rec_fun_axioms.empty()) {
        return out;
    }

    const SynthFunDecl& sf = conj.synth_funs[0];
    if (!sf.fn || !sf.ret_sort) return out;

    // Expand any defined helper functions in assumes/constraints so wrapped calls to `f`
    // are exposed cleanly before single-invocation inspection.
    std::vector<Term*> exp_assumes;
    exp_assumes.reserve(conj.assumes.size());
    for (Term* a : conj.assumes) {
        Term* t = strip_annotations(formula_unlet(a));
        if (th.has_defined_funs()) t = expand_definitions(th, t);
        exp_assumes.push_back(t);
    }
    std::vector<Term*> exp_constraints;
    exp_constraints.reserve(conj.constraints.size());
    for (Term* c : conj.constraints) {
        Term* t = strip_annotations(formula_unlet(c));
        if (th.has_defined_funs()) t = expand_definitions(th, t);
        exp_constraints.push_back(t);
    }

    Term* raw_conj = build_conjecture_formula(th, exp_assumes, exp_constraints);
    if (!raw_conj) return out;

    // Collect all occurrences of `sf.fn`, checking that every occurrence is applied to the
    // exact same tuple of pairwise-distinct universal variables (not captured by binders).
    std::unordered_set<TermVariable*> univ_var_set(conj.vars.begin(), conj.vars.end());
    std::vector<TermVariable*> canonical_args;
    bool seen_call = false;
    bool valid_si = true;

    std::function<void(const Term*, std::unordered_set<const TermVariable*>&)> scan =
        [&](const Term* t, std::unordered_set<const TermVariable*>& bound) {
            if (!t || !valid_si) return;
            switch (t->kind()) {
                case TermKind::Constant:
                case TermKind::Variable:
                    return;
                case TermKind::Annotated:
                    scan(t->as_annot()->subterm(), bound);
                    return;
                case TermKind::Application: {
                    const auto* app = t->as_app();
                    if (app->function() == sf.fn) {
                        if (app->num_params() != sf.params.size()) {
                            valid_si = false;
                            return;
                        }
                        std::vector<TermVariable*> cur_args;
                        cur_args.reserve(app->num_params());
                        std::unordered_set<TermVariable*> distinct_chk;
                        for (Term* p : app->parameters()) {
                            Term* sp = strip_annotations(p);
                            if (!sp->is_variable()) {
                                valid_si = false;
                                return;
                            }
                            TermVariable* tv = sp->as_var();
                            if (bound.count(tv) > 0 || !distinct_chk.insert(tv).second) {
                                valid_si = false;
                                return;
                            }
                            // Must be universally quantified (in conj.vars).
                            if (univ_var_set.count(tv) == 0) {
                                valid_si = false;
                                return;
                            }
                            cur_args.push_back(tv);
                        }
                        if (!seen_call) {
                            canonical_args = std::move(cur_args);
                            seen_call = true;
                        } else if (cur_args != canonical_args) {
                            valid_si = false;
                            return;
                        }
                        return;
                    }
                    for (Term* p : app->parameters()) scan(p, bound);
                    return;
                }
                case TermKind::Let: {
                    const auto* lt = t->as_let();
                    for (Term* v : lt->values()) scan(v, bound);
                    std::vector<const TermVariable*> added;
                    for (TermVariable* v : lt->variables()) {
                        if (bound.insert(v).second) added.push_back(v);
                    }
                    scan(lt->subterm(), bound);
                    for (const TermVariable* v : added) bound.erase(v);
                    return;
                }
                case TermKind::Quantified: {
                    const auto* qt = t->as_quant();
                    // Reject if `f` appears inside a quantifier binding variables.
                    if (contains_fn_si(qt->subformula(), sf.fn)) {
                        valid_si = false;
                        return;
                    }
                    return;
                }
                case TermKind::Lambda:
                case TermKind::Match:
                    if (contains_fn_si(t, sf.fn)) valid_si = false;
                    return;
            }
        };

    std::unordered_set<const TermVariable*> bound_vars;
    scan(raw_conj, bound_vars);
    if (!valid_si) return out;

    // Create fresh return variable `y` and replace `(sf.fn canonical_args...)` -> `y`,
    // then alpha-normalize `canonical_args[i]` -> `sf.params[i]`.
    TermVariable* ret_var = th.create_fresh_term_variable("__si_ret", sf.ret_sort->real_sort());

    Term* matrix = raw_conj;
    if (seen_call) {
        std::unordered_map<FunctionSymbol*, std::pair<std::vector<TermVariable*>, Term*>> defs;
        defs.emplace(sf.fn, std::make_pair(sf.params, static_cast<Term*>(ret_var)));
        matrix = substitute_synth_funs(th, matrix, defs);

        std::unordered_set<TermVariable*> arg_set(canonical_args.begin(), canonical_args.end());
        std::unordered_set<TermVariable*> param_set(sf.params.begin(), sf.params.end());
        param_set.insert(ret_var);

        std::unordered_map<TermVariable*, Term*> rename;
        for (size_t i = 0; i < canonical_args.size(); ++i) {
            if (canonical_args[i] != sf.params[i]) {
                rename[canonical_args[i]] = sf.params[i];
            }
        }
        // Alpha-rename any extra free variable that happens to collide with `sf.params` or
        // `ret_var` so renaming `canonical_args -> sf.params` never merges distinct variables!
        for (TermVariable* fv : matrix->free_vars()) {
            if (fv == ret_var || arg_set.count(fv) > 0) continue;
            if (param_set.count(fv) > 0) {
                rename[fv] = th.create_fresh_term_variable(
                    "__si_extra_" + std::string(fv->name()), fv->sort());
            }
        }
        if (!rename.empty()) {
            matrix = substitute_term(th, matrix, rename);
        }
    }

    // Collect any extra free universal variables (besides `ret_var` and `sf.params`).
    std::unordered_set<TermVariable*> kept_vars(sf.params.begin(), sf.params.end());
    kept_vars.insert(ret_var);
    std::vector<TermVariable*> extra_vars;
    for (TermVariable* fv : matrix->free_vars()) {
        if (kept_vars.count(fv) == 0) extra_vars.push_back(fv);
    }

    bool used_qe = false;
    if (!extra_vars.empty() || has_quantifier_si(matrix)) {
        if (!enable_qe_preproc) return out;
        Term* qf_target = matrix;
        if (!extra_vars.empty()) {
            qf_target = th.forall(extra_vars, matrix);
        }
        bool changed = false;
        Term* elim = mbp::eliminate_lra_quantifiers(th, qf_target, changed);
        if (!elim || has_quantifier_si(elim)) {
            return out; // Remaining uneliminated quantifiers -> fall back to CEGIS
        }
        // Confirm no extra variables remain free.
        for (TermVariable* fv : elim->free_vars()) {
            if (kept_vars.count(fv) == 0) return out;
        }
        matrix = elim;
        used_qe = true;
    }

    out.is_single_inv = true;
    out.fn = sf.fn;
    out.formal_params = sf.params;
    out.ret_var = ret_var;
    out.matrix = matrix;
    out.used_qe = used_qe;
    out.fn_unused = !seen_call;
    return out;
}

std::optional<Term*> SingleInvSolver::check_guard_at_point(
    Term* guard_x,
    std::span<TermVariable* const> formal_params,
    const SamplePoint& pt,
    std::span<Term* const> pt_terms,
    const std::string& logic_name) {
    if (!guard_x) return std::nullopt;
    if (guard_x == th_.true_term()) return th_.true_term();
    if (guard_x == th_.false_term()) return th_.false_term();

    // Fast path: arena-free concrete evaluation when concrete values are available.
    if (pt.size() == formal_params.size()) {
        ConcreteValue v = evaluator_.eval_point(guard_x, pt, formal_params);
        if (v.is_bool()) {
            return v.as_bool() ? th_.true_term() : th_.false_term();
        }
    }

    // Fallback: isolated ground SMT check of `guard_x[formal_params := pt_terms]`.
    if (pt_terms.size() != formal_params.size()) return std::nullopt;
    try {
        NullLogger log;
        OptionMap wopts(log, false);
        wopts.set(smtlib::PRINT_SUCCESS, false);
        wopts.set(smtlib::PRODUCE_MODELS, false);
        wopts.set(smtlib::STRICT_LOGIC_CHECK, false);
        if (!opts_.sat_solver.empty() && opts_.sat_solver != "auto") {
            wopts.set(":sat-solver", opts_.sat_solver);
        }
        HelixSolver w(wopts);
        int64_t to_ms = effective_step_timeout_ms();
        if (to_ms > 0) w.set_option(smtlib::TIMEOUT, to_ms);
        w.set_logic(logic_name);

        TermTranslator tr(th_, w.theory());
        tr.clone_declarations();
        for (size_t i = 0; i < formal_params.size(); ++i) {
            tr.bind_var(formal_params[i], tr.translate_term(pt_terms[i]));
        }
        w.assert_term(tr.translate_term(guard_x));
        LBool st = w.check_sat();
        if (st == LBool::SAT) return th_.true_term();
        if (st == LBool::UNSAT) return th_.false_term();
    } catch (...) {
    }
    return std::nullopt;
}

std::optional<SynthResult> SingleInvSolver::try_solve_multi_fun_si(
    const SynthConjecture& conj,
    SynthVerifier* opt_verifier) {
    const size_t n_funs = conj.synth_funs.size();
    if (n_funs < 2 || !conj.rec_fun_axioms.empty() || !conj.assumes.empty()) {
        return std::nullopt;
    }

    std::unordered_map<const FunctionSymbol*, size_t> fn_to_idx;
    for (size_t fi = 0; fi < n_funs; ++fi) {
        const auto& sf = conj.synth_funs[fi];
        if (!sf.fn || !sf.ret_sort) return std::nullopt;
        fn_to_idx[sf.fn] = fi;
    }

    std::vector<Term*> exp_constraints;
    exp_constraints.reserve(conj.constraints.size());
    for (Term* c : conj.constraints) {
        Term* t = strip_annotations(formula_unlet(c));
        if (th_.has_defined_funs()) t = expand_definitions(th_, t);
        exp_constraints.push_back(t);
    }
    Term* raw_conj = build_conjecture_formula(th_, {}, exp_constraints);
    if (!raw_conj) return std::nullopt;

    // Verify every synth-fun is single-invocation (called on one canonical tuple of distinct
    // universal variables, never inside quantifiers or capturing binders).
    std::unordered_set<TermVariable*> univ_var_set(conj.vars.begin(), conj.vars.end());
    std::vector<std::vector<TermVariable*>> canon_args(n_funs);
    std::vector<bool> seen_fn(n_funs, false);
    bool valid_si = true;

    std::function<void(const Term*, std::unordered_set<const TermVariable*>&)> scan =
        [&](const Term* t, std::unordered_set<const TermVariable*>& bound) {
            if (!t || !valid_si) return;
            switch (t->kind()) {
                case TermKind::Constant:
                case TermKind::Variable:
                    return;
                case TermKind::Annotated:
                    scan(t->as_annot()->subterm(), bound);
                    return;
                case TermKind::Application: {
                    const auto* app = t->as_app();
                    auto fit = fn_to_idx.find(app->function());
                    if (fit != fn_to_idx.end()) {
                        const size_t fi = fit->second;
                        if (app->num_params() != conj.synth_funs[fi].params.size()) {
                            valid_si = false;
                            return;
                        }
                        std::vector<TermVariable*> cur_args;
                        cur_args.reserve(app->num_params());
                        std::unordered_set<TermVariable*> distinct_chk;
                        for (Term* p : app->parameters()) {
                            Term* sp = strip_annotations(p);
                            if (!sp->is_variable()) {
                                valid_si = false;
                                return;
                            }
                            TermVariable* tv = sp->as_var();
                            if (bound.count(tv) > 0 || !distinct_chk.insert(tv).second ||
                                univ_var_set.count(tv) == 0) {
                                valid_si = false;
                                return;
                            }
                            cur_args.push_back(tv);
                        }
                        if (!seen_fn[fi]) {
                            canon_args[fi] = std::move(cur_args);
                            seen_fn[fi] = true;
                        } else if (cur_args != canon_args[fi]) {
                            valid_si = false;
                            return;
                        }
                        return;
                    }
                    for (Term* p : app->parameters()) scan(p, bound);
                    return;
                }
                case TermKind::Let: {
                    const auto* lt = t->as_let();
                    for (Term* v : lt->values()) scan(v, bound);
                    std::vector<const TermVariable*> added;
                    for (TermVariable* v : lt->variables()) {
                        if (bound.insert(v).second) added.push_back(v);
                    }
                    scan(lt->subterm(), bound);
                    for (const TermVariable* v : added) bound.erase(v);
                    return;
                }
                case TermKind::Quantified:
                case TermKind::Lambda:
                case TermKind::Match:
                    for (const auto& sf : conj.synth_funs) {
                        if (contains_fn_si(t, sf.fn)) {
                            valid_si = false;
                            return;
                        }
                    }
                    return;
            }
        };

    std::unordered_set<const TermVariable*> bound_vars;
    scan(raw_conj, bound_vars);
    if (!valid_si) return std::nullopt;

    // Replace each `(f_i canon_args[i]...)` with fresh `ret_vars[i]`.
    std::vector<TermVariable*> ret_vars(n_funs, nullptr);
    std::unordered_map<TermVariable*, size_t> ret_to_idx;
    std::unordered_map<FunctionSymbol*, std::pair<std::vector<TermVariable*>, Term*>> sub_defs;
    for (size_t fi = 0; fi < n_funs; ++fi) {
        ret_vars[fi] = th_.create_fresh_term_variable(
            "__si_mret_" + std::to_string(fi), conj.synth_funs[fi].ret_sort->real_sort());
        ret_to_idx[ret_vars[fi]] = fi;
        if (seen_fn[fi]) {
            sub_defs.emplace(conj.synth_funs[fi].fn,
                             std::make_pair(conj.synth_funs[fi].params,
                                            static_cast<Term*>(ret_vars[fi])));
        }
    }

    Term* matrix = substitute_synth_funs(th_, raw_conj, sub_defs);
    std::vector<Term*> conjuncts;
    flatten_and_conjuncts_si(matrix, conjuncts);

    std::vector<std::unordered_set<TermVariable*>> arg_sets(n_funs);
    for (size_t fi = 0; fi < n_funs; ++fi) {
        arg_sets[fi].insert(canon_args[fi].begin(), canon_args[fi].end());
    }

    auto args_subset = [&](size_t sub_fi, size_t sup_fi) -> bool {
        for (TermVariable* v : canon_args[sub_fi]) {
            if (arg_sets[sup_fi].count(v) == 0) return false;
        }
        return true;
    };

    // Iteratively eliminate definitional linear equations `ret_i = expr(...)` in topological order.
    std::vector<Term*> solved_expr(n_funs, nullptr);
    std::vector<size_t> elim_order;
    std::vector<uint8_t> conj_dead(conjuncts.size(), 0);

    bool progress = true;
    while (progress) {
        progress = false;
        for (size_t ci = 0; ci < conjuncts.size(); ++ci) {
            if (conj_dead[ci]) continue;
            Term* c = conjuncts[ci];
            if (!c || c == th_.true_term()) {
                conj_dead[ci] = 1;
                continue;
            }
            for (size_t fi = 0; fi < n_funs; ++fi) {
                if (solved_expr[fi] != nullptr || !seen_fn[fi]) continue;
                Term* rhs = try_isolate_linear_eq(th_, c, ret_vars[fi]);
                if (!rhs) continue;

                // Ensure every free var in `rhs` is either in `canon_args[fi]` or an unresolved
                // `ret_vars[fj]` whose arguments are a subset of `canon_args[fi]`.
                bool ok_deps = true;
                for (TermVariable* fv : rhs->free_vars()) {
                    auto rit = ret_to_idx.find(fv);
                    if (rit != ret_to_idx.end()) {
                        size_t fj = rit->second;
                        if (fj == fi || solved_expr[fj] != nullptr || !args_subset(fj, fi)) {
                            ok_deps = false;
                            break;
                        }
                    } else if (arg_sets[fi].count(fv) == 0) {
                        ok_deps = false;
                        break;
                    }
                }
                if (!ok_deps) continue;

                solved_expr[fi] = rhs;
                elim_order.push_back(fi);
                conj_dead[ci] = 1;

                std::unordered_map<TermVariable*, Term*> subst_one;
                subst_one[ret_vars[fi]] = rhs;
                for (size_t cj = 0; cj < conjuncts.size(); ++cj) {
                    if (conj_dead[cj]) continue;
                    conjuncts[cj] = substitute_term(th_, conjuncts[cj], subst_one);
                    if (opts_.rewrite_level != RewriteLevel::NONE) {
                        if (Term* rw = rewriter_.rewrite(conjuncts[cj])) conjuncts[cj] = rw;
                    }
                    if (conjuncts[cj] == th_.true_term()) conj_dead[cj] = 1;
                }
                progress = true;
                break;
            }
        }
    }

    if (elim_order.empty()) return std::nullopt;

    // Collect remaining live conjuncts and unresolved `ret_vars` occurring in them.
    std::vector<Term*> rem_conjuncts;
    std::unordered_set<size_t> rem_funs;
    for (size_t ci = 0; ci < conjuncts.size(); ++ci) {
        if (conj_dead[ci] || !conjuncts[ci] || conjuncts[ci] == th_.true_term()) continue;
        if (conjuncts[ci] == th_.false_term()) {
            return SynthResult{SynthStatus::NO_SOLUTION, {}};
        }
        rem_conjuncts.push_back(conjuncts[ci]);
        for (TermVariable* fv : conjuncts[ci]->free_vars()) {
            auto rit = ret_to_idx.find(fv);
            if (rit != ret_to_idx.end()) rem_funs.insert(rit->second);
        }
    }

    if (rem_funs.size() > 1) return std::nullopt;

    // If 1 function remains constrained, delegate it to 1-function SingleInvSolver.
    if (rem_funs.size() == 1) {
        size_t rfi = *rem_funs.begin();
        const auto& rsf = conj.synth_funs[rfi];
        SynthConjecture sub_conj;
        sub_conj.vars = conj.vars;
        sub_conj.synth_funs.push_back(rsf);

        std::vector<Term*> call_args(canon_args[rfi].begin(), canon_args[rfi].end());
        Term* call_term = th_.term(rsf.fn, call_args);
        std::unordered_map<TermVariable*, Term*> back_ret;
        back_ret[ret_vars[rfi]] = call_term;
        for (Term* rc : rem_conjuncts) {
            sub_conj.constraints.push_back(substitute_term(th_, rc, back_ret));
        }

        SingleInvOptions sub_opts = opts_;
        sub_opts.check_synth_sol = false;
        SingleInvSolver sub_solver(th_, std::move(sub_opts));
        auto sub_res = sub_solver.solve(sub_conj);
        if (!sub_res.has_value()) return std::nullopt;
        if (sub_res->status == SynthStatus::NO_SOLUTION) {
            return SynthResult{SynthStatus::NO_SOLUTION, {}};
        }
        if (sub_res->status != SynthStatus::SOLUTION || sub_res->solutions.empty()) {
            return std::nullopt;
        }
        // Express rfi's solution in terms of `canon_args[rfi]` for back-substitution.
        std::unordered_map<TermVariable*, Term*> p_to_canon;
        for (size_t k = 0; k < rsf.params.size(); ++k) {
            p_to_canon[rsf.params[k]] = canon_args[rfi][k];
        }
        solved_expr[rfi] = substitute_term(th_, sub_res->solutions[0].body, p_to_canon);
    } else if (!rem_conjuncts.empty()) {
        // Non-trivial remaining constraints with no synth-funs -> let verifier check UNSAT/SAT.
        return std::nullopt;
    }

    // Assign default values to any remaining unconstrained synth-funs.
    for (size_t fi = 0; fi < n_funs; ++fi) {
        if (solved_expr[fi] == nullptr) {
            solved_expr[fi] = default_term_value_for_sort(th_, conj.synth_funs[fi].ret_sort);
            if (!solved_expr[fi]) return std::nullopt;
        }
    }

    // Back-substitute eliminated definitions in reverse elimination order.
    std::unordered_map<TermVariable*, Term*> resolved_map;
    for (size_t fi = 0; fi < n_funs; ++fi) {
        bool was_elim = std::find(elim_order.begin(), elim_order.end(), fi) != elim_order.end();
        if (!was_elim) resolved_map[ret_vars[fi]] = solved_expr[fi];
    }
    for (size_t idx = elim_order.size(); idx > 0; --idx) {
        size_t fi = elim_order[idx - 1];
        Term* body_c = substitute_term(th_, solved_expr[fi], resolved_map);
        if (opts_.rewrite_level != RewriteLevel::NONE) {
            if (Term* rw = rewriter_.rewrite(body_c)) body_c = rw;
        }
        solved_expr[fi] = body_c;
        resolved_map[ret_vars[fi]] = body_c;
    }

    // Alpha-rename `canon_args[fi] -> sf[fi].params` and verify grammar conformance.
    std::vector<Term*> bodies(n_funs, nullptr);
    for (size_t fi = 0; fi < n_funs; ++fi) {
        const auto& sf = conj.synth_funs[fi];
        Term* b = solved_expr[fi];
        if (seen_fn[fi]) {
            std::unordered_map<TermVariable*, Term*> rename;
            for (size_t k = 0; k < sf.params.size(); ++k) {
                if (canon_args[fi][k] != sf.params[k]) {
                    rename[canon_args[fi][k]] = sf.params[k];
                }
            }
            if (!rename.empty()) b = substitute_term(th_, b, rename);
        }
        if (opts_.rewrite_level != RewriteLevel::NONE) {
            if (Term* rw = rewriter_.rewrite(b)) b = rw;
        }
        if (sf.has_user_grammar && !SygusSolver::term_matches_grammar(th_, sf.grammar, b)) {
            return std::nullopt;
        }
        bodies[fi] = b;
    }

    // Verify full multi-function solution tuple with SynthVerifier (+ strict check).
    std::unique_ptr<SynthVerifier> local_verifier;
    SynthVerifier* verifier = opt_verifier;
    if (!verifier) {
        local_verifier = std::make_unique<SynthVerifier>(th_, conj, opts_.timeout, opts_.sat_solver);
        verifier = local_verifier.get();
    }
    VerifyResult vr = verifier->verify(bodies, effective_step_timeout_ms());
    if (vr.status != LBool::UNSAT) return std::nullopt;
    if (opts_.check_synth_sol) {
        std::string err;
        if (!SynthVerifier::verify_solution_strict(
                th_, conj, bodies, err, opts_.timeout, opts_.sat_solver)) {
            throw SMTLIBException("check-synth-sol failed on multi-fun SingleInv solution: " + err);
        }
    }

    stats_.detected_single_inv = true;
    stats_.branches_extracted = static_cast<uint32_t>(n_funs);
    SynthResult res;
    res.status = SynthStatus::SOLUTION;
    res.solutions.reserve(n_funs);
    for (size_t fi = 0; fi < n_funs; ++fi) {
        const auto& sf = conj.synth_funs[fi];
        res.solutions.push_back(SynthFunSolution{sf.name, sf.params, sf.ret_sort, bodies[fi]});
    }
    return res;
}

std::optional<SynthResult> SingleInvSolver::try_solve_symmetric_2arg_si(
    const SynthConjecture& conj,
    SynthVerifier* opt_verifier) {
    if (conj.synth_funs.size() != 1 || !conj.rec_fun_axioms.empty() || !conj.assumes.empty()) {
        return std::nullopt;
    }
    const SynthFunDecl& sf = conj.synth_funs[0];
    if (!sf.fn || !sf.ret_sort || sf.has_user_grammar || sf.params.size() != 2) {
        return std::nullopt;
    }
    Sort* p0_sort = sf.params[0]->sort()->real_sort();
    Sort* p1_sort = sf.params[1]->sort()->real_sort();
    if (!p0_sort || p0_sort != p1_sort || !p0_sort->is_numeric_sort()) {
        return std::nullopt;
    }

    std::vector<Term*> conjuncts;
    for (Term* c : conj.constraints) {
        Term* t = strip_annotations(formula_unlet(c));
        if (th_.has_defined_funs()) t = expand_definitions(th_, t);
        flatten_and_conjuncts_si(t, conjuncts);
    }
    if (conjuncts.empty()) return std::nullopt;

    std::unordered_set<TermVariable*> univ_var_set(conj.vars.begin(), conj.vars.end());
    TermVariable* var_u = nullptr;
    TermVariable* var_v = nullptr;
    size_t sym_idx = conjuncts.size();

    // Locate symmetry constraint `(= (f u v) (f v u))` over two distinct universal variables.
    for (size_t ci = 0; ci < conjuncts.size(); ++ci) {
        Term* c = strip_annotations(conjuncts[ci]);
        if (!c->is_application() || !c->as_app()->function()->is_intern() ||
            c->as_app()->function()->name() != smtlib::EQUALS || c->as_app()->num_params() != 2) {
            continue;
        }
        Term* a = strip_annotations(c->as_app()->param(0));
        Term* b = strip_annotations(c->as_app()->param(1));
        if (!a->is_application() || !b->is_application()) continue;
        if (a->as_app()->function() != sf.fn || b->as_app()->function() != sf.fn) continue;
        if (a->as_app()->num_params() != 2 || b->as_app()->num_params() != 2) continue;
        Term* a0 = strip_annotations(a->as_app()->param(0));
        Term* a1 = strip_annotations(a->as_app()->param(1));
        Term* b0 = strip_annotations(b->as_app()->param(0));
        Term* b1 = strip_annotations(b->as_app()->param(1));
        if (!a0->is_variable() || !a1->is_variable() || !b0->is_variable() || !b1->is_variable()) {
            continue;
        }
        TermVariable* u = a0->as_var();
        TermVariable* v = a1->as_var();
        if (u != v && b0->as_var() == v && b1->as_var() == u &&
            univ_var_set.count(u) > 0 && univ_var_set.count(v) > 0) {
            var_u = u;
            var_v = v;
            sym_idx = ci;
            break;
        }
    }
    if (!var_u || !var_v || sym_idx == conjuncts.size()) return std::nullopt;

    // Verify all remaining conjuncts mention ONLY variables `{var_u, var_v}` and call `sf.fn`
    // only on `(var_u, var_v)` or `(var_v, var_u)`.
    bool valid = true;
    std::function<void(const Term*)> check_term = [&](const Term* t) {
        if (!t || !valid) return;
        switch (t->kind()) {
            case TermKind::Constant:
                return;
            case TermKind::Variable:
                if (t->as_var() != var_u && t->as_var() != var_v) valid = false;
                return;
            case TermKind::Annotated:
                check_term(t->as_annot()->subterm());
                return;
            case TermKind::Application: {
                const auto* app = t->as_app();
                if (app->function() == sf.fn) {
                    if (app->num_params() != 2) { valid = false; return; }
                    Term* x0 = strip_annotations(app->param(0));
                    Term* x1 = strip_annotations(app->param(1));
                    bool uv = (x0 == var_u && x1 == var_v);
                    bool vu = (x0 == var_v && x1 == var_u);
                    if (!uv && !vu) valid = false;
                    return;
                }
                for (Term* p : app->parameters()) check_term(p);
                return;
            }
            default:
                valid = false;
                return;
        }
    };
    for (size_t ci = 0; ci < conjuncts.size(); ++ci) {
        if (ci == sym_idx) continue;
        check_term(conjuncts[ci]);
        if (!valid) return std::nullopt;
    }

    // Rewrite every `(f v u)` in remaining conjuncts to `(f u v)` (valid under `f(u,v) = f(v,u)`),
    // then require `h(p0, p1)` to satisfy `p0 <= p1 => (phi(p0, p1, h) /\ phi(p1, p0, h))`.
    Term* f_uv = th_.term(sf.fn, var_u, var_v);
    Term* f_vu = th_.term(sf.fn, var_v, var_u);
    std::vector<Term*> phi_uv;
    for (size_t ci = 0; ci < conjuncts.size(); ++ci) {
        if (ci == sym_idx) continue;
        Term* norm_c = transform_term(th_, conjuncts[ci], [&](Term* sub) -> Term* {
            return (sub == f_vu) ? f_uv : sub;
        });
        phi_uv.push_back(norm_c);
    }
    if (phi_uv.empty()) return std::nullopt;

    TermVariable* p0 = sf.params[0];
    TermVariable* p1 = sf.params[1];
    Term* f_p01 = th_.term(sf.fn, p0, p1);
    Term* f_p10 = th_.term(sf.fn, p1, p0);

    std::unordered_map<TermVariable*, Term*> map_direct{{var_u, p0}, {var_v, p1}};
    std::unordered_map<TermVariable*, Term*> map_swapped{{var_u, p1}, {var_v, p0}};

    SynthConjecture sub_conj;
    sub_conj.vars = {p0, p1};
    sub_conj.synth_funs.push_back(sf);
    sub_conj.assumes.push_back(mk_bin_si(th_, smtlib::LEQ, p0, p1));
    for (Term* c : phi_uv) {
        sub_conj.constraints.push_back(substitute_term(th_, c, map_direct));
        Term* swapped = substitute_term(th_, c, map_swapped);
        // Under symmetry `h(p0, p1)` is used for both `(p0, p1)` and `(p1, p0)`.
        swapped = transform_term(th_, swapped, [&](Term* sub) -> Term* {
            return (sub == f_p10) ? f_p01 : sub;
        });
        sub_conj.constraints.push_back(swapped);
    }

    SingleInvOptions sub_opts = opts_;
    sub_opts.check_synth_sol = false;
    SingleInvSolver sub_solver(th_, std::move(sub_opts));
    auto sub_res = sub_solver.solve(sub_conj);
    if (!sub_res.has_value() || sub_res->status != SynthStatus::SOLUTION ||
        sub_res->solutions.empty()) {
        return std::nullopt;
    }

    Term* h_xy = sub_res->solutions[0].body;
    std::unordered_map<TermVariable*, Term*> swap_params{{p0, p1}, {p1, p0}};
    Term* h_yx = substitute_term(th_, h_xy, swap_params);
    Term* sol = (h_xy == h_yx)
                    ? h_xy
                    : th_.mk_ite(mk_bin_si(th_, smtlib::LEQ, p0, p1), h_xy, h_yx);
    if (opts_.rewrite_level != RewriteLevel::NONE) {
        if (Term* rw = rewriter_.rewrite(sol)) sol = rw;
    }

    std::unique_ptr<SynthVerifier> local_verifier;
    SynthVerifier* verifier = opt_verifier;
    if (!verifier) {
        local_verifier = std::make_unique<SynthVerifier>(th_, conj, opts_.timeout, opts_.sat_solver);
        verifier = local_verifier.get();
    }
    Term* one[1] = {sol};
    VerifyResult vr = verifier->verify(one, effective_step_timeout_ms());
    if (vr.status != LBool::UNSAT) return std::nullopt;
    if (opts_.check_synth_sol) {
        std::string err;
        if (!SynthVerifier::verify_solution_strict(
                th_, conj, one, err, opts_.timeout, opts_.sat_solver)) {
            throw SMTLIBException("check-synth-sol failed on symmetric SingleInv solution: " + err);
        }
    }

    stats_.detected_single_inv = true;
    stats_.branches_extracted = 2;
    SynthResult res;
    res.status = SynthStatus::SOLUTION;
    res.solutions.push_back(SynthFunSolution{sf.name, sf.params, sf.ret_sort, sol});
    return res;
}

std::optional<SynthResult> SingleInvSolver::solve(const SynthConjecture& conj,
                                                  SynthVerifier* opt_verifier) {
    stats_ = SingleInvStats{};
    rewriter_.set_level(opts_.rewrite_level);
    rewriter_.clear_cache();

    // Multi-function single-invocation fast path (definitional linear elimination + SI).
    if (conj.synth_funs.size() >= 2) {
        return try_solve_multi_fun_si(conj, opt_verifier);
    }

    SingleInvAnalysis a = analyze(th_, conj, opts_.enable_qe_preproc);
    if (!a.is_single_inv) {
        // 2-argument symmetric single-invocation fast path (`f(x, y) = f(y, x)` + SI constraints).
        return try_solve_symmetric_2arg_si(conj, opt_verifier);
    }

    stats_.detected_single_inv = true;
    stats_.used_qe_preproc = a.used_qe;

    const SynthFunDecl& sf = conj.synth_funs[0];
    std::unique_ptr<SynthVerifier> local_verifier;
    SynthVerifier* verifier = opt_verifier;
    if (!verifier) {
        local_verifier = std::make_unique<SynthVerifier>(th_, conj, opts_.timeout, opts_.sat_solver);
        verifier = local_verifier.get();
    }

    auto finalize_candidate = [&](Term* raw_sol) -> std::optional<SynthResult> {
        if (!raw_sol) return std::nullopt;
        Term* sol = raw_sol;

        if (sf.has_user_grammar) {
            if (SygusSolver::term_matches_grammar(th_, sf.grammar, sol)) {
                // Already conforms strictly to user grammar!
            } else {
                Term* rw_sol = (opts_.rewrite_level != RewriteLevel::NONE)
                                   ? rewriter_.rewrite(sol)
                                   : sol;
                if (rw_sol && SygusSolver::term_matches_grammar(th_, sf.grammar, rw_sol)) {
                    sol = rw_sol;
                } else {
                    stats_.used_reconstruct = true;
                    ReconstructOptions ropts = opts_.reconstruct_opts;
                    ropts.rewrite_level = opts_.rewrite_level;
                    ropts.minimize_grammar = opts_.minimize_grammar;
                    ropts.sat_solver = opts_.sat_solver;
                    ropts.timeout = opts_.timeout;
                    SygusReconstruct recons(th_, std::move(ropts));
                    auto rec = recons.reconstruct(sf.grammar, sol, verifier);
                    if (!rec.has_value()) {
                        return std::nullopt; // Clean fallback to PBE/Unif/CEGIS!
                    }
                    sol = *rec;
                }
            }
        } else if (opts_.rewrite_level != RewriteLevel::NONE) {
            if (Term* rw = rewriter_.rewrite(sol)) sol = rw;
        }

        // Verify candidate via SynthVerifier (+ independent strict check when requested).
        Term* one[1] = {sol};
        VerifyResult vr = verifier->verify(one, effective_step_timeout_ms());
        if (vr.status != LBool::UNSAT) return std::nullopt;
        if (opts_.check_synth_sol) {
            std::string err;
            if (!SynthVerifier::verify_solution_strict(
                    th_, conj, one, err, opts_.timeout, opts_.sat_solver)) {
                throw SMTLIBException("check-synth-sol failed on SingleInv solution: " + err);
            }
        }

        SynthResult res;
        res.status = SynthStatus::SOLUTION;
        res.solutions.push_back(SynthFunSolution{sf.name, sf.params, sf.ret_sort, sol});
        return res;
    };

    // Degenerate case: `f` does not occur in the conjecture at all.
    if (a.fn_unused) {
        Term* def = default_term_value_for_sort(th_, sf.ret_sort);
        if (!def) return std::nullopt;
        Term* one_def[1] = {def};
        VerifyResult vr = verifier->verify(one_def, effective_step_timeout_ms());
        if (vr.status == LBool::SAT) {
            return SynthResult{SynthStatus::NO_SOLUTION, {}};
        }
        if (vr.status == LBool::UNSAT) {
            return finalize_candidate(def);
        }
        return std::nullopt;
    }

    // Constructive extremal-bound pre-check: when `F(y, x)` contains multiple clean lower bounds
    // `y >= L_i` or upper bounds `y <= U_i` (e.g., `max_N` / `min_N` for large N), directly test
    // the let-free forward-only ITE extremum (verifies in O(N) instead of exponential pigeonhole).
    if (!sf.has_user_grammar && a.ret_var->sort()->real_sort()->is_numeric_sort()) {
        std::vector<Term*> lower_terms, upper_terms;
        collect_top_numeric_bounds(th_, a.matrix, a.ret_var, lower_terms, upper_terms);
        if (lower_terms.size() >= 2 && lower_terms.size() <= 48) {
            Term* fwd_max = build_forward_extremum_ite(th_, lower_terms, /*is_max=*/true);
            if (auto r = finalize_candidate(fwd_max); r.has_value()) {
                stats_.branches_extracted = static_cast<uint32_t>(lower_terms.size());
                return r;
            }
        }
        if (upper_terms.size() >= 2 && upper_terms.size() <= 48) {
            Term* fwd_min = build_forward_extremum_ite(th_, upper_terms, /*is_max=*/false);
            if (auto r = finalize_candidate(fwd_min); r.has_value()) {
                stats_.branches_extracted = static_cast<uint32_t>(upper_terms.size());
                return r;
            }
        }
    }

    // Build Skolemized matrix `F(sk_y, sk_x)` in parent Theory for MBP implicant extraction.
    const size_t arity = a.formal_params.size();
    std::vector<Term*> sk_x;
    sk_x.reserve(arity);
    std::unordered_map<TermVariable*, Term*> param_to_sk;
    std::unordered_map<Term*, TermVariable*, TermPtrHash, TermPtrEq> sk_to_param;

    // Use fresh unique TermVariables (never polluting parent Theory's declared symbols) as
    // Skolem placeholders in parent Theory, bound to 0-ary constants in the worker solvers.
    for (size_t i = 0; i < arity; ++i) {
        TermVariable* sx = th_.create_fresh_term_variable(
            "__si_skx_" + std::to_string(i), a.formal_params[i]->sort());
        sk_x.push_back(sx);
        param_to_sk[a.formal_params[i]] = sx;
        sk_to_param[sx] = a.formal_params[i];
    }
    TermVariable* sk_y = th_.create_fresh_term_variable("__si_sky", sf.ret_sort->real_sort());
    param_to_sk[a.ret_var] = sk_y;

    Term* matrix_sk = substitute_term(th_, a.matrix, param_to_sk);
    const std::string logic_name = "QF_ALL";

    // Two persistent incremental worker solvers:
    //   1. `uncovered_solver`: tracks `~G_1(sk_x) /\ ... /\ ~G_m(sk_x)` (UNSAT => complete!)
    //   2. `feas_solver`: holds `F(sk_y, sk_x)` (push `sk_x = c` -> UNSAT => NO_SOLUTION!)
    NullLogger log;
    OptionMap wopts(log, false);
    wopts.set(smtlib::PRINT_SUCCESS, false);
    wopts.set(smtlib::PRODUCE_MODELS, true);
    wopts.set(smtlib::STRICT_LOGIC_CHECK, false);
    if (!opts_.sat_solver.empty() && opts_.sat_solver != "auto") {
        wopts.set(":sat-solver", opts_.sat_solver);
    }

    HelixSolver uncovered_solver(wopts);
    HelixSolver feas_solver(wopts);
    uncovered_solver.set_logic(logic_name);
    feas_solver.set_logic(logic_name);

    TermTranslator tr_unc(th_, uncovered_solver.theory());
    TermTranslator tr_feas(th_, feas_solver.theory());
    tr_unc.clone_declarations();
    tr_feas.clone_declarations();

    std::vector<Term*> unc_x_terms;
    std::vector<Term*> feas_x_terms;
    unc_x_terms.reserve(arity);
    feas_x_terms.reserve(arity);
    for (size_t i = 0; i < arity; ++i) {
        Sort* ux_s = tr_unc.translate_sort(a.formal_params[i]->sort());
        FunctionSymbol* ux_fn = uncovered_solver.theory().declare_fun(
            "__si_ux_" + std::to_string(i), {}, ux_s);
        Term* ux_t = uncovered_solver.theory().term(ux_fn);
        tr_unc.bind_var(a.formal_params[i], ux_t);
        tr_unc.bind_var(sk_x[i]->as_var(), ux_t);
        unc_x_terms.push_back(ux_t);

        Sort* fx_s = tr_feas.translate_sort(a.formal_params[i]->sort());
        FunctionSymbol* fx_fn = feas_solver.theory().declare_fun(
            "__si_fx_" + std::to_string(i), {}, fx_s);
        Term* fx_t = feas_solver.theory().term(fx_fn);
        tr_feas.bind_var(a.formal_params[i], fx_t);
        tr_feas.bind_var(sk_x[i]->as_var(), fx_t);
        feas_x_terms.push_back(fx_t);
    }

    Sort* fy_s = tr_feas.translate_sort(sf.ret_sort->real_sort());
    FunctionSymbol* fy_fn = feas_solver.theory().declare_fun("__si_fy", {}, fy_s);
    Term* feas_y_term = feas_solver.theory().term(fy_fn);
    tr_feas.bind_var(a.ret_var, feas_y_term);
    tr_feas.bind_var(sk_y, feas_y_term);

    feas_solver.assert_term(tr_feas.translate_term(matrix_sk));

    std::vector<std::pair<Term*, Term*>> branches; // (guard_x, witness_x)

    for (uint32_t iter = 0; iter < opts_.max_branches && !is_timed_out(); ++iter) {
        ++stats_.iterations;
        int64_t step_to = effective_step_timeout_ms();
        if (step_to > 0) {
            uncovered_solver.set_option(smtlib::TIMEOUT, step_to);
            feas_solver.set_option(smtlib::TIMEOUT, step_to);
        }

        // Step A: Find an uncovered input point `c` (model of `~G_1 /\ ... /\ ~G_{m}`).
        LBool ur = LBool::UNKNOWN;
        try {
            ur = uncovered_solver.check_sat();
        } catch (...) {
            return std::nullopt;
        }

        if (ur == LBool::UNSAT) {
            // Entire input domain is covered! Build closed-form ITE decision list!
            stats_.branches_extracted = static_cast<uint32_t>(branches.size());
            Term* sol = build_decision_list(th_, branches, sf.ret_sort);
            return finalize_candidate(sol);
        }
        if (ur != LBool::SAT) return std::nullopt;

        // Extract uncovered concrete input point `c`.
        std::vector<Term*> pt_terms;
        SamplePoint pt_vals;
        pt_terms.reserve(arity);
        pt_vals.reserve(arity);
        if (arity > 0) {
            try {
                auto vals = uncovered_solver.get_value(unc_x_terms);
                if (vals.size() != arity) return std::nullopt;
                TermTranslator back_unc(uncovered_solver.theory(), th_);
                for (size_t i = 0; i < arity; ++i) {
                    Term* vt = vals[i].value ? back_unc.translate_term(vals[i].value) : nullptr;
                    if (!vt) return std::nullopt;
                    pt_terms.push_back(vt);
                    ConcreteValue cv = SygusEvaluator::from_term_static(vt);
                    if (cv.is_valid()) pt_vals.push_back(std::move(cv));
                }
            } catch (...) {
                return std::nullopt;
            }
        }

        // Step B: Solve `F(sk_y, c)` on `feas_solver`!
        feas_solver.push(1);
        for (size_t i = 0; i < arity; ++i) {
            Term* wval = tr_feas.translate_term(pt_terms[i]);
            feas_solver.assert_term(feas_solver.theory().mk_eq(feas_x_terms[i], wval));
        }

        LBool fr = LBool::UNKNOWN;
        try {
            fr = feas_solver.check_sat();
        } catch (...) {
            feas_solver.pop(1);
            return std::nullopt;
        }

        if (fr == LBool::UNSAT) {
            // Concrete input `c` has NO valid output `y`!
            // Proves `exists x. forall y. ~F(y, x)` => NO_SOLUTION (even unrestricted!).
            feas_solver.pop(1);
            return SynthResult{SynthStatus::NO_SOLUTION, {}};
        }
        if (fr != LBool::SAT) {
            feas_solver.pop(1);
            return std::nullopt;
        }

        // Step C: Extract concrete M(sk_y) and model-true implicant cube via MBP.
        TermTranslator back_feas(feas_solver.theory(), th_);
        Term* model_y_const = nullptr;
        try {
            Term* qy[1] = {feas_y_term};
            auto yv = feas_solver.get_value(qy);
            if (!yv.empty() && yv[0].value) {
                model_y_const = back_feas.translate_term(yv[0].value);
            }
        } catch (...) {
        }

        auto eval_fn = [&](Term* t) -> Term* {
            if (!t) return nullptr;
            try {
                Term* wt = tr_feas.translate_term(t);
                Term* q[1] = {wt};
                auto vals = feas_solver.get_value(q);
                if (vals.empty() || !vals[0].value) return nullptr;
                return back_feas.translate_term(vals[0].value);
            } catch (...) {
                return nullptr;
            }
        };

        std::vector<Term*> cube;
        Term* fmls[1] = {matrix_sk};
        mbp::collect_implicant_cube(th_, eval_fn, fmls, cube);

        std::vector<Term*> candidates = extract_witness_candidates(
            th_, cube, sk_y, sk_to_param, eval_fn, model_y_const, rewriter_);

        feas_solver.pop(1);

        // Step D: Pick best symbolic witness `w(x)` whose exact guard `G(x) = F(w(x), x)`
        // holds at `c` (preferring any total witness with `G(x) == true` immediately!).
        Term* chosen_w = nullptr;
        Term* chosen_g = nullptr;
        for (Term* w_cand : candidates) {
            std::unordered_map<TermVariable*, Term*> subst_y;
            subst_y[a.ret_var] = w_cand;
            Term* g_raw = substitute_term(th_, a.matrix, subst_y);
            Term* g_rw = (opts_.rewrite_level != RewriteLevel::NONE)
                             ? rewriter_.rewrite(g_raw)
                             : g_raw;
            if (!g_rw) g_rw = g_raw;

            if (g_rw == th_.true_term()) {
                chosen_w = w_cand;
                chosen_g = th_.true_term();
                break;
            }
            if (g_rw == th_.false_term()) continue;

            if (!chosen_w) {
                auto at_c = check_guard_at_point(g_rw, a.formal_params, pt_vals, pt_terms, logic_name);
                if (at_c.has_value() && *at_c == th_.true_term()) {
                    chosen_w = w_cand;
                    chosen_g = g_rw;
                    // Keep checking briefly in case a subsequent candidate has guard `true`?
                    // Only check the first 3 candidates for total guard `true`, then stop.
                    if (candidates.size() <= 4) continue;
                    break;
                }
            }
        }

        if (!chosen_w || !chosen_g) return std::nullopt;

        if (chosen_g == th_.true_term()) {
            // Total solution found! Return `chosen_w` directly without redundant earlier branches.
            stats_.branches_extracted = 1;
            return finalize_candidate(chosen_w);
        }
        branches.emplace_back(chosen_g, chosen_w);

        // Exclude covered region `G_i(x)` from `uncovered_solver`.
        Term* wg = tr_unc.translate_term(chosen_g);
        uncovered_solver.assert_term(uncovered_solver.theory().mk_not(wg));
    }

    // Reached max_branches or timed out: safely return std::nullopt so caller falls back.
    return std::nullopt;
}

} // namespace helix::sygus
