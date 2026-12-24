#include "opt/optsmt.hpp"
#include "logic/bigint.hpp"
#include "logic/smtlib_constants.hpp"

#include <algorithm>
#include <unordered_set>

namespace helix::opt {

namespace {

inline std::string opt_reason_str(ReasonUnknown r) {
    switch (r) {
        case ReasonUnknown::NONE: return "";
        case ReasonUnknown::MEMOUT: return "memout";
        case ReasonUnknown::TIMEOUT: return "timeout";
        case ReasonUnknown::INCOMPLETE: return "incomplete";
        case ReasonUnknown::CANCELLED: return "cancelled";
        case ReasonUnknown::CRASHED: return "crashed";
        case ReasonUnknown::RESOURCE_OUT: return "resource out";
    }
    return "unknown";
}

struct ScopedPop {
    HelixSolver& s;
    explicit ScopedPop(HelixSolver& solver) : s(solver) { s.push(1); }
    ~ScopedPop() { s.pop(1); }
};

Term* mk_cmp(Theory& th, std::string_view op, Term* a, Term* b) {
    Sort* s = a->sort();
    Sort* s2[2] = {s, s};
    return th.term(th.get_function(op, s2), a, b);
}

Term* mk_bv_cmp(Theory& th, std::string_view op, Term* a, Term* b) {
    Sort* s = a->sort();
    Sort* s2[2] = {s, s};
    return th.term(th.get_function(op, s2), a, b);
}

Term* eval_term(HelixSolver& s, Term* t) {
    Term* arr[1] = {t};
    auto vals = s.get_value(arr);
    return vals.empty() ? nullptr : vals[0].value;
}

bool term_to_rational(Term* t, Rational& out) {
    if (!t || !t->is_constant()) return false;
    if (t->sort()->is_numeric_sort()) {
        out = t->as_const()->rational();
        return true;
    }
    if (t->sort()->is_bitvec_sort()) {
        out = Rational::value_of(t->as_const()->as_bigint());
        return true;
    }
    return false;
}

bool term_to_bigint(Term* t, BigInt& out) {
    if (!t || !t->is_constant()) return false;
    if (t->sort()->is_bitvec_sort()) {
        out = t->as_const()->as_bigint();
        return true;
    }
    if (t->sort()->is_int_sort() || (t->sort()->is_real_sort() && t->as_const()->rational().is_integral())) {
        out = t->as_const()->rational().numerator();
        return true;
    }
    return false;
}

Term* mk_neg_term(Theory& th, Term* t) {
    Sort* s = t->sort();
    if (s->is_bitvec_sort()) {
        Sort* s1[1] = {s};
        return th.term(th.get_function(smtlib::BVNOT, s1), t);
    }
    Sort* s1[1] = {s};
    return th.term(th.get_function(smtlib::MINUS, s1), t);
}

OptValue adjust_result_val(const OptValue& v, bool is_max, bool is_bv, uint32_t bv_width) {
    if (is_max) return v;
    if (is_bv) {
        if (!v.is_finite()) return v;
        BigInt max_u = (BigInt(1) << bv_width) - BigInt(1);
        return OptValue::from_rational(Rational::value_of(max_u - v.finite.numerator()));
    }
    return v.negate();
}

void save_model(HelixSolver& s, OptSmtResult& res) {
    res.have_model = true;
    capture_solver_model(s, res.const_model, res.model_string,
                         res.func_interps, res.sort_universes, res.div_zero_interps);
}

// Checks whether a term tree is strictly linear arithmetic + Boolean (no quantifiers,
// UF, arrays, datatypes, BV, lambdas, or nonlinear *, div, mod, /).
bool is_pure_linear_term(const Term* root) {
    if (!root) return true;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        const Sort* rs = t->sort()->real_sort();
        if (!rs->is_bool_sort() && !rs->is_int_sort() && !rs->is_real_sort()) return false;
        if (t->is_quantified() || t->is_lambda() || t->is_match()) return false;
        if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_application()) {
            const auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            if (fn->is_uninterpreted()) {
                if (app->num_params() > 0) return false;
                continue;
            }
            std::string_view nm = fn->name();
            if (nm == smtlib::MUL) {
                int non_const = 0;
                for (Term* p : app->parameters()) {
                    const Term* sp = p;
                    while (sp->is_annotated()) sp = sp->as_annot()->subterm();
                    if (!sp->is_constant()) {
                        // Allow unary minus of a constant as constant.
                        bool is_neg_const = sp->is_application() &&
                                            sp->as_app()->function()->name() == smtlib::MINUS &&
                                            sp->as_app()->num_params() == 1 &&
                                            sp->as_app()->param(0)->is_constant();
                        if (!is_neg_const) ++non_const;
                    }
                }
                if (non_const >= 2) return false;
            } else if (nm == smtlib::DIVIDE || nm == smtlib::DIV || nm == smtlib::MOD) {
                if (nm != smtlib::DIVIDE) return false;
                for (size_t i = 1; i < app->num_params(); ++i) {
                    const Term* sp = app->param(i);
                    while (sp->is_annotated()) sp = sp->as_annot()->subterm();
                    bool is_nonzero_const = false;
                    if (sp->is_constant() && sp->sort()->is_numeric_sort()) {
                        is_nonzero_const = !sp->as_const()->rational().is_zero();
                    } else if (sp->is_application() &&
                               sp->as_app()->function()->name() == smtlib::MINUS &&
                               sp->as_app()->num_params() == 1 &&
                               sp->as_app()->param(0)->is_constant() &&
                               sp->as_app()->param(0)->sort()->is_numeric_sort()) {
                        is_nonzero_const = !sp->as_app()->param(0)->as_const()->rational().is_zero();
                    }
                    if (!is_nonzero_const) return false;
                }
            } else if (nm == smtlib::TO_INT || nm == smtlib::IS_INT || nm == smtlib::ABS ||
                       nm == smtlib::DIVISIBLE || nm == smtlib::SELECT || nm == smtlib::STORE) {
                if (nm != smtlib::ABS && nm != smtlib::TO_REAL) return false;
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        }
    }
    return true;
}

OptSmtResult optimize_bv_max(HelixSolver& s, Term* obj) {
    OptSmtResult res;
    Theory& th = s.theory();
    const uint32_t w = obj->sort()->bitvec_width();
    const BigInt max_u = (BigInt(1) << w) - BigInt(1);

    BigInt lo(0);
    BigInt hi = max_u;
    bool have_model = false;

    {
        ScopedPop sc(s);
        LBool r = s.check_sat();
        if (r == LBool::UNSAT) {
            res.status = LBool::UNSAT;
            return res;
        }
        if (r == LBool::UNKNOWN) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = opt_reason_str(s.reason_unknown());
            return res;
        }
        if (!term_to_bigint(eval_term(s, obj), lo)) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = "could not evaluate BitVec objective";
            return res;
        }
        have_model = true;
        save_model(s, res);

        while (lo < hi) {
            BigInt diff = hi - lo;
            BigInt mid = lo + ((diff + BigInt(1)) >> 1);
            s.push(1);
            s.assert_term(mk_bv_cmp(th, smtlib::BVUGE, obj, th.bitvec_const(mid, w)));
            LBool mr = s.check_sat();
            if (mr == LBool::SAT) {
                BigInt mv = mid;
                if (term_to_bigint(eval_term(s, obj), mv) && mv > lo) {
                    lo = mv;
                } else {
                    lo = mid;
                }
                save_model(s, res);
                s.pop(1);
            } else if (mr == LBool::UNSAT) {
                hi = mid - BigInt(1);
                s.pop(1);
            } else {
                s.pop(1);
                res.status = LBool::UNKNOWN;
                res.lower = OptValue::from_rational(Rational::value_of(lo));
                res.upper = OptValue::from_rational(Rational::value_of(hi));
                res.reason_unknown = opt_reason_str(s.reason_unknown());
                return res;
            }
        }
    }

    if (have_model) {
        res.status = LBool::SAT;
        res.lower = OptValue::from_rational(Rational::value_of(lo));
        res.upper = OptValue::from_rational(Rational::value_of(lo));
    }
    return res;
}

OptSmtResult optimize_int_max_search(HelixSolver& s, Term* obj, bool pure_linear_safe) {
    OptSmtResult res;
    Theory& th = s.theory();
    Sort* int_s = th.int_sort();

    // Introduce fresh proxy variable so LinArSolve sees `obj_var` directly for ray certification.
    static uint64_t aux_ctr = 0;
    std::string nm = "@opt_i_" + std::to_string(aux_ctr++);
    Term* obj_var = th.term(th.get_or_create_fresh_aux_fun(nm, {}, int_s));

    BigInt best(0);
    bool has_upper = false;
    BigInt upper(0);
    bool have_model = false;

    {
        ScopedPop sc(s);
        if (pure_linear_safe) {
            s.assert_term(th.mk_eq(obj_var, obj));
        }

        LBool r0 = s.check_sat();
        if (r0 == LBool::UNSAT) {
            res.status = LBool::UNSAT;
            return res;
        }
        if (r0 == LBool::UNKNOWN) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = opt_reason_str(s.reason_unknown());
            return res;
        }
        if (!term_to_bigint(eval_term(s, obj), best)) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = "could not evaluate Int objective";
            return res;
        }
        have_model = true;
        save_model(s, res);

        // If pure linear, ask Simplex for an exact LP relaxation upper bound / unboundedness proof!
        if (pure_linear_safe && s.has_simplex_model()) {
            LinVar* lv = s.linar()->find_base_var(obj_var);
            if (lv) {
                uint32_t pushed = 0;
                auto pop_all = [&]() {
                    if (pushed > 0) {
                        s.pop(pushed);
                        pushed = 0;
                    }
                };
                BigInt branch_lo = best;
                while (true) {
                    LinVar* cur_lv = s.linar()->find_base_var(obj_var);
                    if (!cur_lv) break;
                    auto opt_r = s.linar()->optimize_var_max(cur_lv);
                    if (opt_r.status == LinArSolve::OptResult::UNBOUNDED) {
                        pop_all();
                        res.status = LBool::SAT;
                        res.lower = OptValue::pos_inf();
                        res.upper = OptValue::pos_inf();
                        return res;
                    }
                    if (opt_r.status == LinArSolve::OptResult::OPTIMAL) {
                        s.invalidate_model();
                        Rational rval = opt_r.value.real();
                        BigInt lp_hi = rval.floor().numerator();
                        if (opt_r.value.eps().is_negative() && rval.is_integral()) {
                            lp_hi -= BigInt(1);
                        }
                        if (lp_hi < branch_lo) lp_hi = branch_lo;
                        // Explore if any OTHER Boolean branch achieves > lp_hi.
                        s.push(1);
                        ++pushed;
                        s.assert_term(mk_cmp(th, smtlib::GT, obj_var, th.numeral(lp_hi, int_s)));
                        LBool br = s.check_sat();
                        if (br == LBool::SAT) {
                            BigInt mv = lp_hi + BigInt(1);
                            if (term_to_bigint(eval_term(s, obj), mv) && mv > best) {
                                best = mv;
                                save_model(s, res);
                            }
                            if (mv > branch_lo) branch_lo = mv;
                            continue;
                        }
                        s.pop(1);
                        --pushed;
                        if (br == LBool::UNSAT) {
                            has_upper = true;
                            upper = lp_hi;
                            break;
                        }
                    }
                    break;
                }
                pop_all();
            }
        }

        // Phase 1: Geometric climbing (if no upper bound proven yet).
        BigInt step(1);
        uint32_t climb_rounds = 0;
        while (!has_upper) {
            BigInt target = best + step;
            s.push(1);
            s.assert_term(mk_cmp(th, smtlib::GEQ, obj, th.numeral(target, int_s)));
            LBool mr = s.check_sat();
            if (mr == LBool::SAT) {
                BigInt mv = target;
                if (term_to_bigint(eval_term(s, obj), mv) && mv > best) best = mv;
                else best = target;
                save_model(s, res);
                if (pure_linear_safe && s.has_simplex_model()) {
                    if (LinVar* lv = s.linar()->find_base_var(obj_var)) {
                        auto opt_r = s.linar()->optimize_var_max(lv);
                        if (opt_r.status == LinArSolve::OptResult::UNBOUNDED) {
                            s.pop(1);
                            res.status = LBool::SAT;
                            res.lower = OptValue::pos_inf();
                            res.upper = OptValue::pos_inf();
                            return res;
                        }
                        if (opt_r.status == LinArSolve::OptResult::OPTIMAL) {
                            s.invalidate_model();
                        }
                    }
                }
                s.pop(1);
                step = step << 1;
                ++climb_rounds;
                if (climb_rounds >= 128) {
                    res.status = LBool::UNKNOWN;
                    res.lower = OptValue::from_rational(Rational::value_of(best));
                    res.upper = OptValue::pos_inf();
                    res.reason_unknown = "could not prove upper bound for integer objective";
                    return res;
                }
            } else if (mr == LBool::UNSAT) {
                has_upper = true;
                upper = target - BigInt(1);
                s.pop(1);
            } else {
                s.pop(1);
                res.status = LBool::UNKNOWN;
                res.lower = OptValue::from_rational(Rational::value_of(best));
                res.upper = OptValue::pos_inf();
                res.reason_unknown = opt_reason_str(s.reason_unknown());
                return res;
            }
        }

        // Phase 2: Exact binary search over [best, upper].
        while (best < upper) {
            BigInt diff = upper - best;
            BigInt mid = best + ((diff + BigInt(1)) >> 1);
            s.push(1);
            s.assert_term(mk_cmp(th, smtlib::GEQ, obj, th.numeral(mid, int_s)));
            LBool mr = s.check_sat();
            if (mr == LBool::SAT) {
                BigInt mv = mid;
                if (term_to_bigint(eval_term(s, obj), mv) && mv > best) best = mv;
                else best = mid;
                save_model(s, res);
                s.pop(1);
            } else if (mr == LBool::UNSAT) {
                upper = mid - BigInt(1);
                s.pop(1);
            } else {
                s.pop(1);
                res.status = LBool::UNKNOWN;
                res.lower = OptValue::from_rational(Rational::value_of(best));
                res.upper = OptValue::from_rational(Rational::value_of(upper));
                res.reason_unknown = opt_reason_str(s.reason_unknown());
                return res;
            }
        }
    }

    if (have_model) {
        res.status = LBool::SAT;
        res.lower = OptValue::from_rational(Rational::value_of(best));
        res.upper = OptValue::from_rational(Rational::value_of(best));
    }
    return res;
}

OptSmtResult optimize_real_max(HelixSolver& s, Term* obj, const OptSmtConfig& cfg, bool pure_linear_safe) {
    OptSmtResult res;
    Theory& th = s.theory();
    Sort* real_s = th.real_sort();

    static uint64_t aux_ctr = 0;
    std::string nm = "@opt_r_" + std::to_string(aux_ctr++);
    Term* obj_var = th.term(th.get_or_create_fresh_aux_fun(nm, {}, real_s));

    {
        ScopedPop sc(s);
        if (pure_linear_safe) {
            s.assert_term(th.mk_eq(obj_var, obj));
        }

        LBool r0 = s.check_sat();
        if (r0 == LBool::UNSAT) {
            res.status = LBool::UNSAT;
            return res;
        }
        if (r0 == LBool::UNKNOWN) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = opt_reason_str(s.reason_unknown());
            return res;
        }

        Rational best_model_val = Rational::zero();
        if (!term_to_rational(eval_term(s, obj), best_model_val)) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = "could not evaluate Real objective";
            return res;
        }
        save_model(s, res);
        OptValue best_bound = OptValue::from_rational(best_model_val, 0);

        // Fast exact path: Simplex-in-the-loop across Boolean branches (handles strict bounds,
        // disequalities, and unbounded rays with zero bisection error!).
        if (pure_linear_safe && s.has_simplex_model()) {
            LinVar* lv = s.linar()->find_base_var(obj_var);
            if (lv) {
                uint32_t pushed = 0;
                auto pop_all = [&]() {
                    if (pushed > 0) {
                        s.pop(pushed);
                        pushed = 0;
                    }
                };
                bool solved_exact = false;
                while (true) {
                    LinVar* cur_lv = s.linar()->find_base_var(obj_var);
                    if (!cur_lv) break;
                    auto opt_r = s.linar()->optimize_var_max(cur_lv);
                    if (opt_r.status == LinArSolve::OptResult::UNBOUNDED) {
                        pop_all();
                        res.status = LBool::SAT;
                        res.lower = OptValue::pos_inf();
                        res.upper = OptValue::pos_inf();
                        return res;
                    }
                    if (opt_r.status != LinArSolve::OptResult::OPTIMAL) {
                        break;
                    }
                    s.invalidate_model();
                    Rational rval = opt_r.value.real();
                    int8_t eps = opt_r.value.eps().is_negative() ? -1 : 0;
                    OptValue cand = OptValue::from_rational(rval, eps);
                    bool has_diseq = s.linar()->has_active_diseqs();

                    if (eps == 0 && !has_diseq) {
                        // Attained exact optimum on this Boolean branch!
                        if (cand > best_bound) {
                            best_bound = cand;
                            save_model(s, res);
                        }
                    } else if (eps < 0) {
                        // Open supremum r - eps; witness model from check_sat() stays strictly < r.
                        if (cand > best_bound) {
                            best_bound = cand;
                            // Capture valid model strictly below r (already verified by check_sat).
                            save_model(s, res);
                        }
                    } else {
                        // eps == 0 with active disequalities: verify whether obj == r is truly attainable!
                        s.push(1);
                        s.assert_term(th.mk_eq(obj_var, th.constant(rval, real_s)));
                        LBool eqr = s.check_sat();
                        if (eqr == LBool::SAT) {
                            if (cand > best_bound) {
                                best_bound = cand;
                                save_model(s, res);
                            }
                            s.pop(1);
                        } else if (eqr == LBool::UNSAT) {
                            s.pop(1);
                            OptValue open_c = OptValue::from_rational(rval, -1);
                            if (open_c > best_bound) {
                                best_bound = open_c;
                            }
                            cand = open_c;
                        } else {
                            s.pop(1);
                            break;
                        }
                    }

                    // Search for any Boolean branch strictly improving over `cand`.
                    // Note: if cand is (r, 0), require obj > r; if cand is (r, -1), require obj >= r.
                    s.push(1);
                    ++pushed;
                    s.assert_term(mk_cmp(th,
                                         cand.eps_coeff < 0 ? smtlib::GEQ : smtlib::GT,
                                         obj_var,
                                         th.constant(cand.finite, real_s)));
                    LBool next_r = s.check_sat();
                    if (next_r == LBool::UNSAT) {
                        pop_all();
                        solved_exact = true;
                        break;
                    }
                    if (next_r != LBool::SAT) {
                        pop_all();
                        res.status = LBool::UNKNOWN;
                        res.lower = best_bound;
                        res.upper = OptValue::pos_inf();
                        res.reason_unknown = opt_reason_str(s.reason_unknown());
                        return res;
                    }
                    // Save witness model from the newly discovered strictly better branch.
                    save_model(s, res);
                }
                pop_all();
                if (solved_exact) {
                    res.status = LBool::SAT;
                    res.lower = best_bound;
                    res.upper = best_bound;
                    return res;
                }
            }
        }

        // Fallback (nonlinear / mixed theory): geometric climbing + bounded bisection.
        Rational lo = best_bound.finite;
        bool has_upper = false;
        Rational hi = Rational::zero();
        Rational step = Rational::one();
        for (uint32_t i = 0; i < cfg.bisect_rounds && !has_upper; ++i) {
            Rational target = lo.add(step);
            s.push(1);
            s.assert_term(mk_cmp(th, smtlib::GEQ, obj, th.constant(target, real_s)));
            LBool mr = s.check_sat();
            if (mr == LBool::SAT) {
                Rational mv = target;
                if (term_to_rational(eval_term(s, obj), mv) && mv > lo) lo = mv;
                else lo = target;
                save_model(s, res);
                s.pop(1);
                step = step.mul(Rational::two());
            } else if (mr == LBool::UNSAT) {
                has_upper = true;
                hi = target;
                s.pop(1);
            } else {
                s.pop(1);
                break;
            }
        }

        if (!has_upper) {
            res.status = LBool::UNKNOWN;
            res.lower = OptValue::from_rational(lo);
            res.upper = OptValue::pos_inf();
            res.reason_unknown = "could not prove upper bound for real objective";
            return res;
        }

        // Bisection refinement.
        for (uint32_t i = 0; i < cfg.bisect_rounds && lo < hi; ++i) {
            Rational mid = lo.add(hi).mul(Rational::value_of(1, 2));
            s.push(1);
            s.assert_term(mk_cmp(th, smtlib::GEQ, obj, th.constant(mid, real_s)));
            LBool mr = s.check_sat();
            if (mr == LBool::SAT) {
                Rational mv = mid;
                if (term_to_rational(eval_term(s, obj), mv) && mv > lo) lo = mv;
                else lo = mid;
                save_model(s, res);
                s.pop(1);
            } else if (mr == LBool::UNSAT) {
                hi = mid;
                s.pop(1);
            } else {
                s.pop(1);
                break;
            }
        }

        // Verify whether lo == hi or strict bound.
        if (lo == hi) {
            res.status = LBool::SAT;
            res.lower = OptValue::from_rational(lo);
            res.upper = OptValue::from_rational(hi);
        } else {
            res.status = LBool::UNKNOWN;
            res.lower = OptValue::from_rational(lo);
            res.upper = OptValue::from_rational(hi);
            res.reason_unknown = "real objective bisection limit reached";
        }
    }
    return res;
}

} // namespace

bool is_pure_linear_problem(const std::vector<Term*>& assertions, Term* obj) {
    if (!is_pure_linear_term(obj)) return false;
    for (Term* a : assertions) {
        if (!is_pure_linear_term(a)) return false;
    }
    return true;
}

OptSmtResult optimize_objective(HelixSolver& s,
                                Term* obj,
                                bool is_max,
                                const OptSmtConfig& cfg,
                                bool commit_optimal,
                                bool pure_linear_safe) {
    if (!obj) {
        OptSmtResult r;
        r.reason_unknown = "null objective";
        return r;
    }
    Theory& th = s.theory();
    Sort* rs = obj->sort()->real_sort();
    const bool is_bv = rs->is_bitvec_sort();
    const uint32_t bv_w = is_bv ? rs->bitvec_width() : 0;

    Term* max_obj = is_max ? obj : mk_neg_term(th, obj);
    OptSmtResult raw;
    if (is_bv) {
        raw = optimize_bv_max(s, max_obj);
    } else if (rs->is_int_sort()) {
        raw = optimize_int_max_search(s, max_obj, pure_linear_safe);
    } else if (rs->is_real_sort()) {
        raw = optimize_real_max(s, max_obj, cfg, pure_linear_safe);
    } else {
        raw.reason_unknown = "objective must be Int, Real, or BitVec";
        return raw;
    }

    OptValue lo = adjust_result_val(raw.lower, is_max, is_bv, bv_w);
    OptValue hi = adjust_result_val(raw.upper, is_max, is_bv, bv_w);
    if (!is_max) std::swap(lo, hi);
    raw.lower = std::move(lo);
    raw.upper = std::move(hi);

    if (commit_optimal && raw.status == LBool::SAT) {
        const OptValue& opt_v = is_max ? raw.upper : raw.lower;
        if (opt_v.is_finite() && !opt_v.has_eps()) {
            if (is_bv) {
                s.assert_term(th.mk_eq(obj, th.bitvec_const(opt_v.finite.numerator(), bv_w)));
            } else {
                s.assert_term(th.mk_eq(obj, th.constant(opt_v.finite, rs)));
            }
        }
    }
    return raw;
}

} // namespace helix::opt
