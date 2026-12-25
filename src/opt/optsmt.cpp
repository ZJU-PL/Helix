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
                         res.func_interps, res.sort_universes, res.div_zero_interps,
                         res.fp_partial_interps);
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
        const bool is_uninterp_atom_sort =
            !rs->is_bool_sort() && !rs->is_int_sort() && !rs->is_real_sort() &&
            !rs->is_internal() && !rs->is_array_sort() && !rs->is_bitvec_sort() &&
            !rs->is_fp_sort() && !rs->is_rm_sort() &&
            !rs->is_datatype_sort() && !rs->is_finite_field_sort() && rs->num_args() == 0;
        if (!rs->is_bool_sort() && !rs->is_int_sort() && !rs->is_real_sort() && !is_uninterp_atom_sort) {
            return false;
        }
        if (t->is_quantified() || t->is_lambda() || t->is_match()) return false;
        if (is_uninterp_atom_sort) {
            if (!t->is_application() || !t->as_app()->function()->is_uninterpreted() ||
                t->as_app()->num_params() != 0) {
                return false;
            }
            continue;
        }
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

Term* mk_bv_bit_eq(Theory& th, Term* obj, uint32_t bit_idx, bool bit_val) {
    std::string sb = std::to_string(bit_idx);
    std::string_view idxs[2] = {sb, sb};
    Sort* ps[1] = {obj->sort()};
    FunctionSymbol* ext = th.get_function_with_result(smtlib::EXTRACT, idxs, nullptr, ps);
    Term* bit_term = th.term(ext, obj);
    return th.mk_eq(bit_term, th.bitvec_const(BigInt(bit_val ? 1 : 0), 1));
}

// Model-guided MSB-first BitVec maximization (OBV-BS):
// Pins each bit from MSB down to LSB using single-bit extract assumptions (zero fresh
// w-bit comparators, zero inner push/pop, full learned-clause preservation). Whenever the
// current satisfying model already has bit i = 1, commits that bit with no solver call.
OptSmtResult optimize_bv_max(HelixSolver& s, Term* obj) {
    OptSmtResult res;
    Theory& th = s.theory();
    const uint32_t w = obj->sort()->bitvec_width();
    if (w == 0) {
        res.status = LBool::UNKNOWN;
        res.reason_unknown = "zero-width BitVec objective";
        return res;
    }

    BigInt cur(0);
    BigInt hi = BigInt::pow2(w) - BigInt(1);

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
        if (!term_to_bigint(eval_term(s, obj), cur)) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = "could not evaluate BitVec objective";
            return res;
        }
        save_model(s, res);

        std::vector<Term*> fixed_assumps;
        fixed_assumps.reserve(w);
        std::vector<Term*> trial_assumps;
        trial_assumps.reserve(w);

        for (uint32_t step = w; step > 0; --step) {
            const uint32_t bit = step - 1;
            if (mpz_tstbit(cur.raw(), bit) != 0) {
                // Model-guided skip: current model already witnesses bit = 1 with all higher
                // bits pinned, so pin bit = 1 with zero solver call.
                fixed_assumps.push_back(mk_bv_bit_eq(th, obj, bit, true));
                continue;
            }

            Term* bit_eq_1 = mk_bv_bit_eq(th, obj, bit, true);
            trial_assumps = fixed_assumps;
            trial_assumps.push_back(bit_eq_1);
            LBool mr = s.check_sat_assuming(trial_assumps);
            if (mr == LBool::SAT) {
                BigInt mv = cur;
                if (term_to_bigint(eval_term(s, obj), mv) && mpz_tstbit(mv.raw(), bit) != 0) {
                    cur = mv;
                } else {
                    cur = cur | BigInt::pow2(bit);
                }
                save_model(s, res);
                fixed_assumps.push_back(bit_eq_1);
            } else if (mr == LBool::UNSAT) {
                hi -= BigInt::pow2(bit);
                fixed_assumps.push_back(mk_bv_bit_eq(th, obj, bit, false));
            } else {
                res.status = LBool::UNKNOWN;
                res.lower = OptValue::from_rational(Rational::value_of(cur));
                res.upper = OptValue::from_rational(Rational::value_of(hi));
                res.reason_unknown = opt_reason_str(s.reason_unknown());
                return res;
            }
        }
    }

    res.status = LBool::SAT;
    res.lower = OptValue::from_rational(Rational::value_of(cur));
    res.upper = OptValue::from_rational(Rational::value_of(cur));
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
    Sort* int_s = th.int_sort();

    static uint64_t aux_ctr = 0;
    std::string nm = "@opt_r_" + std::to_string(aux_ctr++);
    Term* obj_var = th.term(th.get_or_create_fresh_aux_fun(nm, {}, real_s));

    auto capture_cur_int_vals = [&]() -> std::vector<std::pair<Term*, BigInt>> {
        std::vector<std::pair<Term*, BigInt>> vals;
        if (!s.has_simplex_model()) return vals;
        for (LinVar* v : s.linar()->vars()) {
            if (v->is_slack || !v->is_int || !v->term) continue;
            Rational rv = s.linar()->get_var_value(v);
            if (!rv.is_integral()) return {};
            vals.emplace_back(v->term, rv.numerator());
        }
        return vals;
    };

    enum class SliceStatus : uint8_t { FAILED = 0, OPTIMAL = 1, UNBOUNDED = 2 };
    auto optimize_on_fixed_int_slice = [&](const std::vector<std::pair<Term*, BigInt>>& int_vals,
                                           OptValue& best_bound) -> SliceStatus {
        if (int_vals.empty() || !pure_linear_safe) return SliceStatus::FAILED;
        ScopedPop slice_sc(s);
        for (const auto& [t, iv] : int_vals) {
            s.assert_term(th.mk_eq(t, th.numeral(iv, int_s)));
        }
        if (s.check_sat() != LBool::SAT || !s.has_simplex_model()) return SliceStatus::FAILED;
        LinVar* slv = s.linar()->find_base_var(obj_var);
        if (!slv) return SliceStatus::FAILED;
        auto opt_r = s.linar()->optimize_var_max(slv);
        if (opt_r.status == LinArSolve::OptResult::UNBOUNDED) {
            return SliceStatus::UNBOUNDED;
        }
        if (opt_r.status != LinArSolve::OptResult::OPTIMAL) return SliceStatus::FAILED;
        s.invalidate_model();
        if (s.linar()->has_fractional_or_eps_int_var()) return SliceStatus::FAILED;

        Rational rval = opt_r.value.real();
        int8_t eps = opt_r.value.eps().is_negative() ? -1 : 0;
        OptValue cand = OptValue::from_rational(rval, eps);
        bool violated_diseq = s.linar()->has_violated_active_diseq();
        if (eps == 0 && !violated_diseq) {
            if (cand > best_bound) {
                best_bound = cand;
                save_model(s, res);
            }
            return SliceStatus::OPTIMAL;
        }
        if (eps < 0) {
            if (cand > best_bound) {
                best_bound = cand;
                if (!violated_diseq) {
                    save_model(s, res);
                }
            }
            return SliceStatus::OPTIMAL;
        }
        // eps == 0 with a violated real disequality on this fixed-Int slice: verify attainability.
        s.push(1);
        s.assert_term(th.mk_eq(obj_var, th.constant(rval, real_s)));
        LBool eqr = s.check_sat();
        if (eqr == LBool::SAT) {
            if (cand > best_bound) {
                best_bound = cand;
                save_model(s, res);
            }
            s.pop(1);
            return SliceStatus::OPTIMAL;
        }
        s.pop(1);
        if (eqr == LBool::UNSAT) {
            OptValue open_c = OptValue::from_rational(rval, -1);
            if (open_c > best_bound) {
                best_bound = open_c;
            }
            return SliceStatus::OPTIMAL;
        }
        return SliceStatus::FAILED;
    };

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
        bool has_proven_upper = false;
        Rational proven_upper = Rational::zero();
        bool saw_mixed_lira = false;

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
                auto cur_int_vals = capture_cur_int_vals();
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

                    // Mixed QF_LIRA guard: Simplex LP relaxation may assign fractional values
                    // to Int variables or move Int variables onto a forbidden `distinct`
                    // hyperplane (which cannot be avoided by infinitesimal real perturbation).
                    // Never treat such an LP vertex as an attained/open optimum or build a
                    // model from it; jump on the current fixed-Int slice and use `cand` purely
                    // as a sound LP upper bound on this branch.
                    const bool violated_diseq = s.linar()->has_violated_active_diseq();
                    if (s.linar()->has_fractional_or_eps_int_var() ||
                        (s.linar()->has_int_vars() && violated_diseq)) {
                        saw_mixed_lira = true;
                        SliceStatus sst = optimize_on_fixed_int_slice(cur_int_vals, best_bound);
                        if (sst == SliceStatus::UNBOUNDED) {
                            pop_all();
                            res.status = LBool::SAT;
                            res.lower = OptValue::pos_inf();
                            res.upper = OptValue::pos_inf();
                            return res;
                        }
                        // Check whether any other Boolean branch beats this branch's LP bound.
                        s.push(1);
                        ++pushed;
                        s.assert_term(mk_cmp(th,
                                             cand.eps_coeff < 0 ? smtlib::GEQ : smtlib::GT,
                                             obj_var,
                                             th.constant(cand.finite, real_s)));
                        LBool next_r = s.check_sat();
                        if (next_r == LBool::SAT) {
                            Rational mv = cand.finite;
                            if (term_to_rational(eval_term(s, obj), mv)) {
                                OptValue mc = OptValue::from_rational(mv, 0);
                                if (mc > best_bound) {
                                    best_bound = mc;
                                    save_model(s, res);
                                }
                            }
                            cur_int_vals = capture_cur_int_vals();
                            continue;
                        }
                        pop_all();
                        if (next_r == LBool::UNSAT) {
                            has_proven_upper = true;
                            proven_upper = cand.finite;
                        }
                        break;
                    }

                    if (eps == 0 && !violated_diseq) {
                        // Attained exact optimum on this Boolean branch!
                        if (cand > best_bound) {
                            best_bound = cand;
                            save_model(s, res);
                        }
                    } else if (eps < 0) {
                        // Open supremum r - eps; only capture model if no active diseq is hit.
                        if (cand > best_bound) {
                            best_bound = cand;
                            if (!violated_diseq) {
                                save_model(s, res);
                            }
                        }
                    } else {
                        // eps == 0 with a violated real disequality (pure LRA): verify attainability!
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
                    Rational mv = cand.finite;
                    if (term_to_rational(eval_term(s, obj), mv)) {
                        OptValue mc = OptValue::from_rational(mv, 0);
                        if (mc > best_bound) {
                            best_bound = mc;
                            save_model(s, res);
                        }
                    }
                    cur_int_vals = capture_cur_int_vals();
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

        // Exact mixed-LIRA refinement (fixed-Int slice jumps + LP-bounded binary search).
        // Solves both attained rationals and strict open suprema (r - eps) exactly without
        // bisection stalls on fractional Int relaxations.
        if (saw_mixed_lira && pure_linear_safe) {
            auto probe_strictly_better = [&]() -> LBool {
                s.push(1);
                s.assert_term(mk_cmp(th,
                                     best_bound.eps_coeff < 0 ? smtlib::GEQ : smtlib::GT,
                                     obj_var,
                                     th.constant(best_bound.finite, real_s)));
                LBool pr = s.check_sat();
                if (pr == LBool::SAT) {
                    Rational mv = best_bound.finite;
                    if (term_to_rational(eval_term(s, obj), mv)) {
                        OptValue mc = OptValue::from_rational(mv, 0);
                        if (mc > best_bound) {
                            best_bound = mc;
                            save_model(s, res);
                        }
                    }
                    auto ivs = capture_cur_int_vals();
                    s.pop(1);
                    SliceStatus sst = optimize_on_fixed_int_slice(ivs, best_bound);
                    if (sst == SliceStatus::UNBOUNDED) {
                        res.status = LBool::SAT;
                        res.lower = OptValue::pos_inf();
                        res.upper = OptValue::pos_inf();
                        return LBool::SAT; // signaled via res.upper.is_pos_inf()
                    }
                    return LBool::SAT;
                }
                s.pop(1);
                return pr;
            };

            // Phase 1: direct slice jumps (closes small/medium mixed-LIRA in 1-6 calls).
            for (uint32_t j = 0; j < 8; ++j) {
                LBool pr = probe_strictly_better();
                if (res.upper.is_pos_inf() && res.status == LBool::SAT) return res;
                if (pr == LBool::UNSAT) {
                    res.status = LBool::SAT;
                    res.lower = best_bound;
                    res.upper = best_bound;
                    return res;
                }
                if (pr != LBool::SAT) {
                    res.status = LBool::UNKNOWN;
                    res.lower = best_bound;
                    res.upper = has_proven_upper ? OptValue::from_rational(proven_upper) : OptValue::pos_inf();
                    res.reason_unknown = opt_reason_str(s.reason_unknown());
                    return res;
                }
            }

            // Phase 2: geometric climb (if no LP upper bound yet) + binary search with slice jumps.
            Rational hi = proven_upper;
            bool has_hi = has_proven_upper;
            Rational step = Rational::one();
            for (uint32_t i = 0; i < cfg.bisect_rounds && !has_hi; ++i) {
                Rational target = best_bound.finite.add(step);
                s.push(1);
                s.assert_term(mk_cmp(th, smtlib::GEQ, obj_var, th.constant(target, real_s)));
                LBool mr = s.check_sat();
                if (mr == LBool::SAT) {
                    Rational mv = target;
                    if (term_to_rational(eval_term(s, obj), mv)) {
                        OptValue mc = OptValue::from_rational(mv, 0);
                        if (mc > best_bound) {
                            best_bound = mc;
                            save_model(s, res);
                        }
                    }
                    auto ivs = capture_cur_int_vals();
                    if (s.has_simplex_model()) {
                        if (LinVar* lv = s.linar()->find_base_var(obj_var)) {
                            auto opt_r = s.linar()->optimize_var_max(lv);
                            if (opt_r.status == LinArSolve::OptResult::UNBOUNDED) {
                                s.pop(1);
                                res.status = LBool::SAT;
                                res.lower = OptValue::pos_inf();
                                res.upper = OptValue::pos_inf();
                                return res;
                            }
                            s.invalidate_model();
                        }
                    }
                    s.pop(1);
                    if (optimize_on_fixed_int_slice(ivs, best_bound) == SliceStatus::UNBOUNDED) {
                        res.status = LBool::SAT;
                        res.lower = OptValue::pos_inf();
                        res.upper = OptValue::pos_inf();
                        return res;
                    }
                    step = step.mul(Rational::two());
                } else if (mr == LBool::UNSAT) {
                    has_hi = true;
                    hi = target;
                    s.pop(1);
                } else {
                    s.pop(1);
                    break;
                }
            }

            if (has_hi) {
                for (uint32_t i = 0; i < cfg.bisect_rounds && best_bound.finite < hi; ++i) {
                    if (hi.sub(best_bound.finite) <= Rational::one()) {
                        LBool pr = probe_strictly_better();
                        if (res.upper.is_pos_inf() && res.status == LBool::SAT) return res;
                        if (pr == LBool::UNSAT) {
                            res.status = LBool::SAT;
                            res.lower = best_bound;
                            res.upper = best_bound;
                            return res;
                        }
                        if (pr != LBool::SAT) break;
                        continue;
                    }
                    Rational mid = best_bound.finite.add(hi).mul(Rational::value_of(1, 2));
                    s.push(1);
                    s.assert_term(mk_cmp(th, smtlib::GEQ, obj_var, th.constant(mid, real_s)));
                    LBool mr = s.check_sat();
                    if (mr == LBool::SAT) {
                        Rational mv = mid;
                        if (term_to_rational(eval_term(s, obj), mv)) {
                            OptValue mc = OptValue::from_rational(mv, 0);
                            if (mc > best_bound) {
                                best_bound = mc;
                                save_model(s, res);
                            }
                        }
                        auto ivs = capture_cur_int_vals();
                        s.pop(1);
                        if (optimize_on_fixed_int_slice(ivs, best_bound) == SliceStatus::UNBOUNDED) {
                            res.status = LBool::SAT;
                            res.lower = OptValue::pos_inf();
                            res.upper = OptValue::pos_inf();
                            return res;
                        }
                    } else if (mr == LBool::UNSAT) {
                        hi = mid;
                        s.pop(1);
                    } else {
                        s.pop(1);
                        break;
                    }
                }
                // Final exact closure check at best_bound.
                LBool pr = probe_strictly_better();
                if (res.upper.is_pos_inf() && res.status == LBool::SAT) return res;
                if (pr == LBool::UNSAT) {
                    res.status = LBool::SAT;
                    res.lower = best_bound;
                    res.upper = best_bound;
                    return res;
                }
            }
            res.status = LBool::UNKNOWN;
            res.lower = best_bound;
            res.upper = has_hi ? OptValue::from_rational(hi) : OptValue::pos_inf();
            res.reason_unknown = "mixed LIRA objective refinement limit reached";
            return res;
        }

        // Fallback (nonlinear / mixed theory): geometric climbing + bounded bisection.
        Rational lo = best_bound.finite;
        bool has_upper = has_proven_upper;
        Rational hi = proven_upper;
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
        } else if (opt_v.has_eps()) {
            // A later lexicographic objective cannot be optimized soundly by fixing an
            // earlier objective to an unattainable open bound (r +- eps).
            raw.status = LBool::UNKNOWN;
            raw.reason_unknown = "later lexicographic objectives after an unattained open optimum are not supported";
        }
    }
    return raw;
}

SymbaBoxResult optimize_box_symba(HelixSolver& s,
                                  const std::vector<BoxObjectiveSpec>& specs,
                                  const OptSmtConfig& cfg) {
    SymbaBoxResult out;
    out.results.resize(specs.size());
    if (specs.empty()) return out;

    Theory& th = s.theory();
    const size_t n = specs.size();

    struct SymbaItem {
        Term* orig = nullptr;
        Term* max_obj = nullptr;
        Term* proxy_var = nullptr;
        bool is_max = true;
        bool is_real = false;
        bool is_int = false;
        bool is_bv = false;
        uint32_t bv_width = 0;
        bool pure_lin = false;
        bool closed = false;
        OptValue best = OptValue::neg_inf();
        uint32_t stagnant_steps = 0;
    };

    std::vector<SymbaItem> items(n);
    std::vector<size_t> arith_idxs;
    static uint64_t symba_ctr = 0;
    for (size_t i = 0; i < n; ++i) {
        auto& it = items[i];
        it.orig = specs[i].term;
        it.is_max = specs[i].is_max;
        Sort* rs = it.orig ? it.orig->sort()->real_sort() : nullptr;
        if (!rs || (!rs->is_int_sort() && !rs->is_real_sort() && !rs->is_bitvec_sort())) {
            out.results[i].status = LBool::UNKNOWN;
            out.results[i].reason_unknown = "objective must be Int, Real, or BitVec";
            out.overall = LBool::UNKNOWN;
            out.reason_unknown = out.results[i].reason_unknown;
            it.closed = true;
            continue;
        }
        it.is_real = rs->is_real_sort();
        it.is_int = rs->is_int_sort();
        it.is_bv = rs->is_bitvec_sort();
        it.bv_width = it.is_bv ? rs->bitvec_width() : 0;
        it.pure_lin = specs[i].pure_linear_safe && (it.is_real || it.is_int);
        it.max_obj = it.is_max ? it.orig : mk_neg_term(th, it.orig);
        if (it.is_real || it.is_int) {
            if (it.pure_lin) {
                std::string nm = "@symba_" + std::to_string(symba_ctr++);
                it.proxy_var = th.term(th.get_or_create_fresh_aux_fun(nm, {}, rs));
            }
            arith_idxs.push_back(i);
        }
    }

    auto capture_out_model = [&]() {
        out.have_model = true;
        capture_solver_model(s, out.const_model, out.model_string,
                             out.func_interps, out.sort_universes, out.div_zero_interps,
                             out.fp_partial_interps);
    };

    auto finalize_item = [&](size_t i, LBool st, const OptValue& raw_lo, const OptValue& raw_hi,
                             const std::string& reason = "") {
        auto& it = items[i];
        it.closed = true;
        out.results[i].status = st;
        out.results[i].reason_unknown = reason;
        OptValue lo = adjust_result_val(raw_lo, it.is_max, it.is_bv, it.bv_width);
        OptValue hi = adjust_result_val(raw_hi, it.is_max, it.is_bv, it.bv_width);
        if (!it.is_max) std::swap(lo, hi);
        out.results[i].lower = std::move(lo);
        out.results[i].upper = std::move(hi);
        if (st == LBool::UNKNOWN && out.overall == LBool::SAT) {
            out.overall = LBool::UNKNOWN;
            out.reason_unknown = reason;
        }
    };

    auto eval_and_update = [&](size_t i, bool& improved_any) {
        auto& it = items[i];
        if (it.closed) return;
        Rational rval = Rational::zero();
        if (!term_to_rational(eval_term(s, it.max_obj), rval)) return;
        OptValue cand = OptValue::from_rational(rval, 0);
        if (cand > it.best) {
            it.best = cand;
            it.stagnant_steps = 0;
            improved_any = true;
        }
    };

    if (!arith_idxs.empty()) {
        ScopedPop sc(s);
        for (size_t i : arith_idxs) {
            if (items[i].proxy_var) {
                s.assert_term(th.mk_eq(items[i].proxy_var, items[i].max_obj));
            }
        }

        // Initial check initializes EVERY arithmetic objective simultaneously!
        LBool r0 = s.check_sat();
        if (r0 == LBool::UNSAT) {
            out.overall = LBool::UNSAT;
            for (size_t i = 0; i < n; ++i) out.results[i].status = LBool::UNSAT;
            return out;
        }
        if (r0 == LBool::UNKNOWN) {
            std::string rs = opt_reason_str(s.reason_unknown());
            out.overall = LBool::UNKNOWN;
            out.reason_unknown = rs;
            for (size_t i = 0; i < n; ++i) {
                out.results[i].status = LBool::UNKNOWN;
                out.results[i].reason_unknown = rs;
            }
            return out;
        }

        bool init_imp = false;
        for (size_t i : arith_idxs) eval_and_update(i, init_imp);
        capture_out_model();

        // Cooperative Simplex vertex/ray jumps on the initial Boolean branch.
        auto probe_simplex_on_branch = [&](size_t i) {
            auto& it = items[i];
            if (it.closed || !it.proxy_var || !s.has_simplex_model()) return;
            LinVar* lv = s.linar()->find_base_var(it.proxy_var);
            if (!lv) return;
            auto opt_r = s.linar()->optimize_var_max(lv);
            if (opt_r.status == LinArSolve::OptResult::UNBOUNDED) {
                finalize_item(i, LBool::SAT, OptValue::pos_inf(), OptValue::pos_inf());
                return;
            }
            if (opt_r.status == LinArSolve::OptResult::OPTIMAL) {
                s.invalidate_model();
                const bool violated_diseq = s.linar()->has_violated_active_diseq();
                if (it.is_real && !s.linar()->has_fractional_or_eps_int_var() &&
                    !(s.linar()->has_int_vars() && violated_diseq)) {
                    Rational rval = opt_r.value.real();
                    int8_t eps = opt_r.value.eps().is_negative() ? -1 : 0;
                    OptValue cand = OptValue::from_rational(rval, eps);
                    if (eps == 0 && violated_diseq) {
                        s.push(1);
                        s.assert_term(th.mk_eq(it.proxy_var, th.constant(rval, th.real_sort())));
                        LBool eqr = s.check_sat();
                        if (eqr == LBool::UNSAT) {
                            s.pop(1);
                            cand = OptValue::from_rational(rval, -1);
                        } else if (eqr == LBool::SAT) {
                            if (cand > it.best) {
                                it.best = cand;
                                capture_out_model();
                            }
                            s.pop(1);
                            return;
                        } else {
                            s.pop(1);
                            return;
                        }
                    }
                    if (cand > it.best) {
                        it.best = cand;
                        if (eps == 0 && !violated_diseq) capture_out_model();
                    }
                }
            }
        };

        for (size_t i : arith_idxs) probe_simplex_on_branch(i);

        // Global-Push loop: assert OR_{i in U} strict_better(obj_i, best_i).
        // A single UNSAT simultaneously closes EVERY remaining unclosed objective!
        while (true) {
            std::vector<size_t> unclosed;
            for (size_t i : arith_idxs) {
                if (!items[i].closed) unclosed.push_back(i);
            }
            if (unclosed.empty()) break;

            // If any objective is non-linear or jumped too many times (e.g. wide Int range),
            // close it exactly via `optimize_objective` on the same shared worker.
            bool handled_fallback = false;
            for (size_t i : unclosed) {
                auto& it = items[i];
                if (!it.pure_lin || it.stagnant_steps >= 4) {
                    auto single = optimize_objective(s, it.orig, it.is_max, cfg, false, it.pure_lin);
                    out.results[i].status = single.status;
                    out.results[i].lower = single.lower;
                    out.results[i].upper = single.upper;
                    out.results[i].reason_unknown = single.reason_unknown;
                    it.closed = true;
                    if (single.have_model && (!out.have_model || single.status == LBool::SAT)) {
                        out.have_model = true;
                        out.const_model = std::move(single.const_model);
                        out.model_string = std::move(single.model_string);
                        out.func_interps = std::move(single.func_interps);
                        out.sort_universes = std::move(single.sort_universes);
                        out.div_zero_interps = std::move(single.div_zero_interps);
                        out.fp_partial_interps = std::move(single.fp_partial_interps);
                    }
                    if (single.status == LBool::UNSAT) {
                        out.overall = LBool::UNSAT;
                        return out;
                    }
                    if (single.status == LBool::UNKNOWN && out.overall == LBool::SAT) {
                        out.overall = LBool::UNKNOWN;
                        out.reason_unknown = single.reason_unknown;
                    }
                    handled_fallback = true;
                    break;
                }
            }
            if (handled_fallback) continue;

            std::vector<Term*> disj;
            disj.reserve(unclosed.size());
            for (size_t i : unclosed) {
                auto& it = items[i];
                Sort* rs = it.is_real ? th.real_sort() : th.int_sort();
                Term* lhs = it.proxy_var ? it.proxy_var : it.max_obj;
                std::string_view cmp_op = (it.best.eps_coeff < 0) ? smtlib::GEQ : smtlib::GT;
                disj.push_back(mk_cmp(th, cmp_op, lhs, th.constant(it.best.finite, rs)));
            }

            s.push(1);
            s.assert_term(disj.size() == 1 ? disj[0] : th.mk_or(disj));
            LBool mr = s.check_sat();
            if (mr == LBool::UNSAT) {
                s.pop(1);
                // Simultaneous optimality proof for ALL remaining unclosed objectives!
                for (size_t i : unclosed) {
                    finalize_item(i, LBool::SAT, items[i].best, items[i].best);
                }
                break;
            }
            if (mr == LBool::UNKNOWN) {
                std::string rs = opt_reason_str(s.reason_unknown());
                s.pop(1);
                for (size_t i : unclosed) {
                    finalize_item(i, LBool::UNKNOWN, items[i].best, OptValue::pos_inf(), rs);
                }
                break;
            }

            // SAT: update ALL unclosed objectives from this single model, then jump via Simplex.
            bool improved_any = false;
            for (size_t i : unclosed) {
                OptValue prev = items[i].best;
                eval_and_update(i, improved_any);
                if (items[i].best == prev) ++items[i].stagnant_steps;
            }
            if (improved_any) capture_out_model();
            const bool has_int_vars = s.has_simplex_model() && s.linar()->has_int_vars();
            for (size_t i : unclosed) {
                OptValue prev = items[i].best;
                probe_simplex_on_branch(i);
                if (!items[i].closed && items[i].best == prev && (items[i].is_int || has_int_vars)) {
                    ++items[i].stagnant_steps;
                }
            }
            s.pop(1);
        }
    }

    // Optimize any BitVec objectives on the same shared worker using model-guided OBV.
    for (size_t i = 0; i < n; ++i) {
        if (items[i].closed) continue;
        auto single = optimize_objective(s, items[i].orig, items[i].is_max, cfg, false, false);
        out.results[i].status = single.status;
        out.results[i].lower = single.lower;
        out.results[i].upper = single.upper;
        out.results[i].reason_unknown = single.reason_unknown;
        items[i].closed = true;
        if (single.have_model && (!out.have_model || i + 1 == n)) {
            out.have_model = true;
            out.const_model = std::move(single.const_model);
            out.model_string = std::move(single.model_string);
            out.func_interps = std::move(single.func_interps);
            out.sort_universes = std::move(single.sort_universes);
            out.div_zero_interps = std::move(single.div_zero_interps);
            out.fp_partial_interps = std::move(single.fp_partial_interps);
        }
        if (single.status == LBool::UNSAT) {
            out.overall = LBool::UNSAT;
            return out;
        }
        if (single.status == LBool::UNKNOWN && out.overall == LBool::SAT) {
            out.overall = LBool::UNKNOWN;
            out.reason_unknown = single.reason_unknown;
        }
    }
    return out;
}

} // namespace helix::opt
