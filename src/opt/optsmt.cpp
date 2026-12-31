#include "opt/optsmt_internal.hpp"

#include <algorithm>
#include <atomic>
#include <chrono>
#include <functional>
#include <unordered_map>
#include <unordered_set>

namespace helix::opt {

using namespace detail;

namespace {

bool is_const_arith_expr(const Term* root, Rational* out_val = nullptr, int depth = 0) {
    if (!root || depth > 32) return false;
    const Term* sp = root;
    while (sp->is_annotated()) sp = sp->as_annot()->subterm();
    if (sp->is_constant() && sp->sort()->is_numeric_sort()) {
        if (out_val) *out_val = sp->as_const()->rational();
        return true;
    }
    if (!sp->is_application()) return false;
    const auto* app = sp->as_app();
    FunctionSymbol* fn = app->function();
    if (fn->is_defined() && fn->definition() && app->num_params() == 0) {
        return is_const_arith_expr(fn->definition(), out_val, depth + 1);
    }
    std::string_view nm = fn->name();
    auto ps = app->parameters();
    if (nm == smtlib::MINUS && ps.size() == 1) {
        Rational v;
        if (!is_const_arith_expr(ps[0], &v, depth + 1)) return false;
        if (out_val) *out_val = v.negate();
        return true;
    }
    if (nm == smtlib::TO_REAL && ps.size() == 1) {
        return is_const_arith_expr(ps[0], out_val, depth + 1);
    }
    if (nm == smtlib::ABS && ps.size() == 1) {
        Rational v;
        if (!is_const_arith_expr(ps[0], &v, depth + 1)) return false;
        if (out_val) *out_val = v.abs();
        return true;
    }
    if (nm == smtlib::PLUS && !ps.empty()) {
        Rational acc = Rational::zero();
        for (Term* p : ps) {
            Rational v;
            if (!is_const_arith_expr(p, &v, depth + 1)) return false;
            acc = acc.add(v);
        }
        if (out_val) *out_val = acc;
        return true;
    }
    if (nm == smtlib::MINUS && ps.size() >= 2) {
        Rational acc;
        if (!is_const_arith_expr(ps[0], &acc, depth + 1)) return false;
        for (size_t i = 1; i < ps.size(); ++i) {
            Rational v;
            if (!is_const_arith_expr(ps[i], &v, depth + 1)) return false;
            acc = acc.sub(v);
        }
        if (out_val) *out_val = acc;
        return true;
    }
    if (nm == smtlib::MUL && !ps.empty()) {
        Rational acc = Rational::one();
        for (Term* p : ps) {
            Rational v;
            if (!is_const_arith_expr(p, &v, depth + 1)) return false;
            acc = acc.mul(v);
        }
        if (out_val) *out_val = acc;
        return true;
    }
    if (nm == smtlib::DIVIDE && ps.size() >= 2) {
        Rational acc;
        if (!is_const_arith_expr(ps[0], &acc, depth + 1)) return false;
        for (size_t i = 1; i < ps.size(); ++i) {
            Rational v;
            if (!is_const_arith_expr(ps[i], &v, depth + 1) || v.is_zero()) return false;
            acc = acc.div(v);
        }
        if (out_val) *out_val = acc;
        return true;
    }
    return false;
}

bool check_linear_term_impl(const Term* root, bool allow_uf_array_dt) {
    if (!root) return true;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    uint32_t def_expansions = 0;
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
        const bool sort_ok =
            rs->is_bool_sort() || rs->is_int_sort() || rs->is_real_sort() ||
            rs->is_bitvec_sort() || is_uninterp_atom_sort ||
            (allow_uf_array_dt && (rs->is_array_sort() || rs->is_datatype_sort() ||
                                   (!rs->is_internal() && !rs->is_fp_sort() && !rs->is_rm_sort() &&
                                    !rs->is_finite_field_sort())));
        if (!sort_ok) {
            return false;
        }
        if (t->is_quantified() || t->is_lambda() || t->is_match()) return false;
        if (t->is_variable() || t->is_constant()) continue;
        if (is_uninterp_atom_sort && !allow_uf_array_dt) {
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
            if (fn->is_defined() && fn->definition()) {
                if (++def_expansions > 256) return false;
                for (Term* p : app->parameters()) stk.push_back(p);
                stk.push_back(fn->definition());
                continue;
            }
            if (fn->is_uninterpreted()) {
                if (!allow_uf_array_dt && app->num_params() > 0) return false;
                for (Term* p : app->parameters()) stk.push_back(p);
                continue;
            }
            if (allow_uf_array_dt && (fn->is_constructor() || fn->is_selector() || fn->is_tester())) {
                for (Term* p : app->parameters()) stk.push_back(p);
                continue;
            }
            std::string_view nm = fn->name();
            if (nm == "true" || nm == "false") continue;
            if (allow_uf_array_dt &&
                (nm == smtlib::SELECT || nm == smtlib::STORE || nm == smtlib::CONST_SYM)) {
                for (Term* p : app->parameters()) stk.push_back(p);
                continue;
            }
            // Pure BitVec sub-expressions (without int<->bv conversions) only act as
            // Boolean propositions relative to the linear arithmetic solver.
            if (rs->is_bitvec_sort()) {
                if (nm == smtlib::INT_TO_BV || nm == smtlib::NAT2BV || nm == "int2bv") return false;
                for (Term* p : app->parameters()) stk.push_back(p);
                continue;
            }
            if (rs->is_bool_sort() &&
                (nm == smtlib::BVULT || nm == smtlib::BVULE || nm == smtlib::BVUGT || nm == smtlib::BVUGE ||
                 nm == smtlib::BVSLT || nm == smtlib::BVSLE || nm == smtlib::BVSGT || nm == smtlib::BVSGE ||
                 nm == smtlib::BVCOMP)) {
                for (Term* p : app->parameters()) stk.push_back(p);
                continue;
            }
            if (nm == smtlib::NOT || nm == smtlib::AND || nm == smtlib::OR ||
                nm == smtlib::IMPLIES || nm == smtlib::XOR ||
                nm == smtlib::EQUALS || nm == smtlib::DISTINCT || nm == smtlib::ITE ||
                nm == smtlib::PLUS || nm == smtlib::MINUS ||
                nm == smtlib::LT || nm == smtlib::LEQ || nm == smtlib::GT || nm == smtlib::GEQ ||
                nm == smtlib::TO_REAL || nm == smtlib::ABS ||
                nm == smtlib::AT_MOST || nm == smtlib::AT_LEAST ||
                nm == smtlib::PBLE || nm == smtlib::PBGE || nm == smtlib::PBEQ) {
                for (Term* p : app->parameters()) stk.push_back(p);
                continue;
            }
            if (nm == smtlib::MUL) {
                int non_const = 0;
                for (Term* p : app->parameters()) {
                    if (!is_const_arith_expr(p)) ++non_const;
                }
                if (non_const >= 2) return false;
                for (Term* p : app->parameters()) stk.push_back(p);
                continue;
            }
            if (nm == smtlib::DIVIDE) {
                if (app->num_params() < 2) return false;
                for (size_t i = 1; i < app->num_params(); ++i) {
                    Rational dv;
                    if (!is_const_arith_expr(app->param(i), &dv) || dv.is_zero()) return false;
                }
                for (Term* p : app->parameters()) stk.push_back(p);
                continue;
            }
            // Any other theory operator (e.g. div, mod, to_int, is_int, divisible,
            // ubv_to_int, sbv_to_int, bv2nat, int2bv, str.*, fp.*, ff.*, power, ...)
            // is NOT linear.
            return false;
        }
    }
    return true;
}

bool is_simplex_linear_problem(const std::vector<Term*>& assertions, Term* obj) {
    if (!obj || !obj->sort()->real_sort()->is_numeric_sort()) return false;
    if (!check_linear_term_impl(obj, true)) return false;
    for (Term* a : assertions) {
        if (!check_linear_term_impl(a, true)) return false;
    }
    return true;
}

} // namespace

bool is_pure_linear_term(const Term* root) {
    return check_linear_term_impl(root, false);
}


namespace {

OptSmtResult optimize_bv_max(HelixSolver& s, Term* obj, const OptSmtConfig& cfg,
                             std::vector<Term*>& out_extra) {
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
    ScopedOptBudget budget(s, cfg.timeout_ms);
    const bool has_callback = static_cast<bool>(cfg.on_model);

    {
        ScopedPop sc(s);
        if (budget.expired_or_clamp()) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = "timeout";
            return res;
        }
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
        save_model(s, res, &cfg, &out_extra);
        if (!out_extra.empty()) return res;

        // Defer asserting already-satisfied `bit=1` constraints until the next solver call
        // so the live SAT model stays valid for zero-cost final model extraction.
        std::vector<Term*> pending_asserts;
        pending_asserts.reserve(w);
        bool model_live = true;
        bool model_dirty = false;
        auto flush_pending = [&]() {
            if (pending_asserts.empty()) return;
            if (!has_callback && (cfg.timeout_ms > 0 || cfg.rlimit > 0) && model_live && model_dirty) {
                save_model(s, res);
                model_dirty = false;
            }
            for (Term* pa : pending_asserts) s.assert_term(pa);
            pending_asserts.clear();
            model_live = false;
        };

        for (uint32_t step = w; step > 0; --step) {
            const uint32_t bit = step - 1;
            if (mpz_tstbit(cur.raw(), bit) != 0) {
                pending_asserts.push_back(mk_bv_bit_eq(th, obj, bit, true));
                continue;
            }
            if (budget.expired_or_clamp()) {
                if (!has_callback && model_live) {
                    save_model(s, res);
                }
                res.status = LBool::UNKNOWN;
                res.lower = OptValue::from_rational(Rational::value_of(cur));
                res.upper = OptValue::from_rational(Rational::value_of(hi));
                res.reason_unknown = "timeout";
                return res;
            }

            flush_pending();
            Term* bit_eq_1 = mk_bv_bit_eq(th, obj, bit, true);
            Term* probe[1] = {bit_eq_1};
            LBool mr = s.check_sat_assuming(probe);
            if (mr == LBool::SAT) {
                BigInt mv = cur;
                if (term_to_bigint(eval_term(s, obj), mv) && mpz_tstbit(mv.raw(), bit) != 0) {
                    cur = mv;
                } else {
                    cur = cur | BigInt::pow2(bit);
                }
                model_live = true;
                model_dirty = true;
                if (has_callback) {
                    save_model(s, res, &cfg, &out_extra);
                    model_dirty = false;
                    if (!out_extra.empty()) return res;
                }
                pending_asserts.push_back(bit_eq_1);
            } else if (mr == LBool::UNSAT) {
                hi -= BigInt::pow2(bit);
                s.assert_term(mk_bv_bit_eq(th, obj, bit, false));
                model_live = false;
            } else {
                if (!has_callback && model_live && model_dirty) {
                    save_model(s, res);
                    model_dirty = false;
                }
                res.status = LBool::UNKNOWN;
                res.lower = OptValue::from_rational(Rational::value_of(cur));
                res.upper = OptValue::from_rational(Rational::value_of(hi));
                res.reason_unknown = opt_reason_str(s.reason_unknown());
                return res;
            }
        }

        if (!has_callback) {
            if (model_live) {
                save_model(s, res);
            } else {
                flush_pending();
                if (s.check_sat() == LBool::SAT) {
                    save_model(s, res);
                }
            }
        }
    }

    res.status = LBool::SAT;
    res.lower = OptValue::from_rational(Rational::value_of(cur));
    res.upper = OptValue::from_rational(Rational::value_of(cur));
    return res;
}

OptSmtResult optimize_int_max_search(HelixSolver& s, Term* obj, const OptSmtConfig& cfg,
                                     bool pure_linear_safe, std::vector<Term*>& out_extra) {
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
    ScopedOptBudget budget(s, cfg.timeout_ms);

    const bool simplex_ok = pure_linear_safe ||
                            (s.options().produce_assertions() && is_simplex_linear_problem(s.get_assertions(), obj));
    const bool needs_vertex_check = !pure_linear_safe;

    auto verify_combined_unbounded_int = [&](BigInt& cur_best) -> bool {
        if (!needs_vertex_check) return true;
        auto check_ray_with_cc_eqs = [&]() -> bool {
            if (!s.has_simplex_model()) return false;
            auto eqs = s.linar()->active_shared_equalities();
            if (!eqs.empty()) {
                ScopedPop eq_sc(s);
                for (const auto& [a, b] : eqs) s.assert_term(th.mk_eq(a, b));
                if (s.check_sat() != LBool::SAT || !s.has_simplex_model()) return false;
                LinVar* lv2 = s.linar()->find_base_var(obj_var);
                if (!lv2) return false;
                auto r2 = s.linar()->optimize_var_max(lv2);
                s.invalidate_model();
                return r2.status == LinArSolve::OptResult::UNBOUNDED;
            }
            LinVar* lv2 = s.linar()->find_base_var(obj_var);
            if (!lv2) return false;
            auto r2 = s.linar()->optimize_var_max(lv2);
            s.invalidate_model();
            return r2.status == LinArSolve::OptResult::UNBOUNDED;
        };
        if (!check_ray_with_cc_eqs()) return false;
        const BigInt probes[3] = {
            cur_best + BigInt(1),
            std::max(cur_best + BigInt(1000000), cur_best * BigInt(2) + BigInt(1024)),
            std::max(cur_best + BigInt("1000000000000000"), cur_best * BigInt(2) + BigInt("1000000000000")),
        };
        for (const BigInt& target : probes) {
            if (budget.expired_or_clamp()) return false;
            ScopedPop psc(s);
            s.assert_term(mk_cmp(th, smtlib::GEQ, obj, th.numeral(target, int_s)));
            LBool pr = s.check_sat();
            if (pr == LBool::UNSAT) {
                if (!has_upper || target - BigInt(1) < upper) {
                    has_upper = true;
                    upper = target - BigInt(1);
                }
                return false;
            }
            if (pr != LBool::SAT) return false;
            BigInt mv = target;
            if (term_to_bigint(eval_term(s, obj), mv) && mv > cur_best) {
                cur_best = mv;
                save_model(s, res, &cfg, &out_extra);
                if (!out_extra.empty()) return false;
            } else if (target > cur_best) {
                cur_best = target;
                save_model(s, res, &cfg, &out_extra);
                if (!out_extra.empty()) return false;
            }
            if (!check_ray_with_cc_eqs()) return false;
        }
        return true;
    };

    {
        ScopedPop sc(s);
        if (simplex_ok) {
            s.assert_term(th.mk_eq(obj_var, obj));
        }

        if (budget.expired_or_clamp()) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = "timeout";
            return res;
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
        save_model(s, res, &cfg, &out_extra);
        if (!out_extra.empty()) return res;

        // If linear (pure or Nelson-Oppen UF/Array/DT), ask Simplex for an exact LP upper bound
        // or unboundedness proof on the current branch!
        if (simplex_ok && s.has_simplex_model()) {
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
                    if (budget.expired_or_clamp()) {
                        pop_all();
                        res.status = LBool::UNKNOWN;
                        res.lower = OptValue::from_rational(Rational::value_of(best));
                        res.upper = OptValue::pos_inf();
                        res.reason_unknown = "timeout";
                        return res;
                    }
                    LinVar* cur_lv = s.linar()->find_base_var(obj_var);
                    if (!cur_lv) break;
                    auto opt_r = s.linar()->optimize_var_max(cur_lv);
                    if (opt_r.status == LinArSolve::OptResult::UNBOUNDED) {
                        s.invalidate_model();
                        if (!needs_vertex_check || verify_combined_unbounded_int(best)) {
                            pop_all();
                            res.status = LBool::SAT;
                            res.lower = OptValue::pos_inf();
                            res.upper = OptValue::pos_inf();
                            return res;
                        }
                        if (!out_extra.empty()) { pop_all(); return res; }
                        break;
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
                                save_model(s, res, &cfg, &out_extra);
                                if (!out_extra.empty()) { pop_all(); return res; }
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
                if (has_upper && best < upper) {
                    s.assert_term(mk_cmp(th, smtlib::GEQ, obj, th.numeral(best, int_s)));
                    s.assert_term(mk_cmp(th, smtlib::LEQ, obj, th.numeral(upper, int_s)));
                }
            }
        }

        // Phase 1: Geometric climbing (if no upper bound proven yet), retaining monotonic
        // lower bounds inside `sc` and pushing only speculative leaps (`step > 1`).
        BigInt step(1);
        uint32_t climb_rounds = 0;
        ScopedPushes climb_scopes(s);
        while (!has_upper) {
            if (budget.expired_or_clamp()) {
                res.status = LBool::UNKNOWN;
                res.lower = OptValue::from_rational(Rational::value_of(best));
                res.upper = OptValue::pos_inf();
                res.reason_unknown = "timeout";
                return res;
            }
            const bool speculative = (step > BigInt(1));
            BigInt target = best + step;
            if (speculative) climb_scopes.push();
            s.assert_term(mk_cmp(th, smtlib::GEQ, obj, th.numeral(target, int_s)));
            LBool mr = s.check_sat();
            if (mr == LBool::SAT) {
                BigInt mv = target;
                if (term_to_bigint(eval_term(s, obj), mv) && mv > best) best = mv;
                else best = target;
                save_model(s, res, &cfg, &out_extra);
                if (!out_extra.empty()) return res;
                if (simplex_ok && s.has_simplex_model()) {
                    if (LinVar* lv = s.linar()->find_base_var(obj_var)) {
                        auto opt_r = s.linar()->optimize_var_max(lv);
                        if (opt_r.status == LinArSolve::OptResult::UNBOUNDED) {
                            s.invalidate_model();
                            if (!needs_vertex_check || verify_combined_unbounded_int(best)) {
                                res.status = LBool::SAT;
                                res.lower = OptValue::pos_inf();
                                res.upper = OptValue::pos_inf();
                                return res;
                            }
                            if (!out_extra.empty()) return res;
                        }
                        if (opt_r.status == LinArSolve::OptResult::OPTIMAL) {
                            s.invalidate_model();
                        }
                    }
                }
                if (best > target) {
                    s.assert_term(mk_cmp(th, smtlib::GEQ, obj, th.numeral(best, int_s)));
                }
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
                if (speculative) {
                    climb_scopes.pop();
                    if (best < upper) {
                        s.assert_term(mk_cmp(th, smtlib::LEQ, obj, th.numeral(upper, int_s)));
                    }
                }
            } else {
                if (speculative) climb_scopes.pop();
                res.status = LBool::UNKNOWN;
                res.lower = OptValue::from_rational(Rational::value_of(best));
                res.upper = OptValue::pos_inf();
                res.reason_unknown = opt_reason_str(s.reason_unknown());
                return res;
            }
        }

        // Phase 2: Exact binary search over [best, upper], retaining both SAT lower bounds
        // and UNSAT upper bounds across probes to preserve learned clauses.
        ScopedPushes bs_scopes(s);
        while (best < upper) {
            if (budget.expired_or_clamp()) {
                res.status = LBool::UNKNOWN;
                res.lower = OptValue::from_rational(Rational::value_of(best));
                res.upper = OptValue::from_rational(Rational::value_of(upper));
                res.reason_unknown = "timeout";
                return res;
            }
            BigInt diff = upper - best;
            BigInt mid = best + ((diff + BigInt(1)) >> 1);
            bs_scopes.push();
            s.assert_term(mk_cmp(th, smtlib::GEQ, obj, th.numeral(mid, int_s)));
            LBool mr = s.check_sat();
            if (mr == LBool::SAT) {
                BigInt mv = mid;
                if (term_to_bigint(eval_term(s, obj), mv) && mv > best) best = mv;
                else best = mid;
                save_model(s, res, &cfg, &out_extra);
                if (!out_extra.empty()) return res;
                if (best > mid) {
                    s.assert_term(mk_cmp(th, smtlib::GEQ, obj, th.numeral(best, int_s)));
                }
            } else if (mr == LBool::UNSAT) {
                bs_scopes.pop();
                upper = mid - BigInt(1);
                if (best < upper) {
                    s.assert_term(mk_cmp(th, smtlib::LEQ, obj, th.numeral(upper, int_s)));
                }
            } else {
                bs_scopes.pop();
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

OptSmtResult optimize_real_max(HelixSolver& s, Term* obj, const OptSmtConfig& cfg,
                               bool pure_linear_safe, std::vector<Term*>& out_extra) {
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

    const bool simplex_ok = pure_linear_safe ||
                            (s.options().produce_assertions() && is_simplex_linear_problem(s.get_assertions(), obj));
    const bool needs_vertex_check = !pure_linear_safe;

    enum class SliceStatus : uint8_t { FAILED = 0, OPTIMAL = 1, UNBOUNDED = 2, INTERRUPTED = 3 };
    auto optimize_on_fixed_int_slice = [&](const std::vector<std::pair<Term*, BigInt>>& int_vals,
                                           OptValue& best_bound) -> SliceStatus {
        if (int_vals.empty() || !simplex_ok) return SliceStatus::FAILED;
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
        if (eps == 0 && !violated_diseq && !needs_vertex_check) {
            if (cand > best_bound) {
                best_bound = cand;
                save_model(s, res, &cfg, &out_extra);
                if (!out_extra.empty()) return SliceStatus::INTERRUPTED;
            }
            return SliceStatus::OPTIMAL;
        }
        if (eps < 0) {
            if (cand > best_bound) {
                best_bound = cand;
                if (!violated_diseq && !needs_vertex_check) {
                    save_model(s, res, &cfg, &out_extra);
                    if (!out_extra.empty()) return SliceStatus::INTERRUPTED;
                }
            }
            return SliceStatus::OPTIMAL;
        }
        // eps == 0 with a violated real disequality or combined UF/Array/DT theory:
        // verify attainability via the full solver.
        s.push(1);
        s.assert_term(th.mk_eq(obj_var, th.constant(rval, real_s)));
        LBool eqr = s.check_sat();
        if (eqr == LBool::SAT) {
            if (cand > best_bound) {
                best_bound = cand;
                save_model(s, res, &cfg, &out_extra);
                if (!out_extra.empty()) { s.pop(1); return SliceStatus::INTERRUPTED; }
            }
            s.pop(1);
            return SliceStatus::OPTIMAL;
        }
        s.pop(1);
        if (eqr == LBool::UNSAT) {
            if (needs_vertex_check) {
                return SliceStatus::FAILED;
            }
            OptValue open_c = OptValue::from_rational(rval, -1);
            if (open_c > best_bound) {
                best_bound = open_c;
            }
            return SliceStatus::OPTIMAL;
        }
        return SliceStatus::FAILED;
    };

    ScopedOptBudget budget(s, cfg.timeout_ms);

    {
        ScopedPop sc(s);
        if (simplex_ok) {
            s.assert_term(th.mk_eq(obj_var, obj));
        }

        if (budget.expired_or_clamp()) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = "timeout";
            return res;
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
        save_model(s, res, &cfg, &out_extra);
        if (!out_extra.empty()) return res;
        OptValue best_bound = OptValue::from_rational(best_model_val, 0);
        bool has_proven_upper = false;
        Rational proven_upper = Rational::zero();
        bool saw_mixed_lira = false;

        // Fast exact path: Simplex-in-the-loop across Boolean branches (handles strict bounds,
        // disequalities, UF/Array/DT vertex verification, and unbounded rays with zero bisection error!).
        auto verify_combined_unbounded_real = [&]() -> bool {
            if (!needs_vertex_check) return true;
            auto check_ray_with_cc_eqs = [&]() -> bool {
                if (!s.has_simplex_model()) return false;
                auto eqs = s.linar()->active_shared_equalities();
                if (!eqs.empty()) {
                    ScopedPop eq_sc(s);
                    for (const auto& [a, b] : eqs) s.assert_term(th.mk_eq(a, b));
                    if (s.check_sat() != LBool::SAT || !s.has_simplex_model()) return false;
                    LinVar* lv2 = s.linar()->find_base_var(obj_var);
                    if (!lv2) return false;
                    auto r2 = s.linar()->optimize_var_max(lv2);
                    s.invalidate_model();
                    return r2.status == LinArSolve::OptResult::UNBOUNDED;
                }
                LinVar* lv2 = s.linar()->find_base_var(obj_var);
                if (!lv2) return false;
                auto r2 = s.linar()->optimize_var_max(lv2);
                s.invalidate_model();
                return r2.status == LinArSolve::OptResult::UNBOUNDED;
            };
            if (!check_ray_with_cc_eqs()) return false;
            Rational base = best_bound.finite;
            const Rational probes[3] = {
                base.add(Rational::one()),
                std::max(base.add(Rational::value_of(1000000, 1)),
                         base.mul(Rational::two()).add(Rational::value_of(1024, 1))),
                std::max(base.add(Rational::value_of(BigInt("1000000000000000"))),
                         base.mul(Rational::two()).add(Rational::value_of(BigInt("1000000000000")))),
            };
            for (const Rational& target : probes) {
                if (budget.expired_or_clamp()) return false;
                ScopedPop psc(s);
                s.assert_term(mk_cmp(th, smtlib::GEQ, obj_var, th.constant(target, real_s)));
                LBool pr = s.check_sat();
                if (pr == LBool::UNSAT) {
                    if (!has_proven_upper || target < proven_upper) {
                        has_proven_upper = true;
                        proven_upper = target;
                    }
                    return false;
                }
                if (pr != LBool::SAT) return false;
                Rational mv = target;
                if (term_to_rational(eval_term(s, obj), mv)) {
                    OptValue mc = OptValue::from_rational(mv, 0);
                    if (mc > best_bound) {
                        best_bound = mc;
                        save_model(s, res, &cfg, &out_extra);
                        if (!out_extra.empty()) return false;
                    }
                }
                if (!check_ray_with_cc_eqs()) return false;
            }
            return true;
        };

        if (simplex_ok && s.has_simplex_model()) {
            LinVar* lv = s.linar()->find_base_var(obj_var);
            if (lv) {
                ScopedPushes lp_scopes(s);
                bool solved_exact = false;
                auto cur_int_vals = capture_cur_int_vals();
                uint32_t combined_unb_retries = 0;
                uint32_t combined_vertex_retries = 0;

                // Sound combined-theory open-supremum verifier (UF/Array/DT + LIRA):
                // 1) Re-optimizes with active CC/Array shared equalities (`cur_shared_eqs`) to
                //    tighten spurious LP upper bounds immediately.
                // 2) On the fixed-Int + fixed-shared-equality slice of the current SAT model,
                //    certifies via Nelson-Oppen convexity that `target_rval` is continuously
                //    approachable from below, AND verifies a concrete near-boundary witness.
                enum class CombinedOpenStatus : uint8_t { CertifiedOpen, Tightened, Interrupted, Failed };
                auto certify_combined_open_supremum = [&](const Rational& target_rval,
                                                          const std::vector<std::pair<Term*, Term*>>& cur_shared_eqs)
                    -> CombinedOpenStatus {
                    // Stage 1: Re-optimize with active CC/Array shared equalities.
                    if (!cur_shared_eqs.empty()) {
                        std::optional<Rational> tight_eq_val;
                        {
                            ScopedPop eq_sc(s);
                            for (const auto& [a, b] : cur_shared_eqs) s.assert_term(th.mk_eq(a, b));
                            if (s.check_sat() == LBool::SAT && s.has_simplex_model()) {
                                if (LinVar* lv2 = s.linar()->find_base_var(obj_var)) {
                                    auto r_eq = s.linar()->optimize_var_max(lv2);
                                    s.invalidate_model();
                                    if (r_eq.status == LinArSolve::OptResult::OPTIMAL &&
                                        r_eq.value.real() < target_rval) {
                                        tight_eq_val = r_eq.value.real();
                                    }
                                }
                            }
                        }
                        if (tight_eq_val) {
                            if (*tight_eq_val > best_bound.finite) {
                                ScopedPop eq_p(s);
                                s.assert_term(th.mk_eq(obj_var, th.constant(*tight_eq_val, real_s)));
                                if (s.check_sat() == LBool::SAT) {
                                    OptValue tc = OptValue::from_rational(*tight_eq_val, 0);
                                    if (tc > best_bound) {
                                        best_bound = tc;
                                        save_model(s, res, &cfg, &out_extra);
                                        if (!out_extra.empty()) return CombinedOpenStatus::Interrupted;
                                    }
                                }
                            }
                            return CombinedOpenStatus::Tightened;
                        }
                    }

                    // Stage 2: Fixed-Int + fixed-shared-equality Nelson-Oppen convexity check.
                    bool slice_reaches = false;
                    std::optional<Rational> slice_val;
                    {
                        ScopedPop sl_sc(s);
                        for (const auto& [a, b] : cur_shared_eqs) s.assert_term(th.mk_eq(a, b));
                        for (const auto& [iv, val] : cur_int_vals) {
                            s.assert_term(th.mk_eq(iv, th.numeral(val, th.int_sort())));
                        }
                        if (s.check_sat() == LBool::SAT && s.has_simplex_model()) {
                            if (LinVar* lv2 = s.linar()->find_base_var(obj_var)) {
                                auto r_sl = s.linar()->optimize_var_max(lv2);
                                s.invalidate_model();
                                if (r_sl.status == LinArSolve::OptResult::UNBOUNDED ||
                                    (r_sl.status == LinArSolve::OptResult::OPTIMAL &&
                                     r_sl.value.real() >= target_rval)) {
                                    slice_reaches = true;
                                } else if (r_sl.status == LinArSolve::OptResult::OPTIMAL) {
                                    slice_val = r_sl.value.real();
                                }
                            }
                        }
                    }

                    if (!slice_reaches) {
                        if (slice_val) {
                            if (*slice_val > best_bound.finite) {
                                ScopedPop sp(s);
                                s.assert_term(th.mk_eq(obj_var, th.constant(*slice_val, real_s)));
                                LBool sr = s.check_sat();
                                if (sr == LBool::SAT) {
                                    OptValue sc_v = OptValue::from_rational(*slice_val, 0);
                                    if (sc_v > best_bound) {
                                        best_bound = sc_v;
                                        save_model(s, res, &cfg, &out_extra);
                                        if (!out_extra.empty()) return CombinedOpenStatus::Interrupted;
                                    }
                                } else if (sr == LBool::UNSAT) {
                                    OptValue open_s = OptValue::from_rational(*slice_val, -1);
                                    if (open_s > best_bound) best_bound = open_s;
                                }
                            }
                            return CombinedOpenStatus::Tightened;
                        }
                        return CombinedOpenStatus::Failed;
                    }

                    // Near-boundary concrete witness guard so an unshared theory constraint can
                    // never sneak past Stage 2.
                    if (best_bound.finite < target_rval) {
                        Rational gap = target_rval.sub(best_bound.finite);
                        Rational delta = std::min(Rational::value_of(1, 1024),
                                                  gap.mul(Rational::value_of(1, 16)));
                        Rational probe_v = target_rval.sub(delta);
                        ScopedPop psc(s);
                        s.assert_term(mk_cmp(th, smtlib::GT, obj_var, th.constant(probe_v, real_s)));
                        LBool pr = s.check_sat();
                        if (pr == LBool::SAT) {
                            Rational mv = probe_v;
                            if (term_to_rational(eval_term(s, obj), mv)) {
                                OptValue mc = OptValue::from_rational(mv, 0);
                                if (mc > best_bound) {
                                    best_bound = mc;
                                    save_model(s, res, &cfg, &out_extra);
                                    if (!out_extra.empty()) return CombinedOpenStatus::Interrupted;
                                }
                            }
                            return CombinedOpenStatus::CertifiedOpen;
                        }
                        if (pr == LBool::UNSAT) {
                            if (!has_proven_upper || probe_v < proven_upper) {
                                has_proven_upper = true;
                                proven_upper = probe_v;
                            }
                            return CombinedOpenStatus::Tightened;
                        }
                        return CombinedOpenStatus::Failed;
                    }
                    return CombinedOpenStatus::CertifiedOpen;
                };

                while (true) {
                    if (budget.expired_or_clamp()) {
                        res.status = LBool::UNKNOWN;
                        res.lower = best_bound;
                        res.upper = has_proven_upper ? OptValue::from_rational(proven_upper) : OptValue::pos_inf();
                        res.reason_unknown = "timeout";
                        return res;
                    }
                    LinVar* cur_lv = s.linar()->find_base_var(obj_var);
                    if (!cur_lv) break;
                    std::vector<std::pair<Term*, Term*>> cur_shared_eqs;
                    if (needs_vertex_check) {
                        cur_shared_eqs = s.linar()->active_shared_equalities();
                    }
                    auto opt_r = s.linar()->optimize_var_max(cur_lv);
                    if (opt_r.status == LinArSolve::OptResult::UNBOUNDED) {
                        s.invalidate_model();
                        if (!needs_vertex_check || verify_combined_unbounded_real()) {
                            res.status = LBool::SAT;
                            res.lower = OptValue::pos_inf();
                            res.upper = OptValue::pos_inf();
                            return res;
                        }
                        if (!out_extra.empty()) return res;
                        // Unboundedness was spurious (a missing UF/Array shared equality was
                        // just learned); re-check strictly above best_bound so Simplex sees it!
                        if (++combined_unb_retries > 8) break;
                        lp_scopes.push();
                        s.assert_term(mk_cmp(th, smtlib::GT, obj_var, th.constant(best_bound.finite, real_s)));
                        LBool nr = s.check_sat();
                        if (nr == LBool::UNSAT) {
                            lp_scopes.reset();
                            solved_exact = true;
                            break;
                        }
                        if (nr != LBool::SAT) break;
                        Rational mv = best_bound.finite;
                        if (term_to_rational(eval_term(s, obj), mv)) {
                            OptValue mc = OptValue::from_rational(mv, 0);
                            if (mc > best_bound) {
                                best_bound = mc;
                                save_model(s, res, &cfg, &out_extra);
                                if (!out_extra.empty()) return res;
                            }
                        }
                        cur_int_vals = capture_cur_int_vals();
                        continue;
                    }
                    if (opt_r.status != LinArSolve::OptResult::OPTIMAL) {
                        break;
                    }
                    s.invalidate_model();
                    Rational rval = opt_r.value.real();
                    int8_t eps = opt_r.value.eps().is_negative() ? -1 : 0;
                    OptValue cand = OptValue::from_rational(rval, eps);

                    const bool violated_diseq = s.linar()->has_violated_active_diseq();
                    if (s.linar()->has_fractional_or_eps_int_var() ||
                        (s.linar()->has_int_vars() && violated_diseq)) {
                        saw_mixed_lira = true;
                        SliceStatus sst = optimize_on_fixed_int_slice(cur_int_vals, best_bound);
                        if (sst == SliceStatus::INTERRUPTED) return res;
                        if (sst == SliceStatus::UNBOUNDED && (!needs_vertex_check || verify_combined_unbounded_real())) {
                            res.status = LBool::SAT;
                            res.lower = OptValue::pos_inf();
                            res.upper = OptValue::pos_inf();
                            return res;
                        }
                        if (!out_extra.empty()) return res;
                        // Check whether any other Boolean branch beats this branch's LP bound.
                        lp_scopes.push();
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
                                    save_model(s, res, &cfg, &out_extra);
                                    if (!out_extra.empty()) return res;
                                }
                            }
                            cur_int_vals = capture_cur_int_vals();
                            continue;
                        }
                        lp_scopes.reset();
                        if (next_r == LBool::UNSAT) {
                            has_proven_upper = true;
                            proven_upper = cand.finite;
                        }
                        break;
                    }

                    if (eps == 0 && !violated_diseq && !needs_vertex_check) {
                        if (cand > best_bound) {
                            best_bound = cand;
                            save_model(s, res, &cfg, &out_extra);
                            if (!out_extra.empty()) return res;
                        }
                    } else if (eps < 0) {
                        bool open_confirmed = !needs_vertex_check;
                        if (needs_vertex_check) {
                            auto cs = certify_combined_open_supremum(rval, cur_shared_eqs);
                            if (cs == CombinedOpenStatus::Interrupted) return res;
                            if (cs == CombinedOpenStatus::CertifiedOpen) {
                                open_confirmed = true;
                            } else if (cs == CombinedOpenStatus::Tightened) {
                                if (++combined_vertex_retries > 32) break;
                                lp_scopes.push();
                                if (has_proven_upper && proven_upper < rval) {
                                    s.assert_term(mk_cmp(th, smtlib::LEQ, obj_var,
                                                         th.constant(proven_upper, real_s)));
                                }
                                s.assert_term(mk_cmp(th,
                                                     best_bound.eps_coeff < 0 ? smtlib::GEQ : smtlib::GT,
                                                     obj_var,
                                                     th.constant(best_bound.finite, real_s)));
                                LBool nr = s.check_sat();
                                if (nr == LBool::UNSAT) {
                                    lp_scopes.reset();
                                    solved_exact = true;
                                    break;
                                }
                                if (nr != LBool::SAT) break;
                                Rational mv = best_bound.finite;
                                if (term_to_rational(eval_term(s, obj), mv)) {
                                    OptValue mc = OptValue::from_rational(mv, 0);
                                    if (mc > best_bound) {
                                        best_bound = mc;
                                        save_model(s, res, &cfg, &out_extra);
                                        if (!out_extra.empty()) return res;
                                    }
                                }
                                cur_int_vals = capture_cur_int_vals();
                                continue;
                            } else {
                                break;
                            }
                        }
                        if (open_confirmed && cand > best_bound) {
                            best_bound = cand;
                            if (!violated_diseq && !needs_vertex_check) {
                                save_model(s, res, &cfg, &out_extra);
                                if (!out_extra.empty()) return res;
                            }
                        }
                    } else {
                        s.push(1);
                        s.assert_term(th.mk_eq(obj_var, th.constant(rval, real_s)));
                        LBool eqr = s.check_sat();
                        if (eqr == LBool::SAT) {
                            combined_vertex_retries = 0;
                            if (cand > best_bound) {
                                best_bound = cand;
                                save_model(s, res, &cfg, &out_extra);
                                if (!out_extra.empty()) { s.pop(1); return res; }
                            }
                            s.pop(1);
                        } else if (eqr == LBool::UNSAT) {
                            s.pop(1);
                            if (needs_vertex_check) {
                                auto cs = certify_combined_open_supremum(rval, cur_shared_eqs);
                                if (cs == CombinedOpenStatus::Interrupted) return res;
                                if (cs == CombinedOpenStatus::Tightened) {
                                    if (++combined_vertex_retries > 32) break;
                                    lp_scopes.push();
                                    if (has_proven_upper && proven_upper < rval) {
                                        s.assert_term(mk_cmp(th, smtlib::LEQ, obj_var,
                                                             th.constant(proven_upper, real_s)));
                                    }
                                    s.assert_term(mk_cmp(th,
                                                         best_bound.eps_coeff < 0 ? smtlib::GEQ : smtlib::GT,
                                                         obj_var,
                                                         th.constant(best_bound.finite, real_s)));
                                    LBool nr = s.check_sat();
                                    if (nr == LBool::UNSAT) {
                                        lp_scopes.reset();
                                        solved_exact = true;
                                        break;
                                    }
                                    if (nr != LBool::SAT) break;
                                    Rational mv = best_bound.finite;
                                    if (term_to_rational(eval_term(s, obj), mv)) {
                                        OptValue mc = OptValue::from_rational(mv, 0);
                                        if (mc > best_bound) {
                                            best_bound = mc;
                                            save_model(s, res, &cfg, &out_extra);
                                            if (!out_extra.empty()) return res;
                                        }
                                    }
                                    cur_int_vals = capture_cur_int_vals();
                                    continue;
                                }
                                if (cs == CombinedOpenStatus::Failed) break;
                            }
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

                    lp_scopes.push();
                    s.assert_term(mk_cmp(th,
                                         cand.eps_coeff < 0 ? smtlib::GEQ : smtlib::GT,
                                         obj_var,
                                         th.constant(cand.finite, real_s)));
                    LBool next_r = s.check_sat();
                    if (next_r == LBool::UNSAT) {
                        lp_scopes.reset();
                        solved_exact = true;
                        break;
                    }
                    if (next_r != LBool::SAT) {
                        res.status = LBool::UNKNOWN;
                        res.lower = best_bound;
                        res.upper = OptValue::pos_inf();
                        res.reason_unknown = opt_reason_str(s.reason_unknown());
                        return res;
                    }
                    Rational mv = cand.finite;
                    if (term_to_rational(eval_term(s, obj), mv)) {
                        OptValue mc = OptValue::from_rational(mv, 0);
                        if (mc > best_bound) {
                            best_bound = mc;
                            save_model(s, res, &cfg, &out_extra);
                            if (!out_extra.empty()) return res;
                        }
                    }
                    cur_int_vals = capture_cur_int_vals();
                }
                lp_scopes.reset();
                if (solved_exact) {
                    res.status = LBool::SAT;
                    res.lower = best_bound;
                    res.upper = best_bound;
                    return res;
                }
            }
        }

        // Exact mixed-LIRA refinement (fixed-Int slice jumps + LP-bounded binary search).
        if (saw_mixed_lira && simplex_ok) {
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
                            save_model(s, res, &cfg, &out_extra);
                            if (!out_extra.empty()) { s.pop(1); return LBool::SAT; }
                        }
                    }
                    auto ivs = capture_cur_int_vals();
                    s.pop(1);
                    SliceStatus sst = optimize_on_fixed_int_slice(ivs, best_bound);
                    if (sst == SliceStatus::INTERRUPTED) return LBool::SAT;
                    if (sst == SliceStatus::UNBOUNDED) {
                        res.status = LBool::SAT;
                        res.lower = OptValue::pos_inf();
                        res.upper = OptValue::pos_inf();
                        return LBool::SAT;
                    }
                    return LBool::SAT;
                }
                s.pop(1);
                return pr;
            };

            for (uint32_t j = 0; j < 8; ++j) {
                if (budget.expired_or_clamp()) {
                    res.status = LBool::UNKNOWN;
                    res.lower = best_bound;
                    res.upper = has_proven_upper ? OptValue::from_rational(proven_upper) : OptValue::pos_inf();
                    res.reason_unknown = "timeout";
                    return res;
                }
                LBool pr = probe_strictly_better();
                if (!out_extra.empty()) return res;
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

            Rational hi = proven_upper;
            bool has_hi = has_proven_upper;
            Rational step = Rational::one();
            for (uint32_t i = 0; i < cfg.bisect_rounds && !has_hi; ++i) {
                if (budget.expired_or_clamp()) {
                    res.status = LBool::UNKNOWN;
                    res.lower = best_bound;
                    res.upper = OptValue::pos_inf();
                    res.reason_unknown = "timeout";
                    return res;
                }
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
                            save_model(s, res, &cfg, &out_extra);
                            if (!out_extra.empty()) { s.pop(1); return res; }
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
                    SliceStatus sst = optimize_on_fixed_int_slice(ivs, best_bound);
                    if (sst == SliceStatus::INTERRUPTED) return res;
                    if (sst == SliceStatus::UNBOUNDED) {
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
                    if (budget.expired_or_clamp()) {
                        res.status = LBool::UNKNOWN;
                        res.lower = best_bound;
                        res.upper = OptValue::from_rational(hi);
                        res.reason_unknown = "timeout";
                        return res;
                    }
                    if (hi.sub(best_bound.finite) <= Rational::one()) {
                        LBool pr = probe_strictly_better();
                        if (!out_extra.empty()) return res;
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
                                save_model(s, res, &cfg, &out_extra);
                                if (!out_extra.empty()) { s.pop(1); return res; }
                            }
                        }
                        auto ivs = capture_cur_int_vals();
                        s.pop(1);
                        SliceStatus sst = optimize_on_fixed_int_slice(ivs, best_bound);
                        if (sst == SliceStatus::INTERRUPTED) return res;
                        if (sst == SliceStatus::UNBOUNDED) {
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
                LBool pr = probe_strictly_better();
                if (!out_extra.empty()) return res;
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

        // Fallback (nonlinear / mixed theory): geometric climbing + bounded bisection,
        // retaining SAT lower bounds and UNSAT upper bounds across probes.
        Rational lo = best_bound.finite;
        bool has_upper = has_proven_upper;
        Rational hi = proven_upper;
        Rational step = Rational::one();
        ScopedPushes climb_scopes(s);
        for (uint32_t i = 0; i < cfg.bisect_rounds && !has_upper; ++i) {
            if (budget.expired_or_clamp()) {
                res.status = LBool::UNKNOWN;
                res.lower = OptValue::from_rational(lo);
                res.upper = OptValue::pos_inf();
                res.reason_unknown = "timeout";
                return res;
            }
            Rational target = lo.add(step);
            climb_scopes.push();
            s.assert_term(mk_cmp(th, smtlib::GEQ, obj, th.constant(target, real_s)));
            LBool mr = s.check_sat();
            if (mr == LBool::SAT) {
                Rational mv = target;
                if (term_to_rational(eval_term(s, obj), mv) && mv > lo) lo = mv;
                else lo = target;
                save_model(s, res, &cfg, &out_extra);
                if (!out_extra.empty()) return res;
                step = step.mul(Rational::two());
            } else if (mr == LBool::UNSAT) {
                climb_scopes.pop();
                has_upper = true;
                hi = target;
                s.assert_term(mk_cmp(th, smtlib::LT, obj, th.constant(hi, real_s)));
            } else {
                climb_scopes.pop();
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

        // Bisection refinement with exact attainability probes (`obj > lo`).
        ScopedPushes bs_scopes(s);
        auto probe_above_lo = [&]() -> LBool {
            bs_scopes.push();
            s.assert_term(mk_cmp(th, smtlib::GT, obj, th.constant(lo, real_s)));
            LBool gr = s.check_sat();
            if (gr == LBool::SAT) {
                Rational mv = lo;
                if (term_to_rational(eval_term(s, obj), mv) && mv > lo) lo = mv;
                save_model(s, res, &cfg, &out_extra);
                if (!out_extra.empty()) return LBool::SAT;
                return LBool::SAT;
            }
            bs_scopes.pop();
            if (gr == LBool::UNSAT) {
                hi = lo;
            }
            return gr;
        };

        uint32_t unsat_streak = 0;
        for (uint32_t i = 0; i < cfg.bisect_rounds && lo < hi; ++i) {
            if (budget.expired_or_clamp()) {
                res.status = LBool::UNKNOWN;
                res.lower = OptValue::from_rational(lo);
                res.upper = OptValue::from_rational(hi);
                res.reason_unknown = "timeout";
                return res;
            }
            if (unsat_streak >= 2) {
                LBool gr = probe_above_lo();
                if (!out_extra.empty()) return res;
                if (gr == LBool::UNSAT) break;
                unsat_streak = 0;
                if (gr == LBool::UNKNOWN) break;
                if (!(lo < hi)) break;
                continue;
            }
            Rational mid = lo.add(hi).mul(Rational::value_of(1, 2));
            bs_scopes.push();
            s.assert_term(mk_cmp(th, smtlib::GEQ, obj, th.constant(mid, real_s)));
            LBool mr = s.check_sat();
            if (mr == LBool::SAT) {
                Rational mv = mid;
                if (term_to_rational(eval_term(s, obj), mv) && mv > lo) lo = mv;
                else lo = mid;
                save_model(s, res, &cfg, &out_extra);
                if (!out_extra.empty()) return res;
                unsat_streak = 0;
            } else if (mr == LBool::UNSAT) {
                bs_scopes.pop();
                hi = mid;
                ++unsat_streak;
                s.assert_term(mk_cmp(th, smtlib::LT, obj, th.constant(hi, real_s)));
            } else {
                bs_scopes.pop();
                break;
            }
        }
        if (lo < hi && !budget.expired_or_clamp()) {
            LBool gr = probe_above_lo();
            if (!out_extra.empty()) return res;
            (void)gr;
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
    if (!obj || !obj->sort()->real_sort()->is_numeric_sort()) return false;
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
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_asserts;
    if (s.options().produce_assertions()) {
        for (Term* a : s.get_assertions()) seen_asserts.insert(a);
    }
    while (true) {
        std::vector<Term*> extra;
        if (is_bv) {
            raw = optimize_bv_max(s, max_obj, cfg, extra);
        } else if (rs->is_int_sort()) {
            raw = optimize_int_max_search(s, max_obj, cfg, pure_linear_safe, extra);
        } else if (rs->is_real_sort()) {
            raw = optimize_real_max(s, max_obj, cfg, pure_linear_safe, extra);
        } else {
            raw.reason_unknown = "objective must be Int, Real, or BitVec";
            return raw;
        }
        bool added_new = false;
        for (Term* ef : extra) {
            if (seen_asserts.insert(ef).second) {
                s.assert_term(ef);
                added_new = true;
            }
        }
        if (added_new) {
            pure_linear_safe =
                s.options().produce_assertions() && is_pure_linear_problem(s.get_assertions(), obj);
            continue;
        }
        break;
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

} // namespace helix::opt
