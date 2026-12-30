#include "opt/optsmt.hpp"
#include "logic/bigint.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <atomic>
#include <chrono>
#include <functional>
#include <unordered_map>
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

// Track speculative trial pushes (inspired by Z3's optsmt::scoped_pushes) so
// monotonically proven bounds remain asserted inside the objective scope.
class ScopedPushes {
public:
    explicit ScopedPushes(HelixSolver& solver) : s_(solver) {}
    ~ScopedPushes() { reset(); }
    ScopedPushes(const ScopedPushes&) = delete;
    ScopedPushes& operator=(const ScopedPushes&) = delete;

    void push() {
        s_.push(1);
        ++count_;
    }

    void pop() {
        if (count_ > 0) {
            s_.pop(1);
            --count_;
        }
    }

    void reset() {
        if (count_ > 0) {
            s_.pop(count_);
            count_ = 0;
        }
    }

private:
    HelixSolver& s_;
    uint32_t count_ = 0;
};

class ScopedOptBudget {
public:
    ScopedOptBudget(HelixSolver& s, int64_t budget_ms)
        : s_(s),
          budget_ms_(budget_ms),
          orig_ms_(s.options().timeout_ms()),
          start_(std::chrono::steady_clock::now()) {}

    ~ScopedOptBudget() {
        if (modified_) {
            s_.set_option(":timeout", orig_ms_);
        }
    }

    bool expired_or_clamp() {
        if (budget_ms_ <= 0) return false;
        int64_t elapsed = std::chrono::duration_cast<std::chrono::milliseconds>(
            std::chrono::steady_clock::now() - start_).count();
        int64_t rem = budget_ms_ - elapsed;
        if (rem <= 0) return true;
        int64_t eff = (orig_ms_ > 0) ? std::min(orig_ms_, rem) : rem;
        s_.set_option(":timeout", eff);
        modified_ = true;
        return false;
    }

private:
    HelixSolver& s_;
    int64_t budget_ms_ = 0;
    int64_t orig_ms_ = 0;
    std::chrono::steady_clock::time_point start_;
    bool modified_ = false;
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

void save_model(HelixSolver& s, OptSmtResult& res,
                const OptSmtConfig* cfg = nullptr,
                std::vector<Term*>* out_extra = nullptr) {
    res.have_model = true;
    capture_solver_model(s, res.const_model, res.model_string,
                         res.func_interps, res.sort_universes, res.div_zero_interps,
                         res.fp_partial_interps);
    if (cfg && cfg->on_model) {
        OptModelSnapshot snap;
        snap.available = true;
        snap.const_interps = res.const_model;
        snap.model_string = res.model_string;
        snap.func_interps = res.func_interps;
        snap.sort_universes = res.sort_universes;
        snap.div_zero_interps = res.div_zero_interps;
        snap.fp_partial_interps = res.fp_partial_interps;
        cfg->on_model(snap);
        if (out_extra && cfg->drain_extra_hard) {
            auto extra = cfg->drain_extra_hard();
            out_extra->insert(out_extra->end(), extra.begin(), extra.end());
        }
    }
}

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
                if (nm == smtlib::INT_TO_BV || nm == smtlib::NAT2BV) return false;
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

Term* mk_bv_bit_eq(Theory& th, Term* obj, uint32_t bit_idx, bool bit_val) {
    std::string sb = std::to_string(bit_idx);
    std::string_view idxs[2] = {sb, sb};
    Sort* ps[1] = {obj->sort()};
    FunctionSymbol* ext = th.get_function_with_result(smtlib::EXTRACT, idxs, nullptr, ps);
    Term* bit_term = th.term(ext, obj);
    return th.mk_eq(bit_term, th.bitvec_const(BigInt(bit_val ? 1 : 0), 1));
}

// Model-guided MSB-first BitVec maximization (OBV-BS):
// Commits each decided bit into the scoped solver (`assert_term`) and probes the next
// undecided bit with a single assumption (O(w) clauses/assumptions total, full learned-clause
// preservation). Defers bit assertions while the current SAT model remains live so consecutive
// model hits cost zero solver calls and full model serialization runs only once at convergence
// (unless an `on_model` callback is registered).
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
            if (!has_callback && cfg.timeout_ms > 0 && model_live && model_dirty) {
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

    const bool simplex_ok = pure_linear_safe || is_simplex_linear_problem(s.get_assertions(), obj);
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

    const bool simplex_ok = pure_linear_safe || is_simplex_linear_problem(s.get_assertions(), obj);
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
                std::optional<Rational> prev_rejected_rval;
                uint32_t combined_unb_retries = 0;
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
                            // Verify rval - eps is genuinely approached (not blocked by a
                            // missing UF/Array shared equality below rval).
                            if (best_bound.finite < rval) {
                                Rational mid = best_bound.finite.add(rval).mul(Rational::value_of(1, 2));
                                s.push(1);
                                s.assert_term(mk_cmp(th, smtlib::GT, obj_var, th.constant(mid, real_s)));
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
                                    open_confirmed = true;
                                    s.pop(1);
                                } else {
                                    s.pop(1);
                                    if (mr == LBool::UNSAT) {
                                        has_proven_upper = true;
                                        proven_upper = mid;
                                        lp_scopes.push();
                                        s.assert_term(mk_cmp(th, smtlib::GT, obj_var,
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
                                    break;
                                }
                            } else {
                                open_confirmed = true;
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
                            prev_rejected_rval.reset();
                            if (cand > best_bound) {
                                best_bound = cand;
                                save_model(s, res, &cfg, &out_extra);
                                if (!out_extra.empty()) { s.pop(1); return res; }
                            }
                            s.pop(1);
                        } else if (eqr == LBool::UNSAT) {
                            s.pop(1);
                            if (needs_vertex_check) {
                                // `obj == rval` was UNSAT in combined theory: could be either a
                                // punctured point (`rval - eps`) OR a newly learned tighter UF/Array
                                // bound strictly below `rval`. Require confirmation on a second hit
                                // plus a SAT midpoint strictly closer to `rval` before accepting `rval - eps`.
                                bool confirmed_open = false;
                                if (prev_rejected_rval && *prev_rejected_rval == rval &&
                                    best_bound.finite < rval) {
                                    Rational mid = best_bound.finite.add(rval).mul(Rational::value_of(1, 2));
                                    s.push(1);
                                    s.assert_term(mk_cmp(th, smtlib::GT, obj_var, th.constant(mid, real_s)));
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
                                        confirmed_open = true;
                                    }
                                    s.pop(1);
                                }
                                if (!confirmed_open) {
                                    prev_rejected_rval = rval;
                                    lp_scopes.push();
                                    s.assert_term(mk_cmp(th, smtlib::GT, obj_var,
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
    for (Term* a : s.get_assertions()) seen_asserts.insert(a);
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
            pure_linear_safe = is_pure_linear_problem(s.get_assertions(), obj);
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

OptSmtResult optimize_lex_after_unbounded(HelixSolver& s,
                                          std::span<const std::pair<Term*, bool>> unbounded_objs,
                                          Term* obj,
                                          bool is_max,
                                          const OptSmtConfig& cfg,
                                          bool commit_optimal) {
    OptSmtResult res;
    if (unbounded_objs.empty() || !obj) {
        res.reason_unknown = "null objective";
        return res;
    }
    for (const auto& [ut, _] : unbounded_objs) {
        if (!ut) {
            res.reason_unknown = "null objective";
            return res;
        }
    }
    Theory& th = s.theory();
    Sort* rs = obj->sort()->real_sort();
    const bool is_bv = rs->is_bitvec_sort();
    const bool is_int = rs->is_int_sort();
    const bool is_real = rs->is_real_sort();
    if (!is_bv && !is_int && !is_real) {
        res.reason_unknown = "objective must be Int, Real, or BitVec";
        return res;
    }
    const uint32_t bv_w = is_bv ? rs->bitvec_width() : 0;

    OptSmtConfig silent_cfg = cfg;
    silent_cfg.on_model = nullptr;
    silent_cfg.drain_extra_hard = nullptr;

    auto lift_arith = [&](Term* e, Sort* target) -> Term* {
        if (e->sort()->real_sort()->equals_sort(target)) return e;
        Sort* i1[1] = {th.int_sort()};
        return th.term(th.get_function(smtlib::TO_REAL, i1), e);
    };

    // Checks whether ALL prior `unbounded_objs` simultaneously reach +-oo under `s`.
    // Returns SAT if still unbounded (capturing witness model), UNSAT if bounded/unsat, UNKNOWN otherwise.
    auto reaches_infinity = [&](OptSmtResult& witness) -> LBool {
        if (unbounded_objs.size() == 1) {
            Term* u0 = unbounded_objs[0].first;
            bool u0_pos = unbounded_objs[0].second;
            bool u_lin = is_pure_linear_problem(s.get_assertions(), u0);
            OptSmtResult ur = optimize_objective(s, u0, u0_pos, silent_cfg, false, u_lin);
            if (ur.status == LBool::UNKNOWN) return LBool::UNKNOWN;
            if (ur.status == LBool::UNSAT) return LBool::UNSAT;
            const bool is_unb = u0_pos ? ur.upper.is_pos_inf() : ur.lower.is_neg_inf();
            if (!is_unb) return LBool::UNSAT;
            witness = std::move(ur);
            return LBool::SAT;
        }
        bool any_real = false;
        for (const auto& [ut, _] : unbounded_objs) {
            if (ut->sort()->real_sort()->is_real_sort()) { any_real = true; break; }
        }
        const bool allow_real = !th.has_logic() || th.logic().is_has_reals() || th.logic().name() == "ALL";
        if (any_real && !allow_real) return LBool::UNKNOWN;
        Sort* t_sort = any_real ? th.real_sort() : th.int_sort();
        static std::atomic<uint64_t> joint_t_ctr{0};
        Term* t_var = th.term(th.get_or_create_fresh_aux_fun(
            "@opt_unb_joint_" + std::to_string(joint_t_ctr.fetch_add(1, std::memory_order_relaxed)),
            {}, t_sort));
        ScopedPop sc_j(s);
        for (const auto& [ut, upos] : unbounded_objs) {
            Term* u_signed = upos ? ut : mk_neg_term(th, ut);
            s.assert_term(mk_cmp(th, smtlib::LEQ, t_var, lift_arith(u_signed, t_sort)));
        }
        bool t_lin = is_pure_linear_problem(s.get_assertions(), t_var);
        OptSmtResult ur = optimize_objective(s, t_var, true, silent_cfg, false, t_lin);
        if (ur.status == LBool::UNKNOWN) return LBool::UNKNOWN;
        if (ur.status == LBool::UNSAT) return LBool::UNSAT;
        if (!ur.upper.is_pos_inf()) return LBool::UNSAT;
        witness = std::move(ur);
        return LBool::SAT;
    };

    Term* max_obj = is_max ? obj : mk_neg_term(th, obj);

    // Exact MSB-first search for BitVec objective after an unbounded arithmetic objective.
    if (is_bv) {
        BigInt cur(0);
        BigInt hi = BigInt::pow2(bv_w) - BigInt(1);
        OptSmtResult best_w;
        {
            ScopedPop sc(s);
            LBool r0 = reaches_infinity(best_w);
            if (r0 != LBool::SAT) {
                res.status = r0;
                if (r0 == LBool::UNKNOWN) res.reason_unknown = opt_reason_str(s.reason_unknown());
                return res;
            }
            for (uint32_t step = bv_w; step > 0; --step) {
                const uint32_t bit = step - 1;
                Term* b1 = mk_bv_bit_eq(th, max_obj, bit, true);
                OptSmtResult w;
                LBool mr = LBool::UNKNOWN;
                {
                    ScopedPop probe(s);
                    s.assert_term(b1);
                    mr = reaches_infinity(w);
                }
                if (mr == LBool::SAT) {
                    best_w = std::move(w);
                    cur = cur | BigInt::pow2(bit);
                    s.assert_term(b1);
                } else if (mr == LBool::UNSAT) {
                    hi -= BigInt::pow2(bit);
                    s.assert_term(mk_bv_bit_eq(th, max_obj, bit, false));
                } else {
                    res.status = LBool::UNKNOWN;
                    res.lower = adjust_result_val(OptValue::from_rational(Rational::value_of(cur)), is_max, true, bv_w);
                    res.upper = adjust_result_val(OptValue::from_rational(Rational::value_of(hi)), is_max, true, bv_w);
                    if (!is_max) std::swap(res.lower, res.upper);
                    res.reason_unknown = opt_reason_str(s.reason_unknown());
                    return res;
                }
            }
        }
        OptValue raw_v = OptValue::from_rational(Rational::value_of(cur));
        OptValue adj = adjust_result_val(raw_v, is_max, true, bv_w);
        res.status = LBool::SAT;
        res.lower = adj;
        res.upper = adj;
        res.have_model = best_w.have_model;
        res.const_model = std::move(best_w.const_model);
        res.model_string = std::move(best_w.model_string);
        res.func_interps = std::move(best_w.func_interps);
        res.sort_universes = std::move(best_w.sort_universes);
        res.div_zero_interps = std::move(best_w.div_zero_interps);
        res.fp_partial_interps = std::move(best_w.fp_partial_interps);
        if (commit_optimal && adj.is_finite()) {
            s.assert_term(th.mk_eq(obj, th.bitvec_const(adj.finite.numerator(), bv_w)));
        }
        return res;
    }

    // Exact recession-cone solver for pure linear (LRA/LIA/LIRA) formulas:
    //   (x, d) |= F_ray(x, d) /\ H(u)(d) >= 1
    // characterizes all points x with a feasible recession ray d along which u -> +oo.
    //   - H(v)(d) >= 1 SAT       => lim = +oo
    //   - H(v)(d) >= 0 UNSAT     => lim = -oo
    //   - otherwise              => exact opt of v(x) s.t. F_ray(x, d) /\ H(u)(d) >= 1 /\ H(v)(d) = 0
    // (producing exact finite optima AND exact open Real bounds r +- epsilon in one call!).
    auto try_exact_linear_recession = [&](OptSmtResult& out) -> bool {
        if (th.has_logic() && th.logic().is_difference_logic()) return false;
        auto base_asserts = s.get_assertions();
        if (!is_pure_linear_problem(base_asserts, obj)) return false;
        for (const auto& [ut, _] : unbounded_objs) {
            if (!is_pure_linear_problem(base_asserts, ut)) return false;
        }
        const bool allow_real = !th.has_logic() || th.logic().is_has_reals() || th.logic().name() == "ALL";
        Sort* d_sort = allow_real ? th.real_sort() : th.int_sort();
        Term* d_zero = allow_real ? th.constant(Rational::zero(), d_sort) : th.numeral(BigInt::zero(), d_sort);
        Term* d_one = allow_real ? th.constant(Rational::one(), d_sort) : th.numeral(BigInt::one(), d_sort);
        static std::atomic<uint64_t> ray_tag_ctr{0};
        const uint64_t tag = ray_tag_ctr.fetch_add(1, std::memory_order_relaxed);
        uint64_t d_idx = 0;
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> d_vars;
        uint32_t node_budget = 2048;

        auto get_dvar = [&](Term* x) -> Term* {
            auto it = d_vars.find(x);
            if (it != d_vars.end()) return it->second;
            std::string nm = "@opt_ray_d_" + std::to_string(tag) + "_" + std::to_string(d_idx++);
            Term* dv = th.term(th.get_or_create_fresh_aux_fun(nm, {}, d_sort));
            d_vars.emplace(x, dv);
            return dv;
        };

        std::function<bool(Term*, Rational&)> extract_const = [&](Term* t, Rational& cv) -> bool {
            if (!t) return false;
            while (t->is_annotated()) t = t->as_annot()->subterm();
            if (t->is_constant() && t->sort()->is_numeric_sort()) {
                cv = t->as_const()->rational();
                return true;
            }
            if (!t->is_application()) return false;
            auto* app = t->as_app();
            std::string_view nm = app->function()->name();
            auto ps = app->parameters();
            if (nm == smtlib::MINUS && ps.size() == 1) {
                if (!extract_const(ps[0], cv)) return false;
                cv = cv.negate();
                return true;
            }
            if (nm == smtlib::TO_REAL && ps.size() == 1) {
                return extract_const(ps[0], cv);
            }
            if (nm == smtlib::DIVIDE && ps.size() == 2) {
                Rational a, b;
                if (!extract_const(ps[0], a) || !extract_const(ps[1], b) || b.is_zero()) return false;
                cv = a.div(b);
                return true;
            }
            return false;
        };

        std::function<Term*(Term*)> homog = [&](Term* t) -> Term* {
            if (!t || node_budget == 0) return nullptr;
            --node_budget;
            while (t->is_annotated()) t = t->as_annot()->subterm();
            if (t->is_let()) t = formula_unlet(t);
            Rational cv;
            if (extract_const(t, cv)) return d_zero;
            if (!t->is_application()) return nullptr;
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            if (fn->is_defined() && fn->definition()) {
                return homog(expand_definitions(th, t));
            }
            if (fn->is_uninterpreted() && app->num_params() == 0 &&
                t->sort()->real_sort()->is_numeric_sort()) {
                return get_dvar(t);
            }
            std::string_view nm = fn->name();
            auto ps = app->parameters();
            Sort* d2[2] = {d_sort, d_sort};
            if (nm == smtlib::TO_REAL && ps.size() == 1) {
                return homog(ps[0]);
            }
            if (nm == smtlib::PLUS) {
                std::vector<Term*> args;
                args.reserve(ps.size());
                for (Term* p : ps) {
                    Term* hp = homog(p);
                    if (!hp) return nullptr;
                    if (hp != d_zero) args.push_back(hp);
                }
                if (args.empty()) return d_zero;
                if (args.size() == 1) return args[0];
                return th.term(th.get_function(smtlib::PLUS, d2), args);
            }
            if (nm == smtlib::MINUS) {
                if (ps.empty()) return nullptr;
                if (ps.size() == 1) {
                    Term* hp = homog(ps[0]);
                    if (!hp) return nullptr;
                    if (hp == d_zero) return d_zero;
                    Sort* d1[1] = {d_sort};
                    return th.term(th.get_function(smtlib::MINUS, d1), hp);
                }
                std::vector<Term*> args;
                args.reserve(ps.size());
                for (Term* p : ps) {
                    Term* hp = homog(p);
                    if (!hp) return nullptr;
                    args.push_back(hp);
                }
                return th.term(th.get_function(smtlib::MINUS, d2), args);
            }
            if (nm == smtlib::MUL) {
                Rational coeff = Rational::one();
                Term* var_part = nullptr;
                for (Term* p : ps) {
                    Rational pc;
                    if (extract_const(p, pc)) {
                        coeff = coeff.mul(pc);
                    } else if (var_part != nullptr) {
                        return nullptr;
                    } else {
                        var_part = p;
                    }
                }
                if (!var_part || coeff.is_zero()) return d_zero;
                if (!allow_real && !coeff.is_integral()) return nullptr;
                Term* hv = homog(var_part);
                if (!hv) return nullptr;
                if (hv == d_zero || coeff.is_one()) return hv;
                Term* ct = allow_real ? th.constant(coeff, d_sort) : th.numeral(coeff.numerator(), d_sort);
                return th.term(th.get_function(smtlib::MUL, d2), ct, hv);
            }
            if (nm == smtlib::DIVIDE && ps.size() >= 2) {
                if (!allow_real) return nullptr;
                Rational denom = Rational::one();
                for (size_t i = 1; i < ps.size(); ++i) {
                    Rational dc;
                    if (!extract_const(ps[i], dc) || dc.is_zero()) return nullptr;
                    denom = denom.mul(dc);
                }
                Term* hv = homog(ps[0]);
                if (!hv) return nullptr;
                if (hv == d_zero || denom.is_one()) return hv;
                return th.term(th.get_function(smtlib::MUL, d2),
                               th.constant(Rational::one().div(denom), d_sort), hv);
            }
            return nullptr;
        };

        auto ray_cmp_pair = [&](std::string_view op, Term* a, Term* b, bool neg) -> Term* {
            Term* ha = homog(a);
            Term* hb = homog(b);
            if (!ha || !hb) return nullptr;
            std::string_view eff_op = op;
            if (neg) {
                if (op == smtlib::LEQ) eff_op = smtlib::GT;
                else if (op == smtlib::LT) eff_op = smtlib::GEQ;
                else if (op == smtlib::GEQ) eff_op = smtlib::LT;
                else if (op == smtlib::GT) eff_op = smtlib::LEQ;
                else if (op == smtlib::EQUALS) eff_op = smtlib::DISTINCT;
                else if (op == smtlib::DISTINCT) eff_op = smtlib::EQUALS;
                else return nullptr;
            }
            Term* orig = (eff_op == smtlib::EQUALS)
                ? th.mk_eq(a, b)
                : (eff_op == smtlib::DISTINCT
                       ? th.mk_not(th.mk_eq(a, b))
                       : mk_cmp(th, eff_op, a, b));
            if (eff_op == smtlib::DISTINCT) return orig;
            if (eff_op == smtlib::EQUALS) {
                return th.mk_and(orig, th.mk_eq(ha, hb));
            }
            std::string_view hop = (eff_op == smtlib::LEQ || eff_op == smtlib::LT)
                ? smtlib::LEQ
                : smtlib::GEQ;
            return th.mk_and(orig, mk_cmp(th, hop, ha, hb));
        };

        std::function<Term*(Term*, bool)> build_ray = [&](Term* f, bool neg) -> Term* {
            if (!f || node_budget == 0) return nullptr;
            --node_budget;
            while (f->is_annotated()) f = f->as_annot()->subterm();
            if (f->is_let()) f = formula_unlet(f);
            if (!f->is_application()) return nullptr;
            auto* app = f->as_app();
            FunctionSymbol* fn = app->function();
            if (fn->is_defined() && fn->definition()) {
                return build_ray(expand_definitions(th, f), neg);
            }
            if (fn->is_uninterpreted() && app->num_params() == 0 &&
                f->sort()->real_sort()->is_bool_sort()) {
                return neg ? th.mk_not(f) : f;
            }
            std::string_view nm = fn->name();
            auto ps = app->parameters();
            if (nm == "true") return neg ? th.false_term() : th.true_term();
            if (nm == "false") return neg ? th.true_term() : th.false_term();
            if (nm == smtlib::NOT && ps.size() == 1) return build_ray(ps[0], !neg);
            if (nm == smtlib::AND) {
                std::vector<Term*> parts;
                parts.reserve(ps.size());
                for (Term* p : ps) {
                    Term* rp = build_ray(p, neg);
                    if (!rp) return nullptr;
                    parts.push_back(rp);
                }
                return neg ? th.mk_or(parts) : th.mk_and(parts);
            }
            if (nm == smtlib::OR) {
                std::vector<Term*> parts;
                parts.reserve(ps.size());
                for (Term* p : ps) {
                    Term* rp = build_ray(p, neg);
                    if (!rp) return nullptr;
                    parts.push_back(rp);
                }
                return neg ? th.mk_and(parts) : th.mk_or(parts);
            }
            if (nm == smtlib::IMPLIES && ps.size() >= 2) {
                std::vector<Term*> parts;
                parts.reserve(ps.size());
                for (size_t i = 0; i + 1 < ps.size(); ++i) {
                    Term* rp = build_ray(ps[i], !neg);
                    if (!rp) return nullptr;
                    parts.push_back(rp);
                }
                Term* last = build_ray(ps.back(), neg);
                if (!last) return nullptr;
                parts.push_back(last);
                return neg ? th.mk_and(parts) : th.mk_or(parts);
            }
            if (ps.size() == 2 && ps[0]->sort()->real_sort()->is_bool_sort()) {
                if (nm == smtlib::EQUALS || nm == smtlib::DISTINCT || nm == smtlib::XOR) {
                    bool is_eq = (nm == smtlib::EQUALS);
                    if (neg) is_eq = !is_eq;
                    Term* a_t = build_ray(ps[0], false);
                    Term* a_f = build_ray(ps[0], true);
                    Term* b_t = build_ray(ps[1], false);
                    Term* b_f = build_ray(ps[1], true);
                    if (!a_t || !a_f || !b_t || !b_f) return nullptr;
                    return is_eq
                        ? th.mk_or(th.mk_and(a_t, b_t), th.mk_and(a_f, b_f))
                        : th.mk_or(th.mk_and(a_t, b_f), th.mk_and(a_f, b_t));
                }
            }
            if (nm == smtlib::ITE && ps.size() == 3 && ps[1]->sort()->real_sort()->is_bool_sort()) {
                Term* c_t = build_ray(ps[0], false);
                Term* c_f = build_ray(ps[0], true);
                Term* t_r = build_ray(ps[1], neg);
                Term* e_r = build_ray(ps[2], neg);
                if (!c_t || !c_f || !t_r || !e_r) return nullptr;
                return th.mk_or(th.mk_and(c_t, t_r), th.mk_and(c_f, e_r));
            }
            if ((nm == smtlib::LEQ || nm == smtlib::LT || nm == smtlib::GEQ ||
                 nm == smtlib::GT || nm == smtlib::EQUALS) &&
                ps.size() >= 2 && ps[0]->sort()->real_sort()->is_numeric_sort()) {
                if (ps.size() == 2) return ray_cmp_pair(nm, ps[0], ps[1], neg);
                std::vector<Term*> pairs;
                pairs.reserve(ps.size() - 1);
                for (size_t i = 0; i + 1 < ps.size(); ++i) {
                    Term* rp = ray_cmp_pair(nm, ps[i], ps[i + 1], neg);
                    if (!rp) return nullptr;
                    pairs.push_back(rp);
                }
                return neg ? th.mk_or(pairs) : th.mk_and(pairs);
            }
            if (nm == smtlib::DISTINCT && ps.size() == 2 && ps[0]->sort()->real_sort()->is_numeric_sort()) {
                return ray_cmp_pair(nm, ps[0], ps[1], neg);
            }
            return nullptr;
        };

        std::vector<Term*> hus;
        hus.reserve(unbounded_objs.size());
        for (const auto& [ut, upos] : unbounded_objs) {
            Term* u_max = upos ? ut : mk_neg_term(th, ut);
            Term* hu = homog(u_max);
            if (!hu) return false;
            hus.push_back(hu);
        }
        Term* hv = homog(max_obj);
        if (!hv) return false;

        std::vector<Term*> ray_asserts;
        ray_asserts.reserve(base_asserts.size());
        for (Term* a : base_asserts) {
            Term* ra = build_ray(a, false);
            if (!ra) return false;
            ray_asserts.push_back(ra);
        }

        ScopedPop ray_sc(s);
        for (Term* ra : ray_asserts) s.assert_term(ra);
        for (Term* hu : hus) s.assert_term(mk_cmp(th, smtlib::GEQ, hu, d_one));

        // 1. Check whether max_obj -> +oo along an unbounded ray of u.
        {
            ScopedPop p_inf(s);
            s.assert_term(mk_cmp(th, smtlib::GEQ, hv, d_one));
            LBool r_pos = s.check_sat();
            if (r_pos == LBool::SAT) {
                OptValue adj = adjust_result_val(OptValue::pos_inf(), is_max, false, 0);
                out.status = LBool::SAT;
                out.lower = adj;
                out.upper = adj;
                save_model(s, out);
                return true;
            }
            if (r_pos == LBool::UNKNOWN) return false;
        }

        // 2. Check whether any ray with u -> +oo keeps max_obj non-decreasing (H(v) >= 0).
        bool always_decreasing = false;
        {
            ScopedPop p_nonneg(s);
            s.assert_term(mk_cmp(th, smtlib::GEQ, hv, d_zero));
            LBool r_nn = s.check_sat();
            if (r_nn == LBool::UNSAT) {
                always_decreasing = true;
            } else if (r_nn == LBool::UNKNOWN) {
                return false;
            }
        }
        if (always_decreasing) {
            // Every ray with u -> +oo forces max_obj -> -oo!
            LBool rw = s.check_sat();
            if (rw == LBool::SAT) {
                OptValue adj = adjust_result_val(OptValue::neg_inf(), is_max, false, 0);
                out.status = LBool::SAT;
                out.lower = adj;
                out.upper = adj;
                save_model(s, out);
                return true;
            }
            if (rw == LBool::UNSAT) {
                out.status = LBool::UNSAT;
                return true;
            }
            return false;
        }

        // 3. Finite (or open Real r +- epsilon) limit: achieved on rays with H(v) == 0.
        s.assert_term(th.mk_eq(hv, d_zero));
        out = optimize_objective(s, obj, is_max, silent_cfg, false, true);
        return true;
    };

    {
        OptSmtResult exact_res;
        if (try_exact_linear_recession(exact_res)) {
            if (commit_optimal && exact_res.status == LBool::SAT) {
                const OptValue& opt_v = is_max ? exact_res.upper : exact_res.lower;
                if (opt_v.is_finite() && !opt_v.has_eps()) {
                    s.assert_term(th.mk_eq(obj, th.constant(opt_v.finite, rs)));
                } else if (opt_v.has_eps()) {
                    exact_res.status = LBool::UNKNOWN;
                    exact_res.reason_unknown = "later lexicographic objectives after an unattained open optimum are not supported";
                }
            }
            return exact_res;
        }
    }

    // General fallback: first test exact necessary & sufficient condition for L == +oo:
    //   maximize t subject to (forall k, t <= u_k) /\ (t <= max_obj) == +oo.
    {
        bool all_same_sort = true;
        for (const auto& [ut, _] : unbounded_objs) {
            if (!ut->sort()->real_sort()->equals_sort(rs)) { all_same_sort = false; break; }
        }
        const bool allow_real = !th.has_logic() || th.logic().is_has_reals() || th.logic().name() == "ALL";
        if (all_same_sort || allow_real) {
            Sort* t_sort = all_same_sort ? rs : th.real_sort();
            static std::atomic<uint64_t> min_t_ctr{0};
            Term* t_var = th.term(th.get_or_create_fresh_aux_fun(
                "@opt_unb_t_" + std::to_string(min_t_ctr.fetch_add(1, std::memory_order_relaxed)),
                {}, t_sort));
            ScopedPop min_sc(s);
            for (const auto& [ut, upos] : unbounded_objs) {
                Term* u_max = upos ? ut : mk_neg_term(th, ut);
                s.assert_term(mk_cmp(th, smtlib::LEQ, t_var, lift_arith(u_max, t_sort)));
            }
            s.assert_term(mk_cmp(th, smtlib::LEQ, t_var, lift_arith(max_obj, t_sort)));
            bool t_lin = is_pure_linear_problem(s.get_assertions(), t_var);
            OptSmtResult tr = optimize_objective(s, t_var, true, silent_cfg, false, t_lin);
            if (tr.status == LBool::SAT && tr.upper.is_pos_inf()) {
                OptValue adj = adjust_result_val(OptValue::pos_inf(), is_max, false, 0);
                res.status = LBool::SAT;
                res.lower = adj;
                res.upper = adj;
                res.have_model = tr.have_model;
                res.const_model = std::move(tr.const_model);
                res.model_string = std::move(tr.model_string);
                res.func_interps = std::move(tr.func_interps);
                res.sort_universes = std::move(tr.sort_universes);
                res.div_zero_interps = std::move(tr.div_zero_interps);
                res.fp_partial_interps = std::move(tr.fp_partial_interps);
                return res;
            }
        }
    }

    // Arithmetic (Int / Real) limit search: L = lim_{c -> +-oo} sup { max_obj : F and u > c }.
    OptValue lo = OptValue::neg_inf();
    OptValue hi = OptValue::pos_inf();
    std::optional<Rational> candidate;
    std::optional<Rational> fallback_candidate;
    bool above_lo_feasible = false;
    bool have_best = false;
    OptSmtResult best_w;
    Rational step = Rational::one();
    LBool result = LBool::UNKNOWN;
    bool decided = false;
    constexpr uint32_t kMaxOneSidedRounds = 24;
    uint32_t one_sided_rounds = 0;

    auto eval_max_obj_in_snapshot = [&](const OptSmtResult& w, Rational& out_v) -> bool {
        if (!w.have_model) return false;
        std::unordered_map<FunctionSymbol*, Rational> cmap;
        cmap.reserve(w.const_model.size() * 2 + 1);
        for (const auto& [fn, val] : w.const_model) {
            Rational rv;
            if (term_to_rational(val, rv)) cmap[fn] = rv;
        }
        std::function<bool(Term*, Rational&)> ev = [&](Term* t, Rational& rv) -> bool {
            if (!t) return false;
            while (t->is_annotated()) t = t->as_annot()->subterm();
            if (term_to_rational(t, rv)) return true;
            if (!t->is_application()) return false;
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            if (app->num_params() == 0) {
                auto it = cmap.find(fn);
                if (it != cmap.end()) { rv = it->second; return true; }
                return false;
            }
            std::string_view nm = fn->name();
            auto ps = app->parameters();
            if (nm == smtlib::TO_REAL && ps.size() == 1) return ev(ps[0], rv);
            if (nm == smtlib::PLUS) {
                Rational acc = Rational::zero();
                for (Term* p : ps) {
                    Rational pv;
                    if (!ev(p, pv)) return false;
                    acc = acc.add(pv);
                }
                rv = acc;
                return true;
            }
            if (nm == smtlib::MINUS) {
                if (ps.empty()) return false;
                Rational acc;
                if (!ev(ps[0], acc)) return false;
                if (ps.size() == 1) { rv = acc.negate(); return true; }
                for (size_t i = 1; i < ps.size(); ++i) {
                    Rational pv;
                    if (!ev(ps[i], pv)) return false;
                    acc = acc.sub(pv);
                }
                rv = acc;
                return true;
            }
            if (nm == smtlib::MUL) {
                Rational acc = Rational::one();
                for (Term* p : ps) {
                    Rational pv;
                    if (!ev(p, pv)) return false;
                    acc = acc.mul(pv);
                }
                rv = acc;
                return true;
            }
            if (nm == smtlib::DIVIDE && ps.size() >= 2) {
                Rational acc;
                if (!ev(ps[0], acc)) return false;
                for (size_t i = 1; i < ps.size(); ++i) {
                    Rational pv;
                    if (!ev(ps[i], pv) || pv.is_zero()) return false;
                    acc = acc.div(pv);
                }
                rv = acc;
                return true;
            }
            return false;
        };
        return ev(max_obj, out_v);
    };

    const uint32_t max_rounds = std::max<uint32_t>(cfg.bisect_rounds, 16);
    for (uint32_t rounds = 0; rounds < max_rounds; ++rounds) {
        if (is_int && lo.is_finite() && hi.is_finite() &&
            hi.finite <= lo.finite.add(Rational::one())) {
            decided = true;
            break;
        }
        if (have_best && (!lo.is_finite() || !hi.is_finite()) &&
            ++one_sided_rounds > kMaxOneSidedRounds) {
            break;
        }

        bool has_trial = true;
        bool strict = false;
        Rational t = Rational::zero();
        if (candidate && OptValue::from_rational(*candidate) > lo &&
            OptValue::from_rational(*candidate) < hi) {
            t = *candidate;
            candidate.reset();
        } else if (fallback_candidate && OptValue::from_rational(*fallback_candidate) > lo &&
                   OptValue::from_rational(*fallback_candidate) < hi) {
            t = *fallback_candidate;
            fallback_candidate.reset();
        } else if (!have_best) {
            has_trial = false;
        } else if (!lo.is_finite()) {
            t = hi.finite.sub(step);
        } else if (!hi.is_finite()) {
            t = lo.finite.add(step);
        } else if (!is_int && !above_lo_feasible) {
            t = lo.finite;
            strict = true;
        } else if (is_int && !above_lo_feasible && lo.finite.add(Rational::one()) < hi.finite) {
            t = lo.finite.add(Rational::one());
        } else {
            t = lo.finite.add(hi.finite).mul(Rational::value_of(1, 2));
            if (is_int) t = t.floor();
        }
        if (is_int && has_trial) {
            t = t.ceil();
        }

        OptSmtResult witness;
        std::optional<Rational> witness_val;
        std::optional<Rational> simplex_hint;
        LBool r = LBool::UNKNOWN;
        {
            ScopedPop trial_sc(s);
            if (has_trial) {
                Term* bterm = th.constant(t, rs);
                s.assert_term(mk_cmp(th, strict ? smtlib::GT : smtlib::GEQ, max_obj, bterm));
            }
            r = reaches_infinity(witness);
            if (r == LBool::SAT) {
                Rational wv;
                if (eval_max_obj_in_snapshot(witness, wv)) {
                    witness_val = wv;
                }
                if (s.check_sat() == LBool::SAT) {
                    if (!witness_val) {
                        if (term_to_rational(eval_term(s, max_obj), wv)) {
                            witness_val = wv;
                        }
                    }
                    if (is_pure_linear_problem(s.get_assertions(), max_obj)) {
                        static uint64_t hint_ctr = 0;
                        Term* hvar = th.term(th.get_or_create_fresh_aux_fun(
                            "@lex_unb_h_" + std::to_string(hint_ctr++), {}, rs));
                        s.assert_term(th.mk_eq(hvar, max_obj));
                        if (s.check_sat() == LBool::SAT && s.has_simplex_model()) {
                            if (LinVar* lv = s.linar()->find_base_var(hvar)) {
                                auto hr = s.linar()->optimize_var_max(lv);
                                if (hr.status == LinArSolve::OptResult::OPTIMAL) {
                                    Rational hv = hr.value.real();
                                    if (is_int) hv = hv.floor();
                                    simplex_hint = hv;
                                }
                                s.invalidate_model();
                            }
                        }
                    }
                }
            }
        }

        if (r == LBool::UNKNOWN) {
            result = LBool::UNKNOWN;
            break;
        }
        result = LBool::SAT;
        if (r == LBool::SAT) {
            best_w = std::move(witness);
            have_best = true;
            if (has_trial && strict) {
                above_lo_feasible = true;
            } else if (has_trial) {
                if (OptValue::from_rational(t) > lo) {
                    lo = OptValue::from_rational(t);
                }
                above_lo_feasible = false;
            }
            if (witness_val && OptValue::from_rational(*witness_val) > lo &&
                OptValue::from_rational(*witness_val) < hi) {
                fallback_candidate = *witness_val;
            }
            if (simplex_hint && OptValue::from_rational(*simplex_hint) > lo &&
                OptValue::from_rational(*simplex_hint) < hi) {
                if (!fallback_candidate || *simplex_hint > *fallback_candidate) {
                    candidate = *simplex_hint;
                } else {
                    candidate = fallback_candidate;
                    fallback_candidate.reset();
                }
            } else if (fallback_candidate) {
                candidate = fallback_candidate;
                fallback_candidate.reset();
            }
            step = hi.is_finite() ? Rational::one() : step.mul(Rational::two());
        } else {
            if (!has_trial) {
                result = LBool::UNSAT;
                break;
            }
            if (strict) {
                decided = true;
                break;
            }
            hi = OptValue::from_rational(t);
            step = lo.is_finite() ? Rational::one() : step.mul(Rational::two());
        }
    }

    OptValue raw_lo = lo;
    OptValue raw_hi = decided ? lo : hi;
    OptValue adj_lo = adjust_result_val(raw_lo, is_max, false, 0);
    OptValue adj_hi = adjust_result_val(raw_hi, is_max, false, 0);
    if (!is_max) std::swap(adj_lo, adj_hi);

    res.status = result;
    res.lower = adj_lo;
    res.upper = adj_hi;
    if (have_best) {
        res.have_model = best_w.have_model;
        res.const_model = std::move(best_w.const_model);
        res.model_string = std::move(best_w.model_string);
        res.func_interps = std::move(best_w.func_interps);
        res.sort_universes = std::move(best_w.sort_universes);
        res.div_zero_interps = std::move(best_w.div_zero_interps);
        res.fp_partial_interps = std::move(best_w.fp_partial_interps);
    }
    if (commit_optimal && res.status == LBool::SAT && decided && adj_lo.is_finite() && !adj_lo.has_eps()) {
        s.assert_term(th.mk_eq(obj, th.constant(adj_lo.finite, rs)));
    }
    return res;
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
        bool force_fallback = false;
        OptValue best = OptValue::neg_inf();
        uint32_t stagnant_steps = 0;
        uint32_t global_iters = 0;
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
        if (cfg.on_model) {
            OptModelSnapshot snap;
            snap.available = true;
            snap.const_interps = out.const_model;
            snap.model_string = out.model_string;
            snap.func_interps = out.func_interps;
            snap.sort_universes = out.sort_universes;
            snap.div_zero_interps = out.div_zero_interps;
            snap.fp_partial_interps = out.fp_partial_interps;
            cfg.on_model(snap);
        }
    };

    auto capture_item_model = [&](size_t i) {
        out.results[i].model = capture_solver_model_snapshot(s);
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
            capture_item_model(i);
        }
    };

    ScopedOptBudget budget(s, cfg.timeout_ms);

    if (!arith_idxs.empty()) {
        ScopedPop sc(s);
        for (size_t i : arith_idxs) {
            if (items[i].proxy_var) {
                s.assert_term(th.mk_eq(items[i].proxy_var, items[i].max_obj));
            }
        }

        if (budget.expired_or_clamp()) {
            out.overall = LBool::UNKNOWN;
            out.reason_unknown = "timeout";
            for (size_t i = 0; i < n; ++i) {
                out.results[i].status = LBool::UNKNOWN;
                out.results[i].reason_unknown = "timeout";
            }
            return out;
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
                if (it.is_real && (s.linar()->has_fractional_or_eps_int_var() ||
                                   (s.linar()->has_int_vars() && violated_diseq))) {
                    // Mixed-LIRA fractional Int relaxation or Int+diseq open boundary:
                    // delegate to `optimize_objective`'s exact fixed-Int-slice optimizer
                    // to prevent Zeno rational convergence toward an open supremum.
                    it.force_fallback = true;
                    return;
                }
                if (it.is_real) {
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
                                capture_item_model(i);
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
                        if (eps == 0 && !violated_diseq) {
                            capture_out_model();
                            capture_item_model(i);
                        }
                    }
                }
            }
        };

        // Probe Real objectives before Int objectives so an Int LP relaxation pivot never
        // leaves a fractional Int assignment before Real vertices are queried on this branch.
        for (size_t i : arith_idxs) {
            if (items[i].is_real) probe_simplex_on_branch(i);
        }
        for (size_t i : arith_idxs) {
            if (!items[i].is_real) probe_simplex_on_branch(i);
        }

        // Global-Push loop: assert OR_{i in U} strict_better(obj_i, best_i).
        // A single UNSAT simultaneously closes EVERY remaining unclosed objective!
        while (true) {
            std::vector<size_t> unclosed;
            for (size_t i : arith_idxs) {
                if (!items[i].closed) unclosed.push_back(i);
            }
            if (unclosed.empty()) break;

            if (budget.expired_or_clamp()) {
                for (size_t i : unclosed) {
                    finalize_item(i, LBool::UNKNOWN, items[i].best, OptValue::pos_inf(), "timeout");
                }
                break;
            }

            // If any objective is non-linear, hit mixed-LIRA fractional/diseq relaxation,
            // stagnated, or exceeded cooperative iterations, close it exactly via
            // `optimize_objective` on the same shared worker.
            bool handled_fallback = false;
            for (size_t i : unclosed) {
                auto& it = items[i];
                if (!it.pure_lin || it.force_fallback || it.stagnant_steps >= 4 || it.global_iters >= 16) {
                    auto single = optimize_objective(s, it.orig, it.is_max, cfg, false, it.pure_lin);
                    out.results[i].status = single.status;
                    out.results[i].lower = single.lower;
                    out.results[i].upper = single.upper;
                    out.results[i].reason_unknown = single.reason_unknown;
                    it.closed = true;
                    if (single.have_model) {
                        out.results[i].model.available = true;
                        out.results[i].model.const_interps = single.const_model;
                        out.results[i].model.model_string = single.model_string;
                        out.results[i].model.func_interps = single.func_interps;
                        out.results[i].model.sort_universes = single.sort_universes;
                        out.results[i].model.div_zero_interps = single.div_zero_interps;
                        out.results[i].model.fp_partial_interps = single.fp_partial_interps;
                        if (!out.have_model || single.status == LBool::SAT) {
                            out.have_model = true;
                            out.const_model = std::move(single.const_model);
                            out.model_string = std::move(single.model_string);
                            out.func_interps = std::move(single.func_interps);
                            out.sort_universes = std::move(single.sort_universes);
                            out.div_zero_interps = std::move(single.div_zero_interps);
                            out.fp_partial_interps = std::move(single.fp_partial_interps);
                        }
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
                ++items[i].global_iters;
                OptValue prev = items[i].best;
                eval_and_update(i, improved_any);
                if (items[i].best == prev) ++items[i].stagnant_steps;
            }
            if (improved_any) capture_out_model();
            const bool has_int_vars = s.has_simplex_model() && s.linar()->has_int_vars();
            for (size_t i : unclosed) {
                if (!items[i].is_real) continue;
                OptValue prev = items[i].best;
                probe_simplex_on_branch(i);
                if (!items[i].closed && items[i].best == prev && has_int_vars) {
                    ++items[i].stagnant_steps;
                }
            }
            for (size_t i : unclosed) {
                if (items[i].is_real) continue;
                OptValue prev = items[i].best;
                probe_simplex_on_branch(i);
                if (!items[i].closed && items[i].best == prev) {
                    ++items[i].stagnant_steps;
                }
            }
            s.pop(1);
        }
    }

    // Optimize any BitVec objectives on the same shared worker using model-guided OBV.
    for (size_t i = 0; i < n; ++i) {
        if (items[i].closed) continue;
        if (budget.expired_or_clamp()) {
            finalize_item(i, LBool::UNKNOWN, OptValue::zero(),
                          OptValue::from_rational(Rational::value_of((BigInt(1) << items[i].bv_width) - BigInt(1))),
                          "timeout");
            continue;
        }
        auto single = optimize_objective(s, items[i].orig, items[i].is_max, cfg, false, false);
        out.results[i].status = single.status;
        out.results[i].lower = single.lower;
        out.results[i].upper = single.upper;
        out.results[i].reason_unknown = single.reason_unknown;
        items[i].closed = true;
        if (single.have_model) {
            out.results[i].model.available = true;
            out.results[i].model.const_interps = single.const_model;
            out.results[i].model.model_string = single.model_string;
            out.results[i].model.func_interps = single.func_interps;
            out.results[i].model.sort_universes = single.sort_universes;
            out.results[i].model.div_zero_interps = single.div_zero_interps;
            out.results[i].model.fp_partial_interps = single.fp_partial_interps;
            if (!out.have_model || i + 1 == n) {
                out.have_model = true;
                out.const_model = std::move(single.const_model);
                out.model_string = std::move(single.model_string);
                out.func_interps = std::move(single.func_interps);
                out.sort_universes = std::move(single.sort_universes);
                out.div_zero_interps = std::move(single.div_zero_interps);
                out.fp_partial_interps = std::move(single.fp_partial_interps);
            }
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
