#include "opt/optsmt_internal.hpp"

#include <algorithm>
#include <atomic>
#include <chrono>
#include <functional>
#include <unordered_map>
#include <unordered_set>

namespace helix::opt {

using namespace detail;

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
        res.unmaterialized_strings = std::move(best_w.unmaterialized_strings);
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
        const bool allow_real = !th.has_logic() || th.logic().is_has_reals() || th.logic().name() == "ALL";
        Sort* d_sort = allow_real ? th.real_sort() : th.int_sort();
        Term* d_zero = allow_real ? th.constant(Rational::zero(), d_sort) : th.numeral(BigInt::zero(), d_sort);
        Term* d_one = allow_real ? th.constant(Rational::one(), d_sort) : th.numeral(BigInt::one(), d_sort);
        static std::atomic<uint64_t> ray_tag_ctr{0};
        const uint64_t tag = ray_tag_ctr.fetch_add(1, std::memory_order_relaxed);
        uint64_t d_idx = 0;
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> d_vars;
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> homog_memo;
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> ray_memo_pos;
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> ray_memo_neg;
        uint32_t node_budget = 32768;

        auto mentions_numeric = [&](const Term* root) -> bool {
            if (!root) return false;
            std::unordered_set<const Term*> vis;
            std::vector<const Term*> stk{root};
            uint32_t exp_cnt = 0;
            while (!stk.empty()) {
                const Term* cur = stk.back();
                stk.pop_back();
                if (!cur || !vis.insert(cur).second) continue;
                if (cur->sort() && cur->sort()->real_sort()->is_numeric_sort()) return true;
                if (cur->is_annotated()) stk.push_back(cur->as_annot()->subterm());
                else if (cur->is_let()) {
                    for (Term* v : cur->as_let()->values()) stk.push_back(v);
                    stk.push_back(cur->as_let()->subterm());
                } else if (cur->is_application()) {
                    const auto* app = cur->as_app();
                    if (app->function()->is_defined() && app->function()->definition() && ++exp_cnt <= 128) {
                        stk.push_back(app->function()->definition());
                    }
                    for (Term* p : app->parameters()) stk.push_back(p);
                } else if (cur->is_match()) {
                    stk.push_back(cur->as_match()->data_term());
                    for (const auto& c : cur->as_match()->cases()) stk.push_back(c.body);
                }
            }
            return false;
        };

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

        std::function<Term*(Term*)> homog_impl;
        std::function<Term*(Term*)> homog = [&](Term* t) -> Term* {
            if (!t) return nullptr;
            while (t->is_annotated()) t = t->as_annot()->subterm();
            if (t->is_let()) t = formula_unlet(t);
            if (auto it = homog_memo.find(t); it != homog_memo.end()) return it->second;
            if (node_budget == 0) return nullptr;
            --node_budget;
            Term* r = homog_impl(t);
            homog_memo.emplace(t, r);
            return r;
        };
        homog_impl = [&](Term* t) -> Term* {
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
            if (nm == smtlib::ITE && ps.size() == 3 && !mentions_numeric(ps[0])) {
                Term* ht = homog(ps[1]);
                Term* he = homog(ps[2]);
                if (ht && he && ht == he) return ht;
            }
            // Any numeric-sorted term whose subterms contain no numeric variables
            // (e.g., `(bval db)`, `(str.len s)`, `(uf bv_const)`) is constant along
            // arithmetic recession rays x + t*d.
            if (t->sort()->real_sort()->is_numeric_sort() && !ps.empty()) {
                bool any_num_arg = false;
                for (Term* p : ps) {
                    if (mentions_numeric(p)) { any_num_arg = true; break; }
                }
                if (!any_num_arg) return d_zero;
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

        std::function<Term*(Term*, bool)> build_ray_impl;
        std::function<Term*(Term*, bool)> build_ray = [&](Term* f, bool neg) -> Term* {
            if (!f) return nullptr;
            while (f->is_annotated()) f = f->as_annot()->subterm();
            if (f->is_let()) f = formula_unlet(f);
            auto& memo = neg ? ray_memo_neg : ray_memo_pos;
            if (auto it = memo.find(f); it != memo.end()) return it->second;
            if (node_budget == 0) return nullptr;
            --node_budget;
            Term* r = build_ray_impl(f, neg);
            memo.emplace(f, r);
            return r;
        };
        build_ray_impl = [&](Term* f, bool neg) -> Term* {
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
            // Any Boolean atom containing no Int/Real subterms (e.g., pure BV/Bool/UF/DT)
            // is invariant along arithmetic recession rays x + t*d.
            if (!mentions_numeric(f)) {
                return neg ? th.mk_not(f) : f;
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
        out = optimize_objective(s, obj, is_max, silent_cfg, false,
                                 is_pure_linear_problem(s.get_assertions(), obj));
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
                res.unmaterialized_strings = std::move(tr.unmaterialized_strings);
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
                    if (s.has_simplex_model()) {
                        static uint64_t hint_ctr = 0;
                        Term* hvar = th.term(th.get_or_create_fresh_aux_fun(
                            "@opt_lex_unb_h_" + std::to_string(hint_ctr++), {}, rs));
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
            // Only use an interior witness value as a jump candidate during one-sided
            // growth or integer search; once both Real bounds [lo, hi] are finite,
            // letting interior witnesses preempt bisection causes a Zeno loop that
            // never shrinks `hi`.
            if ((is_int || !hi.is_finite()) && witness_val &&
                OptValue::from_rational(*witness_val) > lo &&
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

    if (result == LBool::SAT && !decided) {
        result = LBool::UNKNOWN;
        if (res.reason_unknown.empty()) {
            res.reason_unknown = "limit after unbounded objective did not converge";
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
        res.unmaterialized_strings = std::move(best_w.unmaterialized_strings);
    }
    if (commit_optimal && res.status == LBool::SAT && decided && adj_lo.is_finite() && !adj_lo.has_eps()) {
        s.assert_term(th.mk_eq(obj, th.constant(adj_lo.finite, rs)));
    }
    return res;
}

} // namespace helix::opt
