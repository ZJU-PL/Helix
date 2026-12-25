#include "mcsat/helix_mcsat_bridge.hpp"

#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <poly/algebraic_number.h>
#include <poly/assignment.h>
#include <poly/integer.h>
#include <poly/monomial.h>
#include <poly/polynomial.h>
#include <poly/polynomial_context.h>
#include <poly/upolynomial.h>
#include <poly/variable_db.h>
#include <poly/variable_order.h>

#include <algorithm>
#include <cassert>
#include <sstream>

namespace helix::mcsat {

namespace {

bool is_supported_arith_or_bool_sort(Sort* s) noexcept {
    if (!s) return false;
    Sort* rs = s->real_sort();
    return rs->is_bool_sort() || rs->is_int_sort() || rs->is_real_sort();
}

bool is_supported_symbol(FunctionSymbol* fn) noexcept {
    if (fn->is_defined()) return true;
    if (fn->is_uninterpreted()) return fn->num_params() == 0;
    std::string_view nm = fn->name();
    return nm == "true" || nm == "false" ||
           nm == smtlib::NOT || nm == smtlib::AND || nm == smtlib::OR ||
           nm == smtlib::XOR || nm == smtlib::IMPLIES ||
           nm == smtlib::EQUALS || nm == smtlib::DISTINCT || nm == smtlib::ITE ||
           nm == smtlib::PLUS || nm == smtlib::MINUS || nm == smtlib::MUL ||
           nm == smtlib::DIVIDE || nm == smtlib::DIV || nm == smtlib::MOD ||
           nm == smtlib::ABS || nm == smtlib::TO_REAL || nm == smtlib::TO_INT ||
           nm == smtlib::IS_INT || nm == smtlib::LT || nm == smtlib::LEQ ||
           nm == smtlib::GT || nm == smtlib::GEQ || nm == smtlib::DIVISIBLE;
}

bool is_numeric_const_term(const Term* t,
                           const std::unordered_set<const TermVariable*>* const_vars = nullptr,
                           int depth = 0) noexcept {
    if (!t || depth > 32) return false;
    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (t->is_constant()) return true;
    if (t->is_variable()) {
        return const_vars && const_vars->count(t->as_var()) > 0;
    }
    if (t->is_application()) {
        const auto* app = t->as_app();
        FunctionSymbol* fn = app->function();
        if (fn->is_defined() && fn->definition() && app->num_params() == 0) {
            return is_numeric_const_term(fn->definition(), nullptr, depth + 1);
        }
        std::string_view nm = fn->name();
        if (nm == smtlib::MINUS && app->num_params() == 1) {
            return is_numeric_const_term(app->param(0), const_vars, depth + 1);
        }
        if (nm == smtlib::TO_REAL && app->num_params() == 1) {
            return is_numeric_const_term(app->param(0), const_vars, depth + 1);
        }
        if (nm == smtlib::DIVIDE && app->num_params() == 2) {
            return is_numeric_const_term(app->param(0), const_vars, depth + 1) &&
                   is_numeric_const_term(app->param(1), const_vars, depth + 1);
        }
    }
    return false;
}

} // namespace

HelixMcsatBridge::HelixMcsatBridge(Theory& th, LogProxy& logger, TerminationRequest* term_req)
    : th_(th), logger_(logger), solver_(term_req) {}

bool HelixMcsatBridge::can_handle(const Theory& th,
                                  std::span<Term* const> assertions,
                                  std::span<Term* const> assumptions,
                                  std::string_view mode) {
    if (mode == "off") return false;
    if (!th.has_logic()) return false;

    const Logics& l = th.logic();
    const std::string& lname = l.name();

    const bool is_nl_logic =
        (lname == "QF_NRA" || lname == "QF_NIA" || lname == "QF_NIRA");
    const bool is_lin_logic =
        (lname == "QF_LRA" || lname == "QF_LIA" || lname == "QF_LIRA" ||
         lname == "QF_IDL" || lname == "QF_RDL");
    const bool is_all_logic = (lname == "ALL");

    if (mode == "auto") {
        if (!is_nl_logic && !is_all_logic) return false;
    } else if (mode == "on") {
        if (!is_nl_logic && !is_lin_logic && !is_all_logic) return false;
    } else {
        return false;
    }

    if (l.is_quantified() && !is_all_logic) return false;
    if ((l.is_uf() || l.is_array() || l.is_bit_vector() || l.is_datatype() || l.is_string()) &&
        !is_all_logic) {
        return false;
    }

    bool saw_nonlinear = false;
    bool saw_arith = false;
    std::unordered_set<const Term*> visited;
    std::unordered_set<const TermVariable*> non_const_vars;
    std::unordered_set<const TermVariable*> seen_const_vars;
    std::vector<const Term*> stk;
    for (Term* t : assertions) stk.push_back(t);
    for (Term* t : assumptions) stk.push_back(t);

    // First pass: check all symbols/sorts and record which defined-function params are ever non-const.
    std::vector<const Term*> def_bodies;
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !visited.insert(t).second) continue;

        if (!is_supported_arith_or_bool_sort(t->sort())) return false;
        if (t->sort()->real_sort()->is_int_sort() || t->sort()->real_sort()->is_real_sort()) {
            saw_arith = true;
        }

        if (t->is_quantified() || t->is_lambda() || t->is_match()) return false;
        if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_let()) {
            const auto* lt = t->as_let();
            auto vars = lt->variables();
            auto vals = lt->values();
            for (size_t i = 0; i < vars.size(); ++i) {
                if (is_numeric_const_term(vals[i], &seen_const_vars)) {
                    seen_const_vars.insert(vars[i]);
                } else {
                    non_const_vars.insert(vars[i]);
                }
                stk.push_back(vals[i]);
            }
            stk.push_back(lt->subterm());
        } else if (t->is_application()) {
            const auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            if (!is_supported_symbol(fn)) return false;
            if (!is_supported_arith_or_bool_sort(fn->return_sort())) return false;
            for (Sort* ps : fn->param_sorts()) {
                if (!is_supported_arith_or_bool_sort(ps)) return false;
            }
            if (fn->is_defined() && fn->definition()) {
                auto dvars = fn->definition_vars();
                for (size_t i = 0; i < dvars.size() && i < app->num_params(); ++i) {
                    if (is_numeric_const_term(app->param(i), &seen_const_vars)) {
                        seen_const_vars.insert(dvars[i]);
                    } else {
                        non_const_vars.insert(dvars[i]);
                    }
                }
                def_bodies.push_back(fn->definition());
                stk.push_back(fn->definition());
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        }
    }

    // Remove any variable that was ever bound to a non-constant argument.
    for (const TermVariable* nv : non_const_vars) {
        seen_const_vars.erase(nv);
    }

    if (mode == "auto" && (is_all_logic || lname == "QF_NIA")) {
        for (const Term* t : visited) {
            if (!t->is_application()) continue;
            const auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            if (fn->is_defined()) continue;
            std::string_view nm = fn->name();
            if (nm == smtlib::MUL && app->num_params() >= 2) {
                int non_const_args = 0;
                for (Term* p : app->parameters()) {
                    if (!is_numeric_const_term(p, &seen_const_vars)) ++non_const_args;
                }
                if (non_const_args >= 2) { saw_nonlinear = true; break; }
            } else if ((nm == smtlib::DIVIDE || nm == smtlib::DIV || nm == smtlib::MOD) &&
                       app->num_params() >= 2) {
                for (size_t i = 1; i < app->num_params(); ++i) {
                    if (!is_numeric_const_term(app->param(i), &seen_const_vars)) {
                        saw_nonlinear = true;
                        break;
                    }
                }
                if (saw_nonlinear) break;
            }
        }
        return saw_arith && saw_nonlinear;
    }
    return true;
}

void HelixMcsatBridge::reset() {
    solver_.reset();
    helix_to_mcsat_var_.clear();
    normalized_cache_.clear();
    to_int_vars_.clear();
    rdiv_vars_.clear();
    idiv_vars_.clear();
    const_imod_info_.clear();
    rdiv_entries_.clear();
    idiv_entries_.clear();
    emitted_axioms_.clear();
    emitted_axioms_log_.clear();
    scopes_.clear();
    external_depth_ = 0;
    synced_assertions_ = 0;
    next_aux_id_ = 0;
    unsat_assumptions_.clear();
}

void HelixMcsatBridge::push() {
    // Track caller stack depth; actual McsatSolver scopes are synced lazily on solve().
    ++external_depth_;
}

void HelixMcsatBridge::pop_to(uint32_t target_level) {
    external_depth_ = target_level;
    while (scopes_.size() > target_level) {
        const BridgeScope s = scopes_.back();
        scopes_.pop_back();
        solver_.pop(1);
        synced_assertions_ = s.synced_assertions;
        rdiv_entries_.resize(s.rdiv_size);
        idiv_entries_.resize(s.idiv_size);
        while (emitted_axioms_log_.size() > s.emitted_axioms_size) {
            emitted_axioms_.erase(emitted_axioms_log_.back());
            emitted_axioms_log_.pop_back();
        }
    }
    unsat_assumptions_.clear();
}

void HelixMcsatBridge::pop(uint32_t levels) {
    if (levels == 0) return;
    const uint32_t target = (levels >= external_depth_) ? 0u : (external_depth_ - levels);
    pop_to(target);
}

TermId HelixMcsatBridge::get_or_create_bool_var(Term* helix_const) {
    auto it = helix_to_mcsat_var_.find(helix_const);
    if (it != helix_to_mcsat_var_.end()) return it->second;
    std::string nm = helix_const->is_application()
                         ? std::string(helix_const->as_app()->function()->name())
                         : helix_const->to_string();
    TermId v = solver_.terms().mk_bool_var(nm);
    helix_to_mcsat_var_.emplace(helix_const, v);
    return v;
}

TermId HelixMcsatBridge::get_or_create_arith_var(Term* helix_const, bool is_int) {
    auto it = helix_to_mcsat_var_.find(helix_const);
    if (it != helix_to_mcsat_var_.end()) return it->second;
    std::string nm = helix_const->is_application()
                         ? std::string(helix_const->as_app()->function()->name())
                         : helix_const->to_string();
    TermId v = solver_.terms().mk_arith_var(nm, is_int);
    helix_to_mcsat_var_.emplace(helix_const, v);
    return v;
}

RationalPoly HelixMcsatBridge::translate_to_int(const RationalPoly& arg,
                                                std::vector<TermId>& side_axioms) {
    if (arg.is_constant()) {
        return RationalPoly::from_bigint(arg.const_value().floor().numerator());
    }
    // If denominator is 1 and all variables in arg are Int, to_int(arg) == arg.
    if (arg.den.is_one()) {
        bool all_int = true;
        for (const auto& m : arg.num.terms) {
            for (const auto& [v, _] : m.vars) {
                if (!solver_.terms().is_int(v)) { all_int = false; break; }
            }
            if (!all_int) break;
        }
        if (all_int) return arg;
    }

    TermId f_var = kNullTerm;
    auto it = to_int_vars_.find(arg);
    if (it != to_int_vars_.end()) {
        f_var = it->second;
    } else {
        f_var = solver_.terms().mk_arith_var("@to_int_" + std::to_string(next_aux_id_++), true);
        to_int_vars_.emplace(arg, f_var);
    }

    if (emitted_axioms_.insert(f_var).second) {
        emitted_axioms_log_.push_back(f_var);
        RationalPoly fp = RationalPoly::from_var(f_var);
        RationalPoly fp1 = RationalPoly::add(fp, RationalPoly::from_bigint(BigInt(1)));
        // f <= arg < f + 1
        side_axioms.push_back(solver_.terms().mk_rpoly_le(fp, arg));
        side_axioms.push_back(solver_.terms().mk_rpoly_lt(arg, fp1));
    }
    return RationalPoly::from_var(f_var);
}

RationalPoly HelixMcsatBridge::translate_rdiv(const RationalPoly& a,
                                              const RationalPoly& b,
                                              std::vector<TermId>& side_axioms) {
    if (b.is_constant()) {
        Rational c = b.const_value();
        if (!c.is_zero()) {
            return RationalPoly::div_const(a, c);
        }
    }

    PairRPolyKey key{a, b};
    TermId q_var = kNullTerm;
    auto it = rdiv_vars_.find(key);
    if (it != rdiv_vars_.end()) {
        q_var = it->second;
    } else {
        q_var = solver_.terms().mk_arith_var("@rdiv_" + std::to_string(next_aux_id_++), false);
        rdiv_vars_.emplace(key, q_var);
    }

    if (emitted_axioms_.insert(q_var).second) {
        emitted_axioms_log_.push_back(q_var);
        auto& terms = solver_.terms();
        const RationalPoly zp = RationalPoly::zero();
        const RationalPoly qp = RationalPoly::from_var(q_var);
        const TermId b_eq_0 = terms.mk_rpoly_eq(b, zp);
        // (b != 0) => b * q = a
        const TermId def = terms.mk_rpoly_eq(RationalPoly::mul(b, qp), a);
        side_axioms.push_back(terms.mk_or(b_eq_0, def));

        // Functional congruence: (a = a2 /\ b = b2) => q = q2 (valid for both b = 0 and b != 0).
        for (const auto& prev : rdiv_entries_) {
            const TermId a_eq_a2 = terms.mk_rpoly_eq(a, prev.a);
            const TermId b_eq_b2 = terms.mk_rpoly_eq(b, prev.b);
            if (a_eq_a2 == kFalseTerm || b_eq_b2 == kFalseTerm) continue;
            const TermId q_eq_q2 = terms.mk_rpoly_eq(qp, RationalPoly::from_var(prev.q_var));
            side_axioms.push_back(
                terms.mk_or({negate_term(a_eq_a2), negate_term(b_eq_b2), q_eq_q2}));
        }
        rdiv_entries_.push_back(RDivEntry{a, b, q_var});
    }

    return RationalPoly::from_var(q_var);
}

std::pair<RationalPoly, RationalPoly> HelixMcsatBridge::translate_idivmod(
    const RationalPoly& a, const RationalPoly& b, std::vector<TermId>& side_axioms,
    bool need_div, bool need_mod) {
    if (a.is_constant() && b.is_constant()) {
        Rational av = a.const_value();
        Rational bv = b.const_value();
        if (av.is_integral() && bv.is_integral() && !bv.is_zero()) {
            BigInt q = BigInt::smt_div(av.numerator(), bv.numerator());
            BigInt r = BigInt::smt_mod(av.numerator(), bv.numerator());
            return {RationalPoly::from_bigint(q), RationalPoly::from_bigint(r)};
        }
    }

    // Symbolic variable-divisor remainder reduction for single-monomial non-constant b:
    // If a = b * q_shift + a_red as an exact Z-polynomial identity, then
    //   mod(a, b) == mod(a_red, b) holds UNCONDITIONALLY for all b in Z (including b = 0!).
    if (!need_div && need_mod && !b.is_constant() && a.den.is_one() && b.den.is_one() &&
        b.num.terms.size() == 1 && !a.num.terms.empty()) {
        const Monomial& bm = b.num.terms[0];
        if (!bm.coeff.is_zero()) {
            CanonicalPoly a_red_num;
            bool reduced = false;
            for (const auto& m : a.num.terms) {
                bool div_ok = (m.coeff % bm.coeff).is_zero();
                if (div_ok) {
                    size_t bi = 0;
                    for (size_t mi = 0; mi < m.vars.size() && bi < bm.vars.size(); ++mi) {
                        if (m.vars[mi].first == bm.vars[bi].first) {
                            if (m.vars[mi].second < bm.vars[bi].second) { div_ok = false; break; }
                            ++bi;
                        } else if (m.vars[mi].first > bm.vars[bi].first) {
                            div_ok = false;
                            break;
                        }
                    }
                    if (bi < bm.vars.size()) div_ok = false;
                }
                if (div_ok) {
                    reduced = true;
                } else {
                    a_red_num.terms.push_back(m);
                }
            }
            if (reduced) {
                a_red_num.canonicalize();
                RationalPoly a_red{std::move(a_red_num), BigInt(1)};
                auto [q_sub, r_sub] = translate_idivmod(a_red, b, side_axioms, false, true);
                (void)q_sub;
                return {RationalPoly::zero(), std::move(r_sub)};
            }
        }
    }

    // Euclidean div/mod normalization for constant nonzero divisors:
    //   1. Negative constant b = -M: div(a, -M) = -div(a, M), mod(a, -M) = mod(a, M).
    //   2. Nested constant-modulus congruence collapse: if monomial c * rest * r_k has
    //      r_k = mod(orig_a, K) = orig_a - K * q_k with M | (c * K), substitute r_k -> orig_a
    //      and shift quotient by -(c * K / M) * q_k * rest.
    //   3. Coefficient reduction mod M: a = M * q_shift + a_red.
    //   4. Small-modulus univariate constant-residue detection (2 <= M <= 64).
    std::vector<int64_t> small_mod_residues;
    if (b.is_constant() && !b.const_value().is_zero() && b.const_value().is_integral()) {
        BigInt bv = b.const_value().numerator();
        if (bv.is_negative()) {
            auto [q_pos, r_pos] = translate_idivmod(
                a, RationalPoly::from_bigint(bv.abs()), side_axioms, need_div, need_mod);
            return {RationalPoly::neg(q_pos), std::move(r_pos)};
        }
        if (bv.is_one()) {
            return {a, RationalPoly::zero()};
        }
        if (a.den.is_one()) {
            // 2. Nested constant-modulus congruence collapse (e.g., mod(2*x1*mod(x3, 2^31), 2^32)).
            if (!const_imod_info_.empty() && a.num.terms.size() <= 64) {
                bool collapsed = false;
                RationalPoly a_new = RationalPoly::zero();
                RationalPoly q_extra = RationalPoly::zero();
                for (const auto& m : a.num.terms) {
                    bool replaced = false;
                    for (size_t vi = 0; vi < m.vars.size(); ++vi) {
                        if (m.vars[vi].second != 1) continue;
                        auto mit = const_imod_info_.find(m.vars[vi].first);
                        if (mit == const_imod_info_.end()) continue;
                        const ConstModInfo& info = mit->second;
                        if (emitted_axioms_.count(info.q_var) == 0) continue;
                        if (info.orig_a.num.terms.size() > 8) continue;
                        BigInt prod_ck = m.coeff * info.modulus;
                        if (!(prod_ck % bv).is_zero()) continue;

                        BigInt factor = prod_ck / bv;
                        CanonicalPoly rest_cp;
                        Monomial rest_m;
                        rest_m.coeff = BigInt(1);
                        rest_m.vars.reserve(m.vars.size() - 1);
                        for (size_t k = 0; k < m.vars.size(); ++k) {
                            if (k != vi) rest_m.vars.push_back(m.vars[k]);
                        }
                        rest_cp.terms.push_back(std::move(rest_m));
                        RationalPoly rest_rp{std::move(rest_cp), BigInt(1)};

                        // m = c * orig_a * rest - M * (factor * q_k * rest)
                        RationalPoly term_repl = RationalPoly::mul(
                            RationalPoly::mul(RationalPoly::from_bigint(m.coeff), info.orig_a),
                            rest_rp);
                        a_new = RationalPoly::add(a_new, term_repl);
                        if (need_div) {
                            RationalPoly q_term = RationalPoly::mul(
                                RationalPoly::mul(RationalPoly::from_bigint(-factor),
                                                  RationalPoly::from_var(info.q_var)),
                                rest_rp);
                            q_extra = RationalPoly::add(q_extra, q_term);
                        }
                        replaced = true;
                        collapsed = true;
                        break;
                    }
                    if (!replaced) {
                        CanonicalPoly single;
                        single.terms.push_back(m);
                        a_new = RationalPoly::add(a_new, RationalPoly{std::move(single), BigInt(1)});
                    }
                }
                if (collapsed) {
                    auto [q_sub, r_sub] =
                        translate_idivmod(a_new, b, side_axioms, need_div, need_mod);
                    return {need_div ? RationalPoly::add(q_extra, q_sub) : RationalPoly::zero(),
                            std::move(r_sub)};
                }
            }

            // 3. Reduce coefficients mod M.
            CanonicalPoly q_shift_num;
            CanonicalPoly a_red_num;
            bool shifted = false;
            for (const auto& m : a.num.terms) {
                BigInt q_c = BigInt::smt_div(m.coeff, bv);
                BigInt r_c = BigInt::smt_mod(m.coeff, bv);
                if (!q_c.is_zero()) {
                    shifted = true;
                    q_shift_num.terms.push_back(Monomial{std::move(q_c), m.vars});
                }
                if (!r_c.is_zero()) {
                    a_red_num.terms.push_back(Monomial{std::move(r_c), m.vars});
                }
            }
            if (shifted) {
                q_shift_num.canonicalize();
                a_red_num.canonicalize();
                RationalPoly q_shift{std::move(q_shift_num), BigInt(1)};
                if (a_red_num.is_zero()) {
                    return {std::move(q_shift), RationalPoly::zero()};
                }
                RationalPoly a_red{std::move(a_red_num), BigInt(1)};
                auto [q_sub, r_sub] = translate_idivmod(a_red, b, side_axioms, need_div, need_mod);
                return {need_div ? RationalPoly::add(q_shift, q_sub) : RationalPoly::zero(),
                        std::move(r_sub)};
            }

            // 4. Small-modulus univariate polynomial residue analysis (2 <= M <= 64).
            if (bv.fits_i64()) {
                const int64_t m_i64 = bv.to_i64();
                if (m_i64 >= 2 && m_i64 <= 64) {
                    TermId uni_var = kNullTerm;
                    bool is_univariate_int = true;
                    for (const auto& mon : a.num.terms) {
                        if (mon.vars.size() > 1) { is_univariate_int = false; break; }
                        if (mon.vars.size() == 1) {
                            TermId v = mon.vars[0].first;
                            if (!solver_.terms().is_int(v)) { is_univariate_int = false; break; }
                            if (uni_var == kNullTerm) uni_var = v;
                            else if (uni_var != v) { is_univariate_int = false; break; }
                        }
                    }
                    if (is_univariate_int && uni_var != kNullTerm) {
                        std::vector<std::pair<int64_t, uint32_t>> mods;
                        mods.reserve(a.num.terms.size());
                        for (const auto& mon : a.num.terms) {
                            int64_t cm = BigInt::smt_mod(mon.coeff, bv).to_i64();
                            uint32_t deg = mon.vars.empty() ? 0u : mon.vars[0].second;
                            mods.emplace_back(cm, deg);
                        }
                        auto mod_pow = [m_i64](int64_t base, uint32_t exp) -> int64_t {
                            int64_t res = 1;
                            base %= m_i64;
                            while (exp > 0) {
                                if (exp & 1u) res = (res * base) % m_i64;
                                base = (base * base) % m_i64;
                                exp >>= 1;
                            }
                            return res;
                        };
                        small_mod_residues.reserve(static_cast<size_t>(m_i64));
                        for (int64_t r = 0; r < m_i64; ++r) {
                            int64_t val = 0;
                            for (const auto& [cm, deg] : mods) {
                                val = (val + cm * mod_pow(r, deg)) % m_i64;
                            }
                            if (val < 0) val += m_i64;
                            small_mod_residues.push_back(val);
                        }
                        std::sort(small_mod_residues.begin(), small_mod_residues.end());
                        small_mod_residues.erase(
                            std::unique(small_mod_residues.begin(), small_mod_residues.end()),
                            small_mod_residues.end());
                        if (small_mod_residues.size() == 1 && !need_div) {
                            return {RationalPoly::zero(),
                                    RationalPoly::from_bigint(BigInt(small_mod_residues[0]))};
                        }
                    }
                }
            }
        }
    }

    PairRPolyKey key{a, b};
    TermId q_var = kNullTerm;
    TermId r_var = kNullTerm;
    auto it = idiv_vars_.find(key);
    if (it != idiv_vars_.end()) {
        q_var = it->second.first;
        r_var = it->second.second;
    } else {
        uint32_t id = next_aux_id_++;
        q_var = solver_.terms().mk_arith_var("@idiv_" + std::to_string(id), true);
        r_var = solver_.terms().mk_arith_var("@imod_" + std::to_string(id), true);
        idiv_vars_.emplace(key, std::make_pair(q_var, r_var));
    }

    auto& terms = solver_.terms();
    const RationalPoly zp = RationalPoly::zero();
    const RationalPoly qp = RationalPoly::from_var(q_var);
    const RationalPoly rp = RationalPoly::from_var(r_var);
    const RationalPoly one = RationalPoly::from_bigint(BigInt(1));
    const bool b_nonzero_const = b.is_constant() && !b.const_value().is_zero();

    if (emitted_axioms_.insert(q_var).second) {
        emitted_axioms_log_.push_back(q_var);

        if (need_mod) {
            // Emit linked (q, r) definition: a = b*q + r /\ 0 <= r < |b|
            if (emitted_axioms_.insert(r_var).second) {
                emitted_axioms_log_.push_back(r_var);
            }
            if (b_nonzero_const) {
                BigInt abs_b = b.const_value().numerator().abs();
                if (a.den.is_one() && b.const_value().is_integral() && !b.const_value().is_negative()) {
                    const_imod_info_.emplace(r_var, ConstModInfo{a, abs_b, q_var});
                }
                side_axioms.push_back(terms.mk_rpoly_eq(a, RationalPoly::add(RationalPoly::mul(b, qp), rp)));
                if (!small_mod_residues.empty() &&
                    small_mod_residues.size() < static_cast<size_t>(abs_b.to_i64())) {
                    side_axioms.push_back(
                        terms.mk_rpoly_ge(rp, RationalPoly::from_bigint(BigInt(small_mod_residues.front()))));
                    side_axioms.push_back(
                        terms.mk_rpoly_le(rp, RationalPoly::from_bigint(BigInt(small_mod_residues.back()))));
                    if (small_mod_residues.size() <= 4) {
                        std::vector<TermId> disj;
                        disj.reserve(small_mod_residues.size());
                        for (int64_t rv : small_mod_residues) {
                            disj.push_back(terms.mk_rpoly_eq(rp, RationalPoly::from_bigint(BigInt(rv))));
                        }
                        side_axioms.push_back(disj.size() == 1 ? disj[0] : terms.mk_or(std::move(disj)));
                    }
                } else {
                    side_axioms.push_back(terms.mk_rpoly_ge(rp, zp));
                    side_axioms.push_back(terms.mk_rpoly_le(rp, RationalPoly::from_bigint(abs_b - BigInt(1))));
                }
            } else {
                const TermId b_eq_0 = terms.mk_rpoly_eq(b, zp);
                const TermId b_gt_0 = terms.mk_rpoly_gt(b, zp);
                const TermId b_lt_0 = terms.mk_rpoly_lt(b, zp);
                side_axioms.push_back(terms.mk_or(
                    b_eq_0, terms.mk_rpoly_eq(a, RationalPoly::add(RationalPoly::mul(b, qp), rp))));
                side_axioms.push_back(terms.mk_or(b_eq_0, terms.mk_rpoly_ge(rp, zp)));
                side_axioms.push_back(terms.mk_implies(b_gt_0, terms.mk_rpoly_le(rp, RationalPoly::sub(b, one))));
                side_axioms.push_back(
                    terms.mk_implies(b_lt_0, terms.mk_rpoly_le(rp, RationalPoly::sub(RationalPoly::neg(b), one))));
            }
        } else {
            // div-only fast encoding: eliminate redundant r_var via rem = a - b*q directly!
            const RationalPoly rem = RationalPoly::sub(a, RationalPoly::mul(b, qp));
            if (b_nonzero_const) {
                BigInt abs_b = b.const_value().numerator().abs();
                side_axioms.push_back(terms.mk_rpoly_ge(rem, zp));
                side_axioms.push_back(terms.mk_rpoly_le(rem, RationalPoly::from_bigint(abs_b - BigInt(1))));
            } else {
                const TermId b_eq_0 = terms.mk_rpoly_eq(b, zp);
                const TermId b_gt_0 = terms.mk_rpoly_gt(b, zp);
                const TermId b_lt_0 = terms.mk_rpoly_lt(b, zp);
                side_axioms.push_back(terms.mk_or(b_eq_0, terms.mk_rpoly_ge(rem, zp)));
                side_axioms.push_back(terms.mk_implies(b_gt_0, terms.mk_rpoly_le(rem, RationalPoly::sub(b, one))));
                side_axioms.push_back(
                    terms.mk_implies(b_lt_0, terms.mk_rpoly_le(rem, RationalPoly::sub(RationalPoly::neg(b), one))));
            }
        }

        // Functional congruence: (a = a2 /\ b = b2) => (q = q2 [/\ r = r2]).
        for (const auto& prev : idiv_entries_) {
            const bool prev_nonzero_const = prev.b.is_constant() && !prev.b.const_value().is_zero();
            if (b_nonzero_const && prev_nonzero_const) {
                if (!(b == prev.b)) continue;
                if (idiv_entries_.size() > 64) continue;
            }
            const TermId a_eq_a2 = terms.mk_rpoly_eq(a, prev.a);
            const TermId b_eq_b2 = terms.mk_rpoly_eq(b, prev.b);
            if (a_eq_a2 == kFalseTerm || b_eq_b2 == kFalseTerm) continue;
            const TermId q_eq_q2 = terms.mk_rpoly_eq(qp, RationalPoly::from_var(prev.q_var));
            side_axioms.push_back(terms.mk_or({negate_term(a_eq_a2), negate_term(b_eq_b2), q_eq_q2}));
            if (need_mod && emitted_axioms_.count(prev.r_var) > 0) {
                const TermId r_eq_r2 = terms.mk_rpoly_eq(rp, RationalPoly::from_var(prev.r_var));
                side_axioms.push_back(terms.mk_or({negate_term(a_eq_a2), negate_term(b_eq_b2), r_eq_r2}));
            }
        }
        idiv_entries_.push_back(IDivEntry{a, b, q_var, r_var});
    } else if (need_mod && emitted_axioms_.insert(r_var).second) {
        // q_var was previously emitted in div-only mode; now bind r_var = a - b*q when b != 0.
        emitted_axioms_log_.push_back(r_var);
        if (b_nonzero_const) {
            BigInt abs_b = b.const_value().numerator().abs();
            if (a.den.is_one() && b.const_value().is_integral() && !b.const_value().is_negative()) {
                const_imod_info_.emplace(r_var, ConstModInfo{a, abs_b, q_var});
            }
            side_axioms.push_back(terms.mk_rpoly_eq(a, RationalPoly::add(RationalPoly::mul(b, qp), rp)));
        } else {
            const TermId b_eq_0 = terms.mk_rpoly_eq(b, zp);
            side_axioms.push_back(terms.mk_or(
                b_eq_0, terms.mk_rpoly_eq(a, RationalPoly::add(RationalPoly::mul(b, qp), rp))));
        }
        for (const auto& prev : idiv_entries_) {
            if (prev.r_var == r_var || emitted_axioms_.count(prev.r_var) == 0) continue;
            const bool prev_nonzero_const = prev.b.is_constant() && !prev.b.const_value().is_zero();
            if (b_nonzero_const && prev_nonzero_const) {
                if (!(b == prev.b)) continue;
                if (idiv_entries_.size() > 64) continue;
            }
            const TermId a_eq_a2 = terms.mk_rpoly_eq(a, prev.a);
            const TermId b_eq_b2 = terms.mk_rpoly_eq(b, prev.b);
            if (a_eq_a2 == kFalseTerm || b_eq_b2 == kFalseTerm) continue;
            const TermId r_eq_r2 = terms.mk_rpoly_eq(rp, RationalPoly::from_var(prev.r_var));
            side_axioms.push_back(terms.mk_or({negate_term(a_eq_a2), negate_term(b_eq_b2), r_eq_r2}));
        }
    }

    return {need_div ? RationalPoly::from_var(q_var) : RationalPoly::zero(),
            need_mod ? RationalPoly::from_var(r_var) : RationalPoly::zero()};
}

namespace {

Term* strip_annots_fast(Term* t) noexcept {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

bool extract_int_const_nonzero(Term* t, BigInt& out) noexcept {
    t = strip_annots_fast(t);
    if (!t) return false;
    if (t->is_constant() && t->sort()->real_sort()->is_int_sort() &&
        t->as_const()->rational().is_integral()) {
        out = t->as_const()->rational().numerator();
        return !out.is_zero();
    }
    if (t->is_application() && t->as_app()->function()->name() == smtlib::MINUS &&
        t->as_app()->num_params() == 1) {
        if (extract_int_const_nonzero(t->as_app()->param(0), out)) {
            out = -out;
            return true;
        }
    }
    return false;
}

bool match_const_div_node(Term* t, Term*& out_a, BigInt& out_m) noexcept {
    t = strip_annots_fast(t);
    if (!t || !t->is_application()) return false;
    const auto* app = t->as_app();
    if (app->function()->name() != smtlib::DIV || app->num_params() != 2) return false;
    if (!t->sort()->real_sort()->is_int_sort()) return false;
    BigInt m;
    if (!extract_int_const_nonzero(app->param(1), m)) return false;
    out_a = strip_annots_fast(app->param(0));
    out_m = std::move(m);
    return out_a && out_a->sort()->real_sort()->is_int_sort();
}

// Extracts `sign * div(A, M) + sum(pos) - sum(neg)` from a top-level Int sum/diff/div node.
bool decompose_linear_const_div(Term* expr, int& sign_out, Term*& a_out, BigInt& m_out,
                                std::vector<Term*>& pos_out, std::vector<Term*>& neg_out) {
    expr = strip_annots_fast(expr);
    if (!expr || !expr->sort()->real_sort()->is_int_sort()) return false;
    if (match_const_div_node(expr, a_out, m_out)) {
        sign_out = 1;
        return true;
    }
    if (!expr->is_application()) return false;
    const auto* app = expr->as_app();
    const std::string_view nm = app->function()->name();
    auto ps = app->parameters();
    if (nm == smtlib::MINUS && ps.size() == 1) {
        if (match_const_div_node(ps[0], a_out, m_out)) {
            sign_out = -1;
            return true;
        }
        return false;
    }
    if (nm == smtlib::PLUS) {
        size_t found = ps.size();
        for (size_t i = 0; i < ps.size(); ++i) {
            Term* cand_a = nullptr;
            BigInt cand_m;
            if (match_const_div_node(ps[i], cand_a, cand_m)) {
                if (found != ps.size()) return false; // multiple divs
                found = i;
                a_out = cand_a;
                m_out = std::move(cand_m);
                sign_out = 1;
            }
        }
        if (found == ps.size()) return false;
        for (size_t i = 0; i < ps.size(); ++i) {
            if (i != found) pos_out.push_back(strip_annots_fast(ps[i]));
        }
        return true;
    }
    if (nm == smtlib::MINUS && ps.size() >= 2) {
        size_t found = ps.size();
        for (size_t i = 0; i < ps.size(); ++i) {
            Term* cand_a = nullptr;
            BigInt cand_m;
            if (match_const_div_node(ps[i], cand_a, cand_m)) {
                if (found != ps.size()) return false;
                found = i;
                a_out = cand_a;
                m_out = std::move(cand_m);
                sign_out = (i == 0) ? 1 : -1;
            }
        }
        if (found == ps.size()) return false;
        for (size_t i = 0; i < ps.size(); ++i) {
            if (i == found) continue;
            if (i == 0) pos_out.push_back(strip_annots_fast(ps[i]));
            else neg_out.push_back(strip_annots_fast(ps[i]));
        }
        return true;
    }
    return false;
}

} // namespace

Term* HelixMcsatBridge::normalize_helix_term(Term* t) {
    if (!t) return nullptr;
    t = strip_annots_fast(t);
    auto it = normalized_cache_.find(t);
    if (it != normalized_cache_.end()) return it->second;
    Term* res = formula_unlet(t);
    if (th_.has_defined_funs()) {
        Term* expanded = expand_definitions(th_, res);
        if (expanded && expanded != res) {
            res = formula_unlet(expanded);
        }
    }
    res = strip_annots_fast(res);
    normalized_cache_.emplace(t, res);
    if (res != t) normalized_cache_.emplace(res, res);
    return res;
}

void HelixMcsatBridge::translate_dag(Term* root, TranslateCache& cache,
                                     std::vector<TermId>& side_axioms) {
    root = strip_annots_fast(root);
    if (!root) return;

    auto is_cached = [&](Term* t) -> bool {
        return t->sort()->real_sort()->is_bool_sort()
                   ? (cache.bool_memo.find(t) != cache.bool_memo.end())
                   : (cache.arith_memo.find(t) != cache.arith_memo.end());
    };
    if (is_cached(root)) return;

    struct Frame {
        Term* t;
        bool expanded;
    };
    std::vector<Frame> stk;
    stk.push_back(Frame{root, false});

    auto& terms = solver_.terms();

    while (!stk.empty()) {
        Frame f = stk.back();
        stk.pop_back();
        Term* t = f.t;

        if (is_cached(t)) continue;

        const bool is_bool_sort = t->sort()->real_sort()->is_bool_sort();
        const bool is_int_sort = t->sort()->real_sort()->is_int_sort();

        if (!f.expanded) {
            if (t->is_constant()) {
                cache.arith_memo.emplace(t, RationalPoly::from_rational(t->as_const()->rational()));
                continue;
            }
            assert(t->is_application());
            const auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            if (fn->is_uninterpreted()) {
                if (is_bool_sort) {
                    cache.bool_memo.emplace(t, get_or_create_bool_var(t));
                } else {
                    cache.arith_memo.emplace(t, RationalPoly::from_var(get_or_create_arith_var(t, is_int_sort)));
                }
                continue;
            }
            const std::string_view nm = fn->name();
            if (is_bool_sort && nm == "true") {
                cache.bool_memo.emplace(t, kTrueTerm);
                continue;
            }
            if (is_bool_sort && nm == "false") {
                cache.bool_memo.emplace(t, kFalseTerm);
                continue;
            }
            if (is_bool_sort && nm == smtlib::DISTINCT && app->num_params() > 2 &&
                app->param(0)->sort()->real_sort()->is_bool_sort()) {
                cache.bool_memo.emplace(t, kFalseTerm);
                continue;
            }
            if (is_bool_sort && nm == smtlib::IS_INT &&
                app->param(0)->sort()->real_sort()->is_int_sort()) {
                cache.bool_memo.emplace(t, kTrueTerm);
                continue;
            }

            // Direct elimination of top-level constant-divisor `div(A, M)` in binary Int comparisons:
            //   E <= div(A, M)  <=>  M*E <= A
            //   E >  div(A, M)  <=>  M*E >  A
            //   E >= div(A, M)  <=>  M*E + M - 1 >= A
            //   E <  div(A, M)  <=>  M*E + M - 1 <  A
            //   E == div(A, M)  <=>  M*E <= A /\ A <= M*E + M - 1
            if (is_bool_sort && app->num_params() == 2 &&
                (nm == smtlib::LEQ || nm == smtlib::LT || nm == smtlib::GEQ ||
                 nm == smtlib::GT || nm == smtlib::EQUALS) &&
                app->param(0)->sort()->real_sort()->is_int_sort() &&
                app->param(1)->sort()->real_sort()->is_int_sort()) {
                Term* lhs = strip_annots_fast(app->param(0));
                Term* rhs = strip_annots_fast(app->param(1));
                int sgn = 0;
                Term* div_a = nullptr;
                BigInt div_m;
                std::vector<Term*> d_pos, d_neg;
                bool on_rhs = decompose_linear_const_div(rhs, sgn, div_a, div_m, d_pos, d_neg);
                bool on_lhs = false;
                if (!on_rhs) {
                    on_lhs = decompose_linear_const_div(lhs, sgn, div_a, div_m, d_pos, d_neg);
                }
                if (on_rhs || on_lhs) {
                    if (div_m.is_negative()) {
                        div_m = div_m.abs();
                        sgn = -sgn;
                    }
                    // Normalize to: E <op> div(A, M) with M > 0.
                    // If on_rhs: lhs <rel> sgn*div + d_pos - d_neg
                    //   sgn == +1: (lhs - d_pos + d_neg) <rel> div
                    //   sgn == -1: (-lhs + d_pos - d_neg) <flip(rel)> div
                    // If on_lhs: sgn*div + d_pos - d_neg <rel> rhs
                    //   sgn == +1: (rhs - d_pos + d_neg) <flip(rel)> div
                    //   sgn == -1: (-rhs + d_pos - d_neg) <rel> div
                    ConstDivCmpRewrite rw;
                    rw.a_term = div_a;
                    rw.modulus = std::move(div_m);
                    bool flip_rel = false;
                    if (on_rhs) {
                        if (sgn > 0) {
                            rw.e_pos.push_back(lhs);
                            rw.e_pos.insert(rw.e_pos.end(), d_neg.begin(), d_neg.end());
                            rw.e_neg.insert(rw.e_neg.end(), d_pos.begin(), d_pos.end());
                            flip_rel = false;
                        } else {
                            rw.e_neg.push_back(lhs);
                            rw.e_pos.insert(rw.e_pos.end(), d_pos.begin(), d_pos.end());
                            rw.e_neg.insert(rw.e_neg.end(), d_neg.begin(), d_neg.end());
                            flip_rel = true;
                        }
                    } else {
                        if (sgn > 0) {
                            rw.e_pos.push_back(rhs);
                            rw.e_pos.insert(rw.e_pos.end(), d_neg.begin(), d_neg.end());
                            rw.e_neg.insert(rw.e_neg.end(), d_pos.begin(), d_pos.end());
                            flip_rel = true;
                        } else {
                            rw.e_neg.push_back(rhs);
                            rw.e_pos.insert(rw.e_pos.end(), d_pos.begin(), d_pos.end());
                            rw.e_neg.insert(rw.e_neg.end(), d_neg.begin(), d_neg.end());
                            flip_rel = false;
                        }
                    }
                    if (nm == smtlib::EQUALS) rw.cmp_kind = 4;
                    else if (nm == smtlib::LEQ) rw.cmp_kind = flip_rel ? 2 : 0;
                    else if (nm == smtlib::LT)  rw.cmp_kind = flip_rel ? 3 : 1;
                    else if (nm == smtlib::GEQ) rw.cmp_kind = flip_rel ? 0 : 2;
                    else                        rw.cmp_kind = flip_rel ? 1 : 3;

                    stk.push_back(Frame{t, true});
                    if (!is_cached(rw.a_term)) stk.push_back(Frame{rw.a_term, false});
                    for (Term* p : rw.e_pos) {
                        if (!is_cached(p)) stk.push_back(Frame{p, false});
                    }
                    for (Term* p : rw.e_neg) {
                        if (!is_cached(p)) stk.push_back(Frame{p, false});
                    }
                    cache.div_rewrites.emplace(t, std::move(rw));
                    continue;
                }
            }

            stk.push_back(Frame{t, true});
            auto ps = app->parameters();
            for (size_t i = ps.size(); i-- > 0;) {
                Term* child = strip_annots_fast(ps[i]);
                if (!is_cached(child)) {
                    stk.push_back(Frame{child, false});
                }
            }
            continue;
        }

        // Post-order: all children are in cache.
        const auto* app = t->as_app();
        FunctionSymbol* fn = app->function();
        const std::string_view nm = fn->name();
        auto ps = app->parameters();

        auto get_b = [&](Term* c) -> TermId {
            return cache.bool_memo.at(strip_annots_fast(c));
        };
        auto get_a = [&](Term* c) -> const RationalPoly& {
            return cache.arith_memo.at(strip_annots_fast(c));
        };

        if (is_bool_sort) {
            auto dr_it = cache.div_rewrites.find(t);
            if (dr_it != cache.div_rewrites.end()) {
                const ConstDivCmpRewrite& rw = dr_it->second;
                const RationalPoly& A = get_a(rw.a_term);
                RationalPoly E = RationalPoly::zero();
                for (Term* p : rw.e_pos) E = RationalPoly::add(E, get_a(p));
                for (Term* p : rw.e_neg) E = RationalPoly::sub(E, get_a(p));
                const RationalPoly Mp = RationalPoly::from_bigint(rw.modulus);
                const RationalPoly ME = RationalPoly::mul(Mp, E);
                const RationalPoly ME_hi = RationalPoly::add(
                    ME, RationalPoly::from_bigint(rw.modulus - BigInt(1)));
                TermId res = kTrueTerm;
                switch (rw.cmp_kind) {
                    case 0: res = terms.mk_rpoly_le(ME, A); break;        // E <= div(A, M)
                    case 1: res = terms.mk_rpoly_lt(ME_hi, A); break;     // E <  div(A, M)
                    case 2: res = terms.mk_rpoly_ge(ME_hi, A); break;     // E >= div(A, M)
                    case 3: res = terms.mk_rpoly_gt(ME, A); break;        // E >  div(A, M)
                    default: {                                            // E == div(A, M)
                        TermId lo = terms.mk_rpoly_le(ME, A);
                        TermId hi = terms.mk_rpoly_le(A, ME_hi);
                        res = terms.mk_and({lo, hi});
                        break;
                    }
                }
                cache.bool_memo.emplace(t, res);
                continue;
            }

            TermId res = kTrueTerm;
            if (nm == smtlib::NOT) {
                res = negate_term(get_b(ps[0]));
            } else if (nm == smtlib::AND) {
                std::vector<TermId> args;
                args.reserve(ps.size());
                for (Term* p : ps) args.push_back(get_b(p));
                res = terms.mk_and(std::move(args));
            } else if (nm == smtlib::OR) {
                std::vector<TermId> args;
                args.reserve(ps.size());
                for (Term* p : ps) args.push_back(get_b(p));
                res = terms.mk_or(std::move(args));
            } else if (nm == smtlib::XOR) {
                std::vector<TermId> args;
                args.reserve(ps.size());
                for (Term* p : ps) args.push_back(get_b(p));
                res = terms.mk_xor(std::move(args));
            } else if (nm == smtlib::IMPLIES) {
                TermId acc = get_b(ps.back());
                for (size_t i = ps.size() - 1; i > 0; --i) {
                    acc = terms.mk_implies(get_b(ps[i - 1]), acc);
                }
                res = acc;
            } else if (nm == smtlib::ITE) {
                res = terms.mk_bool_ite(get_b(ps[0]), get_b(ps[1]), get_b(ps[2]));
            } else if (nm == smtlib::EQUALS) {
                std::vector<TermId> conj;
                if (ps[0]->sort()->real_sort()->is_bool_sort()) {
                    for (size_t i = 0; i + 1 < ps.size(); ++i) {
                        conj.push_back(terms.mk_bool_eq(get_b(ps[i]), get_b(ps[i + 1])));
                    }
                } else {
                    for (size_t i = 0; i + 1 < ps.size(); ++i) {
                        conj.push_back(terms.mk_rpoly_eq(get_a(ps[i]), get_a(ps[i + 1])));
                    }
                }
                res = conj.size() == 1 ? conj[0] : terms.mk_and(std::move(conj));
            } else if (nm == smtlib::DISTINCT) {
                if (ps.size() <= 1) {
                    res = kTrueTerm;
                } else if (ps[0]->sort()->real_sort()->is_bool_sort()) {
                    res = (ps.size() > 2) ? kFalseTerm
                                          : negate_term(terms.mk_bool_eq(get_b(ps[0]), get_b(ps[1])));
                } else {
                    std::vector<TermId> conj;
                    for (size_t i = 0; i < ps.size(); ++i) {
                        for (size_t j = i + 1; j < ps.size(); ++j) {
                            conj.push_back(negate_term(terms.mk_rpoly_eq(get_a(ps[i]), get_a(ps[j]))));
                        }
                    }
                    res = conj.size() == 1 ? conj[0] : terms.mk_and(std::move(conj));
                }
            } else if (nm == smtlib::LT || nm == smtlib::LEQ || nm == smtlib::GT || nm == smtlib::GEQ) {
                std::vector<TermId> conj;
                for (size_t i = 0; i + 1 < ps.size(); ++i) {
                    const RationalPoly& lhs = get_a(ps[i]);
                    const RationalPoly& rhs = get_a(ps[i + 1]);
                    if (nm == smtlib::LT) conj.push_back(terms.mk_rpoly_lt(lhs, rhs));
                    else if (nm == smtlib::LEQ) conj.push_back(terms.mk_rpoly_le(lhs, rhs));
                    else if (nm == smtlib::GT) conj.push_back(terms.mk_rpoly_gt(lhs, rhs));
                    else conj.push_back(terms.mk_rpoly_ge(lhs, rhs));
                }
                res = conj.size() == 1 ? conj[0] : terms.mk_and(std::move(conj));
            } else if (nm == smtlib::IS_INT) {
                const RationalPoly& a = get_a(ps[0]);
                if (a.is_constant()) {
                    res = a.const_value().is_integral() ? kTrueTerm : kFalseTerm;
                } else {
                    RationalPoly fv = translate_to_int(a, side_axioms);
                    res = terms.mk_rpoly_eq(a, fv);
                }
            } else if (nm == smtlib::DIVISIBLE) {
                BigInt n(fn->indices()[0]);
                const RationalPoly& a = get_a(ps[0]);
                if (n.is_zero()) {
                    res = terms.mk_rpoly_eq(a, RationalPoly::zero());
                } else if (n.is_one()) {
                    res = kTrueTerm;
                } else if (a.is_constant() && a.const_value().is_integral()) {
                    res = (a.const_value().numerator() % n).is_zero() ? kTrueTerm : kFalseTerm;
                } else {
                    auto [q, r] = translate_idivmod(a, RationalPoly::from_bigint(n), side_axioms, false, true);
                    (void)q;
                    res = terms.mk_rpoly_eq(r, RationalPoly::zero());
                }
            } else {
                assert(false && "Unsupported boolean term in HelixMcsatBridge");
            }
            cache.bool_memo.emplace(t, res);
        } else {
            RationalPoly res = RationalPoly::zero();
            if (nm == smtlib::PLUS) {
                res = get_a(ps[0]);
                for (size_t i = 1; i < ps.size(); ++i) {
                    res = RationalPoly::add(res, get_a(ps[i]));
                }
            } else if (nm == smtlib::MINUS) {
                if (ps.size() == 1) {
                    res = RationalPoly::neg(get_a(ps[0]));
                } else {
                    res = get_a(ps[0]);
                    for (size_t i = 1; i < ps.size(); ++i) {
                        res = RationalPoly::sub(res, get_a(ps[i]));
                    }
                }
            } else if (nm == smtlib::MUL) {
                res = get_a(ps[0]);
                for (size_t i = 1; i < ps.size(); ++i) {
                    res = RationalPoly::mul(res, get_a(ps[i]));
                }
            } else if (nm == smtlib::DIVIDE) {
                res = get_a(ps[0]);
                for (size_t i = 1; i < ps.size(); ++i) {
                    res = translate_rdiv(res, get_a(ps[i]), side_axioms);
                }
            } else if (nm == smtlib::DIV) {
                res = get_a(ps[0]);
                for (size_t i = 1; i < ps.size(); ++i) {
                    auto [q, r] = translate_idivmod(res, get_a(ps[i]), side_axioms, true, false);
                    (void)r;
                    res = std::move(q);
                }
            } else if (nm == smtlib::MOD) {
                auto [q, r] = translate_idivmod(get_a(ps[0]), get_a(ps[1]), side_axioms, false, true);
                (void)q;
                res = std::move(r);
            } else if (nm == smtlib::ABS) {
                const RationalPoly& a = get_a(ps[0]);
                if (a.is_constant()) {
                    res = RationalPoly::from_rational(a.const_value().abs());
                } else {
                    TermId c = terms.mk_rpoly_ge(a, RationalPoly::zero());
                    res = terms.mk_arith_ite(c, a, RationalPoly::neg(a), is_int_sort);
                }
            } else if (nm == smtlib::TO_REAL) {
                res = get_a(ps[0]);
            } else if (nm == smtlib::TO_INT) {
                res = translate_to_int(get_a(ps[0]), side_axioms);
            } else if (nm == smtlib::ITE) {
                res = terms.mk_arith_ite(get_b(ps[0]), get_a(ps[1]), get_a(ps[2]), is_int_sort);
            } else {
                assert(false && "Unsupported arithmetic term in HelixMcsatBridge");
            }
            cache.arith_memo.emplace(t, std::move(res));
        }
    }
}

TermId HelixMcsatBridge::translate_bool_root(Term* t, TranslateCache& cache,
                                             std::vector<TermId>& side_axioms) {
    Term* norm = normalize_helix_term(t);
    translate_dag(norm, cache, side_axioms);
    return cache.bool_memo.at(norm);
}

bool HelixMcsatBridge::sync_assertions(std::span<Term* const> assertions,
                                       std::span<const size_t> assertion_marks) {
    // If synced state somehow drifted past current assertion stack (e.g. reset_assertions), reset.
    if (scopes_.size() > assertion_marks.size() || synced_assertions_ > assertions.size()) {
        reset();
    } else {
        for (size_t i = 0; i < scopes_.size(); ++i) {
            if (scopes_[i].synced_assertions != assertion_marks[i]) {
                reset();
                break;
            }
        }
    }

    const size_t target_scopes = assertion_marks.size();
    external_depth_ = static_cast<uint32_t>(target_scopes);

    for (size_t lvl = scopes_.size(); lvl <= target_scopes; ++lvl) {
        const size_t end_idx = (lvl < target_scopes) ? assertion_marks[lvl] : assertions.size();
        if (synced_assertions_ < end_idx) {
            TranslateCache cache;
            std::vector<TermId> batch;
            std::vector<TermId> side_axioms;
            batch.reserve(end_idx - synced_assertions_);
            for (size_t i = synced_assertions_; i < end_idx; ++i) {
                batch.push_back(translate_bool_root(assertions[i], cache, side_axioms));
            }
            for (TermId ax : side_axioms) batch.push_back(ax);
            solver_.assert_formulas(batch);
            synced_assertions_ = end_idx;
        }
        if (lvl < target_scopes) {
            scopes_.push_back(BridgeScope{
                synced_assertions_,
                rdiv_entries_.size(),
                idiv_entries_.size(),
                emitted_axioms_log_.size(),
            });
            solver_.push();
        }
    }
    return true;
}

BridgeResult HelixMcsatBridge::solve(std::span<Term* const> assertions,
                                     std::span<const size_t> assertion_marks,
                                     std::span<Term* const> assumptions) {
    unsat_assumptions_.clear();
    sync_assertions(assertions, assertion_marks);

    McsatStatus st = McsatStatus::UNKNOWN;
    if (assumptions.empty()) {
        st = solver_.solve();
    } else {
        // Translate assumptions; any side axioms generated for assumptions are globally valid
        // theory axioms (div/mod/rdiv/to_int) and can be safely asserted at current scope.
        TranslateCache cache;
        std::vector<TermId> side_axioms;
        std::vector<TermId> mcsat_assumps;
        mcsat_assumps.reserve(assumptions.size());
        for (Term* a : assumptions) {
            mcsat_assumps.push_back(translate_bool_root(a, cache, side_axioms));
        }
        if (!side_axioms.empty()) {
            solver_.assert_formulas(side_axioms);
        }
        st = solver_.solve_with_assumptions(mcsat_assumps);
        if (st == McsatStatus::UNSAT) {
            for (size_t idx : solver_.unsat_assumption_indices()) {
                if (idx < assumptions.size()) {
                    unsat_assumptions_.push_back(assumptions[idx]);
                }
            }
        }
    }

    switch (st) {
        case McsatStatus::SAT: return BridgeResult::SAT;
        case McsatStatus::UNSAT: return BridgeResult::UNSAT;
        default: return BridgeResult::UNKNOWN;
    }
}

// === Exact Model Evaluation (Iterative + Memoized, with Polynomial Sign Fast-Path) ===

HelixMcsatBridge::PolyEvalState::~PolyEvalState() {
    if (assign) lp_assignment_delete(assign);
    if (ctx) lp_polynomial_context_detach(ctx);
    if (order) lp_variable_order_detach(order);
    if (vdb) lp_variable_db_detach(vdb);
}

void HelixMcsatBridge::PolyEvalState::ensure_init() {
    if (ctx) return;
    vdb = lp_variable_db_new();
    order = lp_variable_order_new();
    ctx = lp_polynomial_context_new(lp_Z, vdb, order);
    assign = lp_assignment_new(vdb);
}

TermId HelixMcsatBridge::PolyEvalState::get_or_add_leaf(Term* key, const McsatValue& val) {
    ensure_init();
    auto it = term_to_leaf.find(key);
    if (it != term_to_leaf.end()) {
        return pos_term(it->second);
    }
    const uint32_t idx = static_cast<uint32_t>(leaf_to_lp.size());
    std::string nm = "v" + std::to_string(idx);
    lp_variable_t lv = lp_variable_db_new_variable(vdb, nm.c_str());
    lp_variable_order_push(order, lv);
    lp_assignment_set_value(assign, lv, &val.lp_value());
    leaf_to_lp.push_back(lv);
    term_to_leaf.emplace(key, idx);
    return pos_term(idx);
}

bool HelixMcsatBridge::model_has_algebraic() const {
    for (const auto& [_, mt] : helix_to_mcsat_var_) {
        McsatValue mv;
        if (solver_.get_value(mt, mv) && mv.is_lp() &&
            mv.lp_value().type == LP_VALUE_ALGEBRAIC) {
            return true;
        }
    }
    return false;
}

bool HelixMcsatBridge::eval_poly_build(Term* root, EvalCache& cache, RationalPoly& out, bool& ok) {
    root = strip_annots_fast(root);
    if (!root || !ok) return false;

    auto& pmemo = cache.poly_eval.poly_memo;
    if (auto it = pmemo.find(root); it != pmemo.end()) {
        out = it->second;
        return true;
    }

    struct Frame {
        Term* t;
        bool expanded;
    };
    std::vector<Frame> stk;
    stk.push_back(Frame{root, false});

    auto wrap_val = [&](Term* key, const McsatValue& mv) -> RationalPoly {
        if (mv.is_rational()) return RationalPoly::from_rational(mv.to_rational());
        return RationalPoly::from_var(cache.poly_eval.get_or_add_leaf(key, mv));
    };

    while (!stk.empty() && ok) {
        Frame f = stk.back();
        stk.pop_back();
        Term* t = f.t;
        if (pmemo.find(t) != pmemo.end()) continue;

        if (!f.expanded) {
            if (t->is_constant()) {
                pmemo.emplace(t, RationalPoly::from_rational(t->as_const()->rational()));
                continue;
            }
            if (!t->is_application()) { ok = false; return false; }
            if (is_root_obj_term(t)) {
                McsatValue rv;
                if (!root_obj_to_mcsat_value(t, rv)) { ok = false; return false; }
                pmemo.emplace(t, wrap_val(t, rv));
                continue;
            }
            const auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            if (fn->is_uninterpreted()) {
                McsatValue av = McsatValue::from_int(0);
                auto it = helix_to_mcsat_var_.find(t);
                if (it != helix_to_mcsat_var_.end()) {
                    McsatValue mv;
                    if (solver_.get_value(it->second, mv) && mv.is_lp()) av = std::move(mv);
                }
                pmemo.emplace(t, wrap_val(t, av));
                continue;
            }
            const std::string_view nm = fn->name();
            auto ps = app->parameters();
            if (nm == smtlib::ITE) {
                Term* cond = strip_annots_fast(ps[0]);
                eval_dag_exact(cond, cache, ok);
                if (!ok) return false;
                const bool cv = cache.bool_memo.at(cond);
                Term* branch = strip_annots_fast(cv ? ps[1] : ps[2]);
                auto bit = pmemo.find(branch);
                if (bit != pmemo.end()) {
                    pmemo.emplace(t, bit->second);
                } else {
                    stk.push_back(Frame{t, true});
                    stk.push_back(Frame{branch, false});
                }
                continue;
            }
            if (nm == smtlib::PLUS || nm == smtlib::MINUS || nm == smtlib::MUL ||
                nm == smtlib::TO_REAL || nm == smtlib::ABS || nm == smtlib::DIVIDE) {
                stk.push_back(Frame{t, true});
                for (size_t i = ps.size(); i-- > 0;) {
                    Term* ch = strip_annots_fast(ps[i]);
                    if (pmemo.find(ch) == pmemo.end()) {
                        stk.push_back(Frame{ch, false});
                    }
                }
                continue;
            }
            // Non-polynomial leaf (div, mod, to_int): evaluate directly via eval_dag_exact.
            eval_dag_exact(t, cache, ok);
            if (!ok) return false;
            pmemo.emplace(t, wrap_val(t, cache.arith_memo.at(t)));
            continue;
        }

        const auto* app = t->as_app();
        const std::string_view nm = app->function()->name();
        auto ps = app->parameters();
        auto get_p = [&](Term* c) -> const RationalPoly& {
            return pmemo.at(strip_annots_fast(c));
        };

        RationalPoly res = RationalPoly::zero();
        if (nm == smtlib::ITE) {
            const bool cv = cache.bool_memo.at(strip_annots_fast(ps[0]));
            res = get_p(cv ? ps[1] : ps[2]);
        } else if (nm == smtlib::TO_REAL) {
            res = get_p(ps[0]);
        } else if (nm == smtlib::PLUS) {
            res = get_p(ps[0]);
            for (size_t i = 1; i < ps.size(); ++i) res = RationalPoly::add(res, get_p(ps[i]));
        } else if (nm == smtlib::MINUS) {
            if (ps.size() == 1) {
                res = RationalPoly::neg(get_p(ps[0]));
            } else {
                res = get_p(ps[0]);
                for (size_t i = 1; i < ps.size(); ++i) res = RationalPoly::sub(res, get_p(ps[i]));
            }
        } else if (nm == smtlib::MUL) {
            res = get_p(ps[0]);
            for (size_t i = 1; i < ps.size(); ++i) res = RationalPoly::mul(res, get_p(ps[i]));
        } else if (nm == smtlib::DIVIDE) {
            res = get_p(ps[0]);
            bool all_const_nonzero = true;
            for (size_t i = 1; i < ps.size(); ++i) {
                const RationalPoly& dp = get_p(ps[i]);
                if (dp.is_constant() && !dp.const_value().is_zero()) {
                    res = RationalPoly::div_const(res, dp.const_value());
                } else {
                    all_const_nonzero = false;
                    break;
                }
            }
            if (!all_const_nonzero) {
                eval_dag_exact(t, cache, ok);
                if (!ok) return false;
                res = wrap_val(t, cache.arith_memo.at(t));
            }
        } else if (nm == smtlib::ABS) {
            const RationalPoly& ap = get_p(ps[0]);
            int s = 0;
            if (ap.is_constant()) {
                s = ap.const_value().signum();
            } else {
                cache.poly_eval.ensure_init();
                lp_polynomial_t* lp_p = lp_polynomial_new(cache.poly_eval.ctx);
                lp_monomial_t m;
                lp_monomial_construct(cache.poly_eval.ctx, &m);
                for (const auto& mon : ap.num.terms) {
                    lp_monomial_clear(cache.poly_eval.ctx, &m);
                    lp_monomial_set_coefficient(cache.poly_eval.ctx, &m, mon.coeff.raw());
                    for (const auto& [vt, exp] : mon.vars) {
                        lp_monomial_push(&m, cache.poly_eval.leaf_to_lp[term_index(vt)], exp);
                    }
                    lp_polynomial_add_monomial(lp_p, &m);
                }
                lp_monomial_destruct(&m);
                s = lp_polynomial_sgn(lp_p, cache.poly_eval.assign);
                lp_polynomial_delete(lp_p);
            }
            res = (s < 0) ? RationalPoly::neg(ap) : ap;
        }
        pmemo.emplace(t, std::move(res));
    }

    if (!ok) return false;
    out = pmemo.at(root);
    return true;
}

bool HelixMcsatBridge::eval_poly_cmp_sign(Term* lhs, Term* rhs, EvalCache& cache,
                                          int& out_sgn, bool& ok) {
    RationalPoly lp, rp;
    if (!eval_poly_build(lhs, cache, lp, ok) || !eval_poly_build(rhs, cache, rp, ok)) {
        return false;
    }
    RationalPoly diff = RationalPoly::sub(lp, rp);
    if (diff.is_constant()) {
        out_sgn = diff.const_value().signum();
        return true;
    }
    cache.poly_eval.ensure_init();
    lp_polynomial_t* p = lp_polynomial_new(cache.poly_eval.ctx);
    lp_monomial_t m;
    lp_monomial_construct(cache.poly_eval.ctx, &m);
    for (const auto& mon : diff.num.terms) {
        lp_monomial_clear(cache.poly_eval.ctx, &m);
        lp_monomial_set_coefficient(cache.poly_eval.ctx, &m, mon.coeff.raw());
        for (const auto& [vt, exp] : mon.vars) {
            lp_monomial_push(&m, cache.poly_eval.leaf_to_lp[term_index(vt)], exp);
        }
        lp_polynomial_add_monomial(p, &m);
    }
    lp_monomial_destruct(&m);
    out_sgn = lp_polynomial_sgn(p, cache.poly_eval.assign);
    lp_polynomial_delete(p);
    return true;
}

void HelixMcsatBridge::eval_dag_exact(Term* root, EvalCache& cache, bool& ok) {
    root = strip_annots_fast(root);
    if (!root || !ok) return;

    auto is_cached = [&](Term* t) -> bool {
        return t->sort()->real_sort()->is_bool_sort()
                   ? (cache.bool_memo.find(t) != cache.bool_memo.end())
                   : (cache.arith_memo.find(t) != cache.arith_memo.end());
    };
    if (is_cached(root)) return;

    struct Frame {
        Term* t;
        bool expanded;
    };
    std::vector<Frame> stk;
    stk.push_back(Frame{root, false});

    auto eval_rp_in_model = [&](const RationalPoly& rp) -> McsatValue {
        lp_value_t s, mv, pw, t2;
        lp_value_construct_zero(&s);
        lp_value_construct_none(&mv);
        lp_value_construct_none(&pw);
        lp_value_construct_none(&t2);
        for (const auto& m : rp.num.terms) {
            lp_value_assign_raw(&mv, LP_VALUE_INTEGER, m.coeff.raw());
            for (const auto& [vr, e] : m.vars) {
                McsatValue vm;
                if (!solver_.get_value(vr, vm) || !vm.is_lp()) vm = McsatValue::from_int(0);
                lp_value_pow(&pw, &vm.lp_value(), e);
                normalize_lp_value(pw);
                lp_value_mul(&t2, &mv, &pw);
                normalize_lp_value(t2);
                lp_value_swap(&mv, &t2);
            }
            lp_value_add(&t2, &s, &mv);
            normalize_lp_value(t2);
            lp_value_swap(&s, &t2);
        }
        if (!rp.den.is_one()) {
            lp_value_t dv;
            lp_value_construct(&dv, LP_VALUE_INTEGER, rp.den.raw());
            lp_value_div(&t2, &s, &dv);
            normalize_lp_value(t2);
            lp_value_swap(&s, &t2);
            lp_value_destruct(&dv);
        }
        McsatValue res = McsatValue::from_lp(s);
        lp_value_destruct(&t2);
        lp_value_destruct(&pw);
        lp_value_destruct(&mv);
        lp_value_destruct(&s);
        return res;
    };

    while (!stk.empty() && ok) {
        Frame f = stk.back();
        stk.pop_back();
        Term* t = f.t;

        if (is_cached(t)) continue;

        const bool is_bool_sort = t->sort()->real_sort()->is_bool_sort();

        if (!f.expanded) {
            if (t->is_constant()) {
                cache.arith_memo.emplace(t, McsatValue::from_rational(t->as_const()->rational()));
                continue;
            }
            if (!t->is_application()) {
                ok = false;
                return;
            }
            const auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            if (is_root_obj_term(t)) {
                McsatValue rv;
                if (!root_obj_to_mcsat_value(t, rv)) {
                    ok = false;
                    return;
                }
                cache.arith_memo.emplace(t, std::move(rv));
                continue;
            }
            if (fn->is_uninterpreted()) {
                auto it = helix_to_mcsat_var_.find(t);
                if (is_bool_sort) {
                    bool bv = false;
                    if (it != helix_to_mcsat_var_.end()) {
                        McsatValue mv;
                        if (solver_.get_value(it->second, mv) && mv.is_bool()) bv = mv.bool_value();
                    }
                    cache.bool_memo.emplace(t, bv);
                } else {
                    McsatValue av = McsatValue::from_int(0);
                    if (it != helix_to_mcsat_var_.end()) {
                        McsatValue mv;
                        if (solver_.get_value(it->second, mv) && mv.is_lp()) av = std::move(mv);
                    }
                    cache.arith_memo.emplace(t, std::move(av));
                }
                continue;
            }
            const std::string_view nm = fn->name();
            if (is_bool_sort && nm == "true") {
                cache.bool_memo.emplace(t, true);
                continue;
            }
            if (is_bool_sort && nm == "false") {
                cache.bool_memo.emplace(t, false);
                continue;
            }
            if (is_bool_sort && nm == smtlib::DISTINCT && app->num_params() > 2 &&
                app->param(0)->sort()->real_sort()->is_bool_sort()) {
                cache.bool_memo.emplace(t, false);
                continue;
            }

            // When the model contains algebraic numbers, evaluate polynomial comparisons
            // directly via LibPoly multivariate lp_polynomial_sgn to avoid exponential
            // resultant degree blowup from repeated lp_value_add/mul.
            if (is_bool_sort && cache.use_poly_cmp && app->num_params() >= 2 &&
                !app->param(0)->sort()->real_sort()->is_bool_sort() &&
                (nm == smtlib::EQUALS || nm == smtlib::DISTINCT ||
                 nm == smtlib::LT || nm == smtlib::LEQ ||
                 nm == smtlib::GT || nm == smtlib::GEQ)) {
                auto ps = app->parameters();
                bool res = true;
                if (nm == smtlib::EQUALS) {
                    for (size_t i = 0; i + 1 < ps.size() && res; ++i) {
                        int sgn = 0;
                        if (!eval_poly_cmp_sign(ps[i], ps[i + 1], cache, sgn, ok)) return;
                        if (sgn != 0) res = false;
                    }
                } else if (nm == smtlib::DISTINCT) {
                    for (size_t i = 0; i < ps.size() && res; ++i) {
                        for (size_t j = i + 1; j < ps.size(); ++j) {
                            int sgn = 0;
                            if (!eval_poly_cmp_sign(ps[i], ps[j], cache, sgn, ok)) return;
                            if (sgn == 0) { res = false; break; }
                        }
                    }
                } else {
                    for (size_t i = 0; i + 1 < ps.size() && res; ++i) {
                        int sgn = 0;
                        if (!eval_poly_cmp_sign(ps[i], ps[i + 1], cache, sgn, ok)) return;
                        bool holds = (nm == smtlib::LT)  ? (sgn < 0)
                                   : (nm == smtlib::LEQ) ? (sgn <= 0)
                                   : (nm == smtlib::GT)  ? (sgn > 0)
                                                         : (sgn >= 0);
                        if (!holds) res = false;
                    }
                }
                cache.bool_memo.emplace(t, res);
                continue;
            }

            stk.push_back(Frame{t, true});
            auto ps = app->parameters();
            for (size_t i = ps.size(); i-- > 0;) {
                Term* child = strip_annots_fast(ps[i]);
                if (!is_cached(child)) {
                    stk.push_back(Frame{child, false});
                }
            }
            continue;
        }

        const auto* app = t->as_app();
        FunctionSymbol* fn = app->function();
        const std::string_view nm = fn->name();
        auto ps = app->parameters();

        auto get_b = [&](Term* c) -> bool {
            return cache.bool_memo.at(strip_annots_fast(c));
        };
        auto get_a = [&](Term* c) -> const McsatValue& {
            return cache.arith_memo.at(strip_annots_fast(c));
        };

        if (is_bool_sort) {
            bool res = false;
            if (nm == smtlib::NOT) {
                res = !get_b(ps[0]);
            } else if (nm == smtlib::AND) {
                res = true;
                for (Term* p : ps) {
                    if (!get_b(p)) { res = false; break; }
                }
            } else if (nm == smtlib::OR) {
                res = false;
                for (Term* p : ps) {
                    if (get_b(p)) { res = true; break; }
                }
            } else if (nm == smtlib::XOR) {
                res = false;
                for (Term* p : ps) res ^= get_b(p);
            } else if (nm == smtlib::IMPLIES) {
                res = get_b(ps.back());
                for (size_t i = 0; i + 1 < ps.size(); ++i) {
                    if (!get_b(ps[i])) { res = true; break; }
                }
            } else if (nm == smtlib::ITE) {
                res = get_b(ps[0]) ? get_b(ps[1]) : get_b(ps[2]);
            } else if (nm == smtlib::EQUALS) {
                res = true;
                if (ps[0]->sort()->real_sort()->is_bool_sort()) {
                    const bool first = get_b(ps[0]);
                    for (size_t i = 1; i < ps.size(); ++i) {
                        if (get_b(ps[i]) != first) { res = false; break; }
                    }
                } else {
                    const McsatValue& first = get_a(ps[0]);
                    for (size_t i = 1; i < ps.size(); ++i) {
                        if (!(get_a(ps[i]) == first)) { res = false; break; }
                    }
                }
            } else if (nm == smtlib::DISTINCT) {
                if (ps.size() <= 1) {
                    res = true;
                } else if (ps[0]->sort()->real_sort()->is_bool_sort()) {
                    res = (ps.size() <= 2) && (get_b(ps[0]) != get_b(ps[1]));
                } else {
                    res = true;
                    for (size_t i = 0; i < ps.size() && res; ++i) {
                        const McsatValue& vi = get_a(ps[i]);
                        for (size_t j = i + 1; j < ps.size(); ++j) {
                            if (vi == get_a(ps[j])) { res = false; break; }
                        }
                    }
                }
            } else if (nm == smtlib::LT || nm == smtlib::LEQ || nm == smtlib::GT || nm == smtlib::GEQ) {
                res = true;
                for (size_t i = 0; i + 1 < ps.size(); ++i) {
                    const McsatValue& prev = get_a(ps[i]);
                    const McsatValue& cur = get_a(ps[i + 1]);
                    const int cmp = lp_value_cmp(&prev.lp_value(), &cur.lp_value());
                    bool holds = (nm == smtlib::LT)  ? (cmp < 0)
                               : (nm == smtlib::LEQ) ? (cmp <= 0)
                               : (nm == smtlib::GT)  ? (cmp > 0)
                                                     : (cmp >= 0);
                    if (!holds) { res = false; break; }
                }
            } else if (nm == smtlib::IS_INT) {
                res = get_a(ps[0]).is_integer();
            } else if (nm == smtlib::DIVISIBLE) {
                BigInt n(fn->indices()[0]);
                const McsatValue& v = get_a(ps[0]);
                if (!v.is_integer()) { ok = false; return; }
                BigInt av = v.to_bigint();
                res = n.is_zero() ? av.is_zero() : (av % n).is_zero();
            } else {
                ok = false;
                return;
            }
            cache.bool_memo.emplace(t, res);
        } else {
            McsatValue acc = McsatValue::from_int(0);
            if (nm == smtlib::PLUS) {
                acc = get_a(ps[0]);
                lp_value_t tmp;
                lp_value_construct_none(&tmp);
                for (size_t i = 1; i < ps.size(); ++i) {
                    lp_value_add(&tmp, &acc.lp_value(), &get_a(ps[i]).lp_value());
                    normalize_lp_value(tmp);
                    lp_value_swap(&acc.lp_value(), &tmp);
                }
                lp_value_destruct(&tmp);
            } else if (nm == smtlib::MINUS) {
                acc = get_a(ps[0]);
                lp_value_t tmp;
                lp_value_construct_none(&tmp);
                if (ps.size() == 1) {
                    normalize_lp_value(acc.lp_value());
                    lp_value_neg(&tmp, &acc.lp_value());
                    normalize_lp_value(tmp);
                    lp_value_swap(&acc.lp_value(), &tmp);
                } else {
                    for (size_t i = 1; i < ps.size(); ++i) {
                        lp_value_sub(&tmp, &acc.lp_value(), &get_a(ps[i]).lp_value());
                        normalize_lp_value(tmp);
                        lp_value_swap(&acc.lp_value(), &tmp);
                    }
                }
                lp_value_destruct(&tmp);
            } else if (nm == smtlib::MUL) {
                acc = get_a(ps[0]);
                lp_value_t tmp;
                lp_value_construct_none(&tmp);
                for (size_t i = 1; i < ps.size(); ++i) {
                    lp_value_mul(&tmp, &acc.lp_value(), &get_a(ps[i]).lp_value());
                    normalize_lp_value(tmp);
                    lp_value_swap(&acc.lp_value(), &tmp);
                }
                lp_value_destruct(&tmp);
            } else if (nm == smtlib::DIVIDE) {
                acc = get_a(ps[0]);
                lp_value_t tmp;
                lp_value_construct_none(&tmp);
                for (size_t i = 1; i < ps.size(); ++i) {
                    const McsatValue& v = get_a(ps[i]);
                    if (lp_value_sgn(&v.lp_value()) == 0) {
                        McsatValue found = McsatValue::from_int(0);
                        for (const auto& entry : rdiv_entries_) {
                            McsatValue qv;
                            if (solver_.get_value(entry.q_var, qv) && qv.is_lp()) {
                                McsatValue eb = eval_rp_in_model(entry.b);
                                if (lp_value_sgn(&eb.lp_value()) == 0) {
                                    McsatValue ea = eval_rp_in_model(entry.a);
                                    if (ea == acc) {
                                        found = std::move(qv);
                                        break;
                                    }
                                }
                            }
                        }
                        acc = std::move(found);
                    } else {
                        lp_value_div(&tmp, &acc.lp_value(), &v.lp_value());
                        normalize_lp_value(tmp);
                        lp_value_swap(&acc.lp_value(), &tmp);
                    }
                }
                lp_value_destruct(&tmp);
            } else if (nm == smtlib::DIV || nm == smtlib::MOD) {
                acc = get_a(ps[0]);
                for (size_t i = 1; i < ps.size(); ++i) {
                    const McsatValue& v = get_a(ps[i]);
                    if (!acc.is_integer() || !v.is_integer()) {
                        ok = false;
                        return;
                    }
                    BigInt a_z = acc.to_bigint();
                    BigInt b_z = v.to_bigint();
                    if (b_z.is_zero()) {
                        McsatValue found = McsatValue::from_int(0);
                        for (const auto& entry : idiv_entries_) {
                            McsatValue eb = eval_rp_in_model(entry.b);
                            McsatValue ea = eval_rp_in_model(entry.a);
                            if (eb.is_integer() && ea.is_integer() &&
                                eb.to_bigint().is_zero() && ea.to_bigint() == a_z) {
                                TermId tv = (nm == smtlib::DIV) ? entry.q_var : entry.r_var;
                                McsatValue qv;
                                if (solver_.get_value(tv, qv) && qv.is_lp()) {
                                    found = std::move(qv);
                                    break;
                                }
                            }
                        }
                        acc = std::move(found);
                    } else {
                        BigInt r = (nm == smtlib::DIV) ? BigInt::smt_div(a_z, b_z)
                                                       : BigInt::smt_mod(a_z, b_z);
                        acc = McsatValue::from_bigint(r);
                    }
                }
            } else if (nm == smtlib::ABS) {
                acc = get_a(ps[0]);
                if (lp_value_sgn(&acc.lp_value()) < 0) {
                    normalize_lp_value(acc.lp_value());
                    lp_value_t neg;
                    lp_value_construct_none(&neg);
                    lp_value_neg(&neg, &acc.lp_value());
                    normalize_lp_value(neg);
                    lp_value_swap(&acc.lp_value(), &neg);
                    lp_value_destruct(&neg);
                }
            } else if (nm == smtlib::TO_REAL) {
                acc = get_a(ps[0]);
            } else if (nm == smtlib::TO_INT) {
                acc = McsatValue::from_bigint(get_a(ps[0]).to_bigint());
            } else if (nm == smtlib::ITE) {
                acc = get_b(ps[0]) ? get_a(ps[1]) : get_a(ps[2]);
            } else {
                ok = false;
                return;
            }
            cache.arith_memo.emplace(t, std::move(acc));
        }
    }
}

bool HelixMcsatBridge::eval_bool_root(Term* t, EvalCache& cache, bool& ok) {
    Term* norm = normalize_helix_term(t);
    eval_dag_exact(norm, cache, ok);
    if (!ok) return false;
    auto it = cache.bool_memo.find(norm);
    if (it == cache.bool_memo.end()) { ok = false; return false; }
    return it->second;
}

McsatValue HelixMcsatBridge::eval_arith_root(Term* t, EvalCache& cache, bool& ok) {
    Term* norm = normalize_helix_term(t);
    eval_dag_exact(norm, cache, ok);
    if (!ok) return McsatValue::from_int(0);
    auto it = cache.arith_memo.find(norm);
    if (it == cache.arith_memo.end()) { ok = false; return McsatValue::from_int(0); }
    return it->second;
}

namespace {

bool parse_univariate_poly_rec(const Term* t,
                               const TermVariable*& var_out,
                               std::vector<Rational>& coeffs_out,
                               int depth) {
    if (!t || depth > 128) return false;
    while (t->is_annotated()) t = t->as_annot()->subterm();

    if (t->is_constant()) {
        if (!t->sort()->real_sort()->is_numeric_sort()) return false;
        coeffs_out = {t->as_const()->rational()};
        return true;
    }
    if (t->is_variable()) {
        const TermVariable* tv = t->as_var();
        if (!tv->sort()->real_sort()->is_numeric_sort()) return false;
        if (!var_out) var_out = tv;
        else if (var_out != tv) return false;
        coeffs_out = {Rational::zero(), Rational::one()};
        return true;
    }
    if (!t->is_application()) return false;

    const auto* app = t->as_app();
    const std::string_view nm = app->function()->name();
    auto ps = app->parameters();
    if (ps.empty()) return false;

    auto trim = [](std::vector<Rational>& c) {
        while (c.size() > 1 && c.back().is_zero()) c.pop_back();
    };
    auto add_into = [&](std::vector<Rational>& dst, const std::vector<Rational>& src, bool sub) {
        if (dst.size() < src.size()) dst.resize(src.size(), Rational::zero());
        for (size_t i = 0; i < src.size(); ++i) {
            dst[i] = sub ? dst[i].sub(src[i]) : dst[i].add(src[i]);
        }
        trim(dst);
    };

    if (nm == smtlib::TO_REAL && ps.size() == 1) {
        return parse_univariate_poly_rec(ps[0], var_out, coeffs_out, depth + 1);
    }
    if (nm == smtlib::PLUS) {
        if (!parse_univariate_poly_rec(ps[0], var_out, coeffs_out, depth + 1)) return false;
        for (size_t i = 1; i < ps.size(); ++i) {
            std::vector<Rational> rhs;
            if (!parse_univariate_poly_rec(ps[i], var_out, rhs, depth + 1)) return false;
            add_into(coeffs_out, rhs, false);
        }
        return true;
    }
    if (nm == smtlib::MINUS) {
        if (!parse_univariate_poly_rec(ps[0], var_out, coeffs_out, depth + 1)) return false;
        if (ps.size() == 1) {
            for (Rational& c : coeffs_out) c = c.negate();
            return true;
        }
        for (size_t i = 1; i < ps.size(); ++i) {
            std::vector<Rational> rhs;
            if (!parse_univariate_poly_rec(ps[i], var_out, rhs, depth + 1)) return false;
            add_into(coeffs_out, rhs, true);
        }
        return true;
    }
    if (nm == smtlib::MUL) {
        if (!parse_univariate_poly_rec(ps[0], var_out, coeffs_out, depth + 1)) return false;
        for (size_t i = 1; i < ps.size(); ++i) {
            std::vector<Rational> rhs;
            if (!parse_univariate_poly_rec(ps[i], var_out, rhs, depth + 1)) return false;
            if (coeffs_out.size() + rhs.size() > 66) return false;
            std::vector<Rational> prod(coeffs_out.size() + rhs.size() - 1, Rational::zero());
            for (size_t a = 0; a < coeffs_out.size(); ++a) {
                if (coeffs_out[a].is_zero()) continue;
                for (size_t b = 0; b < rhs.size(); ++b) {
                    if (rhs[b].is_zero()) continue;
                    prod[a + b] = prod[a + b].add(coeffs_out[a].mul(rhs[b]));
                }
            }
            trim(prod);
            coeffs_out = std::move(prod);
        }
        return true;
    }
    if (nm == smtlib::DIVIDE) {
        if (!parse_univariate_poly_rec(ps[0], var_out, coeffs_out, depth + 1)) return false;
        for (size_t i = 1; i < ps.size(); ++i) {
            std::vector<Rational> rhs;
            if (!parse_univariate_poly_rec(ps[i], var_out, rhs, depth + 1)) return false;
            trim(rhs);
            if (rhs.size() != 1 || rhs[0].is_zero()) return false;
            for (Rational& c : coeffs_out) c = c.div(rhs[0]);
        }
        return true;
    }
    return false;
}

Term* algebraic_to_helix_term_impl(Theory& th, const lp_algebraic_number_t& a) {
    // Copy a.f before isolating/comparing roots: LibPoly's lp_algebraic_number_cmp may
    // refine `a` in place (replacing and freeing the old a.f), which would dangle a raw alias.
    lp_upolynomial_t* f = lp_upolynomial_construct_copy(a.f);
    const size_t deg = lp_upolynomial_degree(f);
    assert(deg >= 1);

    // Find 1-based root index of `a` among all real roots of `f`.
    std::vector<lp_algebraic_number_t> roots(deg);
    size_t nroots = 0;
    lp_upolynomial_roots_isolate(f, roots.data(), &nroots);
    size_t root_idx_1based = 1;
    for (size_t i = 0; i < nroots; ++i) {
        if (lp_algebraic_number_cmp(&roots[i], &a) == 0) {
            root_idx_1based = i + 1;
        }
        lp_algebraic_number_destruct(&roots[i]);
    }

    // Unpack integer coefficients c_0 + c_1*x + ... + c_d*x^d from the preserved polynomial `f`.
    std::vector<lp_integer_t> coeffs(deg + 1);
    for (size_t i = 0; i <= deg; ++i) lp_integer_construct(&coeffs[i]);
    lp_upolynomial_unpack(f, coeffs.data());
    lp_upolynomial_delete(f);

    Sort* real_sort = th.real_sort();
    Sort* idx_sort = th.int_sort() ? th.int_sort() : real_sort;
    Term* x_var = th.create_term_variable("x", real_sort);
    Sort* r2[2] = {real_sort, real_sort};
    FunctionSymbol* mul_fn = th.get_function(smtlib::MUL, r2);
    FunctionSymbol* add_fn = th.get_function(smtlib::PLUS, r2);

    std::vector<Term*> sum_terms;
    for (size_t d = deg + 1; d-- > 0;) {
        BigInt c = lp_integer_to_bigint(coeffs[d]);
        if (c.is_zero()) continue;
        Term* c_term = th.constant(Rational::value_of(c), real_sort);
        if (d == 0) {
            sum_terms.push_back(c_term);
        } else {
            Term* acc = x_var;
            for (size_t k = 1; k < d; ++k) {
                acc = th.term(mul_fn, acc, x_var);
            }
            if (!c.is_one()) {
                acc = th.term(mul_fn, c_term, acc);
            }
            sum_terms.push_back(acc);
        }
    }
    for (size_t i = 0; i <= deg; ++i) lp_integer_destruct(&coeffs[i]);

    Term* poly_term = nullptr;
    if (sum_terms.empty()) {
        poly_term = th.constant(Rational::zero(), real_sort);
    } else {
        poly_term = sum_terms[0];
        for (size_t i = 1; i < sum_terms.size(); ++i) {
            poly_term = th.term(add_fn, poly_term, sum_terms[i]);
        }
    }

    Sort* ro_args[2] = {real_sort, idx_sort};
    FunctionSymbol* root_obj_fn = th.get_or_create_instantiated_fun(
        "root-obj", {}, ro_args, real_sort,
        FunctionSymbol::INTERNAL | FunctionSymbol::UNINTERPRETEDINTERNAL);
    Term* idx_term = th.numeral(static_cast<int64_t>(root_idx_1based), idx_sort);
    return th.term(root_obj_fn, poly_term, idx_term);
}

} // namespace

bool is_root_obj_term(const Term* t) noexcept {
    if (!t) return false;
    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (!t->is_application()) return false;
    const auto* app = t->as_app();
    FunctionSymbol* fn = app->function();
    return fn->is_uninterpreted_internal() && fn->name() == "root-obj" &&
           app->num_params() == 2 && t->sort()->real_sort()->is_real_sort();
}

bool root_obj_to_mcsat_value(const Term* t, McsatValue& out) {
    if (!is_root_obj_term(t)) return false;
    while (t->is_annotated()) t = t->as_annot()->subterm();
    const auto* app = t->as_app();
    const Term* poly_term = app->param(0);
    const Term* idx_term = app->param(1);
    while (idx_term->is_annotated()) idx_term = idx_term->as_annot()->subterm();
    if (!idx_term->is_constant() || !idx_term->sort()->real_sort()->is_numeric_sort()) return false;
    const Rational idx_r = idx_term->as_const()->rational();
    if (!idx_r.is_integral() || idx_r.numerator() <= BigInt::zero()) return false;
    if (!idx_r.numerator().fits_i64()) return false;
    const size_t idx_1based = static_cast<size_t>(idx_r.numerator().to_i64());

    const TermVariable* var = nullptr;
    std::vector<Rational> qcoeffs;
    if (!parse_univariate_poly_rec(poly_term, var, qcoeffs, 0)) return false;
    while (qcoeffs.size() > 1 && qcoeffs.back().is_zero()) qcoeffs.pop_back();
    if (qcoeffs.size() < 2) return false;
    const size_t deg = qcoeffs.size() - 1;

    BigInt lcm_den(1);
    for (const Rational& c : qcoeffs) {
        const BigInt d = c.denominator();
        if (!d.is_one()) {
            lcm_den = (lcm_den / BigInt::gcd(lcm_den, d)) * d;
        }
    }

    std::vector<lp_integer_t> zcoeffs(deg + 1);
    for (size_t i = 0; i <= deg; ++i) {
        BigInt ci = qcoeffs[i].numerator() * (lcm_den / qcoeffs[i].denominator());
        bigint_to_lp_integer(ci, zcoeffs[i]);
    }
    lp_upolynomial_t* f = lp_upolynomial_construct(lp_Z, deg, zcoeffs.data());
    for (size_t i = 0; i <= deg; ++i) lp_integer_destruct(&zcoeffs[i]);
    if (!f) return false;
    lp_upolynomial_make_primitive_Z(f);

    std::vector<lp_algebraic_number_t> roots(deg);
    size_t nroots = 0;
    lp_upolynomial_roots_isolate(f, roots.data(), &nroots);
    lp_upolynomial_delete(f);

    bool ok = false;
    if (idx_1based >= 1 && idx_1based <= nroots) {
        lp_value_t lv;
        lp_value_construct(&lv, LP_VALUE_ALGEBRAIC, &roots[idx_1based - 1]);
        out = McsatValue::from_lp(lv);
        lp_value_destruct(&lv);
        ok = true;
    }
    for (size_t i = 0; i < nroots; ++i) {
        lp_algebraic_number_destruct(&roots[i]);
    }
    return ok;
}

Term* mcsat_value_to_helix_term(Theory& th, const McsatValue& v, Sort* sort) {
    Sort* rs = sort->real_sort();
    if (rs->is_bool_sort()) {
        return v.bool_value() ? th.true_term() : th.false_term();
    }
    if (v.is_rational()) {
        return th.constant(v.to_rational(), rs);
    }
    if (v.is_lp() && v.lp_value().type == LP_VALUE_ALGEBRAIC) {
        return algebraic_to_helix_term_impl(th, v.lp_value().value.a);
    }
    return th.constant(Rational::zero(), rs);
}

Term* HelixMcsatBridge::algebraic_to_helix_term(const lp_algebraic_number_t& a) {
    return algebraic_to_helix_term_impl(th_, a);
}

Term* HelixMcsatBridge::mcsat_value_to_helix_term(const McsatValue& v, Sort* sort) {
    return helix::mcsat::mcsat_value_to_helix_term(th_, v, sort);
}

namespace {

template <typename Th, typename S>
Term* try_default_fp_or_rm(Th& th, S* rs) {
    if constexpr (requires(Th& t, S* s) {
                      s->is_fp_sort();
                      t.fp_pos_zero(s->fp_exp_width(), s->fp_sig_width());
                  }) {
        if (rs->is_fp_sort()) return th.fp_pos_zero(rs->fp_exp_width(), rs->fp_sig_width());
    }
    if constexpr (requires(S* s) { s->is_rm_sort(); }) {
        if (rs->is_rm_sort()) {
            if (FunctionSymbol* rne = th.get_function("RNE", {})) return th.term(rne);
        }
    }
    return nullptr;
}

Term* default_term_for_sort_rec(Theory& th, Sort* sort, std::unordered_set<Sort*>& visiting) {
    Sort* rs = sort->real_sort();
    if (rs->is_bool_sort()) return th.false_term();
    if (rs->is_int_sort()) return th.numeral(0, rs);
    if (rs->is_real_sort()) return th.constant(Rational::zero(), rs);
    if (rs->is_bitvec_sort()) return th.bitvec_const(BigInt(0), rs->bitvec_width());
    if (Term* fp_def = try_default_fp_or_rm(th, rs)) return fp_def;
    if (rs->is_finite_field_sort()) return th.ff_const(BigInt(0), rs->ff_order());
    if (rs->is_array_sort()) {
        if (visiting.size() >= 16 || !visiting.insert(rs).second) {
            return th.term(th.get_or_create_model_value("@0", rs));
        }
        Term* elem = default_term_for_sort_rec(th, rs->args()[1], visiting);
        visiting.erase(rs);
        return th.term(th.get_const_array_fun(rs), elem);
    }
    if (rs->is_datatype_sort()) {
        if (visiting.size() >= 16 || !visiting.insert(rs).second) {
            return th.term(th.get_or_create_model_value("@0", rs));
        }
        const auto& ctors = rs->symbol()->dt_constructors();
        for (const auto& dc : ctors) {
            if (dc.selector_sorts.empty()) {
                visiting.erase(rs);
                return th.term(th.get_function_with_result(dc.name, {}, rs, {}));
            }
        }
        for (const auto& dc : ctors) {
            bool hits_cycle = false;
            for (Sort* s : dc.selector_sorts) {
                Sort* ms = s->map_sort(rs->args())->real_sort();
                if (visiting.count(ms)) { hits_cycle = true; break; }
            }
            if (!hits_cycle) {
                std::vector<Term*> args;
                std::vector<Sort*> ss;
                args.reserve(dc.selector_sorts.size());
                ss.reserve(dc.selector_sorts.size());
                for (Sort* s : dc.selector_sorts) {
                    Sort* ms = s->map_sort(rs->args())->real_sort();
                    ss.push_back(ms);
                    args.push_back(default_term_for_sort_rec(th, ms, visiting));
                }
                visiting.erase(rs);
                return th.term(th.get_function_with_result(dc.name, {}, rs, ss), args);
            }
        }
        visiting.erase(rs);
        return th.term(th.get_or_create_model_value("@0", rs));
    }
    return th.term(th.get_or_create_model_value("@0", rs));
}

} // namespace

Term* HelixMcsatBridge::evaluate(Term* t) {
    if (!t) return nullptr;
    Sort* rs = t->sort()->real_sort();
    if (!is_supported_arith_or_bool_sort(rs)) {
        std::unordered_set<Sort*> visiting;
        return default_term_for_sort_rec(th_, rs, visiting);
    }
    EvalCache cache;
    cache.use_poly_cmp = model_has_algebraic();
    bool ok = true;
    if (rs->is_bool_sort()) {
        bool b = eval_bool_root(t, cache, ok);
        return b ? th_.true_term() : th_.false_term();
    }
    McsatValue v = eval_arith_root(t, cache, ok);
    return mcsat_value_to_helix_term(v, rs);
}

bool HelixMcsatBridge::check_assertions(std::span<Term* const> assertions, std::string& out_error) {
    EvalCache cache;
    cache.use_poly_cmp = model_has_algebraic();
    for (size_t i = 0; i < assertions.size(); ++i) {
        bool ok = true;
        bool val = eval_bool_root(assertions[i], cache, ok);
        if (!ok || !val) {
            out_error = "MCSAT model check failed on assertion #" + std::to_string(i) + ": " +
                        print_term::format_term(assertions[i], false);
            return false;
        }
    }
    return true;
}

std::string HelixMcsatBridge::format_model() {
    std::ostringstream os;
    os << "(\n";
    for (FunctionSymbol* fn : th_.all_declared_funs_order()) {
        if (!fn->is_uninterpreted() || fn->is_defined() || fn->num_params() != 0 ||
            fn->is_constructor() || fn->is_selector() || fn->is_tester()) continue;
        Term* ft = th_.term(fn);
        Term* val = evaluate(ft);
        if (val) {
            os << "  (define-fun " << print_term::quote_identifier(fn->name()) << " () "
               << fn->return_sort()->to_string() << " "
               << print_term::format_term(val, false) << ")\n";
        }
    }
    os << ")";
    return os.str();
}

} // namespace helix::mcsat
