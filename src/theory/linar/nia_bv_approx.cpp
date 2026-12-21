#include "theory/linar/nia_bv_approx.hpp"

#include "logic/bigint.hpp"
#include "logic/logics.hpp"
#include "logic/rational.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "theory/bv/bv_theory.hpp"

#include <algorithm>
#include <array>
#include <chrono>
#include <functional>
#include <sstream>
#include <unordered_set>

namespace helix::nia {

namespace {

constexpr size_t kMaxVars = 256;
constexpr size_t kMaxNodes = 4096;
constexpr uint32_t kMaxEvalWidth = 64;

struct BudgetedTermReq final : TerminationRequest {
    TerminationRequest* parent = nullptr;
    std::chrono::steady_clock::time_point deadline{};

    bool is_termination_requested() const override {
        if (parent && parent->is_termination_requested()) return true;
        return std::chrono::steady_clock::now() >= deadline;
    }
};

Term* strip_annots(Term* t) noexcept {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

bool is_uninterp_const(const Term* t) noexcept {
    return t && t->is_application() && t->as_app()->num_params() == 0 &&
           t->as_app()->function()->is_uninterpreted();
}

bool is_int_const(const Term* t) noexcept {
    return t && t->is_constant() && t->sort()->real_sort()->is_int_sort() &&
           t->as_const()->rational().is_integral();
}

bool fits_signed_bits(const BigInt& v, uint32_t width) noexcept {
    if (width == 0 || width > kMaxEvalWidth) return false;
    BigInt hi = BigInt::pow2(width - 1) - BigInt(1);
    BigInt lo = -BigInt::pow2(width - 1);
    return v >= lo && v <= hi;
}

bool is_supported_int_op(std::string_view fn) noexcept {
    return fn == smtlib::PLUS || fn == smtlib::MINUS || fn == smtlib::MUL ||
           fn == smtlib::ABS || fn == smtlib::ITE;
}

bool is_supported_bool_op(std::string_view fn) noexcept {
    return fn == smtlib::NOT || fn == smtlib::AND || fn == smtlib::OR ||
           fn == smtlib::XOR || fn == smtlib::IMPLIES || fn == smtlib::ITE ||
           fn == smtlib::EQUALS || fn == smtlib::DISTINCT ||
           fn == smtlib::LT || fn == smtlib::LEQ ||
           fn == smtlib::GT || fn == smtlib::GEQ;
}

struct FormulaInfo {
    bool supported = false;
    bool has_nonlinear_mul = false;
    std::vector<Term*> int_vars;
    std::vector<Term*> bool_vars;
    BigInt max_abs_const{0};
    std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq> var_lo;
    std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq> var_hi;
};

void tighten_lo(std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq>& m, Term* v, const BigInt& b) {
    auto [it, ins] = m.emplace(v, b);
    if (!ins && b > it->second) it->second = b;
}

void tighten_hi(std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq>& m, Term* v, const BigInt& b) {
    auto [it, ins] = m.emplace(v, b);
    if (!ins && b < it->second) it->second = b;
}

void collect_top_bounds(Term* t, FormulaInfo& info) {
    t = strip_annots(t);
    if (!t || !t->is_application()) return;
    auto* app = t->as_app();
    std::string_view fn = app->function()->name();
    auto ps = app->parameters();
    if (fn == smtlib::AND) {
        for (Term* p : ps) collect_top_bounds(p, info);
        return;
    }
    if (ps.size() != 2) return;
    Term* l = strip_annots(ps[0]);
    Term* r = strip_annots(ps[1]);
    if (is_uninterp_const(l) && l->sort()->real_sort()->is_int_sort() && is_int_const(r)) {
        BigInt k = r->as_const()->rational().numerator();
        if (fn == smtlib::GEQ) tighten_lo(info.var_lo, l, k);
        else if (fn == smtlib::GT) tighten_lo(info.var_lo, l, k + BigInt(1));
        else if (fn == smtlib::LEQ) tighten_hi(info.var_hi, l, k);
        else if (fn == smtlib::LT) tighten_hi(info.var_hi, l, k - BigInt(1));
        else if (fn == smtlib::EQUALS) { tighten_lo(info.var_lo, l, k); tighten_hi(info.var_hi, l, k); }
    } else if (is_int_const(l) && is_uninterp_const(r) && r->sort()->real_sort()->is_int_sort()) {
        BigInt k = l->as_const()->rational().numerator();
        if (fn == smtlib::LEQ) tighten_lo(info.var_lo, r, k);
        else if (fn == smtlib::LT) tighten_lo(info.var_lo, r, k + BigInt(1));
        else if (fn == smtlib::GEQ) tighten_hi(info.var_hi, r, k);
        else if (fn == smtlib::GT) tighten_hi(info.var_hi, r, k - BigInt(1));
        else if (fn == smtlib::EQUALS) { tighten_lo(info.var_lo, r, k); tighten_hi(info.var_hi, r, k); }
    }
}

FormulaInfo analyze_formulas(const Theory& th,
                             std::span<Term* const> assertions,
                             std::span<Term* const> assumptions) {
    FormulaInfo info;
    if (assertions.empty() && assumptions.empty()) return info;

    std::unordered_set<const Term*> visited;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_int_vars;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_bool_vars;
    std::vector<Term*> stk;
    stk.reserve(assertions.size() + assumptions.size());
    for (Term* t : assertions) stk.push_back(t);
    for (Term* t : assumptions) stk.push_back(t);

    while (!stk.empty()) {
        Term* t = stk.back();
        stk.pop_back();
        if (!t || !visited.insert(t).second) continue;
        if (visited.size() > kMaxNodes) return info;

        Sort* rs = t->sort()->real_sort();
        if (!rs->is_bool_sort() && !rs->is_int_sort()) return info;

        if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_variable()) {
            continue;
        } else if (t->is_constant()) {
            if (!rs->is_int_sort() || !t->as_const()->rational().is_integral()) return info;
            BigInt av = t->as_const()->rational().numerator().abs();
            if (av > info.max_abs_const) info.max_abs_const = av;
            if (!fits_signed_bits(t->as_const()->rational().numerator(), kMaxEvalWidth)) return info;
        } else if (t->is_application()) {
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            if (fn->is_defined()) return info;
            if (app->num_params() == 0) {
                if (t == th.true_term() || t == th.false_term()) continue;
                if (!fn->is_uninterpreted()) return info;
                if (rs->is_int_sort()) {
                    if (seen_int_vars.insert(t).second) {
                        info.int_vars.push_back(t);
                    }
                } else {
                    if (seen_bool_vars.insert(t).second) {
                        info.bool_vars.push_back(t);
                    }
                }
                if (seen_int_vars.size() + seen_bool_vars.size() > kMaxVars) return info;
                continue;
            }
            if (fn->is_uninterpreted()) return info;
            std::string_view nm = fn->name();
            if (rs->is_int_sort()) {
                if (!is_supported_int_op(nm)) return info;
                if (nm == smtlib::MUL) {
                    int non_const = 0;
                    for (Term* p : app->parameters()) {
                        Term* sp = strip_annots(p);
                        if (!is_int_const(sp)) ++non_const;
                    }
                    if (non_const >= 2) info.has_nonlinear_mul = true;
                }
            } else {
                if (!is_supported_bool_op(nm)) return info;
                if (nm == smtlib::DISTINCT && app->num_params() > 16) return info;
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        } else {
            return info;
        }
    }

    if (!info.has_nonlinear_mul) return info;
    std::sort(info.int_vars.begin(), info.int_vars.end(), [](Term* a, Term* b) { return a->id() < b->id(); });
    std::sort(info.bool_vars.begin(), info.bool_vars.end(), [](Term* a, Term* b) { return a->id() < b->id(); });
    for (Term* t : assertions) collect_top_bounds(t, info);
    for (Term* t : assumptions) collect_top_bounds(t, info);
    info.supported = true;
    return info;
}

BigInt decode_unsigned_bv(Term* val) {
    return val->as_const()->as_bigint();
}

BigInt decode_signed_bv(const BigInt& u, uint32_t width) {
    if (width == 0) return BigInt(0);
    BigInt half = BigInt::pow2(width - 1);
    if (u >= half) return u - BigInt::pow2(width);
    return u;
}

uint32_t min_signed_width(const BigInt& v) {
    uint32_t w = 2;
    while (w <= kMaxEvalWidth) {
        if (fits_signed_bits(v, w)) return w;
        ++w;
    }
    return kMaxEvalWidth + 1;
}

struct VarEncoding {
    enum class Mode : uint8_t { CenteredSigned, LowerShifted, UpperShifted };
    Mode mode = Mode::CenteredSigned;
    BigInt anchor{0};
    Term* bv_raw = nullptr;
};

} // namespace

NiaBvApproxSolver::NiaBvApproxSolver(Theory& th, LogProxy& logger, TerminationRequest* term_req)
    : th_(th), logger_(logger), term_req_(term_req) {}

bool NiaBvApproxSolver::can_handle(const Theory& th,
                                   std::span<Term* const> assertions,
                                   std::span<Term* const> assumptions) {
    if (!th.has_logic()) return false;
    std::string_view lname = th.logic().name();
    if (lname != "QF_NIA" && lname != "ALL") return false;
    return analyze_formulas(th, assertions, assumptions).supported;
}

void NiaBvApproxSolver::reset() {
    int_model_.clear();
    bool_model_.clear();
}

NiaBvResult NiaBvApproxSolver::solve(std::span<Term* const> assertions,
                                     std::string_view sat_backend,
                                     int64_t total_budget_ms) {
    reset();
    if (total_budget_ms <= 0) return NiaBvResult::UNKNOWN;

    std::vector<Term*> expanded;
    expanded.reserve(assertions.size());
    for (Term* a : assertions) {
        expanded.push_back(th_.has_defined_funs() ? expand_definitions(th_, a) : a);
    }

    FormulaInfo info = analyze_formulas(th_, expanded, {});
    if (!info.supported) return NiaBvResult::UNKNOWN;

    struct Tier {
        uint32_t var_bits;
        uint32_t min_eval_bits;
        int64_t budget_ms;
    };
    static constexpr std::array<Tier, 4> kTiers = {{
        {2, 16, 40},
        {4, 20, 60},
        {6, 28, 75},
        {8, 32, 75},
    }};

    const auto global_deadline =
        std::chrono::steady_clock::now() + std::chrono::milliseconds(total_budget_ms);

    uint32_t const_width = min_signed_width(info.max_abs_const);
    if (const_width > kMaxEvalWidth) return NiaBvResult::UNKNOWN;

    for (const Tier& tier : kTiers) {
        auto now = std::chrono::steady_clock::now();
        if (now >= global_deadline) break;
        if (term_req_ && term_req_->is_termination_requested()) break;

        uint32_t eval_w = std::max(tier.min_eval_bits, const_width + 2);
        eval_w = std::max(eval_w, tier.var_bits + 4);

        // Compute anchor modes and ensure shifted endpoints fit in signed eval_w bits.
        bool tier_ok = true;
        BigInt span = BigInt::pow2(tier.var_bits) - BigInt(1);
        std::unordered_map<Term*, VarEncoding, TermPtrHash, TermPtrEq> enc_info;
        for (Term* v : info.int_vars) {
            VarEncoding ve;
            auto lit = info.var_lo.find(v);
            auto hit = info.var_hi.find(v);
            if (lit != info.var_lo.end() && hit != info.var_hi.end() && lit->second > hit->second) {
                return NiaBvResult::UNKNOWN; // trivially UNSAT; let main solver prove it
            }
            if (lit != info.var_lo.end()) {
                ve.mode = VarEncoding::Mode::LowerShifted;
                ve.anchor = lit->second;
                eval_w = std::max(eval_w, min_signed_width(ve.anchor) + 1);
                eval_w = std::max(eval_w, min_signed_width(ve.anchor + span) + 1);
            } else if (hit != info.var_hi.end()) {
                ve.mode = VarEncoding::Mode::UpperShifted;
                ve.anchor = hit->second;
                eval_w = std::max(eval_w, min_signed_width(ve.anchor) + 1);
                eval_w = std::max(eval_w, min_signed_width(ve.anchor - span) + 1);
            } else {
                ve.mode = VarEncoding::Mode::CenteredSigned;
            }
            if (eval_w > kMaxEvalWidth) { tier_ok = false; break; }
            enc_info.emplace(v, ve);
        }
        if (!tier_ok) continue;

        auto tier_deadline = now + std::chrono::milliseconds(tier.budget_ms);
        if (tier_deadline > global_deadline) tier_deadline = global_deadline;
        BudgetedTermReq breq;
        breq.parent = term_req_;
        breq.deadline = tier_deadline;

        Theory bv_th(Logics::value_of("QF_BV"));
        Sort* bv_var_sort = bv_th.get_bitvec_sort(tier.var_bits);
        Sort* bv_eval_sort = bv_th.get_bitvec_sort(eval_w);
        Sort* s1[1] = {bv_eval_sort};
        Sort* s2[2] = {bv_eval_sort, bv_eval_sort};
        FunctionSymbol* bvadd_f = bv_th.get_function(smtlib::BVADD, s2);
        FunctionSymbol* bvsub_f = bv_th.get_function(smtlib::BVSUB, s2);
        FunctionSymbol* bvmul_f = bv_th.get_function(smtlib::BVMUL, s2);
        FunctionSymbol* bvsaddo_f = bv_th.get_function(smtlib::BVSADDO, s2);
        FunctionSymbol* bvssubo_f = bv_th.get_function(smtlib::BVSSUBO, s2);
        FunctionSymbol* bvsmulo_f = bv_th.get_function(smtlib::BVSMULO, s2);
        FunctionSymbol* bvslt_f = bv_th.get_function(smtlib::BVSLT, s2);
        FunctionSymbol* bvsle_f = bv_th.get_function(smtlib::BVSLE, s2);
        FunctionSymbol* bvsgt_f = bv_th.get_function(smtlib::BVSGT, s2);
        FunctionSymbol* bvsge_f = bv_th.get_function(smtlib::BVSGE, s2);
        Term* bv_zero = bv_th.bitvec_const(BigInt(0), eval_w);
        std::string ext_idx_str = std::to_string(eval_w - tier.var_bits);
        std::string_view ext_idx[1] = {ext_idx_str};

        std::vector<Term*> bv_asserts;
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> int_var_expr;
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> bool_var_expr;

        uint32_t vctr = 0;
        for (Term* v : info.int_vars) {
            Term* raw = bv_th.term(bv_th.declare_fun("nia_i" + std::to_string(vctr++), {}, bv_var_sort));
            auto& ve = enc_info.at(v);
            ve.bv_raw = raw;
            if (ve.mode == VarEncoding::Mode::LowerShifted) {
                Term* ext = bv_th.term(smtlib::ZERO_EXTEND, ext_idx, nullptr, std::array<Term*, 1>{raw});
                Term* expr = ve.anchor.is_zero() ? ext : bv_th.term(bvadd_f, bv_th.bitvec_const(ve.anchor, eval_w), ext);
                int_var_expr.emplace(v, expr);
            } else if (ve.mode == VarEncoding::Mode::UpperShifted) {
                Term* ext = bv_th.term(smtlib::ZERO_EXTEND, ext_idx, nullptr, std::array<Term*, 1>{raw});
                Term* expr = bv_th.term(bvsub_f, bv_th.bitvec_const(ve.anchor, eval_w), ext);
                int_var_expr.emplace(v, expr);
            } else {
                Term* ext = bv_th.term(smtlib::SIGN_EXTEND, ext_idx, nullptr, std::array<Term*, 1>{raw});
                int_var_expr.emplace(v, ext);
            }
        }
        uint32_t bctr = 0;
        for (Term* v : info.bool_vars) {
            Term* bv = bv_th.term(bv_th.declare_fun("nia_b" + std::to_string(bctr++), {}, bv_th.bool_sort()));
            bool_var_expr.emplace(v, bv);
        }

        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> int_cache;
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> bool_cache;
        bool enc_ok = true;

        auto checked_add = [&](Term* a, Term* b) -> Term* {
            bv_asserts.push_back(bv_th.mk_not(bv_th.term(bvsaddo_f, a, b)));
            return bv_th.term(bvadd_f, a, b);
        };
        auto checked_sub = [&](Term* a, Term* b) -> Term* {
            bv_asserts.push_back(bv_th.mk_not(bv_th.term(bvssubo_f, a, b)));
            return bv_th.term(bvsub_f, a, b);
        };
        auto checked_mul = [&](Term* a, Term* b) -> Term* {
            bv_asserts.push_back(bv_th.mk_not(bv_th.term(bvsmulo_f, a, b)));
            return bv_th.term(bvmul_f, a, b);
        };
        (void)s1;

        std::function<Term*(Term*, const EvalLetEnv&)> enc_bool;
        std::function<Term*(Term*, const EvalLetEnv&)> enc_int = [&](Term* t, const EvalLetEnv& env) -> Term* {
            t = strip_annots(t);
            if (!t || !enc_ok) return nullptr;
            if (env.empty()) {
                if (auto it = int_cache.find(t); it != int_cache.end()) return it->second;
            }
            Term* res = nullptr;
            if (t->is_variable()) {
                auto it = env.find(t->as_var());
                if (it == env.end()) { enc_ok = false; return nullptr; }
                return it->second;
            }
            if (t->is_constant()) {
                BigInt v = t->as_const()->rational().numerator();
                if (!fits_signed_bits(v, eval_w)) { enc_ok = false; return nullptr; }
                res = bv_th.bitvec_const(v, eval_w);
            } else if (t->is_let()) {
                auto* lt = t->as_let();
                EvalLetEnv next = env;
                auto vars = lt->variables();
                auto vals = lt->values();
                for (size_t i = 0; i < vars.size(); ++i) {
                    Term* ev = vals[i]->sort()->real_sort()->is_bool_sort()
                                   ? enc_bool(vals[i], env)
                                   : enc_int(vals[i], env);
                    if (!ev) { enc_ok = false; return nullptr; }
                    next[vars[i]] = ev;
                }
                return enc_int(lt->subterm(), next);
            } else if (t->is_application()) {
                auto* app = t->as_app();
                if (app->num_params() == 0) {
                    auto it = int_var_expr.find(t);
                    if (it == int_var_expr.end()) { enc_ok = false; return nullptr; }
                    return it->second;
                }
                std::string_view nm = app->function()->name();
                auto ps = app->parameters();
                if (nm == smtlib::PLUS) {
                    res = enc_int(ps[0], env);
                    for (size_t i = 1; i < ps.size() && res; ++i) {
                        Term* r = enc_int(ps[i], env);
                        if (!r) { enc_ok = false; return nullptr; }
                        res = checked_add(res, r);
                    }
                } else if (nm == smtlib::MINUS) {
                    Term* first = enc_int(ps[0], env);
                    if (!first) { enc_ok = false; return nullptr; }
                    if (ps.size() == 1) {
                        res = checked_sub(bv_zero, first);
                    } else {
                        res = first;
                        for (size_t i = 1; i < ps.size() && res; ++i) {
                            Term* r = enc_int(ps[i], env);
                            if (!r) { enc_ok = false; return nullptr; }
                            res = checked_sub(res, r);
                        }
                    }
                } else if (nm == smtlib::MUL) {
                    res = enc_int(ps[0], env);
                    for (size_t i = 1; i < ps.size() && res; ++i) {
                        Term* r = enc_int(ps[i], env);
                        if (!r) { enc_ok = false; return nullptr; }
                        res = checked_mul(res, r);
                    }
                } else if (nm == smtlib::ABS && ps.size() == 1) {
                    Term* a = enc_int(ps[0], env);
                    if (!a) { enc_ok = false; return nullptr; }
                    Term* neg = checked_sub(bv_zero, a);
                    res = bv_th.mk_ite(bv_th.term(bvslt_f, a, bv_zero), neg, a);
                } else if (nm == smtlib::ITE && ps.size() == 3) {
                    Term* c = enc_bool(ps[0], env);
                    Term* a = enc_int(ps[1], env);
                    Term* b = enc_int(ps[2], env);
                    if (!c || !a || !b) { enc_ok = false; return nullptr; }
                    res = bv_th.mk_ite(c, a, b);
                } else {
                    enc_ok = false;
                    return nullptr;
                }
            }
            if (res && env.empty()) int_cache.emplace(t, res);
            return res;
        };

        enc_bool = [&](Term* t, const EvalLetEnv& env) -> Term* {
            t = strip_annots(t);
            if (!t || !enc_ok) return nullptr;
            if (t == th_.true_term()) return bv_th.true_term();
            if (t == th_.false_term()) return bv_th.false_term();
            if (env.empty()) {
                if (auto it = bool_cache.find(t); it != bool_cache.end()) return it->second;
            }
            Term* res = nullptr;
            if (t->is_variable()) {
                auto it = env.find(t->as_var());
                if (it == env.end()) { enc_ok = false; return nullptr; }
                return it->second;
            }
            if (t->is_let()) {
                auto* lt = t->as_let();
                EvalLetEnv next = env;
                auto vars = lt->variables();
                auto vals = lt->values();
                for (size_t i = 0; i < vars.size(); ++i) {
                    Term* ev = vals[i]->sort()->real_sort()->is_bool_sort()
                                   ? enc_bool(vals[i], env)
                                   : enc_int(vals[i], env);
                    if (!ev) { enc_ok = false; return nullptr; }
                    next[vars[i]] = ev;
                }
                return enc_bool(lt->subterm(), next);
            }
            if (t->is_application()) {
                auto* app = t->as_app();
                if (app->num_params() == 0) {
                    auto it = bool_var_expr.find(t);
                    if (it == bool_var_expr.end()) { enc_ok = false; return nullptr; }
                    return it->second;
                }
                std::string_view nm = app->function()->name();
                auto ps = app->parameters();
                if (nm == smtlib::NOT && ps.size() == 1) {
                    Term* a = enc_bool(ps[0], env);
                    if (!a) { enc_ok = false; return nullptr; }
                    res = bv_th.mk_not(a);
                } else if (nm == smtlib::AND || nm == smtlib::OR || nm == smtlib::XOR || nm == smtlib::IMPLIES) {
                    std::vector<Term*> args;
                    args.reserve(ps.size());
                    for (Term* p : ps) {
                        Term* a = enc_bool(p, env);
                        if (!a) { enc_ok = false; return nullptr; }
                        args.push_back(a);
                    }
                    if (nm == smtlib::AND) res = bv_th.mk_and(args);
                    else if (nm == smtlib::OR) res = bv_th.mk_or(args);
                    else if (nm == smtlib::XOR) {
                        res = args[0];
                        for (size_t i = 1; i < args.size(); ++i) res = bv_th.mk_xor(res, args[i]);
                    } else {
                        res = args.back();
                        for (size_t i = args.size() - 1; i > 0; --i) res = bv_th.mk_implies(args[i - 1], res);
                    }
                } else if (nm == smtlib::ITE && ps.size() == 3) {
                    Term* c = enc_bool(ps[0], env);
                    Term* a = enc_bool(ps[1], env);
                    Term* b = enc_bool(ps[2], env);
                    if (!c || !a || !b) { enc_ok = false; return nullptr; }
                    res = bv_th.mk_ite(c, a, b);
                } else if (nm == smtlib::EQUALS && ps.size() >= 2) {
                    bool is_b = ps[0]->sort()->real_sort()->is_bool_sort();
                    std::vector<Term*> args;
                    args.reserve(ps.size());
                    for (Term* p : ps) {
                        Term* a = is_b ? enc_bool(p, env) : enc_int(p, env);
                        if (!a) { enc_ok = false; return nullptr; }
                        args.push_back(a);
                    }
                    std::vector<Term*> eqs;
                    for (size_t i = 0; i + 1 < args.size(); ++i) eqs.push_back(bv_th.mk_eq(args[i], args[i + 1]));
                    res = (eqs.size() == 1) ? eqs[0] : bv_th.mk_and(eqs);
                } else if (nm == smtlib::DISTINCT && ps.size() >= 2) {
                    bool is_b = ps[0]->sort()->real_sort()->is_bool_sort();
                    std::vector<Term*> args;
                    args.reserve(ps.size());
                    for (Term* p : ps) {
                        Term* a = is_b ? enc_bool(p, env) : enc_int(p, env);
                        if (!a) { enc_ok = false; return nullptr; }
                        args.push_back(a);
                    }
                    std::vector<Term*> neqs;
                    for (size_t i = 0; i < args.size(); ++i) {
                        for (size_t j = i + 1; j < args.size(); ++j) {
                            neqs.push_back(bv_th.mk_not(bv_th.mk_eq(args[i], args[j])));
                        }
                    }
                    res = (neqs.size() == 1) ? neqs[0] : bv_th.mk_and(neqs);
                } else if ((nm == smtlib::LT || nm == smtlib::LEQ ||
                            nm == smtlib::GT || nm == smtlib::GEQ) && ps.size() >= 2) {
                    FunctionSymbol* cmp = (nm == smtlib::LT) ? bvslt_f
                                        : (nm == smtlib::LEQ) ? bvsle_f
                                        : (nm == smtlib::GT) ? bvsgt_f
                                        : bvsge_f;
                    std::vector<Term*> args;
                    args.reserve(ps.size());
                    for (Term* p : ps) {
                        Term* a = enc_int(p, env);
                        if (!a) { enc_ok = false; return nullptr; }
                        args.push_back(a);
                    }
                    std::vector<Term*> cmps;
                    for (size_t i = 0; i + 1 < args.size(); ++i) cmps.push_back(bv_th.term(cmp, args[i], args[i + 1]));
                    res = (cmps.size() == 1) ? cmps[0] : bv_th.mk_and(cmps);
                } else {
                    enc_ok = false;
                    return nullptr;
                }
            }
            if (res && env.empty()) bool_cache.emplace(t, res);
            return res;
        };

        for (Term* a : expanded) {
            Term* ba = enc_bool(a, {});
            if (!enc_ok || !ba) { enc_ok = false; break; }
            bv_asserts.push_back(ba);
        }
        if (!enc_ok) continue;

        bv::BvTheory bvt(bv_th, logger_, &breq);
        bv::BvResult bvr = bvt.solve(bv_asserts, {}, sat_backend);
        if (bvr != bv::BvResult::SAT) continue;

        // Extract candidate Int/Bool model and verify EXACTLY against original assertions.
        for (Term* v : info.int_vars) {
            const auto& ve = enc_info.at(v);
            Term* ev = bvt.evaluate(ve.bv_raw);
            if (!ev || !ev->is_constant()) { int_model_.clear(); bool_model_.clear(); break; }
            BigInt u = decode_unsigned_bv(ev);
            BigInt val = (ve.mode == VarEncoding::Mode::LowerShifted) ? (ve.anchor + u)
                       : (ve.mode == VarEncoding::Mode::UpperShifted) ? (ve.anchor - u)
                       : decode_signed_bv(u, tier.var_bits);
            int_model_.emplace(v, std::move(val));
        }
        if (int_model_.size() != info.int_vars.size()) {
            reset();
            continue;
        }
        for (Term* v : info.bool_vars) {
            Term* ev = bvt.evaluate(bool_var_expr.at(v));
            bool_model_.emplace(v, ev == bv_th.true_term());
        }

        std::string err;
        if (check_assertions(expanded, err)) {
            return NiaBvResult::SAT;
        }
        reset();
    }

    return NiaBvResult::UNKNOWN;
}

BigInt NiaBvApproxSolver::eval_int(Term* t, const EvalLetEnv& env, bool& ok) {
    t = strip_annots(t);
    if (!t || !ok) return BigInt(0);
    if (t->is_variable()) {
        auto it = env.find(t->as_var());
        if (it == env.end()) { ok = false; return BigInt(0); }
        return eval_int(it->second, env, ok);
    }
    if (t->is_constant()) {
        if (!t->as_const()->rational().is_integral()) { ok = false; return BigInt(0); }
        return t->as_const()->rational().numerator();
    }
    if (t->is_let()) {
        auto* lt = t->as_let();
        EvalLetEnv next = env;
        auto vars = lt->variables();
        auto vals = lt->values();
        for (size_t i = 0; i < vars.size(); ++i) {
            if (vals[i]->sort()->real_sort()->is_bool_sort()) {
                bool bv = eval_bool(vals[i], env, ok);
                next[vars[i]] = bv ? th_.true_term() : th_.false_term();
            } else {
                BigInt iv = eval_int(vals[i], env, ok);
                next[vars[i]] = th_.constant(Rational::value_of(iv), th_.int_sort());
            }
            if (!ok) return BigInt(0);
        }
        return eval_int(lt->subterm(), next, ok);
    }
    if (t->is_application()) {
        auto* app = t->as_app();
        if (app->num_params() == 0) {
            auto it = int_model_.find(t);
            if (it != int_model_.end()) return it->second;
            if (app->function()->is_uninterpreted()) return BigInt(0);
            ok = false;
            return BigInt(0);
        }
        std::string_view nm = app->function()->name();
        auto ps = app->parameters();
        if (nm == smtlib::PLUS) {
            BigInt acc(0);
            for (Term* p : ps) acc += eval_int(p, env, ok);
            return acc;
        }
        if (nm == smtlib::MINUS) {
            BigInt first = eval_int(ps[0], env, ok);
            if (ps.size() == 1) return -first;
            for (size_t i = 1; i < ps.size(); ++i) first -= eval_int(ps[i], env, ok);
            return first;
        }
        if (nm == smtlib::MUL) {
            BigInt acc(1);
            for (Term* p : ps) acc *= eval_int(p, env, ok);
            return acc;
        }
        if (nm == smtlib::ABS && ps.size() == 1) {
            return eval_int(ps[0], env, ok).abs();
        }
        if (nm == smtlib::ITE && ps.size() == 3) {
            return eval_bool(ps[0], env, ok) ? eval_int(ps[1], env, ok) : eval_int(ps[2], env, ok);
        }
    }
    ok = false;
    return BigInt(0);
}

bool NiaBvApproxSolver::eval_bool(Term* t, const EvalLetEnv& env, bool& ok) {
    t = strip_annots(t);
    if (!t || !ok) return false;
    if (t == th_.true_term()) return true;
    if (t == th_.false_term()) return false;
    if (t->is_variable()) {
        auto it = env.find(t->as_var());
        if (it == env.end()) { ok = false; return false; }
        return eval_bool(it->second, env, ok);
    }
    if (t->is_let()) {
        auto* lt = t->as_let();
        EvalLetEnv next = env;
        auto vars = lt->variables();
        auto vals = lt->values();
        for (size_t i = 0; i < vars.size(); ++i) {
            if (vals[i]->sort()->real_sort()->is_bool_sort()) {
                bool bv = eval_bool(vals[i], env, ok);
                next[vars[i]] = bv ? th_.true_term() : th_.false_term();
            } else {
                BigInt iv = eval_int(vals[i], env, ok);
                next[vars[i]] = th_.constant(Rational::value_of(iv), th_.int_sort());
            }
            if (!ok) return false;
        }
        return eval_bool(lt->subterm(), next, ok);
    }
    if (t->is_application()) {
        auto* app = t->as_app();
        if (app->num_params() == 0) {
            auto it = bool_model_.find(t);
            if (it != bool_model_.end()) return it->second;
            if (app->function()->is_uninterpreted()) return false;
            ok = false;
            return false;
        }
        std::string_view nm = app->function()->name();
        auto ps = app->parameters();
        if (nm == smtlib::NOT && ps.size() == 1) return !eval_bool(ps[0], env, ok);
        if (nm == smtlib::AND) {
            for (Term* p : ps) {
                if (!eval_bool(p, env, ok)) return false;
            }
            return true;
        }
        if (nm == smtlib::OR) {
            for (Term* p : ps) {
                if (eval_bool(p, env, ok)) return true;
            }
            return false;
        }
        if (nm == smtlib::XOR) {
            bool acc = false;
            for (Term* p : ps) acc ^= eval_bool(p, env, ok);
            return acc;
        }
        if (nm == smtlib::IMPLIES && ps.size() >= 2) {
            for (size_t i = 0; i + 1 < ps.size(); ++i) {
                if (!eval_bool(ps[i], env, ok)) return true;
            }
            return eval_bool(ps.back(), env, ok);
        }
        if (nm == smtlib::ITE && ps.size() == 3) {
            return eval_bool(ps[0], env, ok) ? eval_bool(ps[1], env, ok) : eval_bool(ps[2], env, ok);
        }
        if (nm == smtlib::EQUALS && ps.size() >= 2) {
            if (ps[0]->sort()->real_sort()->is_bool_sort()) {
                bool first = eval_bool(ps[0], env, ok);
                for (size_t i = 1; i < ps.size(); ++i) {
                    if (eval_bool(ps[i], env, ok) != first) return false;
                }
                return true;
            }
            BigInt first = eval_int(ps[0], env, ok);
            for (size_t i = 1; i < ps.size(); ++i) {
                if (eval_int(ps[i], env, ok) != first) return false;
            }
            return true;
        }
        if (nm == smtlib::DISTINCT && ps.size() >= 2) {
            if (ps[0]->sort()->real_sort()->is_bool_sort()) {
                std::vector<bool> vs;
                for (Term* p : ps) vs.push_back(eval_bool(p, env, ok));
                for (size_t i = 0; i < vs.size(); ++i) {
                    for (size_t j = i + 1; j < vs.size(); ++j) {
                        if (vs[i] == vs[j]) return false;
                    }
                }
                return true;
            }
            std::vector<BigInt> vs;
            for (Term* p : ps) vs.push_back(eval_int(p, env, ok));
            for (size_t i = 0; i < vs.size(); ++i) {
                for (size_t j = i + 1; j < vs.size(); ++j) {
                    if (vs[i] == vs[j]) return false;
                }
            }
            return true;
        }
        if ((nm == smtlib::LT || nm == smtlib::LEQ ||
             nm == smtlib::GT || nm == smtlib::GEQ) && ps.size() >= 2) {
            BigInt prev = eval_int(ps[0], env, ok);
            for (size_t i = 1; i < ps.size(); ++i) {
                BigInt cur = eval_int(ps[i], env, ok);
                bool step = (nm == smtlib::LT) ? (prev < cur)
                          : (nm == smtlib::LEQ) ? (prev <= cur)
                          : (nm == smtlib::GT) ? (prev > cur)
                          : (prev >= cur);
                if (!step) return false;
                prev = std::move(cur);
            }
            return true;
        }
    }
    ok = false;
    return false;
}

Term* NiaBvApproxSolver::evaluate(Term* t) {
    if (!t) return nullptr;
    if (th_.has_defined_funs()) t = expand_definitions(th_, t);
    bool ok = true;
    Sort* rs = t->sort()->real_sort();
    if (rs->is_bool_sort()) {
        bool v = eval_bool(t, {}, ok);
        return ok ? (v ? th_.true_term() : th_.false_term()) : t;
    }
    if (rs->is_int_sort()) {
        BigInt v = eval_int(t, {}, ok);
        return ok ? th_.constant(Rational::value_of(v), th_.int_sort()) : t;
    }
    return t;
}

bool NiaBvApproxSolver::check_assertions(std::span<Term* const> assertions, std::string& out_error) {
    for (Term* a : assertions) {
        Term* ea = th_.has_defined_funs() ? expand_definitions(th_, a) : a;
        bool ok = true;
        bool v = eval_bool(ea, {}, ok);
        if (!ok) {
            out_error = "NIA-BV model check failed: unsupported expression in " + a->to_string();
            return false;
        }
        if (!v) {
            out_error = "NIA-BV model check failed for assertion: " + a->to_string();
            return false;
        }
    }
    return true;
}

std::string NiaBvApproxSolver::format_model() {
    std::ostringstream os;
    os << "(\n";
    for (FunctionSymbol* fn : th_.all_declared_funs_order()) {
        if (!fn->is_uninterpreted() || fn->is_defined() || fn->num_params() != 0) continue;
        Sort* rs = fn->return_sort()->real_sort();
        Term* ft = th_.term(fn);
        if (rs->is_int_sort()) {
            auto it = int_model_.find(ft);
            BigInt val = (it != int_model_.end()) ? it->second : BigInt(0);
            os << "  (define-fun " << fn->name() << " () Int "
               << (val.is_negative() ? ("(- " + (-val).to_string() + ")") : val.to_string())
               << ")\n";
        } else if (rs->is_bool_sort()) {
            auto it = bool_model_.find(ft);
            bool val = (it != bool_model_.end()) ? it->second : false;
            os << "  (define-fun " << fn->name() << " () Bool "
               << (val ? "true" : "false") << ")\n";
        }
    }
    os << ")";
    return os.str();
}

} // namespace helix::nia
