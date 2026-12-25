#include "theory/fp/fp_rewriter.hpp"

#include "logic/smtlib_constants.hpp"

#include <cassert>
#include <optional>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <variant>
#include <vector>

namespace helix::fp {

namespace {

inline bool get_bv_const(const Term* t, BigInt& val, uint32_t& width) noexcept {
    if (t && t->kind() == TermKind::Constant) {
        auto* ct = static_cast<const ConstantTerm*>(t);
        if (ct->is_bitvec()) {
            val = ct->as_bigint();
            width = ct->sort()->bitvec_width();
            return true;
        }
    }
    return false;
}

inline bool is_app_named(const Term* t, std::string_view name) noexcept {
    if (!t || t->kind() != TermKind::Application) return false;
    auto* fn = static_cast<const ApplicationTerm*>(t)->function();
    return fn->is_intern() && fn->name() == name;
}

inline Term* mk_fp_unop(Theory& th, std::string_view name, Term* a) {
    Term* args[1] = {a};
    return th.term(name, args);
}

inline Term* mk_fp_binop(Theory& th, std::string_view name, Term* a, Term* b) {
    Term* args[2] = {a, b};
    return th.term(name, args);
}

inline Term* mk_fp_ternop(Theory& th, std::string_view name, Term* a, Term* b, Term* c) {
    Term* args[3] = {a, b, c};
    return th.term(name, args);
}

} // namespace

bool get_fp_constant(const Term* t, FpValue& out) {
    if (!t || t->kind() != TermKind::Constant) return false;
    auto* ct = static_cast<const ConstantTerm*>(t);
    if (!ct->is_fp()) return false;
    const Sort* s = ct->sort()->real_sort();
    out = FpValue(s->fp_exp_width(), s->fp_sig_width(), ct->as_bigint());
    return true;
}

Term* mk_fp_constant(Theory& th, const FpValue& v) {
    return th.fp_const(v.as_ieee_bv(), v.eb(), v.sb());
}

namespace {

using ConstVal = std::variant<Rational, bool, FpValue, RoundingMode>;
using ConstEnv = std::unordered_map<const TermVariable*, ConstVal>;

bool const_vals_equal(const ConstVal& a, const ConstVal& b) {
    if (a.index() != b.index()) return false;
    if (const auto* ra = std::get_if<Rational>(&a)) return *ra == std::get<Rational>(b);
    if (const auto* ba = std::get_if<bool>(&a)) return *ba == std::get<bool>(b);
    if (const auto* fa = std::get_if<FpValue>(&a)) return *fa == std::get<FpValue>(b);
    return std::get<RoundingMode>(a) == std::get<RoundingMode>(b);
}

bool eval_const_val_impl(
    const Term* t,
    ConstVal& out,
    ConstEnv& env,
    const std::unordered_map<TermVariable*, Term*>* term_env,
    uint32_t depth);

bool eval_const_rat(const Term* t, Rational& out, ConstEnv& env,
                    const std::unordered_map<TermVariable*, Term*>* term_env, uint32_t depth) {
    ConstVal cv;
    if (!eval_const_val_impl(t, cv, env, term_env, depth)) return false;
    if (auto* r = std::get_if<Rational>(&cv)) {
        out = std::move(*r);
        return true;
    }
    return false;
}

bool eval_const_bool(const Term* t, bool& out, ConstEnv& env,
                     const std::unordered_map<TermVariable*, Term*>* term_env, uint32_t depth) {
    ConstVal cv;
    if (!eval_const_val_impl(t, cv, env, term_env, depth)) return false;
    if (auto* b = std::get_if<bool>(&cv)) {
        out = *b;
        return true;
    }
    return false;
}

bool eval_const_fp(const Term* t, FpValue& out, ConstEnv& env,
                   const std::unordered_map<TermVariable*, Term*>* term_env, uint32_t depth) {
    ConstVal cv;
    if (!eval_const_val_impl(t, cv, env, term_env, depth)) return false;
    if (auto* f = std::get_if<FpValue>(&cv)) {
        out = std::move(*f);
        return true;
    }
    return false;
}

bool eval_const_rm(const Term* t, RoundingMode& out, ConstEnv& env,
                   const std::unordered_map<TermVariable*, Term*>* term_env, uint32_t depth) {
    ConstVal cv;
    if (!eval_const_val_impl(t, cv, env, term_env, depth)) return false;
    if (auto* rm = std::get_if<RoundingMode>(&cv)) {
        out = *rm;
        return true;
    }
    return false;
}

bool eval_const_val_impl(
    const Term* t,
    ConstVal& out,
    ConstEnv& env,
    const std::unordered_map<TermVariable*, Term*>* term_env,
    uint32_t depth) {
    if (!t || depth > 256) return false;
    while (t->is_annotated()) t = t->as_annot()->subterm();

    if (t->kind() == TermKind::Constant) {
        auto* ct = static_cast<const ConstantTerm*>(t);
        if (ct->is_numeral() || ct->is_decimal() || ct->const_kind() == ConstantKind::RationalVal) {
            if (!ct->rational().is_rational()) return false;
            out = ct->rational();
            return true;
        }
        if (ct->is_fp()) {
            FpValue fv(2, 2, BigInt::zero());
            if (!get_fp_constant(t, fv)) return false;
            out = std::move(fv);
            return true;
        }
        return false;
    }
    if (t->kind() == TermKind::Variable) {
        auto* tv = static_cast<const TermVariable*>(t);
        if (auto it = env.find(tv); it != env.end()) {
            out = it->second;
            return true;
        }
        if (term_env) {
            if (auto it = term_env->find(const_cast<TermVariable*>(tv)); it != term_env->end()) {
                return eval_const_val_impl(it->second, out, env, term_env, depth + 1);
            }
        }
        return false;
    }
    if (t->kind() == TermKind::Let) {
        auto* lt = static_cast<const LetTerm*>(t);
        auto vars = lt->variables();
        auto vals = lt->values();
        std::vector<std::optional<ConstVal>> evals(vars.size());
        for (size_t i = 0; i < vars.size() && i < vals.size(); ++i) {
            ConstVal cv;
            if (vals[i] && eval_const_val_impl(vals[i], cv, env, term_env, depth + 1)) {
                evals[i] = std::move(cv);
            }
        }
        std::vector<std::pair<const TermVariable*, std::optional<ConstVal>>> saved;
        saved.reserve(vars.size());
        for (size_t i = 0; i < vars.size(); ++i) {
            auto it = env.find(vars[i]);
            if (it != env.end()) {
                saved.emplace_back(vars[i], it->second);
            } else {
                saved.emplace_back(vars[i], std::nullopt);
            }
            if (evals[i].has_value()) {
                env[vars[i]] = *evals[i];
            } else {
                env.erase(vars[i]);
            }
        }
        bool ok = eval_const_val_impl(lt->subterm(), out, env, term_env, depth + 1);
        for (size_t i = saved.size(); i > 0; --i) {
            const auto& [v, prev] = saved[i - 1];
            if (prev.has_value()) env[v] = *prev;
            else env.erase(v);
        }
        return ok;
    }
    if (t->kind() != TermKind::Application) return false;
    auto* app = static_cast<const ApplicationTerm*>(t);
    FunctionSymbol* fn = app->function();
    auto params = app->parameters();

    if (fn->is_defined() && fn->definition()) {
        ConstEnv def_env;
        auto dvars = fn->definition_vars();
        for (size_t i = 0; i < dvars.size() && i < params.size(); ++i) {
            ConstVal cv;
            if (params[i] && eval_const_val_impl(params[i], cv, env, term_env, depth + 1)) {
                def_env.emplace(dvars[i], std::move(cv));
            }
        }
        return eval_const_val_impl(fn->definition(), out, def_env, nullptr, depth + 1);
    }

    if (!fn->is_intern() || fn->is_uninterpreted_internal()) return false;
    std::string_view name = fn->name();

    if (params.empty()) {
        if (name == smtlib::TRUE_SYM) { out = true; return true; }
        if (name == smtlib::FALSE_SYM) { out = false; return true; }
        RoundingMode rm;
        if (Theory::is_rm_const(t, &rm)) { out = rm; return true; }
        return false;
    }

    // Core Boolean & polymorphic operators
    if (name == smtlib::NOT && params.size() == 1) {
        bool b = false;
        if (!eval_const_bool(params[0], b, env, term_env, depth + 1)) return false;
        out = !b;
        return true;
    }
    if (name == smtlib::AND && !params.empty()) {
        bool acc = true;
        for (Term* p : params) {
            bool b = false;
            if (!eval_const_bool(p, b, env, term_env, depth + 1)) return false;
            acc = acc && b;
        }
        out = acc;
        return true;
    }
    if (name == smtlib::OR && !params.empty()) {
        bool acc = false;
        for (Term* p : params) {
            bool b = false;
            if (!eval_const_bool(p, b, env, term_env, depth + 1)) return false;
            acc = acc || b;
        }
        out = acc;
        return true;
    }
    if (name == smtlib::IMPLIES && params.size() >= 2) {
        std::vector<bool> bs;
        bs.reserve(params.size());
        for (Term* p : params) {
            bool b = false;
            if (!eval_const_bool(p, b, env, term_env, depth + 1)) return false;
            bs.push_back(b);
        }
        bool acc = bs.back();
        for (size_t i = bs.size() - 1; i > 0; --i) {
            acc = (!bs[i - 1]) || acc;
        }
        out = acc;
        return true;
    }
    if (name == smtlib::XOR && params.size() >= 2) {
        bool acc = false;
        for (Term* p : params) {
            bool b = false;
            if (!eval_const_bool(p, b, env, term_env, depth + 1)) return false;
            acc = acc != b;
        }
        out = acc;
        return true;
    }
    if (name == smtlib::ITE && params.size() == 3) {
        bool cond = false;
        if (!eval_const_bool(params[0], cond, env, term_env, depth + 1)) return false;
        return eval_const_val_impl(cond ? params[1] : params[2], out, env, term_env, depth + 1);
    }
    if ((name == smtlib::EQUALS || name == smtlib::DISTINCT) && params.size() >= 2) {
        std::vector<ConstVal> vals;
        vals.reserve(params.size());
        for (Term* p : params) {
            ConstVal cv;
            if (!eval_const_val_impl(p, cv, env, term_env, depth + 1)) return false;
            vals.push_back(std::move(cv));
        }
        if (name == smtlib::EQUALS) {
            for (size_t i = 1; i < vals.size(); ++i) {
                if (!const_vals_equal(vals[0], vals[i])) { out = false; return true; }
            }
            out = true;
            return true;
        }
        for (size_t i = 0; i < vals.size(); ++i) {
            for (size_t j = i + 1; j < vals.size(); ++j) {
                if (const_vals_equal(vals[i], vals[j])) { out = false; return true; }
            }
        }
        out = true;
        return true;
    }

    // Arithmetic operators & comparisons
    if (name == smtlib::MINUS) {
        if (params.size() == 1) {
            Rational a;
            if (!eval_const_rat(params[0], a, env, term_env, depth + 1)) return false;
            out = -a;
            return true;
        }
        if (params.size() >= 2) {
            Rational acc;
            if (!eval_const_rat(params[0], acc, env, term_env, depth + 1)) return false;
            for (size_t i = 1; i < params.size(); ++i) {
                Rational b;
                if (!eval_const_rat(params[i], b, env, term_env, depth + 1)) return false;
                acc = acc - b;
            }
            out = std::move(acc);
            return true;
        }
        return false;
    }
    if (name == smtlib::PLUS && !params.empty()) {
        Rational acc = Rational::zero();
        for (Term* p : params) {
            Rational b;
            if (!eval_const_rat(p, b, env, term_env, depth + 1)) return false;
            acc = acc + b;
        }
        out = std::move(acc);
        return true;
    }
    if (name == smtlib::MUL && !params.empty()) {
        Rational acc = Rational::one();
        for (Term* p : params) {
            Rational b;
            if (!eval_const_rat(p, b, env, term_env, depth + 1)) return false;
            acc = acc * b;
        }
        out = std::move(acc);
        return true;
    }
    if (name == smtlib::DIVIDE && params.size() >= 2) {
        Rational acc;
        if (!eval_const_rat(params[0], acc, env, term_env, depth + 1)) return false;
        for (size_t i = 1; i < params.size(); ++i) {
            Rational b;
            if (!eval_const_rat(params[i], b, env, term_env, depth + 1) || b.is_zero()) return false;
            acc = acc / b;
        }
        out = std::move(acc);
        return true;
    }
    if (name == smtlib::DIV && params.size() >= 2) {
        Rational acc_r;
        if (!eval_const_rat(params[0], acc_r, env, term_env, depth + 1) || !acc_r.is_integral()) return false;
        BigInt acc = acc_r.numerator();
        for (size_t i = 1; i < params.size(); ++i) {
            Rational br;
            if (!eval_const_rat(params[i], br, env, term_env, depth + 1) ||
                !br.is_integral() || br.is_zero()) return false;
            acc = BigInt::smt_div(acc, br.numerator());
        }
        out = Rational::value_of(acc);
        return true;
    }
    if (name == smtlib::MOD && params.size() == 2) {
        Rational ar, br;
        if (!eval_const_rat(params[0], ar, env, term_env, depth + 1) || !ar.is_integral()) return false;
        if (!eval_const_rat(params[1], br, env, term_env, depth + 1) ||
            !br.is_integral() || br.is_zero()) return false;
        out = Rational::value_of(BigInt::smt_mod(ar.numerator(), br.numerator()));
        return true;
    }
    if (name == smtlib::TO_REAL && params.size() == 1) {
        Rational a;
        if (!eval_const_rat(params[0], a, env, term_env, depth + 1)) return false;
        out = std::move(a);
        return true;
    }
    if (name == smtlib::TO_INT && params.size() == 1) {
        Rational a;
        if (!eval_const_rat(params[0], a, env, term_env, depth + 1)) return false;
        out = a.floor();
        return true;
    }
    if (name == smtlib::IS_INT && params.size() == 1) {
        Rational a;
        if (!eval_const_rat(params[0], a, env, term_env, depth + 1)) return false;
        out = a.is_integral();
        return true;
    }
    if (name == smtlib::DIVISIBLE && params.size() == 1 && !fn->indices().empty()) {
        Rational a;
        if (!eval_const_rat(params[0], a, env, term_env, depth + 1) || !a.is_integral()) return false;
        BigInt k(std::string(fn->indices()[0]));
        if (k.is_zero()) { out = a.is_zero(); return true; }
        out = BigInt::smt_mod(a.numerator(), k).is_zero();
        return true;
    }
    if (name == smtlib::ABS && params.size() == 1) {
        Rational a;
        if (!eval_const_rat(params[0], a, env, term_env, depth + 1)) return false;
        out = a.abs();
        return true;
    }
    if ((name == smtlib::LT || name == smtlib::LEQ || name == smtlib::GT || name == smtlib::GEQ) &&
        params.size() >= 2) {
        std::vector<Rational> rs;
        rs.reserve(params.size());
        for (Term* p : params) {
            Rational r;
            if (!eval_const_rat(p, r, env, term_env, depth + 1)) return false;
            rs.push_back(std::move(r));
        }
        bool ok = true;
        for (size_t i = 0; i + 1 < rs.size(); ++i) {
            int c = rs[i].compare_to(rs[i + 1]);
            bool pass = (name == smtlib::LT) ? (c < 0)
                      : (name == smtlib::LEQ) ? (c <= 0)
                      : (name == smtlib::GT) ? (c > 0) : (c >= 0);
            if (!pass) { ok = false; break; }
        }
        out = ok;
        return true;
    }

    // FloatingPoint constant operators & predicates (preserving partiality)
    if (name == smtlib::FP_TO_REAL && params.size() == 1) {
        FpValue fv(2, 2, BigInt::zero());
        if (!eval_const_fp(params[0], fv, env, term_env, depth + 1)) return false;
        auto q = fv.to_rational();
        if (!q.has_value()) return false;
        out = std::move(*q);
        return true;
    }
    if (name == smtlib::FP && params.size() == 3) {
        BigInt sv, ev, mv;
        uint32_t sw = 0, ew = 0, mw = 0;
        if (get_bv_const(params[0], sv, sw) && get_bv_const(params[1], ev, ew) &&
            get_bv_const(params[2], mv, mw)) {
            out = FpValue::from_components(!sv.is_zero(), ew, ev, mw, mv);
            return true;
        }
        return false;
    }
    if ((name == smtlib::FP_ABS || name == smtlib::FP_NEG) && params.size() == 1) {
        FpValue fa(2, 2, BigInt::zero());
        if (!eval_const_fp(params[0], fa, env, term_env, depth + 1)) return false;
        out = (name == smtlib::FP_ABS) ? fa.fp_abs() : fa.fp_neg();
        return true;
    }
    if (params.size() == 1 &&
        (name == smtlib::FP_IS_NORMAL || name == smtlib::FP_IS_SUBNORMAL ||
         name == smtlib::FP_IS_ZERO || name == smtlib::FP_IS_INFINITE ||
         name == smtlib::FP_IS_NAN || name == smtlib::FP_IS_NEGATIVE ||
         name == smtlib::FP_IS_POSITIVE)) {
        FpValue fa(2, 2, BigInt::zero());
        if (!eval_const_fp(params[0], fa, env, term_env, depth + 1)) return false;
        if (name == smtlib::FP_IS_NORMAL) out = fa.is_normal();
        else if (name == smtlib::FP_IS_SUBNORMAL) out = fa.is_subnormal();
        else if (name == smtlib::FP_IS_ZERO) out = fa.is_zero();
        else if (name == smtlib::FP_IS_INFINITE) out = fa.is_inf();
        else if (name == smtlib::FP_IS_NAN) out = fa.is_nan();
        else if (name == smtlib::FP_IS_NEGATIVE) out = fa.is_neg();
        else out = fa.is_pos();
        return true;
    }
    if ((name == smtlib::FP_LEQ || name == smtlib::FP_LT || name == smtlib::FP_GEQ ||
         name == smtlib::FP_GT || name == smtlib::FP_EQ) && params.size() >= 2) {
        std::vector<FpValue> fs;
        fs.reserve(params.size());
        for (Term* p : params) {
            FpValue fv(2, 2, BigInt::zero());
            if (!eval_const_fp(p, fv, env, term_env, depth + 1)) return false;
            fs.push_back(std::move(fv));
        }
        bool ok = true;
        for (size_t i = 0; i + 1 < fs.size(); ++i) {
            if (fs[i].eb() != fs[i + 1].eb() || fs[i].sb() != fs[i + 1].sb()) return false;
            bool pass = (name == smtlib::FP_LEQ) ? fs[i].fp_leq(fs[i + 1])
                      : (name == smtlib::FP_LT)  ? fs[i].fp_lt(fs[i + 1])
                      : (name == smtlib::FP_GEQ) ? fs[i].fp_geq(fs[i + 1])
                      : (name == smtlib::FP_GT)  ? fs[i].fp_gt(fs[i + 1])
                                                 : fs[i].fp_eq(fs[i + 1]);
            if (!pass) { ok = false; break; }
        }
        out = ok;
        return true;
    }
    if ((name == smtlib::FP_MIN || name == smtlib::FP_MAX) && params.size() == 2) {
        FpValue fa(2, 2, BigInt::zero()), fb(2, 2, BigInt::zero());
        if (!eval_const_fp(params[0], fa, env, term_env, depth + 1) ||
            !eval_const_fp(params[1], fb, env, term_env, depth + 1)) return false;
        if (fa.eb() != fb.eb() || fa.sb() != fb.sb() || FpValue::is_min_max_unspecified(fa, fb)) {
            return false;
        }
        out = (name == smtlib::FP_MIN) ? fa.fp_min(fb) : fa.fp_max(fb);
        return true;
    }
    if ((name == smtlib::FP_ADD || name == smtlib::FP_SUB ||
         name == smtlib::FP_MUL || name == smtlib::FP_DIV) && params.size() == 3) {
        RoundingMode rm;
        FpValue fa(2, 2, BigInt::zero()), fb(2, 2, BigInt::zero());
        if (!eval_const_rm(params[0], rm, env, term_env, depth + 1) ||
            !eval_const_fp(params[1], fa, env, term_env, depth + 1) ||
            !eval_const_fp(params[2], fb, env, term_env, depth + 1)) return false;
        if (fa.eb() != fb.eb() || fa.sb() != fb.sb()) return false;
        if (name == smtlib::FP_ADD) out = fa.fp_add(rm, fb);
        else if (name == smtlib::FP_SUB) out = fa.fp_sub(rm, fb);
        else if (name == smtlib::FP_MUL) out = fa.fp_mul(rm, fb);
        else out = fa.fp_div(rm, fb);
        return true;
    }
    if (name == smtlib::FP_FMA && params.size() == 4) {
        RoundingMode rm;
        FpValue fa(2, 2, BigInt::zero()), fb(2, 2, BigInt::zero()), fc(2, 2, BigInt::zero());
        if (!eval_const_rm(params[0], rm, env, term_env, depth + 1) ||
            !eval_const_fp(params[1], fa, env, term_env, depth + 1) ||
            !eval_const_fp(params[2], fb, env, term_env, depth + 1) ||
            !eval_const_fp(params[3], fc, env, term_env, depth + 1)) return false;
        if (fa.eb() != fb.eb() || fa.sb() != fb.sb() ||
            fa.eb() != fc.eb() || fa.sb() != fc.sb()) return false;
        out = fa.fp_fma(rm, fb, fc);
        return true;
    }
    if ((name == smtlib::FP_SQRT || name == smtlib::FP_RTI) && params.size() == 2) {
        RoundingMode rm;
        FpValue fa(2, 2, BigInt::zero());
        if (!eval_const_rm(params[0], rm, env, term_env, depth + 1) ||
            !eval_const_fp(params[1], fa, env, term_env, depth + 1)) return false;
        out = (name == smtlib::FP_SQRT) ? fa.fp_sqrt(rm) : fa.fp_rti(rm);
        return true;
    }
    if (name == smtlib::FP_REM && params.size() == 2) {
        FpValue fa(2, 2, BigInt::zero()), fb(2, 2, BigInt::zero());
        if (!eval_const_fp(params[0], fa, env, term_env, depth + 1) ||
            !eval_const_fp(params[1], fb, env, term_env, depth + 1)) return false;
        if (fa.eb() != fb.eb() || fa.sb() != fb.sb()) return false;
        out = fa.fp_rem(fb);
        return true;
    }
    if (name == smtlib::TO_FP) {
        const Sort* ret = app->sort()->real_sort();
        if (!ret->is_fp_sort()) return false;
        uint32_t eb = ret->fp_exp_width();
        uint32_t sb = ret->fp_sig_width();
        if (params.size() == 1) {
            BigInt bv;
            uint32_t bw = 0;
            if (!get_bv_const(params[0], bv, bw)) return false;
            out = FpValue(eb, sb, bv);
            return true;
        }
        if (params.size() == 2) {
            RoundingMode rm;
            if (!eval_const_rm(params[0], rm, env, term_env, depth + 1)) return false;
            const Sort* s1 = params[1]->sort()->real_sort();
            if (s1->is_fp_sort()) {
                FpValue fa(2, 2, BigInt::zero());
                if (!eval_const_fp(params[1], fa, env, term_env, depth + 1)) return false;
                out = FpValue::from_fp(eb, sb, rm, fa);
                return true;
            }
            if (s1->is_bitvec_sort()) {
                BigInt bv;
                uint32_t bw = 0;
                if (!get_bv_const(params[1], bv, bw)) return false;
                out = FpValue::from_sbv(eb, sb, rm, bv, bw);
                return true;
            }
            if (s1->is_real_sort() || s1->is_int_sort()) {
                Rational r;
                if (!eval_const_rat(params[1], r, env, term_env, depth + 1)) return false;
                out = FpValue::from_rational(eb, sb, rm, r);
                return true;
            }
        }
        return false;
    }
    if (name == smtlib::TO_FP_UNSIGNED && params.size() == 2) {
        const Sort* ret = app->sort()->real_sort();
        if (!ret->is_fp_sort()) return false;
        RoundingMode rm;
        BigInt bv;
        uint32_t bw = 0;
        if (!eval_const_rm(params[0], rm, env, term_env, depth + 1) ||
            !get_bv_const(params[1], bv, bw)) return false;
        out = FpValue::from_ubv(ret->fp_exp_width(), ret->fp_sig_width(), rm, bv, bw);
        return true;
    }
    return false;
}

} // namespace

bool eval_const_rational(const Term* t, Rational& out) {
    ConstEnv env;
    return eval_const_rat(t, out, env, nullptr, 0);
}

bool eval_const_rational(const Term* t, Rational& out,
                         const std::unordered_map<const TermVariable*, Rational>& env) {
    ConstEnv cenv;
    cenv.reserve(env.size() * 2 + 1);
    for (const auto& [k, v] : env) cenv.emplace(k, v);
    return eval_const_rat(t, out, cenv, nullptr, 0);
}

bool eval_const_rational(const Term* t, Rational& out,
                         const std::unordered_map<TermVariable*, Term*>& term_env) {
    ConstEnv env;
    return eval_const_rat(t, out, env, &term_env, 0);
}

PureBvFpScanResult scan_pure_bv_fp(std::span<Term* const> roots_a,
                                   std::span<Term* const> roots_b,
                                   bool allow_quant,
                                   bool allow_lambda) {
    PureBvFpScanResult res;
    std::unordered_set<const Sort*> ok_sorts;

    auto check_sort = [&](const Sort* s) -> bool {
        if (!s) return false;
        std::vector<const Sort*> sst{s};
        while (!sst.empty()) {
            const Sort* cur = sst.back()->real_sort();
            sst.pop_back();
            if (ok_sorts.count(cur)) {
                if (cur->is_bitvec_sort() || cur->is_fp_sort() || cur->is_rm_sort()) {
                    res.saw_bv_or_fp = true;
                }
                continue;
            }
            if (cur->is_int_sort() || cur->is_real_sort() || cur->is_datatype_sort()) {
                return false;
            }
            if (cur->is_bitvec_sort() || cur->is_fp_sort() || cur->is_rm_sort()) {
                res.saw_bv_or_fp = true;
                ok_sorts.insert(cur);
                continue;
            }
            if (cur->is_bool_sort()) {
                ok_sorts.insert(cur);
                continue;
            }
            if (cur->is_array_sort()) {
                for (const Sort* arg : cur->args()) sst.push_back(arg);
                continue;
            }
            if (cur->symbol()->is_internal()) {
                return false;
            }
            ok_sorts.insert(cur);
        }
        return true;
    };

    auto is_forbidden_op = [](std::string_view nm) noexcept -> bool {
        return nm == smtlib::BV2NAT || nm == smtlib::UBV_TO_INT ||
               nm == smtlib::SBV_TO_INT || nm == smtlib::NAT2BV ||
               nm == smtlib::INT_TO_BV || nm == smtlib::FP_TO_REAL ||
               nm == "int2bv" || nm == "int_to_bv";
    };

    using VisSet = std::unordered_set<const Term*>;

    enum class FrameKind : uint8_t { Visit, ApplyLet, RestoreEnv, EnterDef, PopScope };
    struct Frame {
        FrameKind kind = FrameKind::Visit;
        const Term* term = nullptr;
        std::vector<std::pair<const TermVariable*, std::optional<ConstVal>>> entries;
        ConstEnv full_env;
    };

    ConstEnv const_env;
    std::vector<VisSet> vis_scopes(1);
    std::vector<Frame> stk;
    uint32_t def_depth = 0;

    for (Term* t : roots_b) if (t) stk.push_back({FrameKind::Visit, t, {}, {}});
    for (Term* t : roots_a) if (t) stk.push_back({FrameKind::Visit, t, {}, {}});

    while (!stk.empty()) {
        Frame f = std::move(stk.back());
        stk.pop_back();

        if (f.kind == FrameKind::ApplyLet) {
            std::vector<std::pair<const TermVariable*, std::optional<ConstVal>>> saved;
            saved.reserve(f.entries.size());
            for (const auto& [v, new_val] : f.entries) {
                auto it = const_env.find(v);
                if (it != const_env.end()) saved.emplace_back(v, it->second);
                else saved.emplace_back(v, std::nullopt);
                if (new_val.has_value()) const_env[v] = *new_val;
                else const_env.erase(v);
            }
            vis_scopes.emplace_back();
            stk.push_back({FrameKind::RestoreEnv, nullptr, std::move(saved), {}});
            stk.push_back({FrameKind::Visit, f.term, {}, {}});
            continue;
        }
        if (f.kind == FrameKind::RestoreEnv) {
            for (size_t i = f.entries.size(); i > 0; --i) {
                const auto& [v, prev] = f.entries[i - 1];
                if (prev.has_value()) const_env[v] = *prev;
                else const_env.erase(v);
            }
            if (vis_scopes.size() > 1) vis_scopes.pop_back();
            continue;
        }
        if (f.kind == FrameKind::EnterDef) {
            if (def_depth >= 64) {
                res.supported = false;
                return res;
            }
            ++def_depth;
            ConstEnv prev = std::move(const_env);
            const_env = std::move(f.full_env);
            vis_scopes.emplace_back();
            stk.push_back({FrameKind::PopScope, nullptr, {}, std::move(prev)});
            stk.push_back({FrameKind::Visit, f.term, {}, {}});
            continue;
        }
        if (f.kind == FrameKind::PopScope) {
            const_env = std::move(f.full_env);
            if (def_depth > 0) --def_depth;
            if (vis_scopes.size() > 1) vis_scopes.pop_back();
            continue;
        }

        const Term* t = f.term;
        while (t && t->is_annotated()) t = t->as_annot()->subterm();
        if (!t) continue;
        if (!vis_scopes.back().insert(t).second) continue;

        if (!check_sort(t->sort())) {
            res.supported = false;
            return res;
        }

        switch (t->kind()) {
            case TermKind::Annotated:
            case TermKind::Constant:
            case TermKind::Variable:
                break;
            case TermKind::Match:
                res.supported = false;
                return res;
            case TermKind::Lambda: {
                if (!allow_lambda) {
                    res.supported = false;
                    return res;
                }
                const auto* lm = t->as_lambda();
                std::vector<std::pair<const TermVariable*, std::optional<ConstVal>>> shadow;
                for (TermVariable* tv : lm->variables()) {
                    if (!check_sort(tv->sort())) {
                        res.supported = false;
                        return res;
                    }
                    if (const_env.count(tv)) shadow.emplace_back(tv, std::nullopt);
                }
                if (!shadow.empty()) {
                    stk.push_back({FrameKind::ApplyLet, lm->subterm(), std::move(shadow), {}});
                } else {
                    stk.push_back({FrameKind::Visit, lm->subterm(), {}, {}});
                }
                break;
            }
            case TermKind::Quantified: {
                if (!allow_quant) {
                    res.supported = false;
                    return res;
                }
                res.saw_quant = true;
                const auto* q = t->as_quant();
                std::vector<std::pair<const TermVariable*, std::optional<ConstVal>>> shadow;
                for (TermVariable* tv : q->variables()) {
                    if (!check_sort(tv->sort())) {
                        res.supported = false;
                        return res;
                    }
                    if (const_env.count(tv)) shadow.emplace_back(tv, std::nullopt);
                }
                if (!shadow.empty()) {
                    stk.push_back({FrameKind::ApplyLet, q->subformula(), std::move(shadow), {}});
                } else {
                    stk.push_back({FrameKind::Visit, q->subformula(), {}, {}});
                }
                break;
            }
            case TermKind::Let: {
                const auto* lt = t->as_let();
                auto vars = lt->variables();
                auto vals = lt->values();
                std::vector<std::pair<const TermVariable*, std::optional<ConstVal>>> new_bindings;
                std::vector<const Term*> non_num_vals;
                non_num_vals.reserve(vals.size());

                for (size_t i = 0; i < vars.size() && i < vals.size(); ++i) {
                    Term* v = vals[i];
                    if (v && v->sort()->real_sort()->is_numeric_sort()) {
                        Rational r;
                        if (!eval_const_rat(v, r, const_env, nullptr, 0)) {
                            res.supported = false;
                            return res;
                        }
                        new_bindings.emplace_back(vars[i], ConstVal(std::move(r)));
                    } else {
                        ConstVal cv;
                        if (v && eval_const_val_impl(v, cv, const_env, nullptr, 0)) {
                            new_bindings.emplace_back(vars[i], std::move(cv));
                        } else if (const_env.count(vars[i])) {
                            new_bindings.emplace_back(vars[i], std::nullopt);
                        }
                        if (v) non_num_vals.push_back(v);
                    }
                }

                // Push subterm (with ApplyLet if env changes) BEFORE non_num_vals so LIFO pops
                // non_num_vals under the outer const_env first.
                if (!new_bindings.empty()) {
                    stk.push_back({FrameKind::ApplyLet, lt->subterm(), std::move(new_bindings), {}});
                } else {
                    stk.push_back({FrameKind::Visit, lt->subterm(), {}, {}});
                }
                for (const Term* nv : non_num_vals) {
                    stk.push_back({FrameKind::Visit, nv, {}, {}});
                }
                break;
            }
            case TermKind::Application: {
                const auto* app = t->as_app();
                FunctionSymbol* fn = app->function();
                std::string_view nm = fn->name();

                if (fn->is_defined() && fn->definition()) {
                    ConstEnv def_env;
                    auto dvars = fn->definition_vars();
                    std::vector<const Term*> non_num_args;
                    non_num_args.reserve(app->num_params());
                    for (size_t i = 0; i < app->num_params(); ++i) {
                        Term* arg = app->param(i);
                        const Sort* ps = (i < dvars.size()) ? dvars[i]->sort()->real_sort()
                                                            : (arg ? arg->sort()->real_sort() : nullptr);
                        if (ps && (ps->is_real_sort() || ps->is_int_sort())) {
                            Rational r;
                            if (!eval_const_rat(arg, r, const_env, nullptr, 0)) {
                                res.supported = false;
                                return res;
                            }
                            if (i < dvars.size()) def_env.emplace(dvars[i], ConstVal(std::move(r)));
                        } else {
                            if (ps && !check_sort(ps)) {
                                res.supported = false;
                                return res;
                            }
                            ConstVal cv;
                            if (arg && i < dvars.size() &&
                                eval_const_val_impl(arg, cv, const_env, nullptr, 0)) {
                                def_env.emplace(dvars[i], std::move(cv));
                            }
                            if (arg) non_num_args.push_back(arg);
                        }
                    }
                    if (!def_env.empty() || !const_env.empty()) {
                        stk.push_back({FrameKind::EnterDef, fn->definition(), {}, std::move(def_env)});
                    } else {
                        stk.push_back({FrameKind::Visit, fn->definition(), {}, {}});
                    }
                    for (const Term* na : non_num_args) {
                        stk.push_back({FrameKind::Visit, na, {}, {}});
                    }
                    break;
                }

                if (fn->is_intern() && is_forbidden_op(nm)) {
                    res.supported = false;
                    return res;
                }
                if (fn->is_intern() && nm == smtlib::TO_FP && app->num_params() == 2) {
                    const Sort* s1 = app->param(1)->sort()->real_sort();
                    if (s1->is_real_sort() || s1->is_int_sort()) {
                        Rational tmp;
                        if (!eval_const_rat(app->param(1), tmp, const_env, nullptr, 0)) {
                            res.supported = false;
                            return res;
                        }
                        if (!check_sort(fn->return_sort())) {
                            res.supported = false;
                            return res;
                        }
                        stk.push_back({FrameKind::Visit, app->param(0), {}, {}});
                        break;
                    }
                }
                if (!check_sort(fn->return_sort())) {
                    res.supported = false;
                    return res;
                }
                for (const Sort* ps : fn->param_sorts()) {
                    if (!check_sort(ps)) {
                        res.supported = false;
                        return res;
                    }
                }
                for (Term* p : app->parameters()) {
                    if (p) stk.push_back({FrameKind::Visit, p, {}, {}});
                }
                break;
            }
        }
    }
    return res;
}

bool is_fp_operator_name(std::string_view name) noexcept {
    return name == smtlib::FP
        || name == smtlib::FP_ABS
        || name == smtlib::FP_NEG
        || name == smtlib::FP_ADD
        || name == smtlib::FP_SUB
        || name == smtlib::FP_MUL
        || name == smtlib::FP_DIV
        || name == smtlib::FP_FMA
        || name == smtlib::FP_SQRT
        || name == smtlib::FP_REM
        || name == smtlib::FP_RTI
        || name == smtlib::FP_MIN
        || name == smtlib::FP_MAX
        || name == smtlib::FP_LEQ
        || name == smtlib::FP_LT
        || name == smtlib::FP_GEQ
        || name == smtlib::FP_GT
        || name == smtlib::FP_EQ
        || name == smtlib::FP_IS_NORMAL
        || name == smtlib::FP_IS_SUBNORMAL
        || name == smtlib::FP_IS_ZERO
        || name == smtlib::FP_IS_INFINITE
        || name == smtlib::FP_IS_NAN
        || name == smtlib::FP_IS_NEGATIVE
        || name == smtlib::FP_IS_POSITIVE
        || name == smtlib::TO_FP
        || name == smtlib::TO_FP_UNSIGNED
        || name == smtlib::FP_TO_UBV
        || name == smtlib::FP_TO_SBV
        || name == smtlib::FP_TO_REAL;
}

Term* rewrite_fp_eq(Theory& th, Term* a, Term* b) {
    if (a == b) return th.true_term();
    const Sort* sa = a->sort()->real_sort();
    if (sa->is_rm_sort()) {
        RoundingMode r1, r2;
        if (Theory::is_rm_const(a, &r1) && Theory::is_rm_const(b, &r2)) {
            return (r1 == r2) ? th.true_term() : th.false_term();
        }
        return nullptr;
    }
    if (!sa->is_fp_sort()) return nullptr;

    FpValue fa(2, 2, BigInt::zero()), fb(2, 2, BigInt::zero());
    bool ca = get_fp_constant(a, fa);
    bool cb = get_fp_constant(b, fb);
    if (ca && cb) {
        return (fa == fb) ? th.true_term() : th.false_term();
    }

    // (= (fp.neg x) (fp.neg y)) -> (= x y)
    if (is_app_named(a, smtlib::FP_NEG) && is_app_named(b, smtlib::FP_NEG)) {
        Term* x = static_cast<ApplicationTerm*>(a)->parameters()[0];
        Term* y = static_cast<ApplicationTerm*>(b)->parameters()[0];
        if (Term* r = rewrite_fp_eq(th, x, y)) return r;
        return th.mk_eq(x, y);
    }
    // (= (fp.neg x) const) -> (= x (fp.neg const))
    if (is_app_named(a, smtlib::FP_NEG) && cb) {
        Term* x = static_cast<ApplicationTerm*>(a)->parameters()[0];
        Term* neg_b = mk_fp_constant(th, fb.fp_neg());
        if (Term* r = rewrite_fp_eq(th, x, neg_b)) return r;
        return th.mk_eq(x, neg_b);
    }
    if (ca && is_app_named(b, smtlib::FP_NEG)) {
        Term* y = static_cast<ApplicationTerm*>(b)->parameters()[0];
        Term* neg_a = mk_fp_constant(th, fa.fp_neg());
        if (Term* r = rewrite_fp_eq(th, neg_a, y)) return r;
        return th.mk_eq(neg_a, y);
    }
    return nullptr;
}

Term* rewrite_fp_app(Theory& th, FunctionSymbol* fn, std::span<Term* const> args) {
    if (!fn || !fn->is_intern()) return nullptr;
    std::string_view name = fn->name();
    if (!is_fp_operator_name(name)) return nullptr;

    auto mk_bool = [&](bool v) -> Term* {
        return v ? th.true_term() : th.false_term();
    };

    // (fp sign exp sig) -> ((_ to_fp eb sb) (concat sign (concat exp sig)))
    if (name == smtlib::FP && args.size() == 3) {
        BigInt s_v, e_v, m_v;
        uint32_t s_w = 0, e_w = 0, m_w = 0;
        if (get_bv_const(args[0], s_v, s_w) && get_bv_const(args[1], e_v, e_w)
            && get_bv_const(args[2], m_v, m_w)) {
            return mk_fp_constant(
                th, FpValue::from_components(!s_v.is_zero(), e_w, e_v, m_w, m_v));
        }
        uint32_t eb = args[1]->sort()->bitvec_width();
        uint32_t sb = args[2]->sort()->bitvec_width() + 1;
        Term* em_args[2] = {args[1], args[2]};
        Term* em = th.term(smtlib::CONCAT, em_args);
        Term* all_args[2] = {args[0], em};
        Term* packed = th.term(smtlib::CONCAT, all_args);
        std::string ebs = std::to_string(eb);
        std::string sbs = std::to_string(sb);
        std::string_view idx[2] = {ebs, sbs};
        Term* tofp_args[1] = {packed};
        return th.term(smtlib::TO_FP, idx, nullptr, tofp_args);
    }

    // (fp.abs a)
    if (name == smtlib::FP_ABS && args.size() == 1) {
        FpValue fa(2, 2, BigInt::zero());
        if (get_fp_constant(args[0], fa)) {
            return mk_fp_constant(th, fa.fp_abs());
        }
        if (is_app_named(args[0], smtlib::FP_ABS) || is_app_named(args[0], smtlib::FP_NEG)) {
            Term* inner = static_cast<ApplicationTerm*>(args[0])->parameters()[0];
            Term* r_args[1] = {inner};
            return rewrite_fp_app(th, fn, r_args);
        }
        return th.term(fn, args);
    }

    // (fp.neg a)
    if (name == smtlib::FP_NEG && args.size() == 1) {
        FpValue fa(2, 2, BigInt::zero());
        if (get_fp_constant(args[0], fa)) {
            return mk_fp_constant(th, fa.fp_neg());
        }
        if (is_app_named(args[0], smtlib::FP_NEG)) {
            return static_cast<ApplicationTerm*>(args[0])->parameters()[0];
        }
        return th.term(fn, args);
    }

    // Classification predicates
    if (args.size() == 1
        && (name == smtlib::FP_IS_NORMAL || name == smtlib::FP_IS_SUBNORMAL
            || name == smtlib::FP_IS_ZERO || name == smtlib::FP_IS_INFINITE
            || name == smtlib::FP_IS_NAN || name == smtlib::FP_IS_NEGATIVE
            || name == smtlib::FP_IS_POSITIVE)) {
        FpValue fa(2, 2, BigInt::zero());
        if (get_fp_constant(args[0], fa)) {
            if (name == smtlib::FP_IS_NORMAL) return mk_bool(fa.is_normal());
            if (name == smtlib::FP_IS_SUBNORMAL) return mk_bool(fa.is_subnormal());
            if (name == smtlib::FP_IS_ZERO) return mk_bool(fa.is_zero());
            if (name == smtlib::FP_IS_INFINITE) return mk_bool(fa.is_inf());
            if (name == smtlib::FP_IS_NAN) return mk_bool(fa.is_nan());
            if (name == smtlib::FP_IS_NEGATIVE) return mk_bool(fa.is_neg());
            return mk_bool(fa.is_pos());
        }
        // Strip fp.abs / fp.neg for sign-invariant predicates
        if (name != smtlib::FP_IS_NEGATIVE && name != smtlib::FP_IS_POSITIVE
            && (is_app_named(args[0], smtlib::FP_ABS) || is_app_named(args[0], smtlib::FP_NEG))) {
            Term* inner = static_cast<ApplicationTerm*>(args[0])->parameters()[0];
            Term* r_args[1] = {inner};
            return rewrite_fp_app(th, fn, r_args);
        }
        return th.term(fn, args);
    }

    // Helper for binary fp.leq / fp.lt
    auto rewrite_binary_leq = [&](Term* a, Term* b) -> Term* {
        FpValue fa(2, 2, BigInt::zero()), fb(2, 2, BigInt::zero());
        if (get_fp_constant(a, fa) && get_fp_constant(b, fb)) {
            return mk_bool(fa.fp_leq(fb));
        }
        if (a == b) {
            Term* isnan = mk_fp_unop(th, smtlib::FP_IS_NAN, a);
            if (isnan->kind() == TermKind::Application) {
                auto* iapp = static_cast<ApplicationTerm*>(isnan);
                isnan = rewrite_fp_app(th, iapp->function(), iapp->parameters());
            }
            return th.mk_not(isnan);
        }
        return mk_fp_binop(th, smtlib::FP_LEQ, a, b);
    };

    auto rewrite_binary_lt = [&](Term* a, Term* b) -> Term* {
        if (a == b) return th.false_term();
        FpValue fa(2, 2, BigInt::zero()), fb(2, 2, BigInt::zero());
        if (get_fp_constant(a, fa) && get_fp_constant(b, fb)) {
            return mk_bool(fa.fp_lt(fb));
        }
        return mk_fp_binop(th, smtlib::FP_LT, a, b);
    };

    auto rewrite_binary_fpeq = [&](Term* a, Term* b) -> Term* {
        if (a->id() > b->id()) std::swap(a, b);
        FpValue fa(2, 2, BigInt::zero()), fb(2, 2, BigInt::zero());
        if (get_fp_constant(a, fa) && get_fp_constant(b, fb)) {
            return mk_bool(fa.fp_eq(fb));
        }
        auto mk_rewritten_pred = [&](std::string_view pname, Term* x) -> Term* {
            Term* p = mk_fp_unop(th, pname, x);
            if (p->kind() == TermKind::Application) {
                auto* papp = static_cast<ApplicationTerm*>(p);
                p = rewrite_fp_app(th, papp->function(), papp->parameters());
            }
            return p;
        };
        if (a == b) {
            return th.mk_not(mk_rewritten_pred(smtlib::FP_IS_NAN, a));
        }
        // Bitwuzla FP_EQUAL_ELIM:
        // (and (not (fp.isNaN a)) (not (fp.isNaN b))
        //      (or (= a b) (and (fp.isZero a) (fp.isZero b))))
        Term* not_nan_a = th.mk_not(mk_rewritten_pred(smtlib::FP_IS_NAN, a));
        Term* not_nan_b = th.mk_not(mk_rewritten_pred(smtlib::FP_IS_NAN, b));
        Term* eq_ab = rewrite_fp_eq(th, a, b);
        if (!eq_ab) eq_ab = th.mk_eq(a, b);
        Term* both_zero = th.mk_and(mk_rewritten_pred(smtlib::FP_IS_ZERO, a),
                                    mk_rewritten_pred(smtlib::FP_IS_ZERO, b));
        return th.mk_and(th.mk_and(not_nan_a, not_nan_b), th.mk_or(eq_ab, both_zero));
    };

    // Chainable comparisons: fp.leq, fp.lt, fp.geq, fp.gt, fp.eq
    if (name == smtlib::FP_LEQ && args.size() >= 2) {
        if (args.size() == 2) return rewrite_binary_leq(args[0], args[1]);
        std::vector<Term*> conj;
        conj.reserve(args.size() - 1);
        for (size_t i = 0; i + 1 < args.size(); ++i) {
            conj.push_back(rewrite_binary_leq(args[i], args[i + 1]));
        }
        return th.mk_and(conj);
    }
    if (name == smtlib::FP_LT && args.size() >= 2) {
        if (args.size() == 2) return rewrite_binary_lt(args[0], args[1]);
        std::vector<Term*> conj;
        conj.reserve(args.size() - 1);
        for (size_t i = 0; i + 1 < args.size(); ++i) {
            conj.push_back(rewrite_binary_lt(args[i], args[i + 1]));
        }
        return th.mk_and(conj);
    }
    if (name == smtlib::FP_GEQ && args.size() >= 2) {
        if (args.size() == 2) return rewrite_binary_leq(args[1], args[0]);
        std::vector<Term*> conj;
        conj.reserve(args.size() - 1);
        for (size_t i = 0; i + 1 < args.size(); ++i) {
            conj.push_back(rewrite_binary_leq(args[i + 1], args[i]));
        }
        return th.mk_and(conj);
    }
    if (name == smtlib::FP_GT && args.size() >= 2) {
        if (args.size() == 2) return rewrite_binary_lt(args[1], args[0]);
        std::vector<Term*> conj;
        conj.reserve(args.size() - 1);
        for (size_t i = 0; i + 1 < args.size(); ++i) {
            conj.push_back(rewrite_binary_lt(args[i + 1], args[i]));
        }
        return th.mk_and(conj);
    }
    if (name == smtlib::FP_EQ && args.size() >= 2) {
        if (args.size() == 2) return rewrite_binary_fpeq(args[0], args[1]);
        std::vector<Term*> conj;
        conj.reserve(args.size() - 1);
        for (size_t i = 0; i + 1 < args.size(); ++i) {
            conj.push_back(rewrite_binary_fpeq(args[i], args[i + 1]));
        }
        return th.mk_and(conj);
    }

    // (fp.sub rm a b) -> (fp.add rm a (fp.neg b))
    if (name == smtlib::FP_SUB && args.size() == 3) {
        Term* neg_b_raw = mk_fp_unop(th, smtlib::FP_NEG, args[2]);
        Term* neg_b = neg_b_raw;
        if (neg_b_raw->kind() == TermKind::Application) {
            auto* napp = static_cast<ApplicationTerm*>(neg_b_raw);
            if (Term* r = rewrite_fp_app(th, napp->function(), napp->parameters())) neg_b = r;
        }
        Term* add_raw = mk_fp_ternop(th, smtlib::FP_ADD, args[0], args[1], neg_b);
        if (add_raw->kind() == TermKind::Application) {
            auto* aapp = static_cast<ApplicationTerm*>(add_raw);
            if (Term* r = rewrite_fp_app(th, aapp->function(), aapp->parameters())) return r;
        }
        return add_raw;
    }

    // (fp.add / fp.mul / fp.div rm a b)
    if ((name == smtlib::FP_ADD || name == smtlib::FP_MUL || name == smtlib::FP_DIV)
        && args.size() == 3) {
        Term* a = args[1];
        Term* b = args[2];
        if ((name == smtlib::FP_ADD || name == smtlib::FP_MUL) && a->id() > b->id()) {
            std::swap(a, b);
        }
        RoundingMode rm;
        FpValue fa(2, 2, BigInt::zero()), fb(2, 2, BigInt::zero());
        if (Theory::is_rm_const(args[0], &rm) && get_fp_constant(a, fa)
            && get_fp_constant(b, fb)) {
            if (name == smtlib::FP_ADD) return mk_fp_constant(th, fa.fp_add(rm, fb));
            if (name == smtlib::FP_MUL) return mk_fp_constant(th, fa.fp_mul(rm, fb));
            return mk_fp_constant(th, fa.fp_div(rm, fb));
        }
        Term* norm_args[3] = {args[0], a, b};
        return th.term(fn, norm_args);
    }

    // (fp.fma rm a b c)
    if (name == smtlib::FP_FMA && args.size() == 4) {
        Term* a = args[1];
        Term* b = args[2];
        if (a->id() > b->id()) std::swap(a, b);
        RoundingMode rm;
        FpValue fa(2, 2, BigInt::zero()), fb(2, 2, BigInt::zero()), fc(2, 2, BigInt::zero());
        if (Theory::is_rm_const(args[0], &rm) && get_fp_constant(a, fa)
            && get_fp_constant(b, fb) && get_fp_constant(args[3], fc)) {
            return mk_fp_constant(th, fa.fp_fma(rm, fb, fc));
        }
        Term* norm_args[4] = {args[0], a, b, args[3]};
        return th.term(fn, norm_args);
    }

    // (fp.sqrt rm a) / (fp.roundToIntegral rm a)
    if ((name == smtlib::FP_SQRT || name == smtlib::FP_RTI) && args.size() == 2) {
        RoundingMode rm;
        FpValue fa(2, 2, BigInt::zero());
        if (Theory::is_rm_const(args[0], &rm) && get_fp_constant(args[1], fa)) {
            if (name == smtlib::FP_SQRT) return mk_fp_constant(th, fa.fp_sqrt(rm));
            return mk_fp_constant(th, fa.fp_rti(rm));
        }
        return th.term(fn, args);
    }

    // (fp.min a b) / (fp.max a b) -- preserve partiality on (+0, -0) / (-0, +0)!
    if ((name == smtlib::FP_MIN || name == smtlib::FP_MAX) && args.size() == 2) {
        if (args[0] == args[1]) return args[0];
        FpValue fa(2, 2, BigInt::zero()), fb(2, 2, BigInt::zero());
        if (get_fp_constant(args[0], fa) && get_fp_constant(args[1], fb)) {
            if (!FpValue::is_min_max_unspecified(fa, fb)) {
                return mk_fp_constant(
                    th, (name == smtlib::FP_MIN) ? fa.fp_min(fb) : fa.fp_max(fb));
            }
        }
        return th.term(fn, args);
    }

    // (fp.rem a b)
    if (name == smtlib::FP_REM && args.size() == 2) {
        FpValue fa(2, 2, BigInt::zero()), fb(2, 2, BigInt::zero());
        if (get_fp_constant(args[0], fa) && get_fp_constant(args[1], fb)) {
            return mk_fp_constant(th, fa.fp_rem(fb));
        }
        // (fp.rem (fp.rem x y) y) -> (fp.rem x y)
        if (is_app_named(args[0], smtlib::FP_REM)) {
            auto* a0 = static_cast<ApplicationTerm*>(args[0]);
            if (a0->parameters()[1] == args[1]) {
                return args[0];
            }
        }
        // (fp.rem a (fp.abs/neg b)) -> (fp.rem a b)
        if (is_app_named(args[1], smtlib::FP_ABS) || is_app_named(args[1], smtlib::FP_NEG)) {
            Term* inner = static_cast<ApplicationTerm*>(args[1])->parameters()[0];
            Term* r_args[2] = {args[0], inner};
            return rewrite_fp_app(th, fn, r_args);
        }
        // (fp.rem (fp.neg a) b) -> (fp.neg (fp.rem a b))
        if (is_app_named(args[0], smtlib::FP_NEG)) {
            Term* inner_a = static_cast<ApplicationTerm*>(args[0])->parameters()[0];
            Term* r_args[2] = {inner_a, args[1]};
            Term* rem = rewrite_fp_app(th, fn, r_args);
            Term* neg = mk_fp_unop(th, smtlib::FP_NEG, rem);
            if (neg->kind() == TermKind::Application) {
                auto* napp = static_cast<ApplicationTerm*>(neg);
                if (Term* r = rewrite_fp_app(th, napp->function(), napp->parameters())) return r;
            }
            return neg;
        }
        return th.term(fn, args);
    }

    // ((_ to_fp eb sb) ...)
    if (name == smtlib::TO_FP && fn->indices().size() == 2) {
        const Sort* ret = fn->return_sort()->real_sort();
        uint32_t eb = ret->fp_exp_width();
        uint32_t sb = ret->fp_sig_width();

        if (args.size() == 1 && args[0]->sort()->real_sort()->is_bitvec_sort()) {
            BigInt bv_val;
            uint32_t bv_w = 0;
            if (get_bv_const(args[0], bv_val, bv_w)) {
                return mk_fp_constant(th, FpValue(eb, sb, bv_val));
            }
            return th.term(fn, args);
        }
        if (args.size() == 2 && args[0]->sort()->real_sort()->is_rm_sort()) {
            const Sort* s1 = args[1]->sort()->real_sort();
            RoundingMode rm;
            bool rm_is_const = Theory::is_rm_const(args[0], &rm);

            if (s1->is_fp_sort()) {
                if (s1->fp_exp_width() == eb && s1->fp_sig_width() == sb) {
                    return args[1];
                }
                FpValue f1(2, 2, BigInt::zero());
                if (rm_is_const && get_fp_constant(args[1], f1)) {
                    return mk_fp_constant(th, FpValue::from_fp(eb, sb, rm, f1));
                }
                return th.term(fn, args);
            }
            if (s1->is_bitvec_sort()) {
                BigInt bv_val;
                uint32_t bv_w = 0;
                if (rm_is_const && get_bv_const(args[1], bv_val, bv_w)) {
                    return mk_fp_constant(th, FpValue::from_sbv(eb, sb, rm, bv_val, bv_w));
                }
                return th.term(fn, args);
            }
            if (s1->is_real_sort() || s1->is_int_sort()) {
                Rational rat;
                if (eval_const_rational(args[1], rat)) {
                    if (rm_is_const) {
                        return mk_fp_constant(th, FpValue::from_rational(eb, sb, rm, rat));
                    }
                    // Symbolic RM with constant Real -> eliminate to 5-way ITE over all RMs.
                    Term* c_rna = mk_fp_constant(th, FpValue::from_rational(eb, sb, RoundingMode::RNA, rat));
                    Term* c_rne = mk_fp_constant(th, FpValue::from_rational(eb, sb, RoundingMode::RNE, rat));
                    Term* c_rtn = mk_fp_constant(th, FpValue::from_rational(eb, sb, RoundingMode::RTN, rat));
                    Term* c_rtp = mk_fp_constant(th, FpValue::from_rational(eb, sb, RoundingMode::RTP, rat));
                    Term* c_rtz = mk_fp_constant(th, FpValue::from_rational(eb, sb, RoundingMode::RTZ, rat));
                    if (c_rna == c_rne && c_rne == c_rtn && c_rtn == c_rtp && c_rtp == c_rtz) {
                        return c_rne;
                    }
                    Term* res = c_rtz;
                    if (c_rtp != res) {
                        res = th.mk_ite(th.mk_eq(args[0], th.rm_const(RoundingMode::RTP)), c_rtp, res);
                    }
                    if (c_rtn != res) {
                        res = th.mk_ite(th.mk_eq(args[0], th.rm_const(RoundingMode::RTN)), c_rtn, res);
                    }
                    if (c_rne != res) {
                        res = th.mk_ite(th.mk_eq(args[0], th.rm_const(RoundingMode::RNE)), c_rne, res);
                    }
                    if (c_rna != res) {
                        res = th.mk_ite(th.mk_eq(args[0], th.rm_const(RoundingMode::RNA)), c_rna, res);
                    }
                    return res;
                }
                return th.term(fn, args);
            }
        }
        return th.term(fn, args);
    }

    // ((_ to_fp_unsigned eb sb) rm bv)
    if (name == smtlib::TO_FP_UNSIGNED && fn->indices().size() == 2 && args.size() == 2) {
        const Sort* ret = fn->return_sort()->real_sort();
        uint32_t eb = ret->fp_exp_width();
        uint32_t sb = ret->fp_sig_width();
        RoundingMode rm;
        BigInt bv_val;
        uint32_t bv_w = 0;
        if (Theory::is_rm_const(args[0], &rm) && get_bv_const(args[1], bv_val, bv_w)) {
            return mk_fp_constant(th, FpValue::from_ubv(eb, sb, rm, bv_val, bv_w));
        }
        return th.term(fn, args);
    }

    // ((_ fp.to_sbv m) rm fp) / ((_ fp.to_ubv m) rm fp) -- preserve partiality!
    if ((name == smtlib::FP_TO_SBV || name == smtlib::FP_TO_UBV) && args.size() == 2) {
        uint32_t bv_w = fn->return_sort()->real_sort()->bitvec_width();
        bool is_signed = (name == smtlib::FP_TO_SBV);
        RoundingMode rm;
        FpValue fa(2, 2, BigInt::zero());
        if (Theory::is_rm_const(args[0], &rm) && get_fp_constant(args[1], fa)) {
            auto bv_opt = fa.to_bv(rm, bv_w, is_signed);
            if (bv_opt.has_value()) {
                return th.bitvec_const(*bv_opt, bv_w);
            }
        }
        return th.term(fn, args);
    }

    // (fp.to_real fp) -- fold finite constants
    if (name == smtlib::FP_TO_REAL && args.size() == 1) {
        FpValue fa(2, 2, BigInt::zero());
        if (get_fp_constant(args[0], fa)) {
            auto q = fa.to_rational();
            if (q.has_value() && th.real_sort() != nullptr) {
                return th.constant(*q, th.real_sort());
            }
        }
        return th.term(fn, args);
    }

    return th.term(fn, args);
}

} // namespace helix::fp
