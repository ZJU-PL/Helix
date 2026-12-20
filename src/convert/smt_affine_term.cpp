#include "convert/smt_affine_term.hpp"
#include "logic/smtlib_constants.hpp"

#include <algorithm>
#include <vector>

namespace smtinterpol {

SMTAffineTerm::SMTAffineTerm(Term* t) {
    *this = from_term(t);
}

SMTAffineTerm::SMTAffineTerm(Rational coeff, Term* t) {
    add(coeff, t);
}

SMTAffineTerm SMTAffineTerm::from_term(Term* t) {
    SMTAffineTerm res;
    if (t->is_constant()) {
        res.add(t->as_const()->rational());
        return res;
    }
    if (t->is_application()) {
        auto* app = t->as_app();
        std::string_view fn = app->function()->name();
        if (fn == smtlib::TO_REAL && app->num_params() == 1) {
            return from_term(app->param(0));
        }
        if (fn == smtlib::PLUS) {
            for (Term* p : app->parameters()) res.add(from_term(p));
            return res;
        }
        if (fn == smtlib::MINUS) {
            if (app->num_params() == 1) {
                res = from_term(app->param(0));
                res.negate();
                return res;
            }
            res = from_term(app->param(0));
            for (size_t i = 1; i < app->num_params(); ++i) {
                res.add(Rational::mone(), from_term(app->param(i)));
            }
            return res;
        }
        if (fn == smtlib::MUL) {
            Rational factor = Rational::one();
            std::vector<Term*> non_const;
            for (Term* p : app->parameters()) {
                SMTAffineTerm sub = from_term(p);
                if (sub.is_constant()) {
                    factor = factor.mul(sub.constant());
                } else {
                    non_const.push_back(p);
                }
            }
            if (factor.is_zero()) return SMTAffineTerm();
            if (non_const.empty()) {
                res.add(factor);
                return res;
            }
            if (non_const.size() == 1) {
                res = from_term(non_const[0]);
                res.mul(factor);
                return res;
            }
            // Non-linear term: keep opaque
            res.add(factor, t);
            return res;
        }
        if (fn == smtlib::DIVIDE && app->num_params() >= 2) {
            bool all_const_den = true;
            Rational div_factor = Rational::one();
            for (size_t i = 1; i < app->num_params(); ++i) {
                SMTAffineTerm d = from_term(app->param(i));
                if (!d.is_constant() || d.constant().is_zero()) {
                    all_const_den = false;
                    break;
                }
                div_factor = div_factor.mul(d.constant());
            }
            if (all_const_den) {
                res = from_term(app->param(0));
                res.mul(div_factor.inverse());
                return res;
            }
        }
    }
    res.add(Rational::one(), t);
    return res;
}

void SMTAffineTerm::add(const Rational& c) {
    constant_ = constant_.add(c);
}

void SMTAffineTerm::add(const Rational& coeff, Term* t) {
    if (coeff.is_zero()) return;
    if (t->is_constant()) {
        constant_ = constant_.add(coeff.mul(t->as_const()->rational()));
        return;
    }
    if (Rational* cur = summands_.find_ptr(t)) {
        Rational sum = cur->add(coeff);
        if (sum.is_zero()) summands_.erase(t);
        else *cur = sum;
    } else {
        summands_.put(t, coeff);
    }
}

void SMTAffineTerm::add(const SMTAffineTerm& other) {
    constant_ = constant_.add(other.constant_);
    for (const auto& e : other.summands_) {
        add(e.value, e.key);
    }
}

void SMTAffineTerm::add(const Rational& factor, const SMTAffineTerm& other) {
    if (factor.is_zero()) return;
    constant_ = constant_.add(factor.mul(other.constant_));
    for (const auto& e : other.summands_) {
        add(factor.mul(e.value), e.key);
    }
}

void SMTAffineTerm::mul(const Rational& factor) {
    if (factor.is_zero()) {
        clear();
        return;
    }
    if (factor.is_one()) return;
    constant_ = constant_.mul(factor);
    for (auto& e : summands_) {
        e.value = e.value.mul(factor);
    }
}

void SMTAffineTerm::negate() {
    constant_ = constant_.negate();
    for (auto& e : summands_) {
        e.value = e.value.negate();
    }
}

void SMTAffineTerm::clear() {
    summands_.clear();
    constant_ = Rational::zero();
}

Rational SMTAffineTerm::gcd_coeffs() const {
    Rational g = Rational::zero();
    for (const auto& e : summands_) {
        g = g.gcd(e.value);
    }
    return g;
}

Rational SMTAffineTerm::normalize_gcd() {
    if (summands_.empty()) return Rational::one();
    Rational g = gcd_coeffs();
    if (g.is_zero()) return Rational::one();
    Rational inv = g.inverse();
    mul(inv);
    return g;
}

Rational SMTAffineTerm::normalize_to_int() {
    BigInt lcm_den(1);
    for (const auto& e : summands_) {
        if (!e.value.is_integral()) {
            lcm_den = BigInt::lcm(lcm_den, e.value.denominator());
        }
    }
    if (!constant_.is_integral()) {
        lcm_den = BigInt::lcm(lcm_den, constant_.denominator());
    }
    Rational factor = Rational::value_of(lcm_den);
    if (!factor.is_one()) mul(factor);
    return factor;
}

bool SMTAffineTerm::is_integral() const noexcept {
    if (!constant_.is_integral()) return false;
    for (const auto& e : summands_) {
        if (!e.value.is_integral()) return false;
    }
    return true;
}

Term* SMTAffineTerm::to_term(Theory& theory, Sort* sort) const {
    if (summands_.empty()) {
        return theory.constant(constant_, sort);
    }
    std::vector<Term*> parts;
    parts.reserve(summands_.size() + 1);
    for (const auto& e : summands_) {
        Term* t = e.key;
        if (sort->is_real_sort() && t->sort()->is_int_sort()) {
            t = theory.promote_to_real(t);
        }
        if (e.value.is_one()) {
            parts.push_back(t);
        } else {
            Term* c = theory.constant(e.value, sort);
            Sort* a2[2] = {sort, sort};
            FunctionSymbol* mul_f = theory.get_function(smtlib::MUL, a2);
            parts.push_back(theory.term(mul_f, c, t));
        }
    }
    if (!constant_.is_zero()) {
        parts.push_back(theory.constant(constant_, sort));
    }
    if (parts.size() == 1) return parts[0];
    Sort* a2[2] = {sort, sort};
    FunctionSymbol* add_f = theory.get_function(smtlib::PLUS, a2);
    return theory.term(add_f, parts);
}

std::string SMTAffineTerm::to_string() const {
    std::string s;
    bool first = true;
    for (const auto& e : summands_) {
        if (!first) s += " + ";
        first = false;
        s += e.value.to_string() + "*" + e.key->to_string_direct();
    }
    if (!constant_.is_zero() || first) {
        if (!first) s += " + ";
        s += constant_.to_string();
    }
    return s;
}

bool SMTAffineTerm::operator==(const SMTAffineTerm& o) const {
    if (constant_ != o.constant_) return false;
    if (summands_.size() != o.summands_.size()) return false;
    for (const auto& e : summands_) {
        const Rational* ov = o.summands_.find_ptr(e.key);
        if (!ov || *ov != e.value) return false;
    }
    return true;
}

} // namespace smtinterpol
