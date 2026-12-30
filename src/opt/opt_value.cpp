#include "opt/opt_value.hpp"
#include "logic/exceptions.hpp"
#include "logic/smtlib_constants.hpp"

#include <sstream>

namespace helix::opt {

namespace {

Sort* resolve_num_sort(Theory& th, bool prefer_int, bool require_real) {
    Sort* is = th.int_sort();
    Sort* rs = th.real_sort();
    if (require_real) {
        return rs;
    }
    if (prefer_int) {
        return is ? is : rs;
    }
    return rs ? rs : is;
}

Term* mk_numeral_auto(Theory& th, const Rational& r, bool prefer_int, Sort* fallback_sort = nullptr) {
    Sort* is = th.int_sort();
    Sort* rs = th.real_sort();
    if (prefer_int && r.is_integral()) {
        if (is) return th.numeral(r.numerator(), is);
        if (rs) return th.constant(r, rs);
    } else if (r.is_integral()) {
        if (rs) return th.constant(r, rs);
        if (is) return th.numeral(r.numerator(), is);
    } else {
        if (rs) return th.constant(r, rs);
    }
    if (fallback_sort && fallback_sort->real_sort()->is_bitvec_sort() &&
        r.is_integral() && !r.is_negative()) {
        return th.bitvec_const(r.numerator(), fallback_sort->real_sort()->bitvec_width());
    }
    throw SMTLIBException("Current logic lacks Int/Real sort required to materialize OptValue term");
}

Term* mk_oo_sym(Theory& th, std::string_view name, Sort* s) {
    FunctionSymbol* fn = th.get_or_create_instantiated_fun(name, {}, {}, s, FunctionSymbol::INTERNAL);
    return th.term(fn);
}

} // namespace

Term* OptValue::to_term(Theory& th, bool prefer_int, Sort* fallback_sort) const {
    if (inf_coeff != 0) {
        Sort* s = resolve_num_sort(th, prefer_int, false);
        if (!s) {
            if (fallback_sort) s = fallback_sort->real_sort();
            else throw SMTLIBException("Current logic lacks numeric sort required for oo term");
        }
        Term* oo = mk_oo_sym(th, "oo", s);
        if (inf_coeff > 0) return oo;
        if (s->is_numeric_sort()) {
            Sort* s2[2] = {s, s};
            return th.term(th.get_function(smtlib::MUL, s2), th.constant(Rational::mone(), s), oo);
        }
        return mk_oo_sym(th, "-oo", s);
    }

    if (eps_coeff == 0) {
        return mk_numeral_auto(th, finite, prefer_int, fallback_sort);
    }

    Sort* rs = th.real_sort();
    if (!rs) {
        throw SMTLIBException("Current logic lacks Real sort required for infinitesimal OptValue term");
    }
    Sort* r2[2] = {rs, rs};
    Term* ep = mk_oo_sym(th, "epsilon", rs);
    Term* eps_term = (eps_coeff > 0)
        ? ep
        : th.term(th.get_function(smtlib::MUL, r2), th.constant(Rational::mone(), rs), ep);
    if (finite.is_zero()) return eps_term;
    Term* b_term = th.constant(finite, rs);
    return th.term(th.get_function(smtlib::PLUS, r2), b_term, eps_term);
}

std::vector<Term*> OptValue::to_vector_terms(Theory& th) const {
    Sort* int_or_real = th.int_sort() ? th.int_sort() : th.real_sort();
    if (!int_or_real) {
        throw SMTLIBException("Current logic lacks Int/Real sort required for OptValue vector");
    }
    auto mk_coeff = [&](int8_t c) -> Term* {
        if (th.int_sort()) return th.numeral(BigInt(static_cast<int64_t>(c)), th.int_sort());
        return th.constant(Rational::value_of(static_cast<int64_t>(c)), int_or_real);
    };
    std::vector<Term*> out;
    out.reserve(3);
    out.push_back(mk_coeff(inf_coeff));
    if (inf_coeff != 0) {
        out.push_back(mk_coeff(0));
        out.push_back(mk_coeff(0));
    } else {
        out.push_back(mk_numeral_auto(th, finite, true));
        out.push_back(mk_coeff(eps_coeff));
    }
    return out;
}

std::string OptValue::format_smt2() const {
    if (inf_coeff > 0) return "oo";
    if (inf_coeff < 0) return "(- oo)";

    auto fmt_rat = [](const Rational& r) -> std::string {
        if (r.is_integral()) {
            BigInt n = r.numerator();
            if (n.is_negative()) return "(- " + n.abs().to_string() + ")";
            return n.to_string();
        }
        BigInt n = r.numerator();
        BigInt d = r.denominator();
        if (n.is_negative()) {
            return "(- (/ " + n.abs().to_string() + " " + d.to_string() + "))";
        }
        return "(/ " + n.to_string() + " " + d.to_string() + ")";
    };

    if (eps_coeff == 0) return fmt_rat(finite);
    std::string ep = (eps_coeff > 0) ? "epsilon" : "(* (- 1) epsilon)";
    if (finite.is_zero()) return ep;
    return "(+ " + fmt_rat(finite) + " " + ep + ")";
}

} // namespace helix::opt
