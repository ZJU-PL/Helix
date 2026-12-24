#include "opt/opt_value.hpp"
#include "logic/smtlib_constants.hpp"

#include <sstream>

namespace helix::opt {

namespace {

Term* mk_numeral_auto(Theory& th, const Rational& r, bool prefer_int) {
    if (prefer_int && r.is_integral()) {
        return th.numeral(r.numerator(), th.int_sort());
    }
    return th.constant(r, r.is_integral() && prefer_int ? th.int_sort() : th.real_sort());
}

Term* mk_oo_sym(Theory& th, std::string_view name, Sort* s) {
    FunctionSymbol* fn = th.get_or_create_instantiated_fun(name, {}, {}, s, FunctionSymbol::INTERNAL);
    return th.term(fn);
}

} // namespace

Term* OptValue::to_term(Theory& th, bool prefer_int) const {
    const bool use_int = (eps_coeff == 0 && (inf_coeff != 0 ? prefer_int : (prefer_int && finite.is_integral())));
    Sort* s = use_int ? th.int_sort() : th.real_sort();
    Sort* s2[2] = {s, s};

    if (inf_coeff != 0) {
        Term* oo = mk_oo_sym(th, "oo", s);
        if (inf_coeff > 0) return oo;
        return th.term(th.get_function(smtlib::MUL, s2), th.constant(Rational::mone(), s), oo);
    }

    if (eps_coeff == 0) {
        return mk_numeral_auto(th, finite, prefer_int);
    }

    Sort* rs = th.real_sort();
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
    std::vector<Term*> out;
    out.reserve(3);
    out.push_back(th.numeral(BigInt(static_cast<int64_t>(inf_coeff)), th.int_sort()));
    if (inf_coeff != 0) {
        out.push_back(th.numeral(BigInt(0), th.int_sort()));
        out.push_back(th.numeral(BigInt(0), th.int_sort()));
    } else {
        out.push_back(mk_numeral_auto(th, finite, true));
        out.push_back(th.numeral(BigInt(static_cast<int64_t>(eps_coeff)), th.int_sort()));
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
