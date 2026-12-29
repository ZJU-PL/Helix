#pragma once

#include "logic/smtlib_constants.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "proof/resolute_rules.hpp"

#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace helix::resolute_detail {

inline Term* unwrap_annot(Term* t) {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

inline Term* strip_neg(Term* t, bool& is_neg) {
    t = unwrap_annot(t);
    is_neg = false;
    while (t && t->is_application() && t->as_app()->function()->name() == smtlib::NOT &&
           t->as_app()->num_params() == 1) {
        is_neg = !is_neg;
        t = unwrap_annot(t->as_app()->param(0));
    }
    return t;
}

inline Term* norm_lit_term(Theory& th, Term* t) {
    bool neg = false;
    Term* atom = strip_neg(t, neg);
    if (!atom) return t;
    if (atom->is_application() && atom->as_app()->function()->name() == smtlib::EQUALS &&
        atom->as_app()->num_params() == 2) {
        Term* a = atom->as_app()->param(0);
        Term* b = atom->as_app()->param(1);
        if (b->id() < a->id()) atom = th.term(th.get_equals_fun(a->sort()->real_sort()), b, a);
    }
    return neg ? th.term(th.not_fun(), atom) : atom;
}

inline Term* negate_norm_lit(Theory& th, Term* t) {
    bool neg = false;
    Term* atom = strip_neg(t, neg);
    if (!atom) return t;
    if (atom->is_application() && atom->as_app()->function()->name() == smtlib::EQUALS &&
        atom->as_app()->num_params() == 2) {
        Term* a = atom->as_app()->param(0);
        Term* b = atom->as_app()->param(1);
        if (b->id() < a->id()) atom = th.term(th.get_equals_fun(a->sort()->real_sort()), b, a);
    }
    return neg ? atom : th.term(th.not_fun(), atom);
}

inline std::vector<Term*> extract_clause_lits(Theory& th, Term* ct) {
    ct = unwrap_annot(ct);
    if (!ct || ct == th.false_term()) return {};
    std::vector<Term*> out;
    if (ct->is_application() && ct->as_app()->function()->name() == smtlib::OR) {
        for (Term* p : ct->as_app()->parameters()) {
            out.push_back(norm_lit_term(th, p));
        }
        return out;
    }
    out.push_back(norm_lit_term(th, ct));
    return out;
}

inline std::vector<Term*> extract_raw_clause_lits(Term* ct) {
    ct = unwrap_annot(ct);
    if (!ct) return {};
    std::vector<Term*> out;
    if (ct->is_application() && ct->as_app()->function()->name() == smtlib::OR) {
        for (Term* p : ct->as_app()->parameters()) out.push_back(unwrap_annot(p));
        return out;
    }
    out.push_back(ct);
    return out;
}

inline bool is_eq_pair(Term* t, Term*& a, Term*& b) {
    t = unwrap_annot(t);
    if (t && t->is_application() && t->as_app()->function()->name() == smtlib::EQUALS &&
        t->as_app()->num_params() == 2) {
        a = t->as_app()->param(0);
        b = t->as_app()->param(1);
        return true;
    }
    return false;
}

inline bool is_app_named(Term* t, std::string_view name) {
    t = unwrap_annot(t);
    return t && t->is_application() && t->as_app()->function()->name() == name;
}

inline bool is_store_term(Term* t, Term*& base, Term*& idx, Term*& val) {
    t = unwrap_annot(t);
    if (t && t->is_application() && t->as_app()->function()->name() == smtlib::STORE &&
        t->as_app()->num_params() == 3) {
        base = t->as_app()->param(0);
        idx = t->as_app()->param(1);
        val = t->as_app()->param(2);
        return true;
    }
    return false;
}

inline bool is_select_term(Term* t, Term*& arr, Term*& idx) {
    t = unwrap_annot(t);
    if (t && t->is_application() && t->as_app()->function()->name() == smtlib::SELECT &&
        t->as_app()->num_params() == 2) {
        arr = t->as_app()->param(0);
        idx = t->as_app()->param(1);
        return true;
    }
    return false;
}

inline bool is_const_arr_term(Term* t, Term*& val) {
    t = unwrap_annot(t);
    if (t && t->is_application() && t->as_app()->function()->name() == smtlib::CONST_SYM &&
        t->as_app()->num_params() == 1) {
        val = t->as_app()->param(0);
        return true;
    }
    return false;
}

// Core / propositional / CC / ITE-proxy verifiers (resolute_rules_prop.cpp)
bool check_local_cc(Theory& th, const std::vector<Term*>& clause_lits);
bool check_tautology_clause(Theory& th, const std::vector<Term*>& lits);
bool verify_core_axiom(Theory& th, ResoluteRule rule, const std::vector<Term*>& lits,
                       const std::vector<std::pair<Term*, Term*>>* aux_defs,
                       std::string& out_error);
bool verify_ite_proxy_clause(Theory& th, const std::vector<Term*>& lits,
                             const std::vector<std::pair<Term*, Term*>>* aux_defs);

// Arithmetic / Farkas verifiers (resolute_rules_arith.cpp)
bool verify_farkas_clause(Theory& th, const std::vector<Term*>& lits,
                          const std::string& coeff_str, std::string& out_error);
bool verify_arith_axiom(ResoluteRule rule, const std::vector<Term*>& lits, std::string& out_error);

// Array / DataType / BitVector verifiers (resolute_rules_theory.cpp)
bool verify_array_axiom(ResoluteRule rule, const std::vector<Term*>& lits, std::string& out_error);
bool verify_dt_axiom(Theory& th, ResoluteRule rule, const std::vector<Term*>& lits, std::string& out_error);
bool verify_bv_axiom(ResoluteRule rule, const std::vector<Term*>& lits, std::string& out_error);

} // namespace helix::resolute_detail
