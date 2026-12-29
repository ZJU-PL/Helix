#pragma once

#include "convert/bv_to_int.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term.hpp"

#include <string_view>
#include <unordered_set>
#include <vector>

namespace helix {

inline Term* unwrap_annot_local(Term* t) {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

inline bool is_eq_pair_local(Term* t, Term*& lhs, Term*& rhs) {
    t = unwrap_annot_local(t);
    if (!t || !t->is_application() || t->as_app()->function()->name() != smtlib::EQUALS ||
        t->as_app()->num_params() != 2) {
        return false;
    }
    lhs = unwrap_annot_local(t->as_app()->param(0));
    rhs = unwrap_annot_local(t->as_app()->param(1));
    return true;
}

inline bool term_contains_bv_sort(Term* root) {
    if (!root) return false;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
    std::vector<Term*> st{root};
    while (!st.empty()) {
        Term* t = st.back(); st.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (BvToIntUtils::sort_has_bv(t->sort())) return true;
        if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) st.push_back(p);
        } else if (t->is_quantified()) {
            for (TermVariable* v : t->as_quant()->variables()) {
                if (BvToIntUtils::sort_has_bv(v->sort())) return true;
            }
            st.push_back(t->as_quant()->subformula());
        } else if (t->is_let()) {
            st.push_back(t->as_let()->subterm());
            for (Term* v : t->as_let()->values()) st.push_back(v);
        } else if (t->is_annotated()) {
            st.push_back(t->as_annot()->subterm());
        }
    }
    return false;
}

} // namespace helix
