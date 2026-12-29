#pragma once

#include "logic/function_symbol.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <array>
#include <cstdint>
#include <limits>
#include <string_view>

namespace helix::induct::detail {

inline Term* unwrap_annot(Term* t) noexcept {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

inline std::string_view tester_ctor_name_local(const FunctionSymbol* fn) noexcept {
    if (!fn || !fn->is_tester()) return {};
    if (!fn->indices().empty()) return fn->indices()[0];
    std::string_view nm = fn->name();
    if (nm.size() > 3 && nm.substr(0, 3) == "is-") return nm.substr(3);
    return {};
}

inline bool extract_int_const(const Term* t, int64_t& val) {
    if (!t) return false;
    t = unwrap_annot(const_cast<Term*>(t));
    if (t->is_constant() && t->as_const()->is_numeral()) {
        const BigInt bi = t->as_const()->as_bigint();
        if (bi.fits_i64()) {
            val = bi.to_i64();
            return true;
        }
        return false;
    }
    if (t->is_application()) {
        const auto* app = t->as_app();
        if (app->function()->name() == smtlib::MINUS && app->num_params() == 1) {
            int64_t inner = 0;
            if (extract_int_const(app->parameters()[0], inner) && inner != INT64_MIN) {
                val = -inner;
                return true;
            }
        }
    }
    return false;
}

inline Term* mk_int_const(Theory& th, int64_t v) {
    if (v >= 0) return th.numeral(v, th.int_sort());
    if (v == INT64_MIN) return th.numeral(BigInt(v), th.int_sort());
    return th.term(smtlib::MINUS, std::array<Term*, 1>{th.numeral(-v, th.int_sort())});
}

bool contains_symbol(const Term* root, const FunctionSymbol* fn);

} // namespace helix::induct::detail
