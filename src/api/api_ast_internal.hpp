#pragma once

#include "api/api_context.hpp"

#include <vector>

namespace helix::api {

inline Helix_ast mk_unary_term(Helix_context c, const char* op, Helix_ast a) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Term* t = get_term(c, a);
        if (!t) return nullptr;
        Theory& th = to_ctx(c)->theory();
        Term* args[1] = {t};
        return of_ast_ref(to_ctx(c)->wrap_term(th.term(op, args)));
    HELIX_API_CATCH(c, nullptr)
}

inline Helix_ast mk_binary_term(Helix_context c, const char* op, Helix_ast a, Helix_ast b) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Term* ta = get_term(c, a);
        Term* tb = get_term(c, b);
        if (!ta || !tb) return nullptr;
        Theory& th = to_ctx(c)->theory();
        Term* args[2] = {ta, tb};
        return of_ast_ref(to_ctx(c)->wrap_term(th.term(op, args)));
    HELIX_API_CATCH(c, nullptr)
}

inline Helix_ast mk_nary_term(Helix_context c, const char* op, unsigned n, Helix_ast const args[]) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (n > 0 && !args) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "null args array");
        return nullptr;
    }
    HELIX_API_TRY
        std::vector<Term*> ts;
        ts.reserve(n);
        for (unsigned i = 0; i < n; ++i) {
            Term* t = get_term(c, args[i]);
            if (!t) return nullptr;
            ts.push_back(t);
        }
        Theory& th = to_ctx(c)->theory();
        return of_ast_ref(to_ctx(c)->wrap_term(th.term(op, ts)));
    HELIX_API_CATCH(c, nullptr)
}

} // namespace helix::api
