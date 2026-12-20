#include "interpolate/aux_function_remover.hpp"
#include "logic/term_utils.hpp"

#include <unordered_map>

namespace smtinterpol {

Term* AuxFunctionRemover::remove(Theory& th, Term* term) {
    if (!term) return nullptr;
    return transform_term(th, term, [&](Term* cur) -> Term* {
        if (!cur || !cur->is_application()) return cur;
        auto* app = cur->as_app();
        FunctionSymbol* fn = app->function();
        if (!fn->is_intern() || !fn->is_defined()) return cur;
        if (fn->name().rfind("@AUX", 0) != 0) return cur;
        auto vars = fn->definition_vars();
        auto args = app->parameters();
        if (vars.size() != args.size()) return cur;
        std::unordered_map<TermVariable*, Term*> subst;
        for (size_t i = 0; i < vars.size(); ++i) {
            subst[vars[i]] = args[i];
        }
        return substitute_term(th, fn->definition(), subst);
    });
}

} // namespace smtinterpol
