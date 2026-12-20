#include "interpolate/interpolant_purifier.hpp"

#include <string>
#include <unordered_map>
#include <vector>

namespace smtinterpol {

InterpolantPurifier::InterpolantPurifier(Theory& th) : th_(th) {}

TermVariable* InterpolantPurifier::get_or_create_var(Term* local_term) {
    auto it = term_to_var_.find(local_term);
    if (it != term_to_var_.end()) return it->second;
    std::string name = "@purify." + std::to_string(next_id_++);
    TermVariable* tv = th_.create_term_variable(name, local_term->sort());
    term_to_var_[local_term] = tv;
    return tv;
}

Term* InterpolantPurifier::purify(Term* interpolant, const IsSymbolSharedFn& is_shared) {
    if (!interpolant) return nullptr;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
    std::function<Term*(Term*)> go = [&](Term* t) -> Term* {
        if (!t) return nullptr;
        if (auto it = memo.find(t); it != memo.end()) return it->second;
        Term* res = t;
        if (t->is_application()) {
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            if (fn->is_uninterpreted() && !is_shared(fn)) {
                res = get_or_create_var(t);
            } else {
                std::vector<Term*> new_args;
                bool changed = false;
                for (Term* p : app->parameters()) {
                    Term* np = go(p);
                    if (np != p) changed = true;
                    new_args.push_back(np);
                }
                if (changed) res = th_.term(fn, new_args);
            }
        } else if (t->is_annotated()) {
            Term* sub = go(t->as_annot()->subterm());
            res = (sub == t->as_annot()->subterm())
                ? t : th_.annotated_term(t->as_annot()->annotations(), sub);
        } else if (t->is_let()) {
            auto* lt = t->as_let();
            std::vector<Term*> new_vals;
            bool changed = false;
            for (Term* v : lt->values()) {
                Term* nv = go(v);
                if (nv != v) changed = true;
                new_vals.push_back(nv);
            }
            Term* nb = go(lt->subterm());
            if (nb != lt->subterm()) changed = true;
            if (changed) res = th_.let(lt->variables(), new_vals, nb);
        } else if (t->is_quantified()) {
            auto* q = t->as_quant();
            Term* nb = go(q->subformula());
            if (nb != q->subformula()) {
                res = q->is_forall() ? th_.forall(q->variables(), nb) : th_.exists(q->variables(), nb);
            }
        }
        memo[t] = res;
        return res;
    };
    return go(interpolant);
}

} // namespace smtinterpol
