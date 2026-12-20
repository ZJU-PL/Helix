#include "logic/formula_let.hpp"
#include "logic/theory.hpp"

#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace smtinterpol {

// Compact CSE let-ification (prevents exponential print blow-up).
// Uses true post-order DFS so every binding only references earlier bindings.
Term* formula_let(Term* root) {
    if (!root) return root;
    Theory& theory = *root->theory();

    std::unordered_map<Term*, uint32_t> occ;
    {
        std::vector<Term*> st{root};
        while (!st.empty()) {
            Term* t = st.back();
            st.pop_back();
            if (t->is_constant() || t->is_variable()) continue;
            if (t->is_application() && t->as_app()->num_params() == 0) continue;
            if (t->is_quantified() || t->is_lambda() || t->is_match() || t->is_let()) continue;
            uint32_t& c = occ[t];
            c++;
            if (c > 1) continue;
            if (t->is_application()) {
                for (Term* p : t->as_app()->parameters()) st.push_back(p);
            } else if (t->is_annotated()) {
                st.push_back(t->as_annot()->subterm());
            }
        }
    }

    // Post-order traversal to collect shared closed terms in strict topological order
    std::vector<Term*> shared;
    std::unordered_set<Term*> visited;
    struct Frame { Term* t; bool post; };
    std::vector<Frame> st;
    st.push_back({root, false});
    while (!st.empty()) {
        auto [t, post] = st.back();
        st.pop_back();
        if (t->is_constant() || t->is_variable()) continue;
        if (t->is_application() && t->as_app()->num_params() == 0) continue;
        if (t->is_quantified() || t->is_lambda() || t->is_match() || t->is_let()) continue;
        if (!post) {
            if (!visited.insert(t).second) continue;
            st.push_back({t, true});
            if (t->is_application()) {
                for (Term* p : t->as_app()->parameters()) st.push_back({p, false});
            } else if (t->is_annotated()) {
                st.push_back({t->as_annot()->subterm(), false});
            }
        } else {
            auto it = occ.find(t);
            if (it != occ.end() && it->second >= 2 && t->free_vars().empty()) {
                shared.push_back(t);
            }
        }
    }
    if (shared.empty()) return root;

    std::unordered_map<Term*, TermVariable*> let_map;
    std::vector<TermVariable*> vars;
    std::vector<Term*> vals;
    vars.reserve(shared.size());
    vals.reserve(shared.size());

    auto rewrite_shallow = [&](Term* t) -> Term* {
        if (t->is_application()) {
            auto* app = t->as_app();
            bool changed = false;
            std::vector<Term*> np;
            np.reserve(app->num_params());
            for (Term* p : app->parameters()) {
                auto it = let_map.find(p);
                if (it != let_map.end()) {
                    np.push_back(it->second);
                    changed = true;
                } else {
                    np.push_back(p);
                }
            }
            return changed ? theory.term(app->function(), np) : t;
        }
        return t;
    };

    for (size_t i = 0; i < shared.size(); ++i) {
        Term* t = shared[i];
        std::string vname = ".cse" + std::to_string(i);
        TermVariable* tv = theory.create_term_variable(vname, t->sort());
        vars.push_back(tv);
        vals.push_back(rewrite_shallow(t));
        let_map[t] = tv;
    }

    auto it_root = let_map.find(root);
    Term* body = (it_root != let_map.end()) ? static_cast<Term*>(it_root->second) : rewrite_shallow(root);

    Term* cur = body;
    for (size_t i = vars.size(); i > 0; --i) {
        TermVariable* v[1] = {vars[i - 1]};
        Term* val[1] = {vals[i - 1]};
        cur = theory.let(v, val, cur);
    }
    return cur;
}

} // namespace smtinterpol
