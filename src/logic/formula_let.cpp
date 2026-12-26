#include "logic/formula_let.hpp"
#include "logic/theory.hpp"

#include <functional>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix {

// Compact CSE let-ification (prevents exponential print blow-up).
// Uses true post-order DFS so every binding only references earlier bindings.
// Never descends into binders (Quantified/Lambda/Match/Let), so any free TermVariable
// in a shared subterm is guaranteed to be a top-level free variable in scope at `root`.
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

    // Post-order traversal to collect shared terms in strict topological order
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
            if (it != occ.end() && it->second >= 2) {
                shared.push_back(t);
            }
        }
    }
    if (shared.empty()) return root;

    // Avoid shadowing any free variable name in `root`
    std::unordered_set<std::string_view> used_names;
    for (TermVariable* fv : root->free_vars()) {
        used_names.insert(fv->name());
    }

    std::unordered_map<Term*, TermVariable*> let_map;
    std::unordered_map<Term*, Term*> rew_memo;
    std::vector<TermVariable*> vars;
    std::vector<Term*> vals;
    vars.reserve(shared.size());
    vals.reserve(shared.size());

    std::function<Term*(Term*)> rewrite_node = [&](Term* t) -> Term* {
        if (!t) return t;
        if (auto it = let_map.find(t); it != let_map.end()) return it->second;
        if (auto mit = rew_memo.find(t); mit != rew_memo.end()) return mit->second;
        Term* res = t;
        if (t->is_application()) {
            auto* app = t->as_app();
            if (app->num_params() > 0) {
                bool changed = false;
                std::vector<Term*> np;
                np.reserve(app->num_params());
                for (Term* p : app->parameters()) {
                    Term* rp = rewrite_node(p);
                    if (rp != p) changed = true;
                    np.push_back(rp);
                }
                if (changed) res = theory.term(app->function(), np);
            }
        } else if (t->is_annotated()) {
            auto* an = t->as_annot();
            Term* rsub = rewrite_node(an->subterm());
            if (rsub != an->subterm()) {
                res = theory.annotated_term(an->annotations(), rsub);
            }
        }
        rew_memo[t] = res;
        return res;
    };

    auto rewrite_children = [&](Term* t) -> Term* {
        if (t->is_application()) {
            auto* app = t->as_app();
            bool changed = false;
            std::vector<Term*> np;
            np.reserve(app->num_params());
            for (Term* p : app->parameters()) {
                Term* rp = rewrite_node(p);
                if (rp != p) changed = true;
                np.push_back(rp);
            }
            return changed ? theory.term(app->function(), np) : t;
        }
        if (t->is_annotated()) {
            auto* an = t->as_annot();
            Term* rsub = rewrite_node(an->subterm());
            return (rsub != an->subterm()) ? theory.annotated_term(an->annotations(), rsub) : t;
        }
        return t;
    };

    size_t cse_id = 0;
    for (Term* t : shared) {
        std::string vname = ".cse" + std::to_string(cse_id++);
        while (used_names.count(vname) || theory.lookup_declared_fun(vname)) {
            vname = ".cse" + std::to_string(cse_id++);
        }
        TermVariable* tv = theory.create_term_variable(vname, t->sort());
        vars.push_back(tv);
        vals.push_back(rewrite_children(t));
        let_map[t] = tv;
    }

    Term* body = rewrite_node(root);

    Term* cur = body;
    for (size_t i = vars.size(); i > 0; --i) {
        TermVariable* v[1] = {vars[i - 1]};
        Term* val[1] = {vals[i - 1]};
        cur = theory.let(v, val, cur);
    }
    return cur;
}

} // namespace helix
