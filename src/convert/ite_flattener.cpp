#include "convert/ite_flattener.hpp"
#include "logic/smtlib_constants.hpp"

#include <unordered_map>

namespace helix {

namespace {

struct PathEntry {
    Term* cond;
    bool val;
};

bool is_term_ite(const Term* t) noexcept {
    return t && t->is_application() && !t->sort()->is_bool_sort() &&
           t->as_app()->function()->name() == smtlib::ITE &&
           t->as_app()->num_params() == 3;
}

bool flatten_rec(Theory& th,
                 Term* cur,
                 bool is_root,
                 const std::unordered_set<Term*, TermPtrHash, TermPtrEq>* shared_terms,
                 std::vector<PathEntry>& path,
                 std::unordered_map<Term*, bool, TermPtrHash, TermPtrEq>& path_map,
                 std::vector<IteBranch>& out,
                 size_t max_branches,
                 uint32_t depth) {
    if (out.size() >= max_branches || depth > 16) return false;

    if (!is_term_ite(cur) || (!is_root && shared_terms && shared_terms->count(cur))) {
        IteBranch br;
        br.conds.reserve(path.size());
        for (const auto& e : path) br.conds.emplace_back(e.cond, e.val);
        br.leaf = cur;
        out.push_back(std::move(br));
        return out.size() <= max_branches;
    }

    auto* app = cur->as_app();
    Term* c = app->param(0);
    bool neg = false;
    while (c->is_application() && c->as_app()->function()->name() == smtlib::NOT &&
           c->as_app()->num_params() == 1) {
        c = c->as_app()->param(0);
        neg = !neg;
    }
    Term* then_t = app->param(1);
    Term* else_t = app->param(2);

    // Constant condition pruning
    if (c == th.true_term()) {
        return flatten_rec(th, neg ? else_t : then_t, false, shared_terms, path, path_map, out, max_branches, depth + 1);
    }
    if (c == th.false_term()) {
        return flatten_rec(th, neg ? then_t : else_t, false, shared_terms, path, path_map, out, max_branches, depth + 1);
    }

    // Condition already fixed on current path -> follow only live branch
    if (auto it = path_map.find(c); it != path_map.end()) {
        bool take_then = (it->second != neg);
        return flatten_rec(th, take_then ? then_t : else_t, false, shared_terms, path, path_map, out, max_branches, depth + 1);
    }

    // Explore then-branch: c == !neg
    {
        bool req_then = !neg;
        path.push_back({c, req_then});
        path_map[c] = req_then;
        bool ok = flatten_rec(th, then_t, false, shared_terms, path, path_map, out, max_branches, depth + 1);
        path_map.erase(c);
        path.pop_back();
        if (!ok) return false;
    }

    // Explore else-branch: c == neg
    {
        bool req_else = neg;
        path.push_back({c, req_else});
        path_map[c] = req_else;
        bool ok = flatten_rec(th, else_t, false, shared_terms, path, path_map, out, max_branches, depth + 1);
        path_map.erase(c);
        path.pop_back();
        if (!ok) return false;
    }
    return true;
}

} // namespace

bool flatten_nested_ite(Theory& th,
                        Term* root,
                        const std::unordered_set<Term*, TermPtrHash, TermPtrEq>* shared_terms,
                        std::vector<IteBranch>& out_branches,
                        size_t max_branches) {
    out_branches.clear();
    if (!is_term_ite(root)) return false;
    std::vector<PathEntry> path;
    std::unordered_map<Term*, bool, TermPtrHash, TermPtrEq> path_map;
    if (!flatten_rec(th, root, true, shared_terms, path, path_map, out_branches, max_branches, 0)) {
        out_branches.clear();
        return false;
    }
    return !out_branches.empty();
}

} // namespace helix
