#include "convert/core_preproc.hpp"
#include "convert/smt_affine_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <array>
#include <deque>
#include <iterator>
#include <map>
#include <unordered_map>

namespace helix {

namespace {

bool term_id_less(const Term* a, const Term* b) noexcept {
    return a->id() < b->id();
}

Term* strip_annots_shallow(Term* t) {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

bool is_uninterp_const(const Term* t) noexcept {
    if (!t || !t->is_application() || t->as_app()->num_params() != 0) return false;
    const FunctionSymbol* fn = t->as_app()->function();
    return fn->is_uninterpreted() && !fn->is_defined() &&
           !fn->is_constructor() && !fn->is_selector() && !fn->is_tester() &&
           !fn->is_model_value() && fn->indices().empty();
}

bool has_quant_or_match(const Term* root) {
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_quantified() || t->is_match() || t->is_lambda()) return true;
        if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) stk.push_back(p);
        }
    }
    return false;
}

bool is_bool_app(const Term* t, std::string_view name) noexcept {
    return t && t->is_application() && t->sort()->is_bool_sort() &&
           t->as_app()->function()->name() == name;
}

bool is_eq_app(const Term* t) noexcept {
    return t && t->is_application() && t->as_app()->function()->name() == smtlib::EQUALS &&
           t->as_app()->num_params() == 2;
}

Term* unwrap_not(Term* t, bool& out_neg) {
    out_neg = false;
    t = strip_annots_shallow(t);
    while (is_bool_app(t, smtlib::NOT) && t->as_app()->num_params() == 1) {
        out_neg = !out_neg;
        t = strip_annots_shallow(t->as_app()->param(0));
    }
    return t;
}

void collect_flat_op(Term* root, std::string_view op, std::vector<Term*>& out, size_t max_nodes) {
    std::deque<Term*> q;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
    q.push_back(strip_annots_shallow(root));
    size_t visited = 0;
    while (!q.empty() && visited < max_nodes) {
        Term* t = strip_annots_shallow(q.front());
        q.pop_front();
        if (!t || !seen.insert(t).second) continue;
        ++visited;
        if (is_bool_app(t, op)) {
            for (Term* p : t->as_app()->parameters()) {
                q.push_back(p);
            }
        } else {
            out.push_back(t);
        }
    }
}

Term* mk_and_vec(Theory& th, const std::vector<Term*>& args) {
    if (args.empty()) return th.true_term();
    if (args.size() == 1) return args[0];
    return th.mk_and(args);
}

Term* mk_or_vec(Theory& th, const std::vector<Term*>& args) {
    if (args.empty()) return th.false_term();
    if (args.size() == 1) return args[0];
    return th.mk_or(args);
}

// Memoized simultaneous substitution over nullary uninterpreted constants.
Term* subst_consts(Theory& th,
                   Term* root,
                   const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& map) {
    if (map.empty()) return root;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
    struct Frame {
        Term* node;
        bool expanded;
    };
    std::vector<Frame> stk{{root, false}};
    while (!stk.empty()) {
        Frame& fr = stk.back();
        Term* t = fr.node;
        if (memo.count(t)) {
            stk.pop_back();
            continue;
        }
        if (auto it = map.find(t); it != map.end()) {
            memo[t] = it->second;
            stk.pop_back();
            continue;
        }
        if (t->is_constant() || t->is_variable() || t->is_quantified() || t->is_match() || t->is_lambda()) {
            memo[t] = t;
            stk.pop_back();
            continue;
        }
        if (t->is_annotated()) {
            Term* sub = t->as_annot()->subterm();
            if (!fr.expanded) {
                fr.expanded = true;
                stk.push_back({sub, false});
                continue;
            }
            Term* nsub = memo[sub];
            memo[t] = (nsub == sub) ? t : nsub;
            stk.pop_back();
            continue;
        }
        if (t->is_let()) {
            auto* lt = t->as_let();
            if (!fr.expanded) {
                fr.expanded = true;
                for (Term* v : lt->values()) stk.push_back({v, false});
                stk.push_back({lt->subterm(), false});
                continue;
            }
            bool ch = false;
            std::vector<Term*> nvs;
            nvs.reserve(lt->values().size());
            for (Term* v : lt->values()) {
                Term* nv = memo[v];
                if (nv != v) ch = true;
                nvs.push_back(nv);
            }
            Term* nsub = memo[lt->subterm()];
            if (nsub != lt->subterm()) ch = true;
            memo[t] = ch ? th.let(lt->variables(), nvs, nsub) : t;
            stk.pop_back();
            continue;
        }
        if (t->is_application()) {
            auto* app = t->as_app();
            if (app->num_params() == 0) {
                memo[t] = t;
                stk.pop_back();
                continue;
            }
            if (!fr.expanded) {
                fr.expanded = true;
                for (Term* p : app->parameters()) stk.push_back({p, false});
                continue;
            }
            bool ch = false;
            std::vector<Term*> nps;
            nps.reserve(app->num_params());
            for (Term* p : app->parameters()) {
                Term* np = memo[p];
                if (np != p) ch = true;
                nps.push_back(np);
            }
            memo[t] = ch ? th.term(app->function(), nps) : t;
            stk.pop_back();
            continue;
        }
        memo[t] = t;
        stk.pop_back();
    }
    return memo[root];
}

// Tarjan SCC cycle filter over candidate substitutions `var -> rhs`.
// Returns indices of candidates that are NOT part of any cycle.
std::vector<bool> filter_acyclic_core_substs(
    const std::vector<std::pair<Term*, Term*>>& cands) {
    std::vector<bool> keep(cands.size(), false);
    if (cands.empty()) return keep;

    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> cand_map;
    cand_map.reserve(cands.size() * 2);
    for (const auto& [v, rhs] : cands) cand_map.emplace(v, rhs);

    std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq> node_id;
    std::vector<Term*> id_term;
    std::vector<uint32_t> disc, low, tarjan_st;
    std::vector<uint8_t> on_st, in_cyc;
    uint32_t timer = 1;

    auto get_id = [&](Term* t) -> uint32_t {
        auto [it, ins] = node_id.emplace(t, static_cast<uint32_t>(id_term.size()));
        if (ins) {
            id_term.push_back(t);
            disc.push_back(0);
            low.push_back(0);
            on_st.push_back(0);
            in_cyc.push_back(0);
        }
        return it->second;
    };

    struct Frame {
        uint32_t u;
        size_t ci;
        uint32_t pending;
        std::vector<Term*> children;
    };
    auto make_frame = [&](uint32_t u) -> Frame {
        Frame f{u, 0, UINT32_MAX, {}};
        Term* t = id_term[u];
        if (!t || t->is_constant() || t->is_variable()) return f;
        if (auto it = cand_map.find(t); it != cand_map.end()) {
            f.children.push_back(it->second);
            return f;
        }
        if (t->is_annotated()) {
            f.children.push_back(t->as_annot()->subterm());
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) f.children.push_back(v);
            f.children.push_back(t->as_let()->subterm());
        } else if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) f.children.push_back(p);
        }
        return f;
    };

    std::vector<Frame> call_st;
    for (const auto& [v, rhs] : cands) {
        (void)rhs;
        uint32_t root = get_id(v);
        if (disc[root] != 0) continue;
        disc[root] = low[root] = timer++;
        tarjan_st.push_back(root);
        on_st[root] = 1;
        call_st.push_back(make_frame(root));

        while (!call_st.empty()) {
            Frame& f = call_st.back();
            if (f.pending != UINT32_MAX) {
                low[f.u] = std::min(low[f.u], low[f.pending]);
                f.pending = UINT32_MAX;
            }
            if (f.ci < f.children.size()) {
                Term* ct = f.children[f.ci++];
                if (!ct || ct->is_constant() || ct->is_variable()) continue;
                uint32_t w = get_id(ct);
                if (w == f.u) {
                    in_cyc[f.u] = 1; // self-loop x := f(x)
                } else if (disc[w] == 0) {
                    f.pending = w;
                    disc[w] = low[w] = timer++;
                    tarjan_st.push_back(w);
                    on_st[w] = 1;
                    call_st.push_back(make_frame(w));
                } else if (on_st[w]) {
                    low[f.u] = std::min(low[f.u], disc[w]);
                }
            } else {
                uint32_t u = f.u;
                call_st.pop_back();
                if (low[u] == disc[u]) {
                    std::vector<uint32_t> scc;
                    while (true) {
                        uint32_t w = tarjan_st.back();
                        tarjan_st.pop_back();
                        on_st[w] = 0;
                        scc.push_back(w);
                        if (w == u) break;
                    }
                    if (scc.size() > 1) {
                        for (uint32_t w : scc) in_cyc[w] = 1;
                    }
                }
            }
        }
    }

    for (size_t i = 0; i < cands.size(); ++i) {
        auto it = node_id.find(cands[i].first);
        if (it == node_id.end() || !in_cyc[it->second]) {
            keep[i] = true;
        }
    }
    return keep;
}

bool contains_term(Term* root, Term* needle) {
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
    std::vector<Term*> stk{root};
    while (!stk.empty()) {
        Term* t = stk.back();
        stk.pop_back();
        if (t == needle) return true;
        if (!t || !vis.insert(t).second) continue;
        if (t->is_annotated()) stk.push_back(t->as_annot()->subterm());
        else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) stk.push_back(p);
        }
    }
    return false;
}

// Compute topological order of kept substitutions (so each rhs is resolved first when building models).
std::vector<std::pair<Term*, Term*>> resolve_subst_map(
    Theory& th,
    const std::vector<std::pair<Term*, Term*>>& kept,
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& out_map) {
    out_map.clear();
    for (const auto& [v, rhs] : kept) out_map[v] = rhs;
    // Iteratively resolve chains (DAG is guaranteed acyclic by Tarjan filter)
    for (size_t iter = 0; iter < kept.size(); ++iter) {
        bool changed = false;
        for (const auto& [v, _] : kept) {
            Term* cur = out_map[v];
            Term* next = subst_consts(th, cur, out_map);
            if (next != cur) {
                out_map[v] = next;
                changed = true;
            }
        }
        if (!changed) break;
    }
    std::vector<std::pair<Term*, Term*>> defs;
    defs.reserve(kept.size());
    for (const auto& [v, _] : kept) {
        defs.emplace_back(v, out_map[v]);
    }
    return defs;
}

// Recursively apply a permutation of uninterpreted constants and sort commutative operators
// for sound invariance testing in symmetry breaking.
Term* apply_perm_canon(Theory& th,
                       Term* root,
                       const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& perm,
                       std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& memo) {
    if (auto it = memo.find(root); it != memo.end()) return it->second;
    if (auto pit = perm.find(root); pit != perm.end()) {
        memo[root] = pit->second;
        return pit->second;
    }
    if (root->is_constant() || root->is_variable()) {
        memo[root] = root;
        return root;
    }
    if (root->is_annotated()) {
        Term* res = apply_perm_canon(th, root->as_annot()->subterm(), perm, memo);
        memo[root] = res;
        return res;
    }
    if (root->is_let()) {
        auto* lt = root->as_let();
        std::vector<Term*> nvs;
        nvs.reserve(lt->values().size());
        for (Term* v : lt->values()) nvs.push_back(apply_perm_canon(th, v, perm, memo));
        Term* sub = apply_perm_canon(th, lt->subterm(), perm, memo);
        Term* res = th.let(lt->variables(), nvs, sub);
        memo[root] = res;
        return res;
    }
    if (root->is_application()) {
        auto* app = root->as_app();
        if (app->num_params() == 0) {
            memo[root] = root;
            return root;
        }
        std::vector<Term*> nps;
        nps.reserve(app->num_params());
        for (Term* p : app->parameters()) nps.push_back(apply_perm_canon(th, p, perm, memo));
        std::string_view nm = app->function()->name();
        if (nm == smtlib::AND || nm == smtlib::OR || nm == smtlib::EQUALS ||
            nm == smtlib::DISTINCT || nm == smtlib::XOR ||
            nm == smtlib::PLUS || nm == smtlib::MUL) {
            std::sort(nps.begin(), nps.end(), term_id_less);
        }
        Term* res = th.term(app->function(), nps);
        memo[root] = res;
        return res;
    }
    memo[root] = root;
    return root;
}

bool assertions_invariant_under_perm(
    Theory& th,
    const std::vector<Term*>& assertions,
    const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& perm) {
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> empty_perm;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo_id, memo_p;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> canon_orig;
    canon_orig.reserve(assertions.size() * 2);
    for (Term* a : assertions) {
        canon_orig.insert(apply_perm_canon(th, a, empty_perm, memo_id));
    }
    for (Term* a : assertions) {
        Term* pa = apply_perm_canon(th, a, perm, memo_p);
        if (!canon_orig.count(pa)) return false;
    }
    return true;
}

} // namespace

// ---------------------- SharedTermMap ----------------------

void SharedTermMap::clear() {
    parent_.clear();
    shared_.clear();
}

void SharedTermMap::add_term(Term* root) {
    if (!root) return;
    std::vector<Term*> stk;
    auto visit_child = [&](Term* child, Term* par) {
        if (!child || child->is_constant() || child->is_variable()) return;
        if (shared_.count(child)) return;
        auto it = parent_.find(child);
        if (it == parent_.end()) {
            parent_[child] = par;
            stk.push_back(child);
        } else if (it->second != par) {
            shared_.insert(child);
        }
    };
    if (!root->is_constant() && !root->is_variable()) {
        if (parent_.find(root) == parent_.end()) {
            parent_[root] = root;
            stk.push_back(root);
        } else {
            shared_.insert(root);
        }
    }
    while (!stk.empty()) {
        Term* t = stk.back();
        stk.pop_back();
        if (t->is_annotated()) {
            visit_child(t->as_annot()->subterm(), t);
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) visit_child(v, t);
            visit_child(t->as_let()->subterm(), t);
        } else if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) visit_child(p, t);
        }
    }
}

void SharedTermMap::add_terms(const std::vector<Term*>& roots) {
    for (Term* r : roots) add_term(r);
}

bool SharedTermMap::is_shared(Term* t) const {
    return shared_.count(t) > 0;
}

Term* SharedTermMap::unique_parent(Term* t) const {
    if (shared_.count(t)) return nullptr;
    auto it = parent_.find(t);
    if (it == parent_.end() || it->second == t) return nullptr;
    return it->second;
}

// ---------------------- factor_common_conjuncts ----------------------

Term* factor_common_conjuncts(Theory& th, Term* formula, size_t max_nodes) {
    Term* f = strip_annots_shallow(formula);
    if (!is_bool_app(f, smtlib::OR)) return formula;
    std::vector<Term*> disj;
    collect_flat_op(f, smtlib::OR, disj, max_nodes);
    if (disj.size() < 2) return formula;

    std::vector<std::vector<Term*>> branch_conjs(disj.size());
    for (size_t i = 0; i < disj.size(); ++i) {
        collect_flat_op(disj[i], smtlib::AND, branch_conjs[i], max_nodes);
        std::sort(branch_conjs[i].begin(), branch_conjs[i].end(), term_id_less);
        branch_conjs[i].erase(std::unique(branch_conjs[i].begin(), branch_conjs[i].end()),
                              branch_conjs[i].end());
        if (branch_conjs[i].empty()) return formula;
    }

    // Intersect sorted conjunct vectors
    std::vector<Term*> common = branch_conjs[0];
    std::vector<Term*> next;
    for (size_t i = 1; i < disj.size() && !common.empty(); ++i) {
        next.clear();
        std::set_intersection(common.begin(), common.end(),
                              branch_conjs[i].begin(), branch_conjs[i].end(),
                              std::back_inserter(next), term_id_less);
        common.swap(next);
    }
    if (common.empty()) return formula;

    std::unordered_set<Term*, TermPtrHash, TermPtrEq> common_set(common.begin(), common.end());
    std::vector<Term*> new_disj;
    new_disj.reserve(disj.size());
    for (size_t i = 0; i < disj.size(); ++i) {
        std::vector<Term*> rem;
        for (Term* c : branch_conjs[i]) {
            if (!common_set.count(c)) rem.push_back(c);
        }
        if (rem.empty()) {
            // Branch subsumed to `true`, so entire disjunction becomes `common`
            return mk_and_vec(th, common);
        }
        new_disj.push_back(mk_and_vec(th, rem));
    }
    common.push_back(mk_or_vec(th, new_disj));
    return mk_and_vec(th, common);
}

// ---------------------- EPartition & EqLearner ----------------------

namespace {

// Incremental union-find for O(alpha(N)) multi-way EPartition meet without quadratic rebuilds.
struct IncrementalEPartitionUF {
    std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq> id;
    std::vector<Term*> terms;
    std::vector<uint32_t> parent;

    bool empty() const noexcept { return terms.empty(); }

    uint32_t get(Term* t) {
        auto [it, ins] = id.emplace(t, static_cast<uint32_t>(terms.size()));
        if (ins) {
            terms.push_back(t);
            parent.push_back(it->second);
        }
        return it->second;
    }

    uint32_t find(uint32_t x) noexcept {
        while (parent[x] != x) {
            parent[x] = parent[parent[x]];
            x = parent[x];
        }
        return x;
    }

    void unite_ids(uint32_t x, uint32_t y) noexcept {
        x = find(x);
        y = find(y);
        if (x != y) {
            if (terms[y]->id() < terms[x]->id()) std::swap(x, y);
            parent[y] = x;
        }
    }

    void absorb(const EPartition& part) {
        for (const auto& cls : part.classes) {
            if (cls.size() < 2) continue;
            const uint32_t r = get(cls[0]);
            for (size_t i = 1; i < cls.size(); ++i) {
                unite_ids(r, get(cls[i]));
            }
        }
    }

    EPartition to_partition() {
        EPartition res;
        if (terms.size() < 2) return res;
        std::unordered_map<uint32_t, std::vector<Term*>> groups;
        groups.reserve(terms.size());
        for (uint32_t i = 0; i < terms.size(); ++i) {
            groups[find(i)].push_back(terms[i]);
        }
        res.classes.reserve(groups.size());
        for (auto& [_, g] : groups) {
            if (g.size() >= 2) {
                std::sort(g.begin(), g.end(), term_id_less);
                res.classes.push_back(std::move(g));
            }
        }
        std::sort(res.classes.begin(), res.classes.end(),
                  [](const auto& a, const auto& b) { return a[0]->id() < b[0]->id(); });
        return res;
    }
};

} // namespace

EPartition EPartition::make_eq(Term* a, Term* b) {
    EPartition p;
    if (!a || !b || a == b) return p;
    if (a->id() > b->id()) std::swap(a, b);
    p.classes.push_back({a, b});
    return p;
}

EPartition EPartition::meet(const EPartition& p1, const EPartition& p2) {
    if (p1.empty()) return p2;
    if (p2.empty()) return p1;

    IncrementalEPartitionUF uf;
    uf.absorb(p1);
    uf.absorb(p2);
    return uf.to_partition();
}

EPartition EPartition::join(const EPartition& p1, const EPartition& p2) {
    if (p1.empty() || p2.empty()) return EPartition{};
    std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq> c1, c2;
    for (uint32_t i = 0; i < p1.classes.size(); ++i) {
        for (Term* t : p1.classes[i]) c1[t] = i;
    }
    for (uint32_t i = 0; i < p2.classes.size(); ++i) {
        for (Term* t : p2.classes[i]) c2[t] = i;
    }
    std::unordered_map<uint64_t, std::vector<Term*>> inter;
    for (const auto& [t, i1] : c1) {
        auto it = c2.find(t);
        if (it != c2.end()) {
            const uint64_t key = (static_cast<uint64_t>(i1) << 32) | it->second;
            inter[key].push_back(t);
        }
    }
    EPartition res;
    for (auto& [_, g] : inter) {
        if (g.size() >= 2) {
            std::sort(g.begin(), g.end(), term_id_less);
            res.classes.push_back(std::move(g));
        }
    }
    std::sort(res.classes.begin(), res.classes.end(),
              [](const auto& a, const auto& b) { return a[0]->id() < b[0]->id(); });
    return res;
}

std::vector<Term*> learn_implied_equalities(Theory& th,
                                            const std::vector<Term*>& assertions,
                                            size_t max_nodes) {
    if (assertions.empty() || max_nodes == 0) return {};

    // 1. Iteratively flatten top-level conjunctions (including De Morgan `(not (or ...))`
    //    and `(not (=> ...))`) without mutating `assertions`, collecting only disjunctive
    //    conjuncts (`or`, `ite`, `=>`, `(not (and ...))`) for equality-partition analysis.
    std::vector<std::pair<Term*, bool>> top_disj;
    std::vector<std::pair<Term*, bool>> work;
    work.reserve(assertions.size());
    for (size_t i = assertions.size(); i > 0; --i) {
        work.emplace_back(assertions[i - 1], true);
    }
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_top_pos;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_top_neg;
    size_t flat_budget = max_nodes;
    while (!work.empty() && flat_budget > 0) {
        auto [raw, pos] = work.back();
        work.pop_back();
        Term* t = strip_annots_shallow(raw);
        if (!t || !t->is_application()) continue;
        auto& seen = pos ? seen_top_pos : seen_top_neg;
        if (!seen.insert(t).second) continue;
        --flat_budget;

        ApplicationTerm* app = t->as_app();
        if (!app->sort()->is_bool_sort()) continue;
        const std::string_view fn = app->function()->name();
        const auto& ps = app->parameters();

        if (fn == smtlib::NOT && ps.size() == 1) {
            work.emplace_back(ps[0], !pos);
        } else if (pos && fn == smtlib::AND) {
            for (size_t i = ps.size(); i > 0; --i) {
                work.emplace_back(ps[i - 1], true);
            }
        } else if (!pos && fn == smtlib::OR) {
            for (size_t i = ps.size(); i > 0; --i) {
                work.emplace_back(ps[i - 1], false);
            }
        } else if (!pos && fn == smtlib::IMPLIES && ps.size() >= 2) {
            work.emplace_back(ps.back(), false);
            for (size_t i = ps.size() - 1; i > 0; --i) {
                work.emplace_back(ps[i - 1], true);
            }
        } else if ((pos && (fn == smtlib::OR || fn == smtlib::ITE || fn == smtlib::IMPLIES)) ||
                   (!pos && (fn == smtlib::AND || fn == smtlib::ITE))) {
            top_disj.emplace_back(t, pos);
        }
    }
    if (top_disj.empty()) return {};

    // 2. Polarity-aware memoized EPartition abstract interpretation with multi-way UF meet.
    std::unordered_map<Term*, EPartition, TermPtrHash, TermPtrEq> cache_pos;
    std::unordered_map<Term*, EPartition, TermPtrHash, TermPtrEq> cache_neg;
    size_t budget = max_nodes;
    constexpr uint32_t kMaxDepth = 128;

    auto analyze = [&](auto&& self, Term* raw, bool pos, uint32_t depth) -> EPartition {
        Term* t = strip_annots_shallow(raw);
        if (!t || !t->is_application() || budget == 0 || depth > kMaxDepth) return EPartition{};
        auto& cache = pos ? cache_pos : cache_neg;
        if (auto it = cache.find(t); it != cache.end()) return it->second;
        --budget;

        ApplicationTerm* app = t->as_app();
        const std::string_view fn = app->function()->name();
        const auto& ps = app->parameters();
        EPartition res;

        if (pos && fn == smtlib::EQUALS && ps.size() >= 2) {
            if (ps.size() == 2) {
                if (ps[0]->sort()->equals_sort(ps[1]->sort())) {
                    res = EPartition::make_eq(ps[0], ps[1]);
                }
            } else {
                std::vector<Term*> grp;
                grp.reserve(ps.size());
                Sort* s0 = ps[0]->sort();
                bool all_same_sort = true;
                for (Term* p : ps) {
                    if (!p->sort()->equals_sort(s0)) { all_same_sort = false; break; }
                    grp.push_back(p);
                }
                if (all_same_sort) {
                    std::sort(grp.begin(), grp.end(), term_id_less);
                    grp.erase(std::unique(grp.begin(), grp.end()), grp.end());
                    if (grp.size() >= 2) res.classes.push_back(std::move(grp));
                }
            }
        } else if (app->sort()->is_bool_sort()) {
            if (fn == smtlib::NOT && ps.size() == 1) {
                res = self(self, ps[0], !pos, depth + 1);
            } else if ((pos && fn == smtlib::AND) || (!pos && fn == smtlib::OR)) {
                IncrementalEPartitionUF uf;
                EPartition single;
                size_t non_empty = 0;
                for (Term* p : ps) {
                    EPartition cp = self(self, p, pos, depth + 1);
                    if (cp.empty()) continue;
                    if (non_empty == 0) {
                        single = std::move(cp);
                    } else {
                        if (non_empty == 1) uf.absorb(single);
                        uf.absorb(cp);
                    }
                    ++non_empty;
                }
                res = (non_empty == 1) ? std::move(single) : uf.to_partition();
            } else if ((pos && fn == smtlib::OR) || (!pos && fn == smtlib::AND)) {
                if (!ps.empty()) {
                    res = self(self, ps[0], pos, depth + 1);
                    for (size_t i = 1; i < ps.size() && !res.empty(); ++i) {
                        res = EPartition::join(res, self(self, ps[i], pos, depth + 1));
                    }
                }
            } else if (fn == smtlib::IMPLIES && ps.size() >= 2) {
                if (pos) {
                    // (=> p0 ... p_{n-1})  <==>  (or (not p0) ... (not p_{n-2}) p_{n-1})
                    res = self(self, ps.back(), true, depth + 1);
                    for (size_t i = 0; i + 1 < ps.size() && !res.empty(); ++i) {
                        res = EPartition::join(res, self(self, ps[i], false, depth + 1));
                    }
                } else {
                    // (not (=> p0 ... p_{n-1}))  <==>  (and p0 ... p_{n-2} (not p_{n-1}))
                    IncrementalEPartitionUF uf;
                    for (size_t i = 0; i + 1 < ps.size(); ++i) {
                        uf.absorb(self(self, ps[i], true, depth + 1));
                    }
                    uf.absorb(self(self, ps.back(), false, depth + 1));
                    res = uf.to_partition();
                }
            } else if (fn == smtlib::ITE && ps.size() == 3) {
                // (ite c t e)  <==>  (or (and c t) (and (not c) e))
                EPartition pt = EPartition::meet(self(self, ps[0], true, depth + 1),
                                                 self(self, ps[1], pos, depth + 1));
                if (!pt.empty()) {
                    EPartition pe = EPartition::meet(self(self, ps[0], false, depth + 1),
                                                     self(self, ps[2], pos, depth + 1));
                    res = EPartition::join(pt, pe);
                }
            }
        }
        if (budget > 0) {
            cache[t] = res;
        }
        return res;
    };

    // 3. Accumulate all disjunct-implied equalities via a single incremental union-find.
    IncrementalEPartitionUF total_uf;
    for (const auto& [t, pos] : top_disj) {
        if (budget == 0) break;
        EPartition part = analyze(analyze, t, pos, 0);
        if (!part.empty()) total_uf.absorb(part);
    }

    EPartition total = total_uf.to_partition();
    std::vector<Term*> eqs;
    for (const auto& cls : total.classes) {
        Term* rep = cls[0];
        for (size_t i = 1; i < cls.size(); ++i) {
            if (rep->sort()->equals_sort(cls[i]->sort())) {
                eqs.push_back(th.mk_eq(rep, cls[i]));
            }
        }
    }
    return eqs;
}

// ---------------------- apply_core_subst ----------------------

bool apply_core_subst(Theory& th,
                      std::vector<Term*>& assertions,
                      std::vector<std::pair<Term*, Term*>>& out_elim_defs) {
    if (assertions.empty()) return false;
    for (Term* a : assertions) {
        if (has_quant_or_match(a)) return false;
    }

    // Track assigned variables so we never add duplicate definitions
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> cheap;
    std::vector<std::pair<Term*, Term*>> cheap_order;
    std::vector<Term*> deferred_eqs;

    auto record_cheap = [&](Term* v, Term* rhs) -> bool {
        if (!is_uninterp_const(v) || v == rhs) return false;
        if (v->sort()->is_int_sort() && !rhs->sort()->is_int_sort()) return false;
        if (!v->sort()->equals_sort(rhs->sort())) return false;
        if (cheap.count(v)) return false;
        if (contains_term(rhs, v)) return false;
        cheap[v] = rhs;
        cheap_order.emplace_back(v, rhs);
        return true;
    };

    // Phase 1: cheap substitutions (Bool units, x = const, x = y)
    for (Term* raw : assertions) {
        Term* a = strip_annots_shallow(raw);
        bool neg = false;
        Term* atom = unwrap_not(a, neg);
        if (is_uninterp_const(atom) && atom->sort()->is_bool_sort()) {
            record_cheap(atom, neg ? th.false_term() : th.true_term());
            continue;
        }
        if (neg && is_eq_app(atom)) {
            Term* l = atom->as_app()->param(0);
            Term* r = atom->as_app()->param(1);
            if (l->sort()->is_bool_sort()) {
                if (r == th.true_term()) record_cheap(l, th.false_term());
                else if (r == th.false_term()) record_cheap(l, th.true_term());
                else if (l == th.true_term()) record_cheap(r, th.false_term());
                else if (l == th.false_term()) record_cheap(r, th.true_term());
            }
            continue;
        }
        if (!neg && is_eq_app(atom)) {
            Term* l = atom->as_app()->param(0);
            Term* r = atom->as_app()->param(1);
            bool l_var = is_uninterp_const(l);
            bool r_var = is_uninterp_const(r);
            bool l_simple = l->is_constant() || l == th.true_term() || l == th.false_term();
            bool r_simple = r->is_constant() || r == th.true_term() || r == th.false_term();
            if (l_var && r_simple) {
                record_cheap(l, r);
            } else if (r_var && l_simple) {
                record_cheap(r, l);
            } else if (l_var && r_var && l != r) {
                // Canonical direction to prevent trivial 2-cycles
                if (l->id() < r->id()) record_cheap(r, l);
                else record_cheap(l, r);
            } else if (l_var || r_var) {
                deferred_eqs.push_back(atom);
            } else if (l->sort()->is_numeric_sort()) {
                deferred_eqs.push_back(atom);
            }
        }
    }

    // Phase 2: collect non-trivial candidate substitutions (x = term, or unit-coeff linear eq)
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> assigned;
    for (const auto& [v, _] : cheap_order) assigned.insert(v);
    std::vector<std::pair<Term*, Term*>> cands = cheap_order;

    auto try_add_cand = [&](Term* v, Term* rhs) {
        if (!is_uninterp_const(v) || v == rhs) return;
        if (assigned.count(v)) return;
        if (!v->sort()->equals_sort(rhs->sort())) return;
        if (has_quant_or_match(rhs)) return;
        assigned.insert(v);
        cands.emplace_back(v, rhs);
    };

    for (Term* eq : deferred_eqs) {
        Term* l = eq->as_app()->param(0);
        Term* r = eq->as_app()->param(1);
        if (is_uninterp_const(l) && !assigned.count(l)) {
            try_add_cand(l, r);
            continue;
        }
        if (is_uninterp_const(r) && !assigned.count(r)) {
            try_add_cand(r, l);
            continue;
        }
        // Unit-coefficient linear equality elimination (preserving Int/Real sort!)
        if (l->sort()->is_numeric_sort() && r->sort()->is_numeric_sort()) {
            SMTAffineTerm diff = SMTAffineTerm::from_term(l);
            diff.add(Rational::mone(), SMTAffineTerm::from_term(r));
            if (diff.num_summands() == 0 || diff.num_summands() > 16) continue;
            bool is_int_eq = l->sort()->is_int_sort() && r->sort()->is_int_sort();
            if (is_int_eq && !diff.is_integral()) continue;
            for (const auto& se : diff.summands()) {
                Term* v = se.key;
                if (!is_uninterp_const(v) || assigned.count(v)) continue;
                if (!(se.value.is_one() || se.value == Rational::mone())) continue;
                bool v_int = v->sort()->is_int_sort();
                if (v_int && !is_int_eq) continue;
                SMTAffineTerm rhs_aff = diff;
                rhs_aff.add(se.value.negate(), v);
                if (se.value.is_one()) rhs_aff.negate();
                Sort* s = v_int ? th.int_sort() : th.real_sort();
                if (v_int && !rhs_aff.is_integral()) continue;
                try_add_cand(v, rhs_aff.to_term(th, s));
                break;
            }
        }
    }

    if (cands.empty()) return false;

    // Phase 3: Tarjan SCC cycle detection — keep only acyclic candidates
    std::vector<bool> keep = filter_acyclic_core_substs(cands);
    std::vector<std::pair<Term*, Term*>> kept;
    for (size_t i = 0; i < cands.size(); ++i) {
        if (keep[i]) kept.push_back(cands[i]);
    }
    if (kept.empty()) return false;

    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> full_map;
    auto defs = resolve_subst_map(th, kept, full_map);

    bool changed = false;
    for (Term*& a : assertions) {
        Term* na = subst_consts(th, a, full_map);
        if (na != a) {
            a = na;
            changed = true;
        }
    }
    // Note: substituted equalities become (= rhs rhs) -> true; remove trivial true assertions.
    std::vector<Term*> filtered;
    filtered.reserve(assertions.size());
    for (Term* a : assertions) {
        Term* sa = strip_annots_shallow(a);
        if (sa == th.true_term()) { changed = true; continue; }
        if (is_eq_app(sa) && sa->as_app()->param(0) == sa->as_app()->param(1)) {
            changed = true;
            continue;
        }
        filtered.push_back(a);
    }
    assertions.swap(filtered);
    for (auto& d : defs) out_elim_defs.push_back(d);
    return changed || !defs.empty();
}

// ---------------------- apply_conditional_definitions ----------------------

namespace {

bool parse_cond_def_clause(Term* raw,
                           Term*& out_target,
                           Rational& out_val,
                           std::vector<std::pair<Term*, bool>>& out_conds) {
    out_conds.clear();
    Term* t = strip_annots_shallow(raw);
    std::vector<Term*> disj;
    if (is_bool_app(t, smtlib::IMPLIES) && t->as_app()->num_params() == 2) {
        Term* ant = strip_annots_shallow(t->as_app()->param(0));
        Term* con = strip_annots_shallow(t->as_app()->param(1));
        if (!is_eq_app(con)) return false;
        std::vector<Term*> conjs;
        collect_flat_op(ant, smtlib::AND, conjs, 32);
        for (Term* c : conjs) {
            bool neg = false;
            Term* v = unwrap_not(c, neg);
            if (!is_uninterp_const(v) || !v->sort()->is_bool_sort()) return false;
            out_conds.emplace_back(v, !neg);
        }
        disj.push_back(con);
    } else if (is_bool_app(t, smtlib::OR)) {
        collect_flat_op(t, smtlib::OR, disj, 32);
        bool saw_eq = false;
        Term* eq_term = nullptr;
        for (Term* d : disj) {
            bool neg = false;
            Term* atom = unwrap_not(d, neg);
            if (!neg && is_eq_app(atom) && !saw_eq) {
                saw_eq = true;
                eq_term = atom;
            } else if (is_uninterp_const(atom) && atom->sort()->is_bool_sort()) {
                // Disjunct `~v` means condition `v = true`; disjunct `v` means condition `v = false`.
                out_conds.emplace_back(atom, neg);
            } else {
                return false;
            }
        }
        if (!saw_eq) return false;
        disj = {eq_term};
    } else {
        return false;
    }

    if (out_conds.empty() || out_conds.size() > 4) return false;
    Term* eq = disj[0];
    Term* l = eq->as_app()->param(0);
    Term* r = eq->as_app()->param(1);
    if (!l->sort()->is_numeric_sort() || !r->sort()->is_numeric_sort()) return false;
    if (is_uninterp_const(l) && r->is_constant()) {
        out_target = l;
        out_val = r->as_const()->rational();
    } else if (is_uninterp_const(r) && l->is_constant()) {
        out_target = r;
        out_val = l->as_const()->rational();
    } else {
        return false;
    }
    return true;
}

} // namespace

bool apply_conditional_definitions(Theory& th, std::vector<Term*>& assertions) {
    struct CondEntry {
        size_t assert_idx;
        Term* target;
        Rational val;
        std::vector<std::pair<Term*, bool>> conds; // sorted by Term*
    };
    struct GroupKey {
        Term* target;
        std::vector<Term*> vars;
        bool operator==(const GroupKey& o) const noexcept {
            return target == o.target && vars == o.vars;
        }
    };
    struct GroupKeyHash {
        size_t operator()(const GroupKey& k) const noexcept {
            size_t h = TermPtrHash{}(k.target);
            for (Term* v : k.vars) {
                h ^= TermPtrHash{}(v) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            }
            return h;
        }
    };

    std::unordered_map<GroupKey, std::vector<CondEntry>, GroupKeyHash> groups;
    std::vector<GroupKey> group_order;
    for (size_t i = 0; i < assertions.size(); ++i) {
        Term* target = nullptr;
        Rational val;
        std::vector<std::pair<Term*, bool>> conds;
        if (!parse_cond_def_clause(assertions[i], target, val, conds)) continue;
        std::sort(conds.begin(), conds.end(), [](const auto& a, const auto& b) {
            return (a.first->id() != b.first->id()) ? (a.first->id() < b.first->id())
                                                    : (a.second < b.second);
        });
        // Deduplicate & reject contradictory condition literals
        bool ok = true;
        std::vector<Term*> vars;
        for (size_t j = 0; j < conds.size(); ++j) {
            if (j > 0 && conds[j].first == conds[j - 1].first) {
                if (conds[j].second != conds[j - 1].second) { ok = false; break; }
                continue;
            }
            vars.push_back(conds[j].first);
        }
        if (!ok || vars.empty() || vars.size() > 4) continue;
        GroupKey gk{target, vars};
        auto [it, ins] = groups.try_emplace(gk);
        if (ins) group_order.push_back(it->first);
        it->second.push_back({i, target, std::move(val), std::move(conds)});
    }

    std::vector<bool> drop(assertions.size(), false);
    std::vector<Term*> new_defs;
    for (const auto& key : group_order) {
        const auto& entries = groups.at(key);
        const size_t m = key.vars.size();
        const size_t rows = size_t{1} << m;
        if (entries.size() != rows) continue;

        std::vector<bool> seen(rows, false);
        std::vector<Rational> table(rows, Rational::zero());
        bool complete = true;
        for (const auto& e : entries) {
            if (e.conds.size() != m) { complete = false; break; }
            size_t mask = 0;
            for (size_t j = 0; j < m; ++j) {
                if (e.conds[j].first != key.vars[j]) { complete = false; break; }
                if (e.conds[j].second) mask |= (size_t{1} << j);
            }
            if (!complete || seen[mask]) { complete = false; break; }
            seen[mask] = true;
            table[mask] = e.val;
        }
        if (!complete) continue;

        // Check exact affine fit: table[mask] == c0 + sum_j coeffs[j] * bit_j(mask)
        Rational c0 = table[0];
        std::vector<Rational> coeffs(m, Rational::zero());
        for (size_t j = 0; j < m; ++j) {
            coeffs[j] = table[size_t{1} << j].sub(c0);
        }
        bool linear = true;
        for (size_t mask = 0; mask < rows; ++mask) {
            Rational pred = c0;
            for (size_t j = 0; j < m; ++j) {
                if ((mask >> j) & 1u) pred = pred.add(coeffs[j]);
            }
            if (pred != table[mask]) { linear = false; break; }
        }
        if (!linear) continue;

        Sort* s = key.target->sort()->real_sort();
        if (s->is_int_sort()) {
            if (!c0.is_integral()) continue;
            bool all_int = true;
            for (const auto& c : coeffs) if (!c.is_integral()) { all_int = false; break; }
            if (!all_int) continue;
        }
        Sort* s2[2] = {s, s};
        Term* zero = th.constant(Rational::zero(), s);
        std::vector<Term*> sum_terms;
        if (!c0.is_zero()) sum_terms.push_back(th.constant(c0, s));
        for (size_t j = 0; j < m; ++j) {
            if (coeffs[j].is_zero()) continue;
            Term* cj = th.constant(coeffs[j], s);
            Term* ind = th.mk_ite(key.vars[j], cj, zero);
            sum_terms.push_back(ind);
        }
        Term* rhs = zero;
        if (!sum_terms.empty()) {
            rhs = sum_terms[0];
            FunctionSymbol* plus_fn = th.get_function(smtlib::PLUS, s2);
            for (size_t k = 1; k < sum_terms.size(); ++k) {
                rhs = th.term(plus_fn, rhs, sum_terms[k]);
            }
        }
        new_defs.push_back(th.mk_eq(key.target, rhs));
        for (const auto& e : entries) drop[e.assert_idx] = true;
    }

    if (new_defs.empty()) return false;
    std::vector<Term*> out;
    out.reserve(assertions.size());
    for (size_t i = 0; i < assertions.size(); ++i) {
        if (!drop[i]) out.push_back(assertions[i]);
    }
    for (Term* d : new_defs) out.push_back(d);
    assertions.swap(out);
    return true;
}

// ---------------------- apply_symmetry_breaking ----------------------

bool apply_symmetry_breaking(Theory& th, std::vector<Term*>& assertions) {
    if (assertions.empty()) return false;
    for (Term* a : assertions) {
        if (has_quant_or_match(a)) return false;
    }

    struct RangeRecord {
        std::vector<Term*> constants; // sorted distinct uninterpreted constants of same uninterpreted sort
        std::vector<Term*> terms;
    };

    std::vector<RangeRecord> records;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_range_term;

    for (Term* raw : assertions) {
        Term* a = strip_annots_shallow(raw);
        if (!is_bool_app(a, smtlib::OR)) continue;
        std::vector<Term*> disj;
        collect_flat_op(a, smtlib::OR, disj, 128);
        if (disj.size() < 2 || disj.size() > 64) continue;

        Term* common_t = nullptr;
        std::vector<Term*> csts;
        bool ok = true;
        for (Term* d : disj) {
            if (!is_eq_app(d)) { ok = false; break; }
            Term* l = d->as_app()->param(0);
            Term* r = d->as_app()->param(1);
            const Sort* rs = l->sort()->real_sort();
            bool is_uninterp_sort = !rs->is_bool_sort() && !rs->is_numeric_sort() &&
                                    !rs->is_array_sort() && !rs->is_bitvec_sort() &&
                                    !rs->is_finite_field_sort() &&
                                    !rs->is_datatype_sort() && !rs->is_internal();
            if (!is_uninterp_sort) { ok = false; break; }
            if (!is_uninterp_const(l) && !is_uninterp_const(r)) { ok = false; break; }
            if (!common_t) {
                if (is_uninterp_const(r)) { common_t = l; csts.push_back(r); }
                else { common_t = r; csts.push_back(l); }
            } else {
                if (l == common_t && is_uninterp_const(r)) csts.push_back(r);
                else if (r == common_t && is_uninterp_const(l)) csts.push_back(l);
                else { ok = false; break; }
            }
        }
        if (!ok || !common_t || csts.size() < 2) continue;
        // Skip if common_t is itself one of the constants (degenerate)
        std::sort(csts.begin(), csts.end(), term_id_less);
        csts.erase(std::unique(csts.begin(), csts.end()), csts.end());
        if (csts.size() < 2) continue;
        if (std::binary_search(csts.begin(), csts.end(), common_t, term_id_less)) continue;
        if (!seen_range_term.insert(common_t).second) continue;

        bool merged = false;
        for (auto& rec : records) {
            if (rec.constants == csts) {
                rec.terms.push_back(common_t);
                merged = true;
                break;
            }
        }
        if (!merged) records.push_back({std::move(csts), {common_t}});
    }

    std::vector<Term*> added;
    for (const auto& rec : records) {
        if (rec.terms.size() < 2 || rec.constants.size() < 2) continue;
        // Verify full invariance under swap(c0, c1) AND cyclic shift(c0 -> c1 -> ... -> c_{n-1} -> c0)
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> swap_p, cyc_p;
        swap_p[rec.constants[0]] = rec.constants[1];
        swap_p[rec.constants[1]] = rec.constants[0];
        for (size_t i = 0; i < rec.constants.size(); ++i) {
            cyc_p[rec.constants[i]] = rec.constants[(i + 1) % rec.constants.size()];
        }
        if (!assertions_invariant_under_perm(th, assertions, swap_p)) continue;
        if (!assertions_invariant_under_perm(th, assertions, cyc_p)) continue;

        // Progressive canonical assignment: t_i in {c_0, ..., c_i} for i < |C| - 1
        const size_t limit = std::min(rec.terms.size(), rec.constants.size() - 1);
        for (size_t i = 0; i < limit; ++i) {
            std::vector<Term*> lits;
            lits.reserve(i + 1);
            for (size_t j = 0; j <= i; ++j) {
                lits.push_back(th.mk_eq(rec.terms[i], rec.constants[j]));
            }
            added.push_back(mk_or_vec(th, lits));
        }
        break; // apply to one verified symmetry class per call to avoid invalidating subsequent classes
    }

    if (added.empty()) return false;
    for (Term* c : added) assertions.push_back(c);
    return true;
}

// ---------------------- tidy_quantifiers (qnt-tidy) ----------------------

namespace {

bool has_pattern_annot_shallow(const Term* t) noexcept {
    if (!t || !t->is_annotated()) return false;
    for (const auto& a : t->as_annot()->annotations()) {
        if (a.key == ":pattern" || a.key == ":no-pattern") return true;
    }
    return false;
}

bool has_unsafe_quant_body_construct(const Term* root) {
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_let() || t->is_match() || t->is_lambda()) return true;
        if (t->is_annotated()) {
            if (has_pattern_annot_shallow(t)) return true;
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_quantified()) {
            stk.push_back(t->as_quant()->subformula());
        } else if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) stk.push_back(p);
        }
    }
    return false;
}

Term* tidy_join_rm_unused(Theory& th, Term* root, size_t& out_changes) {
    // Iterative post-order rewrite for qnt_rm_unused + qnt_join (skips Let/Match/Lambda/pattern).
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
    struct Frame {
        Term* node;
        bool post;
    };
    std::vector<Frame> stk{{root, false}};
    while (!stk.empty()) {
        Frame fr = stk.back();
        stk.pop_back();
        Term* t = fr.node;
        if (!t || memo.count(t)) continue;
        if (t->is_constant() || t->is_variable() || t->is_let() || t->is_match() || t->is_lambda()) {
            memo[t] = t;
            continue;
        }
        if (t->is_annotated() && has_pattern_annot_shallow(t)) {
            memo[t] = t;
            continue;
        }
        if (!fr.post) {
            stk.push_back({t, true});
            if (t->is_annotated()) {
                stk.push_back({t->as_annot()->subterm(), false});
            } else if (t->is_quantified()) {
                if (!has_pattern_annot_shallow(t->as_quant()->subformula())) {
                    stk.push_back({t->as_quant()->subformula(), false});
                }
            } else if (t->is_application()) {
                for (Term* p : t->as_app()->parameters()) stk.push_back({p, false});
            }
            continue;
        }
        if (t->is_annotated()) {
            auto* an = t->as_annot();
            Term* ns = memo.at(an->subterm());
            memo[t] = (ns == an->subterm()) ? t : th.annotated_term(an->annotations(), ns);
            continue;
        }
        if (t->is_application()) {
            auto* app = t->as_app();
            bool ch = false;
            std::vector<Term*> nps;
            nps.reserve(app->num_params());
            for (Term* p : app->parameters()) {
                Term* np = memo.at(p);
                if (np != p) ch = true;
                nps.push_back(np);
            }
            memo[t] = ch ? th.term(app->function(), nps) : t;
            continue;
        }
        if (t->is_quantified()) {
            auto* q = t->as_quant();
            if (has_pattern_annot_shallow(q->subformula())) {
                memo[t] = t;
                continue;
            }
            Term* body = memo.at(q->subformula());
            // qnt_rm_unused: drop bound vars not occurring free in body (and deduplicate).
            std::unordered_set<TermVariable*> fvs(body->free_vars().begin(), body->free_vars().end());
            std::vector<TermVariable*> kept;
            std::unordered_set<TermVariable*> seen_v;
            kept.reserve(q->variables().size());
            bool dropped = false;
            for (TermVariable* v : q->variables()) {
                if (fvs.count(v) && seen_v.insert(v).second) kept.push_back(v);
                else dropped = true;
            }
            if (dropped) ++out_changes;
            if (kept.empty()) {
                memo[t] = body;
                continue;
            }
            // qnt_join: merge adjacent same-polarity quantifiers (capture-free because any
            // shadowed outer var is not free in body and was already dropped above).
            if (body->is_quantified() &&
                body->as_quant()->quantifier() == q->quantifier() &&
                !has_pattern_annot_shallow(body->as_quant()->subformula())) {
                auto* inner = body->as_quant();
                bool overlap = false;
                for (TermVariable* iv : inner->variables()) {
                    if (seen_v.count(iv)) { overlap = true; break; }
                }
                if (!overlap) {
                    kept.insert(kept.end(), inner->variables().begin(), inner->variables().end());
                    body = inner->subformula();
                    ++out_changes;
                }
            }
            if (!dropped && body == q->subformula()) {
                memo[t] = t;
            } else {
                memo[t] = q->is_forall()
                              ? static_cast<Term*>(th.forall(kept, body))
                              : static_cast<Term*>(th.exists(kept, body));
            }
            continue;
        }
        memo[t] = t;
    }
    return memo.at(root);
}

void collect_var_order(Term* root,
                       const std::unordered_set<TermVariable*>& target,
                       std::vector<TermVariable*>& out_order,
                       std::unordered_set<TermVariable*>& out_seen) {
    // Iterative pre-order walk matching veriT qnt_canon_rename topological ordering.
    struct Frame {
        Term* t;
        std::vector<TermVariable*> unshadow;
    };
    std::unordered_set<TermVariable*> shadowed;
    std::vector<Frame> stk;
    stk.push_back({root, {}});
    while (!stk.empty()) {
        if (!stk.back().t) {
            for (TermVariable* v : stk.back().unshadow) shadowed.erase(v);
            stk.pop_back();
            continue;
        }
        Term* t = stk.back().t;
        stk.back().t = nullptr;
        if (t->is_variable()) {
            TermVariable* tv = t->as_var();
            if (target.count(tv) && !shadowed.count(tv) && out_seen.insert(tv).second) {
                out_order.push_back(tv);
            }
        } else if (t->is_annotated()) {
            stk.push_back({t->as_annot()->subterm(), {}});
        } else if (t->is_quantified()) {
            auto* q = t->as_quant();
            std::vector<TermVariable*> added;
            for (TermVariable* bv : q->variables()) {
                if (target.count(bv) && shadowed.insert(bv).second) added.push_back(bv);
            }
            stk.push_back({q->subformula(), std::move(added)});
        } else if (t->is_application()) {
            const auto& params = t->as_app()->parameters();
            for (size_t i = params.size(); i > 0; --i) {
                stk.push_back({params[i - 1], {}});
            }
        }
    }
}

Term* tidy_canon_quant(Theory& th, Term* t, uint32_t depth, uint32_t app_depth,
                       const std::unordered_set<const Term*>& has_q, size_t& out_changes) {
    if (!t || depth > 64 || app_depth > 256 || !has_q.count(t)) return t;
    if (t->is_constant() || t->is_variable() || t->is_let() || t->is_match() || t->is_lambda()) return t;
    if (t->is_annotated()) {
        if (has_pattern_annot_shallow(t)) return t;
        Term* ns = tidy_canon_quant(th, t->as_annot()->subterm(), depth, app_depth + 1, has_q, out_changes);
        return (ns == t->as_annot()->subterm()) ? t : th.annotated_term(t->as_annot()->annotations(), ns);
    }
    if (t->is_application()) {
        auto* app = t->as_app();
        bool ch = false;
        std::vector<Term*> nps;
        nps.reserve(app->num_params());
        for (Term* p : app->parameters()) {
            Term* np = tidy_canon_quant(th, p, depth, app_depth + 1, has_q, out_changes);
            if (np != p) ch = true;
            nps.push_back(np);
        }
        return ch ? th.term(app->function(), nps) : t;
    }
    if (t->is_quantified()) {
        auto* q = t->as_quant();
        if (has_unsafe_quant_body_construct(q->subformula())) return t;
        std::unordered_set<TermVariable*> target(q->variables().begin(), q->variables().end());
        std::vector<TermVariable*> ordered;
        std::unordered_set<TermVariable*> seen;
        collect_var_order(q->subformula(), target, ordered, seen);
        for (TermVariable* v : q->variables()) {
            if (seen.insert(v).second) ordered.push_back(v);
        }
        // Guard against colliding with any already-free variable sharing a canonical name.
        std::unordered_set<std::string_view> free_names;
        for (TermVariable* fv : q->free_vars()) free_names.insert(fv->name());
        std::vector<TermVariable*> new_vars;
        new_vars.reserve(ordered.size());
        std::unordered_map<TermVariable*, Term*> subst;
        bool same_as_orig = (ordered.size() == q->variables().size());
        for (size_t i = 0; i < ordered.size(); ++i) {
            std::string cname = "@q" + std::to_string(depth + static_cast<uint32_t>(i));
            if (free_names.count(cname)) return t;
            TermVariable* nv = th.create_term_variable(cname, ordered[i]->sort());
            new_vars.push_back(nv);
            if (nv != ordered[i]) subst[ordered[i]] = nv;
            if (i < q->variables().size() && nv != q->variables()[i]) same_as_orig = false;
        }
        Term* renamed_body = subst.empty() ? q->subformula() : substitute_term(th, q->subformula(), subst);
        Term* canon_body = renamed_body;
        if (has_q.count(q->subformula())) {
            std::unordered_set<const Term*> inner_has_q;
            std::unordered_set<const Term*> vis;
            struct QFrame { const Term* n; bool post; };
            std::vector<QFrame> stk{{renamed_body, false}};
            while (!stk.empty()) {
                QFrame fr = stk.back();
                stk.pop_back();
                if (!fr.n) continue;
                if (!fr.post) {
                    if (!vis.insert(fr.n).second) continue;
                    stk.push_back({fr.n, true});
                    if (fr.n->is_annotated()) stk.push_back({fr.n->as_annot()->subterm(), false});
                    else if (fr.n->is_quantified()) stk.push_back({fr.n->as_quant()->subformula(), false});
                    else if (fr.n->is_application()) {
                        for (Term* p : fr.n->as_app()->parameters()) stk.push_back({p, false});
                    }
                } else {
                    bool qf = fr.n->is_quantified();
                    if (!qf && fr.n->is_annotated()) qf = inner_has_q.count(fr.n->as_annot()->subterm()) > 0;
                    else if (!qf && fr.n->is_application()) {
                        for (Term* p : fr.n->as_app()->parameters()) {
                            if (inner_has_q.count(p)) { qf = true; break; }
                        }
                    }
                    if (qf) inner_has_q.insert(fr.n);
                }
            }
            canon_body = tidy_canon_quant(th, renamed_body,
                                          depth + static_cast<uint32_t>(new_vars.size()),
                                          0, inner_has_q, out_changes);
        }
        if (same_as_orig && canon_body == q->subformula()) return t;
        ++out_changes;
        return q->is_forall()
                   ? static_cast<Term*>(th.forall(new_vars, canon_body))
                   : static_cast<Term*>(th.exists(new_vars, canon_body));
    }
    return t;
}

void collect_has_quant(const Term* root, std::unordered_set<const Term*>& out_has_q) {
    std::unordered_set<const Term*> vis;
    struct Frame { const Term* n; bool post; };
    std::vector<Frame> stk{{root, false}};
    while (!stk.empty()) {
        Frame fr = stk.back();
        stk.pop_back();
        if (!fr.n) continue;
        if (!fr.post) {
            if (!vis.insert(fr.n).second) continue;
            stk.push_back({fr.n, true});
            if (fr.n->is_annotated()) stk.push_back({fr.n->as_annot()->subterm(), false});
            else if (fr.n->is_quantified()) stk.push_back({fr.n->as_quant()->subformula(), false});
            else if (fr.n->is_application()) {
                for (Term* p : fr.n->as_app()->parameters()) stk.push_back({p, false});
            }
        } else {
            bool qf = fr.n->is_quantified();
            if (!qf && fr.n->is_annotated()) qf = out_has_q.count(fr.n->as_annot()->subterm()) > 0;
            else if (!qf && fr.n->is_application()) {
                for (Term* p : fr.n->as_app()->parameters()) {
                    if (out_has_q.count(p)) { qf = true; break; }
                }
            }
            if (qf) out_has_q.insert(fr.n);
        }
    }
}

} // namespace

bool tidy_quantifiers(Theory& th, std::vector<Term*>& assertions) {
    size_t changes = 0;
    bool any_quant = false;
    for (Term* a : assertions) {
        if (has_quant_or_match(a)) { any_quant = true; break; }
    }
    if (!any_quant) return false;
    for (Term*& a : assertions) {
        if (!has_quant_or_match(a)) continue;
        Term* joined = tidy_join_rm_unused(th, a, changes);
        std::unordered_set<const Term*> has_q;
        collect_has_quant(joined, has_q);
        Term* canon = tidy_canon_quant(th, joined, 0, 0, has_q, changes);
        if (canon != a) {
            a = canon;
            if (changes == 0) ++changes;
        }
    }
    // Deduplicate syntactically identical assertions produced by alpha-canonization.
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
    std::vector<Term*> dedup;
    dedup.reserve(assertions.size());
    for (Term* a : assertions) {
        if (seen.insert(a).second) dedup.push_back(a);
        else ++changes;
    }
    if (dedup.size() != assertions.size()) assertions.swap(dedup);
    return changes > 0;
}

// ---------------------- apply_unconstrained_simp ----------------------

namespace {

bool is_pure_uninterp_fun(const FunctionSymbol* fn) noexcept {
    return fn && fn->is_uninterpreted() && !fn->is_defined() && !fn->is_intern() &&
           !fn->is_constructor() && !fn->is_selector() && !fn->is_tester() &&
           !fn->is_model_value() && fn->indices().empty();
}

bool has_default_const(Sort* s) noexcept {
    if (!s) return false;
    Sort* rs = s->real_sort();
    if (rs->is_bool_sort() || rs->is_int_sort() || rs->is_real_sort() ||
        rs->is_bitvec_sort() || rs->is_finite_field_sort()) {
        return true;
    }
    if (rs->is_array_sort() && rs->args().size() >= 2) {
        return has_default_const(rs->args()[1]);
    }
    return false;
}

Term* mk_default_const(Theory& th, Sort* s) {
    if (!s) return nullptr;
    Sort* rs = s->real_sort();
    if (rs->is_bool_sort()) return th.false_term();
    if (rs->is_int_sort()) return th.numeral(0, rs);
    if (rs->is_real_sort()) return th.constant(Rational::zero(), rs);
    if (rs->is_bitvec_sort()) return th.bitvec_const(BigInt(0), rs->bitvec_width());
    if (rs->is_finite_field_sort()) return th.ff_const(BigInt(0), rs->ff_order());
    if (rs->is_array_sort() && rs->args().size() >= 2) {
        Term* ev = mk_default_const(th, rs->args()[1]);
        if (!ev) return nullptr;
        FunctionSymbol* cf = th.get_const_array_fun(rs);
        return cf ? th.term(cf, ev) : nullptr;
    }
    return nullptr;
}

bool is_sort_card_ge2(Sort* s, bool need_model) noexcept {
    if (!s) return false;
    Sort* rs = s->real_sort();
    if (rs->is_bool_sort() || rs->is_int_sort() || rs->is_real_sort()) return true;
    if (rs->is_bitvec_sort()) return rs->bitvec_width() >= 1;
    if (rs->is_finite_field_sort()) return rs->ff_order() >= BigInt(2);
    if (rs->is_array_sort() && rs->args().size() >= 2) {
        return is_sort_card_ge2(rs->args()[1], need_model) &&
               (!need_model || has_default_const(rs->args()[0]));
    }
    return false;
}

Term* mk_distinct_from(Theory& th, Term* y) {
    if (!y) return nullptr;
    Sort* rs = y->sort()->real_sort();
    if (rs->is_bool_sort()) return th.mk_not(y);
    if (rs->is_int_sort()) {
        Sort* s2[2] = {rs, rs};
        FunctionSymbol* add_f = th.get_function(smtlib::PLUS, s2);
        return add_f ? th.term(add_f, y, th.numeral(1, rs)) : nullptr;
    }
    if (rs->is_real_sort()) {
        Sort* s2[2] = {rs, rs};
        FunctionSymbol* add_f = th.get_function(smtlib::PLUS, s2);
        return add_f ? th.term(add_f, y, th.constant(Rational::one(), rs)) : nullptr;
    }
    if (rs->is_bitvec_sort()) {
        const uint32_t w = rs->bitvec_width();
        Sort* s2[2] = {rs, rs};
        FunctionSymbol* add_f = th.get_function(smtlib::BVADD, s2);
        return add_f ? th.term(add_f, y, th.bitvec_const(BigInt(1), w)) : nullptr;
    }
    if (rs->is_finite_field_sort()) {
        Sort* s2[2] = {rs, rs};
        FunctionSymbol* add_f = th.get_function(smtlib::FF_ADD, s2);
        return add_f ? th.term(add_f, y, th.ff_const(BigInt(1), rs->ff_order())) : nullptr;
    }
    if (rs->is_array_sort() && rs->args().size() >= 2) {
        Sort* idx_s = rs->args()[0];
        Sort* elem_s = rs->args()[1];
        Term* i0 = mk_default_const(th, idx_s);
        if (!i0) return nullptr;
        Sort* sel_s[2] = {rs, idx_s};
        Sort* sto_s[3] = {rs, idx_s, elem_s};
        FunctionSymbol* sel_f = th.get_function(smtlib::SELECT, sel_s);
        FunctionSymbol* sto_f = th.get_function(smtlib::STORE, sto_s);
        if (!sel_f || !sto_f) return nullptr;
        Term* d = mk_distinct_from(th, th.term(sel_f, y, i0));
        return d ? th.term(sto_f, y, i0, d) : nullptr;
    }
    return nullptr;
}

bool is_sort_infinite(Sort* s) noexcept {
    if (!s) return false;
    Sort* rs = s->real_sort();
    return rs->is_int_sort() || rs->is_real_sort();
}

bool sort_unsupported_for_unc(Sort* s) noexcept {
    if (!s) return true;
    Sort* rs = s->real_sort();
    if (rs->is_string_sort() || rs->is_reglan_sort() ||
        rs->is_fp_sort() || rs->is_rm_sort()) {
        return true;
    }
    for (Sort* a : rs->args()) {
        if (sort_unsupported_for_unc(a)) return true;
    }
    return false;
}

BigInt bv_unsigned_val(const Term* c, uint32_t w) {
    BigInt v = c->as_const()->as_bigint();
    BigInt r;
    mpz_fdiv_r_2exp(r.raw(), v.raw(), static_cast<mp_bitcnt_t>(w));
    return r;
}

Term* mk_bv_extract(Theory& th, Term* x, uint32_t hi, uint32_t lo) {
    Sort* rs = x->sort()->real_sort();
    if (lo == 0 && hi + 1 == rs->bitvec_width()) return x;
    std::string hs = std::to_string(hi);
    std::string ls = std::to_string(lo);
    std::string_view idxs[2] = {hs, ls};
    Sort* ps1[1] = {rs};
    FunctionSymbol* ef = th.get_function_with_result(smtlib::EXTRACT, idxs, nullptr, ps1);
    return ef ? th.term(ef, x) : nullptr;
}

Term* mk_bv_concat2(Theory& th, Term* hi, Term* lo) {
    Sort* s2[2] = {hi->sort()->real_sort(), lo->sort()->real_sort()};
    FunctionSymbol* cf = th.get_function(smtlib::CONCAT, s2);
    return cf ? th.term(cf, hi, lo) : nullptr;
}

Term* mk_bin(Theory& th, std::string_view op, Term* a, Term* b) {
    Sort* s2[2] = {a->sort()->real_sort(), b->sort()->real_sort()};
    FunctionSymbol* f = th.get_function(op, s2);
    return f ? th.term(f, a, b) : nullptr;
}

Term* mk_un(Theory& th, std::string_view op, Term* a) {
    Sort* s1[1] = {a->sort()->real_sort()};
    FunctionSymbol* f = th.get_function(op, s1);
    return f ? th.term(f, a) : nullptr;
}

} // namespace

size_t apply_unconstrained_simp(Theory& th,
                                std::vector<Term*>& assertions,
                                std::vector<UnconstrainedModelStep>* out_model_steps) {
    if (assertions.empty()) return 0;
    const bool need_model = (out_model_steps != nullptr);

    std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq> occ;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> unique_parent;
    std::unordered_map<const FunctionSymbol*, uint32_t> func_occ;

    // 1. Exact DAG-aware tree occurrence count (clamped at 2) and abort guard.
    struct Frame {
        Term* node;
        Term* parent;
    };
    std::vector<Frame> stk;
    stk.reserve(assertions.size() * 4);
    for (Term* root : assertions) {
        if (!root) continue;
        stk.push_back({root, nullptr});
    }

    while (!stk.empty()) {
        const Frame fr = stk.back();
        stk.pop_back();
        Term* cur = fr.node;
        if (!cur) continue;
        if (cur->is_quantified() || cur->is_match() || cur->is_lambda() ||
            cur->is_let() || cur->is_variable()) {
            return 0;
        }
        if (sort_unsupported_for_unc(cur->sort())) return 0;
        if (cur->is_annotated()) {
            // Preserve annotations conservatively; abort if annotated terms appear.
            return 0;
        }

        uint32_t& c = occ[cur];
        if (c >= 2) continue;
        if (c == 1) {
            c = 2;
            unique_parent.erase(cur);
            if (cur->is_application()) {
                auto* app = cur->as_app();
                uint32_t& fc = func_occ[app->function()];
                if (fc < 2) ++fc;
                for (Term* ch : app->parameters()) {
                    stk.push_back({ch, cur});
                }
            }
            continue;
        }

        c = 1;
        unique_parent[cur] = fr.parent;
        if (cur->is_application()) {
            auto* app = cur->as_app();
            FunctionSymbol* fn = app->function();
            std::string_view nm = fn->name();
            if (nm == "as-array" || nm == "as_array") return 0;
            uint32_t& fc = func_occ[fn];
            if (fc < 2) ++fc;
            for (Term* ch : app->parameters()) {
                stk.push_back({ch, cur});
            }
        }
    }

    // 2. Seed unconstrained leaves (0-ary uninterpreted constants and single-occurrence UFs).
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> unconstrained;
    std::vector<Term*> work;
    for (const auto& [t, cnt] : occ) {
        if (cnt != 1 || !t->is_application()) continue;
        auto* app = t->as_app();
        FunctionSymbol* fn = app->function();
        if (!is_pure_uninterp_fun(fn)) continue;
        if (app->num_params() == 0 || func_occ[fn] == 1) {
            if (unconstrained.insert(t).second) {
                work.push_back(t);
            }
        }
    }
    if (work.empty()) return 0;

    auto is_unc = [&](Term* t) noexcept { return unconstrained.count(t) > 0; };

    auto is_parent_unconstrained = [&](Term* parent) -> bool {
        auto it = occ.find(parent);
        if (it == occ.end() || it->second != 1) return false;
        if (!parent->is_application()) return false;
        auto* app = parent->as_app();
        FunctionSymbol* fn = app->function();
        std::string_view nm = fn->name();
        const auto ps = app->parameters();
        const size_t n = ps.size();
        if (n == 0) return false;

        // Unary bijections / surjective maps
        if (n == 1) {
            if (nm == smtlib::NOT || nm == smtlib::BVNOT || nm == smtlib::BVNEG ||
                nm == smtlib::MINUS || nm == smtlib::EXTRACT) {
                return is_unc(ps[0]);
            }
            if (is_pure_uninterp_fun(fn)) {
                if (func_occ[fn] == 1) return true;
                return !need_model && is_unc(ps[0]) && is_sort_infinite(ps[0]->sort());
            }
            return false;
        }

        // Pure uninterpreted function of arity >= 2
        if (is_pure_uninterp_fun(fn)) {
            if (func_occ[fn] == 1) return true;
            if (!need_model) {
                for (Term* ch : ps) {
                    if (is_unc(ch) && is_sort_infinite(ch->sort())) return true;
                }
            }
            return false;
        }

        // Equality / disequality / bvcomp
        if (n == 2 && ps[0] != ps[1]) {
            if (nm == smtlib::EQUALS || nm == smtlib::DISTINCT) {
                return (is_unc(ps[0]) || is_unc(ps[1])) && is_sort_card_ge2(ps[0]->sort(), need_model);
            }
            if (nm == smtlib::BVCOMP) {
                return is_unc(ps[0]) || is_unc(ps[1]);
            }
            if (nm == smtlib::LT || nm == smtlib::LEQ || nm == smtlib::GT || nm == smtlib::GEQ) {
                return (is_unc(ps[0]) || is_unc(ps[1])) &&
                       ps[0]->sort()->real_sort()->is_numeric_sort();
            }
            // Bit-vector comparisons
            if (nm == smtlib::BVULT || nm == smtlib::BVULE || nm == smtlib::BVUGT || nm == smtlib::BVUGE ||
                nm == smtlib::BVSLT || nm == smtlib::BVSLE || nm == smtlib::BVSGT || nm == smtlib::BVSGE) {
                const bool u0 = is_unc(ps[0]);
                const bool u1 = is_unc(ps[1]);
                if (u0 && u1) return true;
                if (!u0 && !u1) return false;
                Term* other = u0 ? ps[1] : ps[0];
                if (!other->is_constant() || !other->sort()->real_sort()->is_bitvec_sort()) return false;
                const uint32_t w = other->sort()->real_sort()->bitvec_width();
                if (w == 0) return false;
                const BigInt val = bv_unsigned_val(other, w);
                const bool is_signed = (nm == smtlib::BVSLT || nm == smtlib::BVSLE ||
                                        nm == smtlib::BVSGT || nm == smtlib::BVSGE);
                const bool swap = (nm == smtlib::BVULE || nm == smtlib::BVUGT ||
                                   nm == smtlib::BVSLE || nm == smtlib::BVSGT);
                BigInt edge = is_signed ? BigInt::pow2(w - 1) : BigInt(0);
                if (swap == u0) {
                    // Bitwise complement modulo 2^w: (2^w - 1) - edge
                    edge = (BigInt::pow2(w) - BigInt(1)) - edge;
                }
                return val != edge;
            }
            if (nm == smtlib::SELECT) {
                return is_unc(ps[0]);
            }
            if (nm == smtlib::DIVIDE) {
                if (!parent->sort()->real_sort()->is_real_sort()) return false;
                if (!is_unc(ps[0]) || !ps[0]->sort()->real_sort()->is_real_sort()) return false;
                return is_unc(ps[1]) ||
                       (ps[1]->is_constant() && !ps[1]->as_const()->rational().is_zero());
            }
        }

        // ITE: any two unconstrained children make parent unconstrained
        if (nm == smtlib::ITE && n == 3) {
            int cnt = (is_unc(ps[0]) ? 1 : 0) + (is_unc(ps[1]) ? 1 : 0) + (is_unc(ps[2]) ? 1 : 0);
            return cnt >= 2;
        }

        // Array store: both base array and stored value unconstrained
        if (nm == smtlib::STORE && n == 3) {
            return is_unc(ps[0]) && is_unc(ps[2]);
        }

        // Group operations: any single unconstrained child (same sort) suffices
        if (nm == smtlib::XOR || nm == smtlib::BVXOR || nm == smtlib::BVADD || nm == smtlib::BVSUB) {
            for (Term* ch : ps) {
                if (is_unc(ch)) return true;
            }
            return false;
        }
        if (nm == smtlib::BVXNOR && n == 2) {
            return is_unc(ps[0]) || is_unc(ps[1]);
        }
        if (nm == smtlib::PLUS || nm == smtlib::MINUS) {
            Sort* prs = parent->sort()->real_sort();
            for (Term* ch : ps) {
                if (is_unc(ch) && ch->sort()->real_sort() == prs) return true;
            }
            return false;
        }

        // Operators requiring ALL children unconstrained (occ==1 guarantees distinctness)
        if (nm == smtlib::AND || nm == smtlib::OR || nm == smtlib::IMPLIES ||
            nm == smtlib::BVAND || nm == smtlib::BVOR || nm == smtlib::CONCAT) {
            for (Term* ch : ps) {
                if (!is_unc(ch)) return false;
            }
            return true;
        }
        if (n == 2 && (nm == smtlib::BVNAND || nm == smtlib::BVNOR ||
                       nm == smtlib::BVSHL || nm == smtlib::BVLSHR || nm == smtlib::BVASHR ||
                       nm == smtlib::BVUDIV || nm == smtlib::BVUREM || nm == smtlib::BVSDIV ||
                       nm == smtlib::BVSREM || nm == smtlib::BVSMOD)) {
            return is_unc(ps[0]) && is_unc(ps[1]);
        }

        // Bit-vector multiplication: one unconstrained child, all others unconstrained or odd const
        if (nm == smtlib::BVMUL) {
            bool has_u = false;
            for (Term* ch : ps) {
                if (is_unc(ch)) {
                    has_u = true;
                } else if (ch->is_constant() && ch->sort()->real_sort()->is_bitvec_sort()) {
                    const uint32_t w = ch->sort()->real_sort()->bitvec_width();
                    if (w == 0) return false;
                    if (BigInt::smt_mod(bv_unsigned_val(ch, w), BigInt(2)).is_zero()) return false;
                } else {
                    return false;
                }
            }
            return has_u;
        }

        // Numeric multiplication
        if (nm == smtlib::MUL) {
            Sort* prs = parent->sort()->real_sort();
            if (prs->is_real_sort()) {
                bool has_u = false;
                for (Term* ch : ps) {
                    if (is_unc(ch) && ch->sort()->real_sort()->is_real_sort()) {
                        has_u = true;
                    } else if (is_unc(ch) ||
                               (ch->is_constant() && !ch->as_const()->rational().is_zero())) {
                        continue;
                    } else {
                        return false;
                    }
                }
                return has_u;
            }
            if (prs->is_int_sort()) {
                bool has_u = false;
                for (Term* ch : ps) {
                    if (is_unc(ch)) {
                        has_u = true;
                    } else if (ch->is_constant() &&
                               (ch->as_const()->rational().is_one() ||
                                ch->as_const()->rational().is_mone())) {
                        continue;
                    } else {
                        return false;
                    }
                }
                return has_u;
            }
        }
        return false;
    };

    // 3. Propagate unconstrainedness bottom-up along unique-parent tree.
    while (!work.empty()) {
        Term* cur = work.back();
        work.pop_back();
        auto pit = unique_parent.find(cur);
        if (pit == unique_parent.end() || !pit->second) continue;
        Term* parent = pit->second;
        if (unconstrained.count(parent)) continue;
        if (is_parent_unconstrained(parent)) {
            unconstrained.insert(parent);
            work.push_back(parent);
        }
    }

    // 3b. Constructive Z3-style right-inverse emitter for a maximal eliminated node.
    //     Every written symbol has occ==1 (0-ary var) or func_occ==1 (k-ary UF),
    //     so emitted steps are guaranteed interference-free.
    auto emit_inverse = [&](auto&& self, Term* node, Term* target,
                            std::vector<UnconstrainedModelStep>& steps) -> bool {
        if (!node || !target || !node->is_application()) return false;
        auto* app = node->as_app();
        FunctionSymbol* fn = app->function();
        const auto ps = app->parameters();
        const size_t n = ps.size();
        if (is_pure_uninterp_fun(fn)) {
            if (n == 0) {
                steps.push_back(UnconstrainedModelStep{
                    UnconstrainedModelStep::Kind::ScalarDef, node, target, nullptr});
                return true;
            }
            if (func_occ[fn] == 1) {
                steps.push_back(UnconstrainedModelStep{
                    UnconstrainedModelStep::Kind::UfConstDef, nullptr, target, fn});
                return true;
            }
            return false;
        }
        std::string_view nm = fn->name();
        Sort* prs = node->sort()->real_sort();

        // Unary bijections & extract
        if (n == 1) {
            if (nm == smtlib::NOT) return self(self, ps[0], th.mk_not(target), steps);
            if (nm == smtlib::BVNOT) {
                Term* nt = mk_un(th, smtlib::BVNOT, target);
                return nt && self(self, ps[0], nt, steps);
            }
            if (nm == smtlib::BVNEG) {
                Term* nt = mk_un(th, smtlib::BVNEG, target);
                return nt && self(self, ps[0], nt, steps);
            }
            if (nm == smtlib::MINUS) {
                Term* nt = mk_un(th, smtlib::MINUS, target);
                return nt && self(self, ps[0], nt, steps);
            }
            if (nm == smtlib::EXTRACT && fn->indices().size() == 2) {
                const uint32_t hi = static_cast<uint32_t>(std::stoul(std::string(fn->indices()[0])));
                const uint32_t lo = static_cast<uint32_t>(std::stoul(std::string(fn->indices()[1])));
                const uint32_t w = ps[0]->sort()->real_sort()->bitvec_width();
                Term* val = target;
                if (lo > 0) {
                    val = mk_bv_concat2(th, val, th.bitvec_const(BigInt(0), lo));
                    if (!val) return false;
                }
                if (hi + 1 < w) {
                    val = mk_bv_concat2(th, th.bitvec_const(BigInt(0), w - 1 - hi), val);
                    if (!val) return false;
                }
                return self(self, ps[0], val, steps);
            }
            return false;
        }

        // Binary ops: =, distinct, bvcomp, numeric comparisons, BV comparisons, select, divide
        if (n == 2) {
            if (nm == smtlib::EQUALS || nm == smtlib::DISTINCT) {
                const bool u0 = is_unc(ps[0]);
                Term* uch = u0 ? ps[0] : ps[1];
                Term* other = u0 ? ps[1] : ps[0];
                Term* dist = mk_distinct_from(th, other);
                if (!dist) return false;
                Term* rhs = (nm == smtlib::EQUALS)
                    ? th.mk_ite(target, other, dist)
                    : th.mk_ite(target, dist, other);
                return self(self, uch, rhs, steps);
            }
            if (nm == smtlib::BVCOMP) {
                const bool u0 = is_unc(ps[0]);
                Term* uch = u0 ? ps[0] : ps[1];
                Term* other = u0 ? ps[1] : ps[0];
                Term* dist = mk_distinct_from(th, other);
                if (!dist) return false;
                Term* cond = th.mk_eq(target, th.bitvec_const(BigInt(1), 1));
                return self(self, uch, th.mk_ite(cond, other, dist), steps);
            }
            if (nm == smtlib::LT || nm == smtlib::LEQ || nm == smtlib::GT || nm == smtlib::GEQ) {
                const bool u0 = is_unc(ps[0]);
                Term* uch = u0 ? ps[0] : ps[1];
                Term* other = u0 ? ps[1] : ps[0];
                Sort* os = other->sort()->real_sort();
                Term* one = os->is_int_sort() ? static_cast<Term*>(th.numeral(1, os))
                                              : static_cast<Term*>(th.constant(Rational::one(), os));
                Term* plus1 = mk_bin(th, smtlib::PLUS, other, one);
                Term* minus1 = mk_bin(th, smtlib::MINUS, other, one);
                if (!plus1 || !minus1) return false;
                // Canonicalize relative to `uch OP other`:
                //   u < o  => ite(t, o-1, o)     u > o  => ite(t, o+1, o)
                //   u <= o => ite(t, o, o+1)     u >= o => ite(t, o, o-1)
                const bool is_lt = (u0 && nm == smtlib::LT) || (!u0 && nm == smtlib::GT);
                const bool is_gt = (u0 && nm == smtlib::GT) || (!u0 && nm == smtlib::LT);
                const bool is_le = (u0 && nm == smtlib::LEQ) || (!u0 && nm == smtlib::GEQ);
                Term* rhs = is_lt ? th.mk_ite(target, minus1, other)
                          : is_gt ? th.mk_ite(target, plus1, other)
                          : is_le ? th.mk_ite(target, other, plus1)
                                  : th.mk_ite(target, other, minus1);
                return self(self, uch, rhs, steps);
            }
            if (nm == smtlib::BVULT || nm == smtlib::BVULE || nm == smtlib::BVUGT || nm == smtlib::BVUGE ||
                nm == smtlib::BVSLT || nm == smtlib::BVSLE || nm == smtlib::BVSGT || nm == smtlib::BVSGE) {
                const uint32_t w = ps[0]->sort()->real_sort()->bitvec_width();
                const bool is_signed = (nm == smtlib::BVSLT || nm == smtlib::BVSLE ||
                                        nm == smtlib::BVSGT || nm == smtlib::BVSGE);
                Term* lo_c = is_signed ? th.bitvec_const(BigInt::pow2(w - 1), w)
                                       : th.bitvec_const(BigInt(0), w);
                Term* hi_c = is_signed ? th.bitvec_const(BigInt::pow2(w - 1) - BigInt(1), w)
                                       : th.bitvec_const(BigInt::pow2(w) - BigInt(1), w);
                const bool u0 = is_unc(ps[0]);
                const bool u1 = is_unc(ps[1]);
                if (u0 && u1) {
                    // lo_c < hi_c (for all w >= 1, both unsigned and signed)
                    const bool is_lt = (nm == smtlib::BVULT || nm == smtlib::BVSLT);
                    const bool is_le = (nm == smtlib::BVULE || nm == smtlib::BVSLE);
                    const bool is_gt = (nm == smtlib::BVUGT || nm == smtlib::BVSGT);
                    Term* r0 = is_lt ? lo_c
                             : is_le ? th.mk_ite(target, lo_c, hi_c)
                             : is_gt ? th.mk_ite(target, hi_c, lo_c)
                                     : lo_c;
                    Term* r1 = is_lt ? th.mk_ite(target, hi_c, lo_c)
                             : is_le ? lo_c
                             : is_gt ? lo_c
                                     : th.mk_ite(target, lo_c, hi_c);
                    return self(self, ps[0], r0, steps) && self(self, ps[1], r1, steps);
                }
                Term* uch = u0 ? ps[0] : ps[1];
                Term* c = u0 ? ps[1] : ps[0];
                // Canonicalize to `uch OP c`:
                const bool is_lt = (u0 && (nm == smtlib::BVULT || nm == smtlib::BVSLT)) ||
                                   (!u0 && (nm == smtlib::BVUGT || nm == smtlib::BVSGT));
                const bool is_gt = (u0 && (nm == smtlib::BVUGT || nm == smtlib::BVSGT)) ||
                                   (!u0 && (nm == smtlib::BVULT || nm == smtlib::BVSLT));
                const bool is_le = (u0 && (nm == smtlib::BVULE || nm == smtlib::BVSLE)) ||
                                   (!u0 && (nm == smtlib::BVUGE || nm == smtlib::BVSGE));
                Term* rhs = is_lt ? th.mk_ite(target, lo_c, c)
                          : is_gt ? th.mk_ite(target, hi_c, c)
                          : is_le ? th.mk_ite(target, c, hi_c)
                                  : th.mk_ite(target, c, lo_c);
                return self(self, uch, rhs, steps);
            }
            if (nm == smtlib::SELECT) {
                FunctionSymbol* cf = th.get_const_array_fun(ps[0]->sort()->real_sort());
                return cf && self(self, ps[0], th.term(cf, target), steps);
            }
            if (nm == smtlib::DIVIDE) {
                if (is_unc(ps[1])) {
                    return self(self, ps[1], th.constant(Rational::one(), prs), steps) &&
                           self(self, ps[0], target, steps);
                }
                Term* prod = mk_bin(th, smtlib::MUL, target, ps[1]);
                return prod && self(self, ps[0], prod, steps);
            }
            if (nm == smtlib::BVXNOR) {
                const bool u0 = is_unc(ps[0]);
                Term* uch = u0 ? ps[0] : ps[1];
                Term* other = u0 ? ps[1] : ps[0];
                Term* inv = mk_bin(th, smtlib::BVXNOR, target, other);
                return inv && self(self, uch, inv, steps);
            }
            if (nm == smtlib::BVNAND || nm == smtlib::BVNOR) {
                const uint32_t w = prs->bitvec_width();
                Term* nt = mk_un(th, smtlib::BVNOT, target);
                Term* id_c = (nm == smtlib::BVNAND)
                    ? th.bitvec_const(BigInt::pow2(w) - BigInt(1), w)
                    : th.bitvec_const(BigInt(0), w);
                return nt && self(self, ps[0], nt, steps) && self(self, ps[1], id_c, steps);
            }
            if (nm == smtlib::BVSHL || nm == smtlib::BVLSHR || nm == smtlib::BVASHR ||
                nm == smtlib::BVUREM || nm == smtlib::BVSREM || nm == smtlib::BVSMOD) {
                const uint32_t w = prs->bitvec_width();
                return self(self, ps[0], target, steps) &&
                       self(self, ps[1], th.bitvec_const(BigInt(0), w), steps);
            }
            if (nm == smtlib::BVUDIV || nm == smtlib::BVSDIV) {
                const uint32_t w = prs->bitvec_width();
                return self(self, ps[0], target, steps) &&
                       self(self, ps[1], th.bitvec_const(BigInt(1), w), steps);
            }
        }

        // ITE
        if (nm == smtlib::ITE && n == 3) {
            if (is_unc(ps[0]) && is_unc(ps[1])) {
                return self(self, ps[0], th.true_term(), steps) &&
                       self(self, ps[1], target, steps);
            }
            if (is_unc(ps[0]) && is_unc(ps[2])) {
                return self(self, ps[0], th.false_term(), steps) &&
                       self(self, ps[2], target, steps);
            }
            return self(self, ps[1], target, steps) && self(self, ps[2], target, steps);
        }

        // Array store
        if (nm == smtlib::STORE && n == 3) {
            Sort* sel_s[2] = {prs, ps[1]->sort()->real_sort()};
            FunctionSymbol* sel_f = th.get_function(smtlib::SELECT, sel_s);
            if (!sel_f) return false;
            return self(self, ps[0], target, steps) &&
                   self(self, ps[2], th.term(sel_f, target, ps[1]), steps);
        }

        // Group ops (XOR, BVXOR, BVADD, BVSUB, PLUS, MINUS)
        if (nm == smtlib::XOR) {
            size_t ui = SIZE_MAX;
            for (size_t i = 0; i < n; ++i) if (is_unc(ps[i])) { ui = i; break; }
            if (ui == SIZE_MAX) return false;
            Term* acc = target;
            for (size_t i = 0; i < n; ++i) {
                if (i != ui) acc = th.mk_xor(acc, ps[i]);
            }
            return self(self, ps[ui], acc, steps);
        }
        if (nm == smtlib::BVXOR) {
            size_t ui = SIZE_MAX;
            for (size_t i = 0; i < n; ++i) if (is_unc(ps[i])) { ui = i; break; }
            if (ui == SIZE_MAX) return false;
            Term* acc = target;
            for (size_t i = 0; i < n; ++i) {
                if (i != ui) {
                    acc = mk_bin(th, smtlib::BVXOR, acc, ps[i]);
                    if (!acc) return false;
                }
            }
            return self(self, ps[ui], acc, steps);
        }
        if (nm == smtlib::BVADD || nm == smtlib::PLUS) {
            const std::string_view sub_op = (nm == smtlib::BVADD) ? smtlib::BVSUB : smtlib::MINUS;
            size_t ui = SIZE_MAX;
            for (size_t i = 0; i < n; ++i) {
                if (is_unc(ps[i]) && ps[i]->sort()->real_sort() == prs) { ui = i; break; }
            }
            if (ui == SIZE_MAX) return false;
            Term* acc = target;
            for (size_t i = 0; i < n; ++i) {
                if (i != ui) {
                    acc = mk_bin(th, sub_op, acc, ps[i]);
                    if (!acc) return false;
                }
            }
            return self(self, ps[ui], acc, steps);
        }
        if (nm == smtlib::BVSUB || nm == smtlib::MINUS) {
            const std::string_view add_op = (nm == smtlib::BVSUB) ? smtlib::BVADD : smtlib::PLUS;
            const std::string_view sub_op = nm;
            size_t ui = SIZE_MAX;
            for (size_t i = 0; i < n; ++i) {
                if (is_unc(ps[i]) && ps[i]->sort()->real_sort() == prs) { ui = i; break; }
            }
            if (ui == SIZE_MAX) return false;
            if (ui == 0) {
                Term* acc = target;
                for (size_t i = 1; i < n; ++i) {
                    acc = mk_bin(th, add_op, acc, ps[i]);
                    if (!acc) return false;
                }
                return self(self, ps[0], acc, steps);
            }
            Term* acc = ps[0];
            for (size_t i = 1; i < n; ++i) {
                if (i != ui) {
                    acc = mk_bin(th, sub_op, acc, ps[i]);
                    if (!acc) return false;
                }
            }
            acc = mk_bin(th, sub_op, acc, target);
            return acc && self(self, ps[ui], acc, steps);
        }

        // All-unconstrained n-ary Boolean / BV ops
        if (nm == smtlib::AND || nm == smtlib::OR) {
            Term* id_c = (nm == smtlib::AND) ? static_cast<Term*>(th.true_term())
                                             : static_cast<Term*>(th.false_term());
            if (!self(self, ps[0], target, steps)) return false;
            for (size_t i = 1; i < n; ++i) {
                if (!self(self, ps[i], id_c, steps)) return false;
            }
            return true;
        }
        if (nm == smtlib::IMPLIES) {
            for (size_t i = 0; i + 1 < n; ++i) {
                if (!self(self, ps[i], th.true_term(), steps)) return false;
            }
            return self(self, ps[n - 1], target, steps);
        }
        if (nm == smtlib::BVAND || nm == smtlib::BVOR) {
            const uint32_t w = prs->bitvec_width();
            Term* id_c = (nm == smtlib::BVAND)
                ? th.bitvec_const(BigInt::pow2(w) - BigInt(1), w)
                : th.bitvec_const(BigInt(0), w);
            if (!self(self, ps[0], target, steps)) return false;
            for (size_t i = 1; i < n; ++i) {
                if (!self(self, ps[i], id_c, steps)) return false;
            }
            return true;
        }
        if (nm == smtlib::CONCAT) {
            uint32_t hi = prs->bitvec_width();
            for (size_t i = 0; i < n; ++i) {
                const uint32_t cw = ps[i]->sort()->real_sort()->bitvec_width();
                const uint32_t lo = hi - cw;
                Term* sl = mk_bv_extract(th, target, hi - 1, lo);
                if (!sl || !self(self, ps[i], sl, steps)) return false;
                hi = lo;
            }
            return true;
        }

        // BVMUL: multiply target by modular inverse of odd constant product, set extra unc kids to 1
        if (nm == smtlib::BVMUL) {
            const uint32_t w = prs->bitvec_width();
            const BigInt mod = BigInt::pow2(w);
            size_t ui = SIZE_MAX;
            BigInt cprod(1);
            for (size_t i = 0; i < n; ++i) {
                if (is_unc(ps[i])) {
                    if (ui == SIZE_MAX) {
                        ui = i;
                    } else if (!self(self, ps[i], th.bitvec_const(BigInt(1), w), steps)) {
                        return false;
                    }
                } else {
                    BigInt cv = bv_unsigned_val(ps[i], w);
                    cprod = BigInt::smt_mod(cprod * cv, mod);
                }
            }
            if (ui == SIZE_MAX) return false;
            BigInt inv;
            if (mpz_invert(inv.raw(), cprod.raw(), mod.raw()) == 0) return false;
            Term* rhs = inv.is_one() ? target : mk_bin(th, smtlib::BVMUL, target, th.bitvec_const(inv, w));
            return rhs && self(self, ps[ui], rhs, steps);
        }

        // Numeric MUL
        if (nm == smtlib::MUL) {
            size_t ui = SIZE_MAX;
            Rational cprod = Rational::one();
            Term* one_c = prs->is_int_sort() ? static_cast<Term*>(th.numeral(1, prs))
                                             : static_cast<Term*>(th.constant(Rational::one(), prs));
            for (size_t i = 0; i < n; ++i) {
                if (is_unc(ps[i]) && ui == SIZE_MAX && ps[i]->sort()->real_sort() == prs) {
                    ui = i;
                } else if (is_unc(ps[i])) {
                    Sort* cs = ps[i]->sort()->real_sort();
                    Term* c1 = cs->is_int_sort() ? static_cast<Term*>(th.numeral(1, cs))
                                                 : static_cast<Term*>(th.constant(Rational::one(), cs));
                    if (!self(self, ps[i], c1, steps)) return false;
                } else {
                    cprod = cprod.mul(ps[i]->as_const()->rational());
                }
            }
            (void)one_c;
            if (ui == SIZE_MAX || cprod.is_zero()) return false;
            Term* rhs = target;
            if (cprod.is_mone()) {
                rhs = mk_un(th, smtlib::MINUS, target);
            } else if (!cprod.is_one()) {
                if (!prs->is_real_sort()) return false;
                rhs = mk_bin(th, smtlib::MUL, target, th.constant(Rational::one().div(cprod), prs));
            }
            return rhs && self(self, ps[ui], rhs, steps);
        }

        return false;
    };

    // 4. Replace maximal compound unconstrained subterms top-down.
    size_t elims = 0;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
    auto rewrite = [&](auto&& self, Term* t, bool is_root) -> Term* {
        if (!t || !t->is_application()) return t;
        auto* app = t->as_app();
        if (app->num_params() == 0) return t;
        if (unconstrained.count(t)) {
            Term* repl = nullptr;
            if (is_root && t->sort()->real_sort()->is_bool_sort()) {
                repl = th.true_term();
            } else {
                FunctionSymbol* sk = th.get_or_create_fresh_aux_fun("@unc", {}, t->sort());
                repl = th.term(sk);
            }
            if (out_model_steps) {
                std::vector<UnconstrainedModelStep> local_steps;
                if (!emit_inverse(emit_inverse, t, repl, local_steps)) {
                    // Fallback defensively if an inverse could not be built for this logic.
                    return t;
                }
                for (auto& st : local_steps) out_model_steps->push_back(std::move(st));
            }
            ++elims;
            return repl;
        }
        if (auto it = memo.find(t); it != memo.end()) return it->second;
        bool changed = false;
        std::vector<Term*> nps;
        nps.reserve(app->num_params());
        for (Term* ch : app->parameters()) {
            Term* nch = self(self, ch, false);
            if (nch != ch) changed = true;
            nps.push_back(nch);
        }
        Term* res = changed ? th.term(app->function(), nps) : t;
        memo.emplace(t, res);
        return res;
    };

    for (Term*& a : assertions) {
        a = rewrite(rewrite, a, true);
    }
    return elims;
}

// ---------------------- run_core_preproc ----------------------

CorePreprocStats run_core_preproc(Theory& th,
                                  std::vector<Term*>& assertions,
                                  std::vector<std::pair<Term*, Term*>>& out_elim_defs,
                                  bool enable_symmetry_breaking,
                                  bool enable_unconstrained_simp,
                                  std::vector<UnconstrainedModelStep>* out_unc_model_steps) {
    CorePreprocStats stats;
    // 0. Expand define-fun aliases before any structural/substitution pass so defined
    //    symbols are never misclassified as uninterpreted variables.
    if (th.has_defined_funs()) {
        for (Term*& a : assertions) {
            a = expand_definitions(th, a);
        }
    }
    // 0b. Tidy quantified formulas (qnt_rm_unused + qnt_join + qnt_canon_rename + dedup).
    if (tidy_quantifiers(th, assertions)) {
        ++stats.tidied_quants;
    }
    // 1. Common conjunct factoring
    for (Term*& a : assertions) {
        Term* na = factor_common_conjuncts(th, a);
        if (na != a) {
            a = na;
            ++stats.factored_disj;
        }
    }
    // 2. Conditional linear definitions (before substitution erases constant names)
    size_t before_cd = assertions.size();
    if (apply_conditional_definitions(th, assertions)) {
        stats.cond_defs += (before_cd > assertions.size()) ? (before_cd - assertions.size()) : 1;
    }
    // 3. Variable elimination by substitution with Tarjan cycle checking
    size_t before_defs = out_elim_defs.size();
    apply_core_subst(th, assertions, out_elim_defs);
    stats.eliminated_vars = out_elim_defs.size() - before_defs;

    // 3b. Unconstrained variable/UF simplification (with Z3-style model reconstruction when requested)
    if (enable_unconstrained_simp) {
        stats.unconstrained_elims = apply_unconstrained_simp(th, assertions, out_unc_model_steps);
    }

    // 4. Learn globally implied UF equalities from disjunctions
    auto learned = learn_implied_equalities(th, assertions);
    if (!learned.empty()) {
        stats.learned_eqs = learned.size();
        for (Term* eq : learned) assertions.push_back(eq);
    }

    // 5. UF range-constraint symmetry breaking
    if (enable_symmetry_breaking) {
        size_t before_sym = assertions.size();
        if (apply_symmetry_breaking(th, assertions) && assertions.size() > before_sym) {
            stats.sym_clauses = assertions.size() - before_sym;
        }
    }
    return stats;
}

} // namespace helix
