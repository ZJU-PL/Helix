#include "logic/term_utils.hpp"
#include "logic/print_term.hpp"

#include <algorithm>
#include <unordered_set>

namespace helix {

std::span<TermVariable* const> Term::free_vars() const {
    if (!free_vars_computed_) {
        compute_free_vars(this);
    }
    return {free_vars_, num_free_vars_};
}

std::string Term::to_string() const {
    return print_term::format_term(this, true);
}

std::string Term::to_string_direct() const {
    return print_term::format_term(this, false);
}

void compute_free_vars(const Term* root) {
    if (root->free_vars_computed()) return;
    Theory* th = root->theory();

    struct Frame {
        const Term* term;
        bool post;
    };
    std::vector<Frame> st;
    st.push_back({root, false});

    while (!st.empty()) {
        auto [t, post] = st.back();
        st.pop_back();
        if (t->free_vars_computed()) continue;

        if (!post) {
            st.push_back({t, true});
            switch (t->kind()) {
                case TermKind::Constant:
                case TermKind::Variable:
                    break;
                case TermKind::Application:
                    for (Term* p : t->as_app()->parameters()) {
                        if (!p->free_vars_computed()) st.push_back({p, false});
                    }
                    break;
                case TermKind::Let:
                    if (!t->as_let()->subterm()->free_vars_computed()) {
                        st.push_back({t->as_let()->subterm(), false});
                    }
                    for (Term* v : t->as_let()->values()) {
                        if (!v->free_vars_computed()) st.push_back({v, false});
                    }
                    break;
                case TermKind::Quantified:
                    if (!t->as_quant()->subformula()->free_vars_computed()) {
                        st.push_back({t->as_quant()->subformula(), false});
                    }
                    break;
                case TermKind::Annotated:
                    if (!t->as_annot()->subterm()->free_vars_computed()) {
                        st.push_back({t->as_annot()->subterm(), false});
                    }
                    break;
                case TermKind::Lambda:
                    if (!t->as_lambda()->subterm()->free_vars_computed()) {
                        st.push_back({t->as_lambda()->subterm(), false});
                    }
                    break;
                case TermKind::Match:
                    if (!t->as_match()->data_term()->free_vars_computed()) {
                        st.push_back({t->as_match()->data_term(), false});
                    }
                    for (const auto& c : t->as_match()->cases()) {
                        if (!c.body->free_vars_computed()) st.push_back({c.body, false});
                    }
                    break;
            }
        } else {
            std::vector<TermVariable*> fvs;
            auto add_fv = [&](TermVariable* v) {
                if (std::find(fvs.begin(), fvs.end(), v) == fvs.end()) {
                    fvs.push_back(v);
                }
            };
            auto add_all = [&](std::span<TermVariable* const> src) {
                for (TermVariable* v : src) add_fv(v);
            };
            switch (t->kind()) {
                case TermKind::Constant:
                    break;
                case TermKind::Variable:
                    add_fv(const_cast<TermVariable*>(t->as_var()));
                    break;
                case TermKind::Application:
                    for (Term* p : t->as_app()->parameters()) add_all(p->free_vars());
                    break;
                case TermKind::Let: {
                    const auto* lt = t->as_let();
                    for (TermVariable* v : lt->subterm()->free_vars()) {
                        bool bound = false;
                        for (TermVariable* bv : lt->variables()) {
                            if (v == bv) { bound = true; break; }
                        }
                        if (!bound) add_fv(v);
                    }
                    for (Term* val : lt->values()) add_all(val->free_vars());
                    break;
                }
                case TermKind::Quantified: {
                    const auto* q = t->as_quant();
                    for (TermVariable* v : q->subformula()->free_vars()) {
                        bool bound = false;
                        for (TermVariable* bv : q->variables()) {
                            if (v == bv) { bound = true; break; }
                        }
                        if (!bound) add_fv(v);
                    }
                    break;
                }
                case TermKind::Annotated:
                    add_all(t->as_annot()->subterm()->free_vars());
                    break;
                case TermKind::Lambda: {
                    const auto* lm = t->as_lambda();
                    for (TermVariable* v : lm->subterm()->free_vars()) {
                        bool bound = false;
                        for (TermVariable* bv : lm->variables()) {
                            if (v == bv) { bound = true; break; }
                        }
                        if (!bound) add_fv(v);
                    }
                    break;
                }
                case TermKind::Match: {
                    const auto* mt = t->as_match();
                    add_all(mt->data_term()->free_vars());
                    for (const auto& c : mt->cases()) {
                        for (TermVariable* v : c.body->free_vars()) {
                            bool bound = false;
                            for (TermVariable* bv : c.vars) {
                                if (v == bv) { bound = true; break; }
                            }
                            if (!bound) add_fv(v);
                        }
                    }
                    break;
                }
            }
            if (fvs.empty()) {
                t->set_free_vars({});
            } else {
                TermVariable** arr = th->alloc_var_array(fvs);
                t->set_free_vars(std::span<TermVariable* const>(arr, fvs.size()));
            }
        }
    }
}

namespace {

Term* subst_impl(Theory& theory, Term* root,
                 std::vector<std::unordered_map<TermVariable*, Term*>>& scopes,
                 std::unordered_map<Term*, Term*>& memo,
                 bool unlet_only) {
    auto lookup_var = [&](TermVariable* v) -> Term* {
        for (size_t i = scopes.size(); i > 0; --i) {
            auto it = scopes[i - 1].find(v);
            if (it != scopes[i - 1].end()) return it->second;
        }
        return v;
    };

    auto active_empty = [&]() {
        for (const auto& s : scopes) if (!s.empty()) return false;
        return true;
    };

    // Fast path: recursive with depth guard or iterative. Let's use explicit recursion for small depth?
    // No! SMT formulas can be deeply nested (10k+ let chains), so write iterative!
    struct Frame {
        Term* t;
        bool post;
        bool pushed_scope;
    };
    // For nested scopes with memoization, invalidate/don't share memo across non-empty binder scopes.
    // Even simpler: compute memo key only when scopes.size() == 1 (base scope), and for inner bound scopes
    // use a per-scope memo map!
    std::function<Term*(Term*)> go;
    std::vector<std::unordered_map<Term*, Term*>> memo_stack;
    memo_stack.push_back(std::move(memo));

    struct Work {
        Term* t;
        enum State : uint8_t {
            Enter,
            AfterLetVals,
            ExitLet,
            ExitBinder,
            ExitApp,
            ExitAnnot,
            EnterMatchCase,
            ExitMatchCase,
            ExitMatch
        } state;
        size_t saved_idx;
    };
    std::vector<Work> st;
    std::vector<Term*> result_stack;
    std::vector<std::vector<TermVariable*>> binder_vars_stack;
    std::vector<std::vector<TermVariable*>> finished_match_vars;
    auto push_binder_scope = [&](std::span<TermVariable* const> bvars, Term* body) {
        std::unordered_set<TermVariable*> shadowed(bvars.begin(), bvars.end());
        std::unordered_set<TermVariable*> forbidden;
        for (TermVariable* fv : body->free_vars()) {
            if (shadowed.count(fv)) continue;
            Term* repl = lookup_var(fv);
            if (repl != fv) {
                for (TermVariable* rfv : repl->free_vars()) {
                    forbidden.insert(rfv);
                }
            }
        }
        std::unordered_map<TermVariable*, Term*> inner;
        std::vector<TermVariable*> new_vars;
        bool renamed = false;
        new_vars.reserve(bvars.size());
        for (TermVariable* v : bvars) {
            if (forbidden.count(v)) {
                TermVariable* fv = theory.create_fresh_term_variable(v->name(), v->sort());
                inner[v] = fv;
                new_vars.push_back(fv);
                renamed = true;
            } else {
                inner[v] = v;
                new_vars.push_back(v);
            }
        }
        scopes.push_back(std::move(inner));
        memo_stack.emplace_back();
        if (renamed) binder_vars_stack.push_back(std::move(new_vars));
        else binder_vars_stack.emplace_back();
    };

    st.push_back({root, Work::Enter, 0});
    while (!st.empty()) {
        Work w = st.back();
        st.pop_back();
        Term* t = w.t;

        switch (w.state) {
            case Work::Enter: {
                if (!unlet_only || t->is_let()) {
                    // Check memo
                    auto& cur_memo = memo_stack.back();
                    auto it = cur_memo.find(t);
                    if (it != cur_memo.end()) {
                        result_stack.push_back(it->second);
                        break;
                    }
                } else {
                    auto& cur_memo = memo_stack.back();
                    auto it = cur_memo.find(t);
                    if (it != cur_memo.end()) {
                        result_stack.push_back(it->second);
                        break;
                    }
                }

                switch (t->kind()) {
                    case TermKind::Constant:
                        result_stack.push_back(t);
                        break;
                    case TermKind::Variable:
                        result_stack.push_back(lookup_var(t->as_var()));
                        break;
                    case TermKind::Application: {
                        auto* app = t->as_app();
                        if (app->num_params() == 0) {
                            result_stack.push_back(t);
                            break;
                        }
                        st.push_back({t, Work::ExitApp, result_stack.size()});
                        for (size_t i = app->num_params(); i > 0; --i) {
                            st.push_back({app->param(i - 1), Work::Enter, 0});
                        }
                        break;
                    }
                    case TermKind::Let: {
                        auto* lt = t->as_let();
                        st.push_back({t, Work::AfterLetVals, result_stack.size()});
                        for (size_t i = lt->values().size(); i > 0; --i) {
                            st.push_back({lt->values()[i - 1], Work::Enter, 0});
                        }
                        break;
                    }
                    case TermKind::Quantified: {
                        auto* q = t->as_quant();
                        push_binder_scope(q->variables(), q->subformula());
                        st.push_back({t, Work::ExitBinder, 0});
                        st.push_back({q->subformula(), Work::Enter, 0});
                        break;
                    }
                    case TermKind::Lambda: {
                        auto* lm = t->as_lambda();
                        push_binder_scope(lm->variables(), lm->subterm());
                        st.push_back({t, Work::ExitBinder, 0});
                        st.push_back({lm->subterm(), Work::Enter, 0});
                        break;
                    }
                    case TermKind::Annotated: {
                        auto* at = t->as_annot();
                        st.push_back({t, Work::ExitAnnot, 0});
                        st.push_back({at->subterm(), Work::Enter, 0});
                        break;
                    }
                    case TermKind::Match: {
                        auto* mt = t->as_match();
                        st.push_back({t, Work::ExitMatch, result_stack.size()});
                        for (size_t i = mt->cases().size(); i > 0; --i) {
                            st.push_back({t, Work::EnterMatchCase, i - 1});
                        }
                        st.push_back({mt->data_term(), Work::Enter, 0});
                        break;
                    }
                }
                break;
            }
            case Work::ExitApp: {
                auto* app = t->as_app();
                size_t n = app->num_params();
                size_t base = result_stack.size() - n;
                bool changed = false;
                for (size_t i = 0; i < n; ++i) {
                    if (result_stack[base + i] != app->param(i)) { changed = true; break; }
                }
                Term* res = changed
                    ? theory.term(app->function(), std::span<Term* const>(result_stack.data() + base, n))
                    : t;
                result_stack.resize(base);
                memo_stack.back()[t] = res;
                result_stack.push_back(res);
                break;
            }
            case Work::AfterLetVals: {
                auto* lt = t->as_let();
                size_t n = lt->variables().size();
                size_t base = result_stack.size() - n;
                std::unordered_map<TermVariable*, Term*> inner;
                for (size_t i = 0; i < n; ++i) {
                    inner[lt->variables()[i]] = result_stack[base + i];
                }
                result_stack.resize(base);
                scopes.push_back(std::move(inner));
                memo_stack.emplace_back();
                st.push_back({t, Work::ExitLet, 0});
                st.push_back({lt->subterm(), Work::Enter, 0});
                break;
            }
            case Work::ExitLet: {
                Term* res = result_stack.back();
                scopes.pop_back();
                memo_stack.pop_back();
                memo_stack.back()[t] = res;
                break;
            }
            case Work::ExitBinder: {
                Term* new_body = result_stack.back();
                result_stack.pop_back();
                scopes.pop_back();
                memo_stack.pop_back();
                std::vector<TermVariable*> renamed_vars = std::move(binder_vars_stack.back());
                binder_vars_stack.pop_back();
                Term* res = t;
                if (t->is_quantified()) {
                    auto* q = t->as_quant();
                    if (new_body != q->subformula() || !renamed_vars.empty()) {
                        auto vars = renamed_vars.empty() ? q->variables() : std::span<TermVariable* const>(renamed_vars);
                        res = theory.quantified_formula(q->quantifier(), vars, new_body);
                    }
                } else if (t->is_lambda()) {
                    auto* lm = t->as_lambda();
                    if (new_body != lm->subterm() || !renamed_vars.empty()) {
                        auto vars = renamed_vars.empty() ? lm->variables() : std::span<TermVariable* const>(renamed_vars);
                        res = theory.lambda(vars, new_body);
                    }
                }
                memo_stack.back()[t] = res;
                result_stack.push_back(res);
                break;
            }
            case Work::ExitAnnot: {
                Term* new_sub = result_stack.back();
                result_stack.pop_back();
                auto* at = t->as_annot();
                Term* res = (new_sub == at->subterm()) ? t : theory.annotated_term(at->annotations(), new_sub);
                memo_stack.back()[t] = res;
                result_stack.push_back(res);
                break;
            }
            case Work::EnterMatchCase: {
                auto* mt = t->as_match();
                const auto& mc = mt->cases()[w.saved_idx];
                push_binder_scope(mc.vars, mc.body);
                st.push_back({t, Work::ExitMatchCase, w.saved_idx});
                st.push_back({mc.body, Work::Enter, 0});
                break;
            }
            case Work::ExitMatchCase: {
                scopes.pop_back();
                memo_stack.pop_back();
                finished_match_vars.push_back(std::move(binder_vars_stack.back()));
                binder_vars_stack.pop_back();
                break;
            }
            case Work::ExitMatch: {
                auto* mt = t->as_match();
                size_t nc = mt->cases().size();
                size_t base = result_stack.size() - (nc + 1);
                size_t mv_base = finished_match_vars.size() - nc;
                Term* new_data = result_stack[base];
                bool changed = (new_data != mt->data_term());
                std::vector<MatchTerm::Case> new_cases(mt->cases().begin(), mt->cases().end());
                for (size_t i = 0; i < nc; ++i) {
                    Term* nb = result_stack[base + 1 + i];
                    if (nb != mt->cases()[i].body) {
                        changed = true;
                        new_cases[i].body = nb;
                    }
                    if (!finished_match_vars[mv_base + i].empty()) {
                        changed = true;
                        new_cases[i].vars = std::move(finished_match_vars[mv_base + i]);
                    }
                }
                result_stack.resize(base);
                finished_match_vars.resize(mv_base);
                Term* res = changed ? theory.match(new_data, new_cases) : t;
                memo_stack.back()[t] = res;
                result_stack.push_back(res);
                break;
            }
        }
    }
    (void)active_empty;
    return result_stack.back();
}

} // namespace

Term* formula_unlet(Term* term) {
    Theory& th = *term->theory();
    std::vector<std::unordered_map<TermVariable*, Term*>> scopes(1);
    std::unordered_map<Term*, Term*> memo;
    return subst_impl(th, term, scopes, memo, true);
}

Term* substitute_term(Theory& theory, Term* root,
                      const std::unordered_map<TermVariable*, Term*>& subst) {
    if (subst.empty()) return root;
    std::vector<std::unordered_map<TermVariable*, Term*>> scopes;
    scopes.push_back(subst);
    std::unordered_map<Term*, Term*> memo;
    return subst_impl(theory, root, scopes, memo, false);
}

Term* strip_annotations(Term* term) {
    if (!term) return nullptr;
    Theory& th = *term->theory();
    return transform_term(th, term, [](Term* t) -> Term* {
        if (t->is_annotated()) return t->as_annot()->subterm();
        return t;
    });
}

Term* transform_term(Theory& theory, Term* root,
                     const std::function<Term*(Term*)>& rewrite_post,
                     const std::function<bool()>& should_cancel) {
    std::unordered_map<Term*, Term*> memo;
    struct Work {
        Term* t;
        bool post;
    };
    std::vector<Work> st;
    std::vector<Term*> rstack;
    st.push_back({root, false});
    uint64_t steps = 0;

    while (!st.empty()) {
        if (should_cancel && (++steps & 4095u) == 0 && should_cancel()) {
            return nullptr;
        }
        auto [t, post] = st.back();
        st.pop_back();
        if (!post) {
            auto it = memo.find(t);
            if (it != memo.end()) {
                rstack.push_back(it->second);
                continue;
            }
            st.push_back({t, true});
            switch (t->kind()) {
                case TermKind::Constant:
                case TermKind::Variable:
                    break;
                case TermKind::Application:
                    for (size_t i = t->as_app()->num_params(); i > 0; --i) {
                        st.push_back({t->as_app()->param(i - 1), false});
                    }
                    break;
                case TermKind::Let:
                    st.push_back({t->as_let()->subterm(), false});
                    for (size_t i = t->as_let()->values().size(); i > 0; --i) {
                        st.push_back({t->as_let()->values()[i - 1], false});
                    }
                    break;
                case TermKind::Quantified:
                    st.push_back({t->as_quant()->subformula(), false});
                    break;
                case TermKind::Annotated:
                    st.push_back({t->as_annot()->subterm(), false});
                    break;
                case TermKind::Lambda:
                    st.push_back({t->as_lambda()->subterm(), false});
                    break;
                case TermKind::Match:
                    for (size_t i = t->as_match()->cases().size(); i > 0; --i) {
                        st.push_back({t->as_match()->cases()[i - 1].body, false});
                    }
                    st.push_back({t->as_match()->data_term(), false});
                    break;
            }
        } else {
            Term* rebuilt = t;
            switch (t->kind()) {
                case TermKind::Constant:
                case TermKind::Variable:
                    break;
                case TermKind::Application: {
                    auto* app = t->as_app();
                    size_t n = app->num_params();
                    if (n > 0) {
                        size_t base = rstack.size() - n;
                        bool changed = false;
                        for (size_t i = 0; i < n; ++i) {
                            if (rstack[base + i] != app->param(i)) { changed = true; break; }
                        }
                        if (changed) rebuilt = theory.term(app->function(), std::span<Term* const>(rstack.data() + base, n));
                        rstack.resize(base);
                    }
                    break;
                }
                case TermKind::Let: {
                    auto* lt = t->as_let();
                    size_t n = lt->values().size();
                    size_t base = rstack.size() - (n + 1);
                    Term* nsub = rstack[base + n];
                    bool changed = (nsub != lt->subterm());
                    for (size_t i = 0; i < n; ++i) {
                        if (rstack[base + i] != lt->values()[i]) { changed = true; break; }
                    }
                    if (changed) rebuilt = theory.let(lt->variables(), std::span<Term* const>(rstack.data() + base, n), nsub);
                    rstack.resize(base);
                    break;
                }
                case TermKind::Quantified: {
                    auto* q = t->as_quant();
                    Term* nb = rstack.back(); rstack.pop_back();
                    if (nb != q->subformula()) rebuilt = theory.quantified_formula(q->quantifier(), q->variables(), nb);
                    break;
                }
                case TermKind::Annotated: {
                    auto* at = t->as_annot();
                    Term* ns = rstack.back(); rstack.pop_back();
                    if (ns != at->subterm()) rebuilt = theory.annotated_term(at->annotations(), ns);
                    break;
                }
                case TermKind::Lambda: {
                    auto* lm = t->as_lambda();
                    Term* ns = rstack.back(); rstack.pop_back();
                    if (ns != lm->subterm()) rebuilt = theory.lambda(lm->variables(), ns);
                    break;
                }
                case TermKind::Match: {
                    auto* mt = t->as_match();
                    size_t nc = mt->cases().size();
                    size_t base = rstack.size() - (nc + 1);
                    Term* nd = rstack[base];
                    bool changed = (nd != mt->data_term());
                    std::vector<MatchTerm::Case> cases(mt->cases().begin(), mt->cases().end());
                    for (size_t i = 0; i < nc; ++i) {
                        if (rstack[base + 1 + i] != cases[i].body) {
                            changed = true;
                            cases[i].body = rstack[base + 1 + i];
                        }
                    }
                    rstack.resize(base);
                    if (changed) rebuilt = theory.match(nd, cases);
                    break;
                }
            }
            Term* final_t = rewrite_post(rebuilt);
            if (!final_t) return nullptr;
            memo[t] = final_t;
            rstack.push_back(final_t);
        }
    }
    return rstack.back();
}

void collect_uninterpreted_funs(const Term* root, std::unordered_set<FunctionSymbol*>& out) {
    std::unordered_set<const Term*> visited;
    std::vector<const Term*> st{root};
    while (!st.empty()) {
        const Term* t = st.back();
        st.pop_back();
        if (!visited.insert(t).second) continue;
        switch (t->kind()) {
            case TermKind::Application: {
                auto* app = t->as_app();
                if (app->function()->is_uninterpreted()) {
                    out.insert(app->function());
                }
                for (Term* p : app->parameters()) st.push_back(p);
                break;
            }
            case TermKind::Let:
                st.push_back(t->as_let()->subterm());
                for (Term* v : t->as_let()->values()) st.push_back(v);
                break;
            case TermKind::Quantified:
                st.push_back(t->as_quant()->subformula());
                break;
            case TermKind::Annotated:
                st.push_back(t->as_annot()->subterm());
                break;
            case TermKind::Lambda:
                st.push_back(t->as_lambda()->subterm());
                break;
            case TermKind::Match:
                st.push_back(t->as_match()->data_term());
                for (const auto& c : t->as_match()->cases()) st.push_back(c.body);
                break;
            default:
                break;
        }
    }
}

size_t dag_size(const Term* root) {
    std::unordered_set<const Term*> visited;
    std::vector<const Term*> st{root};
    while (!st.empty()) {
        const Term* t = st.back();
        st.pop_back();
        if (!visited.insert(t).second) continue;
        switch (t->kind()) {
            case TermKind::Application:
                for (Term* p : t->as_app()->parameters()) st.push_back(p);
                break;
            case TermKind::Let:
                st.push_back(t->as_let()->subterm());
                for (Term* v : t->as_let()->values()) st.push_back(v);
                break;
            case TermKind::Quantified:
                st.push_back(t->as_quant()->subformula());
                break;
            case TermKind::Annotated:
                st.push_back(t->as_annot()->subterm());
                break;
            case TermKind::Lambda:
                st.push_back(t->as_lambda()->subterm());
                break;
            case TermKind::Match:
                st.push_back(t->as_match()->data_term());
                for (const auto& c : t->as_match()->cases()) st.push_back(c.body);
                break;
            default:
                break;
        }
    }
    return visited.size();
}

namespace {

// Collect all defined function symbols reachable from `term` without recursing
// on call depth (avoids stack overflow on deep define-fun chains like sv-comp).
void collect_defined_funs(Term* root, std::vector<FunctionSymbol*>& out_callees,
                          const std::function<bool()>& should_cancel) {
    std::unordered_set<Term*> visited;
    std::unordered_set<FunctionSymbol*> seen_fn;
    std::vector<Term*> st{root};
    while (!st.empty()) {
        if (should_cancel && should_cancel()) return;
        Term* t = st.back();
        st.pop_back();
        if (!t || !visited.insert(t).second) continue;
        switch (t->kind()) {
            case TermKind::Application: {
                auto* app = t->as_app();
                FunctionSymbol* fs = app->function();
                if (fs->is_defined() && fs->definition() && seen_fn.insert(fs).second) {
                    out_callees.push_back(fs);
                }
                for (Term* p : app->parameters()) st.push_back(p);
                break;
            }
            case TermKind::Let:
                st.push_back(t->as_let()->subterm());
                for (Term* v : t->as_let()->values()) st.push_back(v);
                break;
            case TermKind::Quantified:
                st.push_back(t->as_quant()->subformula());
                break;
            case TermKind::Annotated:
                st.push_back(t->as_annot()->subterm());
                break;
            case TermKind::Lambda:
                st.push_back(t->as_lambda()->subterm());
                break;
            case TermKind::Match:
                st.push_back(t->as_match()->data_term());
                for (const auto& c : t->as_match()->cases()) st.push_back(c.body);
                break;
            default:
                break;
        }
    }
}

Term* apply_expanded_defs(Theory& theory, Term* root,
                          const std::unordered_map<FunctionSymbol*, Term*>& def_memo,
                          const std::function<bool()>& should_cancel) {
    return transform_term(theory, root, [&](Term* t) -> Term* {
        if (should_cancel && should_cancel()) return nullptr;
        if (t->is_application()) {
            auto* app = t->as_app();
            FunctionSymbol* fs = app->function();
            if (fs->is_defined()) {
                auto it = def_memo.find(fs);
                if (it == def_memo.end()) return t;
                Term* expanded_def = it->second;
                auto dvars = fs->definition_vars();
                if (dvars.empty()) return expanded_def;
                if (app->num_params() < dvars.size()) return t;
                std::unordered_map<TermVariable*, Term*> subst;
                for (size_t i = 0; i < dvars.size(); ++i) {
                    subst[dvars[i]] = app->param(i);
                }
                return substitute_term(theory, expanded_def, subst);
            }
        }
        return t;
    }, should_cancel);
}

} // namespace

Term* expand_definitions(Theory& theory, Term* root,
                         const std::function<bool()>& should_cancel) {
    if (!root || !theory.has_defined_funs()) return root;
    // Iterative post-order topological sort of all reachable define-fun symbols.
    std::vector<FunctionSymbol*> order;
    std::unordered_map<FunctionSymbol*, uint8_t> state; // 0/absent=unvisited, 1=visiting, 2=done
    std::vector<std::pair<FunctionSymbol*, bool>> dfs;
    std::vector<FunctionSymbol*> root_callees;
    collect_defined_funs(root, root_callees, should_cancel);
    if (should_cancel && should_cancel()) return nullptr;
    for (FunctionSymbol* fs : root_callees) {
        if (!state.count(fs)) dfs.emplace_back(fs, false);
    }
    while (!dfs.empty()) {
        if (should_cancel && should_cancel()) return nullptr;
        auto [fs, exit] = dfs.back();
        dfs.pop_back();
        if (exit) {
            state[fs] = 2;
            order.push_back(fs);
            continue;
        }
        if (state[fs] != 0) continue;
        state[fs] = 1;
        dfs.emplace_back(fs, true);
        std::vector<FunctionSymbol*> callees;
        collect_defined_funs(fs->definition(), callees, should_cancel);
        if (should_cancel && should_cancel()) return nullptr;
        for (FunctionSymbol* c : callees) {
            if (state[c] == 0) dfs.emplace_back(c, false);
        }
    }
    std::unordered_map<FunctionSymbol*, Term*> def_memo;
    def_memo.reserve(order.size() * 2 + 1);
    for (FunctionSymbol* fs : order) {
        if (should_cancel && should_cancel()) return nullptr;
        Term* expanded = apply_expanded_defs(theory, fs->definition(), def_memo, should_cancel);
        if (!expanded) return nullptr;
        def_memo[fs] = expanded;
    }
    return apply_expanded_defs(theory, root, def_memo, should_cancel);
}

bool term_contains_quantifier(const Term* root) {
    std::unordered_set<const Term*> visited;
    std::vector<const Term*> st{root};
    while (!st.empty()) {
        const Term* t = st.back();
        st.pop_back();
        if (!visited.insert(t).second) continue;
        if (t->is_quantified()) return true;
        if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) st.push_back(p);
        } else if (t->is_let()) {
            st.push_back(t->as_let()->subterm());
            for (Term* v : t->as_let()->values()) st.push_back(v);
        } else if (t->is_annotated()) {
            st.push_back(t->as_annot()->subterm());
        } else if (t->is_match()) {
            st.push_back(t->as_match()->data_term());
            for (const auto& c : t->as_match()->cases()) st.push_back(c.body);
        }
    }
    return false;
}

bool term_contains_array(const Term* root) {
    std::unordered_set<const Term*> visited;
    std::vector<const Term*> st{root};
    while (!st.empty()) {
        const Term* t = st.back();
        st.pop_back();
        if (!visited.insert(t).second) continue;
        if (t->sort()->is_array_sort()) return true;
        if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) st.push_back(p);
        } else if (t->is_let()) {
            st.push_back(t->as_let()->subterm());
            for (Term* v : t->as_let()->values()) st.push_back(v);
        } else if (t->is_quantified()) {
            st.push_back(t->as_quant()->subformula());
        } else if (t->is_annotated()) {
            st.push_back(t->as_annot()->subterm());
        }
    }
    return false;
}

bool term_contains_datatype(const Term* root) {
    std::unordered_set<const Term*> visited;
    std::vector<const Term*> st{root};
    while (!st.empty()) {
        const Term* t = st.back();
        st.pop_back();
        if (!visited.insert(t).second) continue;
        if (t->is_match()) return true;
        if (t->sort()->is_datatype_sort()) return true;
        if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) st.push_back(p);
        } else if (t->is_let()) {
            st.push_back(t->as_let()->subterm());
            for (Term* v : t->as_let()->values()) st.push_back(v);
        } else if (t->is_quantified()) {
            st.push_back(t->as_quant()->subformula());
        } else if (t->is_annotated()) {
            st.push_back(t->as_annot()->subterm());
        } else if (t->is_match()) {
            return true;
        }
    }
    return false;
}

Term* util_not(Theory& theory, Term* t) { return theory.mk_not(t); }
Term* util_and(Theory& theory, std::span<Term* const> args) { return theory.mk_and(args); }
Term* util_or(Theory& theory, std::span<Term* const> args) { return theory.mk_or(args); }
Term* util_implies(Theory& theory, Term* a, Term* b) { return theory.mk_implies(a, b); }

} // namespace helix
