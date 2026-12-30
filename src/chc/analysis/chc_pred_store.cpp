#include "chc/analysis/chc_pred_store.hpp"

#include "chc/analysis/chc_karr.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <set>

namespace helix::chc {

// =========================================================================
// PredStore
// =========================================================================

PredStore::PredStore(const ChcProblem& prob)
    : prob_(prob), th_(*prob.th),
      preds_(prob.rels.size()),
      pred_sets_(prob.rels.size()),
      rel_param_sets_(prob.rels.size()) {
    for (size_t r = 0; r < prob.rels.size(); ++r) {
        const auto& ps = prob.rels[r].canonical_params;
        rel_param_sets_[r].insert(ps.begin(), ps.end());
    }
}

size_t PredStore::total_preds() const noexcept {
    size_t tot = 0;
    for (const auto& v : preds_) tot += v.size();
    return tot;
}

Term* PredStore::normalize_pred(Term* p) const {
    if (!p) return nullptr;
    p = simplify_chc_term(th_, p);
    if (!p || p == th_.true_term() || p == th_.false_term()) return p;

    // Normalize top-level negated comparisons into positive comparisons
    if (p->is_application() && p->as_app()->function()->name() == smtlib::NOT &&
        p->as_app()->num_params() == 1) {
        Term* inner = p->as_app()->param(0);
        if (inner->is_application()) {
            auto* iapp = inner->as_app();
            std::string_view fn = iapp->function()->name();
            auto ps = iapp->parameters();
            if (ps.size() == 2 && ps[0]->sort()->is_numeric_sort()) {
                Sort* s2[2] = {ps[0]->sort(), ps[1]->sort()};
                if (fn == smtlib::LT) p = th_.term(th_.get_function(smtlib::GEQ, s2), ps[0], ps[1]);
                else if (fn == smtlib::LEQ) p = th_.term(th_.get_function(smtlib::GT, s2), ps[0], ps[1]);
                else if (fn == smtlib::GT) p = th_.term(th_.get_function(smtlib::LEQ, s2), ps[0], ps[1]);
                else if (fn == smtlib::GEQ) p = th_.term(th_.get_function(smtlib::LT, s2), ps[0], ps[1]);
            }
        }
    }

    // Canonicalize >= to <=, > to <, and strict Int inequalities (< a b) to (<= (+ a 1) b)
    if (p->is_application()) {
        auto* app = p->as_app();
        std::string_view fn = app->function()->name();
        auto ps = app->parameters();
        if (ps.size() == 2 && ps[0]->sort()->is_numeric_sort()) {
            Sort* s = ps[0]->sort()->real_sort();
            Sort* s2[2] = {s, s};
            if (fn == smtlib::GEQ) {
                p = th_.term(th_.get_function(smtlib::LEQ, s2), ps[1], ps[0]);
            } else if (fn == smtlib::GT) {
                if (s->is_int_sort()) {
                    Term* rhs_p1 = simplify_chc_term(
                        th_, th_.term(th_.get_function(smtlib::PLUS, s2), ps[1], th_.numeral(1, s)));
                    p = th_.term(th_.get_function(smtlib::LEQ, s2), rhs_p1, ps[0]);
                } else {
                    p = th_.term(th_.get_function(smtlib::LT, s2), ps[1], ps[0]);
                }
            } else if (fn == smtlib::LT && s->is_int_sort()) {
                Term* lhs_p1 = simplify_chc_term(
                    th_, th_.term(th_.get_function(smtlib::PLUS, s2), ps[0], th_.numeral(1, s)));
                p = th_.term(th_.get_function(smtlib::LEQ, s2), lhs_p1, ps[1]);
            }
        } else if (fn == smtlib::EQUALS && ps.size() == 2 && ps[0]->id() > ps[1]->id()) {
            p = th_.mk_eq(ps[1], ps[0]);
        }
    }
    return simplify_chc_term(th_, p);
}

bool PredStore::add_predicate(uint32_t rel_id, Term* pred) {
    if (rel_id >= preds_.size() || !pred) return false;
    pred = normalize_pred(pred);
    if (!pred || pred == th_.true_term() || pred == th_.false_term()) return false;
    if (term_has_leaked_aux_symbol(pred)) return false;
    // Verify free vars are a subset of rel's canonical params
    for (TermVariable* fv : pred->free_vars()) {
        if (!rel_param_sets_[rel_id].count(fv)) return false;
    }
    if (pred_sets_[rel_id].insert(pred).second) {
        preds_[rel_id].push_back(pred);
        return true;
    }
    return false;
}

uint32_t PredStore::add_interpolant(uint32_t rel_id, Term* itp) {
    if (rel_id >= preds_.size() || !itp) return 0;
    itp = simplify_chc_term(th_, itp);
    if (!itp || itp == th_.true_term() || itp == th_.false_term()) return 0;

    uint32_t added = 0;
    std::vector<Term*> work{itp};
    while (!work.empty()) {
        Term* cur = simplify_chc_term(th_, work.back());
        work.pop_back();
        if (!cur || cur == th_.true_term() || cur == th_.false_term()) continue;
        if (cur->is_application()) {
            auto* app = cur->as_app();
            std::string_view fn = app->function()->name();
            if (fn == smtlib::AND) {
                for (Term* p : app->parameters()) work.push_back(p);
                continue;
            }
            if (fn == smtlib::NOT && app->num_params() == 1 && app->param(0)->is_application()) {
                auto* iapp = app->param(0)->as_app();
                if (iapp->function()->name() == smtlib::OR) {
                    for (Term* p : iapp->parameters()) work.push_back(th_.mk_not(p));
                    continue;
                }
                if (iapp->function()->name() == smtlib::IMPLIES && iapp->num_params() == 2) {
                    work.push_back(iapp->param(0));
                    work.push_back(th_.mk_not(iapp->param(1)));
                    continue;
                }
            }
            if (fn == smtlib::IMPLIES && app->num_params() == 2) {
                cur = simplify_chc_term(th_, th_.mk_or(th_.mk_not(app->param(0)), app->param(1)));
            }
        }
        if (add_predicate(rel_id, cur)) ++added;
    }
    return added;
}

Term* PredStore::instantiate_pred(uint32_t rel_id, uint32_t pred_idx,
                                  std::span<Term* const> args) const {
    Term* p = preds_[rel_id][pred_idx];
    const auto& params = prob_.rels[rel_id].canonical_params;
    if (params.empty() || args.empty()) return p;
    std::unordered_map<TermVariable*, Term*> subst;
    size_t n = std::min(params.size(), args.size());
    subst.reserve(n * 2 + 1);
    for (size_t i = 0; i < n; ++i) subst[params[i]] = args[i];
    return substitute_term(th_, p, subst);
}

Term* PredStore::state_formula(uint32_t rel_id, std::span<const uint32_t> pred_ids) const {
    if (pred_ids.empty()) return th_.true_term();
    std::vector<Term*> parts;
    parts.reserve(pred_ids.size());
    for (uint32_t pid : pred_ids) {
        parts.push_back(preds_[rel_id][pid]);
    }
    return mk_conj(th_, parts);
}

Term* PredStore::instantiate_state(uint32_t rel_id, std::span<const uint32_t> pred_ids,
                                   std::span<Term* const> args) const {
    if (pred_ids.empty()) return th_.true_term();
    Term* sf = state_formula(rel_id, pred_ids);
    const auto& params = prob_.rels[rel_id].canonical_params;
    if (params.empty() || args.empty()) return sf;
    std::unordered_map<TermVariable*, Term*> subst;
    size_t n = std::min(params.size(), args.size());
    subst.reserve(n * 2 + 1);
    for (size_t i = 0; i < n; ++i) subst[params[i]] = args[i];
    return substitute_term(th_, sf, subst);
}

// =========================================================================
// IntervalPropagator
// =========================================================================

namespace {

using Ival = IntervalPropagator::Interval;

Ival ival_join(const Ival& a, const Ival& b) {
    if (a.is_bottom) return b;
    if (b.is_bottom) return a;
    Ival r;
    r.is_bottom = false;
    if (a.lo.has_value() && b.lo.has_value()) r.lo = std::min(*a.lo, *b.lo);
    if (a.hi.has_value() && b.hi.has_value()) r.hi = std::max(*a.hi, *b.hi);
    return r;
}

Ival ival_meet(const Ival& a, const Ival& b) {
    if (a.is_bottom || b.is_bottom) return Ival::bottom();
    Ival r;
    r.is_bottom = false;
    if (a.lo && b.lo) r.lo = std::max(*a.lo, *b.lo);
    else r.lo = a.lo ? a.lo : b.lo;
    if (a.hi && b.hi) r.hi = std::min(*a.hi, *b.hi);
    else r.hi = a.hi ? a.hi : b.hi;
    if (r.lo && r.hi && *r.lo > *r.hi) return Ival::bottom();
    return r;
}

Ival ival_widen(const Ival& old_v, const Ival& new_v, const std::vector<Rational>& thresholds) {
    if (old_v.is_bottom) return new_v;
    if (new_v.is_bottom) return old_v;
    Ival r;
    r.is_bottom = false;
    // Lower bound widening with thresholds
    if (!old_v.lo.has_value() || !new_v.lo.has_value()) {
        r.lo = std::nullopt;
    } else if (*new_v.lo < *old_v.lo) {
        // Pick largest threshold <= new_v.lo, else -inf
        std::optional<Rational> best;
        for (const Rational& t : thresholds) {
            if (t <= *new_v.lo) best = t;
            else break;
        }
        r.lo = best;
    } else {
        r.lo = old_v.lo;
    }
    // Upper bound widening with thresholds
    if (!old_v.hi.has_value() || !new_v.hi.has_value()) {
        r.hi = std::nullopt;
    } else if (*new_v.hi > *old_v.hi) {
        std::optional<Rational> best;
        for (const Rational& t : thresholds) {
            if (t >= *new_v.hi) { best = t; break; }
        }
        r.hi = best;
    } else {
        r.hi = old_v.hi;
    }
    return r;
}

Ival ival_add(const Ival& a, const Ival& b) {
    if (a.is_bottom || b.is_bottom) return Ival::bottom();
    Ival r;
    r.is_bottom = false;
    if (a.lo && b.lo) r.lo = *a.lo + *b.lo;
    if (a.hi && b.hi) r.hi = *a.hi + *b.hi;
    return r;
}

Ival ival_neg(const Ival& a) {
    if (a.is_bottom) return Ival::bottom();
    Ival r;
    r.is_bottom = false;
    if (a.hi) r.lo = -(*a.hi);
    if (a.lo) r.hi = -(*a.lo);
    return r;
}

Ival ival_scale(const Rational& k, const Ival& a) {
    if (a.is_bottom) return Ival::bottom();
    if (k.is_zero()) return Ival::point(Rational::zero());
    Ival r;
    r.is_bottom = false;
    if (k > Rational::zero()) {
        if (a.lo) r.lo = k * (*a.lo);
        if (a.hi) r.hi = k * (*a.hi);
    } else {
        if (a.hi) r.lo = k * (*a.hi);
        if (a.lo) r.hi = k * (*a.lo);
    }
    return r;
}

bool get_rat_const(const Term* t, Rational& out) {
    if (!t) return false;
    if (t->is_constant()) {
        const auto* c = t->as_const();
        if (c->is_numeral() || c->is_decimal() || c->const_kind() == ConstantKind::RationalVal) {
            out = c->rational();
            return true;
        }
    }
    if (t->is_application() && t->as_app()->function()->name() == smtlib::MINUS &&
        t->as_app()->num_params() == 1) {
        Rational s;
        if (get_rat_const(t->as_app()->param(0), s)) { out = -s; return true; }
    }
    return false;
}

Ival eval_term_ival(const Term* t, const std::unordered_map<const TermVariable*, Ival>& env) {
    if (!t || !t->sort()->is_numeric_sort()) return Ival::top();
    Rational c;
    if (get_rat_const(t, c)) return Ival::point(c);
    if (t->is_variable()) {
        auto it = env.find(t->as_var());
        return it == env.end() ? Ival::top() : it->second;
    }
    if (t->is_application()) {
        const auto* app = t->as_app();
        std::string_view fn = app->function()->name();
        auto ps = app->parameters();
        if (fn == smtlib::PLUS && !ps.empty()) {
            Ival acc = eval_term_ival(ps[0], env);
            for (size_t i = 1; i < ps.size(); ++i) acc = ival_add(acc, eval_term_ival(ps[i], env));
            return acc;
        }
        if (fn == smtlib::MINUS && ps.size() == 1) {
            return ival_neg(eval_term_ival(ps[0], env));
        }
        if (fn == smtlib::MINUS && ps.size() >= 2) {
            Ival acc = eval_term_ival(ps[0], env);
            for (size_t i = 1; i < ps.size(); ++i) acc = ival_add(acc, ival_neg(eval_term_ival(ps[i], env)));
            return acc;
        }
        if (fn == smtlib::MUL && ps.size() == 2) {
            Rational k;
            if (get_rat_const(ps[0], k)) return ival_scale(k, eval_term_ival(ps[1], env));
            if (get_rat_const(ps[1], k)) return ival_scale(k, eval_term_ival(ps[0], env));
        }
        if (fn == smtlib::DIVIDE && ps.size() == 2) {
            Rational k;
            if (get_rat_const(ps[1], k) && !k.is_zero()) {
                return ival_scale(Rational::one() / k, eval_term_ival(ps[0], env));
            }
        }
        if (fn == smtlib::ITE && ps.size() == 3) {
            return ival_join(eval_term_ival(ps[1], env), eval_term_ival(ps[2], env));
        }
    }
    return Ival::top();
}

// Refine `env` with atomic numeric constraint `lit`. Returns false if contradiction detected.
bool refine_env_with_lit(const Term* lit, std::unordered_map<const TermVariable*, Ival>& env) {
    if (!lit || !lit->is_application()) return true;
    const auto* app = lit->as_app();
    std::string_view fn = app->function()->name();
    auto ps = app->parameters();

    // Unwrap negated numeric comparisons
    if (fn == smtlib::NOT && ps.size() == 1 && ps[0]->is_application()) {
        const auto* iapp = ps[0]->as_app();
        std::string_view ifn = iapp->function()->name();
        auto ips = iapp->parameters();
        if (ips.size() == 2 && ips[0]->sort()->is_numeric_sort()) {
            const Term* a = ips[0];
            const Term* b = ips[1];
            bool is_int = a->sort()->is_int_sort();
            Ival ia = eval_term_ival(a, env);
            Ival ib = eval_term_ival(b, env);
            if (ifn == smtlib::LT) { // a >= b
                if (a->is_variable() && ib.lo) {
                    env[a->as_var()] = ival_meet(ia, Ival{false, ib.lo, std::nullopt});
                    if (env[a->as_var()].is_bottom) return false;
                }
                if (b->is_variable() && ia.hi) {
                    env[b->as_var()] = ival_meet(ib, Ival{false, std::nullopt, ia.hi});
                    if (env[b->as_var()].is_bottom) return false;
                }
            } else if (ifn == smtlib::LEQ) { // a > b
                Rational eps = is_int ? Rational::one() : Rational::zero();
                if (a->is_variable() && ib.lo) {
                    env[a->as_var()] = ival_meet(ia, Ival{false, *ib.lo + eps, std::nullopt});
                    if (env[a->as_var()].is_bottom) return false;
                }
                if (b->is_variable() && ia.hi) {
                    env[b->as_var()] = ival_meet(ib, Ival{false, std::nullopt, *ia.hi - eps});
                    if (env[b->as_var()].is_bottom) return false;
                }
            } else if (ifn == smtlib::GT) { // a <= b
                if (a->is_variable() && ib.hi) {
                    env[a->as_var()] = ival_meet(ia, Ival{false, std::nullopt, ib.hi});
                    if (env[a->as_var()].is_bottom) return false;
                }
                if (b->is_variable() && ia.lo) {
                    env[b->as_var()] = ival_meet(ib, Ival{false, ia.lo, std::nullopt});
                    if (env[b->as_var()].is_bottom) return false;
                }
            } else if (ifn == smtlib::GEQ) { // a < b
                Rational eps = is_int ? Rational::one() : Rational::zero();
                if (a->is_variable() && ib.hi) {
                    env[a->as_var()] = ival_meet(ia, Ival{false, std::nullopt, *ib.hi - eps});
                    if (env[a->as_var()].is_bottom) return false;
                }
                if (b->is_variable() && ia.lo) {
                    env[b->as_var()] = ival_meet(ib, Ival{false, *ia.lo + eps, std::nullopt});
                    if (env[b->as_var()].is_bottom) return false;
                }
            }
        }
        return true;
    }

    if (ps.size() != 2 || !ps[0]->sort()->is_numeric_sort()) return true;
    const Term* a = ps[0];
    const Term* b = ps[1];
    bool is_int = a->sort()->is_int_sort();
    Ival ia = eval_term_ival(a, env);
    Ival ib = eval_term_ival(b, env);

    if (fn == smtlib::EQUALS) {
        Ival m = ival_meet(ia, ib);
        if (m.is_bottom) return false;
        if (a->is_variable()) env[a->as_var()] = m;
        if (b->is_variable()) env[b->as_var()] = m;
    } else if (fn == smtlib::LEQ) {
        if (a->is_variable() && ib.hi) {
            env[a->as_var()] = ival_meet(ia, Ival{false, std::nullopt, ib.hi});
            if (env[a->as_var()].is_bottom) return false;
        }
        if (b->is_variable() && ia.lo) {
            env[b->as_var()] = ival_meet(ib, Ival{false, ia.lo, std::nullopt});
            if (env[b->as_var()].is_bottom) return false;
        }
    } else if (fn == smtlib::LT) {
        Rational eps = is_int ? Rational::one() : Rational::zero();
        if (a->is_variable() && ib.hi) {
            env[a->as_var()] = ival_meet(ia, Ival{false, std::nullopt, *ib.hi - eps});
            if (env[a->as_var()].is_bottom) return false;
        }
        if (b->is_variable() && ia.lo) {
            env[b->as_var()] = ival_meet(ib, Ival{false, *ia.lo + eps, std::nullopt});
            if (env[b->as_var()].is_bottom) return false;
        }
    } else if (fn == smtlib::GEQ) {
        if (a->is_variable() && ib.lo) {
            env[a->as_var()] = ival_meet(ia, Ival{false, ib.lo, std::nullopt});
            if (env[a->as_var()].is_bottom) return false;
        }
        if (b->is_variable() && ia.hi) {
            env[b->as_var()] = ival_meet(ib, Ival{false, std::nullopt, ia.hi});
            if (env[b->as_var()].is_bottom) return false;
        }
    } else if (fn == smtlib::GT) {
        Rational eps = is_int ? Rational::one() : Rational::zero();
        if (a->is_variable() && ib.lo) {
            env[a->as_var()] = ival_meet(ia, Ival{false, *ib.lo + eps, std::nullopt});
            if (env[a->as_var()].is_bottom) return false;
        }
        if (b->is_variable() && ia.hi) {
            env[b->as_var()] = ival_meet(ib, Ival{false, std::nullopt, *ia.hi - eps});
            if (env[b->as_var()].is_bottom) return false;
        }
    }
    return true;
}

} // namespace

uint32_t IntervalPropagator::mine_predicates(const ChcProblem& prob, PredStore& store,
                                             bool run_karr) {
    Theory& th = *prob.th;
    const uint32_t num_rels = static_cast<uint32_t>(prob.rels.size());
    if (num_rels == 0) return 0;

    // 1. Collect threshold constants from all clauses for widening
    std::set<Rational> thresh_set{Rational::value_of(-1), Rational::zero(), Rational::one()};
    std::unordered_set<const Term*> vis;
    auto collect_consts = [&](const Term* root) {
        std::vector<const Term*> stk{root};
        while (!stk.empty()) {
            const Term* t = stk.back();
            stk.pop_back();
            if (!t || !vis.insert(t).second) continue;
            Rational r;
            if (get_rat_const(t, r)) {
                thresh_set.insert(r);
                if (t->sort()->is_int_sort()) {
                    thresh_set.insert(r - Rational::one());
                    thresh_set.insert(r + Rational::one());
                }
                continue;
            }
            if (t->is_application()) {
                for (Term* p : t->as_app()->parameters()) stk.push_back(p);
            }
        }
    };
    for (const HornClause& c : prob.clauses) {
        collect_consts(c.constraint);
        if (c.head.has_value()) for (Term* a : c.head->args) collect_consts(a);
        for (const RelApp& b : c.body) for (Term* a : b.args) collect_consts(a);
    }
    std::vector<Rational> thresholds(thresh_set.begin(), thresh_set.end());

    // 2. Initialize abstract state per relation: vector of intervals (one per arg)
    std::vector<bool> rel_reachable(num_rels, false);
    std::vector<std::vector<Interval>> rel_ivals(num_rels);
    std::vector<uint32_t> update_count(num_rels, 0);
    for (uint32_t r = 0; r < num_rels; ++r) {
        rel_ivals[r].assign(prob.rels[r].arity(), Interval::bottom());
    }

    constexpr uint32_t kWidenAfter = 3;
    constexpr uint32_t kMaxIters = 64;
    for (uint32_t iter = 0; iter < kMaxIters; ++iter) {
        bool changed = false;
        for (const HornClause& c : prob.clauses) {
            if (!c.head.has_value()) continue;
            bool all_body_reach = true;
            for (const RelApp& b : c.body) {
                if (!rel_reachable[b.rel_id]) { all_body_reach = false; break; }
            }
            if (!all_body_reach) continue;

            std::unordered_map<const TermVariable*, Interval> env;
            for (TermVariable* v : c.vars) env[v] = Interval::top();
            bool feasible = true;

            for (const RelApp& b : c.body) {
                for (size_t i = 0; i < b.args.size(); ++i) {
                    if (!prob.rels[b.rel_id].arg_sorts[i]->is_numeric_sort()) continue;
                    const Interval& ri = rel_ivals[b.rel_id][i];
                    if (b.args[i]->is_variable()) {
                        const TermVariable* v = b.args[i]->as_var();
                        env[v] = ival_meet(env[v], ri);
                        if (env[v].is_bottom) { feasible = false; break; }
                    }
                }
                if (!feasible) break;
            }
            if (!feasible) continue;

            std::vector<Term*> conjs;
            flatten_conjunction(c.constraint, conjs);
            for (int pass = 0; pass < 3 && feasible; ++pass) {
                for (Term* lit : conjs) {
                    if (!refine_env_with_lit(lit, env)) { feasible = false; break; }
                }
            }
            if (!feasible) continue;

            uint32_t hid = c.head->rel_id;
            bool first_reach = !rel_reachable[hid];
            rel_reachable[hid] = true;
            bool head_changed = first_reach;
            for (size_t i = 0; i < c.head->args.size(); ++i) {
                if (!prob.rels[hid].arg_sorts[i]->is_numeric_sort()) continue;
                Interval hv = eval_term_ival(c.head->args[i], env);
                Interval joined = ival_join(rel_ivals[hid][i], hv);
                if (update_count[hid] >= kWidenAfter) {
                    joined = ival_widen(rel_ivals[hid][i], joined, thresholds);
                }
                if (!(joined == rel_ivals[hid][i])) {
                    rel_ivals[hid][i] = joined;
                    head_changed = true;
                }
            }
            if (head_changed) {
                ++update_count[hid];
                changed = true;
            }
        }
        if (!changed) break;
    }

    // 3. Emit finite bounds as initial predicates in PredStore
    uint32_t mined = 0;
    for (uint32_t r = 0; r < num_rels; ++r) {
        if (!rel_reachable[r]) continue;
        const RelSym& rs = prob.rels[r];
        for (size_t i = 0; i < rs.arity(); ++i) {
            Sort* s = rs.arg_sorts[i]->real_sort();
            if (!s->is_numeric_sort()) continue;
            const Interval& iv = rel_ivals[r][i];
            if (iv.is_bottom) continue;
            TermVariable* p = rs.canonical_params[i];
            Sort* s2[2] = {s, s};
            if (iv.lo && iv.hi && *iv.lo == *iv.hi) {
                Term* cv = th.constant(*iv.lo, s);
                if (store.add_predicate(r, th.mk_eq(p, cv))) ++mined;
            } else {
                if (iv.lo) {
                    Term* cv = th.constant(*iv.lo, s);
                    if (store.add_predicate(r, th.term(th.get_function(smtlib::LEQ, s2), cv, p))) {
                        ++mined;
                    }
                }
                if (iv.hi) {
                    Term* cv = th.constant(*iv.hi, s);
                    if (store.add_predicate(r, th.term(th.get_function(smtlib::LEQ, s2), p, cv))) {
                        ++mined;
                    }
                }
            }
        }
    }

    // 4. Also mine direct single-body query negation guards as initial predicates
    //    (e.g. `P(x, y) /\ x > y => false` seeds `x <= y` for P!)
    for (const HornClause& c : prob.clauses) {
        if (!c.is_query() || c.body.size() != 1) continue;
        const RelApp& b = c.body[0];
        const auto& params = prob.rels[b.rel_id].canonical_params;
        std::unordered_map<TermVariable*, Term*> var_to_param;
        bool all_distinct_vars = true;
        for (size_t i = 0; i < b.args.size(); ++i) {
            if (!b.args[i]->is_variable()) { all_distinct_vars = false; break; }
            TermVariable* v = b.args[i]->as_var();
            if (var_to_param.count(v)) { all_distinct_vars = false; break; }
            var_to_param[v] = params[i];
        }
        if (!all_distinct_vars) continue;
        std::vector<Term*> conjs;
        flatten_conjunction(c.constraint, conjs);
        for (Term* lit : conjs) {
            bool all_mapped = true;
            for (TermVariable* fv : lit->free_vars()) {
                if (!var_to_param.count(fv)) { all_mapped = false; break; }
            }
            if (all_mapped) {
                Term* mapped = substitute_term(th, lit, var_to_param);
                if (store.add_predicate(b.rel_id, th.mk_not(mapped))) ++mined;
            }
        }
    }

    // 5. Seed exact Karr-style affine equality invariants (handles self-loops & multi-rel SCCs)
    if (run_karr) {
        mined += KarrAffineAnalyzer::mine_predicates(prob, store);
    }
    return mined;
}

} // namespace helix::chc
