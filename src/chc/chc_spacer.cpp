#include "chc/chc_spacer.hpp"

#include "chc/chc_tree_interp.hpp"
#include "chc/chc_verifier.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "model/mbp/mbp.hpp"

#include <algorithm>
#include <functional>
#include <queue>
#include <unordered_set>

namespace helix::chc {

namespace {

struct ReachFact {
    uint32_t id = 0;
    uint32_t rel_id = 0;
    uint32_t clause_id = 0;
    std::vector<Term*> concrete_args; // Ground values for rel_id
    std::vector<uint32_t> child_reach_ids;
};

struct Pob {
    uint32_t id = 0;
    uint32_t rel_id = 0;
    uint32_t level = 0;
    uint32_t depth = 0;
    Term* cube = nullptr; // Over prob.rels[rel_id].canonical_params
    bool closed = false;
};

struct PobCmp {
    const std::vector<Pob>* pobs = nullptr;
    bool operator()(uint32_t a, uint32_t b) const noexcept {
        const Pob& pa = (*pobs)[a];
        const Pob& pb = (*pobs)[b];
        if (pa.level != pb.level) return pa.level > pb.level; // smallest level first
        return pa.depth < pb.depth;                           // deeper POB first
    }
};

// Project a SAT model of `formulas` onto `keep_params` (eliminating `elim_vars`) using
// Helix's LRA/LIA MBP with clean concrete-value fallback for non-arithmetic / unprojected vars.
Term* project_cube_mbp(Theory& th,
                       const mbp::EvalFn& eval_fn,
                       const std::vector<Term*>& formulas,
                       const std::vector<TermVariable*>& keep_params,
                       const std::vector<TermVariable*>& elim_vars,
                       bool use_mbp) {
    std::unordered_set<TermVariable*> keep_set(keep_params.begin(), keep_params.end());
    std::vector<Term*> elim_terms(elim_vars.begin(), elim_vars.end());

    // Only attempt LRA/LIA MBP when all variables involved are Bool/Int/Real (supported by mbp)
    bool can_mbp = use_mbp && !elim_terms.empty();
    if (can_mbp) {
        for (TermVariable* v : elim_vars) {
            Sort* s = v->sort()->real_sort();
            if (!s->is_int_sort() && !s->is_real_sort() && !s->is_bool_sort()) {
                can_mbp = false;
                break;
            }
        }
    }
    if (can_mbp) {
        try {
            Term* proj = mbp::generalize_model(th, eval_fn, formulas, elim_terms,
                                               mbp::GenMode::PROJ_LOCAL, 8);
            if (proj && proj != th.false_term()) {
                bool pure = true;
                for (TermVariable* fv : proj->free_vars()) {
                    if (!keep_set.count(fv)) { pure = false; break; }
                }
                if (pure && proj != th.true_term()) {
                    return simplify_chc_term(th, proj);
                }
            }
        } catch (const std::exception&) {
            // Fall through to model-value cube
        }
    }

    // Sound concrete cube fallback: p_i = M(p_i) for every keep parameter with clean constant value;
    // for uninterpreted/model-value sorts (e.g. @uc_S_0), project via equalities/disequalities
    // against ground terms occurring in `formulas` (EUF-safe, never leaking model values!).
    std::vector<Term*> eqs;
    eqs.reserve(keep_params.size());

    // Collect ground terms (e.g. declared uninterpreted constants `c`) from `formulas` for EUF fallback
    std::vector<Term*> ground_terms;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_gt;
    {
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
        std::vector<Term*> stk(formulas.begin(), formulas.end());
        while (!stk.empty()) {
            Term* t = stk.back();
            stk.pop_back();
            if (!t || !vis.insert(t).second) continue;
            if (t->is_application()) {
                auto* app = t->as_app();
                if (t->free_vars().empty() && !t->sort()->is_bool_sort() &&
                    !term_has_leaked_aux_symbol(t)) {
                    if (seen_gt.insert(t).second) ground_terms.push_back(t);
                }
                for (Term* p : app->parameters()) stk.push_back(p);
            }
        }
    }

    for (TermVariable* p : keep_params) {
        Term* mv = eval_fn(p);
        if (!mv) continue;
        if (p->sort()->is_bool_sort()) {
            eqs.push_back(mv == th.true_term() ? static_cast<Term*>(p) : th.mk_not(p));
        } else if (!term_has_leaked_aux_symbol(mv) && mv->free_vars().empty()) {
            eqs.push_back(th.mk_eq(p, mv));
        } else {
            // Model value (e.g. uninterpreted sort @uc_S_0): express relative to ground terms of same sort
            for (Term* gt : ground_terms) {
                if (!gt->sort()->real_sort()->equals_sort(p->sort()->real_sort())) continue;
                Term* gmv = eval_fn(gt);
                if (!gmv) continue;
                if (gmv == mv) {
                    eqs.push_back(th.mk_eq(p, gt));
                } else {
                    eqs.push_back(th.mk_not(th.mk_eq(p, gt)));
                }
            }
        }
    }
    return simplify_chc_term(th, mk_conj(th, eqs));
}

} // namespace

SpacerResult ChcSpacer::solve(const ChcProblem& prob,
                              const SpacerConfig& cfg,
                              const TimeoutHandler* timeout) {
    SpacerResult res;
    Theory& th = *prob.th;
    const uint32_t num_rels = static_cast<uint32_t>(prob.rels.size());

    // Group defining clauses per relation and query clauses
    std::vector<std::vector<uint32_t>> head_clauses(num_rels);
    std::vector<uint32_t> query_clauses;
    for (uint32_t ci = 0; ci < prob.clauses.size(); ++ci) {
        const HornClause& c = prob.clauses[ci];
        if (c.is_query()) query_clauses.push_back(ci);
        else head_clauses[c.head->rel_id].push_back(ci);
    }

    // Monotone frame sequence: frames[rel][lvl] = list of lemmas (conjunction).
    // Level 0 represents FALSE (no states derivable in 0 clause steps).
    std::vector<std::vector<std::vector<Term*>>> frames(num_rels);
    std::vector<std::vector<std::unordered_set<Term*, TermPtrHash, TermPtrEq>>> frame_sets(num_rels);

    auto ensure_level = [&](uint32_t max_lvl) {
        for (uint32_t r = 0; r < num_rels; ++r) {
            while (frames[r].size() <= max_lvl) {
                frames[r].emplace_back();
                frame_sets[r].emplace_back();
            }
        }
    };

    ensure_level(2);

    auto add_lemma_up_to = [&](uint32_t r, uint32_t max_lvl, Term* lemma) {
        lemma = simplify_chc_term(th, lemma);
        if (!lemma || lemma == th.true_term() || term_has_leaked_aux_symbol(lemma)) return;
        ensure_level(max_lvl);
        bool added_new = false;
        for (uint32_t lv = 1; lv <= max_lvl; ++lv) {
            if (frame_sets[r][lv].insert(lemma).second) {
                frames[r][lv].push_back(lemma);
                added_new = true;
            }
        }
        if (added_new) ++res.lemmas_learned;
    };

    auto frame_formula = [&](uint32_t r, uint32_t lvl, std::span<Term* const> args) -> Term* {
        if (lvl == 0) return th.false_term();
        if (lvl >= frames[r].size() || frames[r][lvl].empty()) return th.true_term();
        Term* conj = mk_conj(th, frames[r][lvl]);
        const auto& params = prob.rels[r].canonical_params;
        if (params.empty() || args.empty()) return conj;
        std::unordered_map<TermVariable*, Term*> subst;
        for (size_t i = 0; i < params.size() && i < args.size(); ++i) subst[params[i]] = args[i];
        return substitute_term(th, conj, subst);
    };

    // Reachable under-approximation facts for concrete CEX construction & nonlinear clauses
    std::vector<ReachFact> all_reach;
    std::vector<std::vector<uint32_t>> reach_by_rel(num_rels);

    auto record_reach = [&](uint32_t rel_id, uint32_t cid,
                            std::vector<Term*> args,
                            std::vector<uint32_t> child_rids) -> uint32_t {
        for (uint32_t existing : reach_by_rel[rel_id]) {
            if (all_reach[existing].concrete_args == args) return existing;
        }
        uint32_t id = static_cast<uint32_t>(all_reach.size());
        all_reach.push_back(ReachFact{id, rel_id, cid, std::move(args), std::move(child_rids)});
        reach_by_rel[rel_id].push_back(id);
        return id;
    };

    auto build_cex_from_reach = [&](uint32_t query_cid,
                                    const std::vector<uint32_t>& body_rids) -> ChcCounterexample {
        ChcCounterexample cex;
        cex.valid = true;
        std::unordered_map<uint32_t, uint32_t> r2n;
        std::function<uint32_t(uint32_t)> add_r = [&](uint32_t rid) -> uint32_t {
            if (auto it = r2n.find(rid); it != r2n.end()) return it->second;
            const ReachFact& rf = all_reach[rid];
            std::vector<uint32_t> ch;
            for (uint32_t cr : rf.child_reach_ids) ch.push_back(add_r(cr));
            uint32_t nid = static_cast<uint32_t>(cex.nodes.size());
            CexNode node;
            node.id = nid;
            node.clause_id = rf.clause_id;
            node.head_instance = RelApp{rf.rel_id, rf.concrete_args};
            node.children = std::move(ch);
            cex.nodes.push_back(std::move(node));
            r2n[rid] = nid;
            return nid;
        };
        std::vector<uint32_t> rch;
        for (uint32_t br : body_rids) rch.push_back(add_r(br));
        CexNode root;
        root.id = static_cast<uint32_t>(cex.nodes.size());
        root.clause_id = query_cid;
        root.children = std::move(rch);
        cex.root = root.id;
        cex.nodes.push_back(std::move(root));
        return cex;
    };

    const bool pure_bv = prob.has_bv() && !prob.has_ints() && !prob.has_reals() && !prob.has_datatypes();
    const WorkerMode wmode = pure_bv ? WorkerMode::NativeBv : WorkerMode::Standard;

    // Check if clause `ci` can satisfy `head_cube(head.args)` given body at frame `body_lvl`.
    // Returns SAT / UNSAT / UNKNOWN. If SAT, leaves `worker` at the SAT model.
    auto check_clause_transition = [&](uint32_t ci, uint32_t body_lvl, Term* head_cube,
                                       std::unique_ptr<ChcWorkerSolver>& out_worker,
                                       std::unordered_map<TermVariable*, Term*>& out_fresh) -> LBool {
        const HornClause& c = prob.clauses[ci];
        if (body_lvl == 0 && !c.body.empty()) return LBool::UNSAT;

        out_fresh.clear();
        for (TermVariable* v : c.vars) {
            out_fresh[v] = th.create_fresh_term_variable("sp", v->sort());
        }

        std::vector<Term*> parts;
        if (c.constraint && c.constraint != th.true_term()) {
            parts.push_back(substitute_term(th, c.constraint, out_fresh));
        }
        for (const RelApp& b : c.body) {
            std::vector<Term*> fa;
            fa.reserve(b.args.size());
            for (Term* a : b.args) fa.push_back(substitute_term(th, a, out_fresh));
            Term* ff = frame_formula(b.rel_id, body_lvl, fa);
            if (ff == th.false_term()) return LBool::UNSAT;
            if (ff != th.true_term()) parts.push_back(ff);
        }
        if (head_cube && head_cube != th.true_term() && c.head.has_value()) {
            const auto& hparams = prob.rels[c.head->rel_id].canonical_params;
            std::unordered_map<TermVariable*, Term*> hsub;
            for (size_t i = 0; i < hparams.size() && i < c.head->args.size(); ++i) {
                hsub[hparams[i]] = substitute_term(th, c.head->args[i], out_fresh);
            }
            parts.push_back(substitute_term(th, head_cube, hsub));
        }

        Term* query_f = simplify_chc_term(th, mk_conj(th, parts));
        if (query_f == th.false_term()) return LBool::UNSAT;

        std::vector<Term*> sz_axioms;
        Term* one[1] = {query_f};
        ChcVerifier::collect_dt_size_axioms(th, one, sz_axioms);

        out_worker = std::make_unique<ChcWorkerSolver>(th, wmode, 0, timeout, cfg.sat_solver);
        out_worker->assert_formula(query_f);
        for (Term* ax : sz_axioms) out_worker->assert_formula(ax);
        return out_worker->check_sat();
    };

    // Check whether ALL clauses defining `rel_id` are UNSAT with `cube` at `body_lvl`.
    auto is_cube_blocked = [&](uint32_t rel_id, uint32_t body_lvl, Term* cube) -> bool {
        for (uint32_t ci : head_clauses[rel_id]) {
            if (timeout && timeout->is_termination_requested()) return false;
            std::unique_ptr<ChcWorkerSolver> w;
            std::unordered_map<TermVariable*, Term*> fresh;
            LBool r = check_clause_transition(ci, body_lvl, cube, w, fresh);
            if (r != LBool::UNSAT) return false;
        }
        return true;
    };

    // Seed caller-provided initial cover lemmas at level 1 ONLY if verified sound on base facts
    // and free of leaked aux symbols / foreign variables!
    for (const auto& [rid, llist] : cfg.initial_lemmas) {
        if (rid >= num_rels) continue;
        const auto& cparams = prob.rels[rid].canonical_params;
        std::unordered_set<TermVariable*> allowed(cparams.begin(), cparams.end());
        for (Term* l : llist) {
            if (!l || l == th.true_term() || term_has_leaked_aux_symbol(l)) continue;
            bool pure = true;
            for (TermVariable* fv : l->free_vars()) {
                if (!allowed.count(fv)) { pure = false; break; }
            }
            if (!pure) continue;
            Term* neg_l = simplify_chc_term(th, th.mk_not(l));
            if (is_cube_blocked(rid, 0, neg_l)) {
                add_lemma_up_to(rid, 1, l);
            }
        }
    }

    // Inductive generalization (MIC: drop redundant conjuncts from `cube` while staying blocked).
    auto generalize_blocked_cube = [&](uint32_t rel_id, uint32_t body_lvl, Term* cube) -> Term* {
        std::vector<Term*> lits;
        flatten_conjunction(cube, lits);
        if (lits.size() <= 1) return simplify_chc_term(th, th.mk_not(cube));

        // Optional Craig interpolation generalization when there is a single defining clause at body_lvl
        if (cfg.use_interp_gen && head_clauses[rel_id].size() == 1 && !prob.has_bv()) {
            uint32_t ci = head_clauses[rel_id][0];
            const HornClause& c = prob.clauses[ci];
            if (body_lvl > 0 || c.body.empty()) {
                const auto& params = prob.rels[rel_id].canonical_params;
                std::unordered_map<TermVariable*, Term*> fresh;
                for (TermVariable* v : c.vars) fresh[v] = th.create_fresh_term_variable("ig", v->sort());
                std::vector<Term*> a_parts;
                if (c.constraint && c.constraint != th.true_term()) {
                    a_parts.push_back(substitute_term(th, c.constraint, fresh));
                }
                for (const RelApp& b : c.body) {
                    std::vector<Term*> fa;
                    for (Term* a : b.args) fa.push_back(substitute_term(th, a, fresh));
                    a_parts.push_back(frame_formula(b.rel_id, body_lvl, fa));
                }
                for (size_t i = 0; i < params.size() && i < c.head->args.size(); ++i) {
                    a_parts.push_back(th.mk_eq(params[i], substitute_term(th, c.head->args[i], fresh)));
                }
                Term* itp = ChcTreeInterpolator::compute_binary_cut_interpolant(
                    th, mk_conj(th, a_parts), cube, params, timeout, cfg.sat_solver);
                if (itp && itp != th.true_term() && itp != th.false_term() &&
                    !term_has_leaked_aux_symbol(itp)) {
                    return simplify_chc_term(th, itp);
                }
            }
        }

        // Standard MIC literal dropping
        std::vector<bool> keep(lits.size(), true);
        for (size_t i = 0; i < lits.size(); ++i) {
            if (timeout && timeout->is_termination_requested()) break;
            keep[i] = false;
            std::vector<Term*> sub;
            for (size_t j = 0; j < lits.size(); ++j) {
                if (keep[j]) sub.push_back(lits[j]);
            }
            Term* cand = mk_conj(th, sub);
            if (!is_cube_blocked(rel_id, body_lvl, cand)) {
                keep[i] = true;
            }
        }
        std::vector<Term*> final_lits;
        for (size_t j = 0; j < lits.size(); ++j) {
            if (keep[j]) final_lits.push_back(lits[j]);
        }
        return simplify_chc_term(th, th.mk_not(mk_conj(th, final_lits)));
    };

    // Check if concrete reachable facts in `reach_by_rel` already satisfy clause `ci` + `head_cube`.
    auto try_close_with_reach_facts = [&](uint32_t ci, Term* head_cube,
                                          std::vector<uint32_t>& out_child_rids,
                                          std::vector<Term*>& out_head_vals) -> bool {
        const HornClause& c = prob.clauses[ci];
        if (c.body.empty()) {
            std::unique_ptr<ChcWorkerSolver> w;
            std::unordered_map<TermVariable*, Term*> fresh;
            if (check_clause_transition(ci, 0, head_cube, w, fresh) == LBool::SAT) {
                out_child_rids.clear();
                out_head_vals.clear();
                if (c.head.has_value()) {
                    for (Term* ha : c.head->args) {
                        Term* ev = w->eval(substitute_term(th, ha, fresh));
                        if (!ev || !ev->free_vars().empty() || term_has_leaked_aux_symbol(ev)) {
                            return false;
                        }
                        out_head_vals.push_back(ev);
                    }
                }
                return true;
            }
            return false;
        }
        for (const RelApp& b : c.body) {
            if (reach_by_rel[b.rel_id].empty()) return false;
        }

        // Bounded search over discovered reach_facts matching `c.body`
        std::vector<uint32_t> combo(c.body.size(), 0);
        uint32_t budget = 64;
        std::function<bool(size_t)> search = [&](size_t bi) -> bool {
            if (budget == 0 || (timeout && timeout->is_termination_requested())) return false;
            if (bi == c.body.size()) {
                --budget;
                std::unordered_map<TermVariable*, Term*> fresh;
                for (TermVariable* v : c.vars) fresh[v] = th.create_fresh_term_variable("rf", v->sort());
                std::vector<Term*> parts;
                if (c.constraint && c.constraint != th.true_term()) {
                    parts.push_back(substitute_term(th, c.constraint, fresh));
                }
                for (size_t k = 0; k < c.body.size(); ++k) {
                    const ReachFact& rf = all_reach[combo[k]];
                    for (size_t j = 0; j < c.body[k].args.size() && j < rf.concrete_args.size(); ++j) {
                        parts.push_back(th.mk_eq(substitute_term(th, c.body[k].args[j], fresh),
                                                 rf.concrete_args[j]));
                    }
                }
                if (head_cube && head_cube != th.true_term() && c.head.has_value()) {
                    const auto& hparams = prob.rels[c.head->rel_id].canonical_params;
                    std::unordered_map<TermVariable*, Term*> hsub;
                    for (size_t i = 0; i < hparams.size() && i < c.head->args.size(); ++i) {
                        hsub[hparams[i]] = substitute_term(th, c.head->args[i], fresh);
                    }
                    parts.push_back(substitute_term(th, head_cube, hsub));
                }
                ChcWorkerSolver w(th, wmode, 100, timeout, cfg.sat_solver);
                w.assert_formula(simplify_chc_term(th, mk_conj(th, parts)));
                if (w.check_sat() == LBool::SAT) {
                    out_child_rids = combo;
                    out_head_vals.clear();
                    if (c.head.has_value()) {
                        for (Term* ha : c.head->args) {
                            Term* ev = w.eval(substitute_term(th, ha, fresh));
                            if (!ev || !ev->free_vars().empty() || term_has_leaked_aux_symbol(ev)) {
                                return false;
                            }
                            out_head_vals.push_back(ev);
                        }
                    }
                    return true;
                }
                return false;
            }
            const auto& rlist = reach_by_rel[c.body[bi].rel_id];
            for (size_t idx = rlist.size(); idx-- > 0;) {
                combo[bi] = rlist[idx];
                if (search(bi + 1)) return true;
                if (budget == 0) return false;
            }
            return false;
        };
        return search(0);
    };

    // 1. Main Spacer/PDR frontier loop: N = 0, 1, 2, ...
    for (uint32_t N = 0; N <= cfg.max_level; ++N) {
        if (timeout && timeout->is_termination_requested()) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = timeout->is_cancelled() ? "cancelled" : "timeout";
            res.frames = frames;
            return res;
        }
        ensure_level(N + 1);
        res.max_level_reached = N;

        // Try to block all queries at frontier level N
        std::vector<Pob> pobs;
        uint32_t total_pobs_created = 0;

        while (true) {
            if (timeout && timeout->is_termination_requested()) {
                res.status = LBool::UNKNOWN;
                res.reason_unknown = timeout->is_cancelled() ? "cancelled" : "timeout";
                res.frames = frames;
                return res;
            }
            if (total_pobs_created >= cfg.max_pobs) {
                res.status = LBool::UNKNOWN;
                res.reason_unknown = "max-pobs";
                res.frames = frames;
                return res;
            }

            // Find a query violated at level N
            bool any_query_sat = false;
            for (uint32_t qci : query_clauses) {
                const HornClause& qc = prob.clauses[qci];

                // Fast concrete reachability check first!
                std::vector<uint32_t> r_children;
                std::vector<Term*> dummy_head;
                if (try_close_with_reach_facts(qci, nullptr, r_children, dummy_head)) {
                    res.status = LBool::UNSAT;
                    res.cex = build_cex_from_reach(qci, r_children);
                    res.frames = frames;
                    return res;
                }

                std::unique_ptr<ChcWorkerSolver> qw;
                std::unordered_map<TermVariable*, Term*> qfresh;
                LBool qr = check_clause_transition(qci, N, nullptr, qw, qfresh);
                if (qr == LBool::UNSAT) continue;
                if (qr == LBool::UNKNOWN) {
                    res.status = LBool::UNKNOWN;
                    res.reason_unknown = "solver-unknown";
                    res.frames = frames;
                    return res;
                }

                // Query is SAT at level N!
                any_query_sat = true;
                if (qc.body.empty()) {
                    res.status = LBool::UNSAT;
                    res.cex = build_cex_from_reach(qci, {});
                    res.frames = frames;
                    return res;
                }

                // Extract predecessor POBs for body atoms of query at level N
                pobs.clear();
                std::priority_queue<uint32_t, std::vector<uint32_t>, PobCmp> pq(PobCmp{&pobs});

                std::vector<TermVariable*> qelim;
                for (const auto& [_, fv] : qfresh) {
                    if (fv->is_variable()) qelim.push_back(fv->as_var());
                }

                for (size_t bi = 0; bi < qc.body.size(); ++bi) {
                    const RelApp& b = qc.body[bi];
                    const auto& bparams = prob.rels[b.rel_id].canonical_params;
                    std::vector<Term*> pforms;
                    if (qc.constraint && qc.constraint != th.true_term()) {
                        pforms.push_back(substitute_term(th, qc.constraint, qfresh));
                    }
                    std::unordered_map<TermVariable*, Term*> param_vals;
                    for (size_t j = 0; j < bparams.size() && j < b.args.size(); ++j) {
                        Term* fa = substitute_term(th, b.args[j], qfresh);
                        pforms.push_back(th.mk_eq(bparams[j], fa));
                        if (Term* ev = qw->eval(fa)) param_vals[bparams[j]] = ev;
                    }
                    mbp::EvalFn eval_fn = [&](Term* t) -> Term* {
                        if (!t) return nullptr;
                        Term* st = param_vals.empty() ? t : substitute_term(th, t, param_vals);
                        Term* ev = qw->eval(st);
                        return ev ? simplify_chc_term(th, ev) : nullptr;
                    };
                    Term* cube = project_cube_mbp(th, eval_fn, pforms, bparams, qelim,
                                                  cfg.use_mbp && qc.body.size() == 1);
                    uint32_t pid = static_cast<uint32_t>(pobs.size());
                    pobs.push_back(Pob{pid, b.rel_id, N, 1, cube, false});
                    pq.push(pid);
                    ++total_pobs_created;
                }

                // Process POB priority queue
                bool progressed = false;
                while (!pq.empty()) {
                    if (timeout && timeout->is_termination_requested()) {
                        res.status = LBool::UNKNOWN;
                        res.reason_unknown = timeout->is_cancelled() ? "cancelled" : "timeout";
                        res.frames = frames;
                        return res;
                    }
                    if (total_pobs_created >= cfg.max_pobs) {
                        res.status = LBool::UNKNOWN;
                        res.reason_unknown = "max-pobs";
                        res.frames = frames;
                        return res;
                    }

                    uint32_t pid = pq.top();
                    pq.pop();
                    if (pobs[pid].closed) continue;

                    const uint32_t rel_id = pobs[pid].rel_id;
                    const uint32_t lvl = pobs[pid].level;
                    Term* cube = pobs[pid].cube;
                    const uint32_t depth = pobs[pid].depth;

                    // Already blocked by existing frame lemmas at `lvl`?
                    {
                        std::vector<Term*> pterms(prob.rels[rel_id].canonical_params.begin(),
                                                  prob.rels[rel_id].canonical_params.end());
                        ChcWorkerSolver bw(th, wmode, 100, timeout, cfg.sat_solver);
                        bw.assert_formula(frame_formula(rel_id, lvl, pterms));
                        bw.assert_formula(cube);
                        if (bw.check_sat() == LBool::UNSAT) {
                            pobs[pid].closed = true;
                            continue;
                        }
                    }

                    if (lvl == 0) {
                        // Level 0 is FALSE -> trivially blocked
                        pobs[pid].closed = true;
                        continue;
                    }

                    // Check if any clause defining `rel_id` can reach `cube` from concrete reach_facts
                    bool reached_now = false;
                    for (uint32_t hci : head_clauses[rel_id]) {
                        std::vector<uint32_t> ch_rids;
                        std::vector<Term*> hvals;
                        if (try_close_with_reach_facts(hci, cube, ch_rids, hvals)) {
                            record_reach(rel_id, hci, std::move(hvals), std::move(ch_rids));
                            pobs[pid].closed = true;
                            reached_now = true;
                            progressed = true;
                            break;
                        }
                    }
                    if (reached_now) {
                        // Re-check if query is now concretely reachable!
                        std::vector<uint32_t> qr_ch;
                        std::vector<Term*> qh;
                        if (try_close_with_reach_facts(qci, nullptr, qr_ch, qh)) {
                            res.status = LBool::UNSAT;
                            res.cex = build_cex_from_reach(qci, qr_ch);
                            res.frames = frames;
                            return res;
                        }
                        continue;
                    }

                    // Check all clauses defining `rel_id` at `body_lvl = lvl - 1`
                    bool blocked = true;
                    uint32_t sat_hci = UINT32_MAX;
                    std::unique_ptr<ChcWorkerSolver> hw;
                    std::unordered_map<TermVariable*, Term*> hfresh;

                    for (uint32_t hci : head_clauses[rel_id]) {
                        LBool hr = check_clause_transition(hci, lvl - 1, cube, hw, hfresh);
                        if (hr == LBool::SAT) {
                            blocked = false;
                            sat_hci = hci;
                            break;
                        }
                        if (hr == LBool::UNKNOWN) {
                            res.status = LBool::UNKNOWN;
                            res.reason_unknown = "solver-unknown";
                            res.frames = frames;
                            return res;
                        }
                    }

                    if (blocked) {
                        Term* lemma = generalize_blocked_cube(rel_id, lvl - 1, cube);
                        add_lemma_up_to(rel_id, lvl, lemma);
                        pobs[pid].closed = true;
                        progressed = true;
                        if (lvl < N) {
                            uint32_t npid = static_cast<uint32_t>(pobs.size());
                            pobs.push_back(Pob{npid, rel_id, lvl + 1, depth, cube, false});
                            pq.push(npid);
                            ++total_pobs_created;
                        }
                    } else {
                        // Clause `sat_hci` fired at `lvl - 1` -> push predecessor POB(s) + re-queue `pid`!
                        const HornClause& hc = prob.clauses[sat_hci];
                        if (hc.body.empty()) {
                            // Fact reached directly -> record concrete ReachFact if ground values exist!
                            std::vector<Term*> hvals;
                            bool ground_ok = true;
                            for (Term* ha : hc.head->args) {
                                Term* ev = hw->eval(substitute_term(th, ha, hfresh));
                                if (!ev || !ev->free_vars().empty() || term_has_leaked_aux_symbol(ev)) {
                                    ground_ok = false;
                                    break;
                                }
                                hvals.push_back(ev);
                            }
                            if (ground_ok) {
                                record_reach(rel_id, sat_hci, std::move(hvals), {});
                                pobs[pid].closed = true;
                                progressed = true;
                                continue;
                            }
                            res.status = LBool::UNKNOWN;
                            res.reason_unknown = "non-ground-fact-eval";
                            res.frames = frames;
                            return res;
                        }

                        // Re-enqueue current POB after predecessors are processed
                        pq.push(pid);

                        std::vector<TermVariable*> helim;
                        for (const auto& [_, fv] : hfresh) {
                            if (fv->is_variable()) helim.push_back(fv->as_var());
                        }
                        for (size_t bi = 0; bi < hc.body.size(); ++bi) {
                            const RelApp& b = hc.body[bi];
                            const auto& bparams = prob.rels[b.rel_id].canonical_params;
                            std::vector<Term*> pforms;
                            if (hc.constraint && hc.constraint != th.true_term()) {
                                pforms.push_back(substitute_term(th, hc.constraint, hfresh));
                            }
                            // Include head cube instantiated at head args
                            const auto& hparams = prob.rels[rel_id].canonical_params;
                            std::unordered_map<TermVariable*, Term*> hsub;
                            for (size_t i = 0; i < hparams.size() && i < hc.head->args.size(); ++i) {
                                hsub[hparams[i]] = substitute_term(th, hc.head->args[i], hfresh);
                            }
                            pforms.push_back(substitute_term(th, cube, hsub));

                            std::unordered_map<TermVariable*, Term*> param_vals;
                            for (size_t j = 0; j < bparams.size() && j < b.args.size(); ++j) {
                                Term* fa = substitute_term(th, b.args[j], hfresh);
                                pforms.push_back(th.mk_eq(bparams[j], fa));
                                if (Term* ev = hw->eval(fa)) param_vals[bparams[j]] = ev;
                            }
                            mbp::EvalFn eval_fn = [&](Term* t) -> Term* {
                                if (!t) return nullptr;
                                Term* st = param_vals.empty() ? t : substitute_term(th, t, param_vals);
                                Term* ev = hw->eval(st);
                                return ev ? simplify_chc_term(th, ev) : nullptr;
                            };
                            Term* pred_cube = project_cube_mbp(
                                th, eval_fn, pforms, bparams, helim,
                                cfg.use_mbp && hc.body.size() == 1);
                            uint32_t npid = static_cast<uint32_t>(pobs.size());
                            pobs.push_back(Pob{npid, b.rel_id, lvl - 1, depth + 1, pred_cube, false});
                            pq.push(npid);
                            ++total_pobs_created;
                        }
                    }
                }

                if (!progressed) {
                    res.status = LBool::UNKNOWN;
                    res.reason_unknown = "spacer-stalled";
                    res.frames = frames;
                    return res;
                }
                break; // Re-check queries from start after making progress
            }

            if (!any_query_sat) break; // All queries blocked at level N!
        }

        // 2. Frame propagation & inductive fixed-point detection!
        for (uint32_t k = 1; k <= N; ++k) {
            bool all_pushed = true;
            for (uint32_t r = 0; r < num_rels; ++r) {
                for (Term* lemma : frames[r][k]) {
                    if (frame_sets[r][k + 1].count(lemma)) continue;
                    Term* neg_l = simplify_chc_term(th, th.mk_not(lemma));
                    if (is_cube_blocked(r, k, neg_l)) {
                        if (frame_sets[r][k + 1].insert(lemma).second) {
                            frames[r][k + 1].push_back(lemma);
                        }
                    } else {
                        all_pushed = false;
                    }
                }
            }
            if (all_pushed && N >= 1) {
                // Fixed point F[k] == F[k+1] across all relations -> INDUCTIVE INVARIANT FOUND!
                ChcSolution sol;
                for (uint32_t r = 0; r < num_rels; ++r) {
                    Term* inv = frames[r][k].empty()
                                    ? static_cast<Term*>(th.true_term())
                                    : simplify_chc_term(th, mk_conj(th, frames[r][k]));
                    sol.set(r, prob.rels[r].fn, prob.rels[r].canonical_params, inv);
                }
                res.status = LBool::SAT;
                res.solution = std::move(sol);
                res.frames = frames;
                return res;
            }
        }
    }

    res.status = LBool::UNKNOWN;
    res.reason_unknown = "max-level";
    res.frames = frames;
    return res;
}

} // namespace helix::chc
