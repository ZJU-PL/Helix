#include "chc/engines/symabs/chc_symabs_lbe.hpp"

#include "chc/engines/symabs/chc_symabs_wto.hpp"
#include "convert/smt_affine_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::chc {

namespace {

// Eliminate non-fixed local variables defined by direct equalities (`v = t`) or simple
// linear equalities (`c*v + rest = 0` with unit coeff for Int / nonzero coeff for Real).
void eliminate_lbe_local_eqs(Theory& th,
                             const std::unordered_set<TermVariable*>& fixed,
                             std::vector<Term*>& eqs,
                             std::unordered_map<TermVariable*, Term*>& elim) {
    bool prog = true;
    int guard = 0;
    while (prog && ++guard <= 64) {
        prog = false;
        for (size_t i = 0; i < eqs.size(); ++i) {
            Term* e = simplify_chc_term(th, eqs[i]);
            eqs[i] = e;
            if (!e || e == th.true_term() || !e->is_application()) continue;
            auto* app = e->as_app();
            if (app->function()->name() != smtlib::EQUALS || app->num_params() != 2) continue;

            Term* lhs = app->param(0);
            Term* rhs = app->param(1);
            TermVariable* target = nullptr;
            Term* repl = nullptr;

            auto try_direct = [&](Term* a, Term* b) {
                if (target) return;
                if (a->is_variable() && !fixed.count(a->as_var()) &&
                    !term_contains_var(b, a->as_var())) {
                    target = a->as_var();
                    repl = b;
                }
            };
            try_direct(lhs, rhs);
            try_direct(rhs, lhs);

            // Fallback: linear equality `c*v + rest = 0` solvable for non-fixed `v`.
            if (!target && lhs->sort()->real_sort()->is_numeric_sort()) {
                SMTAffineTerm diff = SMTAffineTerm::from_term(lhs);
                diff.add(Rational::mone(), SMTAffineTerm::from_term(rhs));
                const bool is_int = lhs->sort()->real_sort()->is_int_sort();
                for (const auto& entry : diff.summands()) {
                    Term* sym = entry.key;
                    const Rational& coeff = entry.value;
                    if (!sym || !sym->is_variable()) continue;
                    TermVariable* tv = sym->as_var();
                    if (fixed.count(tv)) continue;
                    if (is_int && !coeff.is_one() && !coeff.is_mone()) continue;
                    if (!is_int && coeff.is_zero()) continue;
                    // Solve `tv = -(diff - coeff*tv) / coeff`.
                    SMTAffineTerm rhs_aff = diff;
                    rhs_aff.add(coeff.negate(), sym);
                    rhs_aff.mul(coeff.negate().inverse());
                    Term* candidate = simplify_chc_term(th, rhs_aff.to_term(th, lhs->sort()));
                    if (candidate && !term_contains_var(candidate, tv)) {
                        target = tv;
                        repl = candidate;
                        break;
                    }
                }
            }

            if (!target || !repl) continue;
            std::unordered_map<TermVariable*, Term*> step{{target, repl}};
            for (auto& [k, v] : elim) {
                v = simplify_chc_term(th, substitute_term(th, v, step));
            }
            elim[target] = repl;
            eqs[i] = th.true_term();
            for (size_t j = 0; j < eqs.size(); ++j) {
                if (j != i && eqs[j] != th.true_term()) {
                    eqs[j] = simplify_chc_term(th, substitute_term(th, eqs[j], step));
                }
            }
            prog = true;
            break;
        }
    }
    eqs.erase(std::remove_if(eqs.begin(), eqs.end(),
                             [&](Term* t) { return !t || t == th.true_term(); }),
              eqs.end());
}

struct LbeDefImage {
    std::vector<RelApp> body_apps;
    Term* constraint = nullptr;
};

bool try_build_lbe_qf_image(Theory& th,
                            const ChcProblem& prob,
                            uint32_t rel_id,
                            const HornClause& dc,
                            LbeDefImage& out) {
    if (!dc.head.has_value() || dc.head->rel_id != rel_id) return false;
    const auto& params = prob.rels[rel_id].canonical_params;
    std::unordered_set<TermVariable*> fixed(params.begin(), params.end());

    std::unordered_map<TermVariable*, Term*> fresh;
    for (TermVariable* v : dc.vars) {
        fresh[v] = th.create_fresh_term_variable("lbe_img", v->sort());
    }

    std::vector<Term*> eqs;
    for (size_t i = 0; i < params.size() && i < dc.head->args.size(); ++i) {
        Term* ha = substitute_term(th, dc.head->args[i], fresh);
        eqs.push_back(th.mk_eq(params[i], ha));
    }
    if (dc.constraint && dc.constraint != th.true_term()) {
        flatten_conjunction(substitute_term(th, dc.constraint, fresh), eqs);
    }

    std::unordered_map<TermVariable*, Term*> elim;
    eliminate_lbe_local_eqs(th, fixed, eqs, elim);

    Term* rem_c = simplify_chc_term(th, mk_conj(th, eqs));
    for (TermVariable* fv : rem_c->free_vars()) {
        if (!fixed.count(fv)) return false;
    }

    std::vector<RelApp> bapps;
    bapps.reserve(dc.body.size());
    for (const RelApp& b : dc.body) {
        RelApp nb;
        nb.rel_id = b.rel_id;
        nb.args.reserve(b.args.size());
        for (Term* a : b.args) {
            Term* na = simplify_chc_term(th, substitute_term(th, substitute_term(th, a, fresh), elim));
            for (TermVariable* fv : na->free_vars()) {
                if (!fixed.count(fv)) return false;
            }
            nb.args.push_back(na);
        }
        bapps.push_back(std::move(nb));
    }
    out.body_apps = std::move(bapps);
    out.constraint = rem_c;
    return true;
}

void reindex_lbe_clauses(ChcProblem& prob) {
    for (uint32_t i = 0; i < prob.clauses.size(); ++i) {
        prob.clauses[i].id = i;
    }
}

} // namespace

SymAbsLbeResult ChcSymAbsLbe::run(const ChcProblem& input,
                                  const SymAbsLbeConfig& cfg,
                                  const TimeoutHandler* timeout) {
    SymAbsLbeResult res;
    res.problem = std::make_unique<ChcProblem>(input);
    ChcProblem& prob = *res.problem;
    Theory& th = *prob.th;
    const uint32_t num_rels = static_cast<uint32_t>(prob.rels.size());
    if (num_rels <= 1 || prob.clauses.size() > cfg.max_lbe_clauses) {
        return res;
    }

    for (uint32_t round = 0; round < cfg.max_rounds; ++round) {
        if (timeout && timeout->is_termination_requested()) break;

        SymAbsWto wto = SymAbsWto::build(prob);

        // Count definitions and uses; detect multi-occurrence in a single clause body.
        std::vector<std::vector<uint32_t>> def_clauses(num_rels);
        std::vector<uint32_t> use_count(num_rels, 0);
        std::vector<bool> multi_in_body(num_rels, false);
        for (uint32_t ci = 0; ci < prob.clauses.size(); ++ci) {
            const HornClause& c = prob.clauses[ci];
            if (c.head.has_value() && c.head->rel_id < num_rels) {
                def_clauses[c.head->rel_id].push_back(ci);
            }
            std::unordered_map<uint32_t, uint32_t> local;
            for (const RelApp& b : c.body) {
                if (b.rel_id < num_rels) {
                    ++use_count[b.rel_id];
                    ++local[b.rel_id];
                }
            }
            for (const auto& [rid, cnt] : local) {
                if (cnt > 1) multi_in_body[rid] = true;
            }
        }

        // Collect non-cutpoint candidates sorted by smallest expansion product (d * u).
        struct Cand {
            uint64_t score = 0;
            uint32_t rel = 0;
        };
        std::vector<Cand> cands;
        for (uint32_t r = 0; r < num_rels; ++r) {
            if (wto.is_wto_head[r] || wto.has_self_loop[r]) continue;
            if (multi_in_body[r]) continue;
            const uint32_t d = static_cast<uint32_t>(def_clauses[r].size());
            const uint32_t u = use_count[r];
            if (d == 0 || u == 0) continue;
            const uint64_t prod = static_cast<uint64_t>(d) * u;
            if (prod > cfg.max_inline_product) continue;
            const uint64_t est_clauses = prob.clauses.size() - d + prod;
            if (est_clauses > cfg.max_lbe_clauses) continue;
            cands.push_back({prod, r});
        }
        if (cands.empty()) break;

        std::stable_sort(cands.begin(), cands.end(), [](const Cand& a, const Cand& b) {
            if (a.score != b.score) return a.score < b.score;
            return a.rel < b.rel;
        });

        bool inlined_any = false;
        for (const Cand& cand : cands) {
            if (timeout && timeout->is_termination_requested()) break;
            const uint32_t target = cand.rel;

            // 1. Check QF back-translation feasibility for every defining clause.
            std::vector<LbeDefImage> imgs;
            bool all_qf = true;
            for (uint32_t dci : def_clauses[target]) {
                LbeDefImage img;
                if (!try_build_lbe_qf_image(th, prob, target, prob.clauses[dci], img)) {
                    all_qf = false;
                    break;
                }
                imgs.push_back(std::move(img));
            }
            if (!all_qf) continue;

            // 2. Speculatively compose clauses, aborting if any composed constraint exceeds
            //    `max_lbe_dag_nodes` or total clauses exceed `max_lbe_clauses`.
            std::unordered_set<uint32_t> def_set(def_clauses[target].begin(), def_clauses[target].end());
            std::vector<HornClause> next_clauses;
            next_clauses.reserve(prob.clauses.size() + cand.score);
            bool budget_ok = true;

            for (uint32_t ci = 0; ci < prob.clauses.size() && budget_ok; ++ci) {
                if (def_set.count(ci)) continue;
                const HornClause& orig = prob.clauses[ci];
                uint32_t slot = UINT32_MAX;
                for (uint32_t bi = 0; bi < orig.body.size(); ++bi) {
                    if (orig.body[bi].rel_id == target) {
                        slot = bi;
                        break;
                    }
                }
                if (slot == UINT32_MAX) {
                    next_clauses.push_back(orig);
                    continue;
                }

                for (uint32_t dci : def_clauses[target]) {
                    const HornClause& prod = prob.clauses[dci];
                    std::unordered_map<TermVariable*, Term*> fresh;
                    for (TermVariable* v : prod.vars) {
                        fresh[v] = th.create_fresh_term_variable("lbe", v->sort());
                    }

                    HornClause composed;
                    composed.head = orig.head;
                    composed.name = orig.name;

                    std::vector<Term*> cparts;
                    if (orig.constraint && orig.constraint != th.true_term()) {
                        flatten_conjunction(orig.constraint, cparts);
                    }
                    if (prod.constraint && prod.constraint != th.true_term()) {
                        flatten_conjunction(substitute_term(th, prod.constraint, fresh), cparts);
                    }
                    const auto& bargs = orig.body[slot].args;
                    const auto& hargs = prod.head->args;
                    for (size_t k = 0; k < bargs.size() && k < hargs.size(); ++k) {
                        cparts.push_back(th.mk_eq(bargs[k], substitute_term(th, hargs[k], fresh)));
                    }

                    for (uint32_t bi = 0; bi < slot; ++bi) composed.body.push_back(orig.body[bi]);
                    for (const RelApp& pb : prod.body) {
                        RelApp npb;
                        npb.rel_id = pb.rel_id;
                        npb.args.reserve(pb.args.size());
                        for (Term* pa : pb.args) npb.args.push_back(substitute_term(th, pa, fresh));
                        composed.body.push_back(std::move(npb));
                    }
                    for (uint32_t bi = slot + 1; bi < orig.body.size(); ++bi) {
                        composed.body.push_back(orig.body[bi]);
                    }

                    // Simplify equalities on composed clause to keep DAG compact.
                    if (cparts.size() <= 48) {
                        std::unordered_set<TermVariable*> empty_fixed;
                        std::unordered_map<TermVariable*, Term*> eq_subst;
                        eliminate_lbe_local_eqs(th, empty_fixed, cparts, eq_subst);
                        composed.constraint = simplify_chc_term(th, mk_conj(th, cparts));
                        if (composed.constraint == th.false_term()) continue;
                        if (!eq_subst.empty()) {
                            if (composed.head.has_value()) {
                                for (Term*& a : composed.head->args) {
                                    a = simplify_chc_term(th, substitute_term(th, a, eq_subst));
                                }
                            }
                            for (RelApp& b : composed.body) {
                                for (Term*& a : b.args) {
                                    a = simplify_chc_term(th, substitute_term(th, a, eq_subst));
                                }
                            }
                        }
                    } else {
                        composed.constraint = simplify_chc_term(th, mk_conj(th, cparts));
                        if (composed.constraint == th.false_term()) continue;
                    }

                    if (dag_size(composed.constraint) > cfg.max_lbe_dag_nodes) {
                        budget_ok = false;
                        break;
                    }
                    prob.refresh_clause_vars(composed);
                    next_clauses.push_back(std::move(composed));
                    if (next_clauses.size() > cfg.max_lbe_clauses) {
                        budget_ok = false;
                        break;
                    }
                }
            }

            if (!budget_ok) continue;

            // Commit inlining of `target` and push exact QF BackTranslator.
            RelSym target_sym = prob.rels[target];
            std::vector<RelSym> rels_snap = prob.rels;
            prob.clauses = std::move(next_clauses);
            reindex_lbe_clauses(prob);
            res.eliminated_rels.insert(target);
            res.modified = true;

            res.back_translators.push(std::make_unique<LambdaBackTranslator>(
                [target_sym, imgs = std::move(imgs), rels_snap = std::move(rels_snap)](
                    Theory& th_bt, const ChcSolution& sol) {
                    ChcSolution out = sol;
                    ChcProblem dummy(th_bt);
                    dummy.rels = rels_snap;
                    std::vector<Term*> disj;
                    for (const auto& img : imgs) {
                        std::vector<Term*> conj;
                        if (img.constraint && img.constraint != th_bt.true_term()) {
                            conj.push_back(img.constraint);
                        }
                        for (const RelApp& ba : img.body_apps) {
                            conj.push_back(sol.substitute_app(th_bt, dummy, ba));
                        }
                        disj.push_back(simplify_chc_term(th_bt, mk_conj(th_bt, conj)));
                    }
                    Term* inv = simplify_chc_term(th_bt, mk_disj(th_bt, disj));
                    out.set(target_sym.id, target_sym.fn, target_sym.canonical_params, inv);
                    return out;
                },
                [](Theory&, const ChcCounterexample& cex) { return cex; }));

            inlined_any = true;
            break;
        }
        if (!inlined_any) break;
    }

    return res;
}

} // namespace helix::chc
