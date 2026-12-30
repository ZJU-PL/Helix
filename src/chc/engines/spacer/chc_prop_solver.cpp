#include "chc/engines/spacer/chc_prop_solver.hpp"

#include "chc/chc_verifier.hpp"
#include "convert/smt_affine_term.hpp"
#include "dpll/dpll_atom.hpp"
#include "logic/bigint.hpp"
#include "logic/rational.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "option/option_map.hpp"
#include "proof/proof_engine.hpp"
#include "smtlib2/helix_solver.hpp"
#include "theory/linar/linar_solve.hpp"
#include "util/logger.hpp"

#include <algorithm>
#include <map>
#include <unordered_set>

namespace helix::chc {

namespace {

constexpr size_t MAX_MUST_FACTS_PER_SLOT = 512;

bool is_numeric_const_term(const Term* t) noexcept {
    if (!t) return false;
    if (t->is_constant()) return true;
    if (t->is_application() && t->as_app()->function()->name() == smtlib::MINUS &&
        t->as_app()->num_params() == 1 && t->as_app()->param(0)->is_constant()) {
        return true;
    }
    return false;
}

bool is_clean_simple_value(Theory& th, const Term* t) noexcept {
    if (!t) return false;
    if (t == th.true_term() || t == th.false_term()) return true;
    return is_numeric_const_term(t);
}

bool term_has_nonlinear_arith(const Term* root) {
    if (!root) return false;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_application()) {
            const auto* app = t->as_app();
            std::string_view nm = app->function()->name();
            if (nm == smtlib::MUL && app->sort()->is_numeric_sort()) {
                uint32_t non_const = 0;
                for (Term* p : app->parameters()) {
                    if (!is_numeric_const_term(p)) ++non_const;
                }
                if (non_const >= 2) return true;
            } else if ((nm == smtlib::DIV || nm == smtlib::MOD || nm == smtlib::DIVIDE) &&
                       app->num_params() == 2) {
                if (!is_numeric_const_term(app->param(1))) return true;
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_quantified()) {
            stk.push_back(t->as_quant()->subformula());
        }
    }
    return false;
}

bool problem_has_nonlinear_arith(const ChcProblem& prob) {
    for (const HornClause& c : prob.clauses) {
        if (term_has_nonlinear_arith(c.constraint)) return true;
        if (c.head.has_value()) {
            for (Term* a : c.head->args) {
                if (term_has_nonlinear_arith(a)) return true;
            }
        }
        for (const RelApp& b : c.body) {
            for (Term* a : b.args) {
                if (term_has_nonlinear_arith(a)) return true;
            }
        }
    }
    return false;
}

// Configure a persistent incremental HelixSolver instance for CHC PDR queries.
struct PersistentHelixBase {
    Theory& parent_th;
    const TimeoutHandler* parent_timeout = nullptr;
    std::unique_ptr<NullLogger> logger;
    std::unique_ptr<OptionMap> opts;
    std::unique_ptr<HelixSolver> solver;
    ChcTermTranslator from_worker;

    // Monotone level activation literals: lvl_lits[k] (1-indexed) and inf_lit.
    std::vector<Term*> lvl_lits;
    std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq> lvl_lit_to_k;
    Term* inf_lit = nullptr;
    uint64_t aux_counter = 0;

    // Track already-asserted _size axioms to avoid duplicates.
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> asserted_size_axioms;
    bool has_datatypes = false;
    bool proofs_enabled = false;

    PersistentHelixBase(Theory& pth,
                        const TimeoutHandler* pto,
                        const std::string& sat_solver,
                        bool pure_bv,
                        bool has_nl_arith,
                        bool has_dt = false,
                        bool enable_proofs = false)
        : parent_th(pth),
          parent_timeout(pto),
          logger(std::make_unique<NullLogger>()),
          opts(std::make_unique<OptionMap>(*logger, false)),
          solver(std::make_unique<HelixSolver>(*opts)),
          from_worker(solver->theory(), pth),
          has_datatypes(has_dt),
          proofs_enabled(enable_proofs) {
        solver->set_option(smtlib::STRICT_LOGIC_CHECK, false);
        solver->set_option(smtlib::GLOBAL_DECLARATIONS, true);
        solver->set_option(smtlib::PRODUCE_MODELS, true);
        solver->set_option(smtlib::PRODUCE_UNSAT_ASSUMPTIONS, true);
        if (enable_proofs) {
            solver->set_option(smtlib::PRODUCE_PROOFS, true);
        }
        solver->set_option(":core-preproc", false);
        solver->set_option(":ef-solver", std::string("off"));
        solver->set_option(":diff-logic-fast", false);
        if (!has_nl_arith || pure_bv) {
            solver->set_option(":mcsat", std::string("off"));
        }
        if (!sat_solver.empty() && sat_solver != "auto") {
            solver->set_option(":sat-solver", sat_solver);
        }
        if (parent_timeout && parent_timeout->has_timeout()) {
            solver->set_option(smtlib::TIMEOUT, std::max<int64_t>(1, parent_timeout->remaining_ms()));
        }
        solver->set_logic("ALL");
        inf_lit = mk_fresh_bool("@lvl_inf");
    }

    Theory& wth() noexcept { return solver->theory(); }

    void sync_timeout() {
        if (!parent_timeout) return;
        if (parent_timeout->is_termination_requested()) {
            solver->request_cancel();
            return;
        }
        if (parent_timeout->has_timeout()) {
            int64_t rem = std::max<int64_t>(1, parent_timeout->remaining_ms());
            solver->set_option(smtlib::TIMEOUT, rem);
        } else if (std::get<int64_t>(opts->get(smtlib::TIMEOUT)) != 0) {
            solver->set_option(smtlib::TIMEOUT, int64_t{0});
        }
        if (parent_timeout->has_resource_limit()) {
            uint64_t rem_r = parent_timeout->remaining_resource();
            if (rem_r == 0) {
                solver->request_cancel();
            } else {
                int64_t eff_r = static_cast<int64_t>(
                    std::min<uint64_t>(rem_r, static_cast<uint64_t>(INT64_MAX)));
                solver->set_option(smtlib::REPRODUCIBLE_RESOURCE_LIMIT, eff_r);
            }
        } else if (std::get<int64_t>(opts->get(smtlib::REPRODUCIBLE_RESOURCE_LIMIT)) != 0) {
            solver->set_option(smtlib::REPRODUCIBLE_RESOURCE_LIMIT, int64_t{0});
        }
    }

    LBool check_sat_synced(std::span<Term* const> assumps = {}) {
        if (parent_timeout && parent_timeout->is_termination_requested()) return LBool::UNKNOWN;
        sync_timeout();
        LBool r = assumps.empty() ? solver->check_sat() : solver->check_sat_assuming(assumps);
        if (parent_timeout) {
            parent_timeout->charge_resource(8ULL + solver->last_resource_used());
        }
        return r;
    }

    Term* mk_fresh_bool(std::string_view prefix) {
        std::string nm = std::string(prefix) + "_" + std::to_string(aux_counter++);
        FunctionSymbol* fs = wth().declare_fun(nm, {}, wth().bool_sort());
        return wth().term(fs);
    }

    Term* mk_fresh_const(std::string_view prefix, Sort* wsort) {
        std::string nm = std::string(prefix) + "_" + std::to_string(aux_counter++);
        FunctionSymbol* fs = wth().declare_fun(nm, {}, wsort);
        return wth().term(fs);
    }

    Term* ensure_lvl_lit(uint32_t lvl) {
        if (lvl == ChcPropSolver::INF_LEVEL) return inf_lit;
        if (lvl == 0) lvl = 1;
        while (lvl_lits.size() <= lvl) {
            uint32_t k = static_cast<uint32_t>(lvl_lits.size());
            if (k == 0) {
                lvl_lits.push_back(nullptr);
            } else {
                Term* lit = mk_fresh_bool("@lvl_" + std::to_string(k));
                lvl_lits.push_back(lit);
                lvl_lit_to_k[lit] = k;
            }
        }
        return lvl_lits[lvl];
    }

    void append_level_assumps(uint32_t body_lvl,
                              uint32_t max_finite_lvl,
                              std::vector<Term*>& assumps) {
        // Order highest level first (INF, then max_finite_lvl down to body_lvl) so unit
        // propagation prefers higher-level / inductive lemmas in UNSAT cores.
        assumps.push_back(inf_lit);
        if (body_lvl == ChcPropSolver::INF_LEVEL) return;
        uint32_t lo = std::max<uint32_t>(1, body_lvl);
        uint32_t hi = std::min<uint32_t>(max_finite_lvl,
                                         static_cast<uint32_t>(lvl_lits.size() > 0 ? lvl_lits.size() - 1 : 0));
        for (uint32_t k = hi; k >= lo; --k) {
            if (lvl_lits[k]) assumps.push_back(lvl_lits[k]);
            if (k == lo) break;
        }
    }

    void assert_dt_size_axioms_for(Term* wterm) {
        if (!has_datatypes || !wterm) return;
        std::vector<Term*> axs;
        Term* arr[1] = {wterm};
        ChcVerifier::collect_dt_size_axioms(wth(), arr, axs);
        for (Term* ax : axs) {
            if (asserted_size_axioms.insert(ax).second) {
                solver->assert_term(ax);
            }
        }
    }

    bool eval_bool_true(Term* wterm) {
        Term* arr[1] = {wterm};
        auto res = solver->get_value(arr);
        return !res.empty() && res[0].value == wth().true_term();
    }

    Term* eval_to_parent(Term* wterm) {
        if (!wterm) return nullptr;
        Term* arr[1] = {wterm};
        auto res = solver->get_value(arr);
        if (res.empty() || !res[0].value) return nullptr;
        return from_worker.translate_term(res[0].value);
    }

    std::vector<Term*> eval_batch_to_parent(std::span<Term* const> wterms) {
        std::vector<Term*> out(wterms.size(), nullptr);
        if (wterms.empty()) return out;
        auto res = solver->get_value(wterms);
        for (size_t i = 0; i < res.size() && i < out.size(); ++i) {
            if (res[i].value) {
                out[i] = from_worker.translate_term(res[i].value);
            }
        }
        return out;
    }
};

// Per-body-slot incremental MUST (disjunction of ReachFacts) tracker inside a solver.
struct MustSlotState {
    uint32_t rel_id = 0;
    size_t synced_count = 0;
    Term* cur_must_lit = nullptr; // IFF disjunction of all synced ReachFacts (false when 0 synced)
    std::vector<Term*> rf_sel_lits;
    std::vector<uint32_t> rf_ids;
};

// Shared cached per-body-relation lemma translator inside a RelSolver or QuerySolver.
struct BodyRelLemmaCache {
    uint32_t rel_id = 0;
    std::unique_ptr<ChcTermTranslator> tr;
    std::vector<TermVariable*> w_params;
    std::vector<Term*> translated_lemmas; // 1-to-1 with rel_lemma_log_[rel_id]
};

void init_body_rel_cache(BodyRelLemmaCache& cache,
                         const ChcProblem& prob,
                         uint32_t b_rel,
                         Theory& parent_th,
                         Theory& wth) {
    cache.rel_id = b_rel;
    cache.tr = std::make_unique<ChcTermTranslator>(parent_th, wth);
    const auto& params = prob.rels[b_rel].canonical_params;
    cache.w_params.reserve(params.size());
    for (size_t i = 0; i < params.size(); ++i) {
        Sort* ws = cache.tr->translate_sort(params[i]->sort());
        TermVariable* wv = wth.create_fresh_term_variable("bp_" + std::to_string(b_rel) + "_" + std::to_string(i), ws);
        cache.w_params.push_back(wv);
        cache.tr->bind_var(params[i], wv);
    }
}

Term* instantiate_body_lemma(Theory& wth,
                             BodyRelLemmaCache& cache,
                             size_t lemma_idx,
                             Term* parent_lemma,
                             const std::vector<Term*>& body_args_w) {
    while (cache.translated_lemmas.size() <= lemma_idx) {
        cache.translated_lemmas.push_back(nullptr);
    }
    Term* w_lem = cache.translated_lemmas[lemma_idx];
    if (!w_lem) {
        w_lem = cache.tr->translate_term(parent_lemma);
        cache.translated_lemmas[lemma_idx] = w_lem;
    }
    if (!w_lem || w_lem == wth.true_term() || w_lem == wth.false_term()) return w_lem;
    if (cache.w_params.empty() || body_args_w.empty()) return w_lem;
    std::unordered_map<TermVariable*, Term*> subst;
    subst.reserve(cache.w_params.size() * 2 + 1);
    for (size_t i = 0; i < cache.w_params.size() && i < body_args_w.size(); ++i) {
        subst[cache.w_params[i]] = body_args_w[i];
    }
    return substitute_term(wth, w_lem, subst);
}

void sync_must_slot_impl(PersistentHelixBase& base,
                         ChcTermTranslator& val_tr,
                         MustSlotState& ms,
                         const std::vector<Term*>& body_args_w,
                         const std::vector<ReachFact>& all_reach,
                         const std::vector<uint32_t>& rel_reach_ids) {
    Theory& wth = base.wth();
    if (!ms.cur_must_lit) {
        ms.cur_must_lit = base.mk_fresh_bool("@must0");
        base.solver->assert_term(wth.mk_not(ms.cur_must_lit));
    }
    size_t target = std::min(rel_reach_ids.size(), MAX_MUST_FACTS_PER_SLOT);
    while (ms.synced_count < target) {
        uint32_t rid = rel_reach_ids[ms.synced_count++];
        const ReachFact& rf = all_reach[rid];
        std::vector<Term*> eqs;
        eqs.reserve(body_args_w.size());
        for (size_t j = 0; j < body_args_w.size() && j < rf.concrete_args.size(); ++j) {
            Term* wa = val_tr.translate_term(rf.concrete_args[j]);
            eqs.push_back(wth.mk_eq(body_args_w[j], wa));
        }
        Term* eq_conj = eqs.empty() ? static_cast<Term*>(wth.true_term())
                                    : (eqs.size() == 1 ? eqs[0] : wth.mk_and(eqs));
        Term* rf_sel = base.mk_fresh_bool("@rfsel");
        Term* next_must = base.mk_fresh_bool("@must");
        base.solver->assert_term(wth.mk_eq(rf_sel, eq_conj));
        base.solver->assert_term(wth.mk_eq(next_must, wth.mk_or(rf_sel, ms.cur_must_lit)));
        ms.rf_sel_lits.push_back(rf_sel);
        ms.rf_ids.push_back(rid);
        ms.cur_must_lit = next_must;
    }
}

uint32_t find_active_must_rid(PersistentHelixBase& base, const MustSlotState& ms) {
    // Check newest reach facts first (typically shortest/most recent).
    for (size_t i = ms.rf_sel_lits.size(); i-- > 0;) {
        if (base.eval_bool_true(ms.rf_sel_lits[i])) {
            return ms.rf_ids[i];
        }
    }
    return UINT32_MAX;
}

mbp::EvalFn build_fast_model_eval(PersistentHelixBase& base,
                                  Theory& parent_th,
                                  const ChcProblem& prob,
                                  const HornClause& clause,
                                  ChcTermTranslator& cl_tr,
                                  const std::vector<Term*>& cvar_sk_vec,
                                  const std::vector<std::vector<Term*>>& body_args_w,
                                  int body_slot_idx) {
    // Batch-evaluate all clause vars (and target body args if any) in ONE solver->get_value() call.
    std::vector<Term*> to_eval;
    to_eval.reserve(cvar_sk_vec.size() + 8);
    for (Term* sk : cvar_sk_vec) to_eval.push_back(sk);

    size_t b_offset = to_eval.size();
    std::vector<TermVariable*> bparams;
    std::vector<Term*> bargs_parent;
    if (body_slot_idx >= 0 && static_cast<size_t>(body_slot_idx) < clause.body.size()) {
        const RelApp& b = clause.body[static_cast<size_t>(body_slot_idx)];
        bparams = prob.rels[b.rel_id].canonical_params;
        bargs_parent = b.args;
        const auto& baw = body_args_w[static_cast<size_t>(body_slot_idx)];
        for (Term* wa : baw) to_eval.push_back(wa);
    }

    auto vals = base.eval_batch_to_parent(to_eval);

    auto all_vals = std::make_shared<std::unordered_map<TermVariable*, Term*>>();
    auto fast_vals = std::make_shared<std::unordered_map<TermVariable*, Term*>>();
    auto bparam_to_barg = std::make_shared<std::unordered_map<TermVariable*, Term*>>();

    for (size_t i = 0; i < clause.vars.size() && i < cvar_sk_vec.size(); ++i) {
        if (vals[i]) {
            Term* sv = simplify_chc_term(parent_th, vals[i]);
            (*all_vals)[clause.vars[i]] = sv;
            if (is_clean_simple_value(parent_th, sv)) {
                (*fast_vals)[clause.vars[i]] = sv;
            }
        }
    }
    for (size_t j = 0; j < bparams.size() && (b_offset + j) < vals.size(); ++j) {
        if (vals[b_offset + j]) {
            Term* sv = simplify_chc_term(parent_th, vals[b_offset + j]);
            (*all_vals)[bparams[j]] = sv;
            if (is_clean_simple_value(parent_th, sv)) {
                (*fast_vals)[bparams[j]] = sv;
            }
        }
        if (j < bargs_parent.size()) {
            (*bparam_to_barg)[bparams[j]] = bargs_parent[j];
        }
    }

    return [&base, &parent_th, &cl_tr, all_vals, fast_vals, bparam_to_barg](Term* t) -> Term* {
        if (!t) return nullptr;
        if (is_clean_simple_value(parent_th, t)) return t;
        if (t->is_variable()) {
            if (auto it = all_vals->find(t->as_var()); it != all_vals->end()) {
                return it->second;
            }
        }
        if (!fast_vals->empty()) {
            Term* st = substitute_term(parent_th, t, *fast_vals);
            Term* simp = simplify_chc_term(parent_th, st);
            if (simp && simp->free_vars().empty() && is_clean_simple_value(parent_th, simp)) {
                return simp;
            }
        }
        // Exact fallback in worker model (handles UF, Arrays, Datatypes, uninterpreted sorts).
        Term* mapped = bparam_to_barg->empty() ? t : substitute_term(parent_th, t, *bparam_to_barg);
        Term* wt = cl_tr.translate_term(mapped);
        Term* ev = base.eval_to_parent(wt);
        return ev ? simplify_chc_term(parent_th, ev) : nullptr;
    };
}

} // namespace

// =========================================================================
// Persistent Per-Relation Frame Solver
// =========================================================================

struct ChcPropSolver::FrameSolver {
    PersistentHelixBase base;
    ChcTermTranslator to_worker;
    size_t synced_lemmas = 0;

    FrameSolver(const ChcProblem& prob,
                uint32_t rel_id,
                const TimeoutHandler* timeout,
                const std::string& sat_solver,
                bool pure_bv,
                bool has_nl_arith,
                bool has_dt,
                bool need_clone_decls)
        : base(*prob.th, timeout, sat_solver, pure_bv, has_nl_arith, has_dt, /*enable_proofs=*/false),
          to_worker(*prob.th, base.wth()) {
        if (need_clone_decls) to_worker.clone_declarations();
        const auto& params = prob.rels[rel_id].canonical_params;
        for (size_t i = 0; i < params.size(); ++i) {
            Sort* ws = to_worker.translate_sort(params[i]->sort());
            Term* sk = base.mk_fresh_const("@fp", ws);
            to_worker.bind_var(params[i], sk);
        }
        to_worker.clear_term_cache();
    }

    void sync(const std::vector<LemmaEntry>& log) {
        Theory& wth = base.wth();
        while (synced_lemmas < log.size()) {
            const LemmaEntry& ev = log[synced_lemmas++];
            Term* wl = to_worker.translate_term(ev.lemma);
            if (!wl || wl == wth.true_term()) continue;
            Term* act = base.ensure_lvl_lit(ev.level);
            base.assert_dt_size_axioms_for(wl);
            base.solver->assert_term(wth.mk_implies(act, wl));
        }
    }
};

// =========================================================================
// Persistent Per-Clause Solver (lazy persistent HelixSolver per defining clause)
// =========================================================================

struct PerClauseSolver {
    uint32_t rel_id = 0;
    uint32_t clause_id = 0;
    bool is_fact = false;
    PersistentHelixBase base;
    ChcTermTranslator head_to_worker;
    ChcTermTranslator self_to_worker;
    ChcTermTranslator cl_tr;
    std::vector<Term*> head_sk;
    std::unordered_map<Term*, TermVariable*, TermPtrHash, TermPtrEq> head_sk_to_parent;
    std::vector<TermVariable*> self_w_params;
    std::vector<Term*> cvar_sk_vec;
    std::vector<std::vector<Term*>> body_args_w;
    std::vector<size_t> lemma_synced;
    std::vector<MustSlotState> must_slots;
    std::unordered_map<uint32_t, BodyRelLemmaCache> body_caches;

    PerClauseSolver(const ChcProblem& prob,
                    uint32_t rid,
                    uint32_t ci,
                    const TimeoutHandler* timeout,
                    const std::string& sat_solver,
                    bool pure_bv,
                    bool has_nl_arith,
                    bool has_dt,
                    bool need_clone_decls,
                    bool enable_farkas_proofs)
        : rel_id(rid),
          clause_id(ci),
          is_fact(prob.clauses[ci].body.empty()),
          base(*prob.th, timeout, sat_solver, pure_bv, has_nl_arith, has_dt, /*enable_proofs=*/false),
          head_to_worker(*prob.th, base.wth()),
          self_to_worker(*prob.th, base.wth()),
          cl_tr(*prob.th, base.wth()) {
        (void)enable_farkas_proofs;
        Theory& wth = base.wth();
        if (need_clone_decls) head_to_worker.clone_declarations();

        const auto& hparams = prob.rels[rid].canonical_params;
        head_sk.reserve(hparams.size());
        self_w_params.reserve(hparams.size());
        for (size_t i = 0; i < hparams.size(); ++i) {
            Sort* ws = head_to_worker.translate_sort(hparams[i]->sort());
            Term* sk = base.mk_fresh_const("@hp_" + std::to_string(i), ws);
            head_sk.push_back(sk);
            head_sk_to_parent[sk] = hparams[i];
            head_to_worker.bind_var(hparams[i], sk);

            TermVariable* sv = wth.create_fresh_term_variable("@sp_" + std::to_string(i), ws);
            self_w_params.push_back(sv);
            self_to_worker.bind_var(hparams[i], sv);
        }
        head_to_worker.clear_term_cache();

        const HornClause& c = prob.clauses[ci];
        cvar_sk_vec.reserve(c.vars.size());
        for (size_t vi = 0; vi < c.vars.size(); ++vi) {
            Sort* ws = cl_tr.translate_sort(c.vars[vi]->sort());
            Term* vsk = base.mk_fresh_const("@cv_" + std::to_string(vi), ws);
            cvar_sk_vec.push_back(vsk);
            cl_tr.bind_var(c.vars[vi], vsk);
        }

        if (c.constraint && c.constraint != prob.th->true_term()) {
            Term* wc = cl_tr.translate_term(c.constraint);
            base.assert_dt_size_axioms_for(wc);
            base.solver->assert_term(wc);
        }
        if (c.head.has_value()) {
            for (size_t j = 0; j < head_sk.size() && j < c.head->args.size(); ++j) {
                Term* wha = cl_tr.translate_term(c.head->args[j]);
                base.assert_dt_size_axioms_for(wha);
                base.solver->assert_term(wth.mk_eq(head_sk[j], wha));
            }
        }

        body_args_w.resize(c.body.size());
        lemma_synced.assign(c.body.size(), 0);
        must_slots.resize(c.body.size());
        for (size_t bi = 0; bi < c.body.size(); ++bi) {
            uint32_t b_rel = c.body[bi].rel_id;
            must_slots[bi].rel_id = b_rel;
            if (!body_caches.count(b_rel)) {
                init_body_rel_cache(body_caches[b_rel], prob, b_rel, *prob.th, wth);
            }
            body_args_w[bi].reserve(c.body[bi].args.size());
            for (Term* ba : c.body[bi].args) {
                Term* wba = cl_tr.translate_term(ba);
                base.assert_dt_size_axioms_for(wba);
                body_args_w[bi].push_back(wba);
            }
        }
    }

    template <typename LemmaEntryT>
    void sync_lemmas(const ChcProblem& prob,
                     const std::vector<std::vector<LemmaEntryT>>& rel_lemma_log) {
        Theory& wth = base.wth();
        const HornClause& c = prob.clauses[clause_id];
        for (size_t bi = 0; bi < c.body.size(); ++bi) {
            uint32_t b_rel = c.body[bi].rel_id;
            const auto& log = rel_lemma_log[b_rel];
            BodyRelLemmaCache& cache = body_caches[b_rel];
            while (lemma_synced[bi] < log.size()) {
                size_t idx = lemma_synced[bi]++;
                const auto& ev = log[idx];
                Term* inst = instantiate_body_lemma(wth, cache, idx, ev.lemma, body_args_w[bi]);
                if (!inst || inst == wth.true_term()) continue;
                Term* act = base.ensure_lvl_lit(ev.level);
                base.assert_dt_size_axioms_for(inst);
                base.solver->assert_term(wth.mk_implies(act, inst));
            }
        }
    }
};

// =========================================================================
// Persistent Per-Relation Transition + Inductiveness + MUST/MAY Manager
// =========================================================================

struct ChcPropSolver::RelSolver {
    uint32_t rel_id = 0;
    uint32_t last_sat_idx = 0;
    std::vector<uint32_t> clause_ids;
    std::vector<std::unique_ptr<PerClauseSolver>> clause_solvers;
    const ChcProblem* prob_ptr = nullptr;
    const TimeoutHandler* timeout_ptr = nullptr;
    std::string sat_solver_str;
    bool pure_bv_flag = false;
    bool has_nl_flag = false;
    bool has_dt_flag = false;
    bool need_clone_flag = false;
    bool enable_farkas_flag = false;

    RelSolver(const ChcProblem& prob,
              uint32_t rid,
              const std::vector<uint32_t>& hclauses,
              const TimeoutHandler* timeout,
              const std::string& sat_solver,
              bool pure_bv,
              bool has_nl_arith,
              bool has_dt,
              bool need_clone,
              bool enable_farkas)
        : rel_id(rid),
          clause_ids(hclauses),
          clause_solvers(hclauses.size()),
          prob_ptr(&prob),
          timeout_ptr(timeout),
          sat_solver_str(sat_solver),
          pure_bv_flag(pure_bv),
          has_nl_flag(has_nl_arith),
          has_dt_flag(has_dt),
          need_clone_flag(need_clone),
          enable_farkas_flag(enable_farkas) {}

    PerClauseSolver& ensure_clause(size_t idx) {
        if (!clause_solvers[idx]) {
            clause_solvers[idx] = std::make_unique<PerClauseSolver>(
                *prob_ptr, rel_id, clause_ids[idx], timeout_ptr,
                sat_solver_str, pure_bv_flag, has_nl_flag,
                has_dt_flag, need_clone_flag, enable_farkas_flag);
        }
        return *clause_solvers[idx];
    }
};

// =========================================================================
// Native Simplex LAAnnotation Proof-Based Farkas IUC Extractor
// =========================================================================

namespace {

struct NormHsKey {
    std::vector<std::pair<Term*, BigInt>> coeffs;
    BigInt rhs = BigInt(0);
    bool strict = false;
    bool is_int = true;

    bool operator==(const NormHsKey& o) const noexcept {
        return strict == o.strict && is_int == o.is_int && rhs == o.rhs && coeffs == o.coeffs;
    }
};

struct NormHsKeyHash {
    size_t operator()(const NormHsKey& k) const noexcept {
        size_t h = (static_cast<size_t>(k.is_int) << 1) | static_cast<size_t>(k.strict);
        h ^= static_cast<size_t>(k.rhs.hash_code()) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        for (const auto& [t, c] : k.coeffs) {
            h ^= std::hash<const Term*>{}(t) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            h ^= static_cast<size_t>(c.hash_code()) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return h;
    }
};

BigInt prop_bigint_abs(const BigInt& x) { return x.is_negative() ? -x : x; }

// Normalize `aff <= 0` (or `< 0` if `strict`) into canonical unit-GCD integer form.
bool normalize_affine_halfspace(const SMTAffineTerm& aff,
                                bool is_int,
                                bool strict,
                                NormHsKey& out) {
    if (aff.summands().empty() || aff.summands().size() > 16) return false;
    BigInt lcm_den(1);
    auto upd = [&](const BigInt& d) {
        if (d <= BigInt(1)) return;
        BigInt g = BigInt::gcd(lcm_den, d);
        lcm_den = BigInt::smt_div(lcm_den, g) * d;
    };
    upd(aff.constant().denominator());
    for (const auto& e : aff.summands()) {
        if (!e.key) return false;
        upd(e.value.denominator());
    }
    if (lcm_den > BigInt(1024)) return false;

    std::map<Term*, BigInt> cmap;
    for (const auto& e : aff.summands()) {
        BigInt sc = BigInt::smt_div(lcm_den, e.value.denominator());
        BigInt c = e.value.numerator() * sc;
        if (!c.is_zero()) cmap[e.key] = c;
    }
    if (cmap.empty()) return false;
    BigInt c_sc = BigInt::smt_div(lcm_den, aff.constant().denominator());
    BigInt rhs = -(aff.constant().numerator() * c_sc);
    if (is_int && strict) {
        rhs = rhs - BigInt(1);
        strict = false;
    }
    BigInt g(0);
    for (const auto& [k, c] : cmap) {
        BigInt ac = prop_bigint_abs(c);
        g = g.is_zero() ? ac : BigInt::gcd(g, ac);
    }
    if (g > BigInt(1)) {
        if (is_int) {
            for (auto& [k, c] : cmap) c = BigInt::smt_div(c, g);
            rhs = BigInt::smt_div(rhs, g);
        } else if (BigInt::smt_mod(rhs, g).is_zero()) {
            for (auto& [k, c] : cmap) c = BigInt::smt_div(c, g);
            rhs = BigInt::smt_div(rhs, g);
        }
    }
    out.coeffs.assign(cmap.begin(), cmap.end());
    out.rhs = rhs;
    out.strict = strict;
    out.is_int = is_int;
    return true;
}

// Register a B-side worker cube literal (including both directions of `=`) into `b_keys`.
void register_b_halfspace_keys(Theory& wth,
                               Term* wlit,
                               std::unordered_set<NormHsKey, NormHsKeyHash>& b_keys) {
    if (!wlit) return;
    bool neg = false;
    Term* atom = wlit;
    while (atom->is_application() && atom->as_app()->function()->name() == smtlib::NOT &&
           atom->as_app()->num_params() == 1) {
        neg = !neg;
        atom = atom->as_app()->param(0);
    }
    if (!atom->is_application() || atom->as_app()->num_params() != 2) return;
    std::string_view fn = atom->as_app()->function()->name();
    Term* lhs = atom->as_app()->param(0);
    Term* rhs = atom->as_app()->param(1);
    if (!lhs->sort() || !rhs->sort()) return;
    const Sort* rs = lhs->sort()->real_sort();
    if (!rs->is_int_sort() && !rs->is_real_sort()) return;
    const bool is_int = rs->is_int_sort() && rhs->sort()->real_sort()->is_int_sort();

    auto insert_aff = [&](const SMTAffineTerm& aff, bool strict) {
        NormHsKey k;
        if (normalize_affine_halfspace(aff, is_int, strict, k)) {
            b_keys.insert(std::move(k));
        }
    };

    SMTAffineTerm diff = SMTAffineTerm::from_term(lhs);
    diff.add(Rational::mone(), SMTAffineTerm::from_term(rhs));

    if (fn == smtlib::EQUALS && !neg) {
        insert_aff(diff, false);
        SMTAffineTerm ndiff = diff;
        ndiff.negate();
        insert_aff(ndiff, false);
    } else if (fn == smtlib::LEQ) {
        if (!neg) insert_aff(diff, false);
        else { diff.negate(); insert_aff(diff, true); }
    } else if (fn == smtlib::LT) {
        if (!neg) insert_aff(diff, true);
        else { diff.negate(); insert_aff(diff, false); }
    } else if (fn == smtlib::GEQ) {
        if (!neg) { diff.negate(); insert_aff(diff, false); }
        else insert_aff(diff, true);
    } else if (fn == smtlib::GT) {
        if (!neg) { diff.negate(); insert_aff(diff, true); }
        else insert_aff(diff, false);
    }
    (void)wth;
}

// Convert a single LAAnnotation entry into its exact Simplex affine form `vaff <= 0` (or `< 0`).
// Uses `solver.linvar_to_affine(v)` directly so slack variable signs/scales match Simplex's
// internal tableau rows and `la_signed_coeff` with 100% exactness!
bool la_entry_to_affine(const HelixSolver& solver,
                        const LAAnnotation::Entry& entry,
                        SMTAffineTerm& out_aff,
                        bool& out_is_int,
                        bool& out_strict) {
    Literal lit = entry.lit;
    DPLLAtom* a = lit.get_atom();
    if (!a) return false;
    out_aff = SMTAffineTerm();
    out_strict = false;
    if (a->kind() == AtomKind::BoundConstraint) {
        auto* bc = static_cast<BoundConstraint*>(a);
        LinVar* v = bc->var();
        out_is_int = v->is_int;
        out_aff = solver.linvar_to_affine(v);
        if (out_aff.summands().empty()) return false;
        if (lit.is_positive()) {
            out_aff.add(bc->bound().real().negate());
            if (bc->bound().eps() < 0) out_strict = true;
        } else {
            out_aff.negate();
            InfinitesimalNumber lb = bc->neg_lower_bound();
            out_aff.add(lb.real());
            if (lb.eps() > 0) out_strict = true;
        }
        return true;
    }
    if (a->kind() == AtomKind::LAEquality && lit.is_positive()) {
        auto* eq = static_cast<LAEquality*>(a);
        LinVar* v = eq->var();
        out_is_int = v->is_int;
        out_aff = solver.linvar_to_affine(v);
        if (out_aff.summands().empty()) return false;
        out_aff.add(eq->value().negate());
        return true;
    }
    return false;
}

// Extract exact pure-head Farkas cube half-spaces `!I_A` directly from the zero-overhead
// Simplex LAAnnotation conflicts recorded during `pcs`'s latest UNSAT check!
void extract_farkas_lits_from_proof(PerClauseSolver& pcs,
                                    Theory& parent_th,
                                    const std::unordered_set<NormHsKey, NormHsKeyHash>& b_keys,
                                    std::unordered_set<Term*, TermPtrHash, TermPtrEq>& seen_out,
                                    std::vector<Term*>& out_farkas) {
    if (b_keys.empty() || out_farkas.size() >= 20u) return;
    std::vector<const LAAnnotation*> la_list;
    const auto& conflict_annots = pcs.base.solver->conflict_la_annots();
    const auto& recent_ptrs = pcs.base.solver->recent_farkas_ptrs();
    const auto& recent = pcs.base.solver->recent_farkas();
    la_list.reserve(conflict_annots.size() + recent_ptrs.size() + recent.size());
    std::unordered_set<const LAAnnotation*> seen_la;
    for (const IAnnotation* ia : conflict_annots) {
        if (ia && ia->is_la()) {
            const auto* la = static_cast<const LAAnnotation*>(ia);
            if (seen_la.insert(la).second) la_list.push_back(la);
        }
    }
    for (const LAAnnotation* la : recent_ptrs) {
        if (la && seen_la.insert(la).second) la_list.push_back(la);
    }
    for (const auto& up : recent) {
        if (up && seen_la.insert(up.get()).second) la_list.push_back(up.get());
    }
    if (la_list.empty()) return;

    for (const LAAnnotation* la : la_list) {
        if (out_farkas.size() >= 20u) break;
        if (la && !la->entries().empty()) {
            SMTAffineTerm sum_a;
            SMTAffineTerm sum_b;
            bool strict_a = false;
            bool strict_b = false;
            bool has_a = false;
            bool has_b = false;
            bool is_real = false;
            bool parse_ok = true;

            for (const auto& entry : la->entries()) {
                SMTAffineTerm vaff;
                bool e_is_int = true;
                bool e_strict = false;
                if (!la_entry_to_affine(*pcs.base.solver, entry, vaff, e_is_int, e_strict)) {
                    parse_ok = false;
                    break;
                }
                if (!e_is_int) is_real = true;

                // Match against normalized B-assumptions (`cube_lits`).
                // For LAEquality, entry.coeff sign determines the inequality orientation;
                // for BoundConstraint, entry.coeff must be strictly positive.
                SMTAffineTerm oriented = vaff;
                if (entry.coeff.is_negative()) oriented.negate();
                NormHsKey ek;
                if (normalize_affine_halfspace(oriented, e_is_int, e_strict, ek) &&
                    b_keys.count(ek)) {
                    has_b = true;
                    if (e_strict) strict_b = true;
                    sum_b.add(entry.coeff, vaff);
                    continue;
                }
                has_a = true;
                if (e_strict) strict_a = true;
                sum_a.add(entry.coeff, vaff);
            }

            // Mathematical soundness proof that `cube_lits => !I_A`:
            // Every summand in `sum_b` is a positive multiple of an exact conjunct of `cube_lits`,
            // so `cube_lits => (sum_b <= 0)`. Thus `sum_a + sum_b` MUST be a constant (exact
            // variable cancellation: zero leaked B-split variables!), and the tightened RHS of `!I_A`
            // must be >= the RHS implied by `sum_b <= 0`!
            SMTAffineTerm total = sum_a;
            total.add(Rational::one(), sum_b);

            if (parse_ok && has_a && has_b && total.is_constant() &&
                !sum_a.is_constant() && !sum_a.summands().empty() && sum_a.summands().size() <= 8) {
                // Ensure ALL clause-local variables canceled out and ONLY head_sk symbols remain!
                bool all_head = true;
                BigInt lcm_den(1);
                auto upd = [&](const BigInt& d) {
                    if (d <= BigInt(1)) return;
                    BigInt g = BigInt::gcd(lcm_den, d);
                    lcm_den = BigInt::smt_div(lcm_den, g) * d;
                };
                upd(sum_a.constant().denominator());
                upd(sum_b.constant().denominator());
                for (const auto& se : sum_a.summands()) {
                    if (!se.key || pcs.head_sk_to_parent.find(se.key) == pcs.head_sk_to_parent.end()) {
                        all_head = false;
                        break;
                    }
                    upd(se.value.denominator());
                }

                if (all_head && lcm_den <= BigInt(64)) {
                    // `I_A`: sum_i (A_i * p_i) + c0 <= 0  (or < 0 if strict_a)
                    // `B`:   sum_i (-A_i * p_i) + cb <= 0 (or < 0 if strict_b)
                    // Negate `I_A` to obtain the exact Farkas cube half-space `F = !I_A`!
                    std::map<TermVariable*, BigInt> pcoeffs;
                    for (const auto& se : sum_a.summands()) {
                        TermVariable* pv = pcs.head_sk_to_parent.at(se.key);
                        BigInt sc = BigInt::smt_div(lcm_den, se.value.denominator());
                        BigInt c = se.value.numerator() * sc;
                        if (!c.is_zero()) pcoeffs[pv] = pcoeffs[pv] + c;
                    }
                    for (auto it = pcoeffs.begin(); it != pcoeffs.end();) {
                        if (it->second.is_zero()) it = pcoeffs.erase(it);
                        else ++it;
                    }
                    if (!pcoeffs.empty()) {
                        BigInt c_sc = BigInt::smt_div(lcm_den, sum_a.constant().denominator());
                        BigInt c0 = sum_a.constant().numerator() * c_sc;
                        BigInt cb_sc = BigInt::smt_div(lcm_den, sum_b.constant().denominator());
                        BigInt cb = sum_b.constant().numerator() * cb_sc;

                        BigInt g(0);
                        for (const auto& [pv, c] : pcoeffs) {
                            BigInt ac = prop_bigint_abs(c);
                            g = g.is_zero() ? ac : BigInt::gcd(g, ac);
                        }

                        bool coeff_ok = true;
                        bool implied_by_b = false;
                        bool neg_strict = false;
                        BigInt neg_rhs(0);
                        std::map<TermVariable*, BigInt> neg_coeffs;

                        if (!is_real) {
                            // Int: `I_A` is sum (A_i/g)*p_i <= floor(-c0_eff / g) = R
                            // `!I_A` is sum (-A_i/g)*p_i <= -(R + 1) = neg_rhs
                            // `sum_b <= 0` gives sum (-A_i/g)*p_i <= floor(-cb_eff / g) = R_b
                            if (strict_a) c0 = c0 + BigInt(1);
                            if (strict_b) cb = cb + BigInt(1);
                            BigInt R = (g > BigInt(1)) ? BigInt::smt_div(-c0, g) : (-c0);
                            BigInt R_b = (g > BigInt(1)) ? BigInt::smt_div(-cb, g) : (-cb);
                            neg_rhs = -(R + BigInt(1));
                            neg_strict = false;
                            // `cube_lits => (E_b <= R_b) => (E_b <= neg_rhs)` iff `neg_rhs >= R_b`!
                            implied_by_b = (neg_rhs >= R_b);
                            for (const auto& [pv, c] : pcoeffs) {
                                BigInt nc = -((g > BigInt(1)) ? BigInt::smt_div(c, g) : c);
                                if (prop_bigint_abs(nc) > BigInt(32)) { coeff_ok = false; break; }
                                neg_coeffs[pv] = nc;
                            }
                        } else {
                            // Real: `I_A` is sum A_i*p_i + c0 <= 0 (or < 0 if strict_a)
                            // `!I_A` is sum (-A_i)*p_i < c0 (if !strict_a) or <= c0 (if strict_a)
                            // `sum_b` is sum (-A_i)*p_i <= -cb (or < -cb if strict_b)
                            neg_strict = !strict_a;
                            const BigInt sum_const = c0 + cb;
                            if (sum_const > BigInt(0)) {
                                implied_by_b = true;
                            } else if (sum_const.is_zero()) {
                                implied_by_b = !neg_strict || strict_b;
                            }
                            bool div_ok = (g > BigInt(1) && BigInt::smt_mod(c0, g).is_zero());
                            neg_rhs = div_ok ? BigInt::smt_div(c0, g) : c0;
                            for (const auto& [pv, c] : pcoeffs) {
                                BigInt nc = -(div_ok ? BigInt::smt_div(c, g) : c);
                                if (prop_bigint_abs(nc) > BigInt(32)) { coeff_ok = false; break; }
                                neg_coeffs[pv] = nc;
                            }
                        }

                        if (coeff_ok && implied_by_b && !neg_coeffs.empty()) {
                            Sort* s = is_real ? parent_th.real_sort() : parent_th.int_sort();
                            Sort* s2[2] = {s, s};
                            FunctionSymbol* plus_f = parent_th.get_function(smtlib::PLUS, s2);
                            FunctionSymbol* minus_f = parent_th.get_function(smtlib::MINUS, s2);
                            FunctionSymbol* mul_f = parent_th.get_function(smtlib::MUL, s2);
                            Term* lhs_t = nullptr;
                            for (const auto& [pv, nc] : neg_coeffs) {
                                if (nc == BigInt(1)) {
                                    lhs_t = lhs_t ? parent_th.term(plus_f, lhs_t, pv) : static_cast<Term*>(pv);
                                } else if (nc == BigInt(-1)) {
                                    lhs_t = lhs_t ? parent_th.term(minus_f, lhs_t, pv)
                                                  : parent_th.term(mul_f, parent_th.numeral(-1, s), pv);
                                } else {
                                    Term* p = parent_th.term(mul_f, parent_th.numeral(nc, s), pv);
                                    lhs_t = lhs_t ? parent_th.term(plus_f, lhs_t, p) : p;
                                }
                            }
                            Term* rhs_t = parent_th.numeral(neg_rhs, s);
                            FunctionSymbol* cmp_f = parent_th.get_function(
                                neg_strict ? smtlib::LT : smtlib::LEQ, s2);
                            Term* flit = simplify_chc_term(parent_th, parent_th.term(cmp_f, lhs_t, rhs_t));
                            if (flit && flit != parent_th.true_term() && flit != parent_th.false_term() &&
                                seen_out.insert(flit).second) {
                                out_farkas.push_back(flit);
                            }
                        }
                    }
                }
            }
        }
    }
}

} // namespace

// =========================================================================
// Persistent Per-Query Clause Solver
// =========================================================================

struct ChcPropSolver::QuerySolver {
    uint32_t clause_id = 0;
    PersistentHelixBase base;
    ChcTermTranslator cl_tr;
    std::vector<Term*> cvar_sk_vec;
    std::vector<std::vector<Term*>> body_args_w;
    std::vector<size_t> lemma_synced;
    std::vector<MustSlotState> must_slots;
    std::unordered_map<uint32_t, BodyRelLemmaCache> body_caches;

    QuerySolver(const ChcProblem& prob,
                uint32_t qci,
                const TimeoutHandler* timeout,
                const std::string& sat_solver,
                bool pure_bv,
                bool has_nl_arith,
                bool has_dt,
                bool need_clone_decls)
        : clause_id(qci),
          base(*prob.th, timeout, sat_solver, pure_bv, has_nl_arith, has_dt, /*enable_proofs=*/false),
          cl_tr(*prob.th, base.wth()) {
        Theory& wth = base.wth();
        if (need_clone_decls) cl_tr.clone_declarations();

        const HornClause& c = prob.clauses[qci];
        cvar_sk_vec.reserve(c.vars.size());
        for (size_t vi = 0; vi < c.vars.size(); ++vi) {
            Sort* ws = cl_tr.translate_sort(c.vars[vi]->sort());
            Term* vsk = base.mk_fresh_const("@qv_" + std::to_string(vi), ws);
            cvar_sk_vec.push_back(vsk);
            cl_tr.bind_var(c.vars[vi], vsk);
        }
        cl_tr.clear_term_cache();

        if (c.constraint && c.constraint != prob.th->true_term()) {
            Term* wc = cl_tr.translate_term(c.constraint);
            base.assert_dt_size_axioms_for(wc);
            base.solver->assert_term(wc);
        }

        body_args_w.resize(c.body.size());
        lemma_synced.assign(c.body.size(), 0);
        must_slots.resize(c.body.size());
        for (size_t bi = 0; bi < c.body.size(); ++bi) {
            uint32_t b_rel = c.body[bi].rel_id;
            must_slots[bi].rel_id = b_rel;
            if (!body_caches.count(b_rel)) {
                init_body_rel_cache(body_caches[b_rel], prob, b_rel, *prob.th, wth);
            }
            body_args_w[bi].reserve(c.body[bi].args.size());
            for (Term* ba : c.body[bi].args) {
                Term* wba = cl_tr.translate_term(ba);
                base.assert_dt_size_axioms_for(wba);
                body_args_w[bi].push_back(wba);
            }
        }
    }

    void sync_lemmas(const ChcProblem& prob,
                     const std::vector<std::vector<LemmaEntry>>& rel_lemma_log) {
        Theory& wth = base.wth();
        const HornClause& c = prob.clauses[clause_id];
        for (size_t bi = 0; bi < c.body.size(); ++bi) {
            uint32_t b_rel = c.body[bi].rel_id;
            const auto& log = rel_lemma_log[b_rel];
            BodyRelLemmaCache& cache = body_caches[b_rel];
            while (lemma_synced[bi] < log.size()) {
                size_t idx = lemma_synced[bi]++;
                const LemmaEntry& ev = log[idx];
                Term* inst = instantiate_body_lemma(wth, cache, idx, ev.lemma, body_args_w[bi]);
                if (!inst || inst == wth.true_term()) continue;
                Term* act = base.ensure_lvl_lit(ev.level);
                base.assert_dt_size_axioms_for(inst);
                base.solver->assert_term(wth.mk_implies(act, inst));
            }
        }
    }
};

// =========================================================================
// ChcPropSolver Implementation
// =========================================================================

ChcPropSolver::ChcPropSolver(const ChcProblem& prob,
                             const TimeoutHandler* timeout,
                             std::string sat_solver)
    : prob_(prob),
      th_(*prob.th),
      timeout_(timeout),
      sat_solver_(std::move(sat_solver)) {
    const uint32_t num_rels = static_cast<uint32_t>(prob_.rels.size());
    pure_bv_ = prob_.has_bv() && !prob_.has_ints() && !prob_.has_reals() && !prob_.has_datatypes();
    has_nl_arith_ = problem_has_nonlinear_arith(prob_);
    has_datatypes_ = prob_.has_datatypes();
    need_clone_decls_ = has_datatypes_ || !prob_.bg_funs.empty();
    enable_farkas_proofs_ = !pure_bv_ && !has_nl_arith_ && !has_datatypes_ && !prob_.has_arrays() &&
                            prob_.bg_funs.empty() && (prob_.has_ints() || prob_.has_reals());

    head_clauses_.resize(num_rels);
    for (uint32_t ci = 0; ci < prob_.clauses.size(); ++ci) {
        const HornClause& c = prob_.clauses[ci];
        if (c.is_query()) query_clauses_.push_back(ci);
        else head_clauses_[c.head->rel_id].push_back(ci);
    }

    rel_lemma_log_.resize(num_rels);
    reach_by_rel_.resize(num_rels);
    frame_solvers_.resize(num_rels);
    rel_solvers_.resize(num_rels);
    query_solvers_.resize(query_clauses_.size());
}

ChcPropSolver::~ChcPropSolver() = default;

void ChcPropSolver::add_lemma(uint32_t rel_id, uint32_t lvl, Term* lemma) {
    if (rel_id >= rel_lemma_log_.size() || !lemma || lemma == th_.true_term()) return;
    rel_lemma_log_[rel_id].push_back(LemmaEntry{lvl, lemma});
    if (lvl != INF_LEVEL && lvl > max_finite_lvl_) {
        max_finite_lvl_ = lvl;
    }
}

uint32_t ChcPropSolver::add_reach_fact(uint32_t rel_id,
                                       uint32_t clause_id,
                                       std::vector<Term*> concrete_args,
                                       std::vector<uint32_t> child_reach_ids) {
    for (uint32_t existing : reach_by_rel_[rel_id]) {
        if (all_reach_[existing].concrete_args == concrete_args) return existing;
    }
    uint32_t id = static_cast<uint32_t>(all_reach_.size());
    all_reach_.push_back(ReachFact{id, rel_id, clause_id, std::move(concrete_args), std::move(child_reach_ids)});
    reach_by_rel_[rel_id].push_back(id);
    return id;
}

ChcPropSolver::FrameSolver& ChcPropSolver::ensure_frame_solver(uint32_t rel_id) {
    if (!frame_solvers_[rel_id]) {
        frame_solvers_[rel_id] = std::make_unique<FrameSolver>(
            prob_, rel_id, timeout_, sat_solver_, pure_bv_, has_nl_arith_,
            has_datatypes_, need_clone_decls_);
    }
    return *frame_solvers_[rel_id];
}

ChcPropSolver::RelSolver& ChcPropSolver::ensure_rel_solver(uint32_t rel_id) {
    if (!rel_solvers_[rel_id]) {
        rel_solvers_[rel_id] = std::make_unique<RelSolver>(
            prob_, rel_id, head_clauses_[rel_id], timeout_, sat_solver_,
            pure_bv_, has_nl_arith_, has_datatypes_, need_clone_decls_, enable_farkas_proofs_);
    }
    return *rel_solvers_[rel_id];
}

ChcPropSolver::QuerySolver& ChcPropSolver::ensure_query_solver(uint32_t query_idx) {
    if (!query_solvers_[query_idx]) {
        query_solvers_[query_idx] = std::make_unique<QuerySolver>(
            prob_, query_clauses_[query_idx], timeout_, sat_solver_,
            pure_bv_, has_nl_arith_, has_datatypes_, need_clone_decls_);
    }
    return *query_solvers_[query_idx];
}

LBool ChcPropSolver::is_blocked_in_frame(uint32_t rel_id,
                                         uint32_t lvl,
                                         std::span<Term* const> cube_lits,
                                         uint32_t* out_max_lvl) {
    if (lvl == 0) {
        if (out_max_lvl) *out_max_lvl = 0;
        return LBool::UNSAT;
    }
    for (Term* lit : cube_lits) {
        if (lit == th_.false_term()) {
            if (out_max_lvl) *out_max_lvl = INF_LEVEL;
            return LBool::UNSAT;
        }
    }
    if (rel_lemma_log_[rel_id].empty()) {
        // Empty frame F[lvl] = true: only trivially unsat if cube_lits itself is contradictory.
        if (cube_lits.size() <= 1) return LBool::SAT;
    }

    FrameSolver& fs = ensure_frame_solver(rel_id);
    fs.sync(rel_lemma_log_[rel_id]);
    fs.base.sync_timeout();

    std::vector<Term*> assumps;
    assumps.reserve(cube_lits.size() + 16);
    fs.base.append_level_assumps(lvl, max_finite_lvl_, assumps);

    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_lit;
    for (Term* lit : cube_lits) {
        if (!lit || lit == th_.true_term()) continue;
        Term* wl = fs.to_worker.translate_term(lit);
        fs.base.assert_dt_size_axioms_for(wl);
        if (seen_lit.insert(wl).second) assumps.push_back(wl);
    }

    LBool r = fs.base.check_sat_synced(assumps);
    if (r == LBool::UNSAT && out_max_lvl) {
        uint32_t min_k = INF_LEVEL;
        bool unknown_assump = false;
        auto core = fs.base.solver->get_unsat_assumptions();
        for (Term* a : core) {
            if (a == fs.base.inf_lit || seen_lit.count(a)) continue;
            auto it = fs.base.lvl_lit_to_k.find(a);
            if (it != fs.base.lvl_lit_to_k.end()) {
                if (it->second < min_k) min_k = it->second;
            } else {
                unknown_assump = true;
            }
        }
        *out_max_lvl = unknown_assump ? lvl : min_k;
    }
    return r;
}

PropCheckResult ChcPropSolver::check_rel_transition(uint32_t rel_id,
                                                    uint32_t body_lvl,
                                                    std::span<Term* const> cube_lits,
                                                    bool use_self_inductive,
                                                    bool extract_farkas) {
    PropCheckResult res;

    // Fast checks: contradictory literal or relation with zero defining clauses.
    for (size_t i = 0; i < cube_lits.size(); ++i) {
        if (cube_lits[i] == th_.false_term()) {
            res.status = LBool::UNSAT;
            res.core_indices.push_back(i);
            res.block_level = INF_LEVEL;
            return res;
        }
    }
    if (head_clauses_[rel_id].empty()) {
        res.status = LBool::UNSAT;
        res.block_level = INF_LEVEL;
        return res;
    }
    if (body_lvl == 0) {
        bool any_fact = false;
        for (uint32_t ci : head_clauses_[rel_id]) {
            if (prob_.clauses[ci].body.empty()) {
                any_fact = true;
                break;
            }
        }
        if (!any_fact) {
            res.status = LBool::UNSAT;
            res.block_level = 1;
            return res;
        }
    }

    RelSolver& rs = ensure_rel_solver(rel_id);

    const size_t ncl = rs.clause_ids.size();
    std::vector<size_t> order;
    order.reserve(ncl);
    // Check fact clauses first (fast + immediately yields ReachFacts), then last-SAT watch clause, then rest.
    std::vector<bool> queued(ncl, false);
    for (size_t idx = 0; idx < ncl; ++idx) {
        if (prob_.clauses[rs.clause_ids[idx]].body.empty()) {
            order.push_back(idx);
            queued[idx] = true;
        }
    }
    if (body_lvl >= 1 && rs.last_sat_idx < ncl && !queued[rs.last_sat_idx]) {
        order.push_back(rs.last_sat_idx);
        queued[rs.last_sat_idx] = true;
    }
    for (size_t idx = 0; idx < ncl; ++idx) {
        if (!queued[idx]) order.push_back(idx);
    }

    std::vector<bool> union_core(cube_lits.size(), false);
    uint32_t min_block_lvl = INF_LEVEL;
    bool skipped_non_fact = false;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_farkas;

    for (size_t idx : order) {
        if (timeout_ && timeout_->is_termination_requested()) {
            res.status = LBool::UNKNOWN;
            return res;
        }
        uint32_t ci = rs.clause_ids[idx];
        const HornClause& c = prob_.clauses[ci];
        if (body_lvl == 0 && !c.body.empty()) {
            skipped_non_fact = true;
            continue;
        }

        PerClauseSolver& pcs = rs.ensure_clause(idx);
        pcs.sync_lemmas(prob_, rel_lemma_log_);
        pcs.base.sync_timeout();
        Theory& wth = pcs.base.wth();

        std::vector<Term*> assumps;
        assumps.reserve(cube_lits.size() + 16);
        if (!c.body.empty()) {
            pcs.base.append_level_assumps(body_lvl, max_finite_lvl_, assumps);
        }

        std::unordered_set<Term*, TermPtrHash, TermPtrEq> self_assumps;
        if (use_self_inductive && body_lvl >= 1 && !c.body.empty()) {
            bool has_self = false;
            for (const RelApp& b : c.body) {
                if (b.rel_id == rel_id) { has_self = true; break; }
            }
            if (has_self) {
                Term* w_not_cube_tpl = nullptr;
                if (cube_lits.empty()) {
                    w_not_cube_tpl = wth.false_term();
                } else {
                    std::vector<Term*> neg_lits;
                    neg_lits.reserve(cube_lits.size());
                    for (Term* l : cube_lits) {
                        if (!l || l == th_.true_term()) continue;
                        neg_lits.push_back(wth.mk_not(pcs.self_to_worker.translate_term(l)));
                    }
                    w_not_cube_tpl = neg_lits.empty()
                                         ? static_cast<Term*>(wth.false_term())
                                         : (neg_lits.size() == 1 ? neg_lits[0] : wth.mk_or(neg_lits));
                }
                for (size_t bi = 0; bi < c.body.size(); ++bi) {
                    if (c.body[bi].rel_id != rel_id) continue;
                    Term* inst = w_not_cube_tpl;
                    if (!pcs.self_w_params.empty() && !pcs.body_args_w[bi].empty() &&
                        inst != wth.true_term() && inst != wth.false_term()) {
                        std::unordered_map<TermVariable*, Term*> sub;
                        sub.reserve(pcs.self_w_params.size() * 2 + 1);
                        for (size_t j = 0; j < pcs.self_w_params.size() && j < pcs.body_args_w[bi].size(); ++j) {
                            sub[pcs.self_w_params[j]] = pcs.body_args_w[bi][j];
                        }
                        inst = substitute_term(wth, inst, sub);
                    }
                    pcs.base.assert_dt_size_axioms_for(inst);
                    if (self_assumps.insert(inst).second) assumps.push_back(inst);
                }
            }
        }

        std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> wlit_to_idx;
        std::vector<size_t> active_idxs;
        for (size_t i = 0; i < cube_lits.size(); ++i) {
            Term* l = cube_lits[i];
            if (!l || l == th_.true_term()) continue;
            Term* wl = pcs.head_to_worker.translate_term(l);
            pcs.base.assert_dt_size_axioms_for(wl);
            if (wlit_to_idx.emplace(wl, i).second) {
                assumps.push_back(wl);
                active_idxs.push_back(i);
            }
        }

        const bool rec_farkas = extract_farkas && enable_farkas_proofs_ && !wlit_to_idx.empty();
        if (rec_farkas) pcs.base.solver->set_record_farkas(true);
        LBool cr = pcs.base.check_sat_synced(assumps);
        if (rec_farkas) pcs.base.solver->set_record_farkas(false);
        if (cr == LBool::SAT) {
            rs.last_sat_idx = static_cast<uint32_t>(idx);
            res.status = LBool::SAT;
            res.sat_clause_id = ci;
            res.sat_clause_local_idx = static_cast<uint32_t>(idx);
            return res;
        }
        if (cr != LBool::UNSAT) {
            res.status = LBool::UNKNOWN;
            return res;
        }

        auto core = assumps.empty() ? std::vector<Term*>{} : pcs.base.solver->get_unsat_assumptions();
        uint32_t cl_min_k = INF_LEVEL;
        bool unknown_a = false;
        std::vector<size_t> cl_core;
        for (Term* a : core) {
            if (a == pcs.base.inf_lit || self_assumps.count(a)) continue;
            if (auto it = wlit_to_idx.find(a); it != wlit_to_idx.end()) {
                cl_core.push_back(it->second);
                continue;
            }
            if (auto it = pcs.base.lvl_lit_to_k.find(a); it != pcs.base.lvl_lit_to_k.end()) {
                if (it->second < cl_min_k) cl_min_k = it->second;
                continue;
            }
            unknown_a = true;
        }
        if (unknown_a) {
            for (size_t ai : active_idxs) union_core[ai] = true;
            uint32_t bl = (body_lvl == INF_LEVEL) ? INF_LEVEL : (body_lvl + 1);
            if (bl < min_block_lvl) min_block_lvl = bl;
        } else {
            for (size_t ci_idx : cl_core) union_core[ci_idx] = true;
            uint32_t bl = (cl_min_k == INF_LEVEL) ? INF_LEVEL : (cl_min_k + 1);
            if (bl < min_block_lvl) min_block_lvl = bl;
        }

        if (rec_farkas && res.farkas_lits.size() < 20u) {
            std::unordered_set<NormHsKey, NormHsKeyHash> b_keys;
            b_keys.reserve(wlit_to_idx.size() * 2 + 1);
            for (const auto& [wl, _] : wlit_to_idx) {
                register_b_halfspace_keys(wth, wl, b_keys);
            }
            extract_farkas_lits_from_proof(pcs, th_, b_keys, seen_farkas, res.farkas_lits);
        }
    }

    res.status = LBool::UNSAT;
    for (size_t i = 0; i < cube_lits.size(); ++i) {
        if (union_core[i]) res.core_indices.push_back(i);
    }
    res.block_level = skipped_non_fact ? 1u : min_block_lvl;
    return res;
}

bool ChcPropSolver::check_rel_must(uint32_t rel_id,
                                   std::span<Term* const> cube_lits,
                                   uint32_t& out_clause_id,
                                   std::vector<uint32_t>& out_child_rids,
                                   std::vector<Term*>& out_head_vals) {
    if (head_clauses_[rel_id].empty()) return false;
    for (Term* l : cube_lits) {
        if (l == th_.false_term()) return false;
    }

    bool any_candidate = false;
    for (uint32_t ci : head_clauses_[rel_id]) {
        const HornClause& c = prob_.clauses[ci];
        bool ok = true;
        for (const RelApp& b : c.body) {
            if (reach_by_rel_[b.rel_id].empty()) {
                ok = false;
                break;
            }
        }
        if (ok) {
            any_candidate = true;
            break;
        }
    }
    if (!any_candidate) return false;

    RelSolver& rs = ensure_rel_solver(rel_id);
    for (size_t idx = 0; idx < rs.clause_ids.size(); ++idx) {
        if (timeout_ && timeout_->is_termination_requested()) return false;
        uint32_t ci = rs.clause_ids[idx];
        const HornClause& c = prob_.clauses[ci];
        bool all_have_rf = true;
        for (const RelApp& b : c.body) {
            if (reach_by_rel_[b.rel_id].empty()) {
                all_have_rf = false;
                break;
            }
        }
        if (!all_have_rf) continue;

        PerClauseSolver& pcs = rs.ensure_clause(idx);
        std::vector<Term*> assumps;
        assumps.reserve(c.body.size() + cube_lits.size());
        for (size_t bi = 0; bi < c.body.size(); ++bi) {
            sync_must_slot_impl(pcs.base, pcs.head_to_worker, pcs.must_slots[bi],
                                pcs.body_args_w[bi], all_reach_, reach_by_rel_[c.body[bi].rel_id]);
            assumps.push_back(pcs.must_slots[bi].cur_must_lit);
        }
        for (Term* l : cube_lits) {
            if (!l || l == th_.true_term()) continue;
            Term* wl = pcs.head_to_worker.translate_term(l);
            pcs.base.assert_dt_size_axioms_for(wl);
            assumps.push_back(wl);
        }
        pcs.base.sync_timeout();
        LBool r = pcs.base.check_sat_synced(assumps);
        if (r == LBool::SAT) {
            std::vector<Term*> hvals;
            if (!eval_rel_head_ground(rel_id, static_cast<uint32_t>(idx), hvals)) continue;
            std::vector<uint32_t> ch_rids;
            ch_rids.reserve(c.body.size());
            bool rids_ok = true;
            for (size_t bi = 0; bi < c.body.size(); ++bi) {
                uint32_t rid = find_active_must_rid(pcs.base, pcs.must_slots[bi]);
                if (rid == UINT32_MAX) { rids_ok = false; break; }
                ch_rids.push_back(rid);
            }
            if (!rids_ok) continue;
            out_clause_id = ci;
            out_child_rids = std::move(ch_rids);
            out_head_vals = std::move(hvals);
            return true;
        }
    }
    return false;
}

PropCheckResult ChcPropSolver::check_rel_clause_may_must(uint32_t rel_id,
                                                         uint32_t clause_local_idx,
                                                         uint32_t body_lvl,
                                                         std::span<const int8_t> slot_modes,
                                                         std::span<Term* const> cube_lits) {
    PropCheckResult res;
    RelSolver& rs = ensure_rel_solver(rel_id);
    if (clause_local_idx >= rs.clause_ids.size()) {
        res.status = LBool::UNSAT;
        return res;
    }
    uint32_t ci = rs.clause_ids[clause_local_idx];
    const HornClause& c = prob_.clauses[ci];
    if (slot_modes.size() != c.body.size()) { res.status = LBool::UNKNOWN; return res; }
    if (body_lvl == 0 && !c.body.empty()) { res.status = LBool::UNSAT; return res; }
    for (size_t bi = 0; bi < c.body.size(); ++bi) {
        if (slot_modes[bi] == SLOT_MUST && reach_by_rel_[c.body[bi].rel_id].empty()) {
            res.status = LBool::UNSAT;
            return res;
        }
    }

    PerClauseSolver& pcs = rs.ensure_clause(clause_local_idx);
    pcs.sync_lemmas(prob_, rel_lemma_log_);
    Theory& wth = pcs.base.wth();

    std::vector<Term*> assumps;
    assumps.reserve(c.body.size() + cube_lits.size() + 16);
    pcs.base.append_level_assumps(body_lvl, max_finite_lvl_, assumps);
    for (size_t bi = 0; bi < c.body.size(); ++bi) {
        uint32_t b_rel = c.body[bi].rel_id;
        if (slot_modes[bi] == SLOT_MUST) {
            sync_must_slot_impl(pcs.base, pcs.head_to_worker, pcs.must_slots[bi],
                                pcs.body_args_w[bi], all_reach_, reach_by_rel_[b_rel]);
            assumps.push_back(pcs.must_slots[bi].cur_must_lit);
        } else if (slot_modes[bi] == SLOT_MAY_NOT_MUST && !reach_by_rel_[b_rel].empty()) {
            sync_must_slot_impl(pcs.base, pcs.head_to_worker, pcs.must_slots[bi],
                                pcs.body_args_w[bi], all_reach_, reach_by_rel_[b_rel]);
            assumps.push_back(wth.mk_not(pcs.must_slots[bi].cur_must_lit));
        }
    }
    for (Term* l : cube_lits) {
        if (!l || l == th_.true_term()) continue;
        if (l == th_.false_term()) { res.status = LBool::UNSAT; return res; }
        Term* wl = pcs.head_to_worker.translate_term(l);
        pcs.base.assert_dt_size_axioms_for(wl);
        assumps.push_back(wl);
    }
    pcs.base.sync_timeout();
    res.status = pcs.base.check_sat_synced(assumps);
    if (res.status == LBool::SAT) {
        res.sat_clause_id = ci;
        res.sat_clause_local_idx = clause_local_idx;
        res.must_reach_ids.assign(c.body.size(), UINT32_MAX);
        for (size_t bi = 0; bi < c.body.size(); ++bi) {
            if (slot_modes[bi] == SLOT_MUST) {
                res.must_reach_ids[bi] = find_active_must_rid(pcs.base, pcs.must_slots[bi]);
                if (res.must_reach_ids[bi] == UINT32_MAX) { res.status = LBool::UNKNOWN; return res; }
            }
        }
    }
    return res;
}

mbp::EvalFn ChcPropSolver::make_rel_model_eval(uint32_t rel_id,
                                               uint32_t clause_local_idx,
                                               int body_slot_idx) {
    RelSolver& rs = ensure_rel_solver(rel_id);
    PerClauseSolver& pcs = rs.ensure_clause(clause_local_idx);
    const HornClause& c = prob_.clauses[pcs.clause_id];
    return build_fast_model_eval(pcs.base, th_, prob_, c, pcs.cl_tr,
                                 pcs.cvar_sk_vec, pcs.body_args_w, body_slot_idx);
}

Term* ChcPropSolver::eval_rel_clause_term(uint32_t rel_id,
                                          uint32_t clause_local_idx,
                                          Term* clause_term) {
    RelSolver& rs = ensure_rel_solver(rel_id);
    PerClauseSolver& pcs = rs.ensure_clause(clause_local_idx);
    Term* wt = pcs.cl_tr.translate_term(clause_term);
    Term* ev = pcs.base.eval_to_parent(wt);
    return ev ? simplify_chc_term(th_, ev) : nullptr;
}

bool ChcPropSolver::eval_rel_head_ground(uint32_t rel_id,
                                         uint32_t clause_local_idx,
                                         std::vector<Term*>& out_head_vals) {
    RelSolver& rs = ensure_rel_solver(rel_id);
    PerClauseSolver& pcs = rs.ensure_clause(clause_local_idx);
    const HornClause& c = prob_.clauses[pcs.clause_id];
    out_head_vals.clear();
    if (!c.head.has_value()) return true;
    auto vals = pcs.base.eval_batch_to_parent(pcs.head_sk);
    out_head_vals.reserve(pcs.head_sk.size());
    for (size_t j = 0; j < pcs.head_sk.size(); ++j) {
        Term* ev = vals[j] ? simplify_chc_term(th_, vals[j]) : nullptr;
        if (ev && ev->free_vars().empty() && !term_has_leaked_aux_symbol(ev)) {
            out_head_vals.push_back(ev);
        } else if (j < c.head->args.size() && c.head->args[j]->free_vars().empty() &&
                   !term_has_leaked_aux_symbol(c.head->args[j])) {
            out_head_vals.push_back(c.head->args[j]);
        } else {
            out_head_vals.clear();
            return false;
        }
    }
    return true;
}

PropCheckResult ChcPropSolver::check_query_may(uint32_t query_idx, uint32_t lvl) {
    PropCheckResult res;
    uint32_t qci = query_clauses_[query_idx];
    const HornClause& qc = prob_.clauses[qci];
    if (lvl == 0 && !qc.body.empty()) {
        res.status = LBool::UNSAT;
        return res;
    }

    QuerySolver& qs = ensure_query_solver(query_idx);
    qs.sync_lemmas(prob_, rel_lemma_log_);
    qs.base.sync_timeout();

    std::vector<Term*> assumps;
    if (!qc.body.empty()) {
        qs.base.append_level_assumps(lvl, max_finite_lvl_, assumps);
    }
    res.status = qs.base.check_sat_synced(assumps);
    if (res.status == LBool::SAT) {
        res.sat_clause_id = qci;
    }
    return res;
}

bool ChcPropSolver::check_query_must(uint32_t query_idx, std::vector<uint32_t>& out_child_rids) {
    uint32_t qci = query_clauses_[query_idx];
    const HornClause& qc = prob_.clauses[qci];
    for (const RelApp& b : qc.body) {
        if (reach_by_rel_[b.rel_id].empty()) return false;
    }

    QuerySolver& qs = ensure_query_solver(query_idx);
    std::vector<Term*> assumps;
    assumps.reserve(qc.body.size());
    for (size_t bi = 0; bi < qc.body.size(); ++bi) {
        sync_must_slot_impl(qs.base, qs.cl_tr, qs.must_slots[bi],
                            qs.body_args_w[bi], all_reach_, reach_by_rel_[qc.body[bi].rel_id]);
        assumps.push_back(qs.must_slots[bi].cur_must_lit);
    }
    qs.base.sync_timeout();
    LBool r = qs.base.check_sat_synced(assumps);
    if (r != LBool::SAT) return false;

    std::vector<uint32_t> ch;
    ch.reserve(qc.body.size());
    for (size_t bi = 0; bi < qc.body.size(); ++bi) {
        uint32_t rid = find_active_must_rid(qs.base, qs.must_slots[bi]);
        if (rid == UINT32_MAX) return false;
        ch.push_back(rid);
    }
    out_child_rids = std::move(ch);
    return true;
}

PropCheckResult ChcPropSolver::check_query_may_must(uint32_t query_idx,
                                                    uint32_t lvl,
                                                    std::span<const int8_t> slot_modes) {
    PropCheckResult res;
    uint32_t qci = query_clauses_[query_idx];
    const HornClause& qc = prob_.clauses[qci];
    if (slot_modes.size() != qc.body.size()) {
        res.status = LBool::UNKNOWN;
        return res;
    }
    if (lvl == 0 && !qc.body.empty()) {
        res.status = LBool::UNSAT;
        return res;
    }
    for (size_t bi = 0; bi < qc.body.size(); ++bi) {
        if (slot_modes[bi] == SLOT_MUST && reach_by_rel_[qc.body[bi].rel_id].empty()) {
            res.status = LBool::UNSAT;
            return res;
        }
    }

    QuerySolver& qs = ensure_query_solver(query_idx);
    qs.sync_lemmas(prob_, rel_lemma_log_);
    Theory& wth = qs.base.wth();

    std::vector<Term*> assumps;
    assumps.reserve(qc.body.size() + 16);
    qs.base.append_level_assumps(lvl, max_finite_lvl_, assumps);

    for (size_t bi = 0; bi < qc.body.size(); ++bi) {
        uint32_t b_rel = qc.body[bi].rel_id;
        if (slot_modes[bi] == SLOT_MUST) {
            sync_must_slot_impl(qs.base, qs.cl_tr, qs.must_slots[bi],
                                qs.body_args_w[bi], all_reach_, reach_by_rel_[b_rel]);
            assumps.push_back(qs.must_slots[bi].cur_must_lit);
        } else if (slot_modes[bi] == SLOT_MAY_NOT_MUST) {
            if (!reach_by_rel_[b_rel].empty()) {
                sync_must_slot_impl(qs.base, qs.cl_tr, qs.must_slots[bi],
                                    qs.body_args_w[bi], all_reach_, reach_by_rel_[b_rel]);
                assumps.push_back(wth.mk_not(qs.must_slots[bi].cur_must_lit));
            }
        }
    }

    qs.base.sync_timeout();
    res.status = qs.base.check_sat_synced(assumps);
    if (res.status == LBool::SAT) {
        res.sat_clause_id = qci;
        res.must_reach_ids.assign(qc.body.size(), UINT32_MAX);
        for (size_t bi = 0; bi < qc.body.size(); ++bi) {
            if (slot_modes[bi] == SLOT_MUST) {
                res.must_reach_ids[bi] = find_active_must_rid(qs.base, qs.must_slots[bi]);
                if (res.must_reach_ids[bi] == UINT32_MAX) {
                    res.status = LBool::UNKNOWN;
                    return res;
                }
            }
        }
    }
    return res;
}

mbp::EvalFn ChcPropSolver::make_query_model_eval(uint32_t query_idx, int body_slot_idx) {
    QuerySolver& qs = ensure_query_solver(query_idx);
    const HornClause& qc = prob_.clauses[qs.clause_id];
    return build_fast_model_eval(qs.base, th_, prob_, qc, qs.cl_tr,
                                 qs.cvar_sk_vec, qs.body_args_w, body_slot_idx);
}

Term* ChcPropSolver::eval_query_term(uint32_t query_idx, Term* clause_term) {
    QuerySolver& qs = ensure_query_solver(query_idx);
    Term* wt = qs.cl_tr.translate_term(clause_term);
    Term* ev = qs.base.eval_to_parent(wt);
    return ev ? simplify_chc_term(th_, ev) : nullptr;
}

} // namespace helix::chc
