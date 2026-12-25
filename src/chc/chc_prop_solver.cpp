#include "chc/chc_prop_solver.hpp"

#include "chc/chc_verifier.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "option/option_map.hpp"
#include "smtlib2/helix_solver.hpp"
#include "util/logger.hpp"

#include <algorithm>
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

    PersistentHelixBase(Theory& pth,
                        const TimeoutHandler* pto,
                        const std::string& sat_solver,
                        bool pure_bv,
                        bool has_nl_arith)
        : parent_th(pth),
          parent_timeout(pto),
          logger(std::make_unique<NullLogger>()),
          opts(std::make_unique<OptionMap>(*logger, false)),
          solver(std::make_unique<HelixSolver>(*opts)),
          from_worker(solver->theory(), pth) {
        solver->set_option(smtlib::STRICT_LOGIC_CHECK, false);
        solver->set_option(smtlib::GLOBAL_DECLARATIONS, true);
        solver->set_option(smtlib::PRODUCE_MODELS, true);
        solver->set_option(smtlib::PRODUCE_UNSAT_ASSUMPTIONS, true);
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
        } else if (parent_timeout->has_timeout()) {
            int64_t rem = std::max<int64_t>(1, parent_timeout->remaining_ms());
            solver->set_option(smtlib::TIMEOUT, rem);
        }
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
        if (!wterm) return;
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
                bool has_nl_arith)
        : base(*prob.th, timeout, sat_solver, pure_bv, has_nl_arith),
          to_worker(*prob.th, base.wth()) {
        to_worker.clone_declarations();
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
                    bool has_nl_arith)
        : rel_id(rid),
          clause_id(ci),
          is_fact(prob.clauses[ci].body.empty()),
          base(*prob.th, timeout, sat_solver, pure_bv, has_nl_arith),
          head_to_worker(*prob.th, base.wth()),
          self_to_worker(*prob.th, base.wth()),
          cl_tr(*prob.th, base.wth()) {
        Theory& wth = base.wth();
        head_to_worker.clone_declarations();

        const auto& hparams = prob.rels[rid].canonical_params;
        head_sk.reserve(hparams.size());
        self_w_params.reserve(hparams.size());
        for (size_t i = 0; i < hparams.size(); ++i) {
            Sort* ws = head_to_worker.translate_sort(hparams[i]->sort());
            Term* sk = base.mk_fresh_const("@hp_" + std::to_string(i), ws);
            head_sk.push_back(sk);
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

    RelSolver(const ChcProblem& prob,
              uint32_t rid,
              const std::vector<uint32_t>& hclauses,
              const TimeoutHandler* timeout,
              const std::string& sat_solver,
              bool pure_bv,
              bool has_nl_arith)
        : rel_id(rid),
          clause_ids(hclauses),
          clause_solvers(hclauses.size()),
          prob_ptr(&prob),
          timeout_ptr(timeout),
          sat_solver_str(sat_solver),
          pure_bv_flag(pure_bv),
          has_nl_flag(has_nl_arith) {}

    PerClauseSolver& ensure_clause(size_t idx) {
        if (!clause_solvers[idx]) {
            clause_solvers[idx] = std::make_unique<PerClauseSolver>(
                *prob_ptr, rel_id, clause_ids[idx], timeout_ptr,
                sat_solver_str, pure_bv_flag, has_nl_flag);
        }
        return *clause_solvers[idx];
    }
};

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
                bool has_nl_arith)
        : clause_id(qci),
          base(*prob.th, timeout, sat_solver, pure_bv, has_nl_arith),
          cl_tr(*prob.th, base.wth()) {
        Theory& wth = base.wth();
        cl_tr.clone_declarations();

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
            prob_, rel_id, timeout_, sat_solver_, pure_bv_, has_nl_arith_);
    }
    return *frame_solvers_[rel_id];
}

ChcPropSolver::RelSolver& ChcPropSolver::ensure_rel_solver(uint32_t rel_id) {
    if (!rel_solvers_[rel_id]) {
        rel_solvers_[rel_id] = std::make_unique<RelSolver>(
            prob_, rel_id, head_clauses_[rel_id], timeout_, sat_solver_, pure_bv_, has_nl_arith_);
    }
    return *rel_solvers_[rel_id];
}

ChcPropSolver::QuerySolver& ChcPropSolver::ensure_query_solver(uint32_t query_idx) {
    if (!query_solvers_[query_idx]) {
        query_solvers_[query_idx] = std::make_unique<QuerySolver>(
            prob_, query_clauses_[query_idx], timeout_, sat_solver_, pure_bv_, has_nl_arith_);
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

    LBool r = fs.base.solver->check_sat_assuming(assumps);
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
                                                    bool use_self_inductive) {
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

        LBool cr = assumps.empty() ? pcs.base.solver->check_sat()
                                   : pcs.base.solver->check_sat_assuming(assumps);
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
        LBool r = assumps.empty() ? pcs.base.solver->check_sat()
                                  : pcs.base.solver->check_sat_assuming(assumps);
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
    res.status = pcs.base.solver->check_sat_assuming(assumps);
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
    res.status = assumps.empty() ? qs.base.solver->check_sat()
                                 : qs.base.solver->check_sat_assuming(assumps);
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
    LBool r = assumps.empty() ? qs.base.solver->check_sat()
                              : qs.base.solver->check_sat_assuming(assumps);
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
    res.status = qs.base.solver->check_sat_assuming(assumps);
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
