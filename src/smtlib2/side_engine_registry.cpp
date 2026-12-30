#include "smtlib2/side_engine_hooks.hpp"

#include "chc/chc_parser.hpp"
#include "chc/chc_solver.hpp"
#include "exists_forall/ef_solver.hpp"
#include "exists_forall/qsat_solver.hpp"
#include "fmb/fmb_solver.hpp"
#include "fo/fo_solver.hpp"
#include "induct/induct_solver.hpp"
#include "logic/exceptions.hpp"
#include "logic/print_term.hpp"
#include "logic/term_utils.hpp"
#include "opt/opt_context.hpp"
#include "opt/opt_parse.hpp"
#include "option/option_map.hpp"
#include "smtlib2/helix_solver.hpp"
#include "sygus/find_synth.hpp"
#include "sygus/sygus_abduct.hpp"
#include "sygus/sygus_eval.hpp"
#include "sygus/sygus_inference.hpp"
#include "sygus/sygus_rewriter.hpp"
#include "sygus/sygus_solver.hpp"
#include "sygus/sygus_verifier.hpp"
#include "util/statistics.hpp"
#include "util/timeout.hpp"

#include <concepts>
#include <mutex>
#include <sstream>
#include <unordered_map>
#include <unordered_set>

namespace helix {

namespace {

template <typename T>
concept HasUsedAssertionIndices = requires(const T& s) {
    { std::span<const uint32_t>(s.used_assertion_indices()) };
};

template <typename SolverT>
bool extract_side_engine_used_indices(const SolverT& s, std::vector<uint32_t>& out) {
    if constexpr (HasUsedAssertionIndices<SolverT>) {
        const auto& idx = s.used_assertion_indices();
        out.assign(idx.begin(), idx.end());
        return true;
    } else {
        (void)s;
        out.clear();
        return false;
    }
}

template <typename SolverT>
void configure_side_engine_proof_trace(SolverT& s, bool enable) {
    if constexpr (requires(SolverT& x, bool b) { x.config().enable_proof_trace = b; }) {
        s.config().enable_proof_trace = enable;
    } else {
        (void)s;
        (void)enable;
    }
}

template <typename ConfigT>
void configure_fo_allow_sat(ConfigT& cfg, bool enable) noexcept {
    if constexpr (requires(ConfigT& c) { c.allow_sat_on_complete_saturation = true; }) {
        cfg.allow_sat_on_complete_saturation = enable;
    } else {
        (void)cfg;
        (void)enable;
    }
}

template <typename SolverT>
std::string format_side_engine_tstp_proof(const SolverT& s, std::string_view problem_name) {
    if constexpr (requires(const SolverT& x, std::string_view name) {
                      { x.has_proof_trace() } -> std::convertible_to<bool>;
                      { x.format_tstp_proof(name) } -> std::convertible_to<std::string>;
                  }) {
        if (s.has_proof_trace()) {
            return s.format_tstp_proof(problem_name);
        }
        return {};
    } else {
        (void)s;
        (void)problem_name;
        return {};
    }
}

sygus::RewriteLevel map_sygus_rewriter_mode(SygusRewriterMode mode) noexcept {
    switch (mode) {
        case SygusRewriterMode::NONE:     return sygus::RewriteLevel::NONE;
        case SygusRewriterMode::BASIC:    return sygus::RewriteLevel::BASIC;
        case SygusRewriterMode::EXTENDED: return sygus::RewriteLevel::EXTENDED;
    }
    return sygus::RewriteLevel::EXTENDED;
}

SideSolveStatus map_ef_result(ef::EfResult r) noexcept {
    switch (r) {
        case ef::EfResult::UNSAT:       return SideSolveStatus::UNSAT;
        case ef::EfResult::UNKNOWN:     return SideSolveStatus::UNKNOWN;
        case ef::EfResult::SAT:         return SideSolveStatus::SAT;
        case ef::EfResult::UNSUPPORTED: return SideSolveStatus::UNSUPPORTED;
    }
    return SideSolveStatus::UNSUPPORTED;
}

SideSolveStatus map_qsat_result(ef::QsatResult r) noexcept {
    switch (r) {
        case ef::QsatResult::UNSAT:       return SideSolveStatus::UNSAT;
        case ef::QsatResult::UNKNOWN:     return SideSolveStatus::UNKNOWN;
        case ef::QsatResult::SAT:         return SideSolveStatus::SAT;
        case ef::QsatResult::UNSUPPORTED: return SideSolveStatus::UNSUPPORTED;
    }
    return SideSolveStatus::UNSUPPORTED;
}

// -------------------------------------------------------------------------
// Exists-Forall & QSAT hooks
// -------------------------------------------------------------------------

bool hook_ef_can_handle(const Theory& th) {
    return ef::EfSolver::can_handle(th);
}

SideSolveStatus hook_ef_solve(ErasedEngineSlot& slot,
                              Theory& th,
                              LogProxy& logger,
                              TerminationRequest* term_req,
                              std::span<Term* const> assertions,
                              std::string_view gen_mode) {
    if (!slot) {
        slot = ErasedEngineSlot::make<ef::EfSolver>(th, logger, term_req);
    }
    return map_ef_result(slot.as<ef::EfSolver>()->solve(assertions, gen_mode));
}

void hook_ef_reset(ErasedEngineSlot& slot) {
    if (auto* s = slot.as<ef::EfSolver>()) s->reset();
}

bool hook_ef_check_assertions(const ErasedEngineSlot& slot,
                              std::span<Term* const> assertions,
                              std::string& out_error) {
    const auto* s = slot.as<ef::EfSolver>();
    return s ? s->check_assertions(assertions, out_error) : true;
}

Term* hook_ef_evaluate(const ErasedEngineSlot& slot, Term* term) {
    const auto* s = slot.as<ef::EfSolver>();
    return s ? s->evaluate(term) : nullptr;
}

std::string hook_ef_format_model(const ErasedEngineSlot& slot) {
    const auto* s = slot.as<ef::EfSolver>();
    return s ? s->format_model() : std::string{};
}

bool hook_qsat_can_handle(const Theory& th) {
    return ef::QsatSolver::can_handle(th);
}

SideSolveStatus hook_qsat_solve(ErasedEngineSlot& slot,
                                Theory& th,
                                LogProxy& logger,
                                TerminationRequest* term_req,
                                std::span<Term* const> assertions,
                                uint32_t max_iters,
                                const std::string& sat_solver) {
    if (!slot) {
        slot = ErasedEngineSlot::make<ef::QsatSolver>(th, logger, term_req);
    }
    return map_qsat_result(slot.as<ef::QsatSolver>()->solve(assertions, max_iters, sat_solver));
}

void hook_qsat_reset(ErasedEngineSlot& slot) {
    if (auto* s = slot.as<ef::QsatSolver>()) s->reset();
}

Term* hook_qsat_evaluate(const ErasedEngineSlot& slot, Term* term) {
    const auto* s = slot.as<ef::QsatSolver>();
    return s ? s->evaluate(term) : nullptr;
}

std::string hook_qsat_format_model(const ErasedEngineSlot& slot) {
    const auto* s = slot.as<ef::QsatSolver>();
    return s ? s->format_model() : std::string{};
}

// -------------------------------------------------------------------------
// CHC / Fixedpoint hooks
// -------------------------------------------------------------------------

ChcHookResult hook_chc_solve(ErasedEngineSlot& slot,
                             Theory& th,
                             const OptionMap& options,
                             std::span<Term* const> assertions,
                             const std::unordered_set<FunctionSymbol*>& fp_rels,
                             std::span<const RecFunDef> rec_fun_defs,
                             TimeoutHandler* timeout,
                             StatsRegistry* stats,
                             uint32_t st_chc_id,
                             uint32_t time_chc_id) {
    ChcHookResult out;
    if (!slot) {
        slot = ErasedEngineSlot::make<chc::ChcSolver>(th);
    }
    auto* solver = slot.as<chc::ChcSolver>();
    solver->params() = chc::ChcParams::from_option_map(options);

    chc::ChcParseResult pr = chc::ChcParser::parse_assertions(th, assertions, fp_rels, rec_fun_defs);
    if (!pr.ok || !pr.problem) {
        out.parsed = false;
        out.parse_error = std::move(pr.error);
        return out;
    }
    const bool wants_proof = options.produce_proofs() ||
                             options.effective_proof_mode() != ProofMode::NONE;
    if (wants_proof && pr.problem->rels.empty() && rec_fun_defs.empty()) {
        // Non-relational formula under `(set-logic HORN)` with proofs enabled:
        // defer to Core CDCL(T) so standard SMT/Resolute proofs are generated.
        out.parsed = false;
        out.no_rels = true;
        return out;
    }
    out.parsed = true;

    chc::ChcSolveResult cr;
    if (stats) {
        auto st = stats->scope_state(st_chc_id);
        auto tm = stats->scope_timer(time_chc_id);
        cr = solver->solve_problem(*pr.problem, timeout);
    } else {
        cr = solver->solve_problem(*pr.problem, timeout);
    }
    out.status = cr.status;
    out.reason_unknown = std::move(cr.reason_unknown);
    out.no_rels = solver->last_problem() && solver->last_problem()->rels.empty();
    out.has_proof = solver->has_last_proof();
    out.cegar_refinements = cr.stats.cegar_refinements;
    out.cegar_preds = cr.stats.cegar_preds;
    out.spacer_lemmas = cr.stats.spacer_lemmas;
    return out;
}

std::string hook_chc_format_last_model(const ErasedEngineSlot& slot) {
    const auto* solver = slot.as<chc::ChcSolver>();
    return solver ? solver->format_last_model() : std::string{};
}

Term* hook_chc_get_last_proof(const ErasedEngineSlot& slot) {
    const auto* solver = slot.as<chc::ChcSolver>();
    return solver ? solver->get_last_proof() : nullptr;
}

std::string hook_chc_format_last_proof(const ErasedEngineSlot& slot, bool use_cse) {
    const auto* solver = slot.as<chc::ChcSolver>();
    return solver ? solver->format_last_proof(use_cse) : std::string{};
}

// -------------------------------------------------------------------------
// Optimization Modulo Theories (OMT / MaxSMT) hooks
// -------------------------------------------------------------------------

void hook_opt_create(ErasedEngineSlot& slot, Theory& th) {
    if (!slot) {
        slot = ErasedEngineSlot::make<opt::OptContext>(th);
    }
}

void hook_opt_push(ErasedEngineSlot& slot) {
    if (auto* ctx = slot.as<opt::OptContext>()) ctx->push();
}

void hook_opt_pop(ErasedEngineSlot& slot, uint32_t levels) {
    if (auto* ctx = slot.as<opt::OptContext>()) ctx->pop(levels);
}

void hook_opt_add_hard(ErasedEngineSlot& slot, Term* f, Term* track_lit) {
    if (auto* ctx = slot.as<opt::OptContext>()) {
        if (track_lit) ctx->add_hard_tracked(f, track_lit);
        else ctx->add_hard(f);
    }
}

void hook_opt_add_soft(ErasedEngineSlot& slot,
                       Term* f,
                       const Rational& weight,
                       std::string_view id) {
    if (auto* ctx = slot.as<opt::OptContext>()) ctx->add_soft(f, weight, id);
}

unsigned hook_opt_add_objective(ErasedEngineSlot& slot, Term* term, bool is_max) {
    auto* ctx = slot.as<opt::OptContext>();
    return ctx ? ctx->add_objective(term, is_max) : 0u;
}

void hook_opt_set_initial_value(ErasedEngineSlot& slot, Term* var, Term* val) {
    if (auto* ctx = slot.as<opt::OptContext>()) ctx->set_initial_value(var, val);
}

unsigned hook_opt_num_objectives(const ErasedEngineSlot& slot) {
    const auto* ctx = slot.as<opt::OptContext>();
    return ctx ? ctx->num_objectives() : 0u;
}

std::string hook_opt_display_assignment(const ErasedEngineSlot& slot) {
    const auto* ctx = slot.as<opt::OptContext>();
    if (!ctx) return "(objectives\n)\n";
    std::ostringstream os;
    ctx->display_assignment(os);
    return os.str();
}

OptSolveResult hook_opt_optimize(ErasedEngineSlot& slot,
                                 Theory& th,
                                 const OptionMap& options,
                                 std::span<Term* const> assumptions) {
    OptSolveResult out;
    auto* ctx = slot.as<opt::OptContext>();
    if (!ctx) return out;
    opt::apply_option_map_to_opt(*ctx, options);
    auto& p = ctx->params();
    if (th.has_logic() && th.logic().name() != "ALL") {
        p.logic = th.logic().name();
    } else {
        p.logic.clear();
    }
    std::vector<Term*> as(assumptions.begin(), assumptions.end());
    out.status = ctx->optimize(as);
    if (out.status == LBool::SAT) {
        out.model_available = ctx->get_model().available;
    } else if (out.status == LBool::UNKNOWN) {
        out.model_available = ctx->get_model().available;
        out.reason_unknown = ctx->reason_unknown();
    }
    return out;
}

Term* hook_opt_evaluate_in_model(const ErasedEngineSlot& slot, Term* term) {
    const auto* ctx = slot.as<opt::OptContext>();
    return ctx ? ctx->evaluate_in_model(term) : nullptr;
}

std::string hook_opt_model_string(const ErasedEngineSlot& slot) {
    const auto* ctx = slot.as<opt::OptContext>();
    return ctx ? ctx->get_model().model_string : std::string{};
}

std::vector<ModelBuilder::FuncInterpData> hook_opt_model_func_interps(const ErasedEngineSlot& slot) {
    const auto* ctx = slot.as<opt::OptContext>();
    return ctx ? ctx->get_model().func_interps : std::vector<ModelBuilder::FuncInterpData>{};
}

std::vector<std::pair<Sort*, std::vector<Term*>>> hook_opt_model_sort_universes(
    const ErasedEngineSlot& slot) {
    const auto* ctx = slot.as<opt::OptContext>();
    return ctx ? ctx->get_model().sort_universes : std::vector<std::pair<Sort*, std::vector<Term*>>>{};
}

std::vector<ModelBuilder::DivZeroEntry> hook_opt_model_div_zero_interps(const ErasedEngineSlot& slot) {
    const auto* ctx = slot.as<opt::OptContext>();
    return ctx ? ctx->get_model().div_zero_interps : std::vector<ModelBuilder::DivZeroEntry>{};
}

std::vector<ModelBuilder::FpPartialEntry> hook_opt_model_fp_partial_interps(
    const ErasedEngineSlot& slot) {
    const auto* ctx = slot.as<opt::OptContext>();
    return ctx ? ctx->get_model().fp_partial_interps : std::vector<ModelBuilder::FpPartialEntry>{};
}

std::vector<Term*> hook_opt_get_unsat_core(const ErasedEngineSlot& slot) {
    const auto* ctx = slot.as<opt::OptContext>();
    return ctx ? ctx->get_unsat_core() : std::vector<Term*>{};
}

// -------------------------------------------------------------------------
// Induct hooks
// -------------------------------------------------------------------------

bool hook_induct_supports_unsat_cores() noexcept {
    return HasUsedAssertionIndices<induct::InductSolver>;
}

InductSolveResult hook_induct_solve(ErasedEngineSlot& slot,
                                    HelixSolver& solver,
                                    std::span<Term* const> assertions,
                                    std::span<const RecFunDef> rec_fun_defs,
                                    std::span<Term* const> rec_fun_axioms,
                                    TimeoutHandler* timeout,
                                    bool enable_proof_trace,
                                    bool collect_used_indices) {
    if (!slot) {
        slot = ErasedEngineSlot::make<induct::InductSolver>();
    }
    auto* ind = slot.as<induct::InductSolver>();
    configure_side_engine_proof_trace(*ind, enable_proof_trace);
    InductSolveResult out;
    out.status = ind->solve(solver, assertions, rec_fun_defs, rec_fun_axioms, timeout);
    if (out.status == LBool::UNSAT && collect_used_indices) {
        out.has_used_indices = extract_side_engine_used_indices(*ind, out.used_assertion_indices);
    }
    return out;
}

std::string hook_induct_format_tstp_proof(const ErasedEngineSlot& slot,
                                          std::string_view problem_name) {
    const auto* ind = slot.as<induct::InductSolver>();
    return ind ? format_side_engine_tstp_proof(*ind, problem_name) : std::string{};
}

// -------------------------------------------------------------------------
// FMB hooks
// -------------------------------------------------------------------------

LBool hook_fmb_solve(ErasedEngineSlot& slot,
                     Theory& th,
                     std::span<Term* const> assertions,
                     TimeoutHandler* timeout) {
    if (!slot) {
        slot = ErasedEngineSlot::make<fmb::FmbSolver>();
    }
    return slot.as<fmb::FmbSolver>()->solve(th, assertions, timeout);
}

bool hook_fmb_check_assertions(const ErasedEngineSlot& slot,
                               Theory& th,
                               std::span<Term* const> assertions,
                               std::string& out_error) {
    const auto* fmb = slot.as<fmb::FmbSolver>();
    return fmb ? fmb->check_assertions(th, assertions, out_error) : true;
}

Term* hook_fmb_evaluate(const ErasedEngineSlot& slot, Theory& th, Term* term) {
    const auto* fmb = slot.as<fmb::FmbSolver>();
    return fmb ? fmb->evaluate(th, term) : nullptr;
}

std::string hook_fmb_format_model(const ErasedEngineSlot& slot, Theory& th) {
    const auto* fmb = slot.as<fmb::FmbSolver>();
    return fmb ? fmb->format_model(th) : std::string{};
}

std::vector<ModelBuilder::FuncInterpData> hook_fmb_get_model_func_interps(
    const ErasedEngineSlot& slot,
    Theory& th) {
    const auto* fmb = slot.as<fmb::FmbSolver>();
    return fmb ? fmb->get_model_func_interps(th) : std::vector<ModelBuilder::FuncInterpData>{};
}

std::vector<std::pair<Sort*, std::vector<Term*>>> hook_fmb_get_model_sort_universes(
    const ErasedEngineSlot& slot) {
    const auto* fmb = slot.as<fmb::FmbSolver>();
    return fmb ? fmb->get_model_sort_universes() : std::vector<std::pair<Sort*, std::vector<Term*>>>{};
}

// -------------------------------------------------------------------------
// FO Superposition hooks
// -------------------------------------------------------------------------

bool hook_fo_supports_unsat_cores() noexcept {
    return HasUsedAssertionIndices<fo::FoSolver>;
}

FoSolveResult hook_fo_solve(ErasedEngineSlot& slot,
                            Theory& th,
                            std::span<Term* const> assertions,
                            bool enable_sine,
                            TimeoutHandler* timeout,
                            bool enable_proof_trace,
                            bool allow_sat,
                            bool collect_used_indices) {
    if (!slot) {
        slot = ErasedEngineSlot::make<fo::FoSolver>();
    }
    auto* fo = slot.as<fo::FoSolver>();
    configure_side_engine_proof_trace(*fo, enable_proof_trace);
    configure_fo_allow_sat(fo->config(), allow_sat);
    FoSolveResult out;
    out.status = fo->solve(th, assertions, enable_sine, timeout);
    if (out.status == LBool::UNSAT && collect_used_indices) {
        out.has_used_indices = extract_side_engine_used_indices(*fo, out.used_assertion_indices);
    }
    return out;
}

std::string hook_fo_format_tstp_proof(const ErasedEngineSlot& slot,
                                      std::string_view problem_name) {
    const auto* fo = slot.as<fo::FoSolver>();
    return fo ? format_side_engine_tstp_proof(*fo, problem_name) : std::string{};
}

// -------------------------------------------------------------------------
// SyGuS / Abduct / FindSynth / SyGuS-Inference hooks
// -------------------------------------------------------------------------

void hook_sygus_ensure(ErasedEngineSlot& slot,
                       Theory& th,
                       OptionMap& options,
                       TimeoutHandler* timeout,
                       uint32_t stack_level) {
    if (!slot) {
        slot = ErasedEngineSlot::make<sygus::SygusSolver>(th, options, timeout);
        if (stack_level > 0) {
            slot.as<sygus::SygusSolver>()->push(stack_level);
        }
    }
}

bool hook_sygus_has_synth_funs(const ErasedEngineSlot& slot) {
    const auto* sy = slot.as<sygus::SygusSolver>();
    return sy && sy->has_synth_funs();
}

void hook_sygus_push(ErasedEngineSlot& slot, uint32_t levels) {
    if (auto* sy = slot.as<sygus::SygusSolver>()) sy->push(levels);
}

void hook_sygus_pop(ErasedEngineSlot& slot, uint32_t levels) {
    if (auto* sy = slot.as<sygus::SygusSolver>()) sy->pop(levels);
}

void hook_sygus_reset(ErasedEngineSlot& slot) {
    if (auto* sy = slot.as<sygus::SygusSolver>()) sy->reset();
}

void hook_sygus_synth_fun(ErasedEngineSlot& slot,
                          std::string_view name,
                          std::span<TermVariable* const> params,
                          Sort* ret_sort,
                          const sygus::SygusGrammar* grammar) {
    slot.as<sygus::SygusSolver>()->synth_fun(name, params, ret_sort, grammar);
}

void hook_sygus_synth_inv(ErasedEngineSlot& slot,
                          std::string_view name,
                          std::span<TermVariable* const> params,
                          const sygus::SygusGrammar* grammar) {
    slot.as<sygus::SygusSolver>()->synth_inv(name, params, grammar);
}

void hook_sygus_declare_var(ErasedEngineSlot& slot, TermVariable* var) {
    slot.as<sygus::SygusSolver>()->declare_sygus_var(var);
}

void hook_sygus_add_constraint(ErasedEngineSlot& slot, Term* constraint) {
    slot.as<sygus::SygusSolver>()->add_constraint(constraint);
}

void hook_sygus_add_assume(ErasedEngineSlot& slot, Term* assumption) {
    slot.as<sygus::SygusSolver>()->add_assume(assumption);
}

void hook_sygus_add_inv_constraint(ErasedEngineSlot& slot,
                                   FunctionSymbol* inv_fn,
                                   FunctionSymbol* pre_fn,
                                   FunctionSymbol* trans_fn,
                                   FunctionSymbol* post_fn) {
    slot.as<sygus::SygusSolver>()->add_inv_constraint(inv_fn, pre_fn, trans_fn, post_fn);
}

bool hook_sygus_set_feature(ErasedEngineSlot& slot, std::string_view feature, bool enabled) {
    return slot.as<sygus::SygusSolver>()->set_feature(feature, enabled);
}

SynthResult hook_sygus_check_synth(ErasedEngineSlot& slot,
                                   TimeoutHandler* timeout,
                                   std::span<Term* const> rec_fun_axioms,
                                   bool next) {
    auto* sy = slot.as<sygus::SygusSolver>();
    sy->set_timeout_handler(timeout);
    sy->set_rec_fun_axioms(rec_fun_axioms);
    return next ? sy->check_synth_next() : sy->check_synth();
}

AbductResult hook_abduct_get(ErasedEngineSlot& slot,
                             Theory& th,
                             const OptionMap& options,
                             bool filter_sol_explicit,
                             bool grammar_use_disj_explicit,
                             TimeoutHandler* timeout,
                             std::string_view name,
                             std::span<Term* const> assertions,
                             Term* goal,
                             const sygus::SygusGrammar* grammar) {
    sygus::SygusAbductOptions aopts;
    aopts.filter_mode = (filter_sol_explicit ||
                         options.sygus_filter_sol() != SygusFilterSolMode::NONE)
                            ? options.sygus_filter_sol()
                            : SygusFilterSolMode::STRONG;
    aopts.use_disj = grammar_use_disj_explicit ? options.sygus_grammar_use_disj() : false;
    aopts.check_abducts = options.check_abducts();
    aopts.add_const_grammar = options.sygus_add_const_grammar();
    aopts.min_grammar = options.sygus_min_grammar();
    aopts.rewriter_level = map_sygus_rewriter_mode(options.sygus_rewriter());
    aopts.max_size = options.sygus_max_size() > 0
                         ? static_cast<uint32_t>(options.sygus_max_size())
                         : 0u;
    aopts.timeout = timeout;

    slot = ErasedEngineSlot::make<sygus::SygusAbductSolver>(th, std::move(aopts));
    return slot.as<sygus::SygusAbductSolver>()->get_abduct(name, assertions, goal, grammar);
}

AbductResult hook_abduct_get_next(ErasedEngineSlot& slot) {
    auto* ab = slot.as<sygus::SygusAbductSolver>();
    return ab ? ab->get_abduct_next() : AbductResult{LBool::UNSAT, "", nullptr};
}

bool hook_find_synth_valid_target(std::string_view target) {
    sygus::FindSynthTarget ft = sygus::FindSynthTarget::ENUM;
    return sygus::parse_find_synth_target(target, ft);
}

Term* hook_find_synth_run(ErasedEngineSlot& slot,
                          Theory& th,
                          const OptionMap& options,
                          TimeoutHandler* timeout,
                          std::string_view target,
                          const sygus::SygusGrammar* grammar,
                          std::span<Term* const> assertions) {
    sygus::FindSynthTarget ft = sygus::FindSynthTarget::ENUM;
    if (!sygus::parse_find_synth_target(target, ft)) {
        throw SMTLIBException("Invalid find-synth target: " + std::string(target));
    }
    sygus::FindSynthOptions fopts;
    if (options.random_seed() != 0) {
        fopts.seed = static_cast<uint64_t>(options.random_seed());
    }
    fopts.max_size = options.sygus_max_size() > 0
                         ? static_cast<uint32_t>(options.sygus_max_size())
                         : 0u;
    fopts.rewriter_level = map_sygus_rewriter_mode(options.sygus_rewriter());
    fopts.timeout = timeout;

    slot = ErasedEngineSlot::make<sygus::FindSynthSolver>(th, std::move(fopts));
    return slot.as<sygus::FindSynthSolver>()->find_synth(ft, grammar, assertions);
}

Term* hook_find_synth_next(ErasedEngineSlot& slot) {
    auto* fs = slot.as<sygus::FindSynthSolver>();
    return fs ? fs->find_synth_next() : nullptr;
}

bool hook_sygus_inf_try(Theory& th,
                        const OptionMap& options,
                        TimeoutHandler* timeout,
                        std::span<Term* const> all_assertions,
                        std::span<Term* const> rec_fun_axioms,
                        int64_t budget_ms,
                        std::vector<SygusInfModelEntry>& out_entries) {
    sygus::SygusInferenceOptions iopts;
    iopts.mode = options.sygus_inference();
    iopts.timeout_ms = budget_ms;
    iopts.rewrite_level = map_sygus_rewriter_mode(options.sygus_rewriter());
    iopts.sat_solver = options.sat_solver();
    iopts.timeout = timeout;

    sygus::SygusInferenceSolver inf_solver(th, std::move(iopts));
    if (!inf_solver.is_applicable(all_assertions)) {
        return false;
    }

    sygus::SygusInferenceResult res = inf_solver.infer(all_assertions, rec_fun_axioms);
    if (res.status != LBool::SAT || res.functions.size() != res.solutions.size()) {
        return false;
    }

    out_entries.clear();
    out_entries.reserve(res.functions.size());
    for (size_t i = 0; i < res.functions.size(); ++i) {
        out_entries.push_back(SygusInfModelEntry{res.functions[i], std::move(res.solutions[i])});
    }
    return true;
}

Term* hook_sygus_inf_eval(HelixSolver& solver,
                          Theory& th,
                          std::span<const SygusInfModelEntry> entries,
                          Term* term) {
    if (!term) return nullptr;
    Term* norm = formula_unlet(term);
    if (th.has_defined_funs()) {
        norm = expand_definitions(th, norm);
    }

    std::unordered_map<FunctionSymbol*, std::pair<std::vector<TermVariable*>, Term*>> defs;
    defs.reserve(entries.size() * 2 + 8);
    for (const auto& entry : entries) {
        if (entry.fn && entry.solution.body) {
            defs.emplace(entry.fn, std::make_pair(entry.solution.params, entry.solution.body));
        }
    }
    for (FunctionSymbol* fn : th.all_declared_funs_order()) {
        if (!fn || !fn->is_uninterpreted() || fn->is_defined() ||
            fn->is_constructor() || fn->is_selector() || fn->is_tester() ||
            defs.count(fn)) {
            continue;
        }
        std::vector<TermVariable*> dummy_params;
        dummy_params.reserve(fn->num_params());
        for (size_t i = 0; i < fn->num_params(); ++i) {
            dummy_params.push_back(th.create_term_variable(
                "__inf_u_" + std::to_string(i), fn->param_sorts()[i]));
        }
        Term* def_val = sygus::default_term_value_for_sort(th, fn->return_sort());
        if (def_val) {
            defs.emplace(fn, std::make_pair(std::move(dummy_params), def_val));
        }
    }

    Term* substituted = sygus::substitute_synth_funs(th, norm, defs);

    sygus::SygusEvaluator ev(th);
    sygus::ConcreteValue cv = ev.eval_ground(substituted);
    if (cv.is_valid()) {
        if (Term* val = ev.to_term(cv, substituted->sort())) {
            return val;
        }
    }

    sygus::SygusRewriter rw(th, sygus::RewriteLevel::EXTENDED);
    Term* simp = rw.rewrite(substituted);
    return simp ? solver.simplify(simp) : substituted;
}

std::string hook_sygus_inf_format_model(const Theory& th,
                                        const OptionMap& options,
                                        std::span<const SygusInfModelEntry> entries) {
    std::ostringstream os;
    os << "(\n";
    std::unordered_set<const FunctionSymbol*> emitted;
    for (const auto& entry : entries) {
        if (!entry.fn) continue;
        emitted.insert(entry.fn);
        const auto& sol = entry.solution;
        os << "  (define-fun " << print_term::quote_identifier(entry.fn->name()) << " (";
        for (size_t i = 0; i < sol.params.size(); ++i) {
            if (i > 0) os << " ";
            os << "(" << print_term::quote_identifier(sol.params[i]->name()) << " "
               << sol.params[i]->sort()->to_string() << ")";
        }
        os << ") "
           << (sol.ret_sort ? sol.ret_sort->to_string() : entry.fn->return_sort()->to_string())
           << " "
           << (sol.body ? print_term::format_term(sol.body, options.print_terms_cse()) : "true")
           << ")\n";
    }
    for (FunctionSymbol* fn : th.all_declared_funs_order()) {
        if (!fn || !fn->is_uninterpreted() || fn->is_defined() ||
            fn->is_constructor() || fn->is_selector() || fn->is_tester() ||
            emitted.count(fn)) {
            continue;
        }
        Term* def_val = sygus::default_term_value_for_sort(
            const_cast<Theory&>(th), fn->return_sort());
        if (!def_val) continue;
        os << "  (define-fun " << print_term::quote_identifier(fn->name()) << " (";
        for (size_t i = 0; i < fn->num_params(); ++i) {
            if (i > 0) os << " ";
            os << "(x!" << i << " " << fn->param_sorts()[i]->to_string() << ")";
        }
        os << ") " << fn->return_sort()->to_string() << " "
           << print_term::format_term(def_val, false) << ")\n";
    }
    os << ")";
    return os.str();
}

// -------------------------------------------------------------------------
// Cross-peer hooks (helix_induct <-> helix_fo)
// -------------------------------------------------------------------------

LBool hook_run_fo_unsat_fallback(Theory& th,
                                 std::span<Term* const> assertions,
                                 TimeoutHandler* timeout,
                                 uint64_t max_given_clauses,
                                 uint64_t max_generated_clauses,
                                 bool enable_sine,
                                 bool enable_inproc_induct) {
    fo::FoConfig fcfg;
    fcfg.max_given_clauses = max_given_clauses;
    fcfg.max_generated_clauses = max_generated_clauses;
    fcfg.enable_inproc_induct = enable_inproc_induct;
    fo::FoSolver fo_solver(fcfg);
    return fo_solver.solve(th, assertions, enable_sine, timeout);
}

InprocInductResult hook_run_inproc_induct(HelixSolver& ind_hs,
                                          std::span<Term* const> assertions,
                                          const InprocInductRequest& req,
                                          TimeoutHandler* timeout) {
    induct::InductConfig icfg;
    icfg.subgoal_timeout_ms = req.subgoal_timeout_ms;
    icfg.deep_subgoal_timeout_ms = req.deep_subgoal_timeout_ms;
    icfg.max_depth = req.max_depth;
    icfg.max_candidates = req.max_candidates;
    icfg.max_subgoal_calls = req.max_subgoal_calls;
    icfg.enable_quickcheck = req.enable_quickcheck;

    induct::InductSolver ind_solver(icfg);
    InprocInductResult out;
    out.status = ind_solver.solve(ind_hs, assertions, {}, {}, timeout);
    out.used_assertion_indices = ind_solver.used_assertion_indices();
    out.proved_lemmas = ind_solver.proved_lemmas();
    return out;
}

std::once_flag g_side_engine_register_once;

struct SideEngineAutoRegistrar {
    SideEngineAutoRegistrar() { register_all_side_engines(); }
};

SideEngineAutoRegistrar g_side_engine_auto_registrar;

} // namespace

void register_all_side_engines() {
    std::call_once(g_side_engine_register_once, []() {
        SideEngineHooks& h = side_engine_hooks();

        // Exists-Forall & QSAT
        h.ef_can_handle = &hook_ef_can_handle;
        h.ef_solve = &hook_ef_solve;
        h.ef_reset = &hook_ef_reset;
        h.ef_check_assertions = &hook_ef_check_assertions;
        h.ef_evaluate = &hook_ef_evaluate;
        h.ef_format_model = &hook_ef_format_model;

        h.qsat_can_handle = &hook_qsat_can_handle;
        h.qsat_solve = &hook_qsat_solve;
        h.qsat_reset = &hook_qsat_reset;
        h.qsat_evaluate = &hook_qsat_evaluate;
        h.qsat_format_model = &hook_qsat_format_model;

        // CHC
        h.chc_solve = &hook_chc_solve;
        h.chc_format_last_model = &hook_chc_format_last_model;
        h.chc_get_last_proof = &hook_chc_get_last_proof;
        h.chc_format_last_proof = &hook_chc_format_last_proof;

        // Opt
        h.opt_create = &hook_opt_create;
        h.opt_push = &hook_opt_push;
        h.opt_pop = &hook_opt_pop;
        h.opt_add_hard = &hook_opt_add_hard;
        h.opt_add_soft = &hook_opt_add_soft;
        h.opt_add_objective = &hook_opt_add_objective;
        h.opt_set_initial_value = &hook_opt_set_initial_value;
        h.opt_num_objectives = &hook_opt_num_objectives;
        h.opt_display_assignment = &hook_opt_display_assignment;
        h.opt_optimize = &hook_opt_optimize;
        h.opt_evaluate_in_model = &hook_opt_evaluate_in_model;
        h.opt_model_string = &hook_opt_model_string;
        h.opt_model_func_interps = &hook_opt_model_func_interps;
        h.opt_model_sort_universes = &hook_opt_model_sort_universes;
        h.opt_model_div_zero_interps = &hook_opt_model_div_zero_interps;
        h.opt_model_fp_partial_interps = &hook_opt_model_fp_partial_interps;
        h.opt_get_unsat_core = &hook_opt_get_unsat_core;

        // Induct
        h.induct_supports_unsat_cores = &hook_induct_supports_unsat_cores;
        h.induct_solve = &hook_induct_solve;
        h.induct_format_tstp_proof = &hook_induct_format_tstp_proof;

        // FMB
        h.fmb_solve = &hook_fmb_solve;
        h.fmb_check_assertions = &hook_fmb_check_assertions;
        h.fmb_evaluate = &hook_fmb_evaluate;
        h.fmb_format_model = &hook_fmb_format_model;
        h.fmb_get_model_func_interps = &hook_fmb_get_model_func_interps;
        h.fmb_get_model_sort_universes = &hook_fmb_get_model_sort_universes;

        // FO
        h.fo_supports_unsat_cores = &hook_fo_supports_unsat_cores;
        h.fo_solve = &hook_fo_solve;
        h.fo_format_tstp_proof = &hook_fo_format_tstp_proof;

        // SyGuS / Abduct / FindSynth / SyGuS-Inference
        h.sygus_ensure = &hook_sygus_ensure;
        h.sygus_has_synth_funs = &hook_sygus_has_synth_funs;
        h.sygus_push = &hook_sygus_push;
        h.sygus_pop = &hook_sygus_pop;
        h.sygus_reset = &hook_sygus_reset;
        h.sygus_synth_fun = &hook_sygus_synth_fun;
        h.sygus_synth_inv = &hook_sygus_synth_inv;
        h.sygus_declare_var = &hook_sygus_declare_var;
        h.sygus_add_constraint = &hook_sygus_add_constraint;
        h.sygus_add_assume = &hook_sygus_add_assume;
        h.sygus_add_inv_constraint = &hook_sygus_add_inv_constraint;
        h.sygus_set_feature = &hook_sygus_set_feature;
        h.sygus_check_synth = &hook_sygus_check_synth;

        h.abduct_get = &hook_abduct_get;
        h.abduct_get_next = &hook_abduct_get_next;

        h.find_synth_valid_target = &hook_find_synth_valid_target;
        h.find_synth_run = &hook_find_synth_run;
        h.find_synth_next = &hook_find_synth_next;

        h.sygus_inf_try = &hook_sygus_inf_try;
        h.sygus_inf_eval = &hook_sygus_inf_eval;
        h.sygus_inf_format_model = &hook_sygus_inf_format_model;

        // Cross-peer hooks (induct <-> fo)
        h.run_fo_unsat_fallback = &hook_run_fo_unsat_fallback;
        h.run_inproc_induct = &hook_run_inproc_induct;
    });
}

} // namespace helix
