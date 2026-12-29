#include "tptp/tptp_driver.hpp"

#include "logic/smtlib_constants.hpp"
#include "tptp/tptp_internal.hpp"
#include "tptp/tptp_output.hpp"
#include "tptp/tptp_tf1.hpp"
#include "tptp/tptp_translate.hpp"

#include <algorithm>
#include <chrono>
#include <iostream>
#include <limits>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::tptp {

const char* szs_status_to_string(SzsStatus status) noexcept {
    switch (status) {
        case SzsStatus::Theorem:            return "Theorem";
        case SzsStatus::CounterSatisfiable: return "CounterSatisfiable";
        case SzsStatus::Unsatisfiable:      return "Unsatisfiable";
        case SzsStatus::Satisfiable:        return "Satisfiable";
        case SzsStatus::GaveUp:             return "GaveUp";
        case SzsStatus::Error:              return "Error";
    }
    return "GaveUp";
}

SzsStatus lbool_to_szs(LBool res, bool has_conjecture) noexcept {
    switch (res) {
        case LBool::UNSAT:
            return has_conjecture ? SzsStatus::Theorem : SzsStatus::Unsatisfiable;
        case LBool::SAT:
            return has_conjecture ? SzsStatus::CounterSatisfiable : SzsStatus::Satisfiable;
        case LBool::UNKNOWN:
            return SzsStatus::GaveUp;
    }
    return SzsStatus::GaveUp;
}


namespace detail {

namespace {

bool is_numeric_literal_ast(const TptpTerm& t) noexcept {
    if (t.kind == TptpTerm::Kind::IntLit ||
        t.kind == TptpTerm::Kind::RatLit ||
        t.kind == TptpTerm::Kind::RealLit) {
        return true;
    }
    if (t.kind == TptpTerm::Kind::App && t.is_defined && t.name == "$uminus" && t.args.size() == 1) {
        return is_numeric_literal_ast(*t.args[0]);
    }
    return false;
}

void note_sort_name(std::string_view s, ProblemProfile& prof) {
    if (s == "$int") prof.has_int = true;
    else if (s == "$real" || s == "$rat") prof.has_real = true;
}

void scan_formula_profile(const TptpFormula& f, TptpLang lang, ProblemProfile& prof);

void scan_term_profile(const TptpTerm& t, TptpLang lang, ProblemProfile& prof) {
    switch (t.kind) {
        case TptpTerm::Kind::Var:
            if (lang == TptpLang::CNF) prof.has_quant = true;
            return;
        case TptpTerm::Kind::DistinctObj:
            return;
        case TptpTerm::Kind::IntLit:
            if (lang == TptpLang::TFF) prof.has_int = true;
            return;
        case TptpTerm::Kind::RatLit:
        case TptpTerm::Kind::RealLit:
            if (lang == TptpLang::TFF) prof.has_real = true;
            return;
        case TptpTerm::Kind::Ite:
            if (t.ite_cond) scan_formula_profile(*t.ite_cond, lang, prof);
            for (const auto& a : t.args) scan_term_profile(*a, lang, prof);
            return;
        case TptpTerm::Kind::Let:
            for (const auto& b : t.let_bindings) {
                for (const auto& s : b.type.arg_sorts) note_sort_name(s, prof);
                note_sort_name(b.type.ret_sort, prof);
                if (b.term_def) scan_term_profile(*b.term_def, lang, prof);
                if (b.form_def) scan_formula_profile(*b.form_def, lang, prof);
            }
            for (const auto& a : t.args) scan_term_profile(*a, lang, prof);
            return;
        case TptpTerm::Kind::App:
            if (t.is_defined) {
                if (t.name == "$quotient_e" || t.name == "$remainder_e" ||
                    t.name == "$quotient_f" || t.name == "$remainder_f" ||
                    t.name == "$quotient_t" || t.name == "$remainder_t") {
                    prof.has_int = true;
                    if (t.args.size() != 2 || !is_numeric_literal_ast(*t.args[1])) {
                        prof.has_nonlinear = true;
                    }
                    // Floor/truncated quotients multiply quotient by divisor, which is nonlinear if divisor is non-const.
                } else if (t.name == "$quotient") {
                    prof.has_real = true;
                    if (t.args.size() != 2 || !is_numeric_literal_ast(*t.args[1])) {
                        prof.has_nonlinear = true;
                    }
                } else if (t.name == "$product") {
                    if (t.args.size() == 2 &&
                        !is_numeric_literal_ast(*t.args[0]) &&
                        !is_numeric_literal_ast(*t.args[1])) {
                        prof.has_nonlinear = true;
                    }
                } else if (t.name == "$to_int" || t.name == "$to_real" || t.name == "$to_rat" ||
                           t.name == "$floor" || t.name == "$ceiling" ||
                           t.name == "$truncate" || t.name == "$round") {
                    prof.has_int = true;
                    prof.has_real = true;
                }
            }
            for (const auto& a : t.args) scan_term_profile(*a, lang, prof);
            return;
    }
}

void scan_formula_profile(const TptpFormula& f, TptpLang lang, ProblemProfile& prof) {
    switch (f.kind) {
        case TptpFormula::Kind::True:
        case TptpFormula::Kind::False:
        case TptpFormula::Kind::BoolVar:
            return;
        case TptpFormula::Kind::Pred:
            if (f.is_defined_pred) {
                if (f.pred_name == "$is_int" || f.pred_name == "$is_rat") {
                    prof.has_int = true;
                    prof.has_real = true;
                }
            }
            for (const auto& a : f.term_args) scan_term_profile(*a, lang, prof);
            return;
        case TptpFormula::Kind::Eq:
        case TptpFormula::Kind::Neq:
            for (const auto& a : f.term_args) scan_term_profile(*a, lang, prof);
            return;
        case TptpFormula::Kind::Forall:
        case TptpFormula::Kind::Exists:
            prof.has_quant = true;
            for (const auto& bv : f.bound_vars) {
                note_sort_name(bv.sort_name, prof);
            }
            for (const auto& s : f.sub) scan_formula_profile(*s, lang, prof);
            return;
        case TptpFormula::Kind::Not:
        case TptpFormula::Kind::And:
        case TptpFormula::Kind::Or:
        case TptpFormula::Kind::Implies:
        case TptpFormula::Kind::ReverseImplies:
        case TptpFormula::Kind::Iff:
        case TptpFormula::Kind::Xor:
        case TptpFormula::Kind::Nand:
        case TptpFormula::Kind::Nor:
        case TptpFormula::Kind::Ite:
            for (const auto& s : f.sub) scan_formula_profile(*s, lang, prof);
            return;
        case TptpFormula::Kind::Let:
            for (const auto& b : f.let_bindings) {
                for (const auto& s : b.type.arg_sorts) note_sort_name(s, prof);
                note_sort_name(b.type.ret_sort, prof);
                if (b.term_def) scan_term_profile(*b.term_def, lang, prof);
                if (b.form_def) scan_formula_profile(*b.form_def, lang, prof);
            }
            for (const auto& s : f.sub) scan_formula_profile(*s, lang, prof);
            return;
    }
}


} // namespace

ProblemProfile analyze_problem(const TptpProblem& problem) {
    ProblemProfile prof;
    for (const auto& item : problem.items) {
        if (item.lang == TptpLang::TFF) {
            prof.has_tff = true;
        }
        if (!item.subrole.empty()) {
            prof.has_unmodeled_subrole = true;
        }
        if (item.role == TptpRole::Type) {
            ++prof.num_type_decls;
            if (!item.type_decl) continue;
            const auto& td = *item.type_decl;
            if (td.type.has_higher_order_type) {
                throw TptpGaveUpError("Higher-order / higher-rank TFF types are not supported");
            }
            if (td.type.is_tType) {
                if (td.symbol_name == "$i" || td.symbol_name == "$o" ||
                    td.symbol_name == "$int" || td.symbol_name == "$real" ||
                    td.symbol_name == "$rat" || td.symbol_name == "$tType") {
                    throw TptpTranslationError("Cannot redeclare built-in sort '" + td.symbol_name + "'");
                }
                if (prof.user_sort_set.insert(td.symbol_name).second) {
                    prof.user_sorts.push_back(td.symbol_name);
                }
            } else {
                auto it = prof.explicit_types.find(td.symbol_name);
                if (it != prof.explicit_types.end()) {
                    if (it->second.arg_sorts != td.type.arg_sorts ||
                        it->second.ret_sort != td.type.ret_sort) {
                        throw TptpTranslationError("Conflicting type declarations for symbol '" +
                                                   td.symbol_name + "'");
                    }
                } else {
                    prof.explicit_types.emplace(td.symbol_name, td.type);
                    prof.fun_type_decls.push_back(&td);
                }
                for (const auto& s : td.type.arg_sorts) note_sort_name(s, prof);
                note_sort_name(td.type.ret_sort, prof);
            }
        } else {
            ++prof.num_formulas;
            if (item.role == TptpRole::Conjecture) {
                prof.has_conjecture = true;
            }
            if (item.formula) {
                scan_formula_profile(*item.formula, item.lang, prof);
            }
        }
    }
    return prof;
}

std::string choose_logic_name(const ProblemProfile& prof) {
    const std::string pfx = prof.has_quant ? "" : "QF_";
    if (!prof.has_int && !prof.has_real) {
        return pfx + "UF";
    }
    if (prof.has_int && !prof.has_real) {
        return pfx + (prof.has_nonlinear ? "UFNIA" : "UFLIA");
    }
    if (!prof.has_int && prof.has_real) {
        return pfx + (prof.has_nonlinear ? "UFNRA" : "UFLRA");
    }
    return pfx + (prof.has_nonlinear ? "UFNIRA" : "UFLIRA");
}


} // namespace detail

namespace {

std::string side_mode_to_string(SideEngineMode m) {
    switch (m) {
        case SideEngineMode::OFF:  return "off";
        case SideEngineMode::TRY:  return "try";
        case SideEngineMode::ONLY: return "only";
    }
    return "off";
}

} // namespace


using detail::ProblemProfile;
using detail::Tf1MonoResult;
using detail::Tf1Monomorphizer;
using detail::TptpGaveUpError;
using detail::TptpTranslateOutput;
using detail::analyze_problem;
using detail::emit_szs_finite_model;
using detail::emit_szs_proof;
using detail::format_szs_source_name;
using detail::problem_uses_tf1;
using detail::translate_and_assert_tptp;

TptpDriver::TptpDriver(HelixSolver& solver,
                       OptionMap& options,
                       std::ostream& out,
                       TptpDriverConfig cfg)
    : solver_(solver), options_(options), out_(out), cfg_(std::move(cfg)) {}

LBool TptpDriver::run_pure_fo_strategy(size_t num_formulas, bool unsat_only) {
    const int64_t orig_timeout_ms = options_.timeout_ms();
    const SideEngineMode orig_fo = options_.fo_sup_mode();
    const SideEngineMode orig_fmb = options_.fmb_mode();
    const bool orig_sine = options_.fo_sine();

    struct OptionRestoreGuard {
        HelixSolver& solver;
        int64_t timeout_ms;
        SideEngineMode fo_mode;
        SideEngineMode fmb_mode;
        bool fo_sine;
        ~OptionRestoreGuard() {
            solver.set_option(smtlib::TIMEOUT, timeout_ms);
            solver.set_option(smtlib::FO_SUP_MODE, side_mode_to_string(fo_mode));
            solver.set_option(smtlib::FMB_MODE, side_mode_to_string(fmb_mode));
            solver.set_option(smtlib::FO_SINE, fo_sine);
        }
    } restore_guard{solver_, orig_timeout_ms, orig_fo, orig_fmb, orig_sine};

    const auto start = std::chrono::steady_clock::now();
    const auto deadline = start + std::chrono::milliseconds(orig_timeout_ms);

    auto remaining_ms = [&]() -> int64_t {
        if (orig_timeout_ms <= 0) return -1;
        auto now = std::chrono::steady_clock::now();
        if (now >= deadline) return 0;
        return std::chrono::duration_cast<std::chrono::milliseconds>(deadline - now).count();
    };

    auto run_slice = [&](const char* fo_str, const char* fmb_str, bool sine, int64_t slice_ms) -> LBool {
        if (solver_.is_cancelled()) return LBool::UNKNOWN;
        int64_t eff_ms = slice_ms;
        if (orig_timeout_ms > 0) {
            int64_t rem = remaining_ms();
            if (rem <= 0) return LBool::UNKNOWN;
            eff_ms = (slice_ms <= 0) ? rem : std::min(slice_ms, rem);
            if (eff_ms <= 0) eff_ms = 1;
        }
        solver_.set_option(smtlib::FO_SUP_MODE, std::string(fo_str));
        solver_.set_option(smtlib::FMB_MODE, std::string(fmb_str));
        solver_.set_option(smtlib::FO_SINE, sine);
        solver_.set_option(smtlib::TIMEOUT, eff_ms);
        return solver_.check_sat();
    };

    const bool prefer_sine = (num_formulas >= 80);

    // Reserve a guaranteed core CDCL(T) budget for Stage 5 whenever timeout >= 300ms
    // so FO/FMB deep stages never starve core E-matching / instantiation (e.g. NUM443+4.p).
    // At 1500ms: reserves 550ms (+ 140ms quick core sprint in Stage 2.5 = 690ms cumulative).
    // At >= 2200ms: reserves >= 25% of total timeout.
    const int64_t core_reserve_ms =
        (orig_timeout_ms >= 300)
            ? std::max<int64_t>(orig_timeout_ms / 4,
                                std::min<int64_t>(550, (orig_timeout_ms * 37) / 100))
            : 0;

    auto avail_before_core = [&]() -> int64_t {
        if (orig_timeout_ms <= 0) return -1;
        int64_t rem = remaining_ms();
        return (rem > core_reserve_ms) ? (rem - core_reserve_ms) : 0;
    };

    // Stage 1: Quick Superposition + AVATAR sprint (solves most Theorems, CNF refutations,
    // and complete-saturation pure-FO SATs in <50ms).
    const int64_t quick_fo_ms = (orig_timeout_ms > 0)
                                    ? std::min<int64_t>(200, std::max<int64_t>(50, orig_timeout_ms / 7))
                                    : 250;
    LBool res = run_slice("only", "off", prefer_sine, quick_fo_ms);
    if (res != LBool::UNKNOWN || solver_.is_cancelled()) return res;

    // Stage 2: Quick Finite Model Builder sprint (skipped in unsat_only mode where SAT -> GaveUp).
    const int64_t quick_fmb_ms = (orig_timeout_ms > 0)
                                     ? std::min<int64_t>(160, std::max<int64_t>(40, orig_timeout_ms / 9))
                                     : 250;
    if (!unsat_only) {
        res = run_slice("off", "only", false, quick_fmb_ms);
        if (res != LBool::UNKNOWN || solver_.is_cancelled()) return res;
    }

    // Stage 2.5: Quick Core CDCL(T) sprint (solves fast E-matching theorems like SET/SWV/PUZ
    // in ~10-40ms and starts incremental CDCL(T) progress that Stage 5 resumes seamlessly).
    if (orig_timeout_ms <= 0 || remaining_ms() > core_reserve_ms + 30) {
        const int64_t quick_core_ms = (orig_timeout_ms > 0)
                                          ? std::min<int64_t>(140, std::max<int64_t>(30, orig_timeout_ms / 11))
                                          : 200;
        res = run_slice("off", "off", false, quick_core_ms);
        if (res != LBool::UNKNOWN || solver_.is_cancelled()) return res;
    }

    // Stage 3: Deeper Superposition (strictly bounded by `avail_before_core()` so Stage 5
    // always retains `core_reserve_ms`, and never repeating a shorter prefix of Stage 1).
    {
        int64_t avail = avail_before_core();
        if (orig_timeout_ms <= 0 || avail > 50) {
            int64_t deep_fo_ms = 3500;
            if (orig_timeout_ms > 0) {
                const bool has_sine_followup = !prefer_sine && num_formulas >= 25;
                deep_fo_ms = has_sine_followup ? std::max<int64_t>(100, (avail * 7) / 10)
                                               : std::max<int64_t>(100, (avail * 3) / 4);
                deep_fo_ms = std::min(deep_fo_ms, avail);
            }
            if (orig_timeout_ms <= 0 || prefer_sine || deep_fo_ms >= quick_fo_ms + 80) {
                res = run_slice("only", "off", false, deep_fo_ms);
                if (res != LBool::UNKNOWN || solver_.is_cancelled()) return res;
            }
        }
    }
    if (!prefer_sine && num_formulas >= 25) {
        int64_t avail = avail_before_core();
        if (orig_timeout_ms <= 0 || avail > 60) {
            const int64_t sine_fo_ms = (orig_timeout_ms > 0)
                                           ? std::min<int64_t>(1000, avail)
                                           : 1000;
            res = run_slice("only", "off", true, sine_fo_ms);
            if (res != LBool::UNKNOWN || solver_.is_cancelled()) return res;
        }
    }

    // Stage 4: Deeper Finite Model Builder (only when remaining budget above `core_reserve_ms`
    // meaningfully exceeds Stage 2's `quick_fmb_ms`, preventing wasted shorter-prefix repeats).
    if (!unsat_only) {
        int64_t avail = avail_before_core();
        if (orig_timeout_ms <= 0 || avail >= quick_fmb_ms + 80) {
            const int64_t deep_fmb_ms = (orig_timeout_ms > 0) ? avail : 2500;
            res = run_slice("off", "only", false, deep_fmb_ms);
            if (res != LBool::UNKNOWN || solver_.is_cancelled()) return res;
        }
    }

    // Stage 5: Core HelixSolver CDCL(T) + E-matching / enumerative instantiation fallback
    // (guaranteed to retain >= core_reserve_ms when orig_timeout_ms >= 300ms).
    if (orig_timeout_ms <= 0 || remaining_ms() > 10) {
        res = run_slice("off", "off", false, orig_timeout_ms > 0 ? remaining_ms() : 0);
        if (res != LBool::UNKNOWN) return res;
    }

    return LBool::UNKNOWN;
}

LBool TptpDriver::run_arith_quant_strategy(size_t num_formulas) {
    const int64_t orig_timeout_ms = options_.timeout_ms();
    const SideEngineMode orig_fo = options_.fo_sup_mode();
    const bool orig_sine = options_.fo_sine();

    struct OptionRestoreGuard {
        HelixSolver& solver;
        int64_t timeout_ms;
        SideEngineMode fo_mode;
        bool fo_sine;
        ~OptionRestoreGuard() {
            solver.set_option(smtlib::TIMEOUT, timeout_ms);
            solver.set_option(smtlib::FO_SUP_MODE, side_mode_to_string(fo_mode));
            solver.set_option(smtlib::FO_SINE, fo_sine);
        }
    } restore_guard{solver_, orig_timeout_ms, orig_fo, orig_sine};

    const auto start = std::chrono::steady_clock::now();
    const auto deadline = start + std::chrono::milliseconds(orig_timeout_ms);

    auto remaining_ms = [&]() -> int64_t {
        if (orig_timeout_ms <= 0) return -1;
        auto now = std::chrono::steady_clock::now();
        if (now >= deadline) return 0;
        return std::chrono::duration_cast<std::chrono::milliseconds>(deadline - now).count();
    };

    // Quick Superposition + AVATAR-modulo-Helix sprint (UNSAT-only, solves many TF0 arithmetic
    // theorems like DAT091_1.p in <20ms while preserving 75%+ of timeout for core CDCL(T)).
    const int64_t quick_fo_ms = (orig_timeout_ms > 0)
                                    ? std::min<int64_t>(250, std::max<int64_t>(50, orig_timeout_ms / 4))
                                    : 250;
    solver_.set_option(smtlib::FO_SUP_MODE, std::string("only"));
    solver_.set_option(smtlib::FO_SINE, num_formulas >= 80);
    solver_.set_option(smtlib::TIMEOUT, quick_fo_ms);
    LBool res = solver_.check_sat();
    if (res != LBool::UNKNOWN || solver_.is_cancelled()) return res;

    // Fallback to core HelixSolver CDCL(T) with remaining timeout.
    int64_t rem = remaining_ms();
    if (orig_timeout_ms > 0 && rem <= 0) return LBool::UNKNOWN;
    solver_.set_option(smtlib::FO_SUP_MODE, std::string("off"));
    solver_.set_option(smtlib::FO_SINE, false);
    solver_.set_option(smtlib::TIMEOUT, orig_timeout_ms > 0 ? rem : orig_timeout_ms);
    return solver_.check_sat();
}

TptpSolveResult TptpDriver::solve_problem(const TptpProblem& problem) {
    TptpSolveResult result;
    const bool prev_tptp_proof_trace = solver_.tptp_proof_trace();
    const bool prev_tptp_allow_fo_sat = solver_.tptp_allow_fo_sat();
    struct TptpFlagsRestoreGuard {
        HelixSolver& solver;
        bool prev_proof_trace;
        bool prev_allow_fo_sat;
        ~TptpFlagsRestoreGuard() {
            solver.set_tptp_proof_trace(prev_proof_trace);
            solver.set_tptp_allow_fo_sat(prev_allow_fo_sat);
        }
    } flags_guard{solver_, prev_tptp_proof_trace, prev_tptp_allow_fo_sat};

    try {
        if (problem.has_unsupported_thf) {
            throw TptpGaveUpError("THF higher-order formulas are not supported");
        }

        const std::string source_label = format_szs_source_name(problem.source_name);

        // Preserve original problem statistics for reporting.
        size_t orig_num_formulas = 0;
        size_t orig_num_type_decls = 0;
        bool orig_has_conjecture = false;
        bool orig_unmodeled_subrole = false;
        for (const auto& item : problem.items) {
            if (!item.subrole.empty()) orig_unmodeled_subrole = true;
            if (item.role == TptpRole::Type) {
                ++orig_num_type_decls;
            } else {
                ++orig_num_formulas;
                if (item.role == TptpRole::Conjecture) orig_has_conjecture = true;
            }
        }

        // Run sound TF1 monomorphization if the problem uses polymorphic / parameterized types.
        Tf1MonoResult mono_res;
        const TptpProblem* active_problem = &problem;
        bool poly_approximated = false;
        if (problem_uses_tf1(problem)) {
            Tf1Monomorphizer mono;
            mono_res = mono.run(problem);
            active_problem = &mono_res.mono_problem;
            poly_approximated = mono_res.poly_approximated;
        }

        ProblemProfile prof = analyze_problem(*active_problem);
        result.has_conjecture = orig_has_conjecture;
        result.num_formulas = orig_num_formulas;
        result.num_type_decls = orig_num_type_decls;

        TptpTranslateOutput trans_out = translate_and_assert_tptp(solver_, prof, *active_problem);

        if (cfg_.print_proof) {
            solver_.set_tptp_proof_trace(true);
        }

        const bool is_pure_fo = !prof.has_int && !prof.has_real;
        const bool user_override =
            cfg_.respect_user_side_engines ||
            options_.fo_sup_mode() != SideEngineMode::OFF ||
            options_.fmb_mode() != SideEngineMode::OFF ||
            options_.induct_mode() != SideEngineMode::OFF ||
            options_.produce_proofs() ||
            options_.produce_unsat_cores();

        const bool unsat_only_approx =
            poly_approximated || orig_unmodeled_subrole ||
            prof.has_unmodeled_subrole || trans_out.has_unmodeled_approx;

        // Item A wiring: allow FoSolver complete-saturation SAT strictly on pure-FO,
        // non-approximated TPTP problems when no model / assignment is requested.
        const bool allow_fo_sat =
            is_pure_fo && !unsat_only_approx &&
            !cfg_.print_model &&
            !options_.produce_models() &&
            !options_.model_check_mode() &&
            !options_.produce_assignments();
        solver_.set_tptp_allow_fo_sat(allow_fo_sat);

        LBool res = LBool::UNKNOWN;
        if (is_pure_fo && prof.has_quant && !user_override) {
            res = run_pure_fo_strategy(prof.num_formulas, unsat_only_approx);
        } else if (!is_pure_fo && prof.has_quant && !user_override) {
            res = run_arith_quant_strategy(prof.num_formulas);
        } else {
            res = solver_.check_sat();
        }

        // CRITICAL SOUNDNESS GUARD:
        // Monomorphization (and unmodeled datatype/modal subroles / $is_rat over-approx)
        // are UNSAT-sound only. Never report Satisfiable / CounterSatisfiable when approximated!
        if (res == LBool::SAT && unsat_only_approx) {
            res = LBool::UNKNOWN;
        }

        result.solver_result = res;
        result.szs = lbool_to_szs(res, orig_has_conjecture);
        result.ok = true;
        if (cfg_.print_szs) {
            out_ << "% SZS status " << szs_status_to_string(result.szs) << "\n";
            out_.flush();
        }
        if (cfg_.print_model &&
            (result.szs == SzsStatus::Satisfiable || result.szs == SzsStatus::CounterSatisfiable)) {
            emit_szs_finite_model(out_, source_label, solver_, options_,
                                  trans_out.registry, is_pure_fo);
        }
        if (cfg_.print_proof &&
            (result.szs == SzsStatus::Theorem || result.szs == SzsStatus::Unsatisfiable)) {
            emit_szs_proof(out_, source_label, solver_, problem);
        }
    } catch (const TptpGaveUpError&) {
        result.ok = true;
        result.solver_result = LBool::UNKNOWN;
        result.szs = SzsStatus::GaveUp;
        if (cfg_.print_szs) {
            out_ << "% SZS status GaveUp\n";
            out_.flush();
        }
    } catch (const std::exception& ex) {
        result.ok = false;
        result.szs = SzsStatus::Error;
        result.error = ex.what();
    }
    return result;
}

TptpSolveResult TptpDriver::solve_file(const std::string& filename) {
    TptpSolveResult result;
    try {
        TptpParser parser(cfg_.parser_opts);
        TptpProblem problem = parser.parse_file(filename);
        return solve_problem(problem);
    } catch (const std::exception& ex) {
        result.ok = false;
        result.szs = SzsStatus::Error;
        result.error = ex.what();
        return result;
    }
}

TptpSolveResult TptpDriver::solve_stream(std::istream& in,
                                         const std::string& source_name,
                                         const std::string& base_dir) {
    TptpSolveResult result;
    try {
        TptpParser parser(cfg_.parser_opts);
        TptpProblem problem = parser.parse_stream(in, source_name, base_dir);
        return solve_problem(problem);
    } catch (const std::exception& ex) {
        result.ok = false;
        result.szs = SzsStatus::Error;
        result.error = ex.what();
        return result;
    }
}

TptpSolveResult TptpDriver::solve_string(std::string_view input,
                                         const std::string& source_name,
                                         const std::string& base_dir) {
    TptpSolveResult result;
    try {
        TptpParser parser(cfg_.parser_opts);
        TptpProblem problem = parser.parse_string(input, source_name, base_dir);
        return solve_problem(problem);
    } catch (const std::exception& ex) {
        result.ok = false;
        result.szs = SzsStatus::Error;
        result.error = ex.what();
        return result;
    }
}

int TptpDriver::run_file(const std::string& filename) {
    TptpSolveResult res = solve_file(filename);
    if (!res.ok) {
        std::cerr << res.error << "\n";
        return 1;
    }
    return 0;
}

int TptpDriver::run_stream(std::istream& in, const std::string& source_name) {
    TptpSolveResult res = solve_stream(in, source_name, "");
    if (!res.ok) {
        std::cerr << res.error << "\n";
        return 1;
    }
    return 0;
}

} // namespace helix::tptp
