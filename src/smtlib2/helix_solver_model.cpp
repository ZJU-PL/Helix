#include "smtlib2/helix_solver.hpp"
#include "chc/chc_solver.hpp"
#include "convert/lambda_lift.hpp"
#include "fmb/fmb_solver.hpp"
#include "logic/print_term.hpp"
#include "logic/term_utils.hpp"
#include "model/model_diagnostics.hpp"
#include "opt/opt_context.hpp"
#include "proof/model_prover.hpp"
#include "smtlib2/smtlib2_parser.hpp"
#include "sygus/sygus_eval.hpp"
#include "sygus/sygus_rewriter.hpp"
#include "sygus/sygus_verifier.hpp"

#include <limits>
#include <sstream>

namespace helix {

void HelixSolver::ensure_model_built() {
    if (model_valid_ && model_) return;
    model_ = std::make_unique<ModelBuilder>(theory_, *engine_, *cc_, *linar_, *clausifier_,
                                            options_.models_partial());
    if (strings_) {
        model_->set_string_theory(strings_.get());
    }
    if (!core_unc_model_steps_.empty()) {
        model_->set_unc_model_steps(core_unc_model_steps_);
    }
    if (!core_elim_defs_.empty()) {
        model_->set_elim_defs(core_elim_defs_);
    }
    model_->build();
    model_valid_ = true;
}

void HelixSolver::verify_active_model(bool has_assumptions, std::span<Term* const> assumptions) {
    if (!options_.model_check_mode()) return;

    auto check_with_assumps = [&](auto& checker) {
        std::string err;
        if (!checker.check_assertions(assertions_, err)) {
            options_.logger().error(err);
        } else if (has_assumptions && !assumptions.empty()) {
            std::vector<Term*> assump_vec(assumptions.begin(), assumptions.end());
            if (!checker.check_assertions(assump_vec, err)) {
                options_.logger().error(err);
            }
        }
    };

    switch (backend_.model) {
        case ActiveModelBackend::Opt:
            if (opt_ctx_ && assertion_error_level_ < 0) {
                for (Term* a : assertions_) {
                    if (opt_ctx_->evaluate_in_model(a) != theory_.true_term()) {
                        options_.logger().error("OMT model check failed on assertion");
                        break;
                    }
                }
            }
            return;
        case ActiveModelBackend::Fmb:
            if (fmb_solver_ && assertion_error_level_ < 0) {
                std::string err;
                if (!fmb_solver_->check_assertions(theory_, assertions_, err)) {
                    options_.logger().error(err);
                }
            }
            return;
        case ActiveModelBackend::BvQuant:
            check_with_assumps(*bv_quant_);
            return;
        case ActiveModelBackend::FastBv: {
            auto st = stats_.scope_state(sid_.st_model_check);
            auto tm = stats_.scope_timer(sid_.time_model_check);
            check_with_assumps(*bv_theory_);
            return;
        }
        case ActiveModelBackend::DiffLogic: {
            auto st = stats_.scope_state(sid_.st_model_check);
            auto tm = stats_.scope_timer(sid_.time_model_check);
            check_with_assumps(*dl_solver_);
            return;
        }
        case ActiveModelBackend::Ef: {
            auto st = stats_.scope_state(sid_.st_model_check);
            auto tm = stats_.scope_timer(sid_.time_model_check);
            std::string err;
            if (!ef_solver_->check_assertions(assertions_, err)) {
                options_.logger().error(err);
            }
            return;
        }
        case ActiveModelBackend::NiaBv: {
            auto st = stats_.scope_state(sid_.st_model_check);
            auto tm = stats_.scope_timer(sid_.time_model_check);
            std::string err;
            if (!nia_bv_solver_->check_assertions(assertions_, err)) {
                options_.logger().error(err);
            }
            return;
        }
        case ActiveModelBackend::Mcsat: {
#ifdef HELIX_HAS_LIBPOLY
            if (mcsat_bridge_) {
                auto st = stats_.scope_state(sid_.st_model_check);
                auto tm = stats_.scope_timer(sid_.time_model_check);
                check_with_assumps(*mcsat_bridge_);
            }
#endif
            return;
        }
        case ActiveModelBackend::Core: {
            auto st = stats_.scope_state(sid_.st_model_check);
            auto tm = stats_.scope_timer(sid_.time_model_check);
            ensure_model_built();
            check_with_assumps(*model_);
            if (options_.proof_check_mode()) {
                std::string err;
                Term* mp = model_->build_model_proof(assertions_);
                if (!ModelProver::check_model_proof(theory_, assertions_, mp, err)) {
                    options_.logger().error(err);
                }
            }
            return;
        }
        case ActiveModelBackend::None:
        case ActiveModelBackend::Qsat:
        case ActiveModelBackend::Chc:
        case ActiveModelBackend::SygusInf:
        case ActiveModelBackend::FoSatNoModel:
            return;
    }
}

std::vector<GetValueResult> HelixSolver::get_value(std::span<Term* const> terms) {
    bool any_lambda = false;
    for (Term* t : terms) {
        if (term_contains_lambda(t)) { any_lambda = true; break; }
    }
    if (!any_lambda) return get_value_impl(terms);
    std::vector<Term*> reduced;
    reduced.reserve(terms.size());
    for (Term* t : terms) reduced.push_back(beta_reduce_selects(theory_, t));
    auto res = get_value_impl(reduced);
    for (size_t i = 0; i < res.size() && i < terms.size(); ++i) res[i].term = terms[i];
    return res;
}

std::vector<GetValueResult> HelixSolver::get_value_impl(std::span<Term* const> terms) {
    if (!options_.produce_models() && !options_.model_check_mode()) {
        throw SMTLIBException("Option :produce-models is not enabled");
    }
    if (!model_available_ || (last_result_ != LBool::SAT && last_result_ != LBool::UNKNOWN)) {
        throw SMTLIBException("No model available");
    }
    if (timeout_core_model_solver_) {
        SMTLIB2Parser sub_parser(*timeout_core_model_solver_, timeout_core_model_solver_->options(), std::cerr);
        std::vector<Term*> sub_terms;
        sub_terms.reserve(terms.size());
        for (Term* t : terms) {
            Term* norm = theory_.has_defined_funs() ? expand_definitions(theory_, formula_unlet(t)) : formula_unlet(t);
            sub_terms.push_back(sub_parser.parse_term_from_string(print_term::format_term(norm, false)));
        }
        auto sub_vals = timeout_core_model_solver_->get_value(sub_terms);
        SMTLIB2Parser local_parser(*this, options_, std::cerr);
        std::vector<GetValueResult> res;
        res.reserve(terms.size());
        for (size_t i = 0; i < terms.size(); ++i) {
            Term* sv = sub_vals[i].value;
            Term* lv = clone_value_term(theory_, sv);
            if (!lv) {
                lv = local_parser.parse_term_from_string(print_term::format_term(sv, false));
            }
            res.push_back({terms[i], lv});
        }
        return res;
    }

    auto eval_all = [&](auto&& fn) {
        std::vector<GetValueResult> res;
        res.reserve(terms.size());
        for (Term* t : terms) {
            res.push_back({t, fn(t)});
        }
        return res;
    };

    switch (backend_.model) {
        case ActiveModelBackend::Opt:
            if (opt_ctx_) return eval_all([&](Term* t) { return opt_ctx_->evaluate_in_model(t); });
            break;
        case ActiveModelBackend::SygusInf:
            return eval_all([&](Term* t) { return eval_in_sygus_inf_model(t); });
        case ActiveModelBackend::BvQuant:
            return eval_all([&](Term* t) { return bv_quant_->evaluate(t); });
        case ActiveModelBackend::Ef:
            return eval_all([&](Term* t) { return ef_solver_->evaluate(t); });
        case ActiveModelBackend::Qsat:
            return eval_all([&](Term* t) { return qsat_solver_->evaluate(t); });
        case ActiveModelBackend::Mcsat:
#ifdef HELIX_HAS_LIBPOLY
            if (mcsat_bridge_) return eval_all([&](Term* t) { return mcsat_bridge_->evaluate(t); });
#endif
            break;
        case ActiveModelBackend::NiaBv:
            return eval_all([&](Term* t) { return nia_bv_solver_->evaluate(t); });
        case ActiveModelBackend::DiffLogic:
            return eval_all([&](Term* t) { return dl_solver_->evaluate(t); });
        case ActiveModelBackend::Fmb:
            if (fmb_solver_) return eval_all([&](Term* t) { return fmb_solver_->evaluate(theory_, t); });
            break;
        case ActiveModelBackend::FastBv:
            return eval_all([&](Term* t) { return bv_theory_->evaluate(t); });
        case ActiveModelBackend::None:
        case ActiveModelBackend::Core:
        case ActiveModelBackend::Chc:
        case ActiveModelBackend::FoSatNoModel:
            break;
    }
    ensure_model_built();
    return eval_all([&](Term* t) { return model_->evaluate(t); });
}

bool HelixSolver::is_verified_true(Term* term) {
    if (!term) return false;
    if (last_result_ != LBool::SAT && last_result_ != LBool::UNKNOWN) return false;
    if (backend_.has_side_model() && !backend_.is_model(ActiveModelBackend::Chc)) {
        Term* arr[1] = {term};
        return get_value(arr)[0].value == theory_.true_term();
    }
    ensure_model_built();
    return model_->is_verified_true(term);
}

std::vector<std::pair<std::string, bool>> HelixSolver::get_assignment() {
    if (!options_.produce_assignments()) {
        throw SMTLIBException("Option :produce-assignments is not enabled");
    }
    if (last_result_ != LBool::SAT && last_result_ != LBool::UNKNOWN) {
        throw SMTLIBException("No assignment available");
    }
    const bool use_core_model = [&]() {
        switch (backend_.model) {
            case ActiveModelBackend::Opt:       return !opt_ctx_;
            case ActiveModelBackend::SygusInf:  return false;
            case ActiveModelBackend::Fmb:       return !fmb_solver_;
            case ActiveModelBackend::FastBv:    return false;
            case ActiveModelBackend::BvQuant:   return false;
            case ActiveModelBackend::DiffLogic: return false;
#ifdef HELIX_HAS_LIBPOLY
            case ActiveModelBackend::Mcsat:     return !mcsat_bridge_;
#endif
            case ActiveModelBackend::NiaBv:     return false;
            default:                            return true;
        }
    }();
    if (use_core_model) ensure_model_built();
    std::vector<std::pair<std::string, bool>> res;
    for (const auto& [name, term] : named_assertions_) {
        if (term->sort()->is_bool_sort()) {
            Term* v = nullptr;
            switch (backend_.model) {
                case ActiveModelBackend::SygusInf:
                    v = eval_in_sygus_inf_model(term);
                    break;
                case ActiveModelBackend::Fmb:
                    v = fmb_solver_ ? fmb_solver_->evaluate(theory_, term) : model_->evaluate(term);
                    break;
                case ActiveModelBackend::Opt:
                    v = opt_ctx_ ? opt_ctx_->evaluate_in_model(term) : model_->evaluate(term);
                    break;
                case ActiveModelBackend::BvQuant:
                    v = bv_quant_->evaluate(term);
                    break;
                case ActiveModelBackend::DiffLogic:
                    v = dl_solver_->evaluate(term);
                    break;
                case ActiveModelBackend::Mcsat:
#ifdef HELIX_HAS_LIBPOLY
                    v = mcsat_bridge_ ? mcsat_bridge_->evaluate(term) : model_->evaluate(term);
#else
                    v = model_->evaluate(term);
#endif
                    break;
                case ActiveModelBackend::NiaBv:
                    v = nia_bv_solver_->evaluate(term);
                    break;
                case ActiveModelBackend::FastBv:
                    v = bv_theory_->evaluate(term);
                    break;
                case ActiveModelBackend::None:
                case ActiveModelBackend::Core:
                case ActiveModelBackend::Ef:
                case ActiveModelBackend::Qsat:
                case ActiveModelBackend::Chc:
                case ActiveModelBackend::FoSatNoModel:
                    v = model_->evaluate(term);
                    break;
            }
            res.emplace_back(name, v == theory_.true_term());
        }
    }
    return res;
}

std::string HelixSolver::get_model_string() {
    if (backend_.is_model(ActiveModelBackend::Chc) && chc_solver_ && last_result_ == LBool::SAT) {
        return chc_solver_->format_last_model();
    }
    if (backend_.last_was_chc_query) {
        throw SMTLIBException("No model available");
    }
    if (!options_.produce_models() && !options_.model_check_mode()) {
        throw SMTLIBException("Option :produce-models is not enabled");
    }
    if (!model_available_ || (last_result_ != LBool::SAT && last_result_ != LBool::UNKNOWN)) {
        throw SMTLIBException("No model available");
    }
    if (backend_.is_model(ActiveModelBackend::SygusInf)) {
        return format_sygus_inf_model();
    }
    if (backend_.is_model(ActiveModelBackend::Fmb) && fmb_solver_) {
        return fmb_solver_->format_model(theory_);
    }
    if (options_.model_cores_mode() != ModelCoresMode::NONE) {
        return format_model_core_string(*this, assertions_, last_assumptions_, options_.model_cores_mode());
    }
    if (timeout_core_model_solver_) {
        return timeout_core_model_solver_->get_model_string();
    }
    switch (backend_.model) {
        case ActiveModelBackend::Opt:
            if (opt_ctx_) return opt_ctx_->get_model().model_string;
            break;
        case ActiveModelBackend::BvQuant:
            return bv_quant_->format_model(assertions_);
        case ActiveModelBackend::Ef:
            return ef_solver_->format_model();
        case ActiveModelBackend::Qsat:
            return qsat_solver_->format_model();
        case ActiveModelBackend::Mcsat:
#ifdef HELIX_HAS_LIBPOLY
            if (mcsat_bridge_) return mcsat_bridge_->format_model();
#endif
            break;
        case ActiveModelBackend::NiaBv:
            return nia_bv_solver_->format_model();
        case ActiveModelBackend::DiffLogic: {
            std::ostringstream os;
            os << "(\n";
            for (FunctionSymbol* fn : theory_.all_declared_funs_order()) {
                if (!fn->is_uninterpreted() || fn->is_defined() || fn->num_params() != 0) continue;
                Term* ft = theory_.term(fn);
                Term* val = dl_solver_->evaluate(ft);
                if (val) {
                    os << "  (define-fun " << print_term::quote_identifier(fn->name()) << " () "
                       << fn->return_sort()->to_string() << " "
                       << print_term::format_term(val, false) << ")\n";
                }
            }
            os << ")";
            return os.str();
        }
        case ActiveModelBackend::FastBv:
            return bv_theory_->format_model(assertions_);
        case ActiveModelBackend::None:
        case ActiveModelBackend::Core:
        case ActiveModelBackend::Chc:
        case ActiveModelBackend::Fmb:
        case ActiveModelBackend::SygusInf:
        case ActiveModelBackend::FoSatNoModel:
            break;
    }
    ensure_model_built();
    return model_->format_model();
}

std::string HelixSolver::get_model_core_string(ModelCoresMode mode_override) {
    if (backend_.last_was_chc_query) {
        throw SMTLIBException("No model available");
    }
    if (!options_.produce_models() && !options_.model_check_mode()) {
        throw SMTLIBException("Option :produce-models is not enabled");
    }
    if (!model_available_ || (last_result_ != LBool::SAT && last_result_ != LBool::UNKNOWN)) {
        throw SMTLIBException("No model available");
    }
    ModelCoresMode eff = (mode_override != ModelCoresMode::NONE)
        ? mode_override
        : ((options_.model_cores_mode() != ModelCoresMode::NONE)
               ? options_.model_cores_mode()
               : ModelCoresMode::SIMPLE);
    return format_model_core_string(*this, assertions_, last_assumptions_, eff);
}

void HelixSolver::block_model(BlockModelsMode mode) {
    if (!options_.produce_models() && !options_.model_check_mode()) {
        throw SMTLIBException("Option :produce-models is not enabled");
    }
    if (!model_available_ || (last_result_ != LBool::SAT && last_result_ != LBool::UNKNOWN)) {
        throw SMTLIBException("No model available");
    }
    Term* blocker = compute_model_blocker(*this, assertions_, last_assumptions_, mode, {});
    assert_term(blocker);
}

void HelixSolver::block_model_values(std::span<Term* const> terms) {
    if (!options_.produce_models() && !options_.model_check_mode()) {
        throw SMTLIBException("Option :produce-models is not enabled");
    }
    if (!model_available_ || (last_result_ != LBool::SAT && last_result_ != LBool::UNKNOWN)) {
        throw SMTLIBException("No model available");
    }
    if (terms.empty()) {
        throw SMTLIBException("block-model-values requires at least one term");
    }
    Term* blocker = compute_model_blocker(*this, assertions_, last_assumptions_,
                                          BlockModelsMode::VALUES, terms);
    assert_term(blocker);
}

std::vector<ModelBuilder::FuncInterpData> HelixSolver::get_model_func_interps() {
    if (!options_.produce_models() && !options_.model_check_mode()) {
        throw SMTLIBException("Option :produce-models is not enabled");
    }
    if (!model_available_ || (last_result_ != LBool::SAT && last_result_ != LBool::UNKNOWN)) {
        throw SMTLIBException("No model available");
    }
    if (timeout_core_model_solver_) {
        std::vector<ModelBuilder::FuncInterpData> out;
        auto sub_fis = timeout_core_model_solver_->get_model_func_interps();
        std::unordered_map<std::string_view, FunctionSymbol*> by_name;
        for (FunctionSymbol* fn : theory_.all_declared_funs_order()) {
            if (fn->is_uninterpreted() && !fn->is_defined() && fn->num_params() > 0) {
                by_name[fn->name()] = fn;
            }
        }
        for (const auto& sfi : sub_fis) {
            if (!sfi.fun) continue;
            auto it = by_name.find(sfi.fun->name());
            if (it == by_name.end()) continue;
            ModelBuilder::FuncInterpData d;
            d.fun = it->second;
            d.else_val = sfi.else_val ? clone_value_term(theory_, sfi.else_val) : nullptr;
            for (const auto& e : sfi.entries) {
                std::vector<Term*> args;
                args.reserve(e.args.size());
                bool ok = true;
                for (Term* a : e.args) {
                    Term* ca = clone_value_term(theory_, a);
                    if (!ca) { ok = false; break; }
                    args.push_back(ca);
                }
                Term* cr = clone_value_term(theory_, e.ret);
                if (ok && cr) d.entries.push_back({std::move(args), cr});
            }
            out.push_back(std::move(d));
        }
        return out;
    }
    auto from_bv = [&](bv::BvTheory* bv) {
        std::vector<ModelBuilder::FuncInterpData> out;
        if (!bv) return out;
        const auto& tables = bv->model_uf_tables();
        for (FunctionSymbol* fn : theory_.all_declared_funs_order()) {
            if (!fn->is_uninterpreted() || fn->is_defined() || fn->is_constructor() ||
                fn->is_selector() || fn->is_tester() || fn->num_params() == 0) {
                continue;
            }
            ModelBuilder::FuncInterpData d;
            d.fun = fn;
            if (auto it = tables.find(fn); it != tables.end()) {
                for (const auto& [args, rv] : it->second) {
                    bool seen = false;
                    for (const auto& e : d.entries) {
                        if (e.args == args) { seen = true; break; }
                    }
                    if (!seen) d.entries.push_back({args, rv});
                }
            }
            d.else_val = bv->default_value_for(fn->return_sort());
            out.push_back(std::move(d));
        }
        return out;
    };
    switch (backend_.model) {
        case ActiveModelBackend::Opt:
            if (opt_ctx_) return opt_ctx_->get_model().func_interps;
            break;
        case ActiveModelBackend::Fmb:
            if (fmb_solver_) return fmb_solver_->get_model_func_interps(theory_);
            break;
        case ActiveModelBackend::Chc:
        case ActiveModelBackend::SygusInf:
            return {};
        case ActiveModelBackend::BvQuant:
            return from_bv(bv_quant_->parent_bv());
        case ActiveModelBackend::FastBv:
            return from_bv(bv_theory_.get());
        case ActiveModelBackend::Mcsat:
#ifdef HELIX_HAS_LIBPOLY
            if (mcsat_bridge_) return mcsat_bridge_->get_model_func_interps();
#endif
            return {};
        case ActiveModelBackend::Ef:
        case ActiveModelBackend::Qsat:
        case ActiveModelBackend::NiaBv:
        case ActiveModelBackend::DiffLogic:
            return {};
        case ActiveModelBackend::None:
        case ActiveModelBackend::Core:
        case ActiveModelBackend::FoSatNoModel:
            break;
    }
    ensure_model_built();
    return model_->get_func_interps();
}

std::vector<std::pair<Sort*, std::vector<Term*>>> HelixSolver::get_model_sort_universes() {
    if (!options_.produce_models() && !options_.model_check_mode()) {
        throw SMTLIBException("Option :produce-models is not enabled");
    }
    if (last_result_ != LBool::SAT && last_result_ != LBool::UNKNOWN) {
        throw SMTLIBException("No model available");
    }
    auto from_bv = [&](bv::BvTheory* bv) {
        std::vector<std::pair<Sort*, std::vector<Term*>>> out;
        if (!bv) return out;
        std::unordered_map<Sort*, std::unordered_set<Term*>> seen;
        std::unordered_map<Sort*, std::vector<Term*>> vals;
        std::vector<Sort*> sorts;
        std::unordered_set<Sort*> sort_set;
        for (const auto& e : theory_.declared_sorts()) {
            SortSymbol* ss = e.value;
            if (ss->is_internal() || ss->is_datatype() || ss->num_params() != 0) continue;
            Sort* s = theory_.get_sort(ss, {}, {})->real_sort();
            if (sort_set.insert(s).second) sorts.push_back(s);
        }
        if (sorts.empty()) return out;
        auto add = [&](Term* t) {
            if (!t) return;
            Sort* rs = t->sort()->real_sort();
            if (sort_set.count(rs) && seen[rs].insert(t).second) vals[rs].push_back(t);
        };
        for (Term* c : bv->declared_consts()) add(bv->evaluate(c));
        for (const auto& [_, tbl] : bv->model_uf_tables()) {
            for (const auto& [args, rv] : tbl) {
                for (Term* a : args) add(a);
                add(rv);
            }
        }
        for (Sort* s : sorts) {
            auto& u = vals[s];
            if (u.empty()) u.push_back(bv->default_value_for(s));
            std::sort(u.begin(), u.end(), [](Term* a, Term* b) {
                return a->to_string() < b->to_string();
            });
            out.emplace_back(s, std::move(u));
        }
        return out;
    };
    switch (backend_.model) {
        case ActiveModelBackend::Opt:
            if (opt_ctx_) return opt_ctx_->get_model().sort_universes;
            break;
        case ActiveModelBackend::Fmb:
            if (fmb_solver_) return fmb_solver_->get_model_sort_universes();
            break;
        case ActiveModelBackend::Chc:
        case ActiveModelBackend::SygusInf:
            return {};
        case ActiveModelBackend::BvQuant:
            return from_bv(bv_quant_->parent_bv());
        case ActiveModelBackend::FastBv:
            return from_bv(bv_theory_.get());
        case ActiveModelBackend::Mcsat:
#ifdef HELIX_HAS_LIBPOLY
            if (mcsat_bridge_) return mcsat_bridge_->get_model_sort_universes();
#endif
            return {};
        case ActiveModelBackend::Ef:
        case ActiveModelBackend::Qsat:
        case ActiveModelBackend::NiaBv:
        case ActiveModelBackend::DiffLogic:
            return {};
        case ActiveModelBackend::None:
        case ActiveModelBackend::Core:
        case ActiveModelBackend::FoSatNoModel:
            break;
    }
    ensure_model_built();
    return model_->get_sort_universes();
}

std::vector<ModelBuilder::DivZeroEntry> HelixSolver::get_model_div_zero_interps() {
    if (!options_.produce_models() && !options_.model_check_mode()) return {};
    if (last_result_ != LBool::SAT && last_result_ != LBool::UNKNOWN) return {};
    switch (backend_.model) {
        case ActiveModelBackend::Opt:
            if (opt_ctx_) return opt_ctx_->get_model().div_zero_interps;
            break;
        case ActiveModelBackend::Mcsat:
#ifdef HELIX_HAS_LIBPOLY
            if (mcsat_bridge_) return mcsat_bridge_->get_model_div_zero_interps();
#endif
            return {};
        case ActiveModelBackend::BvQuant:
        case ActiveModelBackend::FastBv:
        case ActiveModelBackend::Ef:
        case ActiveModelBackend::Qsat:
        case ActiveModelBackend::NiaBv:
        case ActiveModelBackend::DiffLogic:
        case ActiveModelBackend::SygusInf:
        case ActiveModelBackend::Chc:
        case ActiveModelBackend::Fmb:
            return {};
        case ActiveModelBackend::None:
        case ActiveModelBackend::Core:
        case ActiveModelBackend::FoSatNoModel:
            break;
    }
    ensure_model_built();
    return model_->div_zero_table();
}

std::vector<ModelBuilder::FpPartialEntry> HelixSolver::get_model_fp_partial_interps() {
    if (!options_.produce_models() && !options_.model_check_mode()) return {};
    if (last_result_ != LBool::SAT && last_result_ != LBool::UNKNOWN) return {};
    auto from_bv = [](const bv::BvTheory* bv) {
        std::vector<ModelBuilder::FpPartialEntry> out;
        if (!bv) return out;
        const auto& tables = bv->model_uf_tables();
        auto emit = [&](ModelBuilder::FpPartialEntry::Op op,
                        uint32_t eb, uint32_t sb, uint32_t bv_w,
                        FunctionSymbol* fn) {
            auto it = tables.find(fn);
            if (it == tables.end()) return;
            for (const auto& [args, rv] : it->second) {
                if (args.size() != 2 || !args[0] || !args[1] || !rv ||
                    !args[0]->is_constant() || !args[1]->is_constant() || !rv->is_constant()) {
                    continue;
                }
                ModelBuilder::FpPartialEntry e;
                e.op = op;
                e.eb = eb;
                e.sb = sb;
                e.bv_width = bv_w;
                e.arg0 = args[0]->as_const()->as_bigint();
                e.arg1 = args[1]->as_const()->as_bigint();
                e.result = rv->as_const()->as_bigint();
                out.push_back(std::move(e));
            }
        };
        bv->word_blaster().for_each_partial_uf(
            [&](bool is_min, uint32_t eb, uint32_t sb, FunctionSymbol* fn) {
                emit(is_min ? ModelBuilder::FpPartialEntry::Op::Min
                            : ModelBuilder::FpPartialEntry::Op::Max,
                     eb, sb, 0, fn);
            },
            [&](bool is_signed, uint32_t eb, uint32_t sb, uint32_t bv_w, FunctionSymbol* fn) {
                emit(is_signed ? ModelBuilder::FpPartialEntry::Op::ToSbv
                               : ModelBuilder::FpPartialEntry::Op::ToUbv,
                     eb, sb, bv_w, fn);
            });
        return out;
    };
    switch (backend_.model) {
        case ActiveModelBackend::Opt:
            if (opt_ctx_) return opt_ctx_->get_model().fp_partial_interps;
            return {};
        case ActiveModelBackend::BvQuant:
            return from_bv(bv_quant_->parent_bv());
        case ActiveModelBackend::FastBv:
            return from_bv(bv_theory_.get());
        default:
            return {};
    }
}

Term* HelixSolver::eval_in_sygus_inf_model(Term* term) {
    if (!term) return nullptr;
    Term* norm = formula_unlet(term);
    if (theory_.has_defined_funs()) {
        norm = expand_definitions(theory_, norm);
    }

    std::unordered_map<FunctionSymbol*, std::pair<std::vector<TermVariable*>, Term*>> defs;
    defs.reserve(backend_.sygus_inf_model.size() * 2 + 8);
    for (const auto& entry : backend_.sygus_inf_model) {
        if (entry.fn && entry.solution.body) {
            defs.emplace(entry.fn, std::make_pair(entry.solution.params, entry.solution.body));
        }
    }
    // Provide default values for any other declared uninterpreted symbols not synthesized.
    for (FunctionSymbol* fn : theory_.all_declared_funs_order()) {
        if (!fn || !fn->is_uninterpreted() || fn->is_defined() ||
            fn->is_constructor() || fn->is_selector() || fn->is_tester() ||
            defs.count(fn)) {
            continue;
        }
        std::vector<TermVariable*> dummy_params;
        dummy_params.reserve(fn->num_params());
        for (size_t i = 0; i < fn->num_params(); ++i) {
            dummy_params.push_back(theory_.create_term_variable(
                "__inf_u_" + std::to_string(i), fn->param_sorts()[i]));
        }
        Term* def_val = sygus::default_term_value_for_sort(theory_, fn->return_sort());
        if (def_val) {
            defs.emplace(fn, std::make_pair(std::move(dummy_params), def_val));
        }
    }

    Term* substituted = sygus::substitute_synth_funs(theory_, norm, defs);

    sygus::SygusEvaluator ev(theory_);
    sygus::ConcreteValue cv = ev.eval_ground(substituted);
    if (cv.is_valid()) {
        if (Term* val = ev.to_term(cv, substituted->sort())) {
            return val;
        }
    }

    sygus::SygusRewriter rw(theory_, sygus::RewriteLevel::EXTENDED);
    Term* simp = rw.rewrite(substituted);
    return simp ? simplify(simp) : substituted;
}

std::string HelixSolver::format_sygus_inf_model() const {
    std::ostringstream os;
    os << "(\n";
    std::unordered_set<const FunctionSymbol*> emitted;
    for (const auto& entry : backend_.sygus_inf_model) {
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
           << (sol.body ? print_term::format_term(sol.body, options_.print_terms_cse()) : "true")
           << ")\n";
    }
    // Emit default definitions for any declared uninterpreted symbols unused in the assertions.
    for (FunctionSymbol* fn : theory_.all_declared_funs_order()) {
        if (!fn || !fn->is_uninterpreted() || fn->is_defined() ||
            fn->is_constructor() || fn->is_selector() || fn->is_tester() ||
            emitted.count(fn)) {
            continue;
        }
        Term* def_val = sygus::default_term_value_for_sort(
            const_cast<Theory&>(theory_), fn->return_sort());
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

std::vector<std::vector<Term*>> HelixSolver::check_all_sat(std::span<Term* const> predicates) {
    std::vector<std::vector<Term*>> models;
    push(1);
    while (check_sat() == LBool::SAT) {
        std::vector<Term*> model_lits;
        std::vector<Term*> block_lits;
        if (!backend_.is_model(ActiveModelBackend::Mcsat)) ensure_model_built();
        for (Term* p : predicates) {
            Term* pv = nullptr;
#ifdef HELIX_HAS_LIBPOLY
            if (backend_.is_model(ActiveModelBackend::Mcsat) && mcsat_bridge_) pv = mcsat_bridge_->evaluate(p);
            else
#endif
                pv = model_->evaluate(p);
            bool val = (pv == theory_.true_term());
            Term* lit = val ? p : theory_.mk_not(p);
            model_lits.push_back(lit);
            block_lits.push_back(theory_.mk_not(lit));
        }
        models.push_back(std::move(model_lits));
        assert_term(theory_.mk_or(block_lits));
    }
    pop(1);
    return models;
}

Term* HelixSolver::congruence_root(Term* t) const {
    if (!t || !cc_ || backend_.is_bv_model()) return t;
    CCTerm* ct = cc_->get_cc_term(t);
    if (!ct) return t;
    CCTerm* rep = ct->rep();
    return (rep && rep->flat_term()) ? rep->flat_term() : t;
}

Term* HelixSolver::congruence_next(Term* t) const {
    if (!t || !cc_ || backend_.is_bv_model()) return t;
    CCTerm* ct = cc_->get_cc_term(t);
    if (!ct) return t;
    CCTerm* rep = ct->rep();
    if (!rep || rep->members.size() <= 1) return t;
    const auto& members = rep->members;
    for (size_t i = 0; i < members.size(); ++i) {
        if (members[i] == ct) {
            CCTerm* nxt = members[(i + 1) % members.size()];
            return (nxt && nxt->flat_term()) ? nxt->flat_term() : t;
        }
    }
    return t;
}

Term* HelixSolver::congruence_explain(Term* a, Term* b) {
    if (!a || !b) return theory_.false_term();
    if (a == b) return theory_.true_term();
    if (!cc_ || backend_.is_bv_model()) return theory_.false_term();
    CCTerm* ca = cc_->get_cc_term(a);
    CCTerm* cb = cc_->get_cc_term(b);
    if (!ca || !cb || ca->rep() != cb->rep()) return theory_.false_term();
    std::vector<Literal> reasons;
    cc_->explain_eq(ca, cb, reasons);
    if (reasons.empty()) return theory_.true_term();
    std::vector<Term*> formulas;
    formulas.reserve(reasons.size());
    for (Literal l : reasons) {
        formulas.push_back(l.get_smt_formula(theory_));
    }
    return formulas.size() == 1 ? formulas[0] : theory_.mk_and(formulas);
}

std::vector<Term*> HelixSolver::get_units() {
    if (!engine_ || backend_.is_bv_model()) return {};
    std::vector<Term*> out;
    std::unordered_set<Term*> seen;
    int base = engine_->get_base_level();
    for (Literal l : engine_->trail()) {
        DPLLAtom* a = l.get_atom();
        if (!a || a->decide_level > base) continue;
        Term* f = l.get_smt_formula(theory_);
        if (f && f != theory_.true_term() && seen.insert(f).second) out.push_back(f);
    }
    return out;
}

std::vector<Term*> HelixSolver::get_non_units() {
    if (!engine_ || backend_.is_bv_model()) return {};
    std::vector<Term*> out;
    std::vector<Term*> lits;
    for (Clause* cls : engine_->clauses()) {
        if (!cls || cls->size() < 2) continue;
        lits.clear();
        bool ok = true;
        for (Literal l : cls->literals()) {
            Term* f = l.get_smt_formula(theory_);
            if (!f) { ok = false; break; }
            lits.push_back(f);
        }
        if (ok && lits.size() >= 2) out.push_back(theory_.mk_or(lits));
    }
    return out;
}

std::vector<Term*> HelixSolver::get_trail() {
    if (!engine_ || backend_.is_bv_model()) return {};
    std::vector<Term*> out;
    out.reserve(engine_->trail().size());
    for (Literal l : engine_->trail()) {
        Term* f = l.get_smt_formula(theory_);
        if (f && f != theory_.true_term()) out.push_back(f);
    }
    return out;
}

std::vector<unsigned> HelixSolver::get_trail_levels(std::span<Term* const> literals) {
    std::vector<unsigned> out(literals.size(), std::numeric_limits<unsigned>::max());
    if (!engine_ || backend_.is_bv_model() || literals.empty()) return out;
    std::unordered_map<Term*, unsigned> lvl_map;
    lvl_map.reserve(engine_->trail().size());
    for (Literal l : engine_->trail()) {
        DPLLAtom* a = l.get_atom();
        if (!a) continue;
        Term* f = l.get_smt_formula(theory_);
        if (!f) continue;
        unsigned lvl = a->decide_level < 0 ? 0u : static_cast<unsigned>(a->decide_level);
        lvl_map.emplace(f, lvl);
    }
    for (size_t i = 0; i < literals.size(); ++i) {
        if (auto it = lvl_map.find(literals[i]); it != lvl_map.end()) {
            out[i] = it->second;
        }
    }
    return out;
}

} // namespace helix
