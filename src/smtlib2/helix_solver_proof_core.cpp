#include "smtlib2/helix_solver.hpp"
#include "interpolate/aux_function_remover.hpp"
#include "interpolate/interpolator.hpp"
#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "model/model_diagnostics.hpp"
#include "proof/alethe_proof.hpp"
#include "proof/proof_engine.hpp"
#include "sat/lrat_proof.hpp"
#include "smtlib2/smtlib2_parser.hpp"
#include "theory/fp/fp_rewriter.hpp"
#include "theory/strings/string_rewriter.hpp"

#include <sstream>

namespace helix {

std::string HelixSolver::last_side_engine_tstp_proof(std::string_view problem_name) const {
    if (last_result_ != LBool::UNSAT) return {};
    const auto& hooks = side_engine_hooks();
    if (backend_.is_proof(ActiveProofBackend::FoTstp) && fo_solver_ && hooks.fo_format_tstp_proof) {
        return hooks.fo_format_tstp_proof(fo_solver_, problem_name);
    }
    if (backend_.is_proof(ActiveProofBackend::InductTstp) && induct_solver_ &&
        hooks.induct_format_tstp_proof) {
        return hooks.induct_format_tstp_proof(induct_solver_, problem_name);
    }
    return {};
}

std::vector<std::string> HelixSolver::collect_unsat_core_names_from_indices(
    std::span<const uint32_t> indices) const {
    std::vector<uint32_t> valid;
    valid.reserve(indices.size());
    for (uint32_t idx : indices) {
        if (idx < assertion_names_.size()) {
            valid.push_back(idx);
        }
    }
    std::sort(valid.begin(), valid.end());
    valid.erase(std::unique(valid.begin(), valid.end()), valid.end());

    std::vector<std::string> names;
    std::unordered_set<std::string> seen;
    bool saw_any_valid_index = false;
    bool saw_unnamed_used = false;
    for (uint32_t idx : valid) {
        saw_any_valid_index = true;
        const std::string& lbl = assertion_names_[idx];
        if (lbl.empty()) {
            saw_unnamed_used = true;
        } else if (seen.insert(lbl).second) {
            names.push_back(lbl);
        }
    }
    // Conservative soundness fallback: if no valid assertion index was reported
    // while named assertions exist, return all named assertions rather than an
    // unsound empty core.
    if (!saw_any_valid_index && !saw_unnamed_used && !named_assertions_.empty()) {
        names.reserve(named_assertions_.size());
        for (const auto& [lbl, _] : named_assertions_) {
            if (!lbl.empty() && seen.insert(lbl).second) {
                names.push_back(lbl);
            }
        }
    }
    return names;
}

Term* HelixSolver::get_proof() {
    if (options_.effective_proof_mode() == ProofMode::NONE) {
        throw SMTLIBException("Option :produce-proofs is not enabled");
    }
    if (last_result_ != LBool::UNSAT) {
        throw SMTLIBException("No proof available (formula is not unsat)");
    }
    if (backend_.is_proof(ActiveProofBackend::Chc) && chc_solver_) {
        const auto& hooks = side_engine_hooks();
        if (hooks.chc_get_last_proof) {
            if (Term* pf = hooks.chc_get_last_proof(chc_solver_)) {
                return pf;
            }
        }
        throw SMTLIBException("No CHC refutation proof available");
    }
    return ProofEngine::build_proof_term(theory_, engine_->get_proof(),
                                         options_.proof_transformation(),
                                         options_.effective_proof_mode());
}

const Clause* HelixSolver::last_unsat_proof_clause() const noexcept {
    return (last_result_ == LBool::UNSAT && engine_) ? engine_->get_proof() : nullptr;
}

void HelixSolver::set_record_farkas(bool enable) noexcept {
    record_farkas_ = enable;
    if (engine_) engine_->set_record_la_annots(enable);
    if (linar_) linar_->set_record_farkas(enable);
}

const std::vector<std::unique_ptr<LAAnnotation>>& HelixSolver::recent_farkas() const noexcept {
    static const std::vector<std::unique_ptr<LAAnnotation>> kEmpty;
    return linar_ ? linar_->recent_farkas() : kEmpty;
}

const std::vector<const LAAnnotation*>& HelixSolver::recent_farkas_ptrs() const noexcept {
    static const std::vector<const LAAnnotation*> kEmpty;
    return linar_ ? linar_->recent_farkas_ptrs() : kEmpty;
}

const std::vector<const IAnnotation*>& HelixSolver::conflict_la_annots() const noexcept {
    static const std::vector<const IAnnotation*> kEmpty;
    return engine_ ? engine_->conflict_la_annots() : kEmpty;
}

SMTAffineTerm HelixSolver::linvar_to_affine(const LinVar* v) const {
    return linar_ ? linar_->linvar_to_affine(v) : SMTAffineTerm{};
}

AletheExportContext HelixSolver::alethe_export_context() const {
    AletheExportContext ctx;
    ctx.assertions = assertions_;
    ctx.assumptions = last_assumptions_;
    for (const auto& [name, term] : named_assertions_) {
        if (!term) continue;
        Term* raw = term;
        while (raw && raw->is_annotated()) raw = raw->as_annot()->subterm();
        if (raw) ctx.assertion_names.emplace(raw, name);
    }
    if (clausifier_) {
        ctx.aux_defs = clausifier_->aux_definitions();
    }
    return ctx;
}

std::string HelixSolver::get_proof_string() {
    if (options_.effective_proof_mode() == ProofMode::NONE) {
        throw SMTLIBException("Option :produce-proofs is not enabled");
    }
    if (last_result_ != LBool::UNSAT) {
        throw SMTLIBException("No proof available (formula is not unsat)");
    }
    if (backend_.is_proof(ActiveProofBackend::Chc) && chc_solver_) {
        const auto& hooks = side_engine_hooks();
        if (hooks.chc_format_last_proof) {
            return hooks.chc_format_last_proof(chc_solver_, options_.print_terms_cse());
        }
        throw SMTLIBException("No CHC refutation proof available");
    }
    if (options_.proof_format() == "lrat" && backend_.is_proof(ActiveProofBackend::FastBvLrat)) {
        return bv_theory_->last_lrat_proof();
    }
    if (options_.proof_format() == "alethe") {
        Term* resolute = ProofEngine::build_proof_term(theory_, engine_->get_proof(),
                                                       options_.proof_transformation(),
                                                       ProofMode::FULL);
        AletheExportContext ctx = alethe_export_context();
        return AletheProof::export_from_resolute(theory_, resolute, nullptr, &ctx);
    }
    return print_term::format_term(get_proof(), options_.print_terms_cse());
}

void HelixSolver::verify_core_proof() {
    auto st = stats_.scope_state(sid_.st_proof_check);
    auto tm = stats_.scope_timer(sid_.time_proof_check);
    std::string err;
    if (!ProofEngine::check_proof(theory_, engine_->get_proof(), err, linar_.get())) {
        options_.logger().error("Proof check failed: " + err);
    } else if (options_.effective_proof_mode() == ProofMode::FULL) {
        Term* pf = ProofEngine::build_proof_term(theory_, engine_->get_proof(),
                                                 options_.proof_transformation(),
                                                 ProofMode::FULL);
        const auto aux_defs = clausifier_ ? clausifier_->aux_definitions()
                                          : std::vector<std::pair<Term*, Term*>>{};
        std::vector<Term*> allowed = assertions_;
        allowed.insert(allowed.end(), last_assumptions_.begin(), last_assumptions_.end());
        const std::vector<Term*>* prov_ptr = &allowed;
        if (theory_.logic().is_bit_vector()) {
            for (Term* t : allowed) {
                std::vector<Term*> st_bv{t};
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
                while (!st_bv.empty()) {
                    Term* x = st_bv.back(); st_bv.pop_back();
                    if (!x || !vis.insert(x).second) continue;
                    if (BvToIntUtils::sort_has_bv(x->sort())) { prov_ptr = nullptr; break; }
                    if (x->is_application()) for (Term* p : x->as_app()->parameters()) st_bv.push_back(p);
                    else if (x->is_quantified()) st_bv.push_back(x->as_quant()->subformula());
                    else if (x->is_let()) { st_bv.push_back(x->as_let()->subterm()); for (Term* v : x->as_let()->values()) st_bv.push_back(v); }
                    else if (x->is_annotated()) st_bv.push_back(x->as_annot()->subterm());
                }
                if (!prov_ptr) break;
            }
        }
        if (!ProofEngine::check_resolute_proof(theory_, pf, err, nullptr, true, &aux_defs, prov_ptr)) {
            options_.logger().error("Resolute proof check failed: " + err);
        }
    }
}

void HelixSolver::verify_bv_lrat_proof() {
    auto st = stats_.scope_state(sid_.st_proof_check);
    auto tm = stats_.scope_timer(sid_.time_proof_check);
    std::string err;
    LratStats lstats;
    if (!verify_lrat_indexed(bv_theory_->traced_original_clauses(),
                             bv_theory_->last_lrat_proof(),
                             bv_theory_->last_sat_assumptions(),
                             err, &lstats)) {
        options_.logger().error("LRAT proof check failed: " + err);
    }
}

void HelixSolver::clone_declarations_to(HelixSolver& checker, bool include_rec_fun_defs) {
    ensure_logic();
    checker.set_logic(theory_.logic().name());
    std::unordered_map<SortSymbol*, SortSymbol*> dt_sym_map;
    std::unordered_map<SortSymbol*, Sort*> dt_var_map;
    std::vector<SortSymbol*> defined_sorts;
    for (const auto& e : theory_.declared_sorts()) {
        SortSymbol* ss = e.value;
        if (ss->is_internal()) continue;
        if (ss->is_defined()) {
            defined_sorts.push_back(ss);
            continue;
        }
        if (ss->is_datatype()) {
            dt_sym_map[ss] = checker.theory().declare_datatype_symbol(ss->name(), ss->num_params());
        } else {
            checker.declare_sort(ss->name(), ss->num_params());
        }
    }
    std::function<Sort*(Sort*)> clone_sort = [&](Sort* s) -> Sort* {
        Sort* rs = s->real_sort();
        if (rs->symbol()->is_sort_variable()) {
            if (auto vit = dt_var_map.find(rs->symbol()); vit != dt_var_map.end()) return vit->second;
        }
        std::vector<Sort*> cargs;
        cargs.reserve(rs->num_args());
        for (Sort* a : rs->args()) cargs.push_back(clone_sort(a));
        return checker.theory().get_sort(rs->name(), rs->indices(), cargs);
    };
    for (const auto& [old_sym, new_sym] : dt_sym_map) {
        std::vector<Sort*> new_params;
        dt_var_map.clear();
        for (uint32_t pi = 0; pi < old_sym->dt_params().size(); ++pi) {
            Sort* op = old_sym->dt_params()[pi];
            Sort* np = checker.theory().create_sort_variable(op->name(), pi);
            dt_var_map[op->symbol()] = np;
            new_params.push_back(np);
        }
        std::vector<DataTypeConstructor> new_ctors;
        for (const auto& oc : old_sym->dt_constructors()) {
            DataTypeConstructor nc;
            nc.name = checker.theory().intern_string(oc.name);
            for (size_t si = 0; si < oc.selectors.size(); ++si) {
                nc.selectors.push_back(checker.theory().intern_string(oc.selectors[si]));
                nc.selector_sorts.push_back(clone_sort(oc.selector_sorts[si]));
            }
            new_ctors.push_back(std::move(nc));
        }
        checker.theory().register_datatype_constructors(new_sym, new_params, new_ctors);
    }
    dt_var_map.clear();
    for (SortSymbol* ds : defined_sorts) {
        if (ds->num_params() == 0 && ds->definition()) {
            checker.define_sort(ds->name(), {}, clone_sort(ds->definition()));
        }
    }
    std::unordered_set<const FunctionSymbol*> rec_fns;
    if (include_rec_fun_defs && !rec_fun_defs_.empty()) {
        rec_fns.reserve(rec_fun_defs_.size() * 2 + 1);
        for (const RecFunDef& d : rec_fun_defs_) {
            if (d.fn) rec_fns.insert(d.fn);
        }
    }
    for (FunctionSymbol* fsym : theory_.all_declared_funs_order()) {
        if (!fsym->is_uninterpreted() || fsym->is_defined() ||
            fsym->is_constructor() || fsym->is_selector() || fsym->is_tester()) continue;
        if (rec_fns.count(fsym)) continue;
        try {
            std::vector<Sort*> ps;
            for (Sort* s : fsym->param_sorts()) ps.push_back(clone_sort(s));
            checker.declare_fun(fsym->name(), ps, clone_sort(fsym->return_sort()));
        } catch (const SMTLIBException&) {
            if (options_.strict_logic_check()) throw;
        }
    }
    if (include_rec_fun_defs && !rec_fun_defs_.empty()) {
        std::ostringstream ss;
        ss << "(define-funs-rec (";
        for (const RecFunDef& d : rec_fun_defs_) {
            if (!d.fn || !d.body) continue;
            ss << "(" << print_term::quote_identifier(d.fn->name()) << " (";
            for (TermVariable* p : d.params) {
                ss << "(" << print_term::quote_identifier(p->name()) << " "
                   << p->sort()->to_string() << ")";
            }
            ss << ") " << d.fn->return_sort()->to_string() << ")";
        }
        ss << ") (";
        for (const RecFunDef& d : rec_fun_defs_) {
            if (!d.fn || !d.body) continue;
            ss << print_term::format_term(d.body, false) << " ";
        }
        ss << "))\n";
        std::ostringstream silent_out;
        SMTLIB2Parser parser(checker, checker.options(), silent_out);
        std::istringstream iss(ss.str());
        parser.parse_stream(iss);
    }
}

std::vector<Term*> HelixSolver::get_unsat_core() {
    if (!options_.produce_unsat_cores()) {
        throw SMTLIBException("Option :produce-unsat-cores is not enabled");
    }
    if (last_result_ != LBool::UNSAT) {
        throw SMTLIBException("No unsat core available (formula is not unsat)");
    }
    const auto& hooks = side_engine_hooks();
    if (backend_.is_unsat_core(ActiveUnsatCoreBackend::Opt) && opt_ctx_ && hooks.opt_get_unsat_core) {
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> tracked_labels;
        tracked_labels.reserve(named_assertions_.size() * 2 + 1);
        for (const auto& [lbl, _] : named_assertions_) {
            tracked_labels.insert(theory_.term(
                theory_.get_or_create_instantiated_fun(lbl, {}, {}, theory_.bool_sort(), 0)));
        }
        std::vector<Term*> core;
        for (Term* c : hooks.opt_get_unsat_core(opt_ctx_)) {
            if (tracked_labels.count(c)) core.push_back(c);
        }
        return core;
    }
    std::vector<std::string> names;
    switch (backend_.unsat_core) {
        case ActiveUnsatCoreBackend::Induct:
        case ActiveUnsatCoreBackend::Fo:
            names = backend_.side_engine_unsat_core_names;
            break;
        case ActiveUnsatCoreBackend::BvQuant:
            names = bv_quant_->unsat_core_names();
            break;
        case ActiveUnsatCoreBackend::FastBv:
            names = bv_theory_->unsat_core_names();
            break;
        case ActiveUnsatCoreBackend::Core:
        case ActiveUnsatCoreBackend::Opt:
        case ActiveUnsatCoreBackend::None:
            names = engine_->is_proof_generation_enabled()
                        ? ProofEngine::collect_unsat_core_names(engine_->get_proof())
                        : engine_->get_unsat_core_names();
            break;
    }
    if (options_.core_minimize() && names.size() > 1) {
        std::vector<std::string> dedup;
        std::unordered_set<std::string> core_set;
        for (const auto& n : names) {
            if (core_set.insert(n).second) dedup.push_back(n);
        }
        if (dedup.size() > 1) {
            DefaultLogger silent;
            silent.set_loglevel(LogProxy::LOGLEVEL_OFF);
            OptionMap opts(silent, false);
            opts.set(":produce-unsat-assumptions", true);
            opts.set(":core.minimize", false);
            if (options_.timeout_ms() > 0) {
                opts.set(smtlib::TIMEOUT, options_.timeout_ms());
            }
            HelixSolver checker(opts);
            clone_declarations_to(checker);
            std::unordered_map<std::string, Term*> lbl_to_act;
            uint64_t act_ctr = 0;
            for (const auto& n : dedup) {
                FunctionSymbol* fn = checker.theory().get_or_create_fresh_aux_fun(
                    "@mus_act." + std::to_string(act_ctr++), {}, checker.theory().bool_sort());
                lbl_to_act[n] = checker.theory().term(fn);
            }
            SMTLIB2Parser parser(checker, opts, std::cerr);
            for (Term* a : assertions_) {
                std::string lbl;
                extract_named_annotations(a, lbl);
                if (lbl.empty()) {
                    checker.assert_term(parser.parse_term_from_string(print_term::format_term(a, false)));
                } else if (auto it = lbl_to_act.find(lbl); it != lbl_to_act.end()) {
                    Term* parsed_a = parser.parse_term_from_string(print_term::format_term(a, false));
                    checker.assert_term(checker.theory().mk_implies(it->second, parsed_a));
                }
            }
            for (Term* a : last_assumptions_) {
                checker.assert_term(parser.parse_term_from_string(print_term::format_term(a, false)));
            }
            std::vector<std::string> req_names;
            std::vector<std::string> unk_names = dedup;
            while (!unk_names.empty()) {
                std::string cand = std::move(unk_names.back());
                unk_names.pop_back();
                std::vector<Term*> assumps;
                assumps.reserve(req_names.size() + unk_names.size());
                for (const auto& n : req_names) assumps.push_back(lbl_to_act[n]);
                for (const auto& n : unk_names) assumps.push_back(lbl_to_act[n]);
                LBool r = checker.check_sat_assuming(assumps);
                if (r == LBool::SAT) {
                    req_names.push_back(std::move(cand));
                } else if (r == LBool::UNSAT) {
                    std::unordered_set<Term*> failed;
                    for (Term* ft : checker.get_unsat_assumptions()) failed.insert(ft);
                    std::vector<std::string> next_unk;
                    next_unk.reserve(unk_names.size());
                    for (auto& n : unk_names) {
                        if (failed.count(lbl_to_act[n])) next_unk.push_back(std::move(n));
                    }
                    unk_names = std::move(next_unk);
                } else {
                    req_names.push_back(std::move(cand));
                    for (auto& n : unk_names) req_names.push_back(std::move(n));
                    unk_names.clear();
                    break;
                }
            }
            names = std::move(req_names);
        }
    }
    std::vector<Term*> core;
    for (const auto& n : names) {
        core.push_back(theory_.term(theory_.get_or_create_instantiated_fun(n, {}, {}, theory_.bool_sort(), 0)));
    }
    if (options_.unsat_core_check_mode() &&
        !backend_.is_unsat_core(ActiveUnsatCoreBackend::FastBv) &&
        !backend_.is_unsat_core(ActiveUnsatCoreBackend::BvQuant)) {
        std::unordered_set<std::string> core_set(names.begin(), names.end());
        DefaultLogger silent;
        silent.set_loglevel(LogProxy::LOGLEVEL_OFF);
        OptionMap opts(silent, false);
        if (options_.timeout_ms() > 0) {
            opts.set(smtlib::TIMEOUT, options_.timeout_ms());
        }
        if (backend_.is_unsat_core(ActiveUnsatCoreBackend::Fo)) {
            opts.set(smtlib::FO_SUP_MODE,
                     std::string(options_.fo_sup_mode() == SideEngineMode::ONLY ? "only" : "try"));
            opts.set(smtlib::FO_SINE, options_.fo_sine());
        } else if (backend_.is_unsat_core(ActiveUnsatCoreBackend::Induct)) {
            opts.set(smtlib::INDUCT_MODE,
                     std::string(options_.induct_mode() == SideEngineMode::ONLY ? "only" : "try"));
        }
        HelixSolver checker(opts);
        const bool clone_recs = !rec_fun_defs_.empty();
        clone_declarations_to(checker, clone_recs);
        std::unordered_set<Term*> cloned_rec_axioms;
        if (clone_recs && !rec_fun_axioms_.empty()) {
            cloned_rec_axioms.insert(rec_fun_axioms_.begin(), rec_fun_axioms_.end());
        }
        for (Term* a : assertions_) {
            if (cloned_rec_axioms.count(a)) continue;
            std::string lbl;
            extract_named_annotations(a, lbl);
            if (lbl.empty() || core_set.count(lbl)) {
                SMTLIB2Parser parser(checker, opts, std::cerr);
                checker.assert_term(parser.parse_term_from_string(print_term::format_term(a, false)));
            }
        }
        LBool chk_res = LBool::UNKNOWN;
        if (last_assumptions_.empty()) {
            chk_res = checker.check_sat();
        } else {
            std::vector<Term*> re_assumps;
            re_assumps.reserve(last_assumptions_.size());
            for (Term* a : last_assumptions_) {
                SMTLIB2Parser parser(checker, opts, std::cerr);
                re_assumps.push_back(parser.parse_term_from_string(print_term::format_term(a, false)));
            }
            chk_res = checker.check_sat_assuming(re_assumps);
        }
        if (chk_res != LBool::UNSAT) {
            options_.logger().error("Unsat core check failed: core is not unsatisfiable");
        }
    }
    return core;
}

std::vector<Term*> HelixSolver::get_unsat_assumptions() {
    if (!options_.produce_unsat_assumptions()) {
        throw SMTLIBException("Option :produce-unsat-assumptions is not enabled");
    }
    if (last_result_ != LBool::UNSAT) {
        throw SMTLIBException("No unsat assumptions available");
    }
    std::vector<Term*> res;
    auto collect_core_assumps = [&]() {
        for (Literal l : engine_->get_unsat_assumptions()) {
            auto it = assump_lit_to_term_.find(l);
            if (it != assump_lit_to_term_.end()) res.push_back(it->second);
            else res.push_back(l.get_smt_formula(theory_));
        }
    };
    const auto& hooks = side_engine_hooks();
    switch (backend_.unsat_assump) {
        case ActiveUnsatAssumpBackend::Opt:
            if (opt_ctx_ && hooks.opt_get_unsat_core) {
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> assump_set(
                    last_assumptions_.begin(), last_assumptions_.end());
                for (Term* c : hooks.opt_get_unsat_core(opt_ctx_)) {
                    if (assump_set.count(c)) res.push_back(c);
                }
            } else {
                collect_core_assumps();
            }
            break;
        case ActiveUnsatAssumpBackend::BvQuant:
            res = bv_quant_->unsat_assumptions();
            break;
        case ActiveUnsatAssumpBackend::FastBv:
            res = bv_theory_->unsat_assumptions();
            break;
        case ActiveUnsatAssumpBackend::DiffLogic:
            res = dl_solver_->unsat_assumptions();
            break;
        case ActiveUnsatAssumpBackend::Mcsat:
#ifdef HELIX_HAS_LIBPOLY
            if (mcsat_bridge_) {
                res = mcsat_bridge_->unsat_assumptions();
                break;
            }
#endif
            collect_core_assumps();
            break;
        case ActiveUnsatAssumpBackend::Core:
        case ActiveUnsatAssumpBackend::None:
            collect_core_assumps();
            break;
    }
    if (options_.core_minimize() && !res.empty()) {
        std::vector<Term*> dedup;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
        for (Term* a : res) {
            if (a && seen.insert(a).second) dedup.push_back(a);
        }
        if (!dedup.empty()) {
            try {
                DefaultLogger silent;
                silent.set_loglevel(LogProxy::LOGLEVEL_OFF);
                OptionMap opts(silent, false);
                opts.set(":produce-unsat-assumptions", true);
                opts.set(":core.minimize", false);
                opts.set(":strict-logic-check", options_.strict_logic_check());
                if (options_.timeout_ms() > 0) {
                    opts.set(smtlib::TIMEOUT, options_.timeout_ms());
                }
                HelixSolver checker(opts);
                clone_declarations_to(checker);
                // Also declare any internal auxiliary symbols (e.g. from get_or_create_fresh_aux_fun)
                // referenced in assertions_ or dedup so reparsing never fails on aux names.
                {
                    std::unordered_set<const Term*> vis;
                    std::vector<const Term*> stk;
                    stk.reserve(assertions_.size() + dedup.size());
                    for (Term* a : assertions_) if (a) stk.push_back(a);
                    for (Term* a : dedup) if (a) stk.push_back(a);
                    std::function<Sort*(Sort*)> map_s = [&](Sort* s) -> Sort* {
                        Sort* rs = s->real_sort();
                        std::vector<Sort*> cargs;
                        cargs.reserve(rs->num_args());
                        for (Sort* a : rs->args()) cargs.push_back(map_s(a));
                        return checker.theory().get_sort(rs->name(), rs->indices(), cargs);
                    };
                    while (!stk.empty()) {
                        const Term* t = stk.back();
                        stk.pop_back();
                        if (!t || !vis.insert(t).second) continue;
                        if (t->is_annotated()) stk.push_back(t->as_annot()->subterm());
                        else if (t->is_let()) {
                            for (Term* v : t->as_let()->values()) stk.push_back(v);
                            stk.push_back(t->as_let()->subterm());
                        } else if (t->is_application()) {
                            const auto* app = t->as_app();
                            FunctionSymbol* fn = app->function();
                            if (fn && !fn->is_intern() && !fn->is_constructor() &&
                                !fn->is_selector() && !fn->is_tester() && !fn->is_defined() &&
                                !checker.theory().lookup_declared_fun(fn->name())) {
                                std::vector<Sort*> ps;
                                ps.reserve(fn->num_params());
                                for (Sort* s : fn->param_sorts()) ps.push_back(map_s(s));
                                checker.theory().declare_fun(fn->name(), ps, map_s(fn->return_sort()));
                            }
                            for (Term* p : app->parameters()) stk.push_back(p);
                        } else if (t->is_match()) {
                            stk.push_back(t->as_match()->data_term());
                            for (const auto& c : t->as_match()->cases()) stk.push_back(c.body);
                        }
                    }
                }
                SMTLIB2Parser parser(checker, opts, std::cerr);
                for (Term* a : assertions_) {
                    checker.assert_term(parser.parse_term_from_string(print_term::format_term(a, false)));
                }
                std::vector<std::pair<Term*, Term*>> unk;
                unk.reserve(dedup.size());
                std::unordered_map<Term*, Term*> parsed_to_orig;
                for (Term* a : dedup) {
                    Term* pa = parser.parse_term_from_string(print_term::format_term(a, false));
                    unk.emplace_back(a, pa);
                    parsed_to_orig[pa] = a;
                }
                std::vector<std::pair<Term*, Term*>> req;
                while (!unk.empty()) {
                    auto cand = unk.back();
                    unk.pop_back();
                    std::vector<Term*> assumps;
                    assumps.reserve(req.size() + unk.size());
                    for (const auto& [_, pa] : req) assumps.push_back(pa);
                    for (const auto& [_, pa] : unk) assumps.push_back(pa);
                    LBool r = checker.check_sat_assuming(assumps);
                    if (r == LBool::SAT) {
                        req.push_back(cand);
                    } else if (r == LBool::UNSAT) {
                        std::unordered_set<Term*> failed;
                        for (Term* ft : checker.get_unsat_assumptions()) failed.insert(ft);
                        std::vector<std::pair<Term*, Term*>> next_unk;
                        next_unk.reserve(unk.size());
                        for (const auto& p : unk) {
                            if (failed.count(p.second)) next_unk.push_back(p);
                        }
                        unk = std::move(next_unk);
                    } else {
                        req.push_back(cand);
                        for (const auto& p : unk) req.push_back(p);
                        unk.clear();
                        break;
                    }
                }
                res.clear();
                res.reserve(req.size());
                for (const auto& [orig, _] : req) res.push_back(orig);
            } catch (const SMTLIBException&) {
                // Keep the valid unminimized core if minimization re-parsing encounters
                // an unsupported logic/declaration combination.
            }
        }
    }
    if (options_.unsat_assumptions_check_mode()) {
        DefaultLogger silent;
        silent.set_loglevel(LogProxy::LOGLEVEL_OFF);
        OptionMap opts(silent, false);
        HelixSolver checker(opts);
        clone_declarations_to(checker);
        for (Term* a : assertions_) {
            SMTLIB2Parser parser(checker, opts, std::cerr);
            checker.assert_term(parser.parse_term_from_string(print_term::format_term(a, false)));
        }
        std::vector<Term*> re_assumps;
        re_assumps.reserve(res.size());
        for (Term* a : res) {
            SMTLIB2Parser parser(checker, opts, std::cerr);
            re_assumps.push_back(parser.parse_term_from_string(print_term::format_term(a, false)));
        }
        if (checker.check_sat_assuming(re_assumps) != LBool::UNSAT) {
            options_.logger().error("Unsat assumptions check failed: subset is not unsatisfiable");
        }
    }
    return res;
}

TimeoutCoreResult HelixSolver::get_timeout_core(std::span<Term* const> assumptions) {
    ensure_logic();
    model_.reset();
    timeout_core_model_solver_.reset();
    model_valid_ = false;
    model_available_ = false;
    backend_.clear_all_active();
    last_assumptions_.assign(assumptions.begin(), assumptions.end());

    std::unique_ptr<HelixSolver> sat_sub;
    TimeoutCoreResult res = compute_timeout_core(
        *this, assertions_, assertion_names_, assumptions, sat_sub);

    last_result_ = res.status;
    reason_unknown_ = res.reason;
    if (res.status == LBool::SAT && sat_sub) {
        timeout_core_model_solver_ = std::move(sat_sub);
        model_available_ = true;
    }
    return res;
}

bool HelixSolver::verify_interpolants(std::span<Term* const> partition,
                                      std::span<const int> start_of_subtree,
                                      std::span<Term* const> unpartitioned,
                                      const std::vector<Term*>& itps,
                                      std::string& out_error) {
    // 1. Craig symbol condition: every non-global uninterpreted symbol
    //    appearing in itps[i] must occur both in subtree A_i = [start_i, i] and outside it (B_i).
    {
        std::unordered_set<FunctionSymbol*> globals;
        for (Term* u : unpartitioned) Interpolator::collect_symbols(u, globals);
        std::vector<std::unordered_set<FunctionSymbol*>> part_syms(partition.size());
        std::unordered_map<FunctionSymbol*, int> all_occ;
        for (size_t k = 0; k < partition.size(); ++k) {
            Interpolator::collect_symbols(partition[k], part_syms[k]);
            for (FunctionSymbol* fn : part_syms[k]) ++all_occ[fn];
        }
        for (size_t i = 0; i < itps.size(); ++i) {
            int start = (i < start_of_subtree.size()) ? start_of_subtree[i] : 0;
            std::unordered_map<FunctionSymbol*, int> sub_occ;
            for (int k = start; k <= static_cast<int>(i) && k < static_cast<int>(partition.size()); ++k) {
                for (FunctionSymbol* fn : part_syms[k]) ++sub_occ[fn];
            }
            std::unordered_set<FunctionSymbol*> itp_syms;
            Interpolator::collect_symbols(itps[i], itp_syms);
            for (FunctionSymbol* fn : itp_syms) {
                if (globals.count(fn)) continue;
                auto ait = all_occ.find(fn);
                if (ait == all_occ.end()) {
                    out_error = "Interpolant symbol check failed at index " + std::to_string(i) +
                                ": unknown symbol " + std::string(fn->name());
                    return false;
                }
                int in_a = sub_occ.count(fn) ? sub_occ[fn] : 0;
                if (in_a == 0) {
                    out_error = "Interpolant symbol check failed at index " + std::to_string(i) +
                                ": B-local symbol " + std::string(fn->name());
                    return false;
                }
                if (ait->second - in_a <= 0) {
                    out_error = "Interpolant symbol check failed at index " + std::to_string(i) +
                                ": A-local symbol " + std::string(fn->name());
                    return false;
                }
            }
        }
    }

    auto check_unsat = [&](const std::vector<Term*>& fs) -> bool {
        DefaultLogger silent;
        silent.set_loglevel(LogProxy::LOGLEVEL_OFF);
        OptionMap opts(silent, false);
        HelixSolver checker(opts);
        clone_declarations_to(checker);
        for (Term* u : unpartitioned) {
            SMTLIB2Parser parser(checker, opts, std::cerr);
            Term* re = parser.parse_term_from_string(print_term::format_term(u, false));
            checker.assert_term(re);
        }
        for (Term* f : fs) {
            SMTLIB2Parser parser(checker, opts, std::cerr);
            Term* re = parser.parse_term_from_string(print_term::format_term(f, false));
            checker.assert_term(re);
        }
        return checker.check_sat() == LBool::UNSAT;
    };

    auto collect_children = [&](size_t i, std::vector<Term*>& fs) {
        int start = (i < start_of_subtree.size()) ? start_of_subtree[i] : 0;
        int j = static_cast<int>(i) - 1;
        while (j >= start) {
            if (j < static_cast<int>(itps.size())) fs.push_back(itps[j]);
            int js = (j < static_cast<int>(start_of_subtree.size())) ? start_of_subtree[j] : 0;
            j = js - 1;
        }
    };

    for (size_t i = 0; i < itps.size(); ++i) {
        std::vector<Term*> fs;
        collect_children(i, fs);
        fs.push_back(partition[i]);
        fs.push_back(theory_.mk_not(itps[i]));
        if (!check_unsat(fs)) {
            out_error = "Interpolant entailment check failed at index " + std::to_string(i);
            return false;
        }
    }
    if (!itps.empty()) {
        std::vector<Term*> fs;
        collect_children(partition.size() - 1, fs);
        fs.push_back(partition.back());
        if (!check_unsat(fs)) {
            out_error = "Final interpolant inconsistency check failed";
            return false;
        }
    }
    return true;
}

std::vector<Term*> HelixSolver::get_interpolants(std::span<Term* const> partition,
                                                 std::span<const int> start_of_subtree) {
    if (!options_.produce_interpolants() && !options_.produce_proofs()) {
        throw SMTLIBException("Neither :produce-interpolants nor :produce-proofs is enabled");
    }
    if (last_result_ != LBool::UNSAT) {
        throw SMTLIBException("Cannot compute interpolants (formula is not unsat)");
    }
    // Map assertion label -> partition index (including conjuncts of `(and name1 name2 ...)`)
    std::unordered_map<std::string, int> part_map;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> partitioned_bare;
    std::function<Term*(Term*)> resolve_named = [&](Term* node) -> Term* {
        if (!node) return nullptr;
        Term* bare = strip_annotations(node);
        if (bare->is_application() && bare->as_app()->num_params() == 0 &&
            bare->as_app()->function()->is_uninterpreted()) {
            std::string sym_nm(bare->as_app()->function()->name());
            for (const auto& [name, term] : named_assertions_) {
                if (name == sym_nm) return term;
            }
        }
        if (bare->is_application() && bare->as_app()->function()->name() == smtlib::AND) {
            bool changed = false;
            std::vector<Term*> args;
            args.reserve(bare->as_app()->num_params());
            for (Term* p : bare->as_app()->parameters()) {
                Term* rp = resolve_named(p);
                if (rp != p) changed = true;
                args.push_back(rp);
            }
            if (changed) return theory_.mk_and(args);
        }
        return node;
    };
    std::vector<Term*> resolved_partition;
    resolved_partition.reserve(partition.size());
    for (Term* p : partition) resolved_partition.push_back(resolve_named(p));

    std::function<void(Term*, int)> register_part = [&](Term* node, int pidx) {
        if (!node) return;
        std::string pname;
        extract_named_annotations(node, pname);
        if (!pname.empty()) part_map[pname] = pidx;
        Term* bare = strip_annotations(node);
        partitioned_bare.insert(bare);
        for (const auto& [name, term] : named_assertions_) {
            Term* nb = strip_annotations(term);
            if (nb == bare || term == node) {
                part_map[name] = pidx;
            }
        }
        if (bare->is_application() && bare->as_app()->function()->name() == smtlib::AND) {
            for (Term* p : bare->as_app()->parameters()) register_part(p, pidx);
        }
    };
    for (size_t i = 0; i < resolved_partition.size(); ++i) {
        register_part(resolved_partition[i], static_cast<int>(i));
    }
    // Collect unpartitioned assertions (background formulas)
    std::vector<Term*> unpartitioned;
    for (Term* a : assertions_) {
        if (!a) continue;
        std::string aname;
        extract_named_annotations(a, aname);
        if (!aname.empty() && part_map.count(aname)) continue;
        if (partitioned_bare.count(strip_annotations(a))) continue;
        unpartitioned.push_back(a);
    }

    Interpolator interp(theory_, engine_->get_proof(), part_map,
                        static_cast<int>(resolved_partition.size()), start_of_subtree, resolved_partition);
    auto itps = interp.compute_interpolants();
    for (Term*& itp : itps) {
        itp = AuxFunctionRemover::remove(theory_, itp);
        if (options_.simplify_interpolants()) {
            Term* cur = itp;
            for (int r = 0; r < 8; ++r) {
                Term* nxt = simplify_term_rec(cur);
                if (nxt == cur) break;
                cur = nxt;
            }
            itp = cur;
        }
    }
    if (options_.interpolant_check_mode()) {
        std::string err;
        try {
            if (!verify_interpolants(resolved_partition, start_of_subtree, unpartitioned, itps, err)) {
                options_.logger().error(err);
            }
        } catch (const std::exception& ex) {
            options_.logger().warn(std::string("Interpolant self-check skipped: ") + ex.what());
        }
    }
    return itps;
}

Term* HelixSolver::simplify_term_rec(Term* t) {
    t = expand_definitions(theory_, t);
    t = formula_unlet(t);
    t = strip_annotations(t);
    if (theory_.has_logic() && theory_.logic().is_string()) {
        bool run_str_rw = (theory_.logic().name() != "ALL" && theory_.logic().name() != "HORN");
        if (!run_str_rw) {
            std::unordered_set<const Term*> vis;
            std::vector<const Term*> stk{t};
            while (!stk.empty() && !run_str_rw) {
                const Term* cur = stk.back();
                stk.pop_back();
                if (!cur || !vis.insert(cur).second) continue;
                const Sort* rs = cur->sort()->real_sort();
                if (rs->is_string_sort() || rs->is_reglan_sort() ||
                    (cur->is_constant() && cur->as_const()->is_string())) {
                    run_str_rw = true;
                    break;
                }
                if (cur->is_application()) {
                    auto* a = cur->as_app();
                    if (!a->function()->is_uninterpreted() &&
                        strings::StringState::is_string_or_regex_op_name(a->function()->name())) {
                        run_str_rw = true;
                        break;
                    }
                    for (Term* p : a->parameters()) stk.push_back(p);
                } else if (cur->is_annotated()) {
                    stk.push_back(cur->as_annot()->subterm());
                } else if (cur->is_quantified()) {
                    stk.push_back(cur->as_quant()->subformula());
                }
            }
        }
        if (run_str_rw) {
            strings::RegexMatchFn rfn = strings_ ? strings_->regex_match_fn() : nullptr;
            strings::StringRewriter rw(theory_, std::move(rfn));
            t = rw.rewrite(t);
        }
    }
    return transform_term(theory_, t, [&](Term* cur) -> Term* {
        if (!cur->is_application()) return cur;
        auto* app = cur->as_app();
        if (app->function()->is_uninterpreted()) return cur;
        std::string_view fn = app->function()->name();
        auto ps = app->parameters();
        if (fn == smtlib::NOT && ps.size() == 1) return theory_.mk_not(ps[0]);
        if (fn == smtlib::AND) return theory_.mk_and(ps);
        if (fn == smtlib::OR) return theory_.mk_or(ps);
        if (fn == smtlib::IMPLIES && ps.size() == 2) return theory_.mk_implies(ps[0], ps[1]);
        if (fn == smtlib::ITE && ps.size() == 3) return theory_.mk_ite(ps[0], ps[1], ps[2]);
        if (fn == smtlib::EQUALS && ps.size() == 2) {
            const Sort* s0 = ps[0]->sort()->real_sort();
            if (s0->is_fp_sort() || s0->is_rm_sort()) {
                if (Term* r = fp::rewrite_fp_eq(theory_, ps[0], ps[1])) return r;
            }
            return theory_.mk_eq(ps[0], ps[1]);
        }
        if (app->function()->is_intern() && fp::is_fp_operator_name(fn)) {
            if (Term* r = fp::rewrite_fp_app(theory_, app->function(), ps)) return r;
        }
        if (fn == smtlib::PLUS || fn == smtlib::MINUS || fn == smtlib::MUL) {
            if (cur->sort()->is_numeric_sort()) {
                SMTAffineTerm aff = SMTAffineTerm::from_term(cur);
                if (aff.is_constant()) return theory_.constant(aff.constant(), cur->sort());
            }
        }
        return cur;
    });
}

Term* HelixSolver::simplify(Term* term) {
    if (!options_.simplify_repeatedly()) {
        return simplify_term_rec(term);
    }
    Term* cur = term;
    for (int r = 0; r < 16; ++r) {
        Term* nxt = simplify_term_rec(cur);
        if (nxt == cur) break;
        cur = nxt;
    }
    return cur;
}

std::vector<std::vector<Term*>> HelixSolver::find_implied_equality(std::span<Term* const> x,
                                                                   std::span<Term* const> y) {
    // Partition x union y into equivalence classes implied equal by current assertions
    std::vector<Term*> all(x.begin(), x.end());
    all.insert(all.end(), y.begin(), y.end());
    std::vector<bool> used(all.size(), false);
    std::vector<std::vector<Term*>> classes;
    for (size_t i = 0; i < all.size(); ++i) {
        if (used[i]) continue;
        std::vector<Term*> cls{all[i]};
        used[i] = true;
        for (size_t j = i + 1; j < all.size(); ++j) {
            if (used[j] || !all[i]->sort()->equals_sort(all[j]->sort())) continue;
            push(1);
            assert_term(theory_.mk_not(theory_.mk_eq(all[i], all[j])));
            bool implied = (check_sat() == LBool::UNSAT);
            pop(1);
            if (implied) {
                cls.push_back(all[j]);
                used[j] = true;
            }
        }
        classes.push_back(std::move(cls));
    }
    return classes;
}

} // namespace helix
