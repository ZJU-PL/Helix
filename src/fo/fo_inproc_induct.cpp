#include "fo/fo_saturation_internal.hpp"

#include "logic/function_symbol.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/sort.hpp"
#include "logic/term.hpp"
#include "logic/term_translator.hpp"
#include "logic/term_utils.hpp"
#include "option/option_map.hpp"
#include "smtlib2/helix_solver.hpp"
#include "smtlib2/side_engine_hooks.hpp"

#include <algorithm>
#include <array>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::fo::detail {

namespace {

thread_local bool g_in_inproc_induct = false;

struct InprocInductGuard {
    bool prev = false;
    InprocInductGuard() noexcept : prev(g_in_inproc_induct) { g_in_inproc_induct = true; }
    ~InprocInductGuard() noexcept { g_in_inproc_induct = prev; }
    InprocInductGuard(const InprocInductGuard&) = delete;
    InprocInductGuard& operator=(const InprocInductGuard&) = delete;
};


} // namespace

bool fo_is_inductive_adt_sort(const Sort* s) noexcept {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    if (!rs->is_datatype_sort()) return false;
    const SortSymbol* sym = rs->symbol();
    if (!sym) return false;
    const auto& ctors = sym->dt_constructors();
    if (ctors.size() < 2) return false;
    for (const auto& c : ctors) {
        for (Sort* ss : c.selector_sorts) {
            if (!ss) continue;
            Sort* inst = (sym->num_params() > 0) ? ss->map_sort(rs->args())->real_sort()
                                                 : ss->real_sort();
            if (inst->equals_sort(rs)) return true;
            if (inst->is_datatype_sort() && inst->symbol() == sym) return true;
        }
    }
    return false;
}

bool is_top_negated_universal_or_exists(const Term* t) noexcept {
    if (!t) return false;
    t = fo_unwrap_annot(const_cast<Term*>(t));
    if (t->is_quantified() && t->as_quant()->is_exists()) return true;
    if (t->is_application()) {
        const auto* app = t->as_app();
        if (app->function()->name() == smtlib::NOT && app->num_params() == 1) {
            Term* inner = fo_unwrap_annot(app->parameters()[0]);
            if (inner && inner->is_quantified() && inner->as_quant()->is_forall()) return true;
        }
    }
    return false;
}

bool SaturationEngine::is_reconstructible_term(FoTermId t) const noexcept {
    if (is_var(t) || t == kNullTerm) return false;
    const FoSymId sid = arena_.sym_of(t);
    const FoSymInfo& si = arena_.sym_info(sid);
    if (si.is_aux_def) return false;
    if (!tctx_) return false;
    const bool known_const = (sid < tctx_->sym_to_helix_const.size() && tctx_->sym_to_helix_const[sid] != nullptr);
    const bool known_fn = (sid < tctx_->sym_to_helix_fn.size() && tctx_->sym_to_helix_fn[sid] != nullptr);
    const bool bool_c = (sid == tctx_->bool_true_sym || sid == tctx_->bool_false_sym);
    if (!known_const && !known_fn && !bool_c && !si.is_skolem) return false;
    const uint32_t off = arena_.node(t).args_offset;
    const uint16_t ar = arena_.arity_of(t);
    for (uint16_t i = 0; i < ar; ++i) {
        if (!is_reconstructible_term(arena_.arg_at(off, i))) return false;
    }
    return true;
}


bool SaturationEngine::is_inproc_induct_candidate(const FoClause& cl) const noexcept {
    if (!cfg_.enable_inproc_induct || g_in_inproc_induct) return false;
    if (!induct_state_ || induct_state_->triggers_used >= InprocInductState::kMaxTriggersPerSolve) {
        return false;
    }
    if (!tctx_ || !tctx_->has_inductive_sort || !tctx_->src_theory) return false;
    if (!has_quant_axioms_ || orig_assertions_.empty() || orig_assertions_.size() > 80) return false;
    if (!cl.splits.empty()) return false;
    if (cl.lits.empty() || cl.lits.size() > 2) return false;

    bool has_neg_or_lt = false;
    bool has_non_ctor_app = false;
    bool has_ind_nullary = false;

    auto inspect_term = [&](auto& self, FoTermId t) noexcept -> void {
        if (is_var(t) || t == kNullTerm) return;
        const FoSymId sid = arena_.sym_of(t);
        const FoSymInfo& si = arena_.sym_info(sid);
        const uint16_t ar = arena_.arity_of(t);
        if (ar == 0) {
            const bool is_num_const =
                (sid < tctx_->sym_to_helix_const.size() && tctx_->sym_to_helix_const[sid] != nullptr);
            if (!si.is_ctor && !si.is_dt_builtin && !is_num_const && !si.is_theory) {
                const FoSortId so = arena_.sort_of(t);
                if (so < tctx_->sort_to_helix.size() && tctx_->sort_to_helix[so]) {
                    Sort* rs = tctx_->sort_to_helix[so]->real_sort();
                    if (rs->is_int_sort() || fo_is_inductive_adt_sort(rs)) {
                        has_ind_nullary = true;
                    }
                }
            }
            return;
        }
        if (!si.is_ctor && !si.is_dt_builtin && !si.is_aux_def && !si.is_theory) {
            has_non_ctor_app = true;
        }
        const uint32_t off = arena_.node(t).args_offset;
        for (uint16_t i = 0; i < ar; ++i) {
            self(self, arena_.arg_at(off, i));
        }
    };

    for (const FoLit& l : cl.lits) {
        if (!arena_.is_ground(l.lhs) || (l.is_eq && !arena_.is_ground(l.rhs))) return false;
        if (!is_reconstructible_term(l.lhs)) return false;
        if (l.is_eq && !is_reconstructible_term(l.rhs)) return false;
        if (!l.positive) {
            has_neg_or_lt = true;
        } else if (!l.is_eq) {
            const FoSymId ps = arena_.sym_of(l.lhs);
            if (ps < tctx_->sym_to_helix_fn.size() && tctx_->sym_to_helix_fn[ps]) {
                const std::string_view nm = tctx_->sym_to_helix_fn[ps]->name();
                if (nm == smtlib::LT || nm == smtlib::LEQ || nm == smtlib::GT || nm == smtlib::GEQ) {
                    has_neg_or_lt = true;
                }
            }
        }
        inspect_term(inspect_term, l.lhs);
        if (l.is_eq) inspect_term(inspect_term, l.rhs);
    }
    return has_neg_or_lt && has_non_ctor_app && has_ind_nullary;
}


void SaturationEngine::maybe_record_induct_candidate(const FoClause& cl) {
    if (induct_cand_cids_.size() >= 24) return;
    if (!is_inproc_induct_candidate(cl)) return;
    const uint64_t h = hash_clause_lits(cl.lits);
    if (induct_state_->tried_hashes.count(h)) return;
    for (uint32_t existing : induct_cand_cids_) {
        if (existing == cl.id) return;
    }
    induct_cand_cids_.push_back(cl.id);
}

// Attempt to translate a closed universal lemma `forall x... Body` from an isolated
// InductSolver `Theory` directly into FO clause(s) in `arena_` (Case A: lemma injection).

bool SaturationEngine::translate_induct_lemma_to_fo(const Term* lemma,
                                  std::vector<FoLit>& out_lits) {
    out_lits.clear();
    if (!lemma || !tctx_) return false;
    const Term* cur = fo_unwrap_annot(const_cast<Term*>(lemma));
    if (!cur || !cur->is_quantified() || !cur->as_quant()->is_forall()) return false;

    // Build lightweight name-based maps from `tctx_` for matching sorts & functions.
    std::unordered_map<std::string, FoSortId> sort_by_name;
    for (size_t s = 0; s < tctx_->sort_to_helix.size(); ++s) {
        if (tctx_->sort_to_helix[s]) {
            sort_by_name[tctx_->sort_to_helix[s]->real_sort()->to_string()] = static_cast<FoSortId>(s);
        }
    }
    std::unordered_map<std::string, FoSymId> fn_by_sig;
    auto sig_key = [](std::string_view name, std::span<Sort* const> ps, Sort* ret) {
        std::string k(name);
        k.push_back('|');
        for (Sort* s : ps) {
            k += s->real_sort()->to_string();
            k.push_back(',');
        }
        k.push_back('>');
        k += ret->real_sort()->to_string();
        return k;
    };
    for (size_t sid = 0; sid < tctx_->sym_to_helix_fn.size(); ++sid) {
        FunctionSymbol* fn = tctx_->sym_to_helix_fn[sid];
        if (!fn) continue;
        fn_by_sig[sig_key(fn->indexed_name(), fn->param_sorts(), fn->return_sort())] =
            static_cast<FoSymId>(sid);
    }

    std::unordered_map<const TermVariable*, FoTermId> vmap;
    uint16_t next_v = 0;
    const auto* q = cur->as_quant();
    for (TermVariable* tv : q->variables()) {
        auto sit = sort_by_name.find(tv->sort()->real_sort()->to_string());
        if (sit == sort_by_name.end()) return false;
        vmap[tv] = make_var(sit->second, next_v++);
    }

    std::function<bool(const Term*, FoTermId&)> xlat_term = [&](const Term* t, FoTermId& out) -> bool {
        t = fo_unwrap_annot(const_cast<Term*>(t));
        if (!t) return false;
        if (t->is_variable()) {
            auto it = vmap.find(t->as_var());
            if (it == vmap.end()) return false;
            out = it->second;
            return true;
        }
        if (t->is_constant()) {
            const auto* c = t->as_const();
            const auto ck = c->const_kind();
            if ((ck == ConstantKind::Numeral || ck == ConstantKind::Decimal ||
                 ck == ConstantKind::RationalVal) &&
                c->rational().is_rational()) {
                const Sort* rs = c->sort()->real_sort();
                for (size_t sid = 0; sid < tctx_->sym_to_helix_const.size(); ++sid) {
                    Term* hc = tctx_->sym_to_helix_const[sid];
                    if (hc && hc->is_constant() &&
                        hc->sort()->real_sort()->to_string() == rs->to_string() &&
                        hc->as_const()->rational() == c->rational()) {
                        out = arena_.mk_const(static_cast<FoSymId>(sid));
                        return true;
                    }
                }
            }
            return false;
        }
        if (t->is_application()) {
            const auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            std::string k = sig_key(fn->indexed_name(), fn->param_sorts(), fn->return_sort());
            auto fit = fn_by_sig.find(k);
            if (fit == fn_by_sig.end()) return false;
            std::vector<FoTermId> args;
            args.reserve(app->num_params());
            for (Term* p : app->parameters()) {
                FoTermId a = kNullTerm;
                if (!xlat_term(p, a)) return false;
                args.push_back(a);
            }
            out = arena_.mk_app(fit->second, args);
            return true;
        }
        return false;
    };

    std::function<bool(const Term*, bool)> xlat_clause = [&](const Term* f, bool pol) -> bool {
        f = fo_unwrap_annot(const_cast<Term*>(f));
        if (!f || !f->is_application()) return false;
        const auto* app = f->as_app();
        FunctionSymbol* fn = app->function();
        const std::string_view nm = fn->name();
        if (nm == smtlib::NOT && app->num_params() == 1) {
            return xlat_clause(app->parameters()[0], !pol);
        }
        if (pol && nm == smtlib::OR) {
            for (Term* p : app->parameters()) {
                if (!xlat_clause(p, true)) return false;
            }
            return true;
        }
        if (pol && nm == smtlib::IMPLIES && app->num_params() == 2) {
            return xlat_clause(app->parameters()[0], false) &&
                   xlat_clause(app->parameters()[1], true);
        }
        if (nm == smtlib::EQUALS && app->num_params() == 2 &&
            !app->parameters()[0]->sort()->real_sort()->is_bool_sort()) {
            FoTermId lt = kNullTerm, rt = kNullTerm;
            if (!xlat_term(app->parameters()[0], lt) || !xlat_term(app->parameters()[1], rt)) return false;
            out_lits.push_back(FoLit{pol, true, lt, rt});
            return true;
        }
        if (fn->is_intern() && app->num_params() == 2 &&
            (nm == smtlib::LT || nm == smtlib::LEQ || nm == smtlib::GT || nm == smtlib::GEQ)) {
            FoTermId a = kNullTerm, b = kNullTerm;
            if (!xlat_term(app->parameters()[0], a) || !xlat_term(app->parameters()[1], b)) return false;
            // Normalize to `<` using `fn_by_sig`!
            Sort* s0 = app->parameters()[0]->sort()->real_sort();
            std::array<Sort*, 2> ps{s0, s0};
            std::string ltk = sig_key(smtlib::LT, ps, fn->return_sort());
            auto fit = fn_by_sig.find(ltk);
            if (fit == fn_by_sig.end()) return false;
            FoTermId la = a, lb = b;
            bool ep = pol;
            if (nm == smtlib::LEQ) { std::swap(la, lb); ep = !ep; }
            else if (nm == smtlib::GT) { std::swap(la, lb); }
            else if (nm == smtlib::GEQ) { ep = !ep; }
            out_lits.push_back(FoLit{ep, false, arena_.mk_app(fit->second, std::array<FoTermId, 2>{la, lb}), kNullTerm});
            return true;
        }
        if (!fn->is_intern() || fn->is_tester()) {
            std::string k = sig_key(fn->indexed_name(), fn->param_sorts(), fn->return_sort());
            auto fit = fn_by_sig.find(k);
            if (fit == fn_by_sig.end()) return false;
            std::vector<FoTermId> args;
            args.reserve(app->num_params());
            for (Term* p : app->parameters()) {
                FoTermId a = kNullTerm;
                if (!xlat_term(p, a)) return false;
                args.push_back(a);
            }
            out_lits.push_back(FoLit{pol, false, arena_.mk_app(fit->second, args), kNullTerm});
            return true;
        }
        return false;
    };

    return xlat_clause(q->subformula(), true) && !out_lits.empty();
}

// Returns true iff UNSAT was proved!

bool SaturationEngine::run_inproc_induction(const FoClause& cand) {
    if (!cfg_.enable_inproc_induct || g_in_inproc_induct) return false;
    if (!tctx_ || !tctx_->src_theory || !cand.splits.empty()) return false;
    auto inproc_induct_hook = side_engine_hooks().run_inproc_induct;
    if (!inproc_induct_hook) return false;

    int64_t budget_ms = 130;
    if (parent_timeout_ && parent_timeout_->has_timeout()) {
        int64_t rem = parent_timeout_->remaining_ms();
        if (rem < 100) return false;
        budget_ms = std::min<int64_t>(budget_ms, std::max<int64_t>(50, rem / 4));
    }
    if (timeout_ && timeout_->has_timeout()) {
        int64_t rem = timeout_->remaining_ms();
        if (rem < 60) return false;
        budget_ms = std::min<int64_t>(budget_ms, std::max<int64_t>(50, rem / 3));
    }

    // Layer 2 recursion guard: strictly prevents any nested FoSolver -> Induct -> FoSolver cycle!
    InprocInductGuard rec_guard;

    try {
        DefaultLogger logger;
        logger.set_loglevel(LogProxy::LOGLEVEL_OFF);
        OptionMap opts(logger, false);
        opts.set(smtlib::PRODUCE_MODELS, false);
        opts.set(smtlib::PRODUCE_PROOFS, false);
        opts.set(smtlib::PRODUCE_UNSAT_CORES, false);
        opts.set(smtlib::PRODUCE_INTERPOLANTS, false);
        opts.set(smtlib::MODEL_CHECK_MODE, false);
        opts.set(smtlib::PROOF_CHECK_MODE, false);
        opts.set(smtlib::STRICT_LOGIC_CHECK, false);
        opts.set(smtlib::SYGUS_INFERENCE, std::string("off"));
        opts.set(smtlib::INDUCT_MODE, std::string("off"));
        opts.set(smtlib::FMB_MODE, std::string("off"));
        opts.set(smtlib::FO_SUP_MODE, std::string("off"));

        HelixSolver ind_hs(opts);
        clone_theory_decls_for_fo(*tctx_->src_theory, ind_hs);

        Theory& dst = ind_hs.theory();
        TermTranslatorOptions topts;
        topts.expand_defined_funs = false;
        topts.preserve_annotations = false;
        topts.preserve_defined_sorts = false;
        TermTranslator cloner(*tctx_->src_theory, dst, topts);
        std::unordered_map<FoSymId, FunctionSymbol*> sk_funs;
        std::unordered_map<FoTermId, Term*> recon_cache;

        auto sort_for_fo = [&](FoSortId sid) -> Sort* {
            if (sid == kBoolSortId || sid == tctx_->bool_proxy_sort) return dst.bool_sort();
            if (sid >= tctx_->sort_to_helix.size() || !tctx_->sort_to_helix[sid]) return nullptr;
            return cloner.translate_sort(tctx_->sort_to_helix[sid]);
        };

        std::function<Term*(FoTermId)> recon_term = [&](FoTermId t) -> Term* {
            if (is_var(t) || t == kNullTerm) return nullptr;
            if (auto it = recon_cache.find(t); it != recon_cache.end()) return it->second;
            const FoSymId sid = arena_.sym_of(t);
            const FoSymInfo& si = arena_.sym_info(sid);
            if (si.is_aux_def) { recon_cache[t] = nullptr; return nullptr; }

            Term* res = nullptr;
            if (sid == tctx_->bool_true_sym) {
                res = dst.true_term();
            } else if (sid == tctx_->bool_false_sym) {
                res = dst.false_term();
            } else if (sid < tctx_->sym_to_helix_const.size() && tctx_->sym_to_helix_const[sid]) {
                res = cloner.translate_term(tctx_->sym_to_helix_const[sid]);
            } else {
                std::vector<Term*> cargs;
                auto fargs = arena_.args(t);
                cargs.reserve(fargs.size());
                for (FoTermId a : fargs) {
                    Term* ca = recon_term(a);
                    if (!ca) { recon_cache[t] = nullptr; return nullptr; }
                    cargs.push_back(ca);
                }
                if (sid < tctx_->sym_to_helix_fn.size() && tctx_->sym_to_helix_fn[sid]) {
                    FunctionSymbol* cfn = cloner.translate_fun(tctx_->sym_to_helix_fn[sid]);
                    if (cfn) res = dst.term(cfn, cargs);
                } else if (si.is_skolem) {
                    FunctionSymbol* sk_fn = nullptr;
                    if (auto sit = sk_funs.find(sid); sit != sk_funs.end()) {
                        sk_fn = sit->second;
                    } else {
                        std::vector<Sort*> ps;
                        ps.reserve(si.arg_sorts.size());
                        bool ok = true;
                        for (FoSortId as : si.arg_sorts) {
                            Sort* hs = sort_for_fo(as);
                            if (!hs) { ok = false; break; }
                            ps.push_back(hs);
                        }
                        Sort* rs = sort_for_fo(si.ret_sort);
                        if (ok && rs) {
                            std::string sk_name = "@fo_ind_sk_" + std::to_string(sid);
                            uint32_t salt = 0;
                            while (dst.get_function(sk_name, ps) != nullptr) {
                                sk_name = "@fo_ind_sk_" + std::to_string(sid) + "_" + std::to_string(++salt);
                            }
                            sk_fn = dst.declare_fun(sk_name, ps, rs);
                            sk_funs[sid] = sk_fn;
                        }
                    }
                    if (sk_fn) res = dst.term(sk_fn, cargs);
                }
            }
            recon_cache[t] = res;
            return res;
        };

        // Reconstruct the candidate ground clause `cand` into `goal_term` in `dst`.
        std::vector<Term*> lit_terms;
        lit_terms.reserve(cand.lits.size());
        for (const FoLit& l : cand.lits) {
            Term* hl = nullptr;
            if (l.is_eq) {
                Term* lt = recon_term(l.lhs);
                Term* rt = recon_term(l.rhs);
                if (!lt || !rt) return false;
                Term* eq = dst.mk_eq(lt, rt);
                hl = l.positive ? eq : dst.mk_not(eq);
            } else {
                Term* at = recon_term(l.lhs);
                if (!at) return false;
                hl = l.positive ? at : dst.mk_not(at);
            }
            lit_terms.push_back(hl);
        }
        Term* goal_term = (lit_terms.size() == 1) ? lit_terms[0] : dst.mk_or(lit_terms);
        if (!goal_term) return false;

        // Collect nullary constants appearing in `goal_term` so we also pull in relevant
        // ground hypotheses (e.g. `(>= n 0)`, `(P sk)`) from `orig_assertions_`.
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> goal_consts;
        {
            std::vector<const Term*> stk{goal_term};
            std::unordered_set<const Term*> vis;
            while (!stk.empty()) {
                const Term* t = stk.back();
                stk.pop_back();
                if (!t || !vis.insert(t).second) continue;
                if (t->is_application()) {
                    const auto* app = t->as_app();
                    if (app->num_params() == 0 && !app->function()->is_constructor()) {
                        goal_consts.insert(const_cast<Term*>(t));
                    }
                    for (Term* p : app->parameters()) stk.push_back(p);
                }
            }
        }

        // Collect sound subset of original input assertions into `ind_asserts`,
        // tracking exact 0-based `ind_to_orig` index mapping for UNSAT-core soundness!
        std::vector<Term*> ind_asserts;
        std::vector<uint32_t> ind_to_orig;
        ind_asserts.reserve(orig_assertions_.size() + 1);
        ind_to_orig.reserve(orig_assertions_.size());

        auto mentions_goal_const = [&](const Term* root) -> bool {
            std::vector<const Term*> stk{root};
            std::unordered_set<const Term*> vis;
            while (!stk.empty()) {
                const Term* t = stk.back();
                stk.pop_back();
                if (!t || !vis.insert(t).second) continue;
                if (goal_consts.count(const_cast<Term*>(t))) return true;
                if (t->is_application()) {
                    for (Term* p : t->as_app()->parameters()) stk.push_back(p);
                } else if (t->is_annotated()) {
                    stk.push_back(t->as_annot()->subterm());
                }
            }
            return false;
        };

        auto is_int_order_guard = [](const Term* t) noexcept {
            t = fo_unwrap_annot(const_cast<Term*>(t));
            if (!t || !t->is_application()) return false;
            const auto* app = t->as_app();
            if (app->function()->name() == smtlib::NOT && app->num_params() == 1) {
                t = fo_unwrap_annot(app->parameters()[0]);
                if (!t || !t->is_application()) return false;
                app = t->as_app();
            }
            if (!app->function()->is_intern() || app->num_params() != 2) return false;
            const std::string_view nm = app->function()->name();
            if (nm != smtlib::LT && nm != smtlib::LEQ && nm != smtlib::GT && nm != smtlib::GEQ) {
                return false;
            }
            return app->parameters()[0]->sort()->real_sort()->is_int_sort();
        };

        for (size_t i = 0; i < orig_assertions_.size() && ind_asserts.size() < 64; ++i) {
            Term* a = orig_assertions_[i];
            if (!a) continue;
            Term* ua = fo_unwrap_annot(a);
            if (!ua) continue;
            if (is_top_negated_universal_or_exists(ua)) continue;
            const bool is_q = term_contains_quantifier(ua);
            Term* cloned = cloner.translate_term(ua);
            if (!cloned || cloned == goal_term) continue;
            const uint32_t orig_ai =
                (!origin_map_.empty() && i < origin_map_.size())
                    ? origin_map_[i]
                    : static_cast<uint32_t>(i);
            if (is_q) {
                ind_asserts.push_back(cloned);
                ind_to_orig.push_back(orig_ai);
            } else if (is_int_order_guard(cloned) && mentions_goal_const(cloned)) {
                // Pull in Int lower/upper bound hints on goal constants (e.g. `(>= k 0)`),
                // without polluting ADT goals with uninterpreted predicates like `(Tag a)` or `(= a b)`!
                ind_asserts.push_back(cloned);
                ind_to_orig.push_back(orig_ai);
            } else if (!mentions_goal_const(cloned) &&
                       cloned->is_application() &&
                       cloned->as_app()->function()->name() == smtlib::EQUALS) {
                // Pull in ground recursive base-case equations like `(= (sum 0) 0)`!
                ind_asserts.push_back(cloned);
                ind_to_orig.push_back(orig_ai);
            }
        }
        if (ind_asserts.empty()) return false;

        const uint32_t goal_idx = static_cast<uint32_t>(ind_asserts.size());
        ind_asserts.push_back(goal_term);

        InprocInductRequest ireq;
        ireq.subgoal_timeout_ms = 55;
        ireq.deep_subgoal_timeout_ms = 55;
        ireq.max_depth = 1;
        ireq.max_candidates = 6;
        ireq.max_subgoal_calls = 32;
        ireq.enable_quickcheck = true;

        TimeoutHandler ind_to;
        ind_to.set_timeout_ms(budget_ms);
        InprocInductResult ind_out = inproc_induct_hook(ind_hs, ind_asserts, ireq, &ind_to);

        // Case B: InductSolver proved `Axioms ∧ C => UNSAT`!
        if (ind_out.status == LBool::UNSAT) {
            ++stats_.inproc_induct_refutations;
            stats_.inproc_induct_lemmas += ind_out.proved_lemmas.size();

            std::vector<uint32_t> remapped_ax;
            bool used_goal = false;
            for (uint32_t u : ind_out.used_assertion_indices) {
                if (u < goal_idx) {
                    remapped_ax.push_back(ind_to_orig[u]);
                } else if (u == goal_idx) {
                    used_goal = true;
                }
            }
            std::sort(remapped_ax.begin(), remapped_ax.end());
            remapped_ax.erase(std::unique(remapped_ax.begin(), remapped_ax.end()), remapped_ax.end());

            // 100% sound UNSAT core: union(remapped induct axioms, C.origins when goal used).
            unsat_origins_ = remapped_ax;
            if (used_goal || unsat_origins_.empty()) {
                unsat_origins_ = merge_origins(unsat_origins_, cand.origins);
            }

            if (proof_) {
                std::vector<uint32_t> ax_pids;
                for (uint32_t oi : remapped_ax) {
                    if (orig_assert_to_pid_) {
                        if (auto pit = orig_assert_to_pid_->find(oi); pit != orig_assert_to_pid_->end()) {
                            ax_pids.push_back(pit->second);
                            continue;
                        }
                    }
                    ax_pids.push_back(proof_->record_custom_step(
                        "axiom", {}, "$true", oi));
                }
                std::vector<uint32_t> ref_parents = ax_pids;
                if (!ind_out.proved_lemmas.empty()) {
                    std::vector<FoLit> llits;
                    uint32_t lpid = kNoProofStep;
                    if (translate_induct_lemma_to_fo(ind_out.proved_lemmas.back(), llits)) {
                        lpid = proof_->record_step("inproc_induction_lemma", ax_pids, llits);
                    } else {
                        lpid = proof_->record_custom_step(
                            "inproc_induction_lemma", ax_pids, "$true");
                    }
                    ref_parents = {lpid};
                }
                if (cand.proof_id != kNoProofStep) ref_parents.push_back(cand.proof_id);
                uint32_t rpid = proof_->record_step("inproc_induction", std::move(ref_parents), {});
                proof_->set_refutation(rpid);
            }
            return true;
        }

        // Case A: InductSolver proved reusable closed universal lemma(s) from `ind_asserts`!
        // Clausify/translate each lemma and inject it into FoSolver with exact sound origins
        // (union of `ind_to_orig` and `cand.origins` so UNSAT cores & proof DAGs stay 100% sound!).
        if (!ind_out.proved_lemmas.empty()) {
            std::vector<uint32_t> ax_origins = merge_origins(ind_to_orig, cand.origins);

            std::vector<uint32_t> ax_pids;
            if (proof_) {
                for (uint32_t oi : ind_to_orig) {
                    if (orig_assert_to_pid_) {
                        if (auto pit = orig_assert_to_pid_->find(oi); pit != orig_assert_to_pid_->end()) {
                            ax_pids.push_back(pit->second);
                        }
                    }
                }
                if (cand.proof_id != kNoProofStep) {
                    ax_pids.push_back(cand.proof_id);
                }
            }

            const size_t max_inj = std::min<size_t>(ind_out.proved_lemmas.size(), 4);
            for (size_t li = 0; li < max_inj; ++li) {
                std::vector<FoLit> lemma_lits;
                if (translate_induct_lemma_to_fo(ind_out.proved_lemmas[li], lemma_lits)) {
                    ++stats_.inproc_induct_lemmas;
                    if (ingest_clause(std::move(lemma_lits), {}, ax_origins, /*allow_split=*/true,
                                      /*goal_dist=*/0, kNoProofStep, "inproc_induction_lemma",
                                      proof_ ? &ax_pids : nullptr)) {
                        return true;
                    }
                }
            }
        }
    } catch (const std::exception&) {
        return false;
    }
    return false;
}


bool SaturationEngine::check_inproc_induct_candidates() {
    if (!cfg_.enable_inproc_induct || g_in_inproc_induct) return false;
    if (!induct_state_ || induct_state_->triggers_used >= InprocInductState::kMaxTriggersPerSolve) {
        return false;
    }

    // Pick best untried live candidate (prefer derived unit clauses with smallest weight!).
    uint32_t best_cid = kNoClause;
    bool best_derived = false;
    size_t best_lits = 99;
    uint32_t best_w = UINT32_MAX;
    uint64_t best_hash = 0;

    for (uint32_t cid : induct_cand_cids_) {
        const FoClause* c = clauses_[cid].get();
        if (!c || c->is_dead || c->is_backup || !c->splits.empty()) continue;
        const uint64_t h = hash_clause_lits(c->lits);
        if (induct_state_->tried_hashes.count(h)) continue;
        const bool is_der = (c->age >= stats_.input_clauses);
        if (best_cid == kNoClause ||
            (is_der && !best_derived) ||
            (is_der == best_derived && c->lits.size() < best_lits) ||
            (is_der == best_derived && c->lits.size() == best_lits && c->weight < best_w)) {
            best_cid = cid;
            best_derived = is_der;
            best_lits = c->lits.size();
            best_w = c->weight;
            best_hash = h;
        }
    }
    if (best_cid == kNoClause) return false;

    induct_state_->tried_hashes.insert(best_hash);
    ++induct_state_->triggers_used;
    ++stats_.inproc_induct_triggers;
    return run_inproc_induction(*clauses_[best_cid]);
}


} // namespace helix::fo::detail
