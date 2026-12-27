#include "theory/quant/sygus_inst.hpp"

#include "convert/clausifier.hpp"
#include "logic/bigint.hpp"
#include "logic/rational.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "model/model.hpp"
#include "proof/resolute_rules.hpp"
#include "sygus/sygus_eval.hpp"
#include "sygus/sygus_grammar.hpp"
#include "sygus/sygus_grammar_cons.hpp"
#include "sygus/sygus_grammar_norm.hpp"
#include "theory/quant/quantifier_theory.hpp"

#include <algorithm>
#include <limits>
#include <unordered_map>

namespace helix {

namespace {

bool sort_contains_fp(const Sort* s) noexcept {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    if (rs->is_fp_sort() || rs->is_rm_sort()) return true;
    for (const Sort* a : rs->args()) {
        if (sort_contains_fp(a)) return true;
    }
    return false;
}

bool term_contains_fp(const Term* root) {
    if (!root) return false;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> st{root};
    while (!st.empty()) {
        const Term* t = st.back();
        st.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (sort_contains_fp(t->sort())) return true;
        switch (t->kind()) {
            case TermKind::Application:
                for (Term* p : t->as_app()->parameters()) st.push_back(p);
                break;
            case TermKind::Let:
                st.push_back(t->as_let()->subterm());
                for (Term* v : t->as_let()->values()) st.push_back(v);
                break;
            case TermKind::Quantified:
                for (TermVariable* tv : t->as_quant()->variables()) {
                    if (sort_contains_fp(tv->sort())) return true;
                }
                st.push_back(t->as_quant()->subformula());
                break;
            case TermKind::Annotated:
                st.push_back(t->as_annot()->subterm());
                break;
            case TermKind::Lambda:
                st.push_back(t->as_lambda()->subterm());
                break;
            case TermKind::Match:
                st.push_back(t->as_match()->data_term());
                for (const auto& c : t->as_match()->cases()) st.push_back(c.body);
                break;
            default:
                break;
        }
    }
    return false;
}

bool is_internal_proxy_fun(const FunctionSymbol* fn) noexcept {
    if (!fn) return true;
    if (fn->is_model_value()) return true;
    std::string_view nm = fn->name();
    return !nm.empty() && nm[0] == '@';
}

// Identifies internal Clausifier/theory auxiliary symbols that may depend on Skolems
// (excludes user existential @skolem. symbols).
bool is_theory_split_aux_fun(const FunctionSymbol* fn) noexcept {
    if (!fn) return false;
    std::string_view nm = fn->name();
    if (nm.empty() || nm[0] != '@') return false;
    if (nm.starts_with("@skolem.")) return false;
    return nm.starts_with("@str_sk_") || nm.starts_with("@div") || nm.starts_with("@to_int") ||
           nm.starts_with("@ite.") || nm.starts_with("@bvbit") || nm.starts_with("@pb_aux.") ||
           nm.starts_with("@nl") || nm.starts_with("@AUX") || nm.starts_with("@sygus_");
}

bool term_contains_theory_split_aux(const Term* root) {
    if (!root) return false;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> st{root};
    while (!st.empty()) {
        const Term* t = st.back();
        st.pop_back();
        if (!t || !vis.insert(t).second) continue;
        switch (t->kind()) {
            case TermKind::Application: {
                const auto* app = t->as_app();
                if (is_theory_split_aux_fun(app->function())) return true;
                for (Term* p : app->parameters()) st.push_back(p);
                break;
            }
            case TermKind::Let:
                st.push_back(t->as_let()->subterm());
                for (Term* v : t->as_let()->values()) st.push_back(v);
                break;
            case TermKind::Quantified:
                st.push_back(t->as_quant()->subformula());
                break;
            case TermKind::Annotated:
                st.push_back(t->as_annot()->subterm());
                break;
            case TermKind::Lambda:
                st.push_back(t->as_lambda()->subterm());
                break;
            case TermKind::Match:
                st.push_back(t->as_match()->data_term());
                for (const auto& c : t->as_match()->cases()) st.push_back(c.body);
                break;
            default:
                break;
        }
    }
    return false;
}

bool term_has_internal_proxy(const Term* root) {
    if (!root) return false;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> st{root};
    while (!st.empty()) {
        const Term* t = st.back();
        st.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_quantified() || t->is_lambda() || t->is_match()) return true;
        if (t->is_application()) {
            const auto* app = t->as_app();
            if (is_internal_proxy_fun(app->function())) return true;
            for (Term* p : app->parameters()) st.push_back(p);
        } else if (t->is_let()) {
            st.push_back(t->as_let()->subterm());
            for (Term* v : t->as_let()->values()) st.push_back(v);
        } else if (t->is_annotated()) {
            st.push_back(t->as_annot()->subterm());
        }
    }
    return false;
}

bool is_minimal_ground_term(const Term* t) noexcept {
    if (!t) return false;
    if (t->is_constant()) return true;
    if (t->is_application()) {
        const auto* app = t->as_app();
        if (app->num_params() == 0) return true;
        // Treat negative numeral (- c) as atomic constant.
        if (app->function()->name() == smtlib::MINUS && app->num_params() == 1 &&
            app->param(0)->is_constant()) {
            return true;
        }
    }
    return false;
}

// Checks whether the unshared AST tree size of `root` is within `limit` nodes.
// Used to avoid exponential unmemoized tree evaluation on deeply shared let-expanded DAGs.
bool has_small_tree_size(const Term* root, size_t limit) {
    if (!root) return true;
    size_t visited = 0;
    std::vector<const Term*> st{root};
    while (!st.empty()) {
        const Term* t = st.back();
        st.pop_back();
        if (!t) continue;
        if (++visited > limit) return false;
        switch (t->kind()) {
            case TermKind::Application:
                for (Term* p : t->as_app()->parameters()) st.push_back(p);
                break;
            case TermKind::Let:
                st.push_back(t->as_let()->subterm());
                for (Term* v : t->as_let()->values()) st.push_back(v);
                break;
            case TermKind::Annotated:
                st.push_back(t->as_annot()->subterm());
                break;
            case TermKind::Quantified:
            case TermKind::Lambda:
            case TermKind::Match:
                return false;
            default:
                break;
        }
    }
    return true;
}

} // namespace

SygusInstEngine::SygusInstEngine(QuantifierTheory& qt, DPLLEngine& engine, CClosure& cc,
                                 LinArSolve& linar, Clausifier& clausifier)
    : qt_(qt),
      engine_(engine),
      th_(engine.smt_theory()),
      cc_(cc),
      linar_(linar),
      clausifier_(clausifier),
      rewriter_(engine.smt_theory(), sygus::RewriteLevel::EXTENDED) {}

SygusInstEngine::~SygusInstEngine() = default;

bool SygusInstEngine::is_verified() const noexcept {
    if (!verified_) return false;
    if (verified_trail_ != engine_.trail().size() ||
        verified_atoms_ != engine_.all_atoms().size() ||
        verified_epoch_ != cc_.merge_epoch()) {
        return false;
    }
    if (linar_.has_pending_suggestion() ||
        linar_.has_non_integral_int_var() ||
        (linar_.nl_has_constraints() && !linar_.nl_all_satisfied())) {
        return false;
    }
    return true;
}

void SygusInstEngine::invalidate_verified() noexcept {
    verified_ = false;
    verified_epoch_ = UINT64_MAX;
}

bool SygusInstEngine::is_sygus_inst_skolem(const FunctionSymbol* fn) const noexcept {
    if (!fn) return false;
    return sygus_inst_skolems_.count(fn) > 0 || sygus_inst_ce_funs_.count(fn) > 0;
}

bool SygusInstEngine::term_contains_sygus_inst_skolem(const Term* root) const {
    if (!root || (sygus_inst_skolems_.empty() && sygus_inst_ce_funs_.empty())) return false;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> st{root};
    while (!st.empty()) {
        const Term* t = st.back();
        st.pop_back();
        if (!t || !vis.insert(t).second) continue;
        switch (t->kind()) {
            case TermKind::Application: {
                const auto* app = t->as_app();
                if (is_sygus_inst_skolem(app->function())) return true;
                for (Term* p : app->parameters()) st.push_back(p);
                break;
            }
            case TermKind::Let:
                st.push_back(t->as_let()->subterm());
                for (Term* v : t->as_let()->values()) st.push_back(v);
                break;
            case TermKind::Quantified:
                st.push_back(t->as_quant()->subformula());
                break;
            case TermKind::Annotated:
                st.push_back(t->as_annot()->subterm());
                break;
            case TermKind::Lambda:
                st.push_back(t->as_lambda()->subterm());
                break;
            case TermKind::Match:
                st.push_back(t->as_match()->data_term());
                for (const auto& c : t->as_match()->cases()) st.push_back(c.body);
                break;
            default:
                break;
        }
    }
    return false;
}

void SygusInstEngine::ensure_entry_slot(size_t qidx) {
    while (entries_.size() <= qidx) {
        entries_.push_back(std::make_unique<QuantInstEntry>());
    }
}

void SygusInstEngine::collect_grammar_seeds(Term* body,
                                            const std::vector<TermVariable*>& vars,
                                            std::vector<Term*>& out_terms,
                                            std::vector<FunctionSymbol*>& out_funs) const {
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_terms;
    std::unordered_set<FunctionSymbol*> seen_funs;
    std::unordered_map<Sort*, size_t> per_sort_count;
    constexpr size_t kMaxTermsPerSort = 32;
    constexpr size_t kMaxExtraFuns = 16;

    auto add_seed_term = [&](Term* t) {
        if (!t || t->is_variable() || !t->free_vars().empty()) return;
        if (t->is_annotated()) t = t->as_annot()->subterm();
        if (!t || t->is_quantified() || t->is_lambda() || t->is_match()) return;
        if (term_contains_sygus_inst_skolem(t) || term_has_internal_proxy(t)) return;
        Sort* rs = t->sort()->real_sort();
        if (per_sort_count[rs] >= kMaxTermsPerSort) return;
        if (seen_terms.insert(t).second) {
            out_terms.push_back(t);
            ++per_sort_count[rs];
        }
    };

    auto add_seed_fun = [&](FunctionSymbol* fn) {
        if (!fn || fn->num_params() == 0 || fn->num_params() > 3) return;
        if (fn->is_intern() || fn->is_constructor() || fn->is_selector() ||
            fn->is_tester() || fn->is_defined() || is_internal_proxy_fun(fn) ||
            is_sygus_inst_skolem(fn)) {
            return;
        }
        if (out_funs.size() >= kMaxExtraFuns) return;
        if (seen_funs.insert(fn).second) {
            out_funs.push_back(fn);
        }
    };

    const bool want_in =
        (cfg_.scope == SygusInstScope::IN || cfg_.scope == SygusInstScope::BOTH);
    const bool want_out =
        (cfg_.scope == SygusInstScope::OUT || cfg_.scope == SygusInstScope::BOTH);
    const bool sel_min =
        (cfg_.term_sel == SygusInstTermSel::MIN || cfg_.term_sel == SygusInstTermSel::BOTH);
    const bool sel_max =
        (cfg_.term_sel == SygusInstTermSel::MAX || cfg_.term_sel == SygusInstTermSel::BOTH);

    auto collect_from_term = [&](Term* root) {
        if (!root) return;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
        std::vector<Term*> st{root};
        while (!st.empty()) {
            Term* t = st.back();
            st.pop_back();
            if (!t || !vis.insert(t).second) continue;
            if (t->is_annotated()) {
                st.push_back(t->as_annot()->subterm());
                continue;
            }
            if (t->is_let()) {
                st.push_back(t->as_let()->subterm());
                for (Term* v : t->as_let()->values()) st.push_back(v);
                continue;
            }
            if (t->is_quantified() || t->is_lambda() || t->is_match()) continue;

            if (t->is_application()) {
                add_seed_fun(t->as_app()->function());
            }

            const bool is_ground = t->free_vars().empty() && !t->is_variable();
            if (is_ground) {
                if (sel_max && !t->sort()->is_bool_sort()) {
                    add_seed_term(t);
                    if (!sel_min) continue; // MAX only: stop descending into maximal ground subtree.
                }
                if (sel_min && is_minimal_ground_term(t) && !t->sort()->is_bool_sort()) {
                    add_seed_term(t);
                    continue;
                }
            }
            if (t->is_application()) {
                for (Term* p : t->as_app()->parameters()) st.push_back(p);
            }
        }
    };

    if (want_in && body) {
        collect_from_term(body);
    }

    // Active CClosure and LinAr ground terms (OUT / BOTH, plus fallback for uninterpreted sorts).
    std::unordered_set<Sort*> needed_uninterp_sorts;
    for (TermVariable* v : vars) {
        Sort* rs = v->sort()->real_sort();
        if (!rs->is_bool_sort() && !rs->is_int_sort() && !rs->is_real_sort() &&
            !rs->is_bitvec_sort() && !rs->is_fp_sort() && !rs->is_rm_sort() &&
            !rs->is_string_sort() && !rs->is_array_sort() && !rs->is_datatype_sort() &&
            !rs->is_finite_field_sort()) {
            if (per_sort_count[rs] == 0) needed_uninterp_sorts.insert(rs);
        }
    }

    if (want_out || !needed_uninterp_sorts.empty()) {
        for (CCTerm* ct : cc_.all_terms()) {
            if (!ct) continue;
            Term* ft = ct->flat_term();
            if (!ft || !ft->free_vars().empty() || ft->is_quantified()) continue;
            if (term_contains_sygus_inst_skolem(ft) || term_has_internal_proxy(ft)) continue;
            if (ft->is_application()) {
                if (want_out) add_seed_fun(ft->as_app()->function());
            }
            Sort* rs = ft->sort()->real_sort();
            if (!want_out && !needed_uninterp_sorts.count(rs)) continue;
            if (ft->sort()->is_bool_sort()) continue;
            if (sel_max || is_minimal_ground_term(ft)) {
                add_seed_term(ft);
            } else if (sel_min) {
                collect_from_term(ft);
            }
        }
    }

    if (want_out) {
        for (LinVar* lv : linar_.vars()) {
            if (!lv || lv->is_slack || !lv->term) continue;
            Term* lt = lv->term;
            if (!lt->free_vars().empty() || term_contains_sygus_inst_skolem(lt) ||
                term_has_internal_proxy(lt)) {
                continue;
            }
            if (sel_max || is_minimal_ground_term(lt)) {
                add_seed_term(lt);
            }
        }
    }

    // Theory special constants per bound variable sort.
    std::unordered_set<Sort*> var_sorts;
    for (TermVariable* v : vars) var_sorts.insert(v->sort()->real_sort());
    for (Sort* s : var_sorts) {
        if (s->is_int_sort()) {
            add_seed_term(th_.numeral(int64_t{0}, s));
            add_seed_term(th_.numeral(int64_t{1}, s));
            add_seed_term(th_.numeral(int64_t{-1}, s));
        } else if (s->is_real_sort()) {
            add_seed_term(th_.constant(Rational::zero(), s));
            add_seed_term(th_.constant(Rational::one(), s));
            add_seed_term(th_.constant(Rational::mone(), s));
        } else if (s->is_fp_sort()) {
            const uint32_t eb = s->fp_exp_width();
            const uint32_t sb = s->fp_sig_width();
            const BigInt one_bits = (BigInt::pow2(eb - 1) - BigInt::one()) << (sb - 1);
            const BigInt sign_bit = BigInt::pow2(eb + sb - 1);
            add_seed_term(th_.fp_const(sign_bit | one_bits, eb, sb)); // -1.0
        }
    }
}

bool SygusInstEngine::ensure_initialized(size_t qidx) {
    ensure_entry_slot(qidx);
    QuantInstEntry& entry = *entries_[qidx];
    if (entry.initialized) return !entry.skipped_non_wf;

    // Copy QuantEntry fields BEFORE calling clausifier_.add_derived_formula() since nested
    // quantifiers may push to qt_.quants_ and reallocate it.
    const auto& qe = qt_.quants_[qidx];
    if (qe.vars.empty() || qe.body == th_.true_term() ||
        term_contains_sygus_inst_skolem(qe.body)) {
        entry.initialized = true;
        entry.skipped_non_wf = true;
        init_trail_.push_back(qidx);
        return false;
    }

    const Literal guard_lit = qe.guard_lit;
    Term* const body = qe.body;
    const std::vector<TermVariable*> vars_copy = qe.vars;
    const SourceAnnotation* const source = qe.source;

    // Collect ground seeds according to :sygus-inst-scope and :sygus-inst-term-sel.
    std::vector<Term*> seed_terms;
    std::vector<FunctionSymbol*> seed_funs;
    collect_grammar_seeds(body, vars_copy, seed_terms, seed_funs);
    const size_t seed_count = seed_terms.size();

    sygus::GrammarConsOptions gopts;
    gopts.mode = sygus::GrammarConsMode::ANY_CONST;
    gopts.extra_terms = std::move(seed_terms);
    gopts.extra_funs = std::move(seed_funs);
    gopts.use_disj = false;
    gopts.add_bv_special_consts = true;
    gopts.include_nonlinear = th_.logic().is_nonlinear_arithmetic();

    sygus::RewriteFn rw_fn = [this](Term* t) -> Term* { return rewriter_.rewrite(t); };
    const uint32_t max_term_size = (vars_copy.size() > 6 || seed_count > 16) ? 4u : 5u;

    // Share one grammar + enumerator per unique bound-variable sort.
    std::unordered_map<Sort*, size_t> sort_to_idx;
    std::vector<std::unique_ptr<sygus::SygusEnumerator>> sort_enums;
    std::vector<size_t> var_sort_idx;
    var_sort_idx.reserve(vars_copy.size());
    for (TermVariable* v : vars_copy) {
        if (engine_.is_termination_requested()) {
            return false;
        }
        Sort* rs = v->sort()->real_sort();
        auto it = sort_to_idx.find(rs);
        if (it != sort_to_idx.end()) {
            var_sort_idx.push_back(it->second);
            continue;
        }
        // Enable disjunctive connectives only for Bool targets with compact seed sets;
        // for non-Bool sorts, ground model values never require top-level ITE branching.
        gopts.use_disj = rs->is_bool_sort() && (seed_count <= 16);
        sygus::SygusGrammar g =
            sygus::SygusGrammarCons::mk_default_grammar(th_, v->sort(), {}, gopts);
        sygus::SygusGrammarNorm::normalize(th_, g, rw_fn, /*minimize=*/true);
        if (!g.is_well_founded()) {
            entry.initialized = true;
            entry.skipped_non_wf = true;
            init_trail_.push_back(qidx);
            return false;
        }
        sygus::EnumOptions eopts;
        eopts.rewriter = rw_fn;
        eopts.enable_symmetry_breaking = true;
        eopts.enum_any_const_holes = false;
        eopts.any_const_per_size_budget = 4;
        eopts.max_size = max_term_size;
        const size_t si = sort_enums.size();
        sort_enums.push_back(std::make_unique<sygus::SygusEnumerator>(th_, g, std::move(eopts)));
        sort_to_idx.emplace(rs, si);
        var_sort_idx.push_back(si);
    }

    entry.initialized = true;
    entry.skipped_non_wf = false;
    entry.body_is_small_tree = has_small_tree_size(body, 512);
    entry.sort_enums = std::move(sort_enums);
    entry.sort_terms.assign(entry.sort_enums.size(), {});
    entry.var_sort_idx = std::move(var_sort_idx);
    entry.window_budget = (vars_copy.size() > 6) ? 8u : 12u;
    entry.inst_count = 0;
    entry.satisfied = false;
    init_trail_.push_back(qidx);

    // Counterexample encoding: ce_lit /\ guard_lit => ~P(k_1..k_n).
    // Disabled when proof generation is active (to avoid ORACLE leaves in Resolute proofs)
    // or when body contains FP terms (where DPLLEngine lacks a symbolic FP solver) or nested quants.
    const bool allow_ce_lit = !engine_.is_proof_generation_enabled() &&
                              !term_contains_quantifier(body) &&
                              !term_contains_fp(body);
    if (allow_ce_lit) {
        FunctionSymbol* ce_fn = th_.get_or_create_fresh_aux_fun("@sygus_ce", {}, th_.bool_sort());
        Term* ce_term = th_.term(ce_fn);
        sygus_inst_ce_funs_.insert(ce_fn);
        ce_fun_trail_.push_back(ce_fn);

        std::vector<Term*> skolems;
        std::vector<FunctionSymbol*> skolem_funs;
        skolems.reserve(vars_copy.size());
        skolem_funs.reserve(vars_copy.size());
        std::unordered_map<TermVariable*, Term*> sk_subst;
        sk_subst.reserve(vars_copy.size() * 2 + 1);
        for (TermVariable* v : vars_copy) {
            FunctionSymbol* sk_fn =
                th_.get_or_create_fresh_aux_fun("@sygus_sk", {}, v->sort()->real_sort());
            Term* sk_term = th_.term(sk_fn);
            sygus_inst_skolems_.insert(sk_fn);
            skolem_trail_.push_back(sk_fn);
            skolems.push_back(sk_term);
            skolem_funs.push_back(sk_fn);
            sk_subst[v] = sk_term;
        }

        snapshot_user_aux_funs();
        const size_t atoms_before = engine_.all_atoms().size();
        Literal ce_lit = clausifier_.to_literal(ce_term, nullptr);
        if (!ce_lit.is_null()) {
            // Prefer polarity true on ce_lit (preferred_sign == false selects positive atom).
            engine_.set_preferred_sign(ce_lit.get_atom(), ce_lit.is_negated());
            engine_.bump_atom_activity(ce_lit.get_atom());

            entry.has_ce_lit = true;
            entry.ce_lit = ce_lit;
            entry.ce_term = ce_term;
            entry.ce_fun = ce_fn;
            entry.skolems = std::move(skolems);
            entry.skolem_funs = std::move(skolem_funs);

            Term* body_k = substitute_term(th_, body, sk_subst);
            Term* guard_f = guard_lit.get_smt_formula(th_);
            Term* prem = (guard_f == th_.true_term()) ? ce_term : th_.mk_and(guard_f, ce_term);
            Term* ce_formula = th_.mk_implies(prem, th_.mk_not(body_k));
            clausifier_.add_derived_formula(ce_formula, source, ResoluteRule::ORACLE, "sygusInstCe");
        }
        record_ce_created_atoms_and_aux(atoms_before);
    }

    return true;
}

void SygusInstEngine::snapshot_user_aux_funs() {
    const auto& all_atoms = engine_.all_atoms();
    auto collect_aux = [&](const Term* root) {
        if (!root) return;
        std::unordered_set<const Term*> vis;
        std::vector<const Term*> st{root};
        while (!st.empty()) {
            const Term* t = st.back();
            st.pop_back();
            if (!t || !vis.insert(t).second) continue;
            switch (t->kind()) {
                case TermKind::Application: {
                    const auto* app = t->as_app();
                    const FunctionSymbol* fn = app->function();
                    if (is_theory_split_aux_fun(fn) && !is_sygus_inst_skolem(fn)) {
                        user_aux_funs_.insert(fn);
                    }
                    for (Term* p : app->parameters()) st.push_back(p);
                    break;
                }
                case TermKind::Let:
                    st.push_back(t->as_let()->subterm());
                    for (Term* v : t->as_let()->values()) st.push_back(v);
                    break;
                case TermKind::Annotated:
                    st.push_back(t->as_annot()->subterm());
                    break;
                case TermKind::Quantified:
                    st.push_back(t->as_quant()->subformula());
                    break;
                case TermKind::Lambda:
                    st.push_back(t->as_lambda()->subterm());
                    break;
                case TermKind::Match:
                    st.push_back(t->as_match()->data_term());
                    for (const auto& c : t->as_match()->cases()) st.push_back(c.body);
                    break;
                default:
                    break;
            }
        }
    };
    for (; scanned_user_atoms_ < all_atoms.size(); ++scanned_user_atoms_) {
        DPLLAtom* a = all_atoms[scanned_user_atoms_];
        if (!a || ce_created_atoms_.count(a) > 0) continue;
        Term* f = a->get_smt_formula(th_);
        if (f && !term_contains_sygus_inst_skolem(f)) {
            collect_aux(f);
        }
    }
}

void SygusInstEngine::record_ce_created_atoms_and_aux(size_t atoms_before) {
    const auto& all_atoms = engine_.all_atoms();
    for (size_t ai = atoms_before; ai < all_atoms.size(); ++ai) {
        DPLLAtom* a = all_atoms[ai];
        if (!a) continue;
        if (ce_created_atoms_.insert(a).second) {
            ce_atom_trail_.push_back(a);
        }
        Term* f = a->get_smt_formula(th_);
        if (!f) continue;
        std::unordered_set<const Term*> vis;
        std::vector<const Term*> st{f};
        while (!st.empty()) {
            const Term* t = st.back();
            st.pop_back();
            if (!t || !vis.insert(t).second) continue;
            switch (t->kind()) {
                case TermKind::Application: {
                    const auto* app = t->as_app();
                    const FunctionSymbol* fn = app->function();
                    if (is_theory_split_aux_fun(fn) && !is_sygus_inst_skolem(fn) &&
                        user_aux_funs_.count(fn) == 0) {
                        if (sygus_inst_skolems_.insert(fn).second) {
                            skolem_trail_.push_back(fn);
                        }
                    }
                    for (Term* p : app->parameters()) st.push_back(p);
                    break;
                }
                case TermKind::Let:
                    st.push_back(t->as_let()->subterm());
                    for (Term* v : t->as_let()->values()) st.push_back(v);
                    break;
                case TermKind::Annotated:
                    st.push_back(t->as_annot()->subterm());
                    break;
                case TermKind::Quantified:
                    st.push_back(t->as_quant()->subformula());
                    break;
                case TermKind::Lambda:
                    st.push_back(t->as_lambda()->subterm());
                    break;
                case TermKind::Match:
                    st.push_back(t->as_match()->data_term());
                    for (const auto& c : t->as_match()->cases()) st.push_back(c.body);
                    break;
                default:
                    break;
            }
        }
    }
    scanned_user_atoms_ = all_atoms.size();
}

int32_t SygusInstEngine::compute_first_skolem_decision_level() const {
    int32_t first_lvl = std::numeric_limits<int32_t>::max();
    for (Literal lit : engine_.trail()) {
        DPLLAtom* a = lit.get_atom();
        if (!a || a->decide_level <= 0) continue;
        // Decision literal iff it has neither clause explanation nor lazy theory explanation.
        if (a->explanation != nullptr || a->lazy_theory != nullptr) continue;
        if (ce_created_atoms_.count(a) > 0) {
            first_lvl = std::min(first_lvl, a->decide_level);
            continue;
        }
        Term* f = a->get_smt_formula(th_);
        if (!f || term_contains_sygus_inst_skolem(f) || term_contains_theory_split_aux(f)) {
            first_lvl = std::min(first_lvl, a->decide_level);
        }
    }
    return first_lvl;
}

bool SygusInstEngine::is_ce_lit_soundly_falsified(Literal ce_lit,
                                                  int32_t first_skolem_dec_level) const noexcept {
    if (ce_lit.is_null() || !engine_.is_false(ce_lit)) return false;
    DPLLAtom* a = ce_lit.get_atom();
    if (!a) return false;
    if (a->decide_level == 0) return true;
    // Must be propagated (not a decision) and strictly before any Skolem/ce decision level.
    const bool is_propagated = (a->explanation != nullptr || a->lazy_theory != nullptr);
    return is_propagated && a->decide_level < first_skolem_dec_level;
}

bool SygusInstEngine::emit_eval_unfolding(Literal guard_lit, Literal ce_lit,
                                          const std::vector<Term*>& skolems,
                                          const std::vector<Term*>& tuple,
                                          const SourceAnnotation* source,
                                          QuantInstEntry& entry) {
    if (!entry.has_ce_lit || skolems.size() != tuple.size() || skolems.empty()) return false;
    std::vector<Term*> eqs;
    eqs.reserve(skolems.size());
    for (size_t i = 0; i < skolems.size(); ++i) {
        eqs.push_back(th_.mk_eq(skolems[i], tuple[i]));
    }
    Term* conj = (eqs.size() == 1) ? eqs[0] : th_.mk_and(eqs);
    if (!entry.eval_blocked_seen.insert(conj).second) return false;

    Term* guard_f = guard_lit.get_smt_formula(th_);
    Term* ce_f = ce_lit.get_smt_formula(th_);
    Term* prem = (guard_f == th_.true_term()) ? ce_f : th_.mk_and(guard_f, ce_f);
    Term* lemma = th_.mk_implies(prem, th_.mk_not(conj));
    snapshot_user_aux_funs();
    const size_t atoms_before = engine_.all_atoms().size();
    clausifier_.add_derived_formula(lemma, source, ResoluteRule::ORACLE, "sygusInstEval");
    record_ce_created_atoms_and_aux(atoms_before);
    return true;
}

Literal SygusInstEngine::get_suggestion() const noexcept {
    if (!cfg_.active || pending_ce_suggestion_.is_null()) return Literal();
    if (engine_.is_undecided(pending_ce_suggestion_)) return pending_ce_suggestion_;
    return Literal();
}

bool SygusInstEngine::final_check(bool& out_added_inst) {
    out_added_inst = false;
    pending_ce_suggestion_ = Literal();
    if (!cfg_.active) {
        invalidate_verified();
        return false;
    }

    const size_t n_initial = qt_.quants_.size();
    std::vector<size_t> active_qidxs;
    active_qidxs.reserve(n_initial);
    for (size_t i = 0; i < n_initial; ++i) {
        if (!engine_.is_true(qt_.quants_[i].guard_lit)) continue;
        if (term_contains_sygus_inst_skolem(qt_.quants_[i].body)) continue;
        active_qidxs.push_back(i);
    }

    if (active_qidxs.empty()) {
        const bool linar_pending = linar_.has_pending_suggestion() ||
                                   linar_.has_non_integral_int_var() ||
                                   (linar_.nl_has_constraints() && !linar_.nl_all_satisfied());
        if (!linar_pending) {
            verified_ = true;
            verified_trail_ = engine_.trail().size();
            verified_atoms_ = engine_.all_atoms().size();
            verified_epoch_ = cc_.merge_epoch();
            return true;
        }
        invalidate_verified();
        return false;
    }

    // Step 1: Lazily initialize grammars & ce_lits for active quantifiers.
    bool newly_initialized_ce = false;
    for (size_t qidx : active_qidxs) {
        ensure_entry_slot(qidx);
        const bool was_init = entries_[qidx]->initialized;
        ensure_initialized(qidx);
        if (!was_init && entries_[qidx]->has_ce_lit) {
            newly_initialized_ce = true;
            out_added_inst = true;
        }
    }

    // Step 2: Check ce_lit status for every active quantifier.
    const int32_t first_sk_lvl = compute_first_skolem_decision_level();
    bool all_satisfied = true;
    std::vector<size_t> need_inst;

    for (size_t qidx : active_qidxs) {
        QuantInstEntry& entry = *entries_[qidx];
        if (!entry.initialized || entry.skipped_non_wf) {
            // Non-well-founded grammar (or aborted on timeout / trivial true body): cannot claim
            // SyGuS-Inst SAT unless body is identically true.
            if (qt_.quants_[qidx].body != th_.true_term()) {
                all_satisfied = false;
            }
            continue;
        }
        if (entry.has_ce_lit) {
            if (is_ce_lit_soundly_falsified(entry.ce_lit, first_sk_lvl)) {
                entry.satisfied = true;
                continue;
            }
            entry.satisfied = false;
            all_satisfied = false;
            if (engine_.is_undecided(entry.ce_lit)) {
                if (pending_ce_suggestion_.is_null()) {
                    pending_ce_suggestion_ = entry.ce_lit;
                }
                continue;
            }
            if (engine_.is_true(entry.ce_lit)) {
                need_inst.push_back(qidx);
                continue;
            }
            // ce_lit is false, but decided false or depended on a Skolem decision:
            // do NOT mark satisfied; still allow instantiation to make progress.
            need_inst.push_back(qidx);
        } else {
            // No ce_lit (e.g., FP unsat-only or proof mode): never claims SAT, directly instantiate.
            entry.satisfied = false;
            all_satisfied = false;
            need_inst.push_back(qidx);
        }
    }

    if (all_satisfied && !newly_initialized_ce) {
        const bool linar_pending = linar_.has_pending_suggestion() ||
                                   linar_.has_non_integral_int_var() ||
                                   (linar_.nl_has_constraints() && !linar_.nl_all_satisfied());
        if (!linar_pending) {
            verified_ = true;
            verified_trail_ = engine_.trail().size();
            verified_atoms_ = engine_.all_atoms().size();
            verified_epoch_ = cc_.merge_epoch();
            return true;
        }
    }

    invalidate_verified();

    // If we just emitted new ce_lit clauses or have undecided ce_lits waiting for DPLL to
    // decide them true, let DPLL solve/propagate ~P(k) first before instantiating!
    if (need_inst.empty()) {
        return false;
    }
    if (rounds_ >= cfg_.max_rounds) {
        return false;
    }
    // Let LinArSolve resolve pending branch-and-bound suggestions first so models are integral.
    if (linar_.has_pending_suggestion()) {
        return false;
    }

    // Step 3: Build a read-only ground model M (only when LinAr is integral) and arena-free evaluator.
    std::unique_ptr<ModelBuilder> mb;
    if (!linar_.has_non_integral_int_var()) {
        try {
            mb = std::make_unique<ModelBuilder>(th_, engine_, cc_, linar_, clausifier_,
                                                /*partial=*/true);
            mb->set_string_theory(clausifier_.string_theory());
            mb->build();
        } catch (...) {
            mb.reset();
        }
    }

    auto eval_model_term = [&](Term* t) -> Term* {
        if (!mb || !t) return nullptr;
        try {
            return mb->evaluate(t);
        } catch (...) {
            return nullptr;
        }
    };

    sygus::SygusEvaluator evaluator(th_);
    std::unordered_map<FunctionSymbol*, sygus::ConcreteValue> nullary_model_cache;
    if (mb) {
        evaluator.set_fun_evaluator(
            [&](FunctionSymbol* fn,
                std::span<const sygus::ConcreteValue> args) -> sygus::ConcreteValue {
                if (!fn) return sygus::ConcreteValue::invalid();
                if (args.empty()) {
                    auto it = nullary_model_cache.find(fn);
                    if (it != nullary_model_cache.end()) return it->second;
                    Term* mv = eval_model_term(th_.term(fn));
                    sygus::ConcreteValue cv = mv ? evaluator.from_term(mv)
                                                 : sygus::ConcreteValue::invalid();
                    nullary_model_cache.emplace(fn, cv);
                    return cv;
                }
                std::vector<Term*> targs;
                targs.reserve(args.size());
                auto ps = fn->param_sorts();
                for (size_t i = 0; i < args.size(); ++i) {
                    Sort* expected = (i < ps.size()) ? ps[i] : nullptr;
                    Term* ta = evaluator.to_term(args[i], expected);
                    if (!ta) return sygus::ConcreteValue::invalid();
                    targs.push_back(ta);
                }
                Term* mv = eval_model_term(th_.term(fn, targs));
                return mv ? evaluator.from_term(mv) : sygus::ConcreteValue::invalid();
            });
    }

    const bool use_eval_unfolding_eagerly =
        (cfg_.mode == SygusInstMode::PRIORITY_EVAL) ||
        (cfg_.mode == SygusInstMode::INTERLEAVE && (rounds_ & 1u) != 0);

    bool emitted_any_this_round = false;

    // Step 4: Model-guided SyGuS instantiation for each active quantifier with ce_lit == true.
    for (size_t qidx : need_inst) {
        if (engine_.is_termination_requested() || engine_.is_unsat() || engine_.has_conflict()) {
            break;
        }
        QuantInstEntry& entry = *entries_[qidx];
        if (entry.inst_count >= cfg_.max_inst_per_quant) continue;

        // Copy QuantEntry fields BEFORE emitting any instantiation (quants_ reallocation guard!).
        const Literal guard_lit = qt_.quants_[qidx].guard_lit;
        QuantifiedFormula* const orig_formula = qt_.quants_[qidx].formula;
        const bool orig_positive = qt_.quants_[qidx].positive;
        Term* const guard_pf = qt_.quants_[qidx].guard_pf;
        const auto der_subst_copy = qt_.quants_[qidx].der_subst;
        Term* const body = qt_.quants_[qidx].body;
        const std::vector<TermVariable*> vars_copy = qt_.quants_[qidx].vars;
        const SourceAnnotation* const source = qt_.quants_[qidx].source;
        const size_t arity = vars_copy.size();

        auto build_raw_pos_inst = [&](const std::unordered_map<TermVariable*, Term*>& subst) -> Term* {
            if (der_subst_copy.empty()) {
                return substitute_term(th_, orig_formula->subformula(), subst);
            }
            auto full = der_subst_copy;
            for (auto& [k, v] : full) v = substitute_term(th_, v, subst);
            for (const auto& [k, v] : subst) full[k] = v;
            return substitute_term(th_, orig_formula->subformula(), full);
        };

        // Advance each unique sort's SygusEnumerator up to the current fair window budget.
        constexpr uint64_t kMaxCandPerSort = 4096;
        bool all_sorts_nonempty = true;
        const size_t num_sorts = entry.sort_enums.size();
        for (size_t si = 0; si < num_sorts; ++si) {
            auto& vec = entry.sort_terms[si];
            auto& en = *entry.sort_enums[si];
            while (vec.size() < entry.window_budget && !en.is_exhausted()) {
                if (engine_.is_termination_requested() ||
                    en.stats().candidates_generated >= kMaxCandPerSort) {
                    break;
                }
                Term* cand = en.next();
                if (!cand) break;
                vec.push_back(cand);
            }
            if (vec.empty()) {
                all_sorts_nonempty = false;
                break;
            }
        }
        if (!all_sorts_nonempty) continue;

        // Evaluate target Skolems k_i and enumerated grammar terms (once per unique sort) in M.
        std::vector<sygus::ConcreteValue> target_vals(arity);
        bool have_all_targets = (mb != nullptr) && entry.has_ce_lit && entry.skolems.size() == arity;
        if (have_all_targets) {
            for (size_t vi = 0; vi < arity; ++vi) {
                Term* mv = eval_model_term(entry.skolems[vi]);
                target_vals[vi] =
                    mv ? evaluator.from_term(mv) : sygus::ConcreteValue::invalid();
                if (!target_vals[vi].is_valid()) have_all_targets = false;
            }
        }

        std::vector<std::vector<sygus::ConcreteValue>> sort_term_vals(num_sorts);
        for (size_t si = 0; si < num_sorts; ++si) {
            const auto& vec = entry.sort_terms[si];
            sort_term_vals[si].reserve(vec.size());
            for (size_t ti = 0; ti < vec.size(); ++ti) {
                sygus::ConcreteValue cv = evaluator.eval_ground(vec[ti]);
                if (!cv.is_valid()) {
                    Term* mv = eval_model_term(vec[ti]);
                    if (mv) cv = evaluator.from_term(mv);
                }
                sort_term_vals[si].push_back(std::move(cv));
            }
        }

        std::vector<std::vector<size_t>> matching_indices(arity);
        if (have_all_targets) {
            for (size_t vi = 0; vi < arity; ++vi) {
                const auto& svals = sort_term_vals[entry.var_sort_idx[vi]];
                for (size_t ti = 0; ti < svals.size(); ++ti) {
                    if (svals[ti].is_valid() && svals[ti] == target_vals[vi]) {
                        matching_indices[vi].push_back(ti);
                    }
                }
            }
        }

        // Helper to attempt emitting a concrete ground tuple (t_0, ..., t_{arity-1}).
        // Returns true if an instantiation or evaluation-unfolding lemma was emitted.
        auto try_emit_tuple = [&](const std::vector<Term*>& tuple, bool matches_skolem_model,
                                  bool require_refutation) -> bool {
            std::unordered_map<TermVariable*, Term*> subst;
            subst.reserve(arity * 2 + 1);
            for (size_t vi = 0; vi < arity; ++vi) subst[vars_copy[vi]] = tuple[vi];

            Term* inst_body = substitute_term(th_, body, subst);
            Term* raw_pos_inst = build_raw_pos_inst(subst);
            Term* emit_pos_inst = raw_pos_inst;

            // Rewrite ground instantiation when not generating native Resolute proofs so
            // FP/BV/NIA/String/DT ground expressions fold immediately.
            bool is_tautology = false;
            bool is_immediate_false = false;
            if (!engine_.is_proof_generation_enabled()) {
                Term* rw_pos = rewriter_.rewrite(raw_pos_inst);
                if (rw_pos) emit_pos_inst = rw_pos;
                if (orig_positive) {
                    is_tautology = (emit_pos_inst == th_.true_term());
                    is_immediate_false = (emit_pos_inst == th_.false_term());
                } else {
                    is_tautology = (emit_pos_inst == th_.false_term());
                    is_immediate_false = (emit_pos_inst == th_.true_term());
                }
            }

            if (is_tautology) {
                // P(t) is tautologically true. If M(t) == M(k), ce_lit => ~(k = t) is sound
                // and immediately rules out this counterexample assignment!
                if (matches_skolem_model && entry.has_ce_lit) {
                    if (emit_eval_unfolding(guard_lit, entry.ce_lit, entry.skolems, tuple, source,
                                            entry)) {
                        return true;
                    }
                }
                return false;
            }

            if (require_refutation && !is_immediate_false) {
                // Check if M(P(t)) == false (either via SygusEvaluator on small trees or DPLL/CC status).
                bool refutes = false;
                if (entry.body_is_small_tree) {
                    std::unordered_map<const TermVariable*, sygus::ConcreteValue> env;
                    env.reserve(arity * 2 + 1);
                    bool env_ok = true;
                    for (size_t vi = 0; vi < arity; ++vi) {
                        sygus::ConcreteValue cv = evaluator.eval_ground(tuple[vi]);
                        if (!cv.is_valid()) {
                            Term* mv = eval_model_term(tuple[vi]);
                            if (mv) cv = evaluator.from_term(mv);
                        }
                        if (!cv.is_valid()) {
                            env_ok = false;
                            break;
                        }
                        env.emplace(vars_copy[vi], std::move(cv));
                    }
                    if (env_ok) {
                        sygus::ConcreteValue bv = evaluator.eval_with_env(body, env);
                        if (bv.is_bool() && !bv.as_bool()) refutes = true;
                    }
                }
                if (!refutes && qt_.eval_ground_status(inst_body) < 0) {
                    refutes = true;
                }
                if (!refutes) return false;
            }

            const bool already_emitted = (entry.inst_seen.count(inst_body) > 0);
            if (already_emitted) {
                // Already emitted guard_lit => P(t) for this exact quantifier entry, yet M still
                // assigns M(k) == M(t): block k = t under ce_lit.
                if (matches_skolem_model && entry.has_ce_lit) {
                    if (emit_eval_unfolding(guard_lit, entry.ce_lit, entry.skolems, tuple, source,
                                            entry)) {
                        return true;
                    }
                }
                return false;
            }

            entry.inst_seen.insert(inst_body);
            ++entry.inst_count;
            ++qt_.quants_[qidx].inst_count;
            ++total_insts_;
            clausifier_.add_quant_inst(guard_lit, orig_formula, orig_positive, emit_pos_inst,
                                       source, guard_pf);

            if (matches_skolem_model && use_eval_unfolding_eagerly && entry.has_ce_lit) {
                emit_eval_unfolding(guard_lit, entry.ce_lit, entry.skolems, tuple, source, entry);
            }
            return true;
        };

        bool emitted_for_q = false;

        auto search_window = [&](bool require_ref) {
            size_t max_sum = 0;
            for (size_t vi = 0; vi < arity; ++vi) {
                max_sum += entry.sort_terms[entry.var_sort_idx[vi]].size() - 1;
            }
            size_t inspected = 0;
            std::vector<size_t> idx(arity, 0);

            auto search_sum = [&](auto& self, size_t vi, size_t rem) -> void {
                if (emitted_for_q || inspected >= cfg_.max_enum_per_round ||
                    engine_.is_termination_requested()) {
                    return;
                }
                const size_t si = entry.var_sort_idx[vi];
                const size_t slen = entry.sort_terms[si].size();
                if (vi + 1 == arity) {
                    if (rem >= slen) return;
                    idx[vi] = rem;
                    ++inspected;

                    // Fast arena-free pre-check with SygusEvaluator before constructing Term* inst!
                    if (require_ref && entry.body_is_small_tree) {
                        std::unordered_map<const TermVariable*, sygus::ConcreteValue> env;
                        env.reserve(arity * 2 + 1);
                        bool env_ok = true;
                        for (size_t j = 0; j < arity; ++j) {
                            const auto& cv = sort_term_vals[entry.var_sort_idx[j]][idx[j]];
                            if (!cv.is_valid()) {
                                env_ok = false;
                                break;
                            }
                            env.emplace(vars_copy[j], cv);
                        }
                        if (env_ok) {
                            sygus::ConcreteValue bv = evaluator.eval_with_env(body, env);
                            if (bv.is_bool() && bv.as_bool()) {
                                return; // Satisfied in M -> skip!
                            }
                        }
                    }

                    std::vector<Term*> tuple(arity);
                    bool matches_k = have_all_targets;
                    for (size_t j = 0; j < arity; ++j) {
                        const size_t sj = entry.var_sort_idx[j];
                        tuple[j] = entry.sort_terms[sj][idx[j]];
                        if (matches_k &&
                            (!sort_term_vals[sj][idx[j]].is_valid() ||
                             sort_term_vals[sj][idx[j]] != target_vals[j])) {
                            matches_k = false;
                        }
                    }
                    if (try_emit_tuple(tuple, matches_k, require_ref)) {
                        emitted_for_q = true;
                    }
                    return;
                }
                const size_t lim = std::min(rem, slen - 1);
                for (size_t c = 0; c <= lim; ++c) {
                    idx[vi] = c;
                    self(self, vi + 1, rem - c);
                    if (emitted_for_q || inspected >= cfg_.max_enum_per_round ||
                        engine_.is_termination_requested()) {
                        return;
                    }
                }
            };

            for (size_t sum = 0; sum <= max_sum && !emitted_for_q &&
                                 inspected < cfg_.max_enum_per_round &&
                                 !engine_.is_termination_requested();
                 ++sum) {
                search_sum(search_sum, 0, sum);
            }
        };

        // Priority 1: Smallest enumerated grammar tuple in the current window that directly
        // refutes P in the current model M (M(P(t)) == false). Preferring this over arbitrary
        // Skolem values ensures shared small ground terms (e.g. 0) immediately clash across
        // interacting quantifiers like (forall x. P(x)) /\ (forall x. ~P(x)).
        if (entry.body_is_small_tree) {
            search_window(/*require_ref=*/true);
        }

        // Priority 2: Exact value match M(t_i) == M(k_i) for all i among enumerated grammar terms
        // (essential for evaluation-unfolding ~(k = t) on tautological P(t) and opaque theories).
        if (!emitted_for_q && have_all_targets) {
            bool all_have_match = true;
            for (size_t vi = 0; vi < arity; ++vi) {
                if (matching_indices[vi].empty()) {
                    all_have_match = false;
                    break;
                }
            }
            if (all_have_match) {
                std::vector<size_t> midx(arity, 0);
                size_t tries = 0;
                constexpr size_t kMaxMatchTries = 32;
                while (!emitted_for_q && tries < kMaxMatchTries) {
                    ++tries;
                    std::vector<Term*> tuple(arity);
                    for (size_t vi = 0; vi < arity; ++vi) {
                        const size_t si = entry.var_sort_idx[vi];
                        tuple[vi] = entry.sort_terms[si][matching_indices[vi][midx[vi]]];
                    }
                    if (try_emit_tuple(tuple, /*matches_skolem_model=*/true,
                                       /*require_refutation=*/false)) {
                        emitted_for_q = true;
                        break;
                    }
                    // Advance odometer over matching_indices.
                    size_t pos = arity;
                    bool advanced = false;
                    while (pos > 0) {
                        --pos;
                        if (++midx[pos] < matching_indices[pos].size()) {
                            advanced = true;
                            break;
                        }
                        midx[pos] = 0;
                    }
                    if (!advanced) break;
                }
            }

            // Priority 3: If M(k_i) is a concrete constant value (e.g., large integer/BV/String/Real
            // not yet reached in the current small enumeration window), directly materialize the
            // matching concrete constant tuple (sound closed ground term without Skolems).
            if (!emitted_for_q) {
                std::vector<Term*> model_tuple(arity, nullptr);
                bool ok_const_tuple = true;
                for (size_t vi = 0; vi < arity; ++vi) {
                    if (!matching_indices[vi].empty()) {
                        const size_t si = entry.var_sort_idx[vi];
                        model_tuple[vi] = entry.sort_terms[si][matching_indices[vi][0]];
                        continue;
                    }
                    Sort* vs = vars_copy[vi]->sort()->real_sort();
                    Term* ct = evaluator.to_term(target_vals[vi], vs);
                    if (!ct || !ct->sort()->equals_sort(vs) || !ct->free_vars().empty() ||
                        term_contains_sygus_inst_skolem(ct) || term_has_internal_proxy(ct)) {
                        ok_const_tuple = false;
                        break;
                    }
                    model_tuple[vi] = ct;
                }
                if (ok_const_tuple) {
                    if (try_emit_tuple(model_tuple, /*matches_skolem_model=*/true,
                                       /*require_refutation=*/false)) {
                        emitted_for_q = true;
                    }
                }
            }
        }

        // Priority 4: Fallback — smallest unseen tuple in current window, with bounded in-round
        // window expansion if all terms in the current window were already seen or tautological.
        for (uint32_t expand_try = 0; !emitted_for_q && expand_try < 4; ++expand_try) {
            if (expand_try > 0) {
                if (entry.window_budget >= cfg_.max_enum_per_round ||
                    engine_.is_termination_requested()) {
                    break;
                }
                const uint32_t new_budget =
                    std::min<uint32_t>(cfg_.max_enum_per_round, entry.window_budget + 16);
                bool grew_any = false;
                for (size_t si = 0; si < num_sorts; ++si) {
                    auto& vec = entry.sort_terms[si];
                    auto& en = *entry.sort_enums[si];
                    while (vec.size() < new_budget && !en.is_exhausted()) {
                        if (engine_.is_termination_requested() ||
                            en.stats().candidates_generated >= kMaxCandPerSort) {
                            break;
                        }
                        Term* cand = en.next();
                        if (!cand) break;
                        sygus::ConcreteValue cv = evaluator.eval_ground(cand);
                        if (!cv.is_valid()) {
                            Term* mv = eval_model_term(cand);
                            if (mv) cv = evaluator.from_term(mv);
                        }
                        vec.push_back(cand);
                        sort_term_vals[si].push_back(std::move(cv));
                        grew_any = true;
                    }
                }
                entry.window_budget = new_budget;
                if (!grew_any) break;
                if (entry.body_is_small_tree) {
                    search_window(/*require_ref=*/true);
                }
            }
            if (!emitted_for_q) {
                search_window(/*require_ref=*/false);
            }
        }

        if (emitted_for_q) {
            emitted_any_this_round = true;
        } else if (entry.window_budget < cfg_.max_enum_per_round) {
            entry.window_budget =
                std::min<uint32_t>(cfg_.max_enum_per_round, entry.window_budget + 12);
        }
    }

    if (emitted_any_this_round) {
        out_added_inst = true;
        ++rounds_;
    }
    return false;
}

void SygusInstEngine::push() {
    skolem_marks_.push_back(skolem_trail_.size());
    ce_fun_marks_.push_back(ce_fun_trail_.size());
    ce_atom_marks_.push_back(ce_atom_trail_.size());
    init_marks_.push_back(init_trail_.size());
    invalidate_verified();
}

void SygusInstEngine::pop(size_t new_num_quants) {
    if (!init_marks_.empty()) {
        const size_t mark = init_marks_.back();
        init_marks_.pop_back();
        while (init_trail_.size() > mark) {
            const size_t qidx = init_trail_.back();
            init_trail_.pop_back();
            if (qidx < entries_.size() && entries_[qidx]) {
                entries_[qidx]->reset();
            }
        }
    }
    if (!ce_atom_marks_.empty()) {
        const size_t mark = ce_atom_marks_.back();
        ce_atom_marks_.pop_back();
        while (ce_atom_trail_.size() > mark) {
            ce_created_atoms_.erase(ce_atom_trail_.back());
            ce_atom_trail_.pop_back();
        }
    }
    if (!skolem_marks_.empty()) {
        const size_t mark = skolem_marks_.back();
        skolem_marks_.pop_back();
        while (skolem_trail_.size() > mark) {
            sygus_inst_skolems_.erase(skolem_trail_.back());
            skolem_trail_.pop_back();
        }
    }
    if (!ce_fun_marks_.empty()) {
        const size_t mark = ce_fun_marks_.back();
        ce_fun_marks_.pop_back();
        while (ce_fun_trail_.size() > mark) {
            sygus_inst_ce_funs_.erase(ce_fun_trail_.back());
            ce_fun_trail_.pop_back();
        }
    }

    if (entries_.size() > new_num_quants) {
        entries_.resize(new_num_quants);
    }
    for (auto& ep : entries_) {
        if (ep && ep->initialized) {
            ep->inst_count = 0;
            ep->satisfied = false;
            ep->inst_seen.clear();
            ep->eval_blocked_seen.clear();
        }
    }
    pending_ce_suggestion_ = Literal();
    user_aux_funs_.clear();
    scanned_user_atoms_ = 0;
    rounds_ = 0;
    rewriter_.clear_cache();
    invalidate_verified();
}

void SygusInstEngine::start_check() noexcept {
    rounds_ = 0;
    pending_ce_suggestion_ = Literal();
    for (auto& ep : entries_) {
        if (ep && ep->initialized) {
            ep->inst_count = 0;
        }
    }
    invalidate_verified();
}

void SygusInstEngine::backtrack_all() {
    rounds_ = 0;
    pending_ce_suggestion_ = Literal();
    invalidate_verified();
}

} // namespace helix
