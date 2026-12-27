#include "sygus/cegis_core_connective.hpp"

#include "logic/exceptions.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_translator.hpp"
#include "logic/term_utils.hpp"
#include "smtlib2/helix_solver.hpp"
#include "sygus/sygus_grammar_norm.hpp"

#include <algorithm>
#include <unordered_set>

namespace helix::sygus {

namespace {

bool has_quantifier_term(const Term* root) {
    if (!root) return false;
    std::unordered_set<const Term*> visited;
    std::vector<const Term*> st{root};
    while (!st.empty()) {
        const Term* t = st.back();
        st.pop_back();
        if (!t || !visited.insert(t).second) continue;
        switch (t->kind()) {
            case TermKind::Quantified:
                return true;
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

bool is_sorted_subset(const std::vector<uint32_t>& sub, const std::vector<uint32_t>& sup) {
    if (sub.size() > sup.size()) return false;
    size_t i = 0, j = 0;
    while (i < sub.size() && j < sup.size()) {
        if (sub[i] == sup[j]) {
            ++i;
            ++j;
        } else if (sub[i] > sup[j]) {
            ++j;
        } else {
            return false;
        }
    }
    return i == sub.size();
}

} // namespace

// =========================================================================
// CoreIndexTrie
// =========================================================================

void CoreIndexTrie::insert_into_trie(const std::vector<uint32_t>& core) {
    uint32_t cur = 0;
    for (uint32_t elem : core) {
        auto& ch = nodes_[cur].children;
        auto it = std::lower_bound(ch.begin(), ch.end(), elem,
                                   [](const auto& p, uint32_t k) { return p.first < k; });
        if (it != ch.end() && it->first == elem) {
            cur = it->second;
        } else {
            uint32_t next_id = static_cast<uint32_t>(nodes_.size());
            nodes_.emplace_back();
            // Re-fetch iterator after potential vector reallocation.
            auto& ch2 = nodes_[cur].children;
            auto it2 = std::lower_bound(ch2.begin(), ch2.end(), elem,
                                        [](const auto& p, uint32_t k) { return p.first < k; });
            ch2.emplace(it2, elem, next_id);
            cur = next_id;
        }
    }
    nodes_[cur].is_terminal = true;
}

void CoreIndexTrie::rebuild_trie() {
    nodes_.clear();
    nodes_.emplace_back();
    for (const auto& c : cores_) {
        insert_into_trie(c);
    }
}

bool CoreIndexTrie::insert(std::vector<uint32_t> sorted_core) {
    std::sort(sorted_core.begin(), sorted_core.end());
    sorted_core.erase(std::unique(sorted_core.begin(), sorted_core.end()), sorted_core.end());
    if (contains_subset_of(sorted_core)) {
        return false;
    }
    bool removed_superset = false;
    cores_.erase(std::remove_if(cores_.begin(), cores_.end(),
                                [&](const std::vector<uint32_t>& existing) {
                                    if (is_sorted_subset(sorted_core, existing)) {
                                        removed_superset = true;
                                        return true;
                                    }
                                    return false;
                                }),
                 cores_.end());
    cores_.push_back(sorted_core);
    if (removed_superset) {
        rebuild_trie();
    } else {
        insert_into_trie(sorted_core);
    }
    return true;
}

bool CoreIndexTrie::dfs_subset(uint32_t node_id,
                               const std::vector<uint32_t>& sorted_set,
                               size_t pos) const {
    const Node& node = nodes_[node_id];
    if (node.is_terminal) return true;
    if (pos >= sorted_set.size() || node.children.empty()) return false;

    size_t ci = 0;
    size_t si = pos;
    const auto& ch = node.children;
    while (ci < ch.size() && si < sorted_set.size()) {
        if (ch[ci].first == sorted_set[si]) {
            if (dfs_subset(ch[ci].second, sorted_set, si + 1)) return true;
            ++ci;
            ++si;
        } else if (ch[ci].first < sorted_set[si]) {
            ++ci;
        } else {
            ++si;
        }
    }
    return false;
}

bool CoreIndexTrie::contains_subset_of(const std::vector<uint32_t>& sorted_set) const {
    if (cores_.empty()) return false;
    return dfs_subset(0, sorted_set, 0);
}

bool CoreIndexTrie::would_trigger(const std::vector<uint32_t>& sorted_set, uint32_t cand_id) const {
    if (cores_.empty()) return false;
    std::vector<uint32_t> merged;
    merged.reserve(sorted_set.size() + 1);
    bool inserted = false;
    for (uint32_t x : sorted_set) {
        if (!inserted && cand_id <= x) {
            if (cand_id < x) merged.push_back(cand_id);
            inserted = true;
        }
        merged.push_back(x);
    }
    if (!inserted) merged.push_back(cand_id);
    return contains_subset_of(merged);
}

// =========================================================================
// CegisCoreConnective::SolverContext
// =========================================================================

struct CegisCoreConnective::SolverContext {
    HelixSolver solver;
    std::unique_ptr<TermTranslator> tr;
    std::vector<Term*> param_worker_terms; // Worker terms aligned with grammar.formal_params
    std::unordered_map<Term*, uint32_t> act_to_atom_id;
    uint32_t next_act_id = 0;

    Term* register_atom(Term* orig_atom, uint32_t atom_id) {
        std::string aname = "__cc_act_" + std::to_string(next_act_id++);
        FunctionSymbol* afs = solver.theory().declare_fun(aname, {}, solver.theory().bool_sort());
        Term* act = solver.theory().term(afs);
        Term* watom = tr->translate_term(orig_atom);
        solver.assert_term(solver.theory().mk_implies(act, watom));
        act_to_atom_id[act] = atom_id;
        return act;
    }
};

// =========================================================================
// CegisCoreConnective
// =========================================================================

CegisCoreConnective::CegisCoreConnective(Theory& th, CoreConnectiveOptions opts)
    : th_(th),
      opts_(std::move(opts)),
      rewriter_(th, opts_.rewriter_level),
      evaluator_(th, /*default_on_unspecified_fp=*/false) {}

CegisCoreConnective::~CegisCoreConnective() = default;

void CegisCoreConnective::reset() {
    initialized_ = false;
    exhausted_ = false;
    saw_incomplete_ = false;
    tried_empty_conj_ = false;
    use_fresh_solvers_ = false;
    worker_logic_ = "QF_ALL";
    grammar_ = SygusGrammar{};
    param_to_orig_.clear();
    orig_to_param_.clear();
    side_assertions_.clear();
    target_ = nullptr;
    antecedent_ = nullptr;
    enumerator_.reset();
    entail_ctx_.reset();
    consist_ctx_.reset();
    witness_ctx_.reset();
    blocked_sol_formulas_.clear();
    deferred_seeds_.clear();
    deferred_seeds_loaded_ = false;
    pool_.clear();
    seen_orig_atoms_.clear();
    enum_rw_seen_per_nt_.clear();
    ce_points_.clear();
    ce_point_set_.clear();
    false_cores_.clear();
    blocked_supersets_.clear();
    exact_blocked_.clear();
    exclusion_worklist_.clear();
    strengthen_worklist_.clear();
    stats_ = CoreConnectiveStats{};
    rewriter_.set_level(opts_.rewriter_level);
    rewriter_.clear_cache();
}

bool CegisCoreConnective::is_timed_out() const noexcept {
    return opts_.timeout && opts_.timeout->is_termination_requested();
}

bool CegisCoreConnective::detect_non_incremental_theory() const {
    auto sort_needs_fresh = [](Sort* s) -> bool {
        if (!s) return false;
        Sort* rs = s->real_sort();
        if (rs->is_string_sort() || rs->is_reglan_sort() || rs->is_fp_sort() ||
            rs->is_rm_sort() || rs->is_finite_field_sort()) {
            return true;
        }
        return false;
    };

    auto term_needs_fresh = [&](const Term* root) -> bool {
        if (!root) return false;
        std::unordered_set<const Term*> vis;
        std::vector<const Term*> st{root};
        while (!st.empty()) {
            const Term* t = st.back();
            st.pop_back();
            if (!t || !vis.insert(t).second) continue;
            if (sort_needs_fresh(t->sort())) return true;
            switch (t->kind()) {
                case TermKind::Application: {
                    const auto* app = t->as_app();
                    FunctionSymbol* fn = app->function();
                    if (fn->is_intern()) {
                        std::string_view nm = fn->name();
                        if (nm == smtlib::MUL && t->sort()->real_sort()->is_numeric_sort()) {
                            int non_const = 0;
                            for (Term* p : app->parameters()) {
                                if (!p->is_constant() && !Theory::is_neg_constant(p)) ++non_const;
                            }
                            if (non_const >= 2) return true;
                        }
                        if (nm == smtlib::DIV || nm == smtlib::MOD || nm == smtlib::DIVIDE) {
                            if (nm == smtlib::DIVIDE && app->num_params() == 2 &&
                                (app->param(1)->is_constant() || Theory::is_neg_constant(app->param(1)))) {
                                // Linear division by constant is fine incrementally.
                            } else {
                                return true;
                            }
                        }
                    }
                    for (Term* p : app->parameters()) st.push_back(p);
                    break;
                }
                case TermKind::Let:
                    for (Term* v : t->as_let()->values()) st.push_back(v);
                    st.push_back(t->as_let()->subterm());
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
        return false;
    };

    if (term_needs_fresh(target_) || term_needs_fresh(antecedent_)) return true;
    for (Term* sa : side_assertions_) {
        if (term_needs_fresh(sa)) return true;
    }
    for (const auto& nt : grammar_.nonterminals) {
        if (sort_needs_fresh(nt.sort)) return true;
        for (const auto& r : nt.rules) {
            if (r.payload && term_needs_fresh(r.payload)) return true;
        }
    }
    return false;
}

std::unique_ptr<CegisCoreConnective::SolverContext> CegisCoreConnective::create_worker(
    int role, bool need_models, bool need_cores) const {
    // role: 0 = entail (S /\ ant /\ ~B), 1 = consist (S), 2 = witness (S /\ ant /\ B /\ ~sols)
    auto ctx = std::make_unique<SolverContext>();
    ctx->solver.set_option(smtlib::PRINT_SUCCESS, false);
    ctx->solver.set_option(smtlib::PRODUCE_MODELS, need_models);
    ctx->solver.set_option(smtlib::PRODUCE_UNSAT_CORES, need_cores);
    ctx->solver.set_option(smtlib::PRODUCE_UNSAT_ASSUMPTIONS, need_cores);
    ctx->solver.set_option(smtlib::CORE_MINIMIZE, false);
    ctx->solver.set_option(smtlib::STRICT_LOGIC_CHECK, false);
    if (opts_.verify_timeout_ms > 0) {
        ctx->solver.set_option(smtlib::TIMEOUT, opts_.verify_timeout_ms);
    }
    ctx->solver.set_logic(worker_logic_);

    ctx->tr = std::make_unique<TermTranslator>(th_, ctx->solver.theory());
    ctx->tr->clone_declarations();

    // Map grammar.formal_params to corresponding worker terms (either the translated
    // original SMT constant or a fresh worker constant if no original mapping exists).
    ctx->param_worker_terms.reserve(grammar_.formal_params.size());
    for (size_t i = 0; i < grammar_.formal_params.size(); ++i) {
        TermVariable* fp = grammar_.formal_params[i];
        Term* wt = nullptr;
        if (auto it = param_to_orig_.find(fp); it != param_to_orig_.end() && it->second) {
            wt = ctx->tr->translate_term(it->second);
        } else {
            Sort* ws = ctx->tr->translate_sort(fp->sort());
            FunctionSymbol* cfs = ctx->solver.theory().declare_fun(
                "__cc_fp_" + std::to_string(i), {}, ws);
            wt = ctx->solver.theory().term(cfs);
            ctx->tr->bind_var(fp, wt);
        }
        ctx->param_worker_terms.push_back(wt);
    }

    for (Term* sa : side_assertions_) {
        ctx->solver.assert_term(ctx->tr->translate_term(sa));
    }
    if (role == 0) {
        if (antecedent_) {
            ctx->solver.assert_term(ctx->tr->translate_term(antecedent_));
        }
        if (target_) {
            ctx->solver.assert_term(ctx->solver.theory().mk_not(ctx->tr->translate_term(target_)));
        }
    } else if (role == 2) {
        if (antecedent_) {
            ctx->solver.assert_term(ctx->tr->translate_term(antecedent_));
        }
        if (target_) {
            ctx->solver.assert_term(ctx->tr->translate_term(target_));
        }
    }
    return ctx;
}

void CegisCoreConnective::setup_workers() {
    bool has_q = has_quantifier_term(target_) || has_quantifier_term(antecedent_);
    for (Term* a : side_assertions_) {
        if (has_q) break;
        has_q = has_quantifier_term(a);
    }
    worker_logic_ = has_q ? "ALL" : "QF_ALL";
    use_fresh_solvers_ = detect_non_incremental_theory();

    if (!use_fresh_solvers_) {
        entail_ctx_ = create_worker(0, /*need_models=*/true, /*need_cores=*/true);
        consist_ctx_ = create_worker(1, /*need_models=*/false, /*need_cores=*/true);
        witness_ctx_ = create_worker(2, /*need_models=*/true, /*need_cores=*/false);
    }
}

void CegisCoreConnective::add_blocked_solution_formula(Term* sol_orig) {
    if (!sol_orig) return;
    blocked_sol_formulas_.push_back(sol_orig);
    if (opts_.prune_supersets_of_blocked && !use_fresh_solvers_ && witness_ctx_) {
        Term* wsol = witness_ctx_->tr->translate_term(sol_orig);
        witness_ctx_->solver.assert_term(witness_ctx_->solver.theory().mk_not(wsol));
    }
}

LBool CegisCoreConnective::find_positive_witness_model(SamplePoint& out_pt) {
    out_pt.clear();
    std::unique_ptr<SolverContext> fresh_witness;
    SolverContext* ctx = nullptr;
    if (use_fresh_solvers_ || !witness_ctx_) {
        fresh_witness = create_worker(2, /*need_models=*/true, /*need_cores=*/false);
        for (Term* sol : blocked_sol_formulas_) {
            Term* wsol = fresh_witness->tr->translate_term(sol);
            fresh_witness->solver.assert_term(fresh_witness->solver.theory().mk_not(wsol));
        }
        ctx = fresh_witness.get();
    } else {
        ctx = witness_ctx_.get();
    }
    if (!ctx) return LBool::UNKNOWN;
    try {
        LBool r = ctx->solver.check_sat();
        if (r != LBool::SAT) return r;
        if (!grammar_.formal_params.empty()) {
            auto vals = ctx->solver.get_value(ctx->param_worker_terms);
            if (vals.size() == grammar_.formal_params.size()) {
                TermTranslator back(ctx->solver.theory(), th_);
                SamplePoint pt;
                pt.reserve(vals.size());
                bool ok = true;
                for (size_t i = 0; i < vals.size(); ++i) {
                    Term* v_src = vals[i].value ? back.translate_term(vals[i].value) : nullptr;
                    ConcreteValue cv = SygusEvaluator::from_term_static(v_src);
                    if (!cv.is_valid()) { ok = false; break; }
                    pt.push_back(std::move(cv));
                }
                if (ok) out_pt = std::move(pt);
            }
        }
        return LBool::SAT;
    } catch (...) {
        return LBool::UNKNOWN;
    }
}

std::vector<uint32_t> CegisCoreConnective::build_model_guided_cover(
    const SamplePoint& witness_pt) {
    std::vector<uint32_t> selected;
    if (witness_pt.size() != grammar_.formal_params.size()) return selected;

    // Collect all pool atoms evaluating to `true` on witness_pt.
    // Because witness_pt |= S /\ target /\ ~(\/_i sol_i), every such atom is guaranteed
    // mutually consistent with S and not subsumed by previously accepted solutions.
    std::vector<uint32_t> candidates;
    candidates.reserve(pool_.size());
    for (const PoolAtom& pa : pool_) {
        if (pa.disabled) continue;
        ConcreteValue v = evaluator_.eval_point(pa.var_term, witness_pt, grammar_.formal_params);
        if (!v.is_bool() || !v.as_bool()) continue;
        candidates.push_back(pa.id);
    }
    if (candidates.empty()) return selected;

    std::unordered_set<uint32_t> in_selected;
    auto can_add = [&](uint32_t id) -> bool {
        if (in_selected.count(id) > 0) return false;
        if (false_cores_.would_trigger(selected, id)) return false;
        if (opts_.prune_supersets_of_blocked && blocked_supersets_.would_trigger(selected, id)) {
            return false;
        }
        return true;
    };
    auto insert_sorted = [&](uint32_t id) {
        auto it = std::lower_bound(selected.begin(), selected.end(), id);
        selected.insert(it, id);
        in_selected.insert(id);
    };

    // Phase 1: Prioritize witness-true atoms that cover accumulated CE points (models of ~target).
    const size_t npts = ce_points_.size();
    std::vector<uint8_t> covered(npts, 0);
    size_t remaining = npts;
    while (remaining > 0 && selected.size() < opts_.max_batch_assumptions) {
        uint32_t best_id = UINT32_MAX;
        size_t best_gain = 0;
        for (uint32_t id : candidates) {
            if (!can_add(id)) continue;
            const PoolAtom& pa = pool_[id];
            size_t gain = 0;
            for (size_t j = 0; j < npts && j < pa.ce_eval.size(); ++j) {
                if (!covered[j] && pa.ce_eval[j] == 0) ++gain;
            }
            if (gain > best_gain) {
                best_gain = gain;
                best_id = id;
            }
        }
        if (best_id == UINT32_MAX || best_gain == 0) break;
        insert_sorted(best_id);
        const PoolAtom& chosen = pool_[best_id];
        for (size_t j = 0; j < npts && j < chosen.ce_eval.size(); ++j) {
            if (!covered[j] && chosen.ce_eval[j] == 0) {
                covered[j] = 1;
                --remaining;
            }
        }
    }

    // Phase 2: Fill remaining assumption slots newest-first so freshly enumerated atoms
    // and deferred seeds are never starved by earlier weak atoms in large pools.
    for (auto it = candidates.rbegin(); it != candidates.rend(); ++it) {
        if (selected.size() >= opts_.max_batch_assumptions) break;
        if (can_add(*it)) insert_sorted(*it);
    }
    return selected;
}

void CegisCoreConnective::init(const SygusGrammar& atom_grammar,
                               const std::unordered_map<TermVariable*, Term*>& param_to_orig,
                               std::span<Term* const> side_assertions,
                               Term* target,
                               Term* antecedent,
                               std::span<Term* const> priority_seeds) {
    reset();
    grammar_ = atom_grammar;
    param_to_orig_ = param_to_orig;
    for (const auto& [fp, orig] : param_to_orig_) {
        if (orig) orig_to_param_[orig] = fp;
    }
    side_assertions_.assign(side_assertions.begin(), side_assertions.end());
    target_ = target;
    antecedent_ = antecedent;
    ce_points_.set_params(grammar_.formal_params);

    RewriteFn norm_rw;
    if (opts_.rewriter_level != RewriteLevel::NONE) {
        norm_rw = [this](Term* t) { return rewriter_.rewrite(t); };
    }
    SygusGrammarNorm::normalize(th_, grammar_, norm_rw, opts_.min_grammar);

    setup_workers();

    if (!grammar_.is_well_founded()) {
        exhausted_ = true;
        initialized_ = true;
        return;
    }

    EnumOptions eopts;
    eopts.max_size = opts_.max_size;
    eopts.enable_symmetry_breaking = true;
    eopts.enum_any_const_holes = false; // Concrete predicates for core connective pool!
    eopts.any_const_per_size_budget = 6;
    eopts.excluded_top_ops.insert(smtlib::AND); // Conjunctions are built via unsat cores!
    if (opts_.rewriter_level != RewriteLevel::NONE) {
        if (opts_.preserve_syntax) {
            // Preserve raw grammar-derivable syntax: use rewriter ONLY as a dedup key
            // per nonterminal so solutions never drift outside restricted user grammars.
            enum_rw_seen_per_nt_.assign(grammar_.num_nonterminals(), {});
            eopts.filter = [this](NtId nt, Term* cand) -> bool {
                if (nt >= enum_rw_seen_per_nt_.size()) return true;
                Term* rw = rewriter_.rewrite(cand);
                Term* key = rw ? rw : cand;
                return enum_rw_seen_per_nt_[nt].insert(key).second;
            };
        } else {
            eopts.rewriter = [this](Term* t) { return rewriter_.rewrite(t); };
        }
    }
    enumerator_ = std::make_unique<SygusEnumerator>(th_, grammar_, std::move(eopts));

    // Store priority seeds (e.g., MBP model generalization / goal literals when unrestricted).
    // Defer injecting them until after small grammar atoms get first chance so simple
    // explanatory abducts precede `goal` itself (enabling rich get-abduct-next sequences!).
    deferred_seeds_.assign(priority_seeds.begin(), priority_seeds.end());
    deferred_seeds_loaded_ = deferred_seeds_.empty();

    initialized_ = true;
}

void CegisCoreConnective::eval_atom_on_all_points(PoolAtom& atom) {
    const size_t npts = ce_points_.size();
    while (atom.ce_eval.size() < npts) {
        size_t p = atom.ce_eval.size();
        ConcreteValue v = evaluator_.eval_point(atom.var_term, ce_points_, p);
        if (v.is_bool()) {
            atom.ce_eval.push_back(v.as_bool() ? int8_t{1} : int8_t{0});
        } else {
            atom.ce_eval.push_back(int8_t{-1});
        }
    }
}

bool CegisCoreConnective::add_atom_to_pool(Term* var_term, Term* orig_term) {
    if (!var_term || !orig_term) return false;
    Term* key_orig = (opts_.rewriter_level != RewriteLevel::NONE) ? rewriter_.rewrite(orig_term) : orig_term;
    if (!key_orig || key_orig == th_.false_term()) {
        return false;
    }
    if (key_orig == th_.true_term() && (opts_.allow_empty_conj || !opts_.preserve_syntax)) {
        return false;
    }
    if (!seen_orig_atoms_.insert(key_orig).second) {
        return false;
    }
    Term* stored_orig = opts_.preserve_syntax ? orig_term : key_orig;
    Term* stored_var = opts_.preserve_syntax
                           ? var_term
                           : ((opts_.rewriter_level != RewriteLevel::NONE) ? rewriter_.rewrite(var_term) : var_term);
    uint32_t id = static_cast<uint32_t>(pool_.size());
    PoolAtom pa;
    pa.id = id;
    pa.var_term = stored_var;
    pa.orig_term = stored_orig;
    pa.key_orig = key_orig;
    if (!use_fresh_solvers_) {
        if (entail_ctx_) pa.entail_act = entail_ctx_->register_atom(stored_orig, id);
        if (consist_ctx_) pa.consist_act = consist_ctx_->register_atom(stored_orig, id);
    }
    eval_atom_on_all_points(pa);
    pool_.push_back(std::move(pa));
    ++stats_.atoms_pooled;
    return true;
}

bool CegisCoreConnective::enumerate_more_atoms(size_t target_new, uint64_t& budget_used) {
    if (!enumerator_ || enumerator_->is_exhausted()) return false;
    size_t added = 0;
    while (added < target_new && !enumerator_->is_exhausted() && !is_timed_out()) {
        if (opts_.max_candidates > 0 && budget_used >= opts_.max_candidates) {
            saw_incomplete_ = true;
            break;
        }
        Term* cand_var = enumerator_->next();
        if (!cand_var) break;
        ++budget_used;
        ++stats_.atoms_enumerated;

        Term* cand_orig = param_to_orig_.empty()
                              ? cand_var
                              : substitute_term(th_, cand_var, param_to_orig_);
        if (add_atom_to_pool(cand_var, cand_orig)) {
            ++added;
        }
    }
    return added > 0;
}

bool CegisCoreConnective::record_ce_point(SamplePoint pt) {
    if (pt.empty() || pt.size() != grammar_.formal_params.size()) return false;
    if (!ce_point_set_.insert(pt).second) return false;
    ce_points_.add_point(std::move(pt));
    ++stats_.ce_points_added;
    for (PoolAtom& pa : pool_) {
        eval_atom_on_all_points(pa);
    }
    return true;
}

bool CegisCoreConnective::record_counterexample_from_entail_model() {
    if (grammar_.formal_params.empty() || !entail_ctx_) return false;
    try {
        auto vals = entail_ctx_->solver.get_value(entail_ctx_->param_worker_terms);
        if (vals.size() != grammar_.formal_params.size()) return false;
        TermTranslator back(entail_ctx_->solver.theory(), th_);
        SamplePoint pt;
        pt.reserve(vals.size());
        for (size_t i = 0; i < vals.size(); ++i) {
            Term* v_src = vals[i].value ? back.translate_term(vals[i].value) : nullptr;
            ConcreteValue cv = SygusEvaluator::from_term_static(v_src);
            if (!cv.is_valid()) return false;
            pt.push_back(std::move(cv));
        }
        return record_ce_point(std::move(pt));
    } catch (...) {
        // Model extraction may fail on incomplete theories; safe to skip concrete CE caching.
        return false;
    }
}

LBool CegisCoreConnective::check_fresh_entail(const std::vector<uint32_t>& ids,
                                              std::vector<uint32_t>* out_core,
                                              SamplePoint* out_ce) {
    if (out_core) out_core->clear();
    if (out_ce) out_ce->clear();
    try {
        auto ctx = create_worker(0, /*need_models=*/out_ce != nullptr,
                                 /*need_cores=*/out_core != nullptr);
        LBool res = LBool::UNKNOWN;
        if (out_core != nullptr) {
            std::vector<Term*> assumps;
            assumps.reserve(ids.size());
            for (uint32_t id : ids) {
                assumps.push_back(ctx->register_atom(pool_[id].orig_term, id));
            }
            res = ctx->solver.check_sat_assuming(assumps);
            if (res == LBool::UNSAT) {
                try {
                    auto failed = ctx->solver.get_unsat_assumptions();
                    std::unordered_set<uint32_t> seen;
                    for (Term* ft : failed) {
                        auto it = ctx->act_to_atom_id.find(ft);
                        if (it != ctx->act_to_atom_id.end() && seen.insert(it->second).second) {
                            out_core->push_back(it->second);
                        }
                    }
                    std::sort(out_core->begin(), out_core->end());
                } catch (...) {
                    *out_core = ids;
                    std::sort(out_core->begin(), out_core->end());
                }
            }
        } else {
            for (uint32_t id : ids) {
                ctx->solver.assert_term(ctx->tr->translate_term(pool_[id].orig_term));
            }
            res = ctx->solver.check_sat();
        }
        if (res == LBool::SAT && out_ce && !grammar_.formal_params.empty()) {
            try {
                auto vals = ctx->solver.get_value(ctx->param_worker_terms);
                if (vals.size() == grammar_.formal_params.size()) {
                    TermTranslator back(ctx->solver.theory(), th_);
                    SamplePoint pt;
                    pt.reserve(vals.size());
                    bool ok = true;
                    for (size_t i = 0; i < vals.size(); ++i) {
                        Term* v_src = vals[i].value ? back.translate_term(vals[i].value) : nullptr;
                        ConcreteValue cv = SygusEvaluator::from_term_static(v_src);
                        if (!cv.is_valid()) { ok = false; break; }
                        pt.push_back(std::move(cv));
                    }
                    if (ok) *out_ce = std::move(pt);
                }
            } catch (...) {
            }
        }
        return res;
    } catch (...) {
        return LBool::UNKNOWN;
    }
}

LBool CegisCoreConnective::check_fresh_consist(const std::vector<uint32_t>& ids,
                                               std::vector<uint32_t>* out_core) {
    if (out_core) out_core->clear();
    try {
        auto ctx = create_worker(1, /*need_models=*/false, /*need_cores=*/out_core != nullptr);
        LBool res = LBool::UNKNOWN;
        if (out_core != nullptr) {
            std::vector<Term*> assumps;
            assumps.reserve(ids.size());
            for (uint32_t id : ids) {
                assumps.push_back(ctx->register_atom(pool_[id].orig_term, id));
            }
            res = ctx->solver.check_sat_assuming(assumps);
            if (res == LBool::UNSAT) {
                try {
                    auto failed = ctx->solver.get_unsat_assumptions();
                    std::unordered_set<uint32_t> seen;
                    for (Term* ft : failed) {
                        auto it = ctx->act_to_atom_id.find(ft);
                        if (it != ctx->act_to_atom_id.end() && seen.insert(it->second).second) {
                            out_core->push_back(it->second);
                        }
                    }
                    std::sort(out_core->begin(), out_core->end());
                } catch (...) {
                    *out_core = ids;
                    std::sort(out_core->begin(), out_core->end());
                }
            }
        } else {
            for (uint32_t id : ids) {
                ctx->solver.assert_term(ctx->tr->translate_term(pool_[id].orig_term));
            }
            res = ctx->solver.check_sat();
        }
        return res;
    } catch (...) {
        return LBool::UNKNOWN;
    }
}

std::vector<uint32_t> CegisCoreConnective::minimize_core_fresh(bool is_entail,
                                                               std::vector<uint32_t> core) {
    std::sort(core.begin(), core.end());
    core.erase(std::unique(core.begin(), core.end()), core.end());
    if (!opts_.use_core_minimize || core.size() <= 1) {
        return core;
    }
    std::vector<uint32_t> unk = std::move(core);
    std::vector<uint32_t> req;
    while (!unk.empty() && !is_timed_out()) {
        uint32_t cand = unk.back();
        unk.pop_back();
        std::vector<uint32_t> trial;
        trial.reserve(req.size() + unk.size());
        trial.insert(trial.end(), req.begin(), req.end());
        trial.insert(trial.end(), unk.begin(), unk.end());
        std::vector<uint32_t> sub_core;
        LBool r = is_entail ? check_fresh_entail(trial, &sub_core, nullptr)
                            : check_fresh_consist(trial, &sub_core);
        if (r == LBool::UNSAT) {
            std::unordered_set<uint32_t> in_sub(sub_core.begin(), sub_core.end());
            std::vector<uint32_t> next_unk;
            next_unk.reserve(unk.size());
            for (uint32_t id : unk) {
                if (in_sub.count(id) > 0) next_unk.push_back(id);
            }
            unk = std::move(next_unk);
        } else {
            req.push_back(cand);
        }
    }
    for (uint32_t id : unk) req.push_back(id);
    std::sort(req.begin(), req.end());
    req.erase(std::unique(req.begin(), req.end()), req.end());
    return req;
}

std::vector<uint32_t> CegisCoreConnective::build_greedy_cover(
    const std::unordered_set<uint32_t>& extra_forbid) const {
    std::vector<uint32_t> selected;
    std::unordered_set<uint32_t> in_selected;

    auto can_add = [&](uint32_t id) -> bool {
        if (id >= pool_.size() || pool_[id].disabled) return false;
        if (extra_forbid.count(id) > 0 || in_selected.count(id) > 0) return false;
        if (false_cores_.would_trigger(selected, id)) return false;
        if (opts_.prune_supersets_of_blocked && blocked_supersets_.would_trigger(selected, id)) {
            return false;
        }
        return true;
    };

    auto insert_sorted = [&](uint32_t id) {
        auto it = std::lower_bound(selected.begin(), selected.end(), id);
        selected.insert(it, id);
        in_selected.insert(id);
    };

    // Phase 1: Greedily cover accumulated counterexample points `ce_points_` (models of ~B).
    const size_t npts = ce_points_.size();
    std::vector<uint8_t> covered(npts, 0);
    size_t remaining = npts;

    while (remaining > 0 && selected.size() < opts_.max_batch_assumptions) {
        uint32_t best_id = UINT32_MAX;
        size_t best_gain = 0;
        for (const PoolAtom& pa : pool_) {
            if (!can_add(pa.id)) continue;
            size_t gain = 0;
            for (size_t j = 0; j < npts && j < pa.ce_eval.size(); ++j) {
                if (!covered[j] && pa.ce_eval[j] == 0) ++gain;
            }
            if (gain > best_gain) {
                best_gain = gain;
                best_id = pa.id;
            }
        }
        if (best_id == UINT32_MAX || best_gain == 0) break;
        insert_sorted(best_id);
        const PoolAtom& chosen = pool_[best_id];
        for (size_t j = 0; j < npts && j < chosen.ce_eval.size(); ++j) {
            if (!covered[j] && chosen.ce_eval[j] == 0) {
                covered[j] = 1;
                --remaining;
            }
        }
    }

    // Phase 2: Enrich `D` with compatible atoms from `pool_` (never pairing `e` with `(not e)`)
    // so one unsat-core check searches across compatible predicates without trivial contradictions.
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> selected_terms;
    selected_terms.reserve(selected.size() * 4 + 16);
    for (uint32_t id : selected) {
        selected_terms.insert(pool_[id].orig_term);
        if (pool_[id].key_orig) selected_terms.insert(pool_[id].key_orig);
    }

    auto clashes_one = [&](Term* t) -> bool {
        if (!t) return false;
        if (selected_terms.count(th_.mk_not(t)) > 0) return true;
        if (t->is_application() && t->as_app()->function()->is_intern() &&
            t->as_app()->function()->name() == smtlib::NOT && t->as_app()->num_params() == 1) {
            if (selected_terms.count(t->as_app()->param(0)) > 0) return true;
        }
        return false;
    };
    auto clashes_with_neg = [&](const PoolAtom& pa) -> bool {
        return clashes_one(pa.orig_term) || (pa.key_orig != pa.orig_term && clashes_one(pa.key_orig));
    };

    const size_t enrich_cap = std::min<size_t>(opts_.max_batch_assumptions, 24);
    for (auto it = pool_.rbegin(); it != pool_.rend(); ++it) {
        if (selected.size() >= enrich_cap) break;
        const PoolAtom& pa = *it;
        if (can_add(pa.id) && !clashes_with_neg(pa)) {
            insert_sorted(pa.id);
            selected_terms.insert(pa.orig_term);
            if (pa.key_orig) selected_terms.insert(pa.key_orig);
        }
    }

    return selected;
}

std::vector<uint32_t> CegisCoreConnective::extract_and_minimize_core(
    SolverContext& ctx, const std::vector<uint32_t>& active_ids) {
    std::vector<uint32_t> core;
    try {
        auto failed = ctx.solver.get_unsat_assumptions();
        std::unordered_set<uint32_t> seen;
        for (Term* ft : failed) {
            auto it = ctx.act_to_atom_id.find(ft);
            if (it != ctx.act_to_atom_id.end() && seen.insert(it->second).second) {
                core.push_back(it->second);
            }
        }
    } catch (...) {
        core = active_ids;
    }
    std::sort(core.begin(), core.end());

    if (!opts_.use_core_minimize || core.size() <= 1) {
        return core;
    }

    // In-place deletion-based MUS minimization on the same incremental worker using
    // activation literals (zero string serialization, preserves all learned clauses!).
    std::vector<uint32_t> unk = core;
    std::vector<uint32_t> req;
    const bool is_entail = (&ctx == entail_ctx_.get());

    while (!unk.empty() && !is_timed_out()) {
        uint32_t cand = unk.back();
        unk.pop_back();
        std::vector<Term*> assumps;
        assumps.reserve(req.size() + unk.size());
        for (uint32_t id : req) assumps.push_back(is_entail ? pool_[id].entail_act : pool_[id].consist_act);
        for (uint32_t id : unk) assumps.push_back(is_entail ? pool_[id].entail_act : pool_[id].consist_act);

        LBool r = ctx.solver.check_sat_assuming(assumps);
        if (r == LBool::UNSAT) {
            // Candidate is redundant! Also drop any other unk atoms not in the new core.
            try {
                auto failed = ctx.solver.get_unsat_assumptions();
                std::unordered_set<uint32_t> in_core;
                for (Term* ft : failed) {
                    auto it = ctx.act_to_atom_id.find(ft);
                    if (it != ctx.act_to_atom_id.end()) in_core.insert(it->second);
                }
                std::vector<uint32_t> next_unk;
                next_unk.reserve(unk.size());
                for (uint32_t id : unk) {
                    if (in_core.count(id) > 0) next_unk.push_back(id);
                }
                unk = std::move(next_unk);
            } catch (...) {
            }
        } else {
            req.push_back(cand);
        }
    }
    for (uint32_t id : unk) req.push_back(id);
    std::sort(req.begin(), req.end());
    req.erase(std::unique(req.begin(), req.end()), req.end());
    return req;
}

Term* CegisCoreConnective::build_conjunction(const std::vector<uint32_t>& ids) const {
    if (ids.empty()) return th_.true_term();
    if (ids.size() == 1) return pool_[ids[0]].orig_term;
    std::vector<Term*> args;
    args.reserve(ids.size());
    for (uint32_t id : ids) args.push_back(pool_[id].orig_term);
    return th_.term(smtlib::AND, args);
}

bool CegisCoreConnective::is_exact_blocked(const std::vector<uint32_t>& sorted_ids) const {
    for (const auto& b : exact_blocked_) {
        if (b == sorted_ids) return true;
    }
    return false;
}

void CegisCoreConnective::mark_exact_blocked(const std::vector<uint32_t>& sorted_ids) {
    if (!is_exact_blocked(sorted_ids)) {
        exact_blocked_.push_back(sorted_ids);
    }
}

std::pair<LBool, Term*> CegisCoreConnective::next_solution() {
    if (!initialized_ || exhausted_) {
        return {saw_incomplete_ ? LBool::UNKNOWN : LBool::UNSAT, nullptr};
    }

    uint64_t budget_used = 0;

    // 1. Check empty conjunction (`true`) once if permitted: handles trivial `S /\ ~B` UNSAT immediately!
    if (opts_.allow_empty_conj && !tried_empty_conj_) {
        tried_empty_conj_ = true;
        ++stats_.entail_checks;
        SamplePoint empty_ce;
        LBool er = use_fresh_solvers_
                       ? check_fresh_entail({}, nullptr, &empty_ce)
                       : entail_ctx_->solver.check_sat_assuming({});
        if (er == LBool::UNSAT) {
            ++stats_.consist_checks;
            LBool cr = use_fresh_solvers_
                           ? check_fresh_consist({}, nullptr)
                           : consist_ctx_->solver.check_sat_assuming({});
            if (!use_fresh_solvers_ && cr == LBool::SAT) {
                // Independent non-incremental soundness gate before accepting `true`.
                if (check_fresh_entail({}, nullptr, &empty_ce) != LBool::UNSAT) {
                    record_ce_point(std::move(empty_ce));
                    er = LBool::SAT;
                } else if (check_fresh_consist({}, nullptr) != LBool::SAT) {
                    cr = LBool::UNSAT;
                }
            }
            if (er == LBool::UNSAT && cr == LBool::SAT) {
                Term* sol = th_.true_term();
                if (!accept_fn_ || accept_fn_(sol)) {
                    ++stats_.solutions_found;
                    mark_exact_blocked({});
                    add_blocked_solution_formula(sol);
                    if (opts_.prune_supersets_of_blocked) {
                        // Under STRONG filtering, every formula is stronger than `true`!
                        exhausted_ = true;
                    }
                    return {LBool::SAT, sol};
                }
            } else if (er == LBool::UNSAT && cr == LBool::UNSAT) {
                // Side condition S itself is UNSAT -> no consistent solution can exist!
                exhausted_ = true;
                return {LBool::UNSAT, nullptr};
            }
        } else if (er == LBool::SAT) {
            if (use_fresh_solvers_) {
                record_ce_point(std::move(empty_ce));
            } else {
                record_counterexample_from_entail_model();
            }
        }
    }

    // 2. For WEAK / NONE modes: check any pending single-atom strengthenings of previously
    //    returned solutions before searching new hitting sets.
    if (!opts_.prune_supersets_of_blocked) {
        while (!strengthen_worklist_.empty() && !is_timed_out()) {
            auto [base_core, next_idx] = strengthen_worklist_.back();
            strengthen_worklist_.pop_back();
            while (next_idx < pool_.size()) {
                uint32_t cand_id = static_cast<uint32_t>(next_idx++);
                if (pool_[cand_id].disabled) continue;
                if (std::binary_search(base_core.begin(), base_core.end(), cand_id)) continue;
                if (false_cores_.would_trigger(base_core, cand_id)) continue;

                std::vector<uint32_t> ext = base_core;
                auto it = std::lower_bound(ext.begin(), ext.end(), cand_id);
                ext.insert(it, cand_id);
                if (is_exact_blocked(ext)) continue;

                ++stats_.consist_checks;
                std::vector<uint32_t> raw_w;
                LBool cr = LBool::UNKNOWN;
                if (use_fresh_solvers_) {
                    cr = check_fresh_consist(ext, &raw_w);
                } else {
                    std::vector<Term*> c_assumps;
                    c_assumps.reserve(ext.size());
                    for (uint32_t id : ext) c_assumps.push_back(pool_[id].consist_act);
                    cr = consist_ctx_->solver.check_sat_assuming(c_assumps);
                }
                if (cr == LBool::UNSAT) {
                    auto w = use_fresh_solvers_
                                 ? minimize_core_fresh(/*is_entail=*/false, std::move(raw_w))
                                 : extract_and_minimize_core(*consist_ctx_, ext);
                    if (w.size() == 1) pool_[w[0]].disabled = true;
                    if (false_cores_.insert(std::move(w))) ++stats_.false_cores_learned;
                    continue;
                }
                if (cr != LBool::SAT) {
                    saw_incomplete_ = true;
                    continue;
                }
                if (!use_fresh_solvers_) {
                    // Fresh consistency verification before accepting strengthening.
                    std::vector<uint32_t> verify_w;
                    LBool fcr = check_fresh_consist(ext, &verify_w);
                    if (fcr == LBool::UNSAT) {
                        auto w = minimize_core_fresh(/*is_entail=*/false, std::move(verify_w));
                        if (w.size() == 1) pool_[w[0]].disabled = true;
                        if (false_cores_.insert(std::move(w))) ++stats_.false_cores_learned;
                        continue;
                    }
                    if (fcr != LBool::SAT) {
                        saw_incomplete_ = true;
                        continue;
                    }
                }
                Term* sol = build_conjunction(ext);
                mark_exact_blocked(ext);
                if (!accept_fn_ || accept_fn_(sol)) {
                    // Keep remaining indices for future calls.
                    if (next_idx < pool_.size()) {
                        strengthen_worklist_.emplace_back(base_core, next_idx);
                    }
                    strengthen_worklist_.emplace_back(ext, 0);
                    ++stats_.solutions_found;
                    return {LBool::SAT, sol};
                }
            }
        }
    }

    // 3. Exact completion & witness-model check under STRONG filtering:
    //    When `antecedent_ == nullptr`, any valid non-stronger solution C must satisfy
    //    `S /\ B /\ ~(\/_i sol_i)` SAT; if UNSAT, NO further solution can exist!
    //    (When `antecedent_ != nullptr`, `S /\ C /\ ~(\/_i sol_i)` could still hold where `~ant`
    //    holds, so we must not declare UNSAT from witness_ctx_ alone.)
    SamplePoint positive_witness;
    bool have_positive_witness = false;
    if (opts_.prune_supersets_of_blocked) {
        LBool wr = find_positive_witness_model(positive_witness);
        if (wr == LBool::UNSAT && antecedent_ == nullptr) {
            exhausted_ = true;
            return {LBool::UNSAT, nullptr};
        }
        have_positive_witness = (wr == LBool::SAT &&
                                 positive_witness.size() == grammar_.formal_params.size() &&
                                 !grammar_.formal_params.empty());
    }

    // 4. Main Variant #2 CEGIS Unsat-Core loop (Model-Guided Fast Path + False-Core Backtracking).
    constexpr size_t kEnumBatch = 16;
    constexpr size_t kMaxFalseCoreStepsPerBatch = 12;
    size_t rounds = 0;
    size_t post_exhaust_ce_steps = 0;

    auto inject_deferred_seeds = [&]() -> bool {
        if (deferred_seeds_loaded_) return false;
        deferred_seeds_loaded_ = true;
        bool any = false;
        for (Term* seed_orig : deferred_seeds_) {
            if (!seed_orig || !seed_orig->sort()->real_sort()->is_bool_sort()) continue;
            Term* seed_var = seed_orig;
            if (!orig_to_param_.empty()) {
                seed_var = transform_term(th_, seed_orig, [&](Term* sub) -> Term* {
                    auto it = orig_to_param_.find(sub);
                    return (it != orig_to_param_.end()) ? static_cast<Term*>(it->second) : sub;
                });
            }
            if (add_atom_to_pool(seed_var, seed_orig)) any = true;
        }
        return any;
    };

    auto try_candidate_subset = [&](const std::vector<uint32_t>& D,
                                    const std::unordered_set<uint32_t>& extra_forbid,
                                    bool& out_learned_false_core,
                                    bool& out_rejected_by_filter,
                                    bool& out_added_ce) -> Term* {
        out_learned_false_core = false;
        out_rejected_by_filter = false;
        out_added_ce = false;
        if (D.empty()) return nullptr;

        ++stats_.entail_checks;
        std::vector<uint32_t> U;
        if (use_fresh_solvers_) {
            std::vector<uint32_t> raw_core;
            SamplePoint fresh_ce;
            LBool er = check_fresh_entail(D, &raw_core, &fresh_ce);
            if (er == LBool::SAT) {
                out_added_ce = record_ce_point(std::move(fresh_ce));
                return nullptr;
            }
            if (er == LBool::UNKNOWN) {
                saw_incomplete_ = true;
                return nullptr;
            }
            U = minimize_core_fresh(/*is_entail=*/true, std::move(raw_core));
        } else {
            std::vector<Term*> e_assumps;
            e_assumps.reserve(D.size());
            for (uint32_t id : D) e_assumps.push_back(pool_[id].entail_act);

            LBool er = entail_ctx_->solver.check_sat_assuming(e_assumps);
            if (er == LBool::SAT) {
                out_added_ce = record_counterexample_from_entail_model();
                return nullptr;
            }
            if (er == LBool::UNKNOWN) {
                saw_incomplete_ = true;
                return nullptr;
            }

            // er == LBool::UNSAT: extract subset-minimal unsat core U <= D!
            U = extract_and_minimize_core(*entail_ctx_, D);
        }
        if (U.empty()) {
            if (!opts_.allow_empty_conj || is_exact_blocked(U)) {
                U.push_back(D.front());
            }
        }

        // Check side-condition consistency: S /\ U
        ++stats_.consist_checks;
        if (use_fresh_solvers_) {
            std::vector<uint32_t> raw_w;
            LBool cr = check_fresh_consist(U, &raw_w);
            if (cr == LBool::UNSAT) {
                std::vector<uint32_t> W = minimize_core_fresh(/*is_entail=*/false, std::move(raw_w));
                if (W.empty()) {
                    exhausted_ = true;
                    return nullptr;
                }
                if (W.size() == 1) pool_[W[0]].disabled = true;
                if (false_cores_.insert(std::move(W))) {
                    ++stats_.false_cores_learned;
                    out_learned_false_core = true;
                }
                return nullptr;
            }
            if (cr == LBool::UNKNOWN) {
                saw_incomplete_ = true;
                if (opts_.prune_supersets_of_blocked) blocked_supersets_.insert(U);
                else mark_exact_blocked(U);
                return nullptr;
            }
        } else {
            std::vector<Term*> c_assumps;
            c_assumps.reserve(U.size());
            for (uint32_t id : U) c_assumps.push_back(pool_[id].consist_act);

            LBool cr = consist_ctx_->solver.check_sat_assuming(c_assumps);
            if (cr == LBool::UNSAT) {
                std::vector<uint32_t> W = extract_and_minimize_core(*consist_ctx_, U);
                if (W.empty()) {
                    exhausted_ = true;
                    return nullptr;
                }
                if (W.size() == 1) pool_[W[0]].disabled = true;
                if (false_cores_.insert(std::move(W))) {
                    ++stats_.false_cores_learned;
                    out_learned_false_core = true;
                }
                return nullptr;
            }
            if (cr == LBool::UNKNOWN) {
                saw_incomplete_ = true;
                if (opts_.prune_supersets_of_blocked) blocked_supersets_.insert(U);
                else mark_exact_blocked(U);
                return nullptr;
            }

            // Mandatory independent non-incremental soundness gate before accepting `U`:
            // guarantees no incremental theory state leak can ever emit an unsound solution,
            // even when `:check-abducts` is false!
            SamplePoint verify_ce;
            LBool fer = check_fresh_entail(U, /*out_core=*/nullptr, &verify_ce);
            if (fer != LBool::UNSAT) {
                // Incremental entail worker disagreed with fresh check: permanently switch
                // to clean non-incremental mode for this session and recover cleanly.
                use_fresh_solvers_ = true;
                entail_ctx_.reset();
                consist_ctx_.reset();
                witness_ctx_.reset();
                if (fer == LBool::SAT) {
                    out_added_ce = record_ce_point(std::move(verify_ce));
                } else {
                    saw_incomplete_ = true;
                }
                return nullptr;
            }
            std::vector<uint32_t> verify_w;
            LBool fcr = check_fresh_consist(U, &verify_w);
            if (fcr != LBool::SAT) {
                use_fresh_solvers_ = true;
                entail_ctx_.reset();
                consist_ctx_.reset();
                witness_ctx_.reset();
                if (fcr == LBool::UNSAT) {
                    std::vector<uint32_t> W = minimize_core_fresh(/*is_entail=*/false, std::move(verify_w));
                    if (W.empty()) {
                        exhausted_ = true;
                        return nullptr;
                    }
                    if (W.size() == 1) pool_[W[0]].disabled = true;
                    if (false_cores_.insert(std::move(W))) {
                        ++stats_.false_cores_learned;
                        out_learned_false_core = true;
                    }
                } else {
                    saw_incomplete_ = true;
                }
                return nullptr;
            }
        }

        Term* sol = build_conjunction(U);
        bool already = is_exact_blocked(U);
        bool accepted = !already && (!accept_fn_ || accept_fn_(sol));

        if (opts_.prune_supersets_of_blocked) {
            blocked_supersets_.insert(U);
        } else {
            mark_exact_blocked(U);
            if (!exclusion_worklist_.empty()) {
                exclusion_worklist_.erase(exclusion_worklist_.begin());
            }
            for (uint32_t uid : U) {
                std::vector<uint32_t> next_mask(extra_forbid.begin(), extra_forbid.end());
                next_mask.push_back(uid);
                std::sort(next_mask.begin(), next_mask.end());
                next_mask.erase(std::unique(next_mask.begin(), next_mask.end()), next_mask.end());
                if (exclusion_worklist_.size() < 64) {
                    exclusion_worklist_.push_back(std::move(next_mask));
                }
            }
        }

        if (accepted) {
            if (!opts_.prune_supersets_of_blocked) {
                strengthen_worklist_.emplace_back(U, 0);
            }
            add_blocked_solution_formula(sol);
            ++stats_.solutions_found;
            return sol;
        }
        out_rejected_by_filter = true;
        return nullptr;
    };

    while (!is_timed_out() && !exhausted_) {
        if (pool_.empty()) {
            if (!enumerate_more_atoms(kEnumBatch, budget_used)) {
                if (!inject_deferred_seeds()) break;
            }
        }

        bool made_progress = false;
        const bool enum_done = (!enumerator_ || enumerator_->is_exhausted()) && deferred_seeds_loaded_;
        const size_t max_post_exhaust_ce = std::max<size_t>(pool_.size() * 2, 32);

        // Fast Path A: Model-guided conjunction D_M = {e in pool : M_witness(e) == true}.
        // Every atom in D_M is true in M_witness |= S /\ B /\ ~(\/_i sol_i), so S /\ D_M is
        // guaranteed SAT with ZERO false cores!
        if (have_positive_witness) {
            std::vector<uint32_t> D_M = build_model_guided_cover(positive_witness);
            if (!D_M.empty()) {
                bool fc = false, rej = false, added_ce = false;
                std::unordered_set<uint32_t> none_forbid;
                if (Term* sol = try_candidate_subset(D_M, none_forbid, fc, rej, added_ce)) {
                    return {LBool::SAT, sol};
                }
                if (exhausted_) return {LBool::UNSAT, nullptr};
                if (fc || rej) {
                    made_progress = true;
                } else if (added_ce) {
                    if (!enum_done || post_exhaust_ce_steps < max_post_exhaust_ce) {
                        if (enum_done) ++post_exhaust_ce_steps;
                        made_progress = true;
                    } else {
                        saw_incomplete_ = true;
                    }
                }
            }
        }

        // General Path B: Variant #2 greedy cover with false-core backtracking (handles
        // restricted grammars whose valid predicates happen to be false on positive_witness,
        // as well as theories where concrete evaluation is partial/unavailable).
        size_t inner = 0;
        std::vector<uint32_t> prev_D;
        while (inner++ < kMaxFalseCoreStepsPerBatch && !is_timed_out() && !exhausted_) {
            std::unordered_set<uint32_t> extra_forbid;
            if (!opts_.prune_supersets_of_blocked && !exclusion_worklist_.empty()) {
                const auto& mask = exclusion_worklist_.front();
                extra_forbid.insert(mask.begin(), mask.end());
            }

            std::vector<uint32_t> D = build_greedy_cover(extra_forbid);
            if (D.empty()) {
                if (!opts_.prune_supersets_of_blocked && !exclusion_worklist_.empty()) {
                    exclusion_worklist_.erase(exclusion_worklist_.begin());
                    continue;
                }
                break;
            }
            if (D == prev_D) {
                break;
            }
            prev_D = D;

            bool learned_fc = false, rejected_filter = false, added_ce = false;
            if (Term* sol = try_candidate_subset(D, extra_forbid, learned_fc, rejected_filter, added_ce)) {
                return {LBool::SAT, sol};
            }
            if (exhausted_) return {LBool::UNSAT, nullptr};
            if (learned_fc || rejected_filter) {
                made_progress = true;
                prev_D.clear();
                continue;
            }
            if (added_ce) {
                if (!enum_done || post_exhaust_ce_steps < max_post_exhaust_ce) {
                    if (enum_done) ++post_exhaust_ce_steps;
                    made_progress = true;
                    continue;
                }
                saw_incomplete_ = true;
                break;
            }
            if (!opts_.prune_supersets_of_blocked && !exclusion_worklist_.empty()) {
                exclusion_worklist_.erase(exclusion_worklist_.begin());
                prev_D.clear();
                continue;
            }
            break;
        }

        ++rounds;
        // After a few rounds of small grammar atoms, load deferred MBP/goal seeds if any remain.
        if (!deferred_seeds_loaded_ && rounds >= 4) {
            if (inject_deferred_seeds()) continue;
        }

        if (!enumerate_more_atoms(kEnumBatch, budget_used)) {
            if (inject_deferred_seeds()) continue;
            if (!made_progress) break;
        }
    }

    if (exhausted_) return {LBool::UNSAT, nullptr};
    if (is_timed_out() || saw_incomplete_ || opts_.max_size > 0 ||
        (enumerator_ && !enumerator_->is_exhausted())) {
        return {LBool::UNKNOWN, nullptr};
    }
    exhausted_ = true;
    return {LBool::UNSAT, nullptr};
}

} // namespace helix::sygus
