#include "theory/bv/bv_theory.hpp"
#include "theory/bv/bv_theory_internal.hpp"
#include "convert/lambda_lift.hpp"
#include "logic/pb_utils.hpp"
#include "logic/exceptions.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "sat/sat_solver_factory.hpp"
#include "theory/bv/bv_normalize.hpp"
#include "theory/bv/bv_preproc.hpp"
#include "theory/bv/bv_sls.hpp"
#include "theory/fp/fp_rewriter.hpp"
#include "theory/fp/fp_value.hpp"

#include <algorithm>
#include <array>
#include <cassert>
#include <functional>
#include <sstream>

namespace helix::bv {

using bv_detail::is_opaque_sort;
using bv_detail::is_supported_array_lambda;

namespace {

int term_req_trampoline(void* state) {
    auto* tr = static_cast<TerminationRequest*>(state);
    return (tr && tr->is_termination_requested()) ? 1 : 0;
}

bool has_unsupported_lambda(const Term* root) {
    if (!root) return false;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> st{root};
    while (!st.empty()) {
        const Term* cur = st.back();
        st.pop_back();
        if (!cur || !vis.insert(cur).second) continue;
        if (cur->is_lambda()) {
            if (!is_supported_array_lambda(cur)) return true;
            continue;
        }
        if (cur->is_annotated()) st.push_back(cur->as_annot()->subterm());
        else if (cur->is_let()) {
            st.push_back(cur->as_let()->subterm());
            for (Term* v : cur->as_let()->values()) st.push_back(v);
        } else if (cur->is_application()) {
            for (Term* p : cur->as_app()->parameters()) st.push_back(p);
        }
    }
    return false;
}

using SubstMap = std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>;

struct BatchSubstCand {
    Term* var;
    Term* rhs;
    size_t idx;
};

// Iterative O(V + E) Tarjan SCC filter: returns indices of candidates whose variable
// is NOT part of any cycle in `term_edges ∪ existing_subst ∪ cand_subst`.
// Note: assumes `existing_subst` is already acyclic (maintained inductively).
std::vector<bool> filter_acyclic_substs(
    const Theory& th,
    const std::vector<BatchSubstCand>& cands,
    const SubstMap& existing_subst) {
    std::vector<bool> keep(cands.size(), false);
    if (cands.empty()) return keep;

    SubstMap cand_map;
    cand_map.reserve(cands.size() * 2);
    for (const auto& c : cands) cand_map.emplace(c.var, c.rhs);

    auto is_const_lit = [&](Term* t) noexcept {
        return !t || t == th.true_term() || t == th.false_term() || t->is_constant() ||
               Theory::is_rm_const(t);
    };

    std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq> node_id;
    node_id.reserve(cands.size() * 4);
    std::vector<Term*> id_term;
    std::vector<uint32_t> disc;
    std::vector<uint32_t> low;
    std::vector<uint8_t> on_stack;
    std::vector<uint8_t> in_cycle;
    std::vector<uint32_t> tarjan_st;
    uint32_t timer = 1;

    auto get_id = [&](Term* t) -> uint32_t {
        auto [it, ins] = node_id.emplace(t, static_cast<uint32_t>(id_term.size()));
        if (ins) {
            id_term.push_back(t);
            disc.push_back(0);
            low.push_back(0);
            on_stack.push_back(0);
            in_cycle.push_back(0);
        }
        return it->second;
    };

    struct Frame {
        uint32_t u;
        size_t child_i;
        uint32_t pending_child; // UINT32_MAX if none
        Term* let_sub;
        size_t n_children;
        uint8_t kind; // 0=subst, 1=annot, 2=let, 3=app, 4=leaf
    };
    std::vector<Frame> call_st;

    auto make_frame = [&](uint32_t u) -> Frame {
        Term* t = id_term[u];
        Frame f{u, 0, UINT32_MAX, nullptr, 0, 4};
        if (is_const_lit(t)) return f;
        if (auto sit = existing_subst.find(t); sit != existing_subst.end()) {
            f.kind = 0; f.let_sub = sit->second; f.n_children = 1; return f;
        }
        if (auto cit = cand_map.find(t); cit != cand_map.end()) {
            f.kind = 0; f.let_sub = cit->second; f.n_children = 1; return f;
        }
        if (t->is_annotated()) {
            f.kind = 1; f.let_sub = t->as_annot()->subterm(); f.n_children = 1; return f;
        }
        if (t->is_lambda()) {
            f.kind = 1; f.let_sub = t->as_lambda()->subterm(); f.n_children = 1; return f;
        }
        if (t->is_let()) {
            f.kind = 2; f.let_sub = t->as_let()->subterm();
            f.n_children = 1 + t->as_let()->values().size();
            return f;
        }
        if (t->is_application()) {
            f.kind = 3; f.n_children = t->as_app()->num_params(); return f;
        }
        return f;
    };

    auto child_at = [&](const Frame& f, size_t i) -> Term* {
        if (f.kind == 0 || f.kind == 1) return f.let_sub;
        if (f.kind == 2) return i == 0 ? f.let_sub : id_term[f.u]->as_let()->values()[i - 1];
        if (f.kind == 3) return id_term[f.u]->as_app()->param(i);
        return nullptr;
    };

    for (const auto& c : cands) {
        if (is_const_lit(c.rhs)) continue;
        uint32_t root = get_id(c.var);
        if (disc[root] != 0) continue;
        disc[root] = low[root] = timer++;
        tarjan_st.push_back(root);
        on_stack[root] = 1;
        call_st.push_back(make_frame(root));

        while (!call_st.empty()) {
            Frame& f = call_st.back();
            if (f.pending_child != UINT32_MAX) {
                if (low[f.pending_child] < low[f.u]) low[f.u] = low[f.pending_child];
                f.pending_child = UINT32_MAX;
            }
            if (f.child_i < f.n_children) {
                Term* ct = child_at(f, f.child_i++);
                if (is_const_lit(ct)) continue;
                uint32_t v = get_id(ct);
                if (disc[v] == 0) {
                    f.pending_child = v;
                    disc[v] = low[v] = timer++;
                    tarjan_st.push_back(v);
                    on_stack[v] = 1;
                    call_st.push_back(make_frame(v));
                } else if (on_stack[v] && disc[v] < low[f.u]) {
                    low[f.u] = disc[v];
                }
            } else {
                uint32_t u = f.u;
                call_st.pop_back();
                if (low[u] == disc[u]) {
                    uint32_t first = tarjan_st.back();
                    tarjan_st.pop_back();
                    on_stack[first] = 0;
                    if (first != u) {
                        in_cycle[first] = 1;
                        while (true) {
                            uint32_t w = tarjan_st.back();
                            tarjan_st.pop_back();
                            on_stack[w] = 0;
                            in_cycle[w] = 1;
                            if (w == u) break;
                        }
                    }
                }
            }
        }
    }

    for (size_t i = 0; i < cands.size(); ++i) {
        if (is_const_lit(cands[i].rhs)) {
            keep[i] = (cands[i].var != cands[i].rhs);
        } else {
            auto it = node_id.find(cands[i].var);
            keep[i] = (it != node_id.end()) && !in_cycle[it->second];
        }
    }
    return keep;
}

} // namespace

BvTheory::BvTheory(Theory& th, LogProxy& logger, TerminationRequest* term_req)
    : th_(th), logger_(logger), term_req_(term_req), rewriter_(th), word_blaster_(th) {
    word_blaster_.set_leaf_callback([this](Term* leaf) { on_fp_leaf(leaf); });
}

BvTheory::~BvTheory() = default;

bool BvTheory::can_handle(const Theory& th,
                          std::span<Term* const> assertions,
                          std::span<Term* const> assumptions) {
    bool is_bv_or_fp_logic = th.logic().is_bit_vector() || th.logic().is_floating_point();
    auto scan = fp::scan_pure_bv_fp(assertions, assumptions,
                                    /*allow_quant=*/false, /*allow_lambda=*/true);
    if (!scan.supported) return false;
    return scan.saw_bv_or_fp || is_bv_or_fp_logic;
}

void BvTheory::reset() {
    sat_.reset();
    backend_name_.clear();
    core_mode_ = false;
    enc_.reset();
    bb_.reset();
    aig_.reset();
    rewriter_.clear_cache();
    word_blaster_.reset();
    deferred_fp_valid_lits_.clear();
    in_model_query_ = false;
    fp_wb_depth_ = 0;
    eager_fp_probe_ = false;
    eager_fp_wide_cnt_ = 0;
    cur_level_ = 0;
    level_acts_.clear();
    synced_assertions_.clear();
    synced_marks_.clear();
    subst_map_.clear();
    subst_undo_.clear();
    subst_marks_.clear();
    bv_merge_.clear();
    unsat_core_names_.clear();
    unsat_assumptions_.clear();
    expanded_closed_cache_.clear();
    bool_cache_.clear();
    bv_cache_.clear();
    opaque_cache_.clear();
    udiv_rem_cache_.clear();
    sdiv_rem_cache_.clear();
    bv_merge_marks_.clear();
    bool_cache_undo_.clear();
    bool_cache_marks_.clear();
    bv_cache_undo_.clear();
    bv_cache_marks_.clear();
    opaque_cache_undo_.clear();
    opaque_cache_marks_.clear();
    udiv_rem_undo_.clear();
    udiv_rem_marks_.clear();
    sdiv_rem_undo_.clear();
    sdiv_rem_marks_.clear();
    lazy_bv_ops_.clear();
    lazy_bv_op_map_.clear();
    lazy_udiv_rem_bits_.clear();
    lazy_sdiv_rem_bits_.clear();
    opaque_eq_cache_.clear();
    opaque_eq_list_.clear();
    fun_solver_.clear();
    array_solver_.clear();
    ite_opaque_apps_.clear();
    ite_opaque_seen_.clear();
    opaque_terms_.clear();
    opaque_id_.clear();
    emitted_lemmas_.clear();
    round_val_cache_.clear();
    round_val_gen_ = 1;
    fresh_ctr_ = 0;
    model_opaque_vals_.clear();
    model_sls_vals_.clear();
    eval_memo_.clear();
    sls_active_ = false;
    model_uf_tables_.clear();
    model_arr_entries_.clear();
    model_arr_defaults_.clear();
    model_sort_defaults_.clear();
    model_u_ctr_ = 0;
    declared_consts_.clear();
    sat_lrat_active_ = false;
    last_lrat_proof_.clear();
    last_sat_assumptions_.clear();
}

const std::vector<std::pair<uint64_t, std::vector<int32_t>>>& BvTheory::traced_original_clauses() const {
    static const std::vector<std::pair<uint64_t, std::vector<int32_t>>> kEmpty;
    return sat_ ? sat_->traced_original_clauses() : kEmpty;
}

void BvTheory::ensure_initialized(std::string_view backend, bool track_cores) {
    std::string req(backend);
    if (sat_ && backend_name_ == req && core_mode_ == track_cores && sat_lrat_active_ == lrat_mode_) return;
    uint32_t saved_level = cur_level_;
    reset();
    cur_level_ = saved_level;
    synced_marks_.assign(saved_level, 0);
    subst_marks_.assign(saved_level, 0);
    bv_merge_marks_.assign(saved_level, 0);
    bool_cache_marks_.assign(saved_level, 0);
    bv_cache_marks_.assign(saved_level, 0);
    opaque_cache_marks_.assign(saved_level, 0);
    udiv_rem_marks_.assign(saved_level, 0);
    sdiv_rem_marks_.assign(saved_level, 0);
    for (uint32_t i = 0; i < saved_level; ++i) bv_merge_.push();
    backend_name_ = req;
    core_mode_ = track_cores;
    sat_ = make_sat_solver(backend, th_, logger_, term_req_);
    sat_lrat_active_ = false;
    if (lrat_mode_) {
        if (!sat_->supports_lrat_tracing() || !sat_->enable_lrat_tracing()) {
            throw SMTLIBException("SAT backend '" + std::string(sat_->name()) +
                                  "' does not support LRAT proof tracing");
        }
        sat_lrat_active_ = true;
    }
    if (!sat_profile_.empty() && sat_profile_ != "default") {
        sat_->set_profile(sat_profile_);
    }
    if (term_req_) {
        sat_->set_terminate(term_req_, term_req_trampoline);
    }
    aig_ = std::make_unique<AigMgr>();
    bb_ = std::make_unique<BitBlaster>(*aig_);
    enc_ = std::make_unique<AigCnfEncoder>(*aig_, *sat_);
    enc_->set_term_req(term_req_);
    // PERMANENT mode keeps wire Tseitin definitions reusable across push/pop!
    enc_->set_level_mode(AigCnfEncoder::LevelMode::PERMANENT);
    level_acts_.assign(saved_level + 1, 0);
}

int32_t BvTheory::get_level_act(uint32_t level) {
    if (level >= level_acts_.size()) level_acts_.resize(level + 1, 0);
    if (level_acts_[level] == 0) {
        level_acts_[level] = sat_->new_var();
    }
    return level_acts_[level];
}

void BvTheory::push() {
    synced_marks_.push_back(synced_assertions_.size());
    subst_marks_.push_back(subst_undo_.size());
    bv_merge_marks_.push_back(bv_merge_.merge_count());
    bool_cache_marks_.push_back(bool_cache_undo_.size());
    bv_cache_marks_.push_back(bv_cache_undo_.size());
    opaque_cache_marks_.push_back(opaque_cache_undo_.size());
    udiv_rem_marks_.push_back(udiv_rem_undo_.size());
    sdiv_rem_marks_.push_back(sdiv_rem_undo_.size());
    bv_merge_.push();
    ++cur_level_;
    if (sat_ && cur_level_ >= level_acts_.size()) {
        level_acts_.resize(cur_level_ + 1, 0);
    }
}

void BvTheory::pop(uint32_t levels) {
    if (sat_) sat_->release_model();
    for (uint32_t i = 0; i < levels; ++i) {
        if (cur_level_ == 0) break;
        if (sat_) {
            if (cur_level_ < level_acts_.size() && level_acts_[cur_level_] != 0) {
                // Permanently disable assertions belonging to this popped level
                sat_->add_clause({-level_acts_[cur_level_]});
                level_acts_[cur_level_] = 0;
            }
        }
        if (!synced_marks_.empty()) {
            size_t m = synced_marks_.back();
            synced_marks_.pop_back();
            if (sat_) {
                for (size_t k = m; k < synced_assertions_.size(); ++k) {
                    if (synced_assertions_[k].core_act != 0) {
                        sat_->add_clause({-synced_assertions_[k].core_act});
                    }
                }
            }
            synced_assertions_.resize(m);
        }
        if (!subst_marks_.empty()) {
            size_t sm = subst_marks_.back();
            subst_marks_.pop_back();
            while (subst_undo_.size() > sm) {
                subst_map_.erase(subst_undo_.back());
                subst_undo_.pop_back();
            }
            rewriter_.clear_cache();
        }
        if (!bool_cache_marks_.empty()) {
            size_t bm = bool_cache_marks_.back();
            bool_cache_marks_.pop_back();
            while (bool_cache_undo_.size() > bm) {
                bool_cache_.erase(bool_cache_undo_.back());
                bool_cache_undo_.pop_back();
            }
        }
        if (!bv_cache_marks_.empty()) {
            size_t vm = bv_cache_marks_.back();
            bv_cache_marks_.pop_back();
            while (bv_cache_undo_.size() > vm) {
                bv_cache_.erase(bv_cache_undo_.back());
                bv_cache_undo_.pop_back();
            }
        }
        if (!opaque_cache_marks_.empty()) {
            size_t om = opaque_cache_marks_.back();
            opaque_cache_marks_.pop_back();
            while (opaque_cache_undo_.size() > om) {
                opaque_cache_.erase(opaque_cache_undo_.back());
                opaque_cache_undo_.pop_back();
            }
        }
        if (!udiv_rem_marks_.empty()) {
            size_t um = udiv_rem_marks_.back();
            udiv_rem_marks_.pop_back();
            while (udiv_rem_undo_.size() > um) {
                udiv_rem_cache_.erase(udiv_rem_undo_.back());
                udiv_rem_undo_.pop_back();
            }
        }
        if (!sdiv_rem_marks_.empty()) {
            size_t sm2 = sdiv_rem_marks_.back();
            sdiv_rem_marks_.pop_back();
            while (sdiv_rem_undo_.size() > sm2) {
                sdiv_rem_cache_.erase(sdiv_rem_undo_.back());
                sdiv_rem_undo_.pop_back();
            }
        }
        if (!bv_merge_marks_.empty()) bv_merge_marks_.pop_back();
        bv_merge_.pop();
        --cur_level_;
    }
    unsat_core_names_.clear();
    unsat_assumptions_.clear();
    last_lrat_proof_.clear();
    last_sat_assumptions_.clear();
    model_sls_vals_.clear();
    eval_memo_.clear();
    sls_active_ = false;
    if (!array_solver_.lambdas().empty()) {
        // Lambda terms and their opaque equality literals are not level-scoped in
        // BvArraySolver; reset cleanly on pop while preserving cur_level_ so dead
        // popped-level lambda equalities cannot leak into subsequent checks.
        uint32_t saved_level = cur_level_;
        reset();
        cur_level_ = saved_level;
        synced_marks_.assign(saved_level, 0);
        subst_marks_.assign(saved_level, 0);
        bv_merge_marks_.assign(saved_level, 0);
        bool_cache_marks_.assign(saved_level, 0);
        bv_cache_marks_.assign(saved_level, 0);
        opaque_cache_marks_.assign(saved_level, 0);
        udiv_rem_marks_.assign(saved_level, 0);
        sdiv_rem_marks_.assign(saved_level, 0);
        for (uint32_t i = 0; i < saved_level; ++i) bv_merge_.push();
        level_acts_.assign(saved_level + 1, 0);
    }
}

BvResult BvTheory::solve(std::span<Term* const> assertions,
                         std::span<Term* const> assumptions,
                         std::string_view backend) {
    return solve(assertions, {}, {}, assumptions, backend, false, false);
}

BvResult BvTheory::solve(std::span<Term* const> assertions,
                         std::span<const size_t> assertion_marks,
                         std::span<const std::string> assertion_names,
                         std::span<Term* const> assumptions,
                         std::string_view backend,
                         bool track_cores,
                         bool track_assumptions) {
    if (is_prefix_synced(assertions)) {
        auto suffix = assertions.subspan(synced_assertions_.size());
        if (!suffix.empty() || !assumptions.empty()) {
            auto scan = fp::scan_pure_bv_fp(suffix, assumptions,
                                            /*allow_quant=*/false, /*allow_lambda=*/true);
            if (!scan.supported) return BvResult::UNSUPPORTED;
        }
    } else if (!can_handle(th_, assertions, assumptions)) {
        return BvResult::UNSUPPORTED;
    }
    ensure_initialized(backend, track_cores);
    sat_->release_model();
    unsat_core_names_.clear();
    unsat_assumptions_.clear();
    last_lrat_proof_.clear();
    last_sat_assumptions_.clear();
    model_sls_vals_.clear();
    eval_memo_.clear();
    sls_active_ = false;
    work_steps_ = 0;
    auto should_cancel = [this]() -> bool {
        return term_req_ && term_req_->is_termination_requested();
    };

    try {
    // Sync only newly added assertions since the previous solve() (incremental level mode!)
    size_t start_idx = synced_assertions_.size();
    const size_t saved_subst_undo_sz = subst_undo_.size();
    const size_t saved_bv_merge_cnt = bv_merge_.merge_count();
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> newly_declared_in_subst;
    bool any_new_subst_def = false;
    const bool allow_global_preproc = !lrat_mode_ && !track_cores && !track_assumptions && cur_level_ == 0 &&
                                      assertion_marks.empty() && start_idx == 0;
    // On fresh single-query FP solves, run a bounded-conflict eager probe first so SAT FP chains
    // (Float32/Float64 mul+div) solve immediately without CEGAR clause pollution; if the probe
    // hits its conflict limit, cleanly reset and fall back to full 2-tier lazy BV abstraction.
    eager_fp_probe_ = allow_global_preproc && th_.logic().is_floating_point() && !fp_probe_exhausted_;
    eager_fp_wide_cnt_ = 0;
    struct EagerProbeGuard {
        bool& flag;
        explicit EagerProbeGuard(bool& f) noexcept : flag(f) {}
        ~EagerProbeGuard() noexcept { flag = false; }
    } eager_probe_guard(eager_fp_probe_);
    std::vector<Term*> new_rewritten;
    new_rewritten.reserve(assertions.size() > start_idx ? assertions.size() - start_idx : 0);
    for (size_t i = start_idx; i < assertions.size(); ++i) {
        if (should_cancel()) return BvResult::UNKNOWN;
        Term* ea = assertions[i] ? expand_definitions(th_, assertions[i], should_cancel) : th_.true_term();
        if (!ea) return BvResult::UNKNOWN;
        new_rewritten.push_back(allow_global_preproc ? ea : rewriter_.rewrite(ea, subst_map_, term_req_));
    }

    const size_t orig_batch_n = new_rewritten.size();
    std::vector<bool> skip_assert(new_rewritten.size(), false);
    std::vector<bool> is_subst_def(new_rewritten.size(), false);
    std::vector<Term*> preproc_implied;
    const bool single_level_batch = assertion_marks.empty() || start_idx >= assertion_marks.back();

    if (allow_global_preproc) {
        const bool can_elide = bool_cache_.empty() && bv_cache_.empty() && opaque_id_.empty();
        BvResult pr = run_level0_preproc(new_rewritten, skip_assert, is_subst_def,
                                         can_elide, /*run_elim_lambda=*/true,
                                         sat_ ? sat_->name() : backend);
        if (pr == BvResult::UNSAT || pr == BvResult::UNKNOWN) return pr;

        // Pull flattened conjuncts AND backbone unit literals out of `new_rewritten` so
        // `synced_assertions_` stays strictly 1-to-1 aligned with user `assertions[0..n-1]`.
        if (new_rewritten.size() > orig_batch_n) {
            for (size_t k = orig_batch_n; k < new_rewritten.size(); ++k) {
                if (k < skip_assert.size() && skip_assert[k]) continue;
                Term* imp = new_rewritten[k];
                bool already_def = (k < is_subst_def.size() && is_subst_def[k]);
                if (!already_def) {
                    imp = rewriter_.rewrite(imp, subst_map_, term_req_);
                }
                if (imp == th_.false_term()) return BvResult::UNSAT;
                if (imp != th_.true_term()) preproc_implied.push_back(imp);
            }
            new_rewritten.resize(orig_batch_n);
            skip_assert.resize(orig_batch_n);
            is_subst_def.resize(orig_batch_n);
        }
    } else if (!lrat_mode_ && !track_cores && single_level_batch && !new_rewritten.empty()) {
        // Incremental single-level variable substitution (never elides defining equalities).
        bool pass_changed = false;
        auto is_lit_term = [&](Term* t) noexcept {
            return t == th_.true_term() || t == th_.false_term() || t->is_constant() ||
                   Theory::is_rm_const(t);
        };
        for (int pass = 0; pass < 12; ++pass) {
            const bool need_rewrite = (pass > 0);
            std::vector<BatchSubstCand> cands;
            std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> cand_idx_of;
            for (size_t k = 0; k < new_rewritten.size(); ++k) {
                if (should_cancel()) return BvResult::UNKNOWN;
                if (skip_assert[k] || is_subst_def[k]) continue;
                Term* rw = need_rewrite
                    ? rewriter_.rewrite(new_rewritten[k], subst_map_, term_req_)
                    : new_rewritten[k];
                new_rewritten[k] = rw;
                Term *var = nullptr, *rhs = nullptr;
                if (rewriter_.extract_substitution_candidate(rw, subst_map_, var, rhs)) {
                    if (bv_cache_.count(var) && !bv_cache_.count(rhs) &&
                        rhs->sort()->is_bitvec_sort() && rhs->is_application() &&
                        rhs->as_app()->function()->num_params() == 0 &&
                        rhs->as_app()->function()->is_uninterpreted() &&
                        !rhs->as_app()->function()->is_defined() &&
                        !subst_map_.count(rhs)) {
                        std::swap(var, rhs);
                    }
                    auto [it, ins] = cand_idx_of.emplace(var, cands.size());
                    if (ins) {
                        cands.push_back({var, rhs, k});
                    } else if (is_lit_term(rhs) && !is_lit_term(cands[it->second].rhs)) {
                        cands[it->second] = {var, rhs, k};
                    }
                }
            }
            auto keep = filter_acyclic_substs(th_, cands, subst_map_);
            bool this_changed = false;
            for (size_t ci = 0; ci < cands.size(); ++ci) {
                if (!keep[ci]) continue;
                subst_map_.emplace(cands[ci].var, cands[ci].rhs);
                subst_undo_.push_back(cands[ci].var);
                if (declared_consts_.insert(cands[ci].var).second) {
                    newly_declared_in_subst.insert(cands[ci].var);
                }
                is_subst_def[cands[ci].idx] = true;
                any_new_subst_def = true;
                this_changed = true;
            }
            if (this_changed) {
                rewriter_.clear_cache();
                pass_changed = true;
            } else {
                pass_changed = false;
                break;
            }
        }
        if (pass_changed) {
            for (size_t k = 0; k < new_rewritten.size(); ++k) {
                if (should_cancel()) return BvResult::UNKNOWN;
                if (!skip_assert[k] && !is_subst_def[k]) {
                    new_rewritten[k] = rewriter_.rewrite(new_rewritten[k], subst_map_, term_req_);
                }
            }
        }
    }

    // Verified Bitwuzla-style propagation local search for pure QF_BV fresh level-0 solves:
    // Only returns SAT when no prior push/pop left stale AIG/opaque caches, and only after
    // independently verifying every original assertion via eval_term_rec()!
    if (!th_.logic().is_floating_point() &&
        !track_cores && !track_assumptions && cur_level_ == 0 && assertion_marks.empty() &&
        start_idx == 0 && assumptions.empty() && !new_rewritten.empty() &&
        bool_cache_.empty() && bv_cache_.empty() && opaque_id_.empty()) {
        std::vector<Term*> sls_asserts;
        sls_asserts.reserve(new_rewritten.size() + preproc_implied.size());
        bool has_false = false;
        for (size_t k = 0; k < new_rewritten.size(); ++k) {
            if (!skip_assert[k] && new_rewritten[k] != th_.true_term()) {
                if (new_rewritten[k] == th_.false_term()) { has_false = true; break; }
                sls_asserts.push_back(new_rewritten[k]);
            }
        }
        if (!has_false) {
            for (Term* imp : preproc_implied) {
                if (imp && imp != th_.true_term()) {
                    if (imp == th_.false_term()) { has_false = true; break; }
                    sls_asserts.push_back(imp);
                }
            }
        }
        if (!has_false && !sls_asserts.empty()) {
            BvSls::ModelMap sls_model;
            if (BvSls::try_solve(th_, sls_asserts, sls_model, term_req_)) {
                model_sls_vals_ = std::move(sls_model);
                eval_memo_.clear();
                sls_active_ = true;
                std::string ver_err;
                if (check_assertions(assertions, ver_err)) {
                    for (const auto& [vt, _] : model_sls_vals_) declared_consts_.insert(vt);
                    return BvResult::SAT;
                }
                model_sls_vals_.clear();
                eval_memo_.clear();
                sls_active_ = false;
            }
        }
    }

    // Backtrackable MergeTable for top-level BV variable equalities (= x y):
    // shares AIG bit vectors directly without re-running rewrites or allocating fresh wires.
    // Guarded at deeper levels to pure BV so UF/Array lemmas cannot leak across pop().
    const bool allow_bv_merge = !track_cores && single_level_batch &&
                                (cur_level_ == 0 ||
                                 (!th_.logic().is_uf() && !th_.logic().is_array() &&
                                  th_.logic().name() != "ALL"));
    if (allow_bv_merge) {
        merge_top_bv_equalities(new_rewritten, skip_assert, is_subst_def,
                                cur_level_ == 0 && assertion_marks.empty());
    }

    // Expand & rewrite assumptions before encoding anything so a surviving non-eliminable
    // LambdaTerm in either assertions or assumptions can return UNSUPPORTED cleanly.
    std::vector<std::pair<Term*, Term*>> rewritten_assumps;
    rewritten_assumps.reserve(assumptions.size());
    for (Term* a : assumptions) {
        if (should_cancel()) return BvResult::UNKNOWN;
        if (!a) continue;
        Term* ea = expand_definitions(th_, a, should_cancel);
        if (!ea) return BvResult::UNKNOWN;
        Term* rw = rewriter_.rewrite(ea, track_cores ? std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>{} : subst_map_, term_req_);
        rewritten_assumps.emplace_back(a, rw);
    }

    // In incremental mode, safely elide pure fresh lambda-alias definitions `(= v rhs)` (already
    // installed in `subst_map_`) when `v` had no prior uses and does not occur in any remaining
    // active assertion/assumption, so statically-eliminable `(= a (lambda ...))` works across push/pop.
    if (!track_cores && !allow_global_preproc && any_new_subst_def) {
        auto was_prev_used = [&](Term* x) noexcept -> bool {
            if (opaque_id_.count(x) || bv_cache_.count(x) || bool_cache_.count(x)) return true;
            return declared_consts_.count(x) && !newly_declared_in_subst.count(x);
        };
        auto subst_has_lambda = [&](Term* t) -> bool {
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
            std::vector<Term*> st{t};
            while (!st.empty()) {
                Term* cur = st.back(); st.pop_back();
                if (!cur || !vis.insert(cur).second) continue;
                if (cur->is_lambda()) return true;
                if (auto sit = subst_map_.find(cur); sit != subst_map_.end()) {
                    st.push_back(sit->second);
                    continue;
                }
                if (cur->is_annotated()) st.push_back(cur->as_annot()->subterm());
                else if (cur->is_let()) {
                    st.push_back(cur->as_let()->subterm());
                    for (Term* lv : cur->as_let()->values()) st.push_back(lv);
                } else if (cur->is_application()) {
                    for (Term* p : cur->as_app()->parameters()) st.push_back(p);
                }
            }
            return false;
        };
        bool elided_any = true;
        while (elided_any) {
            elided_any = false;
            for (size_t k = 0; k < new_rewritten.size(); ++k) {
                if (skip_assert[k] || !is_subst_def[k]) continue;
                Term* rw = new_rewritten[k];
                while (rw && rw->is_annotated()) rw = rw->as_annot()->subterm();
                if (!rw || !rw->is_application() ||
                    rw->as_app()->function()->name() != smtlib::EQUALS ||
                    rw->as_app()->num_params() != 2) continue;
                Term* a = rw->as_app()->param(0);
                Term* b = rw->as_app()->param(1);
                Term* var = nullptr;
                Term* rhs = nullptr;
                if (subst_map_.count(a) && !was_prev_used(a)) { var = a; rhs = b; }
                else if (subst_map_.count(b) && !was_prev_used(b)) { var = b; rhs = a; }
                if (!var || !subst_has_lambda(rhs)) continue;
                bool used_elsewhere = false;
                for (size_t j = 0; j < new_rewritten.size(); ++j) {
                    if (j == k || skip_assert[j]) continue;
                    if (BvRewriter::occurs_in(var, new_rewritten[j])) { used_elsewhere = true; break; }
                }
                if (!used_elsewhere) {
                    for (Term* imp : preproc_implied) {
                        if (BvRewriter::occurs_in(var, imp)) { used_elsewhere = true; break; }
                    }
                }
                if (!used_elsewhere) {
                    for (const auto& [_, ra] : rewritten_assumps) {
                        if (BvRewriter::occurs_in(var, ra)) { used_elsewhere = true; break; }
                    }
                }
                if (!used_elsewhere) {
                    skip_assert[k] = true;
                    elided_any = true;
                }
            }
        }
    }

    // Soundness guard: BvTheory supports statically-eliminable lambdas plus flat closed
    // single-variable array lambdas via BvArraySolver (Read-over-Lambda & distinct extensionality).
    // Any other surviving LambdaTerm (multi-var, open, or nested lambda-in-lambda) rolls back and
    // returns UNSUPPORTED so HelixSolver can fall back cleanly.
    {
        bool leftover_lambda = false;
        for (size_t k = 0; k < new_rewritten.size() && !leftover_lambda; ++k) {
            if (!skip_assert[k] && has_unsupported_lambda(new_rewritten[k])) leftover_lambda = true;
        }
        for (size_t k = 0; k < preproc_implied.size() && !leftover_lambda; ++k) {
            if (has_unsupported_lambda(preproc_implied[k])) leftover_lambda = true;
        }
        for (const auto& [_, ra] : rewritten_assumps) {
            if (leftover_lambda) break;
            if (has_unsupported_lambda(ra)) leftover_lambda = true;
        }
        if (leftover_lambda) {
            while (subst_undo_.size() > saved_subst_undo_sz) {
                subst_map_.erase(subst_undo_.back());
                subst_undo_.pop_back();
            }
            if (bv_merge_.merge_count() > saved_bv_merge_cnt) {
                bv_merge_.clear();
            }
            rewriter_.clear_cache();
            return BvResult::UNSUPPORTED;
        }
    }

    LetEnv empty;
    auto level_of_idx = [&](size_t idx) -> uint32_t {
        uint32_t lvl = 0;
        while (lvl < assertion_marks.size() && idx >= assertion_marks[lvl]) ++lvl;
        return lvl;
    };
    if (start_idx == 0 && !assertion_marks.empty()) {
        synced_marks_.assign(assertion_marks.begin(), assertion_marks.end());
    }
    for (size_t k = 0; k < new_rewritten.size(); ++k) {
        if (should_cancel()) return BvResult::UNKNOWN;
        size_t i = start_idx + k;
        uint32_t alvl = level_of_idx(i);
        std::string nm = (i < assertion_names.size()) ? assertion_names[i] : std::string();
        int32_t cact = 0;
        if (track_cores) {
            cact = sat_->new_var();
            if (!skip_assert[k]) {
                AigLit lit = encode_bool(new_rewritten[k], empty);
                enc_->assert_aig(lit, cact);
            }
        } else if (!skip_assert[k]) {
            AigLit lit = encode_bool(new_rewritten[k], empty);
            if (alvl == 0) {
                enc_->assert_aig(lit, 0);
            } else {
                int32_t lact = get_level_act(alvl);
                enc_->assert_aig(lit, lact);
            }
        }
        synced_assertions_.push_back({assertions[i], alvl, cact, std::move(nm)});
    }
    for (Term* imp : preproc_implied) {
        if (should_cancel()) return BvResult::UNKNOWN;
        if (!imp || imp == th_.true_term()) continue;
        if (imp == th_.false_term()) return BvResult::UNSAT;
        AigLit lit = encode_bool(imp, empty);
        enc_->assert_aig(lit, 0);
    }

    // Encode per-call assumptions (never permanently asserted).
    // Assume encoded non-constant SAT literals directly whenever they are distinct within
    // this call, avoiding fresh activation variables and clauses on incremental OMT/MaxSMT loops.
    std::vector<std::pair<int32_t, Term*>> call_assumps;
    call_assumps.reserve(rewritten_assumps.size());
    std::unordered_set<int32_t> used_direct_lits;
    if (track_assumptions && rewritten_assumps.size() > 1) {
        used_direct_lits.reserve(rewritten_assumps.size() * 2 + 1);
    }
    for (const auto& [orig_a, rw] : rewritten_assumps) {
        if (should_cancel()) return BvResult::UNKNOWN;
        AigLit alit = encode_bool(rw, empty);
        if (alit != AIG_TRUE && alit != AIG_FALSE) {
            int32_t sl = enc_->encode(alit);
            if (!track_assumptions || rewritten_assumps.size() == 1 || used_direct_lits.insert(sl).second) {
                call_assumps.emplace_back(sl, orig_a);
                continue;
            }
        }
        int32_t aa = sat_->new_var();
        enc_->assert_aig(alit, aa);
        call_assumps.emplace_back(aa, orig_a);
    }

    // Lightweight IPASIR-UP in-search checker: injects strictly falsified opaque transitivity
    // and UF congruence clauses over already-encoded SAT variables without restarting CaDiCaL.
    struct InSearchOpaqueChecker final : LazyTheoryChecker {
        BvTheory& self;
        std::vector<std::vector<AigLit>> pending_canon;
        std::unordered_set<std::vector<AigLit>, LitClauseHash> pending_seen;
        uint32_t call_count = 0;
        explicit InSearchOpaqueChecker(BvTheory& s) : self(s) {}

        void on_clause_sent(size_t idx) override {
            if (idx < pending_canon.size()) {
                self.emitted_lemmas_.insert(pending_canon[idx]);
            }
        }

        bool check_model(const std::function<int32_t(int32_t)>& model_val,
                         std::vector<std::vector<int32_t>>& out_clauses) override {
            constexpr uint32_t kMaxCallsPerSolve = 128;
            constexpr size_t kMaxClausesPerCall = 64;
            constexpr size_t kMaxScanTerms = 2048;
            constexpr size_t kMaxBvBitsPerPair = 4;
            pending_canon.clear();
            pending_seen.clear();
            if (++call_count > kMaxCallsPerSolve) return true;
            if (self.opaque_terms_.empty() || !self.enc_ || !self.aig_) return true;
            auto lookup_aig = [&](AigLit a) -> int32_t {
                if (a == AIG_TRUE || a == AIG_FALSE || a == AIG_NULL) return 0;
                return self.enc_->encoded_sat_lit(a);
            };
            auto aig_true = [&](AigLit a, bool& known) -> bool {
                if (a == AIG_TRUE) { known = true; return true; }
                if (a == AIG_FALSE) { known = true; return false; }
                int32_t sl = lookup_aig(a);
                if (sl == 0) { known = false; return false; }
                int32_t mv = model_val(sl);
                if (mv == 0) { known = false; return false; }
                known = true;
                return mv > 0;
            };
            const size_t n_op = self.opaque_terms_.size();
            std::vector<uint32_t> parent(n_op);
            for (uint32_t i = 0; i < n_op; ++i) parent[i] = i;
            std::vector<std::vector<std::pair<uint32_t, AigLit>>> adj(n_op);
            auto uf_find = [&](uint32_t x) {
                while (parent[x] != x) { parent[x] = parent[parent[x]]; x = parent[x]; }
                return x;
            };
            auto add_edge = [&](uint32_t ia, uint32_t ib, AigLit lit) {
                if (ia >= n_op || ib >= n_op) return;
                uint32_t ra = uf_find(ia), rb = uf_find(ib);
                if (ra != rb) parent[ra] = rb;
                adj[ia].push_back({ib, lit});
                adj[ib].push_back({ia, lit});
            };
            for (const auto& pk : self.opaque_eq_list_) {
                AigLit el = self.opaque_eq_cache_.at(pk);
                bool known = false;
                if (!aig_true(el, known) || !known) continue;
                add_edge(self.opaque_id_.at(pk.a), self.opaque_id_.at(pk.b), el);
            }
            for (const auto& ie : self.ite_opaque_apps_) {
                bool known = false;
                bool cv = aig_true(ie.cond, known);
                if (!known) continue;
                Term* target = cv ? ie.then_term : ie.else_term;
                AigLit edge_lit = cv ? ie.cond : self.aig_->mk_not(ie.cond);
                add_edge(self.opaque_id_.at(ie.ite_term), self.opaque_id_.at(target), edge_lit);
            }
            auto explain_encoded = [&](Term* a, Term* b, std::vector<AigLit>& out_aig) -> bool {
                if (a == b) return true;
                auto ia_it = self.opaque_id_.find(a);
                auto ib_it = self.opaque_id_.find(b);
                if (ia_it == self.opaque_id_.end() || ib_it == self.opaque_id_.end()) return false;
                uint32_t src = ia_it->second, dst = ib_it->second;
                if (uf_find(src) != uf_find(dst)) return false;
                std::vector<int32_t> prev_n(n_op, -1);
                std::vector<AigLit> prev_l(n_op, AIG_NULL);
                std::vector<uint32_t> q{src};
                prev_n[src] = static_cast<int32_t>(src);
                for (size_t qi = 0; qi < q.size(); ++qi) {
                    uint32_t u = q[qi];
                    if (u == dst) break;
                    for (const auto& [v, l] : adj[u]) {
                        if (prev_n[v] != -1) continue;
                        prev_n[v] = static_cast<int32_t>(u);
                        prev_l[v] = l;
                        q.push_back(v);
                    }
                }
                if (prev_n[dst] == -1) return false;
                for (uint32_t cur = dst; cur != src; cur = static_cast<uint32_t>(prev_n[cur])) {
                    if (prev_l[cur] != AIG_TRUE && prev_l[cur] != AIG_NULL) {
                        out_aig.push_back(self.aig_->mk_not(prev_l[cur]));
                    }
                }
                return true;
            };
            auto try_emit_aig = [&](const std::vector<AigLit>& lits) {
                std::vector<AigLit> canon;
                canon.reserve(lits.size());
                for (AigLit l : lits) {
                    if (l == AIG_TRUE) return;
                    if (l == AIG_FALSE) continue;
                    canon.push_back(l);
                }
                std::sort(canon.begin(), canon.end());
                canon.erase(std::unique(canon.begin(), canon.end()), canon.end());
                for (size_t i = 0; i + 1 < canon.size(); ++i) {
                    if (self.aig_->mk_not(canon[i]) == canon[i + 1]) return;
                }
                std::vector<int32_t> sat_cl;
                sat_cl.reserve(canon.size());
                for (AigLit l : canon) {
                    int32_t sl = lookup_aig(l);
                    if (sl == 0 || model_val(sl) != -1) return;
                    sat_cl.push_back(sl);
                }
                if (sat_cl.empty()) return;
                if (self.emitted_lemmas_.count(canon) || !pending_seen.insert(canon).second) return;
                pending_canon.push_back(std::move(canon));
                out_clauses.push_back(std::move(sat_cl));
            };

            // Check if term `t` has an in-search observable encoding (without allocating SAT vars).
            auto has_observable_encoding = [&](Term* t) -> bool {
                Sort* rs = t->sort()->real_sort();
                if (rs->is_bitvec_sort()) return self.bv_cache_.count(t) > 0;
                if (rs->is_bool_sort()) return self.bool_cache_.count(t) > 0;
                if (rs->is_fp_sort() || rs->is_rm_sort()) return false;
                return self.opaque_id_.count(t) > 0;
            };

            // Collect strictly falsified conflict conclusion literals for `t == r` over already-encoded
            // SAT variables (zero new SAT vars):
            //   - BV sort: up to kMaxBvBitsPerPair differing bits j => (~t[j] | r[j]) or (t[j] | ~r[j])
            //   - Bool sort: (~t | r) or (t | ~r)
            //   - Opaque sort: existing opaque_eq_cache_ literal (when FALSE)
            struct ConflictTail { AigLit l1 = AIG_NULL; AigLit l2 = AIG_NULL; };
            auto collect_term_conflicts = [&](Term* t, Term* r,
                                              std::vector<ConflictTail>& tails) -> bool {
                tails.clear();
                if (t == r) return false;
                Sort* rs = t->sort()->real_sort();
                if (rs->is_fp_sort() || rs->is_rm_sort()) return false;
                if (rs->is_bitvec_sort()) {
                    auto it_t = self.bv_cache_.find(t);
                    auto it_r = self.bv_cache_.find(r);
                    if (it_t == self.bv_cache_.end() || it_r == self.bv_cache_.end()) return false;
                    const Bits& bt = it_t->second;
                    const Bits& br = it_r->second;
                    if (bt.size() != br.size()) return false;
                    for (size_t j = 0; j < bt.size() && tails.size() < kMaxBvBitsPerPair; ++j) {
                        bool kt = false, kr = false;
                        bool vt = aig_true(bt[j], kt);
                        bool vr = aig_true(br[j], kr);
                        if (kt && kr && vt != vr) {
                            if (vt) tails.push_back({self.aig_->mk_not(bt[j]), br[j]});
                            else tails.push_back({bt[j], self.aig_->mk_not(br[j])});
                        }
                    }
                    return !tails.empty();
                }
                if (rs->is_bool_sort()) {
                    auto it_t = self.bool_cache_.find(t);
                    auto it_r = self.bool_cache_.find(r);
                    if (it_t == self.bool_cache_.end() || it_r == self.bool_cache_.end()) return false;
                    bool kt = false, kr = false;
                    bool vt = aig_true(it_t->second, kt);
                    bool vr = aig_true(it_r->second, kr);
                    if (kt && kr && vt != vr) {
                        if (vt) tails.push_back({self.aig_->mk_not(it_t->second), it_r->second});
                        else tails.push_back({it_t->second, self.aig_->mk_not(it_r->second)});
                        return true;
                    }
                    return false;
                }
                auto it_t = self.opaque_id_.find(t);
                auto it_r = self.opaque_id_.find(r);
                if (it_t == self.opaque_id_.end() || it_r == self.opaque_id_.end()) return false;
                if (uf_find(it_t->second) == uf_find(it_r->second)) return false;
                Term* ea = t->id() < r->id() ? t : r;
                Term* eb = t->id() < r->id() ? r : t;
                auto eq_it = self.opaque_eq_cache_.find(TermPairKey{ea, eb});
                if (eq_it == self.opaque_eq_cache_.end()) return false;
                tails.push_back({eq_it->second, AIG_NULL});
                return true;
            };
            auto emit_with_tails = [&](const std::vector<AigLit>& base,
                                       const std::vector<ConflictTail>& tails) {
                std::vector<AigLit> cl;
                cl.reserve(base.size() + 2);
                for (const auto& tl : tails) {
                    if (out_clauses.size() >= kMaxClausesPerCall) break;
                    cl = base;
                    if (tl.l1 != AIG_NULL) cl.push_back(tl.l1);
                    if (tl.l2 != AIG_NULL) cl.push_back(tl.l2);
                    try_emit_aig(cl);
                }
            };

            // 1. Opaque transitivity conflicts
            for (const auto& pk : self.opaque_eq_list_) {
                if (out_clauses.size() >= kMaxClausesPerCall) break;
                AigLit el = self.opaque_eq_cache_.at(pk);
                bool known = false;
                if (aig_true(el, known) || !known) continue;
                std::vector<AigLit> cl;
                if (explain_encoded(pk.a, pk.b, cl)) {
                    cl.push_back(el);
                    try_emit_aig(cl);
                }
            }
            // 2. UF congruence conflicts (opaque, Bool, and single-bit BV return sorts)
            std::vector<ConflictTail> tails;
            for (const auto& [fn, apps] : self.fun_solver_.uf_apps()) {
                if (out_clauses.size() >= kMaxClausesPerCall) break;
                if (apps.size() < 2 || apps.size() > kMaxScanTerms) continue;
                bool has_opaque_arg = false;
                for (Sort* ps : fn->param_sorts()) {
                    if (is_opaque_sort(ps)) { has_opaque_arg = true; break; }
                }
                if (!has_opaque_arg) continue;
                std::unordered_map<std::vector<uint64_t>, Term*,
                                   std::function<size_t(const std::vector<uint64_t>&)>> rep_map(
                    apps.size() * 2 + 1, [](const std::vector<uint64_t>& v) {
                        size_t h = v.size() * 0x9e3779b97f4a7c15ULL;
                        for (uint64_t x : v) {
                            h ^= static_cast<size_t>(x) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
                        }
                        return h;
                    });
                for (Term* t : apps) {
                    if (out_clauses.size() >= kMaxClausesPerCall) break;
                    if (!has_observable_encoding(t)) continue;
                    auto ps = t->as_app()->parameters();
                    std::vector<uint64_t> sig;
                    sig.reserve(ps.size());
                    bool ok = true;
                    for (Term* a : ps) {
                        if (is_opaque_sort(a->sort())) {
                            auto it = self.opaque_id_.find(a);
                            if (it == self.opaque_id_.end()) { ok = false; break; }
                            sig.push_back((uint64_t{1} << 63) | uf_find(it->second));
                        } else {
                            sig.push_back(static_cast<uint64_t>(a->id()));
                        }
                    }
                    if (!ok) continue;
                    auto [it, ins] = rep_map.try_emplace(sig, t);
                    if (ins) continue;
                    Term* r = it->second;
                    if (!collect_term_conflicts(t, r, tails)) continue;
                    std::vector<AigLit> base;
                    bool ex_ok = true;
                    auto pr = r->as_app()->parameters();
                    for (size_t i = 0; i < ps.size(); ++i) {
                        if (is_opaque_sort(ps[i]->sort())) {
                            if (!explain_encoded(ps[i], pr[i], base)) { ex_ok = false; break; }
                        } else if (ps[i] != pr[i]) {
                            ex_ok = false;
                            break;
                        }
                    }
                    if (ex_ok) emit_with_tails(base, tails);
                }
            }
            // 3. Array select congruence conflicts over opaque-equal arrays / indices
            //    (single-bit BV / Bool / opaque element conflicts with zero new SAT vars).
            const auto& sels = self.array_solver_.selects();
            if (out_clauses.size() < kMaxClausesPerCall && sels.size() >= 2 && sels.size() <= kMaxScanTerms) {
                struct SelSig {
                    uint32_t arr_rep;
                    uint64_t idx_sig;
                    bool operator==(const SelSig& o) const noexcept {
                        return arr_rep == o.arr_rep && idx_sig == o.idx_sig;
                    }
                };
                struct SelSigHash {
                    size_t operator()(const SelSig& k) const noexcept {
                        size_t h = static_cast<size_t>(k.arr_rep) * 0x9e3779b97f4a7c15ULL;
                        return h ^ (static_cast<size_t>(k.idx_sig) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2));
                    }
                };
                std::unordered_map<SelSig, size_t, SelSigHash> sel_rep;
                sel_rep.reserve(sels.size() * 2 + 1);
                for (size_t si = 0; si < sels.size(); ++si) {
                    if (out_clauses.size() >= kMaxClausesPerCall) break;
                    const auto& se = sels[si];
                    if (!has_observable_encoding(se.sel_term)) continue;
                    auto ait = self.opaque_id_.find(se.arr_term);
                    if (ait == self.opaque_id_.end()) continue;
                    uint64_t isig = 0;
                    if (is_opaque_sort(se.idx_term->sort())) {
                        auto iit = self.opaque_id_.find(se.idx_term);
                        if (iit == self.opaque_id_.end()) continue;
                        isig = (uint64_t{1} << 63) | uf_find(iit->second);
                    } else {
                        isig = static_cast<uint64_t>(se.idx_term->id());
                    }
                    auto [it, ins] = sel_rep.try_emplace(SelSig{uf_find(ait->second), isig}, si);
                    if (ins) continue;
                    const auto& re = sels[it->second];
                    if (!collect_term_conflicts(se.sel_term, re.sel_term, tails)) continue;
                    std::vector<AigLit> base;
                    if (!explain_encoded(se.arr_term, re.arr_term, base)) continue;
                    if (is_opaque_sort(se.idx_term->sort())) {
                        if (!explain_encoded(se.idx_term, re.idx_term, base)) continue;
                    } else if (se.idx_term != re.idx_term) {
                        continue;
                    }
                    emit_with_tails(base, tails);
                }
            }
            return out_clauses.empty();
        }
    };

    InSearchOpaqueChecker in_search_checker(*this);
    constexpr int64_t kFpEagerProbeConflicts = 2000;
    uint32_t probe_rounds = 0;

    while (true) {
        if (should_cancel()) {
            sat_->set_lazy_checker(nullptr);
            return BvResult::UNKNOWN;
        }
        assert_deferred_fp_valid_lits();
        // Re-apply active level & core & call assumptions before every solve()!
        last_sat_assumptions_.clear();
        if (track_cores) {
            for (const auto& sa : synced_assertions_) {
                if (sa.core_act != 0) {
                    sat_->assume(sa.core_act);
                    last_sat_assumptions_.push_back(sa.core_act);
                }
            }
        } else {
            for (uint32_t lvl = 1; lvl <= cur_level_ && lvl < level_acts_.size(); ++lvl) {
                if (level_acts_[lvl] != 0) {
                    sat_->assume(level_acts_[lvl]);
                    last_sat_assumptions_.push_back(level_acts_[lvl]);
                }
            }
        }
        for (const auto& [aa, _] : call_assumps) {
            sat_->assume(aa);
            last_sat_assumptions_.push_back(aa);
        }

        if (sat_->supports_lazy_checker() && !opaque_terms_.empty() &&
            (!opaque_eq_list_.empty() || !ite_opaque_apps_.empty())) {
            in_search_checker.call_count = 0;
            sat_->set_lazy_checker(&in_search_checker);
        } else {
            sat_->set_lazy_checker(nullptr);
        }
        const bool use_fp_probe_limit = eager_fp_probe_ && eager_fp_wide_cnt_ > 0;
        if (use_fp_probe_limit) {
            sat_->set_conflict_limit(kFpEagerProbeConflicts);
        }
        int res = sat_->solve();
        sat_->set_lazy_checker(nullptr);
        if (res == SatSolver::UNSAT) {
            if (sat_lrat_active_) {
                last_lrat_proof_ = sat_->extract_lrat_proof();
            }
            if (track_cores) {
                std::unordered_set<std::string> seen_nm;
                for (const auto& sa : synced_assertions_) {
                    if (sa.core_act != 0 && !sa.name.empty() && sat_->failed(sa.core_act)) {
                        if (seen_nm.insert(sa.name).second) unsat_core_names_.push_back(sa.name);
                    }
                }
            }
            if (track_assumptions) {
                for (const auto& [aa, orig] : call_assumps) {
                    if (sat_->failed(aa)) unsat_assumptions_.push_back(orig);
                }
            }
            return BvResult::UNSAT;
        }
        if (res != SatSolver::SAT) {
            if (use_fp_probe_limit && !should_cancel()) {
                reset();
                fp_probe_exhausted_ = true;
                struct ExhaustReset {
                    bool& f;
                    explicit ExhaustReset(bool& x) noexcept : f(x) {}
                    ~ExhaustReset() noexcept { f = false; }
                } ex_guard(fp_probe_exhausted_);
                return solve(assertions, assertion_marks, assertion_names, assumptions,
                             backend, track_cores, track_assumptions);
            }
            return BvResult::UNKNOWN;
        }
        if (use_fp_probe_limit && ++probe_rounds > 8 && !should_cancel()) {
            reset();
            fp_probe_exhausted_ = true;
            struct ExhaustReset {
                bool& f;
                explicit ExhaustReset(bool& x) noexcept : f(x) {}
                ~ExhaustReset() noexcept { f = false; }
            } ex_guard(fp_probe_exhausted_);
            return solve(assertions, assertion_marks, assertion_names, assumptions,
                         backend, track_cores, track_assumptions);
        }
        enc_->clear_model_cache();
        if (!refine_model()) {
            if (array_solver_.has_unverified_lambda_eq()) {
                return BvResult::UNSUPPORTED;
            }
            build_model_tables();
            if (resolve_model_collisions()) continue;
            return BvResult::SAT;
        }
    }
    } catch (const BvTimeout&) {
        reset();
        return BvResult::UNKNOWN;
    }
}

BvResult BvTheory::run_level0_preproc(std::vector<Term*>& work,
                                      std::vector<bool>& skip_assert,
                                      std::vector<bool>& is_subst_def,
                                      bool can_elide,
                                      bool run_elim_lambda,
                                      std::string_view skeleton_backend) {
    if (work.empty()) return BvResult::SAT;
    auto should_cancel = [this]() -> bool {
        return term_req_ && term_req_->is_termination_requested();
    };
    auto sync_masks = [&]() {
        if (skip_assert.size() < work.size()) skip_assert.resize(work.size(), false);
        if (is_subst_def.size() < work.size()) is_subst_def.resize(work.size(), false);
    };

    // Flatten top-level conjunctions before ripple-carry elimination, rewriting, and substitution.
    {
        const size_t orig_n = work.size();
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_flat;
        std::vector<Term*> st;
        for (size_t k = 0; k < orig_n; ++k) {
            Term* t = work[k];
            while (t && t->is_annotated()) t = t->as_annot()->subterm();
            if (!t) continue;
            if (t->is_application() && t->as_app()->function()->name() == smtlib::AND &&
                t->as_app()->num_params() >= 1) {
                work[k] = th_.true_term();
                st.push_back(t);
                while (!st.empty()) {
                    Term* cur = st.back();
                    st.pop_back();
                    while (cur && cur->is_annotated()) cur = cur->as_annot()->subterm();
                    if (!cur || cur == th_.true_term()) continue;
                    if (cur == th_.false_term()) return BvResult::UNSAT;
                    if (cur->is_application() && cur->as_app()->function()->name() == smtlib::AND &&
                        cur->as_app()->num_params() >= 1) {
                        auto ps = cur->as_app()->parameters();
                        for (size_t pi = ps.size(); pi > 0; --pi) st.push_back(ps[pi - 1]);
                    } else if (seen_flat.insert(cur).second) {
                        work.push_back(cur);
                    }
                }
            } else {
                seen_flat.insert(t);
            }
        }
        sync_masks();
    }

    auto reflatten_and_at = [&](size_t k) {
        if (skip_assert[k] || is_subst_def[k]) return;
        Term* t = work[k];
        while (t && t->is_annotated()) t = t->as_annot()->subterm();
        if (!t || !t->is_application() || t->as_app()->function()->name() != smtlib::AND ||
            t->as_app()->num_params() < 1) return;
        work[k] = th_.true_term();
        skip_assert[k] = true;
        std::vector<Term*> st{t};
        while (!st.empty()) {
            Term* cur = st.back();
            st.pop_back();
            while (cur && cur->is_annotated()) cur = cur->as_annot()->subterm();
            if (!cur || cur == th_.true_term()) continue;
            if (cur->is_application() && cur->as_app()->function()->name() == smtlib::AND &&
                cur->as_app()->num_params() >= 1) {
                auto ps = cur->as_app()->parameters();
                for (size_t pi = ps.size(); pi > 0; --pi) st.push_back(ps[pi - 1]);
            } else {
                work.push_back(cur);
                skip_assert.push_back(false);
                is_subst_def.push_back(false);
            }
        }
    };

    auto is_lit_term = [&](Term* t) noexcept {
        return t == th_.true_term() || t == th_.false_term() || t->is_constant() ||
               Theory::is_rm_const(t);
    };

    auto run_subst_loop = [&](bool skip_first_rewrite) -> int {
        // Returns: -1 = cancelled/timeout, 0 = no change, 1 = changed, 2 = UNSAT
        bool any_ch = false;
        for (int pass = 0; pass < 12; ++pass) {
            const bool need_rewrite = !(skip_first_rewrite && pass == 0);
            std::vector<BatchSubstCand> cands;
            std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> cand_idx_of;
            for (size_t k = 0; k < work.size(); ++k) {
                if (should_cancel()) return -1;
                if (skip_assert[k] || is_subst_def[k]) continue;
                Term* rw = need_rewrite ? rewriter_.rewrite(work[k], subst_map_, term_req_) : work[k];
                work[k] = rw;
                if (rw == th_.false_term()) return 2;
                reflatten_and_at(k);
                if (skip_assert[k]) continue;
                rw = work[k];
                Term *var = nullptr, *rhs = nullptr;
                bool is_direct = rewriter_.extract_substitution_candidate(rw, subst_map_, var, rhs);
                if (!is_direct) {
                    is_direct = rewriter_.extract_linear_bv_substitution(rw, subst_map_, var, rhs);
                    if (is_direct) {
                        rhs = rewriter_.rewrite(rhs, subst_map_, term_req_);
                        if (rewriter_.occurs_in_with_subst(var, rhs, subst_map_)) {
                            is_direct = false;
                        }
                    }
                }
                if (is_direct) {
                    if (bv_cache_.count(var) && !bv_cache_.count(rhs) &&
                        rhs->sort()->is_bitvec_sort() && rhs->is_application() &&
                        rhs->as_app()->function()->num_params() == 0 &&
                        rhs->as_app()->function()->is_uninterpreted() &&
                        !rhs->as_app()->function()->is_defined() &&
                        !subst_map_.count(rhs)) {
                        std::swap(var, rhs);
                    }
                    auto [it, ins] = cand_idx_of.emplace(var, cands.size());
                    if (ins) {
                        cands.push_back({var, rhs, k});
                    } else if (is_lit_term(rhs) && !is_lit_term(cands[it->second].rhs)) {
                        cands[it->second] = {var, rhs, k};
                    }
                }
            }
            auto keep = filter_acyclic_substs(th_, cands, subst_map_);
            bool this_ch = false;
            for (size_t ci = 0; ci < cands.size(); ++ci) {
                if (!keep[ci]) continue;
                subst_map_.emplace(cands[ci].var, cands[ci].rhs);
                subst_undo_.push_back(cands[ci].var);
                declared_consts_.insert(cands[ci].var);
                if (can_elide) skip_assert[cands[ci].idx] = true;
                else is_subst_def[cands[ci].idx] = true;
                this_ch = true;
            }
            if (!this_ch) break;
            rewriter_.clear_cache();
            any_ch = true;
        }
        if (any_ch) {
            for (size_t k = 0; k < work.size(); ++k) {
                if (should_cancel()) return -1;
                if (!skip_assert[k] && !is_subst_def[k]) {
                    work[k] = rewriter_.rewrite(work[k], subst_map_, term_req_);
                    if (work[k] == th_.false_term()) return 2;
                    reflatten_and_at(k);
                }
            }
        }
        return any_ch ? 1 : 0;
    };

    auto rewrite_all_active = [&]() -> bool {
        rewriter_.clear_cache();
        for (size_t k = 0; k < work.size(); ++k) {
            if (should_cancel()) throw BvTimeout{};
            if (!skip_assert[k] && !is_subst_def[k]) {
                work[k] = rewriter_.rewrite(work[k], subst_map_, term_req_);
                if (work[k] == th_.false_term()) return true;
                reflatten_and_at(k);
            }
        }
        return false;
    };

    BvPreproc::apply_ripple_carry_elim(
        th_, work, skip_assert, &is_subst_def,
        subst_map_, subst_undo_, declared_consts_, term_req_);
    for (size_t k = 0; k < work.size(); ++k) {
        if (should_cancel()) return BvResult::UNKNOWN;
        if (!skip_assert[k]) {
            work[k] = rewriter_.rewrite(work[k], subst_map_, term_req_);
            if (work[k] == th_.false_term()) return BvResult::UNSAT;
        }
    }

    int sr0 = run_subst_loop(/*skip_first_rewrite=*/true);
    if (sr0 < 0) return BvResult::UNKNOWN;
    if (sr0 == 2) return BvResult::UNSAT;

    if (run_elim_lambda &&
        BvPreproc::apply_elim_lambda(th_, work, skip_assert, &is_subst_def, term_req_)) {
        if (rewrite_all_active()) return BvResult::UNSAT;
    }
    if (elim_bvudiv_ &&
        BvPreproc::apply_elim_udiv(th_, work, skip_assert, &is_subst_def, term_req_)) {
        sync_masks();
        if (rewrite_all_active()) return BvResult::UNSAT;
    }

    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_backbone;
    bool need_skeleton = true;
    for (int outer = 0; outer < 6; ++outer) {
        bool outer_changed = false;
        if (outer > 0) {
            int sr = run_subst_loop(/*skip_first_rewrite=*/false);
            if (sr < 0) return BvResult::UNKNOWN;
            if (sr == 2) return BvResult::UNSAT;
            if (sr == 1) { outer_changed = true; need_skeleton = true; }
        }
        if (BvPreproc::apply_intro_pow2(th_, rewriter_, work, skip_assert, &is_subst_def, term_req_)) {
            outer_changed = true;
            if (rewrite_all_active()) return BvResult::UNSAT;
        }
        if (BvNormalize::normalize_assertions(th_, rewriter_, work, skip_assert, &is_subst_def, term_req_)) {
            outer_changed = true;
            need_skeleton = true;
            if (rewrite_all_active()) return BvResult::UNSAT;
        }
        GaussResult gr = BvNormalize::gauss_elim_mod2w(
            th_, rewriter_, work, skip_assert, is_subst_def,
            subst_map_, subst_undo_, declared_consts_, term_req_);
        if (gr == GaussResult::UNSAT) return BvResult::UNSAT;
        if (gr == GaussResult::CHANGED) {
            outer_changed = true;
            need_skeleton = true;
            if (rewrite_all_active()) return BvResult::UNSAT;
        }
        PreprocResult cr = BvPreproc::apply_concat_slice_subst(
            th_, rewriter_, work, skip_assert, is_subst_def,
            subst_map_, subst_undo_, declared_consts_, term_req_);
        if (cr == PreprocResult::UNSAT) return BvResult::UNSAT;
        if (cr == PreprocResult::CHANGED) {
            outer_changed = true;
            need_skeleton = true;
            if (rewrite_all_active()) return BvResult::UNSAT;
        }
        for (int tpass = 0; tpass < 4; ++tpass) {
            bool ch = false;
            for (size_t k = 0; k < work.size(); ++k) {
                if (should_cancel()) return BvResult::UNKNOWN;
                if (skip_assert[k] || is_subst_def[k]) continue;
                Term *var = nullptr, *rhs = nullptr;
                if (rewriter_.extract_bv_ineq_tightening(work[k], subst_map_, var, rhs)) {
                    subst_map_.emplace(var, rhs);
                    subst_undo_.push_back(var);
                    declared_consts_.insert(var);
                    ch = true;
                }
            }
            if (!ch) break;
            outer_changed = true;
            need_skeleton = true;
            if (rewrite_all_active()) return BvResult::UNSAT;
        }
        if (BvPreproc::apply_bv_order_prop(th_, work, skip_assert, &is_subst_def, term_req_)) {
            outer_changed = true;
            need_skeleton = true;
            if (rewrite_all_active()) return BvResult::UNSAT;
        }
        PreprocResult sir = BvPreproc::apply_shifted_interval_prop(
            th_, work, skip_assert, &is_subst_def, term_req_);
        if (sir == PreprocResult::UNSAT) return BvResult::UNSAT;
        if (sir == PreprocResult::CHANGED) {
            outer_changed = true;
            need_skeleton = true;
            if (rewrite_all_active()) return BvResult::UNSAT;
        }
        if (BvPreproc::apply_cond_swap_elim(th_, work, skip_assert, &is_subst_def, term_req_)) {
            sync_masks();
            outer_changed = true;
            need_skeleton = true;
            if (rewrite_all_active()) return BvResult::UNSAT;
        }
        if (work.size() >= 2) {
            if (BvPreproc::apply_embedded_constraints(th_, work, skip_assert, &is_subst_def, term_req_)) {
                outer_changed = true;
                need_skeleton = true;
                if (rewrite_all_active()) return BvResult::UNSAT;
            }
            if (need_skeleton) {
                size_t before_sz = work.size();
                if (BvPreproc::apply_skeleton_preproc(th_, work, skip_assert, skeleton_backend,
                                                      &is_subst_def, &seen_backbone, term_req_)) {
                    return BvResult::UNSAT;
                }
                sync_masks();
                need_skeleton = false;
                if (work.size() > before_sz) {
                    outer_changed = true;
                    for (size_t k = before_sz; k < work.size(); ++k) {
                        work[k] = rewriter_.rewrite(work[k], subst_map_, term_req_);
                        if (work[k] == th_.false_term()) return BvResult::UNSAT;
                        reflatten_and_at(k);
                    }
                }
            }
        }
        if (!outer_changed) break;
    }
    return BvResult::SAT;
}

void BvTheory::merge_top_bv_equalities(const std::vector<Term*>& work,
                                       std::vector<bool>& skip_assert,
                                       const std::vector<bool>& is_subst_def,
                                       bool can_elide) {
    auto is_bv_sym = [](Term* t) noexcept {
        if (!t || !t->is_application() || !t->sort()->is_bitvec_sort()) return false;
        auto* fn = t->as_app()->function();
        return fn->num_params() == 0 && fn->is_uninterpreted() && !fn->is_defined();
    };
    auto follow_subst = [&](Term* t) -> Term* {
        int guard = 0;
        while (guard++ < 64) {
            auto it = subst_map_.find(t);
            if (it == subst_map_.end()) break;
            t = it->second;
        }
        return t;
    };
    for (size_t k = 0; k < work.size(); ++k) {
        if (skip_assert[k]) continue;
        Term* rw = work[k];
        while (rw && rw->is_annotated()) rw = rw->as_annot()->subterm();
        if (!rw || !rw->is_application()) continue;
        auto* app = rw->as_app();
        if (app->function()->name() != smtlib::EQUALS || app->num_params() != 2) continue;
        Term* a = app->param(0);
        Term* b = app->param(1);
        if (!is_bv_sym(a) || !is_bv_sym(b) || a == b) continue;
        Term* fa = follow_subst(a);
        Term* fb = follow_subst(b);
        if (!is_bv_sym(fa) || !is_bv_sym(fb)) continue;
        Term* ra = bv_merge_.find(fa);
        Term* rb = bv_merge_.find(fb);
        bool a_enc = bv_cache_.count(ra) > 0;
        bool b_enc = bv_cache_.count(rb) > 0;
        if (ra == rb) {
            Term* sub_target = (fa == fb) ? fa : nullptr;
            Term* sub_src = (a != sub_target && b == sub_target) ? a :
                            (b != sub_target && a == sub_target) ? b : nullptr;
            if (sub_src && sub_target && bv_cache_.count(sub_src) == 0) {
                if (bv_merge_.merge(sub_target, sub_src, true)) {
                    declared_consts_.insert(a);
                    declared_consts_.insert(b);
                }
            }
            continue;
        }
        if (a_enc && b_enc) continue;
        bool merged = b_enc ? bv_merge_.merge(rb, ra, true)
                            : bv_merge_.merge(ra, rb, a_enc);
        if (merged) {
            declared_consts_.insert(a);
            declared_consts_.insert(b);
            if (can_elide && !is_subst_def[k]) {
                skip_assert[k] = true;
            }
        }
    }
}

bool BvTheory::export_pure_bv_cnf(std::span<Term* const> assertions,
                                  std::span<Term* const> objectives,
                                  PureBvCnfExport& out) {
    out = PureBvCnfExport{};
    for (Term* obj : objectives) {
        if (!obj || !obj->sort() || !obj->sort()->real_sort()->is_bitvec_sort() ||
            obj->sort()->real_sort()->bitvec_width() == 0) {
            return false;
        }
    }

    class ClauseRecorderSatSolver final : public SatSolver {
    public:
        explicit ClauseRecorderSatSolver(std::vector<int32_t>& stream) : stream_(stream) {}
        int32_t new_var() override { return ++num_vars_; }
        void add(int32_t lit) override { stream_.push_back(lit); }
        void assume(int32_t) override {}
        int solve() override { return UNKNOWN; }
        int32_t value(int32_t) const override { return 0; }
        bool failed(int32_t) const override { return false; }
        int32_t num_vars() const noexcept override { return num_vars_; }
        std::string_view name() const noexcept override { return "recorder"; }
    private:
        std::vector<int32_t>& stream_;
        int32_t num_vars_ = 0;
    };

    reset();
    sat_ = std::make_unique<ClauseRecorderSatSolver>(out.cnf_stream);
    backend_name_ = "recorder";
    aig_ = std::make_unique<AigMgr>();
    bb_ = std::make_unique<BitBlaster>(*aig_);
    enc_ = std::make_unique<AigCnfEncoder>(*aig_, *sat_);
    enc_->set_term_req(term_req_);
    enc_->set_level_mode(AigCnfEncoder::LevelMode::PERMANENT);
    work_steps_ = 0;

    auto should_cancel = [this]() -> bool {
        return term_req_ && term_req_->is_termination_requested();
    };

    try {
        // 1) Expand define-fun definitions on assertions and run the shared level-0 BV pipeline.
        std::vector<Term*> work;
        work.reserve(assertions.size());
        for (Term* a : assertions) {
            if (should_cancel()) { reset(); out.timed_out = true; return true; }
            Term* ea = a ? expand_definitions(th_, a, should_cancel) : th_.true_term();
            if (!ea) { reset(); out.timed_out = true; return true; }
            if (ea == th_.false_term()) { reset(); out.trivially_unsat = true; return true; }
            if (ea != th_.true_term()) work.push_back(ea);
        }

        std::vector<bool> skip_assert(work.size(), false);
        std::vector<bool> is_subst_def(work.size(), false);
        BvResult pr = run_level0_preproc(work, skip_assert, is_subst_def,
                                         /*can_elide=*/true, /*run_elim_lambda=*/false, "cadical");
        if (pr == BvResult::UNSAT) { reset(); out.trivially_unsat = true; return true; }
        if (pr == BvResult::UNKNOWN) { reset(); out.timed_out = true; return true; }
        merge_top_bv_equalities(work, skip_assert, is_subst_def, /*can_elide=*/true);

        // 2) Bit-blast active assertions into AIG and assert into the CNF recorder.
        LetEnv empty;
        for (size_t k = 0; k < work.size(); ++k) {
            if (should_cancel()) { reset(); out.timed_out = true; return true; }
            if (skip_assert[k]) continue;
            Term* rw = work[k];
            if (!rw || rw == th_.true_term()) continue;
            if (rw == th_.false_term()) { reset(); out.trivially_unsat = true; return true; }
            AigLit lit = encode_bool(rw, empty);
            if (lit == AIG_FALSE) { reset(); out.trivially_unsat = true; return true; }
            enc_->assert_aig(lit, 0);
        }

        // 3) Bit-blast all objectives under subst_map_ / bv_merge_.
        std::vector<Bits> obj_aigs;
        obj_aigs.reserve(objectives.size());
        for (Term* obj : objectives) {
            if (should_cancel()) { reset(); out.timed_out = true; return true; }
            Term* eobj = expand_definitions(th_, obj, should_cancel);
            if (!eobj) { reset(); out.timed_out = true; return true; }
            Term* rw = rewriter_.rewrite(eobj, subst_map_, term_req_);
            obj_aigs.push_back(encode_bv(rw, empty));
        }

        // 4) Bit-blast all user-declared nullary Bool/BitVec symbols for exact model recovery.
        std::vector<std::pair<FunctionSymbol*, AigLit>> bool_aigs;
        std::vector<std::pair<FunctionSymbol*, Bits>> bv_aigs;
        for (FunctionSymbol* f : th_.all_declared_funs_order()) {
            if (!f || f->num_params() != 0 || !f->is_uninterpreted() || f->is_defined() ||
                f->is_intern() || f->is_constructor() || f->is_selector() || f->is_tester()) {
                continue;
            }
            if (!f->name().empty() && f->name().rfind("@opt_", 0) == 0) continue;
            Sort* rs = f->return_sort()->real_sort();
            if (rs->is_bool_sort()) {
                Term* rw = rewriter_.rewrite(th_.term(f), subst_map_, term_req_);
                bool_aigs.emplace_back(f, encode_bool(rw, empty));
            } else if (rs->is_bitvec_sort()) {
                Term* rw = rewriter_.rewrite(th_.term(f), subst_map_, term_req_);
                bv_aigs.emplace_back(f, encode_bv(rw, empty));
            }
        }

        // 5) Eagerly blast all lazy wide BV operators so the exported CNF is exact without CEGAR.
        for (size_t i = 0; i < lazy_bv_ops_.size(); ++i) {
            if (should_cancel()) { reset(); out.timed_out = true; return true; }
            if (lazy_bv_ops_[i].blasted) continue;
            Bits exact = blast_lazy_bv_op(lazy_bv_ops_[i]);
            enc_->assert_aig(bb_->bv_eq(lazy_bv_ops_[i].out_bits, exact), 0);
            lazy_bv_ops_[i].blasted = true;
        }

        // Soundness guard: refuse export if any non-pure-BV construct leaked into AIG encoding.
        if (!opaque_terms_.empty() || !array_solver_.selects().empty() ||
            !array_solver_.stores().empty() || !array_solver_.consts().empty() ||
            !array_solver_.lambdas().empty() || !fun_solver_.uf_apps().empty() ||
            !deferred_fp_valid_lits_.empty()) {
            reset();
            return false;
        }

        // 6) Encode objective and declared-constant AIG wires to concrete non-zero SAT literals.
        out.obj_lits.resize(obj_aigs.size());
        for (size_t i = 0; i < obj_aigs.size(); ++i) {
            out.obj_lits[i].reserve(obj_aigs[i].size());
            for (AigLit bit : obj_aigs[i]) out.obj_lits[i].push_back(enc_->encode(bit));
        }
        out.bool_consts.reserve(bool_aigs.size());
        for (const auto& [f, alit] : bool_aigs) {
            out.bool_consts.emplace_back(f, enc_->encode(alit));
        }
        out.bv_consts.reserve(bv_aigs.size());
        for (const auto& [f, bits] : bv_aigs) {
            std::vector<int32_t> sls;
            sls.reserve(bits.size());
            for (AigLit bit : bits) sls.push_back(enc_->encode(bit));
            out.bv_consts.emplace_back(f, std::move(sls));
        }
        out.num_vars = sat_->num_vars();

        reset();
        return true;
    } catch (const BvTimeout&) {
        reset();
        out.timed_out = true;
        return true;
    }
}

} // namespace helix::bv
