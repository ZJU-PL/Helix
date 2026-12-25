#include "theory/bv/bv_theory.hpp"
#include "convert/lambda_lift.hpp"
#include "logic/pb_utils.hpp"
#include "logic/exceptions.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "sat/sat_solver_factory.hpp"
#include "theory/bv/bv_abstraction_lemmas.hpp"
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

namespace {

int term_req_trampoline(void* state) {
    auto* tr = static_cast<TerminationRequest*>(state);
    return (tr && tr->is_termination_requested()) ? 1 : 0;
}

bool is_opaque_sort(const Sort* s) noexcept {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    return !rs->is_bool_sort() && !rs->is_bitvec_sort()
        && !rs->is_fp_sort() && !rs->is_rm_sort();
}

bool is_supported_array_lambda(const Term* t) {
    if (!t || !t->is_lambda()) return false;
    const auto* lm = t->as_lambda();
    if (lm->variables().size() != 1) return false;
    if (!t->sort() || !t->sort()->real_sort()->is_array_sort()) return false;
    if (!t->free_vars().empty()) return false;
    return !term_contains_lambda(lm->subterm());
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

uint32_t parse_index_u32(std::string_view s) {
    return static_cast<uint32_t>(std::stoul(std::string(s)));
}

BigInt mask_bv(const BigInt& v, uint32_t w) {
    if (w == 0) return BigInt(0);
    BigInt r;
    mpz_fdiv_r_2exp(r.raw(), v.raw(), static_cast<mp_bitcnt_t>(w));
    return r;
}

BigInt to_signed_bv(const BigInt& u, uint32_t w) {
    if (w == 0) return BigInt(0);
    BigInt half = BigInt::pow2(w - 1);
    return (u >= half) ? (u - BigInt::pow2(w)) : u;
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

void BvTheory::register_opaque_term(Term* t) {
    if (!opaque_id_.count(t)) {
        uint32_t id = static_cast<uint32_t>(opaque_terms_.size());
        opaque_id_[t] = id;
        opaque_terms_.push_back(t);
    }
}

void BvTheory::register_uf_app(Term* t, FunctionSymbol* fn) {
    fun_solver_.register_app(t, fn);
}

void BvTheory::register_select(Term* sel_t, Term* arr_t, Term* idx_t) {
    array_solver_.register_select(sel_t, arr_t, idx_t);
}

AigLit BvTheory::mk_opaque_eq(Term* a, Term* b) {
    if (a == b) return AIG_TRUE;
    register_opaque_term(a);
    register_opaque_term(b);
    if (a->id() > b->id()) std::swap(a, b);
    TermPairKey key{a, b};
    if (auto it = opaque_eq_cache_.find(key); it != opaque_eq_cache_.end()) {
        return it->second;
    }
    AigLit v = aig_->mk_var();
    opaque_eq_cache_.emplace(key, v);
    opaque_eq_list_.push_back(key);
    return v;
}

AigLit BvTheory::mk_term_eq(Term* a, Term* b, const LetEnv& env) {
    if (a == b && env.empty()) return AIG_TRUE;
    Sort* rs = a->sort()->real_sort();
    if (rs->is_bool_sort()) {
        return aig_->mk_iff(encode_bool(a, env), encode_bool(b, env));
    }
    if (rs->is_bitvec_sort()) {
        return bb_->bv_eq(encode_bv(a, env), encode_bv(b, env));
    }
    if (rs->is_fp_sort() || rs->is_rm_sort()) {
        Term* sa = expand_let_env(a, env);
        Term* sb = expand_let_env(b, env);
        if (sa == sb) return AIG_TRUE;
        Term* eq_bool = word_blaster_.word_blast_eq(sa, sb);
        flush_fp_valid_lemmas();
        struct DepthGuard { uint32_t& d; explicit DepthGuard(uint32_t& x) noexcept : d(x) { ++d; } ~DepthGuard() { --d; } } fg(fp_wb_depth_);
        preencode_closed_dag(eq_bool);
        LetEnv empty;
        return encode_bool(eq_bool, empty);
    }
    Term* ca = canonicalize_opaque(a, env);
    Term* cb = canonicalize_opaque(b, env);
    return mk_opaque_eq(ca, cb);
}

Term* BvTheory::expand_let_env(Term* p, const LetEnv& env) {
    while (p && p->is_annotated()) p = p->as_annot()->subterm();
    if (!p || p->is_constant()) return p;
    if (p->is_application() && p->as_app()->num_params() == 0) return p;

    const bool root_closed = env.empty() || p->free_vars().empty();
    if (root_closed) {
        if (auto it = expanded_closed_cache_.find(p); it != expanded_closed_cache_.end()) {
            return it->second;
        }
    }

    // Iterative DAG expansion with strict SMT-LIB lexical scoping, persistent closed-term
    // memoization across calls (O(|DAG|) amortized), and per-scope memoization for open terms.
    enum class Phase : uint8_t { Enter, AppExit, LetBind, LetExit };
    struct Frame {
        Term* t;
        Phase phase;
        bool outer_closed;
    };
    std::vector<Frame> st;
    std::vector<Term*> rstack;
    std::vector<uint8_t> dstack; // 1 if result depended on an enclosing active binding
    std::unordered_map<TermVariable*, std::vector<Term*>> let_bindings;
    std::vector<std::vector<TermVariable*>> scope_vars;
    std::vector<uint32_t> env_stack;
    std::unordered_map<Term*, std::pair<uint32_t, Term*>, TermPtrHash, TermPtrEq> let_cache;
    uint32_t cur_env_id = 0;
    uint32_t next_env_id = 0;
    size_t active_bindings = 0;

    if (!env.empty()) {
        cur_env_id = ++next_env_id;
        for (const auto& [v, val] : env) {
            let_bindings[v].push_back(val);
            ++active_bindings;
        }
    }

    st.push_back({p, Phase::Enter, active_bindings == 0});
    while (!st.empty()) {
        check_timeout();
        Frame fr = st.back();
        st.pop_back();
        Term* t = fr.t;

        if (fr.phase == Phase::Enter) {
            while (t && t->is_annotated()) t = t->as_annot()->subterm();
            if (!t || t->is_constant()) {
                rstack.push_back(t);
                dstack.push_back(0);
                continue;
            }
            if (t->is_variable()) {
                auto it = let_bindings.find(t->as_var());
                if (it != let_bindings.end() && !it->second.empty()) {
                    rstack.push_back(it->second.back());
                    dstack.push_back(1);
                } else {
                    rstack.push_back(t);
                    dstack.push_back(0);
                }
                continue;
            }
            if (t->is_application() && t->as_app()->num_params() == 0) {
                rstack.push_back(t);
                dstack.push_back(0);
                continue;
            }
            if (active_bindings == 0) {
                if (auto cit = expanded_closed_cache_.find(t); cit != expanded_closed_cache_.end()) {
                    rstack.push_back(cit->second);
                    dstack.push_back(0);
                    continue;
                }
            } else {
                if (auto lit = let_cache.find(t); lit != let_cache.end() && lit->second.first == cur_env_id) {
                    rstack.push_back(lit->second.second);
                    dstack.push_back(1);
                    continue;
                }
                if (t->free_vars().empty()) {
                    if (auto cit = expanded_closed_cache_.find(t); cit != expanded_closed_cache_.end()) {
                        rstack.push_back(cit->second);
                        dstack.push_back(0);
                        continue;
                    }
                }
            }
            if (t->is_let()) {
                auto* lt = t->as_let();
                bool outer_closed = t->free_vars().empty();
                st.push_back({t, Phase::LetBind, outer_closed});
                const auto& vals = lt->values();
                for (size_t i = vals.size(); i > 0; --i) {
                    st.push_back({vals[i - 1], Phase::Enter, false});
                }
                continue;
            }
            if (!t->is_application()) {
                if (t->free_vars().empty()) {
                    expanded_closed_cache_[t] = t;
                }
                rstack.push_back(t);
                dstack.push_back(0);
                continue;
            }
            auto* app = t->as_app();
            size_t n = app->num_params();
            st.push_back({t, Phase::AppExit, false});
            for (size_t i = n; i > 0; --i) {
                st.push_back({app->param(i - 1), Phase::Enter, false});
            }
        } else if (fr.phase == Phase::LetBind) {
            auto* lt = t->as_let();
            size_t n = lt->variables().size();
            size_t base = rstack.size() - n;
            scope_vars.emplace_back();
            scope_vars.back().reserve(n);
            for (size_t i = 0; i < n; ++i) {
                TermVariable* v = lt->variables()[i];
                let_bindings[v].push_back(rstack[base + i]);
                scope_vars.back().push_back(v);
                ++active_bindings;
            }
            env_stack.push_back(cur_env_id);
            cur_env_id = ++next_env_id;
            rstack.resize(base);
            dstack.resize(base);
            st.push_back({t, Phase::LetExit, fr.outer_closed});
            st.push_back({lt->subterm(), Phase::Enter, false});
        } else if (fr.phase == Phase::LetExit) {
            auto& vars = scope_vars.back();
            for (auto it = vars.rbegin(); it != vars.rend(); ++it) {
                auto bit = let_bindings.find(*it);
                if (bit != let_bindings.end()) {
                    bit->second.pop_back();
                    if (bit->second.empty()) let_bindings.erase(bit);
                }
                --active_bindings;
            }
            scope_vars.pop_back();
            cur_env_id = env_stack.back();
            env_stack.pop_back();
            Term* res = rstack.back();
            if (fr.outer_closed) {
                expanded_closed_cache_[t] = res;
                if (res && res != t && res->free_vars().empty()) {
                    expanded_closed_cache_[res] = res;
                }
                dstack.back() = 0;
            } else {
                let_cache[t] = {cur_env_id, res};
                dstack.back() = 1;
            }
        } else { // Phase::AppExit
            auto* app = t->as_app();
            size_t n = app->num_params();
            size_t base = rstack.size() - n;
            bool changed = false;
            uint8_t any_dep = 0;
            for (size_t i = 0; i < n; ++i) {
                if (rstack[base + i] != app->param(i)) changed = true;
                any_dep |= dstack[base + i];
            }
            Term* res = changed
                ? th_.term(app->function(), std::span<Term* const>(rstack.data() + base, n))
                : t;
            rstack.resize(base);
            dstack.resize(base);
            if (!any_dep && t->free_vars().empty()) {
                expanded_closed_cache_[t] = res;
                if (res != t && res->free_vars().empty()) {
                    expanded_closed_cache_[res] = res;
                }
            } else if (active_bindings > 0) {
                let_cache[t] = {cur_env_id, res};
            }
            rstack.push_back(res);
            dstack.push_back(any_dep);
        }
    }
    return rstack.back();
}

void BvTheory::preencode_closed_dag(Term* root) {
    if (!root) return;
    std::vector<std::pair<Term*, bool>> stk;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
    stk.emplace_back(root, false);
    LetEnv empty;

    while (!stk.empty()) {
        check_timeout();
        auto [cur, post] = stk.back();
        stk.pop_back();
        while (cur && cur->is_annotated()) cur = cur->as_annot()->subterm();
        if (!cur || cur->is_constant() || cur->is_variable() ||
            cur->is_let() || cur->is_quantified() || cur->is_lambda()) continue;
        if (!cur->free_vars().empty()) continue;

        Sort* rs = cur->sort()->real_sort();
        const bool is_bv = rs->is_bitvec_sort();
        const bool is_bool = rs->is_bool_sort();
        if (!is_bv && !is_bool) continue;

        if (Term* rep = bv_merge_.find(cur); rep && rep != cur) {
            if (!vis.count(rep)) stk.emplace_back(rep, false);
            continue;
        }
        if (is_bv && bv_cache_.count(cur)) continue;
        if (is_bool && bool_cache_.count(cur)) continue;

        if (!post) {
            if (!vis.insert(cur).second) continue;
            stk.emplace_back(cur, true);
            if (cur->is_application()) {
                auto* app = cur->as_app();
                auto ps = app->parameters();
                for (size_t i = ps.size(); i > 0; --i) {
                    Term* ch = ps[i - 1];
                    while (ch && ch->is_annotated()) ch = ch->as_annot()->subterm();
                    if (!ch || ch->is_constant() || ch->is_variable() ||
                        ch->is_let() || ch->is_quantified() || ch->is_lambda()) continue;
                    if (!ch->free_vars().empty()) continue;
                    Sort* crs = ch->sort()->real_sort();
                    if (crs->is_bitvec_sort()) {
                        if (!bv_cache_.count(ch) && !vis.count(ch)) stk.emplace_back(ch, false);
                    } else if (crs->is_bool_sort()) {
                        if (!bool_cache_.count(ch) && !vis.count(ch)) stk.emplace_back(ch, false);
                    }
                }
            }
        } else {
            if (is_bv) (void)encode_bv(cur, empty);
            else (void)encode_bool(cur, empty);
        }
    }
}

void BvTheory::flush_fp_valid_lemmas() {
    auto lemmas = word_blaster_.drain_pending_valid_lemmas();
    if (lemmas.empty()) return;
    struct DepthGuard { uint32_t& d; explicit DepthGuard(uint32_t& x) noexcept : d(x) { ++d; } ~DepthGuard() { --d; } } fg(fp_wb_depth_);
    LetEnv empty;
    for (Term* lem : lemmas) {
        preencode_closed_dag(lem);
        AigLit lit = encode_bool(lem, empty);
        if (lit == AIG_TRUE) continue;
        if (in_model_query_) {
            deferred_fp_valid_lits_.push_back(lit);
        } else {
            enc_->assert_aig(lit, 0);
        }
    }
}

void BvTheory::assert_deferred_fp_valid_lits() {
    if (deferred_fp_valid_lits_.empty()) return;
    for (AigLit lit : deferred_fp_valid_lits_) {
        enc_->assert_aig(lit, 0);
    }
    deferred_fp_valid_lits_.clear();
}

void BvTheory::encode_fp_term(Term* t, const LetEnv& env) {
    Term* st = expand_let_env(t, env);
    const auto& u = word_blaster_.word_blast_fp(st);
    flush_fp_valid_lemmas();
    struct DepthGuard { uint32_t& d; explicit DepthGuard(uint32_t& x) noexcept : d(x) { ++d; } ~DepthGuard() { --d; } } fg(fp_wb_depth_);
    LetEnv empty;
    for (Term* f : {u.nan, u.inf, u.zero, u.sign, u.exp, u.sig}) {
        preencode_closed_dag(f);
        (void)encode_bv(f, empty);
    }
}

void BvTheory::encode_rm_term(Term* t, const LetEnv& env) {
    Term* st = expand_let_env(t, env);
    Term* rbv = word_blaster_.word_blast_rm(st);
    flush_fp_valid_lemmas();
    struct DepthGuard { uint32_t& d; explicit DepthGuard(uint32_t& x) noexcept : d(x) { ++d; } ~DepthGuard() { --d; } } fg(fp_wb_depth_);
    preencode_closed_dag(rbv);
    LetEnv empty;
    (void)encode_bv(rbv, empty);
}

void BvTheory::on_fp_leaf(Term* leaf) {
    if (!leaf || !leaf->is_application()) return;
    auto* app = leaf->as_app();
    FunctionSymbol* fn = app->function();
    auto ps = app->parameters();
    if (ps.empty() && fn->is_uninterpreted()) {
        declared_consts_.insert(leaf);
        return;
    }
    LetEnv empty;
    if (fn->is_intern() && fn->name() == smtlib::SELECT && ps.size() == 2) {
        Term* arr = canonicalize_opaque(ps[0], empty);
        Term* idx = ps[1];
        Sort* is = idx->sort()->real_sort();
        if (is_opaque_sort(is)) idx = canonicalize_opaque(idx, empty);
        else if (is->is_fp_sort()) encode_fp_term(idx, empty);
        else if (is->is_rm_sort()) encode_rm_term(idx, empty);
        else if (is->is_bitvec_sort()) (void)encode_bv(idx, empty);
        else (void)encode_bool(idx, empty);
        if (arr != ps[0] || idx != ps[1]) {
            Term* can = th_.term(fn, arr, idx);
            register_select(can, arr, idx);
            if (can != leaf) {
                AigLit eq = mk_term_eq_encoded(leaf, can);
                if (eq != AIG_TRUE) {
                    if (in_model_query_) deferred_fp_valid_lits_.push_back(eq);
                    else enc_->assert_aig(eq, 0);
                }
            }
        } else {
            register_select(leaf, arr, idx);
        }
        return;
    }
    if (fn->is_uninterpreted() && !ps.empty()) {
        std::vector<Term*> cargs;
        cargs.reserve(ps.size());
        bool ch = false;
        for (Term* p : ps) {
            Sort* psort = p->sort()->real_sort();
            Term* np = p;
            if (is_opaque_sort(psort)) {
                np = canonicalize_opaque(p, empty);
            } else if (psort->is_fp_sort()) {
                encode_fp_term(p, empty);
            } else if (psort->is_rm_sort()) {
                encode_rm_term(p, empty);
            } else if (psort->is_bitvec_sort()) {
                (void)encode_bv(p, empty);
            } else {
                (void)encode_bool(p, empty);
            }
            if (np != p) ch = true;
            cargs.push_back(np);
        }
        if (ch) {
            Term* can = th_.term(fn, cargs);
            register_uf_app(can, fn);
            if (can != leaf) {
                AigLit eq = mk_term_eq_encoded(leaf, can);
                if (eq != AIG_TRUE) {
                    if (in_model_query_) deferred_fp_valid_lits_.push_back(eq);
                    else enc_->assert_aig(eq, 0);
                }
            }
        } else {
            register_uf_app(leaf, fn);
        }
    }
}

Term* BvTheory::eval_fp_from_sat(Term* t) {
    if (!t) return nullptr;
    if (t->is_constant()) return t;
    const Sort* rs = t->sort()->real_sort();
    const auto* u = word_blaster_.try_get_unpacked(t);
    if (!u) return default_value(t->sort());
    auto eval_bv_field = [&](Term* f) -> BigInt {
        if (f->is_constant()) return f->as_const()->as_bigint();
        Term* rep = bv_merge_.find(f);
        if (!rep) rep = f;
        if (rep->is_constant()) return rep->as_const()->as_bigint();
        if (auto it = bv_cache_.find(rep); it != bv_cache_.end()) {
            return bb_->eval_bits(it->second, *enc_);
        }
        return BigInt::zero();
    };
    bool nan = !eval_bv_field(u->nan).is_zero();
    bool inf = !eval_bv_field(u->inf).is_zero();
    bool zero = !eval_bv_field(u->zero).is_zero();
    bool sign = !eval_bv_field(u->sign).is_zero();
    BigInt exp = eval_bv_field(u->exp);
    BigInt sig = eval_bv_field(u->sig);
    fp::FpValue fv = fp::FpWordBlaster::pack_concrete_unpacked(
        rs->fp_exp_width(), rs->fp_sig_width(), nan, inf, zero, sign, exp, sig);
    return fp::mk_fp_constant(th_, fv);
}

Term* BvTheory::eval_rm_from_sat(Term* t) {
    if (!t) return nullptr;
    if (Theory::is_rm_const(t)) return t;
    Term* rbv = word_blaster_.try_get_rm(t);
    if (!rbv) return default_value(t->sort());
    BigInt v;
    if (rbv->is_constant()) {
        v = rbv->as_const()->as_bigint();
    } else {
        Term* rep = bv_merge_.find(rbv);
        if (!rep) rep = rbv;
        if (auto it = bv_cache_.find(rep); it != bv_cache_.end()) {
            v = bb_->eval_bits(it->second, *enc_);
        } else {
            v = BigInt(static_cast<uint64_t>(fp::RoundingMode::RNE));
        }
    }
    uint64_t r = v.fits_u64() ? v.to_u64() : 1ULL;
    if (r >= static_cast<uint64_t>(fp::RoundingMode::NUM_RM)) r = 1ULL;
    return th_.rm_const(static_cast<fp::RoundingMode>(r));
}

Term* BvTheory::make_nth_finite_val(uint64_t idx, Sort* s) {
    Sort* rs = s->real_sort();
    if (rs->is_bool_sort()) {
        return idx == 0 ? th_.false_term() : (idx == 1 ? th_.true_term() : nullptr);
    }
    if (rs->is_rm_sort()) {
        if (idx >= static_cast<uint64_t>(fp::RoundingMode::NUM_RM)) return nullptr;
        return th_.rm_const(static_cast<fp::RoundingMode>(idx));
    }
    if (rs->is_bitvec_sort()) {
        uint32_t w = rs->bitvec_width();
        if (w < 63 && idx >= (1ULL << w)) return nullptr;
        return mk_bv_const(BigInt(idx), w);
    }
    if (rs->is_fp_sort()) {
        uint32_t eb = rs->fp_exp_width();
        uint32_t sb = rs->fp_sig_width();
        if (idx == 0) return th_.fp_pos_zero(eb, sb);
        if (idx == 1) return th_.fp_neg_zero(eb, sb);
        if (idx == 2) return th_.fp_pos_inf(eb, sb);
        if (idx == 3) return th_.fp_neg_inf(eb, sb);
        if (idx == 4) return th_.fp_nan(eb, sb);
        // Remaining finite non-zero values: iterate over magnitude patterns (sign=0 then sign=1),
        // skipping exp=all-ones (Inf/NaN) and mag=0 (Zero).
        uint32_t tot = eb + sb;
        uint64_t half_non_special = (tot < 63)
            ? ((1ULL << (tot - 1)) - (1ULL << (sb - 1)) - 1ULL)
            : UINT64_MAX;
        uint64_t rem = idx - 5;
        if (tot < 63 && rem >= 2ULL * half_non_special) return nullptr;
        bool neg = (rem >= half_non_special);
        uint64_t mag = (neg ? (rem - half_non_special) : rem) + 1ULL; // 1 .. (2^(tot-1) - 2^(sb-1) - 1)
        BigInt bv(mag);
        if (neg) bv = bv | BigInt::pow2(tot - 1);
        return th_.fp_const(bv, eb, sb);
    }
    return nullptr;
}

Term* BvTheory::canonicalize_opaque(Term* t, const LetEnv& env) {
    check_timeout();
    while (t->is_annotated()) t = t->as_annot()->subterm();
    const bool closed = env.empty() || t->free_vars().empty();
    if (closed) {
        if (auto it = opaque_cache_.find(t); it != opaque_cache_.end()) {
            return it->second;
        }
    }
    if (t->is_variable()) {
        auto it = env.find(t->as_var());
        if (it != env.end()) return canonicalize_opaque(it->second, env);
        register_opaque_term(t);
        if (closed) cache_opaque(t, t);
        return t;
    }
    if (t->is_let()) {
        Term* unlet = expand_let_env(t, env);
        Term* res = canonicalize_opaque(unlet, LetEnv{});
        if (closed) cache_opaque(t, res);
        return res;
    }
    if (t->is_lambda()) {
        Term* unlet = expand_let_env(t, env);
        register_opaque_term(unlet);
        if (is_supported_array_lambda(unlet)) {
            auto* lm = unlet->as_lambda();
            array_solver_.register_lambda(unlet, lm->variables()[0], lm->subterm());
        }
        if (closed) cache_opaque(t, unlet);
        return unlet;
    }
    if (!t->is_application()) {
        register_opaque_term(t);
        if (closed) cache_opaque(t, t);
        return t;
    }
    auto* app = t->as_app();
    FunctionSymbol* fn = app->function();
    std::string_view name = fn->name();

    if (app->num_params() == 0 && fn->is_uninterpreted()) {
        declared_consts_.insert(t);
        register_opaque_term(t);
        if (closed) cache_opaque(t, t);
        return t;
    }
    auto sub_if_env = [&](Term* p) -> Term* {
        return expand_let_env(p, env);
    };
    auto resolve_arg = [&](Term* p) -> Term* {
        Sort* ps = p->sort()->real_sort();
        if (is_opaque_sort(ps)) return canonicalize_opaque(p, env);
        Term* sp = sub_if_env(p);
        if (ps->is_fp_sort()) encode_fp_term(sp, LetEnv{});
        else if (ps->is_rm_sort()) encode_rm_term(sp, LetEnv{});
        else if (ps->is_bitvec_sort()) (void)encode_bv(p, env);
        else (void)encode_bool(p, env);
        return sp;
    };

    Term* res = t;
    if (name == smtlib::ITE && app->num_params() == 3) {
        AigLit c = encode_bool(app->param(0), env);
        if (c == AIG_TRUE) {
            res = canonicalize_opaque(app->param(1), env);
        } else if (c == AIG_FALSE) {
            res = canonicalize_opaque(app->param(2), env);
        } else {
            Term* t1 = canonicalize_opaque(app->param(1), env);
            Term* t2 = canonicalize_opaque(app->param(2), env);
            if (t1 == t2) {
                res = t1;
            } else {
                Term* c_term = sub_if_env(app->param(0));
                Term* can = (c_term != app->param(0) || t1 != app->param(1) || t2 != app->param(2))
                                ? th_.term(fn, std::array<Term*, 3>{c_term, t1, t2})
                                : t;
                register_opaque_term(can);
                if (ite_opaque_seen_.insert(can).second) {
                    ite_opaque_apps_.push_back({can, c, t1, t2});
                    if (can->sort()->is_array_sort()) {
                        array_solver_.register_ite(can, c, t1, t2);
                    }
                }
                res = can;
            }
        }
    } else if (name == smtlib::STORE && app->num_params() == 3) {
        Term* base = canonicalize_opaque(app->param(0), env);
        auto defer_store_arg = [&](Term* p) -> Term* {
            Sort* ps = p->sort()->real_sort();
            if (is_opaque_sort(ps)) return canonicalize_opaque(p, env);
            Term* sp = sub_if_env(p);
            // Defer bit-blasting of constants and 0-arity BV/Bool symbols in STORE payloads
            // until referenced by an assertion or array conflict lemma (avoids eagerly blasting
            // thousands of unused wide store indices/values).
            if (sp->is_constant() || sp == th_.true_term() || sp == th_.false_term() ||
                Theory::is_rm_const(sp)) return sp;
            if (ps->is_fp_sort()) {
                encode_fp_term(sp, LetEnv{});
                return sp;
            }
            if (ps->is_rm_sort()) {
                encode_rm_term(sp, LetEnv{});
                return sp;
            }
            if (sp->is_application() && sp->as_app()->num_params() == 0 &&
                sp->as_app()->function()->is_uninterpreted()) {
                declared_consts_.insert(sp);
                return sp;
            }
            if (ps->is_bitvec_sort()) (void)encode_bv(p, env);
            else (void)encode_bool(p, env);
            return sp;
        };
        Term* idx = defer_store_arg(app->param(1));
        Term* val = defer_store_arg(app->param(2));
        Term* can = (base != app->param(0) || idx != app->param(1) || val != app->param(2))
                        ? th_.term(fn, std::array<Term*, 3>{base, idx, val})
                        : t;
        register_opaque_term(can);
        array_solver_.register_store(can, base, idx, val);
        res = can;
    } else if (name == smtlib::CONST_SYM && app->num_params() == 1 && t->sort()->is_array_sort()) {
        Term* val = resolve_arg(app->param(0));
        Term* can = (val != app->param(0)) ? th_.term(fn, val) : t;
        register_opaque_term(can);
        array_solver_.register_const(can, val);
        res = can;
    } else if (name == smtlib::SELECT && app->num_params() == 2) {
        Term* arr = canonicalize_opaque(app->param(0), env);
        Term* idx = resolve_arg(app->param(1));
        Term* can = (arr != app->param(0) || idx != app->param(1)) ? th_.term(fn, arr, idx) : t;
        register_opaque_term(can);
        register_select(can, arr, idx);
        res = can;
    } else if (fn->is_uninterpreted()) {
        std::vector<Term*> cargs;
        cargs.reserve(app->num_params());
        bool ch = false;
        for (Term* p : app->parameters()) {
            Term* np = resolve_arg(p);
            if (np != p) ch = true;
            cargs.push_back(np);
        }
        Term* can = ch ? th_.term(fn, cargs) : t;
        register_opaque_term(can);
        register_uf_app(can, fn);
        res = can;
    } else {
        std::vector<Term*> cargs;
        cargs.reserve(app->num_params());
        bool ch = false;
        for (Term* p : app->parameters()) {
            Term* np = resolve_arg(p);
            if (np != p) ch = true;
            cargs.push_back(np);
        }
        Term* can = ch ? th_.term(fn, cargs) : t;
        register_opaque_term(can);
        res = can;
    }
    if (closed) cache_opaque(t, res);
    return res;
}

void BvTheory::cache_bool(Term* t, AigLit lit) {
    auto [it, inserted] = bool_cache_.emplace(t, lit);
    if (inserted) {
        if (has_scoped_bv_merge()) bool_cache_undo_.push_back(t);
    } else {
        it->second = lit;
    }
}

void BvTheory::cache_bv(Term* t, const Bits& bits) {
    auto [it, inserted] = bv_cache_.emplace(t, bits);
    if (inserted) {
        if (has_scoped_bv_merge()) bv_cache_undo_.push_back(t);
    } else {
        it->second = bits;
    }
}

void BvTheory::cache_opaque(Term* t, Term* can) {
    auto [it, inserted] = opaque_cache_.emplace(t, can);
    if (inserted) {
        if (has_scoped_bv_merge()) opaque_cache_undo_.push_back(t);
    } else {
        it->second = can;
    }
}

AigLit BvTheory::encode_bool(Term* t, const LetEnv& env) {
    check_timeout();
    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (t == th_.true_term()) return AIG_TRUE;
    if (t == th_.false_term()) return AIG_FALSE;
    const bool closed = env.empty() || t->free_vars().empty();
    if (closed) {
        if (auto it = bool_cache_.find(t); it != bool_cache_.end()) return it->second;
    }
    if (t->is_variable()) {
        if (auto it = env.find(t->as_var()); it != env.end()) return encode_bool(it->second, env);
        AigLit v = aig_->mk_var();
        if (env.empty()) cache_bool(t, v);
        return v;
    }
    if (t->is_let()) {
        Term* unlet = expand_let_env(t, env);
        AigLit res = encode_bool(unlet, LetEnv{});
        if (closed) cache_bool(t, res);
        return res;
    }
    if (!t->is_application()) {
        AigLit v = aig_->mk_var();
        if (closed) cache_bool(t, v);
        return v;
    }

    auto* app = t->as_app();
    FunctionSymbol* fn = app->function();
    std::string_view name = fn->name();
    auto ps = app->parameters();
    AigLit res = AIG_NULL;

    auto sub_if_env = [&](Term* p) -> Term* {
        return expand_let_env(p, env);
    };

    if (fn->is_uninterpreted()) {
        if (ps.empty()) declared_consts_.insert(t);
        std::vector<Term*> cargs;
        cargs.reserve(ps.size());
        bool ch = false;
        for (Term* p : ps) {
            Term* np;
            Sort* prs = p->sort()->real_sort();
            if (is_opaque_sort(prs)) np = canonicalize_opaque(p, env);
            else if (prs->is_fp_sort()) {
                np = sub_if_env(p);
                encode_fp_term(np, LetEnv{});
            } else if (prs->is_rm_sort()) {
                np = sub_if_env(p);
                encode_rm_term(np, LetEnv{});
            } else {
                if (prs->is_bitvec_sort()) (void)encode_bv(p, env);
                else (void)encode_bool(p, env);
                np = sub_if_env(p);
            }
            if (np != p) ch = true;
            cargs.push_back(np);
        }
        Term* can = ch ? th_.term(fn, cargs) : t;
        if (auto it = bool_cache_.find(can); it != bool_cache_.end()) {
            if (env.empty() && can != t) cache_bool(t, it->second);
            return it->second;
        }
        res = aig_->mk_var();
        cache_bool(can, res);
        if (env.empty() && can != t) cache_bool(t, res);
        if (!cargs.empty()) register_uf_app(can, fn);
        return res;
    }

    if (name == smtlib::NOT && ps.size() == 1) {
        res = aig_->mk_not(encode_bool(ps[0], env));
    } else if (name == smtlib::AND) {
        res = AIG_TRUE;
        for (Term* p : ps) { res = aig_->mk_and(res, encode_bool(p, env)); if (res == AIG_FALSE) break; }
    } else if (name == smtlib::OR) {
        res = AIG_FALSE;
        for (Term* p : ps) { res = aig_->mk_or(res, encode_bool(p, env)); if (res == AIG_TRUE) break; }
    } else if (name == smtlib::IMPLIES && ps.size() >= 2) {
        res = encode_bool(ps.back(), env);
        for (int i = static_cast<int>(ps.size()) - 2; i >= 0; --i) res = aig_->mk_implies(encode_bool(ps[i], env), res);
    } else if (name == smtlib::XOR && ps.size() >= 2) {
        res = encode_bool(ps[0], env);
        for (size_t i = 1; i < ps.size(); ++i) res = aig_->mk_xor(res, encode_bool(ps[i], env));
    } else if (name == smtlib::ITE && ps.size() == 3) {
        AigLit c = encode_bool(ps[0], env);
        if (c == AIG_TRUE) res = encode_bool(ps[1], env);
        else if (c == AIG_FALSE) res = encode_bool(ps[2], env);
        else res = aig_->mk_ite(c, encode_bool(ps[1], env), encode_bool(ps[2], env));
    } else if (name == smtlib::EQUALS && ps.size() >= 2) {
        res = AIG_TRUE;
        for (size_t i = 0; i + 1 < ps.size(); ++i) {
            res = aig_->mk_and(res, mk_term_eq(ps[i], ps[i + 1], env));
            if (res == AIG_FALSE) break;
        }
    } else if (name == smtlib::DISTINCT && ps.size() >= 2) {
        res = AIG_TRUE;
        for (size_t i = 0; i < ps.size() && res != AIG_FALSE; ++i) {
            for (size_t j = i + 1; j < ps.size() && res != AIG_FALSE; ++j) {
                res = aig_->mk_and(res, aig_->mk_not(mk_term_eq(ps[i], ps[j], env)));
            }
        }
    } else if (pb::is_pb_op(name)) {
        std::vector<pb::NormalizedPbLe> ineqs;
        if (!pb::normalize_pb_to_le(name, fn->indices(), ps, ineqs)) {
            throw SMTLIBException("Invalid pseudo-Boolean constraint signature");
        }
        res = AIG_TRUE;
        for (const auto& le : ineqs) {
            if (le.rhs.is_negative()) { res = AIG_FALSE; break; }
            if (le.total_weight <= le.rhs) continue;
            uint32_t wbits = static_cast<uint32_t>(std::max<size_t>(1, le.total_weight.bit_length()));
            Bits acc(wbits, AIG_FALSE);
            for (size_t i = 0; i < le.lits.size(); ++i) {
                AigLit li = encode_bool(le.lits[i].first, env);
                if (le.lits[i].second) li = aig_->mk_not(li);
                Bits term_bits(wbits, AIG_FALSE);
                for (uint32_t b = 0; b < wbits; ++b) {
                    if (le.weights[i].test_bit(b)) term_bits[b] = li;
                }
                acc = bb_->bv_add(acc, term_bits);
            }
            Bits rhs_bits = bb_->bv_const(le.rhs, wbits);
            res = aig_->mk_and(res, bb_->bv_ule(acc, rhs_bits));
            if (res == AIG_FALSE) break;
        }
    } else if (name == smtlib::BVULT && ps.size() == 2) {
        res = bb_->bv_ult(encode_bv(ps[0], env), encode_bv(ps[1], env));
    } else if (name == smtlib::BVULE && ps.size() == 2) {
        res = bb_->bv_ule(encode_bv(ps[0], env), encode_bv(ps[1], env));
    } else if (name == smtlib::BVUGT && ps.size() == 2) {
        res = bb_->bv_ugt(encode_bv(ps[0], env), encode_bv(ps[1], env));
    } else if (name == smtlib::BVUGE && ps.size() == 2) {
        res = bb_->bv_uge(encode_bv(ps[0], env), encode_bv(ps[1], env));
    } else if (name == smtlib::BVSLT && ps.size() == 2) {
        res = bb_->bv_slt(encode_bv(ps[0], env), encode_bv(ps[1], env));
    } else if (name == smtlib::BVSLE && ps.size() == 2) {
        res = bb_->bv_sle(encode_bv(ps[0], env), encode_bv(ps[1], env));
    } else if (name == smtlib::BVSGT && ps.size() == 2) {
        res = bb_->bv_sgt(encode_bv(ps[0], env), encode_bv(ps[1], env));
    } else if (name == smtlib::BVSGE && ps.size() == 2) {
        res = bb_->bv_sge(encode_bv(ps[0], env), encode_bv(ps[1], env));
    } else if (name == smtlib::BVNEGO && ps.size() == 1) {
        res = bb_->bv_nego(encode_bv(ps[0], env));
    } else if (name == smtlib::BVUADDO && ps.size() == 2) {
        res = bb_->bv_uaddo(encode_bv(ps[0], env), encode_bv(ps[1], env));
    } else if (name == smtlib::BVSADDO && ps.size() == 2) {
        res = bb_->bv_saddo(encode_bv(ps[0], env), encode_bv(ps[1], env));
    } else if (name == smtlib::BVUSUBO && ps.size() == 2) {
        res = bb_->bv_usubo(encode_bv(ps[0], env), encode_bv(ps[1], env));
    } else if (name == smtlib::BVSSUBO && ps.size() == 2) {
        res = bb_->bv_ssubo(encode_bv(ps[0], env), encode_bv(ps[1], env));
    } else if (name == smtlib::BVUMULO && ps.size() == 2) {
        uint32_t pw = ps[0]->sort()->bitvec_width();
        Bits a = encode_bv(ps[0], env);
        Bits b = encode_bv(ps[1], env);
        res = (pw >= 33) ? encode_lazy_bv_op(LazyBvOp::UMULO, pw, std::move(a), std::move(b))[0]
                         : bb_->bv_umulo(a, b);
    } else if (name == smtlib::BVSMULO && ps.size() == 2) {
        uint32_t pw = ps[0]->sort()->bitvec_width();
        Bits a = encode_bv(ps[0], env);
        Bits b = encode_bv(ps[1], env);
        res = (pw >= 33) ? encode_lazy_bv_op(LazyBvOp::SMULO, pw, std::move(a), std::move(b))[0]
                         : bb_->bv_smulo(a, b);
    } else if (name == smtlib::BVSDIVO && ps.size() == 2) {
        Bits a = encode_bv(ps[0], env);
        Bits b = encode_bv(ps[1], env);
        res = (a.size() >= 2 && a == b) ? AIG_FALSE : bb_->bv_sdivo(a, b);
    } else if (name == smtlib::SELECT && ps.size() == 2) {
        Term* arr = canonicalize_opaque(ps[0], env);
        Term* idx = ps[1];
        Sort* irs = idx->sort()->real_sort();
        if (is_opaque_sort(irs)) idx = canonicalize_opaque(idx, env);
        else if (irs->is_fp_sort()) {
            idx = sub_if_env(idx);
            encode_fp_term(idx, LetEnv{});
        } else if (irs->is_rm_sort()) {
            idx = sub_if_env(idx);
            encode_rm_term(idx, LetEnv{});
        } else {
            if (irs->is_bitvec_sort()) (void)encode_bv(idx, env);
            else (void)encode_bool(idx, env);
            idx = sub_if_env(idx);
        }
        Term* can = (arr != ps[0] || idx != ps[1]) ? th_.term(fn, arr, idx) : t;
        if (auto it = bool_cache_.find(can); it != bool_cache_.end()) {
            if (env.empty() && can != t) cache_bool(t, it->second);
            return it->second;
        }
        res = aig_->mk_var();
        cache_bool(can, res);
        if (env.empty() && can != t) cache_bool(t, res);
        register_select(can, arr, idx);
        return res;
    } else if (fn->is_intern() && fp::is_fp_operator_name(name)) {
        Term* st = expand_let_env(t, env);
        Term* wb = word_blaster_.word_blast_bool(st);
        flush_fp_valid_lemmas();
        struct DepthGuard { uint32_t& d; explicit DepthGuard(uint32_t& x) noexcept : d(x) { ++d; } ~DepthGuard() { --d; } } fg(fp_wb_depth_);
        preencode_closed_dag(wb);
        res = encode_bool(wb, LetEnv{});
    } else {
        res = aig_->mk_var();
    }

    if (env.empty()) cache_bool(t, res);
    return res;
}

Bits BvTheory::encode_bv(Term* t, const LetEnv& env) {
    check_timeout();
    while (t->is_annotated()) t = t->as_annot()->subterm();
    uint32_t w = t->sort()->bitvec_width();
    if (t->is_constant()) return bb_->bv_const(t->as_const()->rational().numerator(), w);
    const bool closed = env.empty() || t->free_vars().empty();
    if (closed) {
        Term* rep = bv_merge_.find(t);
        if (rep && rep != t) return encode_bv(rep, env);
        if (auto it = bv_cache_.find(t); it != bv_cache_.end()) return it->second;
    }
    if (t->is_variable()) {
        if (auto it = env.find(t->as_var()); it != env.end()) return encode_bv(it->second, env);
        Bits v = bb_->bv_var(w);
        if (env.empty()) cache_bv(t, v);
        return v;
    }
    if (t->is_let()) {
        Term* unlet = expand_let_env(t, env);
        Bits res = encode_bv(unlet, LetEnv{});
        if (closed) cache_bv(t, res);
        return res;
    }
    if (!t->is_application()) {
        Bits v = bb_->bv_var(w);
        if (closed) cache_bv(t, v);
        return v;
    }

    auto* app = t->as_app();
    FunctionSymbol* fn = app->function();
    std::string_view name = fn->name();
    auto ps = app->parameters();
    Bits res;

    auto sub_if_env = [&](Term* p) -> Term* {
        return expand_let_env(p, env);
    };

    if (fn->is_uninterpreted()) {
        if (ps.empty()) declared_consts_.insert(t);
        std::vector<Term*> cargs;
        cargs.reserve(ps.size());
        bool ch = false;
        for (Term* p : ps) {
            Term* np;
            Sort* prs = p->sort()->real_sort();
            if (is_opaque_sort(prs)) np = canonicalize_opaque(p, env);
            else if (prs->is_fp_sort()) {
                np = sub_if_env(p);
                encode_fp_term(np, LetEnv{});
            } else if (prs->is_rm_sort()) {
                np = sub_if_env(p);
                encode_rm_term(np, LetEnv{});
            } else {
                if (prs->is_bitvec_sort()) (void)encode_bv(p, env);
                else (void)encode_bool(p, env);
                np = sub_if_env(p);
            }
            if (np != p) ch = true;
            cargs.push_back(np);
        }
        Term* can = ch ? th_.term(fn, cargs) : t;
        if (auto it = bv_cache_.find(can); it != bv_cache_.end()) {
            if (env.empty() && can != t) cache_bv(t, it->second);
            return it->second;
        }
        res = bb_->bv_var(w);
        cache_bv(can, res);
        if (env.empty() && can != t) cache_bv(t, res);
        if (!cargs.empty()) register_uf_app(can, fn);
        return res;
    }

    if (name == smtlib::BVNOT && ps.size() == 1) res = bb_->bv_not(encode_bv(ps[0], env));
    else if (name == smtlib::BVNEG && ps.size() == 1) res = bb_->bv_neg(encode_bv(ps[0], env));
    else if (name == smtlib::BVAND) { res = encode_bv(ps[0], env); for (size_t i = 1; i < ps.size(); ++i) res = bb_->bv_and(res, encode_bv(ps[i], env)); }
    else if (name == smtlib::BVOR)  { res = encode_bv(ps[0], env); for (size_t i = 1; i < ps.size(); ++i) res = bb_->bv_or(res, encode_bv(ps[i], env)); }
    else if (name == smtlib::BVXOR) { res = encode_bv(ps[0], env); for (size_t i = 1; i < ps.size(); ++i) res = bb_->bv_xor(res, encode_bv(ps[i], env)); }
    else if (name == smtlib::BVNAND && ps.size() == 2) res = bb_->bv_nand(encode_bv(ps[0], env), encode_bv(ps[1], env));
    else if (name == smtlib::BVNOR && ps.size() == 2) res = bb_->bv_nor(encode_bv(ps[0], env), encode_bv(ps[1], env));
    else if (name == smtlib::BVXNOR && ps.size() == 2) res = bb_->bv_xnor(encode_bv(ps[0], env), encode_bv(ps[1], env));
    else if (name == smtlib::BVCOMP && ps.size() == 2) res = bb_->bv_comp(encode_bv(ps[0], env), encode_bv(ps[1], env));
    else if (name == smtlib::BVADD) {
        // BV_ADD_SHL at bitblast time: (bvadd a (bvshl b a)) == (bvor a (bvshl b a))
        // because bits >= a of a are 0 (a < 2^a). Lowering here preserves ring algebra during rewriting.
        if (ps.size() == 2) {
            auto is_shl_by = [](Term* x, Term* y) noexcept {
                return y->is_application() && y->as_app()->function()->name() == smtlib::BVSHL &&
                       y->as_app()->num_params() == 2 && y->as_app()->param(1) == x;
            };
            if (is_shl_by(ps[0], ps[1]) || is_shl_by(ps[1], ps[0])) {
                res = bb_->bv_or(encode_bv(ps[0], env), encode_bv(ps[1], env));
            } else {
                res = bb_->bv_add(encode_bv(ps[0], env), encode_bv(ps[1], env));
            }
        } else {
            res = encode_bv(ps[0], env);
            for (size_t i = 1; i < ps.size(); ++i) res = bb_->bv_add(res, encode_bv(ps[i], env));
        }
    }
    else if (name == smtlib::BVSUB && ps.size() == 2) res = bb_->bv_sub(encode_bv(ps[0], env), encode_bv(ps[1], env));
    else if (name == smtlib::BVMUL) {
        const bool eager_mul = (w < 33) ||
            (eager_fp_probe_ && fp_wb_depth_ > 0 && w <= 128 && eager_fp_wide_cnt_ < 400);
        res = encode_bv(ps[0], env);
        for (size_t i = 1; i < ps.size(); ++i) {
            Bits rhs = encode_bv(ps[i], env);
            if (!eager_mul) {
                res = encode_lazy_bv_op(LazyBvOp::MUL, w, std::move(res), std::move(rhs));
            } else {
                if (eager_fp_probe_ && fp_wb_depth_ > 0 && w >= 33) ++eager_fp_wide_cnt_;
                res = (res == rhs) ? bb_->bv_mul_square(res) : bb_->bv_mul(res, rhs);
            }
        }
    } else if ((name == smtlib::BVUDIV || name == smtlib::BVUREM) && ps.size() == 2) {
        Bits a = encode_bv(ps[0], env);
        Bits b = encode_bv(ps[1], env);
        const bool eager_udiv = (w < 33) ||
            (eager_fp_probe_ && fp_wb_depth_ > 0 && w <= 128 && eager_fp_wide_cnt_ < 400);
        if (!eager_udiv) {
            res = encode_lazy_bv_op(name == smtlib::BVUDIV ? LazyBvOp::UDIV : LazyBvOp::UREM,
                                    w, std::move(a), std::move(b));
        } else {
            if (eager_fp_probe_ && fp_wb_depth_ > 0 && w >= 33) ++eager_fp_wide_cnt_;
            auto get_udiv_rem = [&]() -> std::pair<Bits, Bits> {
                if (env.empty()) {
                    TermPairKey key{ps[0], ps[1]};
                    if (auto it = udiv_rem_cache_.find(key); it != udiv_rem_cache_.end()) return it->second;
                    Bits q, r;
                    bb_->bv_udiv_urem(a, b, q, r);
                    auto [it2, ins2] = udiv_rem_cache_.emplace(key, std::make_pair(std::move(q), std::move(r)));
                    if (ins2 && has_scoped_bv_merge()) udiv_rem_undo_.push_back(key);
                    return it2->second;
                }
                Bits q, r;
                bb_->bv_udiv_urem(a, b, q, r);
                return {std::move(q), std::move(r)};
            };
            auto [q, r] = get_udiv_rem();
            res = (name == smtlib::BVUDIV) ? std::move(q) : std::move(r);
        }
    } else if ((name == smtlib::BVSDIV || name == smtlib::BVSREM || name == smtlib::BVSMOD) && ps.size() == 2) {
        if (w >= 33) {
            Bits a = encode_bv(ps[0], env);
            Bits b = encode_bv(ps[1], env);
            LazyBvOp op = (name == smtlib::BVSDIV) ? LazyBvOp::SDIV
                        : (name == smtlib::BVSREM) ? LazyBvOp::SREM
                                                   : LazyBvOp::SMOD;
            res = encode_lazy_bv_op(op, w, std::move(a), std::move(b));
        } else {
            auto get_sdiv_rem = [&]() -> SignedDivCacheEntry {
                if (env.empty()) {
                    TermPairKey key{ps[0], ps[1]};
                    if (auto it = sdiv_rem_cache_.find(key); it != sdiv_rem_cache_.end()) return it->second;
                }
                Bits a = encode_bv(ps[0], env);
                Bits b = encode_bv(ps[1], env);
                AigLit sa = a.back(), sb = b.back();
                Bits abs_a = bb_->bv_ite(sa, bb_->bv_neg(a), a);
                Bits abs_b = bb_->bv_ite(sb, bb_->bv_neg(b), b);
                SignedDivCacheEntry entry;
                entry.sa = sa;
                entry.sb = sb;
                bb_->bv_udiv_urem(abs_a, abs_b, entry.uq, entry.ur);
                if (env.empty()) {
                    TermPairKey key{ps[0], ps[1]};
                    auto [it2, ins2] = sdiv_rem_cache_.emplace(key, entry);
                    if (ins2 && has_scoped_bv_merge()) sdiv_rem_undo_.push_back(key);
                }
                return entry;
            };
            SignedDivCacheEntry e = get_sdiv_rem();
            if (name == smtlib::BVSDIV) {
                res = bb_->bv_ite(aig_->mk_iff(e.sa, e.sb), e.uq, bb_->bv_neg(e.uq));
            } else if (name == smtlib::BVSREM) {
                res = bb_->bv_ite(e.sa, bb_->bv_neg(e.ur), e.ur);
            } else {
                Bits b = encode_bv(ps[1], env);
                Bits r2 = bb_->bv_ite(e.sa, bb_->bv_neg(e.ur), e.ur);
                Bits zero(w, AIG_FALSE);
                AigLit keep_r2 = aig_->mk_or(aig_->mk_iff(e.sa, e.sb), bb_->bv_eq(e.ur, zero));
                res = (keep_r2 == AIG_TRUE) ? std::move(r2)
                                            : bb_->bv_ite(keep_r2, r2, bb_->bv_add(r2, b));
            }
        }
    }
    else if (name == smtlib::BVSHL && ps.size() == 2) res = bb_->bv_shl(encode_bv(ps[0], env), encode_bv(ps[1], env));
    else if (name == smtlib::BVLSHR && ps.size() == 2) res = bb_->bv_lshr(encode_bv(ps[0], env), encode_bv(ps[1], env));
    else if (name == smtlib::BVASHR && ps.size() == 2) res = bb_->bv_ashr(encode_bv(ps[0], env), encode_bv(ps[1], env));
    else if (name == smtlib::CONCAT && ps.size() >= 2) { res = encode_bv(ps[0], env); for (size_t i = 1; i < ps.size(); ++i) res = bb_->bv_concat(res, encode_bv(ps[i], env)); }
    else if (name == smtlib::EXTRACT && ps.size() == 1) res = bb_->bv_extract(encode_bv(ps[0], env), parse_index_u32(fn->indices()[0]), parse_index_u32(fn->indices()[1]));
    else if (name == smtlib::ZERO_EXTEND && ps.size() == 1) res = bb_->bv_zero_extend(encode_bv(ps[0], env), parse_index_u32(fn->indices()[0]));
    else if (name == smtlib::SIGN_EXTEND && ps.size() == 1) res = bb_->bv_sign_extend(encode_bv(ps[0], env), parse_index_u32(fn->indices()[0]));
    else if (name == smtlib::REPEAT && ps.size() == 1) res = bb_->bv_repeat(encode_bv(ps[0], env), parse_index_u32(fn->indices()[0]));
    else if (name == smtlib::ROTATE_LEFT && ps.size() == 1) res = bb_->bv_rotate_left(encode_bv(ps[0], env), parse_index_u32(fn->indices()[0]));
    else if (name == smtlib::ROTATE_RIGHT && ps.size() == 1) res = bb_->bv_rotate_right(encode_bv(ps[0], env), parse_index_u32(fn->indices()[0]));
    else if (name == smtlib::ITE && ps.size() == 3) {
        if (env.empty() && ps[2]->is_application() &&
            ps[2]->as_app()->function()->name() == smtlib::ITE &&
            ps[2]->as_app()->num_params() == 3) {
            struct Frame { Term* node; AigLit c; Bits thn; };
            std::vector<Frame> chain;
            Term* cur = t;
            Bits tail;
            bool hit = false;
            while (cur->is_application() &&
                   cur->as_app()->function()->name() == smtlib::ITE &&
                   cur->as_app()->num_params() == 3) {
                if (auto it = bv_cache_.find(cur); it != bv_cache_.end()) {
                    tail = it->second;
                    hit = true;
                    break;
                }
                auto cps = cur->as_app()->parameters();
                AigLit c = encode_bool(cps[0], env);
                if (c == AIG_TRUE) {
                    tail = encode_bv(cps[1], env);
                    cache_bv(cur, tail);
                    hit = true;
                    break;
                }
                if (c == AIG_FALSE) {
                    chain.push_back({cur, AIG_FALSE, {}});
                    cur = cps[2];
                } else {
                    chain.push_back({cur, c, encode_bv(cps[1], env)});
                    cur = cps[2];
                }
            }
            if (!hit) tail = encode_bv(cur, env);
            for (size_t i = chain.size(); i > 0; --i) {
                const auto& f = chain[i - 1];
                if (f.c != AIG_FALSE) tail = bb_->bv_ite(f.c, f.thn, tail);
                cache_bv(f.node, tail);
            }
            return tail;
        }
        AigLit c = encode_bool(ps[0], env);
        if (c == AIG_TRUE) res = encode_bv(ps[1], env);
        else if (c == AIG_FALSE) res = encode_bv(ps[2], env);
        else res = bb_->bv_ite(c, encode_bv(ps[1], env), encode_bv(ps[2], env));
    } else if ((name == smtlib::FP_TO_SBV || name == smtlib::FP_TO_UBV) && ps.size() == 2) {
        Term* st = expand_let_env(t, env);
        Term* wb = word_blaster_.word_blast_bv(st);
        flush_fp_valid_lemmas();
        struct DepthGuard { uint32_t& d; explicit DepthGuard(uint32_t& x) noexcept : d(x) { ++d; } ~DepthGuard() { --d; } } fg(fp_wb_depth_);
        preencode_closed_dag(wb);
        res = encode_bv(wb, LetEnv{});
    } else if (name == smtlib::SELECT && ps.size() == 2) {
        Term* arr = canonicalize_opaque(ps[0], env);
        Term* idx = ps[1];
        Sort* irs = idx->sort()->real_sort();
        if (is_opaque_sort(irs)) idx = canonicalize_opaque(idx, env);
        else if (irs->is_fp_sort()) {
            idx = sub_if_env(idx);
            encode_fp_term(idx, LetEnv{});
        } else if (irs->is_rm_sort()) {
            idx = sub_if_env(idx);
            encode_rm_term(idx, LetEnv{});
        } else {
            if (irs->is_bitvec_sort()) (void)encode_bv(idx, env);
            else (void)encode_bool(idx, env);
            idx = sub_if_env(idx);
        }
        Term* can = (arr != ps[0] || idx != ps[1]) ? th_.term(fn, arr, idx) : t;
        if (auto it = bv_cache_.find(can); it != bv_cache_.end()) {
            if (env.empty() && can != t) cache_bv(t, it->second);
            return it->second;
        }
        res = bb_->bv_var(w);
        cache_bv(can, res);
        if (env.empty() && can != t) cache_bv(t, res);
        register_select(can, arr, idx);
        return res;
    } else {
        res = bb_->bv_var(w);
    }

    if (env.empty()) cache_bv(t, res);
    return res;
}

AigLit BvTheory::mk_term_eq_encoded(Term* a, Term* b) {
    if (a == b) return AIG_TRUE;
    Sort* rs = a->sort()->real_sort();
    LetEnv empty;
    if (rs->is_bool_sort()) return aig_->mk_iff(encode_bool(a, empty), encode_bool(b, empty));
    if (rs->is_bitvec_sort()) return bb_->bv_eq(encode_bv(a, empty), encode_bv(b, empty));
    if (rs->is_fp_sort() || rs->is_rm_sort()) {
        Term* eq_bool = word_blaster_.word_blast_eq(a, b);
        flush_fp_valid_lemmas();
        struct DepthGuard { uint32_t& d; explicit DepthGuard(uint32_t& x) noexcept : d(x) { ++d; } ~DepthGuard() { --d; } } fg(fp_wb_depth_);
        preencode_closed_dag(eq_bool);
        return encode_bool(eq_bool, empty);
    }
    return mk_opaque_eq(a, b);
}

AigLit BvTheory::mk_term_neq_encoded(Term* a, Term* b) {
    return aig_->mk_not(mk_term_eq_encoded(a, b));
}

Term* BvTheory::get_or_create_select_term(Term* arr_t, Term* idx_t) {
    if (arr_t && arr_t->is_lambda() && arr_t->as_lambda()->variables().size() == 1) {
        auto* lm = arr_t->as_lambda();
        std::unordered_map<TermVariable*, Term*> vmap;
        vmap.emplace(lm->variables()[0], idx_t);
        Term* sub = substitute_term(th_, lm->subterm(), vmap);
        Term* rw = rewriter_.rewrite(sub, subst_map_, term_req_);
        Sort* es = rw->sort()->real_sort();
        LetEnv empty;
        if (es->is_bool_sort()) (void)encode_bool(rw, empty);
        else if (es->is_bitvec_sort()) (void)encode_bv(rw, empty);
        else if (es->is_fp_sort()) encode_fp_term(rw, empty);
        else if (es->is_rm_sort()) encode_rm_term(rw, empty);
        else rw = canonicalize_opaque(rw, empty);
        return rw;
    }
    Sort* ars = arr_t->sort()->real_sort();
    Term* st = th_.term(th_.get_select_fun(ars), arr_t, idx_t);
    Sort* es = st->sort()->real_sort();
    LetEnv empty;
    if (es->is_bool_sort()) (void)encode_bool(st, empty);
    else if (es->is_bitvec_sort()) (void)encode_bv(st, empty);
    else if (es->is_fp_sort()) encode_fp_term(st, empty);
    else if (es->is_rm_sort()) encode_rm_term(st, empty);
    else (void)canonicalize_opaque(st, empty);
    return st;
}

namespace {

// Deterministic non-zero, non-all-ones default for unblasted 0-arity BV symbols (w >= 32)
// so deferred store indices do not spuriously collide with SAT phase-0 / phase-1 defaults.
inline uint64_t unblasted_bv_const_val(const FunctionSymbol* fn, uint32_t w) noexcept {
    if (w < 32) return 0ULL;
    uint64_t h = static_cast<uint64_t>(fn->hash_code()) * 0x9e3779b97f4a7c15ULL;
    h ^= h >> 33;
    h |= 1ULL;
    if (w < 64) {
        uint64_t mask = (1ULL << w) - 1ULL;
        h &= mask;
        if (h == 0ULL || h == mask) h = 3ULL;
    }
    return h;
}

} // namespace

bool BvTheory::refine_model() {
    struct ModelQueryGuard {
        bool& flag;
        explicit ModelQueryGuard(bool& f) noexcept : flag(f) { flag = true; }
        ~ModelQueryGuard() noexcept { flag = false; }
    } mq_guard(in_model_query_);

    bool added = false;
    ++round_val_gen_;
    if (round_val_gen_ == 0) {
        round_val_cache_.clear();
        round_val_gen_ = 1;
    }
    const uint32_t rv_gen = round_val_gen_;
    std::vector<std::vector<AigLit>> pending_emit;

    // Canonical deduplicated theory-lemma emitter (drops tautologies & duplicate clauses).
    // Clauses are buffered and flushed to SAT at the end of refine_model() so the live SAT
    // model can be queried lazily via solver_->val() without snapshotting all max_var_ variables.
    auto emit = [&](const std::vector<AigLit>& lits) -> bool {
        std::vector<AigLit> canon;
        canon.reserve(lits.size());
        for (AigLit l : lits) {
            if (l == AIG_TRUE) return false;
            if (l == AIG_FALSE) continue;
            // Only skip if strictly assigned TRUE in the SAT model (never drop on unassigned/0!).
            if (enc_->value3(l) == 1) return false;
            canon.push_back(l);
        }
        std::sort(canon.begin(), canon.end());
        canon.erase(std::unique(canon.begin(), canon.end()), canon.end());
        for (size_t i = 0; i + 1 < canon.size(); ++i) {
            if (aig_->mk_not(canon[i]) == canon[i + 1]) return false;
        }
        if (!emitted_lemmas_.insert(canon).second) return false;
        pending_emit.push_back(std::move(canon));
        added = true;
        return true;
    };
    auto flush_pending = [&]() {
        if (pending_emit.empty() && deferred_fp_valid_lits_.empty()) return;
        sat_->release_model();
        for (const auto& cl : pending_emit) {
            // Theory lemmas are globally valid tautologies -> permanent (guard = 0)!
            enc_->assert_or(cl, 0);
        }
        pending_emit.clear();
        if (!deferred_fp_valid_lits_.empty()) {
            assert_deferred_fp_valid_lits();
        }
    };

    // 1. Union-find over opaque terms (Array and uninterpreted sorts) from TRUE equality vars
    std::vector<uint32_t> parent(opaque_terms_.size());
    for (uint32_t i = 0; i < parent.size(); ++i) parent[i] = i;
    std::vector<std::vector<std::pair<uint32_t, AigLit>>> eq_adj(opaque_terms_.size());
    auto ensure_op = [&](uint32_t id) {
        if (id >= parent.size()) {
            size_t old_n = parent.size();
            size_t new_n = static_cast<size_t>(id) + 1;
            parent.resize(new_n);
            for (size_t i = old_n; i < new_n; ++i) parent[i] = static_cast<uint32_t>(i);
            eq_adj.resize(new_n);
        }
    };
    auto uf_find = [&](uint32_t x) {
        ensure_op(x);
        while (parent[x] != x) { parent[x] = parent[parent[x]]; x = parent[x]; }
        return x;
    };
    for (const auto& pk : opaque_eq_list_) {
        AigLit el = opaque_eq_cache_.at(pk);
        if (el != AIG_TRUE && !enc_->value(el)) continue;
        uint32_t ia = opaque_id_.at(pk.a);
        uint32_t ib = opaque_id_.at(pk.b);
        uint32_t ra = uf_find(ia), rb = uf_find(ib);
        if (ra != rb) parent[ra] = rb;
        eq_adj[ia].push_back({ib, el});
        eq_adj[ib].push_back({ia, el});
    }
    // Native active opaque ITE edges (no artificial `ite = branch` equality variables needed).
    for (const auto& ie : ite_opaque_apps_) {
        bool cv = enc_->value(ie.cond);
        Term* target = cv ? ie.then_term : ie.else_term;
        AigLit edge_lit = cv ? ie.cond : aig_->mk_not(ie.cond);
        uint32_t ia = opaque_id_.at(ie.ite_term);
        uint32_t ib = opaque_id_.at(target);
        uint32_t ra = uf_find(ia), rb = uf_find(ib);
        if (ra != rb) parent[ra] = rb;
        eq_adj[ia].push_back({ib, edge_lit});
        eq_adj[ib].push_back({ia, edge_lit});
    }
    auto explain_opaque_eq = [&](Term* a, Term* b, std::vector<AigLit>& out_neg_reasons) {
        if (a == b) return;
        uint32_t src = opaque_id_.at(a), dst = opaque_id_.at(b);
        ensure_op(std::max(src, dst));
        const size_t n_op_cur = parent.size();
        std::vector<int32_t> prev_node(n_op_cur, -1);
        std::vector<AigLit> prev_lit(n_op_cur, AIG_NULL);
        std::vector<uint32_t> q{src};
        prev_node[src] = static_cast<int32_t>(src);
        for (size_t qi = 0; qi < q.size(); ++qi) {
            uint32_t u = q[qi];
            if (u == dst) break;
            for (const auto& [v, lit] : eq_adj[u]) {
                if (prev_node[v] != -1) continue;
                prev_node[v] = static_cast<int32_t>(u);
                prev_lit[v] = lit;
                q.push_back(v);
            }
        }
        uint32_t cur = dst;
        while (cur != src && prev_node[cur] != -1) {
            if (prev_lit[cur] != AIG_TRUE && prev_lit[cur] != AIG_NULL) {
                out_neg_reasons.push_back(aig_->mk_not(prev_lit[cur]));
            }
            cur = static_cast<uint32_t>(prev_node[cur]);
        }
    };
    auto opaque_equal = [&](Term* a, Term* b) {
        if (a == b) return true;
        auto ia = opaque_id_.find(a);
        auto ib = opaque_id_.find(b);
        if (ia == opaque_id_.end() || ib == opaque_id_.end()) return false;
        return uf_find(ia->second) == uf_find(ib->second);
    };
    auto get_val_key = [&](Term* p) -> const BvValKey& {
        auto [it, ins] = round_val_cache_.try_emplace(p, 0u, BvValKey{});
        if (!ins && it->second.first == rv_gen) return it->second.second;
        Sort* rs = p->sort()->real_sort();
        auto is_uninterp_const = [](Term* x) noexcept {
            return x->is_application() && x->as_app()->num_params() == 0 &&
                   x->as_app()->function()->is_uninterpreted();
        };
        BvValKey k;
        if (rs->is_bool_sort()) {
            if (p == th_.true_term()) k = BvValKey::make_bool(true);
            else if (p == th_.false_term()) k = BvValKey::make_bool(false);
            else if (auto bit = bool_cache_.find(p); bit != bool_cache_.end()) {
                k = BvValKey::make_bool(enc_->value(bit->second));
            } else if (is_uninterp_const(p)) {
                k = BvValKey::make_bool(false);
            } else {
                LetEnv empty;
                k = BvValKey::make_bool(enc_->value(encode_bool(p, empty)));
            }
        } else if (rs->is_bitvec_sort()) {
            Term* q = bv_merge_.find(p);
            if (!q) q = p;
            if (q->is_constant()) {
                k = BvValKey::make_bv(FastBv::from_bigint(q->as_const()->rational().numerator(), rs->bitvec_width()));
            } else if (auto bit = bv_cache_.find(q); bit != bv_cache_.end()) {
                k = BvValKey::make_bv(bb_->eval_fast_bv(bit->second, *enc_));
            } else if (is_uninterp_const(q)) {
                // Unconstrained 0-arity BV symbol not yet bit-blasted uses a deterministic distinct
                // default (matching eval_uf) so deferred store indices avoid colliding with 0 / ~0.
                uint32_t w = rs->bitvec_width();
                uint64_t dv = unblasted_bv_const_val(q->as_app()->function(), w);
                k = BvValKey::make_bv(FastBv::from_u64(dv, w));
            } else {
                LetEnv empty;
                k = BvValKey::make_bv(bb_->eval_fast_bv(encode_bv(q, empty), *enc_));
            }
        } else if (rs->is_rm_sort()) {
            fp::RoundingMode rm_c;
            if (Theory::is_rm_const(p, &rm_c)) {
                k = BvValKey::make_rm(static_cast<uint64_t>(rm_c));
            } else {
                Term* rv = eval_rm_from_sat(p);
                fp::RoundingMode rm_v = fp::RoundingMode::RNE;
                Theory::is_rm_const(rv, &rm_v);
                k = BvValKey::make_rm(static_cast<uint64_t>(rm_v));
            }
        } else if (rs->is_fp_sort()) {
            uint32_t fw = rs->fp_ieee_bv_width();
            if (p->is_constant()) {
                k = BvValKey::make_fp(FastBv::from_bigint(p->as_const()->as_bigint(), fw));
            } else {
                Term* fv = eval_fp_from_sat(p);
                k = BvValKey::make_fp(FastBv::from_bigint(fv->as_const()->as_bigint(), fw));
            }
        } else {
            k = BvValKey::make_opaque(uf_find(opaque_id_.at(p)));
        }
        it->second.first = rv_gen;
        it->second.second = std::move(k);
        return it->second.second;
    };
    auto term_equal_now = [&](Term* a, Term* b) -> bool {
        if (a == b) return true;
        return get_val_key(a) == get_val_key(b);
    };
    auto add_neq_reason = [&](Term* a, Term* b, std::vector<AigLit>& cl) {
        if (a == b) return;
        if (is_opaque_sort(a->sort())) explain_opaque_eq(a, b, cl);
        else cl.push_back(mk_term_neq_encoded(a, b));
    };

    // 2. Transitivity of opaque equality variables (active ITE edges are already in eq_adj).
    for (const auto& pk : opaque_eq_list_) {
        AigLit el = opaque_eq_cache_.at(pk);
        if (enc_->value(el)) continue;
        if (opaque_equal(pk.a, pk.b)) {
            std::vector<AigLit> cl;
            explain_opaque_eq(pk.a, pk.b, cl);
            cl.push_back(el);
            emit(cl);
        }
    }

    // 4. Tight lemmas-on-demand checks via standalone BvFunSolver & BvArraySolver
    BvRefinementCtx ctx;
    ctx.check_timeout = [this]() { check_timeout(); };
    ctx.emit = emit;
    ctx.opaque_rep = [&](Term* t) { return uf_find(opaque_id_.at(t)); };
    ctx.opaque_equal = opaque_equal;
    ctx.term_equal_now = term_equal_now;
    ctx.val_key = get_val_key;
    ctx.explain_opaque_eq = explain_opaque_eq;
    ctx.add_neq_reason = add_neq_reason;
    ctx.mk_term_eq_encoded = [this](Term* a, Term* b) { return mk_term_eq_encoded(a, b); };
    ctx.mk_term_neq_encoded = [this](Term* a, Term* b) { return mk_term_neq_encoded(a, b); };
    ctx.get_or_create_select_term = [this](Term* a, Term* i) { return get_or_create_select_term(a, i); };
    ctx.opaque_eq_list = [this]() -> const std::vector<TermPairKey>& { return opaque_eq_list_; };
    ctx.opaque_eq_lit = [this](const TermPairKey& pk) { return opaque_eq_cache_.at(pk); };
    ctx.sat_value = [this](AigLit l) { return enc_->value(l); };
    ctx.opaque_terms = [this]() -> const std::vector<Term*>& { return opaque_terms_; };
    ctx.fresh_witness = [this](Sort* s, std::string_view prefix) {
        FunctionSymbol* df = th_.get_or_create_fresh_aux_fun(
            std::string(prefix) + std::to_string(fresh_ctr_++), {}, s);
        return th_.term(df);
    };
    ctx.mk_bv_const = [this](const BigInt& v, uint32_t w) { return mk_bv_const(v, w); };
    ctx.mk_finite_val = [this](uint64_t idx, Sort* s) { return make_nth_finite_val(idx, s); };
    ctx.instantiate_lambda = [this](Term* body, TermVariable* var, Term* idx_t) -> Term* {
        std::unordered_map<TermVariable*, Term*> vmap;
        vmap.emplace(var, idx_t);
        Term* sub = substitute_term(th_, body, vmap);
        Term* rw = rewriter_.rewrite(sub, subst_map_, term_req_);
        Sort* es = rw->sort()->real_sort();
        LetEnv empty;
        if (es->is_bool_sort()) (void)encode_bool(rw, empty);
        else if (es->is_bitvec_sort()) (void)encode_bv(rw, empty);
        else if (es->is_fp_sort()) encode_fp_term(rw, empty);
        else if (es->is_rm_sort()) encode_rm_term(rw, empty);
        else rw = canonicalize_opaque(rw, empty);
        return rw;
    };
    ctx.eval_term = [this](Term* t) { LetEnv empty; return eval_term_rec(t, empty); };
    ctx.mark_added = [&]() { added = true; };

    fun_solver_.check(ctx);
    array_solver_.check(ctx);
    if (added || !deferred_fp_valid_lits_.empty()) {
        flush_pending();
        return true;
    }
    bool lazy_added = refine_lazy_bv_ops(emit);
    bool had_deferred = !deferred_fp_valid_lits_.empty();
    flush_pending();
    return lazy_added || had_deferred;
}

namespace {

bool try_const_bits(const Bits& bits, BigInt& out) {
    for (AigLit l : bits) {
        if (!aig_is_const(l)) return false;
    }
    BigInt v(0);
    for (size_t i = bits.size(); i > 0; --i) {
        v = v << 1;
        if (bits[i - 1] == AIG_TRUE) v += BigInt(1);
    }
    out = std::move(v);
    return true;
}

bool is_exact_pow2(const BigInt& v, uint32_t w, uint32_t& out_k) {
    if (v.is_zero()) return false;
    size_t bl = v.bit_length();
    if (bl == 0 || bl > w) return false;
    uint32_t k = static_cast<uint32_t>(bl - 1);
    if (v == BigInt::pow2(k)) {
        out_k = k;
        return true;
    }
    return false;
}

Bits shl_const_bits(const Bits& a, uint32_t k) {
    size_t w = a.size();
    Bits res(w, AIG_FALSE);
    for (size_t i = k; i < w; ++i) res[i] = a[i - k];
    return res;
}

Bits lshr_const_bits(const Bits& a, uint32_t k) {
    size_t w = a.size();
    Bits res(w, AIG_FALSE);
    for (size_t i = k; i < w; ++i) res[i - k] = a[i];
    return res;
}

Bits low_mask_bits(const Bits& a, uint32_t k) {
    size_t w = a.size();
    Bits res(w, AIG_FALSE);
    size_t lim = std::min<size_t>(k, w);
    for (size_t i = 0; i < lim; ++i) res[i] = a[i];
    return res;
}

BigInt eval_exact_lazy_op(uint8_t op_raw, uint32_t w, const BigInt& va, const BigInt& vb) {
    BigInt mod = BigInt::pow2(w);
    BigInt half = BigInt::pow2(w - 1);
    switch (op_raw) {
        case 0: // MUL
            return BigInt::smt_mod(va * vb, mod);
        case 1: // UDIV
            return vb.is_zero() ? (mod - BigInt(1)) : BigInt::smt_div(va, vb);
        case 2: // UREM
            return vb.is_zero() ? va : BigInt::smt_mod(va, vb);
        case 3: { // SDIV
            bool sa = va >= half, sb = vb >= half;
            BigInt aa = sa ? (mod - va) : va;
            BigInt ab = sb ? (mod - vb) : vb;
            BigInt u = ab.is_zero() ? (mod - BigInt(1)) : BigInt::smt_div(aa, ab);
            return BigInt::smt_mod(sa == sb ? u : (mod - u), mod);
        }
        case 4: { // SREM
            bool sa = va >= half, sb = vb >= half;
            BigInt aa = sa ? (mod - va) : va;
            BigInt ab = sb ? (mod - vb) : vb;
            BigInt u = ab.is_zero() ? aa : BigInt::smt_mod(aa, ab);
            return BigInt::smt_mod(sa ? (mod - u) : u, mod);
        }
        case 5: { // SMOD
            bool sa = va >= half, sb = vb >= half;
            BigInt aa = sa ? (mod - va) : va;
            BigInt ab = sb ? (mod - vb) : vb;
            BigInt u = ab.is_zero() ? aa : BigInt::smt_mod(aa, ab);
            if (u.is_zero()) return BigInt(0);
            if (!sa && !sb) return u;
            if (sa && !sb) return BigInt::smt_mod((mod - u) + vb, mod);
            if (!sa && sb) return BigInt::smt_mod(u + vb, mod);
            return BigInt::smt_mod(mod - u, mod);
        }
        case 6: // UMULO
            return (va * vb >= mod) ? BigInt(1) : BigInt(0);
        default: { // SMULO
            BigInt sa = (va >= half) ? (va - mod) : va;
            BigInt sb = (vb >= half) ? (vb - mod) : vb;
            BigInt prod = sa * sb;
            return (prod >= half || prod < -half) ? BigInt(1) : BigInt(0);
        }
    }
}

} // namespace

Bits BvTheory::encode_lazy_bv_op(LazyBvOp op, uint32_t w, Bits a_bits, Bits b_bits) {
    if ((op == LazyBvOp::MUL || op == LazyBvOp::UMULO || op == LazyBvOp::SMULO) && a_bits > b_bits) {
        std::swap(a_bits, b_bits);
    }

    BigInt ca, cb;
    bool a_is_c = try_const_bits(a_bits, ca);
    bool b_is_c = try_const_bits(b_bits, cb);
    if (a_is_c && b_is_c) {
        uint32_t ow = (op == LazyBvOp::UMULO || op == LazyBvOp::SMULO) ? 1u : w;
        return bb_->bv_const(eval_exact_lazy_op(static_cast<uint8_t>(op), w, ca, cb), ow);
    }

    BigInt mod = BigInt::pow2(w);
    BigInt ones = mod - BigInt(1);
    BigInt half = BigInt::pow2(w - 1);
    uint32_t pk = 0;
    if (op == LazyBvOp::UMULO) {
        if ((a_is_c && (ca.is_zero() || ca.is_one())) ||
            (b_is_c && (cb.is_zero() || cb.is_one()))) {
            return Bits(1, AIG_FALSE);
        }
    } else if (op == LazyBvOp::SMULO) {
        if ((a_is_c && (ca.is_zero() || ca.is_one())) ||
            (b_is_c && (cb.is_zero() || cb.is_one()))) {
            return Bits(1, AIG_FALSE);
        }
        if (a_is_c && ca == ones) return Bits(1, bb_->bv_eq(b_bits, bb_->bv_const(half, w)));
        if (b_is_c && cb == ones) return Bits(1, bb_->bv_eq(a_bits, bb_->bv_const(half, w)));
    } else if (op == LazyBvOp::MUL) {
        if (a_is_c) {
            if (ca.is_zero()) return Bits(w, AIG_FALSE);
            if (ca.is_one()) return b_bits;
            if (ca == ones) return bb_->bv_neg(b_bits);
            if (is_exact_pow2(ca, w, pk)) return shl_const_bits(b_bits, pk);
            if (w <= 128) return bb_->bv_mul(a_bits, b_bits);
        }
        if (b_is_c) {
            if (cb.is_zero()) return Bits(w, AIG_FALSE);
            if (cb.is_one()) return a_bits;
            if (cb == ones) return bb_->bv_neg(a_bits);
            if (is_exact_pow2(cb, w, pk)) return shl_const_bits(a_bits, pk);
            if (w <= 128) return bb_->bv_mul(a_bits, b_bits);
        }
    } else if (op == LazyBvOp::UDIV) {
        if (b_is_c) {
            if (cb.is_zero()) return Bits(w, AIG_TRUE);
            if (cb.is_one()) return a_bits;
            if (is_exact_pow2(cb, w, pk)) return lshr_const_bits(a_bits, pk);
        }
        if (a_is_c && ca.is_zero()) {
            return bb_->bv_ite(bb_->bv_eq(b_bits, Bits(w, AIG_FALSE)),
                               Bits(w, AIG_TRUE), Bits(w, AIG_FALSE));
        }
        if (a_bits == b_bits) {
            return bb_->bv_ite(bb_->bv_eq(a_bits, Bits(w, AIG_FALSE)),
                               Bits(w, AIG_TRUE), bb_->bv_const(BigInt(1), w));
        }
    } else if (op == LazyBvOp::UREM) {
        if (b_is_c) {
            if (cb.is_zero()) return a_bits;
            if (cb.is_one()) return Bits(w, AIG_FALSE);
            if (is_exact_pow2(cb, w, pk)) return low_mask_bits(a_bits, pk);
        }
        if (a_bits == b_bits || (a_is_c && ca.is_zero())) return Bits(w, AIG_FALSE);
    } else if (op == LazyBvOp::SDIV) {
        if (b_is_c) {
            if (cb.is_zero()) {
                return bb_->bv_ite(a_bits.back(), bb_->bv_const(BigInt(1), w), Bits(w, AIG_TRUE));
            }
            if (cb.is_one()) return a_bits;
            if (cb == ones) return bb_->bv_neg(a_bits);
        }
        if (a_bits == b_bits) {
            return bb_->bv_ite(bb_->bv_eq(a_bits, Bits(w, AIG_FALSE)),
                               Bits(w, AIG_TRUE), bb_->bv_const(BigInt(1), w));
        }
    } else { // SREM / SMOD
        if (b_is_c) {
            if (cb.is_zero()) return a_bits;
            if (cb.is_one() || cb == ones) return Bits(w, AIG_FALSE);
        }
        if (a_bits == b_bits || (a_is_c && ca.is_zero())) return Bits(w, AIG_FALSE);
    }

    LazyBvOpKey key{op, w, a_bits, b_bits};
    if (auto it = lazy_bv_op_map_.find(key); it != lazy_bv_op_map_.end()) {
        return lazy_bv_ops_[it->second].out_bits;
    }
    uint32_t ow = (op == LazyBvOp::UMULO || op == LazyBvOp::SMULO) ? 1u : w;
    Bits out_bits = bb_->bv_var(ow);
    size_t idx = lazy_bv_ops_.size();
    lazy_bv_ops_.push_back({op, w, std::move(a_bits), std::move(b_bits), out_bits});
    lazy_bv_op_map_.emplace(std::move(key), idx);
    return out_bits;
}

Bits BvTheory::blast_lazy_bv_op(const LazyBvOpEntry& e) {
    check_timeout();
    // Fold level-0 permanently fixed SAT literals into constants before building wide
    // multiplier/divider circuits (disabled in LRAT mode to keep original clauses self-contained).
    auto fold_fixed = [&](const Bits& bs) -> Bits {
        if (lrat_mode_ || sat_lrat_active_ || !sat_ || !enc_) return bs;
        Bits out = bs;
        for (AigLit& l : out) {
            if (aig_is_const(l)) continue;
            int32_t sl = enc_->encoded_sat_lit(l);
            if (sl == 0) continue;
            int fx = sat_->fixed(sl);
            if (fx > 0) l = AIG_TRUE;
            else if (fx < 0) l = AIG_FALSE;
        }
        return out;
    };
    Bits fa = fold_fixed(e.a_bits);
    Bits fb = fold_fixed(e.b_bits);
    uint32_t w = e.width;

    BigInt ca, cb;
    bool a_is_c = try_const_bits(fa, ca);
    bool b_is_c = try_const_bits(fb, cb);
    if (a_is_c && b_is_c) {
        uint32_t ow = (e.op == LazyBvOp::UMULO || e.op == LazyBvOp::SMULO) ? 1u : w;
        return bb_->bv_const(eval_exact_lazy_op(static_cast<uint8_t>(e.op), w, ca, cb), ow);
    }
    BigInt mod = BigInt::pow2(w);
    BigInt ones = mod - BigInt(1);
    BigInt half = BigInt::pow2(w - 1);
    uint32_t pk = 0;

    if (e.op == LazyBvOp::MUL) {
        if (a_is_c) {
            if (ca.is_zero()) return Bits(w, AIG_FALSE);
            if (ca.is_one()) return fb;
            if (ca == ones) return bb_->bv_neg(fb);
            if (is_exact_pow2(ca, w, pk)) return shl_const_bits(fb, pk);
        }
        if (b_is_c) {
            if (cb.is_zero()) return Bits(w, AIG_FALSE);
            if (cb.is_one()) return fa;
            if (cb == ones) return bb_->bv_neg(fa);
            if (is_exact_pow2(cb, w, pk)) return shl_const_bits(fa, pk);
        }
        if (fa == fb) return bb_->bv_mul_square(fa);
        return bb_->bv_mul(fa, fb);
    }
    if (e.op == LazyBvOp::UMULO) {
        if ((a_is_c && (ca.is_zero() || ca.is_one())) ||
            (b_is_c && (cb.is_zero() || cb.is_one()))) {
            return Bits(1, AIG_FALSE);
        }
        return Bits(1, bb_->bv_umulo(fa, fb));
    }
    if (e.op == LazyBvOp::SMULO) {
        if ((a_is_c && (ca.is_zero() || ca.is_one())) ||
            (b_is_c && (cb.is_zero() || cb.is_one()))) {
            return Bits(1, AIG_FALSE);
        }
        if (a_is_c && ca == ones) return Bits(1, bb_->bv_eq(fb, bb_->bv_const(half, w)));
        if (b_is_c && cb == ones) return Bits(1, bb_->bv_eq(fa, bb_->bv_const(half, w)));
        return Bits(1, bb_->bv_smulo(fa, fb));
    }
    if (e.op == LazyBvOp::UDIV || e.op == LazyBvOp::UREM) {
        if (e.op == LazyBvOp::UDIV) {
            if (b_is_c) {
                if (cb.is_zero()) return Bits(w, AIG_TRUE);
                if (cb.is_one()) return fa;
                if (is_exact_pow2(cb, w, pk)) return lshr_const_bits(fa, pk);
            }
            if (a_is_c && ca.is_zero()) {
                return bb_->bv_ite(bb_->bv_eq(fb, Bits(w, AIG_FALSE)),
                                   Bits(w, AIG_TRUE), Bits(w, AIG_FALSE));
            }
            if (fa == fb) {
                return bb_->bv_ite(bb_->bv_eq(fa, Bits(w, AIG_FALSE)),
                                   Bits(w, AIG_TRUE), bb_->bv_const(BigInt(1), w));
            }
        } else {
            if (b_is_c) {
                if (cb.is_zero()) return fa;
                if (cb.is_one()) return Bits(w, AIG_FALSE);
                if (is_exact_pow2(cb, w, pk)) return low_mask_bits(fa, pk);
            }
            if (fa == fb || (a_is_c && ca.is_zero())) return Bits(w, AIG_FALSE);
        }
        BitsPairKey orig_pk{e.a_bits, e.b_bits};
        auto it = lazy_udiv_rem_bits_.find(orig_pk);
        if (it == lazy_udiv_rem_bits_.end()) {
            BitsPairKey bpk{fa, fb};
            it = lazy_udiv_rem_bits_.find(bpk);
            if (it == lazy_udiv_rem_bits_.end()) {
                Bits q, r;
                bb_->bv_udiv_urem(fa, fb, q, r);
                auto val = std::make_pair(std::move(q), std::move(r));
                if (fa != e.a_bits || fb != e.b_bits) {
                    lazy_udiv_rem_bits_.emplace(std::move(orig_pk), val);
                }
                it = lazy_udiv_rem_bits_.emplace(std::move(bpk), std::move(val)).first;
            }
        }
        return (e.op == LazyBvOp::UDIV) ? it->second.first : it->second.second;
    }
    if (e.op == LazyBvOp::SDIV) {
        if (b_is_c) {
            if (cb.is_zero()) {
                return bb_->bv_ite(fa.back(), bb_->bv_const(BigInt(1), w), Bits(w, AIG_TRUE));
            }
            if (cb.is_one()) return fa;
            if (cb == ones) return bb_->bv_neg(fa);
        }
        if (fa == fb) {
            return bb_->bv_ite(bb_->bv_eq(fa, Bits(w, AIG_FALSE)),
                               Bits(w, AIG_TRUE), bb_->bv_const(BigInt(1), w));
        }
    } else {
        if (b_is_c) {
            if (cb.is_zero()) return fa;
            if (cb.is_one() || cb == ones) return Bits(w, AIG_FALSE);
        }
        if (fa == fb || (a_is_c && ca.is_zero())) return Bits(w, AIG_FALSE);
    }
    BitsPairKey orig_pk{e.a_bits, e.b_bits};
    auto it = lazy_sdiv_rem_bits_.find(orig_pk);
    if (it == lazy_sdiv_rem_bits_.end()) {
        BitsPairKey bpk{fa, fb};
        it = lazy_sdiv_rem_bits_.find(bpk);
        if (it == lazy_sdiv_rem_bits_.end()) {
            AigLit sa = fa.back(), sb = fb.back();
            Bits abs_a = bb_->bv_ite(sa, bb_->bv_neg(fa), fa);
            Bits abs_b = bb_->bv_ite(sb, bb_->bv_neg(fb), fb);
            SignedDivCacheEntry se;
            se.sa = sa;
            se.sb = sb;
            bb_->bv_udiv_urem(abs_a, abs_b, se.uq, se.ur);
            if (fa != e.a_bits || fb != e.b_bits) {
                lazy_sdiv_rem_bits_.emplace(std::move(orig_pk), se);
            }
            it = lazy_sdiv_rem_bits_.emplace(std::move(bpk), std::move(se)).first;
        }
    }
    const SignedDivCacheEntry& se = it->second;
    if (e.op == LazyBvOp::SDIV) {
        return bb_->bv_ite(aig_->mk_iff(se.sa, se.sb), se.uq, bb_->bv_neg(se.uq));
    }
    if (e.op == LazyBvOp::SREM) {
        return bb_->bv_ite(se.sa, bb_->bv_neg(se.ur), se.ur);
    }
    Bits r2 = bb_->bv_ite(se.sa, bb_->bv_neg(se.ur), se.ur);
    Bits zero(w, AIG_FALSE);
    AigLit keep_r2 = aig_->mk_or(aig_->mk_iff(se.sa, se.sb), bb_->bv_eq(se.ur, zero));
    if (keep_r2 == AIG_TRUE) return r2;
    return bb_->bv_ite(keep_r2, r2, bb_->bv_add(r2, fb));
}

bool BvTheory::refine_lazy_bv_ops(const std::function<bool(const std::vector<AigLit>&)>& emit) {
    if (lazy_bv_ops_.empty()) return false;
    struct Violated {
        size_t idx;
        BigInt va;
        BigInt vb;
        BigInt vo;
        BigInt target;
    };
    std::vector<Violated> violated;
    for (size_t i = 0; i < lazy_bv_ops_.size(); ++i) {
        const auto& e = lazy_bv_ops_[i];
        if (e.blasted) continue;
        check_timeout();
        BigInt va = bb_->eval_bits(e.a_bits, *enc_);
        BigInt vb = bb_->eval_bits(e.b_bits, *enc_);
        BigInt vo = bb_->eval_bits(e.out_bits, *enc_);
        BigInt target = eval_exact_lazy_op(static_cast<uint8_t>(e.op), e.width, va, vb);
        if (vo != target) {
            violated.push_back({i, std::move(va), std::move(vb), std::move(vo), std::move(target)});
        }
    }
    if (violated.empty()) return false;

    enum class Tier2Kind : uint8_t { ValueInst, BlastMulSquare, BlastFull };
    struct Tier2Item {
        size_t vpos;
        Tier2Kind kind;
    };
    std::vector<Tier2Item> tier2_buf;
    tier2_buf.reserve(violated.size());

    bool tier1_added = false;
    auto mk_or_all = [&](const std::vector<AigLit>& lits) -> AigLit {
        AigLit acc = AIG_FALSE;
        for (AigLit l : lits) acc = aig_->mk_or(acc, l);
        return acc;
    };

    // Tier 1 (Bitwuzla-style): for each violated op, emit at most ONE violated word-level
    // abstraction lemma in priority order (POW2 -> NEG_POW2 -> MUL3_IC -> MUL4_ODD -> MUL5..19,
    // UDIV1_POW2 -> UDIV2..5 -> UDIV6..36, UREM1_POW2 -> UREM2..6 -> UREM8..15).
    // If no word-level lemma is violated for an op, queue its Tier-2 action (VALUE / MUL_SQUARE /
    // BITBLAST) into tier2_buf, which is flushed in batch only when Tier 1 emits nothing.
    constexpr uint8_t kMaxCheapRounds = 16;
    for (size_t vi = 0; vi < violated.size(); ++vi) {
        const auto& v = violated[vi];
        auto& e = lazy_bv_ops_[v.idx];
        uint32_t w = e.width;
        BigInt mod = BigInt::pow2(w);
        BigInt ones = mod - BigInt(1);
        BigInt half = BigInt::pow2(w - 1);
        Bits zero(w, AIG_FALSE);
        Bits all1(w, AIG_TRUE);
        uint32_t pk = 0;
        bool op_added = false;

        auto emit_op = [&](const std::vector<AigLit>& cl) -> bool {
            if (emit(cl)) {
                tier1_added = true;
                op_added = true;
                return true;
            }
            return false;
        };
        auto try_core_op = [&](unsigned bit, bool cond, auto&& build_clause) -> bool {
            if (op_added || !cond) return false;
            uint32_t mask_bit = 1u << bit;
            if (e.core_lemma_mask & mask_bit) return false;
            e.core_lemma_mask |= mask_bit;
            return emit_op(build_clause());
        };
        auto bv_neg_val = [&](const BigInt& x) -> BigInt {
            return x.is_zero() ? BigInt(0) : (mod - x);
        };
        auto is_exact_neg_pow2 = [&](const BigInt& x, uint32_t& out_k) -> bool {
            if (x.is_zero() || x == half) return false;
            return is_exact_pow2(mod - x, w, out_k);
        };

        if (e.op == LazyBvOp::MUL) {
            // Fast 0-factor guards (O(w))
            try_core_op(0, v.va.is_zero(), [&]() {
                return std::vector<AigLit>{aig_->mk_not(bb_->bv_eq(e.a_bits, zero)), bb_->bv_eq(e.out_bits, zero)};
            });
            try_core_op(1, v.vb.is_zero(), [&]() {
                return std::vector<AigLit>{aig_->mk_not(bb_->bv_eq(e.b_bits, zero)), bb_->bv_eq(e.out_bits, zero)};
            });
            // MUL1_POW2: (a == 2^k) => (out == b << k)  [includes k == 0, i.e., a == 1 => out == b]
            if (!op_added && is_exact_pow2(v.va, w, pk)) {
                emit_op({aig_->mk_not(bb_->bv_eq(e.a_bits, bb_->bv_const(v.va, w))),
                         bb_->bv_eq(e.out_bits, pk == 0 ? e.b_bits : shl_const_bits(e.b_bits, pk))});
            }
            if (!op_added && is_exact_pow2(v.vb, w, pk)) {
                emit_op({aig_->mk_not(bb_->bv_eq(e.b_bits, bb_->bv_const(v.vb, w))),
                         bb_->bv_eq(e.out_bits, pk == 0 ? e.a_bits : shl_const_bits(e.a_bits, pk))});
            }
            // MUL2_NEG_POW2: (a == -2^k) => (out == (-b) << k)  [includes k == 0, i.e., a == ~0 => out == -b]
            if (!op_added && is_exact_neg_pow2(v.va, pk)) {
                Bits nb = bb_->bv_neg(e.b_bits);
                emit_op({aig_->mk_not(bb_->bv_eq(e.a_bits, bb_->bv_const(v.va, w))),
                         bb_->bv_eq(e.out_bits, pk == 0 ? nb : shl_const_bits(nb, pk))});
            }
            if (!op_added && is_exact_neg_pow2(v.vb, pk)) {
                Bits na = bb_->bv_neg(e.a_bits);
                emit_op({aig_->mk_not(bb_->bv_eq(e.b_bits, bb_->bv_const(v.vb, w))),
                         bb_->bv_eq(e.out_bits, pk == 0 ? na : shl_const_bits(na, pk))});
            }
            // MUL3_IC: (= (bvand (bvor (bvneg b) b) out) out)  [both directions]
            try_core_op(2, ((bv_neg_val(v.vb) | v.vb) & v.vo) != v.vo, [&]() {
                return std::vector<AigLit>{
                    bb_->bv_eq(bb_->bv_and(bb_->bv_or(bb_->bv_neg(e.b_bits), e.b_bits), e.out_bits), e.out_bits)};
            });
            if (e.a_bits != e.b_bits) {
                try_core_op(3, ((bv_neg_val(v.va) | v.va) & v.vo) != v.vo, [&]() {
                    return std::vector<AigLit>{
                        bb_->bv_eq(bb_->bv_and(bb_->bv_or(bb_->bv_neg(e.a_bits), e.a_bits), e.out_bits), e.out_bits)};
                });
            }
            // MUL4_ODD: out[0] <=> (a[0] & b[0])
            try_core_op(4, (v.va.is_odd() && v.vb.is_odd()) != v.vo.is_odd(), [&]() {
                return std::vector<AigLit>{aig_->mk_iff(aig_->mk_and(e.a_bits[0], e.b_bits[0]), e.out_bits[0])};
            });
            // MUL5..MUL19 (at most one violated lemma)
            if (!op_added && w >= 3) {
                emit_violated_mul_lemmas(*aig_, *bb_, w, e.a_bits, e.b_bits, e.out_bits,
                                         v.va, v.vb, v.vo, e.word_lemma_mask, emit_op);
            }
        } else if (e.op == LazyBvOp::UDIV) {
            // UDIV1_POW2 / UDIV37: (b == 2^k) => (out == a >> k)
            if (!op_added && is_exact_pow2(v.vb, w, pk)) {
                emit_op({aig_->mk_not(bb_->bv_eq(e.b_bits, bb_->bv_const(v.vb, w))),
                         bb_->bv_eq(e.out_bits, pk == 0 ? e.a_bits : lshr_const_bits(e.a_bits, pk))});
            }
            // UDIV2: (a == b && b != 0) => out == 1
            try_core_op(0, v.va == v.vb && !v.vb.is_zero() && !v.vo.is_one(), [&]() {
                return std::vector<AigLit>{aig_->mk_not(bb_->bv_eq(e.a_bits, e.b_bits)), bb_->bv_eq(e.b_bits, zero),
                                           bb_->bv_eq(e.out_bits, bb_->bv_const(BigInt(1), w))};
            });
            // UDIV3: b == 0 => out == ~0
            try_core_op(1, v.vb.is_zero() && v.vo != ones, [&]() {
                return std::vector<AigLit>{aig_->mk_not(bb_->bv_eq(e.b_bits, zero)), bb_->bv_eq(e.out_bits, all1)};
            });
            // UDIV4: (a == 0 && b != 0) => out == 0
            try_core_op(2, v.va.is_zero() && !v.vb.is_zero() && !v.vo.is_zero(), [&]() {
                return std::vector<AigLit>{aig_->mk_not(bb_->bv_eq(e.a_bits, zero)), bb_->bv_eq(e.b_bits, zero),
                                           bb_->bv_eq(e.out_bits, zero)};
            });
            // UDIV5: b != 0 => out <=u a
            try_core_op(3, !v.vb.is_zero() && v.vo > v.va, [&]() {
                return std::vector<AigLit>{bb_->bv_eq(e.b_bits, zero), bb_->bv_ule(e.out_bits, e.a_bits)};
            });
            // Cheap O(w) monotonicity / boundary lemmas
            try_core_op(4, v.vb > v.va && !v.vo.is_zero(), [&]() {
                return std::vector<AigLit>{aig_->mk_not(bb_->bv_ult(e.a_bits, e.b_bits)), bb_->bv_eq(e.out_bits, zero)};
            });
            try_core_op(5, v.va >= v.vb && v.vo.is_zero(), [&]() {
                return std::vector<AigLit>{bb_->bv_ult(e.a_bits, e.b_bits), aig_->mk_not(bb_->bv_eq(e.out_bits, zero))};
            });
            try_core_op(6, v.vb > BigInt(1) && !v.va.is_zero() && v.vo >= v.va, [&]() {
                return std::vector<AigLit>{bb_->bv_ule(e.b_bits, bb_->bv_const(BigInt(1), w)),
                                           bb_->bv_eq(e.a_bits, zero),
                                           bb_->bv_ult(e.out_bits, e.a_bits)};
            });
            try_core_op(7, v.vb >= half && v.va >= v.vb && !v.vo.is_one(), [&]() {
                return std::vector<AigLit>{aig_->mk_not(e.b_bits.back()),
                                           bb_->bv_ult(e.a_bits, e.b_bits),
                                           bb_->bv_eq(e.out_bits, bb_->bv_const(BigInt(1), w))};
            });
            // For very wide (> 128-bit) dividers, keep O(w) constant-shift sandwich bounds
            if (!op_added && w > 128 && e.cheap_rounds < kMaxCheapRounds && !v.vb.is_zero() && v.va >= v.vb) {
                uint32_t q = static_cast<uint32_t>(v.vb.bit_length());
                if (q >= 2 && v.vo > (v.va >> (q - 1))) {
                    if (emit_op({aig_->mk_not(e.b_bits[q - 1]),
                                 bb_->bv_ule(e.out_bits, lshr_const_bits(e.a_bits, q - 1))})) {
                        ++e.cheap_rounds;
                    }
                }
                if (!op_added && q >= 1 && q < w && v.vo < (v.va >> q)) {
                    std::vector<AigLit> hi_b;
                    for (uint32_t t = q; t < w; ++t) hi_b.push_back(e.b_bits[t]);
                    if (emit_op({bb_->bv_eq(e.b_bits, zero), mk_or_all(hi_b),
                                 bb_->bv_ule(lshr_const_bits(e.a_bits, q), e.out_bits)})) {
                        ++e.cheap_rounds;
                    }
                }
            }
            // UDIV6..UDIV36 (at most one violated lemma)
            if (!op_added && w >= 3) {
                emit_violated_udiv_lemmas(*aig_, *bb_, w, e.a_bits, e.b_bits, e.out_bits,
                                          v.va, v.vb, v.vo, e.word_lemma_mask, emit_op);
            }
        } else if (e.op == LazyBvOp::UREM) {
            // UREM1_POW2: (b == 2^k) => (out == low_mask(a, k))  [k == 0 => out == 0]
            if (!op_added && is_exact_pow2(v.vb, w, pk)) {
                emit_op({aig_->mk_not(bb_->bv_eq(e.b_bits, bb_->bv_const(v.vb, w))),
                         bb_->bv_eq(e.out_bits, pk == 0 ? zero : low_mask_bits(e.a_bits, pk))});
            }
            // UREM2: b != 0 => out <u b
            try_core_op(0, !v.vb.is_zero() && v.vo >= v.vb, [&]() {
                return std::vector<AigLit>{bb_->bv_eq(e.b_bits, zero), bb_->bv_ult(e.out_bits, e.b_bits)};
            });
            // UREM3: a == 0 => out == 0
            try_core_op(1, v.va.is_zero() && !v.vo.is_zero(), [&]() {
                return std::vector<AigLit>{aig_->mk_not(bb_->bv_eq(e.a_bits, zero)), bb_->bv_eq(e.out_bits, zero)};
            });
            // UREM4: b == 0 => out == a
            try_core_op(2, v.vb.is_zero() && v.vo != v.va, [&]() {
                return std::vector<AigLit>{aig_->mk_not(bb_->bv_eq(e.b_bits, zero)), bb_->bv_eq(e.out_bits, e.a_bits)};
            });
            // UREM5: a == b => out == 0
            try_core_op(3, v.va == v.vb && !v.vo.is_zero(), [&]() {
                return std::vector<AigLit>{aig_->mk_not(bb_->bv_eq(e.a_bits, e.b_bits)), bb_->bv_eq(e.out_bits, zero)};
            });
            // UREM6: a <u b => out == a
            try_core_op(4, v.vb > v.va && v.vo != v.va, [&]() {
                return std::vector<AigLit>{aig_->mk_not(bb_->bv_ult(e.a_bits, e.b_bits)), bb_->bv_eq(e.out_bits, e.a_bits)};
            });
            // out <=u a (holds unconditionally including b == 0)
            try_core_op(5, v.vo > v.va, [&]() {
                return std::vector<AigLit>{bb_->bv_ule(e.out_bits, e.a_bits)};
            });
            // UREM8..UREM15 (at most one violated lemma)
            if (!op_added && w >= 3) {
                emit_violated_urem_lemmas(*aig_, *bb_, w, e.a_bits, e.b_bits, e.out_bits,
                                          v.va, v.vb, v.vo, e.word_lemma_mask, emit_op);
            }
        } else if (e.op == LazyBvOp::SDIV) {
            if (e.cheap_rounds < kMaxCheapRounds) {
                if (v.vb.is_zero()) {
                    if (v.va >= half) {
                        emit_op({aig_->mk_not(bb_->bv_eq(e.b_bits, zero)), aig_->mk_not(e.a_bits.back()),
                                 bb_->bv_eq(e.out_bits, bb_->bv_const(BigInt(1), w))});
                    } else {
                        emit_op({aig_->mk_not(bb_->bv_eq(e.b_bits, zero)), e.a_bits.back(),
                                 bb_->bv_eq(e.out_bits, all1)});
                    }
                } else if (v.vb.is_one()) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.b_bits, bb_->bv_const(BigInt(1), w))),
                             bb_->bv_eq(e.out_bits, e.a_bits)});
                } else if (v.vb == ones) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.b_bits, all1)),
                             bb_->bv_eq(e.out_bits, bb_->bv_neg(e.a_bits))});
                } else if (v.va.is_zero()) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.a_bits, zero)), bb_->bv_eq(e.b_bits, zero),
                             bb_->bv_eq(e.out_bits, zero)});
                } else if (v.va == v.vb) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.a_bits, e.b_bits)), bb_->bv_eq(e.b_bits, zero),
                             bb_->bv_eq(e.out_bits, bb_->bv_const(BigInt(1), w))});
                } else if (v.va == BigInt::smt_mod(mod - v.vb, mod) && v.va != half) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.a_bits, bb_->bv_neg(e.b_bits))),
                             bb_->bv_eq(e.b_bits, zero),
                             bb_->bv_eq(e.a_bits, bb_->bv_const(half, w)),
                             bb_->bv_eq(e.out_bits, all1)});
                }
                if (op_added) ++e.cheap_rounds;
            }
        } else if (e.op == LazyBvOp::UMULO) {
            if (e.cheap_rounds < kMaxCheapRounds) {
                AigLit ol = e.out_bits[0];
                if (v.va.is_zero() || v.va.is_one()) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.a_bits, bb_->bv_const(v.va, w))), aig_->mk_not(ol)});
                } else if (v.vb.is_zero() || v.vb.is_one()) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.b_bits, bb_->bv_const(v.vb, w))), aig_->mk_not(ol)});
                } else {
                    uint32_t p = static_cast<uint32_t>(v.va.bit_length());
                    uint32_t q = static_cast<uint32_t>(v.vb.bit_length());
                    if (!v.vo.is_zero() && p + q <= w) {
                        std::vector<AigLit> cl;
                        for (uint32_t t = p; t < w; ++t) cl.push_back(e.a_bits[t]);
                        for (uint32_t t = q; t < w; ++t) cl.push_back(e.b_bits[t]);
                        cl.push_back(aig_->mk_not(ol));
                        emit_op(cl);
                    } else if (v.vo.is_zero() && p >= 1 && q >= 1 && p + q - 2 >= w) {
                        emit_op({aig_->mk_not(e.a_bits[p - 1]), aig_->mk_not(e.b_bits[q - 1]), ol});
                    }
                }
                if (op_added) ++e.cheap_rounds;
            }
        } else if (e.op == LazyBvOp::SMULO) {
            if (e.cheap_rounds < kMaxCheapRounds) {
                AigLit ol = e.out_bits[0];
                if (v.va.is_zero() || v.va.is_one()) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.a_bits, bb_->bv_const(v.va, w))), aig_->mk_not(ol)});
                } else if (v.vb.is_zero() || v.vb.is_one()) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.b_bits, bb_->bv_const(v.vb, w))), aig_->mk_not(ol)});
                } else if (v.va == ones) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.a_bits, all1)),
                             aig_->mk_iff(ol, bb_->bv_eq(e.b_bits, bb_->bv_const(half, w)))});
                } else if (v.vb == ones) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.b_bits, all1)),
                             aig_->mk_iff(ol, bb_->bv_eq(e.a_bits, bb_->bv_const(half, w)))});
                } else {
                    bool sa = v.va >= half, sb = v.vb >= half;
                    BigInt ma = sa ? (mod - v.va) : v.va;
                    BigInt mb = sb ? (mod - v.vb) : v.vb;
                    uint32_t p = static_cast<uint32_t>(ma.bit_length());
                    uint32_t q = static_cast<uint32_t>(mb.bit_length());
                    if (!v.vo.is_zero() && p + q <= w - 2) {
                        std::vector<AigLit> cl;
                        for (uint32_t t = p; t < w; ++t) cl.push_back(sa ? aig_->mk_not(e.a_bits[t]) : e.a_bits[t]);
                        for (uint32_t t = q; t < w; ++t) cl.push_back(sb ? aig_->mk_not(e.b_bits[t]) : e.b_bits[t]);
                        cl.push_back(aig_->mk_not(ol));
                        emit_op(cl);
                    } else if (v.vo.is_zero() && !sa && !sb && p >= 1 && q >= 1 && p + q - 2 >= w - 1) {
                        emit_op({e.a_bits.back(), e.b_bits.back(),
                                 aig_->mk_not(e.a_bits[p - 1]), aig_->mk_not(e.b_bits[q - 1]), ol});
                    }
                }
                if (op_added) ++e.cheap_rounds;
            }
        } else { // SREM / SMOD
            if (e.cheap_rounds < kMaxCheapRounds) {
                if (v.vb.is_zero()) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.b_bits, zero)), bb_->bv_eq(e.out_bits, e.a_bits)});
                } else if (v.vb.is_one()) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.b_bits, bb_->bv_const(BigInt(1), w))),
                             bb_->bv_eq(e.out_bits, zero)});
                } else if (v.vb == ones) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.b_bits, all1)), bb_->bv_eq(e.out_bits, zero)});
                } else if (v.va.is_zero()) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.a_bits, zero)), bb_->bv_eq(e.out_bits, zero)});
                } else if (v.va == v.vb) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.a_bits, e.b_bits)), bb_->bv_eq(e.out_bits, zero)});
                } else if (v.va == BigInt::smt_mod(mod - v.vb, mod)) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.a_bits, bb_->bv_neg(e.b_bits))),
                             bb_->bv_eq(e.out_bits, zero)});
                } else if (e.op == LazyBvOp::SREM) {
                    if (v.va < half && v.vo > v.va) {
                        emit_op({e.a_bits.back(), bb_->bv_ule(e.out_bits, e.a_bits)});
                    } else if (v.va >= half && (v.vo < half ? !v.vo.is_zero() : v.vo < v.va)) {
                        bool a1 = emit_op({aig_->mk_not(e.a_bits.back()), bb_->bv_sle(e.a_bits, e.out_bits)});
                        bool a2 = emit_op({aig_->mk_not(e.a_bits.back()), bb_->bv_sle(e.out_bits, zero)});
                        op_added = a1 || a2;
                    }
                } else if (e.op == LazyBvOp::SMOD) {
                    BigInt sa = (v.va >= half) ? (v.va - mod) : v.va;
                    BigInt sb = (v.vb >= half) ? (v.vb - mod) : v.vb;
                    BigInt so = (v.vo >= half) ? (v.vo - mod) : v.vo;
                    if (sa.is_negative() && so < sa) {
                        emit_op({aig_->mk_not(e.a_bits.back()), bb_->bv_sle(e.a_bits, e.out_bits)});
                    }
                    if (!op_added && !sb.is_zero() && !sb.is_negative()) {
                        if (so.is_negative() || so >= sb) {
                            bool a1 = emit_op({bb_->bv_eq(e.b_bits, zero), e.b_bits.back(), bb_->bv_sle(zero, e.out_bits)});
                            bool a2 = emit_op({bb_->bv_eq(e.b_bits, zero), e.b_bits.back(), bb_->bv_slt(e.out_bits, e.b_bits)});
                            op_added = a1 || a2;
                        }
                        if (!op_added && !sa.is_negative() && so > sa) {
                            emit_op({bb_->bv_eq(e.b_bits, zero), e.b_bits.back(), e.a_bits.back(),
                                     bb_->bv_ule(e.out_bits, e.a_bits)});
                        }
                    } else if (!op_added && sb.is_negative() && (so <= sb || so > BigInt(0))) {
                        bool a1 = emit_op({aig_->mk_not(e.b_bits.back()), bb_->bv_slt(e.b_bits, e.out_bits)});
                        bool a2 = emit_op({aig_->mk_not(e.b_bits.back()), bb_->bv_sle(e.out_bits, zero)});
                        op_added = a1 || a2;
                    }
                }
                if (op_added) ++e.cheap_rounds;
            }
        }

        // If no Tier-1 word-level lemma was violated for this op, queue its Tier-2 fallback.
        if (!op_added) {
            uint32_t val_limit = std::min<uint32_t>(256u, std::max<uint32_t>(1u, e.width / 8u));
            if (e.val_inst_cnt < val_limit) {
                tier2_buf.push_back({vi, Tier2Kind::ValueInst});
            } else if (e.op == LazyBvOp::MUL && !e.sq_blasted && e.a_bits != e.b_bits &&
                       e.val_inst_sq_cnt > 0 && e.val_inst_sq_cnt >= e.val_inst_cnt && v.va == v.vb) {
                tier2_buf.push_back({vi, Tier2Kind::BlastMulSquare});
            } else {
                tier2_buf.push_back({vi, Tier2Kind::BlastFull});
            }
        }
    }

    if (tier1_added) return true;

    // Tier 1.5: pure UF congruence across unblasted entries sharing (op, width).
    // Runs after Tier-1 word lemmas converge so trivial (0,0)/(1,1) assignments do not spam
    // quadratic congruence clauses while pure congruence UNSAT formulas close without blasting.
    {
        struct OpValKey {
            uint8_t op;
            uint32_t width;
            std::string va;
            std::string vb;
            bool operator==(const OpValKey& o) const noexcept {
                return op == o.op && width == o.width && va == o.va && vb == o.vb;
            }
        };
        struct OpValKeyHash {
            size_t operator()(const OpValKey& k) const noexcept {
                size_t h = std::hash<std::string>{}(k.va);
                h ^= std::hash<std::string>{}(k.vb) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
                h ^= (static_cast<size_t>(k.op) << 32) ^ k.width;
                return h;
            }
        };
        bool cong_added = false;
        std::unordered_map<OpValKey, std::vector<std::pair<size_t, BigInt>>, OpValKeyHash> groups;
        for (size_t i = 0; i < lazy_bv_ops_.size(); ++i) {
            const auto& e = lazy_bv_ops_[i];
            if (e.blasted) continue;
            BigInt va = bb_->eval_bits(e.a_bits, *enc_);
            BigInt vb = bb_->eval_bits(e.b_bits, *enc_);
            BigInt vo = bb_->eval_bits(e.out_bits, *enc_);
            OpValKey gk{static_cast<uint8_t>(e.op), e.width, va.to_string(16), vb.to_string(16)};
            auto& bucket = groups[gk];
            for (const auto& [pi, pvo] : bucket) {
                if (pvo != vo) {
                    const auto& pe = lazy_bv_ops_[pi];
                    std::vector<AigLit> cl;
                    if (pe.a_bits != e.a_bits) cl.push_back(aig_->mk_not(bb_->bv_eq(pe.a_bits, e.a_bits)));
                    if (pe.b_bits != e.b_bits) cl.push_back(aig_->mk_not(bb_->bv_eq(pe.b_bits, e.b_bits)));
                    cl.push_back(bb_->bv_eq(pe.out_bits, e.out_bits));
                    if (emit(cl)) cong_added = true;
                }
            }
            bucket.emplace_back(i, std::move(vo));
        }
        if (cong_added) return true;
    }

    // Tier 2 (batched flush): emit all VALUE & MUL_SQUARE lemmas while the SAT model is live,
    // then release the model once and batch-blast all violated BlastFull ops with width <= 128
    // (or a single narrowest op when only ultra-wide > 128-bit ops remain).
    bool tier2_added = false;
    std::vector<size_t> narrow_blasts;
    std::vector<size_t> wide_blasts;
    for (const auto& item : tier2_buf) {
        const auto& v = violated[item.vpos];
        auto& e = lazy_bv_ops_[v.idx];
        if (item.kind == Tier2Kind::ValueInst) {
            uint32_t ow = static_cast<uint32_t>(e.out_bits.size());
            if (emit({aig_->mk_not(bb_->bv_eq(e.a_bits, bb_->bv_const(v.va, e.width))),
                      aig_->mk_not(bb_->bv_eq(e.b_bits, bb_->bv_const(v.vb, e.width))),
                      bb_->bv_eq(e.out_bits, bb_->bv_const(v.target, ow))})) {
                ++e.val_inst_cnt;
                if (e.op == LazyBvOp::MUL && v.va == v.vb) {
                    ++e.val_inst_sq_cnt;
                }
                tier2_added = true;
            } else {
                // Defensive fallback: never leave a violated op unrefined if emit skipped.
                if (e.width <= 128) narrow_blasts.push_back(item.vpos);
                else wide_blasts.push_back(item.vpos);
            }
        } else if (item.kind == Tier2Kind::BlastMulSquare) {
            Bits sq_bits = bb_->bv_mul_square(e.a_bits);
            e.sq_blasted = true;
            if (emit({aig_->mk_not(bb_->bv_eq(e.a_bits, e.b_bits)),
                      bb_->bv_eq(e.out_bits, sq_bits)})) {
                tier2_added = true;
            } else {
                // Square lemma already emitted or satisfied; fall back to full blast.
                if (e.width <= 128) narrow_blasts.push_back(item.vpos);
                else wide_blasts.push_back(item.vpos);
            }
        } else {
            if (e.width <= 128) narrow_blasts.push_back(item.vpos);
            else wide_blasts.push_back(item.vpos);
        }
    }

    if (!narrow_blasts.empty()) {
        sat_->release_model();
        for (size_t vp : narrow_blasts) {
            auto& e = lazy_bv_ops_[violated[vp].idx];
            if (e.blasted) continue;
            Bits exact_bits = blast_lazy_bv_op(e);
            AigLit eq_lit = bb_->bv_eq(e.out_bits, exact_bits);
            enc_->assert_aig(eq_lit, 0);
            e.blasted = true;
            tier2_added = true;
        }
    } else if (!tier2_added && !wide_blasts.empty()) {
        size_t best_vp = wide_blasts[0];
        for (size_t i = 1; i < wide_blasts.size(); ++i) {
            const auto& ea = lazy_bv_ops_[violated[best_vp].idx];
            const auto& eb = lazy_bv_ops_[violated[wide_blasts[i]].idx];
            bool a_mul = (ea.op == LazyBvOp::MUL);
            bool b_mul = (eb.op == LazyBvOp::MUL);
            if ((b_mul && !a_mul) || (a_mul == b_mul && eb.width < ea.width)) {
                best_vp = wide_blasts[i];
            }
        }
        auto& e = lazy_bv_ops_[violated[best_vp].idx];
        sat_->release_model();
        Bits exact_bits = blast_lazy_bv_op(e);
        AigLit eq_lit = bb_->bv_eq(e.out_bits, exact_bits);
        enc_->assert_aig(eq_lit, 0);
        e.blasted = true;
        tier2_added = true;
    }

    return tier2_added;
}

namespace {
bool values_equal_ext(Term* a, Term* b);
Term* canonicalize_array_store(Theory& th, FunctionSymbol* sto_f, Term* base_val, Term* idx_val, Term* val_val);
}

void BvTheory::build_model_tables() {
    LetEnv empty;
    model_opaque_vals_.clear();
    model_sls_vals_.clear();
    eval_memo_.clear();
    sls_active_ = false;
    model_uf_tables_.clear();
    model_arr_entries_.clear();
    model_arr_defaults_.clear();
    model_sort_defaults_.clear();
    model_u_ctr_ = 0;

    size_t n_op = opaque_terms_.size();
    std::vector<uint32_t> parent(n_op);
    for (uint32_t i = 0; i < n_op; ++i) parent[i] = i;
    auto uf_find = [&](uint32_t x) {
        while (parent[x] != x) { parent[x] = parent[parent[x]]; x = parent[x]; }
        return x;
    };
    for (const auto& pk : opaque_eq_list_) {
        AigLit el = opaque_eq_cache_.at(pk);
        if (el == AIG_TRUE || enc_->value(el)) {
            uint32_t ra = uf_find(opaque_id_.at(pk.a));
            uint32_t rb = uf_find(opaque_id_.at(pk.b));
            if (ra != rb) parent[ra] = rb;
        }
    }
    // Also merge opaque ITEs with their active branch in the model's union-find so
    // exact/const array propagation and model tables remain consistent when array ITEs
    // omit redundant `ite = branch` clauses from the SAT encoding.
    for (const auto& ie : ite_opaque_apps_) {
        bool cv = enc_->value(ie.cond);
        Term* target = cv ? ie.then_term : ie.else_term;
        auto ia = opaque_id_.find(ie.ite_term);
        auto ib = opaque_id_.find(target);
        if (ia != opaque_id_.end() && ib != opaque_id_.end()) {
            uint32_t ra = uf_find(ia->second);
            uint32_t rb = uf_find(ib->second);
            if (ra != rb) parent[ra] = rb;
        }
    }
    // Group opaque array terms, consts, and selects by array nesting depth so inner arrays
    // (and non-array opaque values at depth 0) are fully built in model_opaque_vals_ before
    // any outer array's default value, index, or selected value is evaluated.
    auto sort_arr_depth = [](auto& self, Sort* s) -> uint32_t {
        Sort* rs = s->real_sort();
        if (!rs->is_array_sort()) return 0;
        uint32_t di = self(self, rs->args()[0]);
        uint32_t de = self(self, rs->args()[1]);
        return 1u + (di > de ? di : de);
    };
    uint32_t max_arr_depth = 0;
    std::unordered_map<uint32_t, std::vector<uint32_t>> arr_terms_by_depth;
    for (uint32_t i = 0; i < n_op; ++i) {
        Term* t = opaque_terms_[i];
        Sort* rs = t->sort()->real_sort();
        if (!rs->is_array_sort()) continue;
        uint32_t d = sort_arr_depth(sort_arr_depth, rs);
        if (d > max_arr_depth) max_arr_depth = d;
        arr_terms_by_depth[d].push_back(i);
    }
    std::unordered_map<uint32_t, std::vector<size_t>> consts_by_depth;
    for (size_t ci = 0; ci < array_solver_.consts().size(); ++ci) {
        uint32_t d = sort_arr_depth(sort_arr_depth, array_solver_.consts()[ci].const_term->sort());
        if (d > max_arr_depth) max_arr_depth = d;
        consts_by_depth[d].push_back(ci);
    }
    std::unordered_map<uint32_t, std::vector<size_t>> lambdas_by_depth;
    for (size_t li = 0; li < array_solver_.lambdas().size(); ++li) {
        uint32_t d = sort_arr_depth(sort_arr_depth, array_solver_.lambdas()[li].lam_term->sort());
        if (d > max_arr_depth) max_arr_depth = d;
        lambdas_by_depth[d].push_back(li);
    }
    std::unordered_map<uint32_t, std::vector<size_t>> stores_by_depth;
    for (size_t ti = 0; ti < array_solver_.stores().size(); ++ti) {
        uint32_t d = sort_arr_depth(sort_arr_depth, array_solver_.stores()[ti].store_term->sort());
        if (d > max_arr_depth) max_arr_depth = d;
        stores_by_depth[d].push_back(ti);
    }
    std::unordered_map<uint32_t, std::vector<size_t>> selects_by_depth;
    for (size_t si = 0; si < array_solver_.selects().size(); ++si) {
        uint32_t d = sort_arr_depth(sort_arr_depth, array_solver_.selects()[si].arr_term->sort());
        if (d > max_arr_depth) max_arr_depth = d;
        selects_by_depth[d].push_back(si);
    }
    std::unordered_map<uint32_t, std::vector<size_t>> prop_reads_by_depth;
    for (size_t ri = 0; ri < array_solver_.last_model_reads().size(); ++ri) {
        uint32_t d = sort_arr_depth(sort_arr_depth, array_solver_.last_model_reads()[ri].arr_term->sort());
        if (d > max_arr_depth) max_arr_depth = d;
        prop_reads_by_depth[d].push_back(ri);
    }

    // Depth 0: non-array opaque equivalence classes
    std::unordered_map<uint32_t, Term*> rep_u;
    for (uint32_t i = 0; i < n_op; ++i) {
        Term* t = opaque_terms_[i];
        if (t->sort()->real_sort()->is_array_sort()) continue;
        uint32_t r = uf_find(i);
        if (!rep_u.count(r)) {
            FunctionSymbol* uf = th_.get_or_create_fresh_aux_fun("@bvval_" + std::to_string(model_u_ctr_++), {}, t->sort());
            rep_u[r] = th_.term(uf);
        }
        model_opaque_vals_[t] = rep_u[r];
    }

    // Depths 1..max_arr_depth: build array models strictly bottom-up
    std::unordered_map<uint32_t, Term*> rep_def;
    std::unordered_map<uint32_t, Term*> rep_exact;
    std::unordered_map<uint32_t, std::vector<std::pair<Term*, Term*>>> arr_cls_entries;
    for (uint32_t d = 1; d <= max_arr_depth; ++d) {
        if (auto sit = selects_by_depth.find(d); sit != selects_by_depth.end()) {
            for (size_t si : sit->second) {
                const auto& se = array_solver_.selects()[si];
                uint32_t r = uf_find(opaque_id_.at(se.arr_term));
                arr_cls_entries[r].emplace_back(eval_term_rec(se.idx_term, empty),
                                                eval_term_rec(se.sel_term, empty));
            }
        }
        if (auto rit = prop_reads_by_depth.find(d); rit != prop_reads_by_depth.end()) {
            for (size_t ri : rit->second) {
                const auto& mr = array_solver_.last_model_reads()[ri];
                auto idit = opaque_id_.find(mr.arr_term);
                if (idit == opaque_id_.end()) continue;
                uint32_t r = uf_find(idit->second);
                arr_cls_entries[r].emplace_back(eval_term_rec(mr.idx_term, empty),
                                                eval_term_rec(mr.elem_term, empty));
            }
        }
        std::vector<uint32_t> exact_q;
        if (auto cit = consts_by_depth.find(d); cit != consts_by_depth.end()) {
            for (size_t ci : cit->second) {
                const auto& ce = array_solver_.consts()[ci];
                auto id_it = opaque_id_.find(ce.const_term);
                if (id_it == opaque_id_.end()) continue;
                uint32_t r = uf_find(id_it->second);
                Term* dv = eval_term_rec(ce.val_term, empty);
                rep_def[r] = dv;
                Sort* rs = ce.const_term->sort()->real_sort();
                Term* c_arr = th_.term(th_.get_const_array_fun(rs), dv);
                if (rep_exact.emplace(r, c_arr).second) {
                    exact_q.push_back(r);
                }
            }
        }
        if (auto lit = lambdas_by_depth.find(d); lit != lambdas_by_depth.end()) {
            for (size_t li : lit->second) {
                const auto& le = array_solver_.lambdas()[li];
                auto id_it = opaque_id_.find(le.lam_term);
                if (id_it == opaque_id_.end()) continue;
                uint32_t r = uf_find(id_it->second);
                Sort* rs = le.lam_term->sort()->real_sort();
                if (!rep_def.count(r)) rep_def[r] = default_value(rs->args()[1]);
                Term* lv = eval_term_rec(le.lam_term, empty);
                if (rep_exact.emplace(r, lv).second) {
                    exact_q.push_back(r);
                }
            }
        }
        // Propagate exact array values from const classes bidirectionally across store edges
        // (O(N) BFS):
        //   - forward (base -> store): preserves const default for store-over-const chains
        //   - backward (store -> base): preserves const default for `(= (const d) (store a i v))`
        //     while honoring any sampled select on `a` at overwritten index `i`.
        if (!exact_q.empty()) {
            if (auto st_it = stores_by_depth.find(d); st_it != stores_by_depth.end()) {
                std::unordered_map<uint32_t, std::vector<size_t>> stores_by_base_rep;
                std::unordered_map<uint32_t, std::vector<size_t>> stores_by_store_rep;
                for (size_t ti : st_it->second) {
                    const auto& st = array_solver_.stores()[ti];
                    auto bid = opaque_id_.find(st.base_term);
                    auto sid = opaque_id_.find(st.store_term);
                    if (bid == opaque_id_.end() || sid == opaque_id_.end()) continue;
                    stores_by_base_rep[uf_find(bid->second)].push_back(ti);
                    stores_by_store_rep[uf_find(sid->second)].push_back(ti);
                }
                for (size_t qi = 0; qi < exact_q.size(); ++qi) {
                    uint32_t r_cur = exact_q[qi];
                    Term* cur_v = rep_exact.at(r_cur);
                    Term* cur_def = rep_def.at(r_cur);
                    if (auto out_it = stores_by_base_rep.find(r_cur); out_it != stores_by_base_rep.end()) {
                        for (size_t ti : out_it->second) {
                            const auto& st = array_solver_.stores()[ti];
                            uint32_t r_s = uf_find(opaque_id_.at(st.store_term));
                            if (rep_exact.count(r_s)) continue;
                            Term* iv = eval_term_rec(st.idx_term, empty);
                            Term* ev = eval_term_rec(st.val_term, empty);
                            Sort* rs = st.store_term->sort()->real_sort();
                            Term* next_v = values_equal_ext(eval_array_select(cur_v, iv), ev)
                                ? cur_v
                                : canonicalize_array_store(th_, th_.get_store_fun(rs), cur_v, iv, ev);
                            rep_exact.emplace(r_s, next_v);
                            rep_def.emplace(r_s, cur_def);
                            exact_q.push_back(r_s);
                        }
                    }
                    if (auto in_it = stores_by_store_rep.find(r_cur); in_it != stores_by_store_rep.end()) {
                        for (size_t ti : in_it->second) {
                            const auto& st = array_solver_.stores()[ti];
                            uint32_t r_b = uf_find(opaque_id_.at(st.base_term));
                            if (rep_exact.count(r_b)) continue;
                            Term* iv = eval_term_rec(st.idx_term, empty);
                            Term* next_v = cur_v;
                            if (auto ent_it = arr_cls_entries.find(r_b); ent_it != arr_cls_entries.end()) {
                                Sort* rs = st.base_term->sort()->real_sort();
                                for (const auto& [jv, fv] : ent_it->second) {
                                    if (values_equal_ext(jv, iv)) {
                                        if (!values_equal_ext(eval_array_select(next_v, iv), fv)) {
                                            next_v = canonicalize_array_store(th_, th_.get_store_fun(rs), next_v, iv, fv);
                                        }
                                        break;
                                    }
                                }
                            }
                            rep_exact.emplace(r_b, next_v);
                            rep_def.emplace(r_b, cur_def);
                            exact_q.push_back(r_b);
                        }
                    }
                }
            }
        }
        auto tit = arr_terms_by_depth.find(d);
        if (tit == arr_terms_by_depth.end()) continue;
        // First build initial array term per equivalence class `r` at depth d.
        std::unordered_map<uint32_t, Sort*> cls_sort;
        std::unordered_map<uint32_t, Term*> cls_val;
        std::vector<uint32_t> cls_order;
        std::unordered_set<uint32_t> cls_seen;
        for (uint32_t i : tit->second) {
            Term* t = opaque_terms_[i];
            uint32_t r = uf_find(i);
            Sort* rs = t->sort()->real_sort();
            Sort* es = rs->args()[1];
            Term* def = rep_def.count(r) ? rep_def[r] : default_value(es);
            model_arr_defaults_[t] = def;
            auto ent_it = arr_cls_entries.find(r);
            if (ent_it != arr_cls_entries.end()) {
                model_arr_entries_[t] = ent_it->second;
            }
            if (!cls_seen.insert(r).second) continue;
            cls_order.push_back(r);
            cls_sort[r] = rs;
            if (auto ex_it = rep_exact.find(r); ex_it != rep_exact.end()) {
                cls_val[r] = ex_it->second;
                continue;
            }
            Term* arr_v = th_.term(th_.get_const_array_fun(rs), def);
            FunctionSymbol* sto_f = th_.get_store_fun(rs);
            if (ent_it != arr_cls_entries.end()) {
                std::vector<std::pair<Term*, Term*>> kept;
                if (!rs->args()[0]->real_sort()->is_array_sort()) {
                    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_idx;
                    for (const auto& [iv, ev] : ent_it->second) {
                        if (values_equal_ext(ev, def) || !seen_idx.insert(iv).second) continue;
                        kept.emplace_back(iv, ev);
                    }
                } else {
                    for (const auto& [iv, ev] : ent_it->second) {
                        if (values_equal_ext(ev, def)) continue;
                        bool dup = false;
                        for (const auto& [prev, _] : kept) {
                            if (values_equal_ext(prev, iv)) { dup = true; break; }
                        }
                        if (dup) continue;
                        kept.emplace_back(iv, ev);
                    }
                }
                std::sort(kept.begin(), kept.end(), [](const auto& a, const auto& b) {
                    return a.first->id() < b.first->id();
                });
                for (const auto& [k, v] : kept) {
                    arr_v = th_.term(sto_f, std::array<Term*, 3>{arr_v, k, v});
                }
            }
            cls_val[r] = arr_v;
        }

        // Disambiguate colliding non-exact array equivalence classes of the same sort
        // so distinct opaque classes passed to UFs/outer arrays do not collapse onto
        // default `(const 0)`. Exact (const-rooted) classes are fixed first; each
        // non-exact store-connected component is bumped together at a fresh index `k`
        // outside all selects/stores in that component, preserving every array equation.
        auto make_nth_val = [&](auto& self, Sort* s, uint64_t idx) -> Term* {
            Sort* rs = s->real_sort();
            if (rs->is_bool_sort() || rs->is_rm_sort() || rs->is_bitvec_sort() || rs->is_fp_sort()) {
                return make_nth_finite_val(idx, rs);
            }
            if (rs->is_array_sort()) {
                Term* ev = self(self, rs->args()[1], idx);
                return ev ? th_.term(th_.get_const_array_fun(rs), ev) : nullptr;
            }
            return nullptr;
        };
        std::unordered_map<Sort*, std::vector<Term*>> used_vals_by_sort;
        std::unordered_map<Sort*, std::unordered_set<Term*, TermPtrHash, TermPtrEq>> used_ptr_by_sort;
        auto collides_with_used = [&](Sort* rs, Term* cand) -> bool {
            if (used_ptr_by_sort[rs].count(cand)) return true;
            const auto& uv = used_vals_by_sort[rs];
            if (uv.size() <= 64) {
                for (Term* prev : uv) {
                    if (values_equal_ext(prev, cand)) return true;
                }
            }
            return false;
        };
        auto record_used = [&](Sort* rs, Term* v) {
            if (used_ptr_by_sort[rs].insert(v).second) {
                used_vals_by_sort[rs].push_back(v);
            }
        };
        for (uint32_t r : cls_order) {
            if (rep_exact.count(r)) {
                record_used(cls_sort[r], cls_val[r]);
            }
        }
        std::unordered_map<uint32_t, uint32_t> comp_parent;
        for (uint32_t r : cls_order) {
            if (!rep_exact.count(r)) comp_parent[r] = r;
        }
        auto comp_find = [&](uint32_t x) {
            while (comp_parent[x] != x) { comp_parent[x] = comp_parent[comp_parent[x]]; x = comp_parent[x]; }
            return x;
        };
        std::vector<std::pair<uint32_t, Term*>> comp_store_idxs;
        if (auto st_it = stores_by_depth.find(d); st_it != stores_by_depth.end()) {
            for (size_t ti : st_it->second) {
                const auto& st = array_solver_.stores()[ti];
                auto bid = opaque_id_.find(st.base_term);
                auto sid = opaque_id_.find(st.store_term);
                if (bid == opaque_id_.end() || sid == opaque_id_.end()) continue;
                uint32_t rb = uf_find(bid->second);
                uint32_t rs_id = uf_find(sid->second);
                if (comp_parent.count(rb) && comp_parent.count(rs_id)) {
                    uint32_t cb = comp_find(rb);
                    uint32_t cs = comp_find(rs_id);
                    if (cb != cs) comp_parent[cb] = cs;
                    comp_store_idxs.emplace_back(rb, eval_term_rec(st.idx_term, empty));
                }
            }
        }
        std::unordered_map<uint32_t, std::vector<uint32_t>> comps;
        std::vector<uint32_t> comp_order;
        for (uint32_t r : cls_order) {
            if (rep_exact.count(r)) continue;
            uint32_t cid = comp_find(r);
            if (!comps.count(cid)) comp_order.push_back(cid);
            comps[cid].push_back(r);
        }
        std::unordered_map<uint32_t, std::vector<Term*>> store_idxs_by_comp;
        for (const auto& [rb, iv] : comp_store_idxs) {
            store_idxs_by_comp[comp_find(rb)].push_back(iv);
        }
        for (uint32_t cid : comp_order) {
            const auto& members = comps[cid];
            if (members.empty()) continue;
            Sort* rs = cls_sort[members[0]];
            bool any_collide = false;
            for (uint32_t r : members) {
                if (collides_with_used(rs, cls_val[r])) { any_collide = true; break; }
            }
            if (any_collide && used_vals_by_sort[rs].size() < 256) {
                std::vector<Term*> blocked;
                for (uint32_t r : members) {
                    if (auto ent_it = arr_cls_entries.find(r); ent_it != arr_cls_entries.end()) {
                        for (const auto& [iv, _] : ent_it->second) blocked.push_back(iv);
                    }
                }
                if (auto sit = store_idxs_by_comp.find(cid); sit != store_idxs_by_comp.end()) {
                    for (Term* iv : sit->second) blocked.push_back(iv);
                }
                auto is_blocked = [&](Term* k) {
                    for (Term* b : blocked) {
                        if (values_equal_ext(b, k)) return true;
                    }
                    return false;
                };
                Sort* idx_s = rs->args()[0]->real_sort();
                Sort* elem_s = rs->args()[1]->real_sort();
                FunctionSymbol* sto_f = th_.get_store_fun(rs);
                bool bumped = false;
                for (uint64_t k_i = 0; k_i < 128 && !bumped; ++k_i) {
                    Term* k = make_nth_val(make_nth_val, idx_s, k_i);
                    if (!k) break;
                    if (is_blocked(k)) continue;
                    for (uint64_t v_i = 0; v_i < 16 && !bumped; ++v_i) {
                        Term* va = make_nth_val(make_nth_val, elem_s, v_i);
                        if (!va) break;
                        bool ok = true;
                        for (uint32_t r : members) {
                            if (values_equal_ext(eval_array_select(cls_val[r], k), va)) { ok = false; break; }
                            Term* cand = canonicalize_array_store(th_, sto_f, cls_val[r], k, va);
                            if (collides_with_used(rs, cand)) { ok = false; break; }
                        }
                        if (!ok) continue;
                        for (uint32_t r : members) {
                            cls_val[r] = canonicalize_array_store(th_, sto_f, cls_val[r], k, va);
                        }
                        bumped = true;
                    }
                }
            }
            for (uint32_t r : members) {
                record_used(rs, cls_val[r]);
            }
        }
        for (uint32_t i : tit->second) {
            model_opaque_vals_[opaque_terms_[i]] = cls_val[uf_find(i)];
        }
    }
    fun_solver_.build_model_tables(
        [&](Term* p) { return eval_term_rec(p, empty); },
        [&](Term* t) -> Term* {
            Sort* rs = t->sort()->real_sort();
            if (rs->is_bool_sort()) return enc_->value(encode_bool(t, empty)) ? th_.true_term() : th_.false_term();
            if (rs->is_bitvec_sort()) return mk_bv_const(bb_->eval_fast_bv(encode_bv(t, empty), *enc_).to_bigint(), rs->bitvec_width());
            if (rs->is_fp_sort()) return eval_fp_from_sat(t);
            if (rs->is_rm_sort()) return eval_rm_from_sat(t);
            return model_opaque_vals_[t];
        },
        model_uf_tables_);
    eval_memo_.clear();
}

bool BvTheory::resolve_model_collisions() {
    bool added = false;
    auto emit_perm = [&](const std::vector<AigLit>& lits) {
        std::vector<AigLit> canon;
        canon.reserve(lits.size());
        for (AigLit l : lits) {
            if (l == AIG_TRUE) return;
            if (l == AIG_FALSE) continue;
            if (enc_->value3(l) == 1) return;
            canon.push_back(l);
        }
        std::sort(canon.begin(), canon.end());
        canon.erase(std::unique(canon.begin(), canon.end()), canon.end());
        for (size_t i = 0; i + 1 < canon.size(); ++i) {
            if (aig_->mk_not(canon[i]) == canon[i + 1]) return;
        }
        if (!emitted_lemmas_.insert(canon).second) return;
        enc_->assert_or(canon, 0);
        added = true;
    };

    LetEnv empty;
    auto eval_res = [&](Term* t) -> Term* {
        Sort* rs = t->sort()->real_sort();
        if (rs->is_bool_sort()) return enc_->value(encode_bool(t, empty)) ? th_.true_term() : th_.false_term();
        if (rs->is_bitvec_sort()) return mk_bv_const(bb_->eval_fast_bv(encode_bv(t, empty), *enc_).to_bigint(), rs->bitvec_width());
        if (rs->is_fp_sort()) {
            return fp::FpWordBlaster::is_leaf(t) ? eval_fp_from_sat(t) : eval_term_rec(t, empty);
        }
        if (rs->is_rm_sort()) {
            return fp::FpWordBlaster::is_leaf(t) ? eval_rm_from_sat(t) : eval_term_rec(t, empty);
        }
        auto it = model_opaque_vals_.find(t);
        return (it != model_opaque_vals_.end()) ? it->second : eval_term_rec(t, empty);
    };

    // 1. Check UF model tables for any colliding rows with disagreeing outputs.
    //    This closes the completeness gap for UF arguments that are distinct opaque
    //    classes (e.g. commuting stores or finite-domain arrays) without explicit `=`.
    for (const auto& [fn, apps] : fun_solver_.uf_apps()) {
        if (apps.size() < 2) continue;
        auto tbl_it = model_uf_tables_.find(fn);
        if (tbl_it == model_uf_tables_.end() || tbl_it->second.size() != apps.size()) continue;
        const auto& tbl = tbl_it->second;
        const size_t n = apps.size();
        auto handle_pair = [&](size_t i, size_t j) {
            const auto& [av1, rv1] = tbl[i];
            const auto& [av2, rv2] = tbl[j];
            if (values_equal_ext(rv1, rv2)) return;
            if (av1.size() != av2.size()) return;
            for (size_t k = 0; k < av1.size(); ++k) {
                if (!values_equal_ext(av1[k], av2[k])) return;
            }
            auto p1 = apps[i]->as_app()->parameters();
            auto p2 = apps[j]->as_app()->parameters();
            std::vector<AigLit> cl;
            cl.reserve(p1.size() + 1);
            for (size_t k = 0; k < p1.size(); ++k) {
                if (p1[k] != p2[k]) cl.push_back(mk_term_neq_encoded(p1[k], p2[k]));
            }
            cl.push_back(mk_term_eq_encoded(apps[i], apps[j]));
            emit_perm(cl);
        };
        if (n <= 64) {
            for (size_t i = 0; i < n; ++i) {
                for (size_t j = i + 1; j < n; ++j) handle_pair(i, j);
            }
        } else {
            struct TermVecHash {
                size_t operator()(const std::vector<Term*>& v) const noexcept {
                    size_t h = v.size();
                    for (Term* t : v) h ^= std::hash<const Term*>{}(t) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
                    return h;
                }
            };
            std::unordered_map<std::vector<Term*>, size_t, TermVecHash> first_idx;
            first_idx.reserve(n * 2 + 1);
            for (size_t i = 0; i < n; ++i) {
                auto [it, ins] = first_idx.emplace(tbl[i].first, i);
                if (!ins) handle_pair(it->second, i);
            }
        }
    }

    // 2. Check selects and stores indexed by arrays (when an outer array's index sort is an
    //    array sort) for extensional collisions with disagreeing values. Because distinct
    //    opaque classes may collapse onto the same constructed array value without an explicit
    //    equality in the SAT encoding, checking both select and store entries ensures
    //    `select(store(a, k, v), k')` stays consistent whenever `model(k) == model(k')`.
    const auto& sels = array_solver_.selects();
    const auto& stores = array_solver_.stores();
    if (sels.size() + stores.size() >= 2) {
        struct ArrAccessRef { Term* arr; Term* idx; Term* elem; };
        std::unordered_map<Sort*, std::vector<ArrAccessRef>> accs_by_sort;
        for (const auto& se : sels) {
            Sort* ars = se.arr_term->sort()->real_sort();
            if (!ars->args()[0]->real_sort()->is_array_sort()) continue;
            accs_by_sort[ars].push_back({se.arr_term, se.idx_term, se.sel_term});
        }
        for (const auto& st : stores) {
            Sort* ars = st.store_term->sort()->real_sort();
            if (!ars->args()[0]->real_sort()->is_array_sort()) continue;
            accs_by_sort[ars].push_back({st.store_term, st.idx_term, st.val_term});
        }
        for (const auto& [ars, accs] : accs_by_sort) {
            (void)ars;
            const size_t n = accs.size();
            if (n < 2 || n > 128) continue;
            std::vector<Term*> arr_v(n), idx_v(n), elem_v(n);
            for (size_t i = 0; i < n; ++i) {
                arr_v[i] = eval_res(accs[i].arr);
                idx_v[i] = eval_term_rec(accs[i].idx, empty);
                elem_v[i] = eval_res(accs[i].elem);
            }
            for (size_t i = 0; i < n; ++i) {
                for (size_t j = i + 1; j < n; ++j) {
                    if (values_equal_ext(elem_v[i], elem_v[j])) continue;
                    if (!values_equal_ext(arr_v[i], arr_v[j])) continue;
                    if (!values_equal_ext(idx_v[i], idx_v[j])) continue;
                    std::vector<AigLit> cl;
                    if (accs[i].arr != accs[j].arr) cl.push_back(mk_term_neq_encoded(accs[i].arr, accs[j].arr));
                    if (accs[i].idx != accs[j].idx) cl.push_back(mk_term_neq_encoded(accs[i].idx, accs[j].idx));
                    cl.push_back(mk_term_eq_encoded(accs[i].elem, accs[j].elem));
                    emit_perm(cl);
                }
            }
        }
    }
    return added;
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
    if (!can_handle(th_, assertions, assumptions)) {
        return BvResult::UNSUPPORTED;
    }
    ensure_initialized(backend, track_cores);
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
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> prev_used_syms;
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
    if (!allow_global_preproc) {
        prev_used_syms.reserve(declared_consts_.size() + opaque_id_.size() + bv_cache_.size() + bool_cache_.size() + 1);
        for (Term* d : declared_consts_) prev_used_syms.insert(d);
        for (const auto& [k, _] : opaque_id_) prev_used_syms.insert(k);
        for (const auto& [k, _] : bv_cache_) prev_used_syms.insert(k);
        for (const auto& [k, _] : bool_cache_) prev_used_syms.insert(k);
    }
    std::vector<Term*> new_rewritten;
    new_rewritten.reserve(assertions.size() > start_idx ? assertions.size() - start_idx : 0);
    for (size_t i = start_idx; i < assertions.size(); ++i) {
        if (should_cancel()) return BvResult::UNKNOWN;
        Term* ea = assertions[i] ? expand_definitions(th_, assertions[i], should_cancel) : th_.true_term();
        if (!ea) return BvResult::UNKNOWN;
        new_rewritten.push_back(allow_global_preproc ? ea : rewriter_.rewrite(ea, subst_map_, term_req_));
    }

    // Bitwuzla flatten_and on fresh level-0 non-core solves:
    // Expand top-level (and a b ...) before ripple-carry elimination, rewriting, substitution,
    // embedded_constraints, skeleton_preproc, and BvSls!
    const size_t orig_batch_n = new_rewritten.size();
    if (allow_global_preproc && !new_rewritten.empty()) {
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_flat;
        std::vector<Term*> st;
        for (size_t k = 0; k < orig_batch_n; ++k) {
            Term* t = new_rewritten[k];
            while (t && t->is_annotated()) t = t->as_annot()->subterm();
            if (!t) continue;
            if (t->is_application() && t->as_app()->function()->name() == smtlib::AND &&
                t->as_app()->num_params() >= 1) {
                new_rewritten[k] = th_.true_term();
                st.push_back(t);
                while (!st.empty()) {
                    Term* cur = st.back();
                    st.pop_back();
                    while (cur && cur->is_annotated()) cur = cur->as_annot()->subterm();
                    if (!cur || cur == th_.true_term()) continue;
                    if (cur->is_application() && cur->as_app()->function()->name() == smtlib::AND &&
                        cur->as_app()->num_params() >= 1) {
                        auto ps = cur->as_app()->parameters();
                        for (size_t pi = ps.size(); pi > 0; --pi) st.push_back(ps[pi - 1]);
                    } else if (seen_flat.insert(cur).second) {
                        new_rewritten.push_back(cur);
                    }
                }
            } else {
                seen_flat.insert(t);
            }
        }
    }

    // Scoped variable substitution (disabled when track_cores is true or when a single new batch spans multiple levels!)
    std::vector<bool> skip_assert(new_rewritten.size(), false);
    std::vector<bool> is_subst_def(new_rewritten.size(), false);
    if (allow_global_preproc && !new_rewritten.empty()) {
        BvPreproc::apply_ripple_carry_elim(
            th_, new_rewritten, skip_assert, &is_subst_def,
            subst_map_, subst_undo_, declared_consts_, term_req_);
        for (size_t k = 0; k < new_rewritten.size(); ++k) {
            if (should_cancel()) return BvResult::UNKNOWN;
            if (!skip_assert[k]) {
                new_rewritten[k] = rewriter_.rewrite(new_rewritten[k], subst_map_, term_req_);
            }
        }
    }
    auto reflatten_and_at = [&](size_t k) {
        if (!allow_global_preproc || skip_assert[k] || is_subst_def[k]) return;
        Term* t = new_rewritten[k];
        while (t && t->is_annotated()) t = t->as_annot()->subterm();
        if (!t || !t->is_application() || t->as_app()->function()->name() != smtlib::AND ||
            t->as_app()->num_params() < 1) return;
        new_rewritten[k] = th_.true_term();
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
                new_rewritten.push_back(cur);
                skip_assert.push_back(false);
                is_subst_def.push_back(false);
            }
        }
    };
    bool single_level_batch = assertion_marks.empty() || start_idx >= assertion_marks.back();
    if (!lrat_mode_ && !track_cores && single_level_batch && !new_rewritten.empty()) {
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
                reflatten_and_at(k);
                if (skip_assert[k]) continue;
                rw = new_rewritten[k];
                Term *var = nullptr, *rhs = nullptr;
                bool is_direct = rewriter_.extract_substitution_candidate(rw, subst_map_, var, rhs);
                if (!is_direct && allow_global_preproc) {
                    is_direct = rewriter_.extract_linear_bv_substitution(rw, subst_map_, var, rhs);
                    if (is_direct) {
                        rhs = rewriter_.rewrite(rhs, subst_map_, term_req_);
                        if (rewriter_.occurs_in_with_subst(var, rhs, subst_map_)) {
                            is_direct = false;
                        }
                    }
                }
                if (is_direct) {
                    // Prefer keeping an already bit-blasted BV symbol as the representative (rhs)
                    // so fresh aliases share its existing AIG wires instead of flipping direction.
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
                Term* var = cands[ci].var;
                Term* rhs = cands[ci].rhs;
                size_t k = cands[ci].idx;
                // Only elide the equality assertion itself at pure level 0 on a fresh solve
                // with no previously cached AIG/opaque literals; otherwise an earlier
                // is_subst_def assertion in the same batch could encode `var` while this
                // defining assertion was skipped.
                bool can_elide = (cur_level_ == 0) && assertion_marks.empty() &&
                                 start_idx == 0 &&
                                 bool_cache_.empty() &&
                                 bv_cache_.empty() &&
                                 opaque_id_.empty();
                subst_map_.emplace(var, rhs);
                subst_undo_.push_back(var);
                declared_consts_.insert(var);
                if (can_elide) skip_assert[k] = true;
                else is_subst_def[k] = true;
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
        // Final rewrite pass only if the last pass extracted new substitutions.
        if (pass_changed) {
            for (size_t k = 0; k < new_rewritten.size(); ++k) {
                if (should_cancel()) return BvResult::UNKNOWN;
                if (!skip_assert[k] && !is_subst_def[k]) {
                    new_rewritten[k] = rewriter_.rewrite(new_rewritten[k], subst_map_, term_req_);
                }
            }
        }
    }

    // Multi-pass global preprocessing fixpoint on fresh level-0 non-core solves:
    //   elim_lambda -> (opt-in elim_udiv) -> [subst -> intro_pow2 -> normalize/diseq/mul/and ->
    //   gauss_elim_mod2w -> concat_slice_subst -> ineq_tightening -> embedded_constraints ->
    //   skeleton_preproc] repeated until fixpoint (bounded at 6 outer rounds).
    std::vector<Term*> preproc_implied;
    if (allow_global_preproc) {
        auto sync_masks = [&]() {
            if (skip_assert.size() < new_rewritten.size()) skip_assert.resize(new_rewritten.size(), false);
            if (is_subst_def.size() < new_rewritten.size()) is_subst_def.resize(new_rewritten.size(), false);
        };
        auto is_lit_term = [&](Term* t) noexcept {
            return t == th_.true_term() || t == th_.false_term() || t->is_constant() ||
                   Theory::is_rm_const(t);
        };
        auto run_subst_loop = [&]() -> int {
            // Returns: 0 = no change, 1 = changed, 2 = UNSAT
            bool any_ch = false;
            const bool can_elide = (cur_level_ == 0) && assertion_marks.empty() &&
                                   start_idx == 0 && bool_cache_.empty() &&
                                   bv_cache_.empty() && opaque_id_.empty();
            for (int pass = 0; pass < 12; ++pass) {
                std::vector<BatchSubstCand> cands;
                std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> cand_idx_of;
                for (size_t k = 0; k < new_rewritten.size(); ++k) {
                    if (should_cancel()) return -1;
                    if (skip_assert[k] || is_subst_def[k]) continue;
                    Term* rw = rewriter_.rewrite(new_rewritten[k], subst_map_, term_req_);
                    new_rewritten[k] = rw;
                    if (rw == th_.false_term()) return 2;
                    reflatten_and_at(k);
                    if (skip_assert[k]) continue;
                    rw = new_rewritten[k];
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
                for (size_t k = 0; k < new_rewritten.size(); ++k) {
                    if (should_cancel()) return -1;
                    if (!skip_assert[k] && !is_subst_def[k]) {
                        new_rewritten[k] = rewriter_.rewrite(new_rewritten[k], subst_map_, term_req_);
                        if (new_rewritten[k] == th_.false_term()) return 2;
                        reflatten_and_at(k);
                    }
                }
            }
            return any_ch ? 1 : 0;
        };
        auto rewrite_all_active = [&]() -> bool {
            rewriter_.clear_cache();
            for (size_t k = 0; k < new_rewritten.size(); ++k) {
                if (should_cancel()) throw BvTimeout{};
                if (!skip_assert[k] && !is_subst_def[k]) {
                    new_rewritten[k] = rewriter_.rewrite(new_rewritten[k], subst_map_, term_req_);
                    if (new_rewritten[k] == th_.false_term()) return true;
                    reflatten_and_at(k);
                }
            }
            return false;
        };

        if (!new_rewritten.empty()) {
            if (BvPreproc::apply_elim_lambda(th_, new_rewritten, skip_assert, &is_subst_def, term_req_)) {
                if (rewrite_all_active()) return BvResult::UNSAT;
            }
            if (elim_bvudiv_ &&
                BvPreproc::apply_elim_udiv(th_, new_rewritten, skip_assert, &is_subst_def, term_req_)) {
                sync_masks();
                if (rewrite_all_active()) return BvResult::UNSAT;
            }
        }

        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_backbone;
        bool need_skeleton = true;
        for (int outer = 0; outer < 6 && !new_rewritten.empty(); ++outer) {
            bool outer_changed = false;
            if (outer > 0) {
                int sr = run_subst_loop();
                if (sr < 0) return BvResult::UNKNOWN;
                if (sr == 2) return BvResult::UNSAT;
                if (sr == 1) {
                    outer_changed = true;
                    need_skeleton = true;
                }
            }
            if (BvPreproc::apply_intro_pow2(th_, rewriter_, new_rewritten, skip_assert, &is_subst_def, term_req_)) {
                outer_changed = true;
                if (rewrite_all_active()) return BvResult::UNSAT;
            }
            if (BvNormalize::normalize_assertions(th_, rewriter_, new_rewritten, skip_assert, &is_subst_def, term_req_)) {
                outer_changed = true;
                need_skeleton = true;
                if (rewrite_all_active()) return BvResult::UNSAT;
            }
            GaussResult gr = BvNormalize::gauss_elim_mod2w(
                th_, rewriter_, new_rewritten, skip_assert, is_subst_def,
                subst_map_, subst_undo_, declared_consts_, term_req_);
            if (gr == GaussResult::UNSAT) return BvResult::UNSAT;
            if (gr == GaussResult::CHANGED) {
                outer_changed = true;
                need_skeleton = true;
                if (rewrite_all_active()) return BvResult::UNSAT;
            }
            PreprocResult cr = BvPreproc::apply_concat_slice_subst(
                th_, rewriter_, new_rewritten, skip_assert, is_subst_def,
                subst_map_, subst_undo_, declared_consts_, term_req_);
            if (cr == PreprocResult::UNSAT) return BvResult::UNSAT;
            if (cr == PreprocResult::CHANGED) {
                outer_changed = true;
                need_skeleton = true;
                if (rewrite_all_active()) return BvResult::UNSAT;
            }
            // Leading-zero/one BV inequality domain tightening (keeps original inequalities asserted!).
            for (int tpass = 0; tpass < 4; ++tpass) {
                bool ch = false;
                for (size_t k = 0; k < new_rewritten.size(); ++k) {
                    if (should_cancel()) return BvResult::UNKNOWN;
                    if (skip_assert[k] || is_subst_def[k]) continue;
                    Term *var = nullptr, *rhs = nullptr;
                    if (rewriter_.extract_bv_ineq_tightening(new_rewritten[k], subst_map_, var, rhs)) {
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
            if (BvPreproc::apply_bv_order_prop(th_, new_rewritten, skip_assert, &is_subst_def, term_req_)) {
                outer_changed = true;
                need_skeleton = true;
                if (rewrite_all_active()) return BvResult::UNSAT;
            }
            PreprocResult sir = BvPreproc::apply_shifted_interval_prop(
                th_, new_rewritten, skip_assert, &is_subst_def, term_req_);
            if (sir == PreprocResult::UNSAT) return BvResult::UNSAT;
            if (sir == PreprocResult::CHANGED) {
                outer_changed = true;
                need_skeleton = true;
                if (rewrite_all_active()) return BvResult::UNSAT;
            }
            if (BvPreproc::apply_cond_swap_elim(th_, new_rewritten, skip_assert, &is_subst_def, term_req_)) {
                sync_masks();
                outer_changed = true;
                need_skeleton = true;
                if (rewrite_all_active()) return BvResult::UNSAT;
            }
            if (new_rewritten.size() >= 2) {
                if (BvPreproc::apply_embedded_constraints(th_, new_rewritten, skip_assert, &is_subst_def, term_req_)) {
                    outer_changed = true;
                    need_skeleton = true;
                    if (rewrite_all_active()) return BvResult::UNSAT;
                }
                if (need_skeleton) {
                    size_t before_sz = new_rewritten.size();
                    if (BvPreproc::apply_skeleton_preproc(th_, new_rewritten, skip_assert,
                                                          sat_ ? sat_->name() : backend,
                                                          &is_subst_def, &seen_backbone, term_req_)) {
                        return BvResult::UNSAT;
                    }
                    sync_masks();
                    need_skeleton = false;
                    if (new_rewritten.size() > before_sz) {
                        outer_changed = true;
                        for (size_t k = before_sz; k < new_rewritten.size(); ++k) {
                            new_rewritten[k] = rewriter_.rewrite(new_rewritten[k], subst_map_, term_req_);
                            if (new_rewritten[k] == th_.false_term()) return BvResult::UNSAT;
                            reflatten_and_at(k);
                        }
                    }
                }
            }
            if (!outer_changed) break;
        }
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
        for (size_t k = 0; k < new_rewritten.size(); ++k) {
            if (skip_assert[k]) continue;
            Term* rw = new_rewritten[k];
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
            // Only reuse an existing subst_map_ alias (e.g. y -> x where subst_map_ didn't elide
            // the assertion) or merge fresh pairs; never create a cycle against subst_map_.
            Term* ra = bv_merge_.find(fa);
            Term* rb = bv_merge_.find(fb);
            bool a_enc = bv_cache_.count(ra) > 0;
            bool b_enc = bv_cache_.count(rb) > 0;
            if (ra == rb) {
                // Direct alias already resolved by subst_map_: share AIG wires directly!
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
                if (cur_level_ == 0 && assertion_marks.empty() && !is_subst_def[k]) {
                    skip_assert[k] = true;
                }
            }
        }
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
    if (!track_cores && !allow_global_preproc) {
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
                if (subst_map_.count(a) && !prev_used_syms.count(a)) { var = a; rhs = b; }
                else if (subst_map_.count(b) && !prev_used_syms.count(b)) { var = b; rhs = a; }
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

    // Encode per-call assumptions (never permanently asserted)
    std::vector<std::pair<int32_t, Term*>> call_assumps;
    call_assumps.reserve(rewritten_assumps.size());
    for (const auto& [orig_a, rw] : rewritten_assumps) {
        if (should_cancel()) return BvResult::UNKNOWN;
        AigLit alit = encode_bool(rw, empty);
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

Term* BvTheory::mk_bv_const(const BigInt& val, uint32_t width) const {
    return th_.bitvec_const(val, width);
}

Term* BvTheory::default_value(Sort* s) {
    Sort* rs = s->real_sort();
    if (rs->is_bool_sort()) return th_.false_term();
    if (rs->is_bitvec_sort()) return th_.bitvec_const(BigInt(0), rs->bitvec_width());
    if (rs->is_fp_sort()) return th_.fp_pos_zero(rs->fp_exp_width(), rs->fp_sig_width());
    if (rs->is_rm_sort()) return th_.rm_const(fp::RoundingMode::RNE);
    if (rs->is_array_sort()) return th_.term(th_.get_const_array_fun(rs), default_value(rs->args()[1]));
    if (auto it = model_sort_defaults_.find(rs); it != model_sort_defaults_.end()) return it->second;
    FunctionSymbol* uf = th_.get_or_create_fresh_aux_fun("@bvdef_" + std::to_string(model_u_ctr_++), {}, rs);
    Term* def = th_.term(uf);
    model_sort_defaults_[rs] = def;
    return def;
}

Term* BvTheory::eval_uf(FunctionSymbol* fn, const std::vector<Term*>& args) {
    if (auto it = model_uf_tables_.find(fn); it != model_uf_tables_.end()) {
        for (const auto& [targs, rv] : it->second) {
            if (targs.size() != args.size()) continue;
            bool match = true;
            for (size_t i = 0; i < args.size(); ++i) {
                if (!values_equal_ext(targs[i], args[i])) { match = false; break; }
            }
            if (match) return rv;
        }
    }
    if (args.empty()) {
        Sort* rs = fn->return_sort()->real_sort();
        if (rs->is_bitvec_sort() && rs->bitvec_width() >= 32) {
            uint32_t w = rs->bitvec_width();
            return mk_bv_const(BigInt(unblasted_bv_const_val(fn, w)), w);
        }
    }
    return default_value(fn->return_sort());
}

namespace {

void unwrap_array_val(Term* arr, Term*& out_base, std::vector<std::pair<Term*, Term*>>& out_entries) {
    out_entries.clear();
    std::vector<std::pair<Term*, Term*>> rev;
    Term* cur = arr;
    while (cur && cur->is_application()) {
        auto* app = cur->as_app();
        if (app->function()->name() == smtlib::STORE && app->num_params() == 3) {
            rev.emplace_back(app->param(1), app->param(2));
            cur = app->param(0);
        } else {
            break;
        }
    }
    out_base = cur;
    // Replay oldest-to-newest so latest store at an index wins.
    for (size_t i = rev.size(); i > 0; --i) {
        Term* idx = rev[i - 1].first;
        Term* val = rev[i - 1].second;
        bool updated = false;
        for (auto& e : out_entries) {
            if (e.first == idx) { e.second = val; updated = true; break; }
        }
        if (!updated) out_entries.emplace_back(idx, val);
    }
}

bool values_equal_ext(Term* a, Term* b) {
    if (a == b) return true;
    if (!a || !b) return false;
    if (a->is_constant() && b->is_constant() &&
        a->sort()->is_numeric_sort() && b->sort()->is_numeric_sort()) {
        return a->as_const()->rational() == b->as_const()->rational();
    }
    if (a->is_application() && b->is_application()) {
        auto* aa = a->as_app();
        auto* ab = b->as_app();
        if (aa->function()->is_constructor() && ab->function()->is_constructor()) {
            if (aa->function() != ab->function() || aa->num_params() != ab->num_params()) return false;
            for (size_t i = 0; i < aa->num_params(); ++i) {
                if (!values_equal_ext(aa->param(i), ab->param(i))) return false;
            }
            return true;
        }
    }
    Sort* sa = a->sort()->real_sort();
    Sort* sb = b->sort()->real_sort();
    if (!sa->is_array_sort() || !sb->is_array_sort() || !sa->equals_sort(sb)) return false;

    Term* ba = nullptr;
    Term* bb = nullptr;
    std::vector<std::pair<Term*, Term*>> ea, eb;
    unwrap_array_val(a, ba, ea);
    unwrap_array_val(b, bb, eb);

    auto is_const_arr = [](Term* t, Term*& def_out) -> bool {
        if (t && t->is_application() && t->as_app()->function()->name() == smtlib::CONST_SYM &&
            t->as_app()->num_params() == 1) {
            def_out = t->as_app()->param(0);
            return true;
        }
        return false;
    };
    Term* da = nullptr;
    Term* db = nullptr;
    bool ca = is_const_arr(ba, da);
    bool cb = is_const_arr(bb, db);
    Sort* idx_s = sa->args()[0]->real_sort();
    if (ca && cb && idx_s->is_bool_sort()) {
        auto lookup_bool = [&](const std::vector<std::pair<Term*, Term*>>& es, Term* def, bool bval) -> Term* {
            for (const auto& [k, v] : es) {
                if (k->is_application() && k->as_app()->num_params() == 0) {
                    std::string_view nm = k->as_app()->function()->name();
                    if ((bval && nm == smtlib::TRUE_SYM) || (!bval && nm == smtlib::FALSE_SYM)) return v;
                }
            }
            return def;
        };
        return values_equal_ext(lookup_bool(ea, da, false), lookup_bool(eb, db, false)) &&
               values_equal_ext(lookup_bool(ea, da, true), lookup_bool(eb, db, true));
    }
    if (ca && cb && idx_s->is_rm_sort()) {
        auto lookup_rm = [&](const std::vector<std::pair<Term*, Term*>>& es, Term* def,
                             fp::RoundingMode target) -> Term* {
            for (const auto& [k, v] : es) {
                fp::RoundingMode kr;
                if (Theory::is_rm_const(k, &kr) && kr == target) return v;
            }
            return def;
        };
        for (uint8_t r = 0; r < static_cast<uint8_t>(fp::RoundingMode::NUM_RM); ++r) {
            auto rm = static_cast<fp::RoundingMode>(r);
            if (!values_equal_ext(lookup_rm(ea, da, rm), lookup_rm(eb, db, rm))) return false;
        }
        return true;
    }
    if (ca && cb && idx_s->is_fp_sort()) {
        uint32_t eb_w = idx_s->fp_exp_width();
        uint32_t sb_w = idx_s->fp_sig_width();
        if (eb_w + sb_w <= 8) {
            uint64_t card = (1ULL << (eb_w + sb_w)) - (1ULL << sb_w) + 3ULL;
            if (ea.size() + eb.size() >= card) {
                auto lookup_fp_bv = [&](const std::vector<std::pair<Term*, Term*>>& es, Term* def,
                                        const BigInt& bv) -> Term* {
                    for (const auto& [k, v] : es) {
                        if (k->is_constant() && k->as_const()->is_fp() && k->as_const()->as_bigint() == bv) {
                            return v;
                        }
                    }
                    return def;
                };
                uint64_t total_pats = 1ULL << (eb_w + sb_w);
                bool checked_nan = false;
                for (uint64_t p = 0; p < total_pats; ++p) {
                    BigInt can = Theory::canonicalize_fp_ieee_bv(BigInt(p), eb_w, sb_w);
                    if (can != BigInt(p)) {
                        if (checked_nan) continue;
                        checked_nan = true;
                    }
                    if (!values_equal_ext(lookup_fp_bv(ea, da, can), lookup_fp_bv(eb, db, can))) {
                        return false;
                    }
                }
                return true;
            }
        }
    }
    if (ca && cb) {
        if (!values_equal_ext(da, db)) return false;
    } else if (ba != bb) {
        if (ba == a && bb == b) return false;
        if (!values_equal_ext(ba, bb)) return false;
    }

    auto find_entry = [](const std::vector<std::pair<Term*, Term*>>& es, Term* idx) -> Term* {
        for (const auto& [k, v] : es) {
            if (values_equal_ext(k, idx)) return v;
        }
        return nullptr;
    };

    for (const auto& [k, va] : ea) {
        Term* vb = find_entry(eb, k);
        if (vb) {
            if (!values_equal_ext(va, vb)) return false;
        } else if (cb) {
            if (!values_equal_ext(va, db)) return false;
        } else {
            return false;
        }
    }
    for (const auto& [k, vb] : eb) {
        if (find_entry(ea, k)) continue;
        if (ca) {
            if (!values_equal_ext(vb, da)) return false;
        } else {
            return false;
        }
    }
    return true;
}

Term* canonicalize_array_store(Theory& th, FunctionSymbol* sto_f, Term* base_val, Term* idx_val, Term* val_val) {
    Term* base = nullptr;
    std::vector<std::pair<Term*, Term*>> entries;
    unwrap_array_val(base_val, base, entries);
    bool updated = false;
    for (auto& e : entries) {
        if (values_equal_ext(e.first, idx_val)) {
            e.second = val_val;
            updated = true;
            break;
        }
    }
    if (!updated) entries.emplace_back(idx_val, val_val);

    Term* def_val = nullptr;
    bool is_const = base && base->is_application() &&
                    base->as_app()->function()->name() == smtlib::CONST_SYM &&
                    base->as_app()->num_params() == 1;
    if (is_const) def_val = base->as_app()->param(0);

    std::vector<std::pair<Term*, Term*>> kept;
    kept.reserve(entries.size());
    for (const auto& e : entries) {
        if (is_const && values_equal_ext(e.second, def_val)) continue;
        kept.push_back(e);
    }
    std::sort(kept.begin(), kept.end(), [](const auto& a, const auto& b) {
        return a.first->id() < b.first->id();
    });
    Term* res = base;
    for (const auto& [k, v] : kept) {
        res = th.term(sto_f, std::array<Term*, 3>{res, k, v});
    }
    return res;
}

} // namespace

Term* BvTheory::eval_array_select(Term* arr_val, Term* idx_val) {
    while (arr_val && arr_val->is_annotated()) arr_val = arr_val->as_annot()->subterm();
    while (arr_val && arr_val->is_application()) {
        auto* app = arr_val->as_app();
        std::string_view fn = app->function()->name();
        if (fn == smtlib::STORE && app->num_params() == 3) {
            if (values_equal_ext(app->param(1), idx_val)) return app->param(2);
            arr_val = app->param(0);
            while (arr_val && arr_val->is_annotated()) arr_val = arr_val->as_annot()->subterm();
        } else if (fn == smtlib::CONST_SYM && app->num_params() == 1) {
            return app->param(0);
        } else break;
    }
    if (arr_val && arr_val->is_lambda()) {
        auto* lm = arr_val->as_lambda();
        if (lm->variables().size() == 1) {
            LetEnv lenv;
            lenv[lm->variables()[0]] = idx_val;
            return eval_term_rec(lm->subterm(), lenv);
        }
    }
    return default_value(arr_val->sort()->real_sort()->args()[1]);
}

Term* BvTheory::eval_term_rec(Term* t, const LetEnv& env) {
    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (t == th_.true_term() || t == th_.false_term() || t->is_constant()) return t;
    const bool is_zero_app = t->is_application() && t->as_app()->num_params() == 0;
    const bool can_memo = env.empty() || is_zero_app || t->free_vars().empty();
    if (can_memo) {
        if (auto mit = eval_memo_.find(t); mit != eval_memo_.end()) return mit->second;
    }
    Term* res = eval_term_rec_uncached(t, env);
    if (can_memo) eval_memo_[t] = res;
    return res;
}

Term* BvTheory::eval_term_rec_uncached(Term* t, const LetEnv& env) {
    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (t == th_.true_term() || t == th_.false_term() || t->is_constant() || Theory::is_rm_const(t)) return t;
    if (t->is_variable()) {
        if (auto it = env.find(t->as_var()); it != env.end()) return eval_term_rec(it->second, env);
        return default_value(t->sort());
    }
    if (t->is_let()) {
        auto* lt = t->as_let();
        LetEnv nenv = env;
        for (size_t i = 0; i < lt->variables().size(); ++i) {
            Term* lv = lt->values()[i];
            if (lv && lv->sort()->real_sort()->is_numeric_sort()) {
                Rational rat;
                if (fp::eval_const_rational(lv, rat, env)) {
                    nenv[lt->variables()[i]] = th_.constant(rat, lv->sort()->real_sort());
                    continue;
                }
            }
            nenv[lt->variables()[i]] = eval_term_rec(lv, env);
        }
        return eval_term_rec(lt->subterm(), nenv);
    }
    if (t->is_lambda()) {
        auto* lm = t->as_lambda();
        LetEnv filtered = env;
        for (TermVariable* v : lm->variables()) filtered.erase(v);
        Term* body = filtered.empty() ? lm->subterm() : substitute_term(th_, lm->subterm(), filtered);
        Term* ev_body = transform_term(th_, body, [&](Term* u) -> Term* {
            if (!u || u->is_constant() || u->is_variable() || u->is_lambda() || u->is_quantified()) return u;
            if (!u->free_vars().empty()) return u;
            if (u->is_application() && u->as_app()->num_params() == 0 &&
                u->as_app()->function()->is_uninterpreted()) {
                return eval_term_rec(u, LetEnv{});
            }
            return u;
        });
        if (ev_body && ev_body != lm->subterm()) return th_.lambda(lm->variables(), ev_body);
        return t;
    }
    const bool is_zero_app = t->is_application() && t->as_app()->num_params() == 0;
    if (env.empty() || is_zero_app || t->free_vars().empty()) {
        if (auto sit = subst_map_.find(t); sit != subst_map_.end()) {
            Term* cur = sit->second;
            int guard = 0;
            while (guard++ < 64) {
                auto it2 = subst_map_.find(cur);
                if (it2 == subst_map_.end()) break;
                cur = it2->second;
            }
            return eval_term_rec(cur, env);
        }
        if (sls_active_) {
            if (auto it = model_sls_vals_.find(t); it != model_sls_vals_.end()) return it->second;
        } else {
            if (auto it = bool_cache_.find(t); it != bool_cache_.end()) return enc_->value(it->second) ? th_.true_term() : th_.false_term();
            Term* rep = bv_merge_.find(t);
            if (rep && rep != t) return eval_term_rec(rep, env);
            if (auto it = bv_cache_.find(t); it != bv_cache_.end()) return mk_bv_const(bb_->eval_bits(it->second, *enc_), t->sort()->bitvec_width());
            Sort* trs = t->sort()->real_sort();
            if (trs->is_fp_sort() && fp::FpWordBlaster::is_leaf(t) &&
                word_blaster_.try_get_unpacked(t) != nullptr) {
                return eval_fp_from_sat(t);
            }
            if (trs->is_rm_sort() && fp::FpWordBlaster::is_leaf(t) &&
                word_blaster_.try_get_rm(t) != nullptr) {
                return eval_rm_from_sat(t);
            }
            // Always evaluate compound `store`, `const`, and `ite` terms structurally from
            // their children rather than reading a partial/stale entry from model_opaque_vals_.
            bool is_structural = t->is_application() &&
                                 !t->as_app()->function()->is_uninterpreted() &&
                                 (t->as_app()->function()->name() == smtlib::STORE ||
                                  t->as_app()->function()->name() == smtlib::CONST_SYM ||
                                  t->as_app()->function()->name() == smtlib::ITE);
            if (!is_structural) {
                if (auto it = model_opaque_vals_.find(t); it != model_opaque_vals_.end()) return it->second;
            }
        }
    }
    if (!t->is_application()) return default_value(t->sort());
    auto* app = t->as_app();
    FunctionSymbol* fn = app->function();
    std::string_view name = fn->name();
    auto ps = app->parameters();

    // Uninterpreted user symbols (even if sharing a built-in name like `bvadd` or `and`)
    // must be evaluated via UF/default lookup before matching built-in operator names.
    if (fn->is_uninterpreted() && !fn->is_constructor() && !fn->is_selector() && !fn->is_tester()) {
        std::vector<Term*> av;
        av.reserve(ps.size());
        for (Term* p : ps) av.push_back(eval_term_rec(p, env));
        return eval_uf(fn, av);
    }

    if (name == smtlib::NOT && ps.size() == 1) return eval_term_rec(ps[0], env) == th_.true_term() ? th_.false_term() : th_.true_term();
    if (name == smtlib::AND) { for (Term* p : ps) if (eval_term_rec(p, env) != th_.true_term()) return th_.false_term(); return th_.true_term(); }
    if (name == smtlib::OR)  { for (Term* p : ps) if (eval_term_rec(p, env) == th_.true_term()) return th_.true_term(); return th_.false_term(); }
    if (name == smtlib::IMPLIES && ps.size() >= 2) {
        bool v = eval_term_rec(ps.back(), env) == th_.true_term();
        for (int i = static_cast<int>(ps.size()) - 2; i >= 0; --i) v = (eval_term_rec(ps[i], env) != th_.true_term()) || v;
        return v ? th_.true_term() : th_.false_term();
    }
    if (name == smtlib::XOR && ps.size() >= 2) {
        bool v = eval_term_rec(ps[0], env) == th_.true_term();
        for (size_t i = 1; i < ps.size(); ++i) v = v != (eval_term_rec(ps[i], env) == th_.true_term());
        return v ? th_.true_term() : th_.false_term();
    }
    if (name == smtlib::ITE && ps.size() == 3) {
        return eval_term_rec(ps[0], env) == th_.true_term() ? eval_term_rec(ps[1], env) : eval_term_rec(ps[2], env);
    }
    if (name == smtlib::EQUALS && ps.size() >= 2) {
        Term* first = eval_term_rec(ps[0], env);
        for (size_t i = 1; i < ps.size(); ++i) {
            Term* nxt = eval_term_rec(ps[i], env);
            if (!values_equal_ext(first, nxt)) {
                if (first->is_lambda() && nxt->is_lambda() &&
                    rewriter_.rewrite(first, subst_map_) == rewriter_.rewrite(nxt, subst_map_)) {
                    first = nxt;
                    continue;
                }
                return th_.false_term();
            }
            first = nxt;
        }
        return th_.true_term();
    }
    if (name == smtlib::DISTINCT && ps.size() >= 2) {
        std::vector<Term*> vals;
        for (Term* p : ps) vals.push_back(eval_term_rec(p, env));
        for (size_t i = 0; i < vals.size(); ++i) for (size_t j = i + 1; j < vals.size(); ++j) if (values_equal_ext(vals[i], vals[j])) return th_.false_term();
        return th_.true_term();
    }
    if (pb::is_pb_op(name)) {
        std::vector<uint8_t> vals;
        vals.reserve(ps.size());
        for (Term* p : ps) vals.push_back(eval_term_rec(p, env) == th_.true_term() ? 1u : 0u);
        return pb::eval_pb(name, fn->indices(), vals) ? th_.true_term() : th_.false_term();
    }
    if (name == smtlib::SELECT && ps.size() == 2) return eval_array_select(eval_term_rec(ps[0], env), eval_term_rec(ps[1], env));
    if (name == smtlib::STORE && ps.size() == 3) {
        return canonicalize_array_store(th_, fn, eval_term_rec(ps[0], env),
                                        eval_term_rec(ps[1], env), eval_term_rec(ps[2], env));
    }
    if (name == smtlib::CONST_SYM && ps.size() == 1) return th_.term(fn, eval_term_rec(ps[0], env));
    if ((name == smtlib::BV2NAT || name == smtlib::UBV_TO_INT) && ps.size() == 1 &&
        ps[0]->sort()->real_sort()->is_bitvec_sort()) {
        Term* v = eval_term_rec(ps[0], env);
        if (v && v->is_constant()) return th_.numeral(v->as_const()->rational().numerator(), th_.int_sort());
    }
    if (name == smtlib::SBV_TO_INT && ps.size() == 1 &&
        ps[0]->sort()->real_sort()->is_bitvec_sort()) {
        Term* v = eval_term_rec(ps[0], env);
        if (v && v->is_constant()) {
            uint32_t pw = ps[0]->sort()->real_sort()->bitvec_width();
            return th_.numeral(to_signed_bv(v->as_const()->rational().numerator(), pw), th_.int_sort());
        }
    }
    if ((name == smtlib::NAT2BV || name == smtlib::INT_TO_BV) && ps.size() == 1 &&
        t->sort()->real_sort()->is_bitvec_sort()) {
        Term* v = eval_term_rec(ps[0], env);
        if (v && v->is_constant()) {
            return mk_bv_const(v->as_const()->rational().numerator(), t->sort()->real_sort()->bitvec_width());
        }
    }
    if (fn->is_intern() && fp::is_fp_operator_name(name)) {
        auto eval_fp_v = [&](Term* p) -> fp::FpValue {
            Term* v = eval_term_rec(p, env);
            fp::FpValue out(2, 2, BigInt::zero());
            if (fp::get_fp_constant(v, out)) return out;
            const Sort* s = p->sort()->real_sort();
            return fp::FpValue::pos_zero(s->fp_exp_width(), s->fp_sig_width());
        };
        auto eval_rm_v = [&](Term* p) -> fp::RoundingMode {
            Term* v = eval_term_rec(p, env);
            fp::RoundingMode out = fp::RoundingMode::RNE;
            Theory::is_rm_const(v, &out);
            return out;
        };
        if (name == smtlib::FP && ps.size() == 3) {
            BigInt s_v = eval_term_rec(ps[0], env)->as_const()->as_bigint();
            BigInt e_v = eval_term_rec(ps[1], env)->as_const()->as_bigint();
            BigInt m_v = eval_term_rec(ps[2], env)->as_const()->as_bigint();
            uint32_t eb = ps[1]->sort()->bitvec_width();
            uint32_t mw = ps[2]->sort()->bitvec_width();
            return fp::mk_fp_constant(th_, fp::FpValue::from_components(!s_v.is_zero(), eb, e_v, mw, m_v));
        }
        if (name == smtlib::FP_ABS && ps.size() == 1) return fp::mk_fp_constant(th_, eval_fp_v(ps[0]).fp_abs());
        if (name == smtlib::FP_NEG && ps.size() == 1) return fp::mk_fp_constant(th_, eval_fp_v(ps[0]).fp_neg());
        if (name == smtlib::FP_IS_NORMAL && ps.size() == 1) return eval_fp_v(ps[0]).is_normal() ? th_.true_term() : th_.false_term();
        if (name == smtlib::FP_IS_SUBNORMAL && ps.size() == 1) return eval_fp_v(ps[0]).is_subnormal() ? th_.true_term() : th_.false_term();
        if (name == smtlib::FP_IS_ZERO && ps.size() == 1) return eval_fp_v(ps[0]).is_zero() ? th_.true_term() : th_.false_term();
        if (name == smtlib::FP_IS_INFINITE && ps.size() == 1) return eval_fp_v(ps[0]).is_inf() ? th_.true_term() : th_.false_term();
        if (name == smtlib::FP_IS_NAN && ps.size() == 1) return eval_fp_v(ps[0]).is_nan() ? th_.true_term() : th_.false_term();
        if (name == smtlib::FP_IS_NEGATIVE && ps.size() == 1) return eval_fp_v(ps[0]).is_neg() ? th_.true_term() : th_.false_term();
        if (name == smtlib::FP_IS_POSITIVE && ps.size() == 1) return eval_fp_v(ps[0]).is_pos() ? th_.true_term() : th_.false_term();
        if ((name == smtlib::FP_LEQ || name == smtlib::FP_LT || name == smtlib::FP_GEQ ||
             name == smtlib::FP_GT || name == smtlib::FP_EQ) && ps.size() >= 2) {
            fp::FpValue prev = eval_fp_v(ps[0]);
            for (size_t i = 1; i < ps.size(); ++i) {
                fp::FpValue cur = eval_fp_v(ps[i]);
                bool ok = false;
                if (name == smtlib::FP_LEQ) ok = prev.fp_leq(cur);
                else if (name == smtlib::FP_LT) ok = prev.fp_lt(cur);
                else if (name == smtlib::FP_GEQ) ok = prev.fp_geq(cur);
                else if (name == smtlib::FP_GT) ok = prev.fp_gt(cur);
                else ok = prev.fp_eq(cur);
                if (!ok) return th_.false_term();
                prev = cur;
            }
            return th_.true_term();
        }
        if ((name == smtlib::FP_MIN || name == smtlib::FP_MAX) && ps.size() == 2) {
            bool is_min = (name == smtlib::FP_MIN);
            fp::FpValue fa = eval_fp_v(ps[0]);
            fp::FpValue fb = eval_fp_v(ps[1]);
            if (fp::FpValue::is_min_max_unspecified(fa, fb)) {
                if (FunctionSymbol* uf = word_blaster_.lookup_min_max_uf(is_min, fa.eb(), fa.sb())) {
                    Term* pa = mk_bv_const(fa.as_ieee_bv(), fa.ieee_bv_width());
                    Term* pb = mk_bv_const(fb.as_ieee_bv(), fb.ieee_bv_width());
                    Term* z = eval_uf(uf, {pa, pb});
                    bool zbit = z && z->is_constant() && !z->as_const()->as_bigint().is_zero();
                    // SymFPU compare.h: min returns (z ? left : right), max returns (z ? right : left)
                    if (is_min) return fp::mk_fp_constant(th_, zbit ? fa : fb);
                    return fp::mk_fp_constant(th_, zbit ? fb : fa);
                }
            }
            return fp::mk_fp_constant(th_, is_min ? fa.fp_min(fb) : fa.fp_max(fb));
        }
        if (name == smtlib::FP_ADD && ps.size() == 3) return fp::mk_fp_constant(th_, eval_fp_v(ps[1]).fp_add(eval_rm_v(ps[0]), eval_fp_v(ps[2])));
        if (name == smtlib::FP_SUB && ps.size() == 3) return fp::mk_fp_constant(th_, eval_fp_v(ps[1]).fp_sub(eval_rm_v(ps[0]), eval_fp_v(ps[2])));
        if (name == smtlib::FP_MUL && ps.size() == 3) return fp::mk_fp_constant(th_, eval_fp_v(ps[1]).fp_mul(eval_rm_v(ps[0]), eval_fp_v(ps[2])));
        if (name == smtlib::FP_DIV && ps.size() == 3) return fp::mk_fp_constant(th_, eval_fp_v(ps[1]).fp_div(eval_rm_v(ps[0]), eval_fp_v(ps[2])));
        if (name == smtlib::FP_FMA && ps.size() == 4) return fp::mk_fp_constant(th_, eval_fp_v(ps[1]).fp_fma(eval_rm_v(ps[0]), eval_fp_v(ps[2]), eval_fp_v(ps[3])));
        if (name == smtlib::FP_SQRT && ps.size() == 2) return fp::mk_fp_constant(th_, eval_fp_v(ps[1]).fp_sqrt(eval_rm_v(ps[0])));
        if (name == smtlib::FP_RTI && ps.size() == 2) return fp::mk_fp_constant(th_, eval_fp_v(ps[1]).fp_rti(eval_rm_v(ps[0])));
        if (name == smtlib::FP_REM && ps.size() == 2) return fp::mk_fp_constant(th_, eval_fp_v(ps[0]).fp_rem(eval_fp_v(ps[1])));
        if (name == smtlib::TO_FP) {
            const Sort* ret = t->sort()->real_sort();
            uint32_t eb = ret->fp_exp_width();
            uint32_t sb = ret->fp_sig_width();
            if (ps.size() == 1 && ps[0]->sort()->real_sort()->is_bitvec_sort()) {
                BigInt bv = eval_term_rec(ps[0], env)->as_const()->as_bigint();
                return fp::mk_fp_constant(th_, fp::FpValue(eb, sb, bv));
            }
            if (ps.size() == 2) {
                fp::RoundingMode rm = eval_rm_v(ps[0]);
                const Sort* s1 = ps[1]->sort()->real_sort();
                if (s1->is_fp_sort()) return fp::mk_fp_constant(th_, fp::FpValue::from_fp(eb, sb, rm, eval_fp_v(ps[1])));
                if (s1->is_bitvec_sort()) {
                    BigInt bv = eval_term_rec(ps[1], env)->as_const()->as_bigint();
                    return fp::mk_fp_constant(th_, fp::FpValue::from_sbv(eb, sb, rm, bv, s1->bitvec_width()));
                }
                if (s1->is_real_sort() || s1->is_int_sort()) {
                    Rational rat;
                    if (fp::eval_const_rational(ps[1], rat, env)) {
                        return fp::mk_fp_constant(th_, fp::FpValue::from_rational(eb, sb, rm, rat));
                    }
                }
            }
        }
        if (name == smtlib::TO_FP_UNSIGNED && ps.size() == 2) {
            const Sort* ret = t->sort()->real_sort();
            fp::RoundingMode rm = eval_rm_v(ps[0]);
            BigInt bv = eval_term_rec(ps[1], env)->as_const()->as_bigint();
            return fp::mk_fp_constant(th_, fp::FpValue::from_ubv(
                ret->fp_exp_width(), ret->fp_sig_width(), rm, bv, ps[1]->sort()->real_sort()->bitvec_width()));
        }
        if ((name == smtlib::FP_TO_SBV || name == smtlib::FP_TO_UBV) && ps.size() == 2) {
            bool is_signed = (name == smtlib::FP_TO_SBV);
            uint32_t bv_w = t->sort()->real_sort()->bitvec_width();
            fp::RoundingMode rm = eval_rm_v(ps[0]);
            fp::FpValue fa = eval_fp_v(ps[1]);
            if (auto res = fa.to_bv(rm, bv_w, is_signed); res.has_value()) {
                return mk_bv_const(*res, bv_w);
            }
            if (FunctionSymbol* uf = word_blaster_.lookup_sbv_ubv_uf(is_signed, fa.eb(), fa.sb(), bv_w)) {
                Term* rm_bv = mk_bv_const(BigInt(static_cast<uint64_t>(rm)), fp::RM_BV_SIZE);
                Term* fp_bv = mk_bv_const(fa.as_ieee_bv(), fa.ieee_bv_width());
                return eval_uf(uf, {rm_bv, fp_bv});
            }
            return default_value(t->sort());
        }
        if (name == smtlib::FP_TO_REAL && ps.size() == 1) {
            fp::FpValue fa = eval_fp_v(ps[0]);
            if (auto q = fa.to_rational(); q.has_value() && th_.real_sort()) {
                return th_.constant(*q, th_.real_sort());
            }
        }
    }
    if (t->sort()->is_bitvec_sort() && !ps.empty()) {
        uint32_t w = t->sort()->bitvec_width();
        auto bv_val = [&](Term* p) { return eval_term_rec(p, env)->as_const()->rational().numerator(); };
        BigInt mod = BigInt::pow2(w);
        if (name == smtlib::BVNOT) return mk_bv_const((mod - BigInt(1)) - bv_val(ps[0]), w);
        if (name == smtlib::BVNEG) return mk_bv_const(mod - bv_val(ps[0]), w);
        if (name == smtlib::BVAND) { BigInt r = bv_val(ps[0]); for (size_t i = 1; i < ps.size(); ++i) r = r & bv_val(ps[i]); return mk_bv_const(r, w); }
        if (name == smtlib::BVOR)  { BigInt r = bv_val(ps[0]); for (size_t i = 1; i < ps.size(); ++i) r = r | bv_val(ps[i]); return mk_bv_const(r, w); }
        if (name == smtlib::BVXOR) { BigInt r = bv_val(ps[0]); for (size_t i = 1; i < ps.size(); ++i) r = r ^ bv_val(ps[i]); return mk_bv_const(r, w); }
        if (name == smtlib::BVNAND) return mk_bv_const((mod - BigInt(1)) - (bv_val(ps[0]) & bv_val(ps[1])), w);
        if (name == smtlib::BVNOR)  return mk_bv_const((mod - BigInt(1)) - (bv_val(ps[0]) | bv_val(ps[1])), w);
        if (name == smtlib::BVXNOR) return mk_bv_const((mod - BigInt(1)) - (bv_val(ps[0]) ^ bv_val(ps[1])), w);
        if (name == smtlib::BVCOMP) return mk_bv_const(bv_val(ps[0]) == bv_val(ps[1]) ? BigInt(1) : BigInt(0), 1);
        if (name == smtlib::BVADD) { BigInt r = bv_val(ps[0]); for (size_t i = 1; i < ps.size(); ++i) r = r + bv_val(ps[i]); return mk_bv_const(r, w); }
        if (name == smtlib::BVSUB) return mk_bv_const(bv_val(ps[0]) - bv_val(ps[1]), w);
        if (name == smtlib::BVMUL) { BigInt r = bv_val(ps[0]); for (size_t i = 1; i < ps.size(); ++i) r = r * bv_val(ps[i]); return mk_bv_const(r, w); }
        if (name == smtlib::BVUDIV) { BigInt b = bv_val(ps[1]); return mk_bv_const(b.is_zero() ? (mod - BigInt(1)) : BigInt::smt_div(bv_val(ps[0]), b), w); }
        if (name == smtlib::BVUREM) { BigInt b = bv_val(ps[1]); return mk_bv_const(b.is_zero() ? bv_val(ps[0]) : BigInt::smt_mod(bv_val(ps[0]), b), w); }
        if (name == smtlib::BVSDIV) {
            BigInt a = bv_val(ps[0]), b = bv_val(ps[1]);
            bool sa = a >= BigInt::pow2(w - 1), sb = b >= BigInt::pow2(w - 1);
            BigInt aa = sa ? (mod - a) : a, ab = sb ? (mod - b) : b;
            BigInt u = ab.is_zero() ? (mod - BigInt(1)) : BigInt::smt_div(aa, ab);
            return mk_bv_const(sa == sb ? u : (mod - u), w);
        }
        if (name == smtlib::BVSREM) {
            BigInt a = bv_val(ps[0]), b = bv_val(ps[1]);
            bool sa = a >= BigInt::pow2(w - 1), sb = b >= BigInt::pow2(w - 1);
            BigInt aa = sa ? (mod - a) : a, ab = sb ? (mod - b) : b;
            BigInt u = ab.is_zero() ? aa : BigInt::smt_mod(aa, ab);
            return mk_bv_const(sa ? (mod - u) : u, w);
        }
        if (name == smtlib::BVSMOD) {
            BigInt a = bv_val(ps[0]), b = bv_val(ps[1]);
            bool sa = a >= BigInt::pow2(w - 1), sb = b >= BigInt::pow2(w - 1);
            BigInt aa = sa ? (mod - a) : a, ab = sb ? (mod - b) : b;
            BigInt u = ab.is_zero() ? aa : BigInt::smt_mod(aa, ab);
            if (u.is_zero()) return mk_bv_const(BigInt(0), w);
            if (!sa && !sb) return mk_bv_const(u, w);
            if (sa && !sb) return mk_bv_const((mod - u) + b, w);
            if (!sa && sb) return mk_bv_const(u + b, w);
            return mk_bv_const(mod - u, w);
        }
        if (name == smtlib::BVSHL) {
            BigInt a = bv_val(ps[0]), b = bv_val(ps[1]);
            if (b >= BigInt(w)) return mk_bv_const(BigInt(0), w);
            return mk_bv_const(a * BigInt::pow2(static_cast<uint32_t>(b.to_u64())), w);
        }
        if (name == smtlib::BVLSHR) {
            BigInt a = bv_val(ps[0]), b = bv_val(ps[1]);
            if (b >= BigInt(w)) return mk_bv_const(BigInt(0), w);
            return mk_bv_const(BigInt::smt_div(a, BigInt::pow2(static_cast<uint32_t>(b.to_u64()))), w);
        }
        if (name == smtlib::BVASHR) {
            BigInt a = bv_val(ps[0]), b = bv_val(ps[1]);
            bool neg = a >= BigInt::pow2(w - 1);
            if (b >= BigInt(w)) return mk_bv_const(neg ? (mod - BigInt(1)) : BigInt(0), w);
            uint32_t sh = static_cast<uint32_t>(b.to_u64());
            if (sh == 0) return mk_bv_const(a, w);
            BigInt q = BigInt::smt_div(a, BigInt::pow2(sh));
            return mk_bv_const(neg ? (mod - BigInt::pow2(w - sh) + q) : q, w);
        }
        if (name == smtlib::CONCAT) {
            BigInt r = bv_val(ps[0]);
            for (size_t i = 1; i < ps.size(); ++i) r = (r * BigInt::pow2(ps[i]->sort()->bitvec_width())) + bv_val(ps[i]);
            return mk_bv_const(r, w);
        }
        if (name == smtlib::EXTRACT) {
            uint32_t hi = parse_index_u32(fn->indices()[0]), lo = parse_index_u32(fn->indices()[1]);
            return mk_bv_const(BigInt::smt_div(bv_val(ps[0]), BigInt::pow2(lo)), hi - lo + 1);
        }
        if (name == smtlib::ZERO_EXTEND) return mk_bv_const(bv_val(ps[0]), w);
        if (name == smtlib::SIGN_EXTEND) return mk_bv_const(to_signed_bv(bv_val(ps[0]), ps[0]->sort()->bitvec_width()), w);
        if (name == smtlib::REPEAT) {
            uint32_t k = parse_index_u32(fn->indices()[0]), pw = ps[0]->sort()->bitvec_width();
            BigInt inner = bv_val(ps[0]), r = inner;
            for (uint32_t i = 1; i < k; ++i) r = r * BigInt::pow2(pw) + inner;
            return mk_bv_const(r, w);
        }
        if (name == smtlib::ROTATE_LEFT || name == smtlib::ROTATE_RIGHT) {
            uint32_t k = parse_index_u32(fn->indices()[0]) % w;
            BigInt a = bv_val(ps[0]);
            if (name == smtlib::ROTATE_RIGHT) k = (w - k) % w;
            return mk_bv_const(mask_bv(a * BigInt::pow2(k), w) + BigInt::smt_div(a, BigInt::pow2(w - k)), w);
        }
    }
    if ((name == smtlib::BVULT || name == smtlib::BVULE || name == smtlib::BVUGT || name == smtlib::BVUGE ||
         name == smtlib::BVSLT || name == smtlib::BVSLE || name == smtlib::BVSGT || name == smtlib::BVSGE) &&
        ps.size() == 2) {
        uint32_t pw = ps[0]->sort()->bitvec_width();
        BigInt a = eval_term_rec(ps[0], env)->as_const()->rational().numerator();
        BigInt b = eval_term_rec(ps[1], env)->as_const()->rational().numerator();
        bool r = false;
        if (name == smtlib::BVULT) r = a < b;
        else if (name == smtlib::BVULE) r = a <= b;
        else if (name == smtlib::BVUGT) r = a > b;
        else if (name == smtlib::BVUGE) r = a >= b;
        else {
            BigInt sa = to_signed_bv(a, pw), sb = to_signed_bv(b, pw);
            if (name == smtlib::BVSLT) r = sa < sb;
            else if (name == smtlib::BVSLE) r = sa <= sb;
            else if (name == smtlib::BVSGT) r = sa > sb;
            else r = sa >= sb;
        }
        return r ? th_.true_term() : th_.false_term();
    }
    if (name == smtlib::BVNEGO && ps.size() == 1) {
        uint32_t pw = ps[0]->sort()->bitvec_width();
        BigInt a = eval_term_rec(ps[0], env)->as_const()->rational().numerator();
        return (a == BigInt::pow2(pw - 1)) ? th_.true_term() : th_.false_term();
    }
    if ((name == smtlib::BVUADDO || name == smtlib::BVSADDO || name == smtlib::BVUSUBO ||
         name == smtlib::BVSSUBO || name == smtlib::BVUMULO || name == smtlib::BVSMULO ||
         name == smtlib::BVSDIVO) && ps.size() == 2) {
        uint32_t pw = ps[0]->sort()->bitvec_width();
        BigInt mod = BigInt::pow2(pw);
        BigInt max_s = BigInt::pow2(pw - 1) - BigInt(1);
        BigInt min_s = -BigInt::pow2(pw - 1);
        BigInt va = eval_term_rec(ps[0], env)->as_const()->rational().numerator();
        BigInt vb = eval_term_rec(ps[1], env)->as_const()->rational().numerator();
        BigInt sa = to_signed_bv(va, pw), sb = to_signed_bv(vb, pw);
        bool r = false;
        if (name == smtlib::BVUADDO) r = (va + vb) >= mod;
        else if (name == smtlib::BVSADDO) { BigInt s = sa + sb; r = s > max_s || s < min_s; }
        else if (name == smtlib::BVUSUBO) r = va < vb;
        else if (name == smtlib::BVSSUBO) { BigInt s = sa - sb; r = s > max_s || s < min_s; }
        else if (name == smtlib::BVUMULO) r = (va * vb) >= mod;
        else if (name == smtlib::BVSMULO) { BigInt p = sa * sb; r = p > max_s || p < min_s; }
        else r = (va == BigInt::pow2(pw - 1) && vb == mod - BigInt(1));
        return r ? th_.true_term() : th_.false_term();
    }
    if (fn->is_uninterpreted()) {
        std::vector<Term*> av;
        av.reserve(ps.size());
        for (Term* p : ps) av.push_back(eval_term_rec(p, env));
        return eval_uf(fn, av);
    }
    return default_value(t->sort());
}

Term* BvTheory::evaluate(Term* term) {
    LetEnv empty;
    return eval_term_rec(expand_definitions(th_, term), empty);
}

bool BvTheory::check_assertions(std::span<Term* const> assertions, std::string& out_error) {
    for (Term* a : assertions) {
        if (evaluate(a) != th_.true_term()) {
            out_error = "BV model check failed on assertion: " + a->to_string();
            return false;
        }
    }
    return true;
}

std::string BvTheory::format_model(std::span<Term* const>) {
    auto quote_sym = [](std::string_view s) -> std::string {
        bool need_quote = s.empty();
        for (unsigned char c : s) {
            if (!((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
                  (c >= '0' && c <= '9') || c == '_' || c == '-' ||
                  c == '+' || c == '*' || c == '/' || c == '%' ||
                  c == '?' || c == '!' || c == '.' || c == '$' ||
                  c == '~' || c == '&' || c == '^' || c == '<' ||
                  c == '>' || c == '=' || c == '@')) {
                need_quote = true;
                break;
            }
        }
        if (!need_quote) return std::string(s);
        std::string out;
        out.reserve(s.size() + 2);
        out.push_back('|');
        out.append(s);
        out.push_back('|');
        return out;
    };
    std::ostringstream os;
    os << "(\n";
    std::unordered_set<FunctionSymbol*> emitted_funs;
    auto emit_fun = [&](FunctionSymbol* fn) {
        if (!fn || !emitted_funs.insert(fn).second) return;
        if (fn->num_params() == 0) {
            Term* c = th_.term(fn);
            Term* val = evaluate(c);
            os << "  (define-fun " << quote_sym(fn->name()) << " () " << fn->return_sort()->to_string()
               << " " << val->to_string() << ")\n";
            return;
        }
        os << "  (define-fun " << quote_sym(fn->name()) << " (";
        for (size_t i = 0; i < fn->num_params(); ++i) {
            if (i > 0) os << " ";
            os << "(x!" << i << " " << fn->param_sorts()[i]->to_string() << ")";
        }
        os << ") " << fn->return_sort()->to_string() << "\n    ";
        Term* def = default_value(fn->return_sort());
        size_t closes = 0;
        if (auto it = model_uf_tables_.find(fn); it != model_uf_tables_.end()) {
            for (const auto& [args, rv] : it->second) {
                if (rv == def) continue;
                os << "(ite (and";
                for (size_t i = 0; i < args.size(); ++i) os << " (= x!" << i << " " << args[i]->to_string() << ")";
                os << ") " << rv->to_string() << " ";
                ++closes;
            }
        }
        os << def->to_string();
        for (size_t i = 0; i < closes; ++i) os << ")";
        os << ")\n";
    };
    // Emit every user-declared uninterpreted symbol first so variables/UFs referenced
    // only inside substituted or elided assertions (e.g. level-0 `(= a b)` or
    // `(= (const x) a)`) are never omitted from `(get-model)`.
    for (FunctionSymbol* fn : th_.all_declared_funs_order()) {
        if (!fn->is_uninterpreted() || fn->is_defined() || fn->is_constructor() || fn->is_selector()) continue;
        emit_fun(fn);
    }
    for (Term* c : declared_consts_) {
        if (!c->is_application()) continue;
        FunctionSymbol* fn = c->as_app()->function();
        if (fn->num_params() != 0) continue;
        std::string_view nm = fn->name();
        if (fn->is_intern() || nm.rfind("@bv", 0) == 0 || nm.rfind("@bq", 0) == 0 || nm.rfind("@fp", 0) == 0) continue;
        emit_fun(fn);
    }
    for (const auto& [fn, tbl] : model_uf_tables_) {
        (void)tbl;
        if (fn->num_params() == 0 || fn->is_intern()) continue;
        emit_fun(fn);
    }
    os << ")";
    return os.str();
}

} // namespace helix::bv
