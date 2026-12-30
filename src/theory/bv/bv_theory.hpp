#pragma once

#include "logic/bigint.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "sat/sat_solver.hpp"
#include "theory/bv/aig.hpp"
#include "theory/bv/bitblaster.hpp"
#include "theory/bv/bv_array_solver.hpp"
#include "theory/bv/bv_fun_solver.hpp"
#include "theory/bv/bv_rewriter.hpp"
#include "theory/bv/bv_val_key.hpp"
#include "theory/bv/merge_table.hpp"
#include "theory/fp/fp_word_blaster.hpp"
#include "util/logger.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <memory>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::bv {

enum class BvResult : uint8_t {
    UNSAT = 0,
    UNKNOWN = 1,
    SAT = 2,
    UNSUPPORTED = 3, // fall back to bv_to_int + DPLLEngine
};

// Self-contained CNF export of a pure QF_BV problem (assertions + BV objectives + declared
// nullary Bool/BV symbols) produced by BvTheory::export_pure_bv_cnf.
struct PureBvCnfExport {
    int32_t num_vars = 0;
    // IPASIR clause stream: each clause is a sequence of non-zero literals terminated by 0.
    std::vector<int32_t> cnf_stream;
    // Per-objective SAT literals ordered LSB (index 0) to MSB (index w - 1).
    std::vector<std::vector<int32_t>> obj_lits;
    // User-declared nullary Bool constants mapped to their SAT literal.
    std::vector<std::pair<FunctionSymbol*, int32_t>> bool_consts;
    // User-declared nullary BitVec constants mapped to SAT literals (LSB .. MSB).
    std::vector<std::pair<FunctionSymbol*, std::vector<int32_t>>> bv_consts;
    bool trivially_unsat = false;
    bool timed_out = false;
};

// Standalone incremental bit-blasting BV + UF + Array theory solver (inspired by Bitwuzla).
// Supports:
//   - Pluggable external SAT backend ("cadical", optional "kissat"/"cms")
//   - BV/Core/Array algebraic rewriting + scoped variable substitution
//   - Hash-consed AIG with 1-level local simplification + XOR/ITE Tseitin encoding
//   - Incremental Level Mode (reuses AIG, Tseitin clauses, theory lemmas, and learnt clauses across push/pop)
//   - Native IPASIR unsat cores & unsat assumptions
//   - O(w log w) barrel shifters for bvshl / bvlshr / bvashr
//   - Exact restoring binary division & SMT-LIB 2 signed div/rem/mod
//   - Indexed lazy CEGAR refinement for UF congruence, uninterpreted sorts, and Array read-over-write/extensionality
class BvTheory {
public:
    BvTheory(Theory& th, LogProxy& logger, TerminationRequest* term_req = nullptr);
    ~BvTheory();

    // Check if all terms fit cleanly inside QF_BV / QF_ABV / QF_UFBV / QF_AUFBV.
    static bool can_handle(const Theory& th,
                           std::span<Term* const> assertions,
                           std::span<Term* const> assumptions);

    // Incremental assertion stack notifications (matching solver push/pop scopes).
    void push();
    void pop(uint32_t levels = 1);

    // Incremental solve over the active assertions + per-call assumptions.
    // `assertion_names` (optional) maps assertion index -> :named label for unsat cores.
    BvResult solve(std::span<Term* const> assertions,
                   std::span<const size_t> assertion_marks,
                   std::span<const std::string> assertion_names,
                   std::span<Term* const> assumptions,
                   std::string_view backend,
                   bool track_cores,
                   bool track_assumptions);

    // Convenience overload preserving simple call sites.
    BvResult solve(std::span<Term* const> assertions,
                   std::span<Term* const> assumptions,
                   std::string_view backend);

    // One-shot pure QF_BV bit-blasting export for multi-objective boxed BV optimization.
    // Runs pure-BV preprocessing, eagerly blasts all BV operators (including wide mul/div/rem),
    // and records an immutable IPASIR CNF stream plus objective and constant bit literals.
    // Returns false if the input falls outside pure QF_BV (caller should fall back).
    bool export_pure_bv_cnf(std::span<Term* const> assertions,
                            std::span<Term* const> objectives,
                            PureBvCnfExport& out);

    void reset();

    // Query unsat core names / unsat assumptions after UNSAT
    const std::vector<std::string>& unsat_core_names() const noexcept { return unsat_core_names_; }
    const std::vector<Term*>& unsat_assumptions() const noexcept { return unsat_assumptions_; }

    // Model queries after SAT
    Term* evaluate(Term* term);
    std::string format_model(std::span<Term* const> assertions);
    bool check_assertions(std::span<Term* const> assertions, std::string& out_error);
    std::string_view active_backend() const noexcept { return sat_ ? sat_->name() : ""; }
    const std::unordered_set<Term*, TermPtrHash, TermPtrEq>& declared_consts() const noexcept { return declared_consts_; }
    const std::unordered_map<FunctionSymbol*, std::vector<std::pair<std::vector<Term*>, Term*>>>& model_uf_tables() const noexcept { return model_uf_tables_; }
    const fp::FpWordBlaster& fp_word_blaster() const noexcept { return word_blaster_; }
    Term* default_value_for(Sort* s) { return default_value(s); }
    const fp::FpWordBlaster& word_blaster() const noexcept { return word_blaster_; }
    size_t merge_table_count() const noexcept { return bv_merge_.merge_count(); }
    uint32_t cur_level() const noexcept { return cur_level_; }
    bool has_synced_state() const noexcept { return sat_ != nullptr || !synced_assertions_.empty(); }
    size_t synced_assertion_count() const noexcept { return synced_assertions_.size(); }
    bool is_prefix_synced(std::span<Term* const> assertions) const noexcept {
        if (!sat_ || synced_assertions_.empty() || synced_assertions_.size() > assertions.size()) {
            return false;
        }
        return synced_assertions_.front().orig == assertions.front() &&
               synced_assertions_.back().orig == assertions[synced_assertions_.size() - 1];
    }
    void set_elim_bvudiv(bool v) noexcept { elim_bvudiv_ = v; }
    bool elim_bvudiv() const noexcept { return elim_bvudiv_; }
    void set_sat_profile(std::string_view p) { sat_profile_ = std::string(p); }
    const std::string& sat_profile() const noexcept { return sat_profile_; }
    void set_lrat_mode(bool enabled) noexcept { lrat_mode_ = enabled; }
    bool lrat_mode() const noexcept { return lrat_mode_; }
    const std::string& last_lrat_proof() const noexcept { return last_lrat_proof_; }
    const std::vector<std::pair<uint64_t, std::vector<int32_t>>>& traced_original_clauses() const;
    const std::vector<int32_t>& last_sat_assumptions() const noexcept { return last_sat_assumptions_; }

private:
    struct LitClauseHash {
        size_t operator()(const std::vector<AigLit>& c) const noexcept {
            size_t h = c.size() * 0x9e3779b97f4a7c15ULL;
            for (AigLit l : c) {
                h ^= static_cast<size_t>(l) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            }
            return h;
        }
    };
    struct IteOpaqueEntry {
        Term* ite_term;
        AigLit cond;
        Term* then_term;
        Term* else_term;
    };
    struct SyncedAssertion {
        Term* orig = nullptr;
        uint32_t level = 0;
        int32_t core_act = 0; // non-zero when track_cores is enabled
        std::string name;
    };

    using LetEnv = std::unordered_map<TermVariable*, Term*>;

    void ensure_initialized(std::string_view backend, bool track_cores);
    int32_t get_level_act(uint32_t level);
    BvResult run_level0_preproc(std::vector<Term*>& work,
                                std::vector<bool>& skip_assert,
                                std::vector<bool>& is_subst_def,
                                bool can_elide,
                                bool run_elim_lambda,
                                std::string_view skeleton_backend);
    void merge_top_bv_equalities(const std::vector<Term*>& work,
                                 std::vector<bool>& skip_assert,
                                 const std::vector<bool>& is_subst_def,
                                 bool can_elide);
    void check_timeout() {
        if (term_req_ && (++work_steps_ & 4095u) == 0 && term_req_->is_termination_requested()) {
            throw BvTimeout{};
        }
    }

    // AIG construction (recursive with memoization on closed terms)
    AigLit encode_bool(Term* t, const LetEnv& env);
    Bits encode_bv(Term* t, const LetEnv& env);
    void preencode_closed_dag(Term* root);
    Term* expand_let_env(Term* p, const LetEnv& env);
    void encode_fp_term(Term* t, const LetEnv& env);
    void encode_rm_term(Term* t, const LetEnv& env);
    void flush_fp_valid_lemmas();
    void assert_deferred_fp_valid_lits();
    void on_fp_leaf(Term* leaf);
    Term* eval_fp_from_sat(Term* t);
    Term* eval_rm_from_sat(Term* t);
    Term* make_nth_finite_val(uint64_t idx, Sort* s);
    void cache_bool(Term* t, AigLit lit);
    void cache_bv(Term* t, const Bits& bits);
    void cache_opaque(Term* t, Term* can);
    bool has_scoped_bv_merge() const noexcept {
        return !bv_merge_marks_.empty() && bv_merge_.merge_count() > bv_merge_marks_.front();
    }
    Term* canonicalize_opaque(Term* t, const LetEnv& env);
    AigLit mk_term_eq(Term* a, Term* b, const LetEnv& env);
    AigLit mk_opaque_eq(Term* a, Term* b);
    AigLit mk_term_eq_encoded(Term* a, Term* b);
    AigLit mk_term_neq_encoded(Term* a, Term* b);
    void register_uf_app(Term* t, FunctionSymbol* fn);
    void register_select(Term* sel_t, Term* arr_t, Term* idx_t);
    Term* get_or_create_select_term(Term* arr_t, Term* idx_t);
    void register_opaque_term(Term* t);

    // Lazy CEGAR refinement over the current SAT model (indexed by UF representative!)
    bool refine_model();
    void build_model_tables();
    bool resolve_model_collisions();

    // Model evaluation helpers
    Term* eval_term_rec(Term* t, const LetEnv& env);
    Term* eval_term_rec_uncached(Term* t, const LetEnv& env);
    Term* eval_uf(FunctionSymbol* fn, const std::vector<Term*>& args);
    Term* eval_array_select(Term* arr_val, Term* idx_val);
    Term* mk_bv_const(const BigInt& val, uint32_t width) const;
    Term* default_value(Sort* s);

    Theory& th_;
    LogProxy& logger_;
    TerminationRequest* term_req_;

    std::unique_ptr<SatSolver> sat_;
    std::string backend_name_;
    bool core_mode_ = false;
    std::unique_ptr<AigMgr> aig_;
    std::unique_ptr<BitBlaster> bb_;
    std::unique_ptr<AigCnfEncoder> enc_;
    BvRewriter rewriter_;
    fp::FpWordBlaster word_blaster_;
    std::vector<AigLit> deferred_fp_valid_lits_;
    bool in_model_query_ = false;
    uint32_t fp_wb_depth_ = 0;
    bool eager_fp_probe_ = false;
    bool fp_probe_exhausted_ = false;
    uint32_t eager_fp_wide_cnt_ = 0;

    // Incremental assertion stack state
    uint32_t cur_level_ = 0;
    std::vector<int32_t> level_acts_; // level -> SAT activation literal (0 = disabled/unallocated)
    std::vector<SyncedAssertion> synced_assertions_;
    std::vector<size_t> synced_marks_;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> subst_map_;
    std::vector<Term*> subst_undo_;
    std::vector<size_t> subst_marks_;
    MergeTable bv_merge_;
    std::vector<std::string> unsat_core_names_;
    std::vector<Term*> unsat_assumptions_;

    // Caches (for closed terms, i.e., env.empty())
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> expanded_closed_cache_;
    std::unordered_map<Term*, AigLit, TermPtrHash, TermPtrEq> bool_cache_;
    std::unordered_map<Term*, Bits, TermPtrHash, TermPtrEq> bv_cache_;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> opaque_cache_;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> eval_memo_;
    std::unordered_map<TermPairKey, std::pair<Bits, Bits>, TermPairHash> udiv_rem_cache_;
    struct SignedDivCacheEntry {
        AigLit sa;
        AigLit sb;
        Bits uq;
        Bits ur;
    };
    enum class LazyBvOp : uint8_t { MUL, UDIV, UREM, SDIV, SREM, SMOD, UMULO, SMULO };
    struct LazyBvOpKey {
        LazyBvOp op;
        uint32_t width;
        Bits a_bits;
        Bits b_bits;
        bool operator==(const LazyBvOpKey& o) const noexcept {
            return op == o.op && width == o.width && a_bits == o.a_bits && b_bits == o.b_bits;
        }
    };
    struct BitsHash {
        static size_t mix(size_t h, const Bits& bs) noexcept {
            h ^= bs.size() * 0x9e3779b97f4a7c15ULL;
            for (AigLit l : bs) {
                h ^= static_cast<size_t>(static_cast<uint32_t>(l)) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            }
            return h;
        }
    };
    struct LazyBvOpKeyHash {
        size_t operator()(const LazyBvOpKey& k) const noexcept {
            size_t h = (static_cast<size_t>(k.op) << 32) ^ k.width;
            h = BitsHash::mix(h, k.a_bits);
            return BitsHash::mix(h, k.b_bits);
        }
    };
    struct BitsPairKey {
        Bits a_bits;
        Bits b_bits;
        bool operator==(const BitsPairKey& o) const noexcept {
            return a_bits == o.a_bits && b_bits == o.b_bits;
        }
    };
    struct BitsPairKeyHash {
        size_t operator()(const BitsPairKey& k) const noexcept {
            return BitsHash::mix(BitsHash::mix(0, k.a_bits), k.b_bits);
        }
    };
    struct LazyBvOpEntry {
        LazyBvOp op;
        uint32_t width;
        Bits a_bits;
        Bits b_bits;
        Bits out_bits;
        uint64_t word_lemma_mask = 0;
        uint32_t core_lemma_mask = 0;
        uint16_t val_inst_cnt = 0;
        uint16_t val_inst_sq_cnt = 0;
        uint8_t cheap_rounds = 0;
        bool sq_blasted = false;
        bool blasted = false;
    };

    Bits encode_lazy_bv_op(LazyBvOp op, uint32_t w, Bits a_bits, Bits b_bits);
    bool refine_lazy_bv_ops(const std::function<bool(const std::vector<AigLit>&)>& emit);
    Bits blast_lazy_bv_op(const LazyBvOpEntry& e);

    std::unordered_map<TermPairKey, SignedDivCacheEntry, TermPairHash> sdiv_rem_cache_;
    std::vector<LazyBvOpEntry> lazy_bv_ops_;
    std::unordered_map<LazyBvOpKey, size_t, LazyBvOpKeyHash> lazy_bv_op_map_;
    std::unordered_map<BitsPairKey, std::pair<Bits, Bits>, BitsPairKeyHash> lazy_udiv_rem_bits_;
    std::unordered_map<BitsPairKey, SignedDivCacheEntry, BitsPairKeyHash> lazy_sdiv_rem_bits_;
    std::unordered_map<TermPairKey, AigLit, TermPairHash> opaque_eq_cache_;
    std::vector<TermPairKey> opaque_eq_list_;
    std::vector<size_t> bv_merge_marks_;
    std::vector<Term*> bool_cache_undo_;
    std::vector<size_t> bool_cache_marks_;
    std::vector<Term*> bv_cache_undo_;
    std::vector<size_t> bv_cache_marks_;
    std::vector<Term*> opaque_cache_undo_;
    std::vector<size_t> opaque_cache_marks_;
    std::vector<TermPairKey> udiv_rem_undo_;
    std::vector<size_t> udiv_rem_marks_;
    std::vector<TermPairKey> sdiv_rem_undo_;
    std::vector<size_t> sdiv_rem_marks_;

    // Tracked UF / Array / Opaque terms (delegated to standalone BvFunSolver & BvArraySolver)
    BvFunSolver fun_solver_;
    BvArraySolver array_solver_;
    std::vector<IteOpaqueEntry> ite_opaque_apps_;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> ite_opaque_seen_;
    std::vector<Term*> opaque_terms_;
    std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq> opaque_id_;
    std::unordered_set<std::vector<AigLit>, LitClauseHash> emitted_lemmas_;
    std::unordered_map<Term*, std::pair<uint32_t, BvValKey>, TermPtrHash, TermPtrEq> round_val_cache_;
    uint32_t round_val_gen_ = 1;
    uint32_t fresh_ctr_ = 0;
    uint64_t work_steps_ = 0;

    // Built model data (populated on SAT)
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> model_opaque_vals_;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> model_sls_vals_;
    bool sls_active_ = false;
    bool elim_bvudiv_ = false;
    bool lrat_mode_ = false;
    bool sat_lrat_active_ = false;
    std::string last_lrat_proof_;
    std::vector<int32_t> last_sat_assumptions_;
    std::string sat_profile_ = "default";
    std::unordered_map<FunctionSymbol*, std::vector<std::pair<std::vector<Term*>, Term*>>> model_uf_tables_;
    std::unordered_map<Term*, std::vector<std::pair<Term*, Term*>>, TermPtrHash, TermPtrEq> model_arr_entries_;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> model_arr_defaults_;
    std::unordered_map<Sort*, Term*> model_sort_defaults_;
    uint32_t model_u_ctr_ = 0;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> declared_consts_;
};

} // namespace helix::bv
