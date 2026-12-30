#pragma once

#include "chc/engines/bit_ic3/chc_bit_ic3.hpp"
#include "sat/sat_solver_factory.hpp"
#include "theory/bv/aig.hpp"
#include "theory/bv/bitblaster.hpp"

#include <cassert>
#include <cstdint>
#include <limits>
#include <memory>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::chc::bit_ic3_detail {


using bv::AIG_FALSE;
using bv::AIG_NULL;
using bv::AIG_TRUE;
using bv::AigCnfEncoder;
using bv::AigLit;
using bv::AigMgr;
using bv::BitBlaster;
using bv::Bits;
using bv::aig_is_const;
using bv::aig_is_neg;
using bv::aig_not;
using bv::aig_var;

struct AigLimitExceeded {};

// =========================================================================
// Bit-level literal / cube / clause helpers
// =========================================================================

// BitLit encodes a state bit literal within one relation:
//   bit = lit >> 1
//   neg = (lit & 1u) != 0  (false: bit == 1, true: bit == 0)
using BitLit = uint32_t;
using Cube = std::vector<BitLit>;   // sorted conjunction of BitLits
using Clause = std::vector<BitLit>; // sorted disjunction of BitLits

inline constexpr BitLit mk_bit_lit(uint32_t bit, bool neg) noexcept {
    return (bit << 1u) | (neg ? 1u : 0u);
}
inline constexpr uint32_t bit_lit_var(BitLit l) noexcept { return l >> 1u; }
inline constexpr bool bit_lit_is_neg(BitLit l) noexcept { return (l & 1u) != 0u; }
inline constexpr BitLit bit_lit_neg(BitLit l) noexcept { return l ^ 1u; }


inline uint64_t compute_sig(const std::vector<BitLit>& lits) noexcept {
    uint64_t sig = 0;
    for (BitLit l : lits) {
        sig |= (uint64_t{1} << (l & 63u));
    }
    return sig;
}


inline Clause negate_cube(const Cube& c) {
    Clause out;
    out.reserve(c.size());
    for (BitLit l : c) out.push_back(bit_lit_neg(l));
    std::sort(out.begin(), out.end());
    return out;
}


inline Cube negate_clause(const Clause& cl) {
    Cube out;
    out.reserve(cl.size());
    for (BitLit l : cl) out.push_back(bit_lit_neg(l));
    std::sort(out.begin(), out.end());
    return out;
}


inline bool clause_subsumes(const Clause& a, uint64_t sig_a,
                     const Clause& b, uint64_t sig_b) noexcept {
    if (a.size() > b.size()) return false;
    if ((sig_a & ~sig_b) != 0) return false;
    if (a.empty()) return true;
    size_t i = 0;
    size_t j = 0;
    while (i < a.size() && j < b.size()) {
        if (a[i] == b[j]) {
            ++i;
            ++j;
        } else if (a[i] > b[j]) {
            ++j;
        } else {
            return false;
        }
    }
    return i == a.size();
}

// 3-valued Kleene logic: 0 = FALSE, 1 = TRUE, 2 = X (unknown)

inline constexpr uint8_t not3(uint8_t v) noexcept {
    return (v == 2u) ? 2u : static_cast<uint8_t>(v ^ 1u);
}

inline constexpr uint8_t and3(uint8_t a, uint8_t b) noexcept {
    if (a == 0u || b == 0u) return 0u;
    if (a == 1u && b == 1u) return 1u;
    return 2u;
}

inline uint64_t bv_mask_u64(uint32_t w) noexcept {
    assert(w >= 1u && w <= 64u);
    return (w == 64u) ? ~uint64_t{0} : ((uint64_t{1} << w) - uint64_t{1});
}

inline uint64_t bv_sign_bit_u64(uint32_t w) noexcept {
    assert(w >= 1u && w <= 64u);
    return uint64_t{1} << (w - 1u);
}

inline bool bv_sle_u64(uint64_t a, uint64_t b, uint32_t w) noexcept {
    uint64_t s = bv_sign_bit_u64(w);
    return (a ^ s) <= (b ^ s);
}

inline uint64_t splitmix64(uint64_t& state) noexcept {
    uint64_t z = (state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

// Pure BV/Bool validation and term-level COI (defined in chc_bit_ic3_encode.cpp)
bool is_pure_bv_bool_sort(const Sort* s) noexcept;
bool validate_pure_bv_bool_term(const Term* root,
                                std::unordered_set<const Term*>& visited,
                                std::unordered_set<const FunctionSymbol*>& visited_defs,
                                std::string* reason);
std::vector<std::vector<bool>> compute_live_params(const ChcProblem& prob,
                                                   uint32_t max_or_branches);

class ClauseBitBlaster;

enum class WordPredKind : uint8_t {
    Eq = 0,       // p1 == p2
    Ule = 1,      // bvule(p1, p2)
    Sle = 2,      // bvsle(p1, p2)
    ConstUle = 3, // bvule(p1, bound)
    ConstUge = 4, // bvule(bound, p1)
    ConstSle = 5, // bvsle(p1, bound)
    ConstSge = 6, // bvsle(bound, p1)
    AddEq = 7,    // bvadd(p1, p2) == p3
    AddSle = 8,   // bvsle(bvadd(p1, p2), p3)
    SleAdd = 9,   // bvsle(p3, bvadd(p1, p2))
};

enum class PcGuardMode : uint8_t {
    None = 0,      // unconditional pred
    ExcludePc = 1, // (~pc_cube) => pred  (i.e. pc_cube \/ pred)
    RequirePc = 2, // pc_cube => pred     (i.e. (~pc_cube) \/ pred)
};

struct WordLemma {
    WordPredKind kind = WordPredKind::Eq;
    uint32_t param1 = 0; // original parameter index
    uint32_t param2 = 0; // second original parameter index (for Eq/Ule/Sle/Add*)
    uint32_t width = 0;
    uint64_t bound = 0;  // masked w-bit constant (for Const*)
    PcGuardMode pc_mode = PcGuardMode::None;
    Cube pc_cube;
    uint32_t param3 = 0; // third original parameter index (for AddEq/AddSle/SleAdd)
};

struct PcReachDomain {
    std::vector<Cube> reachable_mode_cubes; // disjunction of reachable PC cubes
};

// =========================================================================
// Native Bit-Level IC3 / PDR Engine Implementation
// =========================================================================

class BitIc3Engine {
public:

    BitIc3Engine(const ChcProblem& prob,
                 const BitIc3Config& cfg,
                 const TimeoutHandler* timeout);
    BitIc3Result run();

private:
    static constexpr uint32_t kInfLevel = std::numeric_limits<uint32_t>::max();

    struct ParamLayout {
        bool is_bool = false;
        uint32_t width = 1;
        uint32_t orig_bit_offset = 0;
    };

    struct OrigBitInfo {
        uint32_t param_idx = 0;
        uint32_t local_bit = 0;
    };

    struct BodySlotRef {
        uint32_t rel_id = 0;
        uint32_t slot = 0;
    };

    struct SlotFactEntry {
        uint32_t primary_fact_idx = 0;
        int32_t sel_lit = 0;
    };

    struct AigBitOwner {
        uint32_t rel_id = UINT32_MAX;
        uint32_t slot = 0;
        uint32_t bit_idx = 0;
    };

    struct RelLayout {
        uint32_t rel_id = 0;
        uint32_t orig_num_bits = 0;
        uint32_t num_bits = 0;
        uint32_t max_body_mult = 1;
        bool has_self_loop = false;
        bool has_sat_fact = false;
        bool reaches_query = true;
        bool fwd_reachable = true;

        std::vector<ParamLayout> params;
        std::vector<OrigBitInfo> orig_bit_info;
        std::vector<uint32_t> orig_to_live;
        std::vector<uint32_t> live_to_orig;

        // Per body slot s in [0 .. max_body_mult - 1]:
        std::vector<std::vector<AigLit>> slot_aig;
        std::vector<std::vector<int32_t>> slot_sat;
        std::vector<int32_t> slot_active_lit;
        std::vector<int32_t> slot_init_any_lit;
        std::vector<std::vector<SlotFactEntry>> slot_facts;

        // Next-state (head of transitions):
        std::vector<AigLit> nxt_aig;
        std::vector<int32_t> nxt_sat;
        std::vector<uint32_t> bit_activity;

        int32_t trans_to_lit = 0;
        std::vector<uint32_t> fact_subs;      // primary fact_subs_ indices (slot 0)
        std::vector<uint32_t> incoming_trans; // trans_subs_ indices
        std::vector<uint32_t> query_subs;     // query_subs_ indices mentioning rel_id
    };

    struct FactSub {
        uint32_t orig_clause_id = 0;
        uint32_t head_rel = 0;
        int32_t sel_lit = 0;
        AigLit guard_aig = AIG_TRUE;
        std::vector<AigLit> head_bits;
    };

    struct TransSub {
        uint32_t orig_clause_id = 0;
        std::vector<BodySlotRef> body_slots;
        uint32_t head_rel = 0;
        int32_t sel_lit = 0;
        AigLit guard_aig = AIG_TRUE;
        std::vector<AigLit> head_bits;
    };

    struct QuerySub {
        uint32_t orig_clause_id = 0;
        std::vector<BodySlotRef> body_slots;
        int32_t sel_lit = 0;
        AigLit guard_aig = AIG_TRUE;
    };

    struct ClauseEntry {
        Clause lits;
        uint64_t sig = 0;
    };

    struct Predecessor {
        uint32_t orig_clause_id = 0;
        uint32_t trans_sub_idx = 0;
        std::vector<uint32_t> rel_ids;
        std::vector<uint32_t> slots;
        std::vector<Cube> cubes;
        std::vector<std::vector<uint8_t>> full_states;
        std::vector<int32_t> fired_fact_subs; // primary fact_sub index per slot if level == 0
    };

    struct ReachWitness {
        uint32_t rel_id = 0;
        uint32_t orig_clause_id = 0;
        std::vector<uint8_t> state; // live state bits
        std::vector<uint32_t> child_witnesses;
    };

    struct BranchWait {
        int32_t parent_pob = -1; // -1 for root query branch
        bool is_query = false;
        bool cancelled = false;
        uint32_t sub_idx = 0;      // query_sub_idx or trans_sub_idx
        uint32_t target_level = 0; // parent_pob level (or k for root query)
        std::vector<uint32_t> child_rels;
        std::vector<Cube> child_cubes;
        std::vector<int32_t> child_witnesses; // -1 if unresolved
    };

    struct PobNode {
        uint32_t level = 0;
        uint32_t rel_id = 0;
        Cube cube;
        uint32_t prio = 0;
        int32_t parent_branch = -1; // -1 if detached
        uint32_t branch_slot = 0;
    };

    struct PobQueueItem {
        uint32_t level = 0;
        uint32_t cube_size = 0;
        uint32_t prio = 0;
        uint32_t pob_idx = 0;
        bool operator>(const PobQueueItem& o) const noexcept {
            if (level != o.level) return level > o.level;
            if (cube_size != o.cube_size) return cube_size > o.cube_size;
            return prio > o.prio;
        }
    };

    std::string timeout_reason() const {
        if (timeout_ && timeout_->is_cancelled()) return "cancelled";
        return "timeout";
    }

    bool check_timed_out() {
        if (timed_out_) return true;
        if (timeout_ && timeout_->is_termination_requested()) {
            timed_out_ = true;
            return true;
        }
        return false;
    }

    int32_t to_slot_sat(uint32_t r, uint32_t s, BitLit l) const noexcept {
        int32_t v = rels_[r].slot_sat[s][bit_lit_var(l)];
        return bit_lit_is_neg(l) ? -v : v;
    }

    int32_t to_cur_sat(uint32_t r, BitLit l) const noexcept {
        return to_slot_sat(r, 0, l);
    }

    int32_t to_nxt_sat(uint32_t r, BitLit l) const noexcept {
        int32_t v = rels_[r].nxt_sat[bit_lit_var(l)];
        return bit_lit_is_neg(l) ? -v : v;
    }

    int sat_solve() {
        if (timeout_ && timeout_->is_termination_requested()) {
            timed_out_ = true;
            return SatSolver::UNKNOWN;
        }
        ++sat_calls_;
        int r = sat_->solve();
        if (timeout_) timeout_->charge_resource(8ULL);
        if (r == SatSolver::UNKNOWN) timed_out_ = true;
        return r;
    }

    void maybe_simplify_sat() {
        if (tmp_vars_since_simplify_ >= 4000) {
            tmp_vars_since_simplify_ = 0;
            (void)sat_->simplify();
        }
    }

    static bool state_satisfies_cube(const std::vector<uint8_t>& st, const Cube& cube) noexcept {
        for (BitLit l : cube) {
            uint8_t v = st[bit_lit_var(l)];
            bool holds = bit_lit_is_neg(l) ? (v == 0u) : (v == 1u);
            if (!holds) return false;
        }
        return true;
    }

    bool param_all_bits_live(uint32_t r, uint32_t p) const noexcept {
        const RelLayout& rl = rels_[r];
        const ParamLayout& pl = rl.params[p];
        for (uint32_t lb = 0; lb < pl.width; ++lb) {
            if (rl.orig_to_live[pl.orig_bit_offset + lb] == UINT32_MAX) return false;
        }
        return true;
    }

    // Encoding, COI pruning & AIG sweeping (chc_bit_ic3_encode.cpp)
    void register_aig_owner(std::vector<AigBitOwner>& tbl,
                            AigLit pos_aig,
                            uint32_t r,
                            uint32_t s,
                            uint32_t bit_idx);
    void encode_guarded_bit_eq(int32_t sel_lit, int32_t target_sat, AigLit aig_val);
    void bind_body_args_slot(const RelApp& body_app,
                             uint32_t slot,
                             const std::vector<std::vector<bool>>& live_params,
                             ClauseBitBlaster& cbb,
                             std::unordered_set<TermVariable*>& body_bound_vars,
                             std::vector<std::tuple<uint32_t, uint32_t, uint32_t, Term*>>& extra_body_eqs);
    AigLit clone_aig_lit(AigLit root, std::unordered_map<AigLit, AigLit>& memo);
    void prune_unreachable_relations();
    bool prune_dead_state_bits_coi(const std::vector<AigBitOwner>& raw_owner,
                                   const std::vector<std::vector<bool>>& live_params,
                                   BitIc3Result& res);
    void sweep_aigs();
    bool finish_trivially_safe(BitIc3Result& res);
    bool encode_problem(BitIc3Result& res);

    // Ternary simulation, core SAT queries & MIC/CTG (chc_bit_ic3.cpp)
    void extract_reduced_cubes_multi(const std::vector<BodySlotRef>& body_slots,
                                     AigLit guard_aig,
                                     const std::vector<AigLit>* head_bits,
                                     const Cube* target_cube,
                                     std::vector<Cube>& out_cubes,
                                     std::vector<std::vector<uint8_t>>* out_full_states);
    int32_t find_cached_witness(uint32_t r, const Cube& cube) const noexcept;
    int32_t add_witness(uint32_t r,
                        uint32_t orig_clause_id,
                        std::vector<uint8_t> state,
                        std::vector<uint32_t> children);
    int check_init_intersects(uint32_t r,
                              const Cube& cube,
                              int32_t* out_fired_fact = nullptr,
                              std::vector<uint8_t>* out_state = nullptr);
    int32_t try_find_reach_witness(uint32_t r, const Cube& cube);
    bool fix_init_disjoint(uint32_t r, Cube& core, const Cube& full_cube);
    int check_rel_ind(uint32_t level,
                      uint32_t r,
                      const Cube& cube,
                      bool assume_neg_cube,
                      Cube* out_core,
                      Predecessor* out_pred);
    uint32_t highest_syntactically_blocked_level(uint32_t level, uint32_t r, const Cube& cube) const;
    bool is_clause_subsumed_at_or_above(uint32_t min_level,
                                        uint32_t r,
                                        const Clause& cl,
                                        uint64_t sig) const;
    void add_clause_to_sat(uint32_t level, uint32_t r, const Clause& cl);
    void add_lemma(uint32_t level, uint32_t r, const Clause& cl, bool bump_activity = true);
    uint32_t push_blocked_cube(uint32_t base_level, uint32_t r, Cube& cube);
    bool down_ctg(uint32_t level, uint32_t r, Cube& trial, uint32_t depth);
    void generalize_mic(uint32_t level, uint32_t r, Cube& cube, uint32_t depth);

    // CEX replay, clause simplification & invariant reconstruction (chc_bit_ic3_reconstruct.cpp)
    std::vector<Term*> decode_live_state_to_ground_args(uint32_t r,
                                                        const std::vector<uint8_t>& live_bits);
    int32_t replay_trans_witness(uint32_t trans_sub_idx,
                                 const std::vector<int32_t>& child_witnesses,
                                 const Cube& target_cube);
    bool finish_cex_from_query_witnesses(uint32_t query_sub_idx,
                                         const std::vector<int32_t>& child_witnesses,
                                         BitIc3Result& res);
    static uint64_t compute_var_sig(const Clause& cl) noexcept;
    static bool check_self_subsuming_res(const Clause& a,
                                         const Clause& b,
                                         BitLit& out_neg_lit) noexcept;
    static void simplify_bit_clauses(std::vector<Clause>& clauses);
    Term* mk_extract_term(Term* bv_var, uint32_t hi, uint32_t lo);
    Term* mk_bv_not_term(Term* bv_term);
    Term* reconstruct_bv_param_group(TermVariable* var,
                                     uint32_t width,
                                     const std::vector<std::pair<uint32_t, bool>>& bit_reqs,
                                     bool is_conj);
    Term* reconstruct_cube_conj(uint32_t r, const Cube& cube);
    Term* reconstruct_clause(uint32_t r, const Clause& cl);
    Term* reconstruct_word_pred(uint32_t r, const WordLemma& wl);
    Term* reconstruct_rel_invariant(uint32_t r, std::vector<Clause> clauses);
    bool build_solution_from_fixedpoint(uint32_t fp_level, BitIc3Result& res);

    // Unit, equiv, PC-mode word, general word Houdini & rollout (chc_bit_ic3_houdini.cpp)
    bool run_unit_houdini(BitIc3Result& res);
    bool run_equiv_houdini(BitIc3Result& res);
    Bits extract_param_aig_bits(uint32_t r,
                                uint32_t p,
                                const std::vector<AigLit>& state_aig) const;
    uint64_t eval_param_u64(uint32_t r,
                            uint32_t p,
                            const std::vector<uint8_t>& live_state) const noexcept;
    bool eval_word_lemma_on_state(uint32_t r,
                                  const WordLemma& wl,
                                  const std::vector<uint8_t>& live_state) const noexcept;
    AigLit build_word_lemma_aig(uint32_t r,
                                const WordLemma& wl,
                                const std::vector<AigLit>& state_aig);
    bool run_pc_mode_word_houdini(BitIc3Result& res, std::vector<bool>& handled_rels);
    bool run_forward_witness_rollout(BitIc3Result& res);
    bool run_word_houdini(BitIc3Result& res, const std::vector<bool>& skip_rels);

    // Nonlinear BMC & main IC3/PDR loop (chc_bit_ic3.cpp)
    bool run_nonlinear_bmc(BitIc3Result& res);
    void run_ic3(BitIc3Result& res);

    const ChcProblem& prob_;
    Theory& th_;
    BitIc3Config cfg_;
    const TimeoutHandler* timeout_ = nullptr;

    AigMgr aig_;
    BitBlaster bb_;
    std::unique_ptr<SatSolver> sat_;
    std::unique_ptr<AigCnfEncoder> enc_;

    std::vector<RelLayout> rels_;
    std::vector<FactSub> fact_subs_;
    std::vector<TransSub> trans_subs_;
    std::vector<QuerySub> query_subs_;

    // Maps (aig_var - 2) -> (rel_id, slot, compact_bit_idx) for live body AIG inputs.
    std::vector<AigBitOwner> aig_node_owner_;

    // Reusable COI scratch buffers for ternary simulation.
    std::vector<uint32_t> coi_mark_;
    std::vector<uint32_t> node_to_coi_;
    uint32_t coi_gen_ = 0;

    int32_t bad_any_lit_ = 0;
    std::vector<int32_t> act_f_;
    uint32_t max_frame_ = 0;
    uint32_t total_state_bits_ = 0;
    uint32_t pruned_state_bits_ = 0;
    uint32_t aig_nodes_merged_ = 0;

    // Delta frames: frames_[level][rel_id] for 1 <= level <= max_frame_.
    std::vector<std::vector<std::vector<ClauseEntry>>> frames_;
    std::vector<std::vector<ClauseEntry>> inf_clauses_;
    std::vector<std::vector<WordLemma>> word_inf_lemmas_;
    std::vector<PcReachDomain> pc_reach_modes_;

    // Houdini cached summaries (populated by run_unit_houdini for equiv & word Houdini).
    std::vector<bool> houdini_reachable_;
    std::vector<std::vector<uint8_t>> houdini_unit_domain_;
    std::vector<std::vector<uint8_t>> init_domain_;
    std::vector<std::vector<std::vector<uint8_t>>> init_samples_;

    // Concrete reachability witness cache & active nonlinear POB/branch trees.
    std::vector<ReachWitness> witnesses_;
    std::vector<std::vector<uint32_t>> rel_witnesses_;
    std::vector<PobNode> pobs_;
    std::vector<BranchWait> branches_;

    uint32_t lemmas_learned_ = 0;
    uint32_t word_lemmas_learned_ = 0;
    uint64_t sat_calls_ = 0;
    uint32_t tmp_vars_since_simplify_ = 0;
    bool timed_out_ = false;
};

} // namespace helix::chc::bit_ic3_detail
