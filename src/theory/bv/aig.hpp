#pragma once

#include "sat/sat_solver.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <unordered_map>
#include <vector>

namespace helix::bv {

struct BvTimeout {};

// Signed AIG literal:
//    0 = invalid/null
//   +1 = constant TRUE
//   -1 = constant FALSE
//   +k (k >= 2) = node (k - 2)
//   -k (k >= 2) = negation of node (k - 2)
using AigLit = int32_t;

inline constexpr AigLit AIG_NULL = 0;
inline constexpr AigLit AIG_TRUE = 1;
inline constexpr AigLit AIG_FALSE = -1;

inline constexpr AigLit aig_not(AigLit a) noexcept { return -a; }
inline constexpr bool aig_is_neg(AigLit a) noexcept { return a < 0; }
inline constexpr int32_t aig_var(AigLit a) noexcept { return a < 0 ? -a : a; }
inline constexpr bool aig_is_const(AigLit a) noexcept { return a == AIG_TRUE || a == AIG_FALSE; }

// Hash-consed And-Inverter Graph manager with 1-level local simplification
// (inspired by Bitwuzla's AigNodeManager).
class AigMgr {
public:
    struct Node {
        AigLit left = AIG_NULL;  // 0 for input variable
        AigLit right = AIG_NULL; // 0 for input variable
        bool is_input() const noexcept { return left == AIG_NULL; }
    };

    AigLit mk_true() const noexcept { return AIG_TRUE; }
    AigLit mk_false() const noexcept { return AIG_FALSE; }
    AigLit mk_const(bool v) const noexcept { return v ? AIG_TRUE : AIG_FALSE; }
    AigLit mk_var();
    AigLit mk_not(AigLit a) const noexcept { return -a; }
    AigLit mk_and(AigLit a, AigLit b);
    AigLit mk_or(AigLit a, AigLit b) { return aig_not(mk_and(aig_not(a), aig_not(b))); }
    AigLit mk_xor(AigLit a, AigLit b);
    AigLit mk_iff(AigLit a, AigLit b) { return aig_not(mk_xor(a, b)); }
    AigLit mk_implies(AigLit a, AigLit b) { return mk_or(aig_not(a), b); }
    AigLit mk_ite(AigLit c, AigLit t, AigLit e);

    const Node& node(AigLit a) const noexcept { return nodes_[static_cast<size_t>(aig_var(a) - 2)]; }
    uint8_t parent_count(AigLit a) const noexcept { return parents_[static_cast<size_t>(aig_var(a) - 2)]; }
    size_t num_nodes() const noexcept { return nodes_.size(); }
    void reset();

private:
    void rehash_unique_table(size_t new_cap);
    static size_t hash_pair(AigLit l, AigLit r) noexcept {
        uint64_t x = (static_cast<uint64_t>(static_cast<uint32_t>(l)) << 32) |
                     static_cast<uint32_t>(r);
        x ^= x >> 33;
        x *= 0xff51afd7ed558ccdULL;
        x ^= x >> 33;
        x *= 0xc4ceb9fe1a85ec53ULL;
        x ^= x >> 33;
        return static_cast<size_t>(x);
    }

    std::vector<Node> nodes_;
    std::vector<uint8_t> parents_; // saturating fan-out count (0, 1, 2+) per node
    // Compact 4-byte-slot linear-probing unique table (0 = empty; stores positive AigLit id).
    std::vector<AigLit> unique_buckets_;
    size_t unique_count_ = 0;
};

// Incremental Tseitin CNF encoder with XOR and ITE pattern extraction
// (inspired by Bitwuzla's AigCnfEncoder).
class AigCnfEncoder {
public:
    // Matches Bitwuzla's AigCnfEncoder::LevelMode:
    //   PERMANENT: wire Tseitin definitions stay globally valid at level 0 and are reused across push/pop.
    //   ASSERTION: clauses may be guarded by the active assertion-level literal.
    enum class LevelMode : uint8_t {
        PERMANENT = 0,
        ASSERTION = 1,
    };

    AigCnfEncoder(const AigMgr& mgr, SatSolver& sat);

    void set_level_mode(LevelMode m) noexcept { level_mode_ = m; }
    LevelMode level_mode() const noexcept { return level_mode_; }
    void set_guard_lit(int32_t g) noexcept { guard_lit_ = g; }
    void set_term_req(TerminationRequest* tr) noexcept { term_req_ = tr; }

    // Encode AIG literal `a` and return its SAT literal (0 means TRUE, unused; use encode_lit).
    // Note: if `a == AIG_TRUE`, returns +true_lit_; if `a == AIG_FALSE`, returns -true_lit_.
    int32_t encode(AigLit a);

    // Assert AIG literal `a` as a unit clause (optionally guarded by `guard_sat_lit`: guard => a).
    void assert_aig(AigLit a, int32_t guard_sat_lit = 0);

    // Assert a disjunction of AIG literals (optionally guarded by `guard_sat_lit`).
    void assert_or(const std::vector<AigLit>& lits, int32_t guard_sat_lit = 0);

    // Evaluate an AIG literal after SAT:
    // - value3 returns 1 / -1 / 0 strictly from SAT assignment (0 if unencoded or unassigned).
    // - value evaluates consistently bottom-up from SAT-assigned inputs (defaulting unassigned inputs to false),
    //   caching internal gate values until clear_model_cache() is called.
    int32_t value3(AigLit a) const;
    bool value(AigLit a) const;
    void clear_model_cache() const;

    // Non-mutating lookup of an already-encoded SAT literal (0 if unencoded).
    int32_t encoded_sat_lit(AigLit a) const noexcept {
        if (a == AIG_TRUE) return true_lit_;
        if (a == AIG_FALSE) return -true_lit_;
        size_t idx = static_cast<size_t>(aig_var(a) - 2);
        if (idx >= aig_to_sat_.size() || aig_to_sat_[idx] == 0) return 0;
        int32_t v = aig_to_sat_[idx];
        return aig_is_neg(a) ? -v : v;
    }

    void reset();

    struct Stats {
        uint64_t num_vars = 0;
        uint64_t num_clauses = 0;
        uint64_t num_lits = 0;
        uint64_t num_ites = 0;
        uint64_t num_xors = 0;
        uint64_t num_majs = 0;
        uint64_t num_merged = 0;
        uint64_t num_top_ors = 0;
    };
    const Stats& stats() const noexcept { return stats_; }

private:
    bool match_xor(AigLit pos_id, AigLit& out_x, AigLit& out_y) const;
    bool match_ite(AigLit pos_id, AigLit& out_c, AigLit& out_t, AigLit& out_e) const;
    bool match_maj(AigLit pos_id, AigLit& out_a, AigLit& out_b, AigLit& out_c) const;
    int32_t get_or_alloc_sat_var(AigLit pos_id);
    int32_t true_sat_lit();

    const AigMgr& mgr_;
    SatSolver& sat_;
    std::vector<int32_t> aig_to_sat_; // indexed by (aig_var - 2); 0 = not encoded yet
    mutable std::vector<uint32_t> model_cache_; // (model_gen_ << 1) | val_bit (indexed by aig_var - 2)
    mutable uint32_t model_gen_ = 1;
    int32_t true_lit_ = 0;
    LevelMode level_mode_ = LevelMode::PERMANENT;
    TerminationRequest* term_req_ = nullptr;
    int32_t guard_lit_ = 0;
    Stats stats_;
};

} // namespace helix::bv
