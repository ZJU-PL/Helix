#pragma once

#include "theory/strings/string_state.hpp"

#include <cstdint>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::strings {

// Z3 2026 Parikh-image LIA refuter for looping / deep word equations
// (based on Eisenhofer, Seiser, Bjørner, Kovács 2026, Z3 seq_parikh.{h,cpp}).
//
// Sound over-approximation (necessary conditions only):
//   - k=1: per-character frequency counters over projected alphabet A U {other},
//          sum_c cnt(X, c) = len(X), equated across LHS and RHS of hard word equations.
//   - k=2 (optional refinement when k=1 already emitted and |A| <= 4):
//          first/last character indicators, length-2 window counters, de-Bruijn flow
//          conservation, and empty-aware boundary pair indicators.
// Gated by config().strings_parikh.
class ParikhRefuter {
public:
    explicit ParikhRefuter(StringState& state);

    void push();
    void pop();
    void backtrack_all();
    void reset_check_sat_counters() noexcept {
        k1_encoded_count_ = 0;
        k2_encoded_count_ = 0;
    }

    // Inspects state_.hard_equations() (populated by CoreSolver on looping/deep splits)
    // and emits LIA Parikh conservation constraints to LinArSolve via state_.emit_lemma().
    Clause* check_parikh();

private:
    struct Block {
        Term* term = nullptr;
        bool is_const = false;
        std::vector<uint32_t> char_indices; // projected alphabet indices for constant blocks
    };

    struct EqKey {
        std::vector<Term*> lhs;
        std::vector<Term*> rhs;
        uint8_t level = 1;
        bool operator==(const EqKey& o) const noexcept {
            return level == o.level && lhs == o.lhs && rhs == o.rhs;
        }
    };
    struct EqKeyHash {
        size_t operator()(const EqKey& k) const noexcept {
            size_t h = static_cast<size_t>(k.level) * 0x9e3779b97f4a7c15ULL;
            for (Term* t : k.lhs) h ^= static_cast<size_t>(t ? t->hash_code() : 0u) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            h ^= 0xdeadbeefULL;
            for (Term* t : k.rhs) h ^= static_cast<size_t>(t ? t->hash_code() : 0u) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            return h;
        }
    };

    struct AlphHash {
        size_t operator()(const std::vector<uint32_t>& a) const noexcept {
            size_t h = a.size() * 0x9e3779b97f4a7c15ULL;
            for (uint32_t cp : a) h ^= static_cast<size_t>(cp) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            return h;
        }
    };

    static constexpr size_t kMaxProjectedChars = 6;
    static constexpr size_t kMaxBigramAlphabet = 3;
    static constexpr uint32_t kMaxK1PerCheck = 16;
    static constexpr uint32_t kMaxK2PerCheck = 2;

    uint32_t get_or_assign_alphabet_id(const std::vector<uint32_t>& sorted_alphabet);
    uint32_t char_index(uint32_t cp, const std::vector<uint32_t>& alphabet) const noexcept;
    void collect_alphabet(const std::vector<Term*>& side, std::vector<uint32_t>& alphabet) const;
    std::vector<Block> build_blocks(const std::vector<Term*>& side,
                                    const std::vector<uint32_t>& alphabet) const;

    // Skolem accessors (keyed by exact alphabet_id to prevent cross-alphabet collisions!)
    Term* cnt1(Term* var, uint32_t c, uint32_t alph_id);
    Term* cnt2(Term* var, uint32_t c, uint32_t d, uint32_t alph_id);
    Term* first_char(Term* var, uint32_t c, uint32_t alph_id);
    Term* last_char(Term* var, uint32_t c, uint32_t alph_id);
    Term* window2(Term* var);
    Term* indicator(Term* cond);

    bool ensure_k1_defs(Term* var, uint32_t p, uint32_t alph_id);
    bool ensure_k2_defs(Term* var, uint32_t p, uint32_t alph_id);

    bool encode_k1(const WordEquation& weq, const std::vector<uint32_t>& alphabet, uint32_t alph_id);
    bool encode_k2(const WordEquation& weq, const std::vector<uint32_t>& alphabet, uint32_t alph_id);

    StringState& state_;

    // Push/pop-scoped dedup sets
    std::unordered_set<EqKey, EqKeyHash> encoded_eqs_;
    std::vector<EqKey> encoded_eqs_order_;
    std::vector<size_t> encoded_eqs_marks_;

    std::unordered_set<Term*, TermPtrHash, TermPtrEq> defined_keys_;
    std::vector<Term*> defined_keys_order_;
    std::vector<size_t> defined_keys_marks_;

    std::unordered_map<std::vector<uint32_t>, uint32_t, AlphHash> alphabet_to_id_;
    std::vector<std::vector<uint32_t>> alphabet_id_order_;
    std::vector<size_t> alphabet_id_marks_;
    uint32_t next_alphabet_id_ = 0;
    uint32_t k1_encoded_count_ = 0;
    uint32_t k2_encoded_count_ = 0;
};

} // namespace helix::strings
