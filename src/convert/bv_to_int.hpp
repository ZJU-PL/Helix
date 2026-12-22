#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix {

// Translates SMT-LIB FixedSizeBitVectors operations into Int arithmetic
// (matching SMTInterpol's BvToIntUtils.java strategy).
class BvToIntUtils {
public:
    explicit BvToIntUtils(Theory& theory);

    // Lower a BV term to an Int term (or Bool formula if input is Bool).
    Term* lower_term(Term* t);
    static bool sort_has_bv(const Sort* s) noexcept;
    struct BVArrayMeta {
        Term* lifted_arr;
        uint32_t idx_bw;
        uint32_t elem_bw;
    };
    const std::vector<BVArrayMeta>& bv_array_meta() const noexcept { return bv_array_meta_; }
    // Axioms asserting 0 <= ubv_to_int(x) < 2^w for freshly introduced BV vars/terms.
    const std::vector<Term*>& range_axioms() const noexcept { return range_axioms_; }
    void clear_axioms() { range_axioms_.clear(); bv_array_meta_.clear(); }
    bool saw_incomplete() const noexcept { return saw_incomplete_; }

    const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& uint_cache() const noexcept {
        return uint_cache_;
    }
    const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& arr_cache() const noexcept {
        return arr_cache_;
    }
    Term* find_uint(Term* bv) const {
        auto it = uint_cache_.find(bv);
        return it == uint_cache_.end() ? nullptr : it->second;
    }
    Term* find_arr(Term* arr) const {
        auto it = arr_cache_.find(arr);
        return it == arr_cache_.end() ? nullptr : it->second;
    }

    void push();
    void pop();
    void reset();

private:
    Term* to_uint(Term* bv);
    Term* to_sint(Term* bv);
    Term* wrap_bv_for_dt(Term* bv);
    Term* lift_array(Term* arr);
    Sort* lift_sort(Sort* s);
    void ensure_int_sort();
    Term* mod_pow2(Term* x, uint32_t w);
    Term* mk_pow2(uint32_t w);
    std::vector<Term*> get_bits(Term* x, uint32_t w);
    Term* sum_bits(const std::vector<Term*>& bits, uint32_t w);
    Term* mk_int_and(Term* a, Term* b, uint32_t w);
    Term* mk_int_or(Term* a, Term* b, uint32_t w);
    Term* mk_int_xor(Term* a, Term* b, uint32_t w);
    void ensure_range(Term* int_term, uint32_t w);

    Theory& th_;
    Sort* int_sort_;
    bool saw_incomplete_ = false;
    std::vector<Term*> range_axioms_;
    std::vector<BVArrayMeta> bv_array_meta_;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> uint_cache_;
    std::vector<Term*> uint_cache_undo_;
    std::vector<size_t> uint_cache_marks_;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> arr_cache_;
    std::vector<Term*> arr_cache_undo_;
    std::vector<size_t> arr_cache_marks_;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> bounded_;
    std::vector<Term*> bounded_undo_;
    std::vector<size_t> bounded_marks_;
    struct BitCacheEntry {
        uint32_t width = 0;
        std::vector<Term*> bits;
        bool is_definitional = false; // true iff owning Term literally equals sum_bits(bits)
    };
    std::unordered_map<Term*, BitCacheEntry, TermPtrHash, TermPtrEq> bit_vars_;
    std::vector<Term*> bit_vars_undo_;
    std::vector<size_t> bit_vars_marks_;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> bits_emitted_;
    std::vector<Term*> bits_emitted_undo_;
    std::vector<size_t> bits_emitted_marks_;
};

} // namespace helix
