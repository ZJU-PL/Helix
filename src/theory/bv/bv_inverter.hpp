#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <cstddef>
#include <cstdint>
#include <unordered_map>
#include <utility>
#include <vector>

namespace smtinterpol::bv {

// Port of Bitwuzla's src/solver/bv/bv_inverter.{h,cpp} (Tables 3-7 exact invertibility
// conditions + under-determined extract/concat/ite inverses for quantifier instantiation).
class BvInverter {
public:
    using Path = std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq>;

    BvInverter(Theory& th, uint32_t& fresh_ctr, bool underdet = true);

    // Rewrite away operators not directly in Bitwuzla's inverter core
    // (bvneg, bvsub, zero_extend, bvnand, bvnor, bvxnor, implies) without
    // duplicating single-occurrence variable paths.
    Term* prepare_for_invert(Term* root) const;

    // Compute unique single-occurrence invertible path from `node` down to `x`.
    // Returns an empty map if `x` does not occur, occurs more than once, or
    // passes through a non-invertible operator.
    Path compute_path(Term* node, Term* x) const;

    // Compute inverse term `inv` for `x` and conditional axioms `conds`
    // (`IC => pred(_xx)`) such that satisfying `conds` guarantees `node` holds
    // for `x = inv`. Returns `{nullptr, {}}` if not invertible.
    std::pair<Term*, std::vector<Term*>> invert(Term* node, Term* x);
    std::pair<Term*, std::vector<Term*>> invert(Term* node, Term* x, const Path& path);

    // Exposed for testing: invertibility condition of (= node[idx] t) where node[idx] is solved.
    Term* ic_equal(Term* node, Term* t, size_t idx_x);

    // Exposed for testing: invertibility condition of predicate (<pred> node[idx_x] t).
    Term* ic_for_pred(std::string_view predicate, Term* node, Term* t, size_t idx_x);

    static bool is_invertible(Term* node);

private:
    Term* mk_bv_const(const BigInt& v, uint32_t w) const;
    Term* mk_zero(uint32_t w) const;
    Term* mk_one(uint32_t w) const;
    Term* mk_ones(uint32_t w) const;
    Term* mk_min_signed(uint32_t w) const;
    Term* mk_max_signed(uint32_t w) const;
    Term* mk_un(std::string_view fn, Term* a) const;
    Term* mk_bin(std::string_view fn, Term* a, Term* b) const;
    Term* mk_pred(std::string_view fn, Term* a, Term* b) const;
    Term* mk_extract(Term* a, uint32_t hi, uint32_t lo) const;
    Term* mk_concat(Term* hi, Term* lo) const;
    Term* mk_zext(Term* a, uint32_t n) const;
    Term* mk_sext(Term* a, uint32_t n) const;
    Term* mk_fresh_const(Sort* s);

    Term* inverse(Term* node, size_t idx, Term* t);
    std::pair<Term*, Term*> ic_top(Term* node, size_t idx, const Path& path, bool negate);
    Term* ic_dispatch(std::string_view predicate, Term* node, Term* t, size_t idx, size_t idx_x);
    Term* ic_predicate(std::string_view predicate, Term* t);

    Term* ic_and(std::string_view predicate, Term* node, Term* t, size_t idx_x);
    Term* ic_or(std::string_view predicate, Term* node, Term* t, size_t idx_x);
    Term* ic_ite(std::string_view predicate, Term* node, Term* t, size_t idx_x);
    Term* ic_bv_and(std::string_view predicate, Term* node, Term* t, size_t idx_x);
    Term* ic_bv_or(std::string_view predicate, Term* node, Term* t, size_t idx_x);
    Term* ic_bv_mul(std::string_view predicate, Term* node, Term* t, size_t idx_x);
    Term* ic_bv_udiv(std::string_view predicate, Term* node, Term* t, size_t idx_x);
    Term* ic_bv_urem(std::string_view predicate, Term* node, Term* t, size_t idx_x);
    Term* ic_bv_shr(std::string_view predicate, Term* node, Term* t, size_t idx_x);
    Term* ic_bv_ashr(std::string_view predicate, Term* node, Term* t, size_t idx_x);
    Term* ic_bv_shl(std::string_view predicate, Term* node, Term* t, size_t idx_x);
    Term* ic_bv_concat(std::string_view predicate, Term* node, Term* t, size_t idx_x);
    Term* ic_bv_sext(std::string_view predicate, Term* node, Term* t, size_t idx_x);
    Term* ic_shift_for_all_i(std::string_view predicate, std::string_view op, Term* s, Term* t);

    Theory& th_;
    uint32_t& fresh_ctr_;
    bool underdet_;
    bool bail_ = false;
};

} // namespace smtinterpol::bv
