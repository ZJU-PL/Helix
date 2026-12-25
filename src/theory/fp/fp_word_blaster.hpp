#pragma once

#include "logic/bigint.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "theory/fp/fp_value.hpp"
#include "theory/fp/rounding_mode.hpp"

#include <cstdint>
#include <functional>
#include <unordered_map>
#include <utility>
#include <vector>

namespace helix::fp {

// Word-blasts IEEE-754 floating-point and rounding-mode terms into pure
// BitVector + Bool + internal-UF terms using SymFPU, modeled on Bitwuzla's
// fp::WordBlaster.
class FpWordBlaster {
public:
    struct UnpackedTerms {
        Term* nan = nullptr;  // BitVec(1)
        Term* inf = nullptr;  // BitVec(1)
        Term* zero = nullptr; // BitVec(1)
        Term* sign = nullptr; // BitVec(1)
        Term* exp = nullptr;  // BitVec(unpacked_exp_width)
        Term* sig = nullptr;  // BitVec(unpacked_sig_width)
    };

    explicit FpWordBlaster(Theory& theory);
    ~FpWordBlaster() = default;

    FpWordBlaster(const FpWordBlaster&) = delete;
    FpWordBlaster& operator=(const FpWordBlaster&) = delete;

    // Set callback invoked whenever a new FP/RM theory leaf (const, select, UF app)
    // is allocated unpacked BV symbols, so BvTheory can register it for array/UF/model tracking.
    void set_leaf_callback(std::function<void(Term*)> cb) {
        leaf_callback_ = std::move(cb);
    }

    // True iff `t` is an FP- or RM-sorted theory leaf (const, select, UF apply, variable).
    static bool is_leaf(const Term* t) noexcept;

    // SymFPU unpacked exponent / significand bit-widths for format (eb, sb).
    static uint32_t unpacked_exp_width(uint32_t eb, uint32_t sb) noexcept;
    static uint32_t unpacked_sig_width(uint32_t eb, uint32_t sb) noexcept;

    // Pack concrete unpacked model bits into a canonical FpValue (no symbolic pack circuit).
    static FpValue pack_concrete_unpacked(uint32_t eb, uint32_t sb,
                                          bool nan, bool inf, bool zero, bool sign,
                                          const BigInt& exp, const BigInt& sig);

    // Word-blast entry points
    const UnpackedTerms& word_blast_fp(Term* t);
    Term* word_blast_packed(Term* t);
    Term* word_blast_rm(Term* t);
    Term* word_blast_bool(Term* t);
    Term* word_blast_bv(Term* t); // for fp.to_sbv / fp.to_ubv
    Term* word_blast_eq(Term* a, Term* b);

    // Non-mutating cache queries (for model evaluation without creating new symbols)
    const UnpackedTerms* try_get_unpacked(const Term* t) const noexcept;
    Term* try_get_rm(const Term* t) const noexcept;
    bool is_word_blasted(const Term* t) const noexcept;

    // Lookup internal UFs introduced for partial operators (nullptr if never created)
    FunctionSymbol* lookup_min_max_uf(bool is_min, uint32_t eb, uint32_t sb) const noexcept;
    FunctionSymbol* lookup_sbv_ubv_uf(bool is_signed, uint32_t eb, uint32_t sb, uint32_t bv_w) const noexcept;

    // Visit every registered partial-FP helper UF:
    // min_max_cb(is_min, eb, sb, uf), bv_cb(is_signed, eb, sb, bv_w, uf).
    template <typename MinMaxCb, typename BvCb>
    void for_each_partial_uf(MinMaxCb&& min_max_cb, BvCb&& bv_cb) const {
        for (const auto& [k, fn] : min_uf_map_) min_max_cb(true, k.eb, k.sb, fn);
        for (const auto& [k, fn] : max_uf_map_) min_max_cb(false, k.eb, k.sb, fn);
        for (const auto& [k, fn] : sbv_uf_map_) bv_cb(true, k.eb, k.sb, k.bv_w, fn);
        for (const auto& [k, fn] : ubv_uf_map_) bv_cb(false, k.eb, k.sb, k.bv_w, fn);
    }

    // Drain permanent validity axioms generated for newly created FP/RM leaves.
    std::vector<Term*> drain_pending_valid_lemmas();
    bool has_pending_valid_lemmas() const noexcept { return !pending_valid_lemmas_.empty(); }

    void reset();

private:
    struct FormatKey {
        uint32_t eb;
        uint32_t sb;
        bool operator==(const FormatKey& o) const noexcept { return eb == o.eb && sb == o.sb; }
    };
    struct FormatKeyHash {
        size_t operator()(const FormatKey& k) const noexcept {
            return (static_cast<size_t>(k.eb) << 32) ^ static_cast<size_t>(k.sb);
        }
    };
    struct ToBvKey {
        uint32_t eb;
        uint32_t sb;
        uint32_t bv_w;
        bool operator==(const ToBvKey& o) const noexcept {
            return eb == o.eb && sb == o.sb && bv_w == o.bv_w;
        }
    };
    struct ToBvKeyHash {
        size_t operator()(const ToBvKey& k) const noexcept {
            size_t h = static_cast<size_t>(k.eb) * 0x9e3779b97f4a7c15ULL;
            h ^= static_cast<size_t>(k.sb) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            h ^= static_cast<size_t>(k.bv_w) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            return h;
        }
    };

    void word_blast_dag(Term* root);
    void word_blast_node(Term* cur);

    FunctionSymbol* get_or_create_min_max_uf(bool is_min, uint32_t eb, uint32_t sb);
    FunctionSymbol* get_or_create_sbv_ubv_uf(bool is_signed, uint32_t eb, uint32_t sb, uint32_t bv_w);

    Theory& th_;
    std::function<void(Term*)> leaf_callback_;

    std::unordered_map<const Term*, UnpackedTerms> unpacked_map_;
    std::unordered_map<const Term*, Term*> packed_map_;
    std::unordered_map<const Term*, Term*> rm_map_;
    std::unordered_map<const Term*, Term*> bool_map_;
    std::unordered_map<const Term*, Term*> bv_map_;

    std::unordered_map<FormatKey, FunctionSymbol*, FormatKeyHash> min_uf_map_;
    std::unordered_map<FormatKey, FunctionSymbol*, FormatKeyHash> max_uf_map_;
    std::unordered_map<ToBvKey, FunctionSymbol*, ToBvKeyHash> sbv_uf_map_;
    std::unordered_map<ToBvKey, FunctionSymbol*, ToBvKeyHash> ubv_uf_map_;

    std::vector<Term*> pending_valid_lemmas_;
};

} // namespace helix::fp
