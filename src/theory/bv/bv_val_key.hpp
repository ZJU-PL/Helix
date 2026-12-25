#pragma once

#include "logic/term.hpp"
#include "theory/bv/aig.hpp"
#include "theory/bv/fast_bv.hpp"

#include <cstdint>
#include <functional>
#include <utility>
#include <vector>

namespace helix::bv {

struct TermPairKey {
    Term* a;
    Term* b;
    bool operator==(const TermPairKey& o) const noexcept { return a == o.a && b == o.b; }
};

struct TermPairHash {
    size_t operator()(const TermPairKey& k) const noexcept {
        uint64_t x = (static_cast<uint64_t>(k.a->id()) << 32) | k.b->id();
        x ^= x >> 33;
        x *= 0xff51afd7ed558ccdULL;
        x ^= x >> 33;
        return static_cast<size_t>(x);
    }
};

// Zero-string-allocation value handle for UF congruence and Array indexing (uses FastBv inline u64).
struct BvValKey {
    enum class Tag : uint8_t { BOOL = 0, BV = 1, OPAQUE = 2, RM = 3, FP = 4 };
    Tag tag = Tag::BOOL;
    uint64_t id = 0; // bool (0/1), RM (0..4), or opaque UF representative id
    FastBv bv;

    static BvValKey make_bool(bool b) noexcept {
        BvValKey k;
        k.tag = Tag::BOOL;
        k.id = b ? 1ULL : 0ULL;
        return k;
    }
    static BvValKey make_rm(uint64_t rm_val) noexcept {
        BvValKey k;
        k.tag = Tag::RM;
        k.id = rm_val;
        return k;
    }
    static BvValKey make_opaque(uint32_t rep) noexcept {
        BvValKey k;
        k.tag = Tag::OPAQUE;
        k.id = rep;
        return k;
    }
    static BvValKey make_bv(FastBv v) noexcept {
        BvValKey k;
        k.tag = Tag::BV;
        k.bv = std::move(v);
        return k;
    }
    static BvValKey make_fp(FastBv canonical_ieee) noexcept {
        BvValKey k;
        k.tag = Tag::FP;
        k.bv = std::move(canonical_ieee);
        return k;
    }

    bool operator==(const BvValKey& o) const noexcept {
        if (tag != o.tag) return false;
        if (tag == Tag::BV || tag == Tag::FP) return bv == o.bv;
        return id == o.id;
    }
    bool operator!=(const BvValKey& o) const noexcept { return !(*this == o); }

    size_t hash() const noexcept {
        if (tag == Tag::BV) return bv.hash() ^ 0x9e3779b97f4a7c15ULL;
        if (tag == Tag::FP) return bv.hash() ^ 0x517cc1b727220a95ULL;
        uint64_t h = (static_cast<uint64_t>(tag) << 56) ^ id;
        h ^= h >> 30;
        h *= 0xbf58476d1ce4e5b9ULL;
        h ^= h >> 27;
        return static_cast<size_t>(h);
    }
};

struct BvValKeyHash {
    size_t operator()(const BvValKey& k) const noexcept { return k.hash(); }
};

struct BvValKeyVecHash {
    size_t operator()(const std::vector<BvValKey>& v) const noexcept {
        size_t h = v.size() * 0x9e3779b97f4a7c15ULL;
        for (const auto& k : v) {
            h ^= k.hash() + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return h;
    }
};

// Shared per-round solver callbacks passed into BvFunSolver and BvArraySolver
// (tight lemmas-on-demand interface modeled on Bitwuzla's SolverState).
struct BvRefinementCtx {
    std::function<void()> check_timeout;
    std::function<void(const std::vector<AigLit>&)> emit;
    std::function<uint32_t(Term*)> opaque_rep;
    std::function<bool(Term*, Term*)> opaque_equal;
    std::function<bool(Term*, Term*)> term_equal_now;
    std::function<const BvValKey&(Term*)> val_key;
    std::function<void(Term*, Term*, std::vector<AigLit>&)> explain_opaque_eq;
    std::function<void(Term*, Term*, std::vector<AigLit>&)> add_neq_reason;
    std::function<AigLit(Term*, Term*)> mk_term_eq_encoded;
    std::function<AigLit(Term*, Term*)> mk_term_neq_encoded;
    std::function<Term*(Term*, Term*)> get_or_create_select_term;
    std::function<const std::vector<TermPairKey>&()> opaque_eq_list;
    std::function<AigLit(const TermPairKey&)> opaque_eq_lit;
    std::function<bool(AigLit)> sat_value;
    std::function<const std::vector<Term*>&()> opaque_terms;
    std::function<Term*(Sort*, std::string_view)> fresh_witness;
    std::function<Term*(const BigInt&, uint32_t)> mk_bv_const;
    std::function<Term*(uint64_t, Sort*)> mk_finite_val;
    std::function<Term*(Term*, TermVariable*, Term*)> instantiate_lambda;
    std::function<Term*(Term*)> eval_term;
    std::function<void()> mark_added;
};

} // namespace helix::bv
