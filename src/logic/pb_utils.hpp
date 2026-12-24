#pragma once

#include "logic/bigint.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term.hpp"

#include <span>
#include <string_view>
#include <utility>
#include <vector>

namespace helix::pb {

inline bool is_pb_op(std::string_view name) noexcept {
    return name == smtlib::AT_LEAST || name == smtlib::AT_MOST ||
           name == smtlib::PBLE || name == smtlib::PBGE || name == smtlib::PBEQ;
}

inline bool parse_pb_int(std::string_view s, BigInt& out) {
    if (s.empty()) return false;
    size_t i = (s[0] == '-') ? 1 : 0;
    if (i >= s.size()) return false;
    for (; i < s.size(); ++i) {
        if (s[i] < '0' || s[i] > '9') return false;
    }
    out = BigInt(s, 10);
    return true;
}

inline bool valid_pb_signature(std::string_view name,
                               std::span<const std::string_view> indices,
                               std::span<Sort* const> param_sorts) {
    for (Sort* s : param_sorts) {
        if (!s || !s->real_sort()->is_bool_sort()) return false;
    }
    BigInt tmp;
    if (name == smtlib::AT_LEAST || name == smtlib::AT_MOST) {
        return indices.size() == 1 && parse_pb_int(indices[0], tmp) && !tmp.is_negative();
    }
    if (name == smtlib::PBLE || name == smtlib::PBGE || name == smtlib::PBEQ) {
        if (indices.size() != 1 + param_sorts.size()) return false;
        for (std::string_view idx : indices) {
            if (!parse_pb_int(idx, tmp)) return false;
        }
        return true;
    }
    return false;
}

// Canonical inequality: sum_i weights[i] * (neg[i] ? !term[i] : term[i]) <= rhs,
// with all weights[i] > 0.
struct NormalizedPbLe {
    std::vector<std::pair<Term*, bool>> lits;
    std::vector<BigInt> weights;
    BigInt rhs;
    BigInt total_weight;
    bool unit_weights = true;
};

// Normalizes any PB/cardinality application into 1 (for at-most/at-least/pble/pbge)
// or 2 (for pbeq) non-negative `<=` inequalities. Returns false on invalid signature.
inline bool normalize_pb_to_le(std::string_view name,
                               std::span<const std::string_view> indices,
                               std::span<Term* const> args,
                               std::vector<NormalizedPbLe>& out) {
    out.clear();
    BigInt k;
    auto push_weighted = [&](bool negate_all) {
        NormalizedPbLe le;
        le.rhs = negate_all ? -k : k;
        le.total_weight = BigInt::zero();
        le.unit_weights = true;
        le.lits.reserve(args.size());
        le.weights.reserve(args.size());
        for (size_t i = 0; i < args.size(); ++i) {
            BigInt w;
            if (!parse_pb_int(indices[1 + i], w)) return false;
            if (negate_all) w = -w;
            if (w.is_zero()) continue;
            if (w.is_negative()) {
                // w * x = w * (1 - !x) = w + (-w) * !x
                le.rhs -= w;
                w = -w;
                le.lits.emplace_back(args[i], true);
            } else {
                le.lits.emplace_back(args[i], false);
            }
            if (!w.is_one()) le.unit_weights = false;
            le.total_weight += w;
            le.weights.push_back(std::move(w));
        }
        out.push_back(std::move(le));
        return true;
    };

    if (name == smtlib::AT_MOST) {
        if (indices.size() != 1 || !parse_pb_int(indices[0], k) || k.is_negative()) return false;
        NormalizedPbLe le;
        le.rhs = k;
        le.total_weight = BigInt(static_cast<uint64_t>(args.size()));
        le.unit_weights = true;
        le.lits.reserve(args.size());
        le.weights.reserve(args.size());
        for (Term* t : args) {
            le.lits.emplace_back(t, false);
            le.weights.push_back(BigInt::one());
        }
        out.push_back(std::move(le));
        return true;
    }
    if (name == smtlib::AT_LEAST) {
        if (indices.size() != 1 || !parse_pb_int(indices[0], k) || k.is_negative()) return false;
        // sum x_i >= k  <=>  sum !x_i <= n - k
        NormalizedPbLe le;
        le.rhs = BigInt(static_cast<uint64_t>(args.size())) - k;
        le.total_weight = BigInt(static_cast<uint64_t>(args.size()));
        le.unit_weights = true;
        le.lits.reserve(args.size());
        le.weights.reserve(args.size());
        for (Term* t : args) {
            le.lits.emplace_back(t, true);
            le.weights.push_back(BigInt::one());
        }
        out.push_back(std::move(le));
        return true;
    }
    if (name == smtlib::PBLE || name == smtlib::PBGE || name == smtlib::PBEQ) {
        if (indices.size() != 1 + args.size() || !parse_pb_int(indices[0], k)) return false;
        if (name == smtlib::PBLE) return push_weighted(false);
        if (name == smtlib::PBGE) return push_weighted(true);
        return push_weighted(false) && push_weighted(true);
    }
    return false;
}

inline bool eval_pb(std::string_view name,
                    std::span<const std::string_view> indices,
                    std::span<const uint8_t> arg_vals) {
    BigInt k;
    if (name == smtlib::AT_MOST || name == smtlib::AT_LEAST) {
        if (indices.size() != 1 || !parse_pb_int(indices[0], k)) return false;
        BigInt sum = BigInt::zero();
        for (uint8_t v : arg_vals) {
            if (v) sum += BigInt::one();
        }
        return (name == smtlib::AT_MOST) ? (sum <= k) : (sum >= k);
    }
    if (name == smtlib::PBLE || name == smtlib::PBGE || name == smtlib::PBEQ) {
        if (indices.size() != 1 + arg_vals.size() || !parse_pb_int(indices[0], k)) return false;
        BigInt sum = BigInt::zero();
        for (size_t i = 0; i < arg_vals.size(); ++i) {
            if (arg_vals[i]) {
                BigInt w;
                if (!parse_pb_int(indices[1 + i], w)) return false;
                sum += w;
            }
        }
        if (name == smtlib::PBLE) return sum <= k;
        if (name == smtlib::PBGE) return sum >= k;
        return sum == k;
    }
    return false;
}

} // namespace helix::pb
