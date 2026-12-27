#pragma once

#include "logic/bigint.hpp"
#include "logic/rational.hpp"

#include <cstdint>
#include <memory>
#include <utility>
#include <vector>

namespace helix::nl_icp {

// Multivariate integer polynomial term: coeff * prod_{i} (var_id_i ^ exp_i).
struct IcpMono {
    BigInt coeff;
    std::vector<std::pair<uint32_t, uint32_t>> vars; // (var_id, exp >= 1)
};

struct IcpPoly {
    std::vector<IcpMono> terms;
};

// Sign relation for constraint `poly rel 0`.
enum class IcpRel : uint8_t {
    LT = 0, // poly < 0
    LE = 1, // poly <= 0
    EQ = 2, // poly == 0
    GE = 3, // poly >= 0
    GT = 4, // poly > 0
};

// Exact rational interval with explicit open/closed flags.
struct IcpInterval {
    bool has_lo = false;
    bool lo_open = false;
    Rational lo;
    bool has_hi = false;
    bool hi_open = false;
    Rational hi;

    bool is_empty() const noexcept {
        if (!has_lo || !has_hi) return false;
        const int c = lo.compare_to(hi);
        return c > 0 || (c == 0 && (lo_open || hi_open));
    }

    bool is_point() const noexcept {
        return has_lo && has_hi && !lo_open && !hi_open && lo == hi;
    }

    bool is_full() const noexcept { return !has_lo && !has_hi; }
};

struct IcpConfig {
    uint32_t max_rounds = 12;
    uint32_t max_contractions = 256;
    size_t max_endpoint_bits = 64;
    size_t max_conflict_origins = 64;
};

// LibPoly-backed Candidate Interval Constraint Propagation (ICP) engine with DAG
// origin tracking. Performs contraction-only propagation (no box splitting):
//   - Linear isolation:     c * v + R(others) rel 0  ==>  v rel' (-1/c) * R(others)
//   - Quadratic isolation:  c * v^2 + R(others) rel 0  ==>  v^2 rel' (-1/c) * R(others)
//   - Direct sign checks:   P(vars) rel 0 refuted when interval(P) is disjoint from rel 0.
//
// Generic over variable IDs (0..num_vars-1) and integer origin IDs so both CDCL(T)
// (`NonlinearSolve`) and MCSAT (`NaPlugin::learn`) share the exact same contraction core.
class CandidateIcp {
public:
    explicit CandidateIcp(IcpConfig cfg = {});
    ~CandidateIcp();

    CandidateIcp(const CandidateIcp&) = delete;
    CandidateIcp& operator=(const CandidateIcp&) = delete;

    // Declare a variable with its integrality flag; returns its dense var_id (0, 1, ...).
    uint32_t add_var(bool is_int);
    uint32_t num_vars() const noexcept;

    // Seed initial lower / upper bounds on `var_id` justified by `origin_id` (-1 if axiom).
    // Returns false immediately if this bound produces an empty interval conflict.
    bool set_initial_lower(uint32_t var_id, const Rational& val, bool open, int32_t origin_id);
    bool set_initial_upper(uint32_t var_id, const Rational& val, bool open, int32_t origin_id);

    // Add a polynomial constraint `poly rel 0` justified by `origin_id`.
    // Automatically extracts linear candidates, quadratic candidates, direct univariate bounds,
    // and full-polynomial sign-check candidates. Returns false on immediate conflict.
    bool add_constraint(const IcpPoly& poly, IcpRel rel, int32_t origin_id);

    // Run bounded fixpoint contraction rounds. Returns true if a conflict was derived or
    // at least one variable bound was strictly improved.
    bool propagate();

    bool has_conflict() const noexcept;
    const std::vector<int32_t>& conflict_origins() const noexcept;

    const IcpInterval& interval(uint32_t var_id) const noexcept;
    bool lo_improved(uint32_t var_id) const noexcept;
    bool hi_improved(uint32_t var_id) const noexcept;

    // Collect deduplicated origin IDs justifying `var_id`'s current lower/upper bound.
    // Returns false if the explanation exceeds `max_origins`.
    bool collect_lo_origins(uint32_t var_id, std::vector<int32_t>& out, size_t max_origins) const;
    bool collect_hi_origins(uint32_t var_id, std::vector<int32_t>& out, size_t max_origins) const;

    uint32_t num_contractions() const noexcept;

private:
    struct Impl;
    std::unique_ptr<Impl> impl_;
};

} // namespace helix::nl_icp
