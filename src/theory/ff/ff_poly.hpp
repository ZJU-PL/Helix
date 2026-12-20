#pragma once

#include "logic/bigint.hpp"
#include "util/timeout.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <random>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace helix::ff {

// Modular arithmetic helpers over a prime field F_p (p >= 2).
BigInt ff_norm(const BigInt& a, const BigInt& p);
BigInt ff_add(const BigInt& a, const BigInt& b, const BigInt& p);
BigInt ff_sub(const BigInt& a, const BigInt& b, const BigInt& p);
BigInt ff_mul(const BigInt& a, const BigInt& b, const BigInt& p);
BigInt ff_neg(const BigInt& a, const BigInt& p);
bool ff_try_inv(const BigInt& a, const BigInt& p, BigInt& out);
BigInt ff_pow(const BigInt& base, const BigInt& exp, const BigInt& p);

enum class MonomialOrder : uint8_t {
    Grevlex,
    Lex,
};

// Monomial represented as strictly ascending (var_id, exponent) pairs with exponent > 0.
struct Monomial {
    std::vector<std::pair<uint32_t, uint64_t>> exps;

    bool is_one() const noexcept { return exps.empty(); }
    uint64_t total_deg() const noexcept;
    uint64_t deg_of(uint32_t var) const noexcept;
    bool contains(uint32_t var) const noexcept { return deg_of(var) > 0; }
    bool operator==(const Monomial& o) const noexcept { return exps == o.exps; }
    bool operator!=(const Monomial& o) const noexcept { return exps != o.exps; }

    // Returns -1 if a < b, 0 if a == b, +1 if a > b under the given order (x_0 > x_1 > ...).
    static int compare(const Monomial& a, const Monomial& b, MonomialOrder order) noexcept;
    static bool divides(const Monomial& divisor, const Monomial& dividend) noexcept;
    static Monomial quotient(const Monomial& dividend, const Monomial& divisor);
    static Monomial mul(const Monomial& a, const Monomial& b);
    static Monomial lcm(const Monomial& a, const Monomial& b);
    static bool coprime(const Monomial& a, const Monomial& b) noexcept;

    std::string to_string() const;
};

struct PolyTerm {
    Monomial mono;
    BigInt coeff; // Always normalized in [1, p-1]
};

class FfUniPoly;

// Sparse multivariate polynomial over F_p sorted descending by order_.
class FfPoly {
public:
    FfPoly() = default;
    explicit FfPoly(MonomialOrder order) noexcept : order_(order) {}

    static FfPoly zero(MonomialOrder order = MonomialOrder::Grevlex) noexcept {
        return FfPoly(order);
    }
    static FfPoly constant(const BigInt& val, const BigInt& p,
                           MonomialOrder order = MonomialOrder::Grevlex);
    static FfPoly variable(uint32_t var, const BigInt& p,
                           MonomialOrder order = MonomialOrder::Grevlex);
    static FfPoly from_terms(std::vector<PolyTerm> terms, const BigInt& p,
                             MonomialOrder order = MonomialOrder::Grevlex);

    MonomialOrder order() const noexcept { return order_; }
    const std::vector<PolyTerm>& terms() const noexcept { return terms_; }
    size_t num_terms() const noexcept { return terms_.size(); }
    bool is_zero() const noexcept { return terms_.empty(); }
    bool is_const() const noexcept {
        return terms_.empty() || (terms_.size() == 1 && terms_[0].mono.is_one());
    }
    bool is_nonzero_const() const noexcept {
        return terms_.size() == 1 && terms_[0].mono.is_one();
    }
    BigInt const_val() const;
    const Monomial& lm() const noexcept { return terms_[0].mono; }
    const BigInt& lc() const noexcept { return terms_[0].coeff; }
    uint64_t total_deg() const noexcept;
    uint64_t max_deg_of(uint32_t var) const noexcept;

    void make_monic(const BigInt& p);
    FfPoly monic(const BigInt& p) const;
    FfPoly reordered(MonomialOrder new_order, const BigInt& p) const;

    FfPoly neg(const BigInt& p) const;
    FfPoly scale(const BigInt& factor, const BigInt& p) const;
    FfPoly mul_monomial(const Monomial& m, const BigInt& factor, const BigInt& p) const;
    FfPoly add(const FfPoly& o, const BigInt& p) const;
    FfPoly sub(const FfPoly& o, const BigInt& p) const;
    std::optional<FfPoly> mul(const FfPoly& o, const BigInt& p, size_t max_terms = 0) const;

    // Collect distinct variable ids occurring in this polynomial.
    void collect_vars(std::vector<uint32_t>& out) const;
    // Returns var id iff this polynomial depends on exactly 1 variable; nullopt for 0 or >= 2.
    std::optional<uint32_t> single_var() const noexcept;
    // Returns true iff var appears only in the linear monomial {(var, 1)} (no higher power or cross-term).
    bool is_linear_in_var(uint32_t var, BigInt& coeff_out, FfPoly& rest_out, const BigInt& p) const;

    // Evaluate polynomial when all variables have values in env.
    std::optional<BigInt> eval(const std::unordered_map<uint32_t, BigInt>& env, const BigInt& p) const;
    FfPoly substitute_const(uint32_t var, const BigInt& val, const BigInt& p) const;
    std::optional<FfPoly> substitute_poly(uint32_t var, const FfPoly& repl, const BigInt& p,
                                          size_t max_terms = 0) const;

    // Convert a univariate polynomial (all terms involve at most var) to FfUniPoly.
    FfUniPoly to_univariate(uint32_t var) const;
    // Canonical key for deduplication (assumes monic if used for equality atoms).
    std::string canonical_key() const;

private:
    MonomialOrder order_ = MonomialOrder::Grevlex;
    std::vector<PolyTerm> terms_;
};

// Dense univariate polynomial over F_p: coeffs[i] is coefficient of x^i (no trailing zeros).
class FfUniPoly {
public:
    FfUniPoly() = default;
    explicit FfUniPoly(std::vector<BigInt> c, const BigInt& p);

    int deg() const noexcept { return static_cast<int>(coeffs_.size()) - 1; }
    bool is_zero() const noexcept { return coeffs_.empty(); }
    const std::vector<BigInt>& coeffs() const noexcept { return coeffs_; }

    static FfUniPoly zero() noexcept { return FfUniPoly(); }
    static FfUniPoly constant(const BigInt& c, const BigInt& p);
    static FfUniPoly x_poly(const BigInt& p);

    void make_monic(const BigInt& p);
    BigInt eval(const BigInt& x, const BigInt& p) const;

    static FfUniPoly add(const FfUniPoly& a, const FfUniPoly& b, const BigInt& p);
    static FfUniPoly sub(const FfUniPoly& a, const FfUniPoly& b, const BigInt& p);
    static FfUniPoly mul(const FfUniPoly& a, const FfUniPoly& b, const BigInt& p);
    static std::pair<FfUniPoly, FfUniPoly> divmod(const FfUniPoly& a, const FfUniPoly& b, const BigInt& p);
    static FfUniPoly gcd(FfUniPoly a, FfUniPoly b, const BigInt& p);
    static FfUniPoly pow_mod(FfUniPoly base, const BigInt& exp, const FfUniPoly& mod, const BigInt& p);

    // Find all distinct roots of nonzero polynomial g in F_p.
    // Sets truncated = true if root count exceeds max_roots or probabilistic split budget exhausts.
    static std::vector<BigInt> distinct_roots(const FfUniPoly& g,
                                              const BigInt& p,
                                              std::mt19937_64& rng,
                                              size_t max_roots,
                                              bool& truncated,
                                              TerminationRequest* term_req = nullptr);

private:
    void trim() noexcept;
    std::vector<BigInt> coeffs_;
};

// Provenance tracking for conflict clause extraction.
struct ReasonSet {
    std::vector<uint32_t> ids; // sorted unique indices
    bool all = false;          // conservative fallback meaning "all active constraints"

    static ReasonSet merge(const ReasonSet& a, const ReasonSet& b, size_t max_entries = 128);
};

struct TaggedPoly {
    FfPoly poly;
    ReasonSet reasons;
    uint64_t sugar = 0;
};

struct GbConfig {
    size_t max_basis = 256;
    size_t max_iterations = 4000;
    size_t max_terms = 2000;
    uint64_t max_degree = 64;
    size_t max_reason_entries = 128;
};

enum class GbStatus : uint8_t {
    OK,
    UNSAT,
    LIMIT,
};

struct GbResult {
    GbStatus status = GbStatus::OK;
    std::vector<TaggedPoly> basis;
    ReasonSet unsat_reasons;
};

// Bounded Buchberger Grobner basis with sugar selection, product criterion, chain criterion,
// provenance tracking, and final interreduction.
GbResult compute_groebner_basis(const std::vector<TaggedPoly>& gens,
                                const BigInt& p,
                                MonomialOrder order,
                                const GbConfig& cfg,
                                TerminationRequest* term_req = nullptr);

} // namespace helix::ff
