#pragma once

#include "chc/chc_clause.hpp"
#include "convert/smt_affine_term.hpp"
#include "logic/rational.hpp"

#include <cstdint>
#include <deque>
#include <optional>
#include <span>
#include <string>
#include <unordered_map>
#include <vector>

namespace helix::chc {

// =========================================================================
// Normalized Arithmetic Atom & Structural Anti-Unification
// =========================================================================

enum class GuideAtomKind : uint8_t {
    LinLeq = 0, // lhs <= rhs  (Int or Real; lhs has zero constant, gcd=1)
    LinLt  = 1, // lhs <  rhs  (Real only; Int strict `<` is tightened to LinLeq)
    LinEq  = 2, // lhs =  rhs  (Int or Real; canonical leading positive coeff, gcd=1)
    LinNeq = 3, // lhs != rhs  (Int or Real; canonical leading positive coeff, gcd=1)
    Opaque = 4, // Non-linear / Boolean / UF / Array / Datatype literal
};

struct NormAtom {
    GuideAtomKind kind = GuideAtomKind::Opaque;
    bool is_int = false;
    std::string lhs_key;     // Canonical structural signature (independent of numeric rhs)
    std::string support_key; // Canonical variable-support signature (independent of coeffs & rhs)
    SMTAffineTerm lhs;       // Zero-constant normalized linear combination
    Rational rhs = Rational::zero();
    Term* orig_lit = nullptr;

    bool is_linear() const noexcept { return kind != GuideAtomKind::Opaque; }
};

struct AntiUnifyResult {
    bool ok = false;
    Term* pattern = nullptr; // Generalized term with numeric placeholders
    std::vector<TermVariable*> placeholders;
    std::vector<Rational> subst_a;
    std::vector<Rational> subst_b;
};

// Exact constant extraction & floor helper for LIA/LRA terms.
bool extract_rational_const(const Term* t, Rational& out);
Rational floor_rational_exact(const Rational& r);

// Evaluate a closed interpreted Bool/Arith ground formula (zero free vars, zero
// uninterpreted or defined symbols). Returns true/false only when provably closed and
// semantically constant; returns std::nullopt otherwise.
std::optional<bool> eval_closed_bool(const Term* t);

// Canonicalize a linear atom `aff <op> 0` (where aff may include a constant term).
bool normalize_linear_atom(SMTAffineTerm aff,
                           GuideAtomKind kind,
                           bool is_int,
                           bool strict_int_lt,
                           NormAtom& out);

// Decompose a conjunction of cube literals into sorted canonical NormAtoms.
// Returns false if a literal is statically contradictory (e.g., `2*x = 1` over Int or `false`).
bool decompose_cube_atoms(std::span<Term* const> cube_lits, std::vector<NormAtom>& out);

// Reconstruct an SMT Term* from a normalized atom (Int or Real).
Term* norm_atom_to_term(Theory& th, const NormAtom& atom);

// General structural anti-unification over arbitrary arithmetic/boolean ASTs:
// aligns identical AST structure and abstracts differing numeric constants into placeholders.
AntiUnifyResult anti_unify_terms(Theory& th,
                                 Term* a,
                                 Term* b,
                                 uint32_t max_placeholders = 16);

// =========================================================================
// ConvexClosure: Exact Rational Affine Hull + Polyhedral Envelope + Rays
// =========================================================================

struct LinearConstraint {
    std::vector<Rational> coeffs; // Length dim: sum_j coeffs[j] * v_j {<=, <, ==} rhs
    Rational rhs = Rational::zero();
    bool is_eq = false;
    bool is_strict = false;
};

struct ConvexClosureResult {
    bool valid = false;
    uint32_t dim = 0;        // Ambient dimension k
    uint32_t affine_dim = 0; // Direction-space rank r (0 <= r <= k)

    // Parametric representation of aff(P):
    //   v(t) = origin + sum_{q=0}^{r-1} t_q * basis[q]
    // where basis[q][pivot_cols[q]] == 1 and basis[q'][pivot_cols[q]] == 0 (q' != q).
    std::vector<Rational> origin;
    std::vector<uint32_t> pivot_cols;
    std::vector<std::vector<Rational>> basis;

    // Exact implicit affine equalities A * v = b (k - r equations, canonical integer coeffs)
    std::vector<LinearConstraint> affine_eqs;

    // Parameter coordinates t^{(i)} in Q^r for each deduplicated input point (chronological)
    std::vector<std::vector<Rational>> param_points;

    // Tight polyhedral envelope in parameter space Q^r: F * t <= g
    std::vector<LinearConstraint> param_hull_ineqs;

    // Ray-extrapolated cones in parameter space Q^r (ray-consistent subsets of hull facets)
    std::vector<std::vector<LinearConstraint>> param_ray_cones;

    // Bounding inequalities lifted back to ambient space Q^k: C * v <= d
    std::vector<LinearConstraint> ambient_ineqs;
};

class ConvexClosure {
public:
    // Compute exact rational affine hull (via RREF), polyhedral envelope, and extrapolated cones.
    static ConvexClosureResult compute(const std::vector<std::vector<Rational>>& points);
};

// =========================================================================
// LemmaCluster & Global Guidance Engine (Subsume + Conjecture + Refinement)
// =========================================================================

enum class ClusterSource : uint8_t {
    Lemma = 0, // Learned lemma (blocked cube)
    Pob   = 1, // Proof Obligation (POB cube)
};

struct ClusterObservation {
    uint32_t level = 0;
    std::vector<Rational> rhs_vec;     // Constant tuple in Q^k
    std::vector<Rational> model_point; // Optional numeric state point in Q^d
    std::vector<Term*> orig_pob_lits;  // Optional ungeneralized originating cube literals
};

struct LemmaCluster {
    uint32_t rel_id = 0;
    ClusterSource source = ClusterSource::Lemma;
    std::string pattern_sig;
    std::vector<NormAtom> template_atoms;
    std::vector<size_t> linear_indices;
    std::deque<ClusterObservation> obs;
    uint32_t gas = 6;
    uint32_t last_triggered_size = 0;
    bool subsumed = false;
};

struct SupportObservation {
    uint32_t level = 0;
    std::vector<Rational> coeff_rhs_vec; // [a_0, ..., a_{m-1}, rhs]
    std::vector<Rational> model_point;
};

struct SupportCluster {
    uint32_t rel_id = 0;
    GuideAtomKind kind = GuideAtomKind::LinLeq;
    bool is_int = true;
    std::vector<Term*> support_terms; // Ordered terms in support
    std::vector<Term*> guard_lits;    // Identical opaque/stationary guards
    std::deque<SupportObservation> obs;
    uint32_t gas = 4;
    uint32_t last_triggered_size = 0;
};

struct GuidanceCandidate {
    std::vector<Term*> cube_lits; // Candidate blocked cube C (lemma is not(C))
    bool allow_may_pob = false;   // Eligible for targeted may-POB spawning if Trans-SAT
    uint8_t priority = 0;         // Lower = tried earlier
    const char* origin_tag = "";
};

struct GuidanceConfig {
    uint32_t cluster_threshold = 3;
    uint32_t max_clusters_per_rel = 64;
    uint32_t max_support_clusters_per_rel = 32;
    uint32_t max_obs_per_cluster = 8;
    uint32_t cluster_gas = 24;
    uint32_t max_cube_lits = 24;
};

// Global Guidance controller for ChcSpacer:
// - Groups structurally isomorphic lemmas and POBs via anti-unification into LemmaClusters
// - Groups coefficient-varying linear lemmas into SupportClusters
// - Synthesizes Subsume & Conjecture candidates via exact rational ConvexClosure + QE
// - Refines Init-refuted conjectures using counterexample separation & transition phase guards
class ChcGlobalGuide {
public:
    ChcGlobalGuide(const ChcProblem& prob, const GuidanceConfig& cfg = {});

    // Extract numeric model point over `prob.rels[rel_id].canonical_params` from term values.
    std::vector<Rational> extract_model_point(uint32_t rel_id,
                                              std::span<Term* const> param_vals) const;

    // Observe a newly learned lemma (given as its blocked cube `lemma_cube_lits`) together with
    // the originating POB literals `orig_pob_lits` and optional concrete model values.
    // Populates `out_candidates` if any cluster reaches threshold and has remaining gas.
    void observe_lemma(uint32_t rel_id,
                       uint32_t level,
                       std::span<Term* const> lemma_cube_lits,
                       std::span<Term* const> orig_pob_lits,
                       std::span<Term* const> model_vals,
                       std::vector<GuidanceCandidate>& out_candidates,
                       std::string* out_triggered_cluster_key = nullptr);

    // Observe a real (non-conjecture) POB cube; detects drifting backward POB chains
    // (such as multi-variable stepping queries) before local UNSAT cores discard variables.
    void observe_pob(uint32_t rel_id,
                     uint32_t level,
                     std::span<Term* const> pob_cube_lits,
                     std::span<Term* const> model_vals,
                     std::vector<GuidanceCandidate>& out_candidates,
                     std::string* out_triggered_cluster_key = nullptr);

    // Notify that a global lemma succeeded for a cluster (resets its sliding window).
    void mark_cluster_subsumed(uint32_t rel_id, const std::string& cluster_key);

    // Given a conjectured cube `cand_lits` that was refuted by a base fact with ground state
    // `init_vals`, generate candidate separator literals (true on the bad state, false on init_vals)
    // from variable bounds and extracted transition phase guards.
    std::vector<Term*> refine_against_init(uint32_t rel_id,
                                           std::span<Term* const> cand_lits,
                                           std::span<Term* const> init_vals,
                                           std::span<Term* const> bad_model_vals,
                                           std::span<Term* const> bad_cube_lits) const;

    // Direct helper for unit tests & Subsume: compute subsuming cubes for a cluster via
    // ConvexClosure + exact parameter quantifier elimination (Gaussian + Fourier-Motzkin).
    std::vector<GuidanceCandidate> synthesize_subsume_candidates(const LemmaCluster& cluster) const;

    // Direct helper for Conjecture: drop drifting literals, cancel shared huge constants,
    // and conjecture affine equalities/half-spaces from collected model points.
    std::vector<GuidanceCandidate> synthesize_conjecture_candidates(
        const LemmaCluster& cluster,
        std::span<Term* const> orig_pob_lits,
        std::span<Term* const> model_vals) const;

    // GSpacer `Project` rule: given a triggering cube `cube_lits` (from a cluster or a
    // Trans-SAT conjecture) with concrete `model_vals` and optional `cluster_key`, use
    // MBP variable projection and phase-guard scoping to synthesize generalized Global POBs
    // that leap across loop phases instead of stepping one iteration at a time.
    std::vector<GuidanceCandidate> synthesize_project_pobs(
        uint32_t rel_id,
        std::span<Term* const> cube_lits,
        std::span<Term* const> model_vals,
        const std::string& cluster_key = "") const;

    // Direct helper for coefficient-drifting SupportClusters.
    std::vector<GuidanceCandidate> synthesize_support_candidates(
        const SupportCluster& scluster) const;

    uint32_t num_clusters(uint32_t rel_id) const noexcept;
    const std::vector<Term*>& phase_guards(uint32_t rel_id) const noexcept {
        return rel_info_[rel_id].phase_guards;
    }

private:
    struct RelMeta {
        std::vector<uint32_t> numeric_param_indices;
        std::vector<bool> numeric_param_is_int;
        std::vector<Term*> phase_guards; // Branch/ITE guards over canonical_params
        std::deque<std::vector<Rational>> recent_model_points;
    };

    void init_relation_metadata();
    void observe_cluster_impl(uint32_t rel_id,
                              ClusterSource source,
                              uint32_t level,
                              std::span<Term* const> cube_lits,
                              std::span<Term* const> orig_pob_lits,
                              std::span<Term* const> model_vals,
                              std::vector<GuidanceCandidate>& out_candidates,
                              std::string* out_triggered_cluster_key);
    void observe_support_cluster(uint32_t rel_id,
                                 uint32_t level,
                                 const std::vector<NormAtom>& atoms,
                                 const std::vector<Rational>& model_point,
                                 std::vector<GuidanceCandidate>& out_candidates);
    bool eliminate_params_subsume(const LemmaCluster& cluster,
                                  const ConvexClosureResult& cc,
                                  const std::vector<LinearConstraint>& param_ineqs,
                                  std::vector<Term*>& out_cube_lits) const;
    void append_model_affine_candidates(uint32_t rel_id,
                                        const std::vector<std::vector<Rational>>& model_pts,
                                        std::span<Term* const> bad_cube_lits,
                                        std::vector<GuidanceCandidate>& out) const;

    const ChcProblem& prob_;
    Theory& th_;
    GuidanceConfig cfg_;
    std::vector<RelMeta> rel_info_;
    std::vector<std::unordered_map<std::string, LemmaCluster>> clusters_;
    std::vector<std::unordered_map<std::string, SupportCluster>> support_clusters_;
};

} // namespace helix::chc
