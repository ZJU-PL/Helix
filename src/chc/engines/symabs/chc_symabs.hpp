#pragma once

#include "chc/analysis/chc_karr.hpp"
#include "chc/chc_clause.hpp"
#include "chc/engines/symabs/chc_symabs_domain.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <memory>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace helix::chc {

SymAbsDomainKind parse_symabs_domain(std::string_view name) noexcept;
std::string_view symabs_domain_name(SymAbsDomainKind kind) noexcept;

struct SymAbsConfig {
    SymAbsDomainKind domain = SymAbsDomainKind::Auto;
    bool enable_lbe = true;
    uint32_t max_lbe_dag_nodes = 256;
    uint32_t max_lbe_clauses = 256;
    uint32_t widening_delay = 2;
    uint32_t max_threshold_widening_steps = 8;
    uint32_t narrowing_iters = 4;
    bool enable_guided_restart = true;    // Halbwachs-Henry 1-shot restart with narrowed landmarks
    uint32_t max_iterations = 0;          // 0 = unlimited (governed by timeout/rlimit)
    uint32_t max_oct_cluster = 8;         // Max numeric vars per Zone/Octagon cluster
    uint32_t max_partition_bits = 3;      // Max state-partitioning bits (Bool params + demand-driven guards, 0 = off)
    uint32_t max_extra_templates = 16;    // Max extra dynamic linear templates per relation
    bool use_karr_seed = true;
    bool verify_solution = true;
    std::string sat_solver = "auto";
    const std::vector<RelAffineInvariant>* precomputed_karr = nullptr;
};

struct SymAbsResult {
    LBool status = LBool::UNKNOWN; // SAT (verified safe), UNSAT (verified CEX), or UNKNOWN
    ChcSolution solution;
    ChcCounterexample cex;
    uint32_t iterations = 0;
    uint32_t alpha_calls = 0;
    SymAbsDomainKind final_domain = SymAbsDomainKind::Interval;
    std::string reason_unknown;
    // Proven globally 1-inductive post-fixpoint invariants per original rel_id
    // (populated ONLY upon converged, verified post-fixpoint; empty on timeout/abort).
    std::unordered_map<uint32_t, std::vector<Term*>> inductive_invariants;
};

class ChcSymAbs {
public:
    static bool is_applicable(const ChcProblem& prob, std::string* out_reason = nullptr);

    static SymAbsResult solve(const ChcProblem& prob,
                              const SymAbsConfig& cfg = {},
                              const TimeoutHandler* timeout = nullptr);
};

// Resumable Symbolic Abstraction session preserving LBE/WTO/Karr analysis, persistent
// per-clause workers, and abstract state across portfolio rounds and domain escalations.
class ChcSymAbsSession {
public:
    ChcSymAbsSession(const ChcProblem& prob, const SymAbsConfig& cfg = {});
    ~ChcSymAbsSession();
    ChcSymAbsSession(const ChcSymAbsSession&) = delete;
    ChcSymAbsSession& operator=(const ChcSymAbsSession&) = delete;

    // Run (or resume) fixpoint analysis on the current abstract domain up to `max_iterations`
    // total iterations (0 = unlimited).
    SymAbsResult run(uint32_t max_iterations, const TimeoutHandler* timeout = nullptr);

    // Escalate to the next richer abstract domain (Interval -> Zone -> Octagon -> PolyTemplate),
    // skipping domains that add no new templates for this problem. Returns false when exhausted.
    bool escalate_domain();

    SymAbsDomainKind current_domain() const noexcept;

private:
    struct Impl;
    std::unique_ptr<Impl> impl_;
};

} // namespace helix::chc
