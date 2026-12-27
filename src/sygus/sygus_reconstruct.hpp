#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "sygus/sygus_enumerator.hpp"
#include "sygus/sygus_eval.hpp"
#include "sygus/sygus_grammar.hpp"
#include "sygus/sygus_rewriter.hpp"
#include "sygus/sygus_verifier.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace helix::sygus {

struct ReconstructOptions {
    RewriteLevel rewrite_level = RewriteLevel::EXTENDED;
    bool minimize_grammar = true;
    uint32_t max_shape_size = 4;            // Max AST size for linear shape enumerators
    uint32_t max_concrete_size = 5;         // Max AST size for bottom-up concrete term pools
    uint32_t max_shapes_per_nt = 64;        // Max linear shapes enumerated per NT
    uint32_t max_concrete_per_nt = 256;     // Max raw concrete terms enumerated per NT
    uint32_t max_obligations = 256;         // Total RConsObligation cap
    uint32_t max_rounds = 48;               // Max interleaved shape/concrete rounds
    uint32_t max_smt_equiv_checks = 48;     // Max isolated SMT equivalence checks
    int64_t verify_timeout_ms = 1000;       // Per-SMT-check timeout
    std::string sat_solver = "auto";
    const TimeoutHandler* timeout = nullptr;
};

struct ReconstructStats {
    uint64_t obligations_created = 0;
    uint64_t obligations_solved = 0;
    uint64_t shapes_enumerated = 0;
    uint64_t concrete_terms_enumerated = 0;
    uint64_t smt_equiv_checks = 0;
    bool direct_hit = false;
    bool succeeded = false;
};

// Reconstructs an unrestricted synthesis solution term `target_sol` (for example an ITE
// decision list produced by `SingleInvSolver` or `ChcSolver`) into a restricted user
// `SygusGrammar`, preserving exact target-grammar syntax.
//
// Maintains an obligation DAG (`RConsObligation`: `(NtId target_nt, Term* target_expr)`),
// enumerates linear shapes via `SygusEnumerator(enum_shapes = true)` alongside raw
// bottom-up concrete term pools per nonterminal, matches shapes modulo `SygusRewriter`
// and algebraic normal forms (inequality flips, ITE negation swaps, affine splits),
// propagates solved obligations bottom-up, and verifies both strict syntactic grammar
// membership (`SygusSolver::term_matches_grammar`) and semantic equivalence (or direct
// satisfaction via `opt_verifier`).
//
// Returns `std::nullopt` if reconstruction cannot complete within budget so callers can
// fall back safely to general CEGIS/PBE/Unif without falsely claiming infeasibility.
class SygusReconstruct {
public:
    explicit SygusReconstruct(Theory& th, ReconstructOptions opts = {});

    std::optional<Term*> reconstruct(const SygusGrammar& target_grammar,
                                     Term* target_sol,
                                     SynthVerifier* opt_verifier = nullptr);

    const ReconstructStats& stats() const noexcept { return stats_; }
    const ReconstructOptions& options() const noexcept { return opts_; }
    void set_options(ReconstructOptions opts) { opts_ = std::move(opts); }

private:
    bool is_timed_out() const noexcept;
    bool check_terms_equivalent(Term* a,
                                Term* b,
                                std::span<TermVariable* const> formal_params);

    Theory& th_;
    ReconstructOptions opts_;
    SygusRewriter rewriter_;
    SygusEvaluator evaluator_;
    ReconstructStats stats_;
};

} // namespace helix::sygus
