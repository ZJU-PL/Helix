#pragma once

#include "theory/strings/string_state.hpp"
#include "theory/strings/unicode_string.hpp"

#include <cstdint>
#include <unordered_set>
#include <vector>

namespace helix::strings {

// CaDiCaL-powered Bounded SAT Word-Equation Solver (Woorpje/Ostrich-style).
//
// Extracts active word equations, length bounds, and disequalities from StringState,
// encodes bounded-length word alignment into SAT via CaDiCaL, and (for large lower
// bounds such as Kepler `len(x) > 16000`) attempts verified single- and joint-variable
// periodic pumping on small SAT witnesses.
//
// Soundness guarantee: SAT-only helper! Every decoded (or pumped) witness is directly
// verified against all extracted equations, bounds, and disequalities in C++, and is
// communicated to DPLLEngine EXCLUSIVELY via 100% sound tautology splits
// `(= v W_v) \/ (not (= v W_v))` suggested via StringState::suggest_decision_term().
// Never claims UNSAT from bounded SAT.
class BoundedSatWeqSolver {
public:
    explicit BoundedSatWeqSolver(StringState& state);

    // Run bounded SAT search on active word equations.
    // - `eager == true` (`--strings-sat-bmc` mode): runs before CoreSolver splitting with
    //   larger length ladder and higher conflict budget.
    // - `eager == false` (default auto-trigger): runs with tight budget only once
    //   hard/looping word equations appear and no complex extf/regexes are active.
    // Returns true if witness tautology splits were emitted.
    bool check_bounded_sat(bool eager);

    void reset_check_sat_counters() { attempts_used_ = 0; tried_sigs_.clear(); }
    void backtrack_all() {}
    void push() {}
    void pop() { reset_check_sat_counters(); }

private:
    struct Token {
        bool is_var = false;
        uint32_t var_id = 0;
        UString lit;
    };

    struct Equation {
        std::vector<Token> lhs;
        std::vector<Token> rhs;
    };

    struct VarInfo {
        CCTerm* rep = nullptr;
        Term* term = nullptr;
        int64_t orig_lo = 0;
        int64_t orig_ub = -1; // -1 = unbounded
    };

    struct DiseqPair {
        bool lhs_is_var = false;
        bool rhs_is_var = false;
        uint32_t lhs_var = 0;
        uint32_t rhs_var = 0;
        UString lhs_lit;
        UString rhs_lit;
    };

    struct Problem {
        std::vector<VarInfo> vars;
        std::vector<Equation> eqs;
        std::vector<DiseqPair> diseqs;
        std::vector<uint32_t> alphabet;
        uint64_t sig = 0;
    };

    bool extract_problem(bool eager, Problem& out) const;
    static bool verify_eqs(const Problem& prob, const std::vector<UString>& vals);
    static bool verify_all(const Problem& prob, const std::vector<UString>& vals, bool check_bounds);
    static bool try_solve_unary_projection(const Problem& prob, std::vector<UString>& out_witness);
    static bool pump_witness(const Problem& prob, std::vector<UString>& vals);
    bool solve_round(const Problem& prob,
                     uint32_t l_max,
                     uint32_t n_max,
                     int64_t conflict_limit,
                     size_t max_clauses,
                     bool eager,
                     std::vector<UString>& out_witness) const;

    StringState& state_;
    uint32_t attempts_used_ = 0;
    std::unordered_set<uint64_t> tried_sigs_;
};

} // namespace helix::strings
