#pragma once

#include "dpll/dpll_engine.hpp"
#include "logic/rational.hpp"
#include "logic/theory.hpp"
#include "theory/cclosure/cclosure.hpp"
#include "theory/linar/linar_solve.hpp"

#include <cstddef>
#include <cstdint>
#include <unordered_map>
#include <vector>

namespace helix {

class Clausifier;
class QuantifierTheory;

// Strictly UNSAT-only Counterexample-Guided Quantifier Instantiation (CEGQI).
//
// Invoked from QuantifierTheory::final_check() when E-matching makes no progress.
// Targets active universal quantifiers over Int, Real, Bool, Datatype, and BitVec
// sorts (including mixed UFLIA / UFDTLIA / AUFLIA / BV quantifiers):
//   - Linear Int/Real virtual-term selection & MBP-style symbolic bound projection
//     (equalities, tightest lower/upper bounds, boundary +/- 1 shifts, Real midpoints,
//      integer floor/ceil rounding for |c| > 1, and active LinAr terms/bounds).
//   - Model-guided counterexample evaluation over current (DPLL + CC + LinAr) model
//     to prioritize symbolic witnesses that falsify the quantified body immediately.
//   - Bool domain enumeration ({false, true}), Datatype constructor/tester witnesses,
//     and BitVec boundary / neighbor witnesses.
//
// Soundness guarantees:
//   - ONLY emits logically valid universal instantiation lemmas `guard => phi[x := t*]`
//     via QuantifierTheory::emit_quant_inst() (100% proof-carrying).
//   - NEVER certifies SAT / NEVER sets mbqi_verified_.
class CegqiEngine {
public:
    CegqiEngine(QuantifierTheory& qt, DPLLEngine& engine, CClosure& cc,
                LinArSolve& linar, Clausifier& clausifier);

    // Run one bounded CEGQI round over active quantifiers.
    // Returns true iff at least one new instantiation lemma was emitted.
    bool run_round();

    void push();
    void pop(size_t new_num_quants);
    void backtrack_all();

private:
    struct LinearAtomInfo {
        enum class Kind : uint8_t { LEQ, LT, EQ, NEQ };
        SMTAffineTerm lhs_minus_rhs; // normalized: lhs - rhs <= 0 / < 0 / == 0 / != 0
        Kind kind = Kind::LEQ;
    };

    struct QuantProfile {
        std::vector<LinearAtomInfo> lin_atoms;
        std::vector<Rational> int_consts;
        std::vector<Rational> real_consts;
        std::vector<std::pair<uint32_t, BigInt>> bv_consts; // (width, value)
        std::unordered_map<TermVariable*, std::vector<std::string_view>> dt_tested_ctors;
    };

    struct ScoredCand {
        Term* term = nullptr;
        bool is_symbolic = false; // prefer symbolic bounds over concrete numeric constants
        int priority = 0;         // lower is better
    };

    bool is_proof_safe_term(const Term* t) const;
    void extract_profile(Term* body, const std::vector<TermVariable*>& vars, QuantProfile& out);

    // Evaluate an arithmetic term under the current LinAr/CC model (with substitution).
    bool eval_arith_model(Term* t,
                          const std::unordered_map<TermVariable*, Term*>& subst,
                          bool linar_model_ok,
                          Rational& out_val,
                          int depth = 0) const;

    // 3-valued model evaluator (+1 true, -1 false, 0 unknown) for witness selection ONLY.
    int eval_in_model(Term* t,
                      const std::unordered_map<TermVariable*, Term*>& subst,
                      bool linar_model_ok,
                      int depth = 0) const;

    std::vector<ScoredCand> collect_candidates_for_var(
        TermVariable* var,
        const QuantProfile& prof,
        const std::unordered_map<TermVariable*, Term*>& partial_subst,
        bool linar_model_ok);

    bool instantiate_quant(size_t qidx, bool linar_model_ok, size_t& round_budget);

    QuantifierTheory& qt_;
    DPLLEngine& engine_;
    Theory& th_;
    CClosure& cc_;
    LinArSolve& linar_;
    Clausifier& clausifier_;

    uint32_t total_rounds_ = 0;
    std::vector<uint32_t> round_marks_;
    std::vector<uint32_t> per_quant_insts_;
    std::vector<std::vector<uint32_t>> per_quant_marks_;

    static constexpr uint32_t kMaxTotalRounds = 24;
    static constexpr uint32_t kMaxInstPerQuant = 32;
    static constexpr size_t kMaxInstPerRound = 32;
};

} // namespace helix
