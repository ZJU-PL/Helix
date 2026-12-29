#pragma once

#include "induct/induct_types.hpp"
#include "smtlib2/helix_solver.hpp"

#include <optional>
#include <span>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::induct {

// Tracks active recursive parameter positions for functions defined via
// `define-fun-rec` or quantified constructor/arithmetic recursion axioms
// (inspired by Vampire's FunctionDefinitionHandler / ActiveOccurrenceIterator).
class ActivePositionAnalyzer {
public:
    void analyze(std::span<const RecFunDef> rec_defs, std::span<Term* const> axioms);

    bool is_active(const FunctionSymbol* fn, size_t arg_idx) const noexcept;
    bool is_recursive_fun(const FunctionSymbol* fn) const noexcept;

    // Rank candidate induction variables, ground Skolem constants, and active compound subterms.
    std::vector<InductionTarget> rank_targets(const GoalProblem& problem,
                                              bool allow_adt,
                                              bool allow_int,
                                              bool allow_subterms = true) const;

private:
    void analyze_quant_axiom(const Term* ax);
    void mark_active(const FunctionSymbol* fn, size_t idx);

    std::unordered_map<const FunctionSymbol*, uint64_t> active_mask_;
    std::unordered_set<const FunctionSymbol*> rec_funs_;
};

// Extracts candidate inductive GoalProblems from raw SMT-LIB assertions, preserving
// 0-based input assertion indices for UNSAT core provenance.
class GoalExtractor {
public:
    static std::vector<GoalProblem> extract(Theory& th,
                                            std::span<Term* const> assertions,
                                            std::span<Term* const> rec_fun_axioms);

    static bool is_inductive_adt_sort(const Sort* s);
    static bool is_wrapper_adt_sort(const Sort* s);

    // Extract integer lower/upper bound hints (constant AND symbolic bounds) from hypotheses.
    static void extract_int_bounds(Theory& th,
                                   std::span<Term* const> hyps,
                                   std::vector<IntBoundHint>& out);

    // Extract integer bound hints from disjunctive guards like `(or (< x b) P)` or `(or (not (>= x b)) P)`.
    static void extract_int_bounds_from_disj(Theory& th,
                                             Term* body,
                                             std::vector<IntBoundHint>& out);
};

// Extracts exhaustive functional-induction branch schemes directly from `define-fun-rec`
// definitions and recursive quantified `ite` / `match` / constructor-case axioms.
class FunctionalSchemeExtractor {
public:
    static std::vector<FunctionalScheme> extract(Theory& th,
                                                 std::span<const RecFunDef> rec_defs,
                                                 std::span<Term* const> assertions,
                                                 std::span<Term* const> rec_axioms);
};

enum class QuickCheckResult : uint8_t {
    Pass = 0,      // No ground counterexample found (true or inconclusive on all test tuples)
    Falsified = 1, // Definite ground counterexample observed!
};

// Lightweight bounded ground evaluator for `define-fun-rec` and constructor/arithmetic
// quantified equations over small ADT/Int/Bool/uninterpreted test values.
// Strictly a negative filter: returns `Falsified` ONLY when an assignment evaluates
// deterministically to `false` with zero missing rules and zero fuel/overflow failures.
class GroundQuickChecker {
public:
    struct QcVal {
        enum class Kind : uint8_t { Bool, Int, Ctor, Uninterp };
        Kind kind = Kind::Bool;
        bool bval = false;
        int64_t ival = 0;
        const FunctionSymbol* ctor = nullptr;
        Sort* sort = nullptr;
        uint32_t uval = 0;
        std::vector<QcVal> args;

        bool operator==(const QcVal& o) const noexcept;
    };

    GroundQuickChecker(Theory& th,
                       std::span<const RecFunDef> rec_defs,
                       std::span<Term* const> axioms);

    QuickCheckResult check_universal(std::span<TermVariable* const> vars, Term* body);
    bool has_rules() const noexcept { return !rules_.empty(); }
    bool has_rule_for(const FunctionSymbol* fn) const noexcept { return rules_.count(fn) != 0; }

private:
    struct QcRule {
        std::vector<Term*> arg_pats;
        Term* guard = nullptr;
        Term* rhs = nullptr;
        std::unordered_set<TermVariable*> pat_vars;
        int specificity = 0;
    };

    struct MemoKey {
        const FunctionSymbol* fn = nullptr;
        std::vector<QcVal> args;
        bool operator==(const MemoKey& o) const noexcept { return fn == o.fn && args == o.args; }
    };
    struct MemoKeyHash {
        size_t operator()(const MemoKey& k) const noexcept;
    };

    void add_rules_from_axiom(Term* ax);
    const std::vector<QcVal>& get_test_values(Sort* s);
    std::vector<QcVal> build_test_values(Sort* s, uint32_t depth);

    bool match_pattern(Term* pat, const QcVal& val,
                       const std::unordered_set<TermVariable*>& pat_vars,
                       std::unordered_map<const TermVariable*, QcVal>& env) const;

    std::optional<QcVal> eval_term(Term* t,
                                   std::unordered_map<const TermVariable*, QcVal>& env,
                                   int& fuel,
                                   int depth);

    Theory& th_;
    std::unordered_map<const FunctionSymbol*, std::vector<QcRule>> rules_;
    std::unordered_set<const FunctionSymbol*> rec_def_funs_;
    std::unordered_map<const Sort*, std::vector<QcVal>> test_val_cache_;
    std::unordered_map<MemoKey, std::optional<QcVal>, MemoKeyHash> eval_memo_;
};

} // namespace helix::induct
