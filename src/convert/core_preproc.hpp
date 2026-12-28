#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix {

// Tracks whether subterms occur once (unique parent) or multiple times (shared)
// across a batch of assertions.
class SharedTermMap {
public:
    void clear();
    void add_term(Term* root);
    void add_terms(const std::vector<Term*>& roots);

    bool is_shared(Term* t) const;
    Term* unique_parent(Term* t) const; // nullptr if unseen or shared
    const std::unordered_set<Term*, TermPtrHash, TermPtrEq>& shared_set() const noexcept {
        return shared_;
    }

private:
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> parent_;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> shared_;
};

// BFS factoring of common conjuncts out of disjunctions:
//   (or (and A B1) (and A B2) ... (and A Bn))  ==>  (and A (or B1 B2 ... Bn))
Term* factor_common_conjuncts(Theory& th, Term* formula, size_t max_nodes = 2048);

// Equality abstract domain (term partition with exact meet and join).
class EPartition {
public:
    // Equivalence classes represented as sorted vectors of size >= 2 (canonical pointers).
    std::vector<std::vector<Term*>> classes;

    bool empty() const noexcept { return classes.empty(); }
    static EPartition make_eq(Term* a, Term* b);
    // Conjunction: smallest partition containing both p1 and p2.
    static EPartition meet(const EPartition& p1, const EPartition& p2);
    // Disjunction: largest partition contained in both p1 and p2 (implied by p1 \/ p2).
    static EPartition join(const EPartition& p1, const EPartition& p2);
};

// Extracts globally implied equalities from disjunctive assertions.
std::vector<Term*> learn_implied_equalities(Theory& th,
                                            const std::vector<Term*>& assertions,
                                            size_t max_nodes = 16384);

// 3-phase variable elimination by substitution with Tarjan SCC cycle removal.
// Eliminated definitions are appended to `out_elim_defs` in reverse-topological order so
// models can recover values of eliminated variables accurately.
// Safe for quantifier-free assertions; skips formulas with quantifiers/match terms.
bool apply_core_subst(Theory& th,
                      std::vector<Term*>& assertions,
                      std::vector<std::pair<Term*, Term*>>& out_elim_defs);

// Recognizes families of Boolean-guarded constant numeric assignments such as
//   (x1 /\ x2 => t = 2), (~x1 /\ x2 => t = 1), (x1 /\ ~x2 => t = 1), (~x1 /\ ~x2 => t = 0)
// and synthesizes a single affine definition `t = c0 + sum c_i * (ite x_i 1 0)`.
bool apply_conditional_definitions(Theory& th, std::vector<Term*>& assertions);

// Detects UF range constraints (or (= t c_1) ... (= t c_n)) over distinct uninterpreted
// constants invariant under swap(c_0, c_1) and cyclic shift(c_0 -> c_1 -> ... -> c_0),
// and emits progressive symmetry-breaking clauses.
bool apply_symmetry_breaking(Theory& th, std::vector<Term*>& assertions);

// Tidies quantified formulas (veriT qnt-tidy style):
//   - drops unused bound variables (qnt_rm_unused),
//   - joins adjacent same-polarity quantifiers (qnt_join),
//   - alpha-canonicalizes bound variables in topological first-occurrence order (qnt_canon_rename),
//   - deduplicates syntactically identical assertions.
// Skips quantifiers carrying :pattern / :no-pattern annotations or let/match/lambda subterms.
bool tidy_quantifiers(Theory& th, std::vector<Term*>& assertions);

// Constructive Z3-style model reconstruction entry for unconstrained simplification.
// Replayed in ModelBuilder::build() BEFORE core_subst's elim_defs_.
struct UnconstrainedModelStep {
    enum class Kind : uint8_t {
        ScalarDef,  // 0-ary uninterpreted constant `var_term` := evaluate(rhs_term)
        UfConstDef, // k-ary single-occurrence UF `uf_fun` := constant function returning evaluate(rhs_term)
    };
    Kind kind = Kind::ScalarDef;
    Term* var_term = nullptr;
    Term* rhs_term = nullptr;
    FunctionSymbol* uf_fun = nullptr;
};

// Simplifies quantifier-free formulas by replacing maximal unconstrained compound
// subterms (whose unique-occurrence unconstrained leaves make the subterm surjective
// over its sort) with fresh unconstrained constants (or `true` at assertion root).
// When `out_model_steps` is non-null, emits exact Z3-style constructive right-inverses
// so models (`:produce-models` / `--check-models`) reconstruct soundly.
size_t apply_unconstrained_simp(Theory& th,
                                std::vector<Term*>& assertions,
                                std::vector<UnconstrainedModelStep>* out_model_steps = nullptr);

// Runs all safe level-0 core preprocessing passes in sequence.
struct CorePreprocStats {
    size_t factored_disj = 0;
    size_t tidied_quants = 0;
    size_t eliminated_vars = 0;
    size_t unconstrained_elims = 0;
    size_t cond_defs = 0;
    size_t learned_eqs = 0;
    size_t sym_clauses = 0;
};

CorePreprocStats run_core_preproc(Theory& th,
                                  std::vector<Term*>& assertions,
                                  std::vector<std::pair<Term*, Term*>>& out_elim_defs,
                                  bool enable_symmetry_breaking,
                                  bool enable_unconstrained_simp = false,
                                  std::vector<UnconstrainedModelStep>* out_unc_model_steps = nullptr);

} // namespace helix
