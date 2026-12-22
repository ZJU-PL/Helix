#pragma once

#include "dpll/dpll_atom.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix {

class CCAnnotation;

// Craig interpolation engine over DPLLEngine resolution DAGs.
// Supports linear sequences (p_0, ..., p_{n-1}) and tree partitions (start_of_subtree),
// with Pudlák symmetric resolution combination, Farkas-sum LA interpolation, and
// CC-path EUF interpolation.
class Interpolator {
public:
    Interpolator(Theory& theory, const Clause* unsat_clause,
                 const std::unordered_map<std::string, int>& assertion_to_partition,
                 int num_partitions,
                 std::span<const int> start_of_subtree,
                 std::span<Term* const> partition_formulas = {});

    std::vector<Term*> compute_interpolants();

    // Symbol coloring utilities (also useful for interpolant checking)
    static void collect_symbols(const Term* t, std::unordered_set<FunctionSymbol*>& out);

private:
    enum class Color : uint8_t { A = 1, B = 2, AB = 3 };

    Term* compute_single_cut(int cut_start, int cut_end, bool& out_has_mixed);
    Term* project_a_summary(const std::vector<Term*>& a_inputs, int cut_start, int cut_end);
    bool is_pure_ab(const Term* t, int cut_start, int cut_end) const;
    bool is_mixed_term(const Term* t, int cut_start, int cut_end) const;
    Color classify_symbol(FunctionSymbol* fn, int cut_start, int cut_end) const;
    Color classify_term(const Term* t, int cut_start, int cut_end) const;
    Color classify_literal(Literal l, int cut_start, int cut_end) const;
    bool is_in_a(int part_idx, int cut_start, int cut_end) const noexcept {
        return part_idx >= cut_start && part_idx <= cut_end;
    }

    Term* interpolate_leaf(const Clause* cls, int cut_start, int cut_end, bool& out_mixed);
    Term* interpolate_la_lemma(const Clause* cls, int cut_start, int cut_end, bool& out_mixed);
    Term* interpolate_cc_lemma(const Clause* cls, int cut_start, int cut_end, bool& out_mixed);
    Term* interpolate_array_lemma(const Clause* cls, const CCAnnotation* ann, int cut_start, int cut_end, bool& out_mixed);
    int lookup_partition(const SourceAnnotation* sa) const;

    Theory& th_;
    const Clause* unsat_clause_;
    const std::unordered_map<std::string, int>& part_map_;
    int num_parts_;
    std::vector<int> start_of_subtree_;
    std::vector<Term*> part_formulas_;
    std::unordered_map<Term*, int, TermPtrHash, TermPtrEq> part_formula_map_;

    // Precomputed symbol occurrence bitmasks/sets per partition
    std::vector<std::unordered_set<FunctionSymbol*>> part_syms_;
    std::unordered_map<const Term*, std::unordered_set<FunctionSymbol*>> clause_sym_cache_;
};

} // namespace helix
