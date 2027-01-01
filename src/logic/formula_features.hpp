#pragma once

#include "logic/logics.hpp"
#include "logic/term.hpp"

#include <cstddef>
#include <span>
#include <string>

namespace helix {

// Unified, read-only AST feature summary shared across HelixSolver, PortfolioDriver,
// MCSAT, EF, and BV/FP/String/FF dispatch. Never mutates Theory::logic().
struct FormulaFeatures {
    bool has_quant = false;
    bool has_patterns = false;
    bool has_lambda = false;
    bool has_match = false;
    bool has_uf = false;
    bool has_arrays = false;
    bool has_bv = false;
    bool has_fp = false;
    bool has_dt = false;
    bool has_strings = false;
    bool has_ff = false;
    bool has_special_relations = false;
    bool has_int = false;
    bool has_real = false;
    bool has_nonlinear_int = false;
    bool has_nonlinear_real = false;
    bool has_div_mod = false;
    bool has_int_real_mix = false;
    bool has_uninterp_sort = false;
    bool truncated = false; // Hit kMaxNodes walk limit; callers must fail safe.

    bool has_arith() const noexcept { return has_int || has_real; }
    bool has_nonlinear_arith() const noexcept { return has_nonlinear_int || has_nonlinear_real; }
    bool has_bv_or_fp() const noexcept { return has_bv || has_fp; }
    bool has_non_bv_fp_theory() const noexcept {
        return has_uf || has_arrays || has_dt || has_strings || has_ff ||
               has_special_relations ||
               has_int || has_real || has_uninterp_sort || has_match;
    }

    void merge(const FormulaFeatures& o) noexcept {
        has_quant |= o.has_quant;
        has_patterns |= o.has_patterns;
        has_lambda |= o.has_lambda;
        has_match |= o.has_match;
        has_uf |= o.has_uf;
        has_arrays |= o.has_arrays;
        has_bv |= o.has_bv;
        has_fp |= o.has_fp;
        has_dt |= o.has_dt;
        has_strings |= o.has_strings;
        has_ff |= o.has_ff;
        has_special_relations |= o.has_special_relations;
        has_int |= o.has_int;
        has_real |= o.has_real;
        has_nonlinear_int |= o.has_nonlinear_int;
        has_nonlinear_real |= o.has_nonlinear_real;
        has_div_mod |= o.has_div_mod;
        has_int_real_mix |= o.has_int_real_mix;
        has_uninterp_sort |= o.has_uninterp_sort;
        truncated |= o.truncated;
    }

    // Build a read-only effective Logics descriptor from the scanned features.
    // Returns ALL if the walk was truncated.
    Logics infer_logic() const;

    // Resolve the effective logic for dispatch:
    // - Explicit specific logic (anything other than ALL/QF_ALL) is returned unchanged.
    // - ALL / QF_ALL (or missing logic) returns infer_logic().
    Logics resolve_effective_logic(const Logics* declared_logic) const;
};

// Single-pass iterative DAG scan over assertions (+ optional assumptions).
// Expands `define-fun` bodies, checks sorts of subterms and binders, and detects
// nonlinear `*`, `div`, `mod`, `to_int`, `to_real`, `is_int`, FP ops, and String/RegLan ops.
FormulaFeatures scan_formula_features(std::span<Term* const> assertions,
                                      std::span<Term* const> assumptions = {},
                                      size_t max_nodes = 200000);

} // namespace helix
