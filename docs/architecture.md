# Helix Architecture

Helix uses a triple-engine SMT architecture behind a single SMT-LIB 2.6 front-end (`src/smtlib2/`):

1. **Core CDCL(T) Engine** (used for `UF`, `LIA`/`LRA`/`LIRA`, `NIA`/`NRA`, `Array`, `DataType`, quantified formulas, and queries requiring proofs/interpolants):
   - `dpll/`: 2-watched-literal CDCL solver with recursive learnt-clause minimization and decoupled sparse `core_ids` tracking for unsat cores / assumptions.
   - `theory/cclosure/`: Congruence closure with affine offset classes, lazy two-level trigger network (`cc_triggers`), array weak-congruence paths (`array_theory`, `weak_congruence_path`), and algebraic datatypes (`datatype_theory`).
   - `theory/linar/`: Dual simplex with `SOIPivoter` and incremental-linearization `nonlinear_solve` (Sturm isolation, Rational Root Theorem, modular UNSAT checks, hyperbolic factoring, ICP).
   - `theory/quant/`: Conflict-driven hash-consed DAWG + bytecode `EMatching` engine + multi-sort MBQI/CEGAR.
   - `interpolate/`: Proof-level Craig interpolation (`la_interpolator`, `eq_interpolator`, `cc_interpolator`, `array_interpolator`, `datatype_interpolator`, `aux_function_remover`) with symbol-locality and satisfiability self-check.
   - `proof/`: Resolute proof emission, `ProofSimplifier` (`RecyclePivots` + DAG CSE), `ModelProver`, and standalone `helix_proofcheck`.

2. **Independent Bit-Vector Stack** (`src/theory/bv/`, used for non-proof/non-interpolant pure `BV`/`QF_BV`/`QF_ABV`/`QF_UFBV`/`QF_AUFBV`/`UFBV`, including models, assignments, unsat cores, and unsat assumptions):
   - `fast_bv.hpp`: Zero-heap-allocation 64-bit inline bit-vector representation with transparent GMP fallback above 64 bits.
   - `bv_rewriter.{hpp,cpp}` & `bv_preproc.{hpp,cpp}`: DAG-preserving BV/Core/Array rewriting, native `bv*o` overflow ops, `flatten_and`, embedded constraints, and propositional-skeleton preprocessing.
   - `aig.{hpp,cpp}` & `bitblaster.{hpp,cpp}`: Compact linear-probing AIG unique table, incremental `LevelMode` Tseitin CNF encoder, barrel shifters, shared restoring division circuits, and native overflow predicates.
   - `bv_fun_solver.{hpp,cpp}` & `bv_array_solver.{hpp,cpp}`: Modular lemmas-on-demand UF and Array refinement with zero-string-alloc `BvValKey` hashing, store-chain jumping, and canonical lemma deduplication.
   - `bv_sls.{hpp,cpp}`: Verified propagation-based local search for pure `QF_BV`.
   - `bv_inverter.{hpp,cpp}` & `bv_quant.{hpp,cpp}`: Full BV invertibility rules, quantifier body rewriting, generalized DER + exact bijective inverse elimination, connected-component miniscoping, functional Skolemization, `@bqsk_*` Skolem term reuse, UF macro templates (mode / projection / affine offset), and recursive nested MBQI.
   - `src/sat/`: Pluggable `SatSolver` abstraction supporting the built-in `DPLLEngine` backend and optional **CaDiCaL** (`ccadical.h`).

3. **Independent MCSAT Nonlinear Arithmetic Stack** (`src/mcsat/`, namespace `helix::mcsat`, powered by **LibPoly**, used by default for non-proof/non-interpolant `QF_NRA`, `QF_NIA`, `QF_NIRA`, and pure nonlinear arithmetic under `ALL`, controllable via `:mcsat` = `auto`/`on`/`off`):
   - `mcsat_types.{hpp,cpp}` & `mcsat_term_table.{hpp,cpp}`: Independent signed-`TermId` hash-consed term manager (`POLY_EQ0`, `POLY_GE0`, `ROOT_ATOM`, `OR`, `BOOL_EQ`, `BOOL_ITE`, `ARITH_ITE`) with canonical primitive integer polynomials, Int GCD / modular UNSAT checks, and RAII `McsatValue` over LibPoly algebraic numbers.
   - `variable_db.{hpp,cpp}`, `trail.{hpp,cpp}`, `var_queue.{hpp,cpp}`, `watch_list_manager.{hpp,cpp}`: Unified Boolean + Arithmetic model trail with scoped base levels, VSIDS variable heap, two-tier target/best/model value caching, and 2-watched-variable constraint tracking.
   - `conflict.{hpp,cpp}` & `mcsat_solver.{hpp,cpp}`: Full MCSAT search loop with semantic conflict analysis, propagation resolution + substitution, `[backjump-learn]` / `[backjump-decide]`, Luby partial/full restarts, incremental `push`/`pop`, and assumption solving with `unsat_assumption_indices`.
   - `bool_plugin.{hpp,cpp}` & `ite_plugin.{hpp,cpp}`: 2-watched-literal Tseitin CNF BCP plugin with blocking literals and clause DB reduction, plus arithmetic ITE definition lemmas.
   - `na_feasible_set_db.{hpp,cpp}` & `na_plugin.{hpp,cpp}`: LibPoly-backed nonlinear arithmetic plugin with exact integer feasibility operations, QuickXplain minimal infeasible core extraction, base-level interval bound inference and learning, single-cell CAD projection (`ProjectionMap` with reductum, square-free factorization, PSC / optional MGCD, root isolation, root-atom Thom derivative simplification), and QF_NIA floor/ceil integer branching speculation.
   - `preprocessor.{hpp,cpp}` & `helix_mcsat_bridge.{hpp,cpp}`: Scoped definitional equality elimination with exact algebraic model reconstruction, and an iterative memoized SMT-LIB 2.6 bridge supporting `div`/`mod`/`/`/`abs`/`to_int`/`is_int`/`divisible`, exact `--check-models` verification, and `(root-obj ...)` formatting for irrational algebraic values.
