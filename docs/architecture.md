# Helix Architecture

Helix uses a dual-engine SMT architecture behind a single SMT-LIB 2.6 front-end (`src/smtlib2/`):

1. **Core CDCL(T) Engine** (used for `UF`, `LIA`/`LRA`/`LIRA`, `NIA`/`NRA`, `Array`, `DataType`, quantified formulas, and BV queries requiring proofs/interpolants):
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
