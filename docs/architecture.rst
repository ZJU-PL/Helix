Helix Architecture
==================

Helix uses a multi-engine SMT architecture behind a unified SMT-LIB 2.6 front-end (``src/smtlib2/``, plus optional ``PortfolioDriver`` and ``DIMACS``/``WCNF``/``OPB``/``LP`` parsers) and Z3-compatible C/C++/Python APIs (``include/helix/``, ``src/api/``, ``python/helix/``):

1. **Core CDCL(T) Engine** (used for ``UF``, ``LIA``/``LRA``/``LIRA``, ``IDL``/``RDL``, ``NIA``/``NRA`` fallback, ``Array``, ``DataType``, ``String``/``RegLan``, quantified formulas, user propagators, and queries requiring Resolute/Alethe proofs or interpolants):

   * ``dpll/``: 2-watched-literal CDCL solver with recursive learnt-clause minimization and decoupled sparse ``core_ids`` tracking for unsat cores / assumptions.
   * ``theory/cclosure/``: Congruence closure with affine offset classes, lazy two-level trigger network (``cc_triggers``), array weak-congruence paths (``array_theory``, ``weak_congruence_path``), and algebraic datatypes (``datatype_theory``).
   * ``theory/difflogic/``: Dedicated fast path for ``QF_IDL`` / ``QF_RDL``.
   * ``theory/linar/``: Dual simplex with ``SOIPivoter`` and incremental-linearization ``nonlinear_solve`` (Sturm isolation, Rational Root Theorem, modular UNSAT checks, hyperbolic factoring, ICP).
   * ``theory/strings/``: Native incremental SMT-LIB 2.6 ``String`` & ``RegLan`` solver (``base_solver``, ``core_solver``, ``extf_solver``, ``regexp_solver``, ``symbolic_derive``, ``regex_length_abs``, ``parikh_refuter``, ``periodic_rewriter``, ``morphism_solver``, ``bounded_sat_weq``, and geometric FMF).
   * ``theory/quant/``: Conflict-driven hash-consed DAWG + bytecode ``EMatching`` engine + multi-sort MBQI/CEGAR.
   * ``theory/user_propagator.{hpp,cpp}``: Callback-based custom theory propagator plugin (``push``, ``pop``, ``fixed``, ``final``, ``eq``, ``diseq``, ``created``, ``decide``, ``next_split``).
   * ``exists_forall/``: ``EfSolver`` (Exists-Forall CEGAR with Model-Based Projection from ``src/model/mbp/``) and optional ``QsatSolver``.
   * ``interpolate/``: Proof-level Craig interpolation (``la_interpolator``, ``eq_interpolator``, ``cc_interpolator``, ``array_interpolator``, ``datatype_interpolator``, ``aux_function_remover``, ``interpolant_purifier``) with symbol-locality and satisfiability self-check.
   * ``proof/``: Resolute proof emission (``resolute_rules``), ``AletheProof`` exporter & checker, ``ProofSimplifier`` (``RecyclePivots`` + ``LowerUnits`` + DAG CSE), ``ModelProver``, and standalone ``helix_proofcheck``.

2. **Independent Bit-Vector & Floating-Point Stack** (``src/theory/bv/`` & ``src/theory/fp/``, used for non-Resolute-proof / non-interpolant ``BV``/``QF_BV``/``QF_ABV``/``QF_UFBV``/``QF_AUFBV``/``UFBV`` and ``FP``/``BVFP`` queries, including models, assignments, unsat cores, unsat assumptions, and ``QF_BV`` LRAT proofs):

   * ``fast_bv.hpp``: Zero-heap-allocation 64-bit inline bit-vector representation with transparent GMP fallback above 64 bits.
   * ``bv_rewriter.{hpp,cpp}`` & ``bv_preproc.{hpp,cpp}``: DAG-preserving BV/Core/Array rewriting, native ``bv*o`` overflow ops, ``flatten_and``, embedded constraints, and propositional-skeleton preprocessing.
   * ``aig.{hpp,cpp}`` & ``bitblaster.{hpp,cpp}``: Compact linear-probing AIG unique table, incremental ``LevelMode`` Tseitin CNF encoder, barrel shifters, shared restoring division circuits, and native overflow predicates.
   * ``bv_fun_solver.{hpp,cpp}`` & ``bv_array_solver.{hpp,cpp}``: Modular lemmas-on-demand UF and Array refinement with zero-string-alloc ``BvValKey`` hashing, store-chain jumping, and canonical lemma deduplication.
   * ``bv_sls.{hpp,cpp}``: Verified propagation-based local search for pure ``QF_BV``.
   * ``bv_inverter.{hpp,cpp}`` & ``bv_quant.{hpp,cpp}``: Full BV invertibility rules, quantifier body rewriting, generalized DER + exact bijective inverse elimination, connected-component miniscoping, functional Skolemization, ``@bqsk_*`` Skolem term reuse, UF macro templates (mode / projection / affine offset), and recursive nested MBQI.
   * ``theory/fp/``: Bit-accurate IEEE-754 **SymFPU** word-blasting (``fp_word_blaster``, ``fp_rewriter``, ``symfpu_wrapper``) plus optional **MPFR** concrete evaluation (``fp_value``).
   * ``src/sat/``: Pluggable ``SatSolver`` abstraction supporting **CaDiCaL** (≥ 3.0, with ASCII LRAT tracing via ``lrat_proof``), **Kissat**, and **CryptoMiniSat**.

3. **Independent MCSAT Nonlinear Arithmetic Stack** (``src/mcsat/``, namespace ``helix::mcsat``, powered by **LibPoly**, used by default for non-proof/non-interpolant ``QF_NRA``, ``QF_NIA``, ``QF_NIRA``, and pure nonlinear arithmetic under ``ALL``, controllable via ``:mcsat`` = ``auto``/``on``/``off``):

   * ``mcsat_types.{hpp,cpp}`` & ``mcsat_term_table.{hpp,cpp}``: Independent signed-``TermId`` hash-consed term manager (``POLY_EQ0``, ``POLY_GE0``, ``ROOT_ATOM``, ``OR``, ``BOOL_EQ``, ``BOOL_ITE``, ``ARITH_ITE``) with canonical primitive integer polynomials, Int GCD / modular UNSAT checks, and RAII ``McsatValue`` over LibPoly algebraic numbers.
   * ``variable_db.{hpp,cpp}``, ``trail.{hpp,cpp}``, ``var_queue.{hpp,cpp}``, ``watch_list_manager.{hpp,cpp}``: Unified Boolean + Arithmetic model trail with scoped base levels, VSIDS variable heap, two-tier target/best/model value caching, and 2-watched-variable constraint tracking.
   * ``conflict.{hpp,cpp}`` & ``mcsat_solver.{hpp,cpp}``: Full MCSAT search loop with semantic conflict analysis, propagation resolution + substitution, ``[backjump-learn]`` / ``[backjump-decide]``, Luby partial/full restarts, incremental ``push``/``pop``, and assumption solving with ``unsat_assumption_indices``.
   * ``bool_plugin.{hpp,cpp}``, ``ite_plugin.{hpp,cpp}``, ``uf_plugin.{hpp,cpp}``: 2-watched-literal Tseitin CNF BCP plugin, arithmetic ITE definition lemmas, and equality/UF graphs (``eq_graph``, ``weak_eq_graph``).
   * ``na_feasible_set_db.{hpp,cpp}`` & ``na_plugin.{hpp,cpp}``: LibPoly-backed nonlinear arithmetic plugin with exact integer feasibility operations, QuickXplain minimal infeasible core extraction, base-level interval bound inference and learning, single-cell CAD projection (``ProjectionMap`` with reductum, square-free factorization, PSC / optional MGCD, root isolation, root-atom Thom derivative simplification), and ``QF_NIA`` floor/ceil integer branching speculation.
   * ``preprocessor.{hpp,cpp}`` & ``helix_mcsat_bridge.{hpp,cpp}``: Scoped definitional equality elimination with exact algebraic model reconstruction, and an iterative memoized SMT-LIB 2.6 bridge supporting ``div``/``mod``/``/``/``abs``/``to_int``/``is_int``/``divisible``, exact ``--check-models`` verification, and ``(root-obj ...)`` formatting for irrational algebraic values.

4. **Optimization Modulo Theories** (``src/opt/``):

   * ``OptContext`` manages hard/soft constraints, tracked assertions, ``maximize``/``minimize``, and ``lex``/``box``/``pareto`` priorities.
   * Backed by ``MaxSmt`` (``maxres``, ``rc2``, ``linear``, ``maxresw``, ``pd-maxres``, ``maxres-bin``, ``rc2bin``), ``OptSmt`` (``basic``, ``symba``), ``lp_relaxation``, ``sat_maxsat``, and ``WCNF``/``OPB``/``LP`` parsers (``opt_parse``).

5. **Constrained Horn Clause (CHC) Engine** (``src/chc/``):

   * ``ChcSolver`` orchestrates preprocessing, forward symbolic execution (``chc_symex``), bottom-up CEGAR with tree/template interpolation (``chc_cegar``, ``chc_tree_interp``, ``chc_template_interp``), Spacer-PDR with Inductive Unsat Cores & Global Guidance (``chc_spacer``, ``chc_spacer_iuc``, ``chc_global_guide``), k-Induction (``chc_kind``), TPA (``chc_tpa``), Bit-IC3 (``chc_bit_ic3*``), QuIC3 (``chc_quant_array*``), loop acceleration (``chc_accel``), and independent invariant verification (``chc_verifier``).

For user-facing documentation, see :doc:`docs/index.md </index>`.
