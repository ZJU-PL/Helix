Helix Architecture
==================

Helix uses a multi-engine SMT, synthesis, and first-order ATP architecture behind unified front-ends (``src/smtlib2/``, ``src/tptp/``, ``src/dimacs/``, ``src/opt/opt_parse.*``, plus the staged C++ ``PortfolioDriver``) and C/C++/Python APIs (``include/helix/``, ``src/api/``, ``src/api/python/helix/``).

Strictly-Acyclic Static Sub-Libraries
-------------------------------------

``src/CMakeLists.txt`` decomposes the core into 10 strictly-acyclic static sub-libraries linked under the umbrella target ``helix_core`` (``Helix::core``), decoupled through type-erased ``ErasedEngineSlot`` handles and the ``SideEngineHooks`` dispatch table (``src/smtlib2/side_engine_hooks.{hpp,cpp}``, registered by ``src/smtlib2/side_engine_registry.cpp``):

.. list-table::
   :header-rows: 1

   * - Target
     - Depends On
     - Contents
   * - ``helix_cdcl`` (``Helix::cdcl``)
     - CaDiCaL, GMP, optional LibPoly/MPFR/Kissat/CMS
     - ``logic/``, ``option/``, ``dpll/``, ``sat/``, ``convert/``, ``theory/`` (including ``nl/``), ``model/``, ``mcsat/``, ``proof/``, ``interpolate/``, ``util/``, ``smtlib2/``
   * - ``helix_fmb`` (``Helix::fmb``)
     - ``helix_cdcl``
     - Standalone Finite Model Builder (``src/fmb/``)
   * - ``helix_ef`` (``Helix::ef``)
     - ``helix_cdcl``
     - Exists-Forall CEGAR & QSAT solvers (``src/exists_forall/``)
   * - ``helix_opt`` (``Helix::opt``)
     - ``helix_cdcl``
     - MaxSMT / OMT engine and WCNF/OPB/LP parsers (``src/opt/``)
   * - ``helix_chc`` (``Helix::chc``)
     - ``helix_cdcl``, ``helix_opt``
     - Constrained Horn Clause portfolio (``src/chc/``)
   * - ``helix_sygus`` (``Helix::sygus``)
     - ``helix_cdcl``, ``helix_chc``
     - SyGuS-IF 2.1 synthesis, abduction, ``find-synth``, ``:sygus-inference`` (``src/sygus/``)
   * - ``helix_induct`` (``Helix::induct``)
     - ``helix_cdcl``
     - Structural, functional, and integer induction (``src/induct/``)
   * - ``helix_fo`` (``Helix::fo``)
     - ``helix_cdcl``
     - First-order Superposition + AVATAR (``src/fo/``)
   * - ``helix_tptp`` (``Helix::tptp``)
     - ``helix_cdcl``, ``helix_fmb``
     - TPTP CNF/FOF/TFF/TF1 frontend & SZS driver (``src/tptp/``)
   * - ``helix_dimacs`` (``Helix::dimacs``)
     - ``helix_cdcl``
     - DIMACS CNF parser (``src/dimacs/``)

``helix_fo`` and ``helix_induct`` communicate through cross-peer hooks in ``SideEngineHooks`` to avoid circular dependencies.

Major Solver Engines
--------------------

1. **Core CDCL(T) Engine** (used for ``UF``, ``LIA``/``LRA``/``LIRA``, ``IDL``/``RDL``, ``NIA``/``NRA`` fallback, ``Array``, ``DataType``, ``String``/``RegLan``, Special Relations, quantified formulas, user propagators, and queries requiring Resolute/Alethe proofs or interpolants):

   * ``logic/``: Hash-consed terms, sorts, ``Logics``, ``FormulaFeatures`` scanner, ``TermTranslator``, and unified extensional model value utilities (``model_value_utils.{hpp,cpp}``).
   * ``dpll/``: 2-watched-literal CDCL solver with recursive learnt-clause minimization, sparse ``core_ids`` tracking, white-box ``get-consequences`` (``dpll_consequences.cpp``), white-box lookahead cubing (``dpll_lookahead.cpp``), and phase/value preference hints (``prefer`` / ``set-initial-value``).
   * ``theory/cclosure/``: Congruence closure with POD arenas, incremental ``FlatSigTable`` backtracking, ``DistinctGroup``, lazy explanation, affine offset classes, lazy two-level trigger network (``cc_triggers``), array weak-congruence paths (``array_theory``, ``weak_congruence_path``), and algebraic datatypes (``datatype_theory``).
   * ``theory/difflogic/``: Dedicated fast path for ``QF_IDL`` / ``QF_RDL``.
   * ``theory/linar/``: Dual simplex with ``SOIPivoter``, modularized across ``linar_solve.cpp``, ``linar_propagate.cpp``, ``linar_cuts.cpp``, ``diophantine_systems.cpp``, ``integrality_constraints.cpp``, and ``offset_equalities.cpp``.
   * ``theory/nl/``: Split-out incremental-linearization nonlinear arithmetic solver (``nonlinear_solve``, ``nl_icp``, ``nia_bv_approx``) with Sturm isolation, Rational Root Theorem, modular UNSAT checks, hyperbolic factoring, and Candidate ICP.
   * ``theory/strings/``: Native incremental SMT-LIB 2.6 ``String`` & ``RegLan`` solver (``base_solver``, ``core_solver``, ``extf_solver``, ``regexp_solver``, ``symbolic_derive``, ``regex_length_abs``, ``parikh_refuter``, ``periodic_rewriter``, ``morphism_solver``, ``bounded_sat_weq``, KMP/CharClass SFT replace pre-images, unary projection, general loop reduction, and geometric FMF).
   * ``theory/specrels/``: Z3-compatible Special Relations plugin (``SpecialRelationsTheory``) supporting ``partial-order``, ``linear-order``, ``piecewise-linear-order``, ``tree-order``, and irreflexive ``transitive-closure`` over arbitrary sorts with SCC antisymmetry/cycle checking, interpreted-domain strict-separation disequalities, and model construction.
   * ``theory/quant/``: Conflict-driven hash-consed DAWG + bytecode ``EMatching`` engine, UNSAT-only ``CegqiEngine`` (``cegqi.{hpp,cpp}``), ``SygusInstEngine`` (``sygus_inst.{hpp,cpp}``), and multi-sort MBQI/CEGAR.
   * ``theory/user_propagator.{hpp,cpp}``: Callback-based custom theory propagator plugin (``push``, ``pop``, ``fixed``, ``final``, ``eq``, ``diseq``, ``created``, ``decide``, ``on_binding``, ``next_split``).
   * ``exists_forall/``: ``EfSolver`` (Exists-Forall CEGAR with Model-Based Projection from ``src/model/mbp/``) and optional ``QsatSolver``.
   * ``interpolate/``: Proof-level Craig interpolation (``la_interpolator``, ``eq_interpolator``, ``cc_interpolator``, ``array_interpolator``, ``datatype_interpolator``, ``aux_function_remover``, ``interpolant_purifier``) with symbol-locality and satisfiability self-check.
   * ``proof/``: Modularized Resolute proof emission (``resolute_rules_{prop,arith,theory}.cpp``), ``AletheProof`` exporter & checker (``alethe_proof_{core,deriv,bridges,check}.cpp``), ``ProofSimplifier`` (``RecyclePivots`` + ``LowerUnits`` + DAG CSE), ``ModelProver``, and standalone ``helix_proofcheck``.
   * ``smtlib2/``: Consolidated ``HelixSolver`` backend state (``solver_backend_state.hpp``) split across ``helix_solver.cpp``, ``helix_solver_model.cpp``, ``helix_solver_proof_core.cpp``, and ``helix_solver_side_engines.cpp``, plus ``portfolio_driver.{hpp,cpp}``.

2. **Independent Bit-Vector & Floating-Point Stack** (``src/theory/bv/`` & ``src/theory/fp/``, used for non-Resolute-proof / non-interpolant ``BV``/``QF_BV``/``QF_ABV``/``QF_UFBV``/``QF_AUFBV``/``UFBV`` and ``FP``/``BVFP`` queries, including models, assignments, unsat cores, unsat assumptions, and ``QF_BV`` LRAT proofs):

   * ``fast_bv.hpp``: Zero-heap-allocation 64-bit inline bit-vector representation with transparent GMP fallback above 64 bits.
   * ``bv_rewriter*.cpp`` & ``bv_preproc.{hpp,cpp}``: Modular DAG-preserving BV/Core/Array rewriting (``core``, ``arith``, ``bitops``), native ``bv*o`` overflow ops, ``flatten_and``, embedded constraints, and propositional-skeleton preprocessing.
   * ``aig.{hpp,cpp}`` & ``bitblaster.{hpp,cpp}``: Compact linear-probing AIG unique table, incremental ``LevelMode`` Tseitin CNF encoder, barrel shifters, shared restoring division circuits, and native overflow predicates.
   * ``bv_fun_solver.{hpp,cpp}`` & ``bv_array_solver.{hpp,cpp}``: Modular lemmas-on-demand UF and Array refinement with zero-string-alloc ``BvValKey`` hashing, store-chain jumping, and canonical lemma deduplication.
   * ``bv_sls.{hpp,cpp}``: Verified propagation-based local search for pure ``QF_BV``.
   * ``bv_inverter.{hpp,cpp}`` & ``bv_quant.{hpp,cpp}``: Full BV invertibility rules, quantifier body rewriting, generalized DER + exact bijective inverse elimination, connected-component miniscoping, functional Skolemization, ``@bqsk_*`` Skolem term reuse, UF macro templates, and recursive nested MBQI.
   * ``bv_theory*.cpp``: Split across ``bv_theory.cpp``, ``bv_theory_encode.cpp``, ``bv_theory_refine.cpp``, and ``bv_theory_model.cpp`` (reusing ``logic/model_value_utils``).
   * ``theory/fp/``: Bit-accurate IEEE-754 **SymFPU** word-blasting (``fp_word_blaster``, ``fp_rewriter``, ``symfpu_wrapper``) plus optional **MPFR** concrete evaluation (``fp_value``).
   * ``src/sat/``: Pluggable ``SatSolver`` abstraction supporting **CaDiCaL** (≥ 3.0, with ASCII LRAT tracing via ``lrat_proof``), **Kissat**, and **CryptoMiniSat**.

3. **Independent MCSAT Engine — Nonlinear Arithmetic & Finite Fields** (``src/mcsat/``, namespace ``helix::mcsat``, powered by **LibPoly**):

   * Used by default for non-proof/non-interpolant ``QF_NRA``, ``QF_NIA``, ``QF_NIRA``, ``QF_FF``, and applicable ``ALL`` formulas (controllable via ``:mcsat`` = ``auto``/``on``/``off``).
   * ``mcsat_types``, ``mcsat_term_table``, ``variable_db``, ``trail``, ``var_queue``, ``watch_list_manager``, ``conflict``, ``mcsat_solver``: Hash-consed term manager, unified Boolean + Arithmetic + FF trail, VSIDS heap, semantic conflict analysis, Luby restarts, incremental ``push``/``pop``, and assumption solving.
   * ``bool_plugin``, ``ite_plugin``, ``uf_plugin``: 2-watched-literal Tseitin CNF BCP, arithmetic ITE definitions, and equality/UF graphs (``eq_graph``, ``weak_eq_graph``).
   * ``na_feasible_set_db`` & ``na_plugin``: LibPoly-backed nonlinear arithmetic with QuickXplain cores, interval bound learning, Brown variable ordering, Simplex model patching, single-cell CAD projection, and ``QF_NIA`` floor/ceil branching.
   * ``ff_poly``, ``ff_feasible_set_db``, ``ff_plugin``: Prime finite-field ``QF_FF`` plugin with Cantor-Zassenhaus root finding (small-prime fast path + arbitrary-precision GMP primes), discrete feasible sets, RegSer/Euclidean conflict explanation, and GC integration.
   * ``preprocessor`` & ``helix_mcsat_bridge``: Unconstrained simplification, scoped definitional equality elimination with exact algebraic model reconstruction, ``--check-models`` verification, and ``(root-obj ...)`` formatting.

4. **Syntax-Guided Synthesis, Abduction & ``find-synth``** (``src/sygus/``):

   * ``SygusSolver``, ``SygusAbductSolver``, ``FindSynthSolver``, and ``SygusInferenceSolver`` covering SyGuS-IF 2.1/1.0, invariant synthesis (with CHC bridge), PBE/unification divide-and-conquer, single-invocation solving, ``SmartAstEnumerator``, and ``--check-synth-sol`` / ``--check-abducts`` verification. See :doc:`SyGuS & Abduction </theories/sygus>`.

5. **Standalone Quantified & First-Order ATP Engines** (opt-in or auto-scheduled by ``PortfolioDriver``):

   * ``src/fo/`` (``FoSolver``): Superposition + AVATAR-modulo-Helix saturation engine with SInE, KBO smart selection, UR resolution, ground CC, LRS, GVE/INE linear arithmetic, in-processing induction, sound pure-FO SAT, UNSAT cores, and TSTP proof traces.
   * ``src/induct/`` (``InductSolver``): Black-box structural, functional, simultaneous-pair, and integer induction with QuickCheck lemma filtering, mandatory final soundness check, UNSAT cores, and TSTP proof skeletons.
   * ``src/fmb/`` (``FmbSolver``): Paradox/Vampire-inspired Finite Model Builder with SortInference, Claessen monotonicity, symmetry breaking, UNSAT-core-guided multi-sorted search, enum-DT/small-UFBV support, and full model verification.
   * ``src/tptp/`` (``TptpDriver``): Standalone CNF/FOF/TFF/TF1 parser, monomorphizer, SZS status driver, and FiniteModel/TSTP proof output. See :doc:`TPTP Frontend </theories/tptp>`.

6. **Optimization Modulo Theories** (``src/opt/``):

   * ``OptContext`` manages hard/soft constraints, tracked assertions, ``maximize``/``minimize``, and ``lex``/``box``/``pareto`` priorities across ``opt_context``, ``opt_exec``, ``opt_model_eval``, ``opt_preprocess``, ``opt_translator``, and ``opt_value`` (with optional post-hoc verification via ``:opt.validate``). Backends include ``maxsmt``/``maxsmt_common``/``sat_maxsat``/``sat_cnf_encoder``, ``optsmt``/``optsmt_symba``/``optsmt_lex_unbounded``, ``bv_box_parallel``, ``lp_relaxation``, and ``WCNF``/``OPB``/``LP`` parsers (``opt_parse``).

7. **Constrained Horn Clause (CHC) Engine** (``src/chc/``):

   * Organized cleanly into four layers: core infrastructure (``src/chc/``: ``chc_clause``, ``chc_parser``, ``chc_preprocessor``, ``chc_verifier``, ``chc_solver``), shared analyses (``src/chc/analysis/``: ``chc_karr``, ``chc_pred_store``, ``chc_accel``, ``chc_tree_interp``), theory encodings (``src/chc/encoding/``: ``chc_bv_encoding``, ``chc_bv_signed``), and engine subdirectories (``src/chc/engines/{spacer,cegar,kind,tpa,bit_ic3,quic3,ice,symabs,symex}/``, plus internal ``engines/ts_common/`` shared by ``kind`` and ``tpa``).
   * ``ChcSolver`` orchestrates preprocessing, forward symbolic execution (``symex``), bottom-up CEGAR with loop templates & template interpolation (``cegar``), Spacer-PDR with Inductive Unsat Cores & Global Guidance (``spacer``), k-Induction (``kind``), TPA (``tpa``), Bit-IC3 (``bit_ic3``), QuIC3 (``quic3``), HoIce-style ICE-DT learning (``ice``), opt-in symbolic abstraction with cutpoint LBE, WTO widening/narrowing, guard partitioning, and bidirectional witness probing (``symabs``, default off in portfolio), loop acceleration, and independent invariant/counterexample verification (``chc_verifier``).

For user-facing documentation, see :doc:`Helix Documentation </index>`.