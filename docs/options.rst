Options Reference
=================

Helix options are organized into global parameters and named modules (``core``, ``arith``, ``sat``, ``proof``, ``quant``, ``ef``, ``mcsat``, ``strings``, ``opt``, ``chc``, ``sygus``, ``fo``). Parameter lookup is case-insensitive and treats ``-`` and ``_`` interchangeably. Options can be configured in three ways:

1. **CLI parameter assignment (in any argument order)**:

   .. code-block:: bash

      ./build/release/src/helix input.smt2 sat.solver=cadical core.minimize=true -st
      ./build/release/src/helix input.smt2 opt.priority=box opt.bv_box_engine=bit_level opt.bv_box_threads=4 opt.bv_box_chunk_bits=2
      ./build/release/src/helix -o sat-solver=cadical -o core.minimize=true input.smt2

   Use ``helix -p`` / ``helix -pd`` to list all parameters, ``helix -pm`` to list modules, ``helix -pm:<module>`` to inspect a single module (e.g. ``helix -pm:opt`` or ``helix -pm:chc``), and ``helix -pp:<name>`` for detailed parameter help.

   Shorthand flags also exist for common options (e.g. ``-T:<sec>`` / ``-t:<ms>`` / ``-t <ms>`` → ``:timeout``, ``-l`` / ``--rlimit`` → ``:reproducible-resource-limit``, ``-r`` / ``--seed`` → ``:random-seed``, ``-no-success`` → ``:print-success false``, ``-model`` / ``--produce-models``, ``--check-models``, ``--model-cores``, ``--strings-fmf``, ``--strings-sat-bmc``, ``--sygus-inst``, ``--sygus-inference``, ``--sygus-enum``, ``--check-synth-sol``, ``--produce-abducts``, ``--check-abducts``, ``--induct``, ``--fmb``, ``--fo-sup``, ``--fo-sine``).
2. **SMT-LIB 2 command**: ``(set-option :<name> <value>)`` and ``(get-option :<name>)`` (accepts both canonical SMT-LIB 2 keys such as ``:sat-solver`` and structured ``:module.param`` names such as ``:sat.solver`` or ``:chc.max_iterations``).
3. **C / C++ / Python APIs**: via ``Helix_set_param_value``, ``context::set_param``, ``solver::set_params``, ``hx.set_param(...)``, or ``hx.Context(...)``. Underscores are normalized to hyphens (e.g. ``produce_interpolants`` → ``:produce-interpolants``), and Z3-style aliases are accepted:

   * ``model`` → ``:produce-models``
   * ``proof`` → ``:produce-proofs``
   * ``unsat-core`` → ``:produce-unsat-cores``
   * ``unsat-assumptions`` → ``:produce-unsat-assumptions``
   * ``rlimit`` → ``:reproducible-resource-limit``
   * ``interpolants`` → ``:produce-interpolants``
   * ``model-validate`` → ``:model-check-mode``

Boolean options accept ``true``, ``false``, ``1``, or ``0`` (case-insensitive). Enum values are case-insensitive unless noted.

Below is the exhaustive list of options registered in ``src/option/option_map.cpp``.

Output, Diagnostics & Limits
----------------------------

.. list-table::
   :header-rows: 1

   * - Option
     - Type
     - Default
     - Description
   * - ``:print-success``
     - bool
     - ``false``
     - Print ``success`` after SMT-LIB commands that succeed
   * - ``:print-terms-cse``
     - bool
     - ``true``
     - Share common subexpressions with ``let`` when printing terms
   * - ``:continue-on-error``
     - bool
     - ``true``
     - Continue executing script commands after an error
   * - ``:regular-output-channel``
     - string
     - ``"stdout"``
     - Output channel for normal responses
   * - ``:diagnostic-output-channel``
     - string
     - ``"stderr"``
     - Output channel for log and diagnostic messages
   * - ``:verbosity``
     - int
     - ``INFO``
     - Logger verbosity level (``-q`` error, ``-w`` warn, ``-v`` debug, ``-trace`` trace)
   * - ``:timeout``
     - int
     - ``0``
     - Per-``check-sat`` wall-clock timeout in milliseconds (``0`` = unlimited)
   * - ``:reproducible-resource-limit``
     - int
     - ``0``
     - Per-``check-sat`` deterministic resource limit (``0`` = unlimited)
   * - ``:random-seed``
     - int
     - ``11350294``
     - Random seed for search heuristics and SLS

Production, Verification & Interactive Modes
--------------------------------------------

.. list-table::
   :header-rows: 1

   * - Option
     - Type
     - Default
     - Description
   * - ``:produce-assertions``
     - bool
     - ``false``
     - Track asserted formulas for ``(get-assertions)`` (alias: ``:interactive-mode``)
   * - ``:interactive-mode``
     - bool
     - ``false``
     - Alias for ``:produce-assertions``
   * - ``:global-declarations``
     - bool
     - ``false``
     - Keep declarations/definitions global across ``(pop)`` scopes
   * - ``:produce-models``
     - bool
     - ``false``
     - Enable ``(get-model)`` and ``(get-value)``
   * - ``:models-partial``
     - bool
     - ``false``
     - Allow partial models (omit unconstrained symbols)
   * - ``:model-cores``
     - enum
     - ``"none"``
     - Restrict ``(get-model)`` output to a model core: ``none``, ``simple``, or ``non-implied``
   * - ``:timeout-core-timeout``
     - int
     - ``1000``
     - Per-subsolver timeout in ms for ``(get-timeout-core)`` (≥ 0)
   * - ``:print-cores-full``
     - bool
     - ``false``
     - Print full assertion terms instead of ``:named`` labels in timeout cores
   * - ``:model-check-mode``
     - bool
     - ``false``
     - Internally evaluate and verify assertions against produced models on ``sat``
   * - ``:produce-assignments``
     - bool
     - ``false``
     - Enable ``(get-assignment)`` for ``:named`` Boolean assertions
   * - ``:produce-unsat-cores``
     - bool
     - ``false``
     - Enable ``(get-unsat-core)``
   * - ``:unsat-core-check-mode``
     - bool
     - ``false``
     - Internally re-check that returned unsat cores are indeed unsatisfiable
   * - ``:core.minimize``
     - bool
     - ``false``
     - Minimize returned unsat cores to subset-minimal cores (aliases: ``core_minimize``, ``core-minimize``, ``opt.core_minimize``)
   * - ``:produce-unsat-assumptions``
     - bool
     - ``false``
     - Enable ``(get-unsat-assumptions)`` after ``(check-sat-assuming)``
   * - ``:unsat-assumptions-check-mode``
     - bool
     - ``false``
     - Internally verify returned unsat assumptions
   * - ``:produce-interpolants``
     - bool
     - ``false``
     - Enable Craig interpolation (``(get-interpolants)`` / ``solver.interpolants()``)
   * - ``:interpolant-check-mode``
     - bool
     - ``false``
     - Self-check symbol locality and semantic validity of interpolants
   * - ``:simplify-interpolants``
     - bool
     - ``false``
     - Apply simplification passes to produced interpolants

Proofs
------

.. list-table::
   :header-rows: 1

   * - Option
     - Type
     - Default
     - Description
   * - ``:produce-proofs``
     - bool
     - ``false``
     - Enable proof production and ``(get-proof)``
   * - ``:proof-check-mode``
     - bool
     - ``false``
     - Internally check generated proofs
   * - ``:proof-format``
     - enum
     - ``"resolute"``
     - Proof output format: ``resolute``, ``alethe``, or ``lrat``
   * - ``:proof-level``
     - enum
     - ``"NONE"``
     - Override proof detail: ``NONE``, ``CLAUSES``, ``FULL``, ``LOWLEVEL`` (auto-derived if ``NONE``: ``FULL`` for ``alethe``, ``LOWLEVEL`` for ``resolute``/``lrat``, ``CLAUSES`` for interpolants)
   * - ``:proof-transformation``
     - enum
     - ``"NONE"``
     - Proof simplification pipeline: ``NONE``, ``LU``, ``RPI``, ``RPI_LU`` (``RPILU``), ``LU_RPI`` (``LURPI``)

Core CDCL(T), Preprocessing & Logic
-----------------------------------

.. list-table::
   :header-rows: 1

   * - Option
     - Type
     - Default
     - Description
   * - ``:check-type``
     - enum
     - ``"FULL"``
     - Theory check strength during solving: ``FULL``, ``PROPAGATION``, ``QUICK``
   * - ``:simplify-check-type``
     - enum
     - ``"QUICK"``
     - Theory check strength during ``(simplify)``: ``FULL``, ``PROPAGATION``, ``QUICK``
   * - ``:simplify-repeatedly``
     - bool
     - ``true``
     - Iterate formula simplification until fixpoint
   * - ``:strict-logic-check``
     - bool
     - ``true``
     - Reject sorts/symbols outside the declared ``(set-logic)``
   * - ``:partial-restarts``
     - bool
     - ``true``
     - Enable partial trail restarts in CDCL(T)
   * - ``:theory-aware-branching``
     - bool
     - ``false``
     - Bias branching decisions using theory hints
   * - ``:core-preproc``
     - bool
     - ``true``
     - Enable level-0 core preprocessing
   * - ``:ite-flattening``
     - bool
     - ``true``
     - Flatten nested ``ite`` terms during preprocessing
   * - ``:symmetry-breaking``
     - bool
     - ``true``
     - Emit symmetry-breaking clauses for uninterpreted sorts
   * - ``:offset-equalities``
     - bool
     - ``true``
     - Track affine offset equalities in congruence closure
   * - ``:la-transitive-prop``
     - bool
     - ``false``
     - Enable transitive bound propagation in linear arithmetic
   * - ``:la-diophantine``
     - bool
     - ``true``
     - Enable Diophantine / GCD reasoning in integer arithmetic
   * - ``:diff-logic-fast``
     - bool
     - ``true``
     - Use the dedicated difference-logic fast path (``QF_IDL``/``QF_RDL``)
   * - ``:pp-elim-bvudiv``
     - bool
     - ``false``
     - Eliminate ``bvudiv`` during preprocessing

SAT Backends (Bit-Vector Stack)
-------------------------------

.. list-table::
   :header-rows: 1

   * - Option
     - Type
     - Default
     - Description
   * - ``:sat-solver``
     - enum
     - ``"auto"``
     - External SAT backend for BV: ``auto``, ``cadical``, ``kissat``, ``cms`` (alias: ``cryptominisat``)
   * - ``:sat-profile``
     - enum
     - ``"default"``
     - Tuning profile for SAT backend: ``default``, ``sat``, ``unsat``

Quantifiers, Exists-Forall & QSAT
---------------------------------

.. list-table::
   :header-rows: 1

   * - Option
     - Type
     - Default
     - Description
   * - ``:instantiation-method``
     - enum
     - ``"E_MATCHING_CONFLICT"``
     - Quantifier instantiation mode: ``AUF_CONFLICT``, ``E_MATCHING_CONFLICT``, ``E_MATCHING_EAGER``, ``E_MATCHING_LAZY``
   * - ``:epr``
     - bool
     - ``false``
     - Enable Effectively Propositional (EPR) mode
   * - ``:unknown-term-dawgs``
     - bool
     - ``true``
     - Store unknown trigger matches in hash-consed DAWGs
   * - ``:propagate-unknown-terms``
     - bool
     - ``false``
     - Propagate unknown terms during E-matching
   * - ``:propagate-unknown-aux``
     - bool
     - ``false``
     - Propagate auxiliary unknown terms during E-matching
   * - ``:quant-rl-order``
     - bool
     - ``false``
     - Use RL-based quantifier ordering heuristic
   * - ``:quant-enum-inst``
     - bool
     - ``false``
     - Enable enumerative quantifier instantiation fallback
   * - ``:ef-solver``
     - enum
     - ``"auto"``
     - Exists-Forall CEGAR solver: ``auto``, ``on``, ``off``
   * - ``:ef-gen-mode``
     - enum
     - ``"auto"``
     - EF MBP generalization mode: ``auto``, ``subst``, ``proj``, ``proj-wide``
   * - ``:qsat-solver``
     - enum
     - ``"off"``
     - Quantified linear arithmetic QSAT solver: ``auto``, ``on``, ``off``

MCSAT (Nonlinear Arithmetic)
----------------------------

.. list-table::
   :header-rows: 1

   * - Option
     - Type
     - Default
     - Description
   * - ``:mcsat``
     - enum
     - ``"auto"``
     - Enable LibPoly-backed MCSAT engine: ``auto``, ``on``, ``off``
   * - ``:mcsat-na-mgcd``
     - bool
     - ``false``
     - Use multivariate GCD projection in CAD
   * - ``:mcsat-na-nlsat``
     - bool
     - ``false``
     - Enable NLSAT-style conflict learning heuristics
   * - ``:mcsat-na-bound``
     - bool
     - ``false``
     - Enable value bound search in nonlinear arithmetic
   * - ``:mcsat-na-bound-min``
     - int
     - ``-1``
     - Minimum bound parameter (``-1`` to ``INT32_MAX``)
   * - ``:mcsat-na-bound-max``
     - int
     - ``-1``
     - Maximum bound parameter (``-1`` to ``INT32_MAX``)
   * - ``:mcsat-l2o``
     - bool
     - ``false``
     - Enable learning-to-order variable ordering in MCSAT
   * - ``:mcsat-partial-restart``
     - bool
     - ``true``
     - Enable partial trail restarts in MCSAT

Strings & Regular Languages
---------------------------

.. list-table::
   :header-rows: 1

   * - Option
     - Type
     - Default
     - Description
   * - ``:strings-exp``
     - bool
     - ``true``
     - Enable extended string operator reductions (``str.replace_all``, ``str.to_int``, etc.)
   * - ``:strings-parikh``
     - bool
     - ``true``
     - Enable Parikh-image length/count refutation
   * - ``:strings-periodic``
     - bool
     - ``true``
     - Enable periodic word-equation rewriting
   * - ``:strings-len-abs``
     - bool
     - ``true``
     - Enable regular-expression length abstraction
   * - ``:strings-split-limit``
     - int
     - ``5000``
     - Maximum branching split budget for string solver (≥ 0)
   * - ``:strings-fmf``
     - bool
     - ``false``
     - Enable length-bounded finite model finding (``--strings-fmf``)
   * - ``:strings-sat-bmc``
     - bool
     - ``false``
     - Enable CaDiCaL bounded SAT solver for word equations (``--strings-sat-bmc``)

Optimization (MaxSMT & OMT)
---------------------------

.. list-table::
   :header-rows: 1

   * - Option
     - Type
     - Default
     - Description
   * - ``:opt.priority``
     - enum
     - ``"lex"``
     - Multi-objective priority: ``lex``, ``box``, ``pareto``
   * - ``:opt.maxsat_engine``
     - enum
     - ``"maxres"``
     - MaxSAT/MaxSMT engine: ``maxres``, ``rc2``, ``linear``, ``maxresw``, ``pd-maxres``, ``maxres-bin``, ``rc2bin``
   * - ``:opt.optsmt_engine``
     - enum
     - ``"basic"``
     - Arithmetic OMT engine: ``basic``, ``symba``
   * - ``:opt.optsmt_bisect_rounds``
     - int
     - ``64``
     - Binary-search bisection rounds for OMT
   * - ``:opt.bv_box_engine``
     - enum
     - ``"basic"``
     - Pure ``QF_BV`` boxed optimization engine: ``basic`` (sequential ``HelixSolver``) or ``bit_level`` (one-shot CNF bit-level divide-and-conquer)
   * - ``:opt.bv_box_threads``
     - int
     - ``1``
     - Worker threads for ``:opt.bv_box_engine bit_level`` (``1`` = single-threaded, ``0`` = auto, ``>= 2`` = parallel)
   * - ``:opt.bv_box_chunk_bits``
     - int
     - ``1``
     - SAT bit-decision steps per objective checkout for ``:opt.bv_box_engine bit_level`` (``1`` = bit-level, ``>= width`` = objective-level)
   * - ``:opt.elim_quantifiers``
     - bool
     - ``true``
     - Eliminate quantifiers before optimization
   * - ``:opt.maxlex_enable``
     - bool
     - ``true``
     - Enable MaxLex optimization for lexicographic soft weights
   * - ``:opt.enable_core_rotate``
     - bool
     - ``true``
     - Enable core rotation in MaxSAT
   * - ``:opt.maxres_lp_relaxation``
     - bool
     - ``true``
     - Enable LP relaxation bounds in MaxRes
   * - ``:opt.maxres_lp_relaxation_rlimit``
     - int
     - ``1000000``
     - Resource limit for LP relaxation (≥ 0)
   * - ``:opt.elim_01``
     - bool
     - ``true``
     - Eliminate 0-1 integer variables where beneficial
   * - ``:opt.pareto_cone_step``
     - bool
     - ``true``
     - Use cone stepping during Pareto enumeration
   * - ``:opt.enable_sat``
     - bool
     - ``true``
     - Use fast SAT backend for pure propositional MaxSAT
   * - ``:opt.enable_lns``
     - bool
     - ``false``
     - Enable Large Neighborhood Search (LNS)
   * - ``:opt.lns_conflicts``
     - int
     - ``1000``
     - Conflict budget per LNS round (≥ 0)
   * - ``:opt.enable_sls``
     - bool
     - ``false``
     - Enable stochastic local search for MaxSAT
   * - ``:opt.optsmt_lex_after_unbounded``
     - bool
     - ``true``
     - Continue lexicographic objectives after an unbounded objective
   * - ``:opt.dump_models``
     - bool
     - ``false``
     - Dump improving models during optimization
   * - ``:opt.dump_benchmarks``
     - bool
     - ``false``
     - Dump intermediate optimization sub-problems
   * - ``:opt.solution_prefix``
     - string
     - ``""``
     - Filename prefix for dumped models/benchmarks
   * - ``:opt.incremental``
     - bool
     - ``false``
     - Disable destructive preprocessing/hardening for incremental callbacks (``push``/``pop`` worker reuse is always active)
   * - ``:opt.validate``
     - bool
     - ``false``
     - Validate models, objective bounds, box witnesses, and Pareto non-domination after ``optimize()``

Constrained Horn Clauses (CHC / Horn)
-------------------------------------

.. list-table::
   :header-rows: 1

   * - Option
     - Type
     - Default
     - Description
   * - ``:chc.engine``
     - enum
     - ``"auto"``
     - CHC engine: ``auto``, ``portfolio``, ``cegar``, ``spacer``, ``symex``, ``kind``, ``tpa``, ``bit-ic3`` (alias: ``bit_ic3``), ``quic3``, ``ice``, ``symabs``
   * - ``:chc.preprocess``
     - bool
     - ``true``
     - Enable CHC rule preprocessing (inlining, slicing, etc.)
   * - ``:chc.template-interp``
     - bool
     - ``true``
     - Enable template-based interpolation inside CEGAR
   * - ``:chc.accel``
     - bool
     - ``true``
     - Enable loop acceleration for linear CHCs
   * - ``:chc.bv-encoding``
     - enum
     - ``"auto"``
     - Bit-vector CHC encoding: ``auto``, ``int``, ``native``
   * - ``:chc.verify-solution``
     - bool
     - ``true``
     - Independently verify candidate inductive invariants before returning ``sat``
   * - ``:chc.max-iterations``
     - int
     - ``0``
     - Maximum refinement / level / depth bound (``0`` = unlimited)
   * - ``:chc.symex-max-depth``
     - int
     - ``0``
     - Maximum symbolic execution depth (``0`` = unlimited in single-engine ``symex``; portfolio fast-probe defaults to ``16``)
   * - ``:chc.symex-timeout-ms``
     - int
     - ``500``
     - Timeout budget in ms for forward SymEx stage (≥ 0)
   * - ``:chc.array-split``
     - bool
     - ``true``
     - Split quantified array invariants in CHC
   * - ``:chc.adt-expand``
     - bool
     - ``true``
     - Expand algebraic datatype selectors in CHC
   * - ``:chc.global-guidance``
     - bool
     - ``true``
     - Enable Global Guidance (GSpacer-style) inside Spacer
   * - ``:chc.bit-ic3``
     - bool
     - ``true``
     - Enable Bit-IC3 engine in portfolio
   * - ``:chc.quic3``
     - bool
     - ``true``
     - Enable QuIC3 (quantified array IC3) in portfolio
   * - ``:chc.tpa``
     - bool
     - ``true``
     - Enable Transition Power Abstraction (TPA) in portfolio
   * - ``:chc.kind``
     - bool
     - ``true``
     - Enable k-Induction engine in portfolio
   * - ``:chc.ice``
     - bool
     - ``true``
     - Enable ICE-DT learning engine in portfolio
   * - ``:chc.symabs``
     - bool
     - ``false``
     - Enable symbolic abstraction (``symabs``) engine in CHC portfolio
   * - ``:chc.symabs-domain``
     - enum
     - ``"auto"``
     - Symbolic abstraction domain: ``auto``, ``interval``, ``zone``, ``octagon``, or ``poly``
   * - ``:chc.symabs-lbe``
     - bool
     - ``true``
     - Enable cutpoint large-block encoding in ``symabs``
   * - ``:chc.symabs-widening-delay``
     - int
     - ``2``
     - Join iterations before widening in ``symabs`` (≥ 0)
   * - ``:chc.symabs-narrowing-iters``
     - int
     - ``4``
     - Descending narrowing passes in ``symabs`` (≥ 0)
   * - ``:chc.symabs-max-oct-cluster``
     - int
     - ``8``
     - Maximum numeric variables per Zone/Octagon cluster in ``symabs`` (≥ 1)
   * - ``:chc.symabs-partition-bits``
     - int
     - ``3``
     - Maximum state-partitioning bits (Bool params + demand-driven guards) in ``symabs`` (``0``..``6``, ``0`` = off)
   * - ``:chc.share-hints``
     - bool
     - ``true``
     - Enable conservative cross-engine hint sharing in CHC portfolio (globally 1-inductive hints into live Spacer sessions, compact predicates into CEGAR/ICE)
   * - ``:chc.portfolio-max-rounds``
     - int
     - ``6``
     - Maximum escalation rounds for CHC portfolio (``0`` = single round only)

SyGuS, Abduction & SyGuS-Inst
-----------------------------

.. list-table::
   :header-rows: 1

   * - Option
     - Type
     - Default
     - Description
   * - ``:sygus-add-const-grammar``
     - bool
     - ``true``
     - Allow constants in synthesized grammars
   * - ``:sygus-min-grammar``
     - bool
     - ``true``
     - Minimize default grammars before synthesis
   * - ``:sygus-rewriter``
     - enum
     - ``"extended"``
     - Rewriter level used in SyGuS/abduction/``find-synth``: ``extended``, ``basic``, or ``none``
   * - ``:sygus-repair-const``
     - bool
     - ``true``
     - Repair integer/real/BV constants during CEGIS
   * - ``:sygus-stream``
     - bool
     - ``false``
     - Stream multiple solutions during synthesis
   * - ``:sygus-max-size``
     - int
     - ``0``
     - Maximum AST size for enumerative synthesis (``0`` = unlimited, ≥ 0)
   * - ``:sygus-pbe``
     - bool
     - ``true``
     - Enable Programming-by-Examples (PBE) unification solver
   * - ``:sygus-unif``
     - bool
     - ``true``
     - Enable divide-and-conquer unification (``CegisUnif``)
   * - ``:sygus-si``
     - bool
     - ``true``
     - Enable single-invocation (``SingleInvSolver``) fast path
   * - ``:sygus-inv-chc``
     - bool
     - ``true``
     - Try the CHC invariant bridge for ``inv-constraint`` problems
   * - ``:sygus-grammar-use-disj``
     - bool
     - ``true``
     - Include disjunctions in generated abduction grammars
   * - ``:sygus-filter-sol``
     - enum
     - ``"none"``
     - Filter redundant solutions: ``none``, ``strong``, or ``weak``
   * - ``:sygus-enum``
     - enum
     - ``"auto"``
     - AST enumerator backend: ``auto``, ``fast``, or ``smart``
   * - ``:check-synth-sol``
     - bool
     - ``false``
     - Independently verify every synthesized SyGuS solution
   * - ``:produce-abducts``
     - bool
     - ``false``
     - Enable ``(get-abduct)`` / ``(get-abduct-next)``
   * - ``:check-abducts``
     - bool
     - ``false``
     - Independently verify every produced abduct
   * - ``:sygus-inst``
     - enum
     - ``"auto"``
     - SyGuS-driven quantifier instantiation: ``off``, ``auto``, ``on``, or ``only``
   * - ``:sygus-inst-mode``
     - enum
     - ``"priority-inst"``
     - Scheduling mode for ``sygus-inst``: ``priority-inst``, ``priority-eval``, or ``interleave``
   * - ``:sygus-inst-scope``
     - enum
     - ``"in"``
     - Active quantifier scope: ``in``, ``out``, or ``both``
   * - ``:sygus-inst-term-sel``
     - enum
     - ``"min"``
     - Candidate term selection policy: ``min``, ``max``, or ``both``
   * - ``:sygus-inference``
     - enum
     - ``"off"``
     - Function inference mode for quantified/UF problems: ``off``, ``try``, or ``on``

Standalone Quantified & First-Order Engines
-------------------------------------------

.. list-table::
   :header-rows: 1

   * - Option
     - Type
     - Default
     - Description
   * - ``:induct-mode``
     - enum
     - ``"off"``
     - Black-box structural/functional/integer induction engine: ``off``, ``try``, or ``only`` (aliases: ``false``, ``true``, ``on``)
   * - ``:fmb-mode``
     - enum
     - ``"off"``
     - Standalone Finite Model Builder: ``off``, ``try``, or ``only`` (aliases: ``false``, ``true``, ``on``)
   * - ``:fo-sup-mode``
     - enum
     - ``"off"``
     - Standalone First-Order Superposition + AVATAR engine: ``off``, ``try``, or ``only`` (aliases: ``false``, ``true``, ``on``)
   * - ``:fo-sine``
     - bool
     - ``false``
     - Enable SInE premise filtering inside ``:fo-sup-mode``
