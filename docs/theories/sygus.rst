SyGuS, Abduction & ``find-synth``
=================================

Helix includes a full Syntax-Guided Synthesis engine (``src/sygus/``, ``namespace helix::sygus``) supporting **SyGuS-IF 2.1 / 1.0**, **abduction** (``get-abduct`` / ``get-abduct-next``), **term/rewrite/query synthesis** (``find-synth`` / ``find-synth-next``), **function inference** (``:sygus-inference``), and **SyGuS-driven quantifier instantiation** (``:sygus-inst``).

Running SyGuS Scripts
---------------------

.. code-block:: bash

   # Auto-detected for .sl / .sy files, or force explicitly with -sygus / --sygus:
   ./build/release/src/helix -sygus problem.sl

   # Independently verify every synthesized solution:
   ./build/release/src/helix --check-synth-sol problem.sl

   # Select AST enumerator backend (auto | fast | smart):
   ./build/release/src/helix --sygus-enum=smart problem.sl

Architecture (``src/sygus/``)
-----------------------------

* ``sygus_solver.{hpp,cpp}``: Top-level SyGuS-IF 2.1 coordinator handling ``synth-fun``, ``synth-inv``, ``declare-var``, ``constraint``, ``assume``, ``inv-constraint``, ``set-feature``, incremental ``push``/``pop``/``reset``, and the CHC invariant bridge (``:sygus-inv-chc``).
* ``sygus_grammar*``: Native CFG grammar representation (``sygus_grammar``), default grammar construction (``sygus_grammar_cons``), and normalization (``sygus_grammar_norm``).
* ``sygus_enumerator.{hpp,cpp}`` & ``sygus_smart_enum.{hpp,cpp}``: Fast bottom-up enumerator and ``SmartAstEnumerator`` (with associativity/const-fold pruning, Array/FP support, QF logic selection, literal seeds, and automatic ``AnyConstant`` fallback), selectable via ``:sygus-enum`` = ``auto`` | ``fast`` | ``smart``.
* ``sygus_cegis.{hpp,cpp}`` & ``sygus_eval.{hpp,cpp}`` & ``sygus_rewriter.{hpp,cpp}``: Arena-free concrete evaluator, extended rewriter, CEGIS loop, and constant repair (``:sygus-repair-const``).
* ``sygus_pbe.{hpp,cpp}`` & ``sygus_unif.{hpp,cpp}``: Programming-by-Examples (PBE) and ``CegisUnif`` divide-and-conquer unification (including PBE-SLIA and PBE-BV optimizations).
* ``sygus_single_inv.{hpp,cpp}`` & ``sygus_reconstruct.{hpp,cpp}``: Single-invocation solver (``SingleInvSolver``, ``:sygus-si``) with CLIA single-inv/multi-fun solving and grammar reconstruction.
* ``sygus_verifier.{hpp,cpp}``: Independent solution verification enabled via ``--check-synth-sol`` / ``:check-synth-sol``.
* ``cegis_core_connective.{hpp,cpp}`` & ``sygus_abduct.{hpp,cpp}``: Abduction engine backing ``(get-abduct ...)`` / ``(get-abduct-next)`` with optional soundness verification (``--check-abducts``).
* ``sygus_sampler.{hpp,cpp}`` & ``find_synth.{hpp,cpp}``: Sampling, ``LazyTrie``, and ``CandidateRewriteFilter`` (canonical variable ordering, syntactic subsumption, congruence closure) backing ``(find-synth ...)`` / ``(find-synth-next)``.
* ``sygus_inference.{hpp,cpp}``: Function-synthesis inference for quantified/UF SMT problems (``--sygus-inference[=off|try|on]``).

Supported ``find-synth`` Targets
--------------------------------

.. list-table::
   :header-rows: 1

   * - Target Keyword
     - Purpose
   * - ``:enum``
     - Stream canonical grammar terms
   * - ``:rewrite``
     - Discover verified non-redundant rewrite identities ``(= t1 t2)``
   * - ``:rewrite_unsound``
     - Test ``SygusRewriter`` (or a custom rewriter) for unsound rewrites
   * - ``:rewrite_input``
     - Abstract input assertions into per-sort grammars and run ``:rewrite``
   * - ``:query``
     - Synthesize distinct non-trivial SAT/UNSAT candidate formulas

SMT-LIB 2 / SyGuS-IF Example
----------------------------

.. code-block:: lisp

   (set-logic LIA)
   (synth-fun max2 ((x Int) (y Int)) Int)
   (declare-var x Int)
   (declare-var y Int)
   (constraint (>= (max2 x y) x))
   (constraint (>= (max2 x y) y))
   (constraint (or (= (max2 x y) x) (= (max2 x y) y)))
   (check-synth)

APIs & Options
--------------

* **C API**: ``Helix_mk_sygus``, ``Helix_mk_sygus_grammar``, ``Helix_solver_get_abduct``, ``Helix_solver_get_abduct_next`` (see :doc:`C API </api/c>`).
* **C++ API**: ``helix::sygus``, ``helix::sygus_grammar``, ``helix::solver::get_abduct`` (see :doc:`C++ API </api/cpp>`).
* **Python API**: ``hx.SyGuS``, ``hx.SyGuSGrammar``, ``Solver.abduct`` / ``Solver.abduct_next`` (see :doc:`Python API </api/python>`).
* **Options**: See the **SyGuS, Abduction & SyGuS-Inst** section of :doc:`Options Reference </options>` for all 21 ``:sygus-*``, ``:check-synth-sol``, ``:produce-abducts``, and ``:check-abducts`` options.