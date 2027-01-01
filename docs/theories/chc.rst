Constrained Horn Clauses (CHC / Horn)
=====================================

Helix includes a full multi-engine Constrained Horn Clause solver (``src/chc/``, ``namespace helix::chc``) supporting ``(set-logic HORN)``, the ``-horn`` CLI mode, and Z3-compatible ``Fixedpoint`` APIs across C, C++, and Python.

Running CHC Benchmarks
----------------------

.. code-block:: bash

   # Standard SMT-LIB 2 HORN script
   ./build/release/src/helix input.smt2

   # CHC/Horn mode (implicit HORN logic + implicit (check-sat) at EOF)
   ./build/release/src/helix -horn input.smt2

Select an engine explicitly with ``-o chc.engine=<engine>`` or ``(set-option :chc.engine <engine>)``:
``auto`` (default), ``portfolio``, ``cegar``, ``spacer``, ``symex``, ``kind``, ``tpa``, ``bit-ic3`` (alias: ``bit_ic3``), ``quic3``, ``ice``, ``symabs``.

Engines & Techniques (``src/chc/``)
-----------------------------------

``src/chc/`` is organized into four clean layers:

* **Core** (``src/chc/``): ``chc_clause`` (IR, worker solver, back-translators), ``chc_parser``, ``chc_preprocessor`` (``:chc.preprocess``), ``chc_verifier`` (``:chc.verify-solution``), and ``chc_solver`` (portfolio orchestrator).
* **Shared Analyses** (``src/chc/analysis/``): ``chc_karr`` (Karr affine subspace analysis & affine transfer helpers), ``chc_pred_store`` (predicate store & interval mining), ``chc_accel`` (loop acceleration, ``:chc.accel``), and ``chc_tree_interp`` (tree Craig interpolation).
* **Theory Encodings** (``src/chc/encoding/``): ``chc_bv_encoding`` / ``chc_bv_signed`` (word-level unsigned and signed BV-to-Int encodings with refinement, ``:chc.bv-encoding``).
* **Engines** (``src/chc/engines/``, 1-to-1 with ``:chc.engine`` modes, plus internal ``engines/ts_common/`` for linear transition-system reduction & bounded PDR shared exclusively by ``kind`` and ``tpa``):

.. list-table::
   :header-rows: 1

   * - Engine Directory
     - Role
   * - ``engines/spacer/``
     - Spacer-style IC3/PDR with MBP, Inductive Unsat Cores, convex closure, and Global Guidance (``:chc.global-guidance``)
   * - ``engines/cegar/``
     - Bottom-up CEGAR with loop template abstraction (``chc_loop_templates``) and template interpolation (``:chc.template-interp``)
   * - ``engines/kind/``
     - k-Induction engine over linear transition systems (``:chc.kind``)
   * - ``engines/tpa/``
     - Binary Transition Power Abstraction engine (``:chc.tpa``)
   * - ``engines/bit_ic3/``
     - Bit-vector IC3 with Houdini/encoding/reconstruction (``:chc.bit-ic3``, ``:chc.bv-encoding``)
   * - ``engines/quic3/``
     - QuIC3 quantified array IC3 (``:chc.quic3``, ``:chc.array-split``)
   * - ``engines/ice/``
     - HoIce-style ICE-DT learning engine for linear/non-linear CHCs over Int, Real, Bool, ADTs, and Strings (including JointSFA-ICE, exact automata teacher, word-equation disequality, PCP suffix-closure, Lyndon, and KMP substring-count provers; ``:chc.ice``)
   * - ``engines/symabs/``
     - Symbolic abstraction engine using cutpoint LBE, Bourdoncle WTO widening/narrowing, SymBA/OMT abstraction over Interval/Zone/Octagon/Poly domains, demand-driven guard partitioning, and bidirectional concrete witness ``unsat`` probing (``:chc.symabs``, default ``false`` in portfolio; ``:chc.symabs-domain``, ``:chc.symabs-lbe``, ``:chc.symabs-widening-delay``, ``:chc.symabs-narrowing-iters``, ``:chc.symabs-max-oct-cluster``, ``:chc.symabs-partition-bits``)
   * - ``engines/symex/``
     - Bounded forward symbolic execution / BMC for fast counterexamples (``:chc.symex-max-depth``, ``:chc.symex-timeout-ms``)

The portfolio orchestrator (``ChcSolver``) runs geometric escalation rounds controlled by ``:chc.portfolio-max-rounds`` (default ``6``; ``0`` = single round only).

Polarity Convention: ``HORN`` vs. ``Fixedpoint``
------------------------------------------------

.. important::

   Match Z3's standard polarity difference between the two interfaces:

   - **SMT-LIB 2** ``(set-logic HORN)`` / ``solve_problem``: ``sat`` means inductive invariants exist (**safe**); ``unsat`` means a counterexample derivation exists (**unsafe**).
   - **Z3-style** ``Fixedpoint::query(...)``: ``sat`` means the query IS derivable (**counterexample / unsafe**); ``unsat`` means the query is NOT derivable (**safe**, inductive invariants exist).

SMT-LIB 2 Extensions
--------------------

Helix supports Z3/CHC-COMP commands:

* ``declare-rel``, ``declare-var``, ``rule``, ``query``
* Standard CHC-COMP quantified ``(forall (...) (=> ... (Inv ...)))`` assertions under ``(set-logic HORN)``

Key Options
-----------

See :doc:`Options Reference </options>` for all 26 ``:chc.*`` options.
