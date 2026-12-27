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
``auto`` (default), ``portfolio``, ``cegar``, ``spacer``, ``symex``, ``kind``, ``tpa``, ``bit-ic3`` (alias: ``bit_ic3``), ``quic3``.

Engines & Techniques (``src/chc/``)
-----------------------------------

.. list-table::
   :header-rows: 1

   * - Engine / Module
     - Role
   * - ``chc_preprocessor``
     - Rule inlining, slicing, and simplification (``:chc.preprocess``)
   * - ``chc_spacer`` + ``chc_spacer_iuc`` + ``chc_global_guide``
     - Spacer-style IC3/PDR with Inductive Unsat Cores and Global Guidance (``:chc.global-guidance``)
   * - ``chc_cegar`` + ``chc_tree_interp`` + ``chc_template_interp``
     - Bottom-up CEGAR with tree and template interpolation (``:chc.template-interp``)
   * - ``chc_symex``
     - Bounded forward symbolic execution / BMC for fast counterexamples (``:chc.symex-max-depth``, ``:chc.symex-timeout-ms``)
   * - ``chc_kind``
     - k-Induction engine (``:chc.kind``)
   * - ``chc_tpa``
     - Transition Power Abstraction (``:chc.tpa``)
   * - ``chc_bit_ic3*``
     - Bit-vector IC3 with Houdini/encoding/reconstruction (``:chc.bit-ic3``, ``:chc.bv-encoding``)
   * - ``chc_quant_array*``
     - QuIC3 quantified array IC3 (``:chc.quic3``, ``:chc.array-split``)
   * - ``chc_accel``
     - Loop acceleration for linear CHCs (``:chc.accel``)
   * - ``chc_verifier``
     - Independent invariant verifier before returning ``sat`` (``:chc.verify-solution``)
   * - ``chc_bv_encoding`` / ``chc_bv_signed``
     - Bit-vector CHC encoding (``auto``, ``int``, ``native``)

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

See :doc:`Options Reference </options>` for all 16 ``:chc.*`` options.
