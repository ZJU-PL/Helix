TPTP Frontend (CNF / FOF / TFF / TF1)
=====================================

Helix includes a standalone TPTP frontend (``src/tptp/``, ``namespace helix::tptp``) supporting **CNF**, **FOF**, **TFF/TFA** (typed first-order with arithmetic), and **TF1** (rank-1 polymorphism via monomorphization), with standard **SZS** status, model, and proof output.

Running TPTP Benchmarks
-----------------------

.. code-block:: bash

   # Auto-enabled for .p / .tptp files, or pass -tptp / --tptp explicitly:
   ./build/release/src/helix problem.p

   # Print SZS FiniteModel output on Satisfiable / CounterSatisfiable:
   ./build/release/src/helix --tptp-print-model problem.p

   # Print SZS Proof (TSTP) output on Theorem / Unsatisfiable:
   ./build/release/src/helix --tptp-print-proof problem.p

CLI flags ``--induct``, ``--fmb``, ``--fo-sup``, and ``--fo-sine`` are respected when explicitly passed (``respect_user_side_engines``); otherwise ``TptpDriver`` selects its own pure-FO or arithmetic+quantifier strategy.

Architecture (``src/tptp/``)
----------------------------

* ``tptp_parser.{hpp,cpp}``: Parser for TPTP CNF, FOF, TFF, and TF1 inputs (including ``$let``, arithmetic sorting with ``$int``/``$rat``/``$real`` separation, and TFA div-by-0 guards).
* ``tptp_tf1.{hpp,cpp}`` & ``tptp_tf1_lower.cpp``: ``Tf1Monomorphizer`` handling rank-1 polymorphic declarations and formulas (forbidding existential ``$tType`` Skolemization under universal ``$tType`` and enforcing bounded instantiation depths/caps).
* ``tptp_translate.{hpp,cpp}``: Translates TPTP formulas and declarations into Helix ``Theory`` terms.
* ``tptp_driver.{hpp,cpp}``: Orchestrates pure-FO and quantified-arithmetic solving strategies (integrating ``FoSolver``, ``FmbSolver``, and ``InductSolver``).
* ``tptp_output.{hpp,cpp}``: Emits SZS status lines (``Theorem``, ``CounterSatisfiable``, ``Unsatisfiable``, ``Satisfiable``, ``GaveUp``, ``Error``), ``FiniteModel`` interpretations, and **TSTP** proof traces.

SZS Output Conventions
----------------------

.. list-table::
   :header-rows: 1

   * - Solver Result
     - With ``conjecture``
     - Without ``conjecture``
   * - ``unsat``
     - ``Theorem``
     - ``Unsatisfiable``
   * - ``sat``
     - ``CounterSatisfiable``
     - ``Satisfiable``
   * - ``unknown``
     - ``GaveUp``
     - ``GaveUp``