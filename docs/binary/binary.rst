Binary (CLI) Documentation
==========================

The ``helix`` command-line executable provides direct access to Helix's SMT-LIB 2.6 frontend, specialized input parsers, and the staged C++ ``PortfolioDriver``.

If you are new to SMT-LIB 2, start with the :doc:`SMT-LIB 2 Quickstart </binary/quickstart>`. For embedding Helix in your application, see the :doc:`API Documentation </api/api>`.

Invocation
----------

.. code-block:: text

   helix [OPTION]... [INPUTFILE]

If no ``INPUTFILE`` is given, Helix reads from ``stdin``. Use ``--`` to end option parsing before a filename that begins with ``-``.

Supported Input Languages & Formats
-----------------------------------

.. list-table::
   :header-rows: 1

   * - Flag
     - Format
     - Description
   * - ``-smt2``
     - SMT-LIB 2.6 (default)
     - Full SMT-LIB 2.6 scripts plus Helix extensions (``check-allsat``, ``find-implied-equality``, ``include``, ``simplify``, ``timed``, interpolation, optimization, and Horn commands).
   * - ``-horn`` / ``--horn`` / ``--chc``
     - CHC / Horn SMT-LIB 2
     - Implicitly sets logic ``HORN`` and issues an implicit ``(check-sat)`` at EOF. See :doc:`Constrained Horn Clauses </theories/chc>`.
   * - ``-d``
     - DIMACS CNF
     - Propositional SAT benchmarks parsed by ``DIMACSParser``.
   * - ``-wcnf``
     - MaxSAT WCNF
     - Weighted CNF MaxSAT benchmarks (enables ``:produce-models`` automatically). See :doc:`Optimization </theories/optimization>`.
   * - ``-opb``
     - Pseudo-Boolean OPB
     - Pseudo-Boolean optimization benchmarks (enables ``:produce-models`` automatically).
   * - ``-lp``
     - CPLEX LP
     - Linear programming optimization benchmarks (enables ``:produce-models`` automatically).

Command-Line Options
--------------------

.. list-table::
   :header-rows: 1

   * - Flag
     - Effect
   * - ``-no-success``
     - Suppress ``success`` responses (sets ``:print-success false``).
   * - ``-o <opt>=<value>``
     - Set SMT-LIB option ``:<opt>`` to ``<value>``. Without ``=<value>``, defaults to ``true``. See :doc:`Options Reference </options>`.
   * - ``-q``
     - Quiet mode: sets ``:verbosity`` to error-only and ``:print-success false``.
   * - ``-w``
     - Warning verbosity level (``:verbosity`` = warn).
   * - ``-v``
     - Debug verbosity level (``:verbosity`` = debug).
   * - ``-trace``
     - Trace verbosity level (``:verbosity`` = trace).
   * - ``-t <num>``
     - Per-``check-sat`` wall-clock timeout in milliseconds (``:timeout``).
   * - ``-l <num>``
     - Per-``check-sat`` reproducible resource limit (``:reproducible-resource-limit``).
   * - ``-r <num>``
     - Random seed (``:random-seed``).
   * - ``-ddfriendly``
     - Accepted for compatibility with delta-debugging harnesses.
   * - ``--check-models``
     - Enables ``:produce-models true`` and ``:model-check-mode true`` (internal assertion verification on ``sat``).
   * - ``--strings-fmf``
     - Enables finite model finding for strings (``:strings-fmf true``).
   * - ``--strings-sat-bmc``
     - Enables CaDiCaL bounded SAT solving for word equations (``:strings-sat-bmc true``).
   * - ``--use-portfolio``
     - Enables the built-in staged C++ ``PortfolioDriver``.
   * - ``--portfolio-dry-run``
     - Prints the selected portfolio stages for the input logic and exits without solving.
   * - ``--portfolio-jobs <N>``
     - Maximum concurrent forked portfolio worker processes (default: ``1``, must be ≥ 1).
   * - ``--incremental``
     - Hints incremental mode to the portfolio driver (single-process, never forks).
   * - ``--stats`` / ``-stats``
     - Prints statistics and phase timings to ``stderr`` on exit. See :doc:`Statistics </statistics>`.
   * - ``-version``
     - Prints ``Helix 0.1.0`` to ``stderr`` and exits.

Supported SMT-LIB 2 Commands
----------------------------

Helix supports standard SMT-LIB 2.6 commands plus CHC, optimization, and diagnostic extensions:

* **Script / Options / Info**: ``set-logic``, ``set-option``, ``get-option``, ``set-info``, ``get-info``, ``echo``, ``exit``, ``include``, ``timed``
* **Declarations & Definitions**: ``declare-sort``, ``define-sort``, ``declare-datatype``, ``declare-datatypes``, ``declare-const``, ``define-const``, ``declare-fun``, ``define-fun``, ``define-fun-rec``, ``define-funs-rec``
* **Assertions & Scopes**: ``assert``, ``push``, ``pop``, ``reset``, ``reset-assertions``, ``get-assertions``
* **Checking**: ``check-sat``, ``check-sat-assuming``, ``check-allsat``
* **Queries & Artifacts**: ``get-model``, ``get-value``, ``get-assignment``, ``get-proof``, ``get-interpolants``, ``get-unsat-core``, ``get-unsat-assumptions``, ``simplify``, ``find-implied-equality``
* **Optimization**: ``assert-soft``, ``maximize``, ``minimize``, ``get-objectives``
* **CHC / Horn**: ``declare-rel``, ``declare-var``, ``rule``, ``query``

Supported ``get-info`` Keys
---------------------------

.. list-table::
   :header-rows: 1

   * - Key
     - Description
   * - ``:smt-lib-version``
     - ``"2.6"``
   * - ``:name``
     - ``"Helix"``
   * - ``:version``
     - Current solver version string
   * - ``:authors``
     - Author attribution string
   * - ``:assertion-stack-levels``
     - Current ``(push)`` nesting depth
   * - ``:reason-unknown``
     - ``timeout``, ``memout``, ``incomplete``, ``cancelled``, ``crashed``, or ``resource-out``
   * - ``:all-statistics``
     - S-expression snapshot of engine counters, timers, and phase timings

Any custom info set via ``(set-info :key value)`` can also be queried back with ``(get-info :key)``.

Staged Portfolio Driver (``--use-portfolio``)
---------------------------------------------

Modeled after cvc5's ``PortfolioDriver``, Helix includes a native C++ staged portfolio driver (``src/smtlib2/portfolio_driver.{hpp,cpp}``):

* Parses the SMT-LIB 2 script **once** into memory up to the first ``(check-sat)``.
* Automatically falls back to single-process execution for incremental scripts (containing ``push``, ``pop``, ``reset``, ``reset-assertions``, or more than one ``check-sat`` / ``check-sat-assuming``), ``--horn``, or ``--incremental``.
* On POSIX systems, forks copy-on-write workers with non-blocking pipe draining (avoiding 64 KB pipe deadlocks on large models/cores) and strict ``SIGKILL`` deadlines.
* Single-stage logics run directly in-process with zero fork overhead.
* If ``:timeout`` is not set, checks ``STAREXEC_WALLCLOCK_LIMIT`` (seconds, reserving 2s margin) before defaulting to 1200 s.

Built-in Logic Strategies
^^^^^^^^^^^^^^^^^^^^^^^^^

.. list-table::
   :header-rows: 1

   * - Logic
     - Stages (timeout fraction)
   * - ``QF_S``, ``QF_SLIA``, ``QF_SNIA`` (or ``ALL`` with strings)
     - 1. ``strings-default-fast`` (``0.10``) → 2. ``strings-fmf`` (``0.25``) → 3. ``strings-sat-bmc`` (``0.15``) → 4. ``strings-default-deep`` (``0.0``, ``:strings-split-limit=50000``)
   * - ``QF_NIA``, ``QF_NRA``, ``QF_NIRA``
     - 1. ``nl-default`` (``0.40``) → 2. ``nl-tab-seed7`` (``0.30``, ``:theory-aware-branching=true``, seed 7) → 3. ``nl-nodioph`` (``0.0``, ``:la-diophantine=false``, seed 19)
   * - ``QF_LIA``
     - 1. ``lia-default`` (``0.50``) → 2. ``lia-tab-seed11`` (``0.0``, ``:theory-aware-branching=true``, seed 11)
   * - Quantified non-``HORN`` logics
     - 1. ``quant-default`` (``0.40``) → 2. ``quant-tab-seed13`` (``0.30``, ``:theory-aware-branching=true``, seed 13) → 3. ``quant-prop-unknown`` (``0.0``, ``:propagate-unknown-terms=true``)
   * - All other logics (``QF_BV``, ``QF_FP``, ``QF_LRA``, ``QF_ABV``, ``HORN``, etc.)
     - Single ``default`` stage (``0.0``, zero fork overhead)

Inspect the selected strategy for any benchmark without solving:

.. code-block:: bash

   ./build/release/src/helix --use-portfolio --portfolio-dry-run -t 60000 input.smt2

.. note::

   The standalone proof checker ``helix_proofcheck`` is documented separately under :doc:`Proofs Overview </proofs/proofs>`.

.. toctree::
   :hidden:

   quickstart
