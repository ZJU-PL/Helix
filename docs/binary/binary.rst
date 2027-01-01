Binary (CLI) Documentation
==========================

The ``helix`` command-line executable provides direct access to Helix's SMT-LIB 2.6, SyGuS-IF 2.1, TPTP (CNF/FOF/TFF/TF1), DIMACS, WCNF, OPB, and LP frontends, standalone quantified/ATP side engines, and the staged C++ ``PortfolioDriver``.

If you are new to SMT-LIB 2, start with the :doc:`SMT-LIB 2 Quickstart </binary/quickstart>`. For embedding Helix in your application, see the :doc:`API Documentation </api/api>`.

Invocation
----------

.. code-block:: text

   helix [options] [param=value ...] [module.param=value ...] [file]

Options, parameter assignments, and the input filename may appear in **any order** (e.g., ``helix test.smt2 --stats`` or ``helix test.smt2 opt.priority=box opt.bv_box_engine=bit_level opt.bv_box_threads=4 -st``). If no input file is given (or ``-in`` / ``-`` is passed), Helix reads from ``stdin``. Use ``--`` to end option parsing before a filename that begins with ``-``.

Input file formats are auto-detected from file extensions (``.smt2``, ``.sl``/``.sy``, ``.p``/``.tptp``/``.fof``/``.tff``, ``.dimacs``/``.cnf``, ``.wcnf``, ``.opb``, ``.lp``) unless overridden with a format flag.

Supported Input Languages & Formats
-----------------------------------

.. list-table::
   :header-rows: 1

   * - Flag
     - Format
     - Description
   * - ``-smt2``
     - SMT-LIB 2.6 (default)
     - Full SMT-LIB 2.6 scripts plus Helix extensions (``check-allsat``, ``find-implied-equality``, ``block-model``, ``block-model-values``, ``get-model-core``, ``get-timeout-core``, ``get-timeout-core-assuming``, ``include``, ``simplify``, ``timed``, interpolation, optimization, abduction, ``find-synth``, and Horn commands).
   * - ``-horn`` / ``--horn`` / ``--chc``
     - CHC / Horn SMT-LIB 2
     - Implicitly sets logic ``HORN`` and issues an implicit ``(check-sat)`` at EOF. See :doc:`Constrained Horn Clauses </theories/chc>`.
   * - ``-sygus`` / ``--sygus``
     - SyGuS-IF 2.1 / 1.0
     - Parse input as a SyGuS synthesis script (auto-enabled for ``.sl`` / ``.sy`` files). See :doc:`SyGuS & Abduction </theories/sygus>`.
   * - ``-tptp`` / ``--tptp``
     - TPTP (CNF / FOF / TFF / TF1)
     - Parse input as a TPTP benchmark and emit SZS status output (auto-enabled for ``.p`` / ``.tptp`` files). See :doc:`TPTP Frontend </theories/tptp>`.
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
   * - ``param=value`` / ``module.param=value``
     - Z3-style global or module parameter assignment (case-insensitive, ``-`` and ``_`` interchangeable; e.g., ``opt.priority=box``, ``opt.bv_box_engine=bit_level``, ``opt.bv_box_threads=4``, ``chc.engine=spacer``, ``sat.solver=cadical``). GNU-style ``--module.param=value`` is also accepted.
   * - ``-o <opt>[=<value>]``
     - Set SMT-LIB or module option ``<opt>`` to ``<value>`` (default ``true`` when ``=<value>`` is omitted). See :doc:`Options Reference </options>`.
   * - ``-p`` / ``-pd``
     - Display all global and module parameters with current values (``-p``) or full descriptions (``-pd``).
   * - ``-pm[:<module>]`` / ``-pmmd:<module>``
     - List available parameter modules (bare ``-pm``), display all parameters in ``<module>`` (e.g., ``-pm:opt``, ``-pm:chc``), or emit a Markdown table (``-pmmd:<module>``).
   * - ``-pp:<name>``
     - Display full description, type, default, current value, and aliases of a parameter or module.
   * - ``-h`` / ``--help`` / ``-?``
     - Print command-line usage summary to ``stdout`` and exit.
   * - ``-in`` / ``--stdin`` / ``-``
     - Read input explicitly from ``stdin``.
   * - ``-file:<path>``
     - Specify the input filename explicitly.
   * - ``-q`` / ``--quiet``
     - Quiet mode: sets ``:verbosity`` to error-only and ``:print-success false``.
   * - ``-nw``
     - Disable warning messages (error-only verbosity).
   * - ``-w``
     - Warning verbosity level (``:verbosity`` = warn).
   * - ``-v[:<level>]``
     - Bare ``-v`` sets debug verbosity; ``-v:<level>`` sets an explicit numeric level (``0``..``6``).
   * - ``-trace``
     - Trace verbosity level (``:verbosity`` = trace).
   * - ``-T:<sec>``
     - Per-``check-sat`` wall-clock timeout in seconds (sets ``:timeout`` to ``sec * 1000``).
   * - ``-t:<ms>`` / ``-t <ms>``
     - Per-``check-sat`` wall-clock timeout in milliseconds (``:timeout``).
   * - ``-l <num>`` / ``--rlimit=<num>``
     - Per-``check-sat`` reproducible resource limit (``:reproducible-resource-limit``).
   * - ``-r <num>`` / ``--seed=<num>``
     - Random seed (``:random-seed``).
   * - ``-ddfriendly``
     - Accepted for compatibility with delta-debugging harnesses.
   * - ``-model`` / ``--produce-models``
     - Enables ``:produce-models true``.
   * - ``--check-models``
     - Enables ``:produce-models true`` and ``:model-check-mode true`` (internal assertion verification on ``sat``).
   * - ``--model-cores[=]<m>``
     - Restrict ``get-model`` output to a model core (``none``, ``simple``, or ``non-implied``).
   * - ``--timeout-core-timeout[=]<ms>``
     - Per-subsolver timeout in ms for ``get-timeout-core`` (default: ``1000``).
   * - ``--print-cores-full``
     - Print full assertion terms instead of ``:named`` labels in timeout cores.
   * - ``--strings-fmf``
     - Enables finite model finding for strings (``:strings-fmf true``).
   * - ``--strings-sat-bmc``
     - Enables CaDiCaL bounded SAT solving for word equations (``:strings-sat-bmc true``).
   * - ``--check-synth-sol``
     - Independently verify every synthesized SyGuS solution (``:check-synth-sol true``).
   * - ``--produce-abducts``
     - Enable abduction generation (``get-abduct`` / ``get-abduct-next``).
   * - ``--check-abducts``
     - Enable and independently verify every produced abduct.
   * - ``--sygus-inst[=mode]``
     - Set SyGuS quantifier instantiation mode (``off|auto|on|only``; bare flag sets ``on``).
   * - ``--sygus-inference[=mode]``
     - Set SyGuS function inference mode (``off|try|on``; bare flag sets ``on``).
   * - ``--sygus-enum[=]<mode>``
     - Set SyGuS AST enumerator mode (``auto|fast|smart``; default: ``auto``).
   * - ``--sygus-stream``
     - Stream multiple SyGuS solutions (``:sygus-stream true``).
   * - ``--induct[=mode]``
     - Enable black-box structural/functional/integer induction (``off|try|only``; bare flag sets ``try``).
   * - ``--fmb[=mode]``
     - Enable standalone Finite Model Builder (``off|try|only``; bare flag sets ``try``).
   * - ``--fo-sup[=mode]``
     - Enable standalone Superposition + AVATAR engine (``off|try|only``; bare flag sets ``try``).
   * - ``--fo-sine``
     - Enable SInE premise filtering inside ``--fo-sup``.
   * - ``--tptp-print-model``
     - Print SZS ``FiniteModel`` output for ``Satisfiable`` / ``CounterSatisfiable`` TPTP benchmarks.
   * - ``--tptp-print-proof``
     - Print SZS ``Proof`` (TSTP) output for ``Theorem`` / ``Unsatisfiable`` TPTP benchmarks.
   * - ``--use-portfolio``
     - Enables the built-in staged C++ ``PortfolioDriver``.
   * - ``--portfolio-dry-run``
     - Prints the selected portfolio stages for the input logic and exits without solving.
   * - ``--portfolio-jobs <N>``
     - Maximum concurrent forked portfolio worker processes (default: ``1``, must be ≥ 1).
   * - ``--incremental``
     - Hints incremental mode to the portfolio driver (single-process, never forks).
   * - ``-st`` / ``--stats`` / ``-stats``
     - Prints statistics and phase timings to ``stderr`` on exit. See :doc:`Statistics </statistics>`.
   * - ``-version`` / ``--version``
     - Prints version information to ``stdout`` and exits.

Supported SMT-LIB 2 Commands
----------------------------

Helix supports standard SMT-LIB 2.6 commands plus CHC, optimization, SyGuS, abduction, model-blocking, and diagnostic extensions:

* **Script / Options / Info**: ``set-logic``, ``set-option``, ``get-option``, ``set-info``, ``get-info``, ``echo``, ``exit``, ``include``, ``timed``, ``set-feature``
* **Declarations & Definitions**: ``declare-sort``, ``define-sort``, ``declare-datatype``, ``declare-datatypes``, ``declare-const``, ``define-const``, ``declare-fun``, ``define-fun``, ``define-fun-rec``, ``define-funs-rec``
* **Assertions & Scopes**: ``assert``, ``push``, ``pop``, ``reset``, ``reset-assertions``, ``get-assertions``, ``set-initial-value``, ``prefer``, ``reset-preferences``
* **Checking**: ``check-sat``, ``check-sat-assuming``, ``check-allsat``
* **Queries & Artifacts**: ``get-model``, ``get-model-core``, ``get-value``, ``get-assignment``, ``get-proof``, ``get-interpolants``, ``get-unsat-core``, ``get-unsat-assumptions``, ``get-consequences``, ``get-timeout-core``, ``get-timeout-core-assuming``, ``block-model``, ``block-model-values``, ``simplify``, ``find-implied-equality``
* **SyGuS, Abduction & ``find-synth``**: ``declare-var``, ``synth-fun``, ``synth-inv``, ``constraint``, ``assume``, ``inv-constraint``, ``check-synth``, ``check-synth-next``, ``get-abduct``, ``get-abduct-next``, ``find-synth``, ``find-synth-next``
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
* Automatically falls back to single-process execution for incremental scripts (containing ``push``, ``pop``, ``reset``, ``reset-assertions``, ``check-sat-assuming``, or more than one ``check-sat``), SyGuS/abduction/``find-synth`` scripts, ``--horn``, ``--sygus``, ``--incremental``, optimization objectives, special-relations formulas, or explicit user side-engine flags.
* When ``--portfolio-jobs > 1`` on a clean single-query script (≤ 256 KB, budget ≥ 300 ms), performs a lightweight **zero-fork in-process fast probe** before spawning copy-on-write worker processes.
* On POSIX systems, forks copy-on-write workers with non-blocking pipe draining (avoiding 64 KB pipe deadlocks on large models/cores) and strict ``SIGKILL`` deadlines.
* Single-stage logics run directly in-process with zero fork overhead.
* If ``:timeout`` is not set, checks ``STAREXEC_WALLCLOCK_LIMIT`` (seconds, reserving 2s margin) before defaulting to 1200 s.

Built-in Logic Strategies
^^^^^^^^^^^^^^^^^^^^^^^^^

When the total timeout exceeds 10 s, quantified and string logics use a **two-round geometric schedule** (fast probe round followed by a deep-dive round so 1200 s budgets never starve later engines):

.. list-table::
   :header-rows: 1

   * - Logic
     - Stages (timeout fraction / cap)
   * - ``QF_S``, ``QF_SLIA``, ``QF_SNIA`` (or QF ``ALL`` with strings)
     - Round 1: ``strings-default-fast`` (``0.10`` / 15 s) → ``strings-fmf-fast`` (``0.10`` / 15 s) → ``strings-sat-bmc-fast`` (``0.10`` / 10 s). Round 2: ``strings-fmf-deep`` (``0.32`` / 300 s) → ``strings-sat-bmc-deep`` (``0.12`` / 120 s) → ``strings-default-deep`` (remaining, ``:strings-split-limit=100000``).
   * - ``QF_NIA``, ``QF_NRA``, ``QF_NIRA``
     - ``nl-default`` (``0.40``) → ``nl-tab-seed7`` (``0.30``, ``:theory-aware-branching=true``, seed 7) → ``nl-nodioph`` (remaining, ``:la-diophantine=false``, seed 19)
   * - ``QF_LIA``
     - ``lia-default`` (``0.50``) → ``lia-tab-seed11`` (remaining, ``:theory-aware-branching=true``, seed 11)
   * - ``UFDT`` / ``UFDTLIA`` / ``AUFDT*`` / ``DT``
     - Large/VC problems prioritize CDCL(T) + ``fo-sine`` + ``fo-sup`` + ``induct``; small inductive/enum-DT problems also schedule ``fmb`` and give stronger ``induct`` slices.
   * - Pure quantified ``UF``
     - CDCL(T) + ``fmb`` (SAT) + ``fo-sup`` (UNSAT) + ``fo-sine`` (on large inputs)
   * - Quantified BV (``UFBV``, ``AUFBV``, ``BV``, ``ABV``)
     - CDCL(T) (``BvQuant``) + ``fmb`` (small-width UFBV) + ``fo-sup`` (AVATAR) + diversified CDCL(T)
   * - Quantified Arith / Arrays (``UFLIA``, ``AUFLIA``, ``UFLRA``, ...)
     - CDCL(T) + ``induct`` (for Int) + ``fo-sup`` (AVATAR-modulo-Helix) + diversified CDCL(T)
   * - Proof/interpolant/FP quantified logics
     - ``quant-default`` (``0.40``) → ``quant-tab-seed13`` (``0.30``) → ``quant-prop-unknown`` (remaining, ``:propagate-unknown-terms=true``)
   * - All other logics (``QF_BV``, ``QF_FP``, ``QF_LRA``, ``QF_ABV``, ``HORN``, etc.)
     - Single ``default`` stage (zero fork overhead)

Standalone side engines are automatically skipped when proofs/interpolants are requested, and ``fo-sup``/``induct`` are skipped if unsat cores are requested without support.

Inspect the selected strategy for any benchmark without solving:

.. code-block:: bash

   ./build/release/src/helix --use-portfolio --portfolio-dry-run -t 60000 input.smt2

.. note::

   The standalone proof checker ``helix_proofcheck`` is documented separately under :doc:`Proofs Overview </proofs/proofs>`.

.. toctree::
   :hidden:

   quickstart