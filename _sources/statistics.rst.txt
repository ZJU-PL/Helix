Statistics & Phase Timers
=========================

Helix collects per-solver counters, re-entrant wall/CPU timers, and phase state timings via ``StatsRegistry`` (``src/util/statistics.{hpp,cpp}``) with no global mutable state.

Viewing Statistics
------------------

From the CLI (``--stats``)
^^^^^^^^^^^^^^^^^^^^^^^^^^

Pass ``--stats`` (or ``-stats``) to print the full human-readable report to ``stderr`` when ``helix`` exits:

.. code-block:: bash

   ./build/release/src/helix -q --stats input.smt2

Example output:

.. code-block:: text

   === Helix Statistics ===
   Counters:
     check_sat_calls            :            2  # total check-sat(-assuming) calls
     sat_results                :            1  # sat answers returned
     unsat_results              :            1  # unsat answers returned
     unknown_results            :            0  # unknown answers returned
     core_preproc_runs          :            0  # level-0 core preprocessing invocations
     core_preproc_factored_disj :            0  # factored disjunctions
     core_preproc_tidied_quants :            0  # tidied quantifier batches
     core_preproc_elim_vars     :            0  # eliminated variables
     core_preproc_cond_defs     :            0  # conditional linear definitions
     core_preproc_learned_eqs   :            0  # implied equalities learned
     core_preproc_sym_clauses   :            0  # symmetry-breaking clauses
   Timers (s):
     time_total                 :     0.000105  [wall] # total check-sat wall time
     cpu_time                   :     0.000103  [cpu] # total check-sat CPU time
     time_bv_quant              :     0.000000  [wall] # quantified BV solver
     time_bv                    :     0.000000  [wall] # BV bit-blast/SLS solver
     time_dl                    :     0.000000  [wall] # difference-logic fast path
     time_ef                    :     0.000000  [wall] # exists-forall CEGAR solver
     time_mcsat                 :     0.000000  [wall] # MCSAT nonlinear arithmetic solver
     time_nia_bv                :     0.000000  [wall] # QF_NIA BV under-approx
     time_core_preproc          :     0.000000  [wall] # core preprocessing
     time_clausify              :     0.000000  [wall] # clausification
     time_solve                 :     0.000082  [wall] # CDCL(T) search
     time_chc                   :     0.000000  [wall] # CHC solver
     time_proof_check           :     0.000000  [wall] # internal proof checking
     time_model_check           :     0.000000  [wall] # internal model checking
   Phases:
     phase.init                 :     0.000292s (visits=2)
     phase.cdcl_t               :     0.000082s (visits=2)
     phase.done                 :     0.000291s (visits=3)
   Engine:
     decisions            : 0
     conflicts            : 1
     propagations         : 4
     restarts             : 0
     theory_conflicts     : 1
     theory_propagations  : 0
     pivots               : 0
     cuts                 : 0
     terms                : 41

In ``--use-portfolio`` mode, statistics are emitted by the winning child worker (avoiding duplicate parent output).

From SMT-LIB 2 (``:all-statistics``)
^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

.. code-block:: lisp

   (get-info :all-statistics)

Returns an S-expression containing core CDCL(T) counters (``:decisions``, ``:conflicts``, ``:propagations``, ``:restarts``, ``:theory-conflicts``, ``:theory-propagations``, ``:pivots``, ``:cuts``, ``:terms``) followed by all ``StatsRegistry`` counters, timers, and phase states.

From the APIs
^^^^^^^^^^^^^

* **C++ API**: ``helix::stats st = s.statistics();`` (iterable via ``size()``, ``key(i)``, ``is_uint(i)``, ``is_double(i)``, ``get_uint_value(i)``, ``get_double_value(i)``, ``to_string()``).
* **C API**: ``Helix_solver_get_statistics(ctx, s)`` returning ``Helix_stats``.
* **Python API**: ``s.statistics()``.

Timer Modes
-----------

``StatsRegistry`` supports three timer backends:

.. list-table::
   :header-rows: 1

   * - Mode
     - Source
   * - ``WALL``
     - ``std::chrono::steady_clock`` high-resolution monotonic wall time
   * - ``CPU_SELF``
     - ``getrusage(RUSAGE_SELF)`` user+system time (falls back to ``steady_clock``)
   * - ``CPU_ALL``
     - ``getrusage(RUSAGE_SELF + RUSAGE_CHILDREN)`` user+system time

Timers are **re-entrant**: nested ``start_timer`` / ``stop_timer`` pairs on the same timer ID measure only the outermost span.

Registered Phase States
-----------------------

Helix tracks elapsed wall time and visit count for each top-level solver phase:
``init``, ``bv_quant``, ``bv``, ``diff_logic``, ``ef``, ``mcsat``, ``nia_bv``, ``core_preproc``, ``clausify``, ``cdcl_t``, ``chc``, ``proof_check``, ``model_check``, and ``done``.
