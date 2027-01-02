Resource Limits & Interruption
==============================

Helix supports cooperative wall-clock timeouts, deterministic reproducible resource limits, POSIX signal handling, and thread-safe API cancellation. All mechanisms leave the solver in a consistent state when triggered at a safe checkpoint and report ``unknown`` with an accurate ``:reason-unknown``.

Wall-Clock Timeout (``:timeout``)
---------------------------------

* CLI: ``-t <ms>`` or ``-o timeout=<ms>``
* SMT-LIB 2: ``(set-option :timeout <ms>)``
* Value: non-negative integer in milliseconds (``0`` disables the limit).

Internally managed by ``TimeoutHandler`` (``src/util/timeout.hpp``) using ``std::chrono::steady_clock``. The deadline applies **per** ``check-sat`` **call**. When the deadline expires, the next safe checkpoint stops search and returns ``unknown`` with:

.. code-block:: lisp

   (get-info :reason-unknown)
   ; -> (:reason-unknown timeout)

In ``--use-portfolio`` mode, ``:timeout`` sets the **total** budget across all portfolio stages; if unset, Helix checks ``STAREXEC_WALLCLOCK_LIMIT`` (seconds, reserving 2 s margin) and otherwise defaults to ``1200000`` ms (20 minutes).

Reproducible Resource Limit (``:reproducible-resource-limit``)
--------------------------------------------------------------

* CLI: ``-l <num>`` or ``-o reproducible-resource-limit=<num>``
* SMT-LIB 2: ``(set-option :reproducible-resource-limit <num>)``
* API alias: ``rlimit``
* Value: non-negative integer (``0`` disables the limit).

Internally managed by ``ResourceLimit`` (``src/util/timeout.hpp``). Unlike wall-clock timeouts, resource limits are deterministic across CPU speeds and system load. When the counter reaches the limit, Helix returns ``unknown`` with ``:reason-unknown resource-out``.

OS Signal Handling (``SignalHandler``)
--------------------------------------

The ``helix`` CLI installs an async-signal-safe ``SignalGuard`` (``src/util/signal_handler.hpp``) handling ``SIGINT``, ``SIGTERM``, ``SIGALRM``, and ``SIGXCPU``:

1. **First signal**: sets atomic cancel/timeout flags attached to ``TimeoutHandler``. The solver stops gracefully at its next checkpoint, outputs ``unknown`` (``:reason-unknown cancelled`` or ``timeout``), optionally prints ``--stats`` if requested, and exits with the canonical exit code below.
2. **Second signal**: immediately exits via ``_exit()`` with the canonical exit code so a blocked subroutine cannot hang the process.

Helix intentionally does **not** intercept ``SIGSEGV``, ``SIGABRT``, ``SIGFPE``, or ``SIGILL`` so ASan reports and core dumps remain intact.

Canonical Exit Codes
^^^^^^^^^^^^^^^^^^^^

.. list-table::
   :header-rows: 1

   * - Signal
     - Exit Code
   * - ``SIGALRM``
     - ``14``
   * - ``SIGXCPU``
     - ``24``
   * - ``SIGINT``
     - ``130`` (``128 + SIGINT``)
   * - ``SIGTERM``
     - ``143`` (``128 + SIGTERM``)

Cross-Thread Cancellation (APIs)
--------------------------------

Even though Helix contexts are context-confined (one ``Context`` per thread), interrupting a running check from another thread is explicitly thread-safe:

* **C API**: ``Helix_interrupt(ctx)``
* **C++ API**: ``ctx.interrupt()`` / ``s.interrupt()``
* **Python API**: ``ctx.interrupt()`` / ``s.interrupt()``

See :doc:`API Overview </api/api>` for the full concurrency contract.

Summary of ``:reason-unknown`` Values
-------------------------------------

.. list-table::
   :header-rows: 1

   * - Value
     - Cause
   * - ``timeout``
     - Wall-clock ``:timeout`` expired or ``SIGALRM``/``SIGXCPU`` received
   * - ``resource-out``
     - ``:reproducible-resource-limit`` exhausted
   * - ``cancelled``
     - Interrupted via ``interrupt()`` or ``SIGINT``/``SIGTERM``
   * - ``memout``
     - Memory limit reached
   * - ``incomplete``
     - Engine could not decide completeness (e.g. quantifiers, nonlinear, unsupported fragment)
   * - ``crashed``
     - Internal failure caught at error boundary
