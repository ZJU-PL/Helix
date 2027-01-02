API Documentation
=================

In addition to the :doc:`helix CLI </binary/binary>`, Helix can be embedded directly via three Z3-compatible APIs:

.. list-table::
   :header-rows: 1

   * - Language
     - Header / Package
     - Target
     - Best For
   * - :doc:`C++ API </api/cpp>`
     - ``<helix/helix++.h>``
     - ``Helix::api``
     - Primary RAII interface for C++20 applications
   * - :doc:`C API </api/c>`
     - ``<helix/helix.h>``
     - ``Helix::api`` / ``libhelix``
     - Stable ABI for C programs and foreign-function interfaces
   * - :doc:`Python API </api/python>`
     - ``src/api/python/helix`` (``import helix as hx``)
     - ``libhelix`` via ``ctypes``
     - Rapid prototyping, scripting, verification tools, and Z3 migration

Architecture of the APIs
------------------------

The C API (``include/helix/helix_api.h``, implemented in ``src/api/``) is the ABI boundary wrapping ``HelixSolver``, ``OptContext``, ``ChcSolver``, and ``SygusSolver``/``SygusAbductSolver``. Both the header-only C++ API (``include/helix/helix++.h``) and the Python bindings (``src/api/python/helix/``) layer directly on top of the C API.

Thread-Safety Contract
----------------------

Helix uses a **context-confined** concurrency model (matching Z3) so hot API paths stay lock-free:

1. **One** ``Context`` **per thread**: Independent ``Context`` instances — and all ``Solver``, ``Optimize``, ``Fixedpoint``, ``AST``, ``Model``, ``Tactic``, and ``Goal`` objects created from them — are safe to use concurrently across threads.
2. **Do not share a single** ``Context`` **across threads**: Concurrently calling API methods on the same ``Context`` (including Python's implicit default ``main_ctx()`` when ``ctx=`` is omitted) is undefined behavior.
3. **Explicit cross-context transfer**: To move ASTs, models, or solvers between contexts/threads, call ``.translate(dst_ctx)`` at a synchronized point. Mixing handles from different contexts directly is rejected.
4. **Permitted cross-thread calls**:

   * ``Helix_interrupt(ctx)`` / ``Helix_solver_interrupt(ctx, s)`` (and ``.interrupt()`` in C++/Python) are thread-safe.
   * Managed runtimes (such as Python) call ``Helix_enable_concurrent_dec_ref(ctx)`` so garbage-collector finalizers running on another thread safely defer reference releases to the owning thread.

5. **Global parameters**: ``Helix_global_param_set``, ``Helix_global_param_get``, and ``Helix_global_param_reset_all`` are mutex-protected.

.. toctree::
   :hidden:

   cpp
   c
   python
