Python API
==========

Helix provides a Python API (``src/api/python/helix``) built with ``ctypes`` over the ``libhelix`` shared library. Requires Python ≥ 3.9 and zero third-party runtime dependencies.

Installation
------------

First build ``libhelix`` (enabled by default in Release):

.. code-block:: bash

   cmake --preset release
   cmake --build --preset release
   pip install -e src/api/python

If ``libhelix.{dylib,so,dll}`` lives outside the standard build directories, set ``HELIX_LIBRARY_PATH``:

.. code-block:: bash

   export HELIX_LIBRARY_PATH=/path/to/libhelix.dylib

Quickstart
----------

.. code-block:: python

   import helix as hx

   x, y = hx.Ints("x y")
   s = hx.Solver()
   s.add(x > 0, y == 2 * x + 1, y < 10)
   assert s.check() == hx.sat
   print(s.model())  # e.g. [x = 1, y = 3]

Craig Interpolation (Sequence & Tree)
-------------------------------------

.. code-block:: python

   import helix as hx

   ctx = hx.Context(produce_interpolants=True)
   a, b = hx.Ints("a b", ctx)
   p1, p2, p3 = hx.Bools("p1 p2 p3", ctx)

   s = hx.Solver(ctx=ctx)
   s.assert_and_track(hx.And(a >= 10, b == a + 1), p1)
   s.assert_and_track(b <= 5, p2)
   assert s.check() == hx.unsat
   print(s.interpolants([p1, p2]))

   # Tree interpolation with start_of_subtree:
   st = hx.Solver(ctx=ctx)
   st.assert_and_track(a >= 10, p1)
   st.assert_and_track(b == a + 1, p2)
   st.assert_and_track(b <= 5, p3)
   assert st.check() == hx.unsat
   print(st.interpolants([p1, p2, p3], start_of_subtree=[0, 1, 0]))

Optimization (``Optimize``)
---------------------------

.. code-block:: python

   import helix as hx

   x = hx.Int("x")
   opt = hx.Optimize()
   opt.add(x >= 0, x <= 10)
   h = opt.maximize(2 * x + 1)
   assert opt.check() == hx.sat
   print(opt.upper(h), opt.model())

Constrained Horn Clauses (``Fixedpoint``)
-----------------------------------------

See ``tests/api/test_python_api_fixedpoint.py`` for full ``Fixedpoint`` examples with ``register_relation``, ``rule``, ``fact``, ``query``, ``get_answer``, and cover/frame inspection.

Floating-Point, Bit-Vectors & Strings
-------------------------------------

Helix's Python API exports Z3-compatible constructors and helpers across theories:

* **Core / Arithmetic**: ``Bool``, ``Bools``, ``Int``, ``Ints``, ``Real``, ``Reals``, ``And``, ``Or``, ``Not``, ``Implies``, ``Xor``, ``If``, ``Distinct``, ``ToReal``, ``ToInt``, ``IsInt``
* **Bit-Vectors**: ``BitVec``, ``BitVecs``, ``BitVecVal``, ``Concat``, ``Extract``, ``ZeroExt``, ``SignExt``, ``RotateLeft``, ``RotateRight``, ``ULT``, ``ULE``, ``UGT``, ``UGE``, ``BV2Int``, ``Int2BV``
* **Arrays & Datatypes**: ``Array``, ``Select``, ``Store``, ``K`` (constant array), ``Datatype``, ``EnumSort``, ``TupleSort``
* **Floating-Point**: ``FPSort``, ``Float16``, ``Float32``, ``Float64``, ``FP``, ``FPVal``, ``RNE``, ``RNA``, ``RTP``, ``RTN``, ``RTZ``, ``fpAdd``, ``fpSub``, ``fpMul``, ``fpDiv``, ``fpFMA``, ``fpSqrt``
* **Finite Fields**: ``FiniteFieldSort``, ``FiniteFieldVal``, ``FiniteField``, ``FiniteFields``, ``FiniteFieldVector``, ``FFNeg``, ``FFAdd``, ``FFSub``, ``FFMul``, ``FFBitsum``, ``is_ff_sort``, ``is_ff``, ``is_ff_value``
* **Special Relations**: ``PartialOrder``, ``LinearOrder``, ``PiecewiseLinearOrder``, ``TreeOrder``, ``TransitiveClosure`` (see :doc:`Special Relations </theories/special-relations>`)
* **SyGuS & Abduction**: ``SyGuS``, ``SyGuSGrammar`` (``add_nt``, ``add_rule``, ``add_rules``, ``add_op_rule``, ``add_any_constant``, ``add_any_variable``), ``synth_solution``, ``synth_no_solution``, ``synth_unknown``, ``Solver.abduct``, ``Solver.abduct_next``
* **Model Projection, Cores & Blocking**: ``ModelRef.project``, ``ModelRef.project_skolem``, ``ModelRef.project_with_witness``, ``ModelRef.extrapolate`` / ``model_extrapolate``, ``Solver.block_model``, ``Solver.block_model_values``, ``Solver.model_core_string``, ``Solver.timeout_core``
* **Search Guidance, Cubes, Consequences & Propagators**: ``Solver.consequences``, ``Solver.cube``, ``Solver.set_initial_value``, ``Solver.prefer``, ``Solver.reset_preferences``, ``UserPropagateBase`` (``add_fixed``, ``add_final``, ``add_eq``, ``add_diseq``, ``add_created``, ``add_decide``, ``add_on_binding``)
* **Quantifiers & Solvers**: ``ForAll``, ``Exists``, ``Solver``, ``SolverFor(logic)``, ``Optimize``, ``Fixedpoint``, ``Tactic``, ``Goal``, ``Probe``
* **Contexts & Params**: ``Context``, ``main_ctx()``, ``set_param``, ``get_param``, ``reset_params``

Thread Safety in Python
-----------------------

* Always pass an explicit ``ctx=hx.Context(...)`` per worker thread when solving concurrently; do **not** share the default ``main_ctx()`` across threads.
* Cross-thread GC finalization is handled safely because ``helix`` enables ``Helix_enable_concurrent_dec_ref``.
* Calling ``ctx.interrupt()`` or ``s.interrupt()`` from another thread is safe.

Troubleshooting
---------------

* **Library not found**: Confirm ``libhelix`` is built (``HELIX_BUILD_SHARED=ON``) or export ``HELIX_LIBRARY_PATH``.
* **Running Python API tests**: Run ``ctest --preset release -R python`` after building.
* **API tests reference**: Browse ``tests/api/test_python_api_*.py`` (``core``, ``solver``, ``ff``, ``fp``, ``opt``, ``fixedpoint``, ``parity_and_stress``).
