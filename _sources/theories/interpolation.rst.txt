Craig Interpolation
===================

Helix provides proof-level **Craig interpolation** across ``UF``, ``LIA``/``LRA``/``LIRA``, ``Array``, and ``DataType`` (``src/interpolate/``), supporting both **sequence** and **tree** interpolation with built-in symbol-locality and satisfiability self-checking.

Components
----------

* ``la_interpolator.{hpp,cpp}`` — Linear arithmetic interpolation
* ``eq_interpolator.{hpp,cpp}`` & ``cc_interpolator.{hpp,cpp}`` — Equality and congruence-closure interpolation
* ``array_interpolator.{hpp,cpp}`` — Weak-equivalence array interpolation
* ``datatype_interpolator.{hpp,cpp}`` — Algebraic datatype interpolation
* ``aux_function_remover.{hpp,cpp}`` & ``interpolant_purifier.{hpp,cpp}`` — Removes internal auxiliary symbols and ensures symbol locality

Options
-------

.. list-table::
   :header-rows: 1

   * - Option
     - Default
     - Description
   * - ``:produce-interpolants``
     - ``false``
     - Enables proof-clause recording (``ProofMode::CLAUSES`` if ``:proof-level`` is ``NONE``) and interpolation queries
   * - ``:interpolant-check-mode``
     - ``false``
     - Self-checks that interpolants only contain shared symbols and satisfy ``A ⊨ I`` and ``I ∧ B ⊨ false``
   * - ``:simplify-interpolants``
     - ``false``
     - Simplifies produced interpolants

SMT-LIB 2 Example (Sequence Interpolation)
------------------------------------------

.. code-block:: lisp

   (set-logic QF_LIA)
   (set-option :produce-interpolants true)
   (set-option :interpolant-check-mode true)

   (declare-const a Int)
   (declare-const b Int)

   (assert (! (and (>= a 10) (= b (+ a 1))) :named p1))
   (assert (! (<= b 5) :named p2))

   (check-sat)
   (get-interpolants p1 p2)

For tree interpolation, nest partition names with parentheses following SMTInterpol's ``(get-interpolants ...)`` syntax.

API Example (Python)
--------------------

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

   # Tree interpolation via start_of_subtree:
   st = hx.Solver(ctx=ctx)
   st.assert_and_track(a >= 10, p1)
   st.assert_and_track(b == a + 1, p2)
   st.assert_and_track(b <= 5, p3)
   assert st.check() == hx.unsat
   print(st.interpolants([p1, p2, p3], start_of_subtree=[0, 1, 0]))

In C++, use ``solver::interpolants(partitions, start_of_subtree)`` after configuring ``cfg.set("produce_interpolants", "true")``.
