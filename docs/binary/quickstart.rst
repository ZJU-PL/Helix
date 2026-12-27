SMT-LIB 2 Quickstart
====================

The primary input language for the ``helix`` CLI is `SMT-LIB 2.6 <https://smt-lib.org/language.shtml>`_. This walkthrough mirrors the classic cvc5 quickstart example using real output from Helix.

1. Set the Logic & Options
--------------------------

Choose a specific logic (e.g. ``QF_BV``, ``QF_LIA``, ``QF_LIRA``, ``QF_S``) to give the solver maximum specialization, or use ``ALL`` to enable all supported theories:

.. code-block:: lisp

   (set-logic QF_LIRA)
   (set-option :produce-models true)
   (set-option :produce-unsat-cores true)

2. Declare Constants & Assert Constraints
-----------------------------------------

.. code-block:: lisp

   (declare-const x Real)
   (declare-const y Real)

   (assert (> x 0))
   (assert (> y 0))
   (assert (< (+ x y) 1))
   (assert (<= x y))

3. Check Satisfiability and Query Values
----------------------------------------

.. code-block:: lisp

   (check-sat)
   (get-value (x y (- x y)))

Running Helix produces:

.. code-block:: text

   sat
   ((x (/ 1.0 8.0))
    (y (/ 1.0 4.0))
    ((- x y) (/ (- 1.0) 8.0)))

4. Reset Assertions and Extract an Unsat Core
---------------------------------------------

You can reuse the solver with ``(reset-assertions)`` and name assertions with ``:named`` to retrieve an unsat core:

.. code-block:: lisp

   (reset-assertions)
   (set-logic QF_LIA)
   (set-option :produce-unsat-cores true)

   (declare-const a Int)
   (declare-const b Int)

   (assert (! (> a 0) :named a_pos))
   (assert (! (> b 0) :named b_pos))
   (assert (! (< (+ a b) 1) :named sum_lt_1))

   (check-sat)
   (get-unsat-core)

Output:

.. code-block:: text

   unsat
   (a_pos b_pos sum_lt_1)

5. Run from the Command Line
----------------------------

Save the script as ``quickstart.smt2`` and invoke Helix:

.. code-block:: bash

   ./build/release/src/helix -q quickstart.smt2

To also verify every produced model internally and print phase timings/counters to ``stderr``:

.. code-block:: bash

   ./build/release/src/helix -q --check-models --stats quickstart.smt2

See :doc:`Examples </examples/examples>` for C++, C, Python, bit-vector, string, floating-point, interpolation, proof, optimization, and CHC examples.
