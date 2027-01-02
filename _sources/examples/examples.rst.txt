Examples
========

Self-contained examples covering Helix's main input languages, APIs, and theories.

SMT-LIB 2 Examples
------------------

Hello World (Linear Arithmetic)
^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

.. code-block:: lisp

   (set-logic QF_LIA)
   (set-option :produce-models true)
   (declare-const x Int)
   (declare-const y Int)
   (assert (> x 0))
   (assert (= y (+ (* 2 x) 1)))
   (assert (< y 10))
   (check-sat)
   (get-model)

Bit-Vectors & Overflow Predicates
^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

.. code-block:: lisp

   (set-logic QF_BV)
   (set-option :produce-models true)
   (declare-const a (_ BitVec 8))
   (declare-const b (_ BitVec 8))
   (assert (= a #xfa))
   (assert (= (bvadd a b) #x04))
   (assert (bvuaddo a b))
   (check-sat)
   (get-value (a b))

Strings & Regular Expressions
^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

.. code-block:: lisp

   (set-logic QF_SLIA)
   (set-option :produce-models true)
   (declare-const s String)
   (assert (str.in_re s (re.++ (str.to_re "hx-") (re.+ (re.range "0" "9")))))
   (assert (= (str.len s) 6))
   (check-sat)
   (get-value (s))

Run with ``--use-portfolio`` or ``--strings-fmf`` on harder word equations.

Floating-Point (IEEE-754)
^^^^^^^^^^^^^^^^^^^^^^^^^

.. code-block:: lisp

   (set-logic QF_FP)
   (set-option :produce-models true)
   (declare-const x Float32)
   (declare-const y Float32)
   (assert (not (fp.isNaN x)))
   (assert (not (fp.isInfinite x)))
   (assert (fp.eq (fp.add RNE x y) (fp.add RNE y x)))
   (check-sat)

Nonlinear Real Arithmetic (MCSAT)
^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

.. code-block:: lisp

   (set-logic QF_NRA)
   (set-option :produce-models true)
   (declare-const x Real)
   (declare-const y Real)
   (assert (= (+ (* x x) (* y y)) 2))
   (assert (= x y))
   (assert (> x 0))
   (check-sat)
   (get-value (x y))

When LibPoly is enabled, Helix's MCSAT engine handles irrational algebraic values using ``(root-obj ...)`` formatting.

Arrays & Uninterpreted Functions
^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

.. code-block:: lisp

   (set-logic QF_AUFLIA)
   (declare-sort U 0)
   (declare-fun f (U) U)
   (declare-const a (Array Int U))
   (declare-const i Int)
   (declare-const u U)
   (assert (= (f (select (store a i u) i)) u))
   (assert (not (= (f u) u)))
   (check-sat) ; unsat

Algebraic Datatypes
^^^^^^^^^^^^^^^^^^^

.. code-block:: lisp

   (set-logic QF_DTLIA)
   (declare-datatype Pair ((mk-pair (fst Int) (snd Int))))
   (declare-const p Pair)
   (assert (= (fst p) 3))
   (assert (= (snd p) 4))
   (assert (not (= p (mk-pair 3 4))))
   (check-sat) ; unsat

Optimization (MaxSMT / OMT)
^^^^^^^^^^^^^^^^^^^^^^^^^^^

.. code-block:: lisp

   (set-logic QF_LIA)
   (set-option :produce-models true)
   (declare-const x Int)
   (declare-const y Int)
   (assert (<= (+ x y) 10))
   (assert (>= x 0))
   (assert (>= y 0))
   (maximize (+ (* 2 x) y))
   (check-sat)
   (get-objectives)
   (get-model)

Constrained Horn Clauses (CHC)
^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

.. code-block:: lisp

   (set-logic HORN)
   (declare-fun Inv (Int) Bool)
   (assert (forall ((x Int)) (=> (= x 0) (Inv x))))
   (assert (forall ((x Int)) (=> (and (Inv x) (< x 10)) (Inv (+ x 1)))))
   (assert (forall ((x Int)) (=> (and (Inv x) (> x 10)) false)))
   (check-sat)

Run with ``./build/release/src/helix -horn chc.smt2`` or ``-o chc.engine=spacer``.

Finite Fields (``QF_FF``)
^^^^^^^^^^^^^^^^^^^^^^^^^

.. code-block:: lisp

   (set-logic QF_FF)
   (set-option :produce-models true)
   (declare-const x (_ FiniteField 7))
   (assert (= (ff.add (ff.mul x x) (as ff1 (_ FiniteField 7))) (as ff0 (_ FiniteField 7))))
   (check-sat)

Special Relations (Orders & Transitive Closure)
^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

.. code-block:: lisp

   (set-logic ALL)
   (set-option :produce-models true)
   (declare-sort Node 0)
   (declare-fun edge (Node Node) Bool)
   (declare-const a Node)
   (declare-const b Node)
   (declare-const c Node)
   (assert ((_ tree-order 0) a b))
   (assert ((_ tree-order 0) a c))
   (assert (not ((_ tree-order 0) b c)))
   (assert (not ((_ tree-order 0) c b)))
   (assert ((_ transitive-closure edge) a c))
   (assert (not (edge a c)))
   (check-sat)
   (get-value (((_ tree-order 0) a b) ((_ transitive-closure edge) a c)))

SyGuS Synthesis
^^^^^^^^^^^^^^^

.. code-block:: lisp

   (set-logic LIA)
   (synth-fun max2 ((x Int) (y Int)) Int)
   (declare-var x Int)
   (declare-var y Int)
   (constraint (>= (max2 x y) x))
   (constraint (>= (max2 x y) y))
   (constraint (or (= (max2 x y) x) (= (max2 x y) y)))
   (check-synth)

Run with ``./build/release/src/helix -sygus --check-synth-sol synth.sl``.

Abduction & ``find-synth``
^^^^^^^^^^^^^^^^^^^^^^^^^^

.. code-block:: lisp

   (set-logic QF_LIA)
   (set-option :produce-abducts true)
   (declare-const x Int)
   (assert (>= x 0))
   (get-abduct A (>= x 5))

TPTP (CNF / FOF / TFF / TF1)
^^^^^^^^^^^^^^^^^^^^^^^^^^^^

.. code-block:: bash

   ./build/release/src/helix --tptp-print-proof problem.p
   ./build/release/src/helix --tptp-print-model sat_problem.p

Craig Interpolation & Proofs
^^^^^^^^^^^^^^^^^^^^^^^^^^^^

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

Verify proofs using ``helix_proofcheck``:

.. code-block:: bash

   ./build/release/src/helix_proofcheck --resolute --no-oracle problem.smt2
   ./build/release/src/helix_proofcheck --alethe problem.smt2
   ./build/release/src/helix_proofcheck --lrat bv_unsat.smt2

API Examples
------------

* **C++ API**: :doc:`C++ API </api/cpp>` and ``tests/api/test_cpp_api.cpp``
* **C API**: :doc:`C API </api/c>` and ``tests/api/test_c_api.c``
* **Python API**: :doc:`Python API </api/python>` and ``tests/api/test_python_api_*.py``
