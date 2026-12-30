Optimization (MaxSMT & OMT)
===========================

Helix includes an Optimization Modulo Theories engine (``src/opt/``, ``namespace helix::opt``) supporting weighted MaxSMT, arithmetic optimization (``maximize`` / ``minimize``), multi-objective priorities (``lex``, ``box``, ``pareto``), and dedicated CLI parsers for **WCNF**, **OPB**, and **CPLEX LP**.

Supported Input Formats
-----------------------

.. list-table::
   :header-rows: 1

   * - Format
     - CLI Flag
     - Description
   * - SMT-LIB 2 extensions
     - ``-smt2`` (default)
     - ``assert-soft``, ``maximize``, ``minimize``, ``get-objectives``
   * - MaxSAT WCNF
     - ``-wcnf``
     - Weighted CNF MaxSAT benchmarks
   * - Pseudo-Boolean OPB
     - ``-opb``
     - Pseudo-Boolean optimization benchmarks
   * - CPLEX LP
     - ``-lp``
     - Linear programming optimization benchmarks

Architecture (``src/opt/``)
---------------------------

* ``opt_context.{hpp,cpp}``: Manages hard constraints, tracked assertions (unsat cores), soft-constraint groups by ID, objectives, incremental ``push``/``pop``, ``on_model`` callbacks, and ``lex``/``box``/``pareto`` dispatch.
* ``maxsmt.{hpp,cpp}`` & ``sat_maxsat.{hpp,cpp}``: Core-guided and linear MaxSAT/MaxSMT engines (``maxres``, ``rc2``, ``linear``, ``maxresw``, ``pd-maxres``, ``maxres-bin``, ``rc2bin``), core rotation, MaxLex, optional SLS/LNS, and fast pure-SAT MaxSAT path.
* ``optsmt.{hpp,cpp}``: Linear/arithmetic optimization (``basic``, ``symba``), bisection rounding, and unbounded-objective handling.
* ``lp_relaxation.{hpp,cpp}``: Optional LP relaxation bounds for MaxRes.
* ``opt_parse.{hpp,cpp}``: WCNF, OPB, and LP benchmark parsers.

SMT-LIB 2 Example
-----------------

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

Weighted soft constraints:

.. code-block:: lisp

   (assert-soft (> x 5) :weight 3 :id cost)
   (assert-soft (> y 5) :weight 1 :id cost)

Key Options
-----------

See :doc:`Options Reference </options>` for all ``:opt.*`` options, including ``:opt.priority`` (``lex``, ``box``, ``pareto``), ``:opt.maxsat_engine``, ``:opt.optsmt_engine`` (``basic``, ``symba``), ``:opt.bv_box_engine`` (``basic``, ``bit_level``), ``:opt.bv_box_threads``, ``:opt.enable_lns``, ``:opt.enable_sls``, and ``:opt.incremental``.

APIs
----

Available through ``helix::optimize`` (C++), ``Helix_optimize_*`` (C), and ``hx.Optimize()`` (Python).
