Special Relations
=================

Helix implements a Z3-compatible **Special Relations** theory plugin inside the core CDCL(T) engine (``src/theory/specrels/special_relations_theory.{hpp,cpp}``), supporting four built-in order relation families and irreflexive transitive closure over arbitrary sorts.

No Special Sort Declarations Required
-------------------------------------

Special relations are **sort-polymorphic binary predicates** of signature ``(S, S) -> Bool``. They can be applied directly to terms of any existing sort—uninterpreted sorts (``declare-sort``), ``Int``, ``Real``, ``Bool``, ``BitVec``, ``String``, algebraic ``Datatype``, or ``Array``—without declaring a special domain sort. Use ``(set-logic ALL)`` (or omit ``set-logic``, which defaults to ``ALL``).

Supported Relations & SMT-LIB 2 Syntax
--------------------------------------

.. list-table::
   :header-rows: 1

   * - SMT-LIB 2 Syntax
     - Semantics
     - Key Axioms
   * - ``(_ partial-order k)``
     - Partial order (index ``k``)
     - Reflexive, transitive, antisymmetric (:math:`R(x,y) \land R(y,x) \Rightarrow x = y`)
   * - ``(_ linear-order k)``
     - Linear (total) order
     - Partial order + totality (:math:`R(x,y) \lor R(y,x)`)
   * - ``(_ piecewise-linear-order k)``
     - Piecewise-linear order
     - Disjoint union of linear orders (elements in the same undirected component are totally ordered; separate components may be incomparable)
   * - ``(_ tree-order k)``
     - Tree / forest order
     - Partial order + linearly ordered predecessor chains (:math:`R(x,z) \land R(y,z) \Rightarrow R(x,y) \lor R(y,x)`)
   * - ``(_ transitive-closure R)``
     - Irreflexive transitive closure :math:`R^+`
     - Non-empty finite paths over any binary predicate ``R : (S, S) -> Bool`` (uninterpreted ``declare-fun``, ``define-fun``, or another special relation)

* Distinct integer indices ``k = 0, 1, ...`` denote independent relations on the same sort.
* Unindexed shorthands (``partial-order``, ``linear-order``, ``piecewise-linear-order``, ``tree-order``) are also accepted.
* Nested qualified base relations are supported for transitive closure, e.g. ``((_ transitive-closure ((_ tree-order 0) (S S) Bool)) a c)``.

Decision Procedure & Soundness Features
---------------------------------------

* **Congruence-Closure Quotient Graphs**: Runs iterative Tarjan SCC negative-cycle detection and antisymmetry equality propagation into ``CClosure`` and arithmetic/theory solvers (e.g. ``PO(x, y) /\ PO(y, x) /\ y = x + 1`` is ``unsat``).
* **Sound Piecewise-Linear Explanations**: Uses shortest undirected-path BFS within connected components so ``piecewise-linear-order`` conflicts never over-strengthen into ``linear-order`` across backtracking.
* **Three-Stage Tree-Order Solving**: Combines fixpoint predecessor deduction, SCC antisymmetry merging, and post-order Euler-interval forest construction with opposite-polarity choice-axiom splitting ``R(v1, v2) \/ R(v2, v1)``.
* **Shortest-Path Transitive Closure**: Enforces :math:`R \Rightarrow R^+`, equivalence :math:`TC(f) \Leftrightarrow f` when :math:`f` is already transitive, contrapositive :math:`\neg TC(f)(u,v) \Rightarrow \neg f(u,v)`, non-empty path negative consistency, and lazy ``@specrel.next`` witness unfolding with acyclicity disequalities. For pure uninterpreted ``R``, models fix ``R``'s default value to ``false`` (finite table semantics) and verify concrete finite paths; for negative ``TC`` over infinite ``define-fun`` base relations, Helix conservatively returns ``unknown`` unless a concrete refutation is found.
* **Interpreted-Domain Strict-Separation Disequalities**: For every negated order atom ``(not R(a, b))`` over interpreted domains (``Bool``, ``Int``, ``Real``, ``BitVec``, ``Datatype``, ``String``, ``Array``, ``FiniteField``), propagates ``u != v`` for all :math:`(u, v) \in \mathrm{Reach}(a) \times \mathrm{Pre}(b)`, deciding finite-domain cardinality bounds (such as 3-chains over ``Bool`` or ``(_ BitVec 1)``) and ensuring collision-free models.
* **Model Construction & Validation**: Full ``get-value``, ``--check-models`` (``:model-check-mode true``), and snapshot/translated C/C++/Python ``model.eval(...)`` support.

Examples
--------

SMT-LIB 2
^^^^^^^^^

.. code-block:: lisp

   (set-logic ALL)
   (set-option :produce-models true)
   (declare-sort Node 0)
   (declare-fun edge (Node Node) Bool)
   (declare-const a Node)
   (declare-const b Node)
   (declare-const c Node)

   ; Tree-order branching is satisfiable; inverted diamond is unsat
   (assert ((_ tree-order 0) a b))
   (assert ((_ tree-order 0) a c))
   (assert (not ((_ tree-order 0) b c)))
   (assert (not ((_ tree-order 0) c b)))

   ; Multi-step reachability without direct edge or cycle
   (assert ((_ transitive-closure edge) a c))
   (assert (not (edge a c)))
   (assert (not ((_ transitive-closure edge) c a)))
   (check-sat)
   (get-value (((_ tree-order 0) a b) ((_ transitive-closure edge) a c)))

C++ API
^^^^^^^

.. code-block:: cpp

   helix::context c;
   helix::sort S = c.uninterpreted_sort("Node");
   helix::expr a = c.constant("a", S), b = c.constant("b", S);
   helix::func_decl po = helix::partial_order(S, 0);
   helix::func_decl R = c.function("edge", S, S, c.bool_sort());
   helix::func_decl tcR = helix::transitive_closure(R); // or R.transitive_closure()

   helix::solver s(c, "ALL");
   s.add(po(a, b) && tcR(a, b) && !R(a, b));
   assert(s.check() == helix::sat);
   helix::model m = s.get_model();
   assert(m.eval(tcR(a, b), true).is_true());

Python API
^^^^^^^^^^

.. code-block:: python

   import helix as hx

   S = hx.DeclareSort("Node")
   a, b, c = hx.Consts("a b c", S)
   po = hx.PartialOrder(S, 0)       # also LinearOrder, PiecewiseLinearOrder, TreeOrder
   R = hx.Function("edge", S, S, hx.BoolSort())
   tcR = hx.TransitiveClosure(R)

   s = hx.Solver()
   s.add(po(a, b), tcR(b, c), hx.Not(R(b, c)))
   assert s.check() == hx.sat
   m = s.model()
   assert hx.is_true(m.eval(tcR(b, c), True))

Supported Commands & Limitations
--------------------------------

* Fully supports incremental ``push``/``pop``, ``check-sat-assuming``, ``get-unsat-core``, ``get-unsat-assumptions``, ``get-value``, ``:model-check-mode true``, and ``--use-portfolio`` (automatically selects single-stage Core CDCL(T)).
* Proof generation (``:produce-proofs``) and Craig interpolation (``:produce-interpolants``) are not currently supported for formulas containing special relations.
