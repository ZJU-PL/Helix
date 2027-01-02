UF, Arrays, Datatypes & Finite Fields
=====================================

These theories are handled primarily by the core CDCL(T) congruence-closure subsystem (``src/theory/cclosure/``), with modular refinement solvers also provided in the standalone BV stack for ``QF_ABV``/``QF_UFBV``/``QF_AUFBV``.

Uninterpreted Functions (``UF``)
--------------------------------

* Incremental congruence closure with POD arenas, incremental ``FlatSigTable`` backtracking, ``DistinctGroup``, lazy explanation, and affine offset classes (``:offset-equalities``, default ``true``).
* Lazy two-level trigger network (``cc_triggers``) for E-matching integration.
* Symmetry-breaking clauses for uninterpreted sorts (``:symmetry-breaking``, default ``true``).
* Full proof support (``:refl``, ``:symm``, ``:trans``, ``:cong``, ``:distinct+``, ``:distinct-``) and Craig interpolation (``cc_interpolator``, ``eq_interpolator``).
* Supports ``find-implied-equality`` queries in SMT-LIB 2.

Arrays (``AX``, ``ABV``, ``AUFLIA``, ...)
-----------------------------------------

* Extensional array theory (``select``, ``store``, constant arrays ``((as const (Array I E)) v)``).
* Weak-equivalence-path decision procedure (``array_theory``, ``weak_congruence_path``) inside ``src/theory/cclosure/``.
* Corresponding proof rules: ``:selectstore1``, ``:selectstore2``, ``:extdiff``, ``:const``, ``:const-weakeq``, ``:read-over-weakeq``, ``:read-const-weakeq``, ``:weakeq-ext``.
* Dedicated ``array_interpolator`` for Craig interpolation across arrays.
* For ``QF_ABV`` / ``QF_AUFBV``, ``BvArraySolver`` provides modular lemmas-on-demand refinement with store-chain jumping and canonical deduplication.

Algebraic Datatypes (``DT``)
----------------------------

* Supports ``declare-datatype``, ``declare-datatypes`` (including mutually recursive datatypes), testers (``is``), constructors, selectors, and ``match`` expressions.
* Also provides tuple and enumeration sort helpers in the C, C++, and Python APIs.
* Implemented in ``datatype_theory`` with proof rules (``:dt-project``, ``:dt-cons``, ``:dt-test+``, ``:dt-test-``, ``:dt-exhaust``, ``:dt-acyclic``, ``:dt-match``) and Craig interpolation (``datatype_interpolator``).

Finite Fields (``FF``)
----------------------

* Supports ``(_ FiniteField p)`` sorts and operators ``ff.add``, ``ff.mul``, ``ff.neg``, ``ff.sub``, ``ff.bitsum`` (see ``src/logic/smtlib_constants.hpp`` and ``src/logic/logics.cpp``).
* Solved by the MCSAT ``FfPlugin`` (``src/mcsat/ff_plugin.{hpp,cpp}``, ``ff_poly.{hpp,cpp}``, ``ff_feasible_set_db.{hpp,cpp}``) supporting arbitrary prime fields (including multiple distinct prime moduli and UF/Array/ITE combinations), Cantor-Zassenhaus root finding (small-prime fast path + arbitrary-precision GMP primes), discrete feasible sets with QuickXplain core minimization, RegSer/Euclidean conflict explanation, and full GC integration.
* Full C, C++, and Python API support (``Helix_mk_finite_field_sort`` / ``ff_sort`` / ``FiniteFieldSort``, ``FFNeg`` / ``FFAdd`` / ``FFSub`` / ``FFMul`` / ``FFBitsum``).
