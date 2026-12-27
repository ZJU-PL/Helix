UF, Arrays, Datatypes & Finite Fields
=====================================

These theories are handled primarily by the core CDCL(T) congruence-closure subsystem (``src/theory/cclosure/``), with modular refinement solvers also provided in the standalone BV stack for ``QF_ABV``/``QF_UFBV``/``QF_AUFBV``.

Uninterpreted Functions (``UF``)
--------------------------------

* Incremental congruence closure with affine offset classes (``:offset-equalities``, default ``true``).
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

* Recognizes ``(_ FiniteField p)`` sorts and operators ``ff.add``, ``ff.mul``, ``ff.neg``, ``ff.sub``, ``ff.bitsum`` (see ``src/logic/smtlib_constants.hpp`` and ``src/logic/logics.cpp``).
* Integrated with logic parsing (``QF_FF``, ``FF``, and combinations under ``ALL``).
