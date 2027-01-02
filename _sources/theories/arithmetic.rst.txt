Arithmetic & MCSAT
==================

Helix provides three complementary arithmetic solvers covering linear, difference, and nonlinear real/integer arithmetic.

1. Linear Arithmetic (``LIA``, ``LRA``, ``LIRA``)
-------------------------------------------------

Implemented in ``src/theory/linar/`` inside the core CDCL(T) engine:

* Dual simplex with ``SOIPivoter`` (Sum of Infeasibilities pivoting).
* Arbitrary-precision rational/integer arithmetic backed by **GMP**.
* Diophantine / GCD reasoning (controlled by ``:la-diophantine``, default ``true``).
* Optional transitive bound propagation (``:la-transitive-prop``, default ``false``).
* Full support for ``div``, ``mod``, ``abs``, ``to_real``, ``to_int``, ``is_int``, and ``divisible``.
* Supports proofs (Resolute/Alethe with exact ``:farkas``, ``:poly*``, ``:divisible-lcm``, ``:to_int-*``, ``:div-*``, ``:mod-def``) and Craig interpolation.

2. Difference Logic Fast Path (``IDL``, ``RDL``)
------------------------------------------------

Implemented in ``src/theory/difflogic/diff_logic_theory.{hpp,cpp}``:

* Enabled automatically for difference-logic formulas when ``:diff-logic-fast`` is ``true`` (default).
* Uses an incremental Floyd-Warshall CDCL(T) difference-constraint engine with native white-box ``get-consequences`` backbone extraction and search-hint support before falling back to general simplex when needed.

3. Nonlinear Arithmetic (``NIA``, ``NRA``, ``NIRA``)
----------------------------------------------------

Helix has **two** nonlinear arithmetic engines:

LibPoly-Backed MCSAT Engine (default when LibPoly is enabled)
^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

Located in ``src/mcsat/`` (``namespace helix::mcsat``), inspired by Yices 2's MCSAT framework and powered by **LibPoly**. Used by default for non-proof/non-interpolant ``QF_NRA``, ``QF_NIA``, ``QF_NIRA``, and pure nonlinear arithmetic under ``ALL``.

Key components:

* ``mcsat_types`` & ``mcsat_term_table``: hash-consed signed-``TermId`` term manager (``POLY_EQ0``, ``POLY_GE0``, ``ROOT_ATOM``, ``OR``, ``BOOL_EQ``, ``BOOL_ITE``, ``ARITH_ITE``) with primitive integer polynomials, Int GCD/modular UNSAT checks, and RAII algebraic values over LibPoly.
* ``variable_db``, ``trail``, ``var_queue``, ``watch_list_manager``: unified Boolean + Arithmetic trail, VSIDS variable heap, two-tier target/best/model value caching, and 2-watched-variable constraint tracking.
* ``conflict`` & ``mcsat_solver``: semantic conflict analysis, propagation resolution + substitution, ``[backjump-learn]`` / ``[backjump-decide]``, Luby restarts, incremental ``push``/``pop``, and assumption solving (``unsat_assumption_indices``).
* ``bool_plugin`` & ``ite_plugin``: 2-watched-literal Tseitin CNF BCP plugin with blocking literals plus arithmetic ITE definition lemmas.
* ``na_feasible_set_db`` & ``na_plugin``: LibPoly-backed feasibility sets, QuickXplain minimal infeasible cores, interval bound learning, Brown variable ordering, Simplex model patching, single-cell CAD projection (reductum, square-free factorization, PSC / optional MGCD, root isolation, Thom derivative simplification), and ``QF_NIA`` floor/ceil integer branching.
* ``eq_graph``, ``weak_eq_graph``, ``uf_plugin``, ``l2o``: equality/UF support and learning-to-order heuristics.
* ``preprocessor`` & ``helix_mcsat_bridge``: unconstrained simplification, scoped definitional equality elimination with exact algebraic model reconstruction, ``--check-models`` verification, and ``(root-obj ...)`` formatting for irrational algebraic values.

Relevant options:

* ``:mcsat`` = ``auto`` (default) | ``on`` | ``off``
* ``:mcsat-na-mgcd`` (default ``false``)
* ``:mcsat-na-nlsat`` (default ``false``)
* ``:mcsat-na-bound`` (default ``false``), ``:mcsat-na-bound-min`` (``-1``), ``:mcsat-na-bound-max`` (``-1``)
* ``:mcsat-l2o`` (default ``false``)
* ``:mcsat-partial-restart`` (default ``true``)

Core Incremental-Linearization Engine
^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

Inside ``src/theory/nl/`` (``nonlinear_solve.{hpp,cpp}``, ``nl_icp.{hpp,cpp}``, ``nia_bv_approx.{hpp,cpp}``): Sturm root isolation, Rational Root Theorem, modular UNSAT checks, hyperbolic factoring, Candidate ICP, and ``QF_NIA`` BV under-approximation. Used when ``:mcsat off``, when LibPoly is disabled at build time, or when proofs/interpolants are requested.
