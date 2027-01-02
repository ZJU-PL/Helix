Bit-Vectors
===========

Helix includes an independent, high-performance bit-vector stack (``src/theory/bv/``), architecturally inspired by `Bitwuzla <https://github.com/bitwuzla/bitwuzla>`_. It handles ``BV``, ``QF_BV``, ``QF_ABV``, ``QF_UFBV``, ``QF_AUFBV``, and ``UFBV`` (for non-Resolute-proof / non-interpolant queries), including models, assignments, unsat cores, and unsat assumptions.

Components
----------

* ``fast_bv.hpp``: Zero-heap-allocation 64-bit inline bit-vector representation with transparent GMP fallback for widths > 64.
* ``bv_rewriter*.cpp`` & ``bv_preproc.{hpp,cpp}``: Modular DAG-preserving BV/Core/Array rewriting (``core``, ``arith``, ``bitops``), native SMT-LIB 2.6 overflow predicates, ``flatten_and``, embedded constraints, and propositional-skeleton preprocessing.
* ``bv_theory*.cpp``: Modular solver driver split across ``bv_theory.cpp``, ``bv_theory_encode.cpp``, ``bv_theory_refine.cpp``, and ``bv_theory_model.cpp`` (sharing extensional value equality & finite-domain enumeration via ``src/logic/model_value_utils.{hpp,cpp}``).
* ``aig.{hpp,cpp}`` & ``bitblaster.{hpp,cpp}``: Compact linear-probing AIG unique table, incremental ``LevelMode`` Tseitin CNF encoder, barrel shifters, shared restoring division circuits, and native overflow circuits.
* ``bv_fun_solver.{hpp,cpp}`` & ``bv_array_solver.{hpp,cpp}``: Modular lemmas-on-demand UF and Array refinement with zero-string-alloc ``BvValKey`` hashing, store-chain jumping, and canonical lemma deduplication.
* ``bv_sls.{hpp,cpp}``: Verified propagation-based stochastic local search for pure ``QF_BV``.
* ``bv_inverter.{hpp,cpp}`` & ``bv_quant.{hpp,cpp}``: Full BV invertibility rules, generalized DER + exact bijective inverse elimination, connected-component miniscoping, functional Skolemization, ``@bqsk_*`` Skolem term reuse, UF macro templates, and recursive nested MBQI.

Supported SMT-LIB 2.6 Bit-Vector Operators
------------------------------------------

* Core & slicing: ``concat``, ``extract``, ``repeat``, ``zero_extend``, ``sign_extend``, ``rotate_left``, ``rotate_right``
* Bitwise: ``bvnot``, ``bvand``, ``bvor``, ``bvnand``, ``bvnor``, ``bvxor``, ``bvxnor``, ``bvcomp``
* Arithmetic: ``bvneg``, ``bvadd``, ``bvsub``, ``bvmul``, ``bvudiv``, ``bvurem``, ``bvsdiv``, ``bvsrem``, ``bvsmod``
* Shifts: ``bvshl``, ``bvlshr``, ``bvashr``
* Comparisons: ``bvult``, ``bvule``, ``bvugt``, ``bvuge``, ``bvslt``, ``bvsle``, ``bvsgt``, ``bvsge``
* Overflow predicates (SMT-LIB 2.6): ``bvnego``, ``bvuaddo``, ``bvsaddo``, ``bvumulo``, ``bvsmulo``, ``bvusubo``, ``bvssubo``, ``bvsdivo``
* BV–Int conversions: ``ubv_to_int``, ``sbv_to_int``, ``int_to_bv``, ``nat2bv``, ``bv2nat``

Pluggable SAT Backends (``src/sat/``)
-------------------------------------

Select the SAT backend at runtime via ``:sat-solver``:

.. list-table::
   :header-rows: 1

   * - Value
     - Backend
     - Notes
   * - ``auto`` (default)
     - Best compiled backend
     - Defaults to CaDiCaL when available
   * - ``cadical``
     - `CaDiCaL <https://github.com/arminbiere/cadical>`_ ≥ 3.0
     - Required for ``QF_BV`` :doc:`LRAT proofs </proofs/lrat>`
   * - ``kissat``
     - `Kissat <https://github.com/arminbiere/kissat>`_
     - Optional; auto-detected at configure time
   * - ``cms`` / ``cryptominisat``
     - `CryptoMiniSat <https://github.com/msoos/cryptominisat>`_
     - Optional; auto-detected at configure time

Tune SAT heuristics with ``:sat-profile`` (``default``, ``sat``, ``unsat``).

Preprocessing option ``:pp-elim-bvudiv`` (default ``false``) optionally eliminates ``bvudiv`` during preprocessing.
