Quantifiers, Exists-Forall, QSAT & FO Engines
=============================================

Helix combines several specialized quantifier-reasoning and first-order ATP engines depending on the logic, options, and problem shape.

Core CDCL(T) Quantifier Engine (``src/theory/quant/``)
------------------------------------------------------

Used for general quantified formulas (``AUFLIA``, ``AUFLIRA``, ``UF``, ``DT``, etc.):

* Conflict-driven hash-consed **DAWG + bytecode E-matching** (``EMatching``).
* **UNSAT-only CEGQI** (``CegqiEngine`` in ``cegqi.{hpp,cpp}``): linear Int/Real virtual-term selection and MBP-style symbolic bound projection, model-guided witness scoring, and Bool/DT/BV boundary witnesses. Emits only proof-carrying universal instantiation lemmas and never certifies ``sat``.
* **SyGuS-based quantifier instantiation** (``SygusInstEngine`` in ``sygus_inst.{hpp,cpp}``): per-quantifier ground grammar synthesis, counterexample literal (``~ce_lit``) sound SAT termination, and model-guided instantiation across NIA, FP, BV, LIA, Arrays, Datatypes, Strings, and UF (controlled via ``:sygus-inst``, ``:sygus-inst-mode``, ``:sygus-inst-scope``, ``:sygus-inst-term-sel``).
* **Miniscoping** and **Global Subsumption** preprocessing.
* Multi-sort **MBQI / CEGAR**.
* Respects user-provided ``:pattern`` annotations.

Options
^^^^^^^

.. list-table::
   :header-rows: 1

   * - Option
     - Values
     - Default
     - Description
   * - ``:instantiation-method``
     - ``AUF_CONFLICT``, ``E_MATCHING_CONFLICT``, ``E_MATCHING_EAGER``, ``E_MATCHING_LAZY``
     - ``E_MATCHING_CONFLICT``
     - Trigger instantiation strategy
   * - ``:epr``
     - bool
     - ``false``
     - Effectively Propositional (EPR) mode
   * - ``:unknown-term-dawgs``
     - bool
     - ``true``
     - Cache unknown trigger terms in DAWGs
   * - ``:propagate-unknown-terms``
     - bool
     - ``false``
     - Propagate unknown terms during E-matching
   * - ``:propagate-unknown-aux``
     - bool
     - ``false``
     - Propagate auxiliary unknown terms
   * - ``:quant-rl-order``
     - bool
     - ``false``
     - RL-based quantifier ordering heuristic
   * - ``:quant-enum-inst``
     - bool
     - ``false``
     - Enumerative quantifier instantiation fallback
   * - ``:sygus-inst``
     - ``off``, ``auto``, ``on``, ``only``
     - ``auto``
     - SyGuS-driven quantifier instantiation (see :doc:`Options Reference </options>` for ``-mode``, ``-scope``, ``-term-sel``)
   * - ``:sygus-inference``
     - ``off``, ``try``, ``on``
     - ``off``
     - Function inference for quantified/UF problems

Standalone First-Order & Inductive Engines
------------------------------------------

All three standalone engines default to ``off`` for direct CLI calls and are automatically scheduled by ``--use-portfolio`` on quantified non-``HORN`` problems (when proofs/interpolants are not requested).

First-Order Superposition + AVATAR (``src/fo/``, ``--fo-sup``)
^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

* Saturation prover (``FoSolver``) with Discount age/weight loop, smart KBO literal selection, UR resolution, incremental ground congruence closure, LRS pruning, and CaDiCaL-backed **AVATAR-modulo-Helix** splitting.
* Linear arithmetic folding, Gaussian variable elimination (GVE), bounded inequality elimination (INE), subterm abstraction, and in-processing induction (``fo_inproc_induct.cpp``).
* Optional **SInE** premise filtering (``--fo-sine`` / ``:fo-sine``), sound pure-FO SAT on complete saturation, UNSAT core tracking, and **TSTP** proof tracing.
* Option: ``:fo-sup-mode`` = ``off`` | ``try`` | ``only``.

Structural, Functional & Integer Induction (``src/induct/``, ``--induct``)
^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

* Black-box induction engine (``InductSolver``, UNSAT-only) supporting ADT structural, functional recursion (well-foundedness verified), simultaneous-pair, and Int (upward/downward/bidirectional/strong/step-2) induction.
* Bounded ground **QuickCheck** lemma filtering and active-position/Skolem generalization.
* Mandatory final soundness check via isolated ``HelixSolver`` oracles, UNSAT core provenance, and **TSTP** proof-skeleton tracing.
* Option: ``:induct-mode`` = ``off`` | ``try`` | ``only``.

Finite Model Builder (``src/fmb/``, ``--fmb``)
^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

* SAT-only finite model finder (``FmbSolver``, inspired by Vampire FMB + Paradox) using clause flattening, SortInference, Claessen monotonicity, Paradox symmetry breaking, and UNSAT-core-guided multi-sorted domain search.
* Supports enum datatypes, small-width UFBV (≤ 4 bits), function-def elimination, and bound-monotonic collapsed search.
* Exhaustively verifies candidate models against all original assertions before returning ``sat`` and exports complete SMT-LIB 2 models.
* Option: ``:fmb-mode`` = ``off`` | ``try`` | ``only``.

Exists-Forall CEGAR Solver (``src/exists_forall/ef_solver.{hpp,cpp}``)
----------------------------------------------------------------------

Handles problems of the form ``∃X. (∧ conditions(X)) ∧ (∧ ∀Y_i. body_i(X, Y_i))`` using CEGAR with **Model-Based Projection (MBP)** generalization (``src/model/mbp/``). Falls back automatically to ``QuantifierTheory`` for nested alternating quantifiers or unsupported constructs.

* ``:ef-solver``: ``auto`` (default) | ``on`` | ``off``
* ``:ef-gen-mode``: ``auto`` (default) | ``subst`` | ``proj`` | ``proj-wide``

QSAT Solver (``src/exists_forall/qsat_solver.{hpp,cpp}``)
---------------------------------------------------------

Optional quantifier-alternation solver for quantified arithmetic:

* ``:qsat-solver``: ``off`` (default) | ``auto`` | ``on``

Bit-Vector Quantifiers (``src/theory/bv/bv_quant.{hpp,cpp}``)
-------------------------------------------------------------

For quantified bit-vector logics (``BV``, ``UFBV``, etc.), Helix's independent BV stack applies:

* Generalized destructive equality resolution (DER) + exact bijective inverse elimination (``bv_inverter``).
* Connected-component miniscoping.
* Functional Skolemization and ``@bqsk_*`` Skolem term reuse.
* UF macro template synthesis (mode / projection / affine offset).
* Recursive nested MBQI.