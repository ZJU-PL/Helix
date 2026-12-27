Quantifiers, Exists-Forall & QSAT
=================================

Helix combines several specialized quantifier-reasoning engines depending on the logic and problem shape.

Core CDCL(T) Quantifier Engine (``src/theory/quant/``)
------------------------------------------------------

Used for general quantified formulas (``AUFLIA``, ``AUFLIRA``, ``UF``, ``DT``, etc.):

* Conflict-driven hash-consed **DAWG + bytecode E-matching** (``EMatching``).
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
