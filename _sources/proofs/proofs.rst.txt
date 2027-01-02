Proof Production & Verification
===============================

Helix produces independently checkable proofs for unsatisfiable queries in three formats, controlled by ``:produce-proofs`` and ``:proof-format``:

.. list-table::
   :header-rows: 1

   * - Format
     - Option
     - Best For
     - Checker
   * - :doc:`Resolute </proofs/resolute>`
     - ``:proof-format resolute`` (default)
     - Native SMTInterpol-style proofs for ``UF``, ``LIA``/``LRA``/``LIRA``, ``Array``, ``DataType``, and quantifiers
     - ``ResoluteChecker`` / ``helix_proofcheck --resolute``
   * - :doc:`Alethe </proofs/alethe>`
     - ``:proof-format alethe``
     - Interoperable proofs for Carcara, Lean 4 (``lean-smt``), Isabelle/HOL, SMTCoq
     - ``AletheProof::check`` / ``helix_proofcheck --alethe`` / external checkers
   * - :doc:`LRAT </proofs/lrat>`
     - ``:proof-format lrat``
     - Exact RUP/RAT bit-vector proofs for ``QF_BV`` with CaDiCaL
     - ``verify_lrat_indexed`` / ``helix_proofcheck --lrat``

Proof Modes & Simplification
----------------------------

.. list-table::
   :header-rows: 1

   * - Option
     - Values
     - Default
     - Notes
   * - ``:produce-proofs``
     - ``true`` / ``false``
     - ``false``
     - Enables proof recording and ``(get-proof)``
   * - ``:proof-check-mode``
     - ``true`` / ``false``
     - ``false``
     - Runs internal proof checking after ``unsat``
   * - ``:proof-format``
     - ``resolute``, ``alethe``, ``lrat``
     - ``resolute``
     - Selects proof representation
   * - ``:proof-level``
     - ``NONE``, ``CLAUSES``, ``FULL``, ``LOWLEVEL``
     - ``NONE``
     - Auto-selected if ``NONE``: ``FULL`` for ``alethe``, ``LOWLEVEL`` for ``resolute``/``lrat``, ``CLAUSES`` for interpolants
   * - ``:proof-transformation``
     - ``NONE``, ``LU``, ``RPI``, ``RPI_LU`` (``RPILU``), ``LU_RPI`` (``LURPI``)
     - ``NONE``
     - Runs ``ProofSimplifier`` (``RecyclePivots`` + LowerUnits + DAG CSE)

Standalone Proof Checker (``helix_proofcheck``)
-----------------------------------------------

Build target ``helix_proofcheck`` (``build/release/src/helix_proofcheck``) parses an ``.smt2`` problem, solves it with ``:produce-proofs true`` and ``:proof-check-mode true``, and runs the selected verifier:

.. code-block:: text

   USAGE: helix_proofcheck [--resolute] [--alethe] [--legacy] [--lrat] [--no-oracle] <input.smt2>

.. list-table::
   :header-rows: 1

   * - Flag
     - Description
   * - ``--resolute``
     - Verify native Resolute proof (``ProofMode::FULL``) via ``ResoluteChecker``
   * - ``--alethe``
     - Export Resolute proof to Alethe and verify via ``AletheProof::check``
   * - ``--legacy``
     - Lightweight structural check for legacy proof trees (``@res``, ``@lemma``, ``@asserted``)
   * - ``--lrat``
     - Verify CaDiCaL ASCII LRAT proof for ``QF_BV`` queries via ``verify_lrat_indexed``
   * - ``--no-oracle``
     - Strict mode: reject any ``:oracle`` (Resolute) or ``:rule hole`` (Alethe) steps

On success, ``helix_proofcheck`` prints a summary comment such as:

* ``; resolute-ok nodes=... assume=... res=... axioms=... oracle=...``
* ``; alethe-ok steps=... assume=... res=... rules=... hole=...``
* ``; lrat-ok orig=... added=... del=... rat=... empty=... assump=...``

On failure, it prints ``(error "...")`` to ``stderr`` and exits with status ``2``.

See also :doc:`Proof Milestones </proof_milestones>` for current coverage and roadmap.

.. toctree::
   :hidden:

   resolute
   alethe
   lrat
