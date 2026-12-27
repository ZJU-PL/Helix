Proof Format: LRAT (Bit-Vectors)
================================

For ``QF_BV`` queries solved via the standalone bit-vector stack with **CaDiCaL ≥ 3.0**, Helix supports ASCII **LRAT** proof extraction and exact RUP/RAT verification (``src/sat/lrat_proof.{hpp,cpp}``).

Usage
-----

.. code-block:: bash

   ./build/release/src/helix_proofcheck --lrat bv_unsat.smt2

Via options:

.. code-block:: bash

   ./build/release/src/helix -q -o produce-proofs=true -o proof-format=lrat -o sat-solver=cadical bv_unsat.smt2

.. important::

   LRAT checking currently requires ``QF_BV`` and the CaDiCaL SAT backend (``lrat=1, binary=0``). If another backend or logic is active, ``helix_proofcheck --lrat`` reports:
   ``(error "LRAT proof unavailable for this query (requires QF_BV + CaDiCaL)")``.

Verification Details
--------------------

``verify_lrat_indexed(...)`` verifies each step strictly against explicit clause IDs (supporting incremental SAT solving where derived clauses interleave with newly added original clauses):

1. Parses ASCII LRAT addition and deletion steps (``parse_lrat_text``).
2. Checks every derived clause by exact **RUP** (Reverse Unit Propagation) and **RAT** (Resolution Asymmetric Tautology) antecedent witnesses.
3. Confirms the proof concludes with either the empty clause (``empty=1``) or a clause consisting solely of negated assumptions (``assump=1``).

Statistics emitted by ``helix_proofcheck --lrat``:

* ``orig`` — number of traced original CNF clauses
* ``added`` — added LRAT clause steps
* ``del`` — deletion steps
* ``rat`` — RAT witness steps
* ``empty`` / ``assump`` — whether the empty clause or assumption conflict was concluded
