Proof Format: Alethe
====================

Helix can export its native Resolute (``ProofMode::FULL``) proof DAGs into the standard `Alethe proof format <https://verit.gitlabpages.uliege.be/alethe/specification.pdf>`_, designed for compatibility with external proof checkers such as:

* `Carcara <https://github.com/ufmg-smite/carcara>`_ (fast Rust checker & elaborator)
* `lean-smt <https://github.com/ufmg-smite/lean-smt>`_ (Lean 4 proof replay)
* Isabelle/HOL and SMTCoq conventions

Implementation lives in ``src/proof/alethe_proof.{hpp,cpp}`` (split into ``alethe_proof_core.cpp``, ``alethe_proof_deriv.cpp``, ``alethe_proof_bridges.cpp``, and ``alethe_proof_check.cpp``).

Generating & Checking Alethe Proofs
-----------------------------------

Via the ``helix`` CLI:

.. code-block:: lisp

   (set-option :produce-proofs true)
   (set-option :proof-format alethe)

Or on the command line:

.. code-block:: bash

   ./build/release/src/helix -q -o produce-proofs=true -o proof-format=alethe input.smt2

Verify with Helix's built-in independent Alethe parser and checker:

.. code-block:: bash

   ./build/release/src/helix_proofcheck --alethe input.smt2
   # Reject any :rule hole steps:
   ./build/release/src/helix_proofcheck --alethe --no-oracle input.smt2

Statistics reported in ``; alethe-ok``:

* ``steps`` — total ``assume`` + ``step`` commands
* ``assume`` — assumption steps referencing input assertions/assumptions
* ``res`` — propositional resolution steps
* ``rules`` — non-hole, non-resolution verified rule steps
* ``hole`` — unelaborated ``:rule hole`` steps (must be ``0`` when ``--no-oracle`` is passed)

API Access
----------

* ``AletheProof::export_from_resolute(theory, resolute_proof, &stats, &ctx)``
* ``AletheProof::check(alethe_text, err, &stats, allow_hole)``
* Through the Z3-style APIs: set ``proof=true`` and ``proof-format=alethe``, then call ``s.proof_string()``.

Current Scope
-------------

See :doc:`Proof Milestones </proof_milestones>` for current hole-free Alethe progress and external Carcara / Lean / Isabelle verification goals.
