Native Resolute Proofs
======================

Helix's native proof calculus is **Resolute** (implemented in ``src/proof/resolute_rules.{hpp,cpp}``, split into ``resolute_rules_prop.cpp``, ``resolute_rules_arith.cpp``, and ``resolute_rules_theory.cpp``), inspired by `SMTInterpol <https://github.com/ultimate-pa/smtinterpol>`_'s Resolute format.

Generating & Checking
---------------------

.. code-block:: bash

   ./build/release/src/helix -q -o produce-proofs=true -o proof-level=FULL input.smt2
   ./build/release/src/helix_proofcheck --resolute --no-oracle input.smt2

In strict mode (``--no-oracle``), ``ResoluteChecker``:

* Verifies provenance of every ``assume`` step against the input assertions and assumptions (and records auxiliary definitions such as ``@ite.*``, ``@to_int.*``, ``@div.*``).
* Rejects any ``:oracle`` step.
* Checks algebraic arithmetic axioms (``:farkas``, ``:poly+``, ``:poly*``, ``:divisible-lcm``, ``:to_int-*``, ``:div-*``, ``:mod-def``) with exact rational/integer arithmetic.
* Walks the DAG bottom-up iteratively (avoiding recursion depth limits on deep proofs).

Rule Categories
---------------

Exact rule names registered in ``src/proof/resolute_rules*.cpp``:

Structural Rules
^^^^^^^^^^^^^^^^

``assume``, ``res``, ``axiom``, ``:oracle``

Core Boolean, Equality & Quantifier Rules
^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

``:false-``, ``:true+``, ``:not+``, ``:not-``, ``:or+``, ``:or-``, ``:and+``, ``:and-``, ``:=>+``, ``:=>-``, ``:=+1``, ``:=+2``, ``:=-1``, ``:=-2``, ``:xor+``, ``:xor-``, ``:forall+``, ``:forall-``, ``:exists+``, ``:exists-``, ``:=+``, ``:=-``, ``:distinct+``, ``:distinct-``, ``:ite1``, ``:ite2``, ``:refl``, ``:symm``, ``:trans``, ``:cong``, ``:expand``, ``:del!``

Arithmetic Rules
^^^^^^^^^^^^^^^^

``:trichotomy``, ``:total``, ``:total-int``, ``:farkas``, ``:mulpos``, ``:to_int-high``, ``:to_int-low``, ``:/def``, ``:poly+``, ``:poly*``, ``:to_real-def``, ``:div-low``, ``:div-high``, ``:mod-def``, ``:divisible-lcm``

Array Rules (including Weak Equivalence)
^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

``:selectstore1``, ``:selectstore2``, ``:extdiff``, ``:const``, ``:const-weakeq``, ``:read-over-weakeq``, ``:read-const-weakeq``, ``:weakeq-ext``

Algebraic Datatype Rules
^^^^^^^^^^^^^^^^^^^^^^^^

``:dt-project``, ``:dt-cons``, ``:dt-test+``, ``:dt-test-``, ``:dt-exhaust``, ``:dt-acyclic``, ``:dt-match``

Bit-Vector / Int-BV Bridge Rules
^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

``:bvconst``, ``:bvliteral``, ``:int2ubv2int``, ``:int2sbv2int``, ``:ubv2int2bv``, ``:pow2const``, ``:pow2add``, ``:log2low``, ``:log2high``, ``:&flat``, ``:&shift``, ``:&split``, ``:&bound``, ``:&nonneg``

Proof Simplification
--------------------

``ProofSimplifier`` (``src/proof/proof_simplifier.{hpp,cpp}``) implements:

* **RecyclePivots** (``RPI``): eliminates redundant resolution pivots (including quantifier leaves).
* **LowerUnits** (``LU``): lifts unit clauses earlier in the DAG.
* **DAG CSE**: shares repeated sub-proofs.

Select a pipeline via ``:proof-transformation`` (``NONE``, ``LU``, ``RPI``, ``RPI_LU``, ``LU_RPI``).
