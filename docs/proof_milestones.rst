Proof Milestones
================

Scope: proof generation and checking only. Reference points are Java SMTInterpol (native Resolute proofs) and cvc5 (Alethe / multi-backend proofs for external checkers).

Out of scope for now: NLA/FP/Strings/FF proofs, and known limitations in external checkers such as Carcara.

M0. Non-BV native Resolute parity with SMTInterpol (done)
---------------------------------------------------------

* Strict ``ResoluteChecker`` with asserted/assumption provenance checks.
* Iterative ``ProofTracker`` (no recursion depth cutoff), native ``:total-int`` + Farkas Gomory cuts, ``Trichotomy``, ``quant_cong``, ``dt-match``, negative-divisor ``mod``, ``assumptionPreproc``, duplicate-arg ``congruence`` dedup, integer min-slack clause bridging, and ``RecyclePivots`` ``quant`` leaf handling.

M1. Remaining non-BV native gaps
--------------------------------

* Produce proofs across incremental ``(push)``/``(pop)`` scopes.
* Remove remaining loose checks: ``:farkas`` without explicit multipliers, ``leaf_raw`` unit fallback in ``res``, and align ``proof_engine.cpp::check_farkas_lemma`` with ``ResoluteChecker``.
* Expand SMT-COMP 2025 benchmarks (``single_query`` with longer timeouts and ``incremental``) and add proof-checking fuzzing against cvc5/Z3.

M2. Hole-free non-BV Alethe export
----------------------------------

* Eliminate remaining Alethe holes across non-BV categories (primarily ``datatypes``, ``quant``, and non-NLA ``arith``, plus smaller gaps in ``uf_core``, ``arrays``, and ``backtrack``).
* Over time, thin out ``src/proof/alethe_proof*.cpp`` so more translation lives in the native proof producer instead of the exporter.

M3. External checking (Carcara, Lean/Isabelle)
----------------------------------------------

* Eliminate avoidable ``assume``/preprocessing mismatches when checking Alethe proofs against original ``.smt2`` problems in Carcara, and extend Carcara coverage to ``arrays``, ``datatypes``, and ``quant``.
* Replay Alethe proofs end-to-end without ``sorry`` or oracles in Lean 4 (``lean-smt``) or Isabelle on core non-BV logics (``QF_UF``, ``QF_AX``, ``QF_LIA``, ``QF_LRA``, ``QF_UFLIA``, ``QF_UFLRA``).
* Track external checker limitations separately from Helix bugs.

M4. Bit-vector proof backend (``QF_BV`` LRAT done; ``ABV``/``UFBV`` open)
---------------------------------------------------------------------------

* ``QF_BV`` runs on CaDiCaL bit-blasting with ASCII LRAT tracing and exact RUP/RAT verification (``helix_proofcheck --lrat``).
* Extending end-to-end checkable proof coverage to ``QF_ABV`` / ``QF_UFBV`` / ``QF_AUFBV`` remains open.

M5. Other theories (long-term)
------------------------------

* Add checkable rules for NLA (``QF_NIA``/``QF_NRA``), and for any future theories (Strings, FP) as they are enabled.

M6. Checker TCB, size, and CI
-----------------------------

* Keep an independent minimal checker path (analogous to SMTInterpol's ``MinimalProofChecker``).
* Manage proof size, DAG/``let`` sharing, and checking time/memory (avoid unbounded printing on shared DAGs).
* Gate CI on strict native Resolute checking, Alethe checking, and Carcara verification.

Summary
-------

.. list-table::
   :header-rows: 1

   * - Milestone
     - vs. SMTInterpol
     - vs. cvc5
     - Status
   * - M0 Native Resolute (non-BV/non-NLA)
     - On par
     - Strict on core fragments
     - Done
   * - M1 ``(pop)``, strictness, more testing
     - Closes last small gaps
     - Narrows robustness gap
     - Open
   * - M2 Non-BV Alethe hole elimination
     - Beyond main focus
     - Closes export gap
     - Open
   * - M3 Carcara original-input + Lean/Isabelle
     - Beyond main focus
     - Usability bar for ITPs
     - Open
   * - M4 BV via CaDiCaL / LRAT
     - Beyond main focus
     - ``QF_BV`` done; ``ABV``/``UFBV`` open
     - Partial
   * - M5 NLA / other theories
     - Beyond main focus
     - Long-tail theories
     - Planned
   * - M6 Minimal TCB, size, CI gates
     - On par
     - SMT-COMP maturity
     - Ongoing
