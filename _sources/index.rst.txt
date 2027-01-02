Helix Documentation
===================

**Helix** is a modern C++20 automatic theorem prover for Satisfiability Modulo
Theories (SMT) combining a full CDCL(T) engine, an independent Bit-Vector and
Floating-Point stack, an independent LibPoly-backed MCSAT engine for nonlinear
arithmetic and finite fields (``QF_FF``), a native Strings & Regular Languages
solver, a Syntax-Guided Synthesis (SyGuS-IF 2.1) & abduction engine, standalone
first-order ATP engines (Superposition + AVATAR, Finite Model Building, and
structural/functional/integer Induction), a TPTP (CNF/FOF/TFF/TF1) frontend, a
Constrained Horn Clause (CHC) engine, Optimization Modulo Theories (MaxSMT/OMT),
Craig interpolation, and checkable proofs (Resolute, Alethe, and LRAT).

This documentation provides guides and references for using Helix, structured
similarly to the `cvc5 documentation <https://cvc5.github.io/docs/latest/index.html>`_.


Table of Contents
^^^^^^^^^^^^^^^^^

.. toctree::
   :maxdepth: 2

   installation
   binary/binary
   api/api
   options
   proofs/proofs
   resource-limits
   statistics
   examples/examples
   theories/theories
   architecture
   proof_milestones
   references
   genindex
