Theories, Engines & Frontends Overview
======================================

Helix supports quantifier-free and quantified combinations of the SMT-LIB 2.6 theories listed below, plus SyGuS-IF 2.1 synthesis/abduction, TPTP (CNF/FOF/TFF/TF1), Constrained Horn Clauses (``HORN``), Craig interpolation, and Optimization Modulo Theories.

Logic Parsing & Feature Flags
-----------------------------

Supported logic names are parsed in ``src/logic/logics.cpp``:

* Special logics: ``CORE``, ``ALL``, ``HORN``
* Optional prefix: ``QF_`` (quantifier-free)
* Theory feature letters (combinable in standard SMT-LIB order): ``A`` (Arrays, or standalone ``AX``), ``UF``, ``BV``, ``FP``, ``DT``, ``S`` (Strings), ``FF`` (Finite Fields)
* Arithmetic suffix: ``LIA``, ``LRA``, ``LIRA``, ``NIA``, ``NRA``, ``NIRA``, ``IDL``, ``RDL``

Examples: ``QF_UF``, ``QF_LIA``, ``QF_LRA``, ``QF_LIRA``, ``QF_IDL``, ``QF_RDL``, ``QF_NIA``, ``QF_NRA``, ``QF_NIRA``, ``QF_AX``, ``QF_BV``, ``QF_ABV``, ``QF_UFBV``, ``QF_AUFBV``, ``UFBV``, ``QF_FP``, ``QF_BVFP``, ``QF_S``, ``QF_SLIA``, ``QF_SNIA``, ``QF_DT``, ``QF_FF``, ``AUFLIA``, ``AUFLIRA``, ``UFDT``, ``UFDTLIA``, ``HORN``, ``ALL``.

When ``:strict-logic-check`` is ``true`` (default), sorts and declarations outside the declared logic are rejected.

Engine Dispatch Overview
------------------------

.. list-table::
   :header-rows: 1

   * - Theory / Extension
     - Primary Engine
     - Documentation
   * - ``LIA``, ``LRA``, ``LIRA``, ``IDL``, ``RDL``
     - Core CDCL(T) (``LinArSolve``, ``DiffLogicTheory`` fast path)
     - :doc:`Arithmetic & MCSAT </theories/arithmetic>`
   * - ``NIA``, ``NRA``, ``NIRA``
     - LibPoly-backed MCSAT (``src/mcsat/``) + ``src/theory/nl/`` fallback
     - :doc:`Arithmetic & MCSAT </theories/arithmetic>`
   * - ``BV``, ``QF_BV``, ``QF_ABV``, ``QF_UFBV``, ``QF_AUFBV``, ``UFBV``
     - Standalone AIG/bit-blasting stack (``src/theory/bv/``) + CaDiCaL/Kissat/CMS
     - :doc:`Bit-Vectors </theories/bitvectors>`
   * - ``FP``, ``BVFP``, ``FPLRA``, etc.
     - SymFPU word-blasting (``src/theory/fp/``) + optional MPFR concrete evaluation
     - :doc:`Floating-Point </theories/floatingpoint>`
   * - ``S``, ``SLIA``, ``SNIA``
     - Native CDCL(T) ``StringTheory`` (``src/theory/strings/``)
     - :doc:`Strings & Regular Languages </theories/strings>`
   * - ``UF``, ``AX``, ``DT``, ``FF``
     - Congruence closure, weak equivalence paths, datatypes, MCSAT ``FfPlugin`` (``QF_FF``)
     - :doc:`UF, Arrays, Datatypes & Finite Fields </theories/arrays-uf-datatypes>`
   * - Special Relations (``PO``, ``LO``, ``PLO``, ``TO``, ``TC``)
     - Native CDCL(T) ``SpecialRelationsTheory`` (``src/theory/specrels/``)
     - :doc:`Special Relations </theories/special-relations>`
   * - Quantifiers, ``EF``, ``QSAT``, FO ATP
     - DAWG E-matching, ``CegqiEngine``, ``SygusInstEngine``, MBQI/CEGAR, ``EfSolver``, ``QsatSolver``, ``BvQuant``, ``FoSolver``, ``InductSolver``, ``FmbSolver``
     - :doc:`Quantifiers, EF, QSAT & FO Engines </theories/quantifiers>`
   * - SyGuS, Abduction & ``find-synth``
     - ``SygusSolver``, ``SygusAbductSolver``, ``FindSynthSolver``, ``SygusInferenceSolver`` (``src/sygus/``)
     - :doc:`SyGuS & Abduction </theories/sygus>`
   * - TPTP (CNF / FOF / TFF / TF1)
     - ``TptpDriver`` with ``Tf1Monomorphizer`` and SZS/TSTP output (``src/tptp/``)
     - :doc:`TPTP Frontend </theories/tptp>`
   * - Craig Interpolation
     - Proof-level sequence & tree interpolation (``src/interpolate/``)
     - :doc:`Craig Interpolation </theories/interpolation>`
   * - MaxSMT & OMT
     - ``OptContext`` (``MaxSmt``, ``OptSmt``, ``WCNF``/``OPB``/``LP``)
     - :doc:`Optimization </theories/optimization>`
   * - Constrained Horn Clauses
     - ``ChcSolver`` portfolio (``Spacer``, ``CEGAR``, ``SymEx``, ``k-Ind``, ``TPA``, ``Bit-IC3``, ``QuIC3``)
     - :doc:`Constrained Horn Clauses </theories/chc>`

.. toctree::
   :hidden:

   arithmetic
   bitvectors
   floatingpoint
   strings
   arrays-uf-datatypes
   special-relations
   quantifiers
   sygus
   tptp
   interpolation
   optimization
   chc