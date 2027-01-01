Strings & Regular Languages
===========================

Helix implements a native incremental CDCL(T) solver for SMT-LIB 2.6 ``String`` and ``RegLan`` (``src/theory/strings/``), covering ``QF_S``, ``QF_SLIA``, ``QF_SNIA``, and combinations under ``ALL``.

Architecture
------------

The ``StringTheory`` pipeline combines cvc5's stratified strategy with specialized refutation and word-equation sub-solvers:

* ``base_solver`` & ``core_solver``: Normal forms, word-equation splitting, unary projection, KMP/ground-folding, length reasoning, and model consistency.
* ``extf_solver`` & ``string_reductions``: Reductions for extended string functions (``str.replace_all``, ``str.indexof``, ``str.to_int``, ``str.from_int``, etc.; gated by ``:strings-exp``) with substr/regex avoidance, general loop reduction, and a lightweight KMP/character-class SFT pre-image solver for ``str.replace`` operations.
* ``regexp_solver`` & ``symbolic_derive``: Regular-expression membership solving via symbolic derivatives.
* ``regex_length_abs``: Regular-expression length abstraction (``:strings-len-abs``).
* ``parikh_refuter``: Parikh-image / character-count refutation (``:strings-parikh``).
* ``periodic_rewriter``: Periodic word-equation rewriting (``:strings-periodic``).
* ``morphism_solver``: Morphism-based word-equation solving.
* ``bounded_sat_weq``: CaDiCaL-backed bounded SAT solver for word equations (``--strings-sat-bmc`` / ``:strings-sat-bmc``).
* **Finite Model Finding (FMF)**: Backtrack-safe geometric length bound search ``sum(len(vars)) <= K`` (``K = 0, 1, 2, 4, ..., 512``), enabled via ``--strings-fmf`` / ``:strings-fmf``.
* ``string_model`` & ``unicode_string``: Full Unicode string model construction and ``--check-models`` regex verification.

Supported Operators
-------------------

* **Core string ops**: ``str.++``, ``str.len``, ``str.<``, ``str.<=``, ``str.at``, ``str.substr``, ``str.prefixof``, ``str.suffixof``, ``str.contains``, ``str.indexof``, ``str.replace``, ``str.replace_all``, ``str.replace_re``, ``str.replace_re_all``
* **Code/digit/int conversions**: ``str.is_digit``, ``str.to_code``, ``str.from_code``, ``str.to_int``, ``str.from_int``
* **Regular expressions**: ``str.in_re``, ``str.to_re``, ``re.none``, ``re.all``, ``re.allchar``, ``re.++``, ``re.union``, ``re.inter``, ``re.diff``, ``re.*``, ``re.+``, ``re.opt``, ``re.comp``, ``re.range``, ``re.^``, ``re.loop``
* **Legacy aliases accepted**: ``str.in.re``, ``str.to.re``, ``str.to.int``, ``int.to.str``, ``re.nostr``

Key Options & Portfolio Tips
----------------------------

.. list-table::
   :header-rows: 1

   * - Option / CLI Flag
     - Default
     - Purpose
   * - ``:strings-exp``
     - ``true``
     - Extended string operator reductions
   * - ``:strings-parikh``
     - ``true``
     - Parikh-image refutation
   * - ``:strings-periodic``
     - ``true``
     - Periodic word-equation rewriting
   * - ``:strings-len-abs``
     - ``true``
     - Regex length abstraction
   * - ``:strings-split-limit``
     - ``5000``
     - Maximum split branching budget
   * - ``:strings-fmf`` (``--strings-fmf``)
     - ``false``
     - Bounded length search (great for hard SAT word equations)
   * - ``:strings-sat-bmc`` (``--strings-sat-bmc``)
     - ``false``
     - CaDiCaL bounded SAT solver for word equations

For single-query benchmarks, ``--use-portfolio`` automatically runs a two-round, 6-stage string portfolio (fast probe: ``default-fast`` → ``fmf-fast`` → ``sat-bmc-fast``; deep dive: ``fmf-deep`` → ``sat-bmc-deep`` → ``default-deep`` with ``:strings-split-limit=100000``). See :doc:`Binary Documentation </binary/binary>`.
