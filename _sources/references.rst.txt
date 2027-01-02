References & Acknowledgements
=============================

Helix is distributed under the **GNU Lesser General Public License v3.0 (LGPL-3.0)**. See ``LICENSE``, ``COPYING``, ``COPYING.LESSER``, and ``NOTICE`` for full license texts and attributions.

Upstream Projects & Algorithmic Inspirations
--------------------------------------------

1. **`SMTInterpol <https://github.com/ultimate-pa/smtinterpol>`_** (LGPL-3.0) — Architectural inspiration for Helix's core CDCL(T) engine, congruence closure, theory solvers, Craig interpolation framework, and native Resolute proof system.
2. **`Bitwuzla <https://github.com/bitwuzla/bitwuzla>`_** (MIT) — Architectural inspiration for Helix's independent bit-vector and floating-point stacks (AIG CNF encoding, rewriting, preprocessing, BV invertibility rules, SLS, quantifier preprocessing, SymFPU word-blasting, and modular UF/Array refinement).
3. **`Yices 2 <https://github.com/SRI-CSL/yices2>`_** (GPL-3.0) — Architectural inspiration for Helix's independent MCSAT engine for nonlinear real and integer arithmetic.
4. **`cvc5 <https://github.com/cvc5/cvc5>`_** (BSD-3-Clause) — Inspiration for the stratified string theory pipeline, Alethe proof export conventions, and the C++ ``PortfolioDriver``.
5. **`Z3 <https://github.com/Z3Prover/z3>`_** (MIT) — API compatibility target for C/C++/Python bindings, ``Optimize``, ``Fixedpoint``, and ``UserPropagator``.
6. **`Vampire <https://vprover.github.io/>`_** & **Paradox** — Architectural inspiration for Helix's standalone Finite Model Builder (``src/fmb/``), Superposition + AVATAR engine (``src/fo/``), SInE premise filtering, and structural/functional induction (``src/induct/``).

Bundled & External Libraries
----------------------------

* **`GMP <https://gmplib.org/>`_** (LGPL-3.0 / GPL-2.0) — Exact arbitrary-precision integer and rational arithmetic.
* **`CaDiCaL <https://github.com/arminbiere/cadical>`_** (MIT) — Default external SAT backend (≥ 3.0) with LRAT proof tracing.
* **`LibPoly <https://github.com/SRI-CSL/libpoly>`_** (LGPL-3.0, optional) — Multivariate polynomials, algebraic numbers, feasibility sets, and CAD projection for MCSAT.
* **`SymFPU <https://github.com/martin-cs/symfpu>`_** (BSD-3-Clause / GPL-3.0, vendored in ``third_party/symfpu/``) — Bit-accurate IEEE-754 floating-point word-blasting.
* **`MPFR <https://www.mpfr.org/>`_** (LGPL-3.0, optional) — Fast arbitrary-precision floating-point evaluation.
* **`Kissat <https://github.com/arminbiere/kissat>`_** (optional) & **`CryptoMiniSat <https://github.com/msoos/cryptominisat>`_** (optional) — Additional SAT backends for the BV stack.

External Regression Suites (``tests/regress/``)
-----------------------------------------------

Selected cross-solver SMT-LIB 2 regression cases are included with attribution in ``tests/regress/LICENSE.*``:

* Bitwuzla (``bitwuzla__*``, MIT)
* cvc5 (``cvc5__*``, Modified BSD-3-Clause)
* OpenSMT (``opensmt__*``, MIT)
* Yices 2 (``yices2__*``, BSD-3-Clause)
* Z3 (``z3test__*``, MIT)
