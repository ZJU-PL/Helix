# SMT-LIB 2 Regression Suite

`tests/regress/` contains standalone `.smt2` regression tests executed through the `helix` CLI by `helix_run_regress`.

## Layout (Theory + Feature)

- **By theory/logic**: `bv/`, `abv/`, `ufbv/`, `aufbv/`, `bv_arith/`, `arith/`, `arrays/`, `datatypes/`, `quant/`, `ff/`, `strings/`, `uf_core/`
- **By feature**: `backtrack/`, `get-model/`, `get-unsat-core/` (and future `get-unsat-assumptions/`, `get-interpolant/`, `proof/`, `parser/`)

`CMakeLists.txt` automatically discovers all `*.smt2` files recursively via `CONFIGURE_DEPENDS` and registers each one with CTest labels `regress` and `regress.<subdir>`.

## Provenance & Licenses

- Unprefixed files are native Helix regression tests (LGPL-3.0).
- `bitwuzla__*` files are adapted from Bitwuzla's regression suite (MIT; see [LICENSE.bitwuzla](LICENSE.bitwuzla)).
- `cvc5__*` files are adapted from cvc5's regression suite (Modified BSD-3-Clause; see [LICENSE.cvc5](LICENSE.cvc5)).
- `opensmt__*` files are adapted from OpenSMT's regression suite (MIT; see [LICENSE.opensmt](LICENSE.opensmt)).
- `yices2__*` files are adapted from Yices 2's regression suite (BSD-3-Clause; see [LICENSE.yices2](LICENSE.yices2)).
- `z3test__*` files are adapted from Z3's regression suite (MIT; see [LICENSE.z3test](LICENSE.z3test)).

## Adding a Test

1. Drop a minimal `.smt2` file under the matching subdirectory.
2. Specify expected results via either:
   - `(set-info :status sat|unsat|unknown)` directives (one per `check-sat` in order), or
   - a sibling `<name>.expect` file containing the exact expected stdout (useful for `get-unsat-core`, `get-value`, proofs, etc.).
3. Run `ctest --test-dir build/release -L regress -j6 --output-on-failure` (or `-L regress.bv`, `-L regress.datatypes`, `-L regress.get-unsat-core`, etc.).
