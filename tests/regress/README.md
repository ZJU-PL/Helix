# SMT-LIB 2, SyGuS-IF, CHC, OMT & TPTP Regression Suite

`tests/regress/` contains standalone `.smt2`, `.sy`, `.sl`, `.p`, `.tptp`, `.wcnf`, `.opb`, and `.lp` regression tests executed through the `helix` CLI by `helix_run_regress`.

## Layout (Theory + Feature)

- **By theory/logic**: `bv/`, `abv/`, `ufbv/`, `aufbv/`, `bv_arith/`, `arith/`, `arrays/`, `arrays_quant/`, `datatypes/`, `fp/`, `quant/`, `ff/`, `strings/`, `uf_core/`, `mcsat/`
- **By feature / engine**: `opt/`, `chc/`, `tptp/`, `fo/`, `fmb/`, `induct/`, `mbp_ef/`, `dpll/`, `parser/`, `backtrack/`, `get-model/`, `get-unsat-core/`, `sygus/`, `abduction/`, `sygus_inst/`, `find_synth/`

`CMakeLists.txt` automatically discovers all regression files recursively via `CONFIGURE_DEPENDS` and registers each one with CTest labels `regress` and `regress.<subdir>`. Directory-specific verification flags are added automatically:
- `strings/`, `ff/`: `--check-models`
- `opt/`: `-o opt.validate=true`
- `sygus/`: `-sygus --check-synth-sol`
- `abduction/`: `--check-abducts`
- `sygus_inst/`: `--sygus-inst=on`

Per-file header directives in leading comment lines (`;`, `%`, `c `, `* `, `\`):
- `@args: <arg1> <arg2> ...` — pass extra CLI arguments to `helix` (e.g., `opt.priority=box`, `chc.engine=ice`).
- `@expect-exit: <N>` — expect non-zero exit code `<N>`.
- `@allow-stderr` — allow non-empty stderr.

## Provenance & Licenses

- Unprefixed files are native Helix regression tests (LGPL-3.0).
- `bitwuzla__*` files are adapted from Bitwuzla's regression suite (MIT; see [LICENSE.bitwuzla](LICENSE.bitwuzla)).
- `cvc5__*` files are adapted from cvc5's regression suite (Modified BSD-3-Clause; see [LICENSE.cvc5](LICENSE.cvc5)).
- `opensmt__*` files are adapted from OpenSMT's regression suite (MIT; see [LICENSE.opensmt](LICENSE.opensmt)).
- `yices2__*` files are adapted from Yices 2's regression suite (BSD-3-Clause; see [LICENSE.yices2](LICENSE.yices2)).
- `z3test__*` files are adapted from Z3's regression suite (MIT; see [LICENSE.z3test](LICENSE.z3test)).

## Adding a Test

1. Drop a minimal `.smt2`, `.sy`, or `.sl` file under the matching subdirectory.
2. Specify expected results via either:
   - `(set-info :status sat|unsat|unknown)` directives (one per `check-sat` in order for `.smt2` files), or
   - a sibling `<name>.expect` file containing exact expected stdout or sentinel directives (`@synth-sat [N]`, `@abduct-sat [N]`, `@nonempty-output`, `@nonempty-lines N`, `@any-nonerror`; `.sy`/`.sl` files without `.expect` default to `@synth-sat`).
3. Run `ctest --test-dir build -L regress -j8 --output-on-failure` (or `-L regress.sygus`, `-L regress.abduction`, `-L regress.sygus_inst`, `-L regress.find_synth`, `-L regress.bv`, etc.).
