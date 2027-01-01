# Helix

**Helix** is a C++20 SMT solver with built-in support for:

- **CDCL(T)** across `UF`, linear/difference/nonlinear arithmetic, arrays, datatypes, strings/regex, Z3-compatible special relations (`partial-order`, `linear-order`, `piecewise-linear-order`, `tree-order`, `transitive-closure`), quantifiers (E-matching, CEGQI, MBQI, `sygus-inst`, EF), and user propagators (`on_binding`, `next_split`, etc.).
- **Bit-Vectors & Floating-Point**: AIG bit-blasting, `FastBv`, SymFPU (optional MPFR), BV quantifiers, and pluggable SAT backends (**CaDiCaL**, optional Kissat/CryptoMiniSat).
- **MCSAT**: LibPoly-backed solver for `QF_NRA`/`QF_NIA`/`QF_NIRA` and finite fields (`QF_FF`).
- **Synthesis, Horn & Optimization**: SyGuS-IF 2.1 (`-sygus`, abduction, `find-synth`), CHC/Horn (`-horn`, `Fixedpoint`), and MaxSMT/OMT (`-wcnf`/`-opb`/`-lp`).
- **First-Order ATP & TPTP**: standalone Superposition + AVATAR (`--fo-sup`), Finite Model Builder (`--fmb`), induction (`--induct`), and a TPTP CNF/FOF/TFF/TF1 frontend (`-tptp`).
- **Interpolation & Proofs**: Craig interpolation (`UF`, arithmetic, arrays, datatypes) and checkable proofs (`helix_proofcheck`: Resolute, Alethe, and `QF_BV` LRAT).

See **[docs/index.rst](docs/index.rst)** for full documentation.

## Requirements

- CMake ≥ 3.21, Ninja (recommended), C++20 compiler (Clang / GCC)
- [GMP](https://gmplib.org/) (required)
- [CaDiCaL](https://github.com/arminbiere/cadical) ≥ 3.0 (required; auto-downloads bundled `3.1.1` if unavailable and `HELIX_CADICAL_FALLBACK_DOWNLOAD=ON`)
- Kissat / CryptoMiniSat (optional, auto-detected if installed; selectable via `-o sat-solver=auto|cadical|kissat|cms`)

## Building (CMake Presets)

```bash
# Release with LTO and CaDiCaL (system >= 3.0 or auto-downloaded bundled 3.1.1)
cmake --preset release
cmake --build --preset release
ctest --preset release

# Debug with ASan/UBSan
cmake --preset asan
cmake --build --preset asan
ctest --preset asan
```

Custom dependency prefixes can be passed via `GMP_ROOT` and `CADICAL_ROOT` (either CMake variables or environment variables).

### CMake Options

| Option | Default | Description |
| --- | --- | --- |
| `HELIX_ENABLE_LTO` | `ON` | Enable IPO/LTO in Release builds |
| `HELIX_ENABLE_LTO_CACHE` | `ON` | Enable ThinLTO linker cache for fast incremental Release links |
| `HELIX_ENABLE_PCH` | `ON` | Use precompiled C++20 STL headers to speed up builds |
| `HELIX_ENABLE_ASAN` | `OFF` | Enable ASan and UBSan |
| `HELIX_CADICAL_FALLBACK_DOWNLOAD` | `ON` | Download and build bundled CaDiCaL `3.1.1` if system CaDiCaL ≥ 3.0 is unavailable |
| `HELIX_USE_KISSAT` | `ON` | Enable optional Kissat SAT backend if found |
| `HELIX_USE_CMS` | `ON` | Enable optional CryptoMiniSat SAT backend if found |
| `HELIX_BUILD_CLI` | `ON` | Build `helix` CLI |
| `HELIX_BUILD_PROOFCHECK` | `ON` | Build `helix_proofcheck` standalone proof checker |
| `HELIX_BUILD_C_API` | `ON` | Build static C API library (`Helix::api`) |
| `HELIX_BUILD_SHARED` | `ON` | Build shared library (`libhelix`) for C/Python FFI |
| `HELIX_BUILD_PYTHON` | `ON` | Enable Python API bindings and Python API CTest |
| `HELIX_BUILD_TESTS` | `ON` (top-level) | Build unit/API tests and register CTest |
| `HELIX_WARNINGS_AS_ERRORS` | `OFF` | Treat compiler warnings as errors |

## Usage

```bash
./build/release/src/helix input.smt2
./build/release/src/helix -q -o sat-solver=cadical -t 10000 input.smt2
./build/release/src/helix -sygus --check-synth-sol synth.sl
./build/release/src/helix --tptp-print-proof problem.p
./build/release/src/helix_proofcheck --resolute --no-oracle proof.smt2
```

### Python API (Z3-compatible)

Build `libhelix` (enabled by default in Release), then import `helix` from `src/api/python/` (or install via `pip install -e src/api/python`):

```python
import helix as hx

x, y = hx.Ints("x y")
s = hx.Solver()
s.add(x > 0, y == 2 * x + 1, y < 10)
assert s.check() == hx.sat
print(s.model())  # e.g. [x = 1, y = 3]

# Craig interpolation (sequence and tree)
ctx = hx.Context(produce_interpolants=True)
a, b = hx.Ints("a b", ctx)
p1, p2 = hx.Bools("p1 p2", ctx)
si = hx.Solver(ctx=ctx)
si.assert_and_track(hx.And(a >= 10, b == a + 1), p1)
si.assert_and_track(b <= 5, p2)
assert si.check() == hx.unsat
print(si.interpolants([p1, p2]))
```

Set `HELIX_LIBRARY_PATH` if `libhelix.{dylib,so,dll}` is placed outside the standard build directories.

### Thread-Safety Contract (C / C++ / Python APIs)

Helix follows a **context-confined** concurrency model (matching Z3), keeping hot API paths lock-free:

- **One `Context` per thread**: independent `Context` instances (and all `Solver`/`AST`/`Model`/`Tactic`/`Goal` objects created from them) are safe to run concurrently across threads.
- **No concurrent sharing of one `Context`**: concurrently calling API functions on the same `Context` (including the implicit Python default `main_ctx()` when `ctx=` is omitted) is undefined behavior.
- **Explicit cross-context transfer**: moving objects across threads/contexts requires `.translate(dst_ctx)` at a synchronized point; mixing handles from different contexts directly is rejected.
- **Allowed cross-thread calls**: `ctx.interrupt()` / `solver.interrupt()` are thread-safe; managed runtimes (e.g. Python) enable `Helix_enable_concurrent_dec_ref` so GC finalizers running on another thread safely defer releases to the owning thread.

## Repository Layout

```text
CMakeLists.txt       Root CMake config & package export
CMakePresets.json    release / debug / asan presets
cmake/               Dependency finders, fetchers & compiler flags
include/helix/       C API (helix.h, helix_api.h) and C++ API (helix++.h)
src/api/python/      Python bindings (ctypes over libhelix)
src/                 Core sub-libraries (Helix::core), engines (sygus, fo, fmb, induct, tptp, chc, opt, mcsat), API, CLI, proof checker
tests/               Unit tests (unit/), API tests (api/), regressions (regress/)
docs/                Sphinx user & reference docs (see docs/index.rst)
```

## License & Acknowledgements

Helix is licensed under **LGPL-3.0** (see [LICENSE](LICENSE), [COPYING](COPYING), [COPYING.LESSER](COPYING.LESSER)).

Helix's core CDCL(T) engine, Craig interpolation, and Resolute proofs follow [SMTInterpol](https://github.com/ultimate-pa/smtinterpol); its bit-vector/FP stack follows [Bitwuzla](https://github.com/bitwuzla/bitwuzla); its MCSAT engine follows Yices 2; its strings, SyGuS, and Alethe conventions follow cvc5; its FMB/superposition/induction engines follow Vampire and Paradox; and its C/C++/Python bindings target Z3 compatibility. See [NOTICE](NOTICE) for full attributions.
