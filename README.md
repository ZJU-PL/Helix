# Helix

**Helix** is a fast, modern C++20 SMT solver combining:

- A full **CDCL(T)** engine with congruence closure, lazy two-level trigger networks, linear/difference/nonlinear arithmetic (`LIA`/`LRA`/`LIRA`/`IDL`/`RDL`/`NIA`/`NRA`), arrays (weak equivalence paths), algebraic datatypes, strings & regular languages (`String`/`RegLan`), quantifier reasoning (conflict-driven DAWG E-matching + multi-sort MBQI/CEGAR), Exists-Forall CEGAR (`EF`), and custom user propagators.
- An independent **LibPoly-backed MCSAT** nonlinear arithmetic engine (`QF_NRA`/`QF_NIA`/`QF_NIRA`, controllable via `:mcsat`).
- **Craig Interpolation** across `UF`, `LIA`/`LRA`/`LIRA`, `Array`, and `DataType` with built-in symbol and satisfiability self-checking.
- **Proofs** (`helix_proofcheck`): native **Resolute** proofs with exact algebraic checking (`:poly*`, `:divisible-lcm`, `:to_int`, `:div`, `:mod`) and `RecyclePivots` simplification, **Alethe** export/checking, and **LRAT** checking for `QF_BV` + CaDiCaL.
- An **independent Bit-Vector & Floating-Point stack** (`BV`, `QF_BV`, `QF_ABV`, `QF_UFBV`, `QF_AUFBV`, `UFBV`, `QF_FP`, `QF_BVFP`) featuring inline 64-bit `FastBv`, linear-probing AIG bit-blasting, native SMT-LIB 2.6 overflow predicates (`bv*o`), `BvSls`, **SymFPU** IEEE-754 word-blasting (with optional **MPFR** concrete evaluation), BV quantifier preprocessing/MBQI, and pluggable external SAT backends (**CaDiCaL**, or optional Kissat/CryptoMiniSat).
- **Optimization Modulo Theories** (`maximize`/`minimize`/`assert-soft`, `lex`/`box`/`pareto`, plus `-wcnf`, `-opb`, and `-lp` parsers) and **Constrained Horn Clauses** (`HORN` / `-horn`, `Fixedpoint` API, Spacer/CEGAR/SymEx/k-Ind/TPA/Bit-IC3/QuIC3 portfolio).

See the full **[Helix Documentation](docs/index.rst)** for installation, CLI usage, APIs, options, proofs, theories, and examples.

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
./build/release/src/helix -q -no-success -o sat-solver=cadical -t 10000 input.smt2
./build/release/src/helix_proofcheck --resolute --no-oracle proof.res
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
CMakeLists.txt       Root Modern CMake configuration & package export
CMakePresets.json    release / debug / asan presets
cmake/               FindGMP, FindCaDiCaL, CompilerWarnings, HelixConfig
include/helix/       C API (helix.h, helix_api.h) and C++ API (helix++.h)
src/api/python/helix/  Python API bindings (ctypes over libhelix)
scripts/             Code generation scripts (gen_python_api.py)
src/                 Core library (Helix::core), C API (Helix::api / libhelix), CLI, proof checker
tests/               Unit tests (unit/), C/C++/Python API tests (api/), SMT-LIB 2 regressions (regress/)
docs/                Full user & reference documentation in reStructuredText (see docs/index.rst)
```

## License & Acknowledgements

Helix is licensed under **LGPL-3.0** (see [LICENSE](LICENSE), [COPYING](COPYING), [COPYING.LESSER](COPYING.LESSER)).

Helix's core CDCL(T) engine, Craig interpolation framework, and Resolute proof system are architecturally inspired by [SMTInterpol](https://github.com/ultimate-pa/smtinterpol), while its standalone bit-vector stack draws inspiration from [Bitwuzla](https://github.com/bitwuzla/bitwuzla) and its C/C++/Python bindings provide a Z3-compatible API. See [NOTICE](NOTICE) for full upstream acknowledgements (SMTInterpol, Bitwuzla, CaDiCaL, GMP, and external regression suites).
