# Helix

**Helix** is a fast, modern C++20 SMT solver combining:

- A full **CDCL(T)** engine with congruence closure, lazy two-level trigger networks, linear/nonlinear arithmetic (`LIA`/`LRA`/`LIRA`/`NIA`/`NRA`), arrays (weak equivalence paths), algebraic datatypes, and quantifier reasoning (conflict-driven DAWG E-matching + multi-sort MBQI/CEGAR).
- **Craig Interpolation** across `UF`, `LIA`/`LRA`/`LIRA`, `Array`, and `DataType` with built-in symbol and satisfiability self-checking.
- **Zero-oracle Resolute Proofs** (`helix_proofcheck`) with exact algebraic checking (`:poly*`, `:divisible-lcm`, `:to_int`, `:div`, `:mod`) and `RecyclePivots` proof simplification.
- **Decoupled Unsat Cores & Unsat Assumptions** (no proof DAG required).
- An **independent Bit-Vector stack** (`BV`, `QF_BV`, `QF_ABV`, `QF_UFBV`, `QF_AUFBV`, `UFBV`) featuring an inline 64-bit `FastBv` representation, compact linear-probing AIG bit-blasting, multi-pass BV/Core rewriting and preprocessing, native SMT-LIB 2.6 overflow predicates (`bv*o`), `BvInverter`, verified propagation local search (`BvSls`), modular `BvFunSolver`/`BvArraySolver`, quantifier DER/miniscoping/functional Skolemization/UF macro synthesis, and pluggable SAT backends (built-in `DPLLEngine` or optional **CaDiCaL**).

## Requirements

- CMake ≥ 3.21, Ninja (recommended), C++20 compiler (Clang / GCC)
- [GMP](https://gmplib.org/) (required)
- [CaDiCaL](https://github.com/arminbiere/cadical) (optional, auto-detected; selectable via `-o sat-solver=builtin|cadical|auto`)

## Building (CMake Presets)

```bash
# Release with LTO and auto-detected CaDiCaL
cmake --preset release
cmake --build --preset release
ctest --preset release

# Release using only the zero-dependency built-in SAT solver
cmake --preset release-builtin
cmake --build --preset release-builtin
ctest --preset release-builtin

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
| `HELIX_ENABLE_ASAN` | `OFF` | Enable ASan and UBSan |
| `HELIX_USE_CADICAL` | `ON` | Enable optional CaDiCaL SAT backend if found |
| `HELIX_BUILD_CLI` | `ON` | Build `helix` CLI |
| `HELIX_BUILD_PROOFCHECK` | `ON` | Build `helix_proofcheck` standalone proof checker |
| `HELIX_BUILD_TESTS` | `ON` (top-level) | Build `helix_tests` and register CTest |
| `HELIX_WARNINGS_AS_ERRORS` | `OFF` | Treat compiler warnings as errors |

## Usage

```bash
./build/release/src/helix input.smt2
./build/release/src/helix -q -no-success -o sat-solver=cadical -t 10000 input.smt2
./build/release/src/helix_proofcheck --resolute --no-oracle proof.res
```

## Benchmarks (SMT-LIB BV, 1,168 instances, 10s timeout, `sat-solver=cadical`)

| Logic | Total | **Helix** | Z3 4.8.8 | Bitwuzla 0.11.1-dev | Mutually Solved Avg (H / Z / B) |
| --- | ---: | ---: | ---: | ---: | --- |
| `BV` | 300 | **285** | 277 | 293 | `105.2 / 37.7 / 48.0 ms` |
| `QF_ABV` | 300 | **293** | 294 | 298 | `190.8 / 61.7 / 59.5 ms` |
| `QF_AUFBV` | 75 | **49** | 46 | 51 | `301.3 / 665.7 / 108.5 ms` |
| `QF_UFBV` | 300 | **260** | 247 | 273 | `463.1 / 395.0 / 102.2 ms` |
| `UFBV` | 193 | **167** | 148 | 138 | **`161.0` / `228.7` / `323.7 ms`** |
| **TOTAL** | **1,168** | **1,054** | 1,012 | 1,053 | `236.1 / 185.0 / 102.7 ms` |

Across all 1,168 instances: **0 errors, 0 crashes, 0 mismatches** (total wall time `598.8s` with 8 workers).

## Repository Layout

```text
CMakeLists.txt       Root Modern CMake configuration & package export
CMakePresets.json    release / release-builtin / debug / asan presets
cmake/               FindGMP, FindCaDiCaL, CompilerWarnings, HelixConfig
src/                 Core library (Helix::core), CLI (helix), proof checker
tests/               Unit tests (helix_tests)
docs/                Architecture notes
```

## License & Acknowledgements

Helix is licensed under **LGPL-3.0** (see [LICENSE](LICENSE), [COPYING](COPYING), [COPYING.LESSER](COPYING.LESSER)). See [NOTICE](NOTICE) for full upstream acknowledgements (SMTInterpol, Bitwuzla, CaDiCaL, GMP).
