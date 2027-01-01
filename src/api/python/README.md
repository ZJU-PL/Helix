# Helix (`helix-solver`)

Python bindings (Z3-compatible interface) for the **[Helix](https://github.com/ZJU-PL/Helix)** C++20 SMT, CHC, OMT, and SyGuS solver.

Prebuilt wheels bundle the native `libhelix` shared library and its runtime dependencies (`GMP`, `MPFR`, `LibPoly`, and `CaDiCaL`), so no C++ compiler or CMake setup is required on supported platforms.

## Installation

```bash
pip install helix-solver
```

Supported prebuilt wheel platforms:

- **Linux `x86_64` / `aarch64`** (`manylinux_2_28`, glibc ≥ 2.28)
- **macOS `arm64`** (macOS 15+)

Requires Python ≥ 3.9.

## Quick Start

```python
import helix as hx

x, y = hx.Ints("x y")
s = hx.Solver()
s.add(x > 0, y == 2 * x + 1, y < 10)
assert s.check() == hx.sat
print(s.model())  # [x = 1, y = 3]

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

## Capabilities

- **CDCL(T)**: `UF`, linear/difference/nonlinear arithmetic, arrays, algebraic datatypes, strings/regex (SMT-LIB 2.6), special relations (`PartialOrder`, `LinearOrder`, `PiecewiseLinearOrder`, `TreeOrder`, `TransitiveClosure`), quantifiers, `model_extrapolate`, and user propagators (`add_on_binding`, etc.).
- **Bit-Vectors & Floating-Point**: AIG bit-blasting, SymFPU (with MPFR), and CaDiCaL SAT backend.
- **MCSAT**: LibPoly-backed `QF_NRA` / `QF_NIA` / `QF_NIRA` and finite fields (`QF_FF`).
- **CHC / Horn, MaxSMT / OMT, SyGuS-IF 2.1**: Spacer/PDR, CEGAR, ICE-DT, `symabs`, weighted MaxSMT, `lex`/`box`/`pareto` optimization, and synthesis.
- **Interpolation & Proofs**: Craig interpolation and checkable Resolute, Alethe, and `QF_BV` LRAT proofs.

## Building from Source

To develop against a local CMake build of `libhelix` (`HELIX_BUILD_SHARED=ON`, enabled by default):

```bash
cmake --preset release
cmake --build --preset release
pip install -e src/api/python
```

If `libhelix.{dylib,so,dll}` is located outside the default build directories, set `HELIX_LIBRARY_PATH` to the library path or its containing directory.

## Links & License

- Documentation: <https://zju-pl.github.io/Helix/>
- Repository: <https://github.com/ZJU-PL/Helix>
- License: **LGPL-3.0-or-later**
