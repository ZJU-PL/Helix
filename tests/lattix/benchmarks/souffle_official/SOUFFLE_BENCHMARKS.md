# Official Soufflé Benchmark Suite: Lattix (C++20) vs Compiled Soufflé 2.5 vs Rust Ascent

Three-way harness for the **official Soufflé benchmark suite** (`/Users/rainoftime/Downloads/benchmarks-master/benchmarks/`). It uses the official `.dl` rules and the official `gen_facts.sh` fact generators (run in a temporary directory; the external repositories are never modified).

This document describes the setup and how to reproduce it. It intentionally records no measured numbers: results depend on the machine, so regenerate them with `run_souffle_bench.sh` (below).

## What is compared

All three engines load the **same tab-separated `.facts` files** from disk and time **only the in-memory fixpoint evaluation (`run()`)**. Fact parsing and `.csv` output are excluded. Peak RSS is taken from `/usr/bin/time -l`. The harness checks that output tuple counts agree across all engines and execution modes.

- **Lattix (C++20 AOT)**: `clang++ -std=c++20 -O3 -mcpu=native -Wall -Wextra -Werror -pthread`. Modes:
  - `default`: serial hash-indexed semi-naive evaluation.
  - `--par`: multi-threaded evaluation (16 threads in the reported configuration).
  - `trrel`, `trrel_uf`, `trrel_roaring`: BYODS transitive-closure providers.
  - `btree --covering`: Dilworth minimal covering B-Tree indices.
- **Compiled Soufflé 2.5**: `/Users/rainoftime/Downloads/souffle/build/src/souffle` (`2.5-44-g2adf8c072`, 32-bit `RamDomain`), compiled with `souffle --legacy -w -g` (1 thread) and `-j 16 -g` (16-thread OpenMP, Homebrew `libomp`). The generated C++ is built with `clang++ -std=c++17 -O3 -mcpu=native -D__EMBEDDED_SOUFFLE__` and wrapped by `souffle_native_main.cpp`, which calls `obj.loadAll(facts_dir)` and then a timed `obj.run()` (no disk output I/O).
- **Rust Ascent**: `/Users/rainoftime/Downloads/ascent` (`opt-level = 3`, `lto = "fat"`, `codegen-units = 1`), using `ascent!`, `ascent_par!`, `trrel` and `trrel_uf`.

## Benchmarks and sizes

13 official benchmarks, each generated at the official `SIZE` presets (`small` / `medium` / `large` / `xlarge`, where the official script defines them):

| Benchmark | Sizes used (official generator parameter) |
|---|---|
| `pointsto` | N = 1756 / 7070 / 13874 |
| `components` | C = 216 / 899 / 1788 |
| `topological_ordering` | N = 389 / 1342 / 2572 |
| `access-policy` | N = 1144 / 24658 |
| `nfsa2fsa` | N = 10 / 13 / 14 |
| `cprog4` | N = 389 / 2620 / 6175 |
| `cprog5` | N = 109 / 768 / 1945 |
| `orbits` | N = 437 / 1717 |
| `po1`, `po5` | `small` / `medium` |
| `tak` | N = 9 / 30 / 40 |
| `tc`, `trans` | `small` |

The Lattix and Rust ports live in `programs/` and `rust_souffle_bench/`.

## Notes on comparability

- Soufflé 2.5 dead-code-eliminates relations that are not `.output`. In `components` only `result` is output, in `cprog4` only the 0-arity `R`, and in `tak` only `query`. Lattix and Rust materialize every relation in their ports. The harness compares the output relations that all three engines produce.
- Rust `ascent-byods-rels::trrel` defaults to `anti_reflexive = true`, which drops cyclic self-loops `(x, x)`, whereas Lattix `trrel` and Soufflé compute the exact `R+`. `trrel` result sizes can therefore differ on cyclic graphs.
- `trrel_uf` computes the reflexive transitive closure `R*`; sizes match between Lattix and Rust.
- The compiled Soufflé 16-thread build can fail or time out on some benchmarks; the harness records `FAIL` / `TIMEOUT` for those rows.
- Run on an otherwise idle machine; multi-core results are sensitive to CPU contention.

### Preserved `.dl` quirks

- `topological_ordering.dl` writes `is_after(x,y) :- is_after(z,x), is_after(y,z)` (an edge-reversing composition, not standard TC). All ports keep it verbatim; only `is_before` uses `trrel_roaring`.
- `pointsto/gen_facts.sh` defines `xlarge=4000`, smaller than `large=13874`, so `xlarge` is not used.
- `access-policy.dl` writes `092311`, which Soufflé reads as decimal `92311` (not octal). The ports use `92311`.
- `tak.dl`'s call count `Q` exceeds 64 bits at `N=30` and `N=40`. Lattix and Rust use unsigned 64-bit wrapping arithmetic (`uint64_t` / `u64` with `wrapping_add`) to avoid UB and panics, matching Soufflé's wrapping semantics.
- `nfsa2fsa.dl`'s recursive `[head, tail]` bit-lists and words of length <= 5 are represented as 32-bit `BitList` / 64-bit `Word` handles matching Soufflé's 32-bit `RecordTable` IDs. The stringified `fsa_tr` / `fsa_accepted` / `nfsa_accepted` outputs are compared against Soufflé 2.5.

## Reproducing

```bash
# Smoke run: SIZE=small across all 13 official benchmarks (1 rep, 60s timeout)
SOUFFLE_SECTION=smoke tests/lattix/benchmarks/souffle_official/run_souffle_bench.sh 1 60

# Medium/large/xlarge suite (1 rep, 300s timeout)
SOUFFLE_SECTION=main tests/lattix/benchmarks/souffle_official/run_souffle_bench.sh 1 300
```

The first argument is the number of repetitions (best run is reported) and the second is the per-case timeout in seconds.
</Content>
