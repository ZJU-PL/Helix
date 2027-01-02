# Lattix XL Industrial-Scale Benchmark Suite

Multi-second, multi-GB benchmark suite comparing **C++20 Lattix** (`lattixc`) against original **Rust Ascent** (`/Users/rainoftime/Downloads/ascent`) across **7 axes**, plus **1 / 2 / 4 / 8 / 16-thread multi-core scaling sweeps**.

This README describes the workloads and how to run them. It intentionally records no measured numbers: results depend on the machine, so regenerate them with `run_compare.sh` (below).

These benchmarks are off by default. Enable them with `-DHELIX_BUILD_LATTIX_BENCHMARKS=ON` and build the `lattix_benchmarks` target in an isolated build directory:

```bash
cmake -S . -B build/lattix-bench -G Ninja -DCMAKE_BUILD_TYPE=Release -DHELIX_BUILD_LATTIX_BENCHMARKS=ON
cmake --build build/lattix-bench --target lattix_benchmarks -j16

# Run a single binary or individual case:
build/lattix-bench/tests/lattix/benchmarks/lattix_bench_wcoj bowtie_xl_wcoj
LATTIX_NUM_THREADS=16 build/lattix-bench/tests/lattix/benchmarks/lattix_bench_lattice_par apsp_xl_par

# Run the full C++ vs Rust comparison + multi-core scaling sweep (300s per-case timeout):
tests/lattix/benchmarks/run_compare.sh build/lattix-bench/tests/lattix/benchmarks /Users/rainoftime/Downloads/ascent 1
```

## Suite Overview (7 Axes)

| Axis | Executable | Programs (`programs/`) | Workload |
|---|---|---|---|
| 1. Doop 1-CFA | `lattix_bench_doop` | `doop_1cfa` (serial, `--par`) | 14-rule context-sensitive, field-sensitive points-to with on-the-fly virtual call graph and type-filtered casts (64 subsystems, 1,920 methods, 5,760 callsites) |
| 2. XL Andersen | `lattix_bench_points_to` | `andersen_{default,trrel_uf,trrel_roaring}` (+ `--par`) | Field-sensitive Andersen points-to with indirect virtual calls (340k constraints) |
| 3. XL Steensgaard | `lattix_bench_points_to` | `steens_eqrel`, `steens_ceqrel` (`--par`) | Unification points-to over 1.15M constraints / 576k variables, plus the real OpenJDK `java.lang` facts as an anchor |
| 4. Adversarial WCOJ | `lattix_bench_wcoj` | `bowtie_{hash,btree}` (`--wcoj`), `cyc_{hash,btree}` (`--wcoj`) | NPRR worst-case bowtie 3-way join (20 hubs x 14k spokes), and scale-free Barabási-Albert graphs for triangles (`180k, 4.32M`), 4-cliques (`150k, 2.70M`) and 10-way 5-cliques (`120k, 2.40M`) |
| 5. XL Transitive Closure | `lattix_bench_tc` | `tc_{default,trrel,trrel_uf,trrel_roaring}` | `rand(5k,15k)` (naive hash anchor), `chain(15k)`, `rand(15k,45k)`, `rand(20k,60k)` |
| 6. XL Lattice & Multi-Core | `lattix_bench_lattice_par` | `sp`, `sssp`, `constprop` (serial, `--par`) | APSP over `Dual<u32>` (`2500, 25k`), multi-source SSSP (`200k, 1.2M`, 64 sources), interprocedural `ConstProp<i64>` (50k functions, 1.6M CFG nodes) |
| 7. Magic Sets & Dilworth Covering | `lattix_bench_magic`, `lattix_bench_covering` | `magic_reach` (full, `--magic`), `covering_{default,btree}` (`--covering`) | Multi-strata dependency/taint DAG (`200k` nodes, `1M` edges) run in full and with `--magic` demand pruning; a 5-column relation (2.0M tuples) queried across 10 column subsets with hash indices vs. Dilworth-minimal B-Trees |

## Methodology

- `run_compare.sh` copies `rust_reference/` into `$TMPDIR/ascent_rust_bench` and builds it there with `CARGO_TARGET_DIR` under `$TMPDIR`. The Rust Ascent checkout is strictly read-only.
- Every case runs in a fresh process under `/usr/bin/time -l` with a per-case timeout (`LATTIX_BENCH_TIMEOUT=300` by default). It records `run()` wall time and process peak RSS.
- The harness asserts that all output relation sizes agree across C++ modes and between C++ and Rust.
- Override the OpenJDK facts location with `LATTIX_STEENSGAARD_FACTS`.
- The multi-core sweep sets `LATTIX_NUM_THREADS` for C++ and `RAYON_NUM_THREADS` for Rust `ascent_par!`.
- C++ builds use `-O3 -mcpu=native` with `-Wall -Wextra`; Rust builds use `--release` with fat LTO and `codegen-units=1`.

## Notes on comparability

- `-` in a Rust column means Rust Ascent has no equivalent provider (`btree_rel`, `trrel_roaring`, `--wcoj`, `--magic`, `--covering`, or `ascent_par!` with `eqrel`/`ceqrel`).
- Rust's `trrel` is anti-reflexive by default while the C++ `trrel` default computes the exact `R+`, so `trrel` result sizes can differ slightly on cyclic graphs. `trrel_uf` (reflexive) sizes match exactly.
- Run benchmarks on an otherwise idle machine; multi-core results are sensitive to CPU contention.
- For the official Soufflé benchmark suite see `souffle_official/`.
</Content>
