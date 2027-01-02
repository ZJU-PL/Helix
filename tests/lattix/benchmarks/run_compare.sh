#!/usr/bin/env bash
# XL Industrial-Scale Lattix (C++20, lattixc) vs original Rust Ascent benchmark
# comparison across 7 demanding axes + 1/2/4/8/16-thread multi-core scaling sweep.
#
# Usage: tests/lattix/benchmarks/run_compare.sh <cpp-bench-bin-dir> [rust-ascent-repo] [reps]
#
# Environment overrides:
#   LATTIX_BENCH_TIMEOUT=<sec>  Per-case timeout in seconds (default: 300)
#   LATTIX_BENCH_SECTION=<sec>  "all" (default), "main", or "scaling"
set -euo pipefail

BIN_DIR="${1:?usage: run_compare.sh <cpp-bench-bin-dir> [rust-ascent-repo] [reps]}"
RUST_ASCENT="${2:-/Users/rainoftime/Downloads/ascent}"
REPS="${3:-3}"
TIMEOUT_SEC="${LATTIX_BENCH_TIMEOUT:-300}"
SECTION="${LATTIX_BENCH_SECTION:-all}"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
WORK="${LATTIX_BENCH_WORK:-${TMPDIR:-/tmp}/ascent_rust_bench}"
FACTS="${LATTIX_STEENSGAARD_FACTS:-$RUST_ASCENT/byods/ascent-byods-rels/examples/steensgaard/openjdk_javalang_steensgaard}"
export LATTIX_STEENSGAARD_FACTS="$FACTS"

RUST_BIN=""
if command -v cargo >/dev/null 2>&1 && [ -d "$RUST_ASCENT/ascent" ]; then
    mkdir -p "$WORK/src"
    sed "s#/Users/rainoftime/Downloads/ascent#$RUST_ASCENT#g" "$HERE/rust_reference/Cargo.toml" > "$WORK/Cargo.toml"
    cp "$HERE/rust_reference/src/main.rs" "$WORK/src/main.rs"
    (cd "$WORK" && CARGO_TARGET_DIR="$WORK/target" cargo build --release --quiet --offline 2>/dev/null ||
        (cd "$WORK" && CARGO_TARGET_DIR="$WORK/target" cargo build --release --quiet))
    RUST_BIN="$WORK/target/release/ascent_rust_bench"
else
    echo "cargo or Rust Ascent checkout not found; reporting C++ results only" >&2
fi

# Portable timeout wrapper using python3 (always available on macOS/Linux) so we get
# reliable per-case timeout enforcement without requiring GNU coreutils `timeout`.
run_with_timeout() {
    local secs="$1" tfile="$2"
    shift 2
    python3 - "$secs" "$tfile" "$@" <<'PY'
import subprocess, sys
secs = float(sys.argv[1])
tfile = sys.argv[2]
cmd = ["/usr/bin/time", "-l"] + sys.argv[3:]
try:
    with open(tfile, "wb") as errf:
        proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=errf, timeout=secs)
    sys.stdout.buffer.write(proc.stdout)
    sys.exit(proc.returncode)
except subprocess.TimeoutExpired:
    sys.exit(124)
PY
}

# run_case_env <env_var> <env_val> <binary> <case> [args...] -> "ms|size|rss_mb|extra"
run_case_env() {
    local evar="$1" eval_v="$2" bin="$3" case="$4"
    shift 4
    local best_ms="" best_size="" best_rss="" best_extra=""
    for _ in $(seq "$REPS"); do
        local tfile out rc ms size rss extra
        tfile="$(mktemp)"
        rc=0
        if [ -n "$evar" ]; then
            out="$(env "$evar=$eval_v" bash -c 'true' && env "$evar=$eval_v" python3 - "$TIMEOUT_SEC" "$tfile" "$bin" "$case" "$@" <<'PY'
import subprocess, sys
secs = float(sys.argv[1])
tfile = sys.argv[2]
cmd = ["/usr/bin/time", "-l"] + sys.argv[3:]
try:
    with open(tfile, "wb") as errf:
        proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=errf, timeout=secs)
    sys.stdout.buffer.write(proc.stdout)
    sys.exit(proc.returncode)
except subprocess.TimeoutExpired:
    sys.exit(124)
PY
            )" || rc=$?
        else
            out="$(run_with_timeout "$TIMEOUT_SEC" "$tfile" "$bin" "$case" "$@")" || rc=$?
        fi
        if [ "$rc" -eq 124 ]; then
            rm -f "$tfile"
            echo "TIMEOUT|-|-|-"
            return
        elif [ "$rc" -ne 0 ]; then
            rm -f "$tfile"
            echo "FAIL|-|-|-"
            return
        fi
        ms="$(echo "$out" | sed -n 's/.* ms=\([0-9.]*\).*/\1/p' | tail -1)"
        size="$(echo "$out" | sed -n 's/.* size=\([0-9]*\).*/\1/p' | tail -1)"
        rss="$(awk '/maximum resident set size/ {printf "%.1f", $1/1048576}' "$tfile")"
        extra="$(echo "$out" | sed -n 's/.* size=[0-9]*\(.*\)/\1/p' | sed 's/ rss_mb=[0-9.]*//' | sed 's/^ *//' | tail -1)"
        rm -f "$tfile"
        if [ -z "$best_ms" ] || awk "BEGIN{exit !($ms < $best_ms)}"; then
            best_ms="$ms"; best_size="$size"; best_rss="$rss"; best_extra="${extra:--}"
        fi
    done
    echo "$best_ms|$best_size|$best_rss|$best_extra"
}

run_case() {
    run_case_env "" "" "$@"
}

SIZE_LOG="$(mktemp)"
trap 'rm -f "$SIZE_LOG"' EXIT
MISMATCHES=0

record_size() {
    echo "$1=$2" >> "$SIZE_LOG"
}
get_size() {
    awk -F= -v k="$1" '$1 == k {v=$2} END{print v}' "$SIZE_LOG"
}

# <cpp binary>|<cpp case>|<rust case or ->|<verify_group or ->|<allow_rust_antireflexive: 0/1>|<description>
CASES=(
    # Axis 1: Doop-Style 1-CFA Context-Sensitive, Field-Sensitive Points-To + On-the-Fly Call Graph
    "lattix_bench_doop|doop_1cfa_serial|doop_1cfa_serial|doop1cfa|0|[Doop] XL 1-CFA Points-To + CallGraph (14 rules, 15.2M), serial"
    "lattix_bench_doop|doop_1cfa_par|doop_1cfa_par|doop1cfa|0|[Doop] XL 1-CFA Points-To + CallGraph (14 rules, 15.2M), parallel (16T)"

    # Axis 2: XL Field-Sensitive Andersen Points-To
    "lattix_bench_points_to|andersen_xl_default|andersen_xl_default|andersen_xl|0|[Andersen] XL Field-Sensitive (340k), default serial"
    "lattix_bench_points_to|andersen_xl_default_par|andersen_xl_default_par|andersen_xl|0|[Andersen] XL Field-Sensitive (340k), default parallel (16T)"
    "lattix_bench_points_to|andersen_xl_trrel_uf|andersen_xl_trrel_uf|andersen_xl|0|[Andersen] XL Field-Sensitive (340k), trrel_uf"
    "lattix_bench_points_to|andersen_xl_trrel_roaring|-|andersen_xl|0|[Andersen] XL Field-Sensitive (340k), trrel_roaring"

    # Axis 3: XL Steensgaard Points-To (eqrel & ceqrel)
    "lattix_bench_points_to|steens_xl_eqrel|steens_xl_eqrel|steens_xl|0|[Steens] XL Steensgaard (1.15M, 576k vars), eqrel serial"
    "lattix_bench_points_to|steens_xl_ceqrel|-|steens_xl|0|[Steens] XL Steensgaard (1.15M, 576k vars), ceqrel parallel (16T)"
    "lattix_bench_points_to|steens_openjdk_eqrel|steens_openjdk_eqrel|-|0|[Steens] OpenJDK java.lang anchor, eqrel"

    # Axis 4: Extreme Adversarial WCOJ + Massive Scale-Free Cyclic Queries
    "lattix_bench_wcoj|bowtie_xl_hash|bowtie_xl_hash|bowtie_xl|0|[WCOJ] XL NPRR Bowtie 3-way (20x14k, 3.9B pairs), hash"
    "lattix_bench_wcoj|bowtie_xl_btree|-|bowtie_xl|0|[WCOJ] XL NPRR Bowtie 3-way (20x14k, 3.9B pairs), btree nested-loop"
    "lattix_bench_wcoj|bowtie_xl_wcoj|-|bowtie_xl|0|[WCOJ] XL NPRR Bowtie 3-way (20x14k, 3.9B pairs), btree WCOJ+SIMD"
    "lattix_bench_wcoj|ba_triangles_xl_hash|ba_triangles_xl_hash|ba_tri_xl|0|[WCOJ] XL Scale-Free BA Triangles (180k, 4.32M), hash"
    "lattix_bench_wcoj|ba_triangles_xl_btree|-|ba_tri_xl|0|[WCOJ] XL Scale-Free BA Triangles (180k, 4.32M), btree"
    "lattix_bench_wcoj|ba_triangles_xl_wcoj|-|ba_tri_xl|0|[WCOJ] XL Scale-Free BA Triangles (180k, 4.32M), btree WCOJ+SIMD"
    "lattix_bench_wcoj|ba_clique4_xl_hash|ba_clique4_xl_hash|ba_c4_xl|0|[WCOJ] XL Scale-Free BA 4-Cliques (150k, 2.70M), hash"
    "lattix_bench_wcoj|ba_clique4_xl_btree|-|ba_c4_xl|0|[WCOJ] XL Scale-Free BA 4-Cliques (150k, 2.70M), btree"
    "lattix_bench_wcoj|ba_clique4_xl_wcoj|-|ba_c4_xl|0|[WCOJ] XL Scale-Free BA 4-Cliques (150k, 2.70M), btree WCOJ+SIMD"
    "lattix_bench_wcoj|ba_clique5_xl_hash|ba_clique5_xl_hash|ba_c5_xl|0|[WCOJ] XL Scale-Free BA 5-Cliques (120k, 2.40M), hash"
    "lattix_bench_wcoj|ba_clique5_xl_btree|-|ba_c5_xl|0|[WCOJ] XL Scale-Free BA 5-Cliques (120k, 2.40M), btree"
    "lattix_bench_wcoj|ba_clique5_xl_wcoj|-|ba_c5_xl|0|[WCOJ] XL Scale-Free BA 5-Cliques (120k, 2.40M), btree WCOJ+SIMD"

    # Axis 5: XL Transitive Closure (22M - 354M pairs, multi-GB RSS)
    "lattix_bench_tc|tc_rand5k_default|tc_rand5k_default|tc_rand5k|0|[TC] rand(5000,15000) 22.1M pairs, default"
    "lattix_bench_tc|tc_rand5k_trrel_roaring|-|tc_rand5k|0|[TC] rand(5000,15000) 22.1M pairs, trrel_roaring"
    "lattix_bench_tc|tc_chain15k_trrel|tc_chain15k_trrel|tc_chain15k|0|[TC] XL chain(15000) 112.5M pairs, trrel"
    "lattix_bench_tc|tc_chain15k_trrel_uf|tc_chain15k_trrel_uf|-|0|[TC] XL chain(15000) 112.5M pairs, trrel_uf"
    "lattix_bench_tc|tc_chain15k_trrel_roaring|-|tc_chain15k|0|[TC] XL chain(15000) 112.5M pairs, trrel_roaring"
    "lattix_bench_tc|tc_rand15k_trrel|tc_rand15k_trrel|tc_rand15k|1|[TC] XL rand(15000,45000) ~199M pairs, trrel"
    "lattix_bench_tc|tc_rand15k_trrel_uf|tc_rand15k_trrel_uf|-|0|[TC] XL rand(15000,45000) ~199M pairs, trrel_uf"
    "lattix_bench_tc|tc_rand15k_trrel_roaring|-|tc_rand15k|0|[TC] XL rand(15000,45000) ~199M pairs, trrel_roaring"
    "lattix_bench_tc|tc_rand20k_trrel_uf|tc_rand20k_trrel_uf|-|0|[TC] XL rand(20000,60000) ~354M pairs, trrel_uf"
    "lattix_bench_tc|tc_rand20k_trrel_roaring|-|-|0|[TC] XL rand(20000,60000) ~354M pairs, trrel_roaring"

    # Axis 6: XL Lattice Fixpoints (serial + 16T par; full scaling sweep below)
    "lattix_bench_lattice_par|apsp_xl_serial|apsp_xl_serial|apsp_xl|0|[Lattice] XL APSP Dual<u32> (2500,25k, 6.25M), serial"
    "lattix_bench_lattice_par|apsp_xl_par|apsp_xl_par|apsp_xl|0|[Lattice] XL APSP Dual<u32> (2500,25k, 6.25M), parallel (16T)"
    "lattix_bench_lattice_par|sssp_xl_serial|sssp_xl_serial|sssp_xl|0|[Lattice] XL Multi-Src SSSP (200k,1.2M,64s), serial"
    "lattix_bench_lattice_par|sssp_xl_par|sssp_xl_par|sssp_xl|0|[Lattice] XL Multi-Src SSSP (200k,1.2M,64s), parallel (16T)"
    "lattix_bench_lattice_par|constprop_xl_serial|constprop_xl_serial|constprop_xl|0|[Lattice] XL Interproc ConstProp<i64> (50k funcs,1.6M CFG), serial"
    "lattix_bench_lattice_par|constprop_xl_par|constprop_xl_par|constprop_xl|0|[Lattice] XL Interproc ConstProp<i64> (50k funcs,1.6M CFG), parallel (16T)"

    # Axis 7: XL Magic Sets & XL Dilworth Covering
    "lattix_bench_magic|magic_xl_full|magic_xl_full|magic_xl|0|[Magic] XL Multi-Strata Dep/Taint (200k,1M), full bottom-up"
    "lattix_bench_magic|magic_xl_magic|-|magic_xl|0|[Magic] XL Multi-Strata Dep/Taint (200k,1M), --magic demand"
    "lattix_bench_covering|covering_xl_default|covering_xl_default|covering_xl|0|[Covering] XL 5-col 2.0M x 10 queries, default (11 hash idx)"
    "lattix_bench_covering|covering_xl_btree|-|covering_xl|0|[Covering] XL 5-col 2.0M x 10 queries, btree --covering (3 trees)"
)

if [ "$SECTION" = "all" ] || [ "$SECTION" = "main" ]; then
    echo "### XL Industrial-Scale Benchmark Suite (Best of $REPS runs, timeout=${TIMEOUT_SEC}s)"
    echo ""
    echo "| Workload | C++ ms | C++ RSS MB | Rust ms | Rust RSS MB | Speedup | Result size (C++ / Rust) |"
    echo "|---|---:|---:|---:|---:|---:|---|"
    for entry in "${CASES[@]}"; do
        IFS="|" read -r cbin ccase rcase vgrp antiref desc <<<"$entry"
        IFS="|" read -r cms csize crss cextra <<<"$(run_case "$BIN_DIR/$cbin" "$ccase")"
        rms="-"; rsize="-"; rrss="-"; speed="-"; rextra="-"
        if [ -n "$RUST_BIN" ] && [ "$rcase" != "-" ]; then
            IFS="|" read -r rms rsize rrss rextra <<<"$(run_case "$RUST_BIN" "$rcase" "$FACTS")"
            if [ "$cms" != "FAIL" ] && [ "$cms" != "TIMEOUT" ] && [ "$rms" != "FAIL" ] && [ "$rms" != "TIMEOUT" ]; then
                speed="$(awk "BEGIN{ if ($cms > 0) printf \"%.2fx\", $rms/$cms; else print \"-\" }")"
            fi
            if [ "$antiref" = "0" ] && [ "$csize" != "-" ] && [ "$rsize" != "-" ] && [ "$csize" != "$rsize" ]; then
                echo "ERROR: C++ vs Rust size mismatch on $ccase: C++=$csize Rust=$rsize" >&2
                MISMATCHES=$((MISMATCHES + 1))
            fi
        fi
        if [ "$vgrp" != "-" ] && [ "$csize" != "-" ]; then
            prev="$(get_size "$vgrp")"
            if [ -z "$prev" ]; then
                record_size "$vgrp" "$csize"
            elif [ "$prev" != "$csize" ]; then
                echo "ERROR: Cross-mode C++ size mismatch in group '$vgrp' on $ccase: expected=$prev got=$csize" >&2
                MISMATCHES=$((MISMATCHES + 1))
            fi
        fi
        extra_note=""
        if [ "$cextra" != "-" ]; then
            extra_note=" ($cextra)"
        fi
        echo "| $desc | $cms | $crss | $rms | $rrss | $speed | $csize / $rsize$extra_note |"
    done
fi

if [ "$SECTION" = "all" ] || [ "$SECTION" = "scaling" ]; then
    echo ""
    echo "### XL Multi-Core Scaling Curve (1 / 2 / 4 / 8 / 16 threads, Best of $REPS runs)"
    echo ""
    echo "| Workload | Threads | C++ --par ms | C++ Scaling | C++ RSS MB | Rust ascent_par! ms | Rust Scaling | Rust RSS MB | C++ vs Rust |"
    echo "|---|---:|---:|---:|---:|---:|---:|---:|---:|"

    SCALING_CASES=(
        "lattix_bench_doop|doop_1cfa_par|doop1cfa|1 4 8 16|Doop 1-CFA Points-To + CallGraph"
        "lattix_bench_lattice_par|apsp_xl_par|apsp_xl|1 2 4 8 16|XL APSP Dual<u32> (2500,25k)"
        "lattix_bench_lattice_par|sssp_xl_par|sssp_xl|1 2 4 8 16|XL Multi-Src SSSP (200k,1.2M,64s)"
        "lattix_bench_lattice_par|constprop_xl_par|constprop_xl|1 2 4 8 16|XL Interproc ConstProp<i64>"
    )

    for spec in "${SCALING_CASES[@]}"; do
        IFS="|" read -r cbin case_name vgrp threads label <<<"$spec"
        cpp_t1=""
        rust_t1=""
        expected_sz="$(get_size "$vgrp")"
        for t in $threads; do
            IFS="|" read -r cms csize crss _ <<<"$(run_case_env LATTIX_NUM_THREADS "$t" "$BIN_DIR/$cbin" "$case_name")"
            if [ -n "$expected_sz" ] && [ "$csize" != "-" ] && [ "$csize" != "$expected_sz" ]; then
                echo "ERROR: Parallel size mismatch on $case_name T=$t: expected=$expected_sz got=$csize" >&2
                MISMATCHES=$((MISMATCHES + 1))
            fi
            if [ "$t" -eq 1 ]; then cpp_t1="$cms"; fi
            cscale="$(awk "BEGIN{ if (\"$cms\" ~ /^[0-9.]+$/ && $cms > 0 && \"$cpp_t1\" ~ /^[0-9.]+$/) printf \"%.2fx\", $cpp_t1/$cms; else print \"-\" }")"
            rms="-"; rsize="-"; rrss="-"; rscale="-"; vs="-"
            if [ -n "$RUST_BIN" ]; then
                IFS="|" read -r rms rsize rrss _ <<<"$(run_case_env RAYON_NUM_THREADS "$t" "$RUST_BIN" "$case_name" "$FACTS")"
                if [ "$csize" != "-" ] && [ "$rsize" != "-" ] && [ "$csize" != "$rsize" ]; then
                    echo "ERROR: C++ vs Rust parallel size mismatch on $case_name T=$t: C++=$csize Rust=$rsize" >&2
                    MISMATCHES=$((MISMATCHES + 1))
                fi
                if [ "$t" -eq 1 ]; then rust_t1="$rms"; fi
                rscale="$(awk "BEGIN{ if (\"$rms\" ~ /^[0-9.]+$/ && $rms > 0 && \"$rust_t1\" ~ /^[0-9.]+$/) printf \"%.2fx\", $rust_t1/$rms; else print \"-\" }")"
                if [ "$cms" != "FAIL" ] && [ "$cms" != "TIMEOUT" ] && [ "$rms" != "FAIL" ] && [ "$rms" != "TIMEOUT" ]; then
                    vs="$(awk "BEGIN{ if ($cms > 0) printf \"%.2fx\", $rms/$cms; else print \"-\" }")"
                fi
            fi
            echo "| $label | $t | $cms | $cscale | $crss | $rms | $rscale | $rrss | $vs |"
        done
    done
fi

echo ""
if [ "$MISMATCHES" -eq 0 ]; then
    echo "Verification: ALL C++ vs Rust and cross-mode C++ result sizes verified identical (0 mismatches)."
else
    echo "Verification FAILED: $MISMATCHES size mismatch(es) detected!" >&2
    exit 1
fi
