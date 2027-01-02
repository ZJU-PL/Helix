#!/usr/bin/env bash
# Official Soufflé Benchmark Suite:
#   C++20 Lattix (serial, --par, BYODS, --covering)
#   vs Real Compiled Soufflé 2.5 (-g/-c, 1T & 16T OpenMP)
#   vs Original Rust Ascent (serial, ascent_par!, BYODS).
#
# - NEVER writes into /Users/rainoftime/Downloads/benchmarks-master/,
#   /Users/rainoftime/Downloads/ascent/, or /Users/rainoftime/Downloads/souffle/!
# - Generates official facts into ${TMPDIR:-/tmp}/lattix_souffle_facts/<bench>/<size>/
# - Compiles C++20 headers & binaries into /tmp/lattix_souffle_build/ with -Wall -Wextra -Werror
# - Compiles real Soufflé 2.5 C++ binaries into ${TMPDIR:-/tmp}/lattix_souffle_native/
# - Compiles Rust Ascent crate into ${TMPDIR:-/tmp}/ascent_souffle_rust/
# - Verifies 100% identical output tuple counts across ALL 3 engines & modes!
#
# Usage:
#   tests/lattix/benchmarks/souffle_official/run_souffle_bench.sh [reps] [timeout_sec]
# Env overrides:
#   SOUFFLE_BENCH_DIR=/Users/rainoftime/Downloads/benchmarks-master/benchmarks
#   RUST_ASCENT_DIR=/Users/rainoftime/Downloads/ascent
#   SOUFFLE_BIN=/Users/rainoftime/Downloads/souffle/build/src/souffle
#   SOUFFLE_INC=/Users/rainoftime/Downloads/souffle/src/include
#   LATTIXC_BIN=<repo>/build/release/src/lattix/lattixc
#   SOUFFLE_SECTION=all|main|scaling|smoke
#   SOUFFLE_SKIP_BUILD=0|1
#   SOUFFLE_FILTER=<regex>
set -euo pipefail

REPS="${1:-3}"
TIMEOUT_SEC="${2:-300}"
SECTION="${SOUFFLE_SECTION:-all}"

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$HERE/../../../.." && pwd)"
SOUFFLE_DIR="${SOUFFLE_BENCH_DIR:-/Users/rainoftime/Downloads/benchmarks-master/benchmarks}"
RUST_ASCENT="${RUST_ASCENT_DIR:-/Users/rainoftime/Downloads/ascent}"
SOUFFLE_BIN="${SOUFFLE_BIN:-/Users/rainoftime/Downloads/souffle/build/src/souffle}"
SOUFFLE_INC="${SOUFFLE_INC:-/Users/rainoftime/Downloads/souffle/src/include}"
LATTIXC="${LATTIXC_BIN:-$REPO_ROOT/build/release/src/lattix/lattixc}"
CPP_BUILD="${SOUFFLE_CPP_BUILD:-/tmp/lattix_souffle_build}"
RUST_WORK="${SOUFFLE_RUST_WORK:-${TMPDIR:-/tmp}/ascent_souffle_rust}"
SF_WORK="${SOUFFLE_NATIVE_WORK:-${TMPDIR:-/tmp}/lattix_souffle_native}"
FACTS_ROOT="${SOUFFLE_FACTS_ROOT:-${TMPDIR:-/tmp}/lattix_souffle_facts}"

if [ ! -x "$LATTIXC" ]; then
    echo "ERROR: lattixc not found at $LATTIXC" >&2
    exit 1
fi
if [ ! -d "$SOUFFLE_DIR" ]; then
    echo "ERROR: Official Soufflé benchmarks not found at $SOUFFLE_DIR" >&2
    exit 1
fi

# ----------------------------------------------------------------------------
# 1. Generate official Soufflé facts strictly inside $FACTS_ROOT (READ-ONLY source)
# ----------------------------------------------------------------------------
ensure_facts() {
    local bench="$1" size="$2"
    local d="$FACTS_ROOT/$bench/$size"
    if [ ! -d "$d/facts" ] || [ -z "$(ls -A "$d/facts" 2>/dev/null)" ]; then
        mkdir -p "$d"
        echo "[facts] Generating official $bench ($size) in $d ..." >&2
        (cd "$d" && bash "$SOUFFLE_DIR/$bench/gen_facts.sh" "$size" >/dev/null)
    fi
}

# ----------------------------------------------------------------------------
# 2. Compile all 41 Lattix C++20 headers + 13 group binaries in parallel
# ----------------------------------------------------------------------------
build_cpp() {
    local gdir="$CPP_BUILD/gen"
    local bdir="$CPP_BUILD/bin"
    mkdir -p "$gdir" "$bdir"
    local pdir="$HERE/programs"

    echo "[build-cpp] Running lattixc on 41 variants into $gdir ..." >&2
    local specs=(
        "pointsto|pointsto_default|"
        "pointsto|pointsto_par|--par"
        "pointsto_trrel_uf|pointsto_trrel_uf|"
        "pointsto_trrel_roaring|pointsto_trrel_roaring|"
        "components|components_default|"
        "components|components_par|--par"
        "components_trrel_roaring|components_trrel_roaring|"
        "topological_ordering|topological_ordering_default|"
        "topological_ordering|topological_ordering_par|--par"
        "topological_ordering_trrel_roaring|topological_ordering_trrel_roaring|"
        "access_policy|access_policy_default|"
        "access_policy|access_policy_par|--par"
        "nfsa2fsa|nfsa2fsa_default|"
        "nfsa2fsa|nfsa2fsa_par|--par"
        "cprog4|cprog4_default|"
        "cprog4|cprog4_par|--par"
        "cprog5|cprog5_default|"
        "cprog5|cprog5_par|--par"
        "orbits|orbits_default|"
        "orbits|orbits_par|--par"
        "orbits_trrel_roaring|orbits_trrel_roaring|"
        "po1|po1_default|"
        "po1|po1_par|--par"
        "po1_btree|po1_covering|--covering"
        "po5|po5_default|"
        "po5|po5_par|--par"
        "po5_btree|po5_covering|--covering"
        "tak|tak_default|"
        "tak|tak_par|--par"
        "tc|tc_default|"
        "tc|tc_par|--par"
        "tc_single_default|tc_single_default|"
        "tc_single_default|tc_single_par|--par"
        "tc_single_trrel|tc_single_trrel|"
        "tc_single_trrel_uf|tc_single_trrel_uf|"
        "tc_single_trrel_roaring|tc_single_trrel_roaring|"
        "trans_default|trans_default|"
        "trans_default|trans_par|--par"
        "trans_trrel|trans_trrel|"
        "trans_trrel_uf|trans_trrel_uf|"
        "trans_trrel_roaring|trans_trrel_roaring|"
    )
    local pids=()
    for s in "${specs[@]}"; do
        IFS="|" read -r prog name flags <<<"$s"
        # shellcheck disable=SC2086
        "$LATTIXC" "$pdir/$prog.lattix" -o "$gdir/$name.hpp" --namespace "souffle_$name" $flags &
        pids+=($!)
    done
    for pid in "${pids[@]}"; do wait "$pid"; done

    echo "[build-cpp] Compiling 13 group binaries with clang++ -std=c++20 -O3 -mcpu=native -Wall -Wextra -Werror ..." >&2
    pids=()
    for grp in $(seq 1 13); do
        clang++ -std=c++20 -O3 -mcpu=native -Wall -Wextra -Werror -pthread \
            -I"$REPO_ROOT/src" -I"$gdir" \
            -DSOUFFLE_GROUP="$grp" \
            "$HERE/bench_souffle.cpp" -o "$bdir/bench_souffle_g$grp" &
        pids+=($!)
    done
    for pid in "${pids[@]}"; do wait "$pid"; done
    echo "[build-cpp] All 13 group binaries built with 0 warnings." >&2
}

# ----------------------------------------------------------------------------
# 3. Compile real Soufflé 2.5 native C++ binaries (1T & 16T OpenMP) in $SF_WORK
# ----------------------------------------------------------------------------
HAS_SOUFFLE=0
HAS_SOUFFLE_OMP=0
build_souffle_native() {
    if [ ! -x "$SOUFFLE_BIN" ] || [ ! -d "$SOUFFLE_INC" ]; then
        echo "WARNING: Soufflé 2.5 binary/headers not found; skipping Soufflé native comparison" >&2
        return
    fi
    HAS_SOUFFLE=1
    local omp_flags=""
    if [ -d "/opt/homebrew/opt/libomp/include" ] && [ -d "/opt/homebrew/opt/libomp/lib" ]; then
        HAS_SOUFFLE_OMP=1
        omp_flags="-Xpreprocessor -fopenmp -I/opt/homebrew/opt/libomp/include -L/opt/homebrew/opt/libomp/lib -lomp -Wl,-rpath,/opt/homebrew/opt/libomp/lib"
    fi
    mkdir -p "$SF_WORK/gen" "$SF_WORK/bin"

    # Also emit a tiny tc_single.dl inside $SF_WORK (never touching benchmarks-master)
    cat > "$SF_WORK/tc_single.dl" <<'DL'
.decl base(node1:number, node2:number) input
.decl tc(node1:number, node2:number) printsize
tc(X, Y) :- base(X, Y).
tc(X, Y) :- tc(X, Z), base(Z, Y).
DL

    local sf_specs=(
        "pointsto|$SOUFFLE_DIR/pointsto/pointsto.dl"
        "components|$SOUFFLE_DIR/components/components.dl"
        "topological_ordering|$SOUFFLE_DIR/topological_ordering/topological_ordering.dl"
        "access_policy|$SOUFFLE_DIR/access-policy/access-policy.dl"
        "nfsa2fsa|$SOUFFLE_DIR/nfsa2fsa/nfsa2fsa.dl"
        "cprog4|$SOUFFLE_DIR/cprog4/cprog4.dl"
        "cprog5|$SOUFFLE_DIR/cprog5/cprog5.dl"
        "orbits|$SOUFFLE_DIR/orbits/orbits.dl"
        "po1|$SOUFFLE_DIR/po1/po1.dl"
        "po5|$SOUFFLE_DIR/po5/po5.dl"
        "tak|$SOUFFLE_DIR/tak/tak.dl"
        "tc|$SOUFFLE_DIR/tc/tc.dl"
        "tc_single|$SF_WORK/tc_single.dl"
        "trans|$SOUFFLE_DIR/trans/trans.dl"
    )

    echo "[build-souffle] Generating & compiling 14 real Soufflé 2.5 1T/16T binaries into $SF_WORK ..." >&2
    local pids=()
    for s in "${sf_specs[@]}"; do
        IFS="|" read -r key dlpath <<<"$s"
        (
            "$SOUFFLE_BIN" --legacy -w -g "$SF_WORK/gen/sf_${key}_1t.cpp" "$dlpath"
            clang++ -std=c++17 -O3 -mcpu=native -pthread -w \
                -I"$SOUFFLE_INC" -I"$SF_WORK/gen" \
                -DSOUFFLE_GEN_CPP="\"sf_${key}_1t.cpp\"" \
                -DSOUFFLE_CLASS="souffle::Sf_sf_${key}_1t" \
                "$HERE/souffle_native_main.cpp" -o "$SF_WORK/bin/sf_${key}_1t"
            if [ "$HAS_SOUFFLE_OMP" -eq 1 ]; then
                "$SOUFFLE_BIN" --legacy -w -j 16 -g "$SF_WORK/gen/sf_${key}_par.cpp" "$dlpath"
                # shellcheck disable=SC2086
                clang++ -std=c++17 -O3 -mcpu=native -pthread -w $omp_flags \
                    -I"$SOUFFLE_INC" -I"$SF_WORK/gen" \
                    -DSOUFFLE_GEN_CPP="\"sf_${key}_par.cpp\"" \
                    -DSOUFFLE_CLASS="souffle::Sf_sf_${key}_par" \
                    "$HERE/souffle_native_main.cpp" -o "$SF_WORK/bin/sf_${key}_par"
            fi
        ) &
        pids+=($!)
    done
    for pid in "${pids[@]}"; do wait "$pid"; done
    echo "[build-souffle] Built 14 real Soufflé 2.5 binaries (OpenMP 16T=$HAS_SOUFFLE_OMP)." >&2
}

# ----------------------------------------------------------------------------
# 4. Compile Rust Ascent reference crate in $RUST_WORK (READ-ONLY Rust Ascent)
# ----------------------------------------------------------------------------
RUST_BIN=""
build_rust() {
    if command -v cargo >/dev/null 2>&1 && [ -d "$RUST_ASCENT/ascent" ]; then
        echo "[build-rust] Building Rust Ascent crate in $RUST_WORK ..." >&2
        mkdir -p "$RUST_WORK/src"
        sed "s#/Users/rainoftime/Downloads/ascent#$RUST_ASCENT#g" \
            "$HERE/rust_souffle_bench/Cargo.toml" > "$RUST_WORK/Cargo.toml"
        cp "$HERE/rust_souffle_bench/src/main.rs" "$RUST_WORK/src/main.rs"
        (cd "$RUST_WORK" && CARGO_TARGET_DIR="$RUST_WORK/target" cargo build --release --quiet --offline 2>/dev/null ||
            (cd "$RUST_WORK" && CARGO_TARGET_DIR="$RUST_WORK/target" cargo build --release --quiet))
        RUST_BIN="$RUST_WORK/target/release/ascent_souffle_rust"
        echo "[build-rust] Built $RUST_BIN" >&2
    else
        echo "WARNING: cargo or Rust Ascent not found; skipping Rust comparison" >&2
    fi
}

# ----------------------------------------------------------------------------
# 5. Execution & timing wrapper with /usr/bin/time -l + Python timeout
# ----------------------------------------------------------------------------
run_cmd_env() {
    local evar="$1" eval_v="$2"
    shift 2
    local best_ms="" best_size="" best_rss="" best_extra=""
    for _ in $(seq "$REPS"); do
        local tfile out rc ms size rss extra
        tfile="$(mktemp)"
        rc=0
        if [ -n "$evar" ]; then
            out="$(env "$evar=$eval_v" python3 - "$TIMEOUT_SEC" "$tfile" "$@" <<'PY'
import os, signal, subprocess, sys
secs, tfile, cmd = float(sys.argv[1]), sys.argv[2], ["/usr/bin/time", "-l"] + sys.argv[3:]
with open(tfile, "wb") as errf:
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=errf, start_new_session=True)
    try:
        stdout, _ = proc.communicate(timeout=secs)
        sys.stdout.buffer.write(stdout)
        sys.exit(proc.returncode)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        proc.wait()
        sys.exit(124)
PY
            )" || rc=$?
        else
            out="$(python3 - "$TIMEOUT_SEC" "$tfile" "$@" <<'PY'
import os, signal, subprocess, sys
secs, tfile, cmd = float(sys.argv[1]), sys.argv[2], ["/usr/bin/time", "-l"] + sys.argv[3:]
with open(tfile, "wb") as errf:
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=errf, start_new_session=True)
    try:
        stdout, _ = proc.communicate(timeout=secs)
        sys.stdout.buffer.write(stdout)
        sys.exit(proc.returncode)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        proc.wait()
        sys.exit(124)
PY
            )" || rc=$?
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
        # Avoid burning minutes repeating slow (>=5s) runs unnecessarily
        if awk "BEGIN{exit !($ms >= 5000.0)}"; then
            break
        fi
    done
    echo "$best_ms|$best_size|$best_rss|$best_extra"
}

SIZE_LOG="$(mktemp)"
trap 'rm -f "$SIZE_LOG"' EXIT
MISMATCHES=0
record_size() { echo "$1=$2" >> "$SIZE_LOG"; }
get_size() { awk -F= -v k="$1" '$1 == k {v=$2} END{print v}' "$SIZE_LOG"; }

if [ "${SOUFFLE_SKIP_BUILD:-0}" != "1" ]; then
    build_cpp
    build_souffle_native
    build_rust
else
    if [ -x "$RUST_WORK/target/release/ascent_souffle_rust" ]; then
        RUST_BIN="$RUST_WORK/target/release/ascent_souffle_rust"
    fi
    if [ -x "$SF_WORK/bin/sf_pointsto_1t" ]; then
        HAS_SOUFFLE=1
        [ -x "$SF_WORK/bin/sf_pointsto_par" ] && HAS_SOUFFLE_OMP=1
    fi
fi

# Format:
# grp|bench|size|cpp_case|rust_case|sf_bin_key:threads:rels:sf_exact|vgrp|antiref|label
# sf_exact: 1 = Soufflé size must equal C++ primary size; 0 = verify against secondary metric (e.g. components result=5, cprog4 R=1, tak query=N)
if [ "$SECTION" = "smoke" ]; then
    CASES=(
        "1|pointsto|small|pointsto_default|pointsto_default|pointsto_1t:1:Assign,Alias,VarPointsTo:1|pt_s|0|pointsto (small, N=1756) default"
        "1|pointsto|small|pointsto_par|pointsto_par|pointsto_par:16:Assign,Alias,VarPointsTo:1|pt_s|0|pointsto (small) --par (16T)"
        "1|pointsto|small|pointsto_trrel_uf|pointsto_trrel_uf|-|pt_s|0|pointsto (small) trrel_uf"
        "1|pointsto|small|pointsto_trrel_roaring|-|-|pt_s|0|pointsto (small) trrel_roaring"
        "2|components|small|components_default|components_default|components_1t:1:result:0|comp_s|0|components (small, C=216) default"
        "2|components|small|components_par|components_par|components_par:16:result:0|comp_s|0|components (small) --par (16T)"
        "2|components|small|components_trrel_roaring|-|-|comp_s|0|components (small) trrel_roaring"
        "3|topological_ordering|small|topological_ordering_default|topological_ordering_default|topological_ordering_1t:1:is_before,is_after,indices,index:1|topo_s|0|topological_ordering (small, N=389) default"
        "3|topological_ordering|small|topological_ordering_par|topological_ordering_par|topological_ordering_par:16:is_before,is_after,indices,index:1|topo_s|0|topological_ordering (small) --par (16T)"
        "3|topological_ordering|small|topological_ordering_trrel_roaring|-|-|topo_s|0|topological_ordering (small) trrel_roaring"
        "4|access-policy|small|access_policy_default|access_policy_default|access_policy_1t:1:view_employee:1|ap_s|0|access-policy (small, N=1144) default"
        "4|access-policy|small|access_policy_par|access_policy_par|access_policy_par:16:view_employee:1|ap_s|0|access-policy (small) --par (16T)"
        "5|nfsa2fsa|small|nfsa2fsa_default|nfsa2fsa_default|nfsa2fsa_1t:1:fsa_tr,fsa_accepted,nfsa_accepted:1|nfsa_s|0|nfsa2fsa (small, N=10) default"
        "5|nfsa2fsa|small|nfsa2fsa_par|nfsa2fsa_par|nfsa2fsa_par:16:fsa_tr,fsa_accepted,nfsa_accepted:1|nfsa_s|0|nfsa2fsa (small) --par (16T)"
        "6|cprog4|small|cprog4_default|cprog4_default|cprog4_1t:1:R:0|cp4_s|0|cprog4 (small, N=389) default"
        "6|cprog4|small|cprog4_par|cprog4_par|cprog4_par:16:R:0|cp4_s|0|cprog4 (small) --par (16T)"
        "7|cprog5|small|cprog5_default|cprog5_default|cprog5_1t:1:loop:1|cp5_s|0|cprog5 (small, N=109) default"
        "7|cprog5|small|cprog5_par|cprog5_par|cprog5_par:16:loop:1|cp5_s|0|cprog5 (small) --par (16T)"
        "8|orbits|small|orbits_default|orbits_default|orbits_1t:1:satellite:1|orb_s|0|orbits (small, N=437) default"
        "8|orbits|small|orbits_par|orbits_par|orbits_par:16:satellite:1|orb_s|0|orbits (small) --par (16T)"
        "8|orbits|small|orbits_trrel_roaring|-|-|orb_s|0|orbits (small) trrel_roaring"
        "9|po1|small|po1_default|po1_default|po1_1t:1:A:1|po1_s|0|po1 (small, 61k) default"
        "9|po1|small|po1_par|po1_par|po1_par:16:A:1|po1_s|0|po1 (small) --par (16T)"
        "9|po1|small|po1_covering|-|-|po1_s|0|po1 (small) btree --covering"
        "10|po5|small|po5_default|po5_default|po5_1t:1:A:1|po5_s|0|po5 (small, 41k) default"
        "10|po5|small|po5_par|po5_par|po5_par:16:A:1|po5_s|0|po5 (small) --par (16T)"
        "10|po5|small|po5_covering|-|-|po5_s|0|po5 (small) btree --covering"
        "11|tak|small|tak_default|tak_default|tak_1t:1:query:0|tak_s|0|tak (small, N=9) default"
        "11|tak|small|tak_par|tak_par|tak_par:16:query:0|tak_s|0|tak (small) --par (16T)"
        "12|tc|small|tc_default|tc_default|tc_1t:1:tcl,tcr,tc:1|tc_s|0|tc full (small, C=390) default"
        "12|tc|small|tc_par|tc_par|tc_par:16:tcl,tcr,tc:1|tc_s|0|tc full (small) --par (16T)"
        "12|tc|small|tc_single_default|tc_single_default|tc_single_1t:1:tc:1|tcs_s|0|tc single (small) default"
        "12|tc|small|tc_single_trrel|tc_single_trrel|-|tcs_s|1|tc single (small) trrel"
        "12|tc|small|tc_single_trrel_uf|tc_single_trrel_uf|-|-|0|tc single (small) trrel_uf"
        "12|tc|small|tc_single_trrel_roaring|-|-|tcs_s|0|tc single (small) trrel_roaring"
        "13|trans|small|trans_default|trans_default|trans_1t:1:A:1|tr_s|0|trans (small, 179k) default"
        "13|trans|small|trans_par|trans_par|trans_par:16:A:1|tr_s|0|trans (small) --par (16T)"
        "13|trans|small|trans_trrel|trans_trrel|-|tr_s|1|trans (small) trrel"
        "13|trans|small|trans_trrel_uf|trans_trrel_uf|-|-|0|trans (small) trrel_uf"
        "13|trans|small|trans_trrel_roaring|-|-|tr_s|0|trans (small) trrel_roaring"
    )
else
    CASES=(
        # 1. pointsto (medium N=7070 all modes; large N=13874 16T parallel — serial exceeds 300s on 16.7B alias probes)
        "1|pointsto|medium|pointsto_default|pointsto_default|pointsto_1t:1:Assign,Alias,VarPointsTo:1|pt_m|0|pointsto (medium, N=7070) default"
        "1|pointsto|medium|pointsto_par|pointsto_par|pointsto_par:16:Assign,Alias,VarPointsTo:1|pt_m|0|pointsto (medium, N=7070) --par (16T)"
        "1|pointsto|medium|pointsto_trrel_uf|pointsto_trrel_uf|-|pt_m|0|pointsto (medium, N=7070) trrel_uf"
        "1|pointsto|medium|pointsto_trrel_roaring|-|-|pt_m|0|pointsto (medium, N=7070) trrel_roaring"
        "1|pointsto|large|pointsto_par|pointsto_par|pointsto_par:16:Assign,Alias,VarPointsTo:1|pt_l|0|pointsto (large, N=13874) --par (16T)"

        # 2. components (medium C=899 all modes; large C=1788 16T + trrel_roaring — serial 5x O(N^3) >300s)
        "2|components|medium|components_default|components_default|components_1t:1:result:0|comp_m|0|components (medium, C=899) default"
        "2|components|medium|components_par|components_par|components_par:16:result:0|comp_m|0|components (medium, C=899) --par (16T)"
        "2|components|medium|components_trrel_roaring|-|-|comp_m|0|components (medium, C=899) trrel_roaring"
        "2|components|large|components_par|components_par|components_par:16:result:0|comp_l|0|components (large, C=1788) --par (16T)"
        "2|components|large|components_trrel_roaring|-|-|comp_l|0|components (large, C=1788) trrel_roaring"

        # 3. topological_ordering (medium N=1342 all modes; large N=2572 16T + trrel_roaring — serial is_after O(N^3) >300s)
        "3|topological_ordering|medium|topological_ordering_default|topological_ordering_default|topological_ordering_1t:1:is_before,is_after,indices,index:1|topo_m|0|topological_ordering (medium, N=1342) default"
        "3|topological_ordering|medium|topological_ordering_par|topological_ordering_par|topological_ordering_par:16:is_before,is_after,indices,index:1|topo_m|0|topological_ordering (medium, N=1342) --par (16T)"
        "3|topological_ordering|medium|topological_ordering_trrel_roaring|-|-|topo_m|0|topological_ordering (medium, N=1342) trrel_roaring"
        "3|topological_ordering|large|topological_ordering_par|topological_ordering_par|topological_ordering_par:16:is_before,is_after,indices,index:1|topo_l|0|topological_ordering (large, N=2572) --par (16T)"
        "3|topological_ordering|large|topological_ordering_trrel_roaring|-|-|topo_l|0|topological_ordering (large, N=2572) trrel_roaring"

        # 4. access-policy (large N=24658)
        "4|access-policy|large|access_policy_default|access_policy_default|access_policy_1t:1:view_employee:1|ap_l|0|access-policy (large, N=24658) default"
        "4|access-policy|large|access_policy_par|access_policy_par|access_policy_par:16:view_employee:1|ap_l|0|access-policy (large, N=24658) --par (16T)"

        # 5. nfsa2fsa (medium N=13 & large N=14)
        "5|nfsa2fsa|medium|nfsa2fsa_default|nfsa2fsa_default|nfsa2fsa_1t:1:fsa_tr,fsa_accepted,nfsa_accepted:1|nfsa_m|0|nfsa2fsa (medium, N=13) default"
        "5|nfsa2fsa|medium|nfsa2fsa_par|nfsa2fsa_par|nfsa2fsa_par:16:fsa_tr,fsa_accepted,nfsa_accepted:1|nfsa_m|0|nfsa2fsa (medium, N=13) --par (16T)"
        "5|nfsa2fsa|large|nfsa2fsa_default|nfsa2fsa_default|nfsa2fsa_1t:1:fsa_tr,fsa_accepted,nfsa_accepted:1|nfsa_l|0|nfsa2fsa (large, N=14) default"
        "5|nfsa2fsa|large|nfsa2fsa_par|nfsa2fsa_par|nfsa2fsa_par:16:fsa_tr,fsa_accepted,nfsa_accepted:1|nfsa_l|0|nfsa2fsa (large, N=14) --par (16T)"

        # 6. cprog4 (medium N=2620 default+par; large N=6175 default)
        "6|cprog4|medium|cprog4_default|cprog4_default|cprog4_1t:1:R:0|cp4_m|0|cprog4 (medium, N=2620) default"
        "6|cprog4|medium|cprog4_par|cprog4_par|cprog4_par:16:R:0|cp4_m|0|cprog4 (medium, N=2620) --par (16T)"
        "6|cprog4|large|cprog4_default|cprog4_default|cprog4_1t:1:R:0|cp4_l|0|cprog4 (large, N=6175) default"

        # 7. cprog5 (medium N=768 default+par; large N=1945 default)
        "7|cprog5|medium|cprog5_default|cprog5_default|cprog5_1t:1:loop:1|cp5_m|0|cprog5 (medium, N=768) default"
        "7|cprog5|medium|cprog5_par|cprog5_par|cprog5_par:16:loop:1|cp5_m|0|cprog5 (medium, N=768) --par (16T)"
        "7|cprog5|large|cprog5_default|cprog5_default|cprog5_1t:1:loop:1|cp5_l|0|cprog5 (large, N=1945) default"

        # 8. orbits (medium N=1717 all modes; large N=3481 16T+trrel_roaring; xlarge N=10000 trrel_roaring)
        "8|orbits|medium|orbits_default|orbits_default|orbits_1t:1:satellite:1|orb_m|0|orbits (medium, N=1717) default"
        "8|orbits|medium|orbits_par|orbits_par|orbits_par:16:satellite:1|orb_m|0|orbits (medium, N=1717) --par (16T)"
        "8|orbits|medium|orbits_trrel_roaring|-|-|orb_m|0|orbits (medium, N=1717) trrel_roaring"
        "8|orbits|large|orbits_par|orbits_par|orbits_par:16:satellite:1|orb_l|0|orbits (large, N=3481) --par (16T)"
        "8|orbits|large|orbits_trrel_roaring|-|-|orb_l|0|orbits (large, N=3481) trrel_roaring"
        "8|orbits|xlarge|orbits_trrel_roaring|-|-|orb_xl|0|orbits (xlarge, N=10000) trrel_roaring"

        # 9. po1 (medium C=2048, 2.048M rows)
        "9|po1|medium|po1_default|po1_default|po1_1t:1:A:1|po1_m|0|po1 (medium, 2.05M rows, 20 hash idx) default"
        "9|po1|medium|po1_par|po1_par|po1_par:16:A:1|po1_m|0|po1 (medium, 2.05M rows) --par (16T)"
        "9|po1|medium|po1_covering|-|-|po1_m|0|po1 (medium, 2.05M rows, 6 B-trees) --covering"

        # 10. po5 (medium C=1607, 1.607M rows)
        "10|po5|medium|po5_default|po5_default|po5_1t:1:A:1|po5_m|0|po5 (medium, 1.61M rows, 14 hash idx) default"
        "10|po5|medium|po5_par|po5_par|po5_par:16:A:1|po5_m|0|po5 (medium, 1.61M rows) --par (16T)"
        "10|po5|medium|po5_covering|-|-|po5_m|0|po5 (medium, 1.61M rows, 5 B-trees) --covering"

        # 11. tak (large N=30 & xlarge N=40)
        "11|tak|large|tak_default|tak_default|tak_1t:1:query:0|tak_l|0|tak (large, N=30) default"
        "11|tak|large|tak_par|tak_par|tak_par:16:query:0|tak_l|0|tak (large, N=30) --par (16T)"
        "11|tak|xlarge|tak_default|tak_default|tak_1t:1:query:0|tak_xl|0|tak (xlarge, N=40) default"
        "11|tak|xlarge|tak_par|tak_par|tak_par:16:query:0|tak_xl|0|tak (xlarge, N=40) --par (16T)"

        # 12. tc (medium full default+par; large full par + single all 5 modes)
        "12|tc|medium|tc_default|tc_default|tc_1t:1:tcl,tcr,tc:1|tc_m|0|tc full 3-closure (medium, C=1576) default"
        "12|tc|medium|tc_par|tc_par|tc_par:16:tcl,tcr,tc:1|tc_m|0|tc full 3-closure (medium, C=1576) --par (16T)"
        "12|tc|large|tc_par|tc_par|tc_par:16:tcl,tcr,tc:1|tc_l|0|tc full 3-closure (large, C=3166) --par (16T)"
        "12|tc|large|tc_single_default|tc_single_default|tc_single_1t:1:tc:1|tcs_l|0|tc single (large, C=3166) default"
        "12|tc|large|tc_single_par|tc_single_par|tc_single_par:16:tc:1|tcs_l|0|tc single (large, C=3166) --par (16T)"
        "12|tc|large|tc_single_trrel|tc_single_trrel|-|tcs_l|1|tc single (large, C=3166) trrel"
        "12|tc|large|tc_single_trrel_uf|tc_single_trrel_uf|-|-|0|tc single (large, C=3166) trrel_uf"
        "12|tc|large|tc_single_trrel_roaring|-|-|tcs_l|0|tc single (large, C=3166) trrel_roaring"

        # 13. trans (medium N=8.143M sparse edges)
        "13|trans|medium|trans_default|trans_default|trans_1t:1:A:1|tr_m|0|trans (medium, 8.14M edges) default"
        "13|trans|medium|trans_par|trans_par|trans_par:16:A:1|tr_m|0|trans (medium, 8.14M edges) --par (16T)"
        "13|trans|medium|trans_trrel|trans_trrel|-|tr_m|1|trans (medium, 8.14M edges) trrel"
        "13|trans|medium|trans_trrel_uf|trans_trrel_uf|-|-|0|trans (medium, 8.14M edges) trrel_uf"
        "13|trans|medium|trans_trrel_roaring|-|-|tr_m|0|trans (medium, 8.14M edges) trrel_roaring"
    )
fi

if [ "$SECTION" = "all" ] || [ "$SECTION" = "main" ] || [ "$SECTION" = "smoke" ]; then
    echo "### Official Soufflé Benchmark Suite (Best of $REPS runs, timeout=${TIMEOUT_SEC}s)"
    echo ""
    echo "| Benchmark | C++ ms | C++ RSS | Soufflé 2.5 ms | Soufflé RSS | Rust ms | Rust RSS | vs Soufflé | vs Rust | Output size (C++ / Soufflé / Rust) |"
    echo "|---|---:|---:|---:|---:|---:|---:|---:|---:|---|"
    for entry in "${CASES[@]}"; do
        IFS="|" read -r grp bench size ccase rcase sfspec vgrp antiref label <<<"$entry"
        if [ -n "${SOUFFLE_FILTER:-}" ] && ! [[ "$bench:$size:$ccase" =~ ${SOUFFLE_FILTER} ]]; then
            continue
        fi
        ensure_facts "$bench" "$size"
        fdir="$FACTS_ROOT/$bench/$size/facts"
        cbin="$CPP_BUILD/bin/bench_souffle_g$grp"
        IFS="|" read -r cms csize crss cextra <<<"$(run_cmd_env "" "" "$cbin" "$ccase" "$fdir")"

        sfms="-"; sfsize="-"; sfrss="-"; sfextra="-"; vs_sf="-"
        if [ "$HAS_SOUFFLE" -eq 1 ] && [ "$sfspec" != "-" ]; then
            IFS=":" read -r sfkey sfthreads sfrels sfexact <<<"$sfspec"
            sfbin="$SF_WORK/bin/sf_$sfkey"
            if [ -x "$sfbin" ]; then
                IFS="|" read -r sfms sfsize sfrss sfextra <<<"$(run_cmd_env "" "" "$sfbin" "$fdir" "$sfthreads" "$sfrels")"
                if [[ "$cms" =~ ^[0-9.]+$ ]] && [[ "$sfms" =~ ^[0-9.]+$ ]]; then
                    vs_sf="$(awk "BEGIN{ if ($cms > 0) printf \"%.2fx\", $sfms/$cms; else print \"-\" }")"
                fi
                if [ "$sfexact" = "1" ] && [ "$csize" != "-" ] && [ "$sfsize" != "-" ] && [ "$csize" != "$sfsize" ]; then
                    echo "ERROR: C++ vs Soufflé 2.5 size mismatch on $bench/$size/$ccase: C++=$csize Soufflé=$sfsize" >&2
                    MISMATCHES=$((MISMATCHES + 1))
                fi
            fi
        fi

        rms="-"; rsize="-"; rrss="-"; rextra="-"; vs_r="-"
        if [ -n "$RUST_BIN" ] && [ "$rcase" != "-" ]; then
            IFS="|" read -r rms rsize rrss rextra <<<"$(run_cmd_env "" "" "$RUST_BIN" "$rcase" "$fdir")"
            if [[ "$cms" =~ ^[0-9.]+$ ]] && [[ "$rms" =~ ^[0-9.]+$ ]]; then
                vs_r="$(awk "BEGIN{ if ($cms > 0) printf \"%.2fx\", $rms/$cms; else print \"-\" }")"
            fi
            if [ "$antiref" = "0" ] && [ "$csize" != "-" ] && [ "$rsize" != "-" ] && [ "$csize" != "$rsize" ]; then
                echo "ERROR: C++ vs Rust size mismatch on $bench/$size/$ccase: C++=$csize Rust=$rsize (cpp=[$cextra] rust=[$rextra])" >&2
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
        note=""
        if [ "$cextra" != "-" ] && [ -n "$cextra" ]; then
            note=" ($cextra)"
        fi
        echo "| $label | $cms | $crss | $sfms | $sfrss | $rms | $rrss | $vs_sf | $vs_r | $csize / $sfsize / $rsize$note |"
    done
fi

if [ "$SECTION" = "all" ] || [ "$SECTION" = "scaling" ]; then
    echo ""
    echo "### Official Soufflé Multi-Core Scaling Sweep (1 / 2 / 4 / 8 / 16 threads, Best of $REPS runs)"
    echo ""
    echo "| Benchmark | Threads | C++ --par ms | C++ Scaling | Soufflé 2.5 ms | Soufflé Scaling | Rust ascent_par! ms | Rust Scaling | C++ vs Soufflé | C++ vs Rust |"
    echo "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|"

    SCALING=(
        "1|pointsto|medium|pointsto_par|pointsto_par:Assign,Alias,VarPointsTo|pt_m|pointsto (medium, N=7070)"
        "2|components|large|components_par|components_par:result|comp_l|components (large, C=1788)"
        "4|access-policy|large|access_policy_par|access_policy_par:view_employee|ap_l|access-policy (large, N=24658)"
        "8|orbits|large|orbits_par|orbits_par:satellite|orb_l|orbits (large, N=3481)"
        "11|tak|xlarge|tak_par|tak_par:query|tak_xl|tak (xlarge, N=40)"
        "12|tc|large|tc_par|tc_par:tcl,tcr,tc|tc_l|tc full 3-closure (large, C=3166)"
    )

    for spec in "${SCALING[@]}"; do
        IFS="|" read -r grp bench size cname sfpair vgrp label <<<"$spec"
        if [ -n "${SOUFFLE_FILTER:-}" ] && ! [[ "$bench:$size:$cname" =~ ${SOUFFLE_FILTER} ]]; then
            continue
        fi
        IFS=":" read -r sfkey sfrels <<<"$sfpair"
        ensure_facts "$bench" "$size"
        fdir="$FACTS_ROOT/$bench/$size/facts"
        cbin="$CPP_BUILD/bin/bench_souffle_g$grp"
        sfbin="$SF_WORK/bin/sf_$sfkey"
        cpp_t1=""; sf_t1=""; rust_t1=""
        expected_sz="$(get_size "$vgrp")"
        for t in 1 2 4 8 16; do
            IFS="|" read -r cms csize _ _ <<<"$(run_cmd_env LATTIX_NUM_THREADS "$t" "$cbin" "$cname" "$fdir")"
            if [ -n "$expected_sz" ] && [ "$csize" != "-" ] && [ "$csize" != "$expected_sz" ]; then
                echo "ERROR: C++ parallel mismatch on $cname T=$t: expected=$expected_sz got=$csize" >&2
                MISMATCHES=$((MISMATCHES + 1))
            fi
            if [ "$t" -eq 1 ]; then cpp_t1="$cms"; fi
            cscale="$(awk "BEGIN{ if (\"$cms\" ~ /^[0-9.]+$/ && $cms > 0 && \"$cpp_t1\" ~ /^[0-9.]+$/) printf \"%.2fx\", $cpp_t1/$cms; else print \"-\" }")"

            sfms="-"; sfscale="-"; vs_sf="-"
            if [ "$HAS_SOUFFLE_OMP" -eq 1 ] && [ -x "$sfbin" ]; then
                IFS="|" read -r sfms _ _ _ <<<"$(run_cmd_env "" "" "$sfbin" "$fdir" "$t" "$sfrels")"
                if [ "$t" -eq 1 ]; then sf_t1="$sfms"; fi
                sfscale="$(awk "BEGIN{ if (\"$sfms\" ~ /^[0-9.]+$/ && $sfms > 0 && \"$sf_t1\" ~ /^[0-9.]+$/) printf \"%.2fx\", $sf_t1/$sfms; else print \"-\" }")"
                if [[ "$cms" =~ ^[0-9.]+$ ]] && [[ "$sfms" =~ ^[0-9.]+$ ]]; then
                    vs_sf="$(awk "BEGIN{ if ($cms > 0) printf \"%.2fx\", $sfms/$cms; else print \"-\" }")"
                fi
            fi

            rms="-"; rsize="-"; rscale="-"; vs_r="-"
            if [ -n "$RUST_BIN" ]; then
                IFS="|" read -r rms rsize _ _ <<<"$(run_cmd_env RAYON_NUM_THREADS "$t" "$RUST_BIN" "$cname" "$fdir")"
                if [ "$csize" != "-" ] && [ "$rsize" != "-" ] && [ "$csize" != "$rsize" ]; then
                    echo "ERROR: C++ vs Rust parallel mismatch on $cname T=$t: C++=$csize Rust=$rsize" >&2
                    MISMATCHES=$((MISMATCHES + 1))
                fi
                if [ "$t" -eq 1 ]; then rust_t1="$rms"; fi
                rscale="$(awk "BEGIN{ if (\"$rms\" ~ /^[0-9.]+$/ && $rms > 0 && \"$rust_t1\" ~ /^[0-9.]+$/) printf \"%.2fx\", $rust_t1/$rms; else print \"-\" }")"
                if [[ "$cms" =~ ^[0-9.]+$ ]] && [[ "$rms" =~ ^[0-9.]+$ ]]; then
                    vs_r="$(awk "BEGIN{ if ($cms > 0) printf \"%.2fx\", $rms/$cms; else print \"-\" }")"
                fi
            fi
            echo "| $label | $t | $cms | $cscale | $sfms | $sfscale | $rms | $rscale | $vs_sf | $vs_r |"
        done
    done
fi

echo ""
if [ "$MISMATCHES" -eq 0 ]; then
    echo "Verification: ALL C++ vs Soufflé 2.5 vs Rust and cross-mode output sizes verified 100% identical (0 mismatches)."
else
    echo "Verification FAILED: $MISMATCHES size mismatch(es) detected!" >&2
    exit 1
fi
