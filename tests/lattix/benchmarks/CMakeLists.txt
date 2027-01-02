# XL Industrial-Scale Lattix benchmark suite (-DHELIX_BUILD_LATTIX_BENCHMARKS=ON).
# Covers 7 demanding axes comparing C++20 Lattix vs original Rust Ascent:
#   1. lattix_bench_doop        : Doop-style 1-CFA points-to + on-the-fly call graph (14 rules)
#   2. lattix_bench_points_to   : XL field-sensitive Andersen (340k) + XL Steensgaard (770k, eqrel/ceqrel)
#   3. lattix_bench_wcoj        : XL NPRR Bowtie (2.3B pairs) + XL Scale-Free BA Triangles/4-Cliques/5-Cliques
#   4. lattix_bench_tc          : XL Transitive Closure (22M - 354M closure pairs, multi-GB RSS)
#   5. lattix_bench_lattice_par : XL APSP, XL Multi-Src SSSP, XL Interprocedural ConstProp + 1..16T scaling
#   6. lattix_bench_magic       : XL Magic Sets multi-strata dependency/taint pruning (200k, 1M)
#   7. lattix_bench_covering    : XL Dilworth minimal covering indices (5-col 1.5M x 10 queries -> 3 trees)

if(NOT TARGET Lattix::lattixc OR NOT COMMAND lattix_generate_header)
    message(STATUS "Lattix benchmarks skipped: Lattix::lattixc / lattix_generate_header unavailable")
    return()
endif()

include(CheckCXXCompilerFlag)
set(_lattix_bench_native_flag "")
check_cxx_compiler_flag("-mcpu=native" LATTIX_BENCH_HAS_MCPU_NATIVE)
if(LATTIX_BENCH_HAS_MCPU_NATIVE)
    set(_lattix_bench_native_flag "-mcpu=native")
else()
    check_cxx_compiler_flag("-march=native" LATTIX_BENCH_HAS_MARCH_NATIVE)
    if(LATTIX_BENCH_HAS_MARCH_NATIVE)
        set(_lattix_bench_native_flag "-march=native")
    endif()
endif()

set(_bench_prog_dir "${CMAKE_CURRENT_SOURCE_DIR}/programs")
set(_bench_gen_dir "${CMAKE_CURRENT_BINARY_DIR}/generated")
file(MAKE_DIRECTORY "${_bench_gen_dir}")

if(NOT TARGET lattix_benchmarks)
    add_custom_target(lattix_benchmarks)
endif()

# lattix_add_benchmark(<target> <source.cpp> VARIANTS "<program>|<mode>|<flag,flag>" ...)
function(lattix_add_benchmark target source)
    cmake_parse_arguments(ARG "" "" "VARIANTS" ${ARGN})
    add_executable(${target} ${source})
    target_compile_features(${target} PRIVATE cxx_std_20)
    set_target_properties(${target} PROPERTIES CXX_EXTENSIONS OFF)
    target_link_libraries(${target} PRIVATE Lattix::runtime)
    if(TARGET helix_warnings)
        target_link_libraries(${target} PRIVATE helix_warnings)
    else()
        target_compile_options(${target} PRIVATE -Wall -Wextra)
    endif()
    if(TARGET helix_sanitizers)
        target_link_libraries(${target} PRIVATE helix_sanitizers)
    endif()
    target_compile_options(${target} PRIVATE $<$<CONFIG:Release>:-O3> ${_lattix_bench_native_flag})
    target_include_directories(${target} PRIVATE "${_bench_gen_dir}" "${CMAKE_CURRENT_SOURCE_DIR}")
    foreach(_variant IN LISTS ARG_VARIANTS)
        string(REPLACE "|" ";" _parts "${_variant}")
        list(GET _parts 0 _prog)
        list(GET _parts 1 _mode)
        list(GET _parts 2 _flagstr)
        set(_flags "")
        if(NOT _flagstr STREQUAL "")
            string(REPLACE "," ";" _flags "${_flagstr}")
        endif()
        if(_mode STREQUAL "")
            set(_name "${_prog}")
        else()
            set(_name "${_prog}_${_mode}")
        endif()
        lattix_generate_header(
            TARGET ${target}
            INPUT "${_bench_prog_dir}/${_prog}.lattix"
            OUTPUT "${_bench_gen_dir}/${_name}.hpp"
            FLAGS --namespace "bench_${_name}" ${_flags}
        )
    endforeach()
    add_dependencies(lattix_benchmarks ${target})
endfunction()

lattix_add_benchmark(lattix_bench_doop bench_doop.cpp
    VARIANTS
        "doop_1cfa|serial|"
        "doop_1cfa|par|--par"
)

lattix_add_benchmark(lattix_bench_points_to bench_points_to.cpp
    VARIANTS
        "andersen_default||"
        "andersen_default|par|--par"
        "andersen_trrel_uf||"
        "andersen_trrel_roaring||"
        "steens_eqrel||"
        "steens_ceqrel|par|--par"
)

lattix_add_benchmark(lattix_bench_wcoj bench_wcoj.cpp
    VARIANTS
        "bowtie_hash||"
        "bowtie_btree||--covering"
        "bowtie_btree|wcoj|--covering,--wcoj"
        "cyc_hash||"
        "cyc_btree||--covering"
        "cyc_btree|wcoj|--covering,--wcoj"
)

lattix_add_benchmark(lattix_bench_tc bench_tc.cpp
    VARIANTS
        "tc_default||"
        "tc_trrel||"
        "tc_trrel_uf||"
        "tc_trrel_roaring||"
)

lattix_add_benchmark(lattix_bench_lattice_par bench_lattice_par.cpp
    VARIANTS
        "sp|serial|"
        "sp|par|--par"
        "sssp|serial|"
        "sssp|par|--par"
        "constprop|serial|"
        "constprop|par|--par"
)

lattix_add_benchmark(lattix_bench_magic bench_magic.cpp
    VARIANTS
        "magic_reach|full|"
        "magic_reach|magic|--magic"
)

lattix_add_benchmark(lattix_bench_covering bench_covering.cpp
    VARIANTS
        "covering_default||"
        "covering_btree||--covering"
)
