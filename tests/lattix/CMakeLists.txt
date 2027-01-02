# Lattix test suite (regular Helix tests/ submodule, added when HELIX_BUILD_LATTIX=ON).
#
# Strict isolation: every target here links only Lattix::runtime / Lattix::compiler
# plus Helix's header-only build-interface targets (helix_warnings, helix_sanitizers).
# Each executable is guarded with if(EXISTS ...) so partial trees configure cleanly.

function(lattix_configure_test_target tgt)
    target_compile_features(${tgt} PRIVATE cxx_std_20)
    set_target_properties(${tgt} PROPERTIES CXX_EXTENSIONS OFF)
    if(TARGET Lattix::runtime)
        target_link_libraries(${tgt} PRIVATE Lattix::runtime)
    else()
        target_include_directories(${tgt} PRIVATE "${PROJECT_SOURCE_DIR}/src")
        target_link_libraries(${tgt} PRIVATE Threads::Threads)
    endif()
    if(TARGET helix_warnings)
        target_link_libraries(${tgt} PRIVATE helix_warnings)
    else()
        target_compile_options(${tgt} PRIVATE -Wall -Wextra)
    endif()
    if(TARGET helix_sanitizers)
        target_link_libraries(${tgt} PRIVATE helix_sanitizers)
    endif()
endfunction()

if(NOT TARGET lattix_unit_tests)
    add_custom_target(lattix_unit_tests)
endif()
if(NOT TARGET lattix_e2e_tests)
    add_custom_target(lattix_e2e_tests)
endif()

set(LATTIX_TEST_PROGRAMS_DIR "${CMAKE_CURRENT_SOURCE_DIR}/programs")

# ---------------------------------------------------------------------------
# 1. Core runtime & lattice unit tests
# ---------------------------------------------------------------------------
if(EXISTS "${CMAKE_CURRENT_SOURCE_DIR}/test_runtime_lattice.cpp")
    add_executable(lattix_test_runtime_lattice test_runtime_lattice.cpp)
    lattix_configure_test_target(lattix_test_runtime_lattice)
    add_test(NAME lattix.runtime_lattice COMMAND lattix_test_runtime_lattice)
    add_dependencies(lattix_unit_tests lattix_test_runtime_lattice)
endif()

# ---------------------------------------------------------------------------
# 2. BYODS naive-oracle unit tests
# ---------------------------------------------------------------------------
if(EXISTS "${CMAKE_CURRENT_SOURCE_DIR}/test_byods.cpp")
    add_executable(lattix_test_byods test_byods.cpp)
    lattix_configure_test_target(lattix_test_byods)
    add_test(NAME lattix.byods COMMAND lattix_test_byods)
    add_dependencies(lattix_unit_tests lattix_test_byods)
endif()

# ---------------------------------------------------------------------------
# 3. Compiler pass unit tests
# ---------------------------------------------------------------------------
if(EXISTS "${CMAKE_CURRENT_SOURCE_DIR}/test_compiler_passes.cpp" AND TARGET Lattix::compiler)
    add_executable(lattix_test_compiler_passes test_compiler_passes.cpp)
    lattix_configure_test_target(lattix_test_compiler_passes)
    target_link_libraries(lattix_test_compiler_passes PRIVATE Lattix::compiler)
    add_test(NAME lattix.compiler_passes COMMAND lattix_test_compiler_passes
             WORKING_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}")
    add_dependencies(lattix_unit_tests lattix_test_compiler_passes)
endif()

# ---------------------------------------------------------------------------
# 3b. Souffle 2.5 frontend, lowering & runtime tests
# ---------------------------------------------------------------------------
if(EXISTS "${CMAKE_CURRENT_SOURCE_DIR}/test_souffle_frontend.cpp" AND TARGET Lattix::compiler)
    add_executable(lattix_test_souffle_frontend test_souffle_frontend.cpp)
    lattix_configure_test_target(lattix_test_souffle_frontend)
    target_link_libraries(lattix_test_souffle_frontend PRIVATE Lattix::compiler)
    target_compile_definitions(lattix_test_souffle_frontend PRIVATE
        LATTIX_SOURCE_INCLUDE_DIR="${PROJECT_SOURCE_DIR}/src"
    )
    add_test(NAME lattix.souffle_frontend COMMAND lattix_test_souffle_frontend
             WORKING_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}")
    set_tests_properties(lattix.souffle_frontend PROPERTIES TIMEOUT 300)
    add_dependencies(lattix_unit_tests lattix_test_souffle_frontend)
endif()

# ---------------------------------------------------------------------------
# 4. End-to-end .lattix programs across compilation modes
# ---------------------------------------------------------------------------
# Each entry: <program> <mode-suffix> [lattixc flags...]; every generated header is
# wrapped in its own namespace lattix_e2e::<program>_<mode> so all modes of the
# same program can be compared inside a single translation unit.
set(LATTIX_E2E_VARIANTS
    "tc|serial|"
    "tc|par|--par"
    "tc|covering|--covering"
    "tc|wcoj|--wcoj"
    "shortest_path|serial|"
    "shortest_path|par|--par"
    "shortest_path|covering|--covering"
    "steensgaard|serial|"
    "steensgaard|par|--par"
    "agg_neg_disj|serial|"
    "agg_neg_disj|par|--par"
    "agg_neg_disj|covering|--covering"
    "macros_and_gen|serial|"
    "macros_and_gen|par|--par"
    "parallel_stress|serial|"
    "parallel_stress|par|--par"
    "cyclic_wcoj|serial|"
    "cyclic_wcoj|par|--par"
    "cyclic_wcoj|covering|--covering"
    "cyclic_wcoj|wcoj|--wcoj"
    "cyclic_wcoj|wcoj_par|--wcoj,--par"
    "magic_query|serial|"
    "magic_query|par|--par"
    "magic_query|magic|--magic"
    "magic_query|magic_par|--magic,--par"
    "magic_query|all|--magic,--covering,--wcoj"
)

# Generates headers for the given variants into <outdir> and attaches them to <target>.
function(lattix_e2e_generate_variants target outdir)
    foreach(_variant IN LISTS ARGN)
        string(REPLACE "|" ";" _parts "${_variant}")
        list(GET _parts 0 _prog)
        list(GET _parts 1 _mode)
        list(LENGTH _parts _nparts)
        set(_flags "")
        if(_nparts GREATER 2)
            list(GET _parts 2 _flagstr)
            if(NOT _flagstr STREQUAL "")
                string(REPLACE "," ";" _flags "${_flagstr}")
            endif()
        endif()
        lattix_generate_header(
            TARGET ${target}
            INPUT "${LATTIX_TEST_PROGRAMS_DIR}/${_prog}.lattix"
            OUTPUT "${outdir}/${_prog}_${_mode}.hpp"
            FLAGS --namespace "lattix_e2e::${_prog}_${_mode}" -I "${LATTIX_TEST_PROGRAMS_DIR}" ${_flags}
        )
    endforeach()
endfunction()

set(_lattix_e2e_programs tc shortest_path steensgaard agg_neg_disj macros_and_gen
    parallel_stress cyclic_wcoj magic_query)
set(_lattix_e2e_ready TRUE)
foreach(_prog IN LISTS _lattix_e2e_programs)
    if(NOT EXISTS "${LATTIX_TEST_PROGRAMS_DIR}/${_prog}.lattix")
        set(_lattix_e2e_ready FALSE)
    endif()
endforeach()
if(NOT EXISTS "${CMAKE_CURRENT_SOURCE_DIR}/test_e2e.cpp" OR NOT TARGET Lattix::lattixc
   OR NOT COMMAND lattix_generate_header)
    set(_lattix_e2e_ready FALSE)
endif()

if(_lattix_e2e_ready)
    set(_gen_dir "${CMAKE_CURRENT_BINARY_DIR}/generated")
    file(MAKE_DIRECTORY "${_gen_dir}")
    add_executable(lattix_test_e2e test_e2e.cpp)
    lattix_configure_test_target(lattix_test_e2e)
    target_include_directories(lattix_test_e2e PRIVATE "${_gen_dir}" "${LATTIX_TEST_PROGRAMS_DIR}")
    # ';' inside a list element would split it, so flags are separated with ','.
    set(_variants "")
    foreach(_v IN LISTS LATTIX_E2E_VARIANTS)
        list(APPEND _variants "${_v}")
    endforeach()
    lattix_e2e_generate_variants(lattix_test_e2e "${_gen_dir}" ${_variants})
    add_test(NAME lattix.e2e COMMAND lattix_test_e2e)
    set_tests_properties(lattix.e2e PROPERTIES TIMEOUT 600)
    add_dependencies(lattix_e2e_tests lattix_test_e2e)
endif()

# ---------------------------------------------------------------------------
# 5. `lattixc --run` instant-run CLI test (exit code + output)
# ---------------------------------------------------------------------------
# lattixc picks its default C++ driver; set LATTIX_CLI_CXX to override. (The raw
# CMAKE_CXX_COMPILER path is not used: on macOS it lacks the implicit SDK sysroot
# that CMake injects, so it cannot find the standard headers on its own.)
set(LATTIX_CLI_CXX "" CACHE STRING "C++ compiler passed to `lattixc --run --cxx` in lattix.cli_run")
if(TARGET Lattix::lattixc AND EXISTS "${LATTIX_TEST_PROGRAMS_DIR}/cli_hello.lattix")
    add_test(
        NAME lattix.cli_run
        COMMAND "${CMAKE_COMMAND}"
            "-DLATTIXC=$<TARGET_FILE:Lattix::lattixc>"
            "-DPROGRAM=${LATTIX_TEST_PROGRAMS_DIR}/cli_hello.lattix"
            "-DINCLUDE_DIR=${PROJECT_SOURCE_DIR}/src"
            "-DCXX=${LATTIX_CLI_CXX}"
            "-DEXPECT=LATTIX_CLI reachable=67"
            -P "${CMAKE_CURRENT_SOURCE_DIR}/run_cli_test.cmake"
    )
    set_tests_properties(lattix.cli_run PROPERTIES TIMEOUT 300)
    add_dependencies(lattix_e2e_tests lattixc)
endif()

# ---------------------------------------------------------------------------
# 6. Benchmarks (optional)
# ---------------------------------------------------------------------------
if((HELIX_BUILD_LATTIX_BENCHMARKS OR LATTIX_BUILD_BENCHMARKS)
   AND EXISTS "${CMAKE_CURRENT_SOURCE_DIR}/benchmarks/CMakeLists.txt")
    add_subdirectory(benchmarks)
endif()
