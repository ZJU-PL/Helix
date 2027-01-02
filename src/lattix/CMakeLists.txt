# Lattix — C++20 AOT Datalog, Lattice, BYODS, WCOJ, and Souffle submodule.
# Strictly decoupled from Helix SMT/CHC/SAT/GMP/CaDiCaL/MPFR/LibPoly targets:
# links ONLY Threads::Threads, helix_warnings, and helix_sanitizers.

include(LattixCodegen)

# ---------------------------------------------------------------------------
# Header-only C++20 runtime library (Lattix::runtime)
# ---------------------------------------------------------------------------
add_library(lattix_runtime INTERFACE)
add_library(Lattix::runtime ALIAS lattix_runtime)

target_compile_features(lattix_runtime INTERFACE cxx_std_20)
target_include_directories(lattix_runtime INTERFACE
    $<BUILD_INTERFACE:${PROJECT_SOURCE_DIR}/src>
    $<INSTALL_INTERFACE:${CMAKE_INSTALL_INCLUDEDIR}/helix>
)
target_link_libraries(lattix_runtime INTERFACE
    Threads::Threads
    helix_sanitizers
)

# ---------------------------------------------------------------------------
# lattix_compiler static library & lattixc CLI (guarded for partial trees)
# ---------------------------------------------------------------------------
set(_lattix_compiler_candidates
    "${CMAKE_CURRENT_SOURCE_DIR}/compiler/lexer.cpp"
    "${CMAKE_CURRENT_SOURCE_DIR}/compiler/parser.cpp"
    "${CMAKE_CURRENT_SOURCE_DIR}/compiler/cpp_expr_scan.cpp"
    "${CMAKE_CURRENT_SOURCE_DIR}/compiler/hir.cpp"
    "${CMAKE_CURRENT_SOURCE_DIR}/compiler/mir.cpp"
    "${CMAKE_CURRENT_SOURCE_DIR}/compiler/opt_covering.cpp"
    "${CMAKE_CURRENT_SOURCE_DIR}/compiler/opt_magic.cpp"
    "${CMAKE_CURRENT_SOURCE_DIR}/compiler/opt_join_wcoj.cpp"
    "${CMAKE_CURRENT_SOURCE_DIR}/compiler/codegen.cpp"
    "${CMAKE_CURRENT_SOURCE_DIR}/compiler/souffle_preproc.cpp"
    "${CMAKE_CURRENT_SOURCE_DIR}/compiler/souffle_lexer.cpp"
    "${CMAKE_CURRENT_SOURCE_DIR}/compiler/souffle_parser.cpp"
    "${CMAKE_CURRENT_SOURCE_DIR}/compiler/souffle_sema.cpp"
)

set(_lattix_compiler_sources)
foreach(_src IN LISTS _lattix_compiler_candidates)
    if(EXISTS "${_src}")
        list(APPEND _lattix_compiler_sources "${_src}")
    endif()
endforeach()

if(_lattix_compiler_sources)
    add_library(lattix_compiler STATIC ${_lattix_compiler_sources})
    add_library(Lattix::compiler ALIAS lattix_compiler)
    target_compile_features(lattix_compiler PUBLIC cxx_std_20)
    target_include_directories(lattix_compiler PUBLIC
        $<BUILD_INTERFACE:${PROJECT_SOURCE_DIR}/src>
        $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/compiler>
    )
    target_link_libraries(lattix_compiler
        PUBLIC
            Threads::Threads
            helix_sanitizers
        PRIVATE
            helix_warnings
    )
endif()

if(EXISTS "${CMAKE_CURRENT_SOURCE_DIR}/compiler/main.cpp")
    add_executable(lattixc "${CMAKE_CURRENT_SOURCE_DIR}/compiler/main.cpp")
    add_executable(Lattix::lattixc ALIAS lattixc)
    target_compile_features(lattixc PRIVATE cxx_std_20)
    target_include_directories(lattixc PRIVATE
        "${PROJECT_SOURCE_DIR}/src"
        "${CMAKE_CURRENT_SOURCE_DIR}/compiler"
    )
    target_compile_definitions(lattixc PRIVATE
        LATTIX_DEFAULT_INCLUDE_DIR="${PROJECT_SOURCE_DIR}/src"
    )
    if(TARGET lattix_compiler)
        target_link_libraries(lattixc PRIVATE
            lattix_compiler
            Threads::Threads
            helix_warnings
            helix_sanitizers
        )
    else()
        target_link_libraries(lattixc PRIVATE
            Threads::Threads
            helix_warnings
            helix_sanitizers
        )
    endif()
endif()
