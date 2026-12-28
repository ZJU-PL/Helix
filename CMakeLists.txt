cmake_minimum_required(VERSION 3.21)

project(Helix
    VERSION 0.1.0
    DESCRIPTION "Modern C++20 SMT solver with Craig interpolation, zero-oracle Resolute proofs, and an independent BV/UFBV engine"
    LANGUAGES C CXX
)

list(APPEND CMAKE_MODULE_PATH "${CMAKE_CURRENT_SOURCE_DIR}/cmake")

# ---------------------------------------------------------------------------
# Build options
# ---------------------------------------------------------------------------
option(HELIX_ENABLE_LTO "Enable interprocedural optimization (LTO) in Release builds" ON)
option(HELIX_ENABLE_LTO_CACHE "Enable ThinLTO linker cache to accelerate incremental Release links" ON)
option(HELIX_ENABLE_LTO_TESTS "Enable LTO compilation on unit/API test sources when HELIX_ENABLE_LTO=ON" OFF)
option(HELIX_ENABLE_PCH "Use precompiled standard library headers to speed up C++ compilation" ON)
option(HELIX_ENABLE_ASAN "Enable AddressSanitizer and UndefinedBehaviorSanitizer" OFF)
option(HELIX_USE_MPFR "Use MPFR for fast concrete floating-point arithmetic (falls back to SymFPU+GMP when unavailable)" ON)
option(HELIX_USE_LIBPOLY "Enable MCSAT nonlinear arithmetic solver using LibPoly" ON)
option(HELIX_LIBPOLY_FALLBACK_DOWNLOAD "Automatically download and build bundled LibPoly when system LibPoly is unavailable" ON)
option(HELIX_FORCE_BUNDLED_LIBPOLY "Always download and build bundled LibPoly instead of using system LibPoly" OFF)
option(HELIX_USE_CADICAL "Use CaDiCaL SAT backend (required when ON)" ON)
option(HELIX_CADICAL_FALLBACK_DOWNLOAD "Automatically download and build bundled CaDiCaL when system CaDiCaL >= 3 is unavailable" ON)
option(HELIX_FORCE_BUNDLED_CADICAL "Always download and build bundled CaDiCaL instead of using system CaDiCaL" OFF)
option(HELIX_USE_KISSAT "Enable optional Kissat SAT backend" ON)
option(HELIX_KISSAT_FALLBACK_DOWNLOAD "Automatically download and build bundled Kissat when system Kissat is unavailable" OFF)
option(HELIX_FORCE_BUNDLED_KISSAT "Always download and build bundled Kissat instead of using system Kissat" OFF)
option(HELIX_USE_CMS "Enable optional CryptoMiniSat SAT backend" ON)
option(HELIX_CMS_FALLBACK_DOWNLOAD "Automatically download and build bundled CryptoMiniSat when system CryptoMiniSat is unavailable" OFF)
option(HELIX_FORCE_BUNDLED_CMS "Always download and build bundled CryptoMiniSat instead of using system CryptoMiniSat" OFF)
option(HELIX_BUILD_CLI "Build the helix CLI executable" ON)
option(HELIX_BUILD_PROOFCHECK "Build the helix_proofcheck standalone proof checker" ON)
option(HELIX_BUILD_C_API "Build the Z3-style C API library (Helix::api)" ON)
option(HELIX_BUILD_SHARED "Build the shared library target (libhelix)" ON)
option(HELIX_BUILD_PYTHON "Enable the Z3-style Python API (requires HELIX_BUILD_SHARED)" ON)
option(HELIX_BUILD_TESTS "Build Helix unit tests" ${PROJECT_IS_TOP_LEVEL})
option(HELIX_WARNINGS_AS_ERRORS "Treat compiler warnings as errors" OFF)

if(HELIX_BUILD_PYTHON AND NOT HELIX_BUILD_SHARED)
    message(STATUS "Helix: HELIX_BUILD_PYTHON=ON enables HELIX_BUILD_SHARED=ON")
    set(HELIX_BUILD_SHARED ON CACHE BOOL "Build the shared library target (libhelix)" FORCE)
endif()

# Export compile_commands.json for clangd/IDEs when top-level
if(PROJECT_IS_TOP_LEVEL AND NOT DEFINED CMAKE_EXPORT_COMPILE_COMMANDS)
    set(CMAKE_EXPORT_COMPILE_COMMANDS ON)
endif()

# Enforce strict C++20 globally only when top-level; targets also declare cxx_std_20.
if(PROJECT_IS_TOP_LEVEL)
    set(CMAKE_CXX_EXTENSIONS OFF)
    set(CMAKE_CXX_STANDARD_REQUIRED ON)
endif()

# ---------------------------------------------------------------------------
# Dependencies
# ---------------------------------------------------------------------------
find_package(GMP REQUIRED)

set(HELIX_HAS_MPFR OFF)
if(HELIX_USE_MPFR)
    find_package(MPFR QUIET)
    if(MPFR_FOUND)
        set(HELIX_HAS_MPFR ON)
        message(STATUS "Helix: Found MPFR ${MPFR_VERSION} (${MPFR_LIBRARY}, headers: ${MPFR_INCLUDE_DIR})")
    else()
        message(STATUS "Helix: MPFR not found; floating-point concrete evaluation will use SymFPU+GMP")
    endif()
else()
    message(STATUS "Helix: MPFR disabled (HELIX_USE_MPFR=OFF); floating-point concrete evaluation will use SymFPU+GMP")
endif()

set(HELIX_HAS_LIBPOLY OFF)
set(HELIX_LIBPOLY_BUNDLED OFF)
if(HELIX_USE_LIBPOLY)
    if(NOT HELIX_FORCE_BUNDLED_LIBPOLY)
        find_package(LibPoly QUIET)
        if(LibPoly_FOUND)
            set(HELIX_HAS_LIBPOLY ON)
            message(STATUS "Helix: Found system LibPoly ${LibPoly_VERSION} (${LibPoly_LIBRARY}, headers: ${LibPoly_INCLUDE_DIR})")
        endif()
    endif()
    if(NOT HELIX_HAS_LIBPOLY)
        if(HELIX_LIBPOLY_FALLBACK_DOWNLOAD OR HELIX_FORCE_BUNDLED_LIBPOLY OR HELIX_LIBPOLY_SOURCE_DIR)
            include(FetchLibPoly)
            set(HELIX_HAS_LIBPOLY ON)
            message(STATUS "Helix: Using bundled LibPoly ${LibPoly_VERSION} (${LibPoly_LIBRARY}, headers: ${LibPoly_INCLUDE_DIR})")
        else()
            message(STATUS "Helix: LibPoly not found; MCSAT nonlinear arithmetic engine disabled")
        endif()
    endif()
else()
    message(STATUS "Helix: LibPoly disabled (HELIX_USE_LIBPOLY=OFF)")
endif()

set(HELIX_HAS_CADICAL OFF)
set(HELIX_CADICAL_BUNDLED OFF)
if(HELIX_USE_CADICAL)
    if(NOT HELIX_FORCE_BUNDLED_CADICAL)
        find_package(CaDiCaL QUIET)
        if(CaDiCaL_FOUND AND CaDiCaL_VERSION_MAJOR GREATER_EQUAL 3)
            set(HELIX_HAS_CADICAL ON)
            message(STATUS "Helix: Found system CaDiCaL ${CaDiCaL_VERSION} (${CaDiCaL_LIBRARY}, headers: ${CaDiCaL_INCLUDE_DIR})")
        elseif(CaDiCaL_FOUND)
            if(HELIX_CADICAL_FALLBACK_DOWNLOAD OR HELIX_FORCE_BUNDLED_CADICAL OR HELIX_CADICAL_SOURCE_DIR)
                message(STATUS "Helix: System CaDiCaL ${CaDiCaL_VERSION} is older than 3.0; falling back to bundled CaDiCaL")
            else()
                message(FATAL_ERROR "Found system CaDiCaL ${CaDiCaL_VERSION}, but Helix requires CaDiCaL >= 3.0 (enable HELIX_CADICAL_FALLBACK_DOWNLOAD to auto-build).")
            endif()
        endif()
    endif()
    if(NOT HELIX_HAS_CADICAL)
        if(HELIX_CADICAL_FALLBACK_DOWNLOAD OR HELIX_FORCE_BUNDLED_CADICAL OR HELIX_CADICAL_SOURCE_DIR)
            include(FetchCaDiCaL)
            set(HELIX_HAS_CADICAL ON)
            message(STATUS "Helix: Using bundled CaDiCaL ${CaDiCaL_VERSION} (${CaDiCaL_LIBRARY}, headers: ${CaDiCaL_INCLUDE_DIR})")
        else()
            find_package(CaDiCaL 3 REQUIRED)
            set(HELIX_HAS_CADICAL ON)
        endif()
    endif()
else()
    message(STATUS "Helix: CaDiCaL disabled (HELIX_USE_CADICAL=OFF)")
endif()

set(HELIX_HAS_KISSAT OFF)
set(HELIX_KISSAT_BUNDLED OFF)
if(HELIX_USE_KISSAT)
    if(NOT HELIX_FORCE_BUNDLED_KISSAT)
        find_package(Kissat QUIET)
        if(Kissat_FOUND)
            set(HELIX_HAS_KISSAT ON)
            message(STATUS "Helix: Found system Kissat (${Kissat_LIBRARY}, headers: ${Kissat_INCLUDE_DIR})")
        endif()
    endif()
    if(NOT HELIX_HAS_KISSAT)
        if(HELIX_KISSAT_FALLBACK_DOWNLOAD OR HELIX_FORCE_BUNDLED_KISSAT OR HELIX_KISSAT_SOURCE_DIR)
            include(FetchKissat)
            set(HELIX_HAS_KISSAT ON)
            message(STATUS "Helix: Using bundled Kissat ${Kissat_VERSION} (${Kissat_LIBRARY}, headers: ${Kissat_INCLUDE_DIR})")
        endif()
    endif()
endif()

set(HELIX_HAS_CMS OFF)
set(HELIX_CMS_BUNDLED OFF)
if(HELIX_USE_CMS)
    if(NOT HELIX_FORCE_BUNDLED_CMS)
        find_package(CryptoMiniSat QUIET)
        if(CryptoMiniSat_FOUND)
            set(HELIX_HAS_CMS ON)
            message(STATUS "Helix: Found system CryptoMiniSat (${CryptoMiniSat_LIBRARY}, headers: ${CryptoMiniSat_INCLUDE_DIR})")
        endif()
    endif()
    if(NOT HELIX_HAS_CMS)
        if(HELIX_CMS_FALLBACK_DOWNLOAD OR HELIX_FORCE_BUNDLED_CMS OR HELIX_CMS_SOURCE_DIR)
            include(FetchCryptoMiniSat)
            set(HELIX_HAS_CMS ON)
            message(STATUS "Helix: Using bundled CryptoMiniSat ${CryptoMiniSat_VERSION} (${CryptoMiniSat_LIBRARY}, headers: ${CryptoMiniSat_INCLUDE_DIR})")
        endif()
    endif()
endif()

if(NOT HELIX_HAS_CADICAL AND NOT HELIX_HAS_KISSAT AND NOT HELIX_HAS_CMS)
    message(FATAL_ERROR "Helix requires at least one external SAT backend (CaDiCaL, Kissat, or CryptoMiniSat) for the BV stack.")
endif()

# ---------------------------------------------------------------------------
# Shared build interface targets (warnings, sanitizers, optional LTO)
# ---------------------------------------------------------------------------
include(CompilerWarnings)

add_library(helix_warnings INTERFACE)
add_library(Helix::warnings ALIAS helix_warnings)
helix_set_target_warnings(helix_warnings)

add_library(helix_sanitizers INTERFACE)
add_library(Helix::sanitizers ALIAS helix_sanitizers)
if(HELIX_ENABLE_ASAN)
    target_compile_options(helix_sanitizers INTERFACE
        $<BUILD_INTERFACE:-fsanitize=address,undefined;-fno-omit-frame-pointer;-g;$<$<CONFIG:Debug>:-O2>>
    )
    target_link_options(helix_sanitizers INTERFACE
        $<BUILD_INTERFACE:-fsanitize=address,undefined>
    )
endif()

set(HELIX_IPO_ENABLED OFF)
if(HELIX_ENABLE_LTO AND PROJECT_IS_TOP_LEVEL)
    include(CheckIPOSupported)
    check_ipo_supported(RESULT _helix_ipo_ok OUTPUT _helix_ipo_err)
    if(_helix_ipo_ok)
        set(HELIX_IPO_ENABLED ON)
    else()
        message(STATUS "Helix: IPO/LTO not supported: ${_helix_ipo_err}")
    endif()
endif()

set(HELIX_LTO_CACHE_DIR "${CMAKE_BINARY_DIR}/lto_cache")
if(HELIX_IPO_ENABLED AND HELIX_ENABLE_LTO_CACHE)
    file(MAKE_DIRECTORY "${HELIX_LTO_CACHE_DIR}")
endif()

function(helix_apply_lto_cache target)
    if(HELIX_IPO_ENABLED AND HELIX_ENABLE_LTO_CACHE)
        if(APPLE)
            target_link_options(${target} PRIVATE
                "$<$<CONFIG:Release>:LINKER:-cache_path_lto,${HELIX_LTO_CACHE_DIR}>"
            )
        elseif(CMAKE_CXX_COMPILER_ID MATCHES "Clang" AND CMAKE_EXE_LINKER_FLAGS MATCHES "lld")
            target_link_options(${target} PRIVATE
                "$<$<CONFIG:Release>:LINKER:--thinlto-cache-dir=${HELIX_LTO_CACHE_DIR}>"
            )
        endif()
    endif()
endfunction()

function(helix_apply_lto target)
    if(HELIX_IPO_ENABLED)
        set_property(TARGET ${target} PROPERTY INTERPROCEDURAL_OPTIMIZATION_RELEASE ON)
        get_target_property(_tgt_type ${target} TYPE)
        if(_tgt_type STREQUAL "EXECUTABLE" OR _tgt_type STREQUAL "SHARED_LIBRARY")
            helix_apply_lto_cache(${target})
        endif()
    endif()
endfunction()

function(helix_apply_test_lto target)
    if(HELIX_IPO_ENABLED)
        if(HELIX_ENABLE_LTO_TESTS)
            set_property(TARGET ${target} PROPERTY INTERPROCEDURAL_OPTIMIZATION_RELEASE ON)
        endif()
        # Even when test objects are not compiled with LTO, they link against LTO helix_core,
        # so enabling the ThinLTO linker cache avoids re-running backend codegen across targets.
        helix_apply_lto_cache(${target})
    endif()
endfunction()

function(helix_apply_std_pch target)
    if(HELIX_ENABLE_PCH)
        target_precompile_headers(${target} PRIVATE
            <algorithm>
            <array>
            <cstdint>
            <functional>
            <iostream>
            <limits>
            <map>
            <memory>
            <optional>
            <set>
            <span>
            <sstream>
            <string>
            <string_view>
            <unordered_map>
            <unordered_set>
            <utility>
            <variant>
            <vector>
        )
    endif()
endfunction()

# ---------------------------------------------------------------------------
# Subdirectories
# ---------------------------------------------------------------------------
include(GNUInstallDirs)
include(CMakePackageConfigHelpers)

add_subdirectory(src)

if(HELIX_BUILD_TESTS)
    include(CTest)
    if(BUILD_TESTING)
        add_subdirectory(tests)
    endif()
endif()

# ---------------------------------------------------------------------------
# Package config & installation
# ---------------------------------------------------------------------------
configure_package_config_file(
    "${CMAKE_CURRENT_SOURCE_DIR}/cmake/HelixConfig.cmake.in"
    "${CMAKE_CURRENT_BINARY_DIR}/HelixConfig.cmake"
    INSTALL_DESTINATION "${CMAKE_INSTALL_LIBDIR}/cmake/Helix"
)

write_basic_package_version_file(
    "${CMAKE_CURRENT_BINARY_DIR}/HelixConfigVersion.cmake"
    VERSION "${PROJECT_VERSION}"
    COMPATIBILITY SameMajorVersion
)

install(EXPORT HelixTargets
    FILE HelixTargets.cmake
    NAMESPACE Helix::
    DESTINATION "${CMAKE_INSTALL_LIBDIR}/cmake/Helix"
)

install(FILES
    "${CMAKE_CURRENT_BINARY_DIR}/HelixConfig.cmake"
    "${CMAKE_CURRENT_BINARY_DIR}/HelixConfigVersion.cmake"
    "${CMAKE_CURRENT_SOURCE_DIR}/cmake/FindGMP.cmake"
    "${CMAKE_CURRENT_SOURCE_DIR}/cmake/FindMPFR.cmake"
    "${CMAKE_CURRENT_SOURCE_DIR}/cmake/FindLibPoly.cmake"
    "${CMAKE_CURRENT_SOURCE_DIR}/cmake/FetchLibPoly.cmake"
    "${CMAKE_CURRENT_SOURCE_DIR}/cmake/FindCaDiCaL.cmake"
    "${CMAKE_CURRENT_SOURCE_DIR}/cmake/FetchCaDiCaL.cmake"
    "${CMAKE_CURRENT_SOURCE_DIR}/cmake/FindKissat.cmake"
    "${CMAKE_CURRENT_SOURCE_DIR}/cmake/FetchKissat.cmake"
    "${CMAKE_CURRENT_SOURCE_DIR}/cmake/PatchKissatTerminate.cmake"
    "${CMAKE_CURRENT_SOURCE_DIR}/cmake/FindCryptoMiniSat.cmake"
    "${CMAKE_CURRENT_SOURCE_DIR}/cmake/FetchCryptoMiniSat.cmake"
    DESTINATION "${CMAKE_INSTALL_LIBDIR}/cmake/Helix"
)
