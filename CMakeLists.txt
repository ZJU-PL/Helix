cmake_minimum_required(VERSION 3.21)

project(Helix
    VERSION 0.1.0
    DESCRIPTION "Modern C++20 SMT solver with Craig interpolation, zero-oracle Resolute proofs, and an independent BV/UFBV engine"
    LANGUAGES CXX
)

list(APPEND CMAKE_MODULE_PATH "${CMAKE_CURRENT_SOURCE_DIR}/cmake")

# ---------------------------------------------------------------------------
# Build options
# ---------------------------------------------------------------------------
option(HELIX_ENABLE_LTO "Enable interprocedural optimization (LTO) in Release builds" ON)
option(HELIX_ENABLE_ASAN "Enable AddressSanitizer and UndefinedBehaviorSanitizer" OFF)
option(HELIX_USE_CADICAL "Use CaDiCaL SAT backend (required when ON)" ON)
option(HELIX_USE_KISSAT "Enable optional Kissat SAT backend when installed" ON)
option(HELIX_USE_CMS "Enable optional CryptoMiniSat SAT backend when installed" ON)
option(HELIX_BUILD_CLI "Build the helix CLI executable" ON)
option(HELIX_BUILD_PROOFCHECK "Build the helix_proofcheck standalone proof checker" ON)
option(HELIX_BUILD_TESTS "Build Helix unit tests" ${PROJECT_IS_TOP_LEVEL})
option(HELIX_WARNINGS_AS_ERRORS "Treat compiler warnings as errors" OFF)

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

set(HELIX_HAS_CADICAL OFF)
if(HELIX_USE_CADICAL)
    find_package(CaDiCaL REQUIRED)
    set(HELIX_HAS_CADICAL ON)
    message(STATUS "Helix: Found CaDiCaL (${CaDiCaL_LIBRARY}, headers: ${CaDiCaL_INCLUDE_DIR})")
else()
    message(STATUS "Helix: CaDiCaL disabled (HELIX_USE_CADICAL=OFF); using built-in DPLLEngine SAT backend only")
endif()

set(HELIX_HAS_KISSAT OFF)
if(HELIX_USE_KISSAT)
    find_path(KISSAT_INCLUDE_DIR NAMES kissat.h PATHS /opt/homebrew/include /usr/local/include /usr/include PATH_SUFFIXES kissat)
    find_library(KISSAT_LIBRARY NAMES kissat PATHS /opt/homebrew/lib /usr/local/lib /usr/lib)
    if(KISSAT_INCLUDE_DIR AND KISSAT_LIBRARY)
        set(HELIX_HAS_KISSAT ON)
        message(STATUS "Helix: Found optional Kissat (${KISSAT_LIBRARY})")
    endif()
endif()

set(HELIX_HAS_CMS OFF)
if(HELIX_USE_CMS)
    find_path(CMS_INCLUDE_DIR NAMES cryptominisat5/cryptominisat.h PATHS /opt/homebrew/include /usr/local/include /usr/include)
    find_library(CMS_LIBRARY NAMES cryptominisat5 PATHS /opt/homebrew/lib /usr/local/lib /usr/lib)
    if(CMS_INCLUDE_DIR AND CMS_LIBRARY)
        set(HELIX_HAS_CMS ON)
        message(STATUS "Helix: Found optional CryptoMiniSat (${CMS_LIBRARY})")
    endif()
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
    "${CMAKE_CURRENT_SOURCE_DIR}/cmake/FindCaDiCaL.cmake"
    DESTINATION "${CMAKE_INSTALL_LIBDIR}/cmake/Helix"
)
