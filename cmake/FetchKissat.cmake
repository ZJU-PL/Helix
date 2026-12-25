include(ExternalProject)
include(ProcessorCount)

# Automatic source download and static build of Kissat via pure CMake.
set(HELIX_KISSAT_VERSION "4.0.4" CACHE STRING "Bundled Kissat version to download when requested")
set(HELIX_KISSAT_URL
    "https://github.com/arminbiere/kissat/archive/refs/tags/rel-${HELIX_KISSAT_VERSION}.tar.gz"
    CACHE STRING "URL for bundled Kissat source archive")
set(HELIX_KISSAT_URL_HASH
    "SHA256=bfe93eaa6323b48011e4b1fcf74b3f2e20f9de544767e728009e5b2018296193"
    CACHE STRING "Checksum for bundled Kissat source archive")
set(HELIX_KISSAT_SOURCE_DIR "" CACHE PATH "Optional local Kissat source directory for offline builds")

find_program(_helix_kissat_make NAMES make gmake REQUIRED)

ProcessorCount(_helix_kissat_ncpu)
if(NOT _helix_kissat_ncpu OR _helix_kissat_ncpu LESS 1)
    set(_helix_kissat_ncpu 1)
endif()

set(_helix_kissat_prefix "${CMAKE_BINARY_DIR}/_deps/kissat")
set(_helix_kissat_src "${_helix_kissat_prefix}/src/kissat_ext")
set(_helix_kissat_inc "${_helix_kissat_src}/src")
set(_helix_kissat_lib "${_helix_kissat_src}/build/libkissat.a")

set(_helix_kissat_env "CC=${CMAKE_C_COMPILER}")
if(APPLE AND CMAKE_OSX_SYSROOT)
    list(APPEND _helix_kissat_env "SDKROOT=${CMAKE_OSX_SYSROOT}")
endif()

set(_helix_kissat_cflags "-std=c99")
if(APPLE AND CMAKE_OSX_ARCHITECTURES)
    foreach(_arch IN LISTS CMAKE_OSX_ARCHITECTURES)
        string(APPEND _helix_kissat_cflags " -arch ${_arch}")
    endforeach()
endif()
list(APPEND _helix_kissat_env "CFLAGS=${_helix_kissat_cflags}")

set(_helix_kissat_cfg_args "--compact" "--quiet")
if(UNIX)
    list(APPEND _helix_kissat_cfg_args "-fPIC")
endif()
if(CMAKE_BUILD_TYPE STREQUAL "Debug")
    list(APPEND _helix_kissat_cfg_args "-g")
else()
    # Ensure full optimization even when CC is e.g. /usr/bin/cc wrapper.
    list(APPEND _helix_kissat_cfg_args "-O3")
endif()

set(_helix_kissat_source_args
    URL "${HELIX_KISSAT_URL}"
    URL_HASH "${HELIX_KISSAT_URL_HASH}"
    DOWNLOAD_EXTRACT_TIMESTAMP TRUE
)
if(HELIX_KISSAT_SOURCE_DIR)
    set(_helix_kissat_src "${HELIX_KISSAT_SOURCE_DIR}")
    set(_helix_kissat_inc "${_helix_kissat_src}/src")
    set(_helix_kissat_lib "${_helix_kissat_src}/build/libkissat.a")
    set(_helix_kissat_source_args
        SOURCE_DIR "${HELIX_KISSAT_SOURCE_DIR}"
    )
endif()

file(MAKE_DIRECTORY "${_helix_kissat_inc}")

set(_helix_kissat_patch_script "${CMAKE_CURRENT_LIST_DIR}/PatchKissatTerminate.cmake")

ExternalProject_Add(kissat_ext
    PREFIX "${_helix_kissat_prefix}"
    ${_helix_kissat_source_args}
    BUILD_IN_SOURCE 1
    PATCH_COMMAND "${CMAKE_COMMAND}" "-DKISSAT_SRC=<SOURCE_DIR>" -P "${_helix_kissat_patch_script}"
    CONFIGURE_COMMAND "${CMAKE_COMMAND}" -E env ${_helix_kissat_env} ./configure ${_helix_kissat_cfg_args}
    BUILD_COMMAND "${CMAKE_COMMAND}" -E env ${_helix_kissat_env} "${_helix_kissat_make}" -C build -j${_helix_kissat_ncpu} libkissat.a
    INSTALL_COMMAND ""
    BUILD_BYPRODUCTS "${_helix_kissat_lib}"
    LOG_DOWNLOAD ON
    LOG_PATCH ON
    LOG_CONFIGURE ON
    LOG_BUILD ON
    LOG_MERGED_STDOUTERR ON
    LOG_OUTPUT_ON_FAILURE ON
)

if(NOT TARGET Kissat::Kissat)
    add_library(Kissat::Kissat STATIC IMPORTED GLOBAL)
    set_target_properties(Kissat::Kissat PROPERTIES
        IMPORTED_LOCATION "${_helix_kissat_lib}"
        INTERFACE_INCLUDE_DIRECTORIES "${_helix_kissat_inc}"
    )
    add_dependencies(Kissat::Kissat kissat_ext)
endif()

set(Kissat_LIBRARY "${_helix_kissat_lib}")
set(Kissat_INCLUDE_DIR "${_helix_kissat_inc}")
set(Kissat_VERSION "${HELIX_KISSAT_VERSION}")
set(HELIX_KISSAT_BUNDLED ON)
