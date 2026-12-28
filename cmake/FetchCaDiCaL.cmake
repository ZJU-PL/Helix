include(ExternalProject)
include(ProcessorCount)

# Automatic source download and static build of CaDiCaL (CMake equivalent of a
# subproject wrap, requiring no external build generator such as Meson).
set(HELIX_CADICAL_VERSION "3.1.1" CACHE STRING "Bundled CaDiCaL version to download when system CaDiCaL >= 3 is unavailable")
set(HELIX_CADICAL_URL
    "https://github.com/arminbiere/cadical/archive/refs/tags/rel-${HELIX_CADICAL_VERSION}.tar.gz"
    CACHE STRING "URL for bundled CaDiCaL source archive")
set(HELIX_CADICAL_URL_HASH
    "SHA256=dad0837f6b49d6ede0f4f50fa91df4dee3b7a217ba069a23f16304916f99cdee"
    CACHE STRING "Checksum for bundled CaDiCaL source archive")
set(HELIX_CADICAL_SOURCE_DIR "" CACHE PATH "Optional local CaDiCaL source directory for offline builds")

find_program(_helix_make_exe NAMES make gmake REQUIRED)

ProcessorCount(_helix_cadical_ncpu)
if(NOT _helix_cadical_ncpu OR _helix_cadical_ncpu LESS 1)
    set(_helix_cadical_ncpu 1)
endif()

set(_helix_cadical_prefix "${CMAKE_BINARY_DIR}/_deps/cadical")
set(_helix_cadical_src "${_helix_cadical_prefix}/src/cadical_ext")
set(_helix_cadical_inc "${_helix_cadical_src}/src")
set(_helix_cadical_lib "${_helix_cadical_src}/build/libcadical.a")

set(_helix_cadical_env "CXX=${CMAKE_CXX_COMPILER}")
if(APPLE AND CMAKE_OSX_SYSROOT)
    list(APPEND _helix_cadical_env "SDKROOT=${CMAKE_OSX_SYSROOT}")
endif()

set(_helix_cadical_cxxflags "-std=c++11")
set(_helix_cadical_cflags "")
if(APPLE AND CMAKE_OSX_ARCHITECTURES)
    foreach(_arch IN LISTS CMAKE_OSX_ARCHITECTURES)
        string(APPEND _helix_cadical_cxxflags " -arch ${_arch}")
        string(APPEND _helix_cadical_cflags " -arch ${_arch}")
    endforeach()
    string(STRIP "${_helix_cadical_cflags}" _helix_cadical_cflags)
    list(APPEND _helix_cadical_env "CFLAGS=${_helix_cadical_cflags}")
endif()
list(APPEND _helix_cadical_env "CXXFLAGS=${_helix_cadical_cxxflags}")

set(_helix_cadical_cfg_args "-q")
if(UNIX)
    list(APPEND _helix_cadical_cfg_args "-fPIC")
endif()
# Always build bundled CaDiCaL with full optimization (matching FetchLibPoly's
# Release build) so Debug/ASan runs do not pay unoptimized SAT overhead.
list(APPEND _helix_cadical_cfg_args "-O3")

set(_helix_cadical_source_args
    URL "${HELIX_CADICAL_URL}"
    URL_HASH "${HELIX_CADICAL_URL_HASH}"
    DOWNLOAD_EXTRACT_TIMESTAMP TRUE
)
if(HELIX_CADICAL_SOURCE_DIR)
    set(_helix_cadical_src "${HELIX_CADICAL_SOURCE_DIR}")
    set(_helix_cadical_inc "${_helix_cadical_src}/src")
    set(_helix_cadical_lib "${_helix_cadical_src}/build/libcadical.a")
    set(_helix_cadical_source_args
        SOURCE_DIR "${HELIX_CADICAL_SOURCE_DIR}"
    )
endif()

file(MAKE_DIRECTORY "${_helix_cadical_inc}")

ExternalProject_Add(cadical_ext
    PREFIX "${_helix_cadical_prefix}"
    ${_helix_cadical_source_args}
    BUILD_IN_SOURCE 1
    CONFIGURE_COMMAND "${CMAKE_COMMAND}" -E env ${_helix_cadical_env} ./configure ${_helix_cadical_cfg_args}
    BUILD_COMMAND "${CMAKE_COMMAND}" -E env ${_helix_cadical_env} "${_helix_make_exe}" -C build -j${_helix_cadical_ncpu} libcadical.a
    INSTALL_COMMAND ""
    BUILD_BYPRODUCTS "${_helix_cadical_lib}"
    LOG_DOWNLOAD ON
    LOG_CONFIGURE ON
    LOG_BUILD ON
    LOG_MERGED_STDOUTERR ON
    LOG_OUTPUT_ON_FAILURE ON
)

if(NOT TARGET CaDiCaL::CaDiCaL)
    add_library(CaDiCaL::CaDiCaL STATIC IMPORTED GLOBAL)
    set_target_properties(CaDiCaL::CaDiCaL PROPERTIES
        IMPORTED_LOCATION "${_helix_cadical_lib}"
        INTERFACE_INCLUDE_DIRECTORIES "${_helix_cadical_inc}"
    )
    add_dependencies(CaDiCaL::CaDiCaL cadical_ext)
endif()

set(CaDiCaL_LIBRARY "${_helix_cadical_lib}")
set(CaDiCaL_INCLUDE_DIR "${_helix_cadical_inc}")
set(CaDiCaL_VERSION "${HELIX_CADICAL_VERSION}")
set(HELIX_CADICAL_BUNDLED ON)
