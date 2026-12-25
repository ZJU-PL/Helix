include(ExternalProject)
include(ProcessorCount)

# Automatic source download and static-PIC C build of LibPoly via pure CMake
# (mirroring FetchCaDiCaL and cvc5's FindPoly static_pic_poly strategy:
# builds only the position-independent C library with zero Python/SymPy/polyxx
# or runtime RPATH dependencies).
set(HELIX_LIBPOLY_VERSION "0.2.1" CACHE STRING "Bundled LibPoly version to download when system LibPoly is unavailable")
set(HELIX_LIBPOLY_URL
    "https://github.com/SRI-CSL/libpoly/archive/refs/tags/v${HELIX_LIBPOLY_VERSION}.tar.gz"
    CACHE STRING "URL for bundled LibPoly source archive")
set(HELIX_LIBPOLY_URL_HASH
    "SHA256=f9920afc876f998633348b9cbfcf180757ada48cc872040256c60ad0707b5a0f"
    CACHE STRING "Checksum for bundled LibPoly source archive")
set(HELIX_LIBPOLY_SOURCE_DIR "" CACHE PATH "Optional local LibPoly source directory for offline builds")

ProcessorCount(_helix_libpoly_ncpu)
if(NOT _helix_libpoly_ncpu OR _helix_libpoly_ncpu LESS 1)
    set(_helix_libpoly_ncpu 1)
endif()

set(_helix_libpoly_prefix "${CMAKE_BINARY_DIR}/_deps/libpoly")
set(_helix_libpoly_install "${_helix_libpoly_prefix}/install")
set(_helix_libpoly_inc "${_helix_libpoly_install}/include")
set(_helix_libpoly_lib "${_helix_libpoly_install}/lib/libpoly.a")

set(_helix_libpoly_cmake_args
    "-DCMAKE_BUILD_TYPE=Release"
    "-DCMAKE_C_COMPILER=${CMAKE_C_COMPILER}"
    "-DCMAKE_CXX_COMPILER=${CMAKE_CXX_COMPILER}"
    "-DCMAKE_POLICY_VERSION_MINIMUM=3.5"
    "-DCMAKE_EXPORT_NO_PACKAGE_REGISTRY=ON"
    "-DLIBPOLY_BUILD_PYTHON_API=OFF"
    "-DLIBPOLY_BUILD_STATIC=ON"
    "-DLIBPOLY_BUILD_STATIC_PIC=ON"
    "-DBUILD_TESTING=OFF"
    "-DGMP_INCLUDE_DIR=${GMP_INCLUDE_DIR}"
    "-DGMP_LIBRARY=${GMP_LIBRARY}"
)
if(CMAKE_C_COMPILER_LAUNCHER)
    list(APPEND _helix_libpoly_cmake_args "-DCMAKE_C_COMPILER_LAUNCHER=${CMAKE_C_COMPILER_LAUNCHER}")
endif()
if(APPLE AND CMAKE_OSX_SYSROOT)
    list(APPEND _helix_libpoly_cmake_args "-DCMAKE_OSX_SYSROOT=${CMAKE_OSX_SYSROOT}")
endif()
if(APPLE AND CMAKE_OSX_ARCHITECTURES)
    list(APPEND _helix_libpoly_cmake_args "-DCMAKE_OSX_ARCHITECTURES=${CMAKE_OSX_ARCHITECTURES}")
endif()

set(_helix_libpoly_source_args
    URL "${HELIX_LIBPOLY_URL}"
    URL_HASH "${HELIX_LIBPOLY_URL_HASH}"
    DOWNLOAD_EXTRACT_TIMESTAMP TRUE
)
if(HELIX_LIBPOLY_SOURCE_DIR)
    set(_helix_libpoly_source_args
        SOURCE_DIR "${HELIX_LIBPOLY_SOURCE_DIR}"
    )
endif()

file(MAKE_DIRECTORY "${_helix_libpoly_inc}/poly" "${_helix_libpoly_install}/lib")

ExternalProject_Add(libpoly_ext
    PREFIX "${_helix_libpoly_prefix}"
    ${_helix_libpoly_source_args}
    CMAKE_GENERATOR "${CMAKE_GENERATOR}"
    CMAKE_ARGS ${_helix_libpoly_cmake_args}
    BUILD_COMMAND "${CMAKE_COMMAND}" --build <BINARY_DIR> --target static_pic_poly --parallel ${_helix_libpoly_ncpu}
    INSTALL_COMMAND "${CMAKE_COMMAND}" -E make_directory "${_helix_libpoly_inc}/poly" "${_helix_libpoly_install}/lib"
    COMMAND "${CMAKE_COMMAND}" -E copy_directory <SOURCE_DIR>/include "${_helix_libpoly_inc}/poly"
    COMMAND "${CMAKE_COMMAND}" -E copy <BINARY_DIR>/src/libpicpoly.a "${_helix_libpoly_lib}"
    BUILD_BYPRODUCTS "${_helix_libpoly_lib}"
    LOG_DOWNLOAD ON
    LOG_CONFIGURE ON
    LOG_BUILD ON
    LOG_INSTALL ON
    LOG_MERGED_STDOUTERR ON
    LOG_OUTPUT_ON_FAILURE ON
)

if(NOT TARGET LibPoly::LibPoly)
    add_library(LibPoly::LibPoly STATIC IMPORTED GLOBAL)
    set_target_properties(LibPoly::LibPoly PROPERTIES
        IMPORTED_LOCATION "${_helix_libpoly_lib}"
        INTERFACE_INCLUDE_DIRECTORIES "${_helix_libpoly_inc}"
    )
    if(TARGET GMP::GMP)
        set_property(TARGET LibPoly::LibPoly APPEND PROPERTY INTERFACE_LINK_LIBRARIES GMP::GMP)
    endif()
    add_dependencies(LibPoly::LibPoly libpoly_ext)
endif()

set(LibPoly_LIBRARY "${_helix_libpoly_lib}")
set(LibPoly_INCLUDE_DIR "${_helix_libpoly_inc}")
set(LibPoly_VERSION "${HELIX_LIBPOLY_VERSION}")
set(HELIX_LIBPOLY_BUNDLED ON)
