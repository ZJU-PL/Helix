include(ExternalProject)

# Automatic source download and static build of CryptoMiniSat via pure CMake.
set(HELIX_CMS_VERSION "5.11.21" CACHE STRING "Bundled CryptoMiniSat version to download when requested")
set(HELIX_CMS_URL
    "https://github.com/msoos/cryptominisat/archive/${HELIX_CMS_VERSION}.tar.gz"
    CACHE STRING "URL for bundled CryptoMiniSat source archive")
set(HELIX_CMS_URL_HASH
    "SHA256=288fd53d801909af797c72023361a75af3229d1806dbc87a0fcda18f5e03763b"
    CACHE STRING "Checksum for bundled CryptoMiniSat source archive")
set(HELIX_CMS_SOURCE_DIR "" CACHE PATH "Optional local CryptoMiniSat source directory for offline builds")

find_package(Threads REQUIRED)

set(_helix_cms_prefix "${CMAKE_BINARY_DIR}/_deps/cms")
set(_helix_cms_install "${_helix_cms_prefix}/install")
set(_helix_cms_inc "${_helix_cms_install}/include")
set(_helix_cms_lib "${_helix_cms_install}/lib/${CMAKE_STATIC_LIBRARY_PREFIX}cryptominisat5${CMAKE_STATIC_LIBRARY_SUFFIX}")

set(_helix_cms_build_type "Release")
if(CMAKE_BUILD_TYPE STREQUAL "Debug")
    set(_helix_cms_build_type "Debug")
endif()

set(_helix_cms_cmake_args
    "-DCMAKE_BUILD_TYPE=${_helix_cms_build_type}"
    "-DCMAKE_INSTALL_PREFIX=${_helix_cms_install}"
    "-DCMAKE_INSTALL_LIBDIR=lib"
    "-DCMAKE_C_COMPILER=${CMAKE_C_COMPILER}"
    "-DCMAKE_CXX_COMPILER=${CMAKE_CXX_COMPILER}"
    "-DCMAKE_POLICY_VERSION_MINIMUM=3.5"
    "-DCMAKE_EXPORT_NO_PACKAGE_REGISTRY=ON"
    "-DCMAKE_POSITION_INDEPENDENT_CODE=ON"
    "-DCMAKE_CXX_FLAGS=-Wno-deprecated-declarations"
    "-DENABLE_TESTING=OFF"
    "-DENABLE_PYTHON_INTERFACE=OFF"
    "-DBUILD_SHARED_LIBS=OFF"
    "-DNOBREAKID=ON"
    "-DNOM4RI=ON"
    "-DNOSQLITE=ON"
    "-DNOZLIB=ON"
    "-DNOTBUDDY=ON"
    "-DONLY_SIMPLE=ON"
)
if(CMAKE_C_COMPILER_LAUNCHER)
    list(APPEND _helix_cms_cmake_args "-DCMAKE_C_COMPILER_LAUNCHER=${CMAKE_C_COMPILER_LAUNCHER}")
endif()
if(CMAKE_CXX_COMPILER_LAUNCHER)
    list(APPEND _helix_cms_cmake_args "-DCMAKE_CXX_COMPILER_LAUNCHER=${CMAKE_CXX_COMPILER_LAUNCHER}")
endif()
if(APPLE AND CMAKE_OSX_SYSROOT)
    list(APPEND _helix_cms_cmake_args "-DCMAKE_OSX_SYSROOT=${CMAKE_OSX_SYSROOT}")
endif()
if(APPLE AND CMAKE_OSX_ARCHITECTURES)
    list(APPEND _helix_cms_cmake_args "-DCMAKE_OSX_ARCHITECTURES=${CMAKE_OSX_ARCHITECTURES}")
endif()

set(_helix_cms_source_args
    URL "${HELIX_CMS_URL}"
    URL_HASH "${HELIX_CMS_URL_HASH}"
    DOWNLOAD_EXTRACT_TIMESTAMP TRUE
)
if(HELIX_CMS_SOURCE_DIR)
    set(_helix_cms_source_args
        SOURCE_DIR "${HELIX_CMS_SOURCE_DIR}"
    )
endif()

file(MAKE_DIRECTORY "${_helix_cms_inc}")

ExternalProject_Add(cms_ext
    PREFIX "${_helix_cms_prefix}"
    ${_helix_cms_source_args}
    CMAKE_GENERATOR "${CMAKE_GENERATOR}"
    CMAKE_ARGS ${_helix_cms_cmake_args}
    BUILD_BYPRODUCTS "${_helix_cms_lib}"
    LOG_DOWNLOAD ON
    LOG_CONFIGURE ON
    LOG_BUILD ON
    LOG_INSTALL ON
    LOG_MERGED_STDOUTERR ON
    LOG_OUTPUT_ON_FAILURE ON
)

if(NOT TARGET CryptoMiniSat::CryptoMiniSat)
    add_library(CryptoMiniSat::CryptoMiniSat STATIC IMPORTED GLOBAL)
    set_target_properties(CryptoMiniSat::CryptoMiniSat PROPERTIES
        IMPORTED_LOCATION "${_helix_cms_lib}"
        INTERFACE_INCLUDE_DIRECTORIES "${_helix_cms_inc}"
        INTERFACE_LINK_LIBRARIES Threads::Threads
    )
    add_dependencies(CryptoMiniSat::CryptoMiniSat cms_ext)
endif()

set(CryptoMiniSat_LIBRARY "${_helix_cms_lib}")
set(CryptoMiniSat_INCLUDE_DIR "${_helix_cms_inc}")
set(CryptoMiniSat_VERSION "${HELIX_CMS_VERSION}")
set(HELIX_CMS_BUNDLED ON)
