include(FindPackageHandleStandardArgs)

find_package(PkgConfig QUIET)
if(PkgConfig_FOUND)
    pkg_check_modules(_GMP QUIET gmp)
endif()

find_path(GMP_INCLUDE_DIR
    NAMES gmp.h
    HINTS
        ${GMP_ROOT}
        $ENV{GMP_ROOT}
        ${_GMP_INCLUDE_DIRS}
    PATH_SUFFIXES include
    PATHS
        /opt/homebrew/include
        /usr/local/include
        /usr/include
)

find_library(GMP_LIBRARY
    NAMES gmp
    HINTS
        ${GMP_ROOT}
        $ENV{GMP_ROOT}
        ${_GMP_LIBRARY_DIRS}
    PATH_SUFFIXES lib lib64
    PATHS
        /opt/homebrew/lib
        /usr/local/lib
        /usr/lib
)

set(GMP_VERSION "${_GMP_VERSION}")
if(NOT GMP_VERSION AND GMP_INCLUDE_DIR AND EXISTS "${GMP_INCLUDE_DIR}/gmp.h")
    file(STRINGS "${GMP_INCLUDE_DIR}/gmp.h" _gmp_ver_lines
        REGEX "^#define[\t ]+__GNU_MP_VERSION")
    set(_gmp_major "")
    set(_gmp_minor "")
    set(_gmp_patch "")
    foreach(_line IN LISTS _gmp_ver_lines)
        if(_line MATCHES "^#define[\t ]+__GNU_MP_VERSION[\t ]+([0-9]+)")
            set(_gmp_major "${CMAKE_MATCH_1}")
        elseif(_line MATCHES "^#define[\t ]+__GNU_MP_VERSION_MINOR[\t ]+([0-9]+)")
            set(_gmp_minor "${CMAKE_MATCH_1}")
        elseif(_line MATCHES "^#define[\t ]+__GNU_MP_VERSION_PATCHLEVEL[\t ]+([0-9]+)")
            set(_gmp_patch "${CMAKE_MATCH_1}")
        endif()
    endforeach()
    if(NOT _gmp_major STREQUAL "" AND NOT _gmp_minor STREQUAL "" AND NOT _gmp_patch STREQUAL "")
        set(GMP_VERSION "${_gmp_major}.${_gmp_minor}.${_gmp_patch}")
    endif()
endif()

find_package_handle_standard_args(GMP
    REQUIRED_VARS GMP_LIBRARY GMP_INCLUDE_DIR
    VERSION_VAR GMP_VERSION
)

if(GMP_FOUND AND NOT TARGET GMP::GMP)
    add_library(GMP::GMP UNKNOWN IMPORTED)
    set_target_properties(GMP::GMP PROPERTIES
        IMPORTED_LOCATION "${GMP_LIBRARY}"
        INTERFACE_INCLUDE_DIRECTORIES "${GMP_INCLUDE_DIR}"
    )
endif()

mark_as_advanced(GMP_INCLUDE_DIR GMP_LIBRARY)
