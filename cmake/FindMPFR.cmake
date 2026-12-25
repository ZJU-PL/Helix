include(FindPackageHandleStandardArgs)

find_package(PkgConfig QUIET)
if(PkgConfig_FOUND)
    pkg_check_modules(_MPFR QUIET mpfr)
endif()

find_path(MPFR_INCLUDE_DIR
    NAMES mpfr.h
    HINTS
        ${MPFR_ROOT}
        $ENV{MPFR_ROOT}
        ${_MPFR_INCLUDE_DIRS}
    PATH_SUFFIXES include
    PATHS
        /opt/homebrew/include
        /opt/homebrew/opt/mpfr/include
        /usr/local/include
        /usr/include
)

find_library(MPFR_LIBRARY
    NAMES mpfr
    HINTS
        ${MPFR_ROOT}
        $ENV{MPFR_ROOT}
        ${_MPFR_LIBRARY_DIRS}
    PATH_SUFFIXES lib lib64
    PATHS
        /opt/homebrew/lib
        /opt/homebrew/opt/mpfr/lib
        /usr/local/lib
        /usr/lib
)

set(MPFR_VERSION "${_MPFR_VERSION}")
if(NOT MPFR_VERSION AND MPFR_INCLUDE_DIR AND EXISTS "${MPFR_INCLUDE_DIR}/mpfr.h")
    file(STRINGS "${MPFR_INCLUDE_DIR}/mpfr.h" _mpfr_ver_line
        REGEX "^#define[\t ]+MPFR_VERSION_STRING[\t ]+")
    if(_mpfr_ver_line MATCHES "\"([0-9]+\\.[0-9]+\\.[0-9]+[^\"]*)\"")
        set(MPFR_VERSION "${CMAKE_MATCH_1}")
    endif()
endif()

find_package_handle_standard_args(MPFR
    REQUIRED_VARS MPFR_LIBRARY MPFR_INCLUDE_DIR
    VERSION_VAR MPFR_VERSION
)

if(MPFR_FOUND AND NOT TARGET MPFR::MPFR)
    add_library(MPFR::MPFR UNKNOWN IMPORTED)
    set_target_properties(MPFR::MPFR PROPERTIES
        IMPORTED_LOCATION "${MPFR_LIBRARY}"
        INTERFACE_INCLUDE_DIRECTORIES "${MPFR_INCLUDE_DIR}"
    )
    if(TARGET GMP::GMP)
        set_property(TARGET MPFR::MPFR APPEND PROPERTY INTERFACE_LINK_LIBRARIES GMP::GMP)
    endif()
endif()

mark_as_advanced(MPFR_INCLUDE_DIR MPFR_LIBRARY)
