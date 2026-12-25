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
    PATHS
        /opt/homebrew/lib
        /opt/homebrew/opt/mpfr/lib
        /usr/local/lib
        /usr/lib
)

find_package_handle_standard_args(MPFR
    REQUIRED_VARS MPFR_LIBRARY MPFR_INCLUDE_DIR
    VERSION_VAR _MPFR_VERSION
)

if(MPFR_FOUND AND NOT TARGET MPFR::MPFR)
    add_library(MPFR::MPFR UNKNOWN IMPORTED)
    set_target_properties(MPFR::MPFR PROPERTIES
        IMPORTED_LOCATION "${MPFR_LIBRARY}"
        INTERFACE_INCLUDE_DIRECTORIES "${MPFR_INCLUDE_DIR}"
    )
endif()

mark_as_advanced(MPFR_INCLUDE_DIR MPFR_LIBRARY)
