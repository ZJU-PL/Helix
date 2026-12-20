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
    PATHS
        /opt/homebrew/lib
        /usr/local/lib
        /usr/lib
)

find_package_handle_standard_args(GMP
    REQUIRED_VARS GMP_LIBRARY GMP_INCLUDE_DIR
    VERSION_VAR _GMP_VERSION
)

if(GMP_FOUND AND NOT TARGET GMP::GMP)
    add_library(GMP::GMP UNKNOWN IMPORTED)
    set_target_properties(GMP::GMP PROPERTIES
        IMPORTED_LOCATION "${GMP_LIBRARY}"
        INTERFACE_INCLUDE_DIRECTORIES "${GMP_INCLUDE_DIR}"
    )
endif()

mark_as_advanced(GMP_INCLUDE_DIR GMP_LIBRARY)
