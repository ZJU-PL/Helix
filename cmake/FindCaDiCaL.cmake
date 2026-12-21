include(FindPackageHandleStandardArgs)

find_path(CaDiCaL_INCLUDE_DIR
    NAMES ccadical.h
    HINTS
        ${CADICAL_ROOT}
        $ENV{CADICAL_ROOT}
    PATHS
        /opt/homebrew/include
        /usr/local/include
        /usr/include
    PATH_SUFFIXES
        cadical
)

find_library(CaDiCaL_LIBRARY
    NAMES cadical
    HINTS
        ${CADICAL_ROOT}
        $ENV{CADICAL_ROOT}
    PATHS
        /opt/homebrew/lib
        /usr/local/lib
        /usr/lib
)

find_package_handle_standard_args(CaDiCaL
    REQUIRED_VARS CaDiCaL_LIBRARY CaDiCaL_INCLUDE_DIR
)

if(CaDiCaL_FOUND AND NOT TARGET CaDiCaL::CaDiCaL)
    add_library(CaDiCaL::CaDiCaL UNKNOWN IMPORTED)
    set_target_properties(CaDiCaL::CaDiCaL PROPERTIES
        IMPORTED_LOCATION "${CaDiCaL_LIBRARY}"
        INTERFACE_INCLUDE_DIRECTORIES "${CaDiCaL_INCLUDE_DIR}"
    )
endif()

mark_as_advanced(CaDiCaL_INCLUDE_DIR CaDiCaL_LIBRARY)
