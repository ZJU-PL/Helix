include(FindPackageHandleStandardArgs)

find_path(CaDiCaL_INCLUDE_DIR
    NAMES cadical.hpp
    HINTS
        ${CaDiCaL_ROOT}
        ${CADICAL_ROOT}
        $ENV{CaDiCaL_ROOT}
        $ENV{CADICAL_ROOT}
    PATH_SUFFIXES
        include
        include/cadical
        cadical
    PATHS
        /opt/homebrew/include
        /usr/local/include
        /usr/include
)

find_library(CaDiCaL_LIBRARY
    NAMES cadical
    HINTS
        ${CaDiCaL_ROOT}
        ${CADICAL_ROOT}
        $ENV{CaDiCaL_ROOT}
        $ENV{CADICAL_ROOT}
    PATH_SUFFIXES
        lib
        lib64
    PATHS
        /opt/homebrew/lib
        /usr/local/lib
        /usr/lib
)

set(CaDiCaL_VERSION "")
set(CaDiCaL_VERSION_MAJOR 0)
set(CaDiCaL_VERSION_MINOR 0)
set(CaDiCaL_VERSION_PATCH 0)
if(CaDiCaL_INCLUDE_DIR AND EXISTS "${CaDiCaL_INCLUDE_DIR}/cadical.hpp")
    file(STRINGS "${CaDiCaL_INCLUDE_DIR}/cadical.hpp" _cadical_ver_lines
        REGEX "^#define CADICAL_(MAJOR|MINOR|PATCH) [0-9]+")
    foreach(_line IN LISTS _cadical_ver_lines)
        if(_line MATCHES "^#define CADICAL_MAJOR ([0-9]+)")
            set(CaDiCaL_VERSION_MAJOR "${CMAKE_MATCH_1}")
        elseif(_line MATCHES "^#define CADICAL_MINOR ([0-9]+)")
            set(CaDiCaL_VERSION_MINOR "${CMAKE_MATCH_1}")
        elseif(_line MATCHES "^#define CADICAL_PATCH ([0-9]+)")
            set(CaDiCaL_VERSION_PATCH "${CMAKE_MATCH_1}")
        endif()
    endforeach()
    set(CaDiCaL_VERSION "${CaDiCaL_VERSION_MAJOR}.${CaDiCaL_VERSION_MINOR}.${CaDiCaL_VERSION_PATCH}")
endif()

find_package_handle_standard_args(CaDiCaL
    REQUIRED_VARS CaDiCaL_LIBRARY CaDiCaL_INCLUDE_DIR
    VERSION_VAR CaDiCaL_VERSION
)

if(CaDiCaL_FOUND AND NOT TARGET CaDiCaL::CaDiCaL)
    add_library(CaDiCaL::CaDiCaL UNKNOWN IMPORTED)
    set_target_properties(CaDiCaL::CaDiCaL PROPERTIES
        IMPORTED_LOCATION "${CaDiCaL_LIBRARY}"
        INTERFACE_INCLUDE_DIRECTORIES "${CaDiCaL_INCLUDE_DIR}"
    )
endif()

mark_as_advanced(CaDiCaL_INCLUDE_DIR CaDiCaL_LIBRARY)
