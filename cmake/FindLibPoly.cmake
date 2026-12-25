include(FindPackageHandleStandardArgs)

find_path(LibPoly_INCLUDE_DIR
    NAMES poly/poly.h
    HINTS
        ${LIBPOLY_ROOT}
        $ENV{LIBPOLY_ROOT}
    PATHS
        /opt/homebrew/include
        /usr/local/include
        /usr/include
)

find_library(LibPoly_LIBRARY
    NAMES poly
    HINTS
        ${LIBPOLY_ROOT}
        $ENV{LIBPOLY_ROOT}
    PATHS
        /opt/homebrew/lib
        /usr/local/lib
        /usr/lib
)

set(LibPoly_VERSION "")
if(LibPoly_INCLUDE_DIR AND EXISTS "${LibPoly_INCLUDE_DIR}/poly/version.h")
    file(STRINGS "${LibPoly_INCLUDE_DIR}/poly/version.h" _lp_ver_lines
        REGEX "^#define LIBPOLY_VERSION")
    foreach(_line IN LISTS _lp_ver_lines)
        if(_line MATCHES "\"([0-9]+\\.[0-9]+\\.[0-9]+)\"")
            set(LibPoly_VERSION "${CMAKE_MATCH_1}")
        endif()
    endforeach()
endif()

find_package_handle_standard_args(LibPoly
    REQUIRED_VARS LibPoly_LIBRARY LibPoly_INCLUDE_DIR
    VERSION_VAR LibPoly_VERSION
)

if(LibPoly_FOUND AND NOT TARGET LibPoly::LibPoly)
    add_library(LibPoly::LibPoly UNKNOWN IMPORTED)
    set_target_properties(LibPoly::LibPoly PROPERTIES
        IMPORTED_LOCATION "${LibPoly_LIBRARY}"
        INTERFACE_INCLUDE_DIRECTORIES "${LibPoly_INCLUDE_DIR}"
    )
    if(TARGET GMP::GMP)
        set_property(TARGET LibPoly::LibPoly APPEND PROPERTY INTERFACE_LINK_LIBRARIES GMP::GMP)
    endif()
endif()

mark_as_advanced(LibPoly_INCLUDE_DIR LibPoly_LIBRARY)
