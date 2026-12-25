include(FindPackageHandleStandardArgs)

find_path(Kissat_INCLUDE_DIR
    NAMES kissat.h
    HINTS
        ${Kissat_ROOT}
        ${KISSAT_ROOT}
        $ENV{Kissat_ROOT}
        $ENV{KISSAT_ROOT}
    PATH_SUFFIXES
        include
        include/kissat
        kissat
    PATHS
        /opt/homebrew/include
        /usr/local/include
        /usr/include
)

find_library(Kissat_LIBRARY
    NAMES kissat
    HINTS
        ${Kissat_ROOT}
        ${KISSAT_ROOT}
        $ENV{Kissat_ROOT}
        $ENV{KISSAT_ROOT}
    PATH_SUFFIXES
        lib
        lib64
    PATHS
        /opt/homebrew/lib
        /usr/local/lib
        /usr/lib
)

find_package_handle_standard_args(Kissat
    REQUIRED_VARS Kissat_LIBRARY Kissat_INCLUDE_DIR
)

if(Kissat_FOUND AND NOT TARGET Kissat::Kissat)
    add_library(Kissat::Kissat UNKNOWN IMPORTED)
    set_target_properties(Kissat::Kissat PROPERTIES
        IMPORTED_LOCATION "${Kissat_LIBRARY}"
        INTERFACE_INCLUDE_DIRECTORIES "${Kissat_INCLUDE_DIR}"
    )
endif()

mark_as_advanced(Kissat_INCLUDE_DIR Kissat_LIBRARY)
