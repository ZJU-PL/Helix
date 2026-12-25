include(FindPackageHandleStandardArgs)

find_path(CryptoMiniSat_INCLUDE_DIR
    NAMES cryptominisat5/cryptominisat.h
    HINTS
        ${CryptoMiniSat_ROOT}
        ${CMS_ROOT}
        ${CRYPTOMINISAT_ROOT}
        $ENV{CryptoMiniSat_ROOT}
        $ENV{CMS_ROOT}
        $ENV{CRYPTOMINISAT_ROOT}
    PATH_SUFFIXES include
    PATHS
        /opt/homebrew/include
        /usr/local/include
        /usr/include
)

find_library(CryptoMiniSat_LIBRARY
    NAMES cryptominisat5
    HINTS
        ${CryptoMiniSat_ROOT}
        ${CMS_ROOT}
        ${CRYPTOMINISAT_ROOT}
        $ENV{CryptoMiniSat_ROOT}
        $ENV{CMS_ROOT}
        $ENV{CRYPTOMINISAT_ROOT}
    PATH_SUFFIXES lib lib64
    PATHS
        /opt/homebrew/lib
        /usr/local/lib
        /usr/lib
)

find_package_handle_standard_args(CryptoMiniSat
    REQUIRED_VARS CryptoMiniSat_LIBRARY CryptoMiniSat_INCLUDE_DIR
)

if(CryptoMiniSat_FOUND AND NOT TARGET CryptoMiniSat::CryptoMiniSat)
    add_library(CryptoMiniSat::CryptoMiniSat UNKNOWN IMPORTED)
    set_target_properties(CryptoMiniSat::CryptoMiniSat PROPERTIES
        IMPORTED_LOCATION "${CryptoMiniSat_LIBRARY}"
        INTERFACE_INCLUDE_DIRECTORIES "${CryptoMiniSat_INCLUDE_DIR}"
    )
endif()

mark_as_advanced(CryptoMiniSat_INCLUDE_DIR CryptoMiniSat_LIBRARY)
