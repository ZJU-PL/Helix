function(helix_configure_sublib target)
    target_compile_features(${target} PUBLIC cxx_std_20)
    target_include_directories(${target}
        PUBLIC
            $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}>
            $<INSTALL_INTERFACE:${CMAKE_INSTALL_INCLUDEDIR}/helix>
    )
    target_include_directories(${target} SYSTEM
        PRIVATE
            $<BUILD_INTERFACE:${PROJECT_SOURCE_DIR}/third_party/symfpu>
    )
    target_link_libraries(${target}
        PUBLIC
            GMP::GMP
            helix_sanitizers
        PRIVATE
            helix_warnings
    )
    set_target_properties(${target} PROPERTIES
        ARCHIVE_OUTPUT_DIRECTORY "${PROJECT_BINARY_DIR}/src"
    )
    if(HELIX_BUILD_SHARED)
        set_target_properties(${target} PROPERTIES
            POSITION_INDEPENDENT_CODE ON
            CXX_VISIBILITY_PRESET hidden
            VISIBILITY_INLINES_HIDDEN ON
        )
    endif()
    helix_apply_std_pch(${target})
    helix_apply_lto(${target})
    install(TARGETS ${target}
        EXPORT HelixTargets
        ARCHIVE DESTINATION "${CMAKE_INSTALL_LIBDIR}"
        LIBRARY DESTINATION "${CMAKE_INSTALL_LIBDIR}"
        RUNTIME DESTINATION "${CMAKE_INSTALL_BINDIR}"
    )
endfunction()

# ---------------------------------------------------------------------------
# Strictly-acyclic static sub-library hierarchy + umbrella helix_core
# ---------------------------------------------------------------------------
add_library(helix_cdcl STATIC)
add_library(Helix::cdcl ALIAS helix_cdcl)
helix_configure_sublib(helix_cdcl)

add_library(helix_fmb STATIC)
add_library(Helix::fmb ALIAS helix_fmb)
helix_configure_sublib(helix_fmb)
target_link_libraries(helix_fmb PUBLIC helix_cdcl)

add_library(helix_ef STATIC)
add_library(Helix::ef ALIAS helix_ef)
helix_configure_sublib(helix_ef)
target_link_libraries(helix_ef PUBLIC helix_cdcl)

add_library(helix_opt STATIC)
add_library(Helix::opt ALIAS helix_opt)
helix_configure_sublib(helix_opt)
target_link_libraries(helix_opt PUBLIC helix_cdcl Threads::Threads)

add_library(helix_chc STATIC)
add_library(Helix::chc ALIAS helix_chc)
helix_configure_sublib(helix_chc)
target_link_libraries(helix_chc PUBLIC helix_cdcl helix_opt)

add_library(helix_sygus STATIC)
add_library(Helix::sygus ALIAS helix_sygus)
helix_configure_sublib(helix_sygus)
target_link_libraries(helix_sygus PUBLIC helix_cdcl helix_chc)

add_library(helix_induct STATIC)
add_library(Helix::induct ALIAS helix_induct)
helix_configure_sublib(helix_induct)
target_link_libraries(helix_induct PUBLIC helix_cdcl)

add_library(helix_fo STATIC)
add_library(Helix::fo ALIAS helix_fo)
helix_configure_sublib(helix_fo)
target_link_libraries(helix_fo PUBLIC helix_cdcl)

add_library(helix_tptp STATIC)
add_library(Helix::tptp ALIAS helix_tptp)
helix_configure_sublib(helix_tptp)
target_link_libraries(helix_tptp PUBLIC helix_cdcl helix_fmb)

add_library(helix_dimacs STATIC)
add_library(Helix::dimacs ALIAS helix_dimacs)
helix_configure_sublib(helix_dimacs)
target_link_libraries(helix_dimacs PUBLIC helix_cdcl)

add_library(helix_core STATIC)
add_library(Helix::core ALIAS helix_core)
helix_configure_sublib(helix_core)
target_link_libraries(helix_core
    PUBLIC
        helix_cdcl
        helix_fmb
        helix_ef
        helix_opt
        helix_chc
        helix_sygus
        helix_induct
        helix_fo
        helix_tptp
        helix_dimacs
)

# Register module sources from subdirectories.
add_subdirectory(logic)
add_subdirectory(option)
add_subdirectory(dpll)
add_subdirectory(sat)
add_subdirectory(convert)
add_subdirectory(theory)
add_subdirectory(model)
add_subdirectory(exists_forall)
add_subdirectory(opt)
add_subdirectory(chc)
add_subdirectory(sygus)
add_subdirectory(induct)
add_subdirectory(fmb)
add_subdirectory(fo)
add_subdirectory(proof)
add_subdirectory(interpolate)
add_subdirectory(util)
add_subdirectory(smtlib2)
add_subdirectory(dimacs)
add_subdirectory(tptp)

function(helix_link_dep target dep_target is_bundled ext_dep lib_file install_lib_name)
    if(${is_bundled})
        add_dependencies(${target} ${ext_dep})
        target_link_libraries(${target}
            PUBLIC
                $<BUILD_INTERFACE:${dep_target}>
                $<INSTALL_INTERFACE:$<INSTALL_PREFIX>/${CMAKE_INSTALL_LIBDIR}/${install_lib_name}>
        )
        install(FILES "${lib_file}" DESTINATION "${CMAKE_INSTALL_LIBDIR}")
    else()
        target_link_libraries(${target} PUBLIC ${dep_target})
    endif()
endfunction()

# Required SAT backend: CaDiCaL >= 3.0.
helix_link_dep(helix_cdcl CaDiCaL::CaDiCaL HELIX_CADICAL_BUNDLED cadical_ext "${CaDiCaL_LIBRARY}" "libcadical.a")

if(HELIX_HAS_MPFR)
    target_compile_definitions(helix_cdcl PRIVATE HELIX_HAS_MPFR MPFR_USE_C99_FEATURE=1)
    target_link_libraries(helix_cdcl PUBLIC MPFR::MPFR)
endif()

if(HELIX_HAS_LIBPOLY)
    add_subdirectory(mcsat)
    target_compile_definitions(helix_cdcl PUBLIC HELIX_HAS_LIBPOLY)
    helix_link_dep(helix_cdcl LibPoly::LibPoly HELIX_LIBPOLY_BUNDLED libpoly_ext "${LibPoly_LIBRARY}" "libpoly.a")
endif()

if(HELIX_HAS_KISSAT)
    target_compile_definitions(helix_cdcl PUBLIC HELIX_HAS_KISSAT)
    helix_link_dep(helix_cdcl Kissat::Kissat HELIX_KISSAT_BUNDLED kissat_ext "${Kissat_LIBRARY}" "libkissat.a")
endif()

if(HELIX_HAS_CMS)
    target_compile_definitions(helix_cdcl PUBLIC HELIX_HAS_CMS)
    helix_link_dep(helix_cdcl CryptoMiniSat::CryptoMiniSat HELIX_CMS_BUNDLED cms_ext "${CryptoMiniSat_LIBRARY}" "libcryptominisat5.a")
    if(HELIX_CMS_BUNDLED)
        target_link_libraries(helix_cdcl PUBLIC $<INSTALL_INTERFACE:Threads::Threads>)
    endif()
endif()

install(TARGETS helix_warnings helix_sanitizers
    EXPORT HelixTargets
    ARCHIVE DESTINATION "${CMAKE_INSTALL_LIBDIR}"
    LIBRARY DESTINATION "${CMAKE_INSTALL_LIBDIR}"
    RUNTIME DESTINATION "${CMAKE_INSTALL_BINDIR}"
)

install(DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}/"
    DESTINATION "${CMAKE_INSTALL_INCLUDEDIR}/helix"
    FILES_MATCHING
    PATTERN "*.hpp"
    PATTERN "api" EXCLUDE
)

# C / C++ / Python shared & static API libraries.
add_subdirectory(api)

if(HELIX_BUILD_CLI)
    add_executable(helix main.cpp)
    add_executable(Helix::helix ALIAS helix)
    target_link_libraries(helix PRIVATE helix_core helix_warnings)
    helix_apply_lto(helix)
    install(TARGETS helix EXPORT HelixTargets RUNTIME DESTINATION "${CMAKE_INSTALL_BINDIR}")
endif()

if(HELIX_BUILD_PROOFCHECK)
    add_executable(helix_proofcheck proof/checker_main.cpp)
    add_executable(Helix::proofcheck ALIAS helix_proofcheck)
    target_link_libraries(helix_proofcheck PRIVATE helix_core helix_warnings)
    helix_apply_lto(helix_proofcheck)
    install(TARGETS helix_proofcheck EXPORT HelixTargets RUNTIME DESTINATION "${CMAKE_INSTALL_BINDIR}")
endif()

if(HELIX_BUILD_LATTIX)
    add_subdirectory(lattix)
endif()
