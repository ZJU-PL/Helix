add_library(helix_core STATIC
    # logic (Library-SMTLIB)
    logic/bigint.cpp
    logic/rational.cpp
    logic/logics.cpp
    logic/sort.cpp
    logic/function_symbol.cpp
    logic/theory.cpp
    logic/print_term.cpp
    logic/term_utils.cpp
    logic/formula_let.cpp
    # option
    option/option_map.cpp
    # dpll
    dpll/bool_gate.cpp
    dpll/dpll_engine.cpp
    # sat backends
    sat/dpll_sat_solver.cpp
    sat/cadical_solver.cpp
    sat/kissat_solver.cpp
    sat/cms_solver.cpp
    sat/sat_solver_factory.cpp
    sat/lrat_proof.cpp
    # convert
    convert/smt_affine_term.cpp
    convert/bv_to_int.cpp
    convert/ite_flattener.cpp
    convert/core_preproc.cpp
    convert/clausifier.cpp
    # theory/bv (AIG bit-blaster, BV/Core rewriter, inverter, SLS, UF/Array solvers, BV quantifiers)
    theory/bv/aig.cpp
    theory/bv/bitblaster.cpp
    theory/bv/bv_rewriter.cpp
    theory/bv/bv_normalize.cpp
    theory/bv/bv_abstraction_lemmas.cpp
    theory/bv/bv_preproc.cpp
    theory/bv/bv_inverter.cpp
    theory/bv/bv_fun_solver.cpp
    theory/bv/bv_array_solver.cpp
    theory/bv/bv_sls.cpp
    theory/bv/bv_theory.cpp
    theory/bv/bv_quant.cpp
    # theory/cclosure
    theory/cclosure/cc_term.cpp
    theory/cclosure/cc_triggers.cpp
    theory/cclosure/cclosure.cpp
    theory/cclosure/weak_congruence_path.cpp
    theory/cclosure/fun_stratification.cpp
    theory/cclosure/array_theory.cpp
    theory/cclosure/datatype_theory.cpp
    # theory/linar
    theory/linar/integrality_constraints.cpp
    theory/linar/offset_equalities.cpp
    theory/linar/diophantine_systems.cpp
    theory/linar/linar_solve.cpp
    theory/linar/nonlinear_solve.cpp
    theory/linar/nia_bv_approx.cpp
    # theory/difflogic
    theory/difflogic/diff_logic_theory.cpp
    # theory/quant
    theory/quant/ematching.cpp
    theory/quant/quantifier_theory.cpp
    # model
    model/mbp/mbp.cpp
    model/model.cpp
    # exists_forall
    exists_forall/ef_solver.cpp
    # proof
    proof/resolute_rules.cpp
    proof/proof_tracker.cpp
    proof/alethe_proof.cpp
    proof/proof_simplifier.cpp
    proof/model_prover.cpp
    proof/proof_engine.cpp
    # interpolate
    interpolate/aux_function_remover.cpp
    interpolate/interpolant_purifier.cpp
    interpolate/datatype_interpolator.cpp
    interpolate/array_interpolator.cpp
    interpolate/la_interpolator.cpp
    interpolate/eq_interpolator.cpp
    interpolate/cc_interpolator.cpp
    interpolate/interpolator.cpp
    # util
    util/signal_handler.cpp
    util/statistics.cpp
    # smtlib2 & solver
    smtlib2/smtlib2_parser.cpp
    smtlib2/helix_solver.cpp
    # dimacs
    dimacs/dimacs_parser.cpp
)
add_library(Helix::core ALIAS helix_core)

target_compile_features(helix_core PUBLIC cxx_std_20)
target_include_directories(helix_core
    PUBLIC
        $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}>
        $<INSTALL_INTERFACE:${CMAKE_INSTALL_INCLUDEDIR}/helix>
)
target_link_libraries(helix_core
    PUBLIC
        GMP::GMP
        helix_sanitizers
    PRIVATE
        helix_warnings
)

if(HELIX_HAS_CADICAL)
    target_compile_definitions(helix_core PUBLIC HELIX_HAS_CADICAL)
    if(HELIX_CADICAL_BUNDLED)
        add_dependencies(helix_core cadical_ext)
        target_link_libraries(helix_core
            PUBLIC
                $<BUILD_INTERFACE:CaDiCaL::CaDiCaL>
                $<INSTALL_INTERFACE:$<INSTALL_PREFIX>/${CMAKE_INSTALL_LIBDIR}/libcadical.a>
        )
        install(FILES "${CaDiCaL_LIBRARY}" DESTINATION "${CMAKE_INSTALL_LIBDIR}")
    else()
        target_link_libraries(helix_core PUBLIC CaDiCaL::CaDiCaL)
    endif()
endif()

if(HELIX_HAS_KISSAT)
    target_compile_definitions(helix_core PUBLIC HELIX_HAS_KISSAT)
    if(HELIX_KISSAT_BUNDLED)
        add_dependencies(helix_core kissat_ext)
        target_link_libraries(helix_core
            PUBLIC
                $<BUILD_INTERFACE:Kissat::Kissat>
                $<INSTALL_INTERFACE:$<INSTALL_PREFIX>/${CMAKE_INSTALL_LIBDIR}/libkissat.a>
        )
        install(FILES "${Kissat_LIBRARY}" DESTINATION "${CMAKE_INSTALL_LIBDIR}")
    else()
        target_link_libraries(helix_core PUBLIC Kissat::Kissat)
    endif()
endif()

if(HELIX_HAS_CMS)
    target_compile_definitions(helix_core PUBLIC HELIX_HAS_CMS)
    if(HELIX_CMS_BUNDLED)
        add_dependencies(helix_core cms_ext)
        target_link_libraries(helix_core
            PUBLIC
                $<BUILD_INTERFACE:CryptoMiniSat::CryptoMiniSat>
                $<INSTALL_INTERFACE:$<INSTALL_PREFIX>/${CMAKE_INSTALL_LIBDIR}/libcryptominisat5.a>
                $<INSTALL_INTERFACE:Threads::Threads>
        )
        install(FILES "${CryptoMiniSat_LIBRARY}" DESTINATION "${CMAKE_INSTALL_LIBDIR}")
    else()
        target_link_libraries(helix_core PUBLIC CryptoMiniSat::CryptoMiniSat)
    endif()
endif()

if(HELIX_IPO_ENABLED)
    set_property(TARGET helix_core PROPERTY INTERPROCEDURAL_OPTIMIZATION_RELEASE ON)
endif()

install(TARGETS helix_core helix_warnings helix_sanitizers
    EXPORT HelixTargets
    ARCHIVE DESTINATION "${CMAKE_INSTALL_LIBDIR}"
    LIBRARY DESTINATION "${CMAKE_INSTALL_LIBDIR}"
    RUNTIME DESTINATION "${CMAKE_INSTALL_BINDIR}"
)

install(DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}/"
    DESTINATION "${CMAKE_INSTALL_INCLUDEDIR}/helix"
    FILES_MATCHING
    PATTERN "*.hpp"
)

if(HELIX_BUILD_CLI)
    add_executable(helix main.cpp)
    add_executable(Helix::helix ALIAS helix)
    target_link_libraries(helix PRIVATE helix_core helix_warnings)
    if(HELIX_IPO_ENABLED)
        set_property(TARGET helix PROPERTY INTERPROCEDURAL_OPTIMIZATION_RELEASE ON)
    endif()
    install(TARGETS helix EXPORT HelixTargets RUNTIME DESTINATION "${CMAKE_INSTALL_BINDIR}")
endif()

if(HELIX_BUILD_PROOFCHECK)
    add_executable(helix_proofcheck proof/checker_main.cpp)
    add_executable(Helix::proofcheck ALIAS helix_proofcheck)
    target_link_libraries(helix_proofcheck PRIVATE helix_core helix_warnings)
    if(HELIX_IPO_ENABLED)
        set_property(TARGET helix_proofcheck PROPERTY INTERPROCEDURAL_OPTIMIZATION_RELEASE ON)
    endif()
    install(TARGETS helix_proofcheck EXPORT HelixTargets RUNTIME DESTINATION "${CMAKE_INSTALL_BINDIR}")
endif()
