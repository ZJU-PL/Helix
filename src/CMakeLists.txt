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
    logic/term_translator.cpp
    # option
    option/option_map.cpp
    # dpll
    dpll/bool_gate.cpp
    dpll/dpll_engine.cpp
    # sat backends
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
    convert/lambda_lift.cpp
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
    # theory/fp (IEEE-754 floating-point: MPFR/SymFPU concrete engine, word-blaster, rewriter)
    theory/fp/symfpu_wrapper.cpp
    theory/fp/fp_value.cpp
    theory/fp/fp_rewriter.cpp
    theory/fp/fp_word_blaster.cpp
    # theory/strings (SMT-LIB 2.6 Strings & RegLan)
    theory/strings/unicode_string.cpp
    theory/strings/string_rewriter.cpp
    theory/strings/string_reductions.cpp
    theory/strings/string_state.cpp
    theory/strings/base_solver.cpp
    theory/strings/bounded_sat_weq.cpp
    theory/strings/core_solver.cpp
    theory/strings/parikh_refuter.cpp
    theory/strings/periodic_rewriter.cpp
    theory/strings/extf_solver.cpp
    theory/strings/morphism_solver.cpp
    theory/strings/symbolic_derive.cpp
    theory/strings/regex_length_abs.cpp
    theory/strings/regexp_solver.cpp
    theory/strings/string_model.cpp
    theory/strings/string_theory.cpp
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
    # theory/nl
    theory/nl/nl_icp.cpp
    theory/nl/nonlinear_solve.cpp
    theory/nl/nia_bv_approx.cpp
    # theory/difflogic
    theory/difflogic/diff_logic_theory.cpp
    # theory/quant
    theory/quant/ematching.cpp
    theory/quant/quantifier_theory.cpp
    theory/quant/sygus_inst.cpp
    theory/user_propagator.cpp
    # model
    model/mbp/lra_qe.cpp
    model/mbp/mbp.cpp
    model/mbp/mbp_arith.cpp
    model/mbp/mbp_array.cpp
    model/mbp/mbp_dt.cpp
    model/mbp/mbp_bv.cpp
    model/mbp/mbi.cpp
    model/model.cpp
    model/model_diagnostics.cpp
    # exists_forall
    exists_forall/ef_solver.cpp
    exists_forall/qsat_solver.cpp
    # opt (OMT / MaxSMT)
    opt/opt_value.cpp
    opt/lp_relaxation.cpp
    opt/sat_maxsat.cpp
    opt/maxsmt.cpp
    opt/optsmt.cpp
    opt/opt_context.cpp
    opt/opt_parse.cpp
    # chc (Constrained Horn Clauses: CEGAR, Tree/Template Interp, BV Encoding, Spacer-PDR)
    chc/chc_clause.cpp
    chc/chc_parser.cpp
    chc/chc_verifier.cpp
    chc/chc_preprocessor.cpp
    chc/chc_symex.cpp
    chc/chc_pred_store.cpp
    chc/chc_tree_interp.cpp
    chc/chc_abstraction.cpp
    chc/chc_template_interp.cpp
    chc/chc_accel.cpp
    chc/chc_cegar.cpp
    chc/chc_bv_encoding.cpp
    chc/chc_bv_signed.cpp
    chc/chc_bit_ic3.cpp
    chc/chc_bit_ic3_encode.cpp
    chc/chc_bit_ic3_houdini.cpp
    chc/chc_bit_ic3_reconstruct.cpp
    chc/chc_prop_solver.cpp
    chc/chc_convex_closure.cpp
    chc/chc_global_guide.cpp
    chc/chc_spacer_iuc.cpp
    chc/chc_spacer.cpp
    chc/chc_quant_array.cpp
    chc/chc_quant_array_analysis.cpp
    chc/chc_linear_ts.cpp
    chc/chc_kind.cpp
    chc/chc_tpa.cpp
    chc/chc_solver.cpp
    # sygus (Syntax-Guided Synthesis engine)
    sygus/sygus_rewriter.cpp
    sygus/sygus_eval.cpp
    sygus/sygus_grammar.cpp
    sygus/sygus_grammar_cons.cpp
    sygus/sygus_grammar_norm.cpp
    sygus/sygus_enumerator.cpp
    sygus/sygus_smart_enum.cpp
    sygus/sygus_sampler.cpp
    sygus/find_synth.cpp
    sygus/sygus_verifier.cpp
    sygus/sygus_cegis.cpp
    sygus/sygus_unif.cpp
    sygus/sygus_pbe.cpp
    sygus/sygus_solver.cpp
    sygus/cegis_core_connective.cpp
    sygus/sygus_abduct.cpp
    sygus/sygus_reconstruct.cpp
    sygus/sygus_single_inv.cpp
    sygus/sygus_inference.cpp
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
    smtlib2/portfolio_driver.cpp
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
target_include_directories(helix_core SYSTEM
    PRIVATE
        $<BUILD_INTERFACE:${PROJECT_SOURCE_DIR}/third_party/symfpu>
)
target_link_libraries(helix_core
    PUBLIC
        GMP::GMP
        helix_sanitizers
    PRIVATE
        helix_warnings
)

if(HELIX_HAS_MPFR)
    target_compile_definitions(helix_core PRIVATE HELIX_HAS_MPFR MPFR_USE_C99_FEATURE=1)
    target_link_libraries(helix_core PUBLIC MPFR::MPFR)
endif()

if(HELIX_HAS_LIBPOLY)
    target_sources(helix_core PRIVATE
        mcsat/mcsat_types.cpp
        mcsat/mcsat_term_table.cpp
        mcsat/variable_db.cpp
        mcsat/trail.cpp
        mcsat/var_queue.cpp
        mcsat/watch_list_manager.cpp
        mcsat/conflict.cpp
        mcsat/bool_plugin.cpp
        mcsat/ite_plugin.cpp
        mcsat/eq_graph.cpp
        mcsat/equality_sensitivity.cpp
        mcsat/ff_poly.cpp
        mcsat/ff_feasible_set_db.cpp
        mcsat/ff_plugin.cpp
        mcsat/weak_eq_graph.cpp
        mcsat/uf_plugin.cpp
        mcsat/na_feasible_set_db.cpp
        mcsat/na_plugin.cpp
        mcsat/l2o.cpp
        mcsat/preprocessor.cpp
        mcsat/mcsat_solver.cpp
        mcsat/helix_mcsat_bridge.cpp
    )
    target_compile_definitions(helix_core PUBLIC HELIX_HAS_LIBPOLY)
    if(HELIX_LIBPOLY_BUNDLED)
        add_dependencies(helix_core libpoly_ext)
        target_link_libraries(helix_core
            PUBLIC
                $<BUILD_INTERFACE:LibPoly::LibPoly>
                $<INSTALL_INTERFACE:$<INSTALL_PREFIX>/${CMAKE_INSTALL_LIBDIR}/libpoly.a>
        )
        install(FILES "${LibPoly_LIBRARY}" DESTINATION "${CMAKE_INSTALL_LIBDIR}")
    else()
        target_link_libraries(helix_core PUBLIC LibPoly::LibPoly)
    endif()
endif()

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

if(HELIX_BUILD_SHARED)
    set_target_properties(helix_core PROPERTIES
        POSITION_INDEPENDENT_CODE ON
        CXX_VISIBILITY_PRESET hidden
        VISIBILITY_INLINES_HIDDEN ON
    )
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
    PATTERN "api" EXCLUDE
)

set(HELIX_API_SOURCES
    api/api_context.cpp
    api/api_ast.cpp
    api/api_solver.cpp
    api/api_ext.cpp
    api/api_tactic.cpp
    api/api_opt.cpp
    api/api_fixedpoint.cpp
    api/api_sygus.cpp
    util/library_info.cpp
)

if(HELIX_BUILD_C_API)
    add_library(helix_api STATIC ${HELIX_API_SOURCES})
    add_library(Helix::api ALIAS helix_api)
    target_compile_features(helix_api PUBLIC cxx_std_20)
    target_include_directories(helix_api
        PUBLIC
            $<BUILD_INTERFACE:${PROJECT_SOURCE_DIR}/include>
            $<INSTALL_INTERFACE:${CMAKE_INSTALL_INCLUDEDIR}>
        PRIVATE
            ${CMAKE_CURRENT_SOURCE_DIR}
    )
    target_link_libraries(helix_api
        PUBLIC
            helix_core
        PRIVATE
            helix_warnings
    )
    if(HELIX_BUILD_SHARED)
        set_target_properties(helix_api PROPERTIES
            POSITION_INDEPENDENT_CODE ON
            CXX_VISIBILITY_PRESET hidden
            VISIBILITY_INLINES_HIDDEN ON
        )
    endif()
    if(HELIX_IPO_ENABLED)
        set_property(TARGET helix_api PROPERTY INTERPROCEDURAL_OPTIMIZATION_RELEASE ON)
    endif()
    install(TARGETS helix_api
        EXPORT HelixTargets
        ARCHIVE DESTINATION "${CMAKE_INSTALL_LIBDIR}"
        LIBRARY DESTINATION "${CMAKE_INSTALL_LIBDIR}"
        RUNTIME DESTINATION "${CMAKE_INSTALL_BINDIR}"
    )
    install(DIRECTORY "${PROJECT_SOURCE_DIR}/include/helix/"
        DESTINATION "${CMAKE_INSTALL_INCLUDEDIR}/helix"
        FILES_MATCHING
        PATTERN "*.h"
    )
endif()

if(HELIX_BUILD_SHARED)
    add_library(helix_shared SHARED
        ${HELIX_API_SOURCES}
    )
    add_library(Helix::shared ALIAS helix_shared)
    set_target_properties(helix_shared PROPERTIES
        OUTPUT_NAME helix
        VERSION "${PROJECT_VERSION}"
        SOVERSION "${PROJECT_VERSION_MAJOR}"
        CXX_VISIBILITY_PRESET hidden
        C_VISIBILITY_PRESET hidden
        VISIBILITY_INLINES_HIDDEN ON
    )
    target_compile_definitions(helix_shared
        PRIVATE
            HELIX_BUILDING_SHARED
            "HELIX_VERSION_STRING=\"${PROJECT_VERSION}\""
        INTERFACE
            HELIX_USING_SHARED
    )
    target_include_directories(helix_shared
        PUBLIC
            $<BUILD_INTERFACE:${PROJECT_SOURCE_DIR}/include>
            $<INSTALL_INTERFACE:${CMAKE_INSTALL_INCLUDEDIR}>
        PRIVATE
            ${CMAKE_CURRENT_SOURCE_DIR}
    )
    target_link_libraries(helix_shared
        PRIVATE
            helix_core
            helix_warnings
    )
    if(APPLE)
        target_link_options(helix_shared PRIVATE
            "LINKER:-exported_symbol,_Helix_*"
            "LINKER:-exported_symbol,_helix_version_string"
        )
    elseif(UNIX)
        target_link_options(helix_shared PRIVATE "LINKER:--exclude-libs,ALL")
    endif()
    if(HELIX_IPO_ENABLED)
        set_property(TARGET helix_shared PROPERTY INTERPROCEDURAL_OPTIMIZATION_RELEASE ON)
    endif()
    install(TARGETS helix_shared
        EXPORT HelixTargets
        ARCHIVE DESTINATION "${CMAKE_INSTALL_LIBDIR}"
        LIBRARY DESTINATION "${CMAKE_INSTALL_LIBDIR}"
        RUNTIME DESTINATION "${CMAKE_INSTALL_BINDIR}"
    )
    if(NOT HELIX_BUILD_C_API)
        install(DIRECTORY "${PROJECT_SOURCE_DIR}/include/helix/"
            DESTINATION "${CMAKE_INSTALL_INCLUDEDIR}/helix"
            FILES_MATCHING
            PATTERN "*.h"
        )
    endif()
endif()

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
