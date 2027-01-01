add_executable(helix_unit_tests
    unit_test_runner.cpp
    test_core_cc_quant.cpp
    test_proof_interp.cpp
    test_bv.cpp
    test_bv_solver.cpp
    test_bv_rewrites.cpp
    test_fp.cpp
    test_strings.cpp
    test_specrels.cpp
    test_dpll_preproc.cpp
    test_arith_dl.cpp
    test_arrays_quant.cpp
    test_mbp_ef.cpp
    test_parser.cpp
    test_infra.cpp
    test_opt.cpp
    test_mcsat.cpp
    test_chc.cpp
    test_chc_engines.cpp
    test_chc_tpa_spacer.cpp
    test_chc_ice.cpp
    test_chc_strings.cpp
    test_chc_symabs.cpp
    test_chc_sessions_proofs.cpp
    test_sygus_wave1_infra.cpp
    test_sygus_grammar_enum.cpp
    test_find_synth.cpp
    test_sygus_core.cpp
    test_sygus_abduct.cpp
    test_sygus_inst.cpp
    test_sygus_pbe_unif.cpp
    test_sygus_si_inf.cpp
    test_sygus_e2e.cpp
    test_sygus_smart_enum.cpp
    test_induct.cpp
    test_fmb.cpp
    test_fo.cpp
    test_tptp.cpp
)
target_link_libraries(helix_unit_tests PRIVATE Helix::core Helix::warnings)
helix_apply_std_pch(helix_unit_tests)
helix_apply_test_lto(helix_unit_tests)

set(_helix_unit_ctest_timeout 120)
if(HELIX_ENABLE_ASAN)
    set(_helix_unit_ctest_timeout 300)
endif()

foreach(suite IN ITEMS
    core_cc_quant
    proof_interp
    bv
    fp
    strings
    specrels
    dpll_preproc
    arith_dl
    arrays_quant
    mbp_ef
    parser
    infra
    opt
    mcsat
    chc
    chc_strings
    sygus_wave1_infra
    sygus_grammar_enum
    find_synth
    sygus_core
    sygus_abduct
    sygus_inst
    sygus_pbe_unif
    sygus_si_inf
    sygus_e2e
    sygus_smart_enum
    induct
    fmb
    fo
    tptp
)
    add_test(NAME "helix.${suite}" COMMAND helix_unit_tests "${suite}")
    set_tests_properties("helix.${suite}" PROPERTIES
        LABELS "unit"
        TIMEOUT ${_helix_unit_ctest_timeout}
    )
endforeach()
