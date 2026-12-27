add_executable(helix_unit_tests
    unit_test_runner.cpp
    test_core_cc_quant.cpp
    test_proof_interp.cpp
    test_bv.cpp
    test_fp.cpp
    test_strings.cpp
    test_dpll_preproc.cpp
    test_arith_dl.cpp
    test_arrays_quant.cpp
    test_mbp_ef.cpp
    test_parser.cpp
    test_infra.cpp
    test_opt.cpp
    test_mcsat.cpp
    test_chc.cpp
)
target_link_libraries(helix_unit_tests PRIVATE Helix::core Helix::warnings)
if(HELIX_IPO_ENABLED)
    set_property(TARGET helix_unit_tests PROPERTY INTERPROCEDURAL_OPTIMIZATION_RELEASE ON)
endif()

foreach(suite IN ITEMS
    core_cc_quant
    proof_interp
    bv
    fp
    strings
    dpll_preproc
    arith_dl
    arrays_quant
    mbp_ef
    parser
    infra
    opt
    mcsat
    chc
)
    add_test(NAME "helix.${suite}" COMMAND helix_unit_tests "${suite}")
    set_tests_properties("helix.${suite}" PROPERTIES LABELS "unit")
endforeach()

add_executable(test_sygus_wave1_infra test_sygus_wave1_infra.cpp)
target_link_libraries(test_sygus_wave1_infra PRIVATE Helix::core Helix::warnings)
if(HELIX_IPO_ENABLED)
    set_property(TARGET test_sygus_wave1_infra PROPERTY INTERPROCEDURAL_OPTIMIZATION_RELEASE ON)
endif()
add_test(NAME "helix.sygus_wave1_infra" COMMAND test_sygus_wave1_infra)
set_tests_properties("helix.sygus_wave1_infra" PROPERTIES LABELS "unit")

add_executable(test_sygus_grammar_enum test_sygus_grammar_enum.cpp)
target_link_libraries(test_sygus_grammar_enum PRIVATE Helix::core Helix::warnings)
if(HELIX_IPO_ENABLED)
    set_property(TARGET test_sygus_grammar_enum PROPERTY INTERPROCEDURAL_OPTIMIZATION_RELEASE ON)
endif()
add_test(NAME "helix.sygus_grammar_enum" COMMAND test_sygus_grammar_enum)
set_tests_properties("helix.sygus_grammar_enum" PROPERTIES LABELS "unit")

add_executable(test_find_synth test_find_synth.cpp)
target_link_libraries(test_find_synth PRIVATE Helix::core Helix::warnings)
if(HELIX_IPO_ENABLED)
    set_property(TARGET test_find_synth PROPERTY INTERPROCEDURAL_OPTIMIZATION_RELEASE ON)
endif()
add_test(NAME "helix.find_synth" COMMAND test_find_synth)
set_tests_properties("helix.find_synth" PROPERTIES LABELS "unit")

add_executable(test_sygus_core test_sygus_core.cpp)
target_link_libraries(test_sygus_core PRIVATE Helix::core Helix::warnings)
if(HELIX_IPO_ENABLED)
    set_property(TARGET test_sygus_core PROPERTY INTERPROCEDURAL_OPTIMIZATION_RELEASE ON)
endif()
add_test(NAME "helix.sygus_core" COMMAND test_sygus_core)
set_tests_properties("helix.sygus_core" PROPERTIES LABELS "unit")

add_executable(test_sygus_abduct test_sygus_abduct.cpp)
target_link_libraries(test_sygus_abduct PRIVATE Helix::core Helix::warnings)
if(HELIX_IPO_ENABLED)
    set_property(TARGET test_sygus_abduct PROPERTY INTERPROCEDURAL_OPTIMIZATION_RELEASE ON)
endif()
add_test(NAME "helix.sygus_abduct" COMMAND test_sygus_abduct)
set_tests_properties("helix.sygus_abduct" PROPERTIES LABELS "unit")

add_executable(test_sygus_inst test_sygus_inst.cpp)
target_link_libraries(test_sygus_inst PRIVATE Helix::core Helix::warnings)
if(HELIX_IPO_ENABLED)
    set_property(TARGET test_sygus_inst PROPERTY INTERPROCEDURAL_OPTIMIZATION_RELEASE ON)
endif()
add_test(NAME "helix.sygus_inst" COMMAND test_sygus_inst)
set_tests_properties("helix.sygus_inst" PROPERTIES LABELS "unit")

add_executable(test_sygus_pbe_unif test_sygus_pbe_unif.cpp)
target_link_libraries(test_sygus_pbe_unif PRIVATE Helix::core Helix::warnings)
if(HELIX_IPO_ENABLED)
    set_property(TARGET test_sygus_pbe_unif PROPERTY INTERPROCEDURAL_OPTIMIZATION_RELEASE ON)
endif()
add_test(NAME "helix.sygus_pbe_unif" COMMAND test_sygus_pbe_unif)
set_tests_properties("helix.sygus_pbe_unif" PROPERTIES LABELS "unit")

add_executable(test_sygus_si_inf test_sygus_si_inf.cpp)
target_link_libraries(test_sygus_si_inf PRIVATE Helix::core Helix::warnings)
if(HELIX_IPO_ENABLED)
    set_property(TARGET test_sygus_si_inf PROPERTY INTERPROCEDURAL_OPTIMIZATION_RELEASE ON)
endif()
add_test(NAME "helix.sygus_si_inf" COMMAND test_sygus_si_inf)
set_tests_properties("helix.sygus_si_inf" PROPERTIES LABELS "unit")

add_executable(test_sygus_e2e test_sygus_e2e.cpp)
target_link_libraries(test_sygus_e2e PRIVATE Helix::core Helix::warnings)
if(HELIX_IPO_ENABLED)
    set_property(TARGET test_sygus_e2e PROPERTY INTERPROCEDURAL_OPTIMIZATION_RELEASE ON)
endif()
add_test(NAME "helix.sygus_e2e" COMMAND test_sygus_e2e)
set_tests_properties("helix.sygus_e2e" PROPERTIES LABELS "unit")

add_executable(test_sygus_smart_enum test_sygus_smart_enum.cpp)
target_link_libraries(test_sygus_smart_enum PRIVATE Helix::core Helix::warnings)
if(HELIX_IPO_ENABLED)
    set_property(TARGET test_sygus_smart_enum PROPERTY INTERPROCEDURAL_OPTIMIZATION_RELEASE ON)
endif()
add_test(NAME "helix.sygus_smart_enum" COMMAND test_sygus_smart_enum)
set_tests_properties("helix.sygus_smart_enum" PROPERTIES LABELS "unit")
