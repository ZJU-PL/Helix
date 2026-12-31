add_executable(helix_run_regress run_regress.cpp)
target_compile_features(helix_run_regress PRIVATE cxx_std_20)
target_link_libraries(helix_run_regress PRIVATE Helix::warnings)

file(GLOB_RECURSE _helix_regress_files
    CONFIGURE_DEPENDS
    RELATIVE "${CMAKE_CURRENT_SOURCE_DIR}"
    "*.smt2"
    "*.sy"
    "*.sl"
    "*.p"
    "*.tptp"
    "*.wcnf"
    "*.opb"
    "*.lp"
)
list(SORT _helix_regress_files)

set(_helix_regress_extra_opts "")
set(_helix_regress_ctest_timeout 30)
if(HELIX_ENABLE_ASAN)
    set(_helix_regress_extra_opts "-t" "30000")
    set(_helix_regress_ctest_timeout 45)
endif()

foreach(_rel IN LISTS _helix_regress_files)
    string(REGEX REPLACE "\\.(smt2|sy|sl|p|tptp|wcnf|opb|lp)$" "" _stem "${_rel}")
    string(REPLACE "/" "." _dotted "${_stem}")
    set(_test_name "helix.regress.${_dotted}")

    get_filename_component(_dir "${_rel}" DIRECTORY)
    if(_dir STREQUAL "")
        set(_labels "regress")
    else()
        string(REPLACE "/" "." _dir_label "${_dir}")
        set(_labels "regress;regress.${_dir_label}")
    endif()

    set(_test_extra_opts ${_helix_regress_extra_opts})
    if(_dir STREQUAL "strings" OR _dir MATCHES "^strings/" OR _dir STREQUAL "ff" OR _dir MATCHES "^ff/")
        list(APPEND _test_extra_opts "--check-models")
    elseif(_dir STREQUAL "sygus" OR _dir MATCHES "^sygus/")
        list(APPEND _test_extra_opts "--check-synth-sol")
    elseif(_dir STREQUAL "abduction" OR _dir MATCHES "^abduction/")
        list(APPEND _test_extra_opts "--check-abducts")
    elseif(_dir STREQUAL "sygus_inst" OR _dir MATCHES "^sygus_inst/")
        list(APPEND _test_extra_opts "--sygus-inst=on")
    elseif(_dir STREQUAL "opt" OR _dir MATCHES "^opt/")
        list(APPEND _test_extra_opts "-o" "opt.validate=true")
    endif()

    add_test(
        NAME "${_test_name}"
        COMMAND helix_run_regress "$<TARGET_FILE:helix>" "${CMAKE_CURRENT_SOURCE_DIR}/${_rel}" ${_test_extra_opts}
    )
    set_tests_properties("${_test_name}" PROPERTIES
        LABELS "${_labels}"
        TIMEOUT ${_helix_regress_ctest_timeout}
    )
endforeach()
