function(add_helix_cpp_api_test target_name test_name source_file)
    add_executable(${target_name} ${source_file})
    target_compile_features(${target_name} PRIVATE cxx_std_20)
    target_link_libraries(${target_name} PRIVATE Helix::api Helix::warnings)
    if(HELIX_IPO_ENABLED)
        set_property(TARGET ${target_name} PROPERTY INTERPROCEDURAL_OPTIMIZATION_RELEASE ON)
    endif()
    add_test(NAME ${test_name} COMMAND ${target_name})
    set_tests_properties(${test_name} PROPERTIES LABELS "api")
endfunction()

add_executable(helix_test_c_api test_c_api.c)
set_target_properties(helix_test_c_api PROPERTIES C_STANDARD 11 C_STANDARD_REQUIRED ON)
target_link_libraries(helix_test_c_api PRIVATE Helix::api)
target_compile_options(helix_test_c_api PRIVATE -Wall -Wextra -Werror)
if(HELIX_IPO_ENABLED)
    set_property(TARGET helix_test_c_api PROPERTY INTERPROCEDURAL_OPTIMIZATION_RELEASE ON)
endif()
add_test(NAME helix.c_api COMMAND helix_test_c_api)
set_tests_properties(helix.c_api PROPERTIES LABELS "api")

add_helix_cpp_api_test(helix_test_cpp_api            helix.cpp_api            test_cpp_api.cpp)
add_helix_cpp_api_test(helix_test_cpp_api_aggressive helix.cpp_api_aggressive test_cpp_api_aggressive.cpp)
add_helix_cpp_api_test(helix_test_cpp_api_parity     helix.cpp_api_parity     test_cpp_api_parity.cpp)
add_helix_cpp_api_test(helix_test_cpp_api_advanced   helix.cpp_api_advanced   test_cpp_api_advanced.cpp)
add_helix_cpp_api_test(helix_test_cpp_api_parity_r3  helix.cpp_api_parity_r3  test_cpp_api_parity_r3.cpp)
add_helix_cpp_api_test(helix_test_cpp_api_parity_r4  helix.cpp_api_parity_r4  test_cpp_api_parity_r4.cpp)
add_helix_cpp_api_test(helix_test_api_edge_cases     helix.api_edge_cases     test_api_edge_cases.cpp)
add_helix_cpp_api_test(helix_test_api_parity_r6      helix.api_parity_r6      test_api_parity_r6.cpp)
add_helix_cpp_api_test(helix_test_api_parity_r7      helix.api_parity_r7      test_api_parity_r7.cpp)

if(HELIX_BUILD_PYTHON AND TARGET helix_shared AND NOT HELIX_ENABLE_ASAN)
    find_package(Python3 COMPONENTS Interpreter QUIET)
    if(Python3_FOUND)
        file(GLOB HELIX_PYTHON_API_TESTS "${CMAKE_CURRENT_SOURCE_DIR}/test_python_api*.py")
        if(HELIX_PYTHON_API_TESTS)
            add_test(NAME helix.python_api
                COMMAND "${Python3_EXECUTABLE}" -m unittest discover
                        -s "${CMAKE_CURRENT_SOURCE_DIR}"
                        -p "test_python_api*.py"
                        -v
            )
            set_tests_properties(helix.python_api PROPERTIES
                LABELS "api;python"
                ENVIRONMENT "PYTHONPATH=${PROJECT_SOURCE_DIR}/python;HELIX_LIBRARY_PATH=$<TARGET_FILE:helix_shared>"
            )
        endif()
    endif()
endif()
