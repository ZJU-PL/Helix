set(_helix_api_ctest_timeout 60)
if(HELIX_ENABLE_ASAN)
    set(_helix_api_ctest_timeout 180)
endif()

add_executable(helix_test_c_api test_c_api.c)
set_target_properties(helix_test_c_api PROPERTIES C_STANDARD 11 C_STANDARD_REQUIRED ON)
target_link_libraries(helix_test_c_api PRIVATE Helix::api)
target_compile_options(helix_test_c_api PRIVATE -Wall -Wextra -Werror)
helix_apply_test_lto(helix_test_c_api)
add_test(NAME helix.c_api COMMAND helix_test_c_api)
set_tests_properties(helix.c_api PROPERTIES
    LABELS "api"
    TIMEOUT ${_helix_api_ctest_timeout}
)

add_executable(helix_api_tests
    api_test_runner.cpp
    test_cpp_api.cpp
    test_cpp_api_aggressive.cpp
    test_cpp_api_parity.cpp
    test_cpp_api_advanced.cpp
    test_cpp_api_parity_r3.cpp
    test_cpp_api_parity_r4.cpp
    test_api_edge_cases.cpp
    test_api_parity_r6.cpp
    test_api_parity_r7.cpp
)
target_compile_features(helix_api_tests PRIVATE cxx_std_20)
target_link_libraries(helix_api_tests PRIVATE Helix::api Helix::warnings)
helix_apply_std_pch(helix_api_tests)
helix_apply_test_lto(helix_api_tests)

foreach(suite IN ITEMS
    cpp_api
    cpp_api_aggressive
    cpp_api_parity
    cpp_api_advanced
    cpp_api_parity_r3
    cpp_api_parity_r4
    api_edge_cases
    api_parity_r6
    api_parity_r7
)
    add_test(NAME "helix.${suite}" COMMAND helix_api_tests "${suite}")
    set_tests_properties("helix.${suite}" PROPERTIES
        LABELS "api"
        TIMEOUT ${_helix_api_ctest_timeout}
    )
endforeach()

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
                TIMEOUT ${_helix_api_ctest_timeout}
                ENVIRONMENT "PYTHONPATH=${PROJECT_SOURCE_DIR}/src/api/python;HELIX_LIBRARY_PATH=$<TARGET_FILE:helix_shared>"
            )
        endif()
    endif()
endif()
