add_executable(helix_tests unit_tests.cpp)
target_link_libraries(helix_tests PRIVATE Helix::core Helix::warnings)
if(HELIX_IPO_ENABLED)
    set_property(TARGET helix_tests PROPERTY INTERPROCEDURAL_OPTIMIZATION_RELEASE ON)
endif()

add_test(NAME helix.unit_tests COMMAND helix_tests)
