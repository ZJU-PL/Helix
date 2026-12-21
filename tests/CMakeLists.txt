add_subdirectory(unit)

if(HELIX_BUILD_CLI)
    add_subdirectory(regress)
endif()
