add_subdirectory(unit)

if(HELIX_BUILD_C_API)
    add_subdirectory(api)
endif()

if(HELIX_BUILD_CLI)
    add_subdirectory(regress)
endif()

if(HELIX_BUILD_LATTIX)
    add_subdirectory(lattix)
endif()
