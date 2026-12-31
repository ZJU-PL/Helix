set(HELIX_API_SOURCES
    api_context.cpp
    api_ast_sorts_core.cpp
    api_ast_arith_bv_fp.cpp
    api_ast_quant_inspect.cpp
    api_solver.cpp
    api_ext.cpp
    api_tactic.cpp
    api_opt.cpp
    api_fixedpoint.cpp
    api_sygus.cpp
    "${PROJECT_SOURCE_DIR}/src/util/library_info.cpp"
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
            "${PROJECT_SOURCE_DIR}/src"
    )
    target_link_libraries(helix_api
        PUBLIC
            helix_core
        PRIVATE
            helix_warnings
    )
    set_target_properties(helix_api PROPERTIES
        ARCHIVE_OUTPUT_DIRECTORY "${PROJECT_BINARY_DIR}/src"
    )
    if(HELIX_BUILD_SHARED)
        set_target_properties(helix_api PROPERTIES
            POSITION_INDEPENDENT_CODE ON
            CXX_VISIBILITY_PRESET hidden
            VISIBILITY_INLINES_HIDDEN ON
        )
    endif()
    helix_apply_std_pch(helix_api)
    helix_apply_lto(helix_api)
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
    add_library(helix_shared SHARED ${HELIX_API_SOURCES})
    add_library(Helix::shared ALIAS helix_shared)
    set_target_properties(helix_shared PROPERTIES
        OUTPUT_NAME helix
        VERSION "${PROJECT_VERSION}"
        SOVERSION "${PROJECT_VERSION_MAJOR}"
        LIBRARY_OUTPUT_DIRECTORY "${PROJECT_BINARY_DIR}/src"
        RUNTIME_OUTPUT_DIRECTORY "${PROJECT_BINARY_DIR}/src"
        ARCHIVE_OUTPUT_DIRECTORY "${PROJECT_BINARY_DIR}/src"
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
            "${PROJECT_SOURCE_DIR}/src"
    )
    target_link_libraries(helix_shared
        PRIVATE
            helix_core
            helix_warnings
    )
    if(WIN32)
        set_target_properties(helix_shared PROPERTIES PREFIX "")
    endif()
    if(APPLE)
        target_link_options(helix_shared PRIVATE
            "LINKER:-exported_symbol,_Helix_*"
            "LINKER:-exported_symbol,_helix_version_string"
        )
    elseif(UNIX OR MINGW)
        target_link_options(helix_shared PRIVATE "LINKER:--exclude-libs,ALL")
    endif()
    helix_apply_std_pch(helix_shared)
    helix_apply_lto(helix_shared)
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
