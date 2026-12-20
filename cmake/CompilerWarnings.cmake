function(helix_set_target_warnings target_name)
    if(MSVC)
        target_compile_options(${target_name} INTERFACE
            $<BUILD_INTERFACE:/W4>
            $<BUILD_INTERFACE:$<$<BOOL:${HELIX_WARNINGS_AS_ERRORS}>:/WX>>
        )
    else()
        target_compile_options(${target_name} INTERFACE
            $<BUILD_INTERFACE:-Wall;-Wextra;-Wno-unused-parameter;-Wno-sign-compare>
            $<BUILD_INTERFACE:$<$<BOOL:${HELIX_WARNINGS_AS_ERRORS}>:-Werror>>
        )
    endif()
endfunction()
