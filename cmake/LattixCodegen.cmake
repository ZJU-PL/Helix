# LattixCodegen.cmake
#
# Provides `lattix_generate_header(...)` to compile `.lattix` (or `.ascent` / `.dl`)
# Datalog/Lattice/BYODS/Souffle specifications into C++20 headers using `Lattix::lattixc`
# with full CMake/Ninja dependency tracking.
#
# Usage:
#   lattix_generate_header(
#       TARGET <target_name>
#       INPUT  <path/to/program.lattix>
#       OUTPUT <path/to/generated.hpp>
#       [FLAGS <flag1> <flag2> ...]
#       [INCLUDE_DIRS <dir1> <dir2> ...]
#       [DEPENDS <extra_dep1> ...]
#   )

function(lattix_generate_header)
    set(options)
    set(oneValueArgs TARGET INPUT OUTPUT)
    set(multiValueArgs FLAGS INCLUDE_DIRS DEPENDS)
    cmake_parse_arguments(LATTIX_GEN "${options}" "${oneValueArgs}" "${multiValueArgs}" ${ARGN})

    if(NOT LATTIX_GEN_TARGET)
        message(FATAL_ERROR "lattix_generate_header: missing required argument TARGET")
    endif()
    if(NOT LATTIX_GEN_INPUT)
        message(FATAL_ERROR "lattix_generate_header: missing required argument INPUT")
    endif()
    if(NOT LATTIX_GEN_OUTPUT)
        message(FATAL_ERROR "lattix_generate_header: missing required argument OUTPUT")
    endif()
    if(NOT TARGET Lattix::lattixc)
        message(FATAL_ERROR "lattix_generate_header: target 'Lattix::lattixc' is not defined")
    endif()

    if(IS_ABSOLUTE "${LATTIX_GEN_INPUT}")
        set(_input_abs "${LATTIX_GEN_INPUT}")
    else()
        set(_input_abs "${CMAKE_CURRENT_SOURCE_DIR}/${LATTIX_GEN_INPUT}")
    endif()

    if(IS_ABSOLUTE "${LATTIX_GEN_OUTPUT}")
        set(_output_abs "${LATTIX_GEN_OUTPUT}")
    else()
        set(_output_abs "${CMAKE_CURRENT_BINARY_DIR}/${LATTIX_GEN_OUTPUT}")
    endif()

    get_filename_component(_input_dir "${_input_abs}" DIRECTORY)
    get_filename_component(_input_name "${_input_abs}" NAME)
    get_filename_component(_output_dir "${_output_abs}" DIRECTORY)
    get_filename_component(_output_name "${_output_abs}" NAME)

    file(MAKE_DIRECTORY "${_output_dir}")

    set(_inc_args "-I" "${_input_dir}")
    foreach(_dir IN LISTS LATTIX_GEN_INCLUDE_DIRS)
        if(IS_ABSOLUTE "${_dir}")
            list(APPEND _inc_args "-I" "${_dir}")
        else()
            list(APPEND _inc_args "-I" "${CMAKE_CURRENT_SOURCE_DIR}/${_dir}")
        endif()
    endforeach()

    add_custom_command(
        OUTPUT "${_output_abs}"
        COMMAND $<TARGET_FILE:Lattix::lattixc>
            "${_input_abs}"
            -o "${_output_abs}"
            ${_inc_args}
            ${LATTIX_GEN_FLAGS}
        DEPENDS
            Lattix::lattixc
            "${_input_abs}"
            ${LATTIX_GEN_DEPENDS}
        COMMENT "Generating Lattix header ${_output_name} from ${_input_name}"
        VERBATIM
    )

    get_target_property(_target_type "${LATTIX_GEN_TARGET}" TYPE)
    if(_target_type STREQUAL "INTERFACE_LIBRARY")
        set(_vis INTERFACE)
    else()
        set(_vis PRIVATE)
    endif()

    target_sources("${LATTIX_GEN_TARGET}" ${_vis} "${_output_abs}")
    target_include_directories("${LATTIX_GEN_TARGET}" ${_vis} "${_output_dir}")
    target_link_libraries("${LATTIX_GEN_TARGET}" ${_vis} Lattix::runtime)
endfunction()
