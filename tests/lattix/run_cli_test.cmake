# Runs `lattixc --run <PROGRAM>` and checks both the exit code and the output.
# Usage: cmake -DLATTIXC=... -DPROGRAM=... -DINCLUDE_DIR=... -DCXX=... -DEXPECT=... -P run_cli_test.cmake
foreach(_var LATTIXC PROGRAM EXPECT)
    if(NOT DEFINED ${_var})
        message(FATAL_ERROR "run_cli_test.cmake: ${_var} not set")
    endif()
endforeach()

set(_cmd "${LATTIXC}" --run "${PROGRAM}")
if(DEFINED INCLUDE_DIR AND NOT INCLUDE_DIR STREQUAL "")
    list(APPEND _cmd -I "${INCLUDE_DIR}")
endif()
if(DEFINED CXX AND NOT CXX STREQUAL "")
    list(APPEND _cmd --cxx "${CXX}")
endif()

execute_process(
    COMMAND ${_cmd}
    RESULT_VARIABLE _rc
    OUTPUT_VARIABLE _out
    ERROR_VARIABLE _err
)
message(STATUS "lattixc --run exit code: ${_rc}")
message(STATUS "stdout:\n${_out}")
if(NOT _err STREQUAL "")
    message(STATUS "stderr:\n${_err}")
endif()
if(NOT _rc EQUAL 0)
    message(FATAL_ERROR "lattixc --run failed with exit code ${_rc}")
endif()
string(FIND "${_out}" "${EXPECT}" _pos)
if(_pos EQUAL -1)
    message(FATAL_ERROR "lattixc --run output does not contain expected text: '${EXPECT}'")
endif()
message(STATUS "lattix.cli_run PASSED")
