# Idempotently make Kissat poll its terminate callback inside kissat_terminated().
# Without this, kissat_set_terminate() stores the callback but never invokes it.
if(NOT DEFINED KISSAT_SRC)
    message(FATAL_ERROR "KISSAT_SRC must be set")
endif()

set(_internal_h "${KISSAT_SRC}/src/internal.h")
set(_terminate_h "${KISSAT_SRC}/src/terminate.h")

file(READ "${_internal_h}" _int_text)
if(NOT _int_text MATCHES "terminate_delay")
    set(_int_anchor "  int (*volatile terminate) (void *);")
    string(FIND "${_int_text}" "${_int_anchor}" _pos)
    if(_pos EQUAL -1)
        message(FATAL_ERROR "Could not locate termination struct anchor in ${_internal_h}")
    endif()
    string(REPLACE
        "${_int_anchor}"
        "${_int_anchor}\n  unsigned terminate_delay;"
        _int_text
        "${_int_text}")
    file(WRITE "${_internal_h}" "${_int_text}")
endif()

file(READ "${_terminate_h}" _term_text)
if(NOT _term_text MATCHES "solver->termination\\.terminate_delay")
    set(_term_anchor "  assert (0 <= bit), assert (bit < 64);")
    string(FIND "${_term_text}" "${_term_anchor}" _pos)
    if(_pos EQUAL -1)
        message(FATAL_ERROR "Could not locate kissat_terminated anchor in ${_terminate_h}")
    endif()
    set(_poll_code
"${_term_anchor}
  if (!solver->termination.flagged && solver->termination.terminate &&
      !solver->termination.terminate_delay--) {
    solver->termination.terminate_delay = 10;
    if (solver->termination.terminate ((void *) solver->termination.state))
      solver->termination.flagged = ~(uint64_t) 0;
  }")
    string(REPLACE "${_term_anchor}" "${_poll_code}" _term_text "${_term_text}")
    file(WRITE "${_terminate_h}" "${_term_text}")
endif()
