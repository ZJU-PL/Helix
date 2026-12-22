#pragma once

/*
 * Cross-platform export and type-definition macros for the Helix C API.
 * Mirrors Z3's z3_macros.h conventions while supporting Windows DLL import/export.
 */

#ifndef HELIX_API
#  if defined(_WIN32) || defined(__CYGWIN__)
#    if defined(HELIX_BUILDING_SHARED)
#      define HELIX_API __declspec(dllexport)
#    elif defined(HELIX_USING_SHARED)
#      define HELIX_API __declspec(dllimport)
#    else
#      define HELIX_API
#    endif
#  elif defined(__GNUC__) || defined(__clang__)
#    if defined(HELIX_BUILDING_SHARED) || defined(HELIX_USING_SHARED)
#      define HELIX_API __attribute__((visibility("default")))
#    else
#      define HELIX_API
#    endif
#  else
#    define HELIX_API
#  endif
#endif

#ifndef HELIX_DEFINE_TYPE
#  define HELIX_DEFINE_TYPE(T) typedef struct _ ## T *T
#endif

#ifndef HELIX_DECLARE_CLOSURE
#  define HELIX_DECLARE_CLOSURE(_NAME_, _RETURN_, _ARGS_) typedef _RETURN_ (*_NAME_) _ARGS_
#endif
