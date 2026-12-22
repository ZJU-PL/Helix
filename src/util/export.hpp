#pragma once

// Cross-platform symbol visibility macros for Helix shared library (libhelix).
#if defined(_WIN32) || defined(__CYGWIN__)
#  if defined(HELIX_BUILDING_SHARED)
#    define HELIX_API __declspec(dllexport)
#  elif defined(HELIX_USING_SHARED)
#    define HELIX_API __declspec(dllimport)
#  else
#    define HELIX_API
#  endif
#  define HELIX_LOCAL
#elif defined(__GNUC__) || defined(__clang__)
#  if defined(HELIX_BUILDING_SHARED) || defined(HELIX_USING_SHARED)
#    define HELIX_API __attribute__((visibility("default")))
#  else
#    define HELIX_API
#  endif
#  define HELIX_LOCAL __attribute__((visibility("hidden")))
#else
#  define HELIX_API
#  define HELIX_LOCAL
#endif
