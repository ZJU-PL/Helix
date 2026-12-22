#include "util/export.hpp"

#ifndef HELIX_VERSION_STRING
#define HELIX_VERSION_STRING "0.1.0"
#endif

extern "C" HELIX_API const char* helix_version_string(void) {
    return HELIX_VERSION_STRING;
}
