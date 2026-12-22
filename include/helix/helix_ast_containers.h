#pragma once

#include <stdbool.h>
#include <stdint.h>
#include "helix_api.h"

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * AST Vectors (mirrors Z3's z3_ast_containers.h)
 * ========================================================================= */

HELIX_API Helix_ast_vector Helix_mk_ast_vector(Helix_context c);
HELIX_API void Helix_ast_vector_inc_ref(Helix_context c, Helix_ast_vector v);
HELIX_API void Helix_ast_vector_dec_ref(Helix_context c, Helix_ast_vector v);
HELIX_API unsigned Helix_ast_vector_size(Helix_context c, Helix_ast_vector v);
HELIX_API Helix_ast Helix_ast_vector_get(Helix_context c, Helix_ast_vector v, unsigned i);
HELIX_API void Helix_ast_vector_set(Helix_context c, Helix_ast_vector v, unsigned i, Helix_ast a);
HELIX_API void Helix_ast_vector_resize(Helix_context c, Helix_ast_vector v, unsigned n);
HELIX_API void Helix_ast_vector_push(Helix_context c, Helix_ast_vector v, Helix_ast a);
HELIX_API Helix_string Helix_ast_vector_to_string(Helix_context c, Helix_ast_vector v);

/* =========================================================================
 * AST Maps (mirrors Z3's z3_ast_containers.h)
 * ========================================================================= */

HELIX_API Helix_ast_map Helix_mk_ast_map(Helix_context c);
HELIX_API void Helix_ast_map_inc_ref(Helix_context c, Helix_ast_map m);
HELIX_API void Helix_ast_map_dec_ref(Helix_context c, Helix_ast_map m);
HELIX_API bool Helix_ast_map_contains(Helix_context c, Helix_ast_map m, Helix_ast k);
HELIX_API Helix_ast Helix_ast_map_find(Helix_context c, Helix_ast_map m, Helix_ast k);
HELIX_API void Helix_ast_map_insert(Helix_context c, Helix_ast_map m, Helix_ast k, Helix_ast v);
HELIX_API void Helix_ast_map_erase(Helix_context c, Helix_ast_map m, Helix_ast k);
HELIX_API void Helix_ast_map_reset(Helix_context c, Helix_ast_map m);
HELIX_API unsigned Helix_ast_map_size(Helix_context c, Helix_ast_map m);
HELIX_API Helix_ast_vector Helix_ast_map_keys(Helix_context c, Helix_ast_map m);
HELIX_API Helix_string Helix_ast_map_to_string(Helix_context c, Helix_ast_map m);

#ifdef __cplusplus
}
#endif
