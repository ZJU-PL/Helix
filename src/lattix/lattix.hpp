#pragma once

// Lattix umbrella header: standalone C++20 Datalog, Lattice, BYODS, and Souffle runtime.
// Core runtime
#include "lattix/core/hash.hpp"
#include "lattix/core/extract.hpp"
#include "lattix/core/flat_hash.hpp"
#include "lattix/core/btree.hpp"
#include "lattix/core/thread_pool.hpp"
#include "lattix/core/rel_index.hpp"
#include "lattix/core/partitioned_delta.hpp"
#include "lattix/core/aggregators.hpp"
#include "lattix/core/timing.hpp"

// Lattice library
#include "lattix/lattice/lattice.hpp"
#include "lattix/lattice/dual.hpp"
#include "lattix/lattice/ord_lattice.hpp"
#include "lattix/lattice/set.hpp"
#include "lattix/lattice/bounded_set.hpp"
#include "lattix/lattice/constant_propagation.hpp"
#include "lattix/lattice/product.hpp"
#include "lattix/lattice/tuple.hpp"

// BYODS (Bring Your Own Data Structures) library
#include "lattix/byods/ds_concepts.hpp"
#include "lattix/byods/union_find.hpp"
#include "lattix/byods/eqrel.hpp"
#include "lattix/byods/trrel.hpp"
#include "lattix/byods/trrel_uf.hpp"
#include "lattix/byods/trrel_roaring.hpp"
#include "lattix/byods/btree_rel.hpp"
