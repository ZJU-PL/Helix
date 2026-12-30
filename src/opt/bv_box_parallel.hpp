#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "opt/optsmt.hpp"

#include <cstdint>
#include <span>
#include <string>
#include <vector>

namespace helix::opt {

struct BvBoxParallelConfig {
    uint32_t threads = 1;                // 0 = auto (hardware_concurrency), 1 = single-threaded, >=2 = parallel
    uint32_t chunk_bits = 1;             // SAT bit-decision steps per objective checkout (1 = bit-level, >=w = objective-level)
    int64_t timeout_ms = 0;              // Wall-clock budget in milliseconds (0 = unlimited)
    std::string sat_profile = "default"; // "default" | "sat" | "unsat"
};

// Returns true iff all assertions and boxed objectives lie strictly within pure QF_BV
// (Bool + BitVec sorts, nullary uninterpreted constants, defined functions expanding within
// pure QF_BV, standard Core/BV/PB operators, no quantifiers/lambdas/arrays/UF/FP/Int/Real/DT).
bool is_pure_qfbv_box_problem(std::span<Term* const> assertions,
                              std::span<const BoxObjectiveSpec> specs);

// Parallel bit-level divide-and-conquer boxed OMT(BV) optimizer.
// Bit-blasts the hard constraints and all BV objectives once into a shared IPASIR CNF stream,
// then distributes MSB-to-LSB bit-decision chunks across independent CaDiCaL workers sharing
// per-objective decided prefixes and satisfying witness assignments.
// Sets `out_fallback = true` if the problem cannot be exported as pure QF_BV CNF.
SymbaBoxResult optimize_box_bv_parallel(Theory& th,
                                        std::span<Term* const> assertions,
                                        const std::vector<BoxObjectiveSpec>& specs,
                                        const BvBoxParallelConfig& cfg,
                                        bool& out_fallback,
                                        uint64_t* out_sat_calls = nullptr);

} // namespace helix::opt
