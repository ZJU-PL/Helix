#pragma once

#include "lattix/compiler/ast.hpp"
#include "lattix/compiler/souffle_ast.hpp"

#include <string>
#include <unordered_map>
#include <vector>

namespace lattix::compiler::souffle {

struct LowerOptions {
    std::string struct_name = "SouffleProgram";
    std::string target_namespace;
    bool emit_main = false;
    bool emit_lattix_debug = false;
    bool parallel = false;
    std::string default_fact_dir = ".";
    std::string default_out_dir = ".";
};

struct LowerResult {
    lattix::compiler::ProgramAst lattix_ast;
    std::string lattix_debug_text;
    std::vector<std::string> relation_names;
    std::unordered_map<std::string, std::string> rel_cpp_names;
    std::vector<std::string> input_relations;
    std::vector<std::string> output_relations;
    std::vector<std::string> printsize_relations;
};

// Perform complete Souffle 2.5 semantic analysis & lowering to Lattix ProgramAst:
//   1. Component instantiation & flattening (.comp, <T...>, inheritance, .override, nested .init)
//   2. Type resolution & constraint-based polymorphic type inference (subtypes, unions, records, ADTs)
//   3. Hygienic inline relation expansion (including negated inline literals & DNF)
//   4. Subsumption (non-recursive pruning + recursive lattice lowering)
//   5. Choice-domain BYODS provider & eqrel mapping
//   6. Aggregate lifting & stratified witness lowering (count/min/max/sum/mean + witness export)
//   7. Record/ADT construction & destructuring, range() -> for, autoinc(), all intrinsic functors
//   8. Grounding-aware body scheduling & Lattix ProgramAst + Souffle I/O / CLI generation
[[nodiscard]] LowerResult lower_souffle_to_lattix(
    const SouffleProgram& prog,
    const LowerOptions& opts = {});

} // namespace lattix::compiler::souffle
