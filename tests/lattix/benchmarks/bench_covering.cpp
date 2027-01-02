// Axis 7B: XL Dilworth Covering Index Synthesis on a 5-column relation (1.5M tuples)
// queried across 10 distinct column subsets:
//   [0], [0,1], [0,1,2], [0,1,2,3], [1], [1,2], [1,2,3], [2], [2,3], [2,3,4].
// Compares default hash (11 hash indices: 10 secondary + full set) vs btree_rel
// --covering (Dilworth minimal chain cover: ONLY 3 physical B-Tree indices!).
#include "bench_common.hpp"

#include "covering_default.hpp"
#include "covering_btree.hpp"

using namespace lattix_bench;

namespace {

template <class Prog>
void fill_covering(Prog& p, const Covering5Input& in) {
    fill(p.fact5, in.fact5);
    fill(p.q0, in.q0);
    fill(p.q01, in.q01);
    fill(p.q012, in.q012);
    fill(p.q0123, in.q0123);
    fill(p.q1, in.q1);
    fill(p.q12, in.q12);
    fill(p.q123, in.q123);
    fill(p.q2, in.q2);
    fill(p.q23, in.q23);
    fill(p.q234, in.q234);
}

template <class Prog>
std::size_t total_answers(const Prog& p) {
    return rel_size(p.r0) + rel_size(p.r01) + rel_size(p.r012) + rel_size(p.r0123) + rel_size(p.r1) +
           rel_size(p.r12) + rel_size(p.r123) + rel_size(p.r2) + rel_size(p.r23) + rel_size(p.r234);
}

void covering_default_case() {
    const auto in = covering5_dataset();
    bench_covering_default::LattixProgram p;
    fill_covering(p, in);
    const double ms = time_ms([&] { p.run(); });
    report("covering_xl_default", ms, total_answers(p), "phys_indices=11");
}

void covering_btree_case() {
    const auto in = covering5_dataset();
    bench_covering_btree::LattixProgram p;
    fill_covering(p, in);
    const double ms = time_ms([&] { p.run(); });
    const std::size_t phys = p.fact5.covering_tree_count();
    report("covering_xl_btree", ms, total_answers(p), "phys_indices=" + std::to_string(phys));
}

} // namespace

int main(int argc, char** argv) {
    return run_cases(argc, argv,
                     {
                         {"covering_xl_default", [] { covering_default_case(); }},
                         {"covering_xl_btree", [] { covering_btree_case(); }},
                     });
}
