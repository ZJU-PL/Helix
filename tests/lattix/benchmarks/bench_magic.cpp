// Axis 7A: XL Magic Sets Wall-Clock Demand Pruning.
// Multi-strata dependency & taint graph (N=200k, M=1M, ~49.9M full bottom-up tuples)
// comparing full bottom-up vs --magic demand rewriting.
#include "bench_common.hpp"

#include "magic_reach_full.hpp"
#include "magic_reach_magic.hpp"

using namespace lattix_bench;

namespace {

void magic_full_case() {
    const auto in = xl_magic_dep_graph();
    bench_magic_reach_full::LattixProgram p;
    fill(p.dep_edge, in.dep_edge);
    fill(p.taint_tag, in.taint_tag);
    const double ms = time_ms([&] { p.run(); });
    const std::size_t ans = rel_size(p.impact) + rel_size(p.impact_taint) + rel_size(p.upstream);
    const std::size_t derived = rel_size(p.reach) + ans;
    report("magic_xl_full", ms, ans,
           "impact=" + std::to_string(rel_size(p.impact)) + " taint=" + std::to_string(rel_size(p.impact_taint)) +
               " upstream=" + std::to_string(rel_size(p.upstream)) + " derived=" + std::to_string(derived));
}

void magic_pruned_case() {
    const auto in = xl_magic_dep_graph();
    bench_magic_reach_magic::LattixProgram p;
    fill(p.dep_edge, in.dep_edge);
    fill(p.taint_tag, in.taint_tag);
    const double ms = time_ms([&] { p.run(); });
    const std::size_t ans = rel_size(p.impact) + rel_size(p.impact_taint) + rel_size(p.upstream);
    const std::size_t derived = rel_size(p.__adorned_reach_bf) + rel_size(p.__adorned_reach_fb) +
                                rel_size(p.magic_reach_bf) + rel_size(p.magic_reach_fb) + ans;
    report("magic_xl_magic", ms, ans,
           "impact=" + std::to_string(rel_size(p.impact)) + " taint=" + std::to_string(rel_size(p.impact_taint)) +
               " upstream=" + std::to_string(rel_size(p.upstream)) + " derived=" + std::to_string(derived));
}

} // namespace

int main(int argc, char** argv) {
    return run_cases(argc, argv,
                     {
                         {"magic_xl_full", [] { magic_full_case(); }},
                         {"magic_xl_magic", [] { magic_pruned_case(); }},
                     });
}
