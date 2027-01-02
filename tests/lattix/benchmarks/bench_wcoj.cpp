// Axis 4: Extreme Adversarial WCOJ + Massive Scale-Free Cyclic Queries.
// 1. XL NPRR Bowtie 3-way (16x12k = 2.3B binary pairs vs <150ms WCOJ)
// 2. XL Scale-Free Barabási-Albert Triangles (120k nodes, 1.92M directed edges)
// 3. XL Scale-Free Barabási-Albert 4-Cliques (120k nodes, 1.68M oriented edges)
// 4. XL Scale-Free Barabási-Albert 5-Cliques (100k nodes, 1.60M oriented edges, 10-way join)
#include "bench_common.hpp"

#include "bowtie_hash.hpp"
#include "bowtie_btree.hpp"
#include "bowtie_btree_wcoj.hpp"
#include "cyc_hash.hpp"
#include "cyc_btree.hpp"
#include "cyc_btree_wcoj.hpp"

using namespace lattix_bench;

namespace {

template <class Prog>
void bowtie_case(const std::string& name) {
    const auto in = bowtie_graph();
    Prog p;
    fill(p.r, in.r);
    fill(p.s, in.s);
    fill(p.t, in.t);
    const double ms = time_ms([&] { p.run(); });
    report(name, ms, rel_size(p.tri));
}

template <class Prog>
void ba_triangles_case(const std::string& name) {
    const auto edges = ba_graph(180000, 24, 12, /*directed_both=*/true, 7);
    Prog p;
    fill(p.e, edges);
    const double ms = time_ms([&] { p.run(); });
    report(name, ms, rel_size(p.triangle));
}

template <class Prog>
void ba_clique4_case(const std::string& name) {
    const auto edges = ba_graph(150000, 24, 18, /*directed_both=*/false, 11);
    Prog p;
    fill(p.ce, edges);
    const double ms = time_ms([&] { p.run(); });
    report(name, ms, rel_size(p.clique4));
}

template <class Prog>
void ba_clique5_case(const std::string& name) {
    const auto edges = ba_graph(120000, 28, 20, /*directed_both=*/false, 13);
    Prog p;
    fill(p.c5e, edges);
    const double ms = time_ms([&] { p.run(); });
    report(name, ms, rel_size(p.clique5));
}

} // namespace

int main(int argc, char** argv) {
    return run_cases(
        argc, argv,
        {
            {"bowtie_xl_hash", [] { bowtie_case<bench_bowtie_hash::LattixProgram>("bowtie_xl_hash"); }},
            {"bowtie_xl_btree", [] { bowtie_case<bench_bowtie_btree::LattixProgram>("bowtie_xl_btree"); }},
            {"bowtie_xl_wcoj", [] { bowtie_case<bench_bowtie_btree_wcoj::LattixProgram>("bowtie_xl_wcoj"); }},
            {"ba_triangles_xl_hash",
             [] { ba_triangles_case<bench_cyc_hash::LattixProgram>("ba_triangles_xl_hash"); }},
            {"ba_triangles_xl_btree",
             [] { ba_triangles_case<bench_cyc_btree::LattixProgram>("ba_triangles_xl_btree"); }},
            {"ba_triangles_xl_wcoj",
             [] { ba_triangles_case<bench_cyc_btree_wcoj::LattixProgram>("ba_triangles_xl_wcoj"); }},
            {"ba_clique4_xl_hash", [] { ba_clique4_case<bench_cyc_hash::LattixProgram>("ba_clique4_xl_hash"); }},
            {"ba_clique4_xl_btree", [] { ba_clique4_case<bench_cyc_btree::LattixProgram>("ba_clique4_xl_btree"); }},
            {"ba_clique4_xl_wcoj",
             [] { ba_clique4_case<bench_cyc_btree_wcoj::LattixProgram>("ba_clique4_xl_wcoj"); }},
            {"ba_clique5_xl_hash", [] { ba_clique5_case<bench_cyc_hash::LattixProgram>("ba_clique5_xl_hash"); }},
            {"ba_clique5_xl_btree", [] { ba_clique5_case<bench_cyc_btree::LattixProgram>("ba_clique5_xl_btree"); }},
            {"ba_clique5_xl_wcoj",
             [] { ba_clique5_case<bench_cyc_btree_wcoj::LattixProgram>("ba_clique5_xl_wcoj"); }},
        });
}
