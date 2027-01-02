// Axis 5: XL Transitive Closure & Memory Pressure (22M - 354M closure pairs, multi-GB RSS).
// Compares default hash TC (on 22M anchor), trrel, trrel_uf, and trrel_roaring on
// chain(15000) (112.5M), rand(15000,45000) (~199M), and rand(20000,60000) (~354M).
#include "bench_common.hpp"

#include "tc_default.hpp"
#include "tc_trrel.hpp"
#include "tc_trrel_uf.hpp"
#include "tc_trrel_roaring.hpp"

using namespace lattix_bench;

namespace {

template <class Prog>
void tc_case(const std::string& name, const std::string& workload) {
    const auto edges = tc_input(workload);
    Prog p;
    fill(p.inp, edges);
    const double ms = time_ms([&] { p.run(); });
    report(name, ms, rel_size(p.tc));
}

} // namespace

int main(int argc, char** argv) {
    std::vector<std::pair<std::string, std::function<void()>>> cases;
    for (const std::string w : {"rand5k", "chain15k", "rand15k", "rand20k"}) {
        cases.emplace_back("tc_" + w + "_default",
                           [w] { tc_case<bench_tc_default::LattixProgram>("tc_" + w + "_default", w); });
        cases.emplace_back("tc_" + w + "_trrel",
                           [w] { tc_case<bench_tc_trrel::LattixProgram>("tc_" + w + "_trrel", w); });
        cases.emplace_back("tc_" + w + "_trrel_uf",
                           [w] { tc_case<bench_tc_trrel_uf::LattixProgram>("tc_" + w + "_trrel_uf", w); });
        cases.emplace_back("tc_" + w + "_trrel_roaring",
                           [w] { tc_case<bench_tc_trrel_roaring::LattixProgram>("tc_" + w + "_trrel_roaring", w); });
    }
    return run_cases(argc, argv, cases);
}
