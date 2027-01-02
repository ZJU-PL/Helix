// Axes 2 & 3: XL Field-Sensitive Andersen Points-To (~340k constraints, 15-30M+ tuples)
// & XL Steensgaard Points-To (~770k constraints, eqrel serial + ceqrel --par + OpenJDK).
#include "bench_common.hpp"

#include "andersen_default.hpp"
#include "andersen_default_par.hpp"
#include "andersen_trrel_uf.hpp"
#include "andersen_trrel_roaring.hpp"
#include "steens_eqrel.hpp"
#include "steens_ceqrel_par.hpp"

using namespace lattix_bench;

namespace {

template <class Prog>
void andersen_case(const std::string& name) {
    const auto in = andersen_program();
    Prog p;
    fill(p.alloc, in.alloc);
    fill(p.assign, in.assign);
    fill(p.load, in.load);
    fill(p.store, in.store);
    fill(p.vcall, in.vcall);
    fill(p.dispatch, in.dispatch);
    const double ms = time_ms([&] { p.run(); });
    const std::size_t pts_sz = rel_size(p.pts);
    const std::size_t fpts_sz = rel_size(p.fpts);
    report(name, ms, pts_sz, "fpts=" + std::to_string(fpts_sz));
}

template <class Prog>
void steens_xl_case(const std::string& name) {
    const auto f = steensgaard_xl();
    Prog p;
    fill(p.alloc, f.alloc);
    fill(p.assign, f.assign);
    fill(p.load, f.load);
    fill(p.store, f.store);
    const double ms = time_ms([&] { p.run(); });
    report(name, ms, rel_size(p.vpt));
}

void steens_openjdk_case() {
    const Facts f = read_facts(default_facts_dir());
    if (!f.ok) {
        std::fprintf(stderr, "cannot read Steensgaard facts from %s (set LATTIX_STEENSGAARD_FACTS)\n",
                     default_facts_dir().c_str());
        std::exit(3);
    }
    bench_steens_eqrel::LattixProgram p;
    fill(p.alloc, f.alloc);
    fill(p.assign, f.assign);
    fill(p.load, f.load);
    fill(p.store, f.store);
    const double ms = time_ms([&] { p.run(); });
    report("steens_openjdk_eqrel", ms, rel_size(p.vpt));
}

} // namespace

int main(int argc, char** argv) {
    return run_cases(
        argc, argv,
        {
            {"andersen_xl_default", [] { andersen_case<bench_andersen_default::LattixProgram>("andersen_xl_default"); }},
            {"andersen_xl_default_par",
             [] { andersen_case<bench_andersen_default_par::LattixProgram>("andersen_xl_default_par"); }},
            {"andersen_xl_trrel_uf",
             [] { andersen_case<bench_andersen_trrel_uf::LattixProgram>("andersen_xl_trrel_uf"); }},
            {"andersen_xl_trrel_roaring",
             [] { andersen_case<bench_andersen_trrel_roaring::LattixProgram>("andersen_xl_trrel_roaring"); }},
            {"steens_xl_eqrel", [] { steens_xl_case<bench_steens_eqrel::LattixProgram>("steens_xl_eqrel"); }},
            {"steens_xl_ceqrel", [] { steens_xl_case<bench_steens_ceqrel_par::LattixProgram>("steens_xl_ceqrel"); }},
            {"steens_openjdk_eqrel", [] { steens_openjdk_case(); }},
        });
}
