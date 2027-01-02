// Axis 6: XL Lattice Fixpoints & Multi-Core Scaling (LATTIX_NUM_THREADS=1,2,4,8,16).
// 1. XL APSP Dual<uint32_t> (N=2000, M=16000, 4.0M pairs)
// 2. XL Multi-Source SSSP Dual<uint32_t> (N=200k, M=1.2M, 64 sources, ~12.8M pairs)
// 3. XL Interprocedural Dataflow ConstProp<int64_t> (4k funcs, 100k CFG nodes)
#include "bench_common.hpp"

#include "sp_serial.hpp"
#include "sp_par.hpp"
#include "sssp_serial.hpp"
#include "sssp_par.hpp"
#include "constprop_serial.hpp"
#include "constprop_par.hpp"

using namespace lattix_bench;

namespace {

template <class Prog>
void apsp_case(const std::string& name) {
    const auto edges = apsp_graph();
    Prog p;
    fill(p.edge, edges);
    const double ms = time_ms([&] { p.run(); });
    report(name, ms, rel_size(p.sp));
}

template <class Prog>
void sssp_case(const std::string& name) {
    const auto edges = sssp_graph();
    const auto srcs = sssp_sources();
    Prog p;
    fill(p.edge, edges);
    fill(p.source, srcs);
    const double ms = time_ms([&] { p.run(); });
    report(name, ms, rel_size(p.dist));
}

template <class Prog>
void constprop_case(const std::string& name) {
    const auto in = constprop_program();
    Prog p;
    fill(p.cfg_edge, in.cfg_edge);
    fill(p.call_edge, in.call_edge);
    fill(p.assign_const, in.assign_const);
    fill(p.assign_copy, in.assign_copy);
    fill(p.assign_add_const, in.assign_add_const);
    fill(p.assign_binop_add, in.assign_binop_add);
    fill(p.param_map, in.param_map);
    fill(p.ret_map, in.ret_map);
    const double ms = time_ms([&] { p.run(); });
    report(name, ms, rel_size(p.val));
}

} // namespace

int main(int argc, char** argv) {
    return run_cases(
        argc, argv,
        {
            {"apsp_xl_serial", [] { apsp_case<bench_sp_serial::LattixProgram>("apsp_xl_serial"); }},
            {"apsp_xl_par", [] { apsp_case<bench_sp_par::LattixProgram>("apsp_xl_par"); }},
            {"sssp_xl_serial", [] { sssp_case<bench_sssp_serial::LattixProgram>("sssp_xl_serial"); }},
            {"sssp_xl_par", [] { sssp_case<bench_sssp_par::LattixProgram>("sssp_xl_par"); }},
            {"constprop_xl_serial",
             [] { constprop_case<bench_constprop_serial::LattixProgram>("constprop_xl_serial"); }},
            {"constprop_xl_par", [] { constprop_case<bench_constprop_par::LattixProgram>("constprop_xl_par"); }},
        });
}
