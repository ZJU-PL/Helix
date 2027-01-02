// Axis 1: Doop-Style 1-CFA Context-Sensitive, Field-Sensitive Points-To +
// On-the-Fly Virtual Call-Graph Analysis (14 mutually recursive rules).
// Tests serial vs --par (1/4/8/16 threads) against Rust Ascent & ascent_par!.
#include "bench_common.hpp"

#include "doop_1cfa_serial.hpp"
#include "doop_1cfa_par.hpp"

using namespace lattix_bench;

namespace {

template <class Prog>
void doop_case(const std::string& name) {
    const auto in = doop_1cfa_program();
    Prog p;
    fill(p.entry_method, in.entry_method);
    fill(p.alloc_in, in.alloc_in);
    fill(p.move_in, in.move_in);
    fill(p.load_in, in.load_in);
    fill(p.store_in, in.store_in);
    fill(p.cast_in, in.cast_in);
    fill(p.subtype, in.subtype);
    fill(p.vcall_in, in.vcall_in);
    fill(p.actual_arg, in.actual_arg);
    fill(p.call_ret, in.call_ret);
    fill(p.dispatch_table, in.dispatch_table);
    fill(p.this_var, in.this_var);
    fill(p.formal_arg, in.formal_arg);
    fill(p.method_ret, in.method_ret);

    const double ms = time_ms([&] { p.run(); });
    const std::size_t vpts = rel_size(p.var_pts);
    const std::size_t fpts = rel_size(p.field_pts);
    const std::size_t cg = rel_size(p.call_graph);
    const std::size_t reach = rel_size(p.reachable);
    report(name, ms, vpts + fpts,
           "vpts=" + std::to_string(vpts) + " fpts=" + std::to_string(fpts) + " cg=" + std::to_string(cg) +
               " reach=" + std::to_string(reach));
}

} // namespace

int main(int argc, char** argv) {
    return run_cases(argc, argv,
                     {
                         {"doop_1cfa_serial", [] { doop_case<bench_doop_1cfa_serial::LattixProgram>("doop_1cfa_serial"); }},
                         {"doop_1cfa_par", [] { doop_case<bench_doop_1cfa_par::LattixProgram>("doop_1cfa_par"); }},
                     });
}
