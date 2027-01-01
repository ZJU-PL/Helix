#include "smtlib2/side_engine_hooks.hpp"

#include <iostream>
#include <string_view>

int run_core_cc_quant_tests();
int run_proof_interp_tests();
int run_bv_tests();
int run_fp_tests();
int run_strings_tests();
int run_specrels_tests();
int run_dpll_preproc_tests();
int run_arith_dl_tests();
int run_arrays_quant_tests();
int run_mbp_ef_tests();
int run_parser_tests();
int run_infra_tests();
int run_opt_tests();
int run_mcsat_tests();
int run_chc_tests();
int run_chc_strings_tests();
int run_sygus_wave1_infra_tests();
int run_sygus_grammar_enum_tests();
int run_find_synth_tests();
int run_sygus_core_tests();
int run_sygus_abduct_tests();
int run_sygus_inst_tests();
int run_sygus_pbe_unif_tests();
int run_sygus_si_inf_tests();
int run_sygus_e2e_tests();
int run_sygus_smart_enum_tests();
int run_induct_tests();
int run_fmb_tests();
int run_fo_tests();
int run_tptp_tests();

namespace {

struct TestSuite {
    std::string_view name;
    int (*run)();
};

constexpr TestSuite kSuites[] = {
    {"core_cc_quant", run_core_cc_quant_tests},
    {"proof_interp",  run_proof_interp_tests},
    {"bv",            run_bv_tests},
    {"fp",            run_fp_tests},
    {"strings",       run_strings_tests},
    {"specrels",      run_specrels_tests},
    {"dpll_preproc",  run_dpll_preproc_tests},
    {"arith_dl",      run_arith_dl_tests},
    {"arrays_quant",  run_arrays_quant_tests},
    {"mbp_ef",        run_mbp_ef_tests},
    {"parser",        run_parser_tests},
    {"infra",         run_infra_tests},
    {"opt",               run_opt_tests},
    {"mcsat",             run_mcsat_tests},
    {"chc",               run_chc_tests},
    {"chc_strings",       run_chc_strings_tests},
    {"sygus_wave1_infra", run_sygus_wave1_infra_tests},
    {"sygus_grammar_enum",run_sygus_grammar_enum_tests},
    {"find_synth",        run_find_synth_tests},
    {"sygus_core",        run_sygus_core_tests},
    {"sygus_abduct",      run_sygus_abduct_tests},
    {"sygus_inst",        run_sygus_inst_tests},
    {"sygus_pbe_unif",    run_sygus_pbe_unif_tests},
    {"sygus_si_inf",      run_sygus_si_inf_tests},
    {"sygus_e2e",         run_sygus_e2e_tests},
    {"sygus_smart_enum",  run_sygus_smart_enum_tests},
    {"induct",            run_induct_tests},
    {"fmb",               run_fmb_tests},
    {"fo",                run_fo_tests},
    {"tptp",              run_tptp_tests},
};

void print_suites(std::ostream& out) {
    for (const auto& s : kSuites) out << s.name << '\n';
}

}  // namespace

int main(int argc, char** argv) {
    helix::register_all_side_engines();
    if (argc != 2) {
        std::cerr << "Usage: " << (argc > 0 ? argv[0] : "helix_unit_tests") << " <suite|--list>\n";
        print_suites(std::cerr);
        return 1;
    }
    const std::string_view target{argv[1]};
    if (target == "--list") {
        print_suites(std::cout);
        return 0;
    }
    for (const auto& s : kSuites) {
        if (s.name == target) return s.run();
    }
    std::cerr << "Unknown unit test suite: " << target << "\nAvailable suites:\n";
    print_suites(std::cerr);
    return 1;
}
