#include <iostream>
#include <string_view>

int run_cpp_api_tests();
int run_cpp_api_aggressive_tests();
int run_cpp_api_parity_tests();
int run_cpp_api_advanced_tests();
int run_cpp_api_parity_r3_tests();
int run_cpp_api_parity_r4_tests();
int run_api_edge_cases_tests();
int run_api_parity_r6_tests();
int run_api_parity_r7_tests();

namespace {

struct TestSuite {
    std::string_view name;
    int (*run)();
};

constexpr TestSuite kSuites[] = {
    {"cpp_api",            run_cpp_api_tests},
    {"cpp_api_aggressive", run_cpp_api_aggressive_tests},
    {"cpp_api_parity",     run_cpp_api_parity_tests},
    {"cpp_api_advanced",   run_cpp_api_advanced_tests},
    {"cpp_api_parity_r3",  run_cpp_api_parity_r3_tests},
    {"cpp_api_parity_r4",  run_cpp_api_parity_r4_tests},
    {"api_edge_cases",     run_api_edge_cases_tests},
    {"api_parity_r6",      run_api_parity_r6_tests},
    {"api_parity_r7",      run_api_parity_r7_tests},
};

void print_suites(std::ostream& out) {
    for (const auto& s : kSuites) out << s.name << '\n';
}

}  // namespace

int main(int argc, char** argv) {
    if (argc != 2) {
        std::cerr << "Usage: " << (argc > 0 ? argv[0] : "helix_api_tests") << " <suite|--list>\n";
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
    std::cerr << "Unknown API test suite: " << target << "\nAvailable suites:\n";
    print_suites(std::cerr);
    return 1;
}
