#include "test_helpers.hpp"

#include "logic/smtlib_constants.hpp"
#include "smtlib2/portfolio_driver.hpp"
#include "tptp/tptp_driver.hpp"
#include "tptp/tptp_parser.hpp"

#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using namespace helix;
using namespace helix::tptp;
using helix_test::SilentLogger;

namespace {

int g_passed = 0;

struct TptpRunOutput {
    TptpSolveResult result;
    std::string stdout_text;
};

TptpRunOutput run_tptp(const std::string& input,
                       const std::vector<std::pair<std::string, std::string>>& opts = {},
                       bool respect_user_side_engines = false,
                       const std::string& base_dir = "") {
    SilentLogger log;
    OptionMap options(log, false);
    for (const auto& [k, v] : opts) {
        options.set_from_string(k, v);
    }
    HelixSolver solver(options);
    std::ostringstream out;
    TptpDriverConfig cfg;
    cfg.respect_user_side_engines = respect_user_side_engines;
    TptpDriver driver(solver, options, out, cfg);
    TptpSolveResult res = driver.solve_string(input, "<test>", base_dir);
    return {std::move(res), out.str()};
}

TptpRunOutput run_tptp_cfg(const std::string& input,
                           TptpDriverConfig cfg,
                           const std::vector<std::pair<std::string, std::string>>& opts = {},
                           const std::string& source_name = "<test>",
                           const std::string& base_dir = "") {
    SilentLogger log;
    OptionMap options(log, false);
    for (const auto& [k, v] : opts) {
        options.set_from_string(k, v);
    }
    HelixSolver solver(options);
    std::ostringstream out;
    TptpDriver driver(solver, options, out, std::move(cfg));
    TptpSolveResult res = driver.solve_string(input, source_name, base_dir);
    CHECK(!solver.tptp_proof_trace()); // RAII guard always restores proof trace flag
    return {std::move(res), out.str()};
}

TptpRunOutput run_tptp_file(const std::string& path,
                            const std::vector<std::pair<std::string, std::string>>& opts = {}) {
    SilentLogger log;
    OptionMap options(log, false);
    for (const auto& [k, v] : opts) {
        options.set_from_string(k, v);
    }
    HelixSolver solver(options);
    std::ostringstream out;
    TptpDriver driver(solver, options, out);
    TptpSolveResult res = driver.solve_file(path);
    return {std::move(res), out.str()};
}

void write_text_file(const std::filesystem::path& p, const std::string& content) {
    std::filesystem::create_directories(p.parent_path());
    std::ofstream ofs(p, std::ios::binary);
    CHECK(ofs.is_open());
    ofs << content;
}

void test_tptp_theory_and_parser_ast() {
    // 1. Verify TPTP_i sort is registered cleanly in Theory.
    {
        SilentLogger log;
        OptionMap opts(log, false);
        HelixSolver solver(opts);
        std::ostringstream out;
        TptpDriver driver(solver, opts, out);
        auto rs = driver.solve_string("fof(a, axiom, p(c)).\n");
        CHECK(rs.ok && rs.szs == SzsStatus::Satisfiable);
        CHECK(solver.theory().lookup_sort_symbol("TPTP_i") != nullptr);
    }

    // 2. Verify TF1 parser AST details: multi-arity $tType constructors, !>[A:$tType] signatures,
    //    polymorphic applications, and polymorphic quantifiers.
    {
        const std::string tf1_ast = R"(
            tff(t1, type, list : $tType > $tType).
            tff(t2, type, pair : ($tType * $tType) > $tType).
            tff(t3, type, map3 : ($tType * $tType * $tType) > $tType).
            tff(f1, type, nil : !>[A: $tType]: list(A)).
            tff(f2, type, cons : !>[A: $tType]: ((A * list(A)) > list(A))).
            tff(p1, type, mem : !>[A: $tType]: ((A * list(A)) > $o)).
            tff(ax1, axiom, ![A: $tType, X: A]: ![Xs: list(A)]: mem(A, X, cons(A, X, Xs))).
            tff(g1, conjecture, mem($int, 1, cons($int, 1, nil($int)))).
        )";
        TptpParser parser;
        TptpProblem prob = parser.parse_string(tf1_ast, "tf1_ast");
        CHECK(!prob.has_unsupported_thf);
        CHECK(prob.items.size() == 8);
        CHECK(prob.items[0].type_decl->type.is_tType && prob.items[0].type_decl->type.type_ctor_arity == 1);
        CHECK(prob.items[1].type_decl->type.is_tType && prob.items[1].type_decl->type.type_ctor_arity == 2);
        CHECK(prob.items[2].type_decl->type.is_tType && prob.items[2].type_decl->type.type_ctor_arity == 3);
        CHECK(prob.items[3].type_decl->type.type_params.size() == 1);
        CHECK(prob.items[3].type_decl->type.arg_types.empty());
        CHECK(prob.items[3].type_decl->type.ret_type.name == "list");
        CHECK(prob.items[4].type_decl->type.arg_types.size() == 2);
        CHECK(prob.items[6].formula->bound_vars.size() == 2);
        CHECK(prob.items[6].formula->bound_vars[0].is_type_var);
        CHECK(prob.items[6].formula->bound_vars[1].type_node.kind == TptpTypeNode::Kind::Var);
    }

    // 3. Verify num_type_decls accounting in TptpSolveResult.
    {
        const std::string tff_multi = R"(
            tff(s1_t, type, person : $tType).
            tff(s2_t, type, book : $tType).
            tff(f_t, type, ( favorite : (person * book) > book )).
            tff(p_t, type, likes : (person * book) > $o).
            tff(alice_t, type, alice : person).
            tff(b1_t, type, b1 : book).
            tff(ax1, axiom, ! [P : person, B : book] : likes(P, favorite(P, B))).
            tff(goal, conjecture, ? [B : book] : likes(alice, B)).
        )";
        auto r = run_tptp(tff_multi);
        CHECK(r.result.ok && r.result.szs == SzsStatus::Theorem);
        CHECK(r.result.num_type_decls == 6);
    }

    std::cout << "[PASS] test_tptp_theory_and_parser_ast\n";
    ++g_passed;
}

void test_includes_selection_diamond_env_and_cycles() {
    namespace fs = std::filesystem;
    const fs::path tmp_root = fs::temp_directory_path() / "helix_tptp_unit_test_inc";
    std::error_code ec;
    fs::remove_all(tmp_root, ec);
    fs::create_directories(tmp_root / "sub", ec);

    // Relative include + diamond include + selective include
    write_text_file(tmp_root / "common.ax", R"(
        fof(ax_keep, axiom, ! [X] : (a(X) => b(X))).
        fof(ax_skip, axiom, ! [X] : (b(X) => c(X))).
    )");
    write_text_file(tmp_root / "left.ax", R"(
        include('common.ax').
        fof(left_ax, axiom, a(k)).
    )");
    write_text_file(tmp_root / "right.ax", R"(
        include('common.ax').
        fof(right_ax, axiom, ! [X] : (c(X) => d(X))).
    )");
    write_text_file(tmp_root / "main_diamond.p", R"(
        include('left.ax').
        include('right.ax').
        fof(goal, conjecture, d(k)).
    )");
    auto rd = run_tptp_file((tmp_root / "main_diamond.p").string());
    CHECK(rd.result.ok && rd.result.szs == SzsStatus::Theorem);

    // Selective include: include only ax_keep (NOT ax_skip), so c(k) is NOT provable!
    write_text_file(tmp_root / "main_sel.p", R"(
        include('common.ax', [ax_keep]).
        fof(base, axiom, a(k)).
        fof(goal_ok, conjecture, b(k)).
    )");
    CHECK(run_tptp_file((tmp_root / "main_sel.p").string()).result.szs == SzsStatus::Theorem);

    write_text_file(tmp_root / "main_sel_neg.p", R"(
        include('common.ax', [ax_keep]).
        fof(base, axiom, a(k)).
        fof(goal_missing, conjecture, c(k)).
    )");
    CHECK(run_tptp_file((tmp_root / "main_sel_neg.p").string()).result.szs == SzsStatus::CounterSatisfiable);

    // Direct self-include cycle guard
    write_text_file(tmp_root / "self_cyc.p", "include('self_cyc.p').\nfof(a, axiom, p).\n");
    auto r_self = run_tptp_file((tmp_root / "self_cyc.p").string());
    CHECK(!r_self.result.ok);
    CHECK(r_self.result.error.find("Cyclic include") != std::string::npos);

    // Indirect cycle guard (cyc_a -> cyc_b -> cyc_a)
    write_text_file(tmp_root / "cyc_a.p", "include('cyc_b.p').\nfof(a, axiom, p).\n");
    write_text_file(tmp_root / "cyc_b.p", "include('cyc_a.p').\nfof(b, axiom, q).\n");
    auto r_ind = run_tptp_file((tmp_root / "cyc_a.p").string());
    CHECK(!r_ind.result.ok);
    CHECK(r_ind.result.error.find("Cyclic include") != std::string::npos);

    // $TPTP environment variable resolution
    write_text_file(tmp_root / "sub" / "env_ax.ax", "fof(env_a, axiom, magic(ok)).\n");
    const char* prev_tptp = std::getenv("TPTP");
    std::string saved_tptp = prev_tptp ? prev_tptp : "";
    bool had_prev = (prev_tptp != nullptr);
    setenv("TPTP", tmp_root.string().c_str(), 1);
    auto r_env = run_tptp("include('sub/env_ax.ax').\nfof(g, conjecture, magic(ok)).\n");
    // Automatic ancestor-dir discovery (Problems/<DOM>/prob.p including 'Axioms/...') WITHOUT $TPTP set
    unsetenv("TPTP");
    write_text_file(tmp_root / "Axioms" / "GRP_TEST.ax", "fof(grp_ax, axiom, ! [X] : grp_ok(X)).\n");
    write_text_file(tmp_root / "Problems" / "GRP" / "GRP_TEST+1.p",
                    "include('Axioms/GRP_TEST.ax').\nfof(goal, conjecture, grp_ok(e)).\n");
    auto r_auto_parent = run_tptp_file((tmp_root / "Problems" / "GRP" / "GRP_TEST+1.p").string());
    if (had_prev) setenv("TPTP", saved_tptp.c_str(), 1);
    else unsetenv("TPTP");
    CHECK(r_env.result.ok && r_env.result.szs == SzsStatus::Theorem);
    CHECK(r_auto_parent.result.ok && r_auto_parent.result.szs == SzsStatus::Theorem);

    fs::remove_all(tmp_root, ec);

    std::cout << "[PASS] test_includes_selection_diamond_env_and_cycles\n";
    ++g_passed;
}

void test_parser_and_sort_error_api() {
    // Unterminated block comment
    auto e1 = run_tptp("/* unterminated\nfof(a, axiom, p).\n");
    CHECK(!e1.result.ok);

    // Unbound variable in FOF
    auto e2 = run_tptp("fof(a, axiom, p(X)).\n");
    CHECK(!e2.result.ok);
    CHECK(e2.result.error.find("Unbound variable") != std::string::npos);

    // Sort mismatch in TFF
    auto e3 = run_tptp(R"(
        tff(s1, type, s1 : $tType).
        tff(s2, type, s2 : $tType).
        tff(a_t, type, a : s1).
        tff(b_t, type, b : s2).
        tff(bad, axiom, a = b).
    )");
    CHECK(!e3.result.ok);
    CHECK(e3.result.error.find("Sort mismatch") != std::string::npos);

    // $rat vs $real sort separation errors
    auto mix_eq = run_tptp(R"(
        tff(r_t, type, r : $real).
        tff(q_t, type, q : $rat).
        tff(a, axiom, q = r).
    )");
    CHECK(!mix_eq.result.ok);
    CHECK(mix_eq.result.error.find("Sort mismatch") != std::string::npos);

    auto mix_sum = run_tptp(R"(
        tff(r_t, type, r : $real).
        tff(q_t, type, q : $rat).
        tff(a, axiom, $sum(q, r) = r).
    )");
    CHECK(!mix_sum.result.ok);

    // Non-boolean variable in formula position must be rejected cleanly
    auto r_bad = run_tptp("tff(bad, axiom, ![X: $i]: X).\n");
    CHECK(!r_bad.result.ok);

    std::cout << "[PASS] test_parser_and_sort_error_api\n";
    ++g_passed;
}

void test_szs_output_reparse_and_defaults() {
    auto extract_szs_block = [](const std::string& out,
                                const std::string& start_marker,
                                const std::string& end_marker) -> std::string {
        size_t s = out.find(start_marker);
        CHECK(s != std::string::npos);
        size_t e = out.find(end_marker, s);
        CHECK(e != std::string::npos);
        size_t line_end = out.find('\n', s);
        CHECK(line_end != std::string::npos && line_end < e);
        return out.substr(line_end + 1, e - (line_end + 1));
    };

    // 1. Emitted SZS FiniteModel blocks (FOF & TFF) re-parse cleanly under TptpParser.
    {
        const std::string non_comm = R"(
            fof(left_id, axiom, ! [X] : mul(e, X) = X).
            fof(assoc, axiom, ! [X, Y, Z] : mul(mul(X, Y), Z) = mul(X, mul(Y, Z))).
            fof(false_comm, conjecture, ! [X, Y] : mul(X, Y) = mul(Y, X)).
        )";
        TptpDriverConfig cfg;
        cfg.print_model = true;
        auto r = run_tptp_cfg(non_comm, cfg, {}, "semigroup.p");
        CHECK(r.result.ok && r.result.szs == SzsStatus::CounterSatisfiable);
        std::string block = extract_szs_block(
            r.stdout_text,
            "% SZS output start FiniteModel for semigroup.p",
            "% SZS output end FiniteModel for semigroup.p");
        TptpParser parser;
        TptpProblem parsed = parser.parse_string(block, "model.p");
        CHECK(parsed.items.size() >= 3);
    }
    {
        const std::string tff_sat = R"(
            tff(a_t, type, alpha : $tType).
            tff(b_t, type, beta : $tType).
            tff(f_t, type, f : alpha > beta).
            tff(p_t, type, p : (alpha * beta) > $o).
            tff(x0_t, type, x0 : alpha).
            tff(ax, axiom, ! [X : alpha] : ? [Y : beta] : (p(X, Y) & f(X) != Y)).
        )";
        TptpDriverConfig cfg;
        cfg.print_model = true;
        auto r = run_tptp_cfg(tff_sat, cfg, {}, "tff_sat.p");
        CHECK(r.result.ok && r.result.szs == SzsStatus::Satisfiable);
        std::string block = extract_szs_block(
            r.stdout_text,
            "% SZS output start FiniteModel for tff_sat.p",
            "% SZS output end FiniteModel for tff_sat.p");
        TptpParser parser;
        TptpProblem parsed = parser.parse_string(block, "model_tff.p");
        CHECK(parsed.items.size() >= 6);
    }

    // 2. Emitted SZS Proof (TSTP) block re-parses cleanly under TptpParser.
    {
        const std::string fof_thm = R"(
            fof(a1, axiom, ! [X] : (p(X) => q(X))).
            fof(a2, axiom, p(a)).
            fof(g, conjecture, q(a)).
        )";
        TptpDriverConfig cfg;
        cfg.print_proof = true;
        auto r = run_tptp_cfg(fof_thm, cfg, {}, "fof_thm.p");
        CHECK(r.result.ok && r.result.szs == SzsStatus::Theorem);
        std::string block = extract_szs_block(
            r.stdout_text,
            "% SZS output start Proof for fof_thm.p",
            "% SZS output end Proof for fof_thm.p");
        TptpParser parser;
        TptpProblem parsed = parser.parse_string(block, "proof.p");
        CHECK(!parsed.items.empty());
    }

    // 3. Verify HelixSolver proof-trace flag defaults OFF and SMT-LIB mode is untouched.
    {
        SilentLogger log;
        OptionMap opts(log, false);
        HelixSolver solver(opts);
        CHECK(!solver.tptp_proof_trace());
        CHECK(solver.active_fmb_solver() == nullptr);
        CHECK(solver.last_side_engine_tstp_proof("x").empty());
    }

    std::cout << "[PASS] test_szs_output_reparse_and_defaults\n";
    ++g_passed;
}

void test_item_c_core_fallback_budget_reservation() {
    // Actual TPTP-v10.0.1 SYN000_5.p if present on machine.
    const std::string syn000_5_path = "/Users/rainoftime/Downloads/TPTP-v10.0.1/Problems/SYN/SYN000_5.p";
    if (std::filesystem::exists(syn000_5_path)) {
        auto r_file = run_tptp_file(syn000_5_path, {{":timeout", "1500"}});
        CHECK(r_file.result.ok);
        CHECK(r_file.result.szs == SzsStatus::Theorem);
    }

    // Fast TPTP CDCL(T)-only benchmark (FO & FMB both fail; tests core fallback in both Release and ASan).
    const std::string set155_path = "/Users/rainoftime/Downloads/TPTP-v10.0.1/Problems/SET/SET155+4.p";
    if (std::filesystem::exists(set155_path)) {
        auto r_set = run_tptp_file(set155_path, {{":timeout", "1500"}});
        CHECK(r_set.result.ok);
        CHECK(r_set.result.szs == SzsStatus::Theorem);
    }

    // Actual TPTP-v10.0.1 NUM443+4.p at strict -t 1500 (Release builds; -O0+ASan is ~12x slower).
#if defined(NDEBUG)
    bool is_sanitized = false;
#if defined(__has_feature)
#if __has_feature(address_sanitizer) || __has_feature(undefined_behavior_sanitizer)
    is_sanitized = true;
#endif
#endif
    const std::string num443_path = "/Users/rainoftime/Downloads/TPTP-v10.0.1/Problems/NUM/NUM443+4.p";
    if (!is_sanitized && std::filesystem::exists(num443_path)) {
        auto r_num = run_tptp_file(num443_path, {{":timeout", "1500"}});
        CHECK(r_num.result.ok);
        CHECK(r_num.result.szs == SzsStatus::Theorem);
    }
#endif

    std::cout << "[PASS] test_item_c_core_fallback_budget_reservation\n";
    ++g_passed;
}

void test_item_a_tptp_allow_fo_sat_gating() {
    // 1. Default non-portfolio side-engine options remain OFF, and tptp_allow_fo_sat defaults false.
    {
        SilentLogger log;
        OptionMap opts(log, false);
        CHECK(opts.induct_mode() == SideEngineMode::OFF);
        CHECK(opts.fmb_mode() == SideEngineMode::OFF);
        CHECK(opts.fo_sup_mode() == SideEngineMode::OFF);
        CHECK(!opts.fo_sine());

        HelixSolver solver(opts);
        CHECK(!solver.tptp_allow_fo_sat());
        solver.set_tptp_allow_fo_sat(true);
        CHECK(solver.tptp_allow_fo_sat());
        solver.set_tptp_allow_fo_sat(false);
        CHECK(!solver.tptp_allow_fo_sat());
    }

    // 2. TptpDriver RAII guard always restores tptp_allow_fo_sat() to false (normal and GaveUp paths).
    {
        SilentLogger log;
        OptionMap opts(log, false);
        HelixSolver solver(opts);
        std::ostringstream out;
        TptpDriver drv(solver, opts, out);
        auto r1 = drv.solve_string("fof(a, axiom, ![X]: (p(X) => p(X))).\n");
        CHECK(r1.ok && !solver.tptp_allow_fo_sat());

        HelixSolver solver2(opts);
        std::ostringstream out2;
        TptpDriver drv2(solver2, opts, out2);
        auto r2 = drv2.solve_string("thf(a, axiom, $true).\n");
        CHECK(r2.ok && r2.szs == SzsStatus::GaveUp && !solver2.tptp_allow_fo_sat());
    }

    std::cout << "[PASS] test_item_a_tptp_allow_fo_sat_gating\n";
    ++g_passed;
}

void test_item_1b_and_f_portfolio_ufdtlia_and_fast_probe() {
    // 1. Item 1b: UFDTLIA large/VC strategy vs small inductive UFDT strategy differentiation.
    {
        PortfolioFeatures vc_ufdtlia;
        vc_ufdtlia.has_quantifiers = true;
        vc_ufdtlia.has_datatypes = true;
        vc_ufdtlia.has_arithmetic = true;
        vc_ufdtlia.has_integers = true;
        vc_ufdtlia.has_patterns = true;
        vc_ufdtlia.large_input = true;
        vc_ufdtlia.total_timeout_ms = 2000;
        PortfolioStrategy s_vc = PortfolioDriver::get_strategy(false, "UFDTLIA", vc_ufdtlia);
        CHECK(s_vc.stages.size() == 4);
        CHECK(s_vc.stages[0].label == "ufdtlia-default");
        CHECK(s_vc.stages[0].timeout_fraction >= 0.35);
        CHECK(s_vc.stages[1].label == "ufdtlia-fo-sine");
        CHECK(s_vc.stages[1].timeout_fraction >= 0.25);
        CHECK(s_vc.stages[2].label == "ufdtlia-fo-sup");
        CHECK(s_vc.stages[3].label == "ufdtlia-induct");

        // Pattern-annotated UFDTLIA (even if <25KB) also selects VC schedule.
        PortfolioFeatures pat_ufdtlia = vc_ufdtlia;
        pat_ufdtlia.large_input = false;
        PortfolioStrategy s_pat = PortfolioDriver::get_strategy(false, "UFDTLIA", pat_ufdtlia);
        CHECK(s_pat.stages.size() == 4);
        CHECK(s_pat.stages[0].label == "ufdtlia-default");
        CHECK(s_pat.stages[1].label == "ufdtlia-fo-sine");

        // Long timeout (two-round) large/VC UFDTLIA schedule.
        PortfolioFeatures long_vc = vc_ufdtlia;
        long_vc.total_timeout_ms = 60000;
        PortfolioStrategy s_long = PortfolioDriver::get_strategy(false, "UFDTLIA", long_vc);
        CHECK(s_long.stages.size() >= 6);
        CHECK(s_long.stages[0].label == "ufdtlia-default-fast");
        CHECK(s_long.stages[1].label == "ufdtlia-fo-sine-fast");

        // Large/VC pure UFDT separates from small inductive UFDT.
        PortfolioFeatures vc_ufdt;
        vc_ufdt.has_quantifiers = true;
        vc_ufdt.has_datatypes = true;
        vc_ufdt.has_patterns = true;
        vc_ufdt.total_timeout_ms = 2000;
        PortfolioStrategy s_ufdt_vc = PortfolioDriver::get_strategy(false, "UFDT", vc_ufdt);
        CHECK(s_ufdt_vc.stages.size() == 4);
        CHECK(s_ufdt_vc.stages[0].label == "ufdt-vc-default");
        CHECK(s_ufdt_vc.stages[0].timeout_fraction >= 0.35);
        CHECK(s_ufdt_vc.stages[1].label == "ufdt-vc-fo-sine");

        // Small inductive UFDT / UFDTLIA keeps induction & FMB slices strong!
        PortfolioFeatures small_dt;
        small_dt.has_quantifiers = true;
        small_dt.has_datatypes = true;
        small_dt.has_arithmetic = true;
        small_dt.has_integers = true;
        small_dt.large_input = false;
        small_dt.has_patterns = false;
        small_dt.total_timeout_ms = 2000;
        PortfolioStrategy s_small = PortfolioDriver::get_strategy(false, "UFDTLIA", small_dt);
        CHECK(s_small.stages.size() == 4);
        CHECK(s_small.stages[0].label == "ufdt-default");
        CHECK(s_small.stages[1].label == "ufdt-fmb");
        CHECK(s_small.stages[2].label == "ufdt-fo-sup");
        CHECK(s_small.stages[3].label == "ufdt-induct");
    }

    // 2. Dry-run accurately detects :pattern annotations in UFDTLIA and does NOT run probe or fork.
    {
        SilentLogger log;
        OptionMap opts(log, true);
        opts.set_from_string(smtlib::PRINT_SUCCESS, "false");
        opts.set_from_string(smtlib::TIMEOUT, "2000");
        HelixSolver slv(opts);
        opts.started();
        std::ostringstream oss;
        PortfolioConfig pcfg;
        pcfg.dry_run = true;
        pcfg.max_jobs = 4;
        PortfolioDriver drv(slv, opts, oss, pcfg);
        const std::string vc_smt = R"(
            (set-logic UFDTLIA)
            (declare-datatype Pair ((mk (fst Int) (snd Int))))
            (declare-fun f (Pair) Int)
            (assert (forall ((p Pair)) (! (= (f p) (+ (fst p) 1)) :pattern ((f p)))))
            (assert (= (f (mk 3 4)) 4))
            (check-sat)
        )";
        int rc = drv.run_script(vc_smt, "<vc_dry>");
        CHECK(rc == 0);
        CHECK(!drv.last_used_fast_probe());
        CHECK(!drv.last_used_fork_pool());
        CHECK(oss.str().find("pat=true") != std::string::npos);
        CHECK(oss.str().find("ufdtlia-default") != std::string::npos);
        CHECK(oss.str().find("ufdtlia-fo-sine") != std::string::npos);
    }

    // 3. Item F: Zero-fork fast probe hit on SAT with --check-models + (get-model).
    {
        struct CaptureErrorLogger : public LogProxy {
            std::vector<std::string> errors;
            CaptureErrorLogger() { set_loglevel(LOGLEVEL_ERROR); }
            void log(int level, const std::string& msg) override {
                if (level <= LOGLEVEL_ERROR) errors.push_back(msg);
            }
        };
        CaptureErrorLogger log;
        OptionMap opts(log, true);
        opts.set_from_string(smtlib::PRINT_SUCCESS, "false");
        opts.set_from_string(smtlib::TIMEOUT, "2000");
        opts.set_from_string(smtlib::PRODUCE_MODELS, "true");
        opts.set_from_string(smtlib::MODEL_CHECK_MODE, "true");
        HelixSolver slv(opts);
        opts.started();
        std::ostringstream oss;
        PortfolioConfig pcfg;
        pcfg.max_jobs = 4;
        PortfolioDriver drv(slv, opts, oss, pcfg);
        const std::string fast_sat = R"(
            (set-logic QF_SLIA)
            (declare-fun x () String)
            (assert (= (str.++ x "ab") "cdab"))
            (check-sat)
            (get-model)
        )";
        int rc = drv.run_script(fast_sat, "<fast_sat>");
        CHECK(rc == 0);
        CHECK(log.errors.empty());
        CHECK(drv.last_used_fast_probe());
        CHECK(!drv.last_used_fork_pool());
        CHECK(oss.str().find("sat\n") == 0);
        CHECK(oss.str().find("\"cd\"") != std::string::npos);
    }

    // 4. Item F: Zero-fork fast probe hit on UNSAT with :produce-unsat-cores + :unsat-core-check-mode.
    {
        struct CaptureErrorLogger : public LogProxy {
            std::vector<std::string> errors;
            CaptureErrorLogger() { set_loglevel(LOGLEVEL_ERROR); }
            void log(int level, const std::string& msg) override {
                if (level <= LOGLEVEL_ERROR) errors.push_back(msg);
            }
        };
        CaptureErrorLogger log;
        OptionMap opts(log, true);
        opts.set_from_string(smtlib::PRINT_SUCCESS, "false");
        opts.set_from_string(smtlib::TIMEOUT, "2000");
        opts.set_from_string(smtlib::PRODUCE_UNSAT_CORES, "true");
        opts.set_from_string(smtlib::UNSAT_CORE_CHECK_MODE, "true");
        HelixSolver slv(opts);
        opts.started();
        std::ostringstream oss;
        PortfolioConfig pcfg;
        pcfg.max_jobs = 4;
        PortfolioDriver drv(slv, opts, oss, pcfg);
        const std::string fast_unsat = R"(
            (set-logic UFDTLIA)
            (declare-datatype Pair ((mk (fst Int) (snd Int))))
            (declare-fun f (Pair) Int)
            (assert (! (forall ((p Pair)) (! (= (f p) (+ (fst p) 1)) :pattern ((f p)))) :named ax_f))
            (assert (! (= (f (mk 2 3)) 99) :named ax_bad))
            (check-sat)
            (get-unsat-core)
        )";
        int rc = drv.run_script(fast_unsat, "<fast_unsat>");
        CHECK(rc == 0);
        CHECK(log.errors.empty());
        CHECK(drv.last_used_fast_probe());
        CHECK(!drv.last_used_fork_pool());
        CHECK(oss.str().find("unsat\n") == 0);
        CHECK(oss.str().find("ax_f") != std::string::npos);
        CHECK(oss.str().find("ax_bad") != std::string::npos);
    }

    // 5. Item F: Fallback to COW fork pool when probe returns unknown (ZERO pollution, ZERO dup output).
    {
        SilentLogger log;
        OptionMap opts(log, true);
        opts.set_from_string(smtlib::PRINT_SUCCESS, "false");
        opts.set_from_string(smtlib::TIMEOUT, "2000");
        opts.set_from_string(smtlib::PRODUCE_MODELS, "true");
        opts.set_from_string(smtlib::MODEL_CHECK_MODE, "true");
        HelixSolver slv(opts);
        opts.started();
        std::ostringstream oss;
        PortfolioConfig pcfg;
        pcfg.max_jobs = 4;
        PortfolioDriver drv(slv, opts, oss, pcfg);
        const std::string fmb_fallback = R"(
            (set-logic UF)
            (echo "pre_probe_marker")
            (declare-sort U 0)
            (declare-fun r (U U) Bool)
            (assert (forall ((x U)) (exists ((y U)) (r x y))))
            (assert (forall ((x U)) (not (r x x))))
            (check-sat)
            (get-model)
        )";
        int rc = drv.run_script(fmb_fallback, "<fmb_fallback>");
        CHECK(rc == 0);
        CHECK(!drv.last_used_fast_probe());
        CHECK(drv.last_used_fork_pool());
        const std::string out = oss.str();
        size_t first_marker = out.find("pre_probe_marker");
        CHECK(first_marker != std::string::npos);
        CHECK(out.find("pre_probe_marker", first_marker + 1) == std::string::npos); // NEVER duplicated!
        CHECK(out.find("sat\n") != std::string::npos);
        CHECK(out.find("define-fun r") != std::string::npos);
    }

    std::cout << "[PASS] test_item_1b_and_f_portfolio_ufdtlia_and_fast_probe\n";
    ++g_passed;
}

} // namespace

int run_tptp_tests() {
    g_passed = 0;
    test_tptp_theory_and_parser_ast();
    test_includes_selection_diamond_env_and_cycles();
    test_parser_and_sort_error_api();
    test_szs_output_reparse_and_defaults();
    test_item_c_core_fallback_budget_reservation();
    test_item_a_tptp_allow_fo_sat_gating();
    test_item_1b_and_f_portfolio_ufdtlia_and_fast_probe();
    std::cout << "All " << g_passed << " TPTP unit tests passed.\n";
    return 0;
}
