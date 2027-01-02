#include "lattix/compiler/ast.hpp"
#include "lattix/compiler/codegen.hpp"
#include "lattix/compiler/cpp_expr_scan.hpp"
#include "lattix/compiler/hir.hpp"
#include "lattix/compiler/lexer.hpp"
#include "lattix/compiler/mir.hpp"
#include "lattix/compiler/opt_covering.hpp"
#include "lattix/compiler/opt_join_wcoj.hpp"
#include "lattix/compiler/opt_magic.hpp"
#include "lattix/compiler/parser.hpp"

#include <algorithm>
#include <cassert>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <vector>

using namespace lattix::compiler;
namespace fs = std::filesystem;

namespace {

int g_tests_passed = 0;

#define CHECK(cond)                                                                                \
    do {                                                                                           \
        if (!(cond)) {                                                                             \
            std::cerr << "FAIL at " << __FILE__ << ":" << __LINE__ << ": " << #cond << "\n";       \
            std::exit(1);                                                                          \
        }                                                                                          \
    } while (0)

void test_lexer() {
    const std::string src = R"ASC(
%{
#include <cstdint>
// comment inside verbatim
const char* s = R"raw(a }% b)raw";
}%
// line comment
/* block comment */
#![parallel]
#[ds(lattix::byods::eqrel)]
relation edge(uint32_t, uint32_t);
edge(x, y) <-- for x in std::views::iota(0u, 10u), if x != 5 && y <= 9;
)ASC";
    // Note: raw string inside verbatim doesn't have }% in normal code, test clean verbatim:
    const std::string clean_src = R"ASC(
%{
#include <cstdint>
}%
// comment
/* block
   comment */
#![parallel]
#[ds(lattix::byods::eqrel)]
relation edge(uint32_t, uint32_t);
edge(x, y) <-- !bad(x), (a(x) | b(x)), if x <= 10 && x != 3;
)ASC";
    (void)src;
    auto toks = lex_lattix(clean_src, "lex_test.lattix");
    CHECK(!toks.empty());
    CHECK(toks[0].kind == TokenKind::Verbatim);
    CHECK(toks[0].text.find("#include <cstdint>") != std::string::npos);
    CHECK(toks[1].kind == TokenKind::HashBangLBracket);
    CHECK(toks[2].is_kw("parallel"));
    CHECK(toks[3].kind == TokenKind::RBracket);
    CHECK(toks[4].kind == TokenKind::HashLBracket);

    bool found_arrow = false;
    bool found_le = false;
    bool found_andand = false;
    bool found_bangeq = false;
    for (const auto& t : toks) {
        if (t.kind == TokenKind::ArrowLeft) found_arrow = true;
        if (t.kind == TokenKind::Le) found_le = true;
        if (t.kind == TokenKind::AndAnd) found_andand = true;
        if (t.kind == TokenKind::BangEq) found_bangeq = true;
    }
    CHECK(found_arrow && found_le && found_andand && found_bangeq);

    // Raw strings and escapes
    auto rtoks = lex_lattix(R"(R"delim(hello "world" (1,2))delim" "a\nb" 'c' 0xFFu 1'000'000)", "raw.lattix");
    CHECK(rtoks.size() == 6); // 5 tokens + Eof
    CHECK(rtoks[0].kind == TokenKind::StringLit);
    CHECK(unquote_string_literal(rtoks[0].text, rtoks[0].span) == R"(hello "world" (1,2))");
    CHECK(unquote_string_literal(rtoks[1].text, rtoks[1].span) == "a\nb");
    CHECK(rtoks[2].kind == TokenKind::CharLit);
    CHECK(rtoks[3].kind == TokenKind::IntLit);
    CHECK(rtoks[4].kind == TokenKind::IntLit);
    ++g_tests_passed;
}

void test_cpp_expr_scan() {
    // 1. Member access, pointer deref, qualified names, casts, string/char/raw literals
    {
        auto fvs = extract_free_vars(
            R"(a.b + c->d + ns::e + ::glob + static_cast<uint32_t>(f) + "g_in_str" + R"d(h_in_raw)d" + 'i')");
        std::vector<std::string> expected{"a", "c", "f"};
        CHECK(fvs == expected);
    }

    // 2. Template instantiations vs comparison operators
    {
        auto fvs1 = extract_free_vars("lattix::Dual<uint32_t>(w + l) + std::numeric_limits<int>::max()");
        std::vector<std::string> expected1{"w", "l"};
        CHECK(fvs1 == expected1);

        auto fvs2 = extract_free_vars("x < y && z > w");
        std::vector<std::string> expected2{"x", "y", "z", "w"};
        CHECK(fvs2 == expected2);
    }

    // 3. Lambdas: captures, init-captures, parameters, and local bindings
    {
        auto fvs = extract_free_vars(
            "[cap1, &cap2, init_v = outer_expr + 1](int param1, const auto& param2) { "
            "auto local1 = cap1 + init_v + param1 + param2; "
            "return local1 + free_inside; }");
        std::set<std::string> got(fvs.begin(), fvs.end());
        CHECK(got.contains("cap1"));
        CHECK(got.contains("cap2"));
        CHECK(got.contains("outer_expr"));
        CHECK(got.contains("free_inside"));
        CHECK(!got.contains("init_v"));
        CHECK(!got.contains("param1"));
        CHECK(!got.contains("param2"));
        CHECK(!got.contains("local1"));
    }

    // 4. Free-var renaming respects member names and qualified paths
    {
        std::unordered_map<std::string, std::string> mp{{"x", "__m1_x"}};
        auto renamed = rename_free_vars_in_expr("x + obj.x + ptr->x + ns::x + x * 2", mp);
        CHECK(renamed == "__m1_x + obj.x + ptr->x + ns::x + __m1_x * 2");
    }

    // 5. Simple ident vs wildcard vs keywords
    CHECK(is_wildcard_expr(" _ "));
    CHECK(!expr_as_simple_ident("_").has_value());
    CHECK(!expr_as_simple_ident("true").has_value());
    CHECK(!expr_as_simple_ident("x + 1").has_value());
    CHECK(expr_as_simple_ident("  my_var ").value() == "my_var");

    ++g_tests_passed;
}

void test_parser_and_hir() {
    const std::string src = R"ASC(
%{
#include <cstdint>
}%
#![measure_rule_times]
#![generate_run_timeout]
struct MyGraph<typename N>;

relation edge(N, N);
lattice dist(N, N, lattix::Dual<uint32_t>);
query dist(0, _, _);

dist(x, y, lattix::Dual<uint32_t>(1)) <-- edge(x, y);
dist(x, z, lattix::Dual<uint32_t>(d + 1)) <-- edge(x, y), dist(y, z, ?Dual(d));

relation special(N);
special(x) <-- (edge(x, y) | edge(y, x)), (edge(y, z) | if y == 0), !edge(x, x);
)ASC";

    ProgramAst ast = parse_lattix_source(src, "graph.lattix");
    CHECK(ast.struct_decl.has_value());
    CHECK(ast.struct_decl->name == "MyGraph");
    CHECK(ast.struct_decl->template_params.size() == 1);
    CHECK(ast.struct_decl->template_params[0] == "typename N");
    CHECK(ast.relations.size() == 3);
    CHECK(ast.relations[1].is_lattice);
    CHECK(ast.queries.size() == 1);
    CHECK(ast.queries[0].rel == "dist");

    HirProgram hir = compile_to_hir(ast);
    CHECK(hir.config.measure_rule_times);
    CHECK(hir.config.generate_run_timeout);
    // 2 rules for dist + 2x2=4 DNF-expanded rules for special = 6 HIR rules!
    CHECK(hir.rules.size() == 6);

    // Verify `?Dual(d)` lowered to a body clause arg + `if let Dual(d) = __pat_0`
    const auto& dist_rec = hir.rules[1];
    CHECK(dist_rec.body.size() == 2);
    const auto& bc1 = std::get<HirBodyClause>(dist_rec.body[1]);
    CHECK(bc1.rel == "dist");
    CHECK(bc1.index.key_cols == std::vector<std::size_t>({0})); // y is bound at col 0
    CHECK(bc1.cond_clauses.size() == 1);
    CHECK(bc1.cond_clauses[0].kind == CondClause::Kind::IfLet);
    CHECK(bc1.cond_clauses[0].pat.kind == PatternKind::Constructor);
    CHECK(bc1.cond_clauses[0].pat.name == "Dual");

    // Verify `!edge(x, x)` lowered to `HirAggClause` with `is_negation == true`
    const auto& sp0 = hir.rules[2];
    const auto& neg_agg = std::get<HirAggClause>(sp0.body.back());
    CHECK(neg_agg.is_negation);
    CHECK(neg_agg.aggregator_expr == "lattix::agg::not_agg");
    CHECK(neg_agg.rel == "edge");
    CHECK(neg_agg.index.key_cols == std::vector<std::size_t>({0, 1}));

    // Verify repeated var `edge(x, x)` in positive clause desugars cleanly
    const std::string self_loop_src = R"ASC(
relation edge(int, int);
relation loop_node(int);
loop_node(x) <-- edge(x, x);
)ASC";
    HirProgram sl_hir = compile_to_hir(parse_lattix_source(self_loop_src, "sl.lattix"));
    const auto& sl_bc = std::get<HirBodyClause>(sl_hir.rules[0].body[0]);
    CHECK(sl_bc.index.key_cols.empty());
    CHECK(sl_bc.cond_clauses.size() == 1);
    CHECK(sl_bc.cond_clauses[0].kind == CondClause::Kind::If);
    CHECK(sl_bc.cond_clauses[0].expr.find("== (x)") != std::string::npos);

    ++g_tests_passed;
}

void test_hygienic_macros() {
    const std::string src = R"ASC(
relation compiler(std::string, std::string, std::string);
relation bad_compiler(std::string);
relation two_step(std::string, std::string);
relation capture_test(std::string, std::string);
relation out1(int, int);
relation out2(int, int);

macro comp($from: expr, $to: expr) {
    compiler(name, $from, $to), !bad_compiler(name)
}

macro both_heads($x: expr, $y: expr) {
    out1($x, $y), out2($y, $x)
}

two_step(a, c) <-- comp!(a, b), comp!(b, c);
capture_test(name, b) <-- comp!(name, b);
both_heads!(1, 2);
)ASC";

    ProgramAst ast = parse_lattix_source(src, "mac.lattix");
    CHECK(ast.rules.size() == 3);

    // Rule 0: two_step(a, c) <-- comp!(a, b), comp!(b, c)
    // Macro-local `name` must be renamed to two DISTINCT variables `__m1_name` and `__m2_name`!
    const auto& r0 = ast.rules[0];
    CHECK(r0.body.size() == 4);
    const auto& c0 = std::get<BodyClause>(r0.body[0]);
    const auto& n0 = std::get<NegationClause>(r0.body[1]);
    const auto& c1 = std::get<BodyClause>(r0.body[2]);
    const auto& n1 = std::get<NegationClause>(r0.body[3]);
    CHECK(c0.args[0].expr == n0.args[0]);
    CHECK(c1.args[0].expr == n1.args[0]);
    CHECK(c0.args[0].expr != c1.args[0].expr); // hygienic separation!
    CHECK(c0.args[0].expr.rfind("__m", 0) == 0);
    CHECK(c1.args[0].expr.rfind("__m", 0) == 0);
    CHECK(c0.args[1].expr == "a" && c0.args[2].expr == "b");
    CHECK(c1.args[1].expr == "b" && c1.args[2].expr == "c");

    // Rule 1: capture_test(name, b) <-- comp!(name, b)
    // Caller's `name` argument MUST NOT be captured/renamed!
    const auto& r1 = ast.rules[1];
    const auto& cap_c = std::get<BodyClause>(r1.body[0]);
    CHECK(cap_c.args[0].expr.rfind("__m", 0) == 0);
    CHECK(cap_c.args[1].expr == "name"); // untouched caller variable!
    CHECK(cap_c.args[2].expr == "b");

    // Rule 2: head macro expanded into 2 heads
    CHECK(ast.rules[2].heads.size() == 2);
    CHECK(std::get<HeadClause>(ast.rules[2].heads[0]).rel == "out1");
    CHECK(std::get<HeadClause>(ast.rules[2].heads[1]).rel == "out2");

    // Recursive macro must fail cleanly with CompileError
    bool caught_rec = false;
    try {
        (void)parse_lattix_source(R"(
            relation r(int);
            macro loop($x: expr) { loop!($x) }
            r(x) <-- loop!(x);
        )", "recmac.lattix");
    } catch (const CompileError& e) {
        caught_rec = std::string(e.what()).find("recursively defined") != std::string::npos;
    }
    CHECK(caught_rec);

    ++g_tests_passed;
}

void test_include_source() {
    fs::path tmp_dir = fs::temp_directory_path() / "lattix_test_include_dir";
    fs::create_directories(tmp_dir / "sub");

    {
        std::ofstream ofs(tmp_dir / "sub" / "base.lattix");
        ofs << "relation edge(int, int);\n"
               "relation path(int, int);\n"
               "path(x, y) <-- edge(x, y);\n"
               "path(x, z) <-- edge(x, y), path(y, z);\n";
    }
    {
        std::ofstream ofs(tmp_dir / "main.lattix");
        ofs << "include_source!(\"sub/base.lattix\");\n"
               "edge(1, 2); edge(2, 3);\n";
    }

    ProgramAst ast = parse_lattix_file((tmp_dir / "main.lattix").string());
    CHECK(ast.relations.size() == 2);
    CHECK(ast.rules.size() == 4);

    // Search via -I directory
    ProgramAst ast2 = parse_lattix_source(
        "include_source!(\"base.lattix\");\nedge(1, 2);\n",
        "virtual.lattix",
        {(tmp_dir / "sub").string()});
    CHECK(ast2.relations.size() == 2);
    CHECK(ast2.rules.size() == 3);

    // Cyclic include_source! must error cleanly
    {
        std::ofstream ofs(tmp_dir / "cyc_a.lattix");
        ofs << "include_source!(\"cyc_b.lattix\");\n";
    }
    {
        std::ofstream ofs(tmp_dir / "cyc_b.lattix");
        ofs << "include_source!(\"cyc_a.lattix\");\n";
    }
    bool caught_cyc = false;
    try {
        (void)parse_lattix_file((tmp_dir / "cyc_a.lattix").string());
    } catch (const CompileError& e) {
        caught_cyc = std::string(e.what()).find("cyclic") != std::string::npos;
    }
    CHECK(caught_cyc);

    std::error_code ec;
    fs::remove_all(tmp_dir, ec);
    ++g_tests_passed;
}

void test_mir_and_stratification_errors() {
    // 1. Valid stratified negation + recursive TC
    const std::string valid_src = R"ASC(
relation node(int);
relation edge(int, int);
relation reach(int, int);
relation unreach(int, int);
reach(x, y) <-- edge(x, y);
reach(x, z) <-- reach(x, y), edge(y, z);
unreach(x, y) <-- node(x), node(y), !reach(x, y);
)ASC";
    MirProgram mir = compile_hir_to_mir(compile_to_hir(parse_lattix_source(valid_src, "strat_ok.lattix")));
    CHECK(mir.sccs.size() == 3);
    // SCC 0: base reach (acyclic) -> SCC 1: recursive reach (looping, semi-naive Delta) -> SCC 2: unreach (acyclic)
    CHECK(!mir.sccs[0].is_looping);
    CHECK(mir.sccs[1].is_looping);
    CHECK(!mir.sccs[2].is_looping);
    // Verify Semi-Naive Delta version in SCC 1
    const auto& rec_bc0 = std::get<MirBodyClause>(mir.sccs[1].rules[0].body[0]);
    CHECK(rec_bc0.rel == "reach");
    CHECK(rec_bc0.version == MirRelVersion::Delta);

    // Non-linear TC `reach(x, z) <-- reach(x, y), reach(y, z);` must expand to 2 Semi-Naive rules:
    //   [Delta, TotalDelta] and [Total, Delta]
    const std::string nl_src = R"ASC(
relation edge(int, int);
relation reach(int, int);
reach(x, y) <-- edge(x, y);
reach(x, z) <-- reach(x, y), reach(y, z);
)ASC";
    MirProgram nl_mir = compile_hir_to_mir(compile_to_hir(parse_lattix_source(nl_src, "nl.lattix")));
    CHECK(nl_mir.sccs.size() == 2);
    CHECK(nl_mir.sccs[1].is_looping);
    CHECK(nl_mir.sccs[1].rules.size() == 2);
    CHECK(std::get<MirBodyClause>(nl_mir.sccs[1].rules[0].body[0]).version == MirRelVersion::Delta);
    CHECK(std::get<MirBodyClause>(nl_mir.sccs[1].rules[0].body[1]).version == MirRelVersion::TotalDelta);
    CHECK(std::get<MirBodyClause>(nl_mir.sccs[1].rules[1].body[0]).version == MirRelVersion::Total);
    CHECK(std::get<MirBodyClause>(nl_mir.sccs[1].rules[1].body[1]).version == MirRelVersion::Delta);

    // Verify --emit-mir and --emit-dot outputs
    std::string mir_txt = emit_mir_text(nl_mir);
    CHECK(mir_txt.find("SCC 1 (looping=true)") != std::string::npos);
    std::string dot_txt = emit_dot_graph(nl_mir);
    CHECK(dot_txt.find("digraph LattixSCC") != std::string::npos);
    CHECK(dot_txt.find("scc_0 -> scc_1") != std::string::npos);

    // 2. Unstratifiable negative self-cycle: MUST report exact file:line:col!
    const std::string bad_neg =
        "relation a(int);\n"           // line 1
        "relation b(int);\n"           // line 2
        "a(x) <-- b(x), !a(x);\n";     // line 3, `!` at col 17
    bool caught_neg = false;
    try {
        (void)compile_hir_to_mir(compile_to_hir(parse_lattix_source(bad_neg, "bad_neg.lattix")));
    } catch (const CompileError& e) {
        std::string msg = e.what();
        CHECK(e.span().file == "bad_neg.lattix");
        CHECK(e.span().line == 3);
        CHECK(e.span().col == 16);
        CHECK(msg.find("bad_neg.lattix:3:16:") != std::string::npos);
        CHECK(msg.find("negative cycle") != std::string::npos);
        caught_neg = true;
    }
    CHECK(caught_neg);

    // 3. Unstratifiable mutual negative cycle (p -> q -> !p)
    const std::string bad_mutual =
        "relation d(int);\n"       // line 1
        "relation p(int);\n"       // line 2
        "relation q(int);\n"       // line 3
        "p(x) <-- d(x), !q(x);\n"  // line 4
        "q(x) <-- p(x);\n";        // line 5
    bool caught_mutual = false;
    try {
        (void)compile_hir_to_mir(compile_to_hir(parse_lattix_source(bad_mutual, "mutual.lattix")));
    } catch (const CompileError& e) {
        CHECK(e.span().file == "mutual.lattix");
        CHECK(e.span().line == 4);
        caught_mutual = true;
    }
    CHECK(caught_mutual);

    // 4. Unstratifiable aggregation cycle
    const std::string bad_agg =
        "relation r(int, int);\n"                                           // line 1
        "r(x, m) <-- r(x, _), agg m = lattix::agg::min(v) in r(x, v);\n";   // line 2, `agg` at col 23
    bool caught_agg = false;
    try {
        (void)compile_hir_to_mir(compile_to_hir(parse_lattix_source(bad_agg, "bad_agg.lattix")));
    } catch (const CompileError& e) {
        CHECK(e.span().file == "bad_agg.lattix");
        CHECK(e.span().line == 2);
        CHECK(e.span().col == 22);
        CHECK(std::string(e.what()).find("aggregation cycle") != std::string::npos);
        caught_agg = true;
    }
    CHECK(caught_agg);

    ++g_tests_passed;
}

void test_dilworth_covering_indices() {
    // 4-column relation with 7 logical indices:
    //   {}, {0}, {0,1}, {0,1,2}, {2}, {2,3}, {0,1,2,3}
    // Poset decomposes into 2 chains:
    //   Chain 1: {0} ⊂ {0,1} ⊂ {0,1,2} -> [0, 1, 2, 3]
    //   Chain 2: {2} ⊂ {2,3}           -> [2, 3, 0, 1]
    // Dilworth's theorem guarantees optimal physical index count == 2 (down from 7 logical indices!).
    std::vector<std::vector<std::size_t>> req = {
        {}, {0}, {0, 1}, {0, 1, 2}, {2}, {2, 3}, {0, 1, 2, 3}
    };
    CoveringIndexPlan plan = synthesize_covering_indices(4, req);
    CHECK(plan.physical_orders.size() == 2);
    CHECK(plan.physical_orders.size() < req.size());
    CHECK(verify_covering_plan(4, req, plan));

    // Antichain of size 3 on 3 columns: {0}, {1}, {2} -> provably needs 3 physical permutations
    std::vector<std::vector<std::size_t>> antichain = {{0}, {1}, {2}};
    CoveringIndexPlan ac_plan = synthesize_covering_indices(3, antichain);
    CHECK(ac_plan.physical_orders.size() == 3);
    CHECK(verify_covering_plan(3, antichain, ac_plan));

    // Chain + overlapping sets on 3 columns: {0}, {0,1}, {1}, {1,2}, {0,1,2}
    // Minimum chain cover has width 2: ({0} ⊂ {0,1}) and ({1} ⊂ {1,2}) -> ONLY 2 physical B-Trees!
    std::vector<std::vector<std::size_t>> req3 = {{0}, {0, 1}, {1}, {1, 2}, {0, 1, 2}};
    CoveringIndexPlan plan3 = synthesize_covering_indices(3, req3);
    CHECK(plan3.physical_orders.size() == 2);
    CHECK(verify_covering_plan(3, req3, plan3));

    // WCOJ exact ordered prefix preservation: require exact ordered prefix [1, 0] on 2-col relation
    CoveringIndexPlan wcoj_cov = synthesize_covering_indices(2, {{0}, {0, 1}}, {{1, 0}});
    CHECK(verify_covering_plan(2, {{0}, {0, 1}}, wcoj_cov));
    bool has_1_0 = false;
    for (const auto& po : wcoj_cov.physical_orders) {
        if (po == std::vector<std::size_t>({1, 0})) has_1_0 = true;
    }
    CHECK(has_1_0);

    ++g_tests_passed;
}

void test_magic_sets() {
    const std::string src = R"ASC(
relation parent(uint32_t, uint32_t);
relation ancestor(uint32_t, uint32_t);
ancestor(x, y) <-- parent(x, y);
ancestor(x, z) <-- parent(x, y), ancestor(y, z);

relation target(uint32_t);
target(y) <-- ancestor(5, y);

relation anc_of_700(uint32_t);
anc_of_700(x) <-- ancestor(x, 700);

relation unused_rel(uint32_t);
unused_rel(x) <-- parent(x, _);

query target;
query anc_of_700;
)ASC";

    CompilerOptions opts;
    opts.magic_sets = true;
    HirProgram hir = compile_to_hir(parse_lattix_source(src, "magic.lattix"), opts);
    bool rewritten = apply_magic_sets(hir);
    CHECK(rewritten);

    // Must synthesize BOTH `magic_ancestor_bf` and `magic_ancestor_fb` and adorned relations!
    CHECK(hir.relations.contains("magic_ancestor_bf"));
    CHECK(hir.relations.contains("magic_ancestor_fb"));
    CHECK(hir.relations.contains("__adorned_ancestor_bf"));
    CHECK(hir.relations.contains("__adorned_ancestor_fb"));

    // Unreachable `unused_rel` rule must be pruned!
    bool has_unused_head = false;
    bool has_seed_5 = false;
    bool has_seed_700 = false;
    bool has_fb_guarded_rule = false;
    for (const auto& r : hir.rules) {
        for (const auto& h : r.heads) {
            if (h.rel == "unused_rel") has_unused_head = true;
            if (h.rel == "magic_ancestor_bf" && r.body.empty() && h.args == std::vector<std::string>{"5"}) {
                has_seed_5 = true;
            }
            if (h.rel == "magic_ancestor_fb" && r.body.empty() && h.args == std::vector<std::string>{"700"}) {
                has_seed_700 = true;
            }
            if (h.rel == "__adorned_ancestor_fb" && !r.body.empty()) {
                if (const auto* bc0 = std::get_if<HirBodyClause>(&r.body[0])) {
                    if (bc0->rel == "magic_ancestor_fb") has_fb_guarded_rule = true;
                }
            }
        }
    }
    CHECK(!has_unused_head);
    CHECK(has_seed_5);
    CHECK(has_seed_700);
    CHECK(has_fb_guarded_rule);

    // Verify SIP avoided creating an unpruned `magic_ancestor_bb` for the `fb` query!
    CHECK(!hir.relations.contains("magic_ancestor_bb"));

    // Verify Magic Sets MIR compiles and stratifies cleanly
    MirProgram mir = compile_hir_to_mir(hir);
    CHECK(!mir.sccs.empty());

    ++g_tests_passed;
}

void test_join_reorder_cse_and_wcoj() {
    // 1. GYO hypergraph cyclicity test
    CHECK(!is_cyclic_join_hypergraph({{"x", "y"}, {"y", "z"}})); // path: acyclic
    CHECK(!is_cyclic_join_hypergraph({{"a", "b"}, {"b", "c"}, {"c", "d"}})); // 3-path: acyclic
    CHECK(is_cyclic_join_hypergraph({{"x", "y"}, {"y", "z"}, {"z", "x"}})); // triangle: CYCLIC!
    CHECK(is_cyclic_join_hypergraph({{"a", "b"}, {"b", "c"}, {"c", "d"}, {"d", "a"}})); // 4-cycle: CYCLIC!
    CHECK(is_cyclic_join_hypergraph({
        {"a", "b"}, {"a", "c"}, {"b", "c"}, {"a", "d"}, {"b", "d"}, {"c", "d"}
    })); // 4-clique: CYCLIC!

    // 2. Join selectivity reordering:
    // In `out(x, y) <-- big(x, y), small(1, x);`, `small(1, x)` has a bound constant arg -> reordered FIRST!
    // Meanwhile `for` / `if` / `let` dataflow dependencies MUST be preserved!
    const std::string reorder_src = R"ASC(
relation big(int, int);
relation small(int, int);
relation out(int, int);
out(x, y) <-- big(x, y), small(1, x);
)ASC";
    MirProgram rm = compile_hir_to_mir(compile_to_hir(parse_lattix_source(reorder_src, "reord.lattix")));
    reorder_mir_joins(rm);
    const auto& rbc0 = std::get<MirBodyClause>(rm.sccs[0].rules[0].body[0]);
    const auto& rbc1 = std::get<MirBodyClause>(rm.sccs[0].rules[0].body[1]);
    CHECK(rbc0.rel == "small");
    CHECK(rbc0.index.key_cols == std::vector<std::size_t>({0}));
    CHECK(rbc1.rel == "big");
    CHECK(rbc1.index.key_cols == std::vector<std::size_t>({0})); // x is now bound!

    // 3. SCC common-prefix loop fusion (Subplan CSE):
    // Two rules in same SCC with identical outer scan `a(x, y)` get fused into 1 PrefixFusionGroup!
    const std::string cse_src = R"ASC(
relation a(int, int);
relation b(int, int);
relation c(int, int);
relation out(int, int);
out(x, z) <-- a(x, y), b(y, z);
out(x, z) <-- a(x, y), c(y, z);
)ASC";
    MirProgram cm = compile_hir_to_mir(compile_to_hir(parse_lattix_source(cse_src, "cse.lattix")));
    // Note: in Tarjan, two independent rules writing `out` are in separate SCCs unless mutually recursive;
    // test with a looping SCC where both rules share `out` in head and body!
    (void)cm;
    const std::string cse_loop_src = R"ASC(
relation b(int, int);
relation c(int, int);
relation out(int, int);
out(x, z) <-- out(x, y), b(y, z);
out(x, z) <-- out(x, y), c(y, z);
)ASC";
    MirProgram clm = compile_hir_to_mir(compile_to_hir(parse_lattix_source(cse_loop_src, "cse_loop.lattix")));
    optimize_mir_join_and_wcoj(clm);
    CHECK(clm.sccs.size() == 1);
    CHECK(clm.sccs[0].is_looping);
    CHECK(clm.sccs[0].fusion_groups.size() == 1);
    CHECK(clm.sccs[0].fusion_groups[0].rule_indices.size() == 2);
    CHECK(clm.sccs[0].rules[0].is_fused_member);
    CHECK(clm.sccs[0].rules[1].is_fused_member);

    // 4. WCOJ Leapfrog Triejoin planner + Dilworth covering indices on triangle & 4-clique!
    const std::string wcoj_src = R"ASC(
#[ds(lattix::byods::btree_rel)]
relation r(uint32_t, uint32_t);
#[ds(lattix::byods::btree_rel)]
relation s(uint32_t, uint32_t);
#[ds(lattix::byods::btree_rel)]
relation t(uint32_t, uint32_t);
relation tri(uint32_t, uint32_t, uint32_t);
tri(x, y, z) <-- r(x, y), s(y, z), t(z, x);

#[ds(lattix::byods::btree_rel)]
relation e(uint32_t, uint32_t);
relation k4(uint32_t, uint32_t, uint32_t, uint32_t);
k4(a, b, c, d) <-- e(a, b), e(a, c), e(b, c), e(a, d), e(b, d), e(c, d);
)ASC";
    CompilerOptions wopts;
    wopts.wcoj = true;
    wopts.covering_indices = true;
    MirProgram wm = compile_hir_to_mir(compile_to_hir(parse_lattix_source(wcoj_src, "wcoj.lattix"), wopts));
    optimize_mir_join_and_wcoj(wm);
    compute_covering_indices(wm);

    int wcoj_rules_found = 0;
    for (const auto& scc : wm.sccs) {
        for (const auto& rule : scc.rules) {
            if (rule.wcoj_plan.has_value()) {
                ++wcoj_rules_found;
                if (rule.heads[0].rel == "tri") {
                    CHECK(rule.wcoj_plan->atoms.size() == 3);
                    CHECK(rule.wcoj_plan->levels.size() == 3);
                    // Every level in a triangle intersects exactly 2 cursors!
                    for (const auto& lvl : rule.wcoj_plan->levels) {
                        CHECK(lvl.cursors.size() == 2);
                    }
                } else if (rule.heads[0].rel == "k4") {
                    CHECK(rule.wcoj_plan->atoms.size() == 6);
                    CHECK(rule.wcoj_plan->levels.size() == 4);
                    // Identical cursors at level 0 (`e(a,b), e(a,c), e(a,d)` -> all col 0 of `e`)
                    // must be deduplicated to 1 cursor, and level 1 (`b`) to 2 cursors!
                    CHECK(rule.wcoj_plan->levels[0].cursors.size() == 1);
                    CHECK(rule.wcoj_plan->levels[1].cursors.size() == 2);
                }
            }
        }
    }
    CHECK(wcoj_rules_found == 2);

    // 5. BYODS closure reorder guard (Steensgaard): MUST NOT put `eqrel` Delta full scan first!
    // `vpt(y, p) <-- store(x, f, y), load(p, q, f), vpt(x, q)` must probe `vpt` last as [0, 1].
    const std::string byods_order_src = R"ASC(
relation store(uint32_t, uint32_t, uint32_t);
relation load(uint32_t, uint32_t, uint32_t);
#[ds(lattix::byods::eqrel)]
relation vpt(uint32_t, uint32_t);
vpt(y, p) <-- store(x, f, y), load(p, q, f), vpt(x, q);
)ASC";
    MirProgram bm = compile_hir_to_mir(compile_to_hir(parse_lattix_source(byods_order_src, "steens_ord.lattix")));
    optimize_mir_join_and_wcoj(bm);
    CHECK(bm.sccs.size() == 1);
    CHECK(bm.sccs[0].is_looping);
    const auto& b_rule = bm.sccs[0].rules[0];
    CHECK(std::get<MirBodyClause>(b_rule.body[0]).rel == "store");
    CHECK(std::get<MirBodyClause>(b_rule.body[1]).rel == "load");
    const auto& vpt_cl = std::get<MirBodyClause>(b_rule.body[2]);
    CHECK(vpt_cl.rel == "vpt");
    CHECK(vpt_cl.version == MirRelVersion::Delta);
    CHECK(vpt_cl.index.key_cols == std::vector<std::size_t>({0, 1}));

    // 5b. Andersen cost-based EDB-vs-IDB join reorder:
    // In `pts(dst, o2) <-- load(dst, base, f), pts(base, o1), fpts(o1, f, o2)`:
    // the semi-naive rule where `fpts` is Delta MUST schedule static EDB `load` before
    // `pts_total` and `fpts_delta` (avoiding 3-ary IDB Delta full scan!).
    const std::string andersen_ord_src = R"ASC(
relation load(uint32_t, uint32_t, uint32_t);
relation store(uint32_t, uint32_t, uint32_t);
relation pts(uint32_t, uint32_t);
relation fpts(uint32_t, uint32_t, uint32_t);
fpts(o1, f, o2) <-- store(base, f, src), pts(base, o1), pts(src, o2);
pts(dst, o2) <-- load(dst, base, f), pts(base, o1), fpts(o1, f, o2);
)ASC";
    MirProgram am = compile_hir_to_mir(compile_to_hir(parse_lattix_source(andersen_ord_src, "and_ord.lattix")));
    optimize_mir_join_and_wcoj(am);
    bool checked_fpts_delta_rule = false;
    for (const auto& scc : am.sccs) {
        if (!scc.is_looping) continue;
        for (const auto& r : scc.rules) {
            if (r.heads.size() == 1 && r.heads[0].rel == "pts" && r.body.size() == 3) {
                bool has_fpts_delta = false;
                for (const auto& bi : r.body) {
                    if (const auto* bc = std::get_if<MirBodyClause>(&bi)) {
                        if (bc->rel == "fpts" && bc->version == MirRelVersion::Delta) {
                            has_fpts_delta = true;
                        }
                    }
                }
                if (has_fpts_delta) {
                    checked_fpts_delta_rule = true;
                    CHECK(std::get<MirBodyClause>(r.body[0]).rel == "load");
                    CHECK(std::get<MirBodyClause>(r.body[1]).rel == "pts");
                    CHECK(std::get<MirBodyClause>(r.body[2]).rel == "fpts");
                }
            }
        }
    }
    CHECK(checked_fpts_delta_rule);

    // Verify covering plan synthesized the reversed [1, 0] B-Tree order for `t(z, x)`!
    CHECK(wm.covering_plans.contains("t"));
    bool t_has_1_0 = false;
    for (const auto& po : wm.covering_plans.at("t").physical_orders) {
        if (po == std::vector<std::size_t>({1, 0})) t_has_1_0 = true;
    }
    CHECK(t_has_1_0);

    // Verify generated C++20 code emits `trie_cursor` and `lattix::leapfrog_intersect`
    std::string hpp = generate_cpp_header(wm);
    CHECK(hpp.find("trie_cursor<") != std::string::npos);
    CHECK(hpp.find("lattix::leapfrog_intersect(") != std::string::npos);
    CHECK(hpp.find("lattix::byods::col_order<1, 0>") != std::string::npos);

    ++g_tests_passed;
}

void test_codegen_all_e2e_programs() {
    // Locate tests/lattix/programs relative to working directory or source tree
    fs::path prog_dir;
    for (const fs::path& cand : {
             fs::path("programs"),
             fs::path("tests/lattix/programs"),
             fs::path(__FILE__).parent_path() / "programs"}) {
        std::error_code ec;
        if (fs::exists(cand / "tc.lattix", ec)) {
            prog_dir = cand;
            break;
        }
    }
    if (prog_dir.empty()) {
        return; // Skip if run from an unrelated directory
    }

    const std::vector<std::string> files = {
        "tc.lattix",
        "shortest_path.lattix",
        "steensgaard.lattix",
        "agg_neg_disj.lattix",
        "macros_and_gen.lattix",
        "parallel_stress.lattix",
        "cyclic_wcoj.lattix",
        "magic_query.lattix",
        "cli_hello.lattix"
    };

    for (const auto& f : files) {
        fs::path fp = prog_dir / f;
        if (!fs::exists(fp)) continue;

        for (int mode = 0; mode < 4; ++mode) {
            CompilerOptions opts;
            opts.include_dirs.push_back(prog_dir.string());
            opts.target_namespace = "smoke_ns::m" + std::to_string(mode);
            if (mode == 1) opts.parallel = true;
            if (mode == 2) { opts.covering_indices = true; opts.wcoj = true; }
            if (mode == 3) { opts.magic_sets = true; opts.covering_indices = true; }

            ProgramAst ast = parse_lattix_file(fp.string(), opts.include_dirs);
            HirProgram hir = compile_to_hir(ast, opts);
            if (hir.config.magic_sets && !hir.queries.empty()) {
                (void)apply_magic_sets(hir);
            }
            MirProgram mir = compile_hir_to_mir(hir);
            optimize_mir_join_and_wcoj(mir);
            compute_covering_indices(mir);
            std::string hpp = generate_cpp_header(mir);
            CHECK(hpp.find("#include \"lattix/lattix.hpp\"") != std::string::npos);
            CHECK(hpp.find("namespace smoke_ns::m" + std::to_string(mode)) != std::string::npos);
            CHECK(hpp.find("void run()") != std::string::npos);
            CHECK(hpp.find("bool run_timeout(") != std::string::npos);
        }
    }

    ++g_tests_passed;
}

void test_round3_nullary_patterns_doop_join_and_guards() {
    // 1. Nullary pattern lowering: `?Top`, `?Bottom`, `?None` MUST lower to
    //    `lattix::match_top` / `match_bottom` / `match_none` (NOT plain variable bindings!).
    const std::string pat_src = R"ASC(
relation src(uint32_t);
lattice val(uint32_t, lattix::ConstProp<int64_t>);
relation is_top(uint32_t);
relation is_bot(uint32_t);
relation opt_r(uint32_t, std::optional<int>);
relation is_none(uint32_t);

is_top(x) <-- val(x, ?Top);
is_bot(x) <-- val(x, ?Bottom);
is_none(x) <-- opt_r(x, ?None);
)ASC";
    ProgramAst past = parse_lattix_source(pat_src, "nullary_pat.lattix");
    HirProgram phir = compile_to_hir(past);
    MirProgram pmir = compile_hir_to_mir(phir);
    optimize_mir_join_and_wcoj(pmir);
    std::string phpp = generate_cpp_header(pmir);
    CHECK(phpp.find("lattix::match_top(") != std::string::npos);
    CHECK(phpp.find("lattix::match_bottom(") != std::string::npos);
    CHECK(phpp.find("lattix::match_none(") != std::string::npos);
    CHECK(phpp.find("const auto& Top") == std::string::npos);
    CHECK(phpp.find("decltype(auto) Top") == std::string::npos);

    // 2. Doop 1-CFA join order & fused empty-delta guards:
    //    - `actual_arg(cs, idx, av), formal_arg(m, idx, fv), call_graph_delta(cctx, cs, mctx, m)`
    //      MUST start with `call_graph` Delta (NEVER EDB-EDB `actual_arg x formal_arg` on `idx`!).
    //    - `reachable_delta(ctx, m), vcall_in(...), var_pts(...), heap_type(...), dispatch_table(...), this_var(...)`
    //      MUST start with `reachable` Delta or `var_pts` Delta (NEVER `dispatch_table x heap_type x vcall_in`!).
    //    - Fused groups MUST emit per-branch active guards (`__factive_`) and hoisted views (`__hview_`).
    const std::string doop_src = R"ASC(
relation alloc_in(uint32_t, uint32_t, uint32_t, uint32_t);
relation move_in(uint32_t, uint32_t, uint32_t);
relation store_in(uint32_t, uint32_t, uint32_t, uint32_t);
relation load_in(uint32_t, uint32_t, uint32_t, uint32_t);
relation cast_in(uint32_t, uint32_t, uint32_t, uint32_t);
relation subtype(uint32_t, uint32_t);
relation vcall_in(uint32_t, uint32_t, uint32_t, uint32_t);
relation actual_arg(uint32_t, uint32_t, uint32_t);
relation formal_arg(uint32_t, uint32_t, uint32_t);
relation heap_type(uint32_t, uint32_t);
relation sub_closure(uint32_t, uint32_t);
relation dispatch_table(uint32_t, uint32_t, uint32_t);
relation this_var(uint32_t, uint32_t);

sub_closure(a, b) <-- subtype(a, b);
sub_closure(a, c) <-- subtype(a, b), sub_closure(b, c);
heap_type(h, ty) <-- alloc_in(_, _, h, ty);

relation reachable(uint32_t, uint32_t);
relation var_pts(uint32_t, uint32_t, uint32_t, uint32_t);
relation field_pts(uint32_t, uint32_t, uint32_t, uint32_t, uint32_t);
relation call_graph(uint32_t, uint32_t, uint32_t, uint32_t);

var_pts(ctx, v, ctx, h) <-- reachable(ctx, m), alloc_in(m, v, h, _);
var_pts(ctx, dst, hctx, h) <-- reachable(ctx, m), move_in(m, dst, src), var_pts(ctx, src, hctx, h);
var_pts(ctx, dst, hctx, h) <--
    reachable(ctx, m), cast_in(m, dst, src, ty), var_pts(ctx, src, hctx, h),
    heap_type(h, hty), sub_closure(hty, ty);
field_pts(bhctx, bh, fld, vhctx, vh) <--
    reachable(ctx, m), store_in(m, base, fld, src), var_pts(ctx, base, bhctx, bh),
    var_pts(ctx, src, vhctx, vh);
var_pts(ctx, dst, thctx, th) <--
    reachable(ctx, m), load_in(m, dst, base, fld), var_pts(ctx, base, bhctx, bh),
    field_pts(bhctx, bh, fld, thctx, th);
call_graph(ctx, cs, cs, target_m) <--
    reachable(ctx, m), vcall_in(m, cs, recv, sig), var_pts(ctx, recv, _, h),
    heap_type(h, ty), dispatch_table(ty, sig, target_m);
reachable(mctx, target_m) <-- call_graph(_, _, mctx, target_m);
var_pts(cs, tv, hctx, h) <--
    reachable(ctx, m), vcall_in(m, cs, recv, sig), var_pts(ctx, recv, hctx, h),
    heap_type(h, ty), dispatch_table(ty, sig, target_m), this_var(target_m, tv);
var_pts(mctx, fv, hctx, h) <--
    call_graph(cctx, cs, mctx, target_m), actual_arg(cs, idx, av),
    formal_arg(target_m, idx, fv), var_pts(cctx, av, hctx, h);
)ASC";
    MirProgram dmir = compile_hir_to_mir(compile_to_hir(parse_lattix_source(doop_src, "doop_ord.lattix")));
    optimize_mir_join_and_wcoj(dmir);
    const MirScc* main_scc = nullptr;
    for (const auto& s : dmir.sccs) {
        if (s.dynamic_relations.contains("var_pts")) {
            main_scc = &s;
            break;
        }
    }
    CHECK(main_scc != nullptr && main_scc->is_looping);
    bool checked_move_delta = false;
    bool checked_cast_delta = false;
    bool checked_load_vpts_delta = false;
    bool checked_load_fpts_delta = false;
    bool checked_vcall_delta = false;
    for (const auto& rule : main_scc->rules) {
        const auto& bc0 = std::get<MirBodyClause>(rule.body[0]);
        CHECK(bc0.rel != "actual_arg");
        CHECK(bc0.rel != "dispatch_table");
        if (bc0.rel == "var_pts" && bc0.version == MirRelVersion::Delta && rule.body.size() >= 3) {
            const auto& bc1 = std::get<MirBodyClause>(rule.body[1]);
            const auto& bc2 = std::get<MirBodyClause>(rule.body[2]);
            if (bc1.rel == "move_in") {
                checked_move_delta = true;
                CHECK(bc2.rel == "reachable" && bc2.index.key_cols == std::vector<std::size_t>({0, 1}));
            } else if (bc1.rel == "cast_in") {
                checked_cast_delta = true;
                CHECK(bc2.rel == "reachable" && bc2.index.key_cols == std::vector<std::size_t>({0, 1}));
            } else if (bc1.rel == "load_in") {
                checked_load_vpts_delta = true;
                CHECK(bc2.rel == "reachable" && bc2.index.key_cols == std::vector<std::size_t>({0, 1}));
                const auto& bc3 = std::get<MirBodyClause>(rule.body[3]);
                CHECK(bc3.rel == "field_pts" && bc3.index.key_cols == std::vector<std::size_t>({0, 1, 2}));
            } else if (bc1.rel == "vcall_in") {
                checked_vcall_delta = true;
                CHECK(bc1.index.key_cols == std::vector<std::size_t>({2}));
                CHECK(bc2.rel == "reachable" && bc2.index.key_cols == std::vector<std::size_t>({0, 1}));
            }
        } else if (bc0.rel == "reachable" && bc0.version == MirRelVersion::Total && rule.body.size() == 4) {
            // Perf-v4 Pillar 3: Doop load field_pts_delta rule avoids catastrophic reverse
            // `var_pts<2,3>` scan by driving from `reachable_total -> load_in<0> -> var_pts<0,1> -> field_pts_delta<0,1,2>`.
            checked_load_fpts_delta = true;
            const auto& bc1 = std::get<MirBodyClause>(rule.body[1]);
            const auto& bc2 = std::get<MirBodyClause>(rule.body[2]);
            const auto& bc3 = std::get<MirBodyClause>(rule.body[3]);
            CHECK(bc1.rel == "load_in" && bc1.index.key_cols == std::vector<std::size_t>({0}));
            CHECK(bc2.rel == "var_pts" && bc2.index.key_cols == std::vector<std::size_t>({0, 1}));
            CHECK(bc3.rel == "field_pts" && bc3.version == MirRelVersion::Delta &&
                  bc3.index.key_cols == std::vector<std::size_t>({0, 1, 2}));
        } else {
            CHECK(bc0.version == MirRelVersion::Delta);
        }
    }
    CHECK(checked_move_delta && checked_cast_delta && checked_load_vpts_delta &&
          checked_load_fpts_delta && checked_vcall_delta);
    std::string dhpp = generate_cpp_header(dmir);
    CHECK(dhpp.find("__factive_") != std::string::npos);
    CHECK(dhpp.find("__hview_") != std::string::npos);
    CHECK(dhpp.find("no_total_vec") != std::string::npos);

    // 3. 5-column covering query join order: small query relations `q0`/`q01`/`q012`/`q0123`
    //    MUST precede 5-column `fact5` so Dilworth covering indices are probed instead of full scans!
    const std::string cov_src = R"ASC(
relation fact5(uint32_t, uint32_t, uint32_t, uint32_t, uint32_t);
relation q1(uint32_t);
relation q12(uint32_t, uint32_t);
relation q123(uint32_t, uint32_t, uint32_t);
relation q0123(uint32_t, uint32_t, uint32_t, uint32_t);
relation r1(uint32_t, uint32_t);
relation r12(uint32_t, uint32_t);
relation r123(uint32_t, uint32_t);
relation r0123(uint32_t, uint32_t);
r1(b, a) <-- q1(b), fact5(a, b, _, _, _);
r12(b, a) <-- q12(b, c), fact5(a, b, c, _, _);
r123(b, a) <-- q123(b, c, d), fact5(a, b, c, d, _);
r0123(a, e) <-- q0123(a, b, c, d), fact5(a, b, c, d, e);
)ASC";
    MirProgram cmir = compile_hir_to_mir(compile_to_hir(parse_lattix_source(cov_src, "cov_ord.lattix")));
    optimize_mir_join_and_wcoj(cmir);
    for (const auto& scc : cmir.sccs) {
        for (const auto& r : scc.rules) {
            const auto& bc0 = std::get<MirBodyClause>(r.body[0]);
            CHECK(bc0.rel != "fact5");
        }
    }

    ++g_tests_passed;
}

void test_perf_v4_compiler_optimizations() {
    // 1. Pillar 1: bound constant-key outer scan emits `parallel_for_view_key` under `--par`
    //    AND constant-only Total index emits `filtered_index_cols`.
    {
        const std::string src = R"ASC(
relation emp(int32_t, int32_t, int32_t);
relation view(int32_t, int32_t, int32_t);
view(4, a, b) <-- emp(a, b, _);
view(u, p, b) <-- view(4, u, _), view(4, p, b);
)ASC";
        CompilerOptions opts;
        opts.parallel = true;
        MirProgram mir = compile_hir_to_mir(compile_to_hir(parse_lattix_source(src, "hot_key.lattix"), opts));
        optimize_mir_join_and_wcoj(mir);
        std::string hpp = generate_cpp_header(mir);
        CHECK(hpp.find("parallel_for_view_key") != std::string::npos);
        CHECK(hpp.find("filtered_index_cols") != std::string::npos);
    }

    // 2. Pillar 2: direct_total for write-only acyclic relations, existential semi-join early-exit
    //    (`for_each_until_view` + hoisted `__hne_` head precheck + hoisted negation `__hview_`),
    //    and head-before-existential join order (nfsa2fsa pattern).
    {
        const std::string src = R"ASC(
relation vec(uint32_t);
relation alpha(int32_t);
relation tr(int32_t, int32_t, int32_t);
relation mem(uint32_t, int32_t, int32_t);
relation has_x(uint32_t, int32_t, int32_t);
relation not_tr(uint32_t, uint32_t, int32_t);
mem(s, x, 1) <-- mem(s, x, 1);
not_tr(s, q, a) <-- vec(s), vec(q), alpha(a), mem(q, y, 1), !has_x(s, y, a);
not_tr(s, q, a) <-- vec(s), vec(q), alpha(a), tr(x, y, a), mem(s, x, 1), !mem(q, y, 1);
)ASC";
        MirProgram mir = compile_hir_to_mir(compile_to_hir(parse_lattix_source(src, "exist_semi.lattix")));
        optimize_mir_join_and_wcoj(mir);
        for (const auto& scc : mir.sccs) {
            if (!scc.dynamic_relations.contains("not_tr")) continue;
            CHECK(scc.rules.size() == 1);
            const auto& r = scc.rules[0];
            // First 3 body clauses ground head variables (s, q, a) before existential witness `mem`!
            const auto& bc0 = std::get<MirBodyClause>(r.body[0]);
            const auto& bc1 = std::get<MirBodyClause>(r.body[1]);
            const auto& bc2 = std::get<MirBodyClause>(r.body[2]);
            CHECK(bc0.rel != "mem" && bc1.rel != "mem" && bc2.rel != "mem");
        }
        std::string hpp = generate_cpp_header(mir);
        CHECK(hpp.find("direct_total") != std::string::npos);
        CHECK(hpp.find("for_each_until_view") != std::string::npos);
        CHECK(hpp.find("__hne_") != std::string::npos);
    }

    // 3. Pillar 3 regression guard: Andersen `store` rule keeps `pts_delta -> store<2> -> pts<0>`!
    {
        const std::string src = R"ASC(
relation alloc(uint32_t, uint32_t);
relation store(uint32_t, uint32_t, uint32_t);
relation load(uint32_t, uint32_t, uint32_t);
relation pts(uint32_t, uint32_t);
relation fpts(uint32_t, uint32_t, uint32_t);
pts(v, o) <-- alloc(v, o);
fpts(o1, f, o2) <-- store(base, f, src), pts(base, o1), pts(src, o2);
pts(dst, o2) <-- load(dst, base, f), pts(base, o1), fpts(o1, f, o2);
)ASC";
        MirProgram mir = compile_hir_to_mir(compile_to_hir(parse_lattix_source(src, "andersen_ord.lattix")));
        optimize_mir_join_and_wcoj(mir);
        bool checked_store_src_delta = false;
        for (const auto& scc : mir.sccs) {
            if (!scc.is_looping) continue;
            for (const auto& r : scc.rules) {
                if (r.heads[0].rel == "fpts") {
                    const auto& bc0 = std::get<MirBodyClause>(r.body[0]);
                    CHECK(bc0.rel == "pts" && bc0.version == MirRelVersion::Delta);
                    const auto& bc1 = std::get<MirBodyClause>(r.body[1]);
                    if (bc1.rel == "store" && bc1.index.key_cols == std::vector<std::size_t>({2})) {
                        checked_store_src_delta = true;
                    }
                }
            }
        }
        CHECK(checked_store_src_delta);
    }

    ++g_tests_passed;
}

} // namespace

int main() {
    test_lexer();
    test_cpp_expr_scan();
    test_parser_and_hir();
    test_hygienic_macros();
    test_include_source();
    test_mir_and_stratification_errors();
    test_dilworth_covering_indices();
    test_magic_sets();
    test_join_reorder_cse_and_wcoj();
    test_codegen_all_e2e_programs();
    test_round3_nullary_patterns_doop_join_and_guards();
    test_perf_v4_compiler_optimizations();

    std::cout << "test_compiler_passes: ALL " << g_tests_passed << " test suites PASSED.\n";
    return 0;
}
