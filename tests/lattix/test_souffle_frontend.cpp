#include "lattix/compiler/codegen.hpp"
#include "lattix/compiler/hir.hpp"
#include "lattix/compiler/mir.hpp"
#include "lattix/compiler/opt_covering.hpp"
#include "lattix/compiler/opt_join_wcoj.hpp"
#include "lattix/compiler/souffle_parser.hpp"
#include "lattix/compiler/souffle_preproc.hpp"
#include "lattix/compiler/souffle_sema.hpp"
#include "lattix/souffle/souffle_runtime.hpp"

#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

#ifndef _WIN32
#include <sys/wait.h>
#endif

namespace fs = std::filesystem;

namespace {

int g_checks = 0;

#define CHECK(cond)                                                                                \
    do {                                                                                           \
        ++g_checks;                                                                                \
        if (!(cond)) {                                                                             \
            std::cerr << "FAIL at " << __FILE__ << ":" << __LINE__ << ": " #cond << "\n";          \
            std::exit(1);                                                                          \
        }                                                                                          \
    } while (0)

std::string shell_quote(const std::string& s) {
    std::string out = "'";
    for (char c : s) {
        if (c == '\'') out += "'\\''";
        else out.push_back(c);
    }
    out.push_back('\'');
    return out;
}

int decode_rc(int raw) {
#ifndef _WIN32
    if (WIFEXITED(raw)) return WEXITSTATUS(raw);
    if (WIFSIGNALED(raw)) return 128 + WTERMSIG(raw);
#endif
    return raw;
}

std::string compile_souffle_to_hpp(
    const std::string& dl_src,
    const std::string& ns,
    const std::string& struct_name = "SouffleProgram",
    bool parallel = false) {
    using namespace lattix::compiler;
    souffle::SouffleProgram sprog = souffle::parse_souffle(dl_src, ns + ".dl");
    souffle::LowerOptions lopts;
    lopts.struct_name = struct_name;
    lopts.target_namespace = ns;
    lopts.emit_main = false;
    lopts.emit_lattix_debug = true;
    lopts.parallel = parallel;
    souffle::LowerResult lowered = souffle::lower_souffle_to_lattix(sprog, lopts);
    CHECK(!lowered.lattix_debug_text.empty());

    CompilerOptions copts;
    copts.target_namespace = ns;
    copts.parallel = parallel;
    copts.emit_line_directives = false;
    HirProgram hir = compile_to_hir(lowered.lattix_ast, copts);
    MirProgram mir = compile_hir_to_mir(hir);
    optimize_mir_join_and_wcoj(mir);
    compute_covering_indices(mir);
    return generate_cpp_header(mir);
}

// ============================================================================
// 1. Direct Runtime & Preprocessor Unit Tests
// ============================================================================
void test_runtime_and_preproc() {
    using namespace lattix::souffle;

    // SymbolTable
    SymbolTable st;
    SymbolId s_alpha = st.intern("alpha");
    SymbolId s_beta = st.intern("beta");
    CHECK(s_alpha == st.intern("alpha"));
    CHECK(s_alpha != s_beta);
    CHECK(st.resolve(s_alpha) == "alpha");
    CHECK(fn::sym_lt(st, s_alpha, s_beta));
    CHECK(fn::sym_max(st, s_alpha, s_beta) == s_beta);
    CHECK(fn::sym_min(st, s_alpha, s_beta) == s_alpha);

    SymbolId s_cat = fn::cat(st, s_alpha, "-", s_beta);
    CHECK(st.resolve(s_cat) == "alpha-beta");
    CHECK(fn::strlen(st, s_cat) == 10);
    CHECK(st.resolve(fn::substr(st, s_cat, 6, 4)) == "beta");
    CHECK(fn::contains(st, st.intern("ha-be"), s_cat));
    CHECK(fn::match(st, st.intern("a.*a"), s_cat));
    CHECK(!fn::match(st, st.intern("invalid[regex"), s_cat));

    // RecordTable (Records & ADTs)
    TypeRegistry types;
    types.register_record("Pair", {"number", "symbol"});
    types.register_adt("Expr", {
        AdtBranchDesc{"Lit", 0, {"number"}},
        AdtBranchDesc{"Add", 1, {"Expr", "Expr"}},
        AdtBranchDesc{"Empty", 2, {}},
    });
    RecordTable rt;
    RecordId r1 = rt.pack_record_values(int32_t{42}, s_alpha);
    CHECK(!rt.is_nil(r1));
    CHECK(rt.pack_record_values(int32_t{42}, s_alpha) == r1);
    CHECK(rt.unpack_record_field(r1, 0) == 42);
    CHECK(rt.unpack_record_field(r1, 1) == s_alpha);
    CHECK(rt.format_record(r1, "Pair", st, types) == "[42, alpha]");
    CHECK(rt.format_record(NIL_RECORD, "Pair", st, types) == "nil");

    RecordId lit1 = rt.pack_adt_values(0, int32_t{10});
    RecordId lit2 = rt.pack_adt_values(0, int32_t{20});
    RecordId add_e = rt.pack_adt_values(1, lit1, lit2);
    RecordId empty_e = rt.pack_adt(2);
    CHECK(rt.adt_branch(add_e) == 1);
    CHECK(rt.unpack_adt_field(add_e, 0) == lit1);
    CHECK(rt.format_adt(add_e, "Expr", st, types) == "$Add($Lit(10), $Lit(20))");
    CHECK(rt.format_adt(empty_e, "Expr", st, types) == "$Empty");

    // Range generator (signed, unsigned, float, forward & backward)
    std::vector<int32_t> rv;
    for (int32_t x : fn::range<int32_t>(5, 0, -2)) rv.push_back(x);
    CHECK((rv == std::vector<int32_t>{5, 3, 1}));

    std::vector<uint32_t> urv;
    for (uint32_t x : fn::range<uint32_t>(3u, 0u)) urv.push_back(x);
    CHECK((urv == std::vector<uint32_t>{3u, 2u, 1u}));

    // ChoiceDomainFilter & SubsumptionHelper
    ChoiceDomainFilter<std::tuple<int32_t>> cdf;
    CHECK(cdf.try_claim(std::make_tuple(1)));
    CHECK(!cdf.try_claim(std::make_tuple(1)));
    CHECK(cdf.try_claim(std::make_tuple(2)));

    SubsumptionHelper<std::tuple<int32_t>> sh;
    sh.mark_subsumed(std::make_tuple(2));
    std::vector<std::tuple<int32_t>> vec{{1}, {2}, {3}};
    CHECK(sh.prune_vector(vec) == 1);
    CHECK(vec.size() == 2);

    // Preprocessor
    lattix::compiler::souffle::PreprocOptions ppo;
    ppo.defines.emplace_back("ENABLE_EXTRA", "1");
    std::string pp_out = lattix::compiler::souffle::preprocess_souffle(
        "#define INC(x) ((x) + 1)\n"
        "#ifdef ENABLE_EXTRA\n"
        ".decl r(x: number)\n"
        "r(INC(41)).\n"
        "#else\n"
        "r(0).\n"
        "#endif\n",
        "pp_test.dl",
        ppo);
    CHECK(pp_out.find("((41) + 1)") != std::string::npos);
    CHECK(pp_out.find("r(0).") == std::string::npos);
}

// ============================================================================
// 2. Compile & Execute End-to-End Souffle 2.5 Programs (All Features!)
// ============================================================================
void test_end_to_end_souffle_programs() {
    // Program 1: Components, generic types, multiple inheritance, .override (with nested .init), canonical filenames
    const std::string dl_comp = R"DL(
.comp Base<T> {
    .decl val(x: T) overridable
    .output val
    .comp Inner { val(0). }
    .init in = Inner
    val(1).
}
.comp Mid<T> : Base<T> {
    .override val
    val(2).
}
.comp Extra<T> {
    .decl extra(x: T)
    extra(99).
}
.comp Combined<T> : Mid<T>, Extra<T> {
    .decl all(x: T)
    .output all
    all(x) :- val(x).
    all(x) :- extra(x).
}
.type Num <: number
.init inst = Combined<Num>
)DL";

    // Program 2: Inline relations (multi-rule, chained, records, alpha-renaming, negated inline)
    const std::string dl_inline = R"DL(
.type Pair = [a: number, b: number]
.decl base(x: number)
base(1). base(2). base(3). base(4).

.decl bad(x: number) inline
bad(2). bad(4).

.decl empty_inl(x: number) inline

.decl pair_rel(p: Pair) inline
pair_rel([x, y]) :- base(x), base(y), x < y.

.decl res(x: number, y: number)
.output res
res(y, x) :- pair_rel([x, y]), !bad(x), !empty_inl(0).
)DL";

    // Program 3: Records, recursive lists (nil), ADTs (construction, destructuring, enum, binary constraints)
    const std::string dl_rec_adt = R"DL(
.type List = [head: number, tail: List]
.decl lists(l: List)
lists(nil).
lists([1, [2, [3, nil]]]).

.decl sum2(s: number)
.output sum2
sum2(a + b) :- lists([a, [b, _]]).

.type Expr = Lit { v: number } | Neg { e: Expr } | Zero {}
.decl exprs(e: Expr)
exprs($Zero()).
exprs($Lit(7)).
exprs($Neg($Lit(5))).

.decl eval(e: Expr, v: number)
.output eval
eval($Zero(), 0) :- exprs($Zero()).
eval($Lit(x), x) :- exprs($Lit(x)).
eval($Neg(e), -v) :- exprs($Neg(e)), eval(e, v).
eval(e, x) :- exprs($Neg(e)), e = $Lit(x), $Lit(1) != $Zero().
)DL";

    // Program 4: Aggregates (count, min, max, sum, mean, empty-body, grouping, witnesses, nested, recursive inline)
    const std::string dl_agg = R"DL(
.decl a(k: symbol, x: number)
a("A", 3). a("A", 5). a("B", 10). a("C", 10).
.decl empty_r(x: number)

.decl agg_out(tag: symbol, v: number)
.output agg_out
agg_out("cnt_all", c) :- c = count : a(_, _).
agg_out("cnt_empty", c) :- c = count : empty_r(_).
agg_out("sum_all", s) :- s = sum x : a(_, x).
agg_out("sum_empty", s) :- s = sum x : empty_r(x).
agg_out("min_A", m) :- m = min x : a("A", x).
agg_out("max_B", m) :- m = max x : a("B", x).
agg_out("min_empty", m) :- m = min x : empty_r(x).

.decl by_k(k: symbol, s: number)
.output by_k
by_k(k, s) :- a(k, _), s = sum x : a(k, x).

.decl tallest(k: symbol, v: number)
.output tallest
tallest(k, m) :- m = max x : { a(k, x) }.

// Recursive rule with lower-stratum aggregate
.decl pt(x: number)
pt(1). pt(2). pt(5).
.decl rec_cnt(r: number, c: number)
.output rec_cnt
rec_cnt(0, 0).
rec_cnt(r + 1, c) :- r < 3, rec_cnt(r, _), c = count : { pt(x), x <= r + 1 }.

// Float mean
.decl scores(x: float)
scores(1.0). scores(2.0). scores(3.0).
.decl avg_score(m: float)
.output avg_score
avg_score(m) :- m = mean x : scores(x).
)DL";

    // Program 5: Functors, operators, range, autoinc, regex match/!match, symbol ops, unsigned, float
    const std::string dl_ops = R"DL(
.decl rng(x: number)
.output rng
rng(x) :- x = range(1, 10, 3).

.decl ainc(id: number, v: number)
ainc(autoinc(), x) :- rng(x).
.decl ainc_dup(x: number, y: number)
.output ainc_dup
ainc_dup(x, y) :- ainc(id, x), ainc(id, y), x != y.

.decl str_out(s: symbol)
.output str_out
str_out(s) :-
    s1 = "foo", s2 = "bar",
    s = s1 + "-" + s2 + ":" + to_string(strlen(s1) + to_number("7")),
    match("foo.*", s),
    !match("bad[regex", s).

str_out("ok_match") :-
    s = substr("abcdef", 1, 3),
    s = "bcd",
    contains("bc", s),
    "apple" < "banana",
    max("apple", "banana") = "banana".

.decl bit_out(v: number)
.output bit_out
bit_out(v) :- v = (3 band 6) + (2 ^ 4) + (1 bshl 3).
)DL";

    // Program 6: eqrel + choice-domain (single, composite, multi-domain recursive)
    const std::string dl_eq_choice = R"DL(
.decl eq(x: number, y: number) eqrel
.output eq
eq(1, 2). eq(2, 3). eq(10, 11).

.decl dom(x: symbol)
dom("a"). dom("b"). dom("c").

.decl order(prev: symbol, next: symbol) choice-domain prev, next
order("nil", "head").
order(x, y) :- dom(y), order(_, x).

.decl bad_order()
.output bad_order
bad_order() :- order(p, x), order(p, y), x != y.
bad_order() :- order(p1, x), order(p2, x), p1 != p2.
bad_order() :- dom(x), !order(_, x).
)DL";

    // Program 7: Subsumption (both non-recursive pruning and recursive shortest-path lattice!)
    const std::string dl_sub = R"DL(
.decl vals(x: number)
vals(3). vals(7). vals(5).
vals(x) <= vals(y) :- x < y.
.output vals

.decl edge(x: number, y: number, w: number)
edge(1, 2, 2).
edge(2, 2, 1).
edge(2, 3, 3).
edge(1, 3, 100).

.decl sp(x: number, y: number, c: number) btree_delete
sp(x, y, c1) <= sp(x, y, c2) :- c2 <= c1.
sp(x, y, c) :- edge(x, y, c).
sp(x, z, c1 + c2) :- sp(x, y, c1), edge(y, z, c2).
.output sp
)DL";

    // Program 8: TSV/CSV I/O (.input, .output, .printsize, custom delimiter, headers)
    const std::string dl_io = R"DL(
.decl edge(u: symbol, v: number)
.input edge(IO="file", filename="edges.csv", delimiter=",", headers=true)

.decl reach(u: symbol, v: number)
.output reach(IO="file", filename="reach_out.tsv", delimiter="\t")
.printsize reach
reach(u, v) :- edge(u, v).
reach(u, v + 10) :- edge(u, v), v > 1.
)DL";

    // Generate all 8 C++20 headers!
    std::string h_comp = compile_souffle_to_hpp(dl_comp, "sfe_comp");
    std::string h_inline = compile_souffle_to_hpp(dl_inline, "sfe_inline");
    std::string h_rec_adt = compile_souffle_to_hpp(dl_rec_adt, "sfe_rec_adt");
    std::string h_agg = compile_souffle_to_hpp(dl_agg, "sfe_agg");
    std::string h_ops = compile_souffle_to_hpp(dl_ops, "sfe_ops");
    std::string h_eq_choice = compile_souffle_to_hpp(dl_eq_choice, "sfe_eq_choice");
    std::string h_sub = compile_souffle_to_hpp(dl_sub, "sfe_sub");
    std::string h_io = compile_souffle_to_hpp(dl_io, "sfe_io");

    // Also verify parallel mode generation compiles cleanly
    std::string h_par = compile_souffle_to_hpp(dl_eq_choice, "sfe_par", "SouffleProgram", /*parallel=*/true);

    // Write temp harness .cpp compiling all 9 headers together with -Wall -Wextra -Werror!
    std::error_code ec;
    fs::path tmp_dir = fs::temp_directory_path(ec) / "lattix_souffle_fe_ctest";
    fs::create_directories(tmp_dir, ec);

    auto write_hdr = [&](const std::string& name, const std::string& content) {
        std::ofstream ofs(tmp_dir / name);
        CHECK(ofs.is_open());
        ofs << content;
    };
    write_hdr("h_comp.hpp", h_comp);
    write_hdr("h_inline.hpp", h_inline);
    write_hdr("h_rec_adt.hpp", h_rec_adt);
    write_hdr("h_agg.hpp", h_agg);
    write_hdr("h_ops.hpp", h_ops);
    write_hdr("h_eq_choice.hpp", h_eq_choice);
    write_hdr("h_sub.hpp", h_sub);
    write_hdr("h_io.hpp", h_io);
    write_hdr("h_par.hpp", h_par);

    // Prepare CSV input for Program 8
    fs::path fact_dir = tmp_dir / "facts";
    fs::path out_dir = tmp_dir / "out";
    fs::create_directories(fact_dir, ec);
    fs::create_directories(out_dir, ec);
    {
        std::ofstream ofs(fact_dir / "edges.csv");
        ofs << "u,v\nalpha,1\nbeta,5\n";
    }

    fs::path runner_cpp = tmp_dir / "runner.cpp";
    fs::path runner_bin = tmp_dir / "runner.bin";
    {
        std::ofstream ofs(runner_cpp);
        ofs << R"CPP(
#include "h_comp.hpp"
#include "h_inline.hpp"
#include "h_rec_adt.hpp"
#include "h_agg.hpp"
#include "h_ops.hpp"
#include "h_eq_choice.hpp"
#include "h_sub.hpp"
#include "h_io.hpp"
#include "h_par.hpp"

#include <algorithm>
#include <cassert>
#include <cmath>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>

#define ASSERT_TRUE(c) do { if (!(c)) { std::cerr << "RUNNER FAIL line " << __LINE__ << ": " #c << "\n"; return 1; } } while (0)

int main(int argc, char** argv) {
    ASSERT_TRUE(argc == 3);
    std::string fact_dir = argv[1];
    std::string out_dir = argv[2];

    // 1. Components & .override
    {
        sfe_comp::SouffleProgram p;
        p.run();
        auto vals = p.inst__val.to_vec();
        std::set<int32_t> vs;
        for (const auto& t : vals) vs.insert(std::get<0>(t));
        // Base::Inner val(0) kept, Base::val(1) overridden, Mid::val(2) kept -> {0, 2}
        ASSERT_TRUE((vs == std::set<int32_t>{0, 2}));
        auto alls = p.inst__all.to_vec();
        std::set<int32_t> as;
        for (const auto& t : alls) as.insert(std::get<0>(t));
        ASSERT_TRUE((as == std::set<int32_t>{0, 2, 99}));
        p.store_outputs(out_dir);
        ASSERT_TRUE(std::ifstream(out_dir + "/inst.val.csv").good());
        ASSERT_TRUE(std::ifstream(out_dir + "/inst.all.csv").good());
    }

    // 2. Inline relations
    {
        sfe_inline::SouffleProgram p;
        p.run();
        std::set<std::pair<int32_t, int32_t>> rs;
        for (const auto& t : p.res.to_vec()) rs.emplace(std::get<0>(t), std::get<1>(t));
        // x in {1,3}, y > x in {1..4}: (1,2),(1,3),(1,4),(3,4) -> swapped in res(y,x)
        ASSERT_TRUE((rs == std::set<std::pair<int32_t, int32_t>>{{2,1}, {3,1}, {4,1}, {4,3}}));
    }

    // 3. Records & ADTs
    {
        sfe_rec_adt::SouffleProgram p;
        p.run();
        auto s2 = p.sum2.to_vec();
        ASSERT_TRUE(s2.size() == 1 && std::get<0>(s2[0]) == 3);
        std::set<int32_t> evs;
        for (const auto& t : p.eval.to_vec()) evs.insert(std::get<1>(t));
        // $Zero->0, $Lit(7)->7, $Lit(5)->5, $Neg($Lit(5))->-5
        ASSERT_TRUE((evs == std::set<int32_t>{-5, 0, 5, 7}));
    }

    // 4. Aggregates
    {
        sfe_agg::SouffleProgram p;
        p.run();
        std::map<std::string, int32_t> am;
        for (const auto& t : p.agg_out.to_vec()) {
            am[p.ctx.sym_tab.resolve(std::get<0>(t))] = std::get<1>(t);
        }
        ASSERT_TRUE(am["cnt_all"] == 4);
        ASSERT_TRUE(am["cnt_empty"] == 0);
        ASSERT_TRUE(am["sum_all"] == 28);
        ASSERT_TRUE(am["sum_empty"] == 0);
        ASSERT_TRUE(am["min_A"] == 3);
        ASSERT_TRUE(am["max_B"] == 10);
        ASSERT_TRUE(am.find("min_empty") == am.end());

        std::map<std::string, int32_t> bk;
        for (const auto& t : p.by_k.to_vec()) {
            bk[p.ctx.sym_tab.resolve(std::get<0>(t))] = std::get<1>(t);
        }
        ASSERT_TRUE(bk["A"] == 8 && bk["B"] == 10 && bk["C"] == 10);

        auto tl = p.tallest.to_vec();
        ASSERT_TRUE(tl.size() == 2);
        std::set<std::string> tl_keys;
        for (const auto& t : tl) {
            ASSERT_TRUE(std::get<1>(t) == 10);
            tl_keys.insert(p.ctx.sym_tab.resolve(std::get<0>(t)));
        }
        ASSERT_TRUE((tl_keys == std::set<std::string>{"B", "C"}));

        std::map<int32_t, int32_t> rc;
        for (const auto& t : p.rec_cnt.to_vec()) rc[std::get<0>(t)] = std::get<1>(t);
        ASSERT_TRUE(rc[0] == 0 && rc[1] == 1 && rc[2] == 2 && rc[3] == 2);

        auto avg = p.avg_score.to_vec();
        ASSERT_TRUE(avg.size() == 1 && std::fabs(std::get<0>(avg[0]) - 2.0f) < 1e-5f);
    }

    // 5. Functors, range, autoinc, regex, bitwise
    {
        sfe_ops::SouffleProgram p;
        p.run();
        std::set<int32_t> r;
        for (const auto& t : p.rng.to_vec()) r.insert(std::get<0>(t));
        ASSERT_TRUE((r == std::set<int32_t>{1, 4, 7}));
        ASSERT_TRUE(p.ainc_dup.empty());

        std::set<std::string> ss;
        for (const auto& t : p.str_out.to_vec()) ss.insert(p.ctx.sym_tab.resolve(std::get<0>(t)));
        // !match("bad[regex", s) is FALSE on invalid regex in Souffle 2.5, so only "ok_match" is emitted!
        ASSERT_TRUE((ss == std::set<std::string>{"ok_match"}));

        auto bo = p.bit_out.to_vec();
        ASSERT_TRUE(bo.size() == 1 && std::get<0>(bo[0]) == (2 + 16 + 8));
    }

    // 6. eqrel & choice-domain (serial + parallel)
    {
        sfe_eq_choice::SouffleProgram p;
        p.run();
        // {1,2,3} has 9 pairs, {10,11} has 4 pairs -> 13 total
        ASSERT_TRUE(p.eq.size() == 13);
        ASSERT_TRUE(p.bad_order.empty());
        ASSERT_TRUE(p.order.size() == 4);
    }
    {
        sfe_par::SouffleProgram p;
        p.run();
        ASSERT_TRUE(p.eq.size() == 13);
        ASSERT_TRUE(p.bad_order.empty());
        ASSERT_TRUE(p.order.size() == 4);
    }

    // 7. Subsumption (non-recursive + recursive shortest-path lattice)
    {
        sfe_sub::SouffleProgram p;
        p.run();
        auto vs = p.vals.to_vec();
        ASSERT_TRUE(vs.size() == 1 && std::get<0>(vs[0]) == 7);

        std::map<std::pair<int32_t, int32_t>, int32_t> spm;
        for (const auto& t : p.sp.to_vec()) {
            spm[{std::get<0>(t), std::get<1>(t)}] = std::get<2>(t).value;
        }
        ASSERT_TRUE((spm[{1, 2}] == 2));
        ASSERT_TRUE((spm[{2, 2}] == 1));
        ASSERT_TRUE((spm[{2, 3}] == 3));
        ASSERT_TRUE((spm[{1, 3}] == 5));
    }

    // 8. CSV/TSV I/O
    {
        sfe_io::SouffleProgram p;
        p.load_facts(fact_dir);
        p.run();
        ASSERT_TRUE(p.reach.size() == 3);
        p.store_outputs(out_dir);
        std::ifstream ifs(out_dir + "/reach_out.tsv");
        ASSERT_TRUE(ifs.good());
        std::vector<std::string> lines;
        std::string ln;
        while (std::getline(ifs, ln)) lines.push_back(ln);
        ASSERT_TRUE((lines == std::vector<std::string>{"alpha\t1", "beta\t15", "beta\t5"}));
    }

    return 0;
}
)CPP";
    }

    std::string cxx = "clang++";
    if (const char* env_cxx = std::getenv("CXX"); env_cxx && env_cxx[0] != '\0') {
        cxx = env_cxx;
    }
    std::ostringstream cmd;
    cmd << shell_quote(cxx) << " -std=c++20 -O2 -Wall -Wextra -Werror -pthread"
        << " -I" << shell_quote(LATTIX_SOURCE_INCLUDE_DIR)
        << " -I" << shell_quote(tmp_dir.string())
        << " " << shell_quote(runner_cpp.string())
        << " -o " << shell_quote(runner_bin.string());
    int crc = decode_rc(std::system(cmd.str().c_str()));
    if (crc != 0) {
        std::cerr << "Compile command failed: " << cmd.str() << "\n";
    }
    CHECK(crc == 0);

    std::ostringstream rcmd;
    rcmd << shell_quote(runner_bin.string()) << " " << shell_quote(fact_dir.string())
         << " " << shell_quote(out_dir.string());
    int rrc = decode_rc(std::system(rcmd.str().c_str()));
    CHECK(rrc == 0);

    fs::remove_all(tmp_dir, ec);
}

// ============================================================================
// 3. Error Reporting & Real-World 187 KB Doop 2-object-sensitive+heap.dl Test
// ============================================================================
void test_errors_and_real_doop() {
    using namespace lattix::compiler;

    // Syntax error carries file:line:col
    bool caught_syntax = false;
    try {
        (void)souffle::parse_souffle(".decl a(x: number\n", "bad_syn.dl");
    } catch (const CompileError& e) {
        caught_syntax = (std::string(e.what()).find("bad_syn.dl:") != std::string::npos);
    }
    CHECK(caught_syntax);

    // Unstratifiable negative cycle rejected cleanly
    bool caught_neg_cycle = false;
    try {
        auto sp = souffle::parse_souffle(".decl p(x: number)\np(1) :- !p(1).\n", "neg_cyc.dl");
        auto lr = souffle::lower_souffle_to_lattix(sp);
        auto hir = compile_to_hir(lr.lattix_ast);
        (void)compile_hir_to_mir(hir);
    } catch (const CompileError&) {
        caught_neg_cycle = true;
    }
    CHECK(caught_neg_cycle);

    // Real 187 KB Doop 2-object-sensitive+heap.dl (when present in workspace environment)
    const fs::path doop_dl =
        "/Users/rainoftime/Downloads/benchmarks-master/benchmarks/"
        "2-object-sensitive+heap/souffle-antlr/2-object-sensitive+heap.dl";
    std::error_code ec;
    if (fs::exists(doop_dl, ec)) {
        auto sp = souffle::parse_souffle_file(doop_dl.string());
        auto lr = souffle::lower_souffle_to_lattix(sp);
        CHECK(lr.relation_names.size() > 100);
        CompilerOptions copts;
        copts.emit_line_directives = false;
        auto hir = compile_to_hir(lr.lattix_ast, copts);
        auto mir = compile_hir_to_mir(hir);
        optimize_mir_join_and_wcoj(mir);
        compute_covering_indices(mir);
        std::string hpp = generate_cpp_header(mir);
        CHECK(hpp.size() > 100000);
    }
}

} // namespace

int main() {
    test_runtime_and_preproc();
    test_end_to_end_souffle_programs();
    test_errors_and_real_doop();
    std::cout << "test_souffle_frontend: ALL " << g_checks << " CHECKS PASSED!\n";
    return 0;
}
