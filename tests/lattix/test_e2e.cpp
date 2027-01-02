// End-to-end tests for Lattix: every .lattix program under programs/ is compiled
// by lattixc (via lattix_generate_header) in several modes, each wrapped in its own
// namespace lattix_e2e::<program>_<mode>. This harness checks
//   * exact expected outputs (hand-derived values + brute-force oracles),
//   * bit-for-bit identical relations across serial / --par / --covering / --wcoj / --magic,
//   * BYODS provider equivalence on transitive closure
//     (default vs trrel vs trrel_uf vs trrel_roaring vs btree_rel),
//   * scc_times_summary / relation_sizes_summary / run_timeout behaviour.

#include "tc_serial.hpp"
#include "tc_par.hpp"
#include "tc_covering.hpp"
#include "tc_wcoj.hpp"
#include "shortest_path_serial.hpp"
#include "shortest_path_par.hpp"
#include "shortest_path_covering.hpp"
#include "steensgaard_serial.hpp"
#include "steensgaard_par.hpp"
#include "agg_neg_disj_serial.hpp"
#include "agg_neg_disj_par.hpp"
#include "agg_neg_disj_covering.hpp"
#include "macros_and_gen_serial.hpp"
#include "macros_and_gen_par.hpp"
#include "parallel_stress_serial.hpp"
#include "parallel_stress_par.hpp"
#include "cyclic_wcoj_serial.hpp"
#include "cyclic_wcoj_par.hpp"
#include "cyclic_wcoj_covering.hpp"
#include "cyclic_wcoj_wcoj.hpp"
#include "cyclic_wcoj_wcoj_par.hpp"
#include "magic_query_serial.hpp"
#include "magic_query_par.hpp"
#include "magic_query_magic.hpp"
#include "magic_query_magic_par.hpp"
#include "magic_query_all.hpp"

#include <algorithm>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <iterator>
#include <limits>
#include <map>
#include <optional>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <type_traits>
#include <utility>
#include <vector>

namespace {

// ---------------------------------------------------------------------------
// Minimal test framework
// ---------------------------------------------------------------------------
int g_checks = 0;
int g_failures = 0;

void check_impl(bool ok, const std::string& what, const char* file, int line) {
    ++g_checks;
    if (!ok) {
        ++g_failures;
        std::cerr << file << ":" << line << ": CHECK FAILED: " << what << "\n";
    }
}

#define E2E_CHECK(cond) check_impl(static_cast<bool>(cond), #cond, __FILE__, __LINE__)
#define E2E_CHECK_MSG(cond, msg) check_impl(static_cast<bool>(cond), (msg), __FILE__, __LINE__)

// ---------------------------------------------------------------------------
// Relation access helpers (independent of the concrete storage provider)
// ---------------------------------------------------------------------------
template <class R>
auto raw_tuples(const R& rel) {
    if constexpr (requires { rel.to_vec(); }) {
        auto v = rel.to_vec();
        return std::vector<typename decltype(v)::value_type>(v.begin(), v.end());
    } else {
        using E = std::remove_cvref_t<decltype(*std::begin(rel))>;
        std::vector<E> v;
        for (const auto& t : rel) {
            v.push_back(t);
        }
        return v;
    }
}

template <class R>
using elem_t = typename decltype(raw_tuples(std::declval<const R&>()))::value_type;

// Sorted tuples of a relation; duplicates are reported as failures.
template <class R>
std::vector<elem_t<R>> tuples(const R& rel, const std::string& name) {
    auto v = raw_tuples(rel);
    std::sort(v.begin(), v.end());
    const auto before = v.size();
    v.erase(std::unique(v.begin(), v.end()), v.end());
    E2E_CHECK_MSG(before == v.size(), "relation '" + name + "' contains duplicate tuples");
    return v;
}

template <class T>
std::string show_elem(const T& v) {
    std::ostringstream os;
    if constexpr (requires { os << v; }) {
        os << v;
    } else if constexpr (requires { std::tuple_size<T>::value; }) {
        os << "(";
        std::apply(
            [&](const auto&... xs) {
                std::size_t i = 0;
                ((os << (i++ ? ", " : "") << show_elem(xs)), ...);
            },
            v);
        os << ")";
    } else if constexpr (requires { v.has_value(); *v; }) {
        if (v.has_value()) {
            os << "Some(" << show_elem(*v) << ")";
        } else {
            os << "None";
        }
    } else {
        os << "<?>";
    }
    return os.str();
}

template <class T>
std::string show_vec(const std::vector<T>& v, std::size_t limit = 12) {
    std::ostringstream os;
    os << "{";
    for (std::size_t i = 0; i < v.size() && i < limit; ++i) {
        os << (i ? ", " : "") << show_elem(v[i]);
    }
    if (v.size() > limit) {
        os << ", ... (" << v.size() << " total)";
    }
    os << "}";
    return os.str();
}

template <class T>
void expect_vec_eq(const std::string& what, const std::vector<T>& actual, const std::vector<T>& expected) {
    const bool ok = actual == expected;
    if (!ok) {
        std::vector<T> missing;
        std::vector<T> extra;
        std::set_difference(expected.begin(), expected.end(), actual.begin(), actual.end(),
                            std::back_inserter(missing));
        std::set_difference(actual.begin(), actual.end(), expected.begin(), expected.end(),
                            std::back_inserter(extra));
        std::cerr << "  [" << what << "] size actual=" << actual.size() << " expected=" << expected.size()
                  << "\n    missing: " << show_vec(missing) << "\n    extra:   " << show_vec(extra) << "\n";
    }
    E2E_CHECK_MSG(ok, what);
}

// Compare a relation against an explicit expected list of tuples.
template <class R>
void expect_rel(const std::string& what, const R& rel, std::vector<elem_t<R>> expected) {
    std::sort(expected.begin(), expected.end());
    expected.erase(std::unique(expected.begin(), expected.end()), expected.end());
    expect_vec_eq(what, tuples(rel, what), expected);
}

// Compare the same relation between two programs (e.g. two compilation modes).
template <class RA, class RB>
void expect_same_rel(const std::string& what, const RA& a, const RB& b) {
    auto va = tuples(a, what);
    auto vb = tuples(b, what);
    using EA = typename decltype(va)::value_type;
    using EB = typename decltype(vb)::value_type;
    if constexpr (std::is_same_v<EA, EB>) {
        expect_vec_eq(what, vb, va);
    } else {
        E2E_CHECK_MSG(false, what + ": element types differ between modes");
    }
}

template <class T>
bool is_subset(const std::vector<T>& small, const std::vector<T>& big) {
    return std::includes(big.begin(), big.end(), small.begin(), small.end());
}

template <class P>
std::string sizes_summary(const P& p) {
    std::ostringstream os;
    os << p.relation_sizes_summary();
    return os.str();
}

template <class P>
std::string times_summary(const P& p) {
    std::ostringstream os;
    os << p.scc_times_summary();
    return os.str();
}

template <class F>
double time_ms(F&& f) {
    const auto t0 = std::chrono::steady_clock::now();
    f();
    const auto t1 = std::chrono::steady_clock::now();
    return std::chrono::duration<double, std::milli>(t1 - t0).count();
}

using U32Pair = std::tuple<uint32_t, uint32_t>;
using U32Triple = std::tuple<uint32_t, uint32_t, uint32_t>;

// Brute-force transitive closure (R+) by BFS from every node.
std::vector<U32Pair> oracle_tc(const std::vector<U32Pair>& edges) {
    std::map<uint32_t, std::vector<uint32_t>> succ;
    std::set<uint32_t> nodes;
    for (const auto& [x, y] : edges) {
        succ[x].push_back(y);
        nodes.insert(x);
        nodes.insert(y);
    }
    std::vector<U32Pair> out;
    for (uint32_t s : nodes) {
        std::set<uint32_t> seen;
        std::vector<uint32_t> stack(succ[s].begin(), succ[s].end());
        while (!stack.empty()) {
            const uint32_t n = stack.back();
            stack.pop_back();
            if (!seen.insert(n).second) {
                continue;
            }
            for (uint32_t m : succ[n]) {
                stack.push_back(m);
            }
        }
        for (uint32_t t : seen) {
            out.emplace_back(s, t);
        }
    }
    std::sort(out.begin(), out.end());
    return out;
}

std::set<uint32_t> nodes_of(const std::vector<U32Pair>& edges) {
    std::set<uint32_t> nodes;
    for (const auto& [x, y] : edges) {
        nodes.insert(x);
        nodes.insert(y);
    }
    return nodes;
}

std::vector<U32Pair> without_diagonal(std::vector<U32Pair> v) {
    v.erase(std::remove_if(v.begin(), v.end(), [](const U32Pair& t) { return std::get<0>(t) == std::get<1>(t); }),
            v.end());
    return v;
}

// ===========================================================================
// 1. tc.lattix
// ===========================================================================
template <class P>
void check_tc_program(const P& p, const std::string& mode) {
    const std::string m = "tc[" + mode + "] ";
    const auto edges = tuples(p.edge, m + "edge");
    E2E_CHECK_MSG(edges.size() == 57, m + "edge has 57 tuples");
    const auto expected = oracle_tc(edges);
    E2E_CHECK_MSG(expected.size() == 1294, m + "oracle closure has 1294 tuples");

    expect_vec_eq(m + "reachable (linear, default) == oracle", tuples(p.reachable, "reachable"), expected);
    expect_vec_eq(m + "reach_nl (non-linear, default) == oracle", tuples(p.reach_nl, "reach_nl"), expected);
    expect_vec_eq(m + "reach_bt (btree_rel) == oracle", tuples(p.reach_bt_mat, "reach_bt_mat"), expected);
    expect_vec_eq(m + "tr (trrel) == oracle", tuples(p.tr_mat, "tr_mat"), expected);
    expect_vec_eq(m + "tr_roar (trrel_roaring) == oracle", tuples(p.tr_roar_mat, "tr_roar_mat"), expected);

    // trrel_uf is the reflexive transitive closure (R*) over every mentioned node.
    auto expected_refl = expected;
    for (uint32_t n : nodes_of(edges)) {
        expected_refl.emplace_back(n, n);
    }
    std::sort(expected_refl.begin(), expected_refl.end());
    expected_refl.erase(std::unique(expected_refl.begin(), expected_refl.end()), expected_refl.end());
    const auto uf = tuples(p.tr_uf_mat, "tr_uf_mat");
    expect_vec_eq(m + "tr_uf (trrel_uf) off-diagonal == oracle", without_diagonal(uf), without_diagonal(expected));
    expect_vec_eq(m + "tr_uf (trrel_uf) == reflexive oracle", uf, expected_refl);

    expect_rel(m + "closure_of_1", p.closure_of_1, {{1u}, {2u}, {3u}, {4u}, {5u}});
    expect_rel(m + "from_one_tr (trrel index [0])", p.from_one_tr, {{1u}, {2u}, {3u}, {4u}, {5u}});
    expect_rel(m + "into_five_roar (trrel_roaring index [1])", p.into_five_roar, {{1u}, {2u}, {3u}, {4u}});
}

template <class PA, class PB>
void compare_tc(const PA& a, const PB& b, const std::string& mode) {
    const std::string m = "tc serial vs " + mode + ": ";
    expect_same_rel(m + "edge", a.edge, b.edge);
    expect_same_rel(m + "reachable", a.reachable, b.reachable);
    expect_same_rel(m + "reach_nl", a.reach_nl, b.reach_nl);
    expect_same_rel(m + "reach_bt_mat", a.reach_bt_mat, b.reach_bt_mat);
    expect_same_rel(m + "tr_mat", a.tr_mat, b.tr_mat);
    expect_same_rel(m + "tr_uf_mat", a.tr_uf_mat, b.tr_uf_mat);
    expect_same_rel(m + "tr_roar_mat", a.tr_roar_mat, b.tr_roar_mat);
    expect_same_rel(m + "closure_of_1", a.closure_of_1, b.closure_of_1);
}

void test_tc() {
    lattix_e2e::tc_serial::LattixProgram serial;
    lattix_e2e::tc_par::LattixProgram par;
    lattix_e2e::tc_covering::LattixProgram covering;
    lattix_e2e::tc_wcoj::LattixProgram wcoj;
    serial.run();
    par.run();
    covering.run();
    wcoj.run();
    check_tc_program(serial, "serial");
    check_tc_program(par, "par");
    check_tc_program(covering, "covering");
    check_tc_program(wcoj, "wcoj");
    compare_tc(serial, par, "par");
    compare_tc(serial, covering, "covering");
    compare_tc(serial, wcoj, "wcoj");
    std::cout << "[tc] done\n";
}

// ===========================================================================
// 2. shortest_path.lattix
// ===========================================================================
std::vector<U32Triple> oracle_apsp(const std::vector<U32Triple>& edges) {
    std::set<uint32_t> node_set;
    for (const auto& [x, y, w] : edges) {
        node_set.insert(x);
        node_set.insert(y);
    }
    std::vector<uint32_t> nodes(node_set.begin(), node_set.end());
    std::map<uint32_t, std::size_t> idx;
    for (std::size_t i = 0; i < nodes.size(); ++i) {
        idx[nodes[i]] = i;
    }
    constexpr uint64_t inf = std::numeric_limits<uint64_t>::max() / 4;
    const std::size_t n = nodes.size();
    std::vector<uint64_t> d(n * n, inf);
    for (const auto& [x, y, w] : edges) {
        auto& cell = d[idx[x] * n + idx[y]];
        cell = std::min<uint64_t>(cell, w);
    }
    for (std::size_t k = 0; k < n; ++k) {
        for (std::size_t i = 0; i < n; ++i) {
            for (std::size_t j = 0; j < n; ++j) {
                const uint64_t via = d[i * n + k] + d[k * n + j];
                if (via < d[i * n + j]) {
                    d[i * n + j] = via;
                }
            }
        }
    }
    std::vector<U32Triple> out;
    for (std::size_t i = 0; i < n; ++i) {
        for (std::size_t j = 0; j < n; ++j) {
            if (d[i * n + j] < inf) {
                out.emplace_back(nodes[i], nodes[j], static_cast<uint32_t>(d[i * n + j]));
            }
        }
    }
    std::sort(out.begin(), out.end());
    return out;
}

template <class P>
void check_shortest_path_program(const P& p, const std::string& mode) {
    const std::string m = "shortest_path[" + mode + "] ";
    const auto edges = tuples(p.edge, m + "edge");
    E2E_CHECK_MSG(edges.size() == 6 + 30 + 28, m + "edge has 64 tuples");
    const auto expected = oracle_apsp(edges);
    const auto sp = tuples(p.sp_plain, m + "sp_plain");
    expect_vec_eq(m + "shortest_path == Floyd-Warshall oracle", sp, expected);

    // The classic Rust Ascent example values (A=1, B=2, C=3, D=4) plus the closing cycle.
    const std::vector<U32Triple> classic = {
        {1, 1, 5}, {1, 2, 1}, {1, 3, 2}, {1, 4, 2}, {2, 1, 4}, {2, 2, 5}, {2, 3, 1}, {2, 4, 1},
        {3, 1, 5}, {3, 2, 6}, {3, 3, 7}, {3, 4, 2}, {4, 1, 3}, {4, 2, 4}, {4, 3, 5}, {4, 4, 5},
    };
    std::vector<U32Triple> small;
    for (const auto& t : sp) {
        if (std::get<0>(t) <= 4 && std::get<1>(t) <= 4) {
            small.push_back(t);
        }
    }
    expect_vec_eq(m + "classic 4-node distances", small, classic);

    std::vector<U32Triple> expected_src;
    for (const auto& t : expected) {
        const uint32_t s = std::get<0>(t);
        if (s == 1 || s == 10 || s == 20) {
            expected_src.push_back(t);
        }
    }
    expect_vec_eq(m + "dist_from_source (multi-source)", tuples(p.dist_from_source, "dist_from_source"),
                  expected_src);

    std::map<uint32_t, std::size_t> counts{{1, 0}, {10, 0}, {20, 0}};
    for (const auto& t : expected_src) {
        ++counts[std::get<0>(t)];
    }
    std::vector<std::tuple<uint32_t, std::size_t>> expected_counts;
    for (const auto& [s, c] : counts) {
        expected_counts.emplace_back(s, c);
    }
    auto actual_counts_raw = tuples(p.reachable_count, "reachable_count");
    std::vector<std::tuple<uint32_t, std::size_t>> actual_counts;
    for (const auto& t : actual_counts_raw) {
        actual_counts.emplace_back(static_cast<uint32_t>(std::get<0>(t)), static_cast<std::size_t>(std::get<1>(t)));
    }
    expect_vec_eq(m + "reachable_count", actual_counts, expected_counts);
}

void test_shortest_path() {
    lattix_e2e::shortest_path_serial::LattixProgram serial;
    lattix_e2e::shortest_path_par::LattixProgram par;
    lattix_e2e::shortest_path_covering::LattixProgram covering;
    serial.run();
    par.run();
    covering.run();
    check_shortest_path_program(serial, "serial");
    check_shortest_path_program(par, "par");
    check_shortest_path_program(covering, "covering");
    expect_same_rel("shortest_path serial vs par: sp_plain", serial.sp_plain, par.sp_plain);
    expect_same_rel("shortest_path serial vs covering: sp_plain", serial.sp_plain, covering.sp_plain);
    expect_same_rel("shortest_path serial vs par: dist_from_source", serial.dist_from_source, par.dist_from_source);
    std::cout << "[shortest_path] done\n";
}

// ===========================================================================
// 3. steensgaard.lattix
// ===========================================================================
template <class P>
void check_steensgaard_program(const P& p, const std::string& mode) {
    const std::string m = "steensgaard[" + mode + "] ";
    const auto vpt = tuples(p.vpt_mat, m + "vpt_mat");
    const auto vpt_explicit = tuples(p.vpt_explicit, m + "vpt_explicit");
    expect_vec_eq(m + "eqrel vpt == explicit equivalence closure", vpt, vpt_explicit);

    auto has = [&](uint32_t a, uint32_t b) { return std::binary_search(vpt.begin(), vpt.end(), U32Pair{a, b}); };
    E2E_CHECK_MSG(has(6, 101) && has(101, 6) && has(5, 5), m + "class {1,5,6,101}");
    E2E_CHECK_MSG(has(7, 102) && has(2, 7), m + "class {2,7,102}");
    E2E_CHECK_MSG(has(3, 10) && has(10, 103), m + "store/load unifies 3 ~ 10 ~ 103");
    E2E_CHECK_MSG(has(4, 11) && has(104, 11), m + "store/load unifies 4 ~ 11 ~ 104");
    E2E_CHECK_MSG(has(8, 9) && has(9, 8), m + "class {8,9}");
    E2E_CHECK_MSG(!has(1, 2) && !has(101, 102) && !has(12, 12), m + "no spurious unification");

    // Equivalence-relation laws on the eqrel output.
    bool symmetric = true;
    bool reflexive = true;
    for (const auto& [a, b] : vpt) {
        symmetric = symmetric && has(b, a);
        reflexive = reflexive && has(a, a) && has(b, b);
    }
    E2E_CHECK_MSG(symmetric && reflexive, m + "vpt is symmetric and reflexive");

    const auto pts_uf = tuples(p.pts_uf, m + "pts_uf");
    const auto pts_explicit = tuples(p.pts_explicit, m + "pts_explicit");
    expect_vec_eq(m + "trrel_uf points-to == explicit closure points-to", pts_uf, pts_explicit);
    E2E_CHECK_MSG(std::binary_search(pts_uf.begin(), pts_uf.end(), U32Pair{6, 101}), m + "pts(6, 101)");
    E2E_CHECK_MSG(std::binary_search(pts_uf.begin(), pts_uf.end(), U32Pair{7, 102}), m + "pts(7, 102)");
    E2E_CHECK_MSG(!std::binary_search(pts_uf.begin(), pts_uf.end(), U32Pair{1, 102}), m + "!pts(1, 102)");

    // Off-diagonal trrel_uf closure == explicit transitive closure of the flow edges.
    std::vector<U32Pair> flow_edges;
    for (const auto& [x, y] : tuples(p.assign, m + "assign")) {
        flow_edges.emplace_back(y, x);
    }
    std::sort(flow_edges.begin(), flow_edges.end());
    expect_vec_eq(m + "flows_explicit == oracle closure", tuples(p.flows_explicit, "flows_explicit"),
                  oracle_tc(flow_edges));
}

void test_steensgaard() {
    lattix_e2e::steensgaard_serial::LattixProgram serial;
    lattix_e2e::steensgaard_par::LattixProgram par;
    serial.run();
    par.run();
    check_steensgaard_program(serial, "serial");
    check_steensgaard_program(par, "par");
    expect_same_rel("steensgaard serial vs par: vpt_mat", serial.vpt_mat, par.vpt_mat);
    expect_same_rel("steensgaard serial vs par: pts_uf", serial.pts_uf, par.pts_uf);
    std::cout << "[steensgaard] done\n";
}

// ===========================================================================
// 4. agg_neg_disj.lattix
// ===========================================================================
template <class R>
std::vector<std::tuple<int64_t, int64_t>> as_i64_pairs(const R& rel, const std::string& name) {
    std::vector<std::tuple<int64_t, int64_t>> out;
    for (const auto& t : tuples(rel, name)) {
        out.emplace_back(static_cast<int64_t>(std::get<0>(t)), static_cast<int64_t>(std::get<1>(t)));
    }
    std::sort(out.begin(), out.end());
    return out;
}

template <class R>
std::vector<int64_t> as_i64_singles(const R& rel, const std::string& name) {
    std::vector<int64_t> out;
    for (const auto& t : tuples(rel, name)) {
        out.push_back(static_cast<int64_t>(std::get<0>(t)));
    }
    std::sort(out.begin(), out.end());
    return out;
}

template <class P>
void check_agg_neg_disj_program(const P& p, const std::string& mode) {
    const std::string m = "agg_neg_disj[" + mode + "] ";
    expect_rel(m + "number", p.number, {{1}, {2}, {3}, {4}, {5}, {6}, {7}, {8}, {9}, {10}});
    expect_rel(m + "square", p.square, {{1}, {4}, {9}});
    expect_rel(m + "even_or_square (disjunction)", p.even_or_square, {{1}, {2}, {4}, {6}, {8}, {9}, {10}});
    expect_rel(m + "nested (nested disjunction)", p.nested, {{1}, {2}, {3}, {6}, {9}, {10}});
    expect_rel(m + "odd_nonsquare (double negation)", p.odd_nonsquare, {{3}, {5}, {7}});
    expect_rel(m + "reach1 (recursive)", p.reach1, {{1}, {2}, {3}});
    expect_rel(m + "unreached (negation of recursive)", p.unreached, {{4}, {5}, {6}, {7}, {8}, {9}, {10}});
    expect_rel(m + "unreached2 (not_agg)", p.unreached2, {{4}, {5}, {6}, {7}, {8}, {9}, {10}});

    expect_rel(m + "lowest (min)", p.lowest, {{1}});
    expect_rel(m + "greatest (max)", p.greatest, {{10}});
    expect_rel(m + "total (sum)", p.total, {{55}});
    E2E_CHECK_MSG(as_i64_singles(p.cardinality, "cardinality") == std::vector<int64_t>{10}, m + "cardinality (count)");
    expect_rel(m + "average_x10 (mean)", p.average_x10, {{55}});

    const auto p75 = as_i64_pairs(p.group_p75, "group_p75");
    E2E_CHECK_MSG((p75 == std::vector<std::tuple<int64_t, int64_t>>{{1, 75}, {2, 750}}),
                  m + "group_p75 (percentile 75, empty group produces nothing): got " + show_vec(p75));
    const auto gsum = as_i64_pairs(p.group_sum, "group_sum");
    E2E_CHECK_MSG((gsum == std::vector<std::tuple<int64_t, int64_t>>{{1, 4950}, {2, 49500}, {3, 0}}),
                  m + "group_sum (sum of empty group is 0): got " + show_vec(gsum));
    const auto gcount = as_i64_pairs(p.group_count, "group_count");
    E2E_CHECK_MSG((gcount == std::vector<std::tuple<int64_t, int64_t>>{{1, 99}, {2, 99}, {3, 0}}),
                  m + "group_count (count of empty group is 0): got " + show_vec(gcount));

    expect_rel(m + "doubled (multi-head)", p.doubled, {{2}, {4}, {6}});
    expect_rel(m + "tripled (multi-head)", p.tripled, {{3}, {6}, {9}});
    expect_rel(m + "plus_let (let + if)", p.plus_let, {{1, 2}, {2, 5}, {3, 10}, {4, 17}});
    expect_rel(m + "thirds (?Some)", p.thirds, {{3, 1}, {6, 2}, {9, 3}});
    expect_rel(m + "thirds2 (if let Some)", p.thirds2, {{3, 1}, {6, 2}, {9, 3}});
    expect_rel(m + "pair_sum (?(a, b))", p.pair_sum, {{3}, {5}});
}

template <class PA, class PB>
void compare_agg_neg_disj(const PA& a, const PB& b, const std::string& mode) {
    const std::string m = "agg_neg_disj serial vs " + mode + ": ";
    expect_same_rel(m + "even_or_square", a.even_or_square, b.even_or_square);
    expect_same_rel(m + "nested", a.nested, b.nested);
    expect_same_rel(m + "unreached", a.unreached, b.unreached);
    expect_same_rel(m + "group_p75", a.group_p75, b.group_p75);
    expect_same_rel(m + "group_sum", a.group_sum, b.group_sum);
    expect_same_rel(m + "group_count", a.group_count, b.group_count);
    expect_same_rel(m + "maybe", a.maybe, b.maybe);
    expect_same_rel(m + "pair_rel", a.pair_rel, b.pair_rel);
}

void test_agg_neg_disj() {
    lattix_e2e::agg_neg_disj_serial::LattixProgram serial;
    lattix_e2e::agg_neg_disj_par::LattixProgram par;
    lattix_e2e::agg_neg_disj_covering::LattixProgram covering;
    serial.run();
    par.run();
    covering.run();
    check_agg_neg_disj_program(serial, "serial");
    check_agg_neg_disj_program(par, "par");
    check_agg_neg_disj_program(covering, "covering");
    compare_agg_neg_disj(serial, par, "par");
    compare_agg_neg_disj(serial, covering, "covering");
    std::cout << "[agg_neg_disj] done\n";
}

// ===========================================================================
// 5. macros_and_gen.lattix
// ===========================================================================
using StrPair = std::tuple<std::string, std::string>;

template <class R>
std::vector<StrPair> as_str_pairs(const R& rel, const std::string& name) {
    std::vector<StrPair> out;
    for (const auto& t : tuples(rel, name)) {
        out.emplace_back(std::string(std::get<0>(t)), std::string(std::get<1>(t)));
    }
    std::sort(out.begin(), out.end());
    return out;
}

template <class P>
void check_macros_and_gen_program(const P& p, const std::string& mode) {
    const std::string m = "macros_and_gen[" + mode + "] ";
    expect_rel(m + "edge (include_source! + symmetric rule)", p.edge,
               {{1, 2}, {2, 1}, {2, 3}, {3, 2}, {3, 4}, {4, 3}});
    std::vector<elem_t<decltype(p.path)>> all_pairs;
    for (int32_t a = 1; a <= 4; ++a) {
        for (int32_t b = 1; b <= 4; ++b) {
            all_pairs.emplace_back(a, b);
        }
    }
    expect_rel(m + "path (included TC)", p.path, all_pairs);
    expect_rel(m + "number (for generator)", p.number, {{0}, {1}, {2}, {10}, {11}, {12}});
    expect_rel(m + "pair_gen (for tuple pattern)", p.pair_gen, {{1, 10}, {2, 20}, {3, 30}});
    expect_rel(m + "grid (nested generators + if)", p.grid, {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}});

    const std::vector<StrPair> can = {
        {"C", "X86"}, {"Python", "C"}, {"Python", "X86"}, {"Rust", "WASM"}, {"Rust", "X86"},
    };
    expect_vec_eq(m + "can_compile_to (macro with negation)", as_str_pairs(p.can_compile_to, "can_compile_to"), can);
    expect_vec_eq(m + "compiles_in_two_steps (hygienic macro-local binding)",
                  as_str_pairs(p.compiles_in_two_steps, "compiles_in_two_steps"),
                  std::vector<StrPair>{{"Python", "X86"}});

    expect_rel(m + "bar (macro with disjunction)", p.bar, {{1, 2}, {11, 12}});
    expect_rel(m + "quax (macro after bound var)", p.quax, {{2}, {12}});

    std::vector<elem_t<decltype(p.dir_edge)>> de{{100, 200}};
    std::vector<elem_t<decltype(p.dir_edge_rev)>> der{{200, 100}};
    for (int32_t x = 0; x < 10; ++x) {
        de.emplace_back(x, x + 1);
        der.emplace_back(x + 1, x);
    }
    expect_rel(m + "dir_edge (macro in head)", p.dir_edge, de);
    expect_rel(m + "dir_edge_rev (macro in head)", p.dir_edge_rev, der);
    expect_rel(m + "chain4 (macro calling macro with let)", p.chain4, {{0, 1}});
}

void test_macros_and_gen() {
    lattix_e2e::macros_and_gen_serial::LattixProgram serial;
    lattix_e2e::macros_and_gen_par::LattixProgram par;
    serial.run();
    par.run();
    check_macros_and_gen_program(serial, "serial");
    check_macros_and_gen_program(par, "par");
    expect_same_rel("macros_and_gen serial vs par: can_compile_to", serial.can_compile_to, par.can_compile_to);
    expect_same_rel("macros_and_gen serial vs par: path", serial.path, par.path);
    std::cout << "[macros_and_gen] done\n";
}

// ===========================================================================
// 6. parallel_stress.lattix
// ===========================================================================
template <class P>
void check_parallel_stress_program(const P& p, const std::string& mode) {
    const std::string m = "parallel_stress[" + mode + "] ";
    const auto edges = tuples(p.edge, m + "edge");
    const auto expected = oracle_tc(edges);
    const auto reach = tuples(p.reach, m + "reach");
    expect_vec_eq(m + "reach == oracle", reach, expected);

    // reach_count: every node appears (count of an empty group is 0).
    std::map<uint32_t, std::size_t> cnt;
    for (uint32_t x = 0; x < 300; ++x) {
        cnt[x] = 0;
    }
    for (const auto& t : expected) {
        ++cnt[std::get<0>(t)];
    }
    std::vector<std::tuple<int64_t, int64_t>> expected_counts;
    for (const auto& [x, c] : cnt) {
        expected_counts.emplace_back(x, static_cast<int64_t>(c));
    }
    expect_vec_eq(m + "reach_count (count aggregation)", as_i64_pairs(p.reach_count, "reach_count"),
                  expected_counts);

    // maxlab: max label over all nodes that reach y, plus y itself.
    std::vector<uint32_t> best(300);
    for (uint32_t x = 0; x < 300; ++x) {
        best[x] = (x * 37u) % 1009u;
    }
    for (const auto& [x, y] : expected) {
        best[y] = std::max(best[y], (x * 37u) % 1009u);
    }
    std::vector<U32Pair> expected_lab;
    for (uint32_t y = 0; y < 300; ++y) {
        expected_lab.emplace_back(y, best[y]);
    }
    expect_vec_eq(m + "maxlab (max lattice fixpoint)", tuples(p.maxlab, "maxlab"), expected_lab);

    // hops: BFS distances from the roots.
    std::map<uint32_t, std::vector<uint32_t>> succ;
    for (const auto& [x, y] : edges) {
        succ[x].push_back(y);
    }
    std::vector<U32Triple> expected_hops;
    for (uint32_t r : {0u, 150u, 299u}) {
        std::map<uint32_t, uint32_t> dist{{r, 0}};
        std::vector<uint32_t> frontier{r};
        while (!frontier.empty()) {
            std::vector<uint32_t> next;
            for (uint32_t n : frontier) {
                for (uint32_t s : succ[n]) {
                    if (!dist.count(s)) {
                        dist[s] = dist[n] + 1;
                        next.push_back(s);
                    }
                }
            }
            frontier = std::move(next);
        }
        for (const auto& [n, d] : dist) {
            expected_hops.emplace_back(r, n, d);
        }
    }
    std::sort(expected_hops.begin(), expected_hops.end());
    expect_vec_eq(m + "hops (Dual<u32> lattice BFS)", tuples(p.hops_plain, "hops_plain"), expected_hops);
}

void test_parallel_stress() {
    lattix_e2e::parallel_stress_serial::LattixProgram serial;
    lattix_e2e::parallel_stress_par::LattixProgram par;
    const double t_serial = time_ms([&] { serial.run(); });
    const double t_par = time_ms([&] { par.run(); });
    check_parallel_stress_program(serial, "serial");
    check_parallel_stress_program(par, "par");
    expect_same_rel("parallel_stress serial vs par: reach", serial.reach, par.reach);
    expect_same_rel("parallel_stress serial vs par: reach_count", serial.reach_count, par.reach_count);
    expect_same_rel("parallel_stress serial vs par: maxlab", serial.maxlab, par.maxlab);
    expect_same_rel("parallel_stress serial vs par: hops_plain", serial.hops_plain, par.hops_plain);
    std::printf("[parallel_stress] serial %.2f ms, par %.2f ms\n", t_serial, t_par);

    // Summaries.
    const std::string sizes = sizes_summary(serial);
    const std::string times = times_summary(serial);
    E2E_CHECK_MSG(sizes.find("reach") != std::string::npos, "relation_sizes_summary mentions 'reach'");
    E2E_CHECK_MSG(sizes.find(std::to_string(tuples(serial.reach, "reach").size())) != std::string::npos,
                  "relation_sizes_summary contains the size of 'reach'");
    E2E_CHECK_MSG(!times.empty(), "scc_times_summary is non-empty");
    E2E_CHECK_MSG(!sizes_summary(par).empty() && !times_summary(par).empty(), "par summaries are non-empty");
    std::cout << "---- relation_sizes_summary (serial) ----\n" << sizes << "\n";
    std::cout << "---- scc_times_summary (serial) ----\n" << times << "\n";

    // run_timeout: an ample budget completes and matches run().
    {
        lattix_e2e::parallel_stress_serial::LattixProgram full;
        const bool done = full.run_timeout(std::chrono::hours(1));
        E2E_CHECK_MSG(done, "run_timeout(1h) completes");
        expect_same_rel("run_timeout(1h) reach == run() reach", serial.reach, full.reach);
    }
    // run_timeout: a zero budget stops early and only ever derives sound facts.
    {
        lattix_e2e::parallel_stress_serial::LattixProgram cut;
        const bool done = cut.run_timeout(std::chrono::nanoseconds(0));
        E2E_CHECK_MSG(!done, "run_timeout(0ns) reports an incomplete run");
        const auto partial = tuples(cut.reach, "reach(partial)");
        const auto full = tuples(serial.reach, "reach");
        E2E_CHECK_MSG(is_subset(partial, full), "run_timeout(0ns) partial reach is a subset of the fixpoint");
        E2E_CHECK_MSG(partial.size() < full.size(), "run_timeout(0ns) stops before the fixpoint");
    }
    {
        lattix_e2e::parallel_stress_par::LattixProgram cut;
        const bool done = cut.run_timeout(std::chrono::nanoseconds(0));
        E2E_CHECK_MSG(!done, "par run_timeout(0ns) reports an incomplete run");
        E2E_CHECK_MSG(is_subset(tuples(cut.reach, "reach(par partial)"), tuples(serial.reach, "reach")),
                      "par run_timeout(0ns) partial reach is a subset of the fixpoint");
    }
    std::cout << "[parallel_stress] done\n";
}

// ===========================================================================
// 7. cyclic_wcoj.lattix
// ===========================================================================
using U32Quad = std::tuple<uint32_t, uint32_t, uint32_t, uint32_t>;

template <class P>
void check_cyclic_wcoj_program(const P& p, const std::string& mode) {
    const std::string m = "cyclic_wcoj[" + mode + "] ";
    const auto r = tuples(p.r_hash, m + "r_hash");
    const auto s = tuples(p.s_hash, m + "s_hash");
    const auto t = tuples(p.t_hash, m + "t_hash");
    const auto e = tuples(p.e_hash, m + "e_hash");
    std::set<U32Pair> sset(s.begin(), s.end());
    std::set<U32Pair> tset(t.begin(), t.end());
    std::set<U32Pair> eset(e.begin(), e.end());

    // Expected input sizes straight from the generator predicates.
    std::size_t nr = 0, ns = 0, nt = 0, ne = 0;
    for (uint32_t x = 0; x < 60; ++x) {
        for (uint32_t y = 0; y < 60; ++y) {
            nr += (x * 31u + y * 17u) % 7u == 0u;
            ns += (x * 13u + y * 29u) % 6u == 1u;
            nt += (x * 7u + y * 11u) % 5u == 2u;
            if (x < 40 && y < 40 && x < y) {
                ne += (x * 5u + y * 3u) % 4u != 1u;
            }
        }
    }
    E2E_CHECK_MSG(r.size() == nr && s.size() == ns && t.size() == nt && e.size() == ne,
                  m + "generated input sizes");

    std::vector<U32Triple> tri;
    for (const auto& [x, y] : r) {
        for (uint32_t z = 0; z < 60; ++z) {
            if (sset.count({y, z}) && tset.count({z, x})) {
                tri.emplace_back(x, y, z);
            }
        }
    }
    std::sort(tri.begin(), tri.end());
    E2E_CHECK_MSG(!tri.empty(), m + "workload has triangles");
    expect_vec_eq(m + "triangle (btree_rel) == oracle", tuples(p.triangle, "triangle"), tri);
    expect_vec_eq(m + "triangle_hash (nested loop) == oracle", tuples(p.triangle_hash, "triangle_hash"), tri);

    std::vector<U32Quad> cliques;
    for (const auto& [a, b] : e) {
        for (uint32_t c = b + 1; c < 40; ++c) {
            if (!eset.count({a, c}) || !eset.count({b, c})) {
                continue;
            }
            for (uint32_t d = c + 1; d < 40; ++d) {
                if (eset.count({a, d}) && eset.count({b, d}) && eset.count({c, d})) {
                    cliques.emplace_back(a, b, c, d);
                }
            }
        }
    }
    std::sort(cliques.begin(), cliques.end());
    E2E_CHECK_MSG(!cliques.empty(), m + "workload has 4-cliques");
    expect_vec_eq(m + "clique4 (btree_rel) == oracle", tuples(p.clique4, "clique4"), cliques);
    expect_vec_eq(m + "clique4_hash (nested loop) == oracle", tuples(p.clique4_hash, "clique4_hash"), cliques);

    const auto tc = as_i64_singles(p.triangle_count, "triangle_count");
    E2E_CHECK_MSG(tc == std::vector<int64_t>{static_cast<int64_t>(tri.size())}, m + "triangle_count");
}

template <class PA, class PB>
void compare_cyclic(const PA& a, const PB& b, const std::string& mode) {
    const std::string m = "cyclic_wcoj serial vs " + mode + ": ";
    expect_same_rel(m + "triangle", a.triangle, b.triangle);
    expect_same_rel(m + "clique4", a.clique4, b.clique4);
    expect_same_rel(m + "triangle_hash", a.triangle_hash, b.triangle_hash);
}

void test_cyclic_wcoj() {
    lattix_e2e::cyclic_wcoj_serial::LattixProgram serial;
    lattix_e2e::cyclic_wcoj_par::LattixProgram par;
    lattix_e2e::cyclic_wcoj_covering::LattixProgram covering;
    lattix_e2e::cyclic_wcoj_wcoj::LattixProgram wcoj;
    lattix_e2e::cyclic_wcoj_wcoj_par::LattixProgram wcoj_par;
    serial.run();
    par.run();
    covering.run();
    wcoj.run();
    wcoj_par.run();
    check_cyclic_wcoj_program(serial, "serial");
    check_cyclic_wcoj_program(par, "par");
    check_cyclic_wcoj_program(covering, "covering");
    check_cyclic_wcoj_program(wcoj, "wcoj");
    check_cyclic_wcoj_program(wcoj_par, "wcoj_par");
    compare_cyclic(serial, par, "par");
    compare_cyclic(serial, covering, "covering");
    compare_cyclic(serial, wcoj, "wcoj");
    compare_cyclic(serial, wcoj_par, "wcoj+par");
    std::cout << "[cyclic_wcoj] triangles=" << tuples(serial.triangle, "triangle").size()
              << " 4-cliques=" << tuples(serial.clique4, "clique4").size() << " done\n";
}

// ===========================================================================
// 8. magic_query.lattix
// ===========================================================================
template <class P>
std::optional<std::size_t> ancestor_size(const P& p) {
    if constexpr (requires { p.ancestor; }) {
        return raw_tuples(p.ancestor).size();
    } else {
        return std::nullopt;
    }
}

// Parses the "total_tuples: N" line of relation_sizes_summary().
std::optional<std::size_t> total_tuples(const std::string& summary) {
    const std::string key = "total_tuples:";
    const auto pos = summary.find(key);
    if (pos == std::string::npos) {
        return std::nullopt;
    }
    std::istringstream is(summary.substr(pos + key.size()));
    std::size_t n = 0;
    if (!(is >> n)) {
        return std::nullopt;
    }
    return n;
}

template <class P>
void check_magic_program(const P& p, const std::string& mode) {
    const std::string m = "magic_query[" + mode + "] ";
    std::vector<elem_t<decltype(p.target)>> desc;
    for (uint32_t y = 6; y <= 1023; ++y) {
        uint32_t a = y;
        while (a > 5) {
            a /= 2;
        }
        if (a == 5) {
            desc.emplace_back(y);
        }
    }
    E2E_CHECK_MSG(desc.size() == 254, m + "oracle: 254 descendants of 5");
    expect_rel(m + "target (descendants of 5)", p.target, desc);
    expect_rel(m + "anc_of_700", p.anc_of_700, {{350u}, {175u}, {87u}, {43u}, {21u}, {10u}, {5u}, {2u}, {1u}});
}

void test_magic_query() {
    lattix_e2e::magic_query_serial::LattixProgram serial;
    lattix_e2e::magic_query_par::LattixProgram par;
    lattix_e2e::magic_query_magic::LattixProgram magic;
    lattix_e2e::magic_query_magic_par::LattixProgram magic_par;
    lattix_e2e::magic_query_all::LattixProgram all;
    const double t_serial = time_ms([&] { serial.run(); });
    par.run();
    const double t_magic = time_ms([&] { magic.run(); });
    magic_par.run();
    all.run();
    check_magic_program(serial, "serial");
    check_magic_program(par, "par");
    check_magic_program(magic, "magic");
    check_magic_program(magic_par, "magic_par");
    check_magic_program(all, "magic+covering+wcoj");
    expect_same_rel("magic_query serial vs magic: target", serial.target, magic.target);
    expect_same_rel("magic_query serial vs magic: anc_of_700", serial.anc_of_700, magic.anc_of_700);
    expect_same_rel("magic_query serial vs magic_par: target", serial.target, magic_par.target);
    expect_same_rel("magic_query serial vs all: anc_of_700", serial.anc_of_700, all.anc_of_700);

    const auto full = ancestor_size(serial);
    E2E_CHECK_MSG(full && *full == 8194, "serial ancestor is fully materialised (8194 tuples)");
    const auto pruned = ancestor_size(magic);
    if (pruned) {
        E2E_CHECK_MSG(*pruned < 8194, "Magic Sets prunes the ancestor relation");
    }
    // Demand pruning over the whole program (including magic_* demand relations).
    const auto serial_total = total_tuples(sizes_summary(serial));
    const auto magic_total = total_tuples(sizes_summary(magic));
    E2E_CHECK_MSG(serial_total && magic_total, "relation_sizes_summary reports total_tuples");
    if (serial_total && magic_total) {
        E2E_CHECK_MSG(*magic_total * 4 < *serial_total, "Magic Sets derives < 25% of the serial tuples");
        std::printf("[magic_query] total tuples: serial=%zu magic=%zu (%.1f%%); ancestor: serial=%zu magic=%zu; "
                    "run(): serial %.3f ms, magic %.3f ms\n",
                    *serial_total, *magic_total,
                    100.0 * static_cast<double>(*magic_total) / static_cast<double>(*serial_total), full.value_or(0),
                    pruned.value_or(0), t_serial, t_magic);
    }
    std::cout << "---- relation_sizes_summary (magic) ----\n" << sizes_summary(magic) << "\n";
    std::cout << "[magic_query] done\n";
}

} // namespace

int main() {
    test_tc();
    test_shortest_path();
    test_steensgaard();
    test_agg_neg_disj();
    test_macros_and_gen();
    test_parallel_stress();
    test_cyclic_wcoj();
    test_magic_query();

    std::printf("\nlattix.e2e: %d checks, %d failures\n", g_checks, g_failures);
    return g_failures == 0 ? 0 : 1;
}
