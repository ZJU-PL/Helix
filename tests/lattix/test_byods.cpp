#include "lattix/byods/btree_rel.hpp"
#include "lattix/byods/ds_concepts.hpp"
#include "lattix/byods/eqrel.hpp"
#include "lattix/byods/trrel.hpp"
#include "lattix/byods/trrel_roaring.hpp"
#include "lattix/byods/trrel_uf.hpp"
#include "lattix/byods/union_find.hpp"
#include "lattix/core/thread_pool.hpp"

#include <algorithm>
#include <atomic>
#include <cassert>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <map>
#include <random>
#include <set>
#include <string>
#include <thread>
#include <tuple>
#include <utility>
#include <vector>

using namespace lattix::byods;

namespace {

std::atomic<std::size_t> g_assertions{0};

#define CHECK(cond)                                                                         \
    do {                                                                                    \
        g_assertions.fetch_add(1, std::memory_order_relaxed);                               \
        if (!(cond)) {                                                                      \
            std::cerr << "CHECK FAILED at " << __FILE__ << ":" << __LINE__ << ": " #cond    \
                      << "\n";                                                              \
            std::abort();                                                                   \
        }                                                                                   \
    } while (0)

// ===========================================================================
// 1. Compile-time C++20 Concept Verification
// ===========================================================================
using BinInt = std::tuple<int, int>;
using BinU32 = std::tuple<uint32_t, uint32_t>;
using TerInt = std::tuple<int, int, int>;
using TerU32 = std::tuple<uint32_t, uint32_t, uint32_t>;

static_assert(ByodsProvider<default_ds<BinInt, false>, BinInt>);
static_assert(ByodsProvider<default_ds<BinInt, true, index_cols<0>, index_cols<1>>, BinInt>);
static_assert(ByodsProvider<eqrel<BinInt, false>, BinInt>);
static_assert(ByodsProvider<eqrel<BinInt, true>, BinInt>);
static_assert(ByodsProvider<ceqrel<BinInt, true>, BinInt>);
static_assert(ByodsProvider<eqrel<TerInt, false>, TerInt>);
static_assert(ByodsProvider<eqrel_ternary<TerInt, false, with_reverse>, TerInt>);
static_assert(ByodsProvider<eqrel_ternary<TerInt, false, no_reverse>, TerInt>);
static_assert(ByodsProvider<trrel<BinInt, false>, BinInt>);
static_assert(ByodsProvider<trrel<BinInt, false, reflexive>, BinInt>);
static_assert(ByodsProvider<trrel<BinInt, false, anti_reflexive>, BinInt>);
static_assert(ByodsProvider<trrel<TerInt, false>, TerInt>);
static_assert(ByodsProvider<trrel_ternary<TerInt, false, no_reverse>, TerInt>);
static_assert(ByodsProvider<trrel_uf<BinInt, false>, BinInt>);
static_assert(ByodsProvider<trrel_uf<TerInt, false>, TerInt>);
static_assert(ByodsProvider<trrel_roaring<BinU32, false>, BinU32>);
static_assert(ByodsProvider<trrel_roaring<BinU32, false, reflexive>, BinU32>);
static_assert(ByodsProvider<trrel_roaring<BinU32, false, anti_reflexive>, BinU32>);
static_assert(ByodsProvider<
              btree_rel<TerU32, false, col_order<0, 1, 2>, col_order<1, 2, 0>>,
              TerU32>);

// Verify binary view concepts across all 4 subsets + reversed full pack.
template <typename Prov, typename Tuple>
consteval bool check_binary_view_concepts() {
    using Rel = typename Prov::RelType;
    return ByodsIndexView<decltype(std::declval<const Rel&>().template total_view<>()), Tuple> &&
           ByodsIndexView<decltype(std::declval<const Rel&>().template total_view<0>()), Tuple, 0> &&
           ByodsIndexView<decltype(std::declval<const Rel&>().template total_view<1>()), Tuple, 1> &&
           ByodsIndexView<decltype(std::declval<const Rel&>().template total_view<0, 1>()), Tuple, 0, 1> &&
           ByodsIndexView<decltype(std::declval<const Rel&>().template total_view<1, 0>()), Tuple, 1, 0> &&
           ByodsIndexView<decltype(std::declval<const Rel&>().template combined_view<0>()), Tuple, 0> &&
           ByodsIndexView<decltype(std::declval<const Rel&>().template combined_view<1>()), Tuple, 1> &&
           ByodsIndexView<decltype(std::declval<const Rel&>().template combined_view<0, 1>()), Tuple, 0, 1>;
}

static_assert(check_binary_view_concepts<default_ds<BinInt, false, index_cols<0>, index_cols<1>>, BinInt>());
static_assert(check_binary_view_concepts<eqrel<BinInt, false>, BinInt>());
static_assert(check_binary_view_concepts<ceqrel<BinInt, true>, BinInt>());
static_assert(check_binary_view_concepts<trrel<BinInt, false>, BinInt>());
static_assert(check_binary_view_concepts<trrel_uf<BinInt, false>, BinInt>());
static_assert(check_binary_view_concepts<trrel_roaring<BinU32, false>, BinU32>());
static_assert(check_binary_view_concepts<
              btree_rel<BinInt, false, col_order<0, 1>, col_order<1, 0>>, BinInt>());

// Verify ternary view concepts across all 8 subsets.
template <typename Prov, typename Tuple>
consteval bool check_ternary_view_concepts() {
    using Rel = typename Prov::RelType;
    return ByodsIndexView<decltype(std::declval<const Rel&>().template total_view<>()), Tuple> &&
           ByodsIndexView<decltype(std::declval<const Rel&>().template total_view<0>()), Tuple, 0> &&
           ByodsIndexView<decltype(std::declval<const Rel&>().template total_view<1>()), Tuple, 1> &&
           ByodsIndexView<decltype(std::declval<const Rel&>().template total_view<2>()), Tuple, 2> &&
           ByodsIndexView<decltype(std::declval<const Rel&>().template total_view<0, 1>()), Tuple, 0, 1> &&
           ByodsIndexView<decltype(std::declval<const Rel&>().template total_view<0, 2>()), Tuple, 0, 2> &&
           ByodsIndexView<decltype(std::declval<const Rel&>().template total_view<1, 2>()), Tuple, 1, 2> &&
           ByodsIndexView<decltype(std::declval<const Rel&>().template total_view<0, 1, 2>()), Tuple, 0, 1, 2>;
}

static_assert(check_ternary_view_concepts<eqrel_ternary<TerInt, false>, TerInt>());
static_assert(check_ternary_view_concepts<trrel_ternary<TerInt, false>, TerInt>());
static_assert(check_ternary_view_concepts<trrel_uf<TerInt, false>, TerInt>());
static_assert(check_ternary_view_concepts<
              btree_rel<TerInt, false, col_order<0, 1, 2>, col_order<1, 2, 0>, col_order<2, 0, 1>>,
              TerInt>());

// Verify WCOJ cursor concepts.
using WcojBTree = btree_rel<BinU32, false, col_order<0, 1>, col_order<1, 0>>::RelType;
static_assert(WcojTrieCursor<decltype(std::declval<const WcojBTree&>().trie_cursor<RelVersion::Total, 0>()), uint32_t>);
static_assert(WcojTrieCursor<decltype(std::declval<const WcojBTree&>().trie_cursor<RelVersion::Delta, 0, 1>(std::tuple<uint32_t>{0})), uint32_t>);
static_assert(WcojTrieCursor<decltype(std::declval<const WcojBTree&>().trie_cursor<RelVersion::Combined, 1, 0>(std::tuple<uint32_t>{0})), uint32_t>);
static_assert(::lattix::LeapfrogCursor<decltype(std::declval<const WcojBTree&>().trie_cursor<RelVersion::Combined, 0>())>);

// ===========================================================================
// 2. Brute-Force Naive Closure Oracles
// ===========================================================================
template <typename T>
std::set<std::tuple<T, T>> naive_eqrel_binary(const std::vector<std::tuple<T, T>>& raw) {
    std::set<std::tuple<T, T>> rel;
    for (const auto& [x, y] : raw) {
        rel.emplace(x, x);
        rel.emplace(y, y);
        rel.emplace(x, y);
        rel.emplace(y, x);
    }
    bool changed = true;
    while (changed) {
        changed = false;
        std::vector<std::tuple<T, T>> add;
        for (const auto& [a, b] : rel) {
            for (const auto& [c, d] : rel) {
                if (b == c && !rel.count({a, d})) {
                    add.emplace_back(a, d);
                }
            }
        }
        for (const auto& t : add) {
            if (rel.insert(t).second) changed = true;
        }
    }
    return rel;
}

template <typename T0, typename T1>
std::set<std::tuple<T0, T1, T1>> naive_eqrel_ternary(
    const std::vector<std::tuple<T0, T1, T1>>& raw) {
    std::map<T0, std::vector<std::tuple<T1, T1>>> by_k;
    for (const auto& [k, x, y] : raw) {
        by_k[k].emplace_back(x, y);
    }
    std::set<std::tuple<T0, T1, T1>> out;
    for (const auto& [k, edges] : by_k) {
        auto closed = naive_eqrel_binary(edges);
        for (const auto& [x, y] : closed) {
            out.emplace(k, x, y);
        }
    }
    return out;
}

template <typename T>
std::set<std::tuple<T, T>> naive_tc_binary(const std::vector<std::tuple<T, T>>& raw, TcMode mode) {
    std::set<std::tuple<T, T>> rel;
    for (const auto& [x, y] : raw) {
        if (mode == TcMode::AntiReflexive) {
            if (!(x == y)) rel.emplace(x, y);
        } else if (mode == TcMode::Reflexive) {
            rel.emplace(x, x);
            rel.emplace(y, y);
            rel.emplace(x, y);
        } else {
            rel.emplace(x, y);
        }
    }
    bool changed = true;
    while (changed) {
        changed = false;
        std::vector<std::tuple<T, T>> add;
        for (const auto& [a, b] : rel) {
            for (const auto& [c, d] : rel) {
                if (b == c) {
                    if (mode == TcMode::AntiReflexive && a == d) continue;
                    if (!rel.count({a, d})) add.emplace_back(a, d);
                }
            }
        }
        for (const auto& t : add) {
            if (rel.insert(t).second) changed = true;
        }
    }
    return rel;
}

template <typename T0, typename T1>
std::set<std::tuple<T0, T1, T1>> naive_tc_ternary(
    const std::vector<std::tuple<T0, T1, T1>>& raw, TcMode mode) {
    std::map<T0, std::vector<std::tuple<T1, T1>>> by_k;
    for (const auto& [k, x, y] : raw) {
        by_k[k].emplace_back(x, y);
    }
    std::set<std::tuple<T0, T1, T1>> out;
    for (const auto& [k, edges] : by_k) {
        auto closed = naive_tc_binary(edges, mode);
        for (const auto& [x, y] : closed) {
            out.emplace(k, x, y);
        }
    }
    return out;
}

template <typename Tuple>
std::set<Tuple> set_diff(const std::set<Tuple>& big, const std::set<Tuple>& small) {
    std::set<Tuple> out;
    for (const auto& t : big) {
        if (!small.count(t)) out.insert(t);
    }
    return out;
}

// ===========================================================================
// 3. Exhaustive View Verifiers (ALL index subsets, ALL versions, ZERO dupes)
// ===========================================================================
template <typename Tuple, std::size_t... Cols, typename View>
void verify_single_view(const View& view,
                        const std::set<Tuple>& expected,
                        const std::vector<detail::key_tuple_t<Tuple, Cols...>>& probe_keys) {
    using KeyT = detail::key_tuple_t<Tuple, Cols...>;
    using ValT = detail::val_tuple_t<Tuple, Cols...>;

    CHECK(view.empty() == expected.empty());

    // 1. for_each_tuple: exact set equality & zero duplicates.
    std::vector<Tuple> via_tuple;
    view.for_each_tuple([&](const Tuple& t) { via_tuple.push_back(t); });
    std::set<Tuple> via_tuple_set(via_tuple.begin(), via_tuple.end());
    CHECK(via_tuple.size() == via_tuple_set.size());
    CHECK(via_tuple_set == expected);

    // 2. for_each_all: exact set equality & zero duplicates.
    std::vector<Tuple> via_all;
    view.for_each_all([&](const KeyT& k, const ValT& v) {
        via_all.push_back(detail::assemble_tuple<Tuple, Cols...>(k, v));
    });
    std::set<Tuple> via_all_set(via_all.begin(), via_all.end());
    CHECK(via_all.size() == via_all_set.size());
    CHECK(via_all_set == expected);

    // 3. iter_all() range: exact set equality & zero duplicates.
    std::vector<Tuple> via_iter_all;
    for (const auto& [k, v] : view.iter_all()) {
        via_iter_all.push_back(detail::assemble_tuple<Tuple, Cols...>(k, v));
    }
    std::set<Tuple> via_iter_all_set(via_iter_all.begin(), via_iter_all.end());
    CHECK(via_iter_all.size() == via_iter_all_set.size());
    CHECK(via_iter_all_set == expected);

    // 4. Pre-group expected values by key ONCE, then verify all probe keys.
    std::map<KeyT, std::set<ValT>> exp_by_key;
    for (const auto& t : expected) {
        exp_by_key[detail::project_key<Cols...>(t)].insert(detail::project_val<Cols...>(t));
    }
    const std::set<ValT> empty_vals;
    for (const auto& key : probe_keys) {
        auto it = exp_by_key.find(key);
        const std::set<ValT>& exp_vals = (it != exp_by_key.end()) ? it->second : empty_vals;
        CHECK(view.contains(key) == !exp_vals.empty());

        std::vector<ValT> got_fe;
        view.for_each(key, [&](const ValT& v) { got_fe.push_back(v); });
        std::set<ValT> got_fe_set(got_fe.begin(), got_fe.end());
        CHECK(got_fe.size() == got_fe_set.size());
        CHECK(got_fe_set == exp_vals);

        std::vector<ValT> got_range;
        auto rng = view.get(key);
        CHECK(rng.empty() == exp_vals.empty());
        for (const auto& v : rng) {
            got_range.push_back(v);
        }
        std::set<ValT> got_range_set(got_range.begin(), got_range.end());
        CHECK(got_range.size() == got_range_set.size());
        CHECK(got_range_set == exp_vals);
    }
}

template <typename Rel, typename T>
void verify_binary_views(const Rel& rel,
                         const std::set<std::tuple<T, T>>& exp_total,
                         const std::set<std::tuple<T, T>>& exp_delta,
                         const std::vector<T>& domain) {
    using Tup = std::tuple<T, T>;

    std::set<Tup> exp_combined = exp_total;
    for (const auto& t : exp_delta) {
        CHECK(!exp_total.count(t));  // Strict disjointness!
        exp_combined.insert(t);
    }

    CHECK(rel.len() == exp_combined.size());
    CHECK(rel.size() == exp_combined.size());
    CHECK(rel.empty() == exp_combined.empty());
    CHECK(rel.delta_empty() == exp_delta.empty());

    auto vec = rel.to_vec();
    std::set<Tup> vec_set(vec.begin(), vec.end());
    CHECK(vec.size() == vec_set.size());
    CHECK(vec_set == exp_combined);

    // Build probe key lists.
    std::vector<std::tuple<>> k_empty{std::tuple<>{}};
    std::vector<std::tuple<T>> k_single;
    for (const auto& v : domain) k_single.emplace_back(v);
    std::vector<std::tuple<T, T>> k_pair;
    for (const auto& a : domain) {
        for (const auto& b : domain) {
            k_pair.emplace_back(a, b);
            CHECK(rel.contains(Tup{a, b}) == (exp_combined.count(Tup{a, b}) != 0));
        }
    }

    auto check_ver = [&](auto ver_tag, const std::set<Tup>& exp) {
        constexpr RelVersion V = decltype(ver_tag)::value;
        verify_single_view<Tup>(rel.template view<V>(), exp, k_empty);
        verify_single_view<Tup, 0>(rel.template view<V, 0>(), exp, k_single);
        verify_single_view<Tup, 1>(rel.template view<V, 1>(), exp, k_single);
        verify_single_view<Tup, 0, 1>(rel.template view<V, 0, 1>(), exp, k_pair);
        verify_single_view<Tup, 1, 0>(rel.template view<V, 1, 0>(), exp, k_pair);
    };

    check_ver(std::integral_constant<RelVersion, RelVersion::Total>{}, exp_total);
    check_ver(std::integral_constant<RelVersion, RelVersion::Delta>{}, exp_delta);
    check_ver(std::integral_constant<RelVersion, RelVersion::Combined>{}, exp_combined);
}

template <typename Rel, typename T0, typename T1>
void verify_ternary_views(const Rel& rel,
                          const std::set<std::tuple<T0, T1, T1>>& exp_total,
                          const std::set<std::tuple<T0, T1, T1>>& exp_delta,
                          const std::vector<T0>& dom0,
                          const std::vector<T1>& dom1) {
    using Tup = std::tuple<T0, T1, T1>;

    std::set<Tup> exp_combined = exp_total;
    for (const auto& t : exp_delta) {
        CHECK(!exp_total.count(t));
        exp_combined.insert(t);
    }

    CHECK(rel.len() == exp_combined.size());
    CHECK(rel.empty() == exp_combined.empty());
    CHECK(rel.delta_empty() == exp_delta.empty());

    auto vec = rel.to_vec();
    std::set<Tup> vec_set(vec.begin(), vec.end());
    CHECK(vec.size() == vec_set.size());
    CHECK(vec_set == exp_combined);

    std::vector<std::tuple<>> k_none{std::tuple<>{}};
    std::vector<std::tuple<T0>> k0;
    for (const auto& a : dom0) k0.emplace_back(a);
    std::vector<std::tuple<T1>> k1;
    for (const auto& b : dom1) k1.emplace_back(b);

    std::vector<std::tuple<T0, T1>> k01;
    std::vector<std::tuple<T1, T0>> k10;
    for (const auto& a : dom0) {
        for (const auto& b : dom1) {
            k01.emplace_back(a, b);
            k10.emplace_back(b, a);
        }
    }
    std::vector<std::tuple<T1, T1>> k12;
    for (const auto& b : dom1) {
        for (const auto& c : dom1) {
            k12.emplace_back(b, c);
        }
    }
    std::vector<std::tuple<T0, T1, T1>> k012;
    std::vector<std::tuple<T1, T1, T0>> k210;
    for (const auto& a : dom0) {
        for (const auto& b : dom1) {
            for (const auto& c : dom1) {
                k012.emplace_back(a, b, c);
                k210.emplace_back(c, b, a);
                CHECK(rel.contains(Tup{a, b, c}) == (exp_combined.count(Tup{a, b, c}) != 0));
            }
        }
    }

    auto check_ver = [&](auto ver_tag, const std::set<Tup>& exp) {
        constexpr RelVersion V = decltype(ver_tag)::value;
        verify_single_view<Tup>(rel.template view<V>(), exp, k_none);
        verify_single_view<Tup, 0>(rel.template view<V, 0>(), exp, k0);
        verify_single_view<Tup, 1>(rel.template view<V, 1>(), exp, k1);
        verify_single_view<Tup, 2>(rel.template view<V, 2>(), exp, k1);
        verify_single_view<Tup, 0, 1>(rel.template view<V, 0, 1>(), exp, k01);
        verify_single_view<Tup, 1, 0>(rel.template view<V, 1, 0>(), exp, k10);
        verify_single_view<Tup, 0, 2>(rel.template view<V, 0, 2>(), exp, k01);
        verify_single_view<Tup, 2, 0>(rel.template view<V, 2, 0>(), exp, k10);
        verify_single_view<Tup, 1, 2>(rel.template view<V, 1, 2>(), exp, k12);
        verify_single_view<Tup, 2, 1>(rel.template view<V, 2, 1>(), exp, k12);
        verify_single_view<Tup, 0, 1, 2>(rel.template view<V, 0, 1, 2>(), exp, k012);
        verify_single_view<Tup, 2, 1, 0>(rel.template view<V, 2, 1, 0>(), exp, k210);
    };

    check_ver(std::integral_constant<RelVersion, RelVersion::Total>{}, exp_total);
    check_ver(std::integral_constant<RelVersion, RelVersion::Delta>{}, exp_delta);
    check_ver(std::integral_constant<RelVersion, RelVersion::Combined>{}, exp_combined);
}

// ===========================================================================
// 4. Individual Test Suites
// ===========================================================================

void test_union_find_and_eqrel_core() {
    UnionFind<int> uf;
    CHECK(uf.empty());
    auto [ins1, id1] = uf.add(10);
    CHECK(ins1 && id1 == 0);
    auto [ins2, id2] = uf.add(10);
    CHECK(!ins2 && id2 == id1);

    uf.union_add(1, 2);
    uf.union_add(2, 3);
    uf.union_add(4, 5);
    CHECK(uf.same_set(1, 3));
    CHECK(!uf.same_set(1, 4));
    uf.union_add(3, 5);
    CHECK(uf.same_set(1, 4));

    std::set<int> cls;
    auto rid = uf.find_item(2);
    CHECK(rid.has_value());
    uf.for_each_in_class(*rid, [&](int v) { cls.insert(v); });
    CHECK((cls == std::set<int>{1, 2, 3, 4, 5}));

    // EqRel<std::string> test with combine & representatives
    EqRel<std::string> e1;
    CHECK(e1.add("a", "b"));
    CHECK(e1.add("b", "c"));
    CHECK(!e1.add("a", "c"));
    CHECK(e1.count_exact() == 9);

    EqRel<std::string> e2;
    CHECK(e2.add("c", "d"));
    CHECK(e2.add("x", "x"));
    CHECK(e1.combine(e2));
    CHECK(e1.contains("a", "d"));
    CHECK(e1.contains("x", "x"));
    CHECK(!e1.contains("a", "x"));
    CHECK(e1.count_exact() == 16 + 1);
    CHECK(e1.representative("a") != nullptr);
}

void test_eqrel_binary_oracle() {
    std::mt19937 rng(0xE0123456u);
    const std::vector<int> dom = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11};

    for (int trial = 0; trial < 20; ++trial) {
        eqrel<BinInt, false>::RelType rel;
        std::vector<BinInt> all_raw;
        std::set<BinInt> prev_closed;

        // Optionally seed initial facts before prepare_scc() on even trials.
        if (trial % 2 == 0) {
            int init_n = static_cast<int>(rng() % 5);
            for (int i = 0; i < init_n; ++i) {
                int x = static_cast<int>(rng() % dom.size());
                int y = static_cast<int>(rng() % dom.size());
                rel.emplace(x, y);
                all_raw.emplace_back(x, y);
            }
            rel.update_indices();
            auto init_closed = naive_eqrel_binary(all_raw);
            verify_binary_views(rel, init_closed, {}, dom);

            rel.prepare_scc();
            verify_binary_views(rel, {}, init_closed, dom);
            prev_closed = init_closed;
        }

        int steps = 8;
        for (int step = 0; step < steps; ++step) {
            // Mix empty steps (step == 3) and active steps.
            int batch_sz = (step == 3) ? 0 : static_cast<int>(rng() % 5);
            for (int i = 0; i < batch_sz; ++i) {
                int x = static_cast<int>(rng() % dom.size());
                int y = static_cast<int>(rng() % dom.size());
                rel.insert({x, y});
                all_raw.emplace_back(x, y);
            }
            bool changed = rel.merge_delta();
            auto cur_closed = naive_eqrel_binary(all_raw);
            auto exp_delta = set_diff(cur_closed, prev_closed);
            CHECK(changed == !exp_delta.empty());
            verify_binary_views(rel, prev_closed, exp_delta, dom);
            prev_closed = std::move(cur_closed);
        }

        // One final empty merge reaches fixpoint (delta empty, total has everything).
        CHECK(!rel.merge_delta());
        verify_binary_views(rel, prev_closed, {}, dom);

        rel.clear();
        verify_binary_views(rel, {}, {}, dom);
    }

    // String keys test
    eqrel<std::tuple<std::string, std::string>, false>::RelType srel;
    srel.emplace("alpha", "beta");
    srel.emplace("beta", "gamma");
    CHECK(srel.merge_delta());
    CHECK(srel.contains({"alpha", "gamma"}));
    CHECK(srel.len() == 9);
}

void test_eqrel_ternary_oracle() {
    auto run_for_provider = []<typename Prov>(unsigned seed) {
        std::mt19937 rng(seed);
        const std::vector<int> dom0 = {0, 1, 2, 3};
        const std::vector<int> dom1 = {0, 1, 2, 3, 4, 5, 6};

        for (int trial = 0; trial < 10; ++trial) {
            typename Prov::RelType rel;
            std::vector<TerInt> all_raw;
            std::set<TerInt> prev_closed;

            if (trial % 2 == 0) {
                for (int i = 0; i < 4; ++i) {
                    int k = static_cast<int>(rng() % dom0.size());
                    int x = static_cast<int>(rng() % dom1.size());
                    int y = static_cast<int>(rng() % dom1.size());
                    rel.emplace(k, x, y);
                    all_raw.emplace_back(k, x, y);
                }
                rel.update_indices();
                auto init_closed = naive_eqrel_ternary(all_raw);
                verify_ternary_views(rel, init_closed, {}, dom0, dom1);

                rel.prepare_scc();
                verify_ternary_views(rel, {}, init_closed, dom0, dom1);
                prev_closed = init_closed;
            }

            for (int step = 0; step < 6; ++step) {
                int batch_sz = (step == 2) ? 0 : static_cast<int>(rng() % 5);
                for (int i = 0; i < batch_sz; ++i) {
                    int k = static_cast<int>(rng() % dom0.size());
                    int x = static_cast<int>(rng() % dom1.size());
                    int y = static_cast<int>(rng() % dom1.size());
                    rel.insert({k, x, y});
                    all_raw.emplace_back(k, x, y);
                }
                bool changed = rel.merge_delta();
                auto cur_closed = naive_eqrel_ternary(all_raw);
                auto exp_delta = set_diff(cur_closed, prev_closed);
                CHECK(changed == !exp_delta.empty());
                verify_ternary_views(rel, prev_closed, exp_delta, dom0, dom1);
                prev_closed = std::move(cur_closed);
            }
            CHECK(!rel.merge_delta());
            verify_ternary_views(rel, prev_closed, {}, dom0, dom1);
        }
    };

    run_for_provider.template operator()<eqrel<TerInt, false>>(0x3301u);
    run_for_provider.template operator()<eqrel_ternary<TerInt, false, with_reverse>>(0x3302u);
    run_for_provider.template operator()<eqrel_ternary<TerInt, false, no_reverse>>(0x3303u);
    run_for_provider.template operator()<eqrel_ternary<TerInt, true, with_reverse>>(0x3304u);
}

void test_ceqrel_multithreaded() {
    std::mt19937 rng(0xCE0999u);
    const std::vector<int> dom = [] {
        std::vector<int> d;
        for (int i = 0; i < 16; ++i) d.push_back(i);
        return d;
    }();

    ceqrel<BinInt, true, shards<32>>::RelType rel;
    std::vector<BinInt> all_raw;
    std::set<BinInt> prev_closed;

    constexpr int kThreads = 8;
    for (int step = 0; step < 8; ++step) {
        std::vector<std::vector<BinInt>> per_thread(kThreads);
        for (int t = 0; t < kThreads; ++t) {
            int n = 4 + static_cast<int>(rng() % 5);
            for (int i = 0; i < n; ++i) {
                int x = static_cast<int>(rng() % dom.size());
                int y = static_cast<int>(rng() % dom.size());
                per_thread[t].emplace_back(x, y);
                all_raw.emplace_back(x, y);
            }
        }

        // Concurrent writers + concurrent readers on frozen snapshots!
        std::vector<std::thread> workers;
        workers.reserve(kThreads);
        for (int t = 0; t < kThreads; ++t) {
            workers.emplace_back([&, t]() {
                // Concurrent read-only probes while inserting into shards
                auto cv = rel.combined_view<0>();
                for (int x : dom) {
                    std::size_t cnt = 0;
                    cv.for_each({x}, [&](const std::tuple<int>&) { ++cnt; });
                    CHECK(cnt <= dom.size());
                }
                for (const auto& edge : per_thread[t]) {
                    if (t % 2 == 0) {
                        rel.insert_parallel(static_cast<std::size_t>(t), edge);
                    } else {
                        rel.insert_concurrent(edge);
                    }
                }
            });
        }
        for (auto& w : workers) w.join();

        bool changed = rel.merge_delta();
        auto cur_closed = naive_eqrel_binary(all_raw);
        auto exp_delta = set_diff(cur_closed, prev_closed);
        CHECK(changed == !exp_delta.empty());
        verify_binary_views(rel, prev_closed, exp_delta, dom);
        prev_closed = std::move(cur_closed);
    }

    CHECK(!rel.merge_delta());
    verify_binary_views(rel, prev_closed, {}, dom);
}

void test_trrel_binary_oracle() {
    auto run_mode = []<typename ModeTag>(TcMode expected_mode, unsigned seed) {
        std::mt19937 rng(seed);
        const std::vector<int> dom = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9};

        for (int trial = 0; trial < 15; ++trial) {
            typename trrel<BinInt, false, ModeTag>::RelType rel;
            std::vector<BinInt> all_raw;
            std::set<BinInt> prev_closed;

            if (trial % 2 == 0) {
                for (int i = 0; i < 4; ++i) {
                    int x = static_cast<int>(rng() % dom.size());
                    int y = static_cast<int>(rng() % dom.size());
                    rel.emplace(x, y);
                    all_raw.emplace_back(x, y);
                }
                rel.update_indices();
                auto init_closed = naive_tc_binary(all_raw, expected_mode);
                verify_binary_views(rel, init_closed, {}, dom);

                rel.prepare_scc();
                verify_binary_views(rel, {}, init_closed, dom);
                prev_closed = init_closed;
            }

            for (int step = 0; step < 8; ++step) {
                int batch_sz = (step == 3) ? 0 : static_cast<int>(rng() % 5);
                for (int i = 0; i < batch_sz; ++i) {
                    int x = static_cast<int>(rng() % dom.size());
                    int y = static_cast<int>(rng() % dom.size());
                    rel.insert({x, y});
                    all_raw.emplace_back(x, y);
                }
                bool changed = rel.merge_delta();
                auto cur_closed = naive_tc_binary(all_raw, expected_mode);
                auto exp_delta = set_diff(cur_closed, prev_closed);
                CHECK(changed == !exp_delta.empty());
                verify_binary_views(rel, prev_closed, exp_delta, dom);
                prev_closed = std::move(cur_closed);
            }
            CHECK(!rel.merge_delta());
            verify_binary_views(rel, prev_closed, {}, dom);
        }
    };

    run_mode.template operator()<standard_tc>(TcMode::Standard, 0x7101u);
    run_mode.template operator()<reflexive>(TcMode::Reflexive, 0x7102u);
    run_mode.template operator()<anti_reflexive>(TcMode::AntiReflexive, 0x7103u);
}

void test_trrel_ternary_oracle() {
    auto run_cfg = []<typename Prov>(TcMode expected_mode, unsigned seed) {
        std::mt19937 rng(seed);
        const std::vector<int> dom0 = {0, 1, 2};
        const std::vector<int> dom1 = {0, 1, 2, 3, 4, 5};

        for (int trial = 0; trial < 8; ++trial) {
            typename Prov::RelType rel;
            std::vector<TerInt> all_raw;
            std::set<TerInt> prev_closed;

            if (trial % 2 == 0) {
                for (int i = 0; i < 4; ++i) {
                    int k = static_cast<int>(rng() % dom0.size());
                    int x = static_cast<int>(rng() % dom1.size());
                    int y = static_cast<int>(rng() % dom1.size());
                    rel.emplace(k, x, y);
                    all_raw.emplace_back(k, x, y);
                }
                rel.update_indices();
                auto init_closed = naive_tc_ternary(all_raw, expected_mode);
                verify_ternary_views(rel, init_closed, {}, dom0, dom1);

                rel.prepare_scc();
                verify_ternary_views(rel, {}, init_closed, dom0, dom1);
                prev_closed = init_closed;
            }

            for (int step = 0; step < 6; ++step) {
                int batch_sz = (step == 2) ? 0 : static_cast<int>(rng() % 5);
                for (int i = 0; i < batch_sz; ++i) {
                    int k = static_cast<int>(rng() % dom0.size());
                    int x = static_cast<int>(rng() % dom1.size());
                    int y = static_cast<int>(rng() % dom1.size());
                    rel.insert({k, x, y});
                    all_raw.emplace_back(k, x, y);
                }
                bool changed = rel.merge_delta();
                auto cur_closed = naive_tc_ternary(all_raw, expected_mode);
                auto exp_delta = set_diff(cur_closed, prev_closed);
                CHECK(changed == !exp_delta.empty());
                verify_ternary_views(rel, prev_closed, exp_delta, dom0, dom1);
                prev_closed = std::move(cur_closed);
            }
            CHECK(!rel.merge_delta());
            verify_ternary_views(rel, prev_closed, {}, dom0, dom1);
        }
    };

    run_cfg.template operator()<trrel<TerInt, false>>(TcMode::Standard, 0x7201u);
    run_cfg.template operator()<trrel_ternary<TerInt, false, reflexive, with_reverse>>(
        TcMode::Reflexive, 0x7202u);
    run_cfg.template operator()<trrel_ternary<TerInt, false, anti_reflexive, no_reverse>>(
        TcMode::AntiReflexive, 0x7203u);
    run_cfg.template operator()<trrel_ternary<TerInt, false, standard_tc, with_reverse1>>(
        TcMode::Standard, 0x7204u);
    run_cfg.template operator()<trrel_ternary<TerInt, false, standard_tc, with_reverse2>>(
        TcMode::Standard, 0x7205u);
}

void test_trrel_uf_binary_and_ternary_oracle() {
    // 1. Explicit cyclic collapse stress cases (chains + back-edges + nested SCCs).
    {
        TrRelUnionFind<int> uf;
        for (int i = 0; i < 10; ++i) uf.add(i, i + 1);
        CHECK(uf.check_invariants());
        CHECK(uf.count_exact() == 11 * 12 / 2);
        CHECK(uf.num_sccs() == 11);

        for (int i = 100; i < 110; ++i) uf.add(i, i + 1);
        CHECK(uf.check_invariants());
        uf.add(10, 100);
        CHECK(uf.check_invariants());
        // Collapse entire 22-node chain into 1 single SCC!
        uf.add(110, 0);
        CHECK(uf.check_invariants());
        CHECK(uf.num_sccs() == 1);
        CHECK(uf.count_exact() == 22 * 22);

        // Attach upstream chain (10000..10009 -> 5) and downstream chain (105 -> 20000..20005)
        for (int i = 10000; i < 10009; ++i) uf.add(i, i + 1);
        uf.add(10009, 5);
        for (int i = 20000; i < 20005; ++i) uf.add(i, i + 1);
        uf.add(105, 20000);
        CHECK(uf.check_invariants());
        CHECK(uf.contains(10000, 20005));
        CHECK(!uf.contains(20005, 10000));
        // Collapse upstream + cycle + downstream into ONE giant SCC!
        uf.add(20005, 10000);
        CHECK(uf.check_invariants());
        CHECK(uf.num_sccs() == 1);
        CHECK(uf.count_exact() == (22 + 10 + 6) * (22 + 10 + 6));
    }

    // 2. Randomized multi-step binary trrel_uf oracle (heavy cycles + new nodes in same step!).
    {
        std::mt19937 rng(0x99F001u);
        const std::vector<int> dom = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11};

        for (int trial = 0; trial < 25; ++trial) {
            trrel_uf<BinInt, false>::RelType rel;
            std::vector<BinInt> all_raw;
            std::set<BinInt> prev_closed;

            if (trial % 2 == 0) {
                for (int i = 0; i < 4; ++i) {
                    int x = static_cast<int>(rng() % dom.size());
                    int y = static_cast<int>(rng() % dom.size());
                    rel.emplace(x, y);
                    all_raw.emplace_back(x, y);
                }
                rel.update_indices();
                CHECK(rel.raw_uf().check_invariants());
                auto init_closed = naive_tc_binary(all_raw, TcMode::Reflexive);
                verify_binary_views(rel, init_closed, {}, dom);

                rel.prepare_scc();
                verify_binary_views(rel, {}, init_closed, dom);
                prev_closed = init_closed;
            }

            for (int step = 0; step < 10; ++step) {
                int batch_sz = (step == 4) ? 0 : static_cast<int>(1 + (rng() % 5));
                for (int i = 0; i < batch_sz; ++i) {
                    int x = static_cast<int>(rng() % dom.size());
                    int y = static_cast<int>(rng() % dom.size());
                    rel.insert({x, y});
                    all_raw.emplace_back(x, y);
                }
                bool changed = rel.merge_delta();
                CHECK(rel.raw_uf().check_invariants());
                auto cur_closed = naive_tc_binary(all_raw, TcMode::Reflexive);
                auto exp_delta = set_diff(cur_closed, prev_closed);
                CHECK(changed == !exp_delta.empty());
                verify_binary_views(rel, prev_closed, exp_delta, dom);
                prev_closed = std::move(cur_closed);
            }
            CHECK(!rel.merge_delta());
            CHECK(rel.raw_uf().check_invariants());
            verify_binary_views(rel, prev_closed, {}, dom);
        }
    }

    // 3. Randomized multi-step ternary trrel_uf oracle (with_reverse & no_reverse).
    auto run_ternary_uf = []<typename Prov>(unsigned seed) {
        std::mt19937 rng(seed);
        const std::vector<int> dom0 = {0, 1, 2};
        const std::vector<int> dom1 = {0, 1, 2, 3, 4, 5};

        for (int trial = 0; trial < 10; ++trial) {
            typename Prov::RelType rel;
            std::vector<TerInt> all_raw;
            std::set<TerInt> prev_closed;

            for (int step = 0; step < 7; ++step) {
                int batch_sz = (step == 3) ? 0 : static_cast<int>(rng() % 6);
                for (int i = 0; i < batch_sz; ++i) {
                    int k = static_cast<int>(rng() % dom0.size());
                    int x = static_cast<int>(rng() % dom1.size());
                    int y = static_cast<int>(rng() % dom1.size());
                    rel.insert({k, x, y});
                    all_raw.emplace_back(k, x, y);
                }
                bool changed = rel.merge_delta();
                auto cur_closed = naive_tc_ternary(all_raw, TcMode::Reflexive);
                auto exp_delta = set_diff(cur_closed, prev_closed);
                CHECK(changed == !exp_delta.empty());
                verify_ternary_views(rel, prev_closed, exp_delta, dom0, dom1);
                prev_closed = std::move(cur_closed);
            }
            CHECK(!rel.merge_delta());
            verify_ternary_views(rel, prev_closed, {}, dom0, dom1);
        }
    };

    run_ternary_uf.template operator()<trrel_uf<TerInt, false>>(0x99F101u);
    run_ternary_uf.template operator()<trrel_uf<TerInt, false, no_reverse>>(0x99F102u);
}

void test_trrel_roaring_oracle() {
    // 1. Direct RoaringBitset multi-chunk & array->bitmap promotion unit test.
    {
        RoaringBitset a, b;
        std::set<uint32_t> sa, sb;
        // Insert > 64 elements in chunk 0 (triggers bitmap promotion) AND chunk 2 (> 131072).
        for (uint32_t i = 0; i < 100; ++i) {
            uint32_t v = i * 7;
            CHECK(a.insert(v));
            sa.insert(v);
        }
        CHECK(a.insert(131072u + 42u));
        sa.insert(131072u + 42u);
        for (uint32_t i = 0; i < 80; ++i) {
            uint32_t v = i * 5;
            b.insert(v);
            sb.insert(v);
        }
        b.insert(65536u + 99u);
        sb.insert(65536u + 99u);
        b.insert(131072u + 42u);
        sb.insert(131072u + 42u);

        CHECK(a.count() == sa.size());
        CHECK(b.count() == sb.size());

        // Test or_diff_from with exclude & skip_id!
        RoaringBitset dst;
        std::vector<uint32_t> newly;
        dst.or_diff_from(b, a, true, 15u, newly);
        std::set<uint32_t> exp_diff;
        for (uint32_t v : sb) {
            if (!sa.count(v) && v != 15u) exp_diff.insert(v);
        }
        std::set<uint32_t> got_newly(newly.begin(), newly.end());
        CHECK(newly.size() == got_newly.size());
        CHECK(got_newly == exp_diff);
        CHECK(dst.count() == exp_diff.size());

        a.or_with(b);
        std::set<uint32_t> su = sa;
        su.insert(sb.begin(), sb.end());
        CHECK(a.count() == su.size());
        std::set<uint32_t> iter_out;
        a.for_each_bit([&](uint32_t id) { iter_out.insert(id); });
        CHECK(iter_out == su);
    }

    // 2. Randomized multi-step oracle for all 3 TcModes.
    auto run_mode = []<typename ModeTag>(TcMode expected_mode, unsigned seed) {
        std::mt19937 rng(seed);
        const std::vector<uint32_t> dom = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11};

        for (int trial = 0; trial < 15; ++trial) {
            typename trrel_roaring<BinU32, false, ModeTag>::RelType rel;
            std::vector<BinU32> all_raw;
            std::set<BinU32> prev_closed;

            if (trial % 2 == 0) {
                for (int i = 0; i < 4; ++i) {
                    uint32_t x = static_cast<uint32_t>(rng() % dom.size());
                    uint32_t y = static_cast<uint32_t>(rng() % dom.size());
                    rel.emplace(x, y);
                    all_raw.emplace_back(x, y);
                }
                rel.update_indices();
                auto init_closed = naive_tc_binary(all_raw, expected_mode);
                verify_binary_views(rel, init_closed, {}, dom);

                rel.prepare_scc();
                verify_binary_views(rel, {}, init_closed, dom);
                prev_closed = init_closed;
            }

            for (int step = 0; step < 8; ++step) {
                int batch_sz = (step == 3) ? 0 : static_cast<int>(rng() % 6);
                for (int i = 0; i < batch_sz; ++i) {
                    uint32_t x = static_cast<uint32_t>(rng() % dom.size());
                    uint32_t y = static_cast<uint32_t>(rng() % dom.size());
                    rel.insert({x, y});
                    all_raw.emplace_back(x, y);
                }
                bool changed = rel.merge_delta();
                auto cur_closed = naive_tc_binary(all_raw, expected_mode);
                auto exp_delta = set_diff(cur_closed, prev_closed);
                CHECK(changed == !exp_delta.empty());
                verify_binary_views(rel, prev_closed, exp_delta, dom);
                prev_closed = std::move(cur_closed);
            }
            CHECK(!rel.merge_delta());
            verify_binary_views(rel, prev_closed, {}, dom);
        }
    };

    run_mode.template operator()<standard_tc>(TcMode::Standard, 0x80A1u);
    run_mode.template operator()<reflexive>(TcMode::Reflexive, 0x80A2u);
    run_mode.template operator()<anti_reflexive>(TcMode::AntiReflexive, 0x80A3u);

    // 3. Larger 120-vertex dense cyclic graph exercising bitmap-bitmap 64-bit word OR propagation!
    {
        constexpr uint32_t N = 120;
        std::mt19937 rng(0xD35E120u);
        trrel_roaring<BinU32, false, standard_tc>::RelType roaring;
        std::vector<std::vector<uint8_t>> adj(N, std::vector<uint8_t>(N, 0));

        // Insert in 4 incremental waves so bitmap-to-bitmap propagation hits both total & delta.
        std::size_t prev_edges = 0;
        for (int wave = 0; wave < 4; ++wave) {
            for (int e = 0; e < 70; ++e) {
                uint32_t u = static_cast<uint32_t>(rng() % N);
                uint32_t v = static_cast<uint32_t>(rng() % N);
                roaring.emplace(u, v);
                adj[u][v] = 1;
            }
            bool changed = roaring.merge_delta();

            // Brute-force Floyd-Warshall oracle on N=120
            auto reach = adj;
            for (uint32_t k = 0; k < N; ++k) {
                for (uint32_t i = 0; i < N; ++i) {
                    if (!reach[i][k]) continue;
                    for (uint32_t j = 0; j < N; ++j) {
                        reach[i][j] = static_cast<uint8_t>(reach[i][j] | reach[k][j]);
                    }
                }
            }
            std::size_t exp_cnt = 0;
            for (uint32_t i = 0; i < N; ++i) {
                for (uint32_t j = 0; j < N; ++j) {
                    if (reach[i][j]) ++exp_cnt;
                    CHECK(roaring.contains({i, j}) == (reach[i][j] != 0));
                }
            }
            CHECK(roaring.len() == exp_cnt);
            CHECK(changed == (exp_cnt > prev_edges));
            prev_edges = exp_cnt;
        }
        CHECK(!roaring.merge_delta());
        CHECK(roaring.len() == prev_edges);
    }

    // 4. Negative int32_t & std::string dense-interning smoke test.
    {
        trrel_roaring<std::tuple<int32_t, int32_t>, false>::RelType neg_rel;
        neg_rel.emplace(-1000, -5);
        neg_rel.emplace(-5, 42);
        neg_rel.update_indices();
        CHECK(neg_rel.contains({-1000, 42}));
        CHECK(neg_rel.len() == 3);
    }
}

void test_default_ds_oracle() {
    // 1. Serial with materialized index_cols<0> and index_cols<1> + fallback on ternary <2>.
    {
        default_ds<TerInt, false, index_cols<0>, index_cols<0, 1>, index_cols<1, 2>>::RelType rel;
        std::mt19937 rng(0xDEF01u);
        const std::vector<int> dom0 = {0, 1, 2};
        const std::vector<int> dom1 = {0, 1, 2, 3, 4};

        std::set<TerInt> total_set;
        for (int step = 0; step < 6; ++step) {
            std::set<TerInt> next_set = total_set;
            int n = (step == 2) ? 0 : 8;
            for (int i = 0; i < n; ++i) {
                TerInt t{static_cast<int>(rng() % dom0.size()),
                         static_cast<int>(rng() % dom1.size()),
                         static_cast<int>(rng() % dom1.size())};
                rel.insert(t);
                next_set.insert(t);
            }
            bool changed = rel.merge_delta();
            auto exp_delta = set_diff(next_set, total_set);
            CHECK(changed == !exp_delta.empty());
            verify_ternary_views(rel, total_set, exp_delta, dom0, dom1);
            total_set = std::move(next_set);
        }
        CHECK(!rel.merge_delta());
        verify_ternary_views(rel, total_set, {}, dom0, dom1);
    }

    // 2. Parallel default_ds using PartitionedDelta (insert_lockfree) + insert_parallel!
    {
        default_ds<BinInt, true, index_cols<0>, index_cols<1>>::RelType rel;
        std::set<BinInt> expected;
        auto& pool = lattix::ThreadPool::global();
        pool.parallel_for(0, 200, [&](std::size_t wid, std::size_t i) {
            int a = static_cast<int>(i % 20);
            int b = static_cast<int>((i * 7 + 3) % 20);
            if (i % 2 == 0) {
                rel.insert_lockfree(wid, {a, b});
            } else {
                rel.insert_parallel(wid, {a, b});
            }
        });
        for (std::size_t i = 0; i < 200; ++i) {
            expected.emplace(static_cast<int>(i % 20), static_cast<int>((i * 7 + 3) % 20));
        }
        CHECK(rel.merge_delta());
        CHECK(rel.len() == expected.size());
        auto got_vec = rel.to_vec();
        std::set<BinInt> got_set(got_vec.begin(), got_vec.end());
        CHECK(got_vec.size() == got_set.size());
        CHECK(got_set == expected);
    }
}

void test_btree_rel_covering_and_wcoj() {
    // 1. Verify Dilworth covering permutations metadata & multi-step ternary views.
    using CovTer = btree_rel<TerInt, false, col_order<0, 1, 2>, col_order<1, 2, 0>>;
    static_assert(CovTer::covering_tree_count() == 2);
    static_assert(CovTer::has_covering_order<>());
    static_assert(CovTer::has_covering_order<0>());
    static_assert(CovTer::has_covering_order<0, 1>());
    static_assert(CovTer::has_covering_order<1, 0>());
    static_assert(CovTer::has_covering_order<1>());
    static_assert(CovTer::has_covering_order<1, 2>());
    static_assert(CovTer::has_covering_order<2, 1>());
    static_assert(CovTer::has_covering_order<0, 1, 2>());
    static_assert(CovTer::has_covering_order<2, 1, 0>());
    static_assert(!CovTer::has_covering_order<2>());       // uncovered -> fallback scan!
    static_assert(!CovTer::has_covering_order<0, 2>());    // uncovered -> fallback scan!

    {
        CovTer::RelType rel;
        std::mt19937 rng(0xB7EE01u);
        const std::vector<int> dom0 = {0, 1, 2, 3};
        const std::vector<int> dom1 = {0, 1, 2, 3, 4};

        std::set<TerInt> total_set;
        for (int step = 0; step < 6; ++step) {
            std::set<TerInt> next_set = total_set;
            int n = (step == 2) ? 0 : 10;
            for (int i = 0; i < n; ++i) {
                TerInt t{static_cast<int>(rng() % dom0.size()),
                         static_cast<int>(rng() % dom1.size()),
                         static_cast<int>(rng() % dom1.size())};
                rel.insert(t);
                next_set.insert(t);
            }
            bool changed = rel.merge_delta();
            auto exp_delta = set_diff(next_set, total_set);
            CHECK(changed == !exp_delta.empty());
            verify_ternary_views(rel, total_set, exp_delta, dom0, dom1);
            total_set = std::move(next_set);
        }
        CHECK(!rel.merge_delta());
        verify_ternary_views(rel, total_set, {}, dom0, dom1);
    }

    // 2. WCOJ Leapfrog Triejoin Triangle & 4-Clique Oracle Tests!
    //    Split edges across BOTH `total` and `delta` to exercise UnionTrieCursor!
    {
        constexpr uint32_t V = 36;
        std::mt19937 rng(0x1EA9F06u);

        // Two physical B-Trees: (0, 1) and (1, 0) cover all trie levels for E(x, y)!
        using EdgeRel = btree_rel<BinU32, false, col_order<0, 1>, col_order<1, 0>>::RelType;
        EdgeRel edge;
        std::set<BinU32> adj_set;

        // Wave 1 -> lands in `total` after wave 2 merge.
        for (int i = 0; i < 220; ++i) {
            uint32_t u = static_cast<uint32_t>(rng() % V);
            uint32_t v = static_cast<uint32_t>(rng() % V);
            if (u == v) continue;
            edge.emplace(u, v);
            edge.emplace(v, u);  // undirected graph for rich cliques & triangles
            adj_set.emplace(u, v);
            adj_set.emplace(v, u);
        }
        CHECK(edge.merge_delta());

        // Wave 2 -> wave 1 moves into `total`, wave 2 sits in `delta`!
        for (int i = 0; i < 120; ++i) {
            uint32_t u = static_cast<uint32_t>(rng() % V);
            uint32_t v = static_cast<uint32_t>(rng() % V);
            if (u == v) continue;
            edge.emplace(u, v);
            edge.emplace(v, u);
            adj_set.emplace(u, v);
            adj_set.emplace(v, u);
        }
        (void)edge.merge_delta();
        CHECK(edge.len() == adj_set.size());

        // --- Test A: Triangles E(x, y) /\ E(y, z) /\ E(x, z) via Leapfrog Triejoin ---
        std::set<TerU32> wcoj_triangles;
        auto cx1 = edge.trie_cursor<RelVersion::Combined, 0>();
        auto cx2 = edge.trie_cursor<RelVersion::Combined, 0>();
        leapfrog_intersect(
            [&](uint32_t x) {
                auto cy1 = edge.trie_cursor<RelVersion::Combined, 0, 1>(std::tuple<uint32_t>{x});
                auto cy2 = edge.trie_cursor<RelVersion::Combined, 0>();
                leapfrog_intersect(
                    [&](uint32_t y) {
                        auto cz1 = edge.trie_cursor<RelVersion::Combined, 0, 1>(
                            std::tuple<uint32_t>{x});
                        auto cz2 = edge.trie_cursor<RelVersion::Combined, 0, 1>(
                            std::tuple<uint32_t>{y});
                        leapfrog_intersect(
                            [&](uint32_t z) { wcoj_triangles.emplace(x, y, z); },
                            cz1, cz2);
                    },
                    cy1, cy2);
            },
            cx1, cx2);

        // Brute-force triangle oracle
        std::set<TerU32> naive_triangles;
        for (uint32_t x = 0; x < V; ++x) {
            for (uint32_t y = 0; y < V; ++y) {
                if (!adj_set.count({x, y})) continue;
                for (uint32_t z = 0; z < V; ++z) {
                    if (adj_set.count({y, z}) && adj_set.count({x, z})) {
                        naive_triangles.emplace(x, y, z);
                    }
                }
            }
        }
        CHECK(!naive_triangles.empty());
        CHECK(wcoj_triangles == naive_triangles);

        // --- Test B: Directed 3-cycles R(x,y) /\ S(y,z) /\ T(z,x) using BOTH col_order<0,1> & <1,0> ---
        std::set<TerU32> wcoj_cycles;
        auto rx = edge.trie_cursor<RelVersion::Combined, 0>();
        auto tx = edge.trie_cursor<RelVersion::Combined, 1>();  // col 1 of T(z, x) -> col_order<1, 0>!
        leapfrog_intersect(
            [&](uint32_t x) {
                auto ry = edge.trie_cursor<RelVersion::Combined, 0, 1>(std::tuple<uint32_t>{x});
                auto sy = edge.trie_cursor<RelVersion::Combined, 0>();
                leapfrog_intersect(
                    [&](uint32_t y) {
                        auto sz = edge.trie_cursor<RelVersion::Combined, 0, 1>(
                            std::tuple<uint32_t>{y});
                        auto tz = edge.trie_cursor<RelVersion::Combined, 1, 0>(
                            std::tuple<uint32_t>{x});  // bound col 1 = x, iterate col 0 = z!
                        leapfrog_intersect(
                            [&](uint32_t z) { wcoj_cycles.emplace(x, y, z); },
                            sz, tz);
                    },
                    ry, sy);
            },
            rx, tx);
        CHECK(wcoj_cycles == naive_triangles);

        // --- Test C: 4-Cliques (a < b < c < d) via 3-way Leapfrog Intersection ---
        using QuadU32 = std::tuple<uint32_t, uint32_t, uint32_t, uint32_t>;
        std::set<QuadU32> wcoj_k4;
        auto ca = edge.trie_cursor<RelVersion::Combined, 0>();
        while (!ca.at_end()) {
            uint32_t a = ca.key();
            auto cb = edge.trie_cursor<RelVersion::Combined, 0, 1>(std::tuple<uint32_t>{a});
            cb.seek(a + 1);
            while (!cb.at_end()) {
                uint32_t b = cb.key();
                auto cc1 = edge.trie_cursor<RelVersion::Combined, 0, 1>(std::tuple<uint32_t>{a});
                auto cc2 = edge.trie_cursor<RelVersion::Combined, 0, 1>(std::tuple<uint32_t>{b});
                cc1.seek(b + 1);
                cc2.seek(b + 1);
                leapfrog_intersect(
                    [&](uint32_t c) {
                        auto cd1 = edge.trie_cursor<RelVersion::Combined, 0, 1>(
                            std::tuple<uint32_t>{a});
                        auto cd2 = edge.trie_cursor<RelVersion::Combined, 0, 1>(
                            std::tuple<uint32_t>{b});
                        auto cd3 = edge.trie_cursor<RelVersion::Combined, 0, 1>(
                            std::tuple<uint32_t>{c});
                        cd1.seek(c + 1);
                        cd2.seek(c + 1);
                        cd3.seek(c + 1);
                        leapfrog_intersect(
                            [&](uint32_t d) { wcoj_k4.emplace(a, b, c, d); },
                            cd1, cd2, cd3);
                    },
                    cc1, cc2);
                cb.next();
            }
            ca.next();
        }

        std::set<QuadU32> naive_k4;
        for (uint32_t a = 0; a < V; ++a) {
            for (uint32_t b = a + 1; b < V; ++b) {
                if (!adj_set.count({a, b})) continue;
                for (uint32_t c = b + 1; c < V; ++c) {
                    if (!adj_set.count({a, c}) || !adj_set.count({b, c})) continue;
                    for (uint32_t d = c + 1; d < V; ++d) {
                        if (adj_set.count({a, d}) && adj_set.count({b, d}) &&
                            adj_set.count({c, d})) {
                            naive_k4.emplace(a, b, c, d);
                        }
                    }
                }
            }
        }
        CHECK(wcoj_k4 == naive_k4);
    }
}

void test_simulated_seminaive_fixpoint_equivalence() {
    // Run a multi-rule semi-naive Steensgaard-like points-to fixpoint comparing
    // default_ds (explicit symmetry+transitivity rules) vs eqrel vs trrel_uf vs trrel_roaring!
    // Program:
    //   assign(x, y) -> base directed edges
    //   load(x, y): if eq(y, z) and assign(z, w) then eq(x, w)
    const std::vector<BinU32> base_edges = {
        {0, 1}, {1, 2}, {2, 0}, {2, 3}, {3, 4}, {5, 6}, {6, 5}, {7, 8}, {4, 7}};
    const std::vector<BinU32> loads = {
        {8, 0}, {9, 5}, {10, 6}, {11, 3}};

    // 1. Explicit default_ds reference for reflexive-transitive closure + feedback rule:
    //    rtc(x, x), rtc(y, y), rtc(x, y) <-- base_edges(x, y)
    //    rtc(x, z) <-- rtc(x, y), rtc(y, z)
    //    rtc(x, w) <-- loads(x, y), rtc(y, z), base_edges(z, w)
    default_ds<BinU32, false, index_cols<0>, index_cols<1>>::RelType rtc_default;
    trrel_uf<BinU32, false>::RelType rtc_uf;
    trrel<BinU32, false, reflexive>::RelType rtc_trrel;
    trrel_roaring<BinU32, false, reflexive>::RelType rtc_roaring;

    // Seed base_edges into all 4 providers.
    for (const auto& [x, y] : base_edges) {
        rtc_default.emplace(x, x);
        rtc_default.emplace(y, y);
        rtc_default.emplace(x, y);
        rtc_uf.emplace(x, y);
        rtc_trrel.emplace(x, y);
        rtc_roaring.emplace(x, y);
    }

    // Semi-naive loop for default_ds (needs explicit TC rule).
    while (rtc_default.merge_delta()) {
        auto d0 = rtc_default.delta_view<0>();
        auto c0 = rtc_default.combined_view<0>();
        auto t1 = rtc_default.total_view<1>();
        // delta(x, y), combined(y, z) -> rtc(x, z)
        d0.for_each_tuple([&](const BinU32& xy) {
            c0.for_each({std::get<1>(xy)}, [&](const std::tuple<uint32_t>& z) {
                rtc_default.emplace(std::get<0>(xy), std::get<0>(z));
            });
        });
        // total(x, y), delta(y, z) -> rtc(x, z)
        d0.for_each_tuple([&](const BinU32& yz) {
            t1.for_each({std::get<0>(yz)}, [&](const std::tuple<uint32_t>& x) {
                rtc_default.emplace(std::get<0>(x), std::get<1>(yz));
            });
        });
        // Feedback rule using delta
        for (const auto& [lx, ly] : loads) {
            d0.for_each({ly}, [&](const std::tuple<uint32_t>& z) {
                for (const auto& [bz, bw] : base_edges) {
                    if (bz == std::get<0>(z)) {
                        rtc_default.emplace(lx, lx);
                        rtc_default.emplace(bw, bw);
                        rtc_default.emplace(lx, bw);
                    }
                }
            });
        }
    }

    // Semi-naive loop for BYODS providers (ZERO explicit TC rules needed!).
    auto run_byods_rtc = [&](auto& rel) {
        while (rel.merge_delta()) {
            auto d0 = rel.template delta_view<0>();
            for (const auto& [lx, ly] : loads) {
                d0.for_each({ly}, [&](const std::tuple<uint32_t>& z) {
                    for (const auto& [bz, bw] : base_edges) {
                        if (bz == std::get<0>(z)) {
                            rel.emplace(lx, bw);
                        }
                    }
                });
            }
        }
    };

    run_byods_rtc(rtc_uf);
    run_byods_rtc(rtc_trrel);
    run_byods_rtc(rtc_roaring);

    auto to_set = [](const auto& rel) {
        auto v = rel.to_vec();
        return std::set<BinU32>(v.begin(), v.end());
    };
    auto s_def = to_set(rtc_default);
    auto s_uf = to_set(rtc_uf);
    auto s_tr = to_set(rtc_trrel);
    auto s_ro = to_set(rtc_roaring);

    CHECK(!s_def.empty());
    CHECK(s_uf == s_def);
    CHECK(s_tr == s_def);
    CHECK(s_ro == s_def);
    CHECK(rtc_uf.raw_uf().check_invariants());
}

void test_parallel_providers_stress() {
    constexpr std::size_t kThreads = 6;
    std::mt19937 rng(0x9A7A11u);
    std::vector<std::vector<BinU32>> batches(kThreads);
    std::vector<BinU32> all_edges;
    for (std::size_t t = 0; t < kThreads; ++t) {
        for (int i = 0; i < 20; ++i) {
            uint32_t u = static_cast<uint32_t>(rng() % 18);
            uint32_t v = static_cast<uint32_t>(rng() % 18);
            batches[t].emplace_back(u, v);
            all_edges.emplace_back(u, v);
        }
    }

    trrel<BinU32, true, standard_tc>::RelType p_tr;
    trrel_uf<BinU32, true>::RelType p_uf;
    trrel_roaring<BinU32, true, standard_tc>::RelType p_ro;
    btree_rel<BinU32, true, col_order<0, 1>, col_order<1, 0>>::RelType p_bt;

    std::vector<std::thread> threads;
    for (std::size_t t = 0; t < kThreads; ++t) {
        threads.emplace_back([&, t]() {
            for (const auto& e : batches[t]) {
                p_tr.insert_parallel(t, e);
                p_uf.insert_parallel(t, e);
                p_ro.insert_parallel(t, e);
                p_bt.insert_parallel(t, e);
            }
        });
    }
    for (auto& th : threads) th.join();

    p_tr.update_indices();
    p_uf.update_indices();
    p_ro.update_indices();
    p_bt.update_indices();

    auto exp_std = naive_tc_binary(all_edges, TcMode::Standard);
    auto exp_ref = naive_tc_binary(all_edges, TcMode::Reflexive);
    std::set<BinU32> exp_raw(all_edges.begin(), all_edges.end());

    auto to_set = [](const auto& rel) {
        auto v = rel.to_vec();
        std::set<BinU32> s(v.begin(), v.end());
        CHECK(v.size() == s.size());
        return s;
    };
    CHECK(to_set(p_tr) == exp_std);
    CHECK(to_set(p_ro) == exp_std);
    CHECK(to_set(p_uf) == exp_ref);
    CHECK(p_uf.raw_uf().check_invariants());
    CHECK(to_set(p_bt) == exp_raw);

    // Parallel within-wave duplicate storm stress test for default_ds<..., Parallel=true>:
    // exercises Tier-2 worker-local cache + Tier-3 bounded batch spill (>1024/bucket) across
    // both direct_dedup and full-lookup modes across multiple semi-naive waves!
    auto run_dup_storm = [](auto& rel) {
        constexpr std::size_t kUnique = 10000;
        auto count_delta = [&]() {
            std::size_t n = 0;
            rel.template delta_view<>().for_each_tuple([&](const auto&) { ++n; });
            return n;
        };
        // Wave 1: 8 workers emit 800,000 duplicates of 10,000 unique tuples (>1024/bucket ->
        // exercises Tier-1 all_seen_, Tier-2 worker cache, AND Tier-3 bounded batch spill!).
        lattix::ThreadPool::global().parallel_for(
            0, 8,
            [&](std::size_t wid, std::size_t chunk) {
                for (std::size_t rep = 0; rep < 10; ++rep) {
                    for (uint32_t i = 0; i < kUnique; ++i) {
                        uint32_t x = (i + static_cast<uint32_t>(chunk * 97)) % kUnique;
                        rel.insert_lockfree(wid, BinU32{x, x * 3u + 1u});
                    }
                }
            },
            1);
        CHECK(rel.merge_delta());
        CHECK(rel.size() == kUnique);
        CHECK(count_delta() == kUnique);

        // Wave 2: re-emit all Wave 1 tuples (filtered by all_seen_) + 500 genuinely new tuples
        lattix::ThreadPool::global().parallel_for(
            0, 8,
            [&](std::size_t wid, std::size_t) {
                for (uint32_t i = 0; i < kUnique + 500; ++i) {
                    rel.insert_lockfree(wid, BinU32{i, i * 3u + 1u});
                }
            },
            1);
        CHECK(rel.merge_delta());
        CHECK(rel.size() == kUnique + 500);
        CHECK(count_delta() == 500);

        // Wave 3: tiny wave (10 new tuples -> serial fast-path)
        for (uint32_t i = 0; i < 10; ++i) {
            rel.insert_lockfree(0, BinU32{static_cast<uint32_t>(kUnique + 500 + i), i});
        }
        CHECK(rel.merge_delta());
        CHECK(rel.size() == kUnique + 510);
        CHECK(count_delta() == 10);
        CHECK(!rel.merge_delta());
        for (uint32_t i = 0; i < kUnique + 500; ++i) {
            CHECK(rel.contains(BinU32{i, i * 3u + 1u}));
        }
    };
    {
        default_ds<BinU32, true, direct_dedup, index_cols<0>>::RelType d_par_direct;
        run_dup_storm(d_par_direct);
    }
    {
        default_ds<BinU32, true, index_cols<0>>::RelType d_par_full;
        run_dup_storm(d_par_full);
    }
}

void test_v4_default_ds_policies_and_views() {
    using Tup3 = std::tuple<uint32_t, int32_t, int32_t>;

    // 1. direct_total (serial & parallel, multi-wave, no total_.vec)
    {
        default_ds<Tup3, false, direct_total>::RelType rel;
        for (uint32_t i = 0; i < 500; ++i) {
            CHECK(rel.insert(Tup3{i, static_cast<int32_t>(i % 7), 1}));
            CHECK(!rel.insert(Tup3{i, static_cast<int32_t>(i % 7), 1}));
        }
        rel.update_indices();
        CHECK(rel.size() == 500);
        CHECK(rel.contains(Tup3{42u, 0, 1}));
        CHECK(!rel.contains(Tup3{42u, 1, 1}));

        std::size_t scanned = 0;
        rel.total_view<>().for_each_tuple([&](const Tup3&) { ++scanned; });
        CHECK(scanned == 500);

        std::size_t early = 0;
        CHECK(for_each_tuple_until_view(rel.total_view<>(), [&](const Tup3&) {
            ++early;
            return early == 25;
        }));
        CHECK(early == 25);
        CHECK(rel.to_vec().size() == 500);
    }
    {
        default_ds<Tup3, true, direct_total>::RelType par_rel;
        lattix::ThreadPool::global().parallel_for(
            0, 1000,
            [&](std::size_t wid, std::size_t i) {
                par_rel.insert_lockfree(wid, Tup3{static_cast<uint32_t>(i), static_cast<int32_t>(i % 5), 1});
                par_rel.insert_lockfree(wid, Tup3{static_cast<uint32_t>(i), static_cast<int32_t>(i % 5), 1});
            },
            16);
        par_rel.update_indices();
        CHECK(par_rel.size() == 1000);
        // Second wave into direct_total (like SCC 36 appending to SCC 35's not_fsa_tr)
        lattix::ThreadPool::global().parallel_for(
            500, 1500,
            [&](std::size_t wid, std::size_t i) {
                par_rel.insert_lockfree(wid, Tup3{static_cast<uint32_t>(i), static_cast<int32_t>(i % 5), 1});
            },
            16);
        par_rel.update_indices();
        CHECK(par_rel.size() == 1500);
        CHECK(par_rel.contains(Tup3{1499u, 4, 1}));

        std::atomic<uint64_t> sum{0};
        parallel_for_view(par_rel.total_view<>(), [&](std::size_t, const Tup3& t) {
            sum.fetch_add(std::get<0>(t), std::memory_order_relaxed);
        });
        CHECK(sum.load() == 1499ULL * 1500ULL / 2ULL);
    }

    // 2. no_total_vec + delta_only_index_cols + filtered_index_cols + parallel_for_view_key + for_each_until_view
    {
        using Rel = default_ds<
            Tup3, true, direct_dedup, no_total_vec,
            delta_only_index_cols<0>,
            filtered_index_cols<index_cols<2>, 0, 1LL>>::RelType;
        Rel rel;
        for (uint32_t i = 0; i < 600; ++i) {
            rel.insert(Tup3{i, static_cast<int32_t>(i * 2), static_cast<int32_t>(i % 2)});
        }
        CHECK(rel.merge_delta());
        CHECK(rel.size() == 600);

        // delta_only_index_cols<0> serves Delta lookups
        std::size_t d_hits = 0;
        rel.delta_view<0>().for_each(std::tuple<uint32_t>{10u}, [&](const auto& v) {
            CHECK(std::get<0>(v) == 20 && std::get<1>(v) == 0);
            ++d_hits;
        });
        CHECK(d_hits == 1);

        // Merge Delta -> Total; filtered_index_cols<index_cols<2>, 0, 1LL> only retains col2 == 1!
        CHECK(!rel.merge_delta());
        CHECK(rel.size() == 600);
        std::atomic<uint64_t> hot_cnt{0};
        parallel_for_view_key(
            rel.total_view<2>(), std::tuple<int32_t>{1},
            [&](std::size_t, const auto&) { hot_cnt.fetch_add(1, std::memory_order_relaxed); },
            64);
        CHECK(hot_cnt.load() == 300);
        // Key 0 was filtered out of the constant-filtered total index
        std::size_t zero_hits = 0;
        rel.total_view<2>().for_each(std::tuple<int32_t>{0}, [&](const auto&) { ++zero_hits; });
        CHECK(zero_hits == 0);

        // CombinedView::parallel_for_each + for_each_until_view across Total U Delta
        for (uint32_t i = 600; i < 1000; ++i) {
            rel.insert(Tup3{i, static_cast<int32_t>(i * 2), 1});
        }
        CHECK(rel.merge_delta());
        std::atomic<uint64_t> comb_cnt{0};
        parallel_for_view_key(
            rel.combined_view<2>(), std::tuple<int32_t>{1},
            [&](std::size_t, const auto&) { comb_cnt.fetch_add(1, std::memory_order_relaxed); },
            64);
        CHECK(comb_cnt.load() == 700);

        std::size_t stop_cnt = 0;
        CHECK(for_each_until_view(rel.combined_view<2>(), std::tuple<int32_t>{1}, [&](const auto&) {
            ++stop_cnt;
            return stop_cnt == 15;
        }));
        CHECK(stop_cnt == 15);
    }
}

} // namespace

int main() {
    test_union_find_and_eqrel_core();
    test_eqrel_binary_oracle();
    test_eqrel_ternary_oracle();
    test_ceqrel_multithreaded();
    test_trrel_binary_oracle();
    test_trrel_ternary_oracle();
    test_trrel_uf_binary_and_ternary_oracle();
    test_trrel_roaring_oracle();
    test_default_ds_oracle();
    test_btree_rel_covering_and_wcoj();
    test_simulated_seminaive_fixpoint_equivalence();
    test_parallel_providers_stress();
    test_v4_default_ds_policies_and_views();

    std::cout << "lattix.byods PASS (" << g_assertions.load() << " assertions verified)\n";
    return 0;
}
