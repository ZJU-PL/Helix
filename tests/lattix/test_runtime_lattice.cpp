#include "lattix/lattix.hpp"

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <memory>
#include <optional>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <string_view>
#include <thread>
#include <tuple>
#include <variant>
#include <vector>

namespace {

int g_assertions = 0;
int g_failures = 0;

#define CHECK(expr)                                                                       \
    do {                                                                                  \
        ++g_assertions;                                                                   \
        if (!(expr)) {                                                                    \
            ++g_failures;                                                                 \
            std::cerr << "FAIL [" << __FILE__ << ":" << __LINE__ << "]: " #expr << "\n";  \
        }                                                                                 \
    } while (false)

// ============================================================================
// Compile-time Concept Verification
// ============================================================================
static_assert(lattix::RelIndexRead<lattix::RelIndex<int, size_t>>);
static_assert(lattix::RelIndexReadAll<lattix::RelIndex<int, size_t>>);
static_assert(lattix::RelIndexWrite<lattix::RelIndex<int, size_t>>);
static_assert(lattix::RelIndexMerge<lattix::RelIndex<int, size_t>>);
static_assert(lattix::Freezable<lattix::RelIndex<int, size_t>>);

static_assert(lattix::RelIndexRead<lattix::RelFullIndex<int>>);
static_assert(lattix::RelIndexReadAll<lattix::RelFullIndex<int>>);
static_assert(lattix::RelFullIndexRead<lattix::RelFullIndex<int>>);
static_assert(lattix::RelIndexWrite<lattix::RelFullIndex<int>>);
static_assert(lattix::RelFullIndexWrite<lattix::RelFullIndex<int>>);
static_assert(lattix::RelIndexMerge<lattix::RelFullIndex<int>>);

static_assert(lattix::RelIndexRead<lattix::RelNoIndex<size_t>>);
static_assert(lattix::RelIndexReadAll<lattix::RelNoIndex<size_t>>);
static_assert(lattix::RelIndexWrite<lattix::RelNoIndex<size_t>>);
static_assert(lattix::RelIndexMerge<lattix::RelNoIndex<size_t>>);

static_assert(lattix::RelIndexRead<lattix::RelIndexCombined<lattix::RelIndex<int>, lattix::RelIndex<int>>>);
static_assert(lattix::RelIndexReadAll<lattix::RelIndexCombined<lattix::RelIndex<int>, lattix::RelIndex<int>>>);
static_assert(lattix::RelFullIndexRead<lattix::RelIndexCombined<lattix::RelFullIndex<int>, lattix::RelFullIndex<int>>>);

static_assert(lattix::RelIndexRead<lattix::LatticeIndex<int, lattix::Dual<uint32_t>>>);
static_assert(lattix::RelFullIndexRead<lattix::LatticeIndex<int, lattix::Dual<uint32_t>>>);
static_assert(lattix::RelIndexWrite<lattix::LatticeIndex<int, lattix::Dual<uint32_t>>>);
static_assert(lattix::RelFullIndexWrite<lattix::LatticeIndex<int, lattix::Dual<uint32_t>>>);
static_assert(lattix::RelIndexMerge<lattix::LatticeIndex<int, lattix::Dual<uint32_t>>>);

static_assert(lattix::RelIndexRead<lattix::LatticeKeyIndex<int, size_t>>);
static_assert(lattix::RelIndexReadAll<lattix::LatticeKeyIndex<int, size_t>>);
static_assert(lattix::RelIndexWrite<lattix::LatticeKeyIndex<int, size_t>>);
static_assert(lattix::RelIndexMerge<lattix::LatticeKeyIndex<int, size_t>>);

static_assert(lattix::RelIndexRead<lattix::CRelIndex<int, size_t>>);
static_assert(lattix::Freezable<lattix::CRelIndex<int, size_t>>);
static_assert(lattix::RelIndexRead<lattix::CLatticeIndex<int, lattix::Dual<uint32_t>>>);
static_assert(lattix::Freezable<lattix::CLatticeIndex<int, lattix::Dual<uint32_t>>>);
static_assert(lattix::ToRelIndex<lattix::IdentityToRelIndex<lattix::RelIndex<int>>, int>);

static_assert(lattix::LeapfrogCursor<lattix::SliceCursor<uint32_t>>);
static_assert(lattix::LeapfrogCursor<lattix::BTreeCursor<uint32_t, std::less<uint32_t>, 64, 16>>);
static_assert(lattix::LeapfrogCursor<lattix::BTreeTrieCursor<std::tuple<uint32_t, uint32_t>, 0>>);
static_assert(lattix::LeapfrogCursor<lattix::BTreeTrieCursor<std::tuple<uint32_t, uint32_t>, 1, std::tuple<uint32_t>>>);

static_assert(lattix::BoundedLattice<bool>);
static_assert(lattix::BoundedLattice<int8_t>);
static_assert(lattix::BoundedLattice<uint8_t>);
static_assert(lattix::BoundedLattice<int32_t>);
static_assert(lattix::BoundedLattice<uint32_t>);
static_assert(lattix::BoundedLattice<int64_t>);
static_assert(lattix::BoundedLattice<uint64_t>);
static_assert(lattix::BoundedLattice<std::optional<uint32_t>>);
static_assert(lattix::Lattice<std::optional<lattix::Set<int>>>);
static_assert(lattix::BoundedLattice<std::shared_ptr<uint32_t>>);
static_assert(lattix::BoundedLattice<std::unique_ptr<uint32_t>>);
static_assert(lattix::BoundedLattice<lattix::Dual<uint32_t>>);
static_assert(lattix::Lattice<lattix::Dual<lattix::Set<int>>>);
static_assert(lattix::Lattice<lattix::OrdLattice<std::string>>);
static_assert(lattix::Lattice<lattix::Set<int>>);
static_assert(lattix::BoundedLattice<lattix::BoundedSet<3, int>>);
static_assert(lattix::BoundedLattice<lattix::ConstProp<int>>);
static_assert(lattix::BoundedLattice<lattix::Product<uint32_t, lattix::Dual<uint32_t>>>);
static_assert(lattix::BoundedLattice<lattix::Product<std::array<uint32_t, 3>>>);
static_assert(lattix::BoundedLattice<lattix::TupleLattice<int, uint32_t>>);
static_assert(lattix::BoundedLattice<std::tuple<int, uint32_t>>);
static_assert(lattix::BoundedLattice<std::tuple<>>);

// ============================================================================
// 1. Hash tests
// ============================================================================
void test_hash() {
    lattix::TupleHash h;
    std::string s = "hello_lattix";
    std::string_view sv = s;
    CHECK(h(s) == h(sv));
    CHECK(h(s) == h("hello_lattix"));

    CHECK(h(std::make_tuple(1, 2)) != h(std::make_tuple(2, 1)));
    CHECK(h(std::make_tuple(1, 2, 3)) == h(std::make_tuple(1, 2, 3)));
    CHECK(h(std::tuple<>{}) == h(std::tuple<>{}));

    std::optional<int> a = std::nullopt;
    std::optional<int> b = 0;
    CHECK(h(a) != h(b));

    std::variant<int, std::string> v1 = 42;
    std::variant<int, std::string> v2 = std::string("42");
    CHECK(h(v1) != h(v2));

    lattix::FxHasher fx1;
    fx1.write_u64(123);
    fx1.write_bytes(s.data(), s.size());
    lattix::FxHasher fx2;
    fx2.write_u64(123);
    fx2.write_bytes(s.data(), s.size());
    CHECK(fx1.finish() == fx2.finish());
}

// ============================================================================
// 2. FlatHashMap, FlatHashSet, ChunkedMultiMap tests
// ============================================================================
void test_flat_hash_and_multimap() {
    // Empty map zero-capacity check
    lattix::FlatHashMap<int, std::string> empty_map;
    CHECK(empty_map.empty());
    CHECK(empty_map.size() == 0);
    CHECK(empty_map.capacity() == 0);
    CHECK(!empty_map.contains(42));
    CHECK(empty_map.find(42) == empty_map.end());

    // Transparent lookup with std::string_view
    lattix::FlatHashMap<std::string, int> str_map;
    str_map.emplace("alpha", 1);
    str_map.insert_or_assign(std::string("beta"), 2);
    str_map["gamma"] = 3;
    CHECK(str_map.size() == 3);
    CHECK(str_map.contains(std::string_view("alpha")));
    CHECK(*str_map.get_ptr(std::string_view("beta")) == 2);
    CHECK(str_map.find(std::string_view("missing")) == str_map.end());
    CHECK(str_map.erase(std::string_view("beta")) == 1);
    CHECK(!str_map.contains("beta"));
    CHECK(str_map.size() == 2);

    // Heavy churn (insert + erase + reinsert) checking tombstone management & oracle parity
    lattix::FlatHashMap<int, int> fm;
    std::map<int, int> oracle;
    std::mt19937 rng(12345);
    for (int step = 0; step < 8000; ++step) {
        int key = static_cast<int>(rng() % 2000);
        int op = static_cast<int>(rng() % 10);
        if (op < 6) {
            int val = step;
            fm.insert_or_assign(key, val);
            oracle[key] = val;
        } else if (op < 9) {
            size_t e1 = fm.erase(key);
            size_t e2 = oracle.erase(key);
            CHECK(e1 == e2);
        } else {
            auto it = fm.find(key);
            auto oit = oracle.find(key);
            CHECK((it == fm.end()) == (oit == oracle.end()));
            if (it != fm.end()) {
                CHECK(it->second == oit->second);
            }
        }
    }
    CHECK(fm.size() == oracle.size());
    for (const auto& [k, v] : oracle) {
        const int* p = fm.get_ptr(k);
        CHECK(p != nullptr && *p == v);
    }

    // Copy & move semantics
    auto fm_copy = fm;
    CHECK(fm_copy.size() == fm.size());
    for (const auto& [k, v] : fm_copy) {
        CHECK(oracle.at(k) == v);
    }
    auto fm_moved = std::move(fm_copy);
    CHECK(fm_moved.size() == oracle.size());
    fm_moved.clear();
    CHECK(fm_moved.empty());

    // FlatHashSet
    lattix::FlatHashSet<std::string> fset;
    CHECK(fset.insert("one").second);
    CHECK(!fset.insert("one").second);
    CHECK(fset.insert("two").second);
    CHECK(fset.contains(std::string_view("one")));
    CHECK(fset.erase(std::string_view("one")) == 1);
    CHECK(!fset.contains("one"));
    CHECK(fset.size() == 1);

    // ChunkedMultiMap (span many chunks & multiple slabs + non-trivial string values)
    lattix::ChunkedMultiMap<int, std::string> mm1;
    std::map<int, std::vector<std::string>> mm_oracle;
    for (int k = 0; k < 400; ++k) {
        int count = (k == 0) ? 120 : (k % 15 + 1);
        for (int j = 0; j < count; ++j) {
            std::string val = "v_" + std::to_string(k) + "_" + std::to_string(j);
            mm1.insert(k, val);
            mm_oracle[k].push_back(val);
        }
    }
    CHECK(mm1.key_count() == mm_oracle.size());
    for (const auto& [k, expected] : mm_oracle) {
        auto range = mm1.get(k);
        CHECK(static_cast<bool>(range));
        CHECK(range.size() == expected.size());
        std::vector<std::string> got(range.begin(), range.end());
        CHECK(got == expected);
    }
    CHECK(!mm1.get(999999));

    // Copy & merge_from (both chunked and flat CSR bulk-built)
    lattix::ChunkedMultiMap<int, std::string> mm2;
    mm2.insert(0, "extra_0");
    mm2.insert(5000, "extra_5000");
    auto mm1_copy = mm1;
    mm1_copy.merge_from(mm2);
    CHECK(mm2.empty());
    CHECK(mm1_copy.get(0).size() == 121);
    CHECK(mm1_copy.get(5000).size() == 1);

    // Flat CSR bulk build + direct for_each + small-to-large merge_from
    lattix::ChunkedMultiMap<uint32_t, uint32_t> bulk_mm;
    std::vector<std::pair<uint32_t, uint32_t>> pairs;
    for (uint32_t i = 0; i < 600; ++i) {
        pairs.emplace_back(i % 40, i);
    }
    bulk_mm.build_bulk(
        pairs.size(),
        [&](size_t i) { return pairs[i].first; },
        [&](size_t i) { return pairs[i].second; });
    CHECK(bulk_mm.size() == 600);
    CHECK(bulk_mm.key_count() == 40);
    std::vector<uint32_t> got_k7;
    bulk_mm.for_each(uint32_t{7}, [&](uint32_t v) { got_k7.push_back(v); });
    CHECK(got_k7.size() == 15);
    lattix::ChunkedMultiMap<uint32_t, uint32_t> small_mm;
    small_mm.insert(7u, 9999u);
    small_mm.merge_from(bulk_mm); // small-to-large swap!
    CHECK(bulk_mm.empty());
    CHECK(small_mm.size() == 601);
    CHECK(small_mm.get(7u).size() == 16);
}

// ============================================================================
// 3. B+Tree, Leapfrog Triejoin, and SIMD Intersection tests
// ============================================================================
void test_btree_leapfrog_simd() {
    // 3a. SIMD sorted intersection vs scalar oracle
    {
        std::mt19937 rng(777);
        std::vector<size_t> sizes = {0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 63, 64, 65, 250, 1000};
        for (size_t na : sizes) {
            for (size_t nb : {size_t{0}, size_t{1}, size_t{4}, size_t{8}, size_t{19}, size_t{300}}) {
                std::vector<uint32_t> a, b;
                uint32_t cur = 0;
                for (size_t i = 0; i < na; ++i) {
                    cur += 1 + (rng() % 5);
                    a.push_back(cur);
                }
                cur = 0;
                for (size_t i = 0; i < nb; ++i) {
                    cur += 1 + (rng() % 5);
                    b.push_back(cur);
                }
                std::vector<uint32_t> out_simd(std::min(na, nb) + 1, 0);
                std::vector<uint32_t> out_scalar(std::min(na, nb) + 1, 0);
                size_t n1 = lattix::simd::intersect_sorted_u32(a.data(), na, b.data(), nb, out_simd.data());
                size_t n2 = lattix::simd::intersect_sorted_u32_scalar(a.data(), na, b.data(), nb, out_scalar.data());
                CHECK(n1 == n2);
                out_simd.resize(n1);
                out_scalar.resize(n2);
                CHECK(out_simd == out_scalar);
            }
        }

        // Signed int32 including extremes and negative values
        std::vector<int32_t> sa = {std::numeric_limits<int32_t>::min(), -100, -50, -3, -1, 0, 2, 5, 10, 11, 12, 13, 14, 15, std::numeric_limits<int32_t>::max()};
        std::vector<int32_t> sb = {std::numeric_limits<int32_t>::min(), -99, -50, -2, -1, 0, 1, 5, 9, 11, 13, 15, 100, std::numeric_limits<int32_t>::max()};
        std::vector<int32_t> out_simd(sa.size()), out_scalar(sa.size());
        size_t n1 = lattix::simd::intersect_sorted_i32(sa.data(), sa.size(), sb.data(), sb.size(), out_simd.data());
        size_t n2 = lattix::simd::intersect_sorted_i32_scalar(sa.data(), sa.size(), sb.data(), sb.size(), out_scalar.data());
        CHECK(n1 == n2);
        out_simd.resize(n1);
        out_scalar.resize(n2);
        CHECK(out_simd == out_scalar);
    }

    // 3b. BTreeSet randomized parity with std::set (small leaf/inner cap to force deep splits)
    {
        lattix::BTreeSet<int, std::less<int>, 8, 8> bt;
        std::set<int> oracle;
        std::mt19937 rng(4242);
        for (int i = 0; i < 3000; ++i) {
            int x = static_cast<int>(rng() % 2000) - 1000;
            bool r1 = bt.insert(x).second;
            bool r2 = oracle.insert(x).second;
            CHECK(r1 == r2);
        }
        CHECK(bt.size() == oracle.size());

        // Forward iteration parity
        std::vector<int> v1(bt.begin(), bt.end());
        std::vector<int> v2(oracle.begin(), oracle.end());
        CHECK(v1 == v2);

        // Reverse iteration parity
        std::vector<int> rev1;
        for (auto it = bt.end(); it != bt.begin();) {
            --it;
            rev1.push_back(*it);
        }
        std::vector<int> rev2(oracle.rbegin(), oracle.rend());
        CHECK(rev1 == rev2);

        // lower_bound & upper_bound parity
        for (int q = -1005; q <= 1005; q += 7) {
            auto lb1 = bt.lower_bound(q);
            auto lb2 = oracle.lower_bound(q);
            CHECK((lb1 == bt.end()) == (lb2 == oracle.end()));
            if (lb1 != bt.end()) CHECK(*lb1 == *lb2);

            auto ub1 = bt.upper_bound(q);
            auto ub2 = oracle.upper_bound(q);
            CHECK((ub1 == bt.end()) == (ub2 == oracle.end()));
            if (ub1 != bt.end()) CHECK(*ub1 == *ub2);
        }

        // Erase subset
        for (int x = -500; x <= 500; x += 3) {
            CHECK(bt.erase(x) == oracle.erase(x));
        }
        CHECK(bt.size() == oracle.size());
        std::vector<int> after1(bt.begin(), bt.end());
        std::vector<int> after2(oracle.begin(), oracle.end());
        CHECK(after1 == after2);

        // Copy & move
        auto bt_copy = bt;
        CHECK(std::vector<int>(bt_copy.begin(), bt_copy.end()) == after2);
        auto bt_moved = std::move(bt_copy);
        CHECK(std::vector<int>(bt_moved.begin(), bt_moved.end()) == after2);

        // O(N) bottom-up bulk assign_sorted_unique parity
        lattix::BTreeSet<int, std::less<int>, 8, 8> bt_bulk;
        bt_bulk.assign_sorted_unique(after2.data(), after2.size());
        CHECK(bt_bulk.size() == after2.size());
        CHECK(std::vector<int>(bt_bulk.begin(), bt_bulk.end()) == after2);
        for (int q = -1005; q <= 1005; q += 11) {
            auto lb1 = bt_bulk.lower_bound(q);
            auto lb2 = oracle.lower_bound(q);
            CHECK((lb1 == bt_bulk.end()) == (lb2 == oracle.end()));
            if (lb1 != bt_bulk.end()) CHECK(*lb1 == *lb2);
        }

        // 3-way & 4-way SliceCursor NEON SIMD + contiguous integer domain fast path
        std::vector<uint32_t> dense_dom(2000);
        for (uint32_t i = 0; i < 2000; ++i) dense_dom[i] = i;
        std::vector<uint32_t> sp1, sp2, sp3;
        for (uint32_t i = 0; i < 2000; ++i) {
            if (i % 2 == 0) sp1.push_back(i);
            if (i % 3 == 0) sp2.push_back(i);
            if (i % 5 == 0) sp3.push_back(i);
        }
        lattix::SliceCursor<uint32_t> sc_d(dense_dom), sc_1(sp1), sc_2(sp2), sc_3(sp3);
        std::vector<uint32_t> got_4way;
        lattix::leapfrog_intersect([&](uint32_t x) { got_4way.push_back(x); }, sc_d, sc_1, sc_2, sc_3);
        std::vector<uint32_t> exp_4way;
        for (uint32_t i = 0; i < 2000; i += 30) exp_4way.push_back(i);
        CHECK(got_4way == exp_4way);
    }

    // 3c. BTreeMap parity with std::map
    {
        lattix::BTreeMap<int, std::string> bm;
        std::map<int, std::string> om;
        for (int i = 0; i < 500; ++i) {
            int k = (i * 73) % 317;
            std::string v = "val_" + std::to_string(i);
            bm.insert_or_assign(k, v);
            om[k] = v;
        }
        CHECK(bm.size() == om.size());
        for (const auto& [k, v] : om) {
            const std::string* p = bm.get_ptr(k);
            CHECK(p != nullptr && *p == v);
        }
        for (int k = 0; k < 100; k += 2) {
            CHECK(bm.erase(k) == om.erase(k));
        }
        CHECK(bm.size() == om.size());
    }

    // 3d. btree_intersect_simd & multi-way Leapfrog intersection
    {
        lattix::BTreeSet<uint32_t> t1, t2, t3;
        std::set<uint32_t> s1, s2, s3;
        std::mt19937 rng(999);
        for (int i = 0; i < 1200; ++i) {
            uint32_t v = rng() % 1500;
            t1.insert(v); s1.insert(v);
        }
        for (int i = 0; i < 1200; ++i) {
            uint32_t v = rng() % 1500;
            t2.insert(v); s2.insert(v);
        }
        for (int i = 0; i < 1200; ++i) {
            uint32_t v = rng() % 1500;
            t3.insert(v); s3.insert(v);
        }

        // 2-way SIMD BTree intersection
        std::vector<uint32_t> simd_res, oracle_2;
        lattix::btree_intersect_simd(t1, t2, [&](uint32_t x) { simd_res.push_back(x); });
        std::set_intersection(s1.begin(), s1.end(), s2.begin(), s2.end(), std::back_inserter(oracle_2));
        CHECK(simd_res == oracle_2);

        // 3-way Leapfrog intersection (homogeneous cursors)
        auto c1 = t1.cursor();
        auto c2 = t2.cursor();
        auto c3 = t3.cursor();
        std::vector<uint32_t> lf_res, oracle_3;
        lattix::leapfrog_intersect([&](uint32_t x) { lf_res.push_back(x); }, c1, c2, c3);
        std::set_intersection(oracle_2.begin(), oracle_2.end(), s3.begin(), s3.end(), std::back_inserter(oracle_3));
        CHECK(lf_res == oracle_3);

        // Heterogeneous Leapfrog intersection (BTreeCursor + SliceCursor)
        std::vector<uint32_t> vec3(s3.begin(), s3.end());
        auto hc1 = t1.cursor();
        lattix::SliceCursor<uint32_t> sc3(vec3);
        std::vector<uint32_t> het_res, oracle_13;
        lattix::leapfrog_intersect([&](uint32_t x) { het_res.push_back(x); }, hc1, sc3);
        std::set_intersection(s1.begin(), s1.end(), s3.begin(), s3.end(), std::back_inserter(oracle_13));
        CHECK(het_res == oracle_13);

        // Early termination (emit returns false)
        auto ec1 = t1.cursor();
        auto ec2 = t2.cursor();
        size_t emitted = 0;
        lattix::leapfrog_intersect([&](uint32_t) -> bool {
            ++emitted;
            return emitted < 5;
        }, ec1, ec2);
        CHECK(emitted == std::min<size_t>(5, oracle_2.size()));
    }

    // 3e. WCOJ Leapfrog Triejoin Triangle Query: R(x,y), S(y,z), T(x,z)
    {
        using Edge = std::tuple<uint32_t, uint32_t>;
        lattix::BTreeSet<Edge, std::less<Edge>, 8, 8> R, S, T;
        std::set<Edge> r_set, s_set, t_set;
        std::mt19937 rng(2026);
        constexpr uint32_t N = 45;
        for (int i = 0; i < 320; ++i) {
            Edge e{rng() % N, rng() % N};
            R.insert(e); r_set.insert(e);
        }
        for (int i = 0; i < 320; ++i) {
            Edge e{rng() % N, rng() % N};
            S.insert(e); s_set.insert(e);
        }
        for (int i = 0; i < 320; ++i) {
            Edge e{rng() % N, rng() % N};
            T.insert(e); t_set.insert(e);
        }

        // Brute-force oracle
        std::vector<std::tuple<uint32_t, uint32_t, uint32_t>> oracle_tris;
        for (const auto& [x, y] : r_set) {
            for (const auto& [y2, z] : s_set) {
                if (y == y2 && t_set.contains({x, z})) {
                    oracle_tris.emplace_back(x, y, z);
                }
            }
        }
        std::sort(oracle_tris.begin(), oracle_tris.end());

        // WCOJ 3-level Leapfrog Triejoin using BTreeTrieCursor
        std::vector<std::tuple<uint32_t, uint32_t, uint32_t>> wcoj_tris;
        auto rx = lattix::make_trie_cursor<0>(R);
        auto tx = lattix::make_trie_cursor<0>(T);
        lattix::leapfrog_intersect([&](uint32_t x) {
            auto ry = lattix::make_trie_cursor<1>(R, std::make_tuple(x));
            auto sy = lattix::make_trie_cursor<0>(S);
            lattix::leapfrog_intersect([&](uint32_t y) {
                auto sz = lattix::make_trie_cursor<1>(S, std::make_tuple(y));
                auto tz = lattix::make_trie_cursor<1>(T, std::make_tuple(x));
                lattix::leapfrog_intersect([&](uint32_t z) {
                    wcoj_tris.emplace_back(x, y, z);
                }, sz, tz);
            }, ry, sy);
        }, rx, tx);

        CHECK(wcoj_tris == oracle_tris);
        CHECK(!wcoj_tris.empty());
    }
}

// ============================================================================
// 4. RelIndex, LatticeIndex, RelIndexCombined, CRelIndex, CLatticeIndex tests
// ============================================================================
void test_rel_indices() {
    lattix::RelIndex<int, int> total_idx, delta_idx, new_idx;
    total_idx.index_insert(1, 10);
    total_idx.index_insert(1, 20);
    delta_idx.index_insert(1, 30);
    delta_idx.index_insert(2, 40);
    new_idx.index_insert(3, 50);

    auto combined = lattix::make_combined(total_idx, delta_idx);
    CHECK(!combined.is_empty());
    std::vector<int> vals1;
    for (int v : combined.index_get(1)) vals1.push_back(v);
    std::sort(vals1.begin(), vals1.end());
    CHECK((vals1 == std::vector<int>{10, 20, 30}));

    lattix::RelIndex<int, int>::merge_delta_to_total_new_to_delta(new_idx, delta_idx, total_idx);
    CHECK(new_idx.is_empty());
    CHECK(delta_idx.size() == 1);
    CHECK(total_idx.size() == 4);
    CHECK(total_idx.index_get(2).size() == 1);

    // RelFullIndex
    lattix::RelFullIndex<std::pair<int, int>, size_t> full;
    CHECK(full.insert_if_not_present({1, 2}, 0));
    CHECK(!full.insert_if_not_present({1, 2}, 1));
    CHECK(full.contains_key(std::pair<int, int>{1, 2}));
    CHECK(*full.get(std::pair<int, int>{1, 2}) == 0);

    // RelNoIndex
    lattix::RelNoIndex<int> no_idx;
    no_idx.index_insert({}, 7);
    no_idx.index_insert(8);
    CHECK(no_idx.size() == 2);
    CHECK(no_idx.index_get().size() == 2);

    // LatticeIndex in-place join_mut (shortest path via Dual<uint32_t>)
    lattix::LatticeIndex<int, lattix::Dual<uint32_t>> lat;
    CHECK(lat.join_insert(1, lattix::Dual<uint32_t>(10)));
    CHECK(!lat.join_insert(1, lattix::Dual<uint32_t>(15))); // 15 is worse (smaller in Dual)
    CHECK(!lat.join_insert(1, lattix::Dual<uint32_t>(10))); // equal
    CHECK(lat.join_insert(1, lattix::Dual<uint32_t>(4)));   // 4 is better (larger in Dual)
    CHECK(lat.get(1)->value == 4);

    lattix::LatticeIndex<int, lattix::Dual<uint32_t>> lat2;
    lat2.join_insert(1, lattix::Dual<uint32_t>(2));
    lat2.join_insert(2, lattix::Dual<uint32_t>(9));
    lattix::LatticeIndex<int, lattix::Dual<uint32_t>>::move_index_contents(lat2, lat);
    CHECK(lat2.empty());
    CHECK(lat.get(1)->value == 2);
    CHECK(lat.get(2)->value == 9);

    // LatticeKeyIndex deduplicates secondary values
    lattix::LatticeKeyIndex<int, size_t> lki;
    lki.index_insert(5, 100);
    lki.index_insert(5, 100);
    lki.index_insert(5, 200);
    CHECK(lki.index_get(5).size() == 2);

    // CRelIndex + CLatticeIndex concurrent insertion + parallel merge
    lattix::ThreadPool pool(4);
    lattix::CRelIndex<int, int> cidx;
    lattix::CLatticeIndex<int, lattix::Dual<uint32_t>> clat;
    pool.parallel_for(0, 1000, [&](size_t i) {
        int key = static_cast<int>(i % 50);
        cidx.c_index_insert(key, static_cast<int>(i));
        clat.c_join_insert(key, lattix::Dual<uint32_t>(static_cast<uint32_t>(1000 - i)));
    });
    cidx.freeze();
    clat.freeze();
    for (int k = 0; k < 50; ++k) {
        CHECK(cidx.index_get(k).size() == 20);
        // Max i for key k in 0..999 is 950 + k -> min (1000 - i) is 50 - k.
        CHECK(clat.get(k)->value == static_cast<uint32_t>(50 - k));
    }
}

// ============================================================================
// 5. ThreadPool & PartitionedDelta (normal + lattice parallel fixpoints)
// ============================================================================
void test_thread_pool_and_partitioned_delta() {
    // Nested parallel_for deadlock-freedom + exception propagation
    lattix::ThreadPool pool(4);
    std::atomic<size_t> sum{0};
    pool.parallel_for(0, 64, [&](size_t i) {
        pool.parallel_for(0, 16, [&](size_t j) {
            sum.fetch_add(i * 16 + j, std::memory_order_relaxed);
        });
    });
    CHECK(sum.load() == (1024ULL * 1023ULL) / 2ULL);

    // parallel_invoke
    int a = 0, b = 0, c = 0;
    pool.parallel_invoke([&] { a = 1; }, [&] { b = 2; }, [&] { c = 3; });
    CHECK(a + b + c == 6);

    // Exception propagation
    bool caught = false;
    try {
        pool.parallel_for(0, 100, [&](size_t i) {
            if (i == 57) throw std::runtime_error("boom");
        });
    } catch (const std::runtime_error& e) {
        caught = (std::string(e.what()) == "boom");
    }
    CHECK(caught);

    // Parallel Transitive Closure via PartitionedRelation
    constexpr uint32_t N = 60;
    std::vector<std::vector<uint32_t>> adj(N);
    std::mt19937 rng(31415);
    std::array<std::array<bool, N>, N> reach_oracle{};
    for (int e = 0; e < 130; ++e) {
        uint32_t u = rng() % N;
        uint32_t v = rng() % N;
        adj[u].push_back(v);
        reach_oracle[u][v] = true;
    }
    for (uint32_t k = 0; k < N; ++k)
        for (uint32_t i = 0; i < N; ++i)
            if (reach_oracle[i][k])
                for (uint32_t j = 0; j < N; ++j)
                    if (reach_oracle[k][j]) reach_oracle[i][j] = true;

    lattix::PartitionedRelation<std::pair<uint32_t, uint32_t>> tc(pool.num_threads());
    for (uint32_t u = 0; u < N; ++u) {
        for (uint32_t v : adj[u]) {
            tc.insert_serial({u, v});
        }
    }
    CHECK(tc.merge_new_into_delta(pool));
    while (!tc.delta_empty()) {
        tc.parallel_for_each_delta(pool, [&](size_t wid, const std::pair<uint32_t, uint32_t>& p) {
            for (uint32_t w : adj[p.second]) {
                tc.insert_new(wid, {p.first, w});
            }
        });
        (void)tc.merge_new_into_delta(pool);
    }

    size_t expected_pairs = 0;
    for (uint32_t i = 0; i < N; ++i) {
        for (uint32_t j = 0; j < N; ++j) {
            if (reach_oracle[i][j]) {
                ++expected_pairs;
                CHECK(tc.contains({i, j}));
            } else {
                CHECK(!tc.contains({i, j}));
            }
        }
    }
    CHECK(tc.total_size() == expected_pairs);

    // Parallel Shortest Path via PartitionedLatticeRelation<uint32_t, Dual<uint32_t>>
    constexpr uint32_t M = 50;
    constexpr uint32_t INF = 1'000'000'000u;
    std::vector<std::vector<std::pair<uint32_t, uint32_t>>> wadj(M);
    for (int e = 0; e < 220; ++e) {
        uint32_t u = rng() % M;
        uint32_t v = rng() % M;
        uint32_t w = 1 + (rng() % 20);
        wadj[u].emplace_back(v, w);
    }

    // Sequential Bellman-Ford oracle from source 0
    std::vector<uint32_t> dist_oracle(M, INF);
    dist_oracle[0] = 0;
    for (uint32_t iter = 0; iter < M; ++iter) {
        for (uint32_t u = 0; u < M; ++u) {
            if (dist_oracle[u] == INF) continue;
            for (auto [v, w] : wadj[u]) {
                if (dist_oracle[u] + w < dist_oracle[v]) {
                    dist_oracle[v] = dist_oracle[u] + w;
                }
            }
        }
    }

    lattix::PartitionedLatticeRelation<uint32_t, lattix::Dual<uint32_t>> sp(pool.num_threads());
    sp.insert_serial(0u, lattix::Dual<uint32_t>(0u));
    CHECK(sp.merge_new_into_delta(pool));
    while (!sp.delta_empty()) {
        sp.parallel_for_each_delta(pool, [&](size_t wid, const uint32_t& u, const lattix::Dual<uint32_t>& d) {
            for (auto [v, w] : wadj[u]) {
                sp.insert_new(wid, v, lattix::Dual<uint32_t>(d.value + w));
            }
        });
        (void)sp.merge_new_into_delta(pool);
    }

    for (uint32_t v = 0; v < M; ++v) {
        const auto* got = sp.get(v);
        if (dist_oracle[v] == INF) {
            CHECK(got == nullptr);
        } else {
            CHECK(got != nullptr && got->value == dist_oracle[v]);
        }
    }
}

// ============================================================================
// 6. Aggregators tests
// ============================================================================
void test_aggregators() {
    std::vector<int> empty;
    std::vector<int> nums = {50, 10, 40, 20, 30};
    std::vector<std::tuple<int>> tup_nums = {{50}, {10}, {40}, {20}, {30}};

    // Empty inputs
    CHECK(lattix::agg::min(empty).empty());
    CHECK(lattix::agg::max(empty).empty());
    CHECK(lattix::agg::mean(empty).empty());
    CHECK(lattix::agg::percentile(50.0)(empty).empty());
    CHECK(*lattix::agg::sum(empty) == 0);
    CHECK(*lattix::agg::count(empty) == 0);
    CHECK(lattix::agg::not_agg(empty).size() == 1);

    // Non-empty plain values
    CHECK(*lattix::agg::min(nums) == 10);
    CHECK(*lattix::agg::max(nums) == 50);
    CHECK(*lattix::agg::sum(nums) == 150);
    CHECK(*lattix::agg::count(nums) == 5);
    CHECK(*lattix::agg::mean(nums) == 30.0);
    CHECK(*lattix::agg::percentile(0.0)(nums) == 10);
    CHECK(*lattix::agg::percentile(50.0)(nums) == 30);
    CHECK(*lattix::agg::percentile(99.9)(nums) == 50);
    CHECK(*lattix::agg::percentile(100.0)(nums) == 50);
    CHECK(lattix::agg::not_agg(nums).empty());
    CHECK(lattix::agg::not_(nums).empty());

    // 1-tuple inputs (matching Rust Ascent's (&N,) convention)
    CHECK(*lattix::agg::min(tup_nums) == 10);
    CHECK(*lattix::agg::max(tup_nums) == 50);
    CHECK(*lattix::agg::sum(tup_nums) == 150);
    CHECK(*lattix::agg::count(tup_nums) == 5);
    CHECK(*lattix::agg::mean(tup_nums) == 30.0);
    CHECK(*lattix::agg::percentile(20.0)(tup_nums) == 20);

    // Custom callable via invoke_aggregator (returning std::optional and std::vector)
    auto second_largest = [](const auto& r) -> std::optional<int> {
        std::vector<int> v(r.begin(), r.end());
        if (v.size() < 2) return std::nullopt;
        std::sort(v.begin(), v.end());
        return v[v.size() - 2];
    };
    auto r_opt = lattix::agg::invoke_aggregator(second_largest, nums);
    CHECK(r_opt.has_value() && *r_opt == 40);

    auto top2 = [](const auto& r) -> std::vector<int> {
        std::vector<int> v(r.begin(), r.end());
        std::sort(v.begin(), v.end(), std::greater<>{});
        if (v.size() > 2) v.resize(2);
        return v;
    };
    auto r_vec = lattix::agg::invoke_aggregator(top2, nums);
    CHECK((r_vec == std::vector<int>{50, 40}));
}

// ============================================================================
// 7. Timing, Timeout, and Extract Hooks tests
// ============================================================================
struct CustomBox {
    int inner = 0;
};
struct CustomBoxTag {};

} // namespace

template <>
struct lattix::Extractor<CustomBoxTag, CustomBox> {
    static const int* apply(const CustomBox& b) noexcept { return &b.inner; }
};

namespace {

void test_timing_and_extract() {
    // Timing & summary formatting
    lattix::RuntimeStats stats;
    auto& scc0 = stats.ensure_scc(0, "reach");
    {
        lattix::ScopedSccTimer s_guard(scc0);
        auto& r0 = scc0.ensure_rule(0, "reach(x,z) <-- reach(x,y), edge(y,z)");
        lattix::ScopedRuleTimer r_guard(r0);
        scc0.iterations = 3;
    }
    std::string summary = stats.scc_times_summary();
    CHECK(summary.find("SCC 0") != std::string::npos);
    CHECK(summary.find("reach") != std::string::npos);

    std::string sizes = lattix::format_relation_sizes_summary({{"edge", 10}, {"path", 45}});
    CHECK(sizes.find("edge: 10") != std::string::npos);
    CHECK(sizes.find("total_tuples: 55") != std::string::npos);

    // Timeout helper
    CHECK(!lattix::Deadline::none().expired());
    int steps = 0;
    bool finished = lattix::run_timeout_loop(lattix::Deadline::none(), [&]() {
        return ++steps < 5;
    });
    CHECK(finished && steps == 5);

    auto short_dl = lattix::Deadline::after(std::chrono::milliseconds(5));
    bool timed_out = !lattix::run_timeout_loop(short_dl, []() {
        std::this_thread::sleep_for(std::chrono::milliseconds(2));
        return true;
    });
    CHECK(timed_out);

    // Extract hooks
    std::optional<int> opt_some = 42;
    std::optional<int> opt_none = std::nullopt;
    CHECK(lattix::extract_some(opt_some) != nullptr && *lattix::extract_some(opt_some) == 42);
    CHECK(lattix::extract_some(opt_none) == nullptr);
    CHECK(lattix::match_none(opt_none) && !lattix::match_none(opt_some));

    std::variant<int, std::string> var = std::string("abc");
    CHECK(lattix::extract_variant<int>(var) == nullptr);
    CHECK(lattix::extract_variant<std::string>(var) != nullptr &&
          *lattix::extract_variant<std::string>(var) == "abc");

    lattix::Dual<int> d(99);
    CHECK(*lattix::extract_dual(d) == 99);

    lattix::OrdLattice<int> ol(7);
    CHECK(*lattix::extract_ord_lattice(ol) == 7);

    auto cp_c = lattix::ConstProp<int>::constant(12);
    auto cp_t = lattix::ConstProp<int>::top();
    auto cp_b = lattix::ConstProp<int>::bottom();
    CHECK(lattix::extract_constant(cp_c) != nullptr && *lattix::extract_constant(cp_c) == 12);
    CHECK(lattix::extract_constant(cp_t) == nullptr);
    CHECK(lattix::match_top(cp_t) && !lattix::match_top(cp_c));
    CHECK(lattix::match_bottom(cp_b) && !lattix::match_bottom(cp_c));

    CustomBox cb{555};
    CHECK(*lattix::extract<CustomBoxTag>(cb) == 555);
}

// ============================================================================
// 8. Complete Algebraic Lattice Law Verification
// ============================================================================
template <typename T>
bool lattice_eq(const T& a, const T& b) {
    return lattix::lattice_partial_cmp(a, b) == std::partial_ordering::equivalent;
}

template <lattix::Lattice T>
void check_lattice_laws(const std::vector<T>& samples) {
    for (size_t i = 0; i < samples.size(); ++i) {
        const T& a = samples[i];
        // Reflexivity & idempotency
        CHECK(lattix::lattice_partial_cmp(a, a) == std::partial_ordering::equivalent);
        CHECK(lattice_eq(lattix::join(a, a), a));
        CHECK(lattice_eq(lattix::meet(a, a), a));
        {
            T x = a;
            CHECK(!lattix::join_mut(x, a));
            CHECK(lattice_eq(x, a));
            CHECK(!lattix::meet_mut(x, a));
            CHECK(lattice_eq(x, a));
        }

        for (size_t j = 0; j < samples.size(); ++j) {
            const T& b = samples[j];
            const T jab = lattix::join(a, b);
            const T jba = lattix::join(b, a);
            const T mab = lattix::meet(a, b);
            const T mba = lattix::meet(b, a);

            // Commutativity
            CHECK(lattice_eq(jab, jba));
            CHECK(lattice_eq(mab, mba));

            // Absorption
            CHECK(lattice_eq(lattix::join(a, mab), a));
            CHECK(lattice_eq(lattix::meet(a, jab), a));

            // join_mut / meet_mut change-flag exactness
            {
                T x = a;
                bool changed = lattix::join_mut(x, b);
                CHECK(lattice_eq(x, jab));
                CHECK(changed == !lattice_eq(a, jab));
            }
            {
                T x = a;
                bool changed = lattix::meet_mut(x, b);
                CHECK(lattice_eq(x, mab));
                CHECK(changed == !lattice_eq(a, mab));
            }

            // Partial order consistency: a <= b <=> join(a,b) == b <=> meet(a,b) == a
            const auto ord = lattix::lattice_partial_cmp(a, b);
            const bool leq = (ord == std::partial_ordering::less ||
                              ord == std::partial_ordering::equivalent);
            const bool geq = (ord == std::partial_ordering::greater ||
                              ord == std::partial_ordering::equivalent);
            CHECK(leq == lattice_eq(jab, b));
            CHECK(leq == lattice_eq(mab, a));
            CHECK(geq == lattice_eq(jab, a));
            CHECK(geq == lattice_eq(mab, b));

            // Antisymmetry of partial_cmp
            const auto rev = lattix::lattice_partial_cmp(b, a);
            if (ord == std::partial_ordering::less) CHECK(rev == std::partial_ordering::greater);
            if (ord == std::partial_ordering::greater) CHECK(rev == std::partial_ordering::less);
            if (ord == std::partial_ordering::equivalent) CHECK(rev == std::partial_ordering::equivalent);
            if (ord == std::partial_ordering::unordered) CHECK(rev == std::partial_ordering::unordered);

            // Associativity on triples
            for (size_t k = 0; k < samples.size(); ++k) {
                const T& c = samples[k];
                CHECK(lattice_eq(lattix::join(jab, c), lattix::join(a, lattix::join(b, c))));
                CHECK(lattice_eq(lattix::meet(mab, c), lattix::meet(a, lattix::meet(b, c))));
            }
        }
    }
}

template <lattix::BoundedLattice T>
void check_bounded_laws(const std::vector<T>& samples) {
    check_lattice_laws<T>(samples);
    const T bot = lattix::lattice_bottom<T>();
    const T top = lattix::lattice_top<T>();
    CHECK(lattix::lattice_partial_cmp(bot, top) == std::partial_ordering::less ||
          lattix::lattice_partial_cmp(bot, top) == std::partial_ordering::equivalent);
    for (const T& a : samples) {
        CHECK(lattice_eq(lattix::join(a, bot), a));
        CHECK(lattice_eq(lattix::meet(a, top), a));
        CHECK(lattice_eq(lattix::join(a, top), top));
        CHECK(lattice_eq(lattix::meet(a, bot), bot));
    }
}

void test_lattices() {
    // Primitives
    check_bounded_laws<bool>({false, true});
    check_bounded_laws<int32_t>({std::numeric_limits<int32_t>::min(), -10, 0, 7, std::numeric_limits<int32_t>::max()});
    check_bounded_laws<uint32_t>({0u, 1u, 42u, std::numeric_limits<uint32_t>::max()});
    check_bounded_laws<int64_t>({std::numeric_limits<int64_t>::min(), -1, 0, 99, std::numeric_limits<int64_t>::max()});

    // std::optional
    check_bounded_laws<std::optional<uint32_t>>({std::nullopt, 0u, 5u, 100u, std::numeric_limits<uint32_t>::max()});

    // Set<int>
    using S = lattix::Set<int>;
    std::vector<S> sets = {S{}, S{1}, S{2}, S{1, 2}, S{2, 3}, S{1, 2, 3}};
    check_lattice_laws<S>(sets);
    CHECK((S{1, 2} <=> S{2, 3}) == std::partial_ordering::unordered);

    // std::optional<Set<int>>
    check_lattice_laws<std::optional<S>>({std::nullopt, S{}, S{1}, S{2}, S{1, 2}});

    // Dual<T>
    check_bounded_laws<lattix::Dual<uint32_t>>({
        lattix::Dual<uint32_t>(0u),
        lattix::Dual<uint32_t>(5u),
        lattix::Dual<uint32_t>(42u),
        lattix::Dual<uint32_t>::bottom(),
        lattix::Dual<uint32_t>::top(),
    });
    CHECK(lattix::Dual(2) < lattix::Dual(1));
    CHECK(lattix::join(lattix::Dual(10), lattix::Dual(3)) == lattix::Dual(3));
    check_lattice_laws<lattix::Dual<S>>({
        lattix::Dual<S>(S{}),
        lattix::Dual<S>(S{1}),
        lattix::Dual<S>(S{2}),
        lattix::Dual<S>(S{1, 2}),
    });

    // OrdLattice<T>
    check_lattice_laws<lattix::OrdLattice<std::string>>({
        lattix::OrdLattice<std::string>("a"),
        lattix::OrdLattice<std::string>("b"),
        lattix::OrdLattice<std::string>("c"),
    });

    // BoundedSet<2, int>
    using BS2 = lattix::BoundedSet<2, int>;
    std::vector<BS2> bsets = {
        BS2::bottom(),
        BS2::singleton(1),
        BS2::singleton(2),
        BS2::from_set(S{1, 2}),
        BS2::from_set(S{2, 3}),
        BS2::top(),
    };
    check_bounded_laws<BS2>(bsets);
    {
        auto b = BS2::from_set(S{1, 2});
        CHECK(b.join_mut(BS2::singleton(3)));
        CHECK(b.is_top());
        CHECK(b.contains(999));
        CHECK(!b.count().has_value());
    }

    // ConstProp<int>
    using CP = lattix::ConstProp<int>;
    check_bounded_laws<CP>({CP::bottom(), CP::constant(1), CP::constant(2), CP::constant(3), CP::top()});
    CHECK((CP::constant(1) <=> CP::constant(2)) == std::partial_ordering::unordered);

    // Product<A, B> and Product<std::array<uint32_t, 3>>
    using P2 = lattix::Product<uint32_t, lattix::Dual<uint32_t>>;
    check_bounded_laws<P2>({
        P2::bottom(),
        P2(1u, lattix::Dual(10u)),
        P2(2u, lattix::Dual(10u)),
        P2(1u, lattix::Dual(5u)),
        P2(2u, lattix::Dual(5u)),
        P2::top(),
    });
    CHECK((lattix::Product(1, 4) <=> lattix::Product(2, 3)) == std::partial_ordering::unordered);
    {
        auto p = lattix::Product(1, 3);
        auto q = lattix::Product(0, 10);
        CHECK(lattix::join(p, q) == lattix::Product(1, 10));
        CHECK(lattix::meet(p, q) == lattix::Product(0, 3));
        // Structured bindings check
        auto [x, y] = p.values;
        CHECK(x == 1 && y == 3);
    }

    using PA = lattix::Product<std::array<uint32_t, 3>>;
    check_bounded_laws<PA>({
        PA::bottom(),
        PA(std::array<uint32_t, 3>{1, 2, 3}),
        PA(std::array<uint32_t, 3>{1, 3, 2}),
        PA(std::array<uint32_t, 3>{2, 3, 4}),
        PA::top(),
    });

    // TupleLattice & raw std::tuple
    using TL = lattix::TupleLattice<int, int>;
    check_bounded_laws<TL>({TL::bottom(), TL(1, 4), TL(2, 3), TL(2, 5), TL::top()});
    CHECK(TL(1, 4) < TL(2, 3)); // lexicographical!
    check_bounded_laws<std::tuple<int, int>>({
        lattix::lattice_bottom<std::tuple<int, int>>(),
        {1, 4},
        {2, 3},
        lattix::lattice_top<std::tuple<int, int>>(),
    });
    check_bounded_laws<std::tuple<>>({std::tuple<>{}});

    // std::shared_ptr<Set<int>> Copy-on-Write semantics
    {
        auto sp1 = std::make_shared<S>(S{1, 2});
        auto sp1_alias = sp1; // use_count == 2
        auto sp2 = std::make_shared<S>(S{2, 3}); // incomparable!
        CHECK(sp1.use_count() == 2);
        CHECK(lattix::join_mut(sp1, sp2));
        // sp1 must have CoW-cloned so sp1_alias is untouched!
        CHECK((*sp1 == S{1, 2, 3}));
        CHECK((*sp1_alias == S{1, 2}));
        CHECK(sp1.get() != sp1_alias.get());

        // When sp_small < sp_big, pointer adopts sp_big with zero clone!
        auto sp_small = std::make_shared<S>(S{1});
        auto sp_big = std::make_shared<S>(S{1, 2});
        const S* big_ptr = sp_big.get();
        CHECK(lattix::join_mut(sp_small, sp_big));
        CHECK(sp_small.get() == big_ptr);

        // Full laws for shared_ptr<Set<int>>
        std::vector<std::shared_ptr<S>> sp_samples = {
            std::make_shared<S>(S{}),
            std::make_shared<S>(S{1}),
            std::make_shared<S>(S{2}),
            std::make_shared<S>(S{1, 2}),
        };
        check_lattice_laws<std::shared_ptr<S>>(sp_samples);
    }

    // std::unique_ptr<int32_t> & std::unique_ptr<Set<int>>
    {
        auto u1 = std::make_unique<S>(S{1, 2});
        auto u2 = std::make_unique<S>(S{2, 3});
        CHECK(lattix::join_mut(u1, std::move(u2)));
        CHECK((*u1 == S{1, 2, 3}));

        auto u3 = std::make_unique<S>(S{2, 4});
        CHECK(lattix::meet_mut(u1, std::move(u3)));
        CHECK((*u1 == S{2}));

        auto ub = lattix::lattice_bottom<std::unique_ptr<int32_t>>();
        auto ut = lattix::lattice_top<std::unique_ptr<int32_t>>();
        CHECK(*ub == std::numeric_limits<int32_t>::min());
        CHECK(*ut == std::numeric_limits<int32_t>::max());
    }
}

// ============================================================================
// 9. Perf-v4 Runtime Primitives: parallel_for_key, 2-tier ChunkedMultiMap,
//    for_each_until, FlatHashSet::insert_bool / for_each_fast_until / parallel_for_each,
//    PartitionedDelta::has_any, ThreadPool::is_parallel_context, multi-arity TupleHash
// ============================================================================
void test_v4_runtime_primitives() {
    auto& pool = lattix::ThreadPool::global();
    CHECK(!lattix::ThreadPool::is_parallel_context());

    // 1. ThreadPool::is_parallel_context() inside parallel_for
    {
        std::atomic<size_t> in_ctx{0};
        pool.parallel_for(0, 64, [&](size_t, size_t) {
            if (lattix::ThreadPool::is_parallel_context()) {
                in_ctx.fetch_add(1, std::memory_order_relaxed);
            }
        }, 1);
        CHECK(in_ctx.load() == 64);
        CHECK(!lattix::ThreadPool::is_parallel_context());
    }

    // 2. PartitionedDelta::has_any() + O(1) empty fast path
    {
        lattix::PartitionedDelta<uint32_t, 16> pd(4);
        CHECK(!pd.has_any());
        CHECK(pd.empty());
        CHECK(pd.total_size() == 0);
        pd.push(0, 42u);
        CHECK(pd.has_any());
        CHECK(!pd.empty());
        CHECK(pd.total_size() == 1);
        pd.clear();
        CHECK(!pd.has_any());
        CHECK(pd.empty());
        CHECK(pd.total_size() == 0);
    }

    // 3. FlatHashSet::insert_bool, for_each_fast, for_each_fast_until, parallel_for_each
    {
        lattix::FlatHashSet<std::tuple<uint32_t, uint32_t, uint32_t>> s;
        for (uint32_t i = 0; i < 600; ++i) {
            CHECK(s.insert_bool(std::tuple<uint32_t, uint32_t, uint32_t>{i, i * 2, i * 3}));
            CHECK(!s.insert_bool(std::tuple<uint32_t, uint32_t, uint32_t>{i, i * 2, i * 3}));
        }
        CHECK(s.size() == 600);

        size_t fast_cnt = 0;
        s.for_each_fast([&](const auto&) { ++fast_cnt; });
        CHECK(fast_cnt == 600);

        size_t early_cnt = 0;
        bool stopped = s.for_each_fast_until([&](const auto&) {
            ++early_cnt;
            return early_cnt == 17;
        });
        CHECK(stopped && early_cnt == 17);

        size_t never_cnt = 0;
        bool not_stopped = s.for_each_fast_until([&](const auto&) {
            ++never_cnt;
            return false;
        });
        CHECK(!not_stopped && never_cnt == 600);

        std::atomic<uint64_t> par_sum{0};
        s.parallel_for_each(pool, [&](size_t, const auto& t) {
            par_sum.fetch_add(std::get<0>(t), std::memory_order_relaxed);
        }, 64);
        CHECK(par_sum.load() == 599ULL * 600ULL / 2ULL);
    }

    // 4. ChunkedMultiMap: build_bulk (n=0,1,40,400), 2-tier SmallChunk->BigChunk promotion,
    //    for_each_until, parallel_for_key (serial fallback, flat CSR, chunked, mixed), merge_from_filtered
    {
        using MM = lattix::ChunkedMultiMap<uint32_t, std::tuple<uint32_t, uint32_t>>;
        MM mm;

        // build_bulk n=0, n=1, n=40 (<=64 stack path), n=400 (general CSR path)
        mm.build_bulk(0, [](size_t) { return 0u; }, [](size_t) { return std::tuple{0u, 0u}; });
        CHECK(mm.empty());

        mm.build_bulk(1, [](size_t) { return 7u; }, [](size_t) { return std::tuple{1u, 2u}; });
        CHECK(mm.size() == 1 && mm.key_count() == 1);

        mm.build_bulk(
            40,
            [](size_t i) { return static_cast<uint32_t>(i % 5); },
            [](size_t i) { return std::tuple{static_cast<uint32_t>(i), static_cast<uint32_t>(i * 10)}; });
        CHECK(mm.size() == 40 && mm.key_count() == 5);

        // Hot flat CSR bucket (key 4 has 1200 values) + small bucket (key 9 has 10 values)
        std::vector<std::pair<uint32_t, std::tuple<uint32_t, uint32_t>>> rows;
        for (uint32_t i = 0; i < 1200; ++i) rows.push_back({4u, {i, i + 1}});
        for (uint32_t i = 0; i < 10; ++i) rows.push_back({9u, {i, i + 1}});
        mm.build_bulk(rows.size(), [&](size_t i) { return rows[i].first; }, [&](size_t i) { return rows[i].second; });
        CHECK(mm.size() == 1210);

        // parallel_for_key on small bucket (<256 -> serial fallback)
        std::atomic<uint64_t> small_sum{0};
        mm.parallel_for_key(9u, pool, [&](size_t, const auto& v) {
            small_sum.fetch_add(std::get<0>(v), std::memory_order_relaxed);
        }, 256);
        CHECK(small_sum.load() == 45);

        // parallel_for_key on flat CSR hot bucket (>=256)
        std::atomic<uint64_t> flat_sum{0};
        mm.parallel_for_key(4u, pool, [&](size_t, const auto& v) {
            flat_sum.fetch_add(std::get<0>(v), std::memory_order_relaxed);
        }, 256);
        CHECK(flat_sum.load() == 1199ULL * 1200ULL / 2ULL);

        // Append 500 more values to key 4 (mixed flat CSR + SmallChunk + BigChunk promotion!)
        // and 600 values to brand-new key 5 (pure chunked SmallChunk -> BigChunk chain!)
        for (uint32_t i = 1200; i < 1700; ++i) mm.insert(4u, std::tuple{i, i + 1});
        for (uint32_t i = 0; i < 600; ++i) mm.insert(5u, std::tuple{i, i + 1});

        std::atomic<uint64_t> mixed_sum{0};
        mm.parallel_for_key(4u, pool, [&](size_t, const auto& v) {
            mixed_sum.fetch_add(std::get<0>(v), std::memory_order_relaxed);
        }, 256);
        CHECK(mixed_sum.load() == 1699ULL * 1700ULL / 2ULL);

        std::atomic<uint64_t> chunked_sum{0};
        mm.parallel_for_key(5u, pool, [&](size_t, const auto& v) {
            chunked_sum.fetch_add(std::get<0>(v), std::memory_order_relaxed);
        }, 256);
        CHECK(chunked_sum.load() == 599ULL * 600ULL / 2ULL);

        // Missing key is a no-op
        size_t missing_hits = 0;
        mm.parallel_for_key(999u, pool, [&](size_t, const auto&) { ++missing_hits; }, 16);
        CHECK(missing_hits == 0);

        // for_each_until stops early across flat + 2-tier chunks
        size_t visited = 0;
        CHECK(mm.for_each_until(4u, [&](const auto& v) {
            ++visited;
            return std::get<0>(v) == 1350u;
        }));
        CHECK(visited == 1351);

        visited = 0;
        CHECK(!mm.for_each_until(5u, [&](const auto&) {
            ++visited;
            return false;
        }));
        CHECK(visited == 600);

        // Copy constructor preserves all values across flat + SmallChunk + BigChunk
        MM mm_copy(mm);
        CHECK(mm_copy.size() == mm.size());
        uint64_t copy_sum = 0;
        for (const auto& v : mm_copy.get(5u)) copy_sum += std::get<0>(v);
        CHECK(copy_sum == 599ULL * 600ULL / 2ULL);

        // merge_from_filtered keeps only matching keys and empties source
        MM dst;
        dst.merge_from_filtered(mm_copy, [](uint32_t k) { return k == 5u || k == 9u; });
        CHECK(mm_copy.empty());
        CHECK(dst.key_count() == 2 && dst.size() == 610);
        CHECK(!dst.contains_key(4u) && dst.contains_key(5u) && dst.contains_key(9u));
    }

    // 5. Multi-arity TupleHash consistency (5-tuple and 8-tuple fast int32s)
    {
        using T5 = std::tuple<int32_t, int32_t, int32_t, int32_t, int32_t>;
        lattix::FlatHashSet<T5> s5;
        for (int32_t i = 0; i < 100; ++i) {
            CHECK(s5.insert_bool(T5{i, i + 1, i + 2, i + 3, i + 4}));
        }
        CHECK(s5.size() == 100);
        CHECK(s5.contains(T5{50, 51, 52, 53, 54}));
        CHECK(!s5.contains(T5{50, 51, 52, 53, 55}));

        using T8 = std::tuple<int32_t, int32_t, int32_t, int32_t, int32_t, int32_t, int32_t, int32_t>;
        lattix::FlatHashSet<T8> s8;
        for (int32_t i = 0; i < 100; ++i) {
            CHECK(s8.insert_bool(T8{4, i, i * 2, i * 3, i * 4, i % 7, i % 3, i * 5}));
        }
        CHECK(s8.size() == 100);
        CHECK(s8.contains(T8{4, 10, 20, 30, 40, 3, 1, 50}));
    }
}

} // namespace

int main() {
    test_hash();
    test_flat_hash_and_multimap();
    test_btree_leapfrog_simd();
    test_rel_indices();
    test_thread_pool_and_partitioned_delta();
    test_aggregators();
    test_timing_and_extract();
    test_lattices();
    test_v4_runtime_primitives();

    std::cout << "lattix_test_runtime_lattice: SIMD=" << lattix::simd::active_simd_backend()
              << ", assertions=" << g_assertions
              << ", failures=" << g_failures << "\n";
    return g_failures == 0 ? 0 : 1;
}
