#pragma once

#include "lattix/byods/ds_concepts.hpp"
#include "lattix/core/btree.hpp"

#include <algorithm>
#include <array>
#include <cassert>
#include <cstddef>
#include <cstdint>
#include <mutex>
#include <span>
#include <thread>
#include <tuple>
#include <type_traits>
#include <utility>
#include <vector>

namespace lattix::byods {

// Re-export Leapfrog Triejoin multi-way intersection in lattix::byods for convenience.
using ::lattix::leapfrog_intersect;

// ---------------------------------------------------------------------------
// UnionTrieCursor<SingleCursor>:
// Merges two sorted Leapfrog trie cursors (e.g. Total and Delta B-Trees)
// in ascending order with automatic deduplication of distinct keys!
// Satisfies both `lattix::LeapfrogCursor` and `lattix::byods::WcojTrieCursor`.
// ---------------------------------------------------------------------------
template <typename SingleCursor>
class UnionTrieCursor {
public:
    using key_type = typename SingleCursor::key_type;

    UnionTrieCursor() = default;
    UnionTrieCursor(SingleCursor a, SingleCursor b) : a_(std::move(a)), b_(std::move(b)) {}

    [[nodiscard]] bool at_end() const noexcept { return a_.at_end() && b_.at_end(); }

    [[nodiscard]] const key_type& key() const noexcept {
        assert(!at_end());
        if (a_.at_end()) return b_.key();
        if (b_.at_end()) return a_.key();
        return (b_.key() < a_.key()) ? b_.key() : a_.key();
    }

    void next() {
        if (a_.at_end()) {
            if (!b_.at_end()) b_.next();
            return;
        }
        if (b_.at_end()) {
            a_.next();
            return;
        }
        if (a_.key() < b_.key()) {
            a_.next();
        } else if (b_.key() < a_.key()) {
            b_.next();
        } else {
            a_.next();
            b_.next();
        }
    }

    void seek(const key_type& target) {
        if (!a_.at_end()) a_.seek(target);
        if (!b_.at_end()) b_.seek(target);
    }

private:
    SingleCursor a_{};
    SingleCursor b_{};
};

namespace detail {

template <typename Seq>
struct seq_to_col_order;
template <std::size_t... Is>
struct seq_to_col_order<std::index_sequence<Is...>> {
    using type = col_order<Is...>;
};

template <std::size_t Arity>
using default_col_order_t = typename seq_to_col_order<std::make_index_sequence<Arity>>::type;

template <std::size_t Arity, std::size_t... Ps>
consteval bool is_valid_permutation(col_order<Ps...>) {
    if constexpr (sizeof...(Ps) != Arity) return false;
    std::array<bool, Arity> seen{};
    constexpr std::array<std::size_t, sizeof...(Ps)> arr = {Ps...};
    for (std::size_t c : arr) {
        if (c >= Arity || seen[c]) return false;
        seen[c] = true;
    }
    return true;
}

// Checks whether `{QueryCols...}` (of size M) equals the first M columns of `col_order<Ps...>`.
template <typename Order, std::size_t... QueryCols>
consteval bool order_covers_prefix() {
    constexpr std::size_t M = sizeof...(QueryCols);
    if constexpr (M > Order::arity) return false;
    constexpr std::array<std::size_t, M> q = {QueryCols...};
    for (std::size_t i = 0; i < M; ++i) {
        bool found = false;
        for (std::size_t j = 0; j < M; ++j) {
            if (Order::cols[j] == q[i]) {
                found = true;
                break;
            }
        }
        if (!found) return false;
    }
    return true;
}

// Checks whether `Order` has `{BoundCols...}` as its first M columns AND `NextCol` at position M.
template <typename Order, std::size_t NextCol, std::size_t... BoundCols>
consteval bool order_supports_trie_level() {
    constexpr std::size_t M = sizeof...(BoundCols);
    if constexpr (M >= Order::arity) return false;
    if constexpr (Order::cols[M] != NextCol) return false;
    return order_covers_prefix<Order, BoundCols...>();
}

// Extract the first M columns of `col_order<Ps...>` as a `std::index_sequence`.
template <typename Order, std::size_t M, typename IdxSeq>
struct order_prefix_seq_impl;
template <typename Order, std::size_t M, std::size_t... Is>
struct order_prefix_seq_impl<Order, M, std::index_sequence<Is...>> {
    using type = std::index_sequence<Order::cols[Is]...>;
};
template <typename Order, std::size_t M>
using order_prefix_seq_t =
    typename order_prefix_seq_impl<Order, M, std::make_index_sequence<M>>::type;

// Permuted physical B-Tree storing `Tuple` in `col_order<Ps...>` lexicographic order.
// When `EnableTrieCsr` is true and `arity == 2`, also maintains a flat O(1) CSR trie
// (sorted `keys0` + `offsets` + `vals1` + dense/hash row lookup) for zero-descent
// WCOJ `SliceCursor` + NEON SIMD intersection.
template <typename Tuple, typename Order, bool EnableTrieCsr = false>
struct PermutedBTree;

template <typename Tuple, std::size_t... Ps, bool EnableTrieCsr>
struct PermutedBTree<Tuple, col_order<Ps...>, EnableTrieCsr> {
    static constexpr std::size_t arity = std::tuple_size_v<Tuple>;
    static constexpr bool use_binary_csr = EnableTrieCsr && (arity == 2);
    static_assert(is_valid_permutation<arity>(col_order<Ps...>{}),
                  "col_order<...> must be a valid permutation of 0..Arity-1");

    using order_type = col_order<Ps...>;
    using perm_tuple_type = std::tuple<std::tuple_element_t<Ps, Tuple>...>;
    using tree_type = ::lattix::BTreeSet<perm_tuple_type>;

    struct EmptyCsr {};
    struct BinaryCsr {
        using K0 = std::tuple_element_t<0, perm_tuple_type>;
        using K1 = std::tuple_element_t<arity >= 2 ? 1 : 0, perm_tuple_type>;

        std::vector<K0> keys0;
        std::vector<uint32_t> offsets;
        std::vector<K1> vals1;
        std::vector<uint32_t> dense_row;
        K0 dense_min{};
        bool use_dense = false;
        ByodsMap<K0, uint32_t> hash_row;

        void clear() noexcept {
            keys0.clear();
            offsets.clear();
            vals1.clear();
            dense_row.clear();
            use_dense = false;
            hash_row.clear();
        }

        void rebuild_from_tree(const tree_type& t) {
            clear();
            const std::size_t n = t.size();
            if (n == 0) return;
            vals1.reserve(n);
            for (const auto* leaf = t.first_leaf(); leaf != nullptr; leaf = leaf->next) {
                const perm_tuple_type* ks = leaf->keys();
                for (uint16_t i = 0; i < leaf->count; ++i) {
                    const K0& k0 = std::get<0>(ks[i]);
                    if (keys0.empty() || !(keys0.back() == k0)) {
                        keys0.push_back(k0);
                        offsets.push_back(static_cast<uint32_t>(vals1.size()));
                    }
                    vals1.push_back(std::get<1>(ks[i]));
                }
            }
            offsets.push_back(static_cast<uint32_t>(vals1.size()));

            const std::size_t nk = keys0.size();
            if constexpr (std::is_integral_v<K0> && !std::is_same_v<K0, bool>) {
                const K0 lo = keys0.front();
                const K0 hi = keys0.back();
                uint64_t span = 0;
                if constexpr (std::is_signed_v<K0>) {
                    using U = std::make_unsigned_t<K0>;
                    span = static_cast<uint64_t>(static_cast<U>(hi) - static_cast<U>(lo));
                } else {
                    span = static_cast<uint64_t>(hi - lo);
                }
                const uint64_t limit = std::max<uint64_t>(65536ULL, static_cast<uint64_t>(nk) * 4ULL);
                if (span <= limit) {
                    use_dense = true;
                    dense_min = lo;
                    dense_row.assign(static_cast<std::size_t>(span + 1), UINT32_MAX);
                    for (uint32_t row = 0; row < static_cast<uint32_t>(nk); ++row) {
                        std::size_t idx = 0;
                        if constexpr (std::is_signed_v<K0>) {
                            using U = std::make_unsigned_t<K0>;
                            idx = static_cast<std::size_t>(
                                static_cast<U>(keys0[row]) - static_cast<U>(lo));
                        } else {
                            idx = static_cast<std::size_t>(keys0[row] - lo);
                        }
                        dense_row[idx] = row;
                    }
                    return;
                }
            }
            use_dense = false;
            hash_row.reserve(nk);
            for (uint32_t row = 0; row < static_cast<uint32_t>(nk); ++row) {
                hash_row.emplace(keys0[row], row);
            }
        }

        [[nodiscard]] std::span<const K1> row_span(const K0& k0) const noexcept {
            if (keys0.empty()) return {};
            uint32_t row = UINT32_MAX;
            if constexpr (std::is_integral_v<K0> && !std::is_same_v<K0, bool>) {
                if (use_dense) {
                    if (k0 < dense_min) return {};
                    uint64_t diff = 0;
                    if constexpr (std::is_signed_v<K0>) {
                        using U = std::make_unsigned_t<K0>;
                        diff = static_cast<uint64_t>(
                            static_cast<U>(k0) - static_cast<U>(dense_min));
                    } else {
                        diff = static_cast<uint64_t>(k0 - dense_min);
                    }
                    if (diff >= dense_row.size()) return {};
                    row = dense_row[static_cast<std::size_t>(diff)];
                    if (row == UINT32_MAX) return {};
                    return std::span<const K1>(vals1.data() + offsets[row],
                                               offsets[row + 1] - offsets[row]);
                }
            }
            const uint32_t* p = hash_row.get_ptr(k0);
            if (!p) return {};
            row = *p;
            return std::span<const K1>(vals1.data() + offsets[row],
                                       offsets[row + 1] - offsets[row]);
        }
    };

    tree_type tree;
    [[no_unique_address]] std::conditional_t<use_binary_csr, BinaryCsr, EmptyCsr> csr{};

    [[nodiscard]] static perm_tuple_type permute(const Tuple& t) {
        return perm_tuple_type{std::get<Ps>(t)...};
    }

    template <std::size_t... AllCols>
    [[nodiscard]] static Tuple unpermute_impl(const perm_tuple_type& pt,
                                              std::index_sequence<AllCols...>) {
        return Tuple{std::get<col_pos_in_pack<AllCols, Ps...>()>(pt)...};
    }

    [[nodiscard]] static Tuple unpermute(const perm_tuple_type& pt) {
        return unpermute_impl(pt, std::make_index_sequence<arity>{});
    }

    template <std::size_t... SrcCols, std::size_t... PrefixCols>
    [[nodiscard]] static std::tuple<std::tuple_element_t<PrefixCols, Tuple>...>
    reorder_to_prefix_impl(const key_tuple_t<Tuple, SrcCols...>& src_key,
                           std::index_sequence<PrefixCols...>) {
        return {std::get<col_pos_in_pack<PrefixCols, SrcCols...>()>(src_key)...};
    }

    template <std::size_t... SrcCols>
    [[nodiscard]] static auto reorder_to_prefix(const key_tuple_t<Tuple, SrcCols...>& src_key) {
        return reorder_to_prefix_impl<SrcCols...>(
            src_key, order_prefix_seq_t<order_type, sizeof...(SrcCols)>{});
    }

    bool insert(const Tuple& t) {
        bool ok = tree.insert(permute(t)).second;
        if constexpr (use_binary_csr) {
            if (ok) csr.rebuild_from_tree(tree);
        }
        return ok;
    }
    [[nodiscard]] bool contains(const Tuple& t) const { return tree.contains(permute(t)); }
    [[nodiscard]] std::size_t size() const noexcept { return tree.size(); }
    [[nodiscard]] bool empty() const noexcept { return tree.empty(); }
    void clear() noexcept {
        tree.clear();
        if constexpr (use_binary_csr) csr.clear();
    }

    void bulk_insert_sorted(const std::vector<Tuple>& tuples) {
        if (tuples.empty()) return;
        std::vector<perm_tuple_type> perms;
        perms.reserve(tuples.size());
        for (const auto& t : tuples) {
            perms.push_back(permute(t));
        }
        std::sort(perms.begin(), perms.end());
        perms.erase(std::unique(perms.begin(), perms.end()), perms.end());

        if (tree.empty()) {
            tree.assign_sorted_unique_move(perms.data(), perms.size());
        } else if (perms.size() * 4 >= tree.size()) {
            std::vector<perm_tuple_type> merged;
            merged.reserve(tree.size() + perms.size());
            auto it = tree.begin();
            auto end = tree.end();
            std::size_t j = 0;
            while (it != end && j < perms.size()) {
                if (*it < perms[j]) {
                    merged.push_back(*it);
                    ++it;
                } else if (perms[j] < *it) {
                    merged.push_back(std::move(perms[j]));
                    ++j;
                } else {
                    merged.push_back(*it);
                    ++it;
                    ++j;
                }
            }
            while (it != end) {
                merged.push_back(*it);
                ++it;
            }
            while (j < perms.size()) {
                merged.push_back(std::move(perms[j]));
                ++j;
            }
            tree.assign_sorted_unique_move(merged.data(), merged.size());
        } else {
            for (auto& pt : perms) {
                (void)tree.insert(std::move(pt));
            }
        }
        if constexpr (use_binary_csr) {
            csr.rebuild_from_tree(tree);
        }
    }

    void merge_from_sorted(PermutedBTree& src) {
        if (src.empty()) return;
        if (empty()) {
            tree = std::move(src.tree);
            if constexpr (use_binary_csr) {
                csr = std::move(src.csr);
            }
            src.clear();
            return;
        }
        if (src.size() > size()) {
            tree.swap(src.tree);
        }
        if (src.size() * 4 >= tree.size()) {
            std::vector<perm_tuple_type> merged;
            merged.reserve(tree.size() + src.tree.size());
            auto it1 = tree.begin();
            auto end1 = tree.end();
            auto it2 = src.tree.begin();
            auto end2 = src.tree.end();
            while (it1 != end1 && it2 != end2) {
                if (*it1 < *it2) {
                    merged.push_back(*it1);
                    ++it1;
                } else if (*it2 < *it1) {
                    merged.push_back(*it2);
                    ++it2;
                } else {
                    merged.push_back(*it1);
                    ++it1;
                    ++it2;
                }
            }
            while (it1 != end1) {
                merged.push_back(*it1);
                ++it1;
            }
            while (it2 != end2) {
                merged.push_back(*it2);
                ++it2;
            }
            tree.assign_sorted_unique_move(merged.data(), merged.size());
        } else {
            for (const auto* leaf = src.tree.first_leaf(); leaf != nullptr; leaf = leaf->next) {
                const perm_tuple_type* ks = leaf->keys();
                for (uint16_t i = 0; i < leaf->count; ++i) {
                    (void)tree.insert(ks[i]);
                }
            }
        }
        if constexpr (use_binary_csr) {
            csr.rebuild_from_tree(tree);
        }
        src.clear();
    }

    // Direct leaf-array range scan (or O(1) CSR row scan when binary CSR is active).
    template <std::size_t... Cols, typename Fn>
    void for_each_prefix(const key_tuple_t<Tuple, Cols...>& key, Fn&& fn) const {
        constexpr std::size_t M = sizeof...(Cols);
        if (tree.empty()) return;
        if constexpr (M == 0) {
            for (const auto* leaf = tree.first_leaf(); leaf != nullptr; leaf = leaf->next) {
                const perm_tuple_type* ks = leaf->keys();
                for (uint16_t i = 0; i < leaf->count; ++i) {
                    fn(unpermute(ks[i]));
                }
            }
        } else if constexpr (M == arity) {
            auto prefix = reorder_to_prefix<Cols...>(key);
            if (tree.contains(prefix)) {
                fn(std::tuple<>{});
            }
        } else if constexpr (use_binary_csr && M == 1) {
            auto sp = csr.row_span(std::get<0>(key));
            for (const auto& v : sp) {
                fn(val_tuple_t<Tuple, Cols...>{v});
            }
        } else {
            auto prefix = reorder_to_prefix<Cols...>(key);
            auto it = tree.lower_bound_pred([&](const perm_tuple_type& pt) {
                return ::lattix::detail::prefix_less<M>(pt, prefix);
            });
            const auto* leaf = it.leaf();
            uint16_t idx = it.index();
            while (leaf != nullptr) {
                const perm_tuple_type* ks = leaf->keys();
                const uint16_t cnt = leaf->count;
                while (idx < cnt) {
                    if (!::lattix::detail::prefix_equal<M>(ks[idx], prefix)) return;
                    Tuple full = unpermute(ks[idx]);
                    fn(project_val<Cols...>(full));
                    ++idx;
                }
                leaf = leaf->next;
                idx = 0;
            }
        }
    }

    template <std::size_t... Cols>
    [[nodiscard]] bool contains_prefix(const key_tuple_t<Tuple, Cols...>& key) const {
        constexpr std::size_t M = sizeof...(Cols);
        if (tree.empty()) return false;
        if constexpr (M == 0) {
            return !tree.empty();
        } else if constexpr (M == arity) {
            return tree.contains(reorder_to_prefix<Cols...>(key));
        } else if constexpr (use_binary_csr && M == 1) {
            return !csr.row_span(std::get<0>(key)).empty();
        } else {
            auto prefix = reorder_to_prefix<Cols...>(key);
            auto it = tree.lower_bound_pred([&](const perm_tuple_type& pt) {
                return ::lattix::detail::prefix_less<M>(pt, prefix);
            });
            return it != tree.end() && ::lattix::detail::prefix_equal<M>(*it, prefix);
        }
    }

    // Zero-allocation lazy range for covered prefix lookup `get(key)`.
    template <std::size_t... Cols>
    class PrefixRange {
        static constexpr std::size_t M = sizeof...(Cols);
        using PrefixT = decltype(reorder_to_prefix<Cols...>(
            std::declval<const key_tuple_t<Tuple, Cols...>&>()));
        using BTreeIter = typename tree_type::const_iterator;

    public:
        using value_type = val_tuple_t<Tuple, Cols...>;

        PrefixRange() = default;
        PrefixRange(const tree_type* t, PrefixT prefix) : tree_(t), prefix_(std::move(prefix)) {
            if (tree_ && !tree_->empty()) {
                if constexpr (M == 0) {
                    begin_ = tree_->begin();
                } else {
                    begin_ = tree_->lower_bound_pred([&](const perm_tuple_type& pt) {
                        return ::lattix::detail::prefix_less<M>(pt, prefix_);
                    });
                    if (begin_ != tree_->end() && !::lattix::detail::prefix_equal<M>(*begin_, prefix_)) {
                        begin_ = tree_->end();
                    }
                }
            }
        }

        class iterator {
        public:
            using iterator_category = std::forward_iterator_tag;
            using value_type = val_tuple_t<Tuple, Cols...>;
            using difference_type = std::ptrdiff_t;

            iterator() = default;
            iterator(BTreeIter it, BTreeIter end, const PrefixT* prefix)
                : it_(it), end_(end), prefix_(prefix) {}

            [[nodiscard]] value_type operator*() const {
                Tuple full = unpermute(*it_);
                return project_val<Cols...>(full);
            }

            iterator& operator++() {
                ++it_;
                if constexpr (M > 0) {
                    if (it_ != end_ && !::lattix::detail::prefix_equal<M>(*it_, *prefix_)) {
                        it_ = end_;
                    }
                }
                return *this;
            }

            iterator operator++(int) {
                auto tmp = *this;
                ++(*this);
                return tmp;
            }

            [[nodiscard]] bool operator==(const iterator& o) const noexcept {
                return it_ == o.it_;
            }

        private:
            BTreeIter it_{};
            BTreeIter end_{};
            const PrefixT* prefix_ = nullptr;
        };

        [[nodiscard]] iterator begin() const {
            if (!tree_) return iterator{};
            return iterator(begin_, tree_->end(), &prefix_);
        }

        [[nodiscard]] iterator end() const {
            if (!tree_) return iterator{};
            return iterator(tree_->end(), tree_->end(), &prefix_);
        }

        [[nodiscard]] bool empty() const { return begin() == end(); }

    private:
        const tree_type* tree_ = nullptr;
        PrefixT prefix_{};
        BTreeIter begin_{};
    };

    template <std::size_t... Cols>
    [[nodiscard]] PrefixRange<Cols...> get_prefix_range(
        const key_tuple_t<Tuple, Cols...>& key) const {
        return PrefixRange<Cols...>(&tree, reorder_to_prefix<Cols...>(key));
    }

    template <std::size_t NextCol, std::size_t... BoundCols>
    [[nodiscard]] auto make_trie_cursor(
        const key_tuple_t<Tuple, BoundCols...>& bound_prefix) const {
        constexpr std::size_t Level = sizeof...(BoundCols);
        if constexpr (use_binary_csr && Level == 0) {
            (void)bound_prefix;
            return ::lattix::SliceCursor<typename BinaryCsr::K0>(
                std::span<const typename BinaryCsr::K0>(csr.keys0.data(), csr.keys0.size()));
        } else if constexpr (use_binary_csr && Level == 1) {
            return ::lattix::SliceCursor<typename BinaryCsr::K1>(
                csr.row_span(std::get<0>(bound_prefix)));
        } else {
            auto reordered = reorder_to_prefix<BoundCols...>(bound_prefix);
            return ::lattix::make_trie_cursor<Level>(tree, std::move(reordered));
        }
    }
};

template <typename Tuple, typename OrderList, bool EnableTrieCsr = false>
struct CoveringBTreeSet;

template <typename Tuple, typename... Orders, bool EnableTrieCsr>
struct CoveringBTreeSet<Tuple, TypeList<Orders...>, EnableTrieCsr> {
    static constexpr std::size_t num_trees = sizeof...(Orders);
    static_assert(num_trees > 0, "CoveringBTreeSet must have at least one col_order");

    std::tuple<PermutedBTree<Tuple, Orders, EnableTrieCsr>...> trees;

    bool insert(const Tuple& t) {
        bool inserted = std::get<0>(trees).insert(t);
        if (!inserted) return false;
        [&]<std::size_t... Is>(std::index_sequence<Is...>) {
            ((void)std::get<Is + 1>(trees).insert(t), ...);
        }(std::make_index_sequence<num_trees - 1>{});
        return true;
    }

    void bulk_insert_sorted(const std::vector<Tuple>& tuples) {
        if (tuples.empty()) return;
        std::apply([&](auto&... tr) { (tr.bulk_insert_sorted(tuples), ...); }, trees);
    }

    void merge_from_disjoint(CoveringBTreeSet& src) {
        if (src.empty()) return;
        if (empty()) {
            trees = std::move(src.trees);
            src.clear();
            return;
        }
        [&]<std::size_t... Is>(std::index_sequence<Is...>) {
            (std::get<Is>(trees).merge_from_sorted(std::get<Is>(src.trees)), ...);
        }(std::make_index_sequence<num_trees>{});
    }

    [[nodiscard]] bool contains(const Tuple& t) const { return std::get<0>(trees).contains(t); }
    [[nodiscard]] std::size_t size() const noexcept { return std::get<0>(trees).size(); }
    [[nodiscard]] bool empty() const noexcept { return std::get<0>(trees).empty(); }

    void clear() noexcept {
        std::apply([](auto&... tr) { (tr.clear(), ...); }, trees);
    }

    template <std::size_t... Cols>
    static consteval std::size_t find_covering_tree() {
        std::size_t idx = 0;
        std::size_t found = num_trees;
        (([&] {
            if (found == num_trees && order_covers_prefix<Orders, Cols...>()) {
                found = idx;
            }
            ++idx;
        }()), ...);
        return found;
    }

    template <std::size_t NextCol, std::size_t... BoundCols>
    static consteval std::size_t find_trie_tree() {
        std::size_t idx = 0;
        std::size_t found = num_trees;
        (([&] {
            if (found == num_trees && order_supports_trie_level<Orders, NextCol, BoundCols...>()) {
                found = idx;
            }
            ++idx;
        }()), ...);
        return found;
    }
};

// Extract the last element and leading prefix of a non-empty `std::size_t...` pack
// for `trie_cursor<Ver, BoundCols..., NextCol>(bound_prefix)`.
template <std::size_t... Cs>
struct SplitTrieCols;

template <std::size_t Last>
struct SplitTrieCols<Last> {
    using bound_cols_seq = std::index_sequence<>;
    static constexpr std::size_t next_col = Last;
};

template <std::size_t First, std::size_t Second, std::size_t... Rest>
struct SplitTrieCols<First, Second, Rest...> {
    using tail = SplitTrieCols<Second, Rest...>;
    template <typename Seq>
    struct prepend;
    template <std::size_t... Is>
    struct prepend<std::index_sequence<Is...>> {
        using type = std::index_sequence<First, Is...>;
    };
    using bound_cols_seq = typename prepend<typename tail::bound_cols_seq>::type;
    static constexpr std::size_t next_col = tail::next_col;
};

} // namespace detail

// ---------------------------------------------------------------------------
// btree_rel<Tuple, Parallel, Params...>:
// Phase 2 covering B-Tree + WCOJ Leapfrog-capable relation provider built on
// `lattix/core/btree.hpp`.
//
// Pass one or more `lattix::byods::col_order<P0, P1, ...>` tags in `Params...`
// (synthesized by Dilworth covering minimization in `opt_covering`) to share
// minimal physical B-Trees across all logical index subsets AND expose
// WCOJ Leapfrog `trie_cursor<Ver, BoundCols..., NextCol>(bound_prefix)`.
// ---------------------------------------------------------------------------
template <typename Tuple, bool Parallel = false, typename... Params>
struct btree_rel : ProviderBase<btree_rel<Tuple, Parallel, Params...>, Tuple, Parallel> {
    static constexpr std::size_t arity = std::tuple_size_v<Tuple>;
    static constexpr std::size_t num_shards = detail::shards_v<64, Params...>;
    static constexpr bool enable_trie_csr = detail::has_param_v<with_trie_csr, Params...>;

    using RawOrderList = typename detail::FilterTypes<detail::is_col_order_tag, Params...>::type;
    using OrderList = std::conditional_t<
        std::is_same_v<RawOrderList, detail::TypeList<>>,
        detail::TypeList<detail::default_col_order_t<arity>>,
        RawOrderList>;
    using CoveringSet = detail::CoveringBTreeSet<Tuple, OrderList, enable_trie_csr>;

    static constexpr std::size_t covering_tree_count() noexcept {
        return CoveringSet::num_trees;
    }

    template <std::size_t... Cols>
    static constexpr bool has_covering_order() noexcept {
        return CoveringSet::template find_covering_tree<Cols...>() < CoveringSet::num_trees;
    }

    template <std::size_t... Cols>
    class IndexView {
        static_assert(detail::is_valid_col_subset<arity, Cols...>(),
                      "Invalid column subset for btree_rel");
        static constexpr std::size_t tree_idx = CoveringSet::template find_covering_tree<Cols...>();
        static constexpr bool is_covered = (tree_idx < CoveringSet::num_trees);
        static constexpr bool is_canonical_full = []() consteval {
            if constexpr (sizeof...(Cols) != arity) return false;
            constexpr std::array<std::size_t, sizeof...(Cols)> arr = {Cols...};
            for (std::size_t i = 0; i < arr.size(); ++i) {
                if (arr[i] != i) return false;
            }
            return true;
        }();

    public:
        using tuple_type = Tuple;
        using key_type = detail::key_tuple_t<Tuple, Cols...>;
        using value_type = detail::val_tuple_t<Tuple, Cols...>;

        IndexView(const CoveringSet* set,
                  const detail::ByodsSet<Tuple>* seen,
                  const detail::ByodsSet<Tuple>* delta_seen,
                  bool is_delta) noexcept
            : set_(set), seen_(seen), delta_seen_(delta_seen), is_delta_(is_delta) {}

        template <typename Fn>
        void for_each(const key_type& key, Fn&& fn) const {
            if (!set_ || set_->empty()) return;
            if constexpr (sizeof...(Cols) == arity) {
                if (contains_full_key(key)) {
                    fn(value_type{});
                }
            } else if constexpr (is_covered) {
                std::get<tree_idx>(set_->trees).template for_each_prefix<Cols...>(key, fn);
            } else {
                // Fallback scan on physical tree 0 when <Cols...> is not a prefix of any col_order.
                const auto& t0 = std::get<0>(set_->trees);
                for (const auto& pt : t0.tree) {
                    Tuple full = t0.unpermute(pt);
                    if (detail::project_key<Cols...>(full) == key) {
                        fn(detail::project_val<Cols...>(full));
                    }
                }
            }
        }

        template <typename Fn>
        void for_each_all(Fn&& fn) const {
            if (!set_ || set_->empty()) return;
            constexpr std::size_t scan_idx = is_covered ? tree_idx : 0;
            const auto& tr = std::get<scan_idx>(set_->trees);
            for (const auto& pt : tr.tree) {
                Tuple full = tr.unpermute(pt);
                fn(detail::project_key<Cols...>(full), detail::project_val<Cols...>(full));
            }
        }

        template <typename Fn>
        void for_each_tuple(Fn&& fn) const {
            if (!set_ || set_->empty()) return;
            const auto& t0 = std::get<0>(set_->trees);
            for (const auto* leaf = t0.tree.first_leaf(); leaf != nullptr; leaf = leaf->next) {
                const auto* ks = leaf->keys();
                for (uint16_t i = 0; i < leaf->count; ++i) {
                    fn(t0.unpermute(ks[i]));
                }
            }
        }

        [[nodiscard]] auto get(const key_type& key) const {
            if constexpr (sizeof...(Cols) == arity) {
                detail::SingleOrEmptyRange<value_type> r;
                if (contains(key)) r.item.emplace();
                return r;
            } else if constexpr (is_covered) {
                using PermTreeT = std::tuple_element_t<tree_idx, decltype(set_->trees)>;
                if (!set_ || set_->empty()) {
                    return typename PermTreeT::template PrefixRange<Cols...>{};
                }
                return std::get<tree_idx>(set_->trees).template get_prefix_range<Cols...>(key);
            } else {
                return detail::collect_get<value_type>(*this, key);
            }
        }

        [[nodiscard]] auto iter_all() const {
            return detail::collect_iter_all<key_type, value_type>(*this);
        }

        [[nodiscard]] bool contains(const key_type& key) const {
            if (!set_ || set_->empty()) return false;
            if constexpr (sizeof...(Cols) == arity) {
                return contains_full_key(key);
            } else if constexpr (is_covered) {
                return std::get<tree_idx>(set_->trees).template contains_prefix<Cols...>(key);
            } else {
                const auto& t0 = std::get<0>(set_->trees);
                for (const auto& pt : t0.tree) {
                    Tuple full = t0.unpermute(pt);
                    if (detail::project_key<Cols...>(full) == key) return true;
                }
                return false;
            }
        }

        [[nodiscard]] std::size_t len_estimate() const noexcept {
            if (!set_ || set_->empty()) return 0;
            if constexpr (sizeof...(Cols) == 0) return 1;
            return set_->size();
        }

        [[nodiscard]] bool empty() const noexcept { return !set_ || set_->empty(); }

    private:
        [[nodiscard]] bool contains_full_key(const key_type& key) const noexcept {
            if constexpr (is_canonical_full) {
                if (is_delta_) return delta_seen_ && delta_seen_->contains(key);
                if (!seen_ || !seen_->contains(key)) return false;
                return !delta_seen_ || delta_seen_->empty() || !delta_seen_->contains(key);
            } else {
                Tuple full = detail::assemble_tuple<Tuple, Cols...>(key, value_type{});
                if (is_delta_) return delta_seen_ && delta_seen_->contains(full);
                if (!seen_ || !seen_->contains(full)) return false;
                return !delta_seen_ || delta_seen_->empty() || !delta_seen_->contains(full);
            }
        }

        const CoveringSet* set_ = nullptr;
        const detail::ByodsSet<Tuple>* seen_ = nullptr;
        const detail::ByodsSet<Tuple>* delta_seen_ = nullptr;
        bool is_delta_ = false;
    };

    template <std::size_t... Cols>
    using CombinedView = CombinedIndexView<IndexView<Cols...>, IndexView<Cols...>>;

    class RelType {
    public:
        using tuple_type = Tuple;
        using provider_type = btree_rel<Tuple, Parallel, Params...>;
        static constexpr bool is_parallel = Parallel;
        static constexpr std::size_t arity = std::tuple_size_v<Tuple>;

        RelType() = default;

        static constexpr std::size_t covering_tree_count() noexcept {
            return CoveringSet::num_trees;
        }

        template <std::size_t... Cols>
        static constexpr bool has_covering_order() noexcept {
            return CoveringSet::template find_covering_tree<Cols...>() < CoveringSet::num_trees;
        }

        bool insert(const Tuple& t) {
            const std::size_t h = seen_.hash_key(t);
            if (!seen_.empty() && seen_.contains_with_hash(t, h)) return false;
            if (!new_set_.insert_with_hash(t, h).second) return false;
            new_vec_.push_back(t);
            return true;
        }

        bool insert(Tuple&& t) {
            const std::size_t h = seen_.hash_key(t);
            if (!seen_.empty() && seen_.contains_with_hash(t, h)) return false;
            if (!new_set_.insert_with_hash(t, h).second) return false;
            new_vec_.push_back(std::move(t));
            return true;
        }

        template <typename... Args>
            requires (sizeof...(Args) == arity && std::constructible_from<Tuple, Args...>)
        bool emplace(Args&&... args) {
            return insert(Tuple(std::forward<Args>(args)...));
        }

        void push_back(const Tuple& t) { (void)insert(t); }
        void push_back(Tuple&& t) { (void)insert(std::move(t)); }

        bool insert_parallel(std::size_t worker_id, const Tuple& t) {
            if (!seen_.empty() && seen_.contains(t)) return false;
            if constexpr (Parallel) {
                auto& sh = shards_[worker_id & (num_shards - 1)];
                std::lock_guard<std::mutex> lk(sh.mtx);
                sh.buf.push_back(t);
                return true;
            } else {
                (void)worker_id;
                if (!new_set_.insert(t).second) return false;
                new_vec_.push_back(t);
                return true;
            }
        }

        bool insert_concurrent(const Tuple& t) {
            if constexpr (Parallel) {
                std::size_t tid = std::hash<std::thread::id>{}(std::this_thread::get_id());
                return insert_parallel(tid, t);
            } else {
                return insert(t);
            }
        }

        void prepare_scc() {
            drain_shards();
            if (!new_vec_.empty() || !delta_.empty()) {
                update_indices();
            }
            delta_ = std::move(total_);
            total_.clear();
            delta_seen_ = seen_;
        }

        bool merge_delta() {
            drain_shards();
            // 1. Fold delta -> total (O(1) swap if total empty, else sorted leaf merge!).
            if (!delta_.empty()) {
                total_.merge_from_disjoint(delta_);
                delta_seen_.clear();
            }
            if (new_vec_.empty()) {
                return false;
            }
            // 2. Promote deduplicated new_vec_ -> seen_ + sorted bulk insert into delta_ B-Trees!
            if (seen_.empty()) {
                seen_ = new_set_;
            } else {
                seen_.reserve(seen_.size() + new_vec_.size());
                for (const auto& t : new_vec_) {
                    seen_.insert_unique_unchecked(t);
                }
            }
            delta_seen_.swap(new_set_);
            new_set_.clear();
            delta_.bulk_insert_sorted(new_vec_);
            new_vec_.clear();
            return !delta_.empty();
        }

        void update_indices() {
            drain_shards();
            if (!delta_.empty()) {
                total_.merge_from_disjoint(delta_);
                delta_seen_.clear();
            }
            if (!new_vec_.empty()) {
                if (seen_.empty()) {
                    seen_ = std::move(new_set_);
                    new_set_.clear();
                } else {
                    seen_.reserve(seen_.size() + new_vec_.size());
                    for (const auto& t : new_vec_) {
                        seen_.insert_unique_unchecked(t);
                    }
                    new_set_.clear();
                }
                total_.bulk_insert_sorted(new_vec_);
                new_vec_.clear();
            }
        }

        template <std::size_t... Cols>
        void ensure_index() {}

        template <std::size_t... Cols>
        [[nodiscard]] IndexView<Cols...> total_view() const {
            return IndexView<Cols...>(&total_, &seen_, &delta_seen_, false);
        }

        template <std::size_t... Cols>
        [[nodiscard]] IndexView<Cols...> delta_view() const {
            return IndexView<Cols...>(&delta_, &seen_, &delta_seen_, true);
        }

        template <std::size_t... Cols>
        [[nodiscard]] CombinedView<Cols...> combined_view() const {
            return CombinedView<Cols...>(total_view<Cols...>(), delta_view<Cols...>());
        }

        template <RelVersion Ver, std::size_t... Cols>
        [[nodiscard]] auto view() const {
            if constexpr (Ver == RelVersion::Total) return total_view<Cols...>();
            else if constexpr (Ver == RelVersion::Delta) return delta_view<Cols...>();
            else return combined_view<Cols...>();
        }

        // -------------------------------------------------------------------
        // WCOJ Leapfrog Triejoin Cursor API:
        //   rel.trie_cursor<Ver, BoundCols..., NextCol>(bound_prefix_tuple)
        //   rel.trie_cursor<Ver, NextCol>()  // 0-bound root convenience
        // Returns a cursor satisfying `lattix::LeapfrogCursor` & `WcojTrieCursor`.
        // -------------------------------------------------------------------
        template <RelVersion Ver, std::size_t... AllCols>
            requires (sizeof...(AllCols) >= 1 && sizeof...(AllCols) <= arity)
        [[nodiscard]] auto trie_cursor(
            const auto& bound_prefix) const {
            using Split = detail::SplitTrieCols<AllCols...>;
            return trie_cursor_impl<Ver, Split::next_col>(
                bound_prefix, typename Split::bound_cols_seq{});
        }

        template <RelVersion Ver, std::size_t NextCol>
        [[nodiscard]] auto trie_cursor() const {
            return trie_cursor_impl<Ver, NextCol>(std::tuple<>{}, std::index_sequence<>{});
        }

        // Direct physical BTreeSet access (for SIMD leaf intersection / inspection).
        template <std::size_t TreeIdx = 0>
        [[nodiscard]] const auto& total_btree() const noexcept {
            return std::get<TreeIdx>(total_.trees).tree;
        }

        template <std::size_t TreeIdx = 0>
        [[nodiscard]] const auto& delta_btree() const noexcept {
            return std::get<TreeIdx>(delta_.trees).tree;
        }

        [[nodiscard]] bool contains(const Tuple& t) const {
            return seen_.contains(t);
        }

        [[nodiscard]] std::size_t len() const noexcept { return total_.size() + delta_.size(); }
        [[nodiscard]] std::size_t size() const noexcept { return len(); }
        [[nodiscard]] bool empty() const noexcept { return total_.empty() && delta_.empty(); }
        [[nodiscard]] bool delta_empty() const noexcept { return delta_.empty(); }
        [[nodiscard]] bool new_empty() const noexcept { return new_vec_.empty(); }

        void clear() {
            total_.clear();
            delta_.clear();
            seen_.clear();
            delta_seen_.clear();
            new_set_.clear();
            new_vec_.clear();
            if constexpr (Parallel) {
                for (auto& sh : shards_) {
                    std::lock_guard<std::mutex> lk(sh.mtx);
                    sh.buf.clear();
                }
            }
        }

        [[nodiscard]] std::vector<Tuple> to_vec() const {
            std::vector<Tuple> out;
            out.reserve(len());
            const auto& t0 = std::get<0>(total_.trees);
            for (const auto& pt : t0.tree) out.push_back(t0.unpermute(pt));
            const auto& d0 = std::get<0>(delta_.trees);
            for (const auto& pt : d0.tree) out.push_back(d0.unpermute(pt));
            return out;
        }

    private:
        template <RelVersion Ver, std::size_t NextCol, std::size_t... BoundCols>
        [[nodiscard]] auto trie_cursor_impl(
            const detail::key_tuple_t<Tuple, BoundCols...>& bound_prefix,
            std::index_sequence<BoundCols...>) const {
            constexpr std::size_t tidx =
                CoveringSet::template find_trie_tree<NextCol, BoundCols...>();
            static_assert(
                tidx < CoveringSet::num_trees,
                "btree_rel::trie_cursor requires a physical col_order with prefix {BoundCols...} "
                "immediately followed by NextCol");
            if constexpr (Ver == RelVersion::Total) {
                return std::get<tidx>(total_.trees)
                    .template make_trie_cursor<NextCol, BoundCols...>(bound_prefix);
            } else if constexpr (Ver == RelVersion::Delta) {
                return std::get<tidx>(delta_.trees)
                    .template make_trie_cursor<NextCol, BoundCols...>(bound_prefix);
            } else {
                auto c_tot = std::get<tidx>(total_.trees)
                                 .template make_trie_cursor<NextCol, BoundCols...>(bound_prefix);
                auto c_del = std::get<tidx>(delta_.trees)
                                 .template make_trie_cursor<NextCol, BoundCols...>(bound_prefix);
                return UnionTrieCursor<decltype(c_tot)>(std::move(c_tot), std::move(c_del));
            }
        }

        struct alignas(64) Shard {
            mutable std::mutex mtx;
            std::vector<Tuple> buf;
        };

        void drain_shards() {
            if constexpr (Parallel) {
                for (auto& sh : shards_) {
                    std::lock_guard<std::mutex> lk(sh.mtx);
                    for (auto& t : sh.buf) {
                        if ((seen_.empty() || !seen_.contains(t)) &&
                            new_set_.insert(t).second) {
                            new_vec_.push_back(std::move(t));
                        }
                    }
                    sh.buf.clear();
                }
            }
        }

        CoveringSet total_;
        CoveringSet delta_;
        detail::ByodsSet<Tuple> seen_;
        detail::ByodsSet<Tuple> delta_seen_;
        detail::ByodsSet<Tuple> new_set_;
        std::vector<Tuple> new_vec_;
        std::conditional_t<Parallel, std::array<Shard, num_shards>, std::tuple<>> shards_{};
    };
};

} // namespace lattix::byods
