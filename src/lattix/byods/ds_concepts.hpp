#pragma once

#include "lattix/core/flat_hash.hpp"
#include "lattix/core/hash.hpp"
#include "lattix/core/partitioned_delta.hpp"
#include "lattix/core/rel_index.hpp"
#include "lattix/core/thread_pool.hpp"

#include <array>
#include <atomic>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <iterator>
#include <memory>
#include <mutex>
#include <optional>
#include <thread>
#include <tuple>
#include <type_traits>
#include <utility>
#include <vector>

namespace lattix::byods {

// ---------------------------------------------------------------------------
// Semi-naive relation version selector
// ---------------------------------------------------------------------------
enum class RelVersion : uint8_t {
    Total = 0,
    Delta = 1,
    Combined = 2,
};

// ---------------------------------------------------------------------------
// Policy parameter tags for Provider<Tuple, Parallel, Params...>
// ---------------------------------------------------------------------------

// Transitive closure reflexivity policies (for trrel, trrel_ternary, trrel_roaring).
struct standard_tc {};     // Exact R+: transitive closure of inserted edges (default)
struct reflexive {};       // Exact R*: reflexive-transitive closure on active vertices
struct anti_reflexive {};  // Exact R+ \ I: strictly irreflexive transitive closure

enum class TcMode : uint8_t {
    Standard = 0,
    Reflexive = 1,
    AntiReflexive = 2,
};

// Reverse-map controls for ternary BYODS providers.
struct with_reverse {};
struct no_reverse {};
struct with_reverse1 {};
struct with_reverse2 {};

// Physical column permutation tag for covering B-Tree (btree_rel).
template <std::size_t... Cols>
struct col_order {
    static constexpr std::size_t arity = sizeof...(Cols);
    static constexpr std::array<std::size_t, sizeof...(Cols)> cols = {Cols...};
};

// Enables compact O(1) CSR trie + NEON SIMD slices inside btree_rel for WCOJ rules.
struct with_trie_csr {};

// Enables single-table deduplication inside default_ds when no looping SCC performs
// full-tuple Total/Delta point lookups on the relation while dynamic.
struct direct_dedup {};

// Logical index hint tag for default_ds.
template <std::size_t... Cols>
struct index_cols {
    static constexpr std::size_t arity = sizeof...(Cols);
    static constexpr std::array<std::size_t, sizeof...(Cols)> cols = {Cols...};
};

// Parallel shard-count hint tag (e.g. ceqrel, default_ds).
template <std::size_t N>
struct shards {
    static_assert(N > 0 && (N & (N - 1)) == 0,
                  "lattix::byods::shards<N> requires a power of two");
    static constexpr std::size_t value = N;
};

// ---------------------------------------------------------------------------
// Internal metaprogramming & container utilities
// ---------------------------------------------------------------------------
namespace detail {

// Binds small trivially-copyable/destructible scalars by value (enabling register pinning
// across side-effecting head inserts without pointer aliasing), and larger/non-trivial
// values (strings, vectors) by const reference (zero copy).
template <typename T>
[[nodiscard]] LATTIX_FORCE_INLINE decltype(auto) bind_col(const T& v) noexcept {
    if constexpr (sizeof(T) <= 16 && std::is_trivially_destructible_v<T> &&
                  std::is_nothrow_copy_constructible_v<T>) {
        return v;
    } else {
        return (v);
    }
}

template <typename K, typename V>
using ByodsMap = ::lattix::FlatHashMap<K, V, ::lattix::TupleHash, ::lattix::TransparentEqual>;

template <typename T>
using ByodsSet = ::lattix::FlatHashSet<T, ::lattix::TupleHash, ::lattix::TransparentEqual>;

template <typename K, typename V>
using ByodsMultiMap =
    ::lattix::ChunkedMultiMap<K, V, ::lattix::TupleHash, ::lattix::TransparentEqual>;

template <typename Tag, typename... Params>
inline constexpr bool has_param_v = (std::is_same_v<Tag, Params> || ...);

template <typename... Params>
consteval TcMode extract_tc_mode() {
    if constexpr (has_param_v<reflexive, Params...>) {
        return TcMode::Reflexive;
    } else if constexpr (has_param_v<anti_reflexive, Params...>) {
        return TcMode::AntiReflexive;
    } else {
        return TcMode::Standard;
    }
}

template <typename... Params>
inline constexpr TcMode tc_mode_v = extract_tc_mode<Params...>();

template <typename... Params>
consteval bool has_reverse1() {
    if constexpr (has_param_v<with_reverse1, Params...>) {
        return true;
    } else if constexpr (has_param_v<no_reverse, Params...>) {
        return false;
    } else if constexpr (has_param_v<with_reverse, Params...>) {
        return true;
    } else if constexpr (has_param_v<with_reverse2, Params...>) {
        return false;
    } else {
        return true;
    }
}

template <typename... Params>
consteval bool has_reverse2() {
    if constexpr (has_param_v<with_reverse2, Params...>) {
        return true;
    } else if constexpr (has_param_v<no_reverse, Params...>) {
        return false;
    } else if constexpr (has_param_v<with_reverse, Params...>) {
        return true;
    } else if constexpr (has_param_v<with_reverse1, Params...>) {
        return false;
    } else {
        return true;
    }
}

template <typename T>
struct is_shards_tag : std::false_type {};
template <std::size_t N>
struct is_shards_tag<shards<N>> : std::true_type {
    static constexpr std::size_t value = N;
};

template <std::size_t DefaultN, typename... Params>
consteval std::size_t extract_shards() {
    std::size_t res = DefaultN;
    (([&] {
        if constexpr (is_shards_tag<Params>::value) {
            res = Params::value;
        }
    }()), ...);
    return res;
}

template <std::size_t DefaultN, typename... Params>
inline constexpr std::size_t shards_v = extract_shards<DefaultN, Params...>();

template <typename T>
struct is_col_order_tag : std::false_type {};
template <std::size_t... Cs>
struct is_col_order_tag<col_order<Cs...>> : std::true_type {};

template <typename T>
struct is_index_cols_tag : std::false_type {};
template <std::size_t... Cs>
struct is_index_cols_tag<index_cols<Cs...>> : std::true_type {};

// Validate column subset indices (< Arity, pairwise distinct).
template <std::size_t Arity, std::size_t... Cols>
consteval bool is_valid_col_subset() {
    constexpr std::array<std::size_t, sizeof...(Cols)> arr = {Cols...};
    for (std::size_t i = 0; i < arr.size(); ++i) {
        if (arr[i] >= Arity) return false;
        for (std::size_t j = i + 1; j < arr.size(); ++j) {
            if (arr[i] == arr[j]) return false;
        }
    }
    return true;
}

template <std::size_t... Cols>
consteval uint64_t col_mask() {
    uint64_t m = 0;
    ((m |= (uint64_t{1} << Cols)), ...);
    return m;
}

template <std::size_t TargetCol, std::size_t... Cols>
consteval std::size_t col_pos_in_pack() {
    constexpr std::array<std::size_t, sizeof...(Cols)> arr = {Cols...};
    for (std::size_t i = 0; i < arr.size(); ++i) {
        if (arr[i] == TargetCol) return i;
    }
    return sizeof...(Cols);
}

template <std::size_t TargetCol, std::size_t... Cols>
inline constexpr bool col_in_pack_v = (col_pos_in_pack<TargetCol, Cols...>() < sizeof...(Cols));

// Compute complementary column index sequence in ascending order: [0..Arity) \ {Cols...}.
template <typename Seq, std::size_t C>
struct append_seq;
template <std::size_t... Is, std::size_t C>
struct append_seq<std::index_sequence<Is...>, C> {
    using type = std::index_sequence<Is..., C>;
};

template <std::size_t Cur, std::size_t Arity, typename Acc, std::size_t... BoundCols>
struct complement_seq_impl {
    using next_acc = std::conditional_t<
        col_in_pack_v<Cur, BoundCols...>,
        Acc,
        typename append_seq<Acc, Cur>::type>;
    using type = typename complement_seq_impl<Cur + 1, Arity, next_acc, BoundCols...>::type;
};

template <std::size_t Arity, typename Acc, std::size_t... BoundCols>
struct complement_seq_impl<Arity, Arity, Acc, BoundCols...> {
    using type = Acc;
};

template <std::size_t Arity, std::size_t... BoundCols>
using complement_seq_t =
    typename complement_seq_impl<0, Arity, std::index_sequence<>, BoundCols...>::type;

template <typename Tuple, typename Seq>
struct tuple_from_seq;
template <typename Tuple, std::size_t... Is>
struct tuple_from_seq<Tuple, std::index_sequence<Is...>> {
    using type = std::tuple<std::tuple_element_t<Is, Tuple>...>;
};

template <typename Tuple, std::size_t... Cols>
using key_tuple_t = std::tuple<std::tuple_element_t<Cols, Tuple>...>;

template <typename Tuple, std::size_t... Cols>
using val_tuple_t = typename tuple_from_seq<
    Tuple, complement_seq_t<std::tuple_size_v<Tuple>, Cols...>>::type;

template <std::size_t... Cols, typename Tuple>
[[nodiscard]] inline key_tuple_t<Tuple, Cols...> project_key(const Tuple& t) {
    return key_tuple_t<Tuple, Cols...>{std::get<Cols>(t)...};
}

template <typename Tuple, std::size_t... Is>
[[nodiscard]] inline std::tuple<std::tuple_element_t<Is, Tuple>...>
project_by_seq(const Tuple& t, std::index_sequence<Is...>) {
    return {std::get<Is>(t)...};
}

template <std::size_t... Cols, typename Tuple>
[[nodiscard]] inline val_tuple_t<Tuple, Cols...> project_val(const Tuple& t) {
    return project_by_seq(t, complement_seq_t<std::tuple_size_v<Tuple>, Cols...>{});
}

template <std::size_t Col, std::size_t... BoundCols, std::size_t... ValCols,
          typename KeyT, typename ValT>
[[nodiscard]] inline decltype(auto) pick_col_from_kv(
    const KeyT& k, const ValT& v, std::index_sequence<ValCols...>) {
    constexpr std::size_t kp = col_pos_in_pack<Col, BoundCols...>();
    if constexpr (kp < sizeof...(BoundCols)) {
        return std::get<kp>(k);
    } else {
        constexpr std::size_t vp = col_pos_in_pack<Col, ValCols...>();
        return std::get<vp>(v);
    }
}

template <typename Tuple, std::size_t... BoundCols, std::size_t... AllCols>
[[nodiscard]] inline Tuple assemble_tuple_impl(
    const key_tuple_t<Tuple, BoundCols...>& k,
    const val_tuple_t<Tuple, BoundCols...>& v,
    std::index_sequence<AllCols...>) {
    using ValSeq = complement_seq_t<std::tuple_size_v<Tuple>, BoundCols...>;
    return Tuple{pick_col_from_kv<AllCols, BoundCols...>(k, v, ValSeq{})...};
}

template <typename Tuple, std::size_t... BoundCols>
[[nodiscard]] inline Tuple assemble_tuple(
    const key_tuple_t<Tuple, BoundCols...>& k,
    const val_tuple_t<Tuple, BoundCols...>& v) {
    return assemble_tuple_impl<Tuple, BoundCols...>(
        k, v, std::make_index_sequence<std::tuple_size_v<Tuple>>{});
}

// Reorders a key tuple whose columns are `SrcCols...` into `DstCols...` order
// (requires {SrcCols...} == {DstCols...}).
template <typename Tuple, std::size_t... DstCols, std::size_t... SrcCols>
[[nodiscard]] inline key_tuple_t<Tuple, DstCols...> reorder_key_seq(
    const key_tuple_t<Tuple, SrcCols...>& src_key,
    std::index_sequence<DstCols...>,
    std::index_sequence<SrcCols...>) {
    return key_tuple_t<Tuple, DstCols...>{
        std::get<col_pos_in_pack<DstCols, SrcCols...>()>(src_key)...};
}

// Type-list filtering helpers.
template <typename... Ts>
struct TypeList {};

template <typename ListA, typename ListB>
struct TypeListConcat;
template <typename... As, typename... Bs>
struct TypeListConcat<TypeList<As...>, TypeList<Bs...>> {
    using type = TypeList<As..., Bs...>;
};

template <template <typename> class Pred, typename... Ts>
struct FilterTypes;
template <template <typename> class Pred>
struct FilterTypes<Pred> {
    using type = TypeList<>;
};
template <template <typename> class Pred, typename Head, typename... Tail>
struct FilterTypes<Pred, Head, Tail...> {
    using rest = typename FilterTypes<Pred, Tail...>::type;
    using type = std::conditional_t<
        Pred<Head>::value,
        typename TypeListConcat<TypeList<Head>, rest>::type,
        rest>;
};

// ---------------------------------------------------------------------------
// Generic lightweight vector-backed / single / chained ranges for IndexView
// ---------------------------------------------------------------------------
template <typename T>
struct VecRange {
    std::vector<T> data;

    using value_type = T;
    using iterator = typename std::vector<T>::const_iterator;
    using const_iterator = iterator;

    [[nodiscard]] const_iterator begin() const noexcept { return data.cbegin(); }
    [[nodiscard]] const_iterator end() const noexcept { return data.cend(); }
    [[nodiscard]] bool empty() const noexcept { return data.empty(); }
    [[nodiscard]] std::size_t size() const noexcept { return data.size(); }
};

template <typename T>
struct SingleOrEmptyRange {
    std::optional<T> item;

    struct iterator {
        using iterator_category = std::forward_iterator_tag;
        using value_type = T;
        using difference_type = std::ptrdiff_t;
        using pointer = const T*;
        using reference = const T&;

        const T* ptr = nullptr;

        [[nodiscard]] reference operator*() const noexcept { return *ptr; }
        [[nodiscard]] pointer operator->() const noexcept { return ptr; }
        iterator& operator++() noexcept {
            ptr = nullptr;
            return *this;
        }
        iterator operator++(int) noexcept {
            auto tmp = *this;
            ++(*this);
            return tmp;
        }
        [[nodiscard]] bool operator==(const iterator& o) const noexcept { return ptr == o.ptr; }
    };

    [[nodiscard]] iterator begin() const noexcept {
        return item.has_value() ? iterator{&(*item)} : iterator{nullptr};
    }
    [[nodiscard]] iterator end() const noexcept { return iterator{nullptr}; }
    [[nodiscard]] bool empty() const noexcept { return !item.has_value(); }
    [[nodiscard]] std::size_t size() const noexcept { return item.has_value() ? 1 : 0; }
};

// Zero-allocation chained range over two ranges of identical value_type.
template <typename RangeA, typename RangeB>
class ChainedRange {
public:
    using iter_a = decltype(std::declval<const RangeA&>().begin());
    using end_a = decltype(std::declval<const RangeA&>().end());
    using iter_b = decltype(std::declval<const RangeB&>().begin());
    using end_b = decltype(std::declval<const RangeB&>().end());
    using value_type = typename std::iterator_traits<iter_a>::value_type;

    ChainedRange(RangeA a, RangeB b) : a_(std::move(a)), b_(std::move(b)) {}

    class iterator {
    public:
        using iterator_category = std::input_iterator_tag;
        using value_type = ChainedRange::value_type;
        using difference_type = std::ptrdiff_t;

        iterator() = default;

        iterator(iter_a ia, end_a ea, iter_b ib, end_b eb)
            : ia_(std::move(ia)), ea_(std::move(ea)),
              ib_(std::move(ib)), eb_(std::move(eb)) {
            if (ia_ != ea_) {
                in_first_ = true;
                at_end_ = false;
            } else if (ib_ != eb_) {
                in_first_ = false;
                at_end_ = false;
            } else {
                in_first_ = false;
                at_end_ = true;
            }
        }

        static iterator make_end(end_a ea, end_b eb) {
            iterator it;
            it.ea_ = std::move(ea);
            it.eb_ = std::move(eb);
            it.in_first_ = false;
            it.at_end_ = true;
            return it;
        }

        [[nodiscard]] decltype(auto) operator*() const {
            if (in_first_) return *ia_;
            return *ib_;
        }

        iterator& operator++() {
            if (in_first_) {
                ++ia_;
                if (ia_ == ea_) {
                    in_first_ = false;
                    if (ib_ == eb_) at_end_ = true;
                }
            } else if (!at_end_) {
                ++ib_;
                if (ib_ == eb_) at_end_ = true;
            }
            return *this;
        }

        void operator++(int) { ++(*this); }

        [[nodiscard]] bool operator==(const iterator& o) const {
            if (at_end_ && o.at_end_) return true;
            if (at_end_ != o.at_end_) return false;
            if (in_first_ != o.in_first_) return false;
            return in_first_ ? (ia_ == o.ia_) : (ib_ == o.ib_);
        }

    private:
        iter_a ia_{};
        end_a ea_{};
        iter_b ib_{};
        end_b eb_{};
        bool in_first_ = false;
        bool at_end_ = true;
    };

    [[nodiscard]] iterator begin() const {
        return iterator(a_.begin(), a_.end(), b_.begin(), b_.end());
    }

    [[nodiscard]] iterator end() const {
        return iterator::make_end(a_.end(), b_.end());
    }

    [[nodiscard]] bool empty() const { return a_.empty() && b_.empty(); }

private:
    RangeA a_;
    RangeB b_;
};

template <typename ValT, typename View, typename KeyT>
[[nodiscard]] inline VecRange<ValT> collect_get(const View& v, const KeyT& k) {
    VecRange<ValT> out;
    v.for_each(k, [&](const ValT& val) { out.data.push_back(val); });
    return out;
}

template <typename KeyT, typename ValT, typename View>
[[nodiscard]] inline VecRange<std::pair<KeyT, ValT>> collect_iter_all(const View& v) {
    VecRange<std::pair<KeyT, ValT>> out;
    v.for_each_all([&](const KeyT& k, const ValT& val) { out.data.emplace_back(k, val); });
    return out;
}

} // namespace detail

// ---------------------------------------------------------------------------
// Generic CombinedIndexView<ViewA, ViewB> (disjoint Total U Delta)
// ---------------------------------------------------------------------------
template <typename ViewA, typename ViewB>
class CombinedIndexView {
public:
    using tuple_type = typename ViewA::tuple_type;
    using key_type = typename ViewA::key_type;
    using value_type = typename ViewA::value_type;

    CombinedIndexView(ViewA a, ViewB b) : a_(std::move(a)), b_(std::move(b)) {}

    template <typename Fn>
    LATTIX_FORCE_INLINE void for_each(const key_type& key, Fn&& fn) const {
        a_.for_each(key, fn);
        b_.for_each(key, fn);
    }

    template <typename Fn>
    void for_each_all(Fn&& fn) const {
        a_.for_each_all(fn);
        b_.for_each_all(fn);
    }

    template <typename Fn>
    LATTIX_FORCE_INLINE void for_each_tuple(Fn&& fn) const {
        a_.for_each_tuple(fn);
        b_.for_each_tuple(fn);
    }

    template <typename Fn>
    void parallel_for_each_tuple(Fn&& fn) const
        requires requires(const ViewA& a, const ViewB& b, Fn&& f) {
            a.parallel_for_each_tuple(f);
            b.parallel_for_each_tuple(f);
        } {
        a_.parallel_for_each_tuple(fn);
        b_.parallel_for_each_tuple(fn);
    }

    [[nodiscard]] auto get(const key_type& key) const {
        return detail::ChainedRange(a_.get(key), b_.get(key));
    }

    [[nodiscard]] auto iter_all() const {
        return detail::ChainedRange(a_.iter_all(), b_.iter_all());
    }

    [[nodiscard]] LATTIX_FORCE_INLINE bool contains(const key_type& key) const {
        return a_.contains(key) || b_.contains(key);
    }

    [[nodiscard]] std::size_t len_estimate() const {
        return a_.len_estimate() + b_.len_estimate();
    }

    [[nodiscard]] bool empty() const {
        return a_.empty() && b_.empty();
    }

private:
    ViewA a_;
    ViewB b_;
};

// Zero-copy parallel iteration helper: delegates directly to view.parallel_for_each_tuple
// when the provider supports lock-free parallel scans (default_ds, LatticeRel), falling back
// to vector materialization for tree/closure providers.
template <typename View, typename Fn>
inline void parallel_for_view(const View& view, Fn&& fn) {
    if constexpr (requires { view.parallel_for_each_tuple(fn); }) {
        view.parallel_for_each_tuple(std::forward<Fn>(fn));
    } else {
        std::vector<typename View::tuple_type> vec;
        vec.reserve(view.len_estimate());
        view.for_each_tuple([&](const auto& t) { vec.push_back(t); });
        ::lattix::ThreadPool::global().parallel_for(
            0, vec.size(),
            [&](std::size_t wid, std::size_t idx) { fn(wid, vec[idx]); },
            64);
    }
}

// ---------------------------------------------------------------------------
// C++20 BYODS Concepts
// ---------------------------------------------------------------------------
template <typename V, typename Tuple, std::size_t... Cols>
concept ByodsIndexView = requires(
    const V& v,
    const detail::key_tuple_t<Tuple, Cols...>& k) {
    typename V::tuple_type;
    typename V::key_type;
    typename V::value_type;
    { v.contains(k) } -> std::convertible_to<bool>;
    { v.len_estimate() } -> std::convertible_to<std::size_t>;
    { v.empty() } -> std::convertible_to<bool>;
    v.for_each(k, [](const detail::val_tuple_t<Tuple, Cols...>&) {});
    v.for_each_all([](const detail::key_tuple_t<Tuple, Cols...>&,
                      const detail::val_tuple_t<Tuple, Cols...>&) {});
    v.for_each_tuple([](const Tuple&) {});
    v.get(k).begin();
    v.get(k).end();
    v.iter_all().begin();
    v.iter_all().end();
};

template <typename Rel, typename Tuple>
concept ByodsRelation = requires(Rel& r, const Rel& cr, const Tuple& t, std::size_t wid) {
    typename Rel::tuple_type;
    { r.insert(t) } -> std::convertible_to<bool>;
    { r.insert_parallel(wid, t) } -> std::convertible_to<bool>;
    { r.insert_concurrent(t) } -> std::convertible_to<bool>;
    { r.prepare_scc() };
    { r.merge_delta() } -> std::convertible_to<bool>;
    { r.update_indices() };
    { cr.contains(t) } -> std::convertible_to<bool>;
    { cr.len() } -> std::convertible_to<std::size_t>;
    { cr.size() } -> std::convertible_to<std::size_t>;
    { cr.empty() } -> std::convertible_to<bool>;
    { cr.delta_empty() } -> std::convertible_to<bool>;
    { r.clear() };
    { cr.to_vec() } -> std::same_as<std::vector<Tuple>>;
    { cr.template total_view<>() } -> ByodsIndexView<Tuple>;
    { cr.template delta_view<>() } -> ByodsIndexView<Tuple>;
    { cr.template combined_view<>() } -> ByodsIndexView<Tuple>;
};

template <typename Prov, typename Tuple>
concept ByodsProvider = requires(typename Prov::RelType& r, const typename Prov::RelType& cr,
                                 const Tuple& t, std::size_t wid) {
    typename Prov::tuple_type;
    typename Prov::RelType;
    requires std::same_as<typename Prov::tuple_type, Tuple>;
    requires ByodsRelation<typename Prov::RelType, Tuple>;
    { Prov::make_rel() } -> std::same_as<typename Prov::RelType>;
    { Prov::template make_total_view<>(cr) } -> ByodsIndexView<Tuple>;
    { Prov::template make_delta_view<>(cr) } -> ByodsIndexView<Tuple>;
    { Prov::template make_combined_view<>(cr) } -> ByodsIndexView<Tuple>;
    { Prov::insert(r, t) } -> std::convertible_to<bool>;
    { Prov::insert_parallel(r, wid, t) } -> std::convertible_to<bool>;
    { Prov::prepare_scc(r) };
    { Prov::merge_delta(r) } -> std::convertible_to<bool>;
    { Prov::update_indices(r) };
};

template <typename C, typename Key>
concept WcojTrieCursor = requires(C& c, const C& cc, const Key& k) {
    { cc.at_end() } -> std::convertible_to<bool>;
    { cc.key() } -> std::convertible_to<const Key&>;
    { c.next() };
    { c.seek(k) };
};

// ---------------------------------------------------------------------------
// CRTP Helper for Uniform Static Provider Facade
// ---------------------------------------------------------------------------
template <typename Derived, typename Tuple, bool Parallel>
struct ProviderBase {
    using tuple_type = Tuple;
    static constexpr bool is_parallel = Parallel;
    static constexpr std::size_t arity = std::tuple_size_v<Tuple>;

    static auto make_rel() { return typename Derived::RelType{}; }

    template <std::size_t... Cols, typename Rel>
    static auto make_total_view(const Rel& r) {
        return r.template total_view<Cols...>();
    }

    template <std::size_t... Cols, typename Rel>
    static auto make_delta_view(const Rel& r) {
        return r.template delta_view<Cols...>();
    }

    template <std::size_t... Cols, typename Rel>
    static auto make_combined_view(const Rel& r) {
        return r.template combined_view<Cols...>();
    }

    template <RelVersion Ver, std::size_t... Cols, typename Rel>
    static auto make_view(const Rel& r) {
        return r.template view<Ver, Cols...>();
    }

    template <typename Rel>
    static bool insert(Rel& r, const Tuple& t) {
        return r.insert(t);
    }

    template <typename Rel>
    static bool insert(Rel& r, Tuple&& t) {
        return r.insert(std::move(t));
    }

    template <typename Rel>
    static bool insert_parallel(Rel& r, std::size_t worker_id, const Tuple& t) {
        return r.insert_parallel(worker_id, t);
    }

    template <typename Rel>
    static bool insert_concurrent(Rel& r, const Tuple& t) {
        return r.insert_concurrent(t);
    }

    template <typename Rel>
    static void prepare_scc(Rel& r) {
        r.prepare_scc();
    }

    template <typename Rel>
    static bool merge_delta(Rel& r) {
        return r.merge_delta();
    }

    template <typename Rel>
    static void update_indices(Rel& r) {
        r.update_indices();
    }
};

// ---------------------------------------------------------------------------
// default_ds<Tuple, Parallel, Params...>
// Standard FlatHashSet + ChunkedMultiMap relation provider matching the BYODS
// contract. Accepts `lattix::byods::index_cols<C0, ...>` tags in `Params...`
// to materialize O(1) hash indices for requested partial column subsets.
// ---------------------------------------------------------------------------
namespace detail {

template <typename Tuple, typename IndexTag>
struct DefaultIndexSlot;

template <typename Tuple, std::size_t... Cs>
struct DefaultIndexSlot<Tuple, index_cols<Cs...>> {
    static constexpr uint64_t mask = col_mask<Cs...>();
    using tag_type = index_cols<Cs...>;
    using key_type = key_tuple_t<Tuple, Cs...>;
    using val_type = val_tuple_t<Tuple, Cs...>;

    ByodsMultiMap<key_type, val_type> map;

    void insert_tuple(const Tuple& t) {
        map.insert(project_key<Cs...>(t), project_val<Cs...>(t));
    }

    void build_from_vec(const std::vector<Tuple>& vec) {
        map.build_bulk(
            vec.size(),
            [&](std::size_t i) { return project_key<Cs...>(vec[i]); },
            [&](std::size_t i) { return project_val<Cs...>(vec[i]); });
    }

    void clear() noexcept { map.clear(); }

    template <std::size_t... QueryCols>
    [[nodiscard]] key_type reorder_query_key(const key_tuple_t<Tuple, QueryCols...>& qk) const {
        return reorder_key_seq<Tuple>(
            qk, std::index_sequence<Cs...>{}, std::index_sequence<QueryCols...>{});
    }
};

template <typename Tuple, typename List>
struct DefaultIndexStorage;

template <typename Tuple, typename... Tags>
struct DefaultIndexStorage<Tuple, TypeList<Tags...>> {
    static constexpr std::size_t count = sizeof...(Tags);
    std::tuple<DefaultIndexSlot<Tuple, Tags>...> slots;

    void insert_tuple(const Tuple& t) {
        std::apply([&](auto&... s) { (s.insert_tuple(t), ...); }, slots);
    }

    void build_from_vec(const std::vector<Tuple>& vec) {
        std::apply([&](auto&... s) { (s.build_from_vec(vec), ...); }, slots);
    }

    void build_from_vec_par(const std::vector<Tuple>& vec) {
        if constexpr (count >= 2) {
            if (vec.size() >= 1024) {
                std::apply(
                    [&](auto&... s) {
                        ::lattix::ThreadPool::global().parallel_invoke(
                            [&]() { s.build_from_vec(vec); }...);
                    },
                    slots);
                return;
            }
        }
        build_from_vec(vec);
    }

    void clear() noexcept {
        std::apply([](auto&... s) { (s.clear(), ...); }, slots);
    }

    template <uint64_t TargetMask>
    static consteval std::size_t find_slot_index() {
        std::size_t idx = 0;
        std::size_t found = count;
        (([&] {
            if (found == count && DefaultIndexSlot<Tuple, Tags>::mask == TargetMask) {
                found = idx;
            }
            ++idx;
        }()), ...);
        return found;
    }
};

} // namespace detail

template <typename Tuple, bool Parallel = false, typename... Params>
struct default_ds : ProviderBase<default_ds<Tuple, Parallel, Params...>, Tuple, Parallel> {
    static constexpr std::size_t arity = std::tuple_size_v<Tuple>;
    static constexpr std::size_t num_shards = detail::shards_v<64, Params...>;
    static constexpr bool use_direct_dedup = detail::has_param_v<direct_dedup, Params...>;
    using IndexTagList = typename detail::FilterTypes<detail::is_index_cols_tag, Params...>::type;
    using IndexStorage = detail::DefaultIndexStorage<Tuple, IndexTagList>;

    struct SeenStorage {
        struct alignas(64) ShardSet {
            detail::ByodsSet<Tuple> set;
        };

        [[nodiscard]] static constexpr std::size_t part_of(std::size_t h) noexcept {
            return ::lattix::PartitionedDelta<Tuple, num_shards>::partition_of_hash(h);
        }

        std::conditional_t<Parallel, std::array<ShardSet, num_shards>, detail::ByodsSet<Tuple>>
            store{};

        [[nodiscard]] static std::size_t hash_key(const Tuple& t) noexcept {
            return ::lattix::TupleHash{}(t);
        }

        [[nodiscard]] bool empty() const noexcept {
            if constexpr (Parallel) {
                for (const auto& sh : store) {
                    if (!sh.set.empty()) return false;
                }
                return true;
            } else {
                return store.empty();
            }
        }

        [[nodiscard]] bool contains_with_hash(const Tuple& t, std::size_t h) const noexcept {
            if constexpr (Parallel) {
                return store[part_of(h)].set.contains_with_hash(t, h);
            } else {
                return store.contains_with_hash(t, h);
            }
        }

        [[nodiscard]] bool contains(const Tuple& t) const noexcept {
            return contains_with_hash(t, hash_key(t));
        }

        bool insert_with_hash(const Tuple& t, std::size_t h) {
            if constexpr (Parallel) {
                return store[part_of(h)].set.insert_with_hash(t, h).second;
            } else {
                return store.insert_with_hash(t, h).second;
            }
        }

        bool insert(const Tuple& t) {
            return insert_with_hash(t, hash_key(t));
        }

        void clear() noexcept {
            if constexpr (Parallel) {
                for (auto& sh : store) sh.set.clear();
            } else {
                store.clear();
            }
        }

        void swap(SeenStorage& other) noexcept {
            if constexpr (Parallel) {
                for (std::size_t p = 0; p < num_shards; ++p) {
                    store[p].set.swap(other.store[p].set);
                }
            } else {
                store.swap(other.store);
            }
        }
    };

    struct TableState {
        std::vector<Tuple> vec;
        IndexStorage indices;

        void add_unique(const Tuple& t) {
            vec.push_back(t);
            indices.insert_tuple(t);
        }

        void add_unique(Tuple&& t) {
            indices.insert_tuple(t);
            vec.push_back(std::move(t));
        }

        void rebuild_indices_from_vec() {
            if constexpr (IndexStorage::count > 0) {
                if constexpr (Parallel) {
                    indices.build_from_vec_par(vec);
                } else {
                    indices.build_from_vec(vec);
                }
            }
        }

        void merge_from_disjoint(TableState& src) {
            if (src.vec.empty()) return;
            if (vec.empty()) {
                vec.swap(src.vec);
                indices = std::move(src.indices);
                src.clear();
                return;
            }
            const std::size_t needed = vec.size() + src.vec.size();
            if (vec.capacity() < needed) {
                vec.reserve(std::max(needed, vec.capacity() * 2));
            }
            vec.insert(vec.end(),
                       std::make_move_iterator(src.vec.begin()),
                       std::make_move_iterator(src.vec.end()));
            if constexpr (IndexStorage::count > 0) {
                if constexpr (Parallel && IndexStorage::count >= 2) {
                    if (needed >= 1024) {
                        [&]<std::size_t... Is>(std::index_sequence<Is...>) {
                            ::lattix::ThreadPool::global().parallel_invoke(
                                [&]() {
                                    std::get<Is>(indices.slots).map.merge_from(
                                        std::get<Is>(src.indices.slots).map);
                                }...);
                        }(std::make_index_sequence<IndexStorage::count>{});
                        src.clear();
                        return;
                    }
                }
                [&]<std::size_t... Is>(std::index_sequence<Is...>) {
                    (std::get<Is>(indices.slots).map.merge_from(
                         std::get<Is>(src.indices.slots).map),
                     ...);
                }(std::make_index_sequence<IndexStorage::count>{});
            }
            src.clear();
        }

        [[nodiscard]] std::size_t size() const noexcept { return vec.size(); }
        [[nodiscard]] bool empty() const noexcept { return vec.empty(); }

        void clear() noexcept {
            vec.clear();
            indices.clear();
        }
    };

    template <RelVersion Ver, std::size_t... Cols>
    class VersionedIndexView {
        static_assert(detail::is_valid_col_subset<arity, Cols...>(), "Invalid column subset");
        static constexpr uint64_t mask = detail::col_mask<Cols...>();
        static constexpr std::size_t slot_idx = IndexStorage::template find_slot_index<mask>();
        static constexpr bool has_materialized_slot = (slot_idx < IndexStorage::count);
        static constexpr bool is_delta_ver = (Ver == RelVersion::Delta);
        static constexpr bool use_fast_probe =
            !Parallel && use_direct_dedup && !is_delta_ver && (sizeof...(Cols) == arity);
        static constexpr bool is_canonical_full = []() consteval {
            if constexpr (sizeof...(Cols) != arity) return false;
            constexpr std::array<std::size_t, sizeof...(Cols)> arr = {Cols...};
            for (std::size_t i = 0; i < arr.size(); ++i) {
                if (arr[i] != i) return false;
            }
            return true;
        }();
        struct EmptyProbe {};
        using ProbeField =
            std::conditional_t<use_fast_probe, typename detail::ByodsSet<Tuple>::FastProbe, EmptyProbe>;

    public:
        using tuple_type = Tuple;
        using key_type = detail::key_tuple_t<Tuple, Cols...>;
        using value_type = detail::val_tuple_t<Tuple, Cols...>;

        VersionedIndexView(const TableState* tbl,
                           const SeenStorage* all_seen,
                           const SeenStorage* delta_set) noexcept
            : tbl_(tbl), all_seen_(all_seen), delta_set_(delta_set) {
            if constexpr (use_fast_probe) {
                if (tbl_ && !tbl_->empty() && all_seen_) {
                    fast_probe_ = all_seen_->store.make_fast_probe();
                }
            }
        }

        template <typename Fn>
        LATTIX_FORCE_INLINE void for_each(const key_type& key, Fn&& fn) const {
            if constexpr (use_fast_probe) {
                if (contains(key)) {
                    fn(value_type{});
                }
                return;
            }
            if (!tbl_ || tbl_->empty()) return;
            if constexpr (sizeof...(Cols) == 0) {
                for (const auto& t : tbl_->vec) {
                    fn(t);
                }
            } else if constexpr (sizeof...(Cols) == arity) {
                if (contains_full_key(key)) {
                    fn(value_type{});
                }
            } else if constexpr (has_materialized_slot) {
                const auto& slot = std::get<slot_idx>(tbl_->indices.slots);
                auto norm_key = slot.template reorder_query_key<Cols...>(key);
                slot.map.for_each(norm_key, fn);
            } else {
                for (const auto& t : tbl_->vec) {
                    if (detail::project_key<Cols...>(t) == key) {
                        fn(detail::project_val<Cols...>(t));
                    }
                }
            }
        }

        template <typename Fn>
        void for_each_all(Fn&& fn) const {
            if (!tbl_ || tbl_->empty()) return;
            for (const auto& t : tbl_->vec) {
                fn(detail::project_key<Cols...>(t), detail::project_val<Cols...>(t));
            }
        }

        template <typename Fn>
        LATTIX_FORCE_INLINE void for_each_tuple(Fn&& fn) const {
            if (!tbl_ || tbl_->empty()) return;
            const Tuple* ptr = tbl_->vec.data();
            const std::size_t n = tbl_->vec.size();
            for (std::size_t i = 0; i < n; ++i) {
                fn(ptr[i]);
            }
        }

        template <typename Fn>
        void parallel_for_each_tuple(Fn&& fn) const {
            if (!tbl_ || tbl_->empty()) return;
            const auto& vec = tbl_->vec;
            if (vec.size() < 128) {
                for (const auto& t : vec) {
                    fn(static_cast<std::size_t>(0), t);
                }
                return;
            }
            ::lattix::ThreadPool::global().parallel_for(
                0, vec.size(),
                [&](std::size_t wid, std::size_t idx) { fn(wid, vec[idx]); },
                64);
        }

        [[nodiscard]] auto get(const key_type& key) const {
            if constexpr (sizeof...(Cols) == arity) {
                detail::SingleOrEmptyRange<value_type> r;
                if (contains(key)) r.item.emplace();
                return r;
            } else if constexpr (has_materialized_slot && sizeof...(Cols) > 0) {
                using SlotT = std::tuple_element_t<slot_idx, decltype(tbl_->indices.slots)>;
                using RangeT = typename decltype(SlotT::map)::ValueRange;
                if (!tbl_ || tbl_->empty()) return RangeT{};
                const auto& slot = std::get<slot_idx>(tbl_->indices.slots);
                return slot.map.get(slot.template reorder_query_key<Cols...>(key));
            } else {
                return detail::collect_get<value_type>(*this, key);
            }
        }

        [[nodiscard]] auto iter_all() const {
            return detail::collect_iter_all<key_type, value_type>(*this);
        }

        [[nodiscard]] LATTIX_FORCE_INLINE bool contains(const key_type& key) const noexcept {
            if constexpr (use_fast_probe) {
                if constexpr (is_canonical_full) {
                    return fast_probe_.contains(key);
                } else {
                    Tuple full = detail::assemble_tuple<Tuple, Cols...>(key, value_type{});
                    return fast_probe_.contains(full);
                }
            }
            if (!tbl_ || tbl_->empty()) return false;
            if constexpr (sizeof...(Cols) == 0) {
                return !tbl_->empty();
            } else if constexpr (sizeof...(Cols) == arity) {
                return contains_full_key(key);
            } else if constexpr (has_materialized_slot) {
                const auto& slot = std::get<slot_idx>(tbl_->indices.slots);
                return slot.map.contains_key(slot.template reorder_query_key<Cols...>(key));
            } else {
                for (const auto& t : tbl_->vec) {
                    if (detail::project_key<Cols...>(t) == key) return true;
                }
                return false;
            }
        }

        [[nodiscard]] std::size_t len_estimate() const noexcept {
            if (!tbl_) return 0;
            if constexpr (sizeof...(Cols) == 0) return tbl_->empty() ? 0 : 1;
            if constexpr (has_materialized_slot) {
                return std::get<slot_idx>(tbl_->indices.slots).map.key_count();
            }
            return tbl_->size();
        }

        [[nodiscard]] bool empty() const noexcept { return !tbl_ || tbl_->empty(); }

    private:
        [[nodiscard]] LATTIX_FORCE_INLINE bool contains_full_key(const key_type& key) const noexcept {
            if constexpr (is_canonical_full) {
                const std::size_t h = SeenStorage::hash_key(key);
                if constexpr (is_delta_ver) {
                    return delta_set_ && delta_set_->contains_with_hash(key, h);
                } else if constexpr (use_direct_dedup) {
                    return all_seen_ && all_seen_->contains_with_hash(key, h);
                } else {
                    if (!all_seen_ || !all_seen_->contains_with_hash(key, h)) return false;
                    return !delta_set_ || !delta_set_->contains_with_hash(key, h);
                }
            } else {
                Tuple full = detail::assemble_tuple<Tuple, Cols...>(key, value_type{});
                const std::size_t h = SeenStorage::hash_key(full);
                if constexpr (is_delta_ver) {
                    return delta_set_ && delta_set_->contains_with_hash(full, h);
                } else if constexpr (use_direct_dedup) {
                    return all_seen_ && all_seen_->contains_with_hash(full, h);
                } else {
                    if (!all_seen_ || !all_seen_->contains_with_hash(full, h)) return false;
                    return !delta_set_ || !delta_set_->contains_with_hash(full, h);
                }
            }
        }

        const TableState* tbl_ = nullptr;
        const SeenStorage* all_seen_ = nullptr;
        const SeenStorage* delta_set_ = nullptr;
        [[no_unique_address]] ProbeField fast_probe_{};
    };

    template <std::size_t... Cols>
    using IndexView = VersionedIndexView<RelVersion::Total, Cols...>;

    template <std::size_t... Cols>
    using DeltaView = VersionedIndexView<RelVersion::Delta, Cols...>;

    template <std::size_t... Cols>
    using CombinedView = CombinedIndexView<IndexView<Cols...>, DeltaView<Cols...>>;

    class RelType {
    public:
        using tuple_type = Tuple;
        using provider_type = default_ds<Tuple, Parallel, Params...>;
        static constexpr bool is_parallel = Parallel;
        static constexpr std::size_t arity = std::tuple_size_v<Tuple>;

        RelType() {
            if constexpr (Parallel) {
                const std::size_t nw =
                    std::max<std::size_t>(::lattix::ThreadPool::global().num_threads(), 16);
                part_delta_.reset_workers(nw);
                worker_caches_.resize(nw);
            }
        }

        bool insert(const Tuple& t) {
            if constexpr (use_direct_dedup) {
                if (!all_seen_.insert(t)) return false;
                new_vec_.push_back(t);
                return true;
            } else {
                const std::size_t h = SeenStorage::hash_key(t);
                if (all_seen_.contains_with_hash(t, h)) return false;
                if (!new_set_.insert_with_hash(t, h)) return false;
                new_vec_.push_back(t);
                return true;
            }
        }

        bool insert(Tuple&& t) {
            if constexpr (use_direct_dedup) {
                if (!all_seen_.insert(t)) return false;
                new_vec_.push_back(std::move(t));
                return true;
            } else {
                const std::size_t h = SeenStorage::hash_key(t);
                if (all_seen_.contains_with_hash(t, h)) return false;
                if (!new_set_.insert_with_hash(t, h)) return false;
                new_vec_.push_back(std::move(t));
                return true;
            }
        }

        template <typename... Args>
            requires (sizeof...(Args) == arity && std::constructible_from<Tuple, Args...>)
        bool emplace(Args&&... args) {
            return insert(Tuple(std::forward<Args>(args)...));
        }

        void push_back(const Tuple& t) { (void)insert(t); }
        void push_back(Tuple&& t) { (void)insert(std::move(t)); }

        bool insert_parallel(std::size_t worker_id, const Tuple& t) {
            const std::size_t h = SeenStorage::hash_key(t);
            if (all_seen_.contains_with_hash(t, h)) return false;
            if constexpr (Parallel) {
                const std::size_t part = SeenStorage::part_of(h);
                auto& s = shards_[part];
                std::lock_guard<std::mutex> lk(s.mtx);
                if (s.pending_set.insert_with_hash(t, h).second) {
                    has_pending_set_.store(true, std::memory_order_relaxed);
                    return true;
                }
                return false;
            } else {
                (void)worker_id;
                return insert(t);
            }
        }

        // 3-tier lock-free + bounded-batch parallel insert when caller guarantees `worker_id`
        // is unique per active thread (e.g. inside ThreadPool::parallel_for):
        //   Tier 1: Read-only `all_seen_` filter (eliminates all cross-wave duplicates lock-free).
        //   Tier 2: Worker-local 4096-slot epoch-stamped direct-mapped cache (eliminates local
        //           within-wave duplicate storms in L1/L2 cache with 0 locks and 0 atomics).
        //   Tier 3: Bounded batch spill (1024 tuples/bucket -> deduplicate into per-shard
        //           `pending_set` under shard mutex `1/64`), capping pending buffer memory at
        //           <= ~8-16 MB even under O(N^3) duplicate storms!
        void insert_lockfree(std::size_t worker_id, const Tuple& t) {
            const std::size_t h = SeenStorage::hash_key(t);
            if (all_seen_.contains_with_hash(t, h)) return;
            if constexpr (Parallel) {
                const std::size_t part = SeenStorage::part_of(h);
                if (worker_id < part_delta_.num_workers()) {
                    if constexpr (std::is_default_constructible_v<Tuple>) {
                        auto& wc = worker_caches_[worker_id];
                        if (!wc.slots) {
                            wc.slots = std::make_unique<CacheSlot[]>(kWorkerCacheSize);
                        }
                        auto& slot = wc.slots[h & (kWorkerCacheSize - 1)];
                        if (slot.epoch == worker_cache_epoch_ && slot.val == t) {
                            return;
                        }
                        slot.epoch = worker_cache_epoch_;
                        slot.val = t;
                    }
                    const std::size_t bsz = part_delta_.push_to_part_counted(worker_id, part, t);
                    if (bsz >= kBatchSpillThreshold) [[unlikely]] {
                        spill_worker_bucket(worker_id, part);
                    }
                } else {
                    auto& s = shards_[part];
                    std::lock_guard<std::mutex> lk(s.mtx);
                    if (s.pending_set.insert_with_hash(t, h).second) {
                        has_pending_set_.store(true, std::memory_order_relaxed);
                    }
                }
            } else {
                (void)worker_id;
                (void)insert(t);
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
            drain_shards_to_new();
            if (!delta_.empty()) {
                total_.merge_from_disjoint(delta_);
                delta_set_.clear();
            }
            if (!new_vec_.empty()) {
                if constexpr (use_direct_dedup) {
                    if (total_.empty()) {
                        total_.vec.swap(new_vec_);
                        new_vec_.clear();
                        total_.rebuild_indices_from_vec();
                    } else {
                        total_.vec.reserve(total_.vec.size() + new_vec_.size());
                        for (auto& t : new_vec_) {
                            total_.add_unique(std::move(t));
                        }
                        new_vec_.clear();
                    }
                } else {
                    fold_new_set_into_all_seen(/*clear_new_set=*/true);
                    if (total_.empty()) {
                        total_.vec.swap(new_vec_);
                        new_vec_.clear();
                        total_.rebuild_indices_from_vec();
                    } else {
                        total_.vec.reserve(total_.vec.size() + new_vec_.size());
                        for (auto& t : new_vec_) {
                            total_.add_unique(std::move(t));
                        }
                        new_vec_.clear();
                    }
                }
            }
            delta_ = std::move(total_);
            total_.clear();
            if constexpr (!use_direct_dedup) {
                copy_all_seen_to_delta_set();
            }
        }

        bool merge_delta() {
            drain_shards_to_new();
            if (!delta_.empty()) {
                total_.merge_from_disjoint(delta_);
                if constexpr (!use_direct_dedup) {
                    delta_set_.clear();
                }
            }
            if (new_vec_.empty()) {
                return false;
            }
            if constexpr (!use_direct_dedup) {
                fold_new_set_into_all_seen(/*clear_new_set=*/false);
                delta_set_.swap(new_set_);
                new_set_.clear();
            }
            delta_.vec.swap(new_vec_);
            new_vec_.clear();
            delta_.rebuild_indices_from_vec();
            return !delta_.empty();
        }

        void update_indices() {
            drain_shards_to_new();
            if (!delta_.empty()) {
                total_.merge_from_disjoint(delta_);
                if constexpr (!use_direct_dedup) {
                    delta_set_.clear();
                }
            }
            if (!new_vec_.empty()) {
                if constexpr (!use_direct_dedup) {
                    fold_new_set_into_all_seen(/*clear_new_set=*/true);
                }
                if (total_.empty()) {
                    total_.vec.swap(new_vec_);
                    new_vec_.clear();
                    total_.rebuild_indices_from_vec();
                } else {
                    total_.vec.reserve(total_.vec.size() + new_vec_.size());
                    for (auto& t : new_vec_) {
                        total_.add_unique(std::move(t));
                    }
                    new_vec_.clear();
                }
            }
        }

        template <std::size_t... Cols>
        void ensure_index() {}

        template <std::size_t... Cols>
        [[nodiscard]] IndexView<Cols...> total_view() const {
            return IndexView<Cols...>(&total_, &all_seen_, &delta_set_);
        }

        template <std::size_t... Cols>
        [[nodiscard]] DeltaView<Cols...> delta_view() const {
            return DeltaView<Cols...>(&delta_, &all_seen_, &delta_set_);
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

        [[nodiscard]] bool contains(const Tuple& t) const noexcept {
            return all_seen_.contains(t);
        }

        [[nodiscard]] std::size_t len() const noexcept { return total_.size() + delta_.size(); }
        [[nodiscard]] std::size_t size() const noexcept { return len(); }
        [[nodiscard]] bool empty() const noexcept { return total_.empty() && delta_.empty(); }
        [[nodiscard]] bool delta_empty() const noexcept { return delta_.empty(); }
        [[nodiscard]] bool new_empty() const noexcept { return new_vec_.empty(); }

        void clear() {
            total_.clear();
            delta_.clear();
            all_seen_.clear();
            delta_set_.clear();
            new_set_.clear();
            new_vec_.clear();
            if constexpr (Parallel) {
                part_delta_.clear();
                has_pending_set_.store(false, std::memory_order_relaxed);
                for (auto& s : shards_) {
                    std::lock_guard<std::mutex> lk(s.mtx);
                    detail::ByodsSet<Tuple>{}.swap(s.pending_set);
                }
                for (auto& b : par_new_bufs_) {
                    std::vector<Tuple>{}.swap(b.vec);
                }
                advance_worker_cache_epoch();
            }
        }

        [[nodiscard]] std::vector<Tuple> to_vec() const {
            std::vector<Tuple> out;
            out.reserve(len());
            out.insert(out.end(), total_.vec.begin(), total_.vec.end());
            out.insert(out.end(), delta_.vec.begin(), delta_.vec.end());
            return out;
        }

    private:
        static constexpr std::size_t kWorkerCacheSize = 4096;
        static constexpr std::size_t kBatchSpillThreshold = 1024;
        static constexpr std::size_t kParBarrierThreshold = 512;

        struct CacheSlot {
            uint32_t epoch = 0;
            Tuple val{};
        };

        struct alignas(64) WorkerCache {
            std::unique_ptr<CacheSlot[]> slots;
        };

        struct alignas(64) Shard {
            mutable std::mutex mtx;
            detail::ByodsSet<Tuple> pending_set;
        };

        struct alignas(64) ParNewBuf {
            std::vector<Tuple> vec;
        };

        void advance_worker_cache_epoch() noexcept {
            if constexpr (Parallel && std::is_default_constructible_v<Tuple>) {
                if (worker_cache_epoch_ == UINT32_MAX) {
                    for (auto& wc : worker_caches_) {
                        if (wc.slots) {
                            for (std::size_t i = 0; i < kWorkerCacheSize; ++i) {
                                wc.slots[i].epoch = 0;
                            }
                        }
                    }
                    worker_cache_epoch_ = 1;
                } else {
                    ++worker_cache_epoch_;
                }
            }
        }

        void spill_worker_bucket(std::size_t worker_id, std::size_t part) {
            if constexpr (Parallel) {
                auto& vec = part_delta_.worker_bucket(worker_id, part);
                if (vec.empty()) return;
                auto& s = shards_[part];
                bool added_any = false;
                {
                    std::lock_guard<std::mutex> lk(s.mtx);
                    for (auto& elem : vec) {
                        const std::size_t eh = SeenStorage::hash_key(elem);
                        if (s.pending_set.insert_with_hash(std::move(elem), eh).second) {
                            added_any = true;
                        }
                    }
                }
                vec.clear();
                if (added_any) {
                    has_pending_set_.store(true, std::memory_order_relaxed);
                }
            }
        }

        void fold_new_set_into_all_seen(bool clear_new_set) {
            if constexpr (Parallel) {
                auto fold_one = [&](std::size_t p) {
                    auto& src = new_set_.store[p].set;
                    auto& dst = all_seen_.store[p].set;
                    if (src.empty()) return;
                    if (dst.empty()) {
                        if (clear_new_set) {
                            dst = std::move(src);
                            src.clear();
                        } else {
                            dst = src;
                        }
                    } else {
                        dst.reserve(dst.size() + src.size());
                        for (const auto& t : src) {
                            dst.insert_unique_unchecked(t);
                        }
                        if (clear_new_set) src.clear();
                    }
                };
                if (new_vec_.size() < kParBarrierThreshold) {
                    for (std::size_t p = 0; p < num_shards; ++p) fold_one(p);
                } else {
                    ::lattix::ThreadPool::global().parallel_for(0, num_shards, fold_one, 1);
                }
            } else {
                auto& src = new_set_.store;
                auto& dst = all_seen_.store;
                if (src.empty()) return;
                if (dst.empty()) {
                    if (clear_new_set) {
                        dst = std::move(src);
                        src.clear();
                    } else {
                        dst = src;
                    }
                } else {
                    dst.reserve(dst.size() + new_vec_.size());
                    for (const auto& t : new_vec_) {
                        dst.insert_unique_unchecked(t);
                    }
                    if (clear_new_set) src.clear();
                }
            }
        }

        void copy_all_seen_to_delta_set() {
            if constexpr (Parallel) {
                if (len() < kParBarrierThreshold) {
                    for (std::size_t p = 0; p < num_shards; ++p) {
                        delta_set_.store[p].set = all_seen_.store[p].set;
                    }
                } else {
                    ::lattix::ThreadPool::global().parallel_for(
                        0, num_shards,
                        [&](std::size_t p) { delta_set_.store[p].set = all_seen_.store[p].set; },
                        1);
                }
            } else {
                delta_set_.store = all_seen_.store;
            }
        }

        void drain_shards_to_new() {
            if constexpr (Parallel) {
                const bool any_spilled = has_pending_set_.exchange(false, std::memory_order_acq_rel);
                const std::size_t buffered_cnt = part_delta_.total_size();
                if (!any_spilled && buffered_cnt == 0) {
                    advance_worker_cache_epoch();
                    return;
                }

                auto process_shard = [&](std::size_t p) {
                    auto& seen_sh = all_seen_.store[p].set;
                    auto& out_vec = par_new_bufs_[p].vec;
                    out_vec.clear();

                    if (any_spilled) {
                        auto& pend = shards_[p].pending_set;
                        if (!pend.empty()) {
                            out_vec.reserve(pend.size());
                            if constexpr (use_direct_dedup) {
                                if (seen_sh.empty()) {
                                    // Fast O(1) ownership transfer: all tuples in `pend` are
                                    // already unique and unseen!
                                    seen_sh = std::move(pend);
                                    for (const auto& t : seen_sh) {
                                        out_vec.push_back(t);
                                    }
                                } else {
                                    seen_sh.reserve(seen_sh.size() + pend.size());
                                    for (const auto& t : pend) {
                                        if (seen_sh.insert(t).second) {
                                            out_vec.push_back(t);
                                        }
                                    }
                                }
                            } else {
                                auto& nset = new_set_.store[p].set;
                                if (nset.empty() && seen_sh.empty()) {
                                    nset = std::move(pend);
                                    for (const auto& t : nset) {
                                        out_vec.push_back(t);
                                    }
                                } else {
                                    nset.reserve(nset.size() + pend.size());
                                    for (const auto& t : pend) {
                                        const std::size_t h = SeenStorage::hash_key(t);
                                        if (!seen_sh.contains_with_hash(t, h) &&
                                            nset.insert_with_hash(t, h).second) {
                                            out_vec.push_back(t);
                                        }
                                    }
                                }
                            }
                            detail::ByodsSet<Tuple>{}.swap(pend);
                        }
                    }

                    if (buffered_cnt > 0) {
                        part_delta_.drain_partition(p, [&](Tuple& t) {
                            const std::size_t h = SeenStorage::hash_key(t);
                            if constexpr (use_direct_dedup) {
                                if (seen_sh.insert_with_hash(t, h).second) {
                                    out_vec.push_back(std::move(t));
                                }
                            } else {
                                if (!seen_sh.contains_with_hash(t, h) &&
                                    new_set_.store[p].set.insert_with_hash(t, h).second) {
                                    out_vec.push_back(std::move(t));
                                }
                            }
                        });
                    }
                };

                if (!any_spilled && buffered_cnt < kParBarrierThreshold) {
                    for (std::size_t p = 0; p < num_shards; ++p) {
                        process_shard(p);
                    }
                } else {
                    ::lattix::ThreadPool::global().parallel_for(0, num_shards, process_shard, 1);
                }

                advance_worker_cache_epoch();

                std::size_t added = 0;
                for (std::size_t p = 0; p < num_shards; ++p) {
                    added += par_new_bufs_[p].vec.size();
                }
                if (added == 0) return;

                new_vec_.reserve(new_vec_.size() + added);
                for (std::size_t p = 0; p < num_shards; ++p) {
                    auto& b = par_new_bufs_[p].vec;
                    if (!b.empty()) {
                        new_vec_.insert(new_vec_.end(),
                                        std::make_move_iterator(b.begin()),
                                        std::make_move_iterator(b.end()));
                        if (b.capacity() > 65536) {
                            std::vector<Tuple>{}.swap(b);
                        } else {
                            b.clear();
                        }
                    }
                }
            }
        }

        TableState total_;
        TableState delta_;
        SeenStorage all_seen_;
        SeenStorage delta_set_;
        SeenStorage new_set_;
        std::vector<Tuple> new_vec_;
        std::conditional_t<Parallel, ::lattix::PartitionedDelta<Tuple, num_shards>, std::tuple<>>
            part_delta_{};
        std::conditional_t<Parallel, std::array<Shard, num_shards>, std::tuple<>> shards_{};
        std::conditional_t<Parallel, std::array<ParNewBuf, num_shards>, std::tuple<>>
            par_new_bufs_{};
        std::conditional_t<Parallel, std::vector<WorkerCache>, std::tuple<>> worker_caches_{};
        std::conditional_t<Parallel, std::atomic<bool>, std::tuple<>> has_pending_set_{};
        uint32_t worker_cache_epoch_ = 1;
    };
};

} // namespace lattix::byods
