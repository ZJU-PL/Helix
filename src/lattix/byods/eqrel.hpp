#pragma once

#include "lattix/byods/ds_concepts.hpp"
#include "lattix/byods/union_find.hpp"

#include <array>
#include <cstddef>
#include <mutex>
#include <thread>
#include <tuple>
#include <type_traits>
#include <utility>
#include <vector>

namespace lattix::byods {

// ---------------------------------------------------------------------------
// Shared binary EqRel IndexView<Cols...> over EqRelSnapshot<T>
// Supports all 4 index masks: <>, <0>, <1>, <0,1> (and <1,0>).
// ---------------------------------------------------------------------------
template <typename T, std::size_t... Cols>
class EqRelBinaryView {
public:
    using tuple_type = std::tuple<T, T>;
    using key_type = detail::key_tuple_t<tuple_type, Cols...>;
    using value_type = detail::val_tuple_t<tuple_type, Cols...>;
    static constexpr uint64_t mask = detail::col_mask<Cols...>();

    static_assert(detail::is_valid_col_subset<2, Cols...>(),
                  "Invalid column subset for binary eqrel");

    explicit EqRelBinaryView(EqRelSnapshot<T> snap) noexcept : snap_(snap) {}

    // Zero-allocation lazy range for single-column lookup (<0> or <1>).
    class FilteredSetRange {
    public:
        using SetIter = typename EqRel<T>::SetType::const_iterator;
        using value_type = std::tuple<T>;

        FilteredSetRange() = default;
        FilteredSetRange(const typename EqRel<T>::SetType* cset,
                         const typename EqRel<T>::SetType* oset)
            : cset_(cset), oset_(oset) {}

        class iterator {
        public:
            using iterator_category = std::forward_iterator_tag;
            using value_type = std::tuple<T>;
            using difference_type = std::ptrdiff_t;

            iterator() = default;
            iterator(SetIter cur, SetIter end, const typename EqRel<T>::SetType* oset)
                : cur_(cur), end_(end), oset_(oset) {
                advance_to_valid();
            }

            [[nodiscard]] value_type operator*() const { return std::tuple<T>{*cur_}; }

            iterator& operator++() {
                ++cur_;
                advance_to_valid();
                return *this;
            }

            iterator operator++(int) {
                auto tmp = *this;
                ++(*this);
                return tmp;
            }

            [[nodiscard]] bool operator==(const iterator& o) const {
                return cur_ == o.cur_;
            }

        private:
            void advance_to_valid() {
                if (!oset_) return;
                while (cur_ != end_ && oset_->contains(*cur_)) {
                    ++cur_;
                }
            }

            SetIter cur_{};
            SetIter end_{};
            const typename EqRel<T>::SetType* oset_ = nullptr;
        };

        [[nodiscard]] iterator begin() const {
            if (!cset_) return iterator{};
            return iterator(cset_->begin(), cset_->end(), oset_);
        }

        [[nodiscard]] iterator end() const {
            if (!cset_) return iterator{};
            return iterator(cset_->end(), cset_->end(), oset_);
        }

        [[nodiscard]] bool empty() const { return begin() == end(); }

    private:
        const typename EqRel<T>::SetType* cset_ = nullptr;
        const typename EqRel<T>::SetType* oset_ = nullptr;
    };

    template <typename Fn>
    void for_each(const key_type& key, Fn&& fn) const {
        if (snap_.is_trivially_empty()) return;
        if constexpr (mask == 0) {
            snap_.for_each_all_added([&](const T& x, const T& y) {
                fn(std::tuple<T, T>{x, y});
            });
        } else if constexpr (mask == 1 || mask == 2) {
            const T& k = std::get<0>(key);
            snap_.for_each_added_for(k, [&](const T& other) {
                fn(std::tuple<T>{other});
            });
        } else {
            constexpr std::size_t p0 = detail::col_pos_in_pack<0, Cols...>();
            constexpr std::size_t p1 = detail::col_pos_in_pack<1, Cols...>();
            if (snap_.contains_added(std::get<p0>(key), std::get<p1>(key))) {
                fn(std::tuple<>{});
            }
        }
    }

    template <typename Fn>
    void for_each_all(Fn&& fn) const {
        if (snap_.is_trivially_empty()) return;
        if constexpr (mask == 0) {
            snap_.for_each_all_added([&](const T& x, const T& y) {
                fn(std::tuple<>{}, std::tuple<T, T>{x, y});
            });
        } else if constexpr (mask == 1) {
            snap_.for_each_all_added([&](const T& x, const T& y) {
                fn(std::tuple<T>{x}, std::tuple<T>{y});
            });
        } else if constexpr (mask == 2) {
            snap_.for_each_all_added([&](const T& x, const T& y) {
                fn(std::tuple<T>{y}, std::tuple<T>{x});
            });
        } else {
            snap_.for_each_all_added([&](const T& x, const T& y) {
                tuple_type tup{x, y};
                fn(detail::project_key<Cols...>(tup), std::tuple<>{});
            });
        }
    }

    template <typename Fn>
    void for_each_tuple(Fn&& fn) const {
        if (snap_.is_trivially_empty()) return;
        snap_.for_each_all_added([&](const T& x, const T& y) {
            fn(std::tuple<T, T>{x, y});
        });
    }

    [[nodiscard]] auto get(const key_type& key) const {
        if constexpr (mask == 1 || mask == 2) {
            if (snap_.is_trivially_empty()) {
                return FilteredSetRange{};
            }
            const T& k = std::get<0>(key);
            const auto* cset = snap_.combined_rel->set_of(k);
            if (!cset) return FilteredSetRange{};
            const auto* oset = snap_.old_rel ? snap_.old_rel->set_of(k) : nullptr;
            if (oset && oset->size() == cset->size()) return FilteredSetRange{};
            return FilteredSetRange{cset, oset};
        } else if constexpr (mask == 3) {
            detail::SingleOrEmptyRange<std::tuple<>> r;
            if (contains(key)) r.item.emplace();
            return r;
        } else {
            return detail::collect_get<value_type>(*this, key);
        }
    }

    [[nodiscard]] auto iter_all() const {
        return detail::collect_iter_all<key_type, value_type>(*this);
    }

    [[nodiscard]] bool contains(const key_type& key) const {
        if (snap_.is_trivially_empty()) return false;
        if constexpr (mask == 0) {
            return !snap_.empty();
        } else if constexpr (mask == 1 || mask == 2) {
            return snap_.has_added_for(std::get<0>(key));
        } else {
            constexpr std::size_t p0 = detail::col_pos_in_pack<0, Cols...>();
            constexpr std::size_t p1 = detail::col_pos_in_pack<1, Cols...>();
            return snap_.contains_added(std::get<p0>(key), std::get<p1>(key));
        }
    }

    [[nodiscard]] std::size_t len_estimate() const noexcept {
        if (snap_.is_trivially_empty()) return 0;
        if constexpr (mask == 0) return snap_.empty() ? 0 : 1;
        if constexpr (mask == 1 || mask == 2) return snap_.combined_rel->num_elements();
        return snap_.count_exact();
    }

    [[nodiscard]] bool empty() const noexcept { return snap_.empty(); }

private:
    EqRelSnapshot<T> snap_;
};

// ---------------------------------------------------------------------------
// ceqrel<Tuple, Parallel, Params...>:
// Parallel-safe sharded binary equivalence relation (porting ceqrel_ind.rs).
// ---------------------------------------------------------------------------
template <typename Tuple, bool Parallel = true, typename... Params>
struct ceqrel;

template <typename T, bool Parallel, typename... Params>
struct ceqrel<std::tuple<T, T>, Parallel, Params...>
    : ProviderBase<ceqrel<std::tuple<T, T>, Parallel, Params...>, std::tuple<T, T>, Parallel> {
    using tuple_type = std::tuple<T, T>;
    static constexpr std::size_t num_shards = detail::shards_v<64, Params...>;

    template <std::size_t... Cols>
    using IndexView = EqRelBinaryView<T, Cols...>;

    template <std::size_t... Cols>
    using CombinedView = EqRelBinaryView<T, Cols...>;

    class RelType {
    public:
        using tuple_type = std::tuple<T, T>;
        using provider_type = ceqrel<tuple_type, Parallel, Params...>;
        static constexpr bool is_parallel = Parallel;
        static constexpr std::size_t arity = 2;

        RelType() = default;

        bool insert(const tuple_type& t) {
            return state_.insert(std::get<0>(t), std::get<1>(t));
        }

        bool insert(tuple_type&& t) {
            return state_.insert(std::get<0>(t), std::get<1>(t));
        }

        template <typename A, typename B>
            requires std::constructible_from<T, A> && std::constructible_from<T, B>
        bool emplace(A&& a, B&& b) {
            return insert(tuple_type(std::forward<A>(a), std::forward<B>(b)));
        }

        void push_back(const tuple_type& t) { (void)insert(t); }
        void push_back(tuple_type&& t) { (void)insert(std::move(t)); }

        bool insert_parallel(std::size_t worker_id, const tuple_type& t) {
            if (state_.contains(std::get<0>(t), std::get<1>(t))) return false;
            auto& sh = shards_[worker_id & (num_shards - 1)];
            std::lock_guard<std::mutex> lk(sh.mtx);
            sh.buf.emplace_back(std::get<0>(t), std::get<1>(t));
            return true;
        }

        bool insert_concurrent(const tuple_type& t) {
            if (state_.contains(std::get<0>(t), std::get<1>(t))) return false;
            std::size_t tid = std::hash<std::thread::id>{}(std::this_thread::get_id());
            auto& sh = shards_[tid & (num_shards - 1)];
            std::lock_guard<std::mutex> lk(sh.mtx);
            sh.buf.emplace_back(std::get<0>(t), std::get<1>(t));
            return true;
        }

        void prepare_scc() {
            drain_shards_into_state();
            state_.prepare_scc();
        }

        bool merge_delta() {
            EqRel<T> batch;
            for (auto& sh : shards_) {
                std::lock_guard<std::mutex> lk(sh.mtx);
                for (const auto& [x, y] : sh.buf) {
                    batch.add(x, y);
                }
                sh.buf.clear();
            }
            return state_.merge_delta_with_batch(std::move(batch));
        }

        void update_indices() {
            drain_shards_into_state();
            state_.update_indices();
        }

        template <std::size_t... Cols>
        void ensure_index() {}

        template <std::size_t... Cols>
        [[nodiscard]] IndexView<Cols...> total_view() const {
            return IndexView<Cols...>(state_.total_snapshot());
        }

        template <std::size_t... Cols>
        [[nodiscard]] IndexView<Cols...> delta_view() const {
            return IndexView<Cols...>(state_.delta_snapshot());
        }

        template <std::size_t... Cols>
        [[nodiscard]] CombinedView<Cols...> combined_view() const {
            return CombinedView<Cols...>(state_.combined_snapshot());
        }

        template <RelVersion Ver, std::size_t... Cols>
        [[nodiscard]] auto view() const {
            if constexpr (Ver == RelVersion::Total) return total_view<Cols...>();
            else if constexpr (Ver == RelVersion::Delta) return delta_view<Cols...>();
            else return combined_view<Cols...>();
        }

        [[nodiscard]] bool contains(const tuple_type& t) const {
            return state_.contains(std::get<0>(t), std::get<1>(t));
        }

        [[nodiscard]] std::size_t len() const noexcept { return state_.len(); }
        [[nodiscard]] std::size_t size() const noexcept { return state_.len(); }
        [[nodiscard]] bool empty() const noexcept { return state_.empty(); }
        [[nodiscard]] bool delta_empty() const noexcept { return state_.delta_empty(); }
        [[nodiscard]] bool new_empty() const {
            if (!state_.new_empty()) return false;
            for (const auto& sh : shards_) {
                std::lock_guard<std::mutex> lk(sh.mtx);
                if (!sh.buf.empty()) return false;
            }
            return true;
        }

        void clear() {
            state_.clear();
            for (auto& sh : shards_) {
                std::lock_guard<std::mutex> lk(sh.mtx);
                sh.buf.clear();
            }
        }

        [[nodiscard]] std::vector<tuple_type> to_vec() const {
            std::vector<tuple_type> out;
            out.reserve(len());
            state_.combined_snapshot().for_each_all_added([&](const T& x, const T& y) {
                out.emplace_back(x, y);
            });
            return out;
        }

        [[nodiscard]] const EqRel<T>& raw_eqrel() const noexcept {
            return state_.combined_eqrel();
        }

    private:
        struct alignas(64) Shard {
            mutable std::mutex mtx;
            std::vector<std::pair<T, T>> buf;
        };

        void drain_shards_into_state() {
            for (auto& sh : shards_) {
                std::lock_guard<std::mutex> lk(sh.mtx);
                for (const auto& [x, y] : sh.buf) {
                    state_.insert(x, y);
                }
                sh.buf.clear();
            }
        }

        EqRelDeltaState<T> state_;
        std::array<Shard, num_shards> shards_{};
    };
};

// ---------------------------------------------------------------------------
// eqrel_ternary<std::tuple<T0, T1, T1>, Parallel, Params...>:
// Ternary equivalence relation (T0 -> EqRel<T1>) with optional reverse map.
// Supports all 8 index subsets and all column permutations with exact delta.
// ---------------------------------------------------------------------------
template <typename Tuple, bool Parallel = false, typename... Params>
struct eqrel_ternary;

template <typename T0, typename T1, bool Parallel, typename... Params>
struct eqrel_ternary<std::tuple<T0, T1, T1>, Parallel, Params...>
    : ProviderBase<eqrel_ternary<std::tuple<T0, T1, T1>, Parallel, Params...>,
                   std::tuple<T0, T1, T1>, Parallel> {
    using tuple_type = std::tuple<T0, T1, T1>;
    static constexpr bool with_reverse_map = detail::has_reverse1<Params...>() ||
                                             detail::has_reverse2<Params...>();
    static constexpr std::size_t num_shards = detail::shards_v<64, Params...>;

    struct TernarySnapshot {
        const detail::ByodsMap<T0, EqRelDeltaState<T1>>* map = nullptr;
        const detail::ByodsMap<T1, detail::ByodsSet<T0>>* rev_map = nullptr;
        const detail::ByodsSet<T0>* active_delta_t0s = nullptr;
        RelVersion ver = RelVersion::Total;

        [[nodiscard]] EqRelSnapshot<T1> slice_snap(const EqRelDeltaState<T1>& st) const noexcept {
            if (ver == RelVersion::Total) return st.total_snapshot();
            if (ver == RelVersion::Delta) return st.delta_snapshot();
            return st.combined_snapshot();
        }

        template <typename Fn>
        void for_each_t0(Fn&& fn) const {
            if (!map) return;
            if (ver == RelVersion::Delta && active_delta_t0s) {
                for (const auto& t0 : *active_delta_t0s) {
                    const auto* st = map->get_ptr(t0);
                    if (st) fn(t0, slice_snap(*st));
                }
            } else {
                for (const auto& [t0, st] : *map) {
                    auto s = slice_snap(st);
                    if (!s.is_trivially_empty()) fn(t0, s);
                }
            }
        }
    };

    template <std::size_t... Cols>
    class IndexView {
        static_assert(detail::is_valid_col_subset<3, Cols...>(),
                      "Invalid column subset for eqrel_ternary");
        static constexpr uint64_t mask = detail::col_mask<Cols...>();

    public:
        using tuple_type = std::tuple<T0, T1, T1>;
        using key_type = detail::key_tuple_t<tuple_type, Cols...>;
        using value_type = detail::val_tuple_t<tuple_type, Cols...>;

        explicit IndexView(TernarySnapshot snap) noexcept : snap_(snap) {}

        template <typename Fn>
        void for_each(const key_type& key, Fn&& fn) const {
            if (!snap_.map || snap_.map->empty()) return;
            if (snap_.ver == RelVersion::Delta && snap_.active_delta_t0s &&
                snap_.active_delta_t0s->empty()) {
                return;
            }

            if constexpr (mask == 0) {
                snap_.for_each_t0([&](const T0& t0, EqRelSnapshot<T1> eq) {
                    eq.for_each_all_added([&](const T1& x, const T1& y) {
                        fn(std::tuple<T0, T1, T1>{t0, x, y});
                    });
                });
            } else if constexpr (mask == 1) {
                const auto* st = snap_.map->get_ptr(std::get<0>(key));
                if (!st) return;
                snap_.slice_snap(*st).for_each_all_added([&](const T1& x, const T1& y) {
                    fn(std::tuple<T1, T1>{x, y});
                });
            } else if constexpr (mask == 2 || mask == 4) {
                const T1& t1 = std::get<0>(key);
                if constexpr (with_reverse_map) {
                    if (!snap_.rev_map) return;
                    const auto* t0s = snap_.rev_map->get_ptr(t1);
                    if (!t0s) return;
                    for (const auto& t0 : *t0s) {
                        if (snap_.ver == RelVersion::Delta && snap_.active_delta_t0s &&
                            !snap_.active_delta_t0s->contains(t0)) {
                            continue;
                        }
                        const auto* st = snap_.map->get_ptr(t0);
                        if (!st) continue;
                        snap_.slice_snap(*st).for_each_added_for(t1, [&](const T1& other) {
                            fn(std::tuple<T0, T1>{t0, other});
                        });
                    }
                } else {
                    snap_.for_each_t0([&](const T0& t0, EqRelSnapshot<T1> eq) {
                        eq.for_each_added_for(t1, [&](const T1& other) {
                            fn(std::tuple<T0, T1>{t0, other});
                        });
                    });
                }
            } else if constexpr (mask == 3 || mask == 5) {
                constexpr std::size_t p0 = detail::col_pos_in_pack<0, Cols...>();
                constexpr std::size_t p1 = (p0 == 0) ? 1 : 0;
                const auto* st = snap_.map->get_ptr(std::get<p0>(key));
                if (!st) return;
                snap_.slice_snap(*st).for_each_added_for(std::get<p1>(key), [&](const T1& other) {
                    fn(std::tuple<T1>{other});
                });
            } else if constexpr (mask == 6) {
                constexpr std::size_t p1 = detail::col_pos_in_pack<1, Cols...>();
                constexpr std::size_t p2 = detail::col_pos_in_pack<2, Cols...>();
                const T1& t1 = std::get<p1>(key);
                const T1& t2 = std::get<p2>(key);
                if constexpr (with_reverse_map) {
                    if (!snap_.rev_map) return;
                    const auto* s1 = snap_.rev_map->get_ptr(t1);
                    if (!s1) return;
                    const auto* s2 = snap_.rev_map->get_ptr(t2);
                    if (!s2) return;
                    const auto& small = (s1->size() <= s2->size()) ? *s1 : *s2;
                    const auto& big = (s1->size() <= s2->size()) ? *s2 : *s1;
                    for (const auto& t0 : small) {
                        if (!big.contains(t0)) continue;
                        if (snap_.ver == RelVersion::Delta && snap_.active_delta_t0s &&
                            !snap_.active_delta_t0s->contains(t0)) {
                            continue;
                        }
                        const auto* st = snap_.map->get_ptr(t0);
                        if (st && snap_.slice_snap(*st).contains_added(t1, t2)) {
                            fn(std::tuple<T0>{t0});
                        }
                    }
                } else {
                    snap_.for_each_t0([&](const T0& t0, EqRelSnapshot<T1> eq) {
                        if (eq.contains_added(t1, t2)) {
                            fn(std::tuple<T0>{t0});
                        }
                    });
                }
            } else {
                constexpr std::size_t p0 = detail::col_pos_in_pack<0, Cols...>();
                constexpr std::size_t p1 = detail::col_pos_in_pack<1, Cols...>();
                constexpr std::size_t p2 = detail::col_pos_in_pack<2, Cols...>();
                const auto* st = snap_.map->get_ptr(std::get<p0>(key));
                if (st && snap_.slice_snap(*st).contains_added(
                              std::get<p1>(key), std::get<p2>(key))) {
                    fn(std::tuple<>{});
                }
            }
        }

        template <typename Fn>
        void for_each_all(Fn&& fn) const {
            if (!snap_.map || snap_.map->empty()) return;
            snap_.for_each_t0([&](const T0& t0, EqRelSnapshot<T1> eq) {
                eq.for_each_all_added([&](const T1& x, const T1& y) {
                    tuple_type tup{t0, x, y};
                    fn(detail::project_key<Cols...>(tup), detail::project_val<Cols...>(tup));
                });
            });
        }

        template <typename Fn>
        void for_each_tuple(Fn&& fn) const {
            if (!snap_.map || snap_.map->empty()) return;
            snap_.for_each_t0([&](const T0& t0, EqRelSnapshot<T1> eq) {
                eq.for_each_all_added([&](const T1& x, const T1& y) {
                    fn(tuple_type{t0, x, y});
                });
            });
        }

        [[nodiscard]] auto get(const key_type& key) const {
            if constexpr (mask == 7) {
                detail::SingleOrEmptyRange<std::tuple<>> r;
                if (contains(key)) r.item.emplace();
                return r;
            } else {
                return detail::collect_get<value_type>(*this, key);
            }
        }

        [[nodiscard]] auto iter_all() const {
            return detail::collect_iter_all<key_type, value_type>(*this);
        }

        [[nodiscard]] bool contains(const key_type& key) const {
            if (!snap_.map || snap_.map->empty()) return false;
            if constexpr (mask == 7) {
                constexpr std::size_t p0 = detail::col_pos_in_pack<0, Cols...>();
                constexpr std::size_t p1 = detail::col_pos_in_pack<1, Cols...>();
                constexpr std::size_t p2 = detail::col_pos_in_pack<2, Cols...>();
                const auto* st = snap_.map->get_ptr(std::get<p0>(key));
                return st && snap_.slice_snap(*st).contains_added(
                                 std::get<p1>(key), std::get<p2>(key));
            } else if constexpr (mask == 0) {
                return !empty();
            } else if constexpr (mask == 1) {
                const auto* st = snap_.map->get_ptr(std::get<0>(key));
                return st && !snap_.slice_snap(*st).empty();
            } else if constexpr (mask == 3 || mask == 5) {
                constexpr std::size_t p0 = detail::col_pos_in_pack<0, Cols...>();
                constexpr std::size_t p1 = (p0 == 0) ? 1 : 0;
                const auto* st = snap_.map->get_ptr(std::get<p0>(key));
                return st && snap_.slice_snap(*st).has_added_for(std::get<p1>(key));
            } else {
                bool found = false;
                for_each(key, [&](const value_type&) { found = true; });
                return found;
            }
        }

        [[nodiscard]] std::size_t len_estimate() const noexcept {
            if (!snap_.map || snap_.map->empty()) return 0;
            if (snap_.ver == RelVersion::Delta && snap_.active_delta_t0s) {
                return snap_.active_delta_t0s->size();
            }
            return snap_.map->size();
        }

        [[nodiscard]] bool empty() const noexcept {
            if (!snap_.map || snap_.map->empty()) return true;
            if (snap_.ver == RelVersion::Delta && snap_.active_delta_t0s) {
                return snap_.active_delta_t0s->empty();
            }
            for (const auto& [_, st] : *snap_.map) {
                if (!snap_.slice_snap(st).empty()) return false;
            }
            return true;
        }

    private:
        TernarySnapshot snap_;
    };

    template <std::size_t... Cols>
    using CombinedView = IndexView<Cols...>;

    class RelType {
    public:
        using tuple_type = std::tuple<T0, T1, T1>;
        using provider_type = eqrel_ternary<tuple_type, Parallel, Params...>;
        static constexpr bool is_parallel = Parallel;
        static constexpr std::size_t arity = 3;

        RelType() = default;

        bool insert(const tuple_type& t) {
            const auto& [t0, x, y] = t;
            const auto* st = map_.get_ptr(t0);
            if (st && st->contains(x, y)) return false;
            return new_map_[t0].add(x, y);
        }

        bool insert(tuple_type&& t) { return insert(static_cast<const tuple_type&>(t)); }

        template <typename A, typename B, typename C>
            requires std::constructible_from<T0, A> &&
                     std::constructible_from<T1, B> &&
                     std::constructible_from<T1, C>
        bool emplace(A&& a, B&& b, C&& c) {
            return insert(tuple_type(std::forward<A>(a), std::forward<B>(b), std::forward<C>(c)));
        }

        void push_back(const tuple_type& t) { (void)insert(t); }
        void push_back(tuple_type&& t) { (void)insert(std::move(t)); }

        bool insert_parallel(std::size_t worker_id, const tuple_type& t) {
            if constexpr (Parallel) {
                const auto& [t0, x, y] = t;
                const auto* st = map_.get_ptr(t0);
                if (st && st->contains(x, y)) return false;
                auto& sh = shards_[worker_id & (num_shards - 1)];
                std::lock_guard<std::mutex> lk(sh.mtx);
                sh.buf.push_back(t);
                return true;
            } else {
                (void)worker_id;
                return insert(t);
            }
        }

        bool insert_concurrent(const tuple_type& t) {
            if constexpr (Parallel) {
                std::size_t tid = std::hash<std::thread::id>{}(std::this_thread::get_id());
                return insert_parallel(tid, t);
            } else {
                return insert(t);
            }
        }

        void prepare_scc() {
            drain_shards_to_new();
            if (!new_map_.empty()) {
                for (auto& [t0, batch] : new_map_) {
                    auto& st = map_[t0];
                    if constexpr (with_reverse_map) {
                        record_reverse(t0, batch);
                    }
                    st.merge_delta_with_batch(std::move(batch));
                    st.update_indices();
                }
                new_map_.clear();
            }
            active_delta_t0s_.clear();
            for (auto& [t0, st] : map_) {
                st.prepare_scc();
                if (!st.delta_empty()) {
                    active_delta_t0s_.insert(t0);
                }
            }
        }

        bool merge_delta() {
            drain_shards_to_new();
            detail::ByodsSet<T0> next_active;

            for (const auto& t0 : active_delta_t0s_) {
                auto& st = map_[t0];
                auto nit = new_map_.find(t0);
                if (nit != new_map_.end()) {
                    if constexpr (with_reverse_map) {
                        record_reverse(t0, nit->second);
                    }
                    if (st.merge_delta_with_batch(std::move(nit->second))) {
                        next_active.insert(t0);
                    }
                    new_map_.erase(t0);
                } else {
                    if (st.merge_delta()) {
                        next_active.insert(t0);
                    }
                }
            }

            for (auto& [t0, batch] : new_map_) {
                auto& st = map_[t0];
                if constexpr (with_reverse_map) {
                    record_reverse(t0, batch);
                }
                if (st.merge_delta_with_batch(std::move(batch))) {
                    next_active.insert(t0);
                }
            }
            new_map_.clear();
            active_delta_t0s_ = std::move(next_active);
            return !active_delta_t0s_.empty();
        }

        void update_indices() {
            drain_shards_to_new();
            for (auto& [t0, batch] : new_map_) {
                auto& st = map_[t0];
                if constexpr (with_reverse_map) {
                    record_reverse(t0, batch);
                }
                st.merge_delta_with_batch(std::move(batch));
            }
            new_map_.clear();
            for (auto& [_, st] : map_) {
                st.update_indices();
            }
            active_delta_t0s_.clear();
        }

        template <std::size_t... Cols>
        void ensure_index() {}

        template <std::size_t... Cols>
        [[nodiscard]] IndexView<Cols...> total_view() const {
            return IndexView<Cols...>(TernarySnapshot{
                &map_, with_reverse_map ? &reverse_map_ : nullptr, nullptr, RelVersion::Total});
        }

        template <std::size_t... Cols>
        [[nodiscard]] IndexView<Cols...> delta_view() const {
            return IndexView<Cols...>(TernarySnapshot{
                &map_, with_reverse_map ? &reverse_map_ : nullptr, &active_delta_t0s_,
                RelVersion::Delta});
        }

        template <std::size_t... Cols>
        [[nodiscard]] CombinedView<Cols...> combined_view() const {
            return CombinedView<Cols...>(TernarySnapshot{
                &map_, with_reverse_map ? &reverse_map_ : nullptr, nullptr, RelVersion::Combined});
        }

        template <RelVersion Ver, std::size_t... Cols>
        [[nodiscard]] auto view() const {
            if constexpr (Ver == RelVersion::Total) return total_view<Cols...>();
            else if constexpr (Ver == RelVersion::Delta) return delta_view<Cols...>();
            else return combined_view<Cols...>();
        }

        [[nodiscard]] bool contains(const tuple_type& t) const {
            const auto* st = map_.get_ptr(std::get<0>(t));
            return st && st->contains(std::get<1>(t), std::get<2>(t));
        }

        [[nodiscard]] std::size_t len() const noexcept {
            std::size_t total = 0;
            for (const auto& [_, st] : map_) total += st.len();
            return total;
        }

        [[nodiscard]] std::size_t size() const noexcept { return len(); }

        [[nodiscard]] bool empty() const noexcept {
            for (const auto& [_, st] : map_) {
                if (!st.empty()) return false;
            }
            return true;
        }

        [[nodiscard]] bool delta_empty() const noexcept { return active_delta_t0s_.empty(); }
        [[nodiscard]] bool new_empty() const noexcept { return new_map_.empty(); }

        void clear() {
            map_.clear();
            new_map_.clear();
            active_delta_t0s_.clear();
            reverse_map_.clear();
            if constexpr (Parallel) {
                for (auto& sh : shards_) {
                    std::lock_guard<std::mutex> lk(sh.mtx);
                    sh.buf.clear();
                }
            }
        }

        [[nodiscard]] std::vector<tuple_type> to_vec() const {
            std::vector<tuple_type> out;
            out.reserve(len());
            for (const auto& [t0, st] : map_) {
                st.combined_snapshot().for_each_all_added([&](const T1& x, const T1& y) {
                    out.emplace_back(t0, x, y);
                });
            }
            return out;
        }

    private:
        struct alignas(64) Shard {
            mutable std::mutex mtx;
            std::vector<tuple_type> buf;
        };

        void record_reverse(const T0& t0, const EqRel<T1>& batch) {
            for (const auto& [elem, _] : batch.elem_ids()) {
                reverse_map_[elem].insert(t0);
            }
        }

        void drain_shards_to_new() {
            if constexpr (Parallel) {
                for (auto& sh : shards_) {
                    std::lock_guard<std::mutex> lk(sh.mtx);
                    for (const auto& [t0, x, y] : sh.buf) {
                        const auto* st = map_.get_ptr(t0);
                        if (st && st->contains(x, y)) continue;
                        new_map_[t0].add(x, y);
                    }
                    sh.buf.clear();
                }
            }
        }

        detail::ByodsMap<T0, EqRelDeltaState<T1>> map_;
        detail::ByodsMap<T0, EqRel<T1>> new_map_;
        detail::ByodsSet<T0> active_delta_t0s_;
        detail::ByodsMap<T1, detail::ByodsSet<T0>> reverse_map_;
        std::conditional_t<Parallel, std::array<Shard, num_shards>, std::tuple<>> shards_{};
    };
};

// ---------------------------------------------------------------------------
// eqrel<Tuple, Parallel, Params...>:
// Unified equivalence relation provider:
// - Arity 2, Parallel == false: serial binary EqRel
// - Arity 2, Parallel == true:  delegates to ceqrel
// - Arity 3:                    delegates to eqrel_ternary
// ---------------------------------------------------------------------------
template <typename Tuple, bool Parallel = false, typename... Params>
struct eqrel;

template <typename T, typename... Params>
struct eqrel<std::tuple<T, T>, false, Params...>
    : ProviderBase<eqrel<std::tuple<T, T>, false, Params...>, std::tuple<T, T>, false> {
    using tuple_type = std::tuple<T, T>;

    template <std::size_t... Cols>
    using IndexView = EqRelBinaryView<T, Cols...>;

    template <std::size_t... Cols>
    using CombinedView = EqRelBinaryView<T, Cols...>;

    class RelType {
    public:
        using tuple_type = std::tuple<T, T>;
        using provider_type = eqrel<tuple_type, false, Params...>;
        static constexpr bool is_parallel = false;
        static constexpr std::size_t arity = 2;

        RelType() = default;

        bool insert(const tuple_type& t) {
            return state_.insert(std::get<0>(t), std::get<1>(t));
        }

        bool insert(tuple_type&& t) {
            return state_.insert(std::get<0>(t), std::get<1>(t));
        }

        template <typename A, typename B>
            requires std::constructible_from<T, A> && std::constructible_from<T, B>
        bool emplace(A&& a, B&& b) {
            return insert(tuple_type(std::forward<A>(a), std::forward<B>(b)));
        }

        void push_back(const tuple_type& t) { (void)insert(t); }
        void push_back(tuple_type&& t) { (void)insert(std::move(t)); }

        bool insert_parallel(std::size_t /*worker_id*/, const tuple_type& t) {
            return insert(t);
        }

        bool insert_concurrent(const tuple_type& t) { return insert(t); }

        void prepare_scc() { state_.prepare_scc(); }
        bool merge_delta() { return state_.merge_delta(); }
        void update_indices() { state_.update_indices(); }

        template <std::size_t... Cols>
        void ensure_index() {}

        template <std::size_t... Cols>
        [[nodiscard]] IndexView<Cols...> total_view() const {
            return IndexView<Cols...>(state_.total_snapshot());
        }

        template <std::size_t... Cols>
        [[nodiscard]] IndexView<Cols...> delta_view() const {
            return IndexView<Cols...>(state_.delta_snapshot());
        }

        template <std::size_t... Cols>
        [[nodiscard]] CombinedView<Cols...> combined_view() const {
            return CombinedView<Cols...>(state_.combined_snapshot());
        }

        template <RelVersion Ver, std::size_t... Cols>
        [[nodiscard]] auto view() const {
            if constexpr (Ver == RelVersion::Total) return total_view<Cols...>();
            else if constexpr (Ver == RelVersion::Delta) return delta_view<Cols...>();
            else return combined_view<Cols...>();
        }

        [[nodiscard]] bool contains(const tuple_type& t) const {
            return state_.contains(std::get<0>(t), std::get<1>(t));
        }

        [[nodiscard]] std::size_t len() const noexcept { return state_.len(); }
        [[nodiscard]] std::size_t size() const noexcept { return state_.len(); }
        [[nodiscard]] bool empty() const noexcept { return state_.empty(); }
        [[nodiscard]] bool delta_empty() const noexcept { return state_.delta_empty(); }
        [[nodiscard]] bool new_empty() const noexcept { return state_.new_empty(); }

        void clear() { state_.clear(); }

        [[nodiscard]] std::vector<tuple_type> to_vec() const {
            std::vector<tuple_type> out;
            out.reserve(len());
            state_.combined_snapshot().for_each_all_added([&](const T& x, const T& y) {
                out.emplace_back(x, y);
            });
            return out;
        }

        [[nodiscard]] const EqRel<T>& raw_eqrel() const noexcept {
            return state_.combined_eqrel();
        }

    private:
        EqRelDeltaState<T> state_;
    };
};

template <typename T, typename... Params>
struct eqrel<std::tuple<T, T>, true, Params...>
    : ceqrel<std::tuple<T, T>, true, Params...> {};

template <typename T0, typename T1, bool Parallel, typename... Params>
struct eqrel<std::tuple<T0, T1, T1>, Parallel, Params...>
    : eqrel_ternary<std::tuple<T0, T1, T1>, Parallel, Params...> {};

} // namespace lattix::byods
