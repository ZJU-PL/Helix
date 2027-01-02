#pragma once

#include "lattix/byods/ds_concepts.hpp"

#include <array>
#include <cstddef>
#include <mutex>
#include <optional>
#include <thread>
#include <tuple>
#include <type_traits>
#include <utility>
#include <vector>

namespace lattix::byods {

// ---------------------------------------------------------------------------
// BinaryRel<T>: Forward hash-set + reverse vector adjacency store
// (faithfully porting Rust Ascent's binary_rel.rs).
// ---------------------------------------------------------------------------
template <typename T>
struct BinaryRel {
    using SetType = detail::ByodsSet<T>;
    using FwdMap = detail::ByodsMap<T, SetType>;
    using RevMap = detail::ByodsMap<T, std::vector<T>>;

    FwdMap fwd;
    RevMap rev;
    std::size_t edge_count = 0;

    bool insert(const T& x, const T& y) {
        auto& s = fwd[x];
        if (s.insert(y).second) {
            rev[y].push_back(x);
            ++edge_count;
            return true;
        }
        return false;
    }

    [[nodiscard]] bool contains(const T& x, const T& y) const noexcept {
        const auto* s = fwd.get_ptr(x);
        return s && s->contains(y);
    }

    [[nodiscard]] bool empty() const noexcept { return edge_count == 0; }
    [[nodiscard]] std::size_t size() const noexcept { return edge_count; }

    void clear() noexcept {
        fwd.clear();
        rev.clear();
        edge_count = 0;
    }

    // Moves all disjoint pairs from *this into `dst` and clears *this.
    void move_disjoint_into(BinaryRel<T>& dst) {
        if (empty()) return;
        if (dst.empty()) {
            dst = std::move(*this);
            clear();
            return;
        }
        for (auto& [x, src_set] : fwd) {
            if (src_set.empty()) continue;
            auto& dst_set = dst.fwd[x];
            if (dst_set.empty()) {
                dst_set = std::move(src_set);
            } else {
                if (dst_set.size() < src_set.size()) {
                    std::swap(dst_set, src_set);
                }
                for (const auto& y : src_set) {
                    dst_set.insert(y);
                }
            }
        }
        for (auto& [y, src_vec] : rev) {
            if (src_vec.empty()) continue;
            auto& dst_vec = dst.rev[y];
            if (dst_vec.empty()) {
                dst_vec = std::move(src_vec);
            } else {
                if (dst_vec.size() < src_vec.size()) {
                    std::swap(dst_vec, src_vec);
                }
                dst_vec.insert(dst_vec.end(),
                               std::make_move_iterator(src_vec.begin()),
                               std::make_move_iterator(src_vec.end()));
            }
        }
        dst.edge_count += edge_count;
        clear();
    }
};

// ---------------------------------------------------------------------------
// TrRelBinaryCore<T, Mode>:
// Incremental binary transitive closure engine supporting:
// - TcMode::Standard      (exact R+)
// - TcMode::Reflexive     (exact R* on active vertices)
// - TcMode::AntiReflexive (exact R+ \ I)
// Strictly maintains disjoint `total` and `delta`.
// ---------------------------------------------------------------------------
template <typename T, TcMode Mode>
class TrRelBinaryCore {
public:
    using RelT = BinaryRel<T>;

    TrRelBinaryCore() = default;

    bool insert(const T& x, const T& y) {
        if constexpr (Mode == TcMode::AntiReflexive) {
            if (x == y) return false;
            if (total_.contains(x, y) || delta_.contains(x, y)) return false;
            return new_.insert(x, y);
        } else if constexpr (Mode == TcMode::Reflexive) {
            bool changed = false;
            if (!total_.contains(x, x) && !delta_.contains(x, x)) {
                changed |= new_.insert(x, x);
            }
            if (!(x == y)) {
                if (!total_.contains(y, y) && !delta_.contains(y, y)) {
                    changed |= new_.insert(y, y);
                }
                if (!total_.contains(x, y) && !delta_.contains(x, y)) {
                    changed |= new_.insert(x, y);
                }
            }
            return changed;
        } else {
            if (total_.contains(x, y) || delta_.contains(x, y)) return false;
            return new_.insert(x, y);
        }
    }

    void prepare_scc() {
        if (!new_.empty()) {
            update_indices();
        }
        delta_ = std::move(total_);
        total_.clear();
    }

    void update_indices() {
        if (!new_.empty()) {
            (void)merge_delta();
        }
        delta_.move_disjoint_into(total_);
    }

    bool merge_delta() {
        // 1. Fold previous delta -> total (guaranteed disjoint).
        delta_.move_disjoint_into(total_);

        if (new_.empty()) {
            return false;
        }

        // 2. Filter new_ against total_ (and anti-reflexivity) into dt + flat frontier!
        RelT dt;
        std::vector<std::pair<T, T>> cur_edges;
        cur_edges.reserve(new_.size());
        typename RelT::FwdMap new_fwd;

        for (const auto& [x, ys] : new_.fwd) {
            const auto* tot_ys = total_.empty() ? nullptr : total_.fwd.get_ptr(x);
            typename RelT::SetType* nf_x = nullptr;
            for (const auto& y : ys) {
                if constexpr (Mode == TcMode::AntiReflexive) {
                    if (x == y) continue;
                }
                if (tot_ys && tot_ys->contains(y)) continue;
                if (dt.insert(x, y)) {
                    cur_edges.emplace_back(x, y);
                    if (!nf_x) nf_x = &new_fwd[x];
                    nf_x->insert(y);
                }
            }
        }
        new_.clear();

        if (cur_edges.empty()) {
            return false;
        }

        // 3. Zero-allocation flat-frontier semi-naive transitive closure fixpoint:
        //    Maintains all discovered delta edges directly in `dt` and swaps two
        //    contiguous frontier vectors `cur_edges` / `next_edges` (no per-step
        //    hash-map allocations or disjoint merges!).
        std::vector<std::pair<T, T>> next_edges;
        next_edges.reserve(cur_edges.size());
        const bool has_total = !total_.empty();

        while (!cur_edges.empty()) {
            next_edges.clear();

            for (const auto& [w, x] : cur_edges) {
                // join3: cur(w, x) o new_fwd(x, y) -> (w, y)
                if (const auto* n_ys = new_fwd.get_ptr(x)) {
                    const auto* tot_w = has_total ? total_.fwd.get_ptr(w) : nullptr;
                    typename RelT::SetType* dt_w = dt.fwd.get_ptr(w);
                    for (const auto& y : *n_ys) {
                        if constexpr (Mode == TcMode::AntiReflexive) {
                            if (w == y) continue;
                        }
                        if (tot_w && tot_w->contains(y)) continue;
                        if (dt_w && dt_w->contains(y)) continue;
                        if (!dt_w) dt_w = &dt.fwd[w];
                        if (dt_w->insert(y).second) {
                            dt.rev[y].push_back(w);
                            ++dt.edge_count;
                            next_edges.emplace_back(w, y);
                        }
                    }
                }

                // join2: cur(w, x) o total(x, y) -> (w, y)
                if (has_total) {
                    if (const auto* t_ys = total_.fwd.get_ptr(x)) {
                        const auto* tot_w = total_.fwd.get_ptr(w);
                        typename RelT::SetType* dt_w = dt.fwd.get_ptr(w);
                        for (const auto& y : *t_ys) {
                            if constexpr (Mode == TcMode::AntiReflexive) {
                                if (w == y) continue;
                            }
                            if (tot_w && tot_w->contains(y)) continue;
                            if (dt_w && dt_w->contains(y)) continue;
                            if (!dt_w) dt_w = &dt.fwd[w];
                            if (dt_w->insert(y).second) {
                                dt.rev[y].push_back(w);
                                ++dt.edge_count;
                                next_edges.emplace_back(w, y);
                            }
                        }
                    }
                }
            }

            // join1: total(w, x) o cur(x, y) -> (w, y)
            if (has_total) {
                for (const auto& [x, y] : cur_edges) {
                    const auto* t_ws = total_.rev.get_ptr(x);
                    if (!t_ws) continue;
                    std::vector<T>* rev_y = nullptr;
                    for (const auto& w : *t_ws) {
                        if constexpr (Mode == TcMode::AntiReflexive) {
                            if (w == y) continue;
                        }
                        if (const auto* tot_w = total_.fwd.get_ptr(w);
                            tot_w && tot_w->contains(y)) {
                            continue;
                        }
                        if (const auto* dt_w = dt.fwd.get_ptr(w); dt_w && dt_w->contains(y)) {
                            continue;
                        }
                        if (dt.fwd[w].insert(y).second) {
                            if (!rev_y) rev_y = &dt.rev[y];
                            rev_y->push_back(w);
                            ++dt.edge_count;
                            next_edges.emplace_back(w, y);
                        }
                    }
                }
            }

            cur_edges.swap(next_edges);
        }

        delta_ = std::move(dt);
        return !delta_.empty();
    }

    [[nodiscard]] const RelT& total() const noexcept { return total_; }
    [[nodiscard]] const RelT& delta() const noexcept { return delta_; }
    [[nodiscard]] const RelT& pending_new() const noexcept { return new_; }

    [[nodiscard]] bool contains(const T& x, const T& y) const noexcept {
        return total_.contains(x, y) || delta_.contains(x, y);
    }

    [[nodiscard]] std::size_t len() const noexcept { return total_.size() + delta_.size(); }
    [[nodiscard]] bool empty() const noexcept { return total_.empty() && delta_.empty(); }
    [[nodiscard]] bool delta_empty() const noexcept { return delta_.empty(); }
    [[nodiscard]] bool new_empty() const noexcept { return new_.empty(); }

    void clear() noexcept {
        total_.clear();
        delta_.clear();
        new_.clear();
    }

private:
    RelT total_;
    RelT delta_;
    RelT new_;
};

// ---------------------------------------------------------------------------
// TrRelBinaryView<T, Cols...> over const BinaryRel<T>*
// Supports all 4 binary index subsets: <>, <0>, <1>, <0,1> (and <1,0>).
// ---------------------------------------------------------------------------
template <typename T, std::size_t... Cols>
class TrRelBinaryView {
    static_assert(detail::is_valid_col_subset<2, Cols...>(),
                  "Invalid column subset for binary trrel");
    static constexpr uint64_t mask = detail::col_mask<Cols...>();

public:
    using tuple_type = std::tuple<T, T>;
    using key_type = detail::key_tuple_t<tuple_type, Cols...>;
    using value_type = detail::val_tuple_t<tuple_type, Cols...>;

    explicit TrRelBinaryView(const BinaryRel<T>* rel) noexcept : rel_(rel) {}

    // Zero-allocation lazy range for <0> (FlatHashSet) and <1> (std::vector).
    template <typename Container>
    class WrappedTupleRange {
    public:
        using InnerIter = typename Container::const_iterator;
        using value_type = std::tuple<T>;

        WrappedTupleRange() = default;
        explicit WrappedTupleRange(const Container* c) noexcept : c_(c) {}

        class iterator {
        public:
            using iterator_category = std::forward_iterator_tag;
            using value_type = std::tuple<T>;
            using difference_type = std::ptrdiff_t;

            iterator() = default;
            explicit iterator(InnerIter it) : it_(it) {}

            [[nodiscard]] value_type operator*() const { return std::tuple<T>{*it_}; }
            iterator& operator++() { ++it_; return *this; }
            iterator operator++(int) { auto t = *this; ++it_; return t; }
            [[nodiscard]] bool operator==(const iterator& o) const { return it_ == o.it_; }

        private:
            InnerIter it_{};
        };

        [[nodiscard]] iterator begin() const { return c_ ? iterator(c_->begin()) : iterator{}; }
        [[nodiscard]] iterator end() const { return c_ ? iterator(c_->end()) : iterator{}; }
        [[nodiscard]] bool empty() const noexcept { return !c_ || c_->empty(); }

    private:
        const Container* c_ = nullptr;
    };

    template <typename Fn>
    void for_each(const key_type& key, Fn&& fn) const {
        if (!rel_ || rel_->empty()) return;
        if constexpr (mask == 0) {
            for (const auto& [x, ys] : rel_->fwd) {
                for (const auto& y : ys) {
                    fn(std::tuple<T, T>{x, y});
                }
            }
        } else if constexpr (mask == 1) {
            const auto* ys = rel_->fwd.get_ptr(std::get<0>(key));
            if (!ys) return;
            for (const auto& y : *ys) {
                fn(std::tuple<T>{y});
            }
        } else if constexpr (mask == 2) {
            const auto* xs = rel_->rev.get_ptr(std::get<0>(key));
            if (!xs) return;
            for (const auto& x : *xs) {
                fn(std::tuple<T>{x});
            }
        } else {
            constexpr std::size_t p0 = detail::col_pos_in_pack<0, Cols...>();
            constexpr std::size_t p1 = detail::col_pos_in_pack<1, Cols...>();
            if (rel_->contains(std::get<p0>(key), std::get<p1>(key))) {
                fn(std::tuple<>{});
            }
        }
    }

    template <typename Fn>
    void for_each_all(Fn&& fn) const {
        if (!rel_ || rel_->empty()) return;
        for (const auto& [x, ys] : rel_->fwd) {
            for (const auto& y : ys) {
                tuple_type tup{x, y};
                fn(detail::project_key<Cols...>(tup), detail::project_val<Cols...>(tup));
            }
        }
    }

    template <typename Fn>
    void for_each_tuple(Fn&& fn) const {
        if (!rel_ || rel_->empty()) return;
        for (const auto& [x, ys] : rel_->fwd) {
            for (const auto& y : ys) {
                fn(tuple_type{x, y});
            }
        }
    }

    [[nodiscard]] auto get(const key_type& key) const {
        if constexpr (mask == 1) {
            const auto* ys = (rel_ && !rel_->empty()) ? rel_->fwd.get_ptr(std::get<0>(key)) : nullptr;
            return WrappedTupleRange<typename BinaryRel<T>::SetType>(ys);
        } else if constexpr (mask == 2) {
            const auto* xs = (rel_ && !rel_->empty()) ? rel_->rev.get_ptr(std::get<0>(key)) : nullptr;
            return WrappedTupleRange<std::vector<T>>(xs);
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
        if (!rel_ || rel_->empty()) return false;
        if constexpr (mask == 0) {
            return !rel_->empty();
        } else if constexpr (mask == 1) {
            const auto* ys = rel_->fwd.get_ptr(std::get<0>(key));
            return ys && !ys->empty();
        } else if constexpr (mask == 2) {
            const auto* xs = rel_->rev.get_ptr(std::get<0>(key));
            return xs && !xs->empty();
        } else {
            constexpr std::size_t p0 = detail::col_pos_in_pack<0, Cols...>();
            constexpr std::size_t p1 = detail::col_pos_in_pack<1, Cols...>();
            return rel_->contains(std::get<p0>(key), std::get<p1>(key));
        }
    }

    [[nodiscard]] std::size_t len_estimate() const noexcept {
        if (!rel_ || rel_->empty()) return 0;
        if constexpr (mask == 0) return 1;
        if constexpr (mask == 1) return rel_->fwd.size();
        if constexpr (mask == 2) return rel_->rev.size();
        return rel_->size();
    }

    [[nodiscard]] bool empty() const noexcept { return !rel_ || rel_->empty(); }

private:
    const BinaryRel<T>* rel_ = nullptr;
};

// ---------------------------------------------------------------------------
// trrel_ternary<std::tuple<T0, T1, T1>, Parallel, Params...>:
// Ternary incremental transitive closure (keyed by T0, TC over (T1, T2)).
// Supports all 8 index subsets and all column permutations with exact reverse
// maps covering BOTH direct insertions AND transitively derived endpoints.
// ---------------------------------------------------------------------------
template <typename Tuple, bool Parallel = false, typename... Params>
struct trrel_ternary;

template <typename T0, typename T1, bool Parallel, typename... Params>
struct trrel_ternary<std::tuple<T0, T1, T1>, Parallel, Params...>
    : ProviderBase<trrel_ternary<std::tuple<T0, T1, T1>, Parallel, Params...>,
                   std::tuple<T0, T1, T1>, Parallel> {
    using tuple_type = std::tuple<T0, T1, T1>;
    static constexpr TcMode mode = detail::tc_mode_v<Params...>;
    static constexpr bool has_rev1 = detail::has_reverse1<Params...>();
    static constexpr bool has_rev2 = detail::has_reverse2<Params...>();
    static constexpr std::size_t num_shards = detail::shards_v<64, Params...>;

    using CoreT = TrRelBinaryCore<T1, mode>;

    struct SliceSnapshot {
        const detail::ByodsMap<T0, CoreT>* map = nullptr;
        const detail::ByodsMap<T1, detail::ByodsSet<T0>>* rev1 = nullptr;
        const detail::ByodsMap<T1, detail::ByodsSet<T0>>* rev2 = nullptr;
        const detail::ByodsSet<T0>* active_delta_t0s = nullptr;
        bool is_delta = false;

        [[nodiscard]] const BinaryRel<T1>& slice_of(const CoreT& core) const noexcept {
            return is_delta ? core.delta() : core.total();
        }

        template <typename Fn>
        void for_each_t0(Fn&& fn) const {
            if (!map) return;
            if (is_delta && active_delta_t0s) {
                for (const auto& t0 : *active_delta_t0s) {
                    const auto* c = map->get_ptr(t0);
                    if (c && !c->delta().empty()) fn(t0, c->delta());
                }
            } else {
                for (const auto& [t0, c] : *map) {
                    const auto& rel = slice_of(c);
                    if (!rel.empty()) fn(t0, rel);
                }
            }
        }
    };

    template <std::size_t... Cols>
    class IndexView {
        static_assert(detail::is_valid_col_subset<3, Cols...>(),
                      "Invalid column subset for trrel_ternary");
        static constexpr uint64_t mask = detail::col_mask<Cols...>();

    public:
        using tuple_type = std::tuple<T0, T1, T1>;
        using key_type = detail::key_tuple_t<tuple_type, Cols...>;
        using value_type = detail::val_tuple_t<tuple_type, Cols...>;

        explicit IndexView(SliceSnapshot snap) noexcept : snap_(snap) {}

        template <typename Fn>
        void for_each(const key_type& key, Fn&& fn) const {
            if (!snap_.map || snap_.map->empty()) return;
            if (snap_.is_delta && snap_.active_delta_t0s && snap_.active_delta_t0s->empty()) {
                return;
            }

            if constexpr (mask == 0) {
                snap_.for_each_t0([&](const T0& t0, const BinaryRel<T1>& rel) {
                    for (const auto& [x1, x2s] : rel.fwd) {
                        for (const auto& x2 : x2s) {
                            fn(tuple_type{t0, x1, x2});
                        }
                    }
                });
            } else if constexpr (mask == 1) {
                const auto* c = snap_.map->get_ptr(std::get<0>(key));
                if (!c) return;
                const auto& rel = snap_.slice_of(*c);
                for (const auto& [x1, x2s] : rel.fwd) {
                    for (const auto& x2 : x2s) {
                        fn(std::tuple<T1, T1>{x1, x2});
                    }
                }
            } else if constexpr (mask == 2) {
                // <1> -> (T0, T2)
                const T1& x1 = std::get<0>(key);
                if constexpr (has_rev1) {
                    if (!snap_.rev1) return;
                    const auto* t0s = snap_.rev1->get_ptr(x1);
                    if (!t0s) return;
                    for (const auto& t0 : *t0s) {
                        const auto* c = snap_.map->get_ptr(t0);
                        if (!c) continue;
                        const auto* x2s = snap_.slice_of(*c).fwd.get_ptr(x1);
                        if (!x2s) continue;
                        for (const auto& x2 : *x2s) {
                            fn(std::tuple<T0, T1>{t0, x2});
                        }
                    }
                } else {
                    snap_.for_each_t0([&](const T0& t0, const BinaryRel<T1>& rel) {
                        const auto* x2s = rel.fwd.get_ptr(x1);
                        if (!x2s) return;
                        for (const auto& x2 : *x2s) {
                            fn(std::tuple<T0, T1>{t0, x2});
                        }
                    });
                }
            } else if constexpr (mask == 4) {
                // <2> -> (T0, T1)
                const T1& x2 = std::get<0>(key);
                if constexpr (has_rev2) {
                    if (!snap_.rev2) return;
                    const auto* t0s = snap_.rev2->get_ptr(x2);
                    if (!t0s) return;
                    for (const auto& t0 : *t0s) {
                        const auto* c = snap_.map->get_ptr(t0);
                        if (!c) continue;
                        const auto* x1s = snap_.slice_of(*c).rev.get_ptr(x2);
                        if (!x1s) continue;
                        for (const auto& x1 : *x1s) {
                            fn(std::tuple<T0, T1>{t0, x1});
                        }
                    }
                } else {
                    snap_.for_each_t0([&](const T0& t0, const BinaryRel<T1>& rel) {
                        const auto* x1s = rel.rev.get_ptr(x2);
                        if (!x1s) return;
                        for (const auto& x1 : *x1s) {
                            fn(std::tuple<T0, T1>{t0, x1});
                        }
                    });
                }
            } else if constexpr (mask == 3) {
                // <0, 1> or <1, 0> -> (T2,)
                constexpr std::size_t p0 = detail::col_pos_in_pack<0, Cols...>();
                constexpr std::size_t p1 = detail::col_pos_in_pack<1, Cols...>();
                const auto* c = snap_.map->get_ptr(std::get<p0>(key));
                if (!c) return;
                const auto* x2s = snap_.slice_of(*c).fwd.get_ptr(std::get<p1>(key));
                if (!x2s) return;
                for (const auto& x2 : *x2s) {
                    fn(std::tuple<T1>{x2});
                }
            } else if constexpr (mask == 5) {
                // <0, 2> or <2, 0> -> (T1,)
                constexpr std::size_t p0 = detail::col_pos_in_pack<0, Cols...>();
                constexpr std::size_t p2 = detail::col_pos_in_pack<2, Cols...>();
                const auto* c = snap_.map->get_ptr(std::get<p0>(key));
                if (!c) return;
                const auto* x1s = snap_.slice_of(*c).rev.get_ptr(std::get<p2>(key));
                if (!x1s) return;
                for (const auto& x1 : *x1s) {
                    fn(std::tuple<T1>{x1});
                }
            } else if constexpr (mask == 6) {
                // <1, 2> or <2, 1> -> (T0,)
                constexpr std::size_t p1 = detail::col_pos_in_pack<1, Cols...>();
                constexpr std::size_t p2 = detail::col_pos_in_pack<2, Cols...>();
                const T1& x1 = std::get<p1>(key);
                const T1& x2 = std::get<p2>(key);
                if constexpr (has_rev1 && has_rev2) {
                    if (!snap_.rev1 || !snap_.rev2) return;
                    const auto* s1 = snap_.rev1->get_ptr(x1);
                    if (!s1) return;
                    const auto* s2 = snap_.rev2->get_ptr(x2);
                    if (!s2) return;
                    const auto& small = (s1->size() <= s2->size()) ? *s1 : *s2;
                    const auto& big = (s1->size() <= s2->size()) ? *s2 : *s1;
                    for (const auto& t0 : small) {
                        if (!big.contains(t0)) continue;
                        const auto* c = snap_.map->get_ptr(t0);
                        if (c && snap_.slice_of(*c).contains(x1, x2)) {
                            fn(std::tuple<T0>{t0});
                        }
                    }
                } else if constexpr (has_rev1) {
                    if (!snap_.rev1) return;
                    const auto* s1 = snap_.rev1->get_ptr(x1);
                    if (!s1) return;
                    for (const auto& t0 : *s1) {
                        const auto* c = snap_.map->get_ptr(t0);
                        if (c && snap_.slice_of(*c).contains(x1, x2)) {
                            fn(std::tuple<T0>{t0});
                        }
                    }
                } else if constexpr (has_rev2) {
                    if (!snap_.rev2) return;
                    const auto* s2 = snap_.rev2->get_ptr(x2);
                    if (!s2) return;
                    for (const auto& t0 : *s2) {
                        const auto* c = snap_.map->get_ptr(t0);
                        if (c && snap_.slice_of(*c).contains(x1, x2)) {
                            fn(std::tuple<T0>{t0});
                        }
                    }
                } else {
                    snap_.for_each_t0([&](const T0& t0, const BinaryRel<T1>& rel) {
                        if (rel.contains(x1, x2)) {
                            fn(std::tuple<T0>{t0});
                        }
                    });
                }
            } else {
                // mask == 7: <0, 1, 2>
                constexpr std::size_t p0 = detail::col_pos_in_pack<0, Cols...>();
                constexpr std::size_t p1 = detail::col_pos_in_pack<1, Cols...>();
                constexpr std::size_t p2 = detail::col_pos_in_pack<2, Cols...>();
                const auto* c = snap_.map->get_ptr(std::get<p0>(key));
                if (c && snap_.slice_of(*c).contains(std::get<p1>(key), std::get<p2>(key))) {
                    fn(std::tuple<>{});
                }
            }
        }

        template <typename Fn>
        void for_each_all(Fn&& fn) const {
            if (!snap_.map || snap_.map->empty()) return;
            snap_.for_each_t0([&](const T0& t0, const BinaryRel<T1>& rel) {
                for (const auto& [x1, x2s] : rel.fwd) {
                    for (const auto& x2 : x2s) {
                        tuple_type tup{t0, x1, x2};
                        fn(detail::project_key<Cols...>(tup), detail::project_val<Cols...>(tup));
                    }
                }
            });
        }

        template <typename Fn>
        void for_each_tuple(Fn&& fn) const {
            if (!snap_.map || snap_.map->empty()) return;
            snap_.for_each_t0([&](const T0& t0, const BinaryRel<T1>& rel) {
                for (const auto& [x1, x2s] : rel.fwd) {
                    for (const auto& x2 : x2s) {
                        fn(tuple_type{t0, x1, x2});
                    }
                }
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
                const auto* c = snap_.map->get_ptr(std::get<p0>(key));
                return c && snap_.slice_of(*c).contains(std::get<p1>(key), std::get<p2>(key));
            } else if constexpr (mask == 0) {
                return !empty();
            } else if constexpr (mask == 1) {
                const auto* c = snap_.map->get_ptr(std::get<0>(key));
                return c && !snap_.slice_of(*c).empty();
            } else if constexpr (mask == 3) {
                constexpr std::size_t p0 = detail::col_pos_in_pack<0, Cols...>();
                constexpr std::size_t p1 = detail::col_pos_in_pack<1, Cols...>();
                const auto* c = snap_.map->get_ptr(std::get<p0>(key));
                if (!c) return false;
                const auto* ys = snap_.slice_of(*c).fwd.get_ptr(std::get<p1>(key));
                return ys && !ys->empty();
            } else if constexpr (mask == 5) {
                constexpr std::size_t p0 = detail::col_pos_in_pack<0, Cols...>();
                constexpr std::size_t p2 = detail::col_pos_in_pack<2, Cols...>();
                const auto* c = snap_.map->get_ptr(std::get<p0>(key));
                if (!c) return false;
                const auto* xs = snap_.slice_of(*c).rev.get_ptr(std::get<p2>(key));
                return xs && !xs->empty();
            } else {
                bool found = false;
                for_each(key, [&](const value_type&) { found = true; });
                return found;
            }
        }

        [[nodiscard]] std::size_t len_estimate() const noexcept {
            if (!snap_.map || snap_.map->empty()) return 0;
            if (snap_.is_delta && snap_.active_delta_t0s) return snap_.active_delta_t0s->size();
            return snap_.map->size();
        }

        [[nodiscard]] bool empty() const noexcept {
            if (!snap_.map || snap_.map->empty()) return true;
            if (snap_.is_delta && snap_.active_delta_t0s) return snap_.active_delta_t0s->empty();
            for (const auto& [_, c] : *snap_.map) {
                if (!snap_.slice_of(c).empty()) return false;
            }
            return true;
        }

    private:
        SliceSnapshot snap_;
    };

    template <std::size_t... Cols>
    using CombinedView = CombinedIndexView<IndexView<Cols...>, IndexView<Cols...>>;

    class RelType {
    public:
        using tuple_type = std::tuple<T0, T1, T1>;
        using provider_type = trrel_ternary<tuple_type, Parallel, Params...>;
        static constexpr bool is_parallel = Parallel;
        static constexpr std::size_t arity = 3;

        RelType() = default;

        bool insert(const tuple_type& t) {
            const auto& [t0, x1, x2] = t;
            bool added = map_[t0].insert(x1, x2);
            if (added) {
                pending_new_t0s_.insert(t0);
            }
            return added;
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
                const auto& [t0, x1, x2] = t;
                const auto* c = map_.get_ptr(t0);
                if (c && c->contains(x1, x2)) return false;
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
            drain_shards();
            if (!pending_new_t0s_.empty() || !active_delta_t0s_.empty()) {
                update_indices();
            }
            active_delta_t0s_.clear();
            for (auto& [t0, core] : map_) {
                core.prepare_scc();
                if (!core.delta_empty()) {
                    active_delta_t0s_.insert(t0);
                }
            }
            if constexpr (has_rev1) {
                delta_rev1_ = std::move(total_rev1_);
                total_rev1_.clear();
            }
            if constexpr (has_rev2) {
                delta_rev2_ = std::move(total_rev2_);
                total_rev2_.clear();
            }
        }

        bool merge_delta() {
            drain_shards();
            if constexpr (has_rev1) {
                merge_rev_map(delta_rev1_, total_rev1_);
            }
            if constexpr (has_rev2) {
                merge_rev_map(delta_rev2_, total_rev2_);
            }

            // Collect union of previously active delta keys and keys with new insertions.
            std::vector<T0> to_process;
            to_process.reserve(active_delta_t0s_.size() + pending_new_t0s_.size());
            for (const auto& t0 : active_delta_t0s_) to_process.push_back(t0);
            for (const auto& t0 : pending_new_t0s_) {
                if (!active_delta_t0s_.contains(t0)) to_process.push_back(t0);
            }
            pending_new_t0s_.clear();

            detail::ByodsSet<T0> next_active;
            for (const auto& t0 : to_process) {
                auto& core = map_[t0];
                if (core.merge_delta()) {
                    next_active.insert(t0);
                    if constexpr (has_rev1) {
                        for (const auto& [x1, _] : core.delta().fwd) {
                            delta_rev1_[x1].insert(t0);
                        }
                    }
                    if constexpr (has_rev2) {
                        for (const auto& [x2, _] : core.delta().rev) {
                            delta_rev2_[x2].insert(t0);
                        }
                    }
                }
            }
            active_delta_t0s_ = std::move(next_active);
            return !active_delta_t0s_.empty();
        }

        void update_indices() {
            drain_shards();
            if (!pending_new_t0s_.empty()) {
                (void)merge_delta();
            }
            if constexpr (has_rev1) {
                merge_rev_map(delta_rev1_, total_rev1_);
            }
            if constexpr (has_rev2) {
                merge_rev_map(delta_rev2_, total_rev2_);
            }
            for (const auto& t0 : active_delta_t0s_) {
                map_[t0].update_indices();
            }
            active_delta_t0s_.clear();
        }

        template <std::size_t... Cols>
        void ensure_index() {}

        template <std::size_t... Cols>
        [[nodiscard]] IndexView<Cols...> total_view() const {
            return IndexView<Cols...>(SliceSnapshot{
                &map_,
                has_rev1 ? &total_rev1_ : nullptr,
                has_rev2 ? &total_rev2_ : nullptr,
                nullptr,
                false});
        }

        template <std::size_t... Cols>
        [[nodiscard]] IndexView<Cols...> delta_view() const {
            return IndexView<Cols...>(SliceSnapshot{
                &map_,
                has_rev1 ? &delta_rev1_ : nullptr,
                has_rev2 ? &delta_rev2_ : nullptr,
                &active_delta_t0s_,
                true});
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

        [[nodiscard]] bool contains(const tuple_type& t) const {
            const auto* c = map_.get_ptr(std::get<0>(t));
            return c && c->contains(std::get<1>(t), std::get<2>(t));
        }

        [[nodiscard]] std::size_t len() const noexcept {
            std::size_t total = 0;
            for (const auto& [_, c] : map_) total += c.len();
            return total;
        }

        [[nodiscard]] std::size_t size() const noexcept { return len(); }

        [[nodiscard]] bool empty() const noexcept {
            for (const auto& [_, c] : map_) {
                if (!c.empty()) return false;
            }
            return true;
        }

        [[nodiscard]] bool delta_empty() const noexcept { return active_delta_t0s_.empty(); }
        [[nodiscard]] bool new_empty() const noexcept { return pending_new_t0s_.empty(); }

        void clear() {
            map_.clear();
            active_delta_t0s_.clear();
            pending_new_t0s_.clear();
            total_rev1_.clear();
            delta_rev1_.clear();
            total_rev2_.clear();
            delta_rev2_.clear();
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
            for (const auto& [t0, c] : map_) {
                for (const auto& [x1, x2s] : c.total().fwd) {
                    for (const auto& x2 : x2s) out.emplace_back(t0, x1, x2);
                }
                for (const auto& [x1, x2s] : c.delta().fwd) {
                    for (const auto& x2 : x2s) out.emplace_back(t0, x1, x2);
                }
            }
            return out;
        }

    private:
        struct alignas(64) Shard {
            mutable std::mutex mtx;
            std::vector<tuple_type> buf;
        };

        static void merge_rev_map(detail::ByodsMap<T1, detail::ByodsSet<T0>>& from,
                                  detail::ByodsMap<T1, detail::ByodsSet<T0>>& to) {
            if (from.empty()) return;
            if (to.empty()) {
                to = std::move(from);
                from.clear();
                return;
            }
            for (auto& [k, src_set] : from) {
                auto& dst_set = to[k];
                if (dst_set.empty()) {
                    dst_set = std::move(src_set);
                } else {
                    if (dst_set.size() < src_set.size()) std::swap(dst_set, src_set);
                    for (const auto& t0 : src_set) dst_set.insert(t0);
                }
            }
            from.clear();
        }

        void drain_shards() {
            if constexpr (Parallel) {
                for (auto& sh : shards_) {
                    std::lock_guard<std::mutex> lk(sh.mtx);
                    for (const auto& t : sh.buf) {
                        (void)insert(t);
                    }
                    sh.buf.clear();
                }
            }
        }

        detail::ByodsMap<T0, CoreT> map_;
        detail::ByodsSet<T0> active_delta_t0s_;
        detail::ByodsSet<T0> pending_new_t0s_;
        detail::ByodsMap<T1, detail::ByodsSet<T0>> total_rev1_;
        detail::ByodsMap<T1, detail::ByodsSet<T0>> delta_rev1_;
        detail::ByodsMap<T1, detail::ByodsSet<T0>> total_rev2_;
        detail::ByodsMap<T1, detail::ByodsSet<T0>> delta_rev2_;
        std::conditional_t<Parallel, std::array<Shard, num_shards>, std::tuple<>> shards_{};
    };
};

// ---------------------------------------------------------------------------
// trrel<Tuple, Parallel, Params...>:
// Unified transitive closure provider:
// - Arity 2: binary incremental transitive closure (standard_tc / reflexive / anti_reflexive)
// - Arity 3: delegates to trrel_ternary
// ---------------------------------------------------------------------------
template <typename Tuple, bool Parallel = false, typename... Params>
struct trrel;

template <typename T, bool Parallel, typename... Params>
struct trrel<std::tuple<T, T>, Parallel, Params...>
    : ProviderBase<trrel<std::tuple<T, T>, Parallel, Params...>, std::tuple<T, T>, Parallel> {
    using tuple_type = std::tuple<T, T>;
    static constexpr TcMode mode = detail::tc_mode_v<Params...>;
    static constexpr std::size_t num_shards = detail::shards_v<64, Params...>;

    template <std::size_t... Cols>
    using IndexView = TrRelBinaryView<T, Cols...>;

    template <std::size_t... Cols>
    using CombinedView = CombinedIndexView<IndexView<Cols...>, IndexView<Cols...>>;

    class RelType {
    public:
        using tuple_type = std::tuple<T, T>;
        using provider_type = trrel<tuple_type, Parallel, Params...>;
        static constexpr bool is_parallel = Parallel;
        static constexpr std::size_t arity = 2;

        RelType() = default;

        bool insert(const tuple_type& t) {
            return core_.insert(std::get<0>(t), std::get<1>(t));
        }

        bool insert(tuple_type&& t) {
            return core_.insert(std::get<0>(t), std::get<1>(t));
        }

        template <typename A, typename B>
            requires std::constructible_from<T, A> && std::constructible_from<T, B>
        bool emplace(A&& a, B&& b) {
            return insert(tuple_type(std::forward<A>(a), std::forward<B>(b)));
        }

        void push_back(const tuple_type& t) { (void)insert(t); }
        void push_back(tuple_type&& t) { (void)insert(std::move(t)); }

        bool insert_parallel(std::size_t worker_id, const tuple_type& t) {
            if constexpr (Parallel) {
                if (core_.contains(std::get<0>(t), std::get<1>(t))) return false;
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
            drain_shards();
            core_.prepare_scc();
        }

        bool merge_delta() {
            drain_shards();
            return core_.merge_delta();
        }

        void update_indices() {
            drain_shards();
            core_.update_indices();
        }

        template <std::size_t... Cols>
        void ensure_index() {}

        template <std::size_t... Cols>
        [[nodiscard]] IndexView<Cols...> total_view() const {
            return IndexView<Cols...>(&core_.total());
        }

        template <std::size_t... Cols>
        [[nodiscard]] IndexView<Cols...> delta_view() const {
            return IndexView<Cols...>(&core_.delta());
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

        [[nodiscard]] bool contains(const tuple_type& t) const noexcept {
            return core_.contains(std::get<0>(t), std::get<1>(t));
        }

        [[nodiscard]] std::size_t len() const noexcept { return core_.len(); }
        [[nodiscard]] std::size_t size() const noexcept { return core_.len(); }
        [[nodiscard]] bool empty() const noexcept { return core_.empty(); }
        [[nodiscard]] bool delta_empty() const noexcept { return core_.delta_empty(); }
        [[nodiscard]] bool new_empty() const noexcept { return core_.new_empty(); }

        void clear() {
            core_.clear();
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
            for (const auto& [x, ys] : core_.total().fwd) {
                for (const auto& y : ys) out.emplace_back(x, y);
            }
            for (const auto& [x, ys] : core_.delta().fwd) {
                for (const auto& y : ys) out.emplace_back(x, y);
            }
            return out;
        }

    private:
        struct alignas(64) Shard {
            mutable std::mutex mtx;
            std::vector<tuple_type> buf;
        };

        void drain_shards() {
            if constexpr (Parallel) {
                for (auto& sh : shards_) {
                    std::lock_guard<std::mutex> lk(sh.mtx);
                    for (const auto& [x, y] : sh.buf) {
                        (void)core_.insert(x, y);
                    }
                    sh.buf.clear();
                }
            }
        }

        TrRelBinaryCore<T, mode> core_;
        std::conditional_t<Parallel, std::array<Shard, num_shards>, std::tuple<>> shards_{};
    };
};

template <typename T0, typename T1, bool Parallel, typename... Params>
struct trrel<std::tuple<T0, T1, T1>, Parallel, Params...>
    : trrel_ternary<std::tuple<T0, T1, T1>, Parallel, Params...> {};

} // namespace lattix::byods
