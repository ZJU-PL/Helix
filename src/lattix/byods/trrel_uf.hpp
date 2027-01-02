#pragma once

#include "lattix/byods/ds_concepts.hpp"

#include <array>
#include <cassert>
#include <cstddef>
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
// TrRelUnionFind<T>:
// SCC-collapsing reflexive transitive relation (faithfully porting Rust Ascent's
// trrel_union_find.rs, maintaining a strict-DAG invariant on dominant SCC ids).
//
// Invariants:
//   1. Each active vertex `x` belongs to exactly one dominant SCC `s = elem_set(x)`
//      with `x in sets_[s]`, and sets across dominant SCCs are pairwise disjoint.
//   2. `set_connections_` and `reverse_set_connections_` contain ONLY dominant
//      SCC ids, have NO self-loops (`u != v`), are exact transposes of each
//      other, and form a transitively closed strict partial order (DAG).
//   3. `(x, y) in R*` iff `elem_set(x) == elem_set(y)` or
//      `elem_set(y) in set_connections_[elem_set(x)]`.
// All `const` query methods are strictly read-only (thread-safe for parallel reads).
// ---------------------------------------------------------------------------
template <typename T>
class TrRelUnionFind {
public:
    using ElemVec = std::vector<T>;
    using IdSet = detail::ByodsSet<std::size_t>;
    using ConnVec = std::vector<IdSet>;

    TrRelUnionFind() = default;
    TrRelUnionFind(const TrRelUnionFind& other)
        : sets_(other.sets_),
          parent_(other.parent_),
          elem_ids_(other.elem_ids_),
          set_connections_(other.set_connections_),
          reverse_set_connections_(other.reverse_set_connections_) {}
    TrRelUnionFind& operator=(const TrRelUnionFind& other) {
        if (this != &other) {
            sets_ = other.sets_;
            parent_ = other.parent_;
            elem_ids_ = other.elem_ids_;
            set_connections_ = other.set_connections_;
            reverse_set_connections_ = other.reverse_set_connections_;
            scratch_rev_.clear();
            scratch_out_.clear();
        }
        return *this;
    }
    TrRelUnionFind(TrRelUnionFind&&) noexcept = default;
    TrRelUnionFind& operator=(TrRelUnionFind&&) noexcept = default;

    [[nodiscard]] std::size_t get_dominant_id(std::size_t id) const noexcept {
        while (parent_[id] != id) {
            id = parent_[id];
        }
        return id;
    }

    [[nodiscard]] std::size_t get_dominant_id_update(std::size_t id) noexcept {
        while (parent_[id] != id) {
            parent_[id] = parent_[parent_[id]];
            id = parent_[id];
        }
        return id;
    }

    [[nodiscard]] std::optional<std::size_t> elem_set(const T& elem) const {
        const auto* id = elem_ids_.get_ptr(elem);
        if (!id) return std::nullopt;
        return get_dominant_id(*id);
    }

    [[nodiscard]] std::optional<std::size_t> elem_set_update(const T& elem) {
        auto it = elem_ids_.find(elem);
        if (it == elem_ids_.end()) return std::nullopt;
        std::size_t dom = get_dominant_id_update(it->second);
        it->second = dom;
        return dom;
    }

    std::pair<std::size_t, bool> add_node_new(const T& x) {
        auto [it, inserted] = elem_ids_.try_emplace(x, sets_.size());
        if (!inserted) {
            std::size_t dom = get_dominant_id_update(it->second);
            it->second = dom;
            return {dom, false};
        }
        std::size_t id = it->second;
        sets_.emplace_back();
        sets_[id].push_back(x);
        parent_.push_back(id);
        set_connections_.emplace_back();
        reverse_set_connections_.emplace_back();
        return {id, true};
    }

    // Adds directed edge (x, y) to R*, collapsing any newly formed cycle into a single SCC.
    // Returns true iff R* strictly grew.
    bool add(const T& x, const T& y) {
        auto [x_set, x_new] = add_node_new(x);
        auto [y_set, y_new] = add_node_new(y);

        if (x_set == y_set) {
            return x_new || y_new;
        }

        if (!x_new && !y_new) {
            if (set_connections_[x_set].contains(y_set)) {
                return false;
            }
            if (set_connections_[y_set].contains(x_set)) {
                collapse_cycle(x_set, y_set);
                elem_ids_[x] = x_set;
                elem_ids_[y] = x_set;
                return true;
            }
        }

        add_dag_connection(x_set, y_set);
        return true;
    }

    [[nodiscard]] bool contains(const T& x, const T& y) const {
        auto sx = elem_set(x);
        if (!sx.has_value()) return false;
        auto sy = elem_set(y);
        if (!sy.has_value()) return false;
        if (*sx == *sy) return true;
        return set_connections_[*sx].contains(*sy);
    }

    [[nodiscard]] bool contains_by_dom(std::size_t sx, const T& y) const {
        auto sy = elem_set(y);
        if (!sy.has_value()) return false;
        if (sx == *sy) return true;
        return set_connections_[sx].contains(*sy);
    }

    [[nodiscard]] std::size_t reachable_count_by_dom(std::size_t sx) const noexcept {
        std::size_t cnt = sets_[sx].size();
        for (std::size_t s2 : set_connections_[sx]) {
            cnt += sets_[s2].size();
        }
        return cnt;
    }

    [[nodiscard]] std::size_t rev_reachable_count_by_dom(std::size_t sy) const noexcept {
        std::size_t cnt = sets_[sy].size();
        for (std::size_t s2 : reverse_set_connections_[sy]) {
            cnt += sets_[s2].size();
        }
        return cnt;
    }

    template <typename Fn>
    void for_each_reachable_from_dom(std::size_t sx, Fn&& fn) const {
        for (const auto& y : sets_[sx]) {
            fn(y);
        }
        for (std::size_t s2 : set_connections_[sx]) {
            for (const auto& y : sets_[s2]) {
                fn(y);
            }
        }
    }

    template <typename Fn>
    void for_each_rev_reachable_to_dom(std::size_t sy, Fn&& fn) const {
        for (const auto& x : sets_[sy]) {
            fn(x);
        }
        for (std::size_t s2 : reverse_set_connections_[sy]) {
            for (const auto& x : sets_[s2]) {
                fn(x);
            }
        }
    }

    template <typename Fn>
    void for_each_pair(Fn&& fn) const {
        for (std::size_t s = 0; s < sets_.size(); ++s) {
            if (sets_[s].empty()) continue;
            const auto& outs = set_connections_[s];
            for (const auto& x : sets_[s]) {
                for (const auto& y : sets_[s]) {
                    fn(x, y);
                }
                for (std::size_t s2 : outs) {
                    for (const auto& y : sets_[s2]) {
                        fn(x, y);
                    }
                }
            }
        }
    }

    [[nodiscard]] std::size_t count_exact() const noexcept {
        std::size_t res = 0;
        for (std::size_t s = 0; s < sets_.size(); ++s) {
            std::size_t slen = sets_[s].size();
            if (slen == 0) continue;
            res += slen * slen;
            for (std::size_t s2 : set_connections_[s]) {
                res += slen * sets_[s2].size();
            }
        }
        return res;
    }

    [[nodiscard]] bool empty() const noexcept { return elem_ids_.empty(); }
    [[nodiscard]] std::size_t num_elements() const noexcept { return elem_ids_.size(); }

    [[nodiscard]] std::size_t num_sccs() const noexcept {
        std::size_t c = 0;
        for (const auto& s : sets_) {
            if (!s.empty()) ++c;
        }
        return c;
    }

    void clear() {
        sets_.clear();
        parent_.clear();
        elem_ids_.clear();
        set_connections_.clear();
        reverse_set_connections_.clear();
    }

    [[nodiscard]] bool check_invariants() const {
        if (sets_.size() != parent_.size() ||
            sets_.size() != set_connections_.size() ||
            sets_.size() != reverse_set_connections_.size()) {
            return false;
        }
        detail::ByodsSet<T> seen;
        for (std::size_t i = 0; i < sets_.size(); ++i) {
            bool subsumed = (parent_[i] != i);
            if (subsumed && !sets_[i].empty()) return false;
            if (!subsumed && sets_[i].empty()) return false;
            for (const auto& x : sets_[i]) {
                if (!seen.insert(x).second) return false;
                auto dom = elem_set(x);
                if (!dom.has_value() || *dom != i) return false;
            }
        }
        if (seen.size() != elem_ids_.size()) return false;

        for (std::size_t u = 0; u < set_connections_.size(); ++u) {
            if (parent_[u] != u && !set_connections_[u].empty()) return false;
            for (std::size_t v : set_connections_[u]) {
                if (u == v || parent_[v] != v) return false;
                if (!reverse_set_connections_[v].contains(u)) return false;
                if (set_connections_[v].contains(u)) return false;
            }
        }
        for (std::size_t v = 0; v < reverse_set_connections_.size(); ++v) {
            if (parent_[v] != v && !reverse_set_connections_[v].empty()) return false;
            for (std::size_t u : reverse_set_connections_[v]) {
                if (u == v || parent_[u] != u) return false;
                if (!set_connections_[u].contains(v)) return false;
            }
        }
        return true;
    }

    [[nodiscard]] const std::vector<ElemVec>& sets() const noexcept { return sets_; }
    [[nodiscard]] const detail::ByodsMap<T, std::size_t>& elem_ids() const noexcept {
        return elem_ids_;
    }
    [[nodiscard]] const ConnVec& set_connections() const noexcept { return set_connections_; }
    [[nodiscard]] const ConnVec& reverse_set_connections() const noexcept {
        return reverse_set_connections_;
    }

private:
    void add_dag_connection(std::size_t from, std::size_t to) {
        assert(from != to);
        auto& from_out = set_connections_[from];
        auto& to_rev = reverse_set_connections_[to];
        if (!from_out.insert(to).second) return;
        to_rev.insert(from);

        // Compute EXACT difference sets so already-connected (u, v) pairs are skipped!
        scratch_rev_.clear();
        const auto& from_rev = reverse_set_connections_[from];
        if (!from_rev.empty()) {
            scratch_rev_.reserve(from_rev.size());
            for (std::size_t u : from_rev) {
                if (!to_rev.contains(u)) scratch_rev_.push_back(u);
            }
        }

        scratch_out_.clear();
        const auto& to_out = set_connections_[to];
        if (!to_out.empty()) {
            scratch_out_.reserve(to_out.size());
            for (std::size_t v : to_out) {
                if (!from_out.contains(v)) scratch_out_.push_back(v);
            }
        }

        if (!scratch_rev_.empty()) {
            to_rev.reserve(to_rev.size() + scratch_rev_.size());
        }
        for (std::size_t u : scratch_rev_) {
            auto& u_out = set_connections_[u];
            u_out.insert_unique_unchecked(to);
            to_rev.insert_unique_unchecked(u);
            for (std::size_t v : scratch_out_) {
                if (u_out.insert(v).second) {
                    reverse_set_connections_[v].insert(u);
                }
            }
        }
        if (!scratch_out_.empty()) {
            from_out.reserve(from_out.size() + scratch_out_.size());
        }
        for (std::size_t v : scratch_out_) {
            from_out.insert_unique_unchecked(v);
            reverse_set_connections_[v].insert(from);
        }
    }

    // Collapses the cycle created by adding `dom -> y_set` when `y_set -> dom` already holds.
    void collapse_cycle(std::size_t dom, std::size_t y_set) {
        assert(dom != y_set);

        const auto& y_out = set_connections_[y_set];
        const auto& dom_in = reverse_set_connections_[dom];
        const auto& dom_out = set_connections_[dom];
        const auto& y_in = reverse_set_connections_[y_set];

        // 1. Collect all SCCs on paths from y_set to dom, plus y_set itself.
        IdSet to_merge;
        to_merge.insert(y_set);
        if (y_out.size() <= dom_in.size()) {
            for (std::size_t z : y_out) {
                if (z != dom && dom_in.contains(z)) to_merge.insert(z);
            }
        } else {
            for (std::size_t z : dom_in) {
                if (z != y_set && y_out.contains(z)) to_merge.insert(z);
            }
        }

        // 2. Compute exact surviving out/in sets AND strict new-edge diff subsets!
        IdSet new_out;
        std::vector<std::size_t> diff_out;
        for (std::size_t v : y_out) {
            if (v != dom && !to_merge.contains(v)) {
                new_out.insert(v);
                if (!dom_out.contains(v)) diff_out.push_back(v);
            }
        }
        IdSet new_in;
        std::vector<std::size_t> diff_in;
        for (std::size_t u : dom_in) {
            if (u != dom && !to_merge.contains(u)) {
                new_in.insert(u);
                if (!y_in.contains(u)) diff_in.push_back(u);
            }
        }

        // 3. Rewire predecessors u in new_in and successors v in new_out.
        for (std::size_t u : new_in) {
            auto& u_out = set_connections_[u];
            for (std::size_t s : to_merge) {
                u_out.erase(s);
            }
            u_out.insert(dom);
        }
        for (std::size_t v : new_out) {
            auto& v_in = reverse_set_connections_[v];
            for (std::size_t s : to_merge) {
                v_in.erase(s);
            }
            v_in.insert(dom);
        }
        // Only (u in diff_in) x (v in diff_out) can be newly connected!
        for (std::size_t u : diff_in) {
            auto& u_out = set_connections_[u];
            for (std::size_t v : diff_out) {
                if (u_out.insert(v).second) {
                    reverse_set_connections_[v].insert(u);
                }
            }
        }

        // 4. Install exact outgoing/incoming sets on dom.
        set_connections_[dom] = std::move(new_out);
        reverse_set_connections_[dom] = std::move(new_in);

        // 5. Subsume all SCCs in to_merge into dom (small-to-large vector merge + free dead IdSets).
        for (std::size_t s : to_merge) {
            IdSet{}.swap(set_connections_[s]);
            IdSet{}.swap(reverse_set_connections_[s]);
            if (sets_[dom].size() < sets_[s].size()) {
                std::swap(sets_[dom], sets_[s]);
            }
            sets_[dom].insert(sets_[dom].end(),
                              std::make_move_iterator(sets_[s].begin()),
                              std::make_move_iterator(sets_[s].end()));
            ElemVec{}.swap(sets_[s]);
            parent_[s] = dom;
        }
    }

    std::vector<ElemVec> sets_;
    std::vector<std::size_t> parent_;
    detail::ByodsMap<T, std::size_t> elem_ids_;
    ConnVec set_connections_;
    ConnVec reverse_set_connections_;
    std::vector<std::size_t> scratch_rev_;
    std::vector<std::size_t> scratch_out_;
};

// ---------------------------------------------------------------------------
// TrRelUfSnapshot<T>: Immutable (old, combined) snapshot representing exact
// set difference `combined \ old` on SCC-collapsed reflexive TC.
// Uses O(1) reachable-count skip for unchanged SCCs!
// ---------------------------------------------------------------------------
template <typename T>
struct TrRelUfSnapshot {
    const TrRelUnionFind<T>* old_rel = nullptr;
    const TrRelUnionFind<T>* combined_rel = nullptr;

    [[nodiscard]] bool is_trivially_empty() const noexcept {
        if (!combined_rel || combined_rel->empty()) return true;
        if (old_rel == combined_rel) return true;
        return false;
    }

    [[nodiscard]] bool contains_added(const T& x, const T& y) const {
        if (is_trivially_empty()) return false;
        if (!combined_rel->contains(x, y)) return false;
        if (old_rel && old_rel->contains(x, y)) return false;
        return true;
    }

    template <typename Fn>
    void for_each_added_from(const T& x, Fn&& fn) const {
        if (is_trivially_empty()) return;
        auto c_dom = combined_rel->elem_set(x);
        if (!c_dom.has_value()) return;
        auto o_dom = old_rel ? old_rel->elem_set(x) : std::nullopt;
        if (!o_dom.has_value()) {
            combined_rel->for_each_reachable_from_dom(*c_dom, fn);
            return;
        }
        // O(1) cardinality skip: old <= combined => equal reachable count implies zero delta!
        if (old_rel->reachable_count_by_dom(*o_dom) ==
            combined_rel->reachable_count_by_dom(*c_dom)) {
            return;
        }
        combined_rel->for_each_reachable_from_dom(*c_dom, [&](const T& y) {
            if (!old_rel->contains_by_dom(*o_dom, y)) {
                fn(y);
            }
        });
    }

    template <typename Fn>
    void for_each_added_to(const T& y, Fn&& fn) const {
        if (is_trivially_empty()) return;
        auto c_dom = combined_rel->elem_set(y);
        if (!c_dom.has_value()) return;
        auto o_dom = old_rel ? old_rel->elem_set(y) : std::nullopt;
        if (!o_dom.has_value()) {
            combined_rel->for_each_rev_reachable_to_dom(*c_dom, fn);
            return;
        }
        if (old_rel->rev_reachable_count_by_dom(*o_dom) ==
            combined_rel->rev_reachable_count_by_dom(*c_dom)) {
            return;
        }
        combined_rel->for_each_rev_reachable_to_dom(*c_dom, [&](const T& x) {
            if (!old_rel->contains(x, y)) {
                fn(x);
            }
        });
    }

    [[nodiscard]] bool has_added_from(const T& x) const {
        if (is_trivially_empty()) return false;
        auto c_dom = combined_rel->elem_set(x);
        if (!c_dom.has_value()) return false;
        auto o_dom = old_rel ? old_rel->elem_set(x) : std::nullopt;
        if (!o_dom.has_value()) return true;
        return combined_rel->reachable_count_by_dom(*c_dom) >
               old_rel->reachable_count_by_dom(*o_dom);
    }

    [[nodiscard]] bool has_added_to(const T& y) const {
        if (is_trivially_empty()) return false;
        auto c_dom = combined_rel->elem_set(y);
        if (!c_dom.has_value()) return false;
        auto o_dom = old_rel ? old_rel->elem_set(y) : std::nullopt;
        if (!o_dom.has_value()) return true;
        return combined_rel->rev_reachable_count_by_dom(*c_dom) >
               old_rel->rev_reachable_count_by_dom(*o_dom);
    }

    template <typename Fn>
    void for_each_all_added(Fn&& fn) const {
        if (is_trivially_empty()) return;
        const auto& c_sets = combined_rel->sets();
        for (std::size_t s = 0; s < c_sets.size(); ++s) {
            if (c_sets[s].empty()) continue;
            std::size_t c_reach = combined_rel->reachable_count_by_dom(s);
            for (const auto& x : c_sets[s]) {
                auto o_dom = old_rel ? old_rel->elem_set(x) : std::nullopt;
                if (!o_dom.has_value()) {
                    combined_rel->for_each_reachable_from_dom(s, [&](const T& y) { fn(x, y); });
                } else {
                    if (old_rel->reachable_count_by_dom(*o_dom) == c_reach) continue;
                    combined_rel->for_each_reachable_from_dom(s, [&](const T& y) {
                        if (!old_rel->contains_by_dom(*o_dom, y)) fn(x, y);
                    });
                }
            }
        }
    }

    [[nodiscard]] std::size_t count_exact() const noexcept {
        if (is_trivially_empty()) return 0;
        std::size_t c = combined_rel->count_exact();
        std::size_t o = old_rel ? old_rel->count_exact() : 0;
        return c - o;
    }

    [[nodiscard]] bool empty() const noexcept { return count_exact() == 0; }
};

// ---------------------------------------------------------------------------
// TrRelUfDeltaState<T>: Incremental (total, delta, new) manager for TrRelUnionFind
// ---------------------------------------------------------------------------
template <typename T>
class TrRelUfDeltaState {
public:
    TrRelUfDeltaState()
        : total_(std::make_shared<TrRelUnionFind<T>>()),
          combined_(total_) {}

    bool insert(const T& x, const T& y) {
        if (!combined_->empty() && combined_->contains(x, y)) return false;
        new_edges_.emplace_back(x, y);
        return true;
    }

    void prepare_scc() {
        if (!new_edges_.empty()) {
            apply_new_into_combined();
        }
        total_ = std::make_shared<TrRelUnionFind<T>>();
    }

    bool merge_delta() {
        total_ = combined_;
        if (new_edges_.empty()) {
            return false;
        }
        if (total_->empty()) {
            auto next_combined = std::make_shared<TrRelUnionFind<T>>();
            for (const auto& [x, y] : new_edges_) {
                (void)next_combined->add(x, y);
            }
            new_edges_.clear();
            combined_ = std::move(next_combined);
            return !combined_->empty();
        }
        bool any_new = false;
        for (const auto& [x, y] : new_edges_) {
            if (!total_->contains(x, y)) {
                any_new = true;
                break;
            }
        }
        if (!any_new) {
            new_edges_.clear();
            return false;
        }
        auto next_combined = std::make_shared<TrRelUnionFind<T>>(*total_);
        for (const auto& [x, y] : new_edges_) {
            (void)next_combined->add(x, y);
        }
        new_edges_.clear();
        combined_ = std::move(next_combined);
        return combined_->count_exact() > total_->count_exact();
    }

    void update_indices() {
        if (!new_edges_.empty()) {
            apply_new_into_combined();
        }
        total_ = combined_;
    }

    [[nodiscard]] TrRelUfSnapshot<T> total_snapshot() const noexcept {
        return TrRelUfSnapshot<T>{nullptr, total_.get()};
    }

    [[nodiscard]] TrRelUfSnapshot<T> delta_snapshot() const noexcept {
        return TrRelUfSnapshot<T>{total_.get(), combined_.get()};
    }

    [[nodiscard]] TrRelUfSnapshot<T> combined_snapshot() const noexcept {
        return TrRelUfSnapshot<T>{nullptr, combined_.get()};
    }

    [[nodiscard]] bool contains(const T& x, const T& y) const {
        return combined_->contains(x, y);
    }

    [[nodiscard]] std::size_t len() const noexcept { return combined_->count_exact(); }
    [[nodiscard]] bool empty() const noexcept { return combined_->empty(); }
    [[nodiscard]] bool delta_empty() const noexcept { return delta_snapshot().empty(); }
    [[nodiscard]] bool new_empty() const noexcept { return new_edges_.empty(); }

    [[nodiscard]] const TrRelUnionFind<T>& combined_uf() const noexcept { return *combined_; }
    [[nodiscard]] const TrRelUnionFind<T>& total_uf() const noexcept { return *total_; }
    [[nodiscard]] const std::vector<std::pair<T, T>>& new_edges() const noexcept {
        return new_edges_;
    }

    void clear() {
        total_ = std::make_shared<TrRelUnionFind<T>>();
        combined_ = total_;
        new_edges_.clear();
    }

private:
    void apply_new_into_combined() {
        if (combined_->empty()) {
            if (combined_.use_count() == 1) {
                for (const auto& [x, y] : new_edges_) {
                    (void)combined_->add(x, y);
                }
            } else {
                auto next = std::make_shared<TrRelUnionFind<T>>();
                for (const auto& [x, y] : new_edges_) {
                    (void)next->add(x, y);
                }
                combined_ = std::move(next);
            }
            new_edges_.clear();
            return;
        }
        bool any_new = false;
        for (const auto& [x, y] : new_edges_) {
            if (!combined_->contains(x, y)) {
                any_new = true;
                break;
            }
        }
        if (!any_new) {
            new_edges_.clear();
            return;
        }
        if (combined_.use_count() == 1) {
            for (const auto& [x, y] : new_edges_) {
                (void)combined_->add(x, y);
            }
        } else {
            auto next = std::make_shared<TrRelUnionFind<T>>(*combined_);
            for (const auto& [x, y] : new_edges_) {
                (void)next->add(x, y);
            }
            combined_ = std::move(next);
        }
        new_edges_.clear();
    }

    std::shared_ptr<TrRelUnionFind<T>> total_;
    std::shared_ptr<TrRelUnionFind<T>> combined_;
    std::vector<std::pair<T, T>> new_edges_;
};

// ---------------------------------------------------------------------------
// TrRelUfBinaryView<T, Cols...> over TrRelUfSnapshot<T>
// Supports all 4 binary index subsets: <>, <0>, <1>, <0,1> (and <1,0>).
// ---------------------------------------------------------------------------
template <typename T, std::size_t... Cols>
class TrRelUfBinaryView {
    static_assert(detail::is_valid_col_subset<2, Cols...>(),
                  "Invalid column subset for binary trrel_uf");
    static constexpr uint64_t mask = detail::col_mask<Cols...>();

public:
    using tuple_type = std::tuple<T, T>;
    using key_type = detail::key_tuple_t<tuple_type, Cols...>;
    using value_type = detail::val_tuple_t<tuple_type, Cols...>;

    explicit TrRelUfBinaryView(TrRelUfSnapshot<T> snap) noexcept : snap_(snap) {}

    template <typename Fn>
    void for_each(const key_type& key, Fn&& fn) const {
        if (snap_.is_trivially_empty()) return;
        if constexpr (mask == 0) {
            snap_.for_each_all_added([&](const T& x, const T& y) {
                fn(std::tuple<T, T>{x, y});
            });
        } else if constexpr (mask == 1) {
            snap_.for_each_added_from(std::get<0>(key), [&](const T& y) {
                fn(std::tuple<T>{y});
            });
        } else if constexpr (mask == 2) {
            snap_.for_each_added_to(std::get<0>(key), [&](const T& x) {
                fn(std::tuple<T>{x});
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
        snap_.for_each_all_added([&](const T& x, const T& y) {
            tuple_type tup{x, y};
            fn(detail::project_key<Cols...>(tup), detail::project_val<Cols...>(tup));
        });
    }

    template <typename Fn>
    void for_each_tuple(Fn&& fn) const {
        if (snap_.is_trivially_empty()) return;
        snap_.for_each_all_added([&](const T& x, const T& y) {
            fn(tuple_type{x, y});
        });
    }

    [[nodiscard]] auto get(const key_type& key) const {
        if constexpr (mask == 3) {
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
        } else if constexpr (mask == 1) {
            return snap_.has_added_from(std::get<0>(key));
        } else if constexpr (mask == 2) {
            return snap_.has_added_to(std::get<0>(key));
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
    TrRelUfSnapshot<T> snap_;
};

// ---------------------------------------------------------------------------
// trrel_uf<Tuple, Parallel, Params...>:
// SCC-collapsing reflexive transitive closure provider supporting BOTH
// binary (T, T) AND ternary (T0, T1, T1) relations!
// ---------------------------------------------------------------------------
template <typename Tuple, bool Parallel = false, typename... Params>
struct trrel_uf;

// Binary specialization
template <typename T, bool Parallel, typename... Params>
struct trrel_uf<std::tuple<T, T>, Parallel, Params...>
    : ProviderBase<trrel_uf<std::tuple<T, T>, Parallel, Params...>, std::tuple<T, T>, Parallel> {
    using tuple_type = std::tuple<T, T>;
    static constexpr std::size_t num_shards = detail::shards_v<64, Params...>;

    template <std::size_t... Cols>
    using IndexView = TrRelUfBinaryView<T, Cols...>;

    template <std::size_t... Cols>
    using CombinedView = TrRelUfBinaryView<T, Cols...>;

    class RelType {
    public:
        using tuple_type = std::tuple<T, T>;
        using provider_type = trrel_uf<tuple_type, Parallel, Params...>;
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
            if constexpr (Parallel) {
                if (state_.contains(std::get<0>(t), std::get<1>(t))) return false;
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
            state_.prepare_scc();
        }

        bool merge_delta() {
            drain_shards();
            return state_.merge_delta();
        }

        void update_indices() {
            drain_shards();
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
        [[nodiscard]] bool new_empty() const noexcept { return state_.new_empty(); }

        void clear() {
            state_.clear();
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
            state_.combined_snapshot().for_each_all_added([&](const T& x, const T& y) {
                out.emplace_back(x, y);
            });
            return out;
        }

        [[nodiscard]] const TrRelUnionFind<T>& raw_uf() const noexcept {
            return state_.combined_uf();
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
                        (void)state_.insert(x, y);
                    }
                    sh.buf.clear();
                }
            }
        }

        TrRelUfDeltaState<T> state_;
        std::conditional_t<Parallel, std::array<Shard, num_shards>, std::tuple<>> shards_{};
    };
};

// Ternary specialization (T0 -> TrRelUfDeltaState<T1>) supporting all 8 index subsets.
template <typename T0, typename T1, bool Parallel, typename... Params>
struct trrel_uf<std::tuple<T0, T1, T1>, Parallel, Params...>
    : ProviderBase<trrel_uf<std::tuple<T0, T1, T1>, Parallel, Params...>,
                   std::tuple<T0, T1, T1>, Parallel> {
    using tuple_type = std::tuple<T0, T1, T1>;
    static constexpr bool has_rev1 = detail::has_reverse1<Params...>();
    static constexpr bool has_rev2 = detail::has_reverse2<Params...>();
    static constexpr std::size_t num_shards = detail::shards_v<64, Params...>;

    struct TernarySnapshot {
        const detail::ByodsMap<T0, TrRelUfDeltaState<T1>>* map = nullptr;
        const detail::ByodsMap<T1, detail::ByodsSet<T0>>* rev_all = nullptr;
        const detail::ByodsSet<T0>* active_delta_t0s = nullptr;
        RelVersion ver = RelVersion::Total;

        [[nodiscard]] TrRelUfSnapshot<T1> slice_snap(
            const TrRelUfDeltaState<T1>& st) const noexcept {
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
                      "Invalid column subset for ternary trrel_uf");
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
                snap_.for_each_t0([&](const T0& t0, TrRelUfSnapshot<T1> uf) {
                    uf.for_each_all_added([&](const T1& x, const T1& y) {
                        fn(tuple_type{t0, x, y});
                    });
                });
            } else if constexpr (mask == 1) {
                const auto* st = snap_.map->get_ptr(std::get<0>(key));
                if (!st) return;
                snap_.slice_snap(*st).for_each_all_added([&](const T1& x, const T1& y) {
                    fn(std::tuple<T1, T1>{x, y});
                });
            } else if constexpr (mask == 2) {
                const T1& x1 = std::get<0>(key);
                if constexpr (has_rev1) {
                    if (!snap_.rev_all) return;
                    const auto* t0s = snap_.rev_all->get_ptr(x1);
                    if (!t0s) return;
                    for (const auto& t0 : *t0s) {
                        if (snap_.ver == RelVersion::Delta && snap_.active_delta_t0s &&
                            !snap_.active_delta_t0s->contains(t0)) {
                            continue;
                        }
                        const auto* st = snap_.map->get_ptr(t0);
                        if (!st) continue;
                        snap_.slice_snap(*st).for_each_added_from(x1, [&](const T1& x2) {
                            fn(std::tuple<T0, T1>{t0, x2});
                        });
                    }
                } else {
                    snap_.for_each_t0([&](const T0& t0, TrRelUfSnapshot<T1> uf) {
                        uf.for_each_added_from(x1, [&](const T1& x2) {
                            fn(std::tuple<T0, T1>{t0, x2});
                        });
                    });
                }
            } else if constexpr (mask == 4) {
                const T1& x2 = std::get<0>(key);
                if constexpr (has_rev2) {
                    if (!snap_.rev_all) return;
                    const auto* t0s = snap_.rev_all->get_ptr(x2);
                    if (!t0s) return;
                    for (const auto& t0 : *t0s) {
                        if (snap_.ver == RelVersion::Delta && snap_.active_delta_t0s &&
                            !snap_.active_delta_t0s->contains(t0)) {
                            continue;
                        }
                        const auto* st = snap_.map->get_ptr(t0);
                        if (!st) continue;
                        snap_.slice_snap(*st).for_each_added_to(x2, [&](const T1& x1) {
                            fn(std::tuple<T0, T1>{t0, x1});
                        });
                    }
                } else {
                    snap_.for_each_t0([&](const T0& t0, TrRelUfSnapshot<T1> uf) {
                        uf.for_each_added_to(x2, [&](const T1& x1) {
                            fn(std::tuple<T0, T1>{t0, x1});
                        });
                    });
                }
            } else if constexpr (mask == 3) {
                constexpr std::size_t p0 = detail::col_pos_in_pack<0, Cols...>();
                constexpr std::size_t p1 = detail::col_pos_in_pack<1, Cols...>();
                const auto* st = snap_.map->get_ptr(std::get<p0>(key));
                if (!st) return;
                snap_.slice_snap(*st).for_each_added_from(std::get<p1>(key), [&](const T1& x2) {
                    fn(std::tuple<T1>{x2});
                });
            } else if constexpr (mask == 5) {
                constexpr std::size_t p0 = detail::col_pos_in_pack<0, Cols...>();
                constexpr std::size_t p2 = detail::col_pos_in_pack<2, Cols...>();
                const auto* st = snap_.map->get_ptr(std::get<p0>(key));
                if (!st) return;
                snap_.slice_snap(*st).for_each_added_to(std::get<p2>(key), [&](const T1& x1) {
                    fn(std::tuple<T1>{x1});
                });
            } else if constexpr (mask == 6) {
                constexpr std::size_t p1 = detail::col_pos_in_pack<1, Cols...>();
                constexpr std::size_t p2 = detail::col_pos_in_pack<2, Cols...>();
                const T1& x1 = std::get<p1>(key);
                const T1& x2 = std::get<p2>(key);
                if constexpr (has_rev1 || has_rev2) {
                    if (!snap_.rev_all) return;
                    const auto* s1 = snap_.rev_all->get_ptr(x1);
                    if (!s1) return;
                    const auto* s2 = snap_.rev_all->get_ptr(x2);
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
                        if (st && snap_.slice_snap(*st).contains_added(x1, x2)) {
                            fn(std::tuple<T0>{t0});
                        }
                    }
                } else {
                    snap_.for_each_t0([&](const T0& t0, TrRelUfSnapshot<T1> uf) {
                        if (uf.contains_added(x1, x2)) {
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
            snap_.for_each_t0([&](const T0& t0, TrRelUfSnapshot<T1> uf) {
                uf.for_each_all_added([&](const T1& x, const T1& y) {
                    tuple_type tup{t0, x, y};
                    fn(detail::project_key<Cols...>(tup), detail::project_val<Cols...>(tup));
                });
            });
        }

        template <typename Fn>
        void for_each_tuple(Fn&& fn) const {
            if (!snap_.map || snap_.map->empty()) return;
            snap_.for_each_t0([&](const T0& t0, TrRelUfSnapshot<T1> uf) {
                uf.for_each_all_added([&](const T1& x, const T1& y) {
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
            } else if constexpr (mask == 3) {
                constexpr std::size_t p0 = detail::col_pos_in_pack<0, Cols...>();
                constexpr std::size_t p1 = detail::col_pos_in_pack<1, Cols...>();
                const auto* st = snap_.map->get_ptr(std::get<p0>(key));
                return st && snap_.slice_snap(*st).has_added_from(std::get<p1>(key));
            } else if constexpr (mask == 5) {
                constexpr std::size_t p0 = detail::col_pos_in_pack<0, Cols...>();
                constexpr std::size_t p2 = detail::col_pos_in_pack<2, Cols...>();
                const auto* st = snap_.map->get_ptr(std::get<p0>(key));
                return st && snap_.slice_snap(*st).has_added_to(std::get<p2>(key));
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
        using provider_type = trrel_uf<tuple_type, Parallel, Params...>;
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
                const auto* st = map_.get_ptr(t0);
                if (st && st->contains(x1, x2)) return false;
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
            for (auto& [t0, st] : map_) {
                st.prepare_scc();
                if (!st.delta_empty()) {
                    active_delta_t0s_.insert(t0);
                }
            }
        }

        bool merge_delta() {
            drain_shards();
            std::vector<T0> to_process;
            to_process.reserve(active_delta_t0s_.size() + pending_new_t0s_.size());
            for (const auto& t0 : active_delta_t0s_) to_process.push_back(t0);
            for (const auto& t0 : pending_new_t0s_) {
                if (!active_delta_t0s_.contains(t0)) to_process.push_back(t0);
            }
            pending_new_t0s_.clear();

            detail::ByodsSet<T0> next_active;
            for (const auto& t0 : to_process) {
                auto& st = map_[t0];
                if constexpr (has_rev1 || has_rev2) {
                    for (const auto& [x1, x2] : st.new_edges()) {
                        rev_all_[x1].insert(t0);
                        rev_all_[x2].insert(t0);
                    }
                }
                if (st.merge_delta()) {
                    next_active.insert(t0);
                }
            }
            active_delta_t0s_ = std::move(next_active);
            return !active_delta_t0s_.empty();
        }

        void update_indices() {
            drain_shards();
            for (const auto& t0 : pending_new_t0s_) {
                auto& st = map_[t0];
                if constexpr (has_rev1 || has_rev2) {
                    for (const auto& [x1, x2] : st.new_edges()) {
                        rev_all_[x1].insert(t0);
                        rev_all_[x2].insert(t0);
                    }
                }
                st.update_indices();
            }
            pending_new_t0s_.clear();
            for (const auto& t0 : active_delta_t0s_) {
                map_[t0].update_indices();
            }
            active_delta_t0s_.clear();
        }

        template <std::size_t... Cols>
        void ensure_index() {}

        template <std::size_t... Cols>
        [[nodiscard]] IndexView<Cols...> total_view() const {
            return IndexView<Cols...>(TernarySnapshot{
                &map_, (has_rev1 || has_rev2) ? &rev_all_ : nullptr, nullptr, RelVersion::Total});
        }

        template <std::size_t... Cols>
        [[nodiscard]] IndexView<Cols...> delta_view() const {
            return IndexView<Cols...>(TernarySnapshot{
                &map_, (has_rev1 || has_rev2) ? &rev_all_ : nullptr, &active_delta_t0s_,
                RelVersion::Delta});
        }

        template <std::size_t... Cols>
        [[nodiscard]] CombinedView<Cols...> combined_view() const {
            return CombinedView<Cols...>(TernarySnapshot{
                &map_, (has_rev1 || has_rev2) ? &rev_all_ : nullptr, nullptr,
                RelVersion::Combined});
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
        [[nodiscard]] bool new_empty() const noexcept { return pending_new_t0s_.empty(); }

        void clear() {
            map_.clear();
            active_delta_t0s_.clear();
            pending_new_t0s_.clear();
            rev_all_.clear();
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

        detail::ByodsMap<T0, TrRelUfDeltaState<T1>> map_;
        detail::ByodsSet<T0> active_delta_t0s_;
        detail::ByodsSet<T0> pending_new_t0s_;
        detail::ByodsMap<T1, detail::ByodsSet<T0>> rev_all_;
        std::conditional_t<Parallel, std::array<Shard, num_shards>, std::tuple<>> shards_{};
    };
};

} // namespace lattix::byods
