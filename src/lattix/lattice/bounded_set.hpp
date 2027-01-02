#pragma once

#include "lattix/core/hash.hpp"
#include "lattix/lattice/lattice.hpp"
#include "lattix/lattice/set.hpp"

#include <compare>
#include <cstddef>
#include <functional>
#include <optional>
#include <utility>

namespace lattix {

// BoundedSet<BOUND, T>: stores at most BOUND distinct elements; exceeding BOUND
// transitions to TOP (represented by std::nullopt, containing every item).
template <size_t BOUND, typename T>
class BoundedSet {
public:
    using value_type = T;
    static constexpr size_t kBound = BOUND;

    BoundedSet() : set_(Set<T>{}) {}

    [[nodiscard]] static BoundedSet bottom() { return BoundedSet(); }

    [[nodiscard]] static BoundedSet top() {
        BoundedSet b;
        b.set_.reset();
        return b;
    }

    [[nodiscard]] static BoundedSet singleton(T item) {
        return from_set(Set<T>::singleton(std::move(item)));
    }

    [[nodiscard]] static BoundedSet from_set(Set<T> s) {
        if (s.size() <= BOUND) {
            BoundedSet b;
            b.set_ = std::move(s);
            return b;
        }
        return top();
    }

    [[nodiscard]] bool is_top() const noexcept { return !set_.has_value(); }

    [[nodiscard]] std::optional<size_t> count() const noexcept {
        if (!set_.has_value()) return std::nullopt;
        return set_->size();
    }

    [[nodiscard]] bool contains(const T& item) const {
        if (!set_.has_value()) return true;
        return set_->contains(item);
    }

    [[nodiscard]] const Set<T>* as_set() const noexcept {
        return set_.has_value() ? std::addressof(*set_) : nullptr;
    }

    [[nodiscard]] bool operator==(const BoundedSet& other) const {
        return set_ == other.set_;
    }

    [[nodiscard]] std::partial_ordering operator<=>(const BoundedSet& other) const {
        if (!set_.has_value() && !other.set_.has_value()) return std::partial_ordering::equivalent;
        if (!set_.has_value()) return std::partial_ordering::greater;
        if (!other.set_.has_value()) return std::partial_ordering::less;
        return (*set_) <=> (*other.set_);
    }

    bool join_mut(const BoundedSet& other) {
        if (!set_.has_value()) return false;
        if (!other.set_.has_value()) {
            set_.reset();
            return true;
        }
        bool changed = set_->join_mut(*other.set_);
        if (set_->size() > BOUND) {
            set_.reset();
            return true;
        }
        return changed;
    }

    bool join_mut(BoundedSet&& other) {
        if (!set_.has_value()) return false;
        if (!other.set_.has_value()) {
            set_.reset();
            return true;
        }
        bool changed = set_->join_mut(std::move(*other.set_));
        if (set_->size() > BOUND) {
            set_.reset();
            return true;
        }
        return changed;
    }

    bool meet_mut(const BoundedSet& other) {
        if (!other.set_.has_value()) return false;
        if (!set_.has_value()) {
            set_ = other.set_;
            return true;
        }
        return set_->meet_mut(*other.set_);
    }

    bool meet_mut(BoundedSet&& other) {
        if (!other.set_.has_value()) return false;
        if (!set_.has_value()) {
            set_ = std::move(other.set_);
            return true;
        }
        return set_->meet_mut(std::move(*other.set_));
    }

    [[nodiscard]] BoundedSet join(BoundedSet other) const {
        BoundedSet res = *this;
        res.join_mut(std::move(other));
        return res;
    }

    [[nodiscard]] BoundedSet meet(BoundedSet other) const {
        BoundedSet res = *this;
        res.meet_mut(std::move(other));
        return res;
    }

private:
    std::optional<Set<T>> set_;
};

template <size_t BOUND, typename T>
struct Hash<BoundedSet<BOUND, T>> {
    [[nodiscard]] size_t operator()(const BoundedSet<BOUND, T>& bs) const noexcept {
        if (bs.is_top()) return static_cast<size_t>(kWySecret2 ^ BOUND);
        return hash_value(*bs.as_set());
    }
};

} // namespace lattix

template <size_t BOUND, typename T>
struct std::hash<lattix::BoundedSet<BOUND, T>> {
    [[nodiscard]] size_t operator()(const lattix::BoundedSet<BOUND, T>& bs) const noexcept {
        return lattix::hash_value(bs);
    }
};
