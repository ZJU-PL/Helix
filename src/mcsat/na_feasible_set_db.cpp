#include "mcsat/na_feasible_set_db.hpp"

#include <poly/integer.h>

#include <algorithm>
#include <cassert>
#include <unordered_set>

namespace helix::mcsat {

namespace {

// Computes integer bounds [lo, hi] contained in a single bounded interval I.
// Returns:
//   -1 if I contains infinitely many integers (unbounded)
//    0 if I contains no integer
//    1 if I contains finite non-empty set [lo, hi] (with lo <= hi)
int interval_int_bounds(const lp_interval_t* I, BigInt& lo_out, BigInt& hi_out) {
    if (I->is_point) {
        if (!lp_value_is_integer(&I->a)) return 0;
        lp_integer_t z;
        lp_integer_construct(&z);
        lp_value_floor(&I->a, &z);
        lo_out = lp_integer_to_bigint(z);
        hi_out = lo_out;
        lp_integer_destruct(&z);
        return 1;
    }

    if (I->a.type == LP_VALUE_MINUS_INFINITY || I->b.type == LP_VALUE_PLUS_INFINITY) {
        return -1;
    }

    lp_integer_t lo_z, hi_z;
    lp_integer_construct(&lo_z);
    lp_integer_construct(&hi_z);

    if (lp_value_is_integer(&I->a)) {
        lp_value_floor(&I->a, &lo_z);
        lo_out = lp_integer_to_bigint(lo_z);
        if (I->a_open) lo_out += BigInt(1);
    } else {
        lp_value_ceiling(&I->a, &lo_z);
        lo_out = lp_integer_to_bigint(lo_z);
    }

    if (lp_value_is_integer(&I->b)) {
        lp_value_floor(&I->b, &hi_z);
        hi_out = lp_integer_to_bigint(hi_z);
        if (I->b_open) hi_out -= BigInt(1);
    } else {
        lp_value_floor(&I->b, &hi_z);
        hi_out = lp_integer_to_bigint(hi_z);
    }

    lp_integer_destruct(&lo_z);
    lp_integer_destruct(&hi_z);

    return (lo_out <= hi_out) ? 1 : 0;
}

} // namespace

bool feasibility_set_contains_int(const lp_feasibility_set_t* s) {
    if (!s) return true;
    BigInt lo, hi;
    for (size_t i = 0; i < s->size; ++i) {
        int r = interval_int_bounds(&s->intervals[i], lo, hi);
        if (r != 0) return true;
    }
    return false;
}

bool feasibility_set_is_point_int(const lp_feasibility_set_t* s) {
    if (!s || s->size == 0) return false;
    bool found_one = false;
    BigInt lo, hi;
    for (size_t i = 0; i < s->size; ++i) {
        int r = interval_int_bounds(&s->intervals[i], lo, hi);
        if (r < 0) return false; // infinite
        if (r == 1) {
            if (lo != hi) return false; // >= 2 ints in this interval
            if (found_one) return false; // >= 2 ints across intervals
            found_one = true;
        }
    }
    return found_one;
}

void feasibility_set_pick_int_value(const lp_feasibility_set_t* s, lp_value_t* out) {
    assert(s != nullptr && s->size > 0);
    // First try LibPoly's own picker; if it returns an integer, normalize and use it!
    lp_feasibility_set_pick_value(s, out);
    if (lp_value_is_integer(out)) {
        normalize_lp_value(*out);
        return;
    }

    // Fallback: pick integer closest to 0 across all intervals.
    bool have_best = false;
    BigInt best;
    auto consider = [&](const BigInt& cand) {
        if (!have_best || cand.abs() < best.abs()) {
            best = cand;
            have_best = true;
        }
    };

    BigInt lo, hi;
    for (size_t i = 0; i < s->size; ++i) {
        const lp_interval_t* I = &s->intervals[i];
        int r = interval_int_bounds(I, lo, hi);
        if (r == 0) continue;
        if (r < 0) {
            // Unbounded: check if 0 is in I, else pick nearest integer to 0.
            lp_value_t zero;
            lp_value_construct_zero(&zero);
            bool has_zero = lp_interval_contains(I, &zero) != 0;
            lp_value_destruct(&zero);
            if (has_zero) {
                consider(BigInt::zero());
                break;
            }
            if (I->a.type != LP_VALUE_MINUS_INFINITY) {
                lp_integer_t z;
                lp_integer_construct(&z);
                if (lp_value_is_integer(&I->a)) {
                    lp_value_floor(&I->a, &z);
                    BigInt c = lp_integer_to_bigint(z);
                    if (I->a_open) c += BigInt(1);
                    consider(c);
                } else {
                    lp_value_ceiling(&I->a, &z);
                    consider(lp_integer_to_bigint(z));
                }
                lp_integer_destruct(&z);
            } else {
                assert(I->b.type != LP_VALUE_PLUS_INFINITY);
                lp_integer_t z;
                lp_integer_construct(&z);
                if (lp_value_is_integer(&I->b)) {
                    lp_value_floor(&I->b, &z);
                    BigInt c = lp_integer_to_bigint(z);
                    if (I->b_open) c -= BigInt(1);
                    consider(c);
                } else {
                    lp_value_floor(&I->b, &z);
                    consider(lp_integer_to_bigint(z));
                }
                lp_integer_destruct(&z);
            }
        } else {
            if (lo <= BigInt::zero() && BigInt::zero() <= hi) {
                consider(BigInt::zero());
                break;
            } else if (lo > BigInt::zero()) {
                consider(lo);
            } else {
                consider(hi);
            }
        }
    }

    assert(have_best);
    lp_value_assign_raw(out, LP_VALUE_INTEGER, best.raw());
}

bool interval_entails_sign_cond(lp_sign_condition_t sgn, const lp_interval_t* I) {
    if (I->is_point) {
        return lp_sign_condition_consistent(sgn, lp_value_sgn(&I->a)) != 0;
    }
    const int sa = lp_value_sgn(&I->a);
    const int sb = lp_value_sgn(&I->b);
    switch (sgn) {
        case LP_SGN_GT_0: return sa > 0 || (sa == 0 && I->a_open);
        case LP_SGN_GE_0: return sa >= 0;
        case LP_SGN_LT_0: return sb < 0 || (sb == 0 && I->b_open);
        case LP_SGN_LE_0: return sb <= 0;
        case LP_SGN_EQ_0: return false;
        case LP_SGN_NE_0: return (sa > 0 || (sa == 0 && I->a_open)) ||
                                 (sb < 0 || (sb == 0 && I->b_open));
    }
    return false;
}

// === NaFeasibleSetDB ===

NaFeasibleSetDB::NaFeasibleSetDB() {
    memory_.emplace_back(); // sentinel at index 0
}

NaFeasibleSetDB::~NaFeasibleSetDB() {
    clear();
}

void NaFeasibleSetDB::destroy_entry(Entry& e) noexcept {
    if (e.feasible_set) {
        lp_feasibility_set_t* s1 = e.feasible_set;
        lp_feasibility_set_t* s2 = e.reason_feasible_set;
        lp_feasibility_set_delete(s1);
        if (s2 && s2 != s1) {
            lp_feasibility_set_delete(s2);
        }
        e.feasible_set = nullptr;
        e.reason_feasible_set = nullptr;
    } else if (e.reason_feasible_set) {
        lp_feasibility_set_delete(e.reason_feasible_set);
        e.reason_feasible_set = nullptr;
    }
}

void NaFeasibleSetDB::clear() {
    for (size_t i = 1; i < memory_.size(); ++i) {
        destroy_entry(memory_[i]);
    }
    memory_.resize(1);
    var_to_index_.clear();
    updates_.clear();
    scopes_.clear();
}

uint32_t NaFeasibleSetDB::get_index(VariableId x) const noexcept {
    auto it = var_to_index_.find(x);
    return it == var_to_index_.end() ? 0u : it->second;
}

const lp_feasibility_set_t* NaFeasibleSetDB::get(VariableId x) const noexcept {
    const uint32_t idx = get_index(x);
    return idx == 0 ? nullptr : memory_[idx].feasible_set;
}

bool NaFeasibleSetDB::update(VariableId x, lp_feasibility_set_t* new_set, std::vector<int32_t> reasons) {
    bool feasible = true;
    lp_feasibility_set_t* intersect = nullptr;
    const lp_feasibility_set_t* old_set = get(x);

    if (old_set != nullptr) {
        assert(!lp_feasibility_set_is_empty(old_set));
        lp_feasibility_set_intersect_status_t status;
        intersect = lp_feasibility_set_intersect_with_status(old_set, new_set, &status);
        switch (status) {
            case LP_FEASIBILITY_SET_INTERSECT_S1:
                lp_feasibility_set_delete(intersect);
                lp_feasibility_set_delete(new_set);
                return true;
            case LP_FEASIBILITY_SET_INTERSECT_S2:
            case LP_FEASIBILITY_SET_NEW:
                break;
            case LP_FEASIBILITY_SET_EMPTY:
                feasible = false;
                break;
        }
    } else {
        feasible = !lp_feasibility_set_is_empty(new_set);
        intersect = new_set;
    }

    const uint32_t prev = get_index(x);
    const uint32_t new_idx = static_cast<uint32_t>(memory_.size());
    Entry e;
    e.prev = prev;
    e.reasons = std::move(reasons);
    e.feasible_set = intersect;
    e.reason_feasible_set = new_set;
    memory_.push_back(std::move(e));
    var_to_index_[x] = new_idx;
    updates_.push_back(x);

    return feasible;
}

void NaFeasibleSetDB::approximate_value(VariableId x, lp_interval_t* out) const {
    const lp_feasibility_set_t* s = get(x);
    if (!s) {
        lp_interval_assign(out, lp_interval_full());
    } else {
        lp_feasibility_set_to_interval(s, out);
    }
}

void NaFeasibleSetDB::push() {
    scopes_.push_back(updates_.size());
}

void NaFeasibleSetDB::pop() {
    assert(!scopes_.empty());
    const size_t target = scopes_.back();
    scopes_.pop_back();
    while (updates_.size() > target) {
        const VariableId x = updates_.back();
        updates_.pop_back();
        const uint32_t cur_idx = static_cast<uint32_t>(memory_.size() - 1);
        Entry& e = memory_[cur_idx];
        const uint32_t prev = e.prev;
        destroy_entry(e);
        memory_.pop_back();
        assert(var_to_index_[x] == cur_idx);
        var_to_index_[x] = prev;
    }
}

void NaFeasibleSetDB::quickxplain(const lp_feasibility_set_t* current,
                                  const lp_value_t* x_value,
                                  const std::vector<uint32_t>& indices,
                                  size_t begin, size_t end,
                                  std::vector<uint32_t>& out) const {
    if (lp_feasibility_set_is_empty(current)) {
        return;
    }
    if (x_value != nullptr && !lp_feasibility_set_contains(current, x_value)) {
        return;
    }
    assert(begin < end);
    if (begin + 1 == end) {
        out.push_back(indices[begin]);
        return;
    }

    const size_t mid = begin + (end - begin) / 2;

    // Assert first half [begin, mid) and minimize second half [mid, end).
    lp_feasibility_set_t* feasible_a = lp_feasibility_set_new_copy(current);
    for (size_t i = begin; i < mid; ++i) {
        lp_feasibility_set_intersect_status_t st;
        lp_feasibility_set_t* inter =
            lp_feasibility_set_intersect_with_status(feasible_a, memory_[indices[i]].reason_feasible_set, &st);
        lp_feasibility_set_swap(inter, feasible_a);
        lp_feasibility_set_delete(inter);
    }
    const size_t old_out_size = out.size();
    quickxplain(feasible_a, x_value, indices, mid, end, out);
    lp_feasibility_set_delete(feasible_a);

    // Assert minimized second half and minimize first half [begin, mid).
    lp_feasibility_set_t* feasible_b = lp_feasibility_set_new_copy(current);
    for (size_t i = old_out_size; i < out.size(); ++i) {
        lp_feasibility_set_intersect_status_t st;
        lp_feasibility_set_t* inter =
            lp_feasibility_set_intersect_with_status(feasible_b, memory_[out[i]].reason_feasible_set, &st);
        lp_feasibility_set_swap(inter, feasible_b);
        lp_feasibility_set_delete(inter);
    }
    quickxplain(feasible_b, x_value, indices, begin, mid, out);
    lp_feasibility_set_delete(feasible_b);
}

void NaFeasibleSetDB::get_conflict_reasons(VariableId x,
                                           const lp_value_t* x_value,
                                           const PriorityFn& priority_fn,
                                           std::vector<int32_t>& out_core,
                                           std::vector<int32_t>& out_lemma_reasons) const {
    std::vector<uint32_t> reason_indices;
    uint32_t idx = get_index(x);
    while (idx != 0) {
        reason_indices.push_back(idx);
        idx = memory_[idx].prev;
    }
    if (reason_indices.empty()) return;

    auto cmp = [&](uint32_t a, uint32_t b) {
        Priority pa = priority_fn(memory_[a].reasons);
        Priority pb = priority_fn(memory_[b].reasons);
        // Prefer non-root, lower degree, lower level (earlier in list -> dropped first? Wait:
        // in QuickXplain, earlier elements are kept in feasible_a while minimizing the second half,
        // so elements at the FRONT are PREFERRED to be kept in the final core!).
        if (pa.is_root != pb.is_root) return !pa.is_root;
        if (pa.max_degree != pb.max_degree) return pa.max_degree < pb.max_degree;
        return pa.max_level < pb.max_level;
    };
    std::sort(reason_indices.begin(), reason_indices.end(), cmp);

    lp_feasibility_set_t* full = lp_feasibility_set_new_full();
    std::vector<uint32_t> minimal;
    quickxplain(full, x_value, reason_indices, 0, reason_indices.size(), minimal);
    lp_feasibility_set_delete(full);

    std::unordered_set<int32_t> seen_core;
    std::unordered_set<int32_t> seen_lemma;
    for (uint32_t ri : minimal) {
        const auto& rs = memory_[ri].reasons;
        if (rs.size() == 1) {
            if (seen_core.insert(rs[0]).second) {
                out_core.push_back(rs[0]);
            }
        } else {
            for (int32_t r : rs) {
                if (seen_lemma.insert(r).second) {
                    out_lemma_reasons.push_back(r);
                }
            }
        }
    }
}

} // namespace helix::mcsat
