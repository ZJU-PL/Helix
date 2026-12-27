#pragma once

#include "mcsat/mcsat_term_table.hpp"
#include "mcsat/mcsat_types.hpp"

#include <deque>
#include <functional>
#include <vector>

namespace helix::mcsat {

// Bidirectional mapping between positive TermIds and dense MCSAT VariableIds.
class VariableDB {
public:
    explicit VariableDB(const McsatTermTable& terms) : terms_(terms) {}

    using NewVarListener = std::function<void(VariableId)>;
    void set_new_var_listener(NewVarListener cb) { listener_ = std::move(cb); }

    VariableId get_or_create_var(TermId t);
    VariableId find_var(TermId t) const noexcept;
    bool has_var(TermId t) const noexcept { return find_var(t) != kNullVar; }

    TermId get_term(VariableId v) const noexcept { return var_to_term_[static_cast<size_t>(v)]; }
    VarType get_type(VariableId v) const noexcept { return var_types_[static_cast<size_t>(v)]; }
    bool is_bool(VariableId v) const noexcept { return get_type(v) == VarType::BOOL; }
    bool is_int(VariableId v) const noexcept { return get_type(v) == VarType::INT; }
    bool is_real(VariableId v) const noexcept { return get_type(v) == VarType::REAL; }
    bool is_arith(VariableId v) const noexcept {
        const VarType vt = get_type(v);
        return vt == VarType::INT || vt == VarType::REAL;
    }
    bool is_uninterp(VariableId v) const noexcept { return get_type(v) == VarType::UNINTERP; }
    bool is_array(VariableId v) const noexcept { return get_type(v) == VarType::ARRAY; }
    bool is_ff(VariableId v) const noexcept { return get_type(v) == VarType::FF; }
    bool is_uf_sort(VariableId v) const noexcept {
        const VarType vt = get_type(v);
        return vt == VarType::UNINTERP || vt == VarType::ARRAY;
    }

    uint32_t size() const noexcept { return static_cast<uint32_t>(var_to_term_.size()); }
    uint32_t live_count() const noexcept {
        return static_cast<uint32_t>(var_to_term_.size() - free_vars_.size());
    }
    bool is_alive(VariableId v) const noexcept {
        return v >= 0 && static_cast<size_t>(v) < var_to_term_.size() &&
               var_to_term_[static_cast<size_t>(v)] != kNullTerm;
    }

    // Reclaim a dead VariableId slot during GC so future allocations reuse it.
    void reclaim_var(VariableId v);

    // Registration queue of newly created variables awaiting plugin notification.
    bool has_pending_registrations() const noexcept { return !reg_queue_.empty(); }
    VariableId pop_pending_registration() noexcept {
        VariableId v = reg_queue_.front();
        reg_queue_.pop_front();
        return v;
    }

    void clear();

private:
    const McsatTermTable& terms_;
    std::vector<TermId> var_to_term_;
    std::vector<VarType> var_types_;
    std::vector<VariableId> term_to_var_; // indexed by term_index(pos_term), kNullVar if absent
    std::vector<VariableId> free_vars_;   // recycled VariableId slots from GC
    std::deque<VariableId> reg_queue_;
    NewVarListener listener_;
};

} // namespace helix::mcsat
