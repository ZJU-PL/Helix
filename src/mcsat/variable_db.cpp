#include "mcsat/variable_db.hpp"

#include <cassert>

namespace helix::mcsat {

VariableId VariableDB::get_or_create_var(TermId t) {
    assert(t != kNullTerm);
    const TermId pos_t = unsigned_term(t);
    auto it = term_to_var_.find(pos_t);
    if (it != term_to_var_.end()) {
        return it->second;
    }
    const VariableId v = static_cast<VariableId>(var_to_term_.size());
    var_to_term_.push_back(pos_t);
    var_types_.push_back(terms_.type(pos_t));
    term_to_var_.emplace(pos_t, v);
    reg_queue_.push_back(v);
    if (listener_) {
        listener_(v);
    }
    return v;
}

VariableId VariableDB::find_var(TermId t) const noexcept {
    if (t == kNullTerm) return kNullVar;
    auto it = term_to_var_.find(unsigned_term(t));
    return it == term_to_var_.end() ? kNullVar : it->second;
}

void VariableDB::clear() {
    var_to_term_.clear();
    var_types_.clear();
    term_to_var_.clear();
    reg_queue_.clear();
}

} // namespace helix::mcsat
