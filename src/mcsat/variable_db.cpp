#include "mcsat/variable_db.hpp"

#include <cassert>

namespace helix::mcsat {

VariableId VariableDB::get_or_create_var(TermId t) {
    assert(t != kNullTerm);
    const TermId pos_t = unsigned_term(t);
    const size_t tidx = term_index(pos_t);
    if (tidx < term_to_var_.size() && term_to_var_[tidx] != kNullVar) {
        return term_to_var_[tidx];
    }
    const VariableId v = static_cast<VariableId>(var_to_term_.size());
    var_to_term_.push_back(pos_t);
    var_types_.push_back(terms_.type(pos_t));
    if (tidx >= term_to_var_.size()) {
        term_to_var_.resize(tidx + 1, kNullVar);
    }
    term_to_var_[tidx] = v;
    reg_queue_.push_back(v);
    if (listener_) {
        listener_(v);
    }
    return v;
}

VariableId VariableDB::find_var(TermId t) const noexcept {
    if (t == kNullTerm) return kNullVar;
    const size_t tidx = term_index(unsigned_term(t));
    return (tidx < term_to_var_.size()) ? term_to_var_[tidx] : kNullVar;
}

void VariableDB::clear() {
    var_to_term_.clear();
    var_types_.clear();
    term_to_var_.clear();
    reg_queue_.clear();
}

} // namespace helix::mcsat
