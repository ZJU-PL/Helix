#include "theory/cclosure/cc_term.hpp"
#include "util/hash_utils.hpp"

namespace smtinterpol {

uint32_t CCAppTerm::sig_hash() const noexcept {
    uint32_t h = hash_utils::hash_jenkins(0, func_->hash_code());
    for (CCTerm* a : args_) {
        h = hash_utils::hash_jenkins(h, a->rep()->id());
    }
    return h;
}

bool CCAppTerm::same_signature(const CCAppTerm* other) const noexcept {
    if (func_ != other->func_ || args_.size() != other->args_.size()) return false;
    for (size_t i = 0; i < args_.size(); ++i) {
        if (args_[i]->rep() != other->args_[i]->rep()) return false;
    }
    return true;
}

std::string CCEquality::to_string() const {
    return "(= " + lhs_->flat_term()->to_string_direct() + " " +
           rhs_->flat_term()->to_string_direct() + ")";
}

} // namespace smtinterpol
