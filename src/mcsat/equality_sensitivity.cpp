#include "mcsat/equality_sensitivity.hpp"

namespace helix::mcsat {

EqualitySensitivity::EqualitySensitivity(const McsatTermTable& terms) : terms_(terms) {}

void EqualitySensitivity::add_obligation(TermId f) {
    if (f == kNullTerm || f == kTrueTerm || f == kFalseTerm) return;
    obligation_roots_.push_back(unsigned_term(f));
    dirty_ = true;
}

void EqualitySensitivity::set_assumptions(std::span<const TermId> assumptions) {
    assumption_roots_.clear();
    assumption_roots_.reserve(assumptions.size());
    for (TermId a : assumptions) {
        if (a != kNullTerm && a != kTrueTerm && a != kFalseTerm) {
            assumption_roots_.push_back(unsigned_term(a));
        }
    }
    dirty_ = true;
}

void EqualitySensitivity::clear_assumptions() {
    if (!assumption_roots_.empty()) {
        assumption_roots_.clear();
        dirty_ = true;
    }
}

void EqualitySensitivity::push() {
    obligation_scopes_.push_back(obligation_roots_.size());
}

void EqualitySensitivity::pop() {
    if (!obligation_scopes_.empty()) {
        const size_t mark = obligation_scopes_.back();
        obligation_scopes_.pop_back();
        if (obligation_roots_.size() > mark) {
            obligation_roots_.resize(mark);
            dirty_ = true;
        }
    }
}

void EqualitySensitivity::clear() {
    obligation_roots_.clear();
    obligation_scopes_.clear();
    assumption_roots_.clear();
    sensitive_types_.clear();
    type_worklist_.clear();
    scanned_terms_.clear();
    dirty_ = true;
}

void EqualitySensitivity::mark_type_sensitive(McsatSortId sid) {
    if (sid == kNullSort) return;
    if (sensitive_types_.insert(sid).second) {
        type_worklist_.push_back(sid);
    }
}

void EqualitySensitivity::close_type_worklist() {
    while (!type_worklist_.empty()) {
        const McsatSortId sid = type_worklist_.back();
        type_worklist_.pop_back();
        const McsatSortInfo& si = terms_.sort_info(sid);
        if (si.kind == VarType::ARRAY) {
            mark_type_sensitive(si.idx_sort);
            mark_type_sensitive(si.elem_sort);
        }
    }
}

void EqualitySensitivity::scan_term(TermId root) {
    if (root == kNullTerm) return;
    std::vector<TermId> stk;
    stk.push_back(unsigned_term(root));

    while (!stk.empty()) {
        const TermId pos = unsigned_term(stk.back());
        stk.pop_back();
        if (pos == kNullTerm || pos == kTrueTerm || pos == kFalseTerm) continue;
        const size_t tidx = term_index(pos);
        if (tidx >= scanned_terms_.size()) scanned_terms_.resize(tidx + 1, 0);
        if (scanned_terms_[tidx]) continue;
        scanned_terms_[tidx] = 1;

        const TermNode& n = terms_.node(pos);
        switch (n.kind) {
            case TermKind::TERM_EQ:
                if (!n.children.empty()) {
                    mark_type_sensitive(terms_.sort_of(n.children[0]));
                }
                for (TermId c : n.children) stk.push_back(c);
                break;

            case TermKind::BOOL_EQ:
                mark_type_sensitive(kBoolSort);
                for (TermId c : n.children) stk.push_back(c);
                break;

            case TermKind::UF_APP:
                for (TermId c : n.children) {
                    mark_type_sensitive(terms_.sort_of(c));
                    stk.push_back(c);
                }
                break;

            case TermKind::SELECT:
                if (n.children.size() >= 2) {
                    mark_type_sensitive(terms_.sort_of(n.children[1]));
                }
                for (TermId c : n.children) stk.push_back(c);
                break;

            case TermKind::STORE:
                if (n.children.size() >= 2) {
                    mark_type_sensitive(terms_.sort_of(n.children[1]));
                }
                for (TermId c : n.children) stk.push_back(c);
                break;

            case TermKind::TERM_ITE:
                mark_type_sensitive(terms_.sort_of(pos));
                for (TermId c : n.children) stk.push_back(c);
                break;

            case TermKind::CONST_ARRAY:
            case TermKind::OR:
            case TermKind::XOR:
            case TermKind::BOOL_ITE:
                for (TermId c : n.children) stk.push_back(c);
                break;

            case TermKind::ARITH_ITE:
                for (TermId c : n.children) stk.push_back(c);
                for (const auto& m : n.ite_then.num.terms) {
                    for (const auto& [v, _] : m.vars) stk.push_back(v);
                }
                for (const auto& m : n.ite_else.num.terms) {
                    for (const auto& [v, _] : m.vars) stk.push_back(v);
                }
                break;

            case TermKind::POLY_EQ0:
                mark_type_sensitive(kIntSort);
                mark_type_sensitive(kRealSort);
                for (const auto& m : n.poly.terms) {
                    for (const auto& [v, _] : m.vars) stk.push_back(v);
                }
                break;

            case TermKind::FF_POLY_EQ0:
                mark_type_sensitive(n.ff_sort_id);
                for (const auto& m : n.poly.terms) {
                    for (const auto& [v, _] : m.vars) stk.push_back(v);
                }
                break;

            case TermKind::POLY_GE0:
                for (const auto& m : n.poly.terms) {
                    for (const auto& [v, _] : m.vars) stk.push_back(v);
                }
                break;

            case TermKind::ROOT_ATOM:
                if (n.root_var != kNullTerm) stk.push_back(n.root_var);
                for (const auto& m : n.poly.terms) {
                    for (const auto& [v, _] : m.vars) stk.push_back(v);
                }
                break;

            default:
                break;
        }
    }
}

void EqualitySensitivity::ensure_computed() {
    if (!dirty_) return;
    dirty_ = false;
    sensitive_types_.clear();
    type_worklist_.clear();
    scanned_terms_.assign(terms_.num_terms(), 0);

    for (TermId r : obligation_roots_) scan_term(r);
    for (TermId a : assumption_roots_) scan_term(a);
    close_type_worklist();
}

bool EqualitySensitivity::is_type_sensitive(McsatSortId sort_id) {
    ensure_computed();
    return sensitive_types_.count(sort_id) > 0;
}

size_t EqualitySensitivity::num_sensitive_types() {
    ensure_computed();
    return sensitive_types_.size();
}

} // namespace helix::mcsat
