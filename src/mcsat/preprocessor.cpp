#include "mcsat/preprocessor.hpp"

#include <poly/integer.h>
#include <poly/rational.h>

#include <algorithm>
#include <cassert>
#include <unordered_set>

namespace helix::mcsat {

void Preprocessor::push() {
    scopes_.push_back(elim_order_.size());
}

void Preprocessor::pop() {
    assert(!scopes_.empty());
    const size_t target = scopes_.back();
    scopes_.pop_back();
    while (elim_order_.size() > target) {
        const ElimEntry e = elim_order_.back();
        elim_order_.pop_back();
        if (e.is_bool) {
            bool_subst_.erase(e.var);
        } else {
            arith_subst_.erase(e.var);
        }
    }
}

void Preprocessor::clear() {
    arith_subst_.clear();
    bool_subst_.clear();
    elim_order_.clear();
    scopes_.clear();
}

void Preprocessor::flatten_and(TermId root, std::vector<TermId>& out) const {
    std::vector<TermId> stk{root};
    while (!stk.empty()) {
        TermId t = stk.back();
        stk.pop_back();
        if (t == kTrueTerm) continue;
        // (and a b ...) is encoded as (not (or (not a) (not b) ...))
        if (is_neg_term(t) && terms_.kind(t) == TermKind::OR) {
            const auto& ch = terms_.node(t).children;
            for (size_t i = ch.size(); i-- > 0;) {
                stk.push_back(negate_term(ch[i]));
            }
            continue;
        }
        out.push_back(t);
    }
}

RationalPoly Preprocessor::apply_rpoly(const RationalPoly& rp) const {
    if (arith_subst_.empty() && bool_subst_.empty()) return rp;

    bool any_hit = false;
    for (const auto& m : rp.num.terms) {
        for (const auto& [v, _] : m.vars) {
            if (arith_subst_.count(v) > 0 || terms_.kind(v) == TermKind::ARITH_ITE) {
                any_hit = true;
                break;
            }
        }
        if (any_hit) break;
    }
    if (!any_hit) return rp;

    RationalPoly acc = RationalPoly::zero();
    for (const auto& m : rp.num.terms) {
        RationalPoly term_p = RationalPoly::from_bigint(m.coeff);
        for (const auto& [v, exp] : m.vars) {
            RationalPoly base;
            auto it = arith_subst_.find(v);
            if (it != arith_subst_.end()) {
                base = apply_rpoly(it->second);
            } else if (terms_.kind(v) == TermKind::ARITH_ITE) {
                const TermNode& n = terms_.node(v);
                TermId nc = apply(n.children[0]);
                RationalPoly nt = apply_rpoly(n.ite_then);
                RationalPoly ne = apply_rpoly(n.ite_else);
                if (nc != n.children[0] || nt != n.ite_then || ne != n.ite_else) {
                    base = terms_.mk_arith_ite(nc, nt, ne, n.type == VarType::INT);
                } else {
                    base = RationalPoly::from_var(v);
                }
            } else {
                base = RationalPoly::from_var(v);
            }
            for (uint32_t e = 0; e < exp; ++e) {
                term_p = RationalPoly::mul(term_p, base);
            }
        }
        acc = RationalPoly::add(acc, term_p);
    }
    if (!rp.den.is_one()) {
        acc.den *= rp.den;
        acc.reduce();
    }
    return acc;
}

TermId Preprocessor::apply(TermId root) const {
    if (arith_subst_.empty() && bool_subst_.empty()) return root;
    if (root == kTrueTerm || root == kFalseTerm) return root;
    std::unordered_map<TermId, TermId> memo;
    return apply_with_memo(root, memo);
}

TermId Preprocessor::apply_with_memo(TermId root, std::unordered_map<TermId, TermId>& memo) const {
    if (arith_subst_.empty() && bool_subst_.empty()) return root;
    if (root == kTrueTerm || root == kFalseTerm) return root;

    struct Frame {
        TermId pos;
        bool expanded;
    };
    std::vector<Frame> stk;
    stk.push_back(Frame{unsigned_term(root), false});

    auto lookup = [&](TermId t) -> TermId {
        if (t == kTrueTerm || t == kFalseTerm) return t;
        TermId r = memo.at(unsigned_term(t));
        return is_neg_term(t) ? negate_term(r) : r;
    };

    while (!stk.empty()) {
        Frame f = stk.back();
        stk.pop_back();
        const TermId pos = f.pos;
        if (memo.find(pos) != memo.end()) continue;

        const TermKind k = terms_.kind(pos);
        if (!f.expanded) {
            if (k == TermKind::BOOL_CONST) {
                memo.emplace(pos, pos);
                continue;
            }
            if (k == TermKind::BOOL_VAR) {
                auto it = bool_subst_.find(pos);
                if (it == bool_subst_.end()) {
                    memo.emplace(pos, pos);
                } else {
                    const TermId target_pos = unsigned_term(it->second);
                    if (memo.find(target_pos) != memo.end()) {
                        memo.emplace(pos, lookup(it->second));
                    } else {
                        stk.push_back(Frame{pos, true});
                        stk.push_back(Frame{target_pos, false});
                    }
                }
                continue;
            }
            if (k == TermKind::OR || k == TermKind::BOOL_EQ || k == TermKind::BOOL_ITE) {
                stk.push_back(Frame{pos, true});
                const auto& ch = terms_.node(pos).children;
                for (size_t i = ch.size(); i-- > 0;) {
                    const TermId cp = unsigned_term(ch[i]);
                    if (cp != kTrueTerm && memo.find(cp) == memo.end()) {
                        stk.push_back(Frame{cp, false});
                    }
                }
                continue;
            }
            if (k == TermKind::POLY_EQ0 || k == TermKind::POLY_GE0) {
                const auto& p = terms_.node(pos).poly;
                bool hit = false;
                for (const auto& m : p.terms) {
                    for (const auto& [v, _] : m.vars) {
                        if (arith_subst_.count(v) > 0 || terms_.kind(v) == TermKind::ARITH_ITE) {
                            hit = true;
                            break;
                        }
                    }
                    if (hit) break;
                }
                if (!hit) {
                    memo.emplace(pos, pos);
                } else {
                    RationalPoly rp{p, BigInt(1)};
                    RationalPoly sub = apply_rpoly(rp);
                    TermId res = (k == TermKind::POLY_EQ0) ? terms_.mk_poly_eq0(std::move(sub.num))
                                                           : terms_.mk_poly_ge0(std::move(sub.num));
                    memo.emplace(pos, res);
                }
                continue;
            }
            memo.emplace(pos, pos);
            continue;
        }

        // Post-order
        TermId res = pos;
        if (k == TermKind::BOOL_VAR) {
            auto it = bool_subst_.find(pos);
            res = (it != bool_subst_.end()) ? lookup(it->second) : pos;
        } else if (k == TermKind::OR) {
            const auto& ch = terms_.node(pos).children;
            std::vector<TermId> nch;
            nch.reserve(ch.size());
            bool changed = false;
            for (TermId c : ch) {
                TermId nc = lookup(c);
                if (nc != c) changed = true;
                nch.push_back(nc);
            }
            if (changed) res = terms_.mk_or(std::move(nch));
        } else if (k == TermKind::BOOL_EQ) {
            const auto& ch = terms_.node(pos).children;
            TermId a = lookup(ch[0]);
            TermId b = lookup(ch[1]);
            if (a != ch[0] || b != ch[1]) res = terms_.mk_bool_eq(a, b);
        } else if (k == TermKind::BOOL_ITE) {
            const auto& ch = terms_.node(pos).children;
            TermId c = lookup(ch[0]);
            TermId tb = lookup(ch[1]);
            TermId eb = lookup(ch[2]);
            if (c != ch[0] || tb != ch[1] || eb != ch[2]) res = terms_.mk_bool_ite(c, tb, eb);
        }
        memo.emplace(pos, res);
    }

    return lookup(root);
}

bool Preprocessor::rpoly_mentions(const RationalPoly& rp, TermId pos_var) const {
    pos_var = unsigned_term(pos_var);
    std::unordered_set<TermId> visited;
    std::vector<TermId> stk;
    for (const auto& m : rp.num.terms) {
        for (const auto& [v, _] : m.vars) {
            stk.push_back(unsigned_term(v));
        }
    }
    while (!stk.empty()) {
        const TermId pos = stk.back();
        stk.pop_back();
        if (pos == pos_var) return true;
        if (!visited.insert(pos).second) continue;
        const TermNode& n = terms_.node(pos);
        switch (n.kind) {
            case TermKind::OR:
            case TermKind::XOR:
            case TermKind::BOOL_EQ:
            case TermKind::BOOL_ITE:
            case TermKind::TERM_EQ:
            case TermKind::TERM_ITE:
            case TermKind::UF_APP:
            case TermKind::SELECT:
            case TermKind::STORE:
            case TermKind::CONST_ARRAY:
                for (TermId c : n.children) stk.push_back(unsigned_term(c));
                break;
            case TermKind::POLY_EQ0:
            case TermKind::POLY_GE0:
            case TermKind::ROOT_ATOM:
                if (n.kind == TermKind::ROOT_ATOM) stk.push_back(unsigned_term(n.root_var));
                for (const auto& m : n.poly.terms) {
                    for (const auto& [v, _] : m.vars) stk.push_back(unsigned_term(v));
                }
                break;
            case TermKind::ARITH_ITE:
                stk.push_back(unsigned_term(n.children[0]));
                for (const auto& m : n.ite_then.num.terms) {
                    for (const auto& [v, _] : m.vars) stk.push_back(unsigned_term(v));
                }
                for (const auto& m : n.ite_else.num.terms) {
                    for (const auto& [v, _] : m.vars) stk.push_back(unsigned_term(v));
                }
                break;
            default:
                break;
        }
    }
    return false;
}

bool Preprocessor::bool_mentions(TermId root, TermId pos_var) const {
    pos_var = unsigned_term(pos_var);
    std::unordered_set<TermId> visited;
    std::vector<TermId> stk{unsigned_term(root)};
    while (!stk.empty()) {
        const TermId pos = stk.back();
        stk.pop_back();
        if (pos == pos_var) return true;
        if (!visited.insert(pos).second) continue;
        const TermNode& n = terms_.node(pos);
        switch (n.kind) {
            case TermKind::OR:
            case TermKind::XOR:
            case TermKind::BOOL_EQ:
            case TermKind::BOOL_ITE:
            case TermKind::TERM_EQ:
            case TermKind::TERM_ITE:
            case TermKind::UF_APP:
            case TermKind::SELECT:
            case TermKind::STORE:
            case TermKind::CONST_ARRAY:
                for (TermId c : n.children) stk.push_back(unsigned_term(c));
                break;
            case TermKind::POLY_EQ0:
            case TermKind::POLY_GE0:
            case TermKind::ROOT_ATOM:
                if (n.kind == TermKind::ROOT_ATOM) stk.push_back(unsigned_term(n.root_var));
                for (const auto& m : n.poly.terms) {
                    for (const auto& [v, _] : m.vars) stk.push_back(unsigned_term(v));
                }
                break;
            case TermKind::ARITH_ITE:
                stk.push_back(unsigned_term(n.children[0]));
                for (const auto& m : n.ite_then.num.terms) {
                    for (const auto& [v, _] : m.vars) stk.push_back(unsigned_term(v));
                }
                for (const auto& m : n.ite_else.num.terms) {
                    for (const auto& [v, _] : m.vars) stk.push_back(unsigned_term(v));
                }
                break;
            default:
                break;
        }
    }
    return false;
}

namespace {

// Returns true iff ModelEvaluator::eval_bool in Preprocessor::reconstruct_model can
// faithfully evaluate `root` without requiring `root` (or non-arithmetic theory subterms
// like SELECT/UF_APP/TERM_EQ/FF_POLY_EQ0) to remain registered on the MCSAT trail.
bool bool_rhs_evaluable(const McsatTermTable& terms, TermId root) {
    if (root == kTrueTerm || root == kFalseTerm) return true;
    std::unordered_set<TermId> visited;
    std::vector<TermId> stk{unsigned_term(root)};
    while (!stk.empty()) {
        const TermId pos = stk.back();
        stk.pop_back();
        if (pos == kTrueTerm || pos == kFalseTerm) continue;
        if (!visited.insert(pos).second) continue;
        const TermNode& n = terms.node(pos);
        switch (n.kind) {
            case TermKind::BOOL_CONST:
            case TermKind::BOOL_VAR:
            case TermKind::ARITH_CONST:
            case TermKind::ARITH_VAR:
                break;
            case TermKind::OR:
            case TermKind::BOOL_EQ:
            case TermKind::BOOL_ITE:
                for (TermId c : n.children) stk.push_back(unsigned_term(c));
                break;
            case TermKind::POLY_EQ0:
            case TermKind::POLY_GE0:
                for (const auto& m : n.poly.terms) {
                    for (const auto& [v, _] : m.vars) {
                        const TermKind vk = terms.kind(v);
                        if (vk != TermKind::ARITH_VAR && vk != TermKind::ARITH_ITE) return false;
                        if (vk == TermKind::ARITH_ITE) stk.push_back(unsigned_term(v));
                    }
                }
                break;
            case TermKind::ARITH_ITE:
                stk.push_back(unsigned_term(n.children[0]));
                for (const auto& m : n.ite_then.num.terms) {
                    for (const auto& [v, _] : m.vars) {
                        const TermKind vk = terms.kind(v);
                        if (vk != TermKind::ARITH_VAR && vk != TermKind::ARITH_ITE) return false;
                        if (vk == TermKind::ARITH_ITE) stk.push_back(unsigned_term(v));
                    }
                }
                for (const auto& m : n.ite_else.num.terms) {
                    for (const auto& [v, _] : m.vars) {
                        const TermKind vk = terms.kind(v);
                        if (vk != TermKind::ARITH_VAR && vk != TermKind::ARITH_ITE) return false;
                        if (vk == TermKind::ARITH_ITE) stk.push_back(unsigned_term(v));
                    }
                }
                break;
            default:
                return false;
        }
    }
    return true;
}

} // namespace

bool Preprocessor::try_extract_substitution(
    TermId f, const VariableDB& var_db, uint32_t max_rhs_deg,
    const std::unordered_map<TermId, uint32_t>* var_occ,
    const std::unordered_map<TermId, uint32_t>* var_max_deg,
    const std::unordered_set<TermId>* locked_vars) {
    auto creates_bool_cycle = [&](TermId lhs, TermId rhs) -> bool {
        if (bool_mentions(rhs, lhs)) return true;
        std::unordered_set<TermId> vis{lhs};
        std::vector<TermId> stk{unsigned_term(rhs)};
        while (!stk.empty()) {
            TermId cur = stk.back();
            stk.pop_back();
            if (cur == lhs) return true;
            if (!vis.insert(cur).second) continue;
            if (auto it = bool_subst_.find(cur); it != bool_subst_.end()) {
                stk.push_back(unsigned_term(it->second));
            }
            const TermNode& n = terms_.node(cur);
            for (TermId c : n.children) stk.push_back(unsigned_term(c));
        }
        return false;
    };

    auto creates_arith_cycle = [&](TermId lhs, const RationalPoly& rhs) -> bool {
        if (rpoly_mentions(rhs, lhs)) return true;
        std::unordered_set<TermId> vis{lhs};
        std::vector<TermId> stk;
        for (const auto& m : rhs.num.terms) {
            for (const auto& [rv, _] : m.vars) stk.push_back(unsigned_term(rv));
        }
        while (!stk.empty()) {
            TermId cur = stk.back();
            stk.pop_back();
            if (cur == lhs) return true;
            if (!vis.insert(cur).second) continue;
            if (auto it = arith_subst_.find(cur); it != arith_subst_.end()) {
                for (const auto& m : it->second.num.terms) {
                    for (const auto& [rv, _] : m.vars) stk.push_back(unsigned_term(rv));
                }
            }
        }
        return false;
    };

    if (is_neg_term(f)) {
        // Check !(a <=> b) where a or b is an unused BOOL_VAR => a -> !b
        if (terms_.kind(f) == TermKind::BOOL_EQ) {
            const auto& ch = terms_.node(f).children;
            for (int side = 0; side < 2; ++side) {
                TermId lhs = ch[side];
                TermId rhs = negate_term(ch[1 - side]);
                if (terms_.kind(lhs) == TermKind::BOOL_VAR &&
                    !(locked_vars && locked_vars->count(lhs) > 0) &&
                    !var_db.has_var(lhs) &&
                    bool_subst_.count(lhs) == 0 &&
                    bool_rhs_evaluable(terms_, rhs) &&
                    !creates_bool_cycle(lhs, rhs)) {
                    bool_subst_[lhs] = rhs;
                    elim_order_.push_back(ElimEntry{lhs, true});
                    return true;
                }
            }
        }
        return false;
    }

    const TermKind k = terms_.kind(f);
    if (k == TermKind::BOOL_EQ) {
        const auto& ch = terms_.node(f).children;
        for (int side = 0; side < 2; ++side) {
            TermId lhs = ch[side];
            TermId rhs = ch[1 - side];
            if (terms_.kind(lhs) == TermKind::BOOL_VAR &&
                !(locked_vars && locked_vars->count(lhs) > 0) &&
                !var_db.has_var(lhs) &&
                bool_subst_.count(lhs) == 0 &&
                bool_rhs_evaluable(terms_, rhs) &&
                !creates_bool_cycle(lhs, rhs)) {
                bool_subst_[lhs] = rhs;
                elim_order_.push_back(ElimEntry{lhs, true});
                return true;
            }
        }
        return false;
    }

    if (k != TermKind::POLY_EQ0) return false;

    const CanonicalPoly& p = terms_.node(f).poly;
    // Count occurrences of each variable in p to find variables appearing only linearly
    // (single monomial a*x with exp=1, no other monomial contains x).
    std::unordered_map<TermId, int> occ_count;
    std::unordered_map<TermId, size_t> lin_idx;
    for (size_t i = 0; i < p.terms.size(); ++i) {
        const auto& m = p.terms[i];
        for (const auto& [v, e] : m.vars) {
            ++occ_count[v];
            if (m.vars.size() == 1 && e == 1) {
                lin_idx[v] = i;
            }
        }
    }

    // Prefer eliminating a variable that maps to a constant or small linear expression.
    for (const auto& [v, idx] : lin_idx) {
        if (occ_count[v] != 1) continue;
        if (terms_.kind(v) != TermKind::ARITH_VAR) continue;
        if (locked_vars && locked_vars->count(v) > 0) continue;
        if (var_db.has_var(v) || arith_subst_.count(v) > 0) continue;

        const BigInt& a = p.terms[idx].coeff;
        assert(!a.is_zero());

        CanonicalPoly rest;
        rest.terms.reserve(p.terms.size() - 1);
        for (size_t i = 0; i < p.terms.size(); ++i) {
            if (i != idx) rest.terms.push_back(p.terms[i]);
        }
        rest.negate_inplace(); // a * v = rest

        // Eliminate sparse linear (degree <= 1, <= 2 RHS terms) definitions unconditionally.
        // Also allow sparse nonlinear RHS (<= 2 terms, degree <= 5) when `v` occurs only
        // linearly across the formula and in at most 4 assertions (avoids degree blowup while
        // unlocking algebraic cascades like Sturm-MGC / Geogebra).
        if (!rest.is_constant()) {
            const uint32_t deg = rest.total_degree();
            if (rest.terms.size() > 2) continue;
            if (deg > max_rhs_deg || deg > 1) {
                bool allow_nl_rhs = false;
                if (deg <= 5 && var_occ && var_max_deg) {
                    auto oit = var_occ->find(v);
                    auto dit = var_max_deg->find(v);
                    if (oit != var_occ->end() && oit->second <= 4 &&
                        dit != var_max_deg->end() && dit->second <= 1) {
                        allow_nl_rhs = true;
                    }
                }
                if (!allow_nl_rhs) continue;
            }
        }
        bool has_non_var = false;
        for (const auto& m : rest.terms) {
            for (const auto& [rv, _] : m.vars) {
                const TermKind rk = terms_.kind(rv);
                if (rk == TermKind::ARITH_ITE || rk == TermKind::UF_APP || rk == TermKind::SELECT) {
                    has_non_var = true;
                    break;
                }
            }
            if (has_non_var) break;
        }
        if (has_non_var) continue;

        if (terms_.is_int(v)) {
            bool all_int = true;
            bool divisible = true;
            for (const auto& m : rest.terms) {
                for (const auto& [rv, _] : m.vars) {
                    if (!terms_.is_int(rv)) { all_int = false; break; }
                }
                if (!all_int) break;
                if (!(m.coeff % a).is_zero()) { divisible = false; break; }
            }
            if (!all_int || !divisible) continue;
        }

        RationalPoly rhs{std::move(rest), a};
        rhs.reduce();
        if (creates_arith_cycle(v, rhs)) continue;

        arith_subst_.emplace(v, std::move(rhs));
        elim_order_.push_back(ElimEntry{v, false});
        return true;
    }

    return false;
}

void Preprocessor::collect_referenced_elim_defs(TermId root, std::vector<TermId>& out_defs) const {
    if (arith_subst_.empty() && bool_subst_.empty()) return;
    if (root == kTrueTerm || root == kFalseTerm) return;

    std::unordered_set<TermId> visited;
    std::unordered_set<TermId> emitted;
    std::vector<TermId> stk{unsigned_term(root)};
    auto emit_for_subtree = [&](TermId start) {
        std::vector<TermId> lstk{unsigned_term(start)};
        while (!lstk.empty()) {
            TermId cur = lstk.back();
            lstk.pop_back();
            if (!emitted.insert(cur).second) continue;
            if (auto ait = arith_subst_.find(cur); ait != arith_subst_.end()) {
                RationalPoly rhs = apply_rpoly(ait->second);
                out_defs.push_back(terms_.mk_rpoly_eq(RationalPoly::from_var(cur), rhs));
            } else if (auto bit = bool_subst_.find(cur); bit != bool_subst_.end()) {
                TermId rhs = apply(bit->second);
                out_defs.push_back(terms_.mk_bool_eq(cur, rhs));
            }
            const TermNode& ln = terms_.node(cur);
            for (TermId c : ln.children) lstk.push_back(unsigned_term(c));
            if (ln.kind == TermKind::POLY_EQ0 || ln.kind == TermKind::POLY_GE0 ||
                ln.kind == TermKind::ROOT_ATOM) {
                for (const auto& m : ln.poly.terms) {
                    for (const auto& [v, _] : m.vars) lstk.push_back(unsigned_term(v));
                }
            } else if (ln.kind == TermKind::ARITH_ITE) {
                for (const auto& m : ln.ite_then.num.terms) {
                    for (const auto& [v, _] : m.vars) lstk.push_back(unsigned_term(v));
                }
                for (const auto& m : ln.ite_else.num.terms) {
                    for (const auto& [v, _] : m.vars) lstk.push_back(unsigned_term(v));
                }
            }
        }
    };

    while (!stk.empty()) {
        TermId cur = stk.back();
        stk.pop_back();
        if (!visited.insert(cur).second) continue;
        const TermNode& n = terms_.node(cur);
        if (n.kind == TermKind::UF_APP || n.kind == TermKind::SELECT ||
            n.kind == TermKind::STORE || n.kind == TermKind::CONST_ARRAY ||
            n.kind == TermKind::TERM_EQ || n.kind == TermKind::TERM_ITE) {
            emit_for_subtree(cur);
            continue;
        }
        for (TermId c : n.children) stk.push_back(unsigned_term(c));
        if (n.kind == TermKind::POLY_EQ0 || n.kind == TermKind::POLY_GE0 ||
            n.kind == TermKind::ROOT_ATOM) {
            for (const auto& m : n.poly.terms) {
                for (const auto& [v, _] : m.vars) stk.push_back(unsigned_term(v));
            }
        } else if (n.kind == TermKind::ARITH_ITE) {
            for (const auto& m : n.ite_then.num.terms) {
                for (const auto& [v, _] : m.vars) stk.push_back(unsigned_term(v));
            }
            for (const auto& m : n.ite_else.num.terms) {
                for (const auto& [v, _] : m.vars) stk.push_back(unsigned_term(v));
            }
        }
    }
}

void Preprocessor::preprocess_batch(std::span<const TermId> input,
                                    const VariableDB& var_db,
                                    std::vector<TermId>& output,
                                    bool allow_arith_elim) {
    std::vector<TermId> work;
    work.reserve(input.size());
    for (TermId f : input) {
        flatten_and(f, work);
    }

    // Apply existing substitutions first with a single shared memo table.
    if (!arith_subst_.empty() || !bool_subst_.empty()) {
        std::unordered_map<TermId, TermId> init_memo;
        for (TermId& f : work) {
            f = apply_with_memo(f, init_memo);
            if (f == kFalseTerm) {
                output.push_back(kFalseTerm);
                return;
            }
        }
    }

    // Re-flatten in case substitutions exposed new conjunctions.
    std::vector<TermId> flat;
    for (TermId f : work) flatten_and(f, flat);
    work = std::move(flat);

    // Scan for variables referenced inside UF / Array / TERM_EQ / TERM_ITE subterms so
    // the arithmetic/Boolean substitution pass never eliminates variables that appear as
    // UF/Array arguments (EqGraph handles equalities across those terms natively).
    std::unordered_set<TermId> uf_locked_vars;
    {
        std::unordered_set<TermId> visited_scan;
        std::vector<TermId> stk;
        for (TermId f : work) stk.push_back(unsigned_term(f));
        auto lock_subtree = [&](TermId root_t) {
            std::vector<TermId> lstk{unsigned_term(root_t)};
            while (!lstk.empty()) {
                TermId cur = lstk.back();
                lstk.pop_back();
                if (!uf_locked_vars.insert(cur).second) continue;
                const TermNode& ln = terms_.node(cur);
                for (TermId c : ln.children) lstk.push_back(unsigned_term(c));
                if (ln.kind == TermKind::POLY_EQ0 || ln.kind == TermKind::POLY_GE0 ||
                    ln.kind == TermKind::ROOT_ATOM) {
                    for (const auto& m : ln.poly.terms) {
                        for (const auto& [v, _] : m.vars) lstk.push_back(unsigned_term(v));
                    }
                } else if (ln.kind == TermKind::ARITH_ITE) {
                    for (const auto& m : ln.ite_then.num.terms) {
                        for (const auto& [v, _] : m.vars) lstk.push_back(unsigned_term(v));
                    }
                    for (const auto& m : ln.ite_else.num.terms) {
                        for (const auto& [v, _] : m.vars) lstk.push_back(unsigned_term(v));
                    }
                }
            }
        };
        while (!stk.empty()) {
            TermId cur = stk.back();
            stk.pop_back();
            if (!visited_scan.insert(cur).second) continue;
            const TermNode& n = terms_.node(cur);
            if (n.kind == TermKind::UF_APP || n.kind == TermKind::SELECT ||
                n.kind == TermKind::STORE || n.kind == TermKind::CONST_ARRAY ||
                n.kind == TermKind::TERM_EQ || n.kind == TermKind::TERM_ITE) {
                lock_subtree(cur);
                continue;
            }
            for (TermId c : n.children) stk.push_back(unsigned_term(c));
            if (n.kind == TermKind::POLY_EQ0 || n.kind == TermKind::POLY_GE0 ||
                n.kind == TermKind::ROOT_ATOM) {
                for (const auto& m : n.poly.terms) {
                    for (const auto& [v, _] : m.vars) stk.push_back(unsigned_term(v));
                }
            } else if (n.kind == TermKind::ARITH_ITE) {
                for (const auto& m : n.ite_then.num.terms) {
                    for (const auto& [v, _] : m.vars) stk.push_back(unsigned_term(v));
                }
                for (const auto& m : n.ite_else.num.terms) {
                    for (const auto& [v, _] : m.vars) stk.push_back(unsigned_term(v));
                }
            }
        }

        // Re-materialize any variables that were eliminated in an earlier batch
        // and are now referenced inside UF/Array/TERM_EQ/TERM_ITE subterms.
        if (!arith_subst_.empty() || !bool_subst_.empty()) {
            for (TermId v : uf_locked_vars) {
                if (auto ait = arith_subst_.find(v); ait != arith_subst_.end()) {
                    RationalPoly rhs = apply_rpoly(ait->second);
                    work.push_back(terms_.mk_rpoly_eq(RationalPoly::from_var(v), rhs));
                } else if (auto bit = bool_subst_.find(v); bit != bool_subst_.end()) {
                    TermId rhs = apply(bit->second);
                    work.push_back(terms_.mk_bool_eq(v, rhs));
                }
            }
        }
    }

    // Iteratively merge complementary inequalities (p >= 0 /\ -p >= 0 => p = 0),
    // cancel strictly positive/negative/nonzero monomial factors, and extract
    // definitional substitutions using O(DAG) shared-memo batch rewriting per round.
    struct CPolyHash {
        size_t operator()(const CanonicalPoly& cp) const noexcept { return cp.hash(); }
    };
    bool progress = true;
    int rounds = 0;
    while (progress && rounds < 32) {
        progress = false;
        ++rounds;

        // 1. Collect strict sign / nonzero knowledge for single variables at top level.
        //    var_sign[v] = +1 if v > 0, -1 if v < 0; var_nonzero contains v != 0.
        std::unordered_map<TermId, int> var_sign;
        std::unordered_set<TermId> var_nonzero;
        for (TermId f : work) {
            if (f == kTrueTerm || f == kFalseTerm) continue;
            const TermId pos = unsigned_term(f);
            const TermKind tk = terms_.kind(pos);
            if (is_neg_term(f) && tk == TermKind::POLY_EQ0) {
                const CanonicalPoly& p = terms_.node(pos).poly;
                if (p.terms.size() == 1 && p.terms[0].vars.size() == 1) {
                    var_nonzero.insert(p.terms[0].vars[0].first);
                }
            } else if (is_neg_term(f) && tk == TermKind::POLY_GE0) {
                // !(a*v + c >= 0) <=> a*v + c < 0
                const CanonicalPoly& p = terms_.node(pos).poly;
                if (p.terms.size() <= 2 && !p.terms.empty() &&
                    p.terms[0].vars.size() == 1 && p.terms[0].vars[0].second == 1) {
                    const TermId v = p.terms[0].vars[0].first;
                    const BigInt& a = p.terms[0].coeff;
                    BigInt c = (p.terms.size() == 2 && p.terms[1].vars.empty())
                                   ? p.terms[1].coeff
                                   : BigInt::zero();
                    if (p.terms.size() == 1 || p.terms[1].vars.empty()) {
                        // a*v < -c: if a < 0 and c >= 0 => (-a)*v > c >= 0 => v > 0
                        //           if a > 0 and c >= 0 => a*v < -c <= 0 => v < 0
                        if (a.is_negative() && !c.is_negative()) {
                            var_sign[v] = +1;
                            var_nonzero.insert(v);
                        } else if (!a.is_negative() && !c.is_negative()) {
                            var_sign[v] = -1;
                            var_nonzero.insert(v);
                        }
                    }
                }
            } else if (is_pos_term(f) && tk == TermKind::POLY_GE0) {
                // a*v + c >= 0 with a > 0, c < 0 => v >= -c/a > 0
                //              with a < 0, c < 0 => (-a)*v <= c < 0 => v < 0
                const CanonicalPoly& p = terms_.node(pos).poly;
                if (p.terms.size() == 2 && p.terms[0].vars.size() == 1 &&
                    p.terms[0].vars[0].second == 1 && p.terms[1].vars.empty()) {
                    const TermId v = p.terms[0].vars[0].first;
                    const BigInt& a = p.terms[0].coeff;
                    const BigInt& c = p.terms[1].coeff;
                    if (c.is_negative()) {
                        var_sign[v] = a.is_negative() ? -1 : +1;
                        var_nonzero.insert(v);
                    }
                }
            }
        }

        // Cancel common strictly-signed / nonzero variable factors from top-level poly atoms.
        if (!var_nonzero.empty()) {
            for (TermId& f : work) {
                if (f == kTrueTerm || f == kFalseTerm) continue;
                const TermId pos = unsigned_term(f);
                const TermKind tk = terms_.kind(pos);
                const bool is_eq = is_pos_term(f) && tk == TermKind::POLY_EQ0;
                const bool is_ge = is_pos_term(f) && tk == TermKind::POLY_GE0;
                const bool is_lt = is_neg_term(f) && tk == TermKind::POLY_GE0;
                if (!is_eq && !is_ge && !is_lt) continue;

                const CanonicalPoly& p = terms_.node(pos).poly;
                if (p.terms.size() < 2) continue;
                if (p.terms.back().vars.empty()) continue; // has constant term => no common var factor

                // Intersect variables appearing in every monomial of `p`.
                std::vector<std::pair<TermId, uint32_t>> common = p.terms[0].vars;
                for (size_t mi = 1; mi < p.terms.size() && !common.empty(); ++mi) {
                    const auto& mv = p.terms[mi].vars;
                    size_t ci = 0, mvi = 0, out_i = 0;
                    while (ci < common.size() && mvi < mv.size()) {
                        if (common[ci].first == mv[mvi].first) {
                            common[out_i++] = {common[ci].first,
                                               std::min(common[ci].second, mv[mvi].second)};
                            ++ci; ++mvi;
                        } else if (common[ci].first < mv[mvi].first) {
                            ++ci;
                        } else {
                            ++mvi;
                        }
                    }
                    common.resize(out_i);
                }
                if (common.empty()) continue;

                bool flip_sign = false;
                std::unordered_map<TermId, uint32_t> to_div;
                for (const auto& [v, e] : common) {
                    if (is_eq) {
                        if (var_nonzero.count(v) > 0) to_div[v] = e;
                    } else {
                        auto sit = var_sign.find(v);
                        if (sit != var_sign.end()) {
                            to_div[v] = e;
                            if (sit->second < 0 && (e & 1u) != 0) flip_sign = !flip_sign;
                        } else if ((e & 1u) == 0 && var_nonzero.count(v) > 0) {
                            to_div[v] = e; // v^(2k) > 0 whenever v != 0
                        }
                    }
                }
                if (to_div.empty()) continue;

                CanonicalPoly q;
                q.terms.reserve(p.terms.size());
                for (const auto& m : p.terms) {
                    Monomial nm;
                    nm.coeff = flip_sign ? -m.coeff : m.coeff;
                    nm.vars.reserve(m.vars.size());
                    for (const auto& [v, e] : m.vars) {
                        auto dit = to_div.find(v);
                        uint32_t ne = (dit != to_div.end()) ? (e - dit->second) : e;
                        if (ne > 0) nm.vars.emplace_back(v, ne);
                    }
                    q.terms.push_back(std::move(nm));
                }
                TermId nf = is_eq ? terms_.mk_poly_eq0(std::move(q))
                          : is_ge ? terms_.mk_poly_ge0(std::move(q))
                                  : negate_term(terms_.mk_poly_ge0(std::move(q)));
                if (nf != f) {
                    f = nf;
                    progress = true;
                    if (f == kFalseTerm) {
                        output.push_back(kFalseTerm);
                        return;
                    }
                }
            }
        }

        // 2a. Tighten top-level strict integer inequalities: all-Int `p < 0` <=> `-p - 1 >= 0`.
        auto poly_all_int = [&](const CanonicalPoly& p) noexcept -> bool {
            for (const auto& m : p.terms) {
                for (const auto& [v, _] : m.vars) {
                    if (!terms_.is_int(v)) return false;
                }
            }
            return true;
        };
        for (TermId& f : work) {
            if (f == kTrueTerm || f == kFalseTerm) continue;
            if (is_neg_term(f) && terms_.kind(unsigned_term(f)) == TermKind::POLY_GE0) {
                const CanonicalPoly& p = terms_.node(unsigned_term(f)).poly;
                if (!p.is_constant() && poly_all_int(p)) {
                    CanonicalPoly q = p;
                    q.negate_inplace();
                    if (!q.terms.empty() && q.terms.back().vars.empty()) {
                        q.terms.back().coeff = q.terms.back().coeff - BigInt::one();
                    } else {
                        q.terms.push_back(Monomial{BigInt(-1), {}});
                    }
                    TermId nf = terms_.mk_poly_ge0(std::move(q));
                    if (nf == kFalseTerm) {
                        output.push_back(kFalseTerm);
                        return;
                    }
                    if (nf != f) {
                        f = nf;
                        progress = true;
                    }
                }
            }
        }

        // 2b. Detect opposite-polynomial inequality bounds:
        //     `nc + c1 >= 0` /\ `-nc + c2 >= 0` => UNSAT if `c1 + c2 < 0`, `nc + c1 = 0` if `c1 + c2 == 0`.
        //     `nc + c2 >= 0` /\ `nc + c < 0`    => UNSAT if `c2 <= c`.
        auto split_nc_const = [](const CanonicalPoly& p, CanonicalPoly& out_nc, BigInt& out_c) {
            out_nc = p;
            if (!out_nc.terms.empty() && out_nc.terms.back().vars.empty()) {
                out_c = out_nc.terms.back().coeff;
                out_nc.terms.pop_back();
            } else {
                out_c = BigInt::zero();
            }
        };
        struct GeBound {
            BigInt c;
            size_t idx;
        };
        std::unordered_map<CanonicalPoly, GeBound, CPolyHash> ge0_map;
        for (size_t i = 0; i < work.size(); ++i) {
            const TermId f = work[i];
            if (f == kTrueTerm || f == kFalseTerm) continue;
            if (is_pos_term(f) && terms_.kind(f) == TermKind::POLY_GE0) {
                const CanonicalPoly& p = terms_.node(f).poly;
                CanonicalPoly nc;
                BigInt c;
                split_nc_const(p, nc, c);
                if (nc.terms.empty()) continue;
                CanonicalPoly neg_nc = nc;
                neg_nc.negate_inplace();
                auto it = ge0_map.find(neg_nc);
                if (it != ge0_map.end() && work[it->second.idx] != kTrueTerm) {
                    BigInt sum = c + it->second.c;
                    if (sum.is_negative() && poly_all_int(nc)) {
                        output.push_back(kFalseTerm);
                        return;
                    }
                    if (sum.is_zero()) {
                        TermId eq = terms_.mk_poly_eq0(p);
                        work[it->second.idx] = kTrueTerm;
                        work[i] = eq;
                        ge0_map.erase(it);
                        if (eq == kFalseTerm) {
                            output.push_back(kFalseTerm);
                            return;
                        }
                        progress = true;
                        continue;
                    }
                }
                auto cur_it = ge0_map.find(nc);
                if (cur_it == ge0_map.end()) {
                    ge0_map.emplace(std::move(nc), GeBound{c, i});
                } else if (c < cur_it->second.c) {
                    cur_it->second = GeBound{c, i};
                }
            }
        }
        if (!ge0_map.empty()) {
            for (TermId f : work) {
                if (f == kTrueTerm || f == kFalseTerm) continue;
                if (is_neg_term(f) && terms_.kind(unsigned_term(f)) == TermKind::POLY_GE0) {
                    const CanonicalPoly& p = terms_.node(unsigned_term(f)).poly;
                    CanonicalPoly nc;
                    BigInt c;
                    split_nc_const(p, nc, c);
                    if (nc.terms.empty()) continue;
                    if (auto it = ge0_map.find(nc); it != ge0_map.end()) {
                        if (it->second.c <= c) {
                            output.push_back(kFalseTerm);
                            return;
                        }
                    }
                }
            }
        }

        // 3. For small/medium assertion batches, collect variable occurrence counts & max degrees
        //    to safely permit sparse linear-in-v nonlinear-RHS substitutions without blowup.
        std::unordered_map<TermId, uint32_t> var_occ;
        std::unordered_map<TermId, uint32_t> var_max_deg;
        const bool track_stats = (work.size() <= 256);
        if (track_stats) {
            std::unordered_set<TermId> seen_in_f;
            std::vector<TermId> stk;
            for (TermId f : work) {
                if (f == kTrueTerm || f == kFalseTerm) continue;
                seen_in_f.clear();
                stk.clear();
                stk.push_back(unsigned_term(f));
                std::unordered_set<TermId> visited_nodes;
                while (!stk.empty()) {
                    TermId cur = stk.back();
                    stk.pop_back();
                    if (!visited_nodes.insert(cur).second) continue;
                    const TermNode& n = terms_.node(cur);
                    if (n.kind == TermKind::POLY_EQ0 || n.kind == TermKind::POLY_GE0 ||
                        n.kind == TermKind::ROOT_ATOM) {
                        for (const auto& m : n.poly.terms) {
                            for (const auto& [v, e] : m.vars) {
                                seen_in_f.insert(v);
                                uint32_t& md = var_max_deg[v];
                                if (e > md) md = e;
                                if (terms_.kind(v) == TermKind::ARITH_ITE) {
                                    stk.push_back(unsigned_term(v));
                                }
                            }
                        }
                    } else if (n.kind == TermKind::OR || n.kind == TermKind::XOR ||
                               n.kind == TermKind::BOOL_EQ || n.kind == TermKind::BOOL_ITE) {
                        for (TermId c : n.children) stk.push_back(unsigned_term(c));
                    } else if (n.kind == TermKind::ARITH_ITE) {
                        stk.push_back(unsigned_term(n.children[0]));
                        for (const auto& m : n.ite_then.num.terms) {
                            for (const auto& [v, e] : m.vars) {
                                seen_in_f.insert(v);
                                uint32_t& md = var_max_deg[v];
                                if (e > md) md = e;
                            }
                        }
                        for (const auto& m : n.ite_else.num.terms) {
                            for (const auto& [v, e] : m.vars) {
                                seen_in_f.insert(v);
                                uint32_t& md = var_max_deg[v];
                                if (e > md) md = e;
                            }
                        }
                    }
                }
                for (TermId v : seen_in_f) ++var_occ[v];
            }
        }

        // 4. Extract substitutions across all candidate equalities in this round,
        //    then rewrite the entire worklist once with a shared memo table.
        bool round_extracted = false;
        for (size_t i = 0; i < work.size(); ++i) {
            if (work[i] == kTrueTerm) continue;
            if (work[i] == kFalseTerm) {
                output.push_back(kFalseTerm);
                return;
            }
            const TermKind tk = terms_.kind(unsigned_term(work[i]));
            if (tk != TermKind::BOOL_EQ &&
                !(allow_arith_elim && is_pos_term(work[i]) && tk == TermKind::POLY_EQ0)) {
                continue;
            }
            if (round_extracted) {
                work[i] = apply(work[i]);
                if (work[i] == kTrueTerm) continue;
                if (work[i] == kFalseTerm) {
                    output.push_back(kFalseTerm);
                    return;
                }
            }
            if (try_extract_substitution(work[i], var_db, 1u,
                                         track_stats ? &var_occ : nullptr,
                                         track_stats ? &var_max_deg : nullptr,
                                         uf_locked_vars.empty() ? nullptr : &uf_locked_vars)) {
                work[i] = kTrueTerm;
                round_extracted = true;
                progress = true;
            }
        }

        if (round_extracted) {
            std::unordered_map<TermId, TermId> round_memo;
            std::vector<TermId> next_work;
            next_work.reserve(work.size());
            for (TermId f : work) {
                if (f == kTrueTerm) continue;
                TermId nf = apply_with_memo(f, round_memo);
                if (nf == kFalseTerm) {
                    output.push_back(kFalseTerm);
                    return;
                }
                if (nf != kTrueTerm) {
                    flatten_and(nf, next_work);
                }
            }
            work = std::move(next_work);
        }
    }

    // Linear equality RREF inference: run Gaussian elimination over top-level linear
    // equalities (without substituting dense rows into nonlinear constraints) to expose
    // implied sparse linear equalities, variable cancellations, and linear inconsistencies.
    {
        std::vector<CanonicalPoly> lin_eqs;
        std::unordered_set<TermId> nonneg_vars;
        for (TermId f : work) {
            if (f == kTrueTerm || f == kFalseTerm) continue;
            if (is_pos_term(f) && terms_.kind(f) == TermKind::POLY_EQ0) {
                const CanonicalPoly& p = terms_.node(f).poly;
                if (p.total_degree() == 1) {
                    lin_eqs.push_back(p);
                }
            } else if (is_pos_term(f) && terms_.kind(f) == TermKind::POLY_GE0) {
                const CanonicalPoly& p = terms_.node(f).poly;
                if (p.terms.size() == 1 && p.terms[0].vars.size() == 1 &&
                    p.terms[0].vars[0].second == 1 && !p.terms[0].coeff.is_negative()) {
                    nonneg_vars.insert(p.terms[0].vars[0].first);
                }
            }
        }

        if (lin_eqs.size() >= 2 && lin_eqs.size() <= 64) {
            std::vector<TermId> cols;
            std::unordered_set<TermId> col_set;
            for (const auto& p : lin_eqs) {
                for (const auto& m : p.terms) {
                    if (!m.vars.empty() && col_set.insert(m.vars[0].first).second) {
                        cols.push_back(m.vars[0].first);
                    }
                }
            }
            if (!cols.empty() && cols.size() <= 64) {
                // Pivot variables without non-negativity bounds first so sums of non-negative
                // variables surface cleanly in the bottom RREF rows.
                std::sort(cols.begin(), cols.end(), [&](TermId a, TermId b) {
                    const bool na = nonneg_vars.count(a) > 0;
                    const bool nb = nonneg_vars.count(b) > 0;
                    if (na != nb) return !na;
                    return a < b;
                });
                std::unordered_map<TermId, size_t> col_idx;
                for (size_t i = 0; i < cols.size(); ++i) col_idx[cols[i]] = i;

                const size_t nrows = lin_eqs.size();
                const size_t ncols = cols.size();
                std::vector<std::vector<Rational>> mat(nrows, std::vector<Rational>(ncols + 1, Rational::zero()));
                for (size_t r = 0; r < nrows; ++r) {
                    for (const auto& m : lin_eqs[r].terms) {
                        if (m.vars.empty()) {
                            mat[r][ncols] = mat[r][ncols] + Rational::value_of(m.coeff);
                        } else {
                            size_t ci = col_idx[m.vars[0].first];
                            mat[r][ci] = mat[r][ci] + Rational::value_of(m.coeff);
                        }
                    }
                }

                size_t piv_row = 0;
                for (size_t c = 0; c < ncols && piv_row < nrows; ++c) {
                    size_t sel = nrows;
                    for (size_t r = piv_row; r < nrows; ++r) {
                        if (!mat[r][c].is_zero()) { sel = r; break; }
                    }
                    if (sel == nrows) continue;
                    std::swap(mat[piv_row], mat[sel]);
                    Rational inv = mat[piv_row][c].inverse();
                    for (size_t j = c; j <= ncols; ++j) mat[piv_row][j] = mat[piv_row][j] * inv;
                    for (size_t r = 0; r < nrows; ++r) {
                        if (r == piv_row || mat[r][c].is_zero()) continue;
                        Rational f = mat[r][c];
                        for (size_t j = c; j <= ncols; ++j) {
                            mat[r][j] = mat[r][j] - f * mat[piv_row][j];
                        }
                    }
                    ++piv_row;
                }

                for (size_t r = 0; r < nrows; ++r) {
                    BigInt lcm_den(1);
                    size_t nz_vars = 0;
                    for (size_t c = 0; c <= ncols; ++c) {
                        if (!mat[r][c].is_zero()) {
                            lcm_den = BigInt::lcm(lcm_den, mat[r][c].denominator());
                            if (c < ncols) ++nz_vars;
                        }
                    }
                    if (nz_vars == 0) {
                        if (!mat[r][ncols].is_zero()) {
                            output.push_back(kFalseTerm);
                            return;
                        }
                        continue;
                    }
                    if (nz_vars > 8) continue;
                    CanonicalPoly cp;
                    for (size_t c = 0; c < ncols; ++c) {
                        if (mat[r][c].is_zero()) continue;
                        BigInt coeff = (mat[r][c] * Rational::value_of(lcm_den)).numerator();
                        cp.terms.push_back(Monomial{std::move(coeff), {{cols[c], 1u}}});
                    }
                    if (!mat[r][ncols].is_zero()) {
                        BigInt coeff = (mat[r][ncols] * Rational::value_of(lcm_den)).numerator();
                        cp.terms.push_back(Monomial{std::move(coeff), {}});
                    }
                    TermId eq = terms_.mk_poly_eq0(std::move(cp));
                    if (eq == kFalseTerm) {
                        output.push_back(kFalseTerm);
                        return;
                    }
                    if (eq != kTrueTerm) {
                        work.push_back(eq);
                    }
                }
            }
        }
    }

    for (TermId f : work) {
        if (f == kTrueTerm) continue;
        flatten_and(f, output);
    }
}

void Preprocessor::reconstruct_model(const GetValFn& get_val, const SetValFn& set_val) const {
    struct ModelEvaluator {
        const McsatTermTable& terms;
        const GetValFn& get_val;
        std::unordered_map<TermId, bool> bool_memo;
        std::unordered_map<TermId, McsatValue> ite_memo;

        McsatValue eval_arith_var(TermId v) {
            McsatValue mv;
            if (get_val(v, mv) && mv.is_lp()) {
                return mv;
            }
            if (terms.kind(v) == TermKind::ARITH_ITE) {
                auto it = ite_memo.find(v);
                if (it != ite_memo.end()) return it->second;
                const TermNode& n = terms.node(v);
                const bool cond = eval_bool(n.children[0]);
                const RationalPoly& branch = cond ? n.ite_then : n.ite_else;
                lp_value_t bv;
                lp_value_construct_zero(&bv);
                eval_rpoly(branch, bv);
                McsatValue res = McsatValue::from_lp(bv);
                lp_value_destruct(&bv);
                ite_memo.emplace(v, res);
                return res;
            }
            return McsatValue::from_int(0);
        }

        void eval_cpoly(const CanonicalPoly& p, lp_value_t& out) {
            lp_value_t term_v, vpow, tmp;
            lp_value_assign_zero(&out);
            lp_value_construct_none(&term_v);
            lp_value_construct_none(&vpow);
            lp_value_construct_none(&tmp);
            for (const auto& m : p.terms) {
                lp_value_assign_raw(&term_v, LP_VALUE_INTEGER, m.coeff.raw());
                for (const auto& [v, exp] : m.vars) {
                    McsatValue mv = eval_arith_var(v);
                    lp_value_pow(&vpow, &mv.lp_value(), exp);
                    normalize_lp_value(vpow);
                    lp_value_mul(&tmp, &term_v, &vpow);
                    normalize_lp_value(tmp);
                    lp_value_swap(&term_v, &tmp);
                }
                lp_value_add(&tmp, &out, &term_v);
                normalize_lp_value(tmp);
                lp_value_swap(&out, &tmp);
            }
            lp_value_destruct(&tmp);
            lp_value_destruct(&vpow);
            lp_value_destruct(&term_v);
        }

        void eval_rpoly(const RationalPoly& rp, lp_value_t& out) {
            eval_cpoly(rp.num, out);
            if (!rp.den.is_one()) {
                lp_value_t den_v, tmp;
                lp_value_construct(&den_v, LP_VALUE_INTEGER, rp.den.raw());
                lp_value_construct_none(&tmp);
                lp_value_div(&tmp, &out, &den_v);
                normalize_lp_value(tmp);
                lp_value_swap(&out, &tmp);
                lp_value_destruct(&tmp);
                lp_value_destruct(&den_v);
            }
        }

        bool eval_bool(TermId root) {
            if (root == kTrueTerm) return true;
            if (root == kFalseTerm) return false;
            struct Frame {
                TermId pos;
                bool expanded;
            };
            std::vector<Frame> stk;
            stk.push_back(Frame{unsigned_term(root), false});

            auto get_b = [&](TermId t) -> bool {
                if (t == kTrueTerm) return true;
                if (t == kFalseTerm) return false;
                bool v = bool_memo.at(unsigned_term(t));
                return is_neg_term(t) ? !v : v;
            };

            while (!stk.empty()) {
                Frame f = stk.back();
                stk.pop_back();
                const TermId pos = f.pos;
                if (bool_memo.find(pos) != bool_memo.end()) continue;

                if (!f.expanded) {
                    McsatValue mv;
                    if (get_val(pos, mv) && mv.is_bool()) {
                        bool_memo.emplace(pos, mv.bool_value());
                        continue;
                    }
                    const TermKind k = terms.kind(pos);
                    if (k == TermKind::BOOL_CONST) {
                        bool_memo.emplace(pos, true);
                        continue;
                    }
                    if (k == TermKind::POLY_EQ0 || k == TermKind::POLY_GE0) {
                        lp_value_t pv;
                        lp_value_construct_zero(&pv);
                        eval_cpoly(terms.node(pos).poly, pv);
                        const int s = lp_value_sgn(&pv);
                        lp_value_destruct(&pv);
                        bool_memo.emplace(pos, (k == TermKind::POLY_EQ0) ? (s == 0) : (s >= 0));
                        continue;
                    }
                    if (k == TermKind::OR || k == TermKind::BOOL_EQ || k == TermKind::BOOL_ITE) {
                        stk.push_back(Frame{pos, true});
                        const auto& ch = terms.node(pos).children;
                        for (size_t i = ch.size(); i-- > 0;) {
                            TermId cp = unsigned_term(ch[i]);
                            if (cp != kTrueTerm && bool_memo.find(cp) == bool_memo.end()) {
                                stk.push_back(Frame{cp, false});
                            }
                        }
                        continue;
                    }
                    bool_memo.emplace(pos, false);
                    continue;
                }

                bool r = false;
                const TermKind k = terms.kind(pos);
                if (k == TermKind::OR) {
                    for (TermId c : terms.node(pos).children) {
                        if (get_b(c)) { r = true; break; }
                    }
                } else if (k == TermKind::BOOL_EQ) {
                    const auto& ch = terms.node(pos).children;
                    r = (get_b(ch[0]) == get_b(ch[1]));
                } else if (k == TermKind::BOOL_ITE) {
                    const auto& ch = terms.node(pos).children;
                    r = get_b(ch[0]) ? get_b(ch[1]) : get_b(ch[2]);
                }
                bool_memo.emplace(pos, r);
            }
            return get_b(root);
        }
    };

    for (auto it = elim_order_.rbegin(); it != elim_order_.rend(); ++it) {
        const ElimEntry& e = *it;
        ModelEvaluator ev{terms_, get_val, {}, {}};
        if (e.is_bool) {
            auto sit = bool_subst_.find(e.var);
            if (sit != bool_subst_.end()) {
                bool v = ev.eval_bool(sit->second);
                set_val(e.var, McsatValue::from_bool(v));
            }
        } else {
            auto sit = arith_subst_.find(e.var);
            if (sit == arith_subst_.end()) continue;
            lp_value_t acc;
            lp_value_construct_zero(&acc);
            ev.eval_rpoly(sit->second, acc);
            set_val(e.var, McsatValue::from_lp(acc));
            lp_value_destruct(&acc);
        }
    }
}

} // namespace helix::mcsat
