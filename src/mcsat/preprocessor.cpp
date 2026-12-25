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

bool Preprocessor::try_extract_substitution(TermId f, const VariableDB& var_db,
                                            uint32_t max_rhs_deg) {
    if (is_neg_term(f)) {
        // Check !(a <=> b) where a or b is an unused BOOL_VAR => a -> !b
        if (terms_.kind(f) == TermKind::BOOL_EQ) {
            const auto& ch = terms_.node(f).children;
            for (int side = 0; side < 2; ++side) {
                TermId lhs = ch[side];
                TermId rhs = negate_term(ch[1 - side]);
                if (terms_.kind(lhs) == TermKind::BOOL_VAR &&
                    !var_db.has_var(lhs) &&
                    bool_subst_.count(lhs) == 0 &&
                    !bool_mentions(rhs, lhs)) {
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
                !var_db.has_var(lhs) &&
                bool_subst_.count(lhs) == 0 &&
                !bool_mentions(rhs, lhs)) {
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
        if (var_db.has_var(v) || arith_subst_.count(v) > 0) continue;

        const BigInt& a = p.terms[idx].coeff;
        assert(!a.is_zero());

        CanonicalPoly rest;
        rest.terms.reserve(p.terms.size() - 1);
        for (size_t i = 0; i < p.terms.size(); ++i) {
            if (i != idx) rest.terms.push_back(p.terms[i]);
        }
        rest.negate_inplace(); // a * v = rest

        // Only eliminate sparse linear (degree <= 1, <= 2 RHS terms) definitions to avoid
        // fill-in / degree blowup in CAD projection.
        if (!rest.is_constant()) {
            const uint32_t deg = rest.total_degree();
            if (deg > max_rhs_deg || deg > 1) continue;
            if (rest.terms.size() > 2) continue;
        }
        bool has_ite = false;
        for (const auto& m : rest.terms) {
            for (const auto& [rv, _] : m.vars) {
                if (terms_.kind(rv) == TermKind::ARITH_ITE) { has_ite = true; break; }
            }
            if (has_ite) break;
        }
        if (has_ite) continue;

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
        if (rpoly_mentions(rhs, v)) continue;

        arith_subst_.emplace(v, std::move(rhs));
        elim_order_.push_back(ElimEntry{v, false});
        return true;
    }

    return false;
}

void Preprocessor::preprocess_batch(const std::vector<TermId>& input,
                                    const VariableDB& var_db,
                                    std::vector<TermId>& output) {
    std::vector<TermId> work;
    work.reserve(input.size());
    for (TermId f : input) {
        flatten_and(f, work);
    }

    // Apply existing substitutions first.
    for (TermId& f : work) {
        f = apply(f);
        if (f == kFalseTerm) {
            output.push_back(kFalseTerm);
            return;
        }
    }

    // Re-flatten in case substitutions exposed new conjunctions.
    std::vector<TermId> flat;
    for (TermId f : work) flatten_and(f, flat);
    work = std::move(flat);

    // Iteratively merge complementary inequalities (p >= 0 /\ -p >= 0 => p = 0)
    // and extract definitional substitutions.
    struct CPolyHash {
        size_t operator()(const CanonicalPoly& cp) const noexcept { return cp.hash(); }
    };
    bool progress = true;
    int rounds = 0;
    while (progress && rounds < 32) {
        progress = false;
        ++rounds;

        // Detect complementary p >= 0 and -p >= 0 pairs and collapse to p = 0.
        std::unordered_map<CanonicalPoly, size_t, CPolyHash> ge0_map;
        for (size_t i = 0; i < work.size(); ++i) {
            const TermId f = work[i];
            if (f == kTrueTerm || f == kFalseTerm) continue;
            if (is_pos_term(f) && terms_.kind(f) == TermKind::POLY_GE0) {
                const CanonicalPoly& p = terms_.node(f).poly;
                CanonicalPoly neg_p = p;
                neg_p.negate_inplace();
                auto it = ge0_map.find(neg_p);
                if (it != ge0_map.end() && work[it->second] != kTrueTerm) {
                    TermId eq = terms_.mk_poly_eq0(p);
                    work[it->second] = kTrueTerm;
                    work[i] = eq;
                    ge0_map.erase(it);
                    if (eq == kFalseTerm) {
                        output.push_back(kFalseTerm);
                        return;
                    }
                    progress = true;
                } else {
                    ge0_map.emplace(p, i);
                }
            }
        }

        for (size_t i = 0; i < work.size(); ++i) {
            if (work[i] == kTrueTerm) continue;
            if (work[i] == kFalseTerm) {
                output.push_back(kFalseTerm);
                return;
            }
            if (try_extract_substitution(work[i], var_db, 1u)) {
                work[i] = kTrueTerm;
                progress = true;
                for (size_t j = 0; j < work.size(); ++j) {
                    if (work[j] == kTrueTerm) continue;
                    work[j] = apply(work[j]);
                    if (work[j] == kFalseTerm) {
                        output.push_back(kFalseTerm);
                        return;
                    }
                }
            }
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
