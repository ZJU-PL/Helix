#include "theory/bv/aig.hpp"

#include <algorithm>
#include <cassert>
#include <utility>

namespace helix::bv {

AigLit AigMgr::mk_var() {
    nodes_.push_back({AIG_NULL, AIG_NULL});
    parents_.push_back(0);
    return static_cast<AigLit>(nodes_.size() + 1);
}

void AigMgr::rehash_unique_table(size_t new_cap) {
    std::vector<AigLit> nb(new_cap, 0);
    const size_t mask = new_cap - 1;
    for (AigLit id : unique_buckets_) {
        if (id == 0) continue;
        const Node& nd = nodes_[static_cast<size_t>(id - 2)];
        size_t pos = hash_pair(nd.left, nd.right) & mask;
        while (nb[pos] != 0) pos = (pos + 1) & mask;
        nb[pos] = id;
    }
    unique_buckets_.swap(nb);
}

AigLit AigMgr::mk_and(AigLit a, AigLit b) {
    assert(a != AIG_NULL && b != AIG_NULL);
    if (a == AIG_FALSE || b == AIG_FALSE) return AIG_FALSE;
    if (a == AIG_TRUE) return b;
    if (b == AIG_TRUE) return a;
    if (a == b) return a;
    if (a == aig_not(b)) return AIG_FALSE;

    // 2-level local structural rewriting (Brummayer-Biere rules).
    // Preserves canonical shapes created by mk_xor (~(a&b) & ~(~a&~b)) and
    // mk_ite (~(c&~t) & ~(~c&~e)) so match_xor / match_ite stay intact.
    if (!aig_is_neg(a)) {
        const Node& na = node(a);
        if (!na.is_input()) {
            if (b == na.left || b == na.right) return a;
            if (b == aig_not(na.left) || b == aig_not(na.right)) return AIG_FALSE;
        }
    } else {
        const Node& na = node(a);
        if (!na.is_input()) {
            // ~(~b & x) & b -> b; ~(b & x) & b -> b & ~x
            if (b == aig_not(na.left) || b == aig_not(na.right)) return b;
            if (b == na.left) return mk_and(b, aig_not(na.right));
            if (b == na.right) return mk_and(b, aig_not(na.left));
        }
    }
    if (!aig_is_neg(b)) {
        const Node& nb = node(b);
        if (!nb.is_input()) {
            if (a == nb.left || a == nb.right) return b;
            if (a == aig_not(nb.left) || a == aig_not(nb.right)) return AIG_FALSE;
        }
    } else {
        const Node& nb = node(b);
        if (!nb.is_input()) {
            if (a == aig_not(nb.left) || a == aig_not(nb.right)) return a;
            if (a == nb.left) return mk_and(a, aig_not(nb.right));
            if (a == nb.right) return mk_and(a, aig_not(nb.left));
        }
    }
    if (!aig_is_neg(a) && !aig_is_neg(b)) {
        const Node& na = node(a);
        const Node& nb = node(b);
        if (!na.is_input() && !nb.is_input()) {
            if (na.left == aig_not(nb.left) || na.left == aig_not(nb.right) ||
                na.right == aig_not(nb.left) || na.right == aig_not(nb.right)) {
                return AIG_FALSE;
            }
            if (na.left == nb.left || na.right == nb.left) return mk_and(a, nb.right);
            if (na.left == nb.right || na.right == nb.right) return mk_and(a, nb.left);
        }
    } else if (!aig_is_neg(a) && aig_is_neg(b)) {
        const Node& na = node(a);
        const Node& nb = node(b);
        if (!na.is_input() && !nb.is_input()) {
            if (na.left == aig_not(nb.left) || na.left == aig_not(nb.right) ||
                na.right == aig_not(nb.left) || na.right == aig_not(nb.right)) {
                return a;
            }
            if (na.left == nb.left || na.right == nb.left) return mk_and(a, aig_not(nb.right));
            if (na.left == nb.right || na.right == nb.right) return mk_and(a, aig_not(nb.left));
        }
    } else if (aig_is_neg(a) && !aig_is_neg(b)) {
        const Node& na = node(a);
        const Node& nb = node(b);
        if (!na.is_input() && !nb.is_input()) {
            if (nb.left == aig_not(na.left) || nb.left == aig_not(na.right) ||
                nb.right == aig_not(na.left) || nb.right == aig_not(na.right)) {
                return b;
            }
            if (nb.left == na.left || nb.right == na.left) return mk_and(b, aig_not(na.right));
            if (nb.left == na.right || nb.right == na.right) return mk_and(b, aig_not(na.left));
        }
    } else {
        const Node& na = node(a);
        const Node& nb = node(b);
        if (!na.is_input() && !nb.is_input()) {
            // ~(x & y) & ~(x & ~y) -> ~x (disjoint from xor/ite patterns)
            if ((na.left == nb.left && na.right == aig_not(nb.right)) ||
                (na.left == nb.right && na.right == aig_not(nb.left))) {
                return aig_not(na.left);
            }
            if ((na.right == nb.left && na.left == aig_not(nb.right)) ||
                (na.right == nb.right && na.left == aig_not(nb.left))) {
                return aig_not(na.right);
            }
        }
    }

    if (a > b) std::swap(a, b);
    if (unique_buckets_.empty()) {
        unique_buckets_.assign(1024, 0);
    } else if ((unique_count_ + 1) * 10 >= unique_buckets_.size() * 6) {
        rehash_unique_table(unique_buckets_.size() * 2);
    }
    const size_t mask = unique_buckets_.size() - 1;
    size_t pos = hash_pair(a, b) & mask;
    while (true) {
        AigLit cur = unique_buckets_[pos];
        if (cur == 0) break;
        const Node& nd = nodes_[static_cast<size_t>(cur - 2)];
        if (nd.left == a && nd.right == b) return cur;
        pos = (pos + 1) & mask;
    }
    nodes_.push_back({a, b});
    parents_.push_back(0);
    if (!aig_is_const(a)) {
        uint8_t& pc = parents_[static_cast<size_t>(aig_var(a) - 2)];
        if (pc < 2) ++pc;
    }
    if (!aig_is_const(b)) {
        uint8_t& pc = parents_[static_cast<size_t>(aig_var(b) - 2)];
        if (pc < 2) ++pc;
    }
    AigLit id = static_cast<AigLit>(nodes_.size() + 1);
    unique_buckets_[pos] = id;
    ++unique_count_;
    return id;
}

AigLit AigMgr::mk_xor(AigLit a, AigLit b) {
    if (a == AIG_FALSE) return b;
    if (b == AIG_FALSE) return a;
    if (a == AIG_TRUE) return aig_not(b);
    if (b == AIG_TRUE) return aig_not(a);
    if (a == b) return AIG_FALSE;
    if (a == aig_not(b)) return AIG_TRUE;
    // Canonical form matching AigCnfEncoder::match_xor:
    //   xor(a, b) = ~(and(a, b)) & ~(and(~a, ~b))
    return mk_and(aig_not(mk_and(a, b)), aig_not(mk_and(aig_not(a), aig_not(b))));
}

AigLit AigMgr::mk_ite(AigLit c, AigLit t, AigLit e) {
    if (c == AIG_TRUE) return t;
    if (c == AIG_FALSE) return e;
    if (t == e) return t;
    if (t == AIG_TRUE) return mk_or(c, e);
    if (t == AIG_FALSE) return mk_and(aig_not(c), e);
    if (e == AIG_TRUE) return mk_or(aig_not(c), t);
    if (e == AIG_FALSE) return mk_and(c, t);
    if (c == t) return mk_or(c, e);
    if (c == aig_not(t)) return mk_and(aig_not(c), e);
    if (c == e) return mk_and(c, t);
    if (c == aig_not(e)) return mk_or(aig_not(c), t);
    // Canonical form matching AigCnfEncoder::match_ite:
    //   ite(c, t, e) = ~(and(c, ~t)) & ~(and(~c, ~e))
    return mk_and(aig_not(mk_and(c, aig_not(t))), aig_not(mk_and(aig_not(c), aig_not(e))));
}

void AigMgr::reset() {
    nodes_.clear();
    parents_.clear();
    unique_buckets_.clear();
    unique_count_ = 0;
}

// ---------------------------------------------------------------------------
// AigCnfEncoder
// ---------------------------------------------------------------------------

AigCnfEncoder::AigCnfEncoder(const AigMgr& mgr, SatSolver& sat)
    : mgr_(mgr), sat_(sat) {}

int32_t AigCnfEncoder::true_sat_lit() {
    if (true_lit_ == 0) {
        true_lit_ = sat_.new_var();
        sat_.add_clause({true_lit_});
    }
    return true_lit_;
}

int32_t AigCnfEncoder::get_or_alloc_sat_var(AigLit pos_id) {
    size_t idx = static_cast<size_t>(pos_id - 2);
    if (idx >= aig_to_sat_.size()) aig_to_sat_.resize(idx + 1, 0);
    if (aig_to_sat_[idx] == 0) {
        aig_to_sat_[idx] = sat_.new_var();
        ++stats_.num_vars;
    }
    return aig_to_sat_[idx];
}

bool AigCnfEncoder::match_xor(AigLit pos_id, AigLit& out_x, AigLit& out_y) const {
    const auto& n = mgr_.node(pos_id);
    if (n.is_input() || !aig_is_neg(n.left) || !aig_is_neg(n.right)) return false;
    if (mgr_.parent_count(n.left) > 1 || mgr_.parent_count(n.right) > 1) return false;
    const auto& l = mgr_.node(n.left);
    const auto& r = mgr_.node(n.right);
    if (l.is_input() || r.is_input()) return false;
    // Pattern: ~(x & y) & ~(~x & ~y)  or  ~(~x & y) & ~(x & ~y)
    if ((l.left == aig_not(r.left) && l.right == aig_not(r.right)) ||
        (l.left == aig_not(r.right) && l.right == aig_not(r.left))) {
        out_x = l.left;
        out_y = l.right;
        return true;
    }
    return false;
}

bool AigCnfEncoder::match_ite(AigLit pos_id, AigLit& out_c, AigLit& out_t, AigLit& out_e) const {
    const auto& n = mgr_.node(pos_id);
    if (n.is_input() || !aig_is_neg(n.left) || !aig_is_neg(n.right)) return false;
    if (mgr_.parent_count(n.left) > 1 || mgr_.parent_count(n.right) > 1) return false;
    const auto& l = mgr_.node(n.left);
    const auto& r = mgr_.node(n.right);
    if (l.is_input() || r.is_input()) return false;
    // Pattern: ~(c & ~t) & ~(~c & ~e)
    auto try_match = [&](AigLit c, AigLit nt, AigLit nc, AigLit ne) -> bool {
        if (c == aig_not(nc)) {
            out_c = c;
            out_t = aig_not(nt);
            out_e = aig_not(ne);
            return true;
        }
        return false;
    };
    return try_match(l.left, l.right, r.left, r.right) ||
           try_match(l.left, l.right, r.right, r.left) ||
           try_match(l.right, l.left, r.left, r.right) ||
           try_match(l.right, l.left, r.right, r.left);
}

bool AigCnfEncoder::match_maj(AigLit pos_id, AigLit& out_a, AigLit& out_b, AigLit& out_c) const {
    const auto& n = mgr_.node(pos_id);
    if (n.is_input() || !aig_is_neg(n.left) || !aig_is_neg(n.right)) return false;
    if (mgr_.parent_count(n.left) > 1 || mgr_.parent_count(n.right) > 1) return false;
    // Pattern for pos_id = ~(u & v) & ~(w & ~(~u & ~v)) = ~maj(u, v, w) = maj(~u, ~v, ~w).
    auto try_order = [&](AigLit p_lit, AigLit r_lit) -> bool {
        const auto& p = mgr_.node(p_lit);
        const auto& r = mgr_.node(r_lit);
        if (p.is_input() || r.is_input()) return false;
        auto try_r = [&](AigLit nq_lit, AigLit w_lit) -> bool {
            if (!aig_is_neg(nq_lit) || mgr_.parent_count(nq_lit) > 1) return false;
            const auto& q = mgr_.node(nq_lit);
            if (q.is_input()) return false;
            if ((q.left == aig_not(p.left) && q.right == aig_not(p.right)) ||
                (q.left == aig_not(p.right) && q.right == aig_not(p.left))) {
                out_a = aig_not(p.left);
                out_b = aig_not(p.right);
                out_c = aig_not(w_lit);
                return true;
            }
            return false;
        };
        return try_r(r.left, r.right) || try_r(r.right, r.left);
    };
    return try_order(n.left, n.right) || try_order(n.right, n.left);
}

int32_t AigCnfEncoder::encode(AigLit root) {
    assert(root != AIG_NULL);
    if (root == AIG_TRUE) return true_sat_lit();
    if (root == AIG_FALSE) return -true_sat_lit();

    AigLit root_pos = aig_var(root);
    auto is_encoded = [&](AigLit p) -> bool {
        size_t idx = static_cast<size_t>(p - 2);
        return idx < aig_to_sat_.size() && aig_to_sat_[idx] != 0;
    };

    auto collect_merged_and = [&](AigLit pos_id, std::vector<AigLit>& out) {
        out.clear();
        const auto& root_n = mgr_.node(pos_id);
        std::vector<AigLit> work{root_n.right, root_n.left};
        constexpr size_t kMaxMergedAnd = 32;
        AigLit tx, ty, tc, tt, te;
        while (!work.empty()) {
            AigLit cur = work.back();
            work.pop_back();
            if (cur == AIG_TRUE) continue;
            if (cur == AIG_FALSE) {
                out.assign(1, AIG_FALSE);
                return;
            }
            if (!aig_is_neg(cur) && !is_encoded(cur) && mgr_.parent_count(cur) <= 1 &&
                out.size() + work.size() + 1 < kMaxMergedAnd) {
                const auto& cn = mgr_.node(cur);
                if (!cn.is_input() && !match_xor(cur, tx, ty) && !match_ite(cur, tc, tt, te) &&
                    !match_maj(cur, tc, tt, te)) {
                    work.push_back(cn.right);
                    work.push_back(cn.left);
                    continue;
                }
            }
            out.push_back(cur);
        }
        std::sort(out.begin(), out.end());
        out.erase(std::unique(out.begin(), out.end()), out.end());
        for (size_t i = 0; i + 1 < out.size(); ++i) {
            if (aig_not(out[i]) == out[i + 1]) {
                out.assign(1, AIG_FALSE);
                return;
            }
        }
    };

    if (!is_encoded(root_pos)) {
        struct Frame { AigLit pos; bool post; };
        std::vector<Frame> st;
        std::vector<AigLit> merged_args;
        std::vector<int32_t> merged_cl;
        st.push_back({root_pos, false});
        uint64_t steps = 0;
        while (!st.empty()) {
            if (term_req_ && (++steps & 4095u) == 0 && term_req_->is_termination_requested()) {
                throw BvTimeout{};
            }
            auto [p, post] = st.back();
            st.pop_back();
            if (is_encoded(p)) continue;
            const auto& n = mgr_.node(p);
            if (n.is_input()) {
                get_or_alloc_sat_var(p);
                continue;
            }
            AigLit x, y, c, t, e;
            if (!post) {
                st.push_back({p, true});
                if (match_xor(p, x, y)) {
                    if (!aig_is_const(x) && !is_encoded(aig_var(x))) st.push_back({aig_var(x), false});
                    if (!aig_is_const(y) && !is_encoded(aig_var(y))) st.push_back({aig_var(y), false});
                } else if (match_ite(p, c, t, e)) {
                    if (!aig_is_const(c) && !is_encoded(aig_var(c))) st.push_back({aig_var(c), false});
                    if (!aig_is_const(t) && !is_encoded(aig_var(t))) st.push_back({aig_var(t), false});
                    if (!aig_is_const(e) && !is_encoded(aig_var(e))) st.push_back({aig_var(e), false});
                } else if (match_maj(p, c, t, e)) {
                    if (!aig_is_const(c) && !is_encoded(aig_var(c))) st.push_back({aig_var(c), false});
                    if (!aig_is_const(t) && !is_encoded(aig_var(t))) st.push_back({aig_var(t), false});
                    if (!aig_is_const(e) && !is_encoded(aig_var(e))) st.push_back({aig_var(e), false});
                } else {
                    collect_merged_and(p, merged_args);
                    for (AigLit arg : merged_args) {
                        if (!aig_is_const(arg) && !is_encoded(aig_var(arg))) {
                            st.push_back({aig_var(arg), false});
                        }
                    }
                }
            } else {
                auto lit_of = [&](AigLit a) -> int32_t {
                    if (a == AIG_TRUE) return true_sat_lit();
                    if (a == AIG_FALSE) return -true_sat_lit();
                    int32_t v = aig_to_sat_[static_cast<size_t>(aig_var(a) - 2)];
                    return aig_is_neg(a) ? -v : v;
                };
                int32_t sv = get_or_alloc_sat_var(p);
                if (match_xor(p, x, y)) {
                    int32_t sx = lit_of(x);
                    int32_t sy = lit_of(y);
                    // sv <-> (sx xor sy):
                    sat_.add_clause({-sv, -sx, -sy});
                    sat_.add_clause({-sv, sx, sy});
                    sat_.add_clause({sv, -sx, sy});
                    sat_.add_clause({sv, sx, -sy});
                    ++stats_.num_xors;
                    stats_.num_clauses += 4;
                    stats_.num_lits += 12;
                } else if (match_ite(p, c, t, e)) {
                    int32_t sc = lit_of(c);
                    int32_t st_l = lit_of(t);
                    int32_t se = lit_of(e);
                    // 6-clause propagation-complete Tseitin encoding for sv <-> ite(sc, st_l, se):
                    sat_.add_clause({-sc, -sv, st_l});
                    sat_.add_clause({-sc, sv, -st_l});
                    sat_.add_clause({sc, -sv, se});
                    sat_.add_clause({sc, sv, -se});
                    ++stats_.num_ites;
                    stats_.num_clauses += 4;
                    stats_.num_lits += 12;
                    if (st_l != se && st_l != -se) {
                        sat_.add_clause({st_l, se, -sv});
                        sat_.add_clause({-st_l, -se, sv});
                        stats_.num_clauses += 2;
                        stats_.num_lits += 6;
                    }
                } else if (match_maj(p, c, t, e)) {
                    int32_t sa = lit_of(c);
                    int32_t sb = lit_of(t);
                    int32_t sc = lit_of(e);
                    // sv <-> maj(sa, sb, sc) (6-clause propagation-complete encoding):
                    sat_.add_clause({-sa, -sb, sv});
                    sat_.add_clause({-sa, -sc, sv});
                    sat_.add_clause({-sb, -sc, sv});
                    sat_.add_clause({sa, sb, -sv});
                    sat_.add_clause({sa, sc, -sv});
                    sat_.add_clause({sb, sc, -sv});
                    ++stats_.num_majs;
                    stats_.num_clauses += 6;
                    stats_.num_lits += 18;
                } else {
                    collect_merged_and(p, merged_args);
                    if (merged_args.size() == 1 && merged_args[0] == AIG_FALSE) {
                        sat_.add_clause({-sv});
                        ++stats_.num_clauses;
                        ++stats_.num_lits;
                    } else if (merged_args.empty()) {
                        sat_.add_clause({sv});
                        ++stats_.num_clauses;
                        ++stats_.num_lits;
                    } else {
                        if (merged_args.size() > 2) ++stats_.num_merged;
                        merged_cl.clear();
                        merged_cl.reserve(merged_args.size() + 1);
                        merged_cl.push_back(sv);
                        for (AigLit arg : merged_args) {
                            int32_t sa = lit_of(arg);
                            sat_.add_clause({-sv, sa});
                            merged_cl.push_back(-sa);
                        }
                        sat_.add_clause(merged_cl);
                        stats_.num_clauses += merged_args.size() + 1;
                        stats_.num_lits += 3 * merged_args.size() + 1;
                    }
                }
            }
        }
    }

    int32_t v = aig_to_sat_[static_cast<size_t>(root_pos - 2)];
    return aig_is_neg(root) ? -v : v;
}

void AigCnfEncoder::assert_aig(AigLit a, int32_t guard_sat_lit) {
    if (a == AIG_TRUE) return;
    if (a == AIG_FALSE) {
        if (guard_sat_lit != 0) sat_.add_clause({-guard_sat_lit});
        else sat_.add_clause({});
        return;
    }
    auto is_encoded_pos = [&](AigLit lit) -> bool {
        if (aig_is_const(lit)) return true;
        size_t idx = static_cast<size_t>(aig_var(lit) - 2);
        return idx < aig_to_sat_.size() && aig_to_sat_[idx] != 0;
    };
    // Flatten top-level positive AND trees into individual unit/guarded assertions,
    // and flatten top-level negated ANDs (ORs) directly into clauses without allocating
    // unnecessary Tseitin variables.
    std::vector<AigLit> st{a};
    std::vector<AigLit> or_st;
    std::vector<int32_t> cl;
    while (!st.empty()) {
        AigLit cur = st.back();
        st.pop_back();
        if (cur == AIG_TRUE) continue;
        if (cur == AIG_FALSE) {
            if (guard_sat_lit != 0) sat_.add_clause({-guard_sat_lit});
            else sat_.add_clause({});
            return;
        }
        if (!aig_is_neg(cur) && !is_encoded_pos(cur)) {
            const auto& n = mgr_.node(cur);
            if (!n.is_input()) {
                st.push_back(n.right);
                st.push_back(n.left);
                continue;
            }
        }
        if (aig_is_neg(cur) && !is_encoded_pos(cur)) {
            AigLit pos = aig_var(cur);
            AigLit x, y, c, t, e;
            const auto& n = mgr_.node(pos);
            if (!n.is_input() && !match_xor(pos, x, y) && !match_ite(pos, c, t, e) &&
                !match_maj(pos, c, t, e)) {
                or_st.clear();
                cl.clear();
                if (guard_sat_lit != 0) cl.push_back(-guard_sat_lit);
                or_st.push_back(aig_not(n.right));
                or_st.push_back(aig_not(n.left));
                constexpr size_t kMaxTopOr = 64;
                bool skip_clause = false;
                while (!or_st.empty()) {
                    AigLit ol = or_st.back();
                    or_st.pop_back();
                    if (ol == AIG_TRUE) { skip_clause = true; break; }
                    if (ol == AIG_FALSE) continue;
                    if (aig_is_neg(ol) && !is_encoded_pos(ol) &&
                        cl.size() + or_st.size() < kMaxTopOr) {
                        AigLit op = aig_var(ol);
                        const auto& on = mgr_.node(op);
                        if (!on.is_input() && !match_xor(op, x, y) && !match_ite(op, c, t, e) &&
                            !match_maj(op, c, t, e)) {
                            or_st.push_back(aig_not(on.right));
                            or_st.push_back(aig_not(on.left));
                            continue;
                        }
                    }
                    cl.push_back(encode(ol));
                }
                if (!skip_clause) {
                    sat_.add_clause(cl);
                    ++stats_.num_top_ors;
                    ++stats_.num_clauses;
                    stats_.num_lits += cl.size();
                }
                continue;
            }
        }
        int32_t s = encode(cur);
        if (guard_sat_lit != 0) sat_.add_clause({-guard_sat_lit, s});
        else sat_.add_clause({s});
    }
}

void AigCnfEncoder::assert_or(const std::vector<AigLit>& lits, int32_t guard_sat_lit) {
    std::vector<int32_t> cl;
    cl.reserve(lits.size() + (guard_sat_lit != 0 ? 1 : 0));
    if (guard_sat_lit != 0) cl.push_back(-guard_sat_lit);
    for (AigLit a : lits) {
        if (a == AIG_TRUE) return;
        if (a == AIG_FALSE) continue;
        cl.push_back(encode(a));
    }
    sat_.add_clause(cl);
}

int32_t AigCnfEncoder::value3(AigLit a) const {
    if (a == AIG_TRUE) return 1;
    if (a == AIG_FALSE) return -1;
    size_t idx = static_cast<size_t>(aig_var(a) - 2);
    if (idx >= aig_to_sat_.size() || aig_to_sat_[idx] == 0) return 0;
    int32_t sv = aig_to_sat_[idx];
    int32_t val = sat_.value(sv);
    if (val == 0) return 0;
    bool b = (val > 0);
    return (aig_is_neg(a) ? !b : b) ? 1 : -1;
}

void AigCnfEncoder::clear_model_cache() const {
    ++model_gen_;
    if (model_gen_ >= 0x7fffffffu) {
        model_cache_.clear();
        model_gen_ = 1;
    }
}

bool AigCnfEncoder::value(AigLit a) const {
    if (a == AIG_TRUE) return true;
    if (a == AIG_FALSE) return false;
    const AigLit root_pos = aig_var(a);
    const size_t root_idx = static_cast<size_t>(root_pos - 2);
    const uint32_t gen = model_gen_;
    if (root_idx < model_cache_.size() && (model_cache_[root_idx] >> 1) == gen) {
        bool b = (model_cache_[root_idx] & 1u) != 0;
        return aig_is_neg(a) ? !b : b;
    }
    // O(1) fast path: encoded AIG gates have permanent Tseitin bi-implications in SAT,
    // so a non-zero SAT model value directly determines the gate value without walking the AIG.
    if (root_idx < aig_to_sat_.size() && aig_to_sat_[root_idx] != 0) {
        int32_t sv_val = sat_.value(aig_to_sat_[root_idx]);
        if (sv_val != 0) {
            bool b = (sv_val > 0);
            if (root_idx >= model_cache_.size()) {
                model_cache_.resize(mgr_.num_nodes(), 0);
            }
            model_cache_[root_idx] = (gen << 1) | (b ? 1u : 0u);
            return aig_is_neg(a) ? !b : b;
        }
    }
    if (root_idx >= model_cache_.size()) {
        model_cache_.resize(mgr_.num_nodes(), 0);
    }
    if ((model_cache_[root_idx] >> 1) != gen) {
        std::vector<std::pair<AigLit, bool>> st;
        st.emplace_back(root_pos, false);
        while (!st.empty()) {
            auto [p, post] = st.back();
            st.pop_back();
            size_t idx = static_cast<size_t>(p - 2);
            if (idx >= model_cache_.size()) model_cache_.resize(mgr_.num_nodes(), 0);
            if ((model_cache_[idx] >> 1) == gen) continue;
            if (idx < aig_to_sat_.size() && aig_to_sat_[idx] != 0) {
                int32_t sv_val = sat_.value(aig_to_sat_[idx]);
                if (sv_val != 0) {
                    model_cache_[idx] = (gen << 1) | (sv_val > 0 ? 1u : 0u);
                    continue;
                }
            }
            const auto& n = mgr_.node(p);
            if (n.is_input()) {
                bool b = false;
                if (idx < aig_to_sat_.size() && aig_to_sat_[idx] != 0) {
                    b = (sat_.value(aig_to_sat_[idx]) > 0);
                }
                model_cache_[idx] = (gen << 1) | (b ? 1u : 0u);
                continue;
            }
            if (!post) {
                st.emplace_back(p, true);
                if (!aig_is_const(n.left)) {
                    size_t li = static_cast<size_t>(aig_var(n.left) - 2);
                    if (li >= model_cache_.size() || (model_cache_[li] >> 1) != gen) {
                        st.emplace_back(aig_var(n.left), false);
                    }
                }
                if (!aig_is_const(n.right)) {
                    size_t ri = static_cast<size_t>(aig_var(n.right) - 2);
                    if (ri >= model_cache_.size() || (model_cache_[ri] >> 1) != gen) {
                        st.emplace_back(aig_var(n.right), false);
                    }
                }
            } else {
                auto lit_val = [&](AigLit x) -> bool {
                    if (x == AIG_TRUE) return true;
                    if (x == AIG_FALSE) return false;
                    uint32_t entry = model_cache_[static_cast<size_t>(aig_var(x) - 2)];
                    bool b = (entry & 1u) != 0;
                    return aig_is_neg(x) ? !b : b;
                };
                bool res = lit_val(n.left) && lit_val(n.right);
                model_cache_[idx] = (gen << 1) | (res ? 1u : 0u);
            }
        }
    }
    bool b = (model_cache_[root_idx] & 1u) != 0;
    return aig_is_neg(a) ? !b : b;
}

void AigCnfEncoder::reset() {
    aig_to_sat_.clear();
    model_cache_.clear();
    model_gen_ = 1;
    true_lit_ = 0;
    stats_ = {};
}

} // namespace helix::bv
