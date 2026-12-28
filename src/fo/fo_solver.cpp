#include "fo/fo_solver.hpp"

#include "fo/fo_clausifier.hpp"

#include <algorithm>
#include <array>
#include <chrono>
#include <memory>
#include <queue>
#include <unordered_map>
#include <unordered_set>

namespace helix::fo {

namespace {

constexpr uint32_t kWildArgSig = 0xFFFFFFFFu;

// 3-slot inline term fingerprint: top symbols of arg0, arg1, and arg0.arg0!
// Catches curried higher-order encodings `app(app(op, X), Y)` in 3 CPU instructions
// before any `shift_vars()` arena allocation or `fo_unify()` call.
struct TermSig {
    uint32_t a0 = kWildArgSig;
    uint32_t a1 = kWildArgSig;
    uint32_t a00 = kWildArgSig;
};

inline TermSig compute_term_sig(const FoTermArena& arena, FoTermId t) noexcept {
    TermSig sig;
    if (is_var(t)) return sig;
    const auto& n = arena.node(t);
    if (n.arity >= 1) {
        FoTermId arg0 = arena.arg_at(n.args_offset, 0);
        if (!is_var(arg0)) {
            sig.a0 = arena.sym_of(arg0);
            const auto& n0 = arena.node(arg0);
            if (n0.arity >= 1) {
                FoTermId arg00 = arena.arg_at(n0.args_offset, 0);
                if (!is_var(arg00)) sig.a00 = arena.sym_of(arg00);
            }
        }
    }
    if (n.arity >= 2) {
        FoTermId arg1 = arena.arg_at(n.args_offset, 1);
        if (!is_var(arg1)) sig.a1 = arena.sym_of(arg1);
    }
    return sig;
}

inline bool sig_compatible(const TermSig& x, const TermSig& y) noexcept {
    if (x.a0 != kWildArgSig && y.a0 != kWildArgSig && x.a0 != y.a0) return false;
    if (x.a1 != kWildArgSig && y.a1 != kWildArgSig && x.a1 != y.a1) return false;
    if (x.a00 != kWildArgSig && y.a00 != kWildArgSig && x.a00 != y.a00) return false;
    return true;
}

// Compact Discrimination Tree supporting BOTH generalization queries (Demodulation)
// AND full unification queries (Superposition & Binary Resolution) with dead-entry compaction!
// Uses tiny flat child vectors instead of per-node hash maps for low memory and cache locality.
template <typename EntryT>
class FoDiscTree {
public:
    static constexpr uint32_t kWildToken = 0xFFFFFFFFu;

    FoDiscTree() { nodes_.emplace_back(); }

    void insert(const FoTermArena& arena, FoTermId key_term, EntryT entry) {
        scratch_ins_.clear();
        serialize_preorder(arena, key_term, scratch_ins_);
        uint32_t cur = 0;
        for (const auto& [tok, ar] : scratch_ins_) {
            uint32_t next_id = find_child(cur, tok);
            if (next_id == kNoNode) {
                next_id = static_cast<uint32_t>(nodes_.size());
                nodes_.emplace_back();
                nodes_[cur].children.push_back(ChildEdge{tok, ar, next_id});
            }
            cur = next_id;
        }
        nodes_[cur].entries.push_back(std::move(entry));
    }

    void query_generalizations(const FoTermArena& arena,
                               FoTermId target,
                               std::vector<EntryT>& out) const {
        if (nodes_.empty() || is_var(target)) return;
        scratch_tokens_.clear();
        scratch_skip_.clear();
        serialize_with_skips(arena, target, scratch_tokens_, scratch_skip_);
        query_gen_rec(0, 0, scratch_tokens_, scratch_skip_, out);
    }

    void query_unifiable(const FoTermArena& arena,
                         FoTermId query_term,
                         std::vector<EntryT>& out,
                         size_t max_out = 4096) const {
        if (nodes_.empty()) return;
        scratch_tokens_.clear();
        scratch_skip_.clear();
        serialize_with_skips(arena, query_term, scratch_tokens_, scratch_skip_);
        query_unif_rec(0, 0, scratch_tokens_, scratch_skip_, out, max_out);
    }

    template <typename Pred>
    void compact(Pred&& is_live_entry) {
        for (Node& nd : nodes_) {
            if (!nd.entries.empty()) {
                nd.entries.erase(
                    std::remove_if(nd.entries.begin(), nd.entries.end(),
                                   [&](const EntryT& e) { return !is_live_entry(e); }),
                    nd.entries.end());
            }
        }
    }

private:
    static constexpr uint32_t kNoNode = 0xFFFFFFFFu;

    struct ChildEdge {
        uint32_t tok = 0;
        uint16_t arity = 0;
        uint32_t child = 0;
    };

    struct Node {
        std::vector<ChildEdge> children;
        std::vector<EntryT> entries;
    };

    uint32_t find_child(uint32_t node_id, uint32_t tok) const noexcept {
        for (const ChildEdge& ch : nodes_[node_id].children) {
            if (ch.tok == tok) return ch.child;
        }
        return kNoNode;
    }

    static void serialize_preorder(const FoTermArena& arena, FoTermId t,
                                   std::vector<std::pair<uint32_t, uint16_t>>& out) {
        if (is_var(t)) {
            out.emplace_back(kWildToken, uint16_t{0});
            return;
        }
        out.emplace_back(arena.sym_of(t), arena.arity_of(t));
        for (FoTermId a : arena.args(t)) {
            serialize_preorder(arena, a, out);
        }
    }

    static void serialize_with_skips(const FoTermArena& arena, FoTermId t,
                                     std::vector<uint32_t>& tokens,
                                     std::vector<uint32_t>& skip_to) {
        const uint32_t start = static_cast<uint32_t>(tokens.size());
        if (is_var(t)) {
            tokens.push_back(kWildToken);
            skip_to.push_back(start + 1);
            return;
        }
        tokens.push_back(arena.sym_of(t));
        skip_to.push_back(0);
        for (FoTermId a : arena.args(t)) {
            serialize_with_skips(arena, a, tokens, skip_to);
        }
        skip_to[start] = static_cast<uint32_t>(tokens.size());
    }

    void query_gen_rec(uint32_t node_id, uint32_t pos,
                       const std::vector<uint32_t>& tokens,
                       const std::vector<uint32_t>& skip_to,
                       std::vector<EntryT>& out) const {
        const Node& nd = nodes_[node_id];
        if (pos == tokens.size()) {
            for (const EntryT& e : nd.entries) out.push_back(e);
            return;
        }
        if (uint32_t wc = find_child(node_id, kWildToken); wc != kNoNode) {
            query_gen_rec(wc, skip_to[pos], tokens, skip_to, out);
        }
        if (tokens[pos] != kWildToken) {
            if (uint32_t sc = find_child(node_id, tokens[pos]); sc != kNoNode) {
                query_gen_rec(sc, pos + 1, tokens, skip_to, out);
            }
        }
    }

    void skip_tree_subterm(uint32_t node_id, uint32_t need, uint32_t next_pos,
                           const std::vector<uint32_t>& tokens,
                           const std::vector<uint32_t>& skip_to,
                           std::vector<EntryT>& out,
                           size_t max_out) const {
        if (out.size() >= max_out) return;
        if (need == 0) {
            query_unif_rec(node_id, next_pos, tokens, skip_to, out, max_out);
            return;
        }
        for (const ChildEdge& ch : nodes_[node_id].children) {
            skip_tree_subterm(ch.child, need - 1 + ch.arity, next_pos, tokens, skip_to, out, max_out);
            if (out.size() >= max_out) return;
        }
    }

    void query_unif_rec(uint32_t node_id, uint32_t pos,
                        const std::vector<uint32_t>& tokens,
                        const std::vector<uint32_t>& skip_to,
                        std::vector<EntryT>& out,
                        size_t max_out) const {
        if (out.size() >= max_out) return;
        const Node& nd = nodes_[node_id];
        if (pos == tokens.size()) {
            for (const EntryT& e : nd.entries) {
                out.push_back(e);
                if (out.size() >= max_out) return;
            }
            return;
        }
        if (tokens[pos] == kWildToken) {
            // Query variable unifies with ANY complete subterm stored in the trie at `node_id`!
            skip_tree_subterm(node_id, 1, pos + 1, tokens, skip_to, out, max_out);
            return;
        }
        if (uint32_t wc = find_child(node_id, kWildToken); wc != kNoNode) {
            query_unif_rec(wc, skip_to[pos], tokens, skip_to, out, max_out);
        }
        if (out.size() >= max_out) return;
        if (uint32_t sc = find_child(node_id, tokens[pos]); sc != kNoNode) {
            query_unif_rec(sc, pos + 1, tokens, skip_to, out, max_out);
        }
    }

    std::vector<Node> nodes_;
    mutable std::vector<std::pair<uint32_t, uint16_t>> scratch_ins_;
    mutable std::vector<uint32_t> scratch_tokens_;
    mutable std::vector<uint32_t> scratch_skip_;
};

struct DemodEntry {
    uint32_t clause_id = 0;
    FoTermId lhs = kNullTerm;
    FoTermId rhs = kNullTerm;
};

struct PredLitEntry {
    uint32_t cid = 0;
    uint32_t lit_idx = 0;
};

struct SubDemodRule {
    uint32_t cid = 0;
    uint32_t eq_idx = 0;
    FoTermId lhs = kNullTerm;
    FoTermId rhs = kNullTerm;
};

// Lightweight incremental Ground Congruence Closure over unconditional (`splits.empty()`)
// ground unit equalities, disequalities, and predicates (Nieuwenhuis-Oliveras style).
class FoGroundCC {
public:
    static constexpr FoTermId kTrueSentinel = 0x7FFFFFFEu;
    static constexpr FoTermId kFalseSentinel = 0x7FFFFFFDu;
    static constexpr size_t kMaxTerms = 16384;

    FoGroundCC() {
        ensure_node(kTrueSentinel);
        ensure_node(kFalseSentinel);
        diseqs_.emplace_back(kTrueSentinel, kFalseSentinel);
    }

    // Feed an unconditional ground unit literal. Returns true iff a congruence contradiction is found!
    bool assert_unit(const FoTermArena& arena, const FoLit& lit) {
        if (unsat_) return true;
        if (!arena.is_ground(lit.lhs)) return false;
        if (lit.is_eq && !arena.is_ground(lit.rhs)) return false;
        if (uf_parent_.size() >= kMaxTerms) return false;

        if (lit.is_eq) {
            register_term(arena, lit.lhs);
            register_term(arena, lit.rhs);
            if (lit.positive) {
                pending_merges_.emplace_back(lit.lhs, lit.rhs);
            } else {
                diseqs_.emplace_back(lit.lhs, lit.rhs);
            }
        } else {
            register_term(arena, lit.lhs);
            pending_merges_.emplace_back(lit.lhs, lit.positive ? kTrueSentinel : kFalseSentinel);
        }
        return propagate(arena);
    }

private:
    struct SigKey {
        FoSymId sym = 0;
        std::vector<FoTermId> reps;
        bool operator==(const SigKey& o) const noexcept {
            return sym == o.sym && reps == o.reps;
        }
    };

    struct SigHash {
        size_t operator()(const SigKey& k) const noexcept {
            uint64_t h = static_cast<uint64_t>(k.sym) * 2654435761ULL ^ static_cast<uint64_t>(k.reps.size());
            for (FoTermId r : k.reps) {
                h ^= static_cast<uint64_t>(r) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            }
            return static_cast<size_t>(h);
        }
    };

    void ensure_node(FoTermId t) {
        if (uf_parent_.find(t) == uf_parent_.end()) {
            uf_parent_[t] = t;
            class_members_[t].push_back(t);
        }
    }

    FoTermId find(FoTermId x) noexcept {
        FoTermId r = x;
        while (true) {
            auto it = uf_parent_.find(r);
            if (it == uf_parent_.end() || it->second == r) break;
            r = it->second;
        }
        FoTermId cur = x;
        while (cur != r) {
            FoTermId nxt = uf_parent_[cur];
            uf_parent_[cur] = r;
            cur = nxt;
        }
        return r;
    }

    void register_term(const FoTermArena& arena, FoTermId t) {
        if (uf_parent_.find(t) != uf_parent_.end()) return;
        ensure_node(t);
        if (t == kTrueSentinel || t == kFalseSentinel || is_var(t)) return;
        const uint16_t ar = arena.arity_of(t);
        if (ar == 0) return;

        auto args = arena.args(t);
        for (FoTermId a : args) {
            register_term(arena, a);
        }

        SigKey key;
        key.sym = arena.sym_of(t);
        key.reps.reserve(ar);
        for (FoTermId a : args) {
            key.reps.push_back(find(a));
        }

        auto [it, inserted] = sig_table_.emplace(key, t);
        if (!inserted) {
            if (it->second != t) {
                pending_merges_.emplace_back(t, it->second);
            }
        } else {
            for (FoTermId r : key.reps) {
                use_list_[r].push_back(t);
            }
        }
    }

    bool propagate(const FoTermArena& arena) {
        while (!pending_merges_.empty()) {
            auto [u, v] = pending_merges_.back();
            pending_merges_.pop_back();
            FoTermId ru = find(u);
            FoTermId rv = find(v);
            if (ru == rv) continue;

            if (class_members_[ru].size() < class_members_[rv].size()) {
                std::swap(ru, rv);
            }
            uf_parent_[rv] = ru;
            auto& dst_m = class_members_[ru];
            auto& src_m = class_members_[rv];
            dst_m.insert(dst_m.end(), src_m.begin(), src_m.end());
            src_m.clear();

            auto uit = use_list_.find(rv);
            if (uit != use_list_.end()) {
                auto moved_uses = std::move(uit->second);
                uit->second.clear();
                for (FoTermId parent : moved_uses) {
                    const uint16_t ar = arena.arity_of(parent);
                    SigKey key;
                    key.sym = arena.sym_of(parent);
                    key.reps.reserve(ar);
                    for (FoTermId a : arena.args(parent)) {
                        key.reps.push_back(find(a));
                    }
                    auto [sit, inserted] = sig_table_.emplace(std::move(key), parent);
                    if (!inserted) {
                        if (sit->second != parent) {
                            pending_merges_.emplace_back(parent, sit->second);
                        }
                    } else {
                        use_list_[ru].push_back(parent);
                    }
                }
            }
        }

        for (const auto& [x, y] : diseqs_) {
            if (find(x) == find(y)) {
                unsat_ = true;
                return true;
            }
        }
        return false;
    }

    std::unordered_map<FoTermId, FoTermId> uf_parent_;
    std::unordered_map<FoTermId, std::vector<FoTermId>> class_members_;
    std::unordered_map<FoTermId, std::vector<FoTermId>> use_list_;
    std::unordered_map<SigKey, FoTermId, SigHash> sig_table_;
    std::vector<std::pair<FoTermId, FoTermId>> pending_merges_;
    std::vector<std::pair<FoTermId, FoTermId>> diseqs_;
    bool unsat_ = false;
};

// Vampire-style Ground Global Subsumption backed by an independent CaDiCaL instance over
// unconditional (`splits.empty()`) ground clauses. Simplifies both ground and non-ground
// clauses by dropping SAT-refuted ground literals and strengthening to UNSAT cores!
class FoGlobalSubsumption {
public:
    static constexpr size_t kMaxGroundClauses = 8192;
    static constexpr size_t kMaxGroundVars = 4096;

    // Simplify `lits` using unconditional ground clauses accumulated so far.
    // Returns:
    //   0 = unchanged, 1 = modified (strengthened / literals dropped; caller handles empty `lits` with `splits`),
    //   2 = subsumed (drop clause), 3 = global SAT UNSAT proved!
    int simplify(const FoTermArena& arena, std::vector<FoLit>& lits) {
        if (unsat_) return 3;
        if (clauses_added_ == 0 || lits.empty()) return 0;

        std::array<std::pair<size_t, int32_t>, 32> tracked{};
        size_t n_tracked = 0;
        bool all_ground = true;
        for (size_t i = 0; i < lits.size(); ++i) {
            const FoLit& l = lits[i];
            const bool gr = arena.is_ground(l.lhs) && (!l.is_eq || arena.is_ground(l.rhs));
            if (!gr) {
                all_ground = false;
                continue;
            }
            int32_t sl = lookup_lit(l);
            if (sl != 0 && n_tracked < tracked.size()) {
                tracked[n_tracked++] = {i, sl};
            }
        }
        if (n_tracked == 0) return 0;

        // 1. Check whether `tracked` ground literals are ALREADY propositionally entailed by `sat_`!
        sat_.set_conflict_limit(60);
        for (size_t i = 0; i < n_tracked; ++i) {
            sat_.assume(-tracked[i].second);
        }
        int res = sat_.solve();
        if (res == 20) {
            std::vector<FoLit> core;
            core.reserve(n_tracked);
            for (size_t i = 0; i < n_tracked; ++i) {
                if (sat_.failed(-tracked[i].second)) {
                    core.push_back(lits[tracked[i].first]);
                }
            }
            if (core.empty()) {
                unsat_ = true;
                return 3;
            }
            if (core.size() < lits.size()) {
                lits = std::move(core);
                return 1; // Strictly strengthened!
            }
            if (all_ground && lits.size() >= 2) {
                return 2;
            }
            return 0;
        }

        // 2. Drop individual tracked ground literals whose negation is unconditionally entailed by `sat_`.
        if (n_tracked <= 6) {
            std::vector<uint8_t> drop(lits.size(), 0);
            bool any_drop = false;
            sat_.set_conflict_limit(20);
            for (size_t i = 0; i < n_tracked; ++i) {
                sat_.assume(tracked[i].second);
                if (sat_.solve() == 20) {
                    drop[tracked[i].first] = 1;
                    any_drop = true;
                }
            }
            if (any_drop) {
                std::vector<FoLit> kept;
                kept.reserve(lits.size());
                for (size_t i = 0; i < lits.size(); ++i) {
                    if (!drop[i]) kept.push_back(lits[i]);
                }
                lits = std::move(kept);
                return 1; // Caller handles empty `lits` via `handle_empty_clause_event(tmp.splits)`!
            }
        }
        return 0;
    }

    // Add an unconditional (`splits.empty()`) 100%-ground clause into `sat_`.
    // Returns true iff `sat_` proves propositional UNSAT!
    bool add_ground_clause(const FoTermArena& arena, const std::vector<FoLit>& lits) {
        if (unsat_) return true;
        if (clauses_added_ >= kMaxGroundClauses || lits.empty() || lits.size() > 12) return false;
        for (const FoLit& l : lits) {
            if (!arena.is_ground(l.lhs) || (l.is_eq && !arena.is_ground(l.rhs))) return false;
        }
        if (atom_to_var_.size() + lits.size() > kMaxGroundVars) return false;

        for (const FoLit& l : lits) {
            sat_.add(intern_lit(l));
        }
        sat_.add(0);
        ++clauses_added_;
        if (lits.size() == 1 || (clauses_added_ & 31u) == 0) {
            sat_.set_conflict_limit(100);
            if (sat_.solve() == 20) {
                unsat_ = true;
                return true;
            }
        }
        return false;
    }

private:
    struct AtomKey {
        bool is_eq = false;
        FoTermId lhs = kNullTerm;
        FoTermId rhs = kNullTerm;
        bool operator==(const AtomKey& o) const noexcept {
            return is_eq == o.is_eq && lhs == o.lhs && rhs == o.rhs;
        }
    };
    struct AtomHash {
        size_t operator()(const AtomKey& k) const noexcept {
            uint64_t h = (static_cast<uint64_t>(k.lhs) << 32) ^ static_cast<uint64_t>(k.rhs);
            if (k.is_eq) h ^= 0xAAAAAAAAAAAAAAAAULL;
            return static_cast<size_t>(h ^ (h >> 33));
        }
    };

    int32_t lookup_lit(const FoLit& l) const noexcept {
        AtomKey key{l.is_eq, l.lhs, l.is_eq ? l.rhs : kNullTerm};
        auto it = atom_to_var_.find(key);
        if (it == atom_to_var_.end()) return 0;
        return l.positive ? it->second : -it->second;
    }

    int32_t intern_lit(const FoLit& l) {
        AtomKey key{l.is_eq, l.lhs, l.is_eq ? l.rhs : kNullTerm};
        auto [it, ins] = atom_to_var_.emplace(key, 0);
        if (ins) it->second = sat_.new_var();
        return l.positive ? it->second : -it->second;
    }

    CadicalSolver sat_;
    std::unordered_map<AtomKey, int32_t, AtomHash> atom_to_var_;
    size_t clauses_added_ = 0;
    bool unsat_ = false;
};

// Discount saturation engine instance (one per saturation pass).
class SaturationEngine {
public:
    SaturationEngine(FoTermArena& arena, const FoConfig& cfg, FoStats& stats,
                     TimeoutHandler* timeout, TimeoutHandler* parent_timeout = nullptr)
        : arena_(arena), cfg_(cfg), stats_(stats), timeout_(timeout), parent_timeout_(parent_timeout),
          lrs_weight_limit_(cfg.max_clause_weight) {
        avatar_.set_timeout(timeout);
        if (timeout && timeout->has_timeout()) {
            slice_budget_ms_ = timeout->remaining_ms();
        }
        slice_start_ = std::chrono::steady_clock::now();
    }

    bool init(const std::vector<std::vector<FoLit>>& init_clauses,
              const std::unordered_set<uint32_t>& seed_set) {
        stats_.input_clauses = init_clauses.size();
        // Ingest seed/goal clauses & unit clauses FIRST so ground rewrite rules and goal facts
        // immediately simplify background axioms and sit near the front of `age_q_`!
        std::vector<size_t> order(init_clauses.size());
        for (size_t i = 0; i < init_clauses.size(); ++i) order[i] = i;
        auto rank = [&](size_t i) -> uint8_t {
            const bool is_seed = seed_set.count(static_cast<uint32_t>(i)) != 0;
            const bool is_unit = init_clauses[i].size() == 1;
            if (is_seed && is_unit) return 0;
            if (is_unit) return 1;
            if (is_seed) return 2;
            return 3;
        };
        std::stable_sort(order.begin(), order.end(), [&](size_t a, size_t b) {
            return rank(a) < rank(b);
        });
        for (size_t i : order) {
            if (is_expired()) return false;
            std::vector<FoLit> copy = init_clauses[i];
            uint8_t gdist = seed_set.count(static_cast<uint32_t>(i)) ? 0u : 255u;
            if (ingest_clause(std::move(copy), {}, true, gdist)) {
                stats_.unsat_proved = true;
                return true;
            }
        }
        return false;
    }

    bool saturated() const noexcept { return saturated_ && !lrs_dropped_any_; }

    LBool run(uint64_t given_limit) {
        saturated_ = false;
        uint64_t picks = 0;
        const uint64_t start_given = stats_.given_clauses;
        const uint64_t start_gen = stats_.generated_clauses;
        while (true) {
            if (is_expired()) return LBool::UNKNOWN;
            const uint64_t given_in_run = stats_.given_clauses - start_given;
            if (given_in_run >= given_limit ||
                stats_.generated_clauses - start_gen >= cfg_.max_generated_clauses) {
                return LBool::UNKNOWN;
            }

            // LRS (Limited Resource Strategy): once >35% of time slice elapsed and passive queue
            // exceeds projected reachable given clauses, tighten weight frontier for heavy background clauses.
            if (cfg_.enable_lrs && slice_budget_ms_ >= 200 && given_in_run >= 300 &&
                (given_in_run & 63u) == 0) {
                update_lrs_limit(given_in_run);
            }

            uint32_t gid = pop_next_passive(picks++);
            if (gid == kNoClause) {
                saturated_ = true;
                return LBool::UNKNOWN;
            }

            FoClause* g = clauses_[gid].get();
            if (!g || g->is_dead || g->is_frozen || g->is_active) continue;
            if (cfg_.enable_avatar && !avatar_.all_active(g->splits)) {
                freeze_clause(gid);
                continue;
            }
            if (g->lits.size() > 1) {
                recent_given_weight_ = (recent_given_weight_ * 3u + g->weight) / 4u;
            }

            // Re-simplify a COPY of the given clause against current Active set (Discount loop).
            // Never mutate `g->lits` in-place because a previously frozen/thawed clause `gid`
            // may still have index entries referencing its original literal/term structure!
            FoClause simp;
            simp.lits = g->lits;
            simp.splits = g->splits;
            bool became_taut = false;
            bool became_subsumed = false;
            bool modified = forward_simplify(simp, became_taut, became_subsumed);
            if (became_taut || became_subsumed) {
                g->is_dead = true;
                continue;
            }
            if (simp.lits.empty()) {
                if (handle_empty_clause_event(simp.splits)) {
                    stats_.unsat_proved = true;
                    return LBool::UNSAT;
                }
                g->is_dead = true;
                continue;
            }
            if (modified) {
                // Kill the old clause `gid` and ingest the simplified clause with a fresh ID!
                uint8_t gd = g->goal_dist;
                g->is_dead = true;
                if (ingest_clause(std::move(simp.lits), std::move(simp.splits), true, gd)) {
                    stats_.unsat_proved = true;
                    return LBool::UNSAT;
                }
                continue;
            }

            ++stats_.given_clauses;

            // Periodically sweep dead entries from active indices to keep scans compact.
            if ((stats_.given_clauses & 511u) == 0) {
                compact_dead_indices();
            }

            // Backward simplification of Active by `g` (only when `g.splits ⊆ target.splits`).
            std::vector<std::pair<std::vector<FoLit>, std::vector<uint32_t>>> bwd_requeue;
            backward_simplify(*g, bwd_requeue);
            if (is_expired()) return LBool::UNKNOWN;

            // Add `g` to Active and indices.
            activate_clause(gid);

            // Re-ingest clauses rewritten by backward demodulation.
            for (auto& [nlits, nsplits] : bwd_requeue) {
                if (is_expired()) return LBool::UNKNOWN;
                uint8_t ngd = (g->goal_dist < 4) ? static_cast<uint8_t>(g->goal_dist + 1) : 255u;
                if (ingest_clause(std::move(nlits), std::move(nsplits), true, ngd)) {
                    stats_.unsat_proved = true;
                    return LBool::UNSAT;
                }
            }

            // Re-check `g` liveness: `bwd_requeue` ingestion could have triggered an AVATAR flip freezing `g`!
            if (g->is_dead || g->is_frozen || !g->is_active) continue;

            // Generating inferences between `g` and Active!
            std::vector<std::pair<std::vector<FoLit>, std::vector<uint32_t>>> generated;
            generate_inferences(*g, generated);
            const uint8_t child_gd = (g->goal_dist < 5) ? static_cast<uint8_t>(g->goal_dist + 1) : 255u;

            for (auto& [nlits, nsplits] : generated) {
                if (is_expired() || stats_.generated_clauses >= cfg_.max_generated_clauses) {
                    return LBool::UNKNOWN;
                }
                if (ingest_clause(std::move(nlits), std::move(nsplits), true, child_gd)) {
                    stats_.unsat_proved = true;
                    return LBool::UNSAT;
                }
            }
        }
    }

private:
    static constexpr uint32_t kNoClause = 0xFFFFFFFFu;
    static constexpr uint16_t kBank1 = 32768u;

    struct WeightItem {
        uint32_t score = 0;
        uint32_t id = 0;
        bool operator>(const WeightItem& o) const noexcept {
            if (score != o.score) return score > o.score;
            return id > o.id;
        }
    };

    bool is_expired() const noexcept {
        return (timeout_ && timeout_->is_termination_requested()) ||
               (parent_timeout_ && parent_timeout_->is_termination_requested());
    }

    void update_lrs_limit(uint64_t given_in_run) {
        auto now = std::chrono::steady_clock::now();
        int64_t elapsed_ms = std::chrono::duration_cast<std::chrono::milliseconds>(now - slice_start_).count();
        if (elapsed_ms * 100 < slice_budget_ms_ * 35) return;
        int64_t rem_ms = std::max<int64_t>(1, slice_budget_ms_ - elapsed_ms);
        double rate = static_cast<double>(given_in_run) / std::max(1.0, static_cast<double>(elapsed_ms));
        uint64_t est_rem = static_cast<uint64_t>(rate * static_cast<double>(rem_ms) * 1.5);
        if (weight_q_.size() > est_rem * 2 + 256) {
            uint32_t target = std::max<uint32_t>(28u, recent_given_weight_ + 18u);
            if (target < lrs_weight_limit_) {
                lrs_weight_limit_ = target;
            }
        }
    }

    bool is_duplicate_clause(const std::vector<FoLit>& lits,
                             const std::vector<uint32_t>& splits,
                             uint32_t ignore_id = kNoClause) const {
        const uint64_t h = hash_clause_lits(lits);
        auto it = seen_clauses_.find(h);
        if (it == seen_clauses_.end()) return false;
        for (uint32_t cid : it->second) {
            if (cid == ignore_id) continue;
            const FoClause* c = clauses_[cid].get();
            if (!c || c->is_dead || c->is_backup) continue;
            if (c->lits == lits && splits_subset(c->splits, splits)) {
                return true;
            }
        }
        return false;
    }

    void record_seen_clause(uint32_t cid) {
        const FoClause* c = clauses_[cid].get();
        if (!c || c->is_dead || c->is_backup) return;
        const uint64_t h = hash_clause_lits(c->lits);
        auto& bucket = seen_clauses_[h];
        // Keep bucket compact if it has dead entries.
        if (bucket.size() > 8) {
            bucket.erase(std::remove_if(bucket.begin(), bucket.end(), [&](uint32_t id) {
                const FoClause* ec = clauses_[id].get();
                return !ec || ec->is_dead || ec->is_backup;
            }), bucket.end());
        }
        bucket.push_back(cid);
    }

    uint32_t alloc_clause(std::vector<FoLit> lits, std::vector<uint32_t> splits,
                          bool is_backup = false, uint8_t goal_dist = 255) {
        uint32_t id = static_cast<uint32_t>(clauses_.size());
        auto cl = std::make_unique<FoClause>();
        cl->id = id;
        cl->age = id;
        cl->lits = std::move(lits);
        cl->splits = std::move(splits);
        cl->is_backup = is_backup;
        cl->goal_dist = goal_dist;
        if (!is_backup) {
            finalize_clause_meta(arena_, *cl, cfg_.smart_selection);
            ++stats_.generated_clauses;
        }
        clauses_.push_back(std::move(cl));
        return id;
    }

    uint32_t clause_priority_score(const FoClause& c) const noexcept {
        // Favor unit clauses (especially small rewrite rules) and goal-directed descendants
        // while `age_q_` preserves full refutational fairness.
        uint32_t sc = c.weight * 2u + static_cast<uint32_t>(c.lits.size());
        if (c.lits.size() == 1) {
            sc = c.weight;
            if (c.is_oriented_unit_eq && c.weight <= 14) return std::max(1u, sc);
        }
        if (c.goal_dist == 0) {
            sc = std::max(1u, sc / 2u);
        } else if (c.goal_dist == 1) {
            sc = std::max(1u, (sc * 2u) / 3u);
        } else if (c.goal_dist == 2) {
            sc = std::max(1u, (sc * 3u) / 4u);
        }
        return sc;
    }

    void push_passive(uint32_t cid) {
        FoClause* c = clauses_[cid].get();
        if (!c || c->is_dead || c->is_active || c->is_frozen || c->is_backup) return;
        age_q_.push_back(cid);
        weight_q_.push(WeightItem{clause_priority_score(*c), cid});
    }

    uint32_t pop_next_passive(uint64_t pick_idx) {
        const bool pick_age = (cfg_.age_weight_ratio == 0) ||
                              ((pick_idx % (cfg_.age_weight_ratio + 1)) == 0);
        auto is_ready = [&](uint32_t id) {
            FoClause* c = clauses_[id].get();
            return c && !c->is_dead && !c->is_active && !c->is_frozen && !c->is_backup;
        };
        if (pick_age) {
            while (age_head_ < age_q_.size()) {
                uint32_t id = age_q_[age_head_++];
                if (is_ready(id)) return id;
            }
        }
        while (!weight_q_.empty()) {
            uint32_t id = weight_q_.top().id;
            weight_q_.pop();
            if (is_ready(id)) return id;
        }
        while (age_head_ < age_q_.size()) {
            uint32_t id = age_q_[age_head_++];
            if (is_ready(id)) return id;
        }
        return kNoClause;
    }

    void freeze_clause(uint32_t cid) {
        FoClause* c = clauses_[cid].get();
        if (!c || c->is_dead || c->is_frozen || c->is_backup) return;
        c->is_frozen = true;
        c->is_active = false;
        for (uint32_t comp : c->splits) {
            if (!avatar_.is_comp_active(comp)) {
                frozen_by_comp_[comp].push_back(cid);
                break;
            }
        }
    }

    bool apply_avatar_diff(const FoAvatar::SplitOutcome& so) {
        stats_.avatar_splits = avatar_.num_splits();
        stats_.avatar_conflicts = avatar_.num_sat_conflicts();
        if (so.sat_unsat) return true;
        if (!so.model_changed) return false;

        std::vector<uint32_t> to_restore;
        for (uint32_t rcomp : so.removed_comps) {
            if (auto it = clauses_by_comp_.find(rcomp); it != clauses_by_comp_.end()) {
                for (uint32_t cid : it->second) {
                    if (!clauses_[cid]->is_dead && !clauses_[cid]->is_frozen && !clauses_[cid]->is_backup) {
                        freeze_clause(cid);
                    }
                }
            }
            if (auto rit = restore_on_deact_.find(rcomp); rit != restore_on_deact_.end()) {
                for (uint32_t cid : rit->second) {
                    to_restore.push_back(cid);
                }
                rit->second.clear();
            }
        }

        for (uint32_t acomp : so.added_comps) {
            if (auto fit = frozen_by_comp_.find(acomp); fit != frozen_by_comp_.end()) {
                auto list = std::move(fit->second);
                fit->second.clear();
                for (uint32_t cid : list) {
                    FoClause* c = clauses_[cid].get();
                    if (!c || c->is_dead || !c->is_frozen || c->is_backup) continue;
                    if (avatar_.all_active(c->splits)) {
                        c->is_frozen = false;
                        push_passive(cid);
                    } else {
                        for (uint32_t s : c->splits) {
                            if (!avatar_.is_comp_active(s)) {
                                frozen_by_comp_[s].push_back(cid);
                                break;
                            }
                        }
                    }
                }
            }
            if (!comp_seeded_.count(acomp)) {
                comp_seeded_.insert(acomp);
                std::vector<FoLit> clits = avatar_.comp_lits(acomp);
                std::vector<uint32_t> csplits{acomp};
                if (ingest_clause(std::move(clits), std::move(csplits), /*allow_split=*/false)) {
                    return true;
                }
            }
        }

        // Restore backups whose triggering extra split was just deactivated (each backup restored at most once!).
        for (uint32_t cid : to_restore) {
            FoClause* c = clauses_[cid].get();
            if (!c || !c->is_backup) continue;
            c->is_backup = false;
            c->is_dead = false;
            c->is_active = false;
            c->is_frozen = false;
            finalize_clause_meta(arena_, *c, cfg_.smart_selection);
            for (uint32_t s : c->splits) {
                clauses_by_comp_[s].push_back(cid);
            }
            record_seen_clause(cid);
            if (avatar_.all_active(c->splits)) {
                push_passive(cid);
            } else {
                freeze_clause(cid);
            }
        }
        return false;
    }

    bool handle_empty_clause_event(const std::vector<uint32_t>& splits) {
        if (!cfg_.enable_avatar || splits.empty()) return true;
        auto so = avatar_.handle_empty_clause(splits);
        if (so.sat_unsat) return true;
        return apply_avatar_diff(so);
    }

    bool ingest_clause(std::vector<FoLit> lits,
                       std::vector<uint32_t> splits,
                       bool allow_split = true,
                       uint8_t goal_dist = 255) {
        if (normalize_clause_lits(arena_, lits)) return false; // tautology
        if (lits.empty()) {
            return handle_empty_clause_event(splits);
        }
        if (lits.size() > cfg_.max_clause_lits) return false;

        // Cheap O(1) duplicate filter before any heavy simplification or splitting!
        if (is_duplicate_clause(lits, splits)) {
            ++stats_.duplicates_dropped;
            return false;
        }

        FoClause tmp;
        tmp.lits = std::move(lits);
        tmp.splits = std::move(splits);
        finalize_clause_meta(arena_, tmp, cfg_.smart_selection);
        if (tmp.lits.size() > 1) {
            if (tmp.weight > cfg_.max_clause_weight) return false;
            if (cfg_.enable_lrs && goal_dist > 1 && tmp.weight > lrs_weight_limit_) {
                lrs_dropped_any_ = true;
                ++stats_.lrs_pruned;
                return false;
            }
        }

        // Feed unconditional ground units directly into Ground Congruence Closure!
        if (cfg_.enable_ground_cc && tmp.lits.size() == 1 && tmp.splits.empty()) {
            if (ground_cc_.assert_unit(arena_, tmp.lits[0])) {
                ++stats_.ground_cc_unsat;
                return true;
            }
        }

        // Ground Global Subsumption: strengthen/prune ground literals using accumulated ground SAT clauses!
        {
            int gs_rc = global_sub_.simplify(arena_, tmp.lits);
            if (gs_rc == 3) return true;
            if (gs_rc == 2) {
                ++stats_.subsumptions;
                return false;
            }
            if (gs_rc == 1) {
                if (normalize_clause_lits(arena_, tmp.lits)) return false;
                if (tmp.lits.empty()) return handle_empty_clause_event(tmp.splits);
                if (is_duplicate_clause(tmp.lits, tmp.splits)) {
                    ++stats_.duplicates_dropped;
                    return false;
                }
                finalize_clause_meta(arena_, tmp, cfg_.smart_selection);
            }
        }

        if (cfg_.enable_avatar && allow_split && tmp.lits.size() >= 2) {
            auto so = avatar_.try_split(arena_, tmp.lits, tmp.splits);
            if (so.sat_unsat) return true;
            if (so.did_split) {
                return apply_avatar_diff(so);
            }
        }

        // Forward simplify newly derived clause against active unit equalities / units.
        bool became_taut = false, became_subsumed = false;
        if (forward_simplify(tmp, became_taut, became_subsumed)) {
            if (became_taut || became_subsumed) return false;
            if (tmp.lits.empty()) return handle_empty_clause_event(tmp.splits);
            if (is_duplicate_clause(tmp.lits, tmp.splits)) {
                ++stats_.duplicates_dropped;
                return false;
            }
            if (cfg_.enable_avatar && allow_split && tmp.lits.size() >= 2) {
                auto so = avatar_.try_split(arena_, tmp.lits, tmp.splits);
                if (so.sat_unsat) return true;
                if (so.did_split) return apply_avatar_diff(so);
            }
        } else if (became_taut || became_subsumed) {
            return false;
        }

        // Feed derived unit ground literals directly into AVATAR's SAT solver if their atom
        // is already tracked as an AVATAR ground component (instant propositional pruning!),
        // and feed newly-simplified unconditional ground units into Ground CC.
        if (cfg_.enable_ground_cc && tmp.lits.size() == 1 && tmp.splits.empty()) {
            if (ground_cc_.assert_unit(arena_, tmp.lits[0])) {
                ++stats_.ground_cc_unsat;
                return true;
            }
        }
        if (tmp.splits.empty() && tmp.lits.size() <= 12) {
            if (global_sub_.add_ground_clause(arena_, tmp.lits)) {
                return true;
            }
        }
        if (cfg_.enable_avatar && tmp.lits.size() == 1) {
            auto po = avatar_.propagate_unit_ground(arena_, tmp.lits[0], tmp.splits);
            if (po.sat_unsat) return true;
            if (po.model_changed && apply_avatar_diff(po)) return true;
        }

        uint32_t cid = alloc_clause(std::move(tmp.lits), std::move(tmp.splits), false, goal_dist);
        record_seen_clause(cid);
        for (uint32_t comp : clauses_[cid]->splits) {
            clauses_by_comp_[comp].push_back(cid);
        }
        if (!cfg_.enable_avatar || avatar_.all_active(clauses_[cid]->splits)) {
            push_passive(cid);
        } else {
            freeze_clause(cid);
        }
        return false;
    }

    // Reallocation-safe bottom-up demodulation using FoDiscTree.
    FoTermId demodulate_term(FoTermId t,
                             std::vector<uint32_t>& used_splits,
                             bool& changed,
                             uint32_t& steps) {
        if (steps == 0 || is_var(t)) return t;
        // Copy node metadata by value BEFORE recursing so `nodes_`/`args_pool_` reallocation is safe!
        const FoSymId sym = arena_.sym_of(t);
        const uint32_t off = arena_.node(t).args_offset;
        const uint16_t ar = arena_.arity_of(t);
        if (ar > 0) {
            std::array<FoTermId, 8> small_args;
            std::vector<FoTermId> big_args;
            FoTermId* dst = nullptr;
            if (ar <= small_args.size()) {
                dst = small_args.data();
            } else {
                big_args.resize(ar);
                dst = big_args.data();
            }
            bool arg_changed = false;
            for (uint16_t i = 0; i < ar; ++i) {
                FoTermId a = arena_.arg_at(off, i);
                FoTermId na = demodulate_term(a, used_splits, arg_changed, steps);
                dst[i] = na;
            }
            if (arg_changed) {
                changed = true;
                t = arena_.mk_app(sym, std::span<const FoTermId>(dst, ar));
            }
        }
        if (steps == 0) return t;

        demod_cands_.clear();
        demod_tree_.query_generalizations(arena_, t, demod_cands_);
        for (size_t i = 0; i < demod_cands_.size(); ++i) {
            const DemodEntry e = demod_cands_[i]; // copy by value before recursion
            FoClause* dc = clauses_[e.clause_id].get();
            if (!dc || dc->is_dead || !dc->is_active || dc->is_frozen) continue;
            FoSubst subst;
            if (fo_match(arena_, e.lhs, t, subst)) {
                FoTermId rhs_inst = fo_apply_match_subst(arena_, e.rhs, subst);
                if (rhs_inst != t && kbo_compare(arena_, t, rhs_inst) == KboOrd::GT) {
                    --steps;
                    ++stats_.demodulations;
                    changed = true;
                    used_splits = merge_splits(used_splits, dc->splits);
                    return demodulate_term(rhs_inst, used_splits, changed, steps);
                }
            }
        }
        return t;
    }

    // Check one active unit clause `ac` against literal `cl.lits[i]` for subsumption / resolution.
    // Returns: 0 = no match, 1 = subsumed (same pol), -1 = resolved (opposite pol).
    int match_unit_against_lit(const FoClause& ac, const FoLit& tl) const {
        const FoLit& ul = ac.lits[0];
        if (tl.is_eq != ul.is_eq) return 0;
        bool matched = false;
        if (!ul.is_eq) {
            if (arena_.sym_of(ul.lhs) != arena_.sym_of(tl.lhs)) return 0;
            FoSubst sub;
            matched = fo_match(arena_, ul.lhs, tl.lhs, sub);
        } else {
            FoSubst sub1;
            matched = fo_match(arena_, ul.lhs, tl.lhs, sub1) &&
                      fo_match(arena_, ul.rhs, tl.rhs, sub1);
            if (!matched && tl.lhs != tl.rhs) {
                FoSubst sub2;
                matched = fo_match(arena_, ul.lhs, tl.rhs, sub2) &&
                          fo_match(arena_, ul.rhs, tl.lhs, sub2);
            }
        }
        if (!matched) return 0;
        return (ul.positive == tl.positive) ? 1 : -1;
    }

    // Sound 2-literal Forward Subsumption Demodulation:
    // If active `L ∨ s = t` (with `ac.splits ⊆ cl.splits`) matches a subterm `u` in `cl.lits[lit_idx]`
    // with `sσ = u`, `u >_KBO tσ`, AND `Lσ` already appears as some OTHER literal `j != lit_idx` in `cl`,
    // rewrite `u -> tσ`!
    FoTermId sub_demod_term(FoTermId t, const FoClause& cl, size_t lit_idx,
                            bool& changed, uint32_t& steps) {
        if (steps == 0 || is_var(t)) return t;
        const FoSymId sym = arena_.sym_of(t);
        const uint32_t off = arena_.node(t).args_offset;
        const uint16_t ar = arena_.arity_of(t);
        if (ar > 0) {
            std::array<FoTermId, 8> small_args;
            std::vector<FoTermId> big_args;
            FoTermId* dst = nullptr;
            if (ar <= small_args.size()) {
                dst = small_args.data();
            } else {
                big_args.resize(ar);
                dst = big_args.data();
            }
            bool ach = false;
            for (uint16_t i = 0; i < ar; ++i) {
                FoTermId a = arena_.arg_at(off, i);
                FoTermId na = sub_demod_term(a, cl, lit_idx, ach, steps);
                dst[i] = na;
            }
            if (ach) {
                changed = true;
                t = arena_.mk_app(sym, std::span<const FoTermId>(dst, ar));
            }
        }
        if (steps == 0) return t;
        auto it = sub_demod_by_sym_.find(arena_.sym_of(t));
        if (it == sub_demod_by_sym_.end()) return t;
        for (const SubDemodRule& r : it->second) {
            const FoClause* ac = clauses_[r.cid].get();
            if (!ac || ac->is_dead || !ac->is_active || ac->is_frozen || ac == &cl) continue;
            if (!splits_subset(ac->splits, cl.splits)) continue;
            FoSubst sub;
            if (!fo_match(arena_, r.lhs, t, sub)) continue;
            FoTermId rhs_inst = fo_apply_match_subst(arena_, r.rhs, sub);
            if (rhs_inst == t || kbo_compare(arena_, t, rhs_inst) != KboOrd::GT) continue;
            // Verify side literal `Lσ` matches some literal `j != lit_idx` in `cl.lits`!
            const FoLit& side = ac->lits[1u - r.eq_idx];
            FoLit side_inst = side;
            side_inst.lhs = fo_apply_match_subst(arena_, side.lhs, sub);
            if (side.is_eq) {
                side_inst.rhs = fo_apply_match_subst(arena_, side.rhs, sub);
                orient_lit(arena_, side_inst);
            }
            bool side_present = false;
            for (size_t j = 0; j < cl.lits.size(); ++j) {
                if (j == lit_idx) continue;
                if (cl.lits[j] == side_inst) {
                    side_present = true;
                    break;
                }
            }
            if (side_present) {
                --steps;
                ++stats_.demodulations;
                changed = true;
                return rhs_inst;
            }
        }
        return t;
    }

    bool forward_simplify(FoClause& cl, bool& out_taut, bool& out_subsumed) {
        out_taut = false;
        out_subsumed = false;
        bool any_changed = false;
        std::vector<uint32_t> orig_splits = cl.splits;
        std::vector<FoLit> orig_lits = cl.lits;

        // 1. Forward Demodulation
        uint32_t steps = 128;
        std::vector<uint32_t> demod_splits = cl.splits;
        bool demod_changed = false;
        for (FoLit& l : cl.lits) {
            l.lhs = demodulate_term(l.lhs, demod_splits, demod_changed, steps);
            if (l.is_eq) {
                l.rhs = demodulate_term(l.rhs, demod_splits, demod_changed, steps);
            }
        }
        if (demod_changed) {
            any_changed = true;
            if (cfg_.enable_avatar && !splits_subset(demod_splits, orig_splits)) {
                uint32_t backup_id = alloc_clause(orig_lits, orig_splits, /*is_backup=*/true);
                clauses_[backup_id]->is_dead = true;
                // Watch ALL newly added splits so backup restores on the FIRST one that deactivates!
                for (uint32_t s : demod_splits) {
                    if (!std::binary_search(orig_splits.begin(), orig_splits.end(), s)) {
                        restore_on_deact_[s].push_back(backup_id);
                    }
                }
            }
            cl.splits = std::move(demod_splits);
            if (normalize_clause_lits(arena_, cl.lits)) {
                out_taut = true;
                return true;
            }
            if (cl.lits.empty()) return true;
        }

        // 1b. Forward Subsumption Demodulation (2-literal conditional rewrite rules, splits_subset only!)
        if (cl.lits.size() >= 2 && !sub_demod_by_sym_.empty()) {
            uint32_t sd_steps = 16;
            bool sd_changed = false;
            for (size_t li = 0; li < cl.lits.size() && sd_steps > 0; ++li) {
                cl.lits[li].lhs = sub_demod_term(cl.lits[li].lhs, cl, li, sd_changed, sd_steps);
                if (cl.lits[li].is_eq && sd_steps > 0) {
                    cl.lits[li].rhs = sub_demod_term(cl.lits[li].rhs, cl, li, sd_changed, sd_steps);
                }
            }
            if (sd_changed) {
                any_changed = true;
                if (normalize_clause_lits(arena_, cl.lits)) {
                    out_taut = true;
                    return true;
                }
                if (cl.lits.empty()) return true;
            }
        }

        // 2. Symbol-Indexed Forward Unit Subsumption & Unit Subsumption Resolution!
        auto check_unit_bucket = [&](const std::vector<uint32_t>& bucket, size_t lit_idx) -> int {
            const FoLit& tl = cl.lits[lit_idx];
            for (uint32_t aid : bucket) {
                const FoClause* ac = clauses_[aid].get();
                if (!ac || ac->is_dead || !ac->is_active || ac->is_frozen || ac == &cl) continue;
                if (!splits_subset(ac->splits, cl.splits)) continue;
                int m = match_unit_against_lit(*ac, tl);
                if (m != 0) return m;
            }
            return 0;
        };

        for (size_t i = 0; i < cl.lits.size(); ) {
            const FoLit& tl = cl.lits[i];
            int res = 0;
            if (!tl.is_eq) {
                if (auto it = unit_pred_by_sym_.find(arena_.sym_of(tl.lhs)); it != unit_pred_by_sym_.end()) {
                    res = check_unit_bucket(it->second, i);
                }
            } else {
                if (!is_var(tl.lhs)) {
                    if (auto it = unit_eq_by_sym_.find(arena_.sym_of(tl.lhs)); it != unit_eq_by_sym_.end()) {
                        res = check_unit_bucket(it->second, i);
                    }
                }
                if (res == 0 && !is_var(tl.rhs) &&
                    (is_var(tl.lhs) || arena_.sym_of(tl.rhs) != arena_.sym_of(tl.lhs))) {
                    if (auto it = unit_eq_by_sym_.find(arena_.sym_of(tl.rhs)); it != unit_eq_by_sym_.end()) {
                        res = check_unit_bucket(it->second, i);
                    }
                }
                if (res == 0 && !unit_eq_var_.empty()) {
                    res = check_unit_bucket(unit_eq_var_, i);
                }
            }
            if (res == 1) {
                ++stats_.subsumptions;
                out_subsumed = true;
                return any_changed;
            }
            if (res == -1) {
                cl.lits.erase(cl.lits.begin() + static_cast<std::ptrdiff_t>(i));
                any_changed = true;
                if (cl.lits.empty()) return true;
                continue;
            }
            ++i;
        }

        // 3. Feature-Vector & Rarest-Symbol Indexed Multi-Literal Forward Subsumption (lengths 2..6).
        if (cl.lits.size() >= 2 && cl.lits.size() <= 6 &&
            (!active_multi_by_sym_.empty() || !active_multi_nosym_.empty())) {
            const ClauseFV target_fv = compute_clause_fv(arena_, cl.lits);
            size_t sub_checks = 0;
            constexpr size_t kMaxSubChecks = 24;
            auto scan_bucket = [&](const std::vector<uint32_t>& bucket) -> bool {
                const size_t n = bucket.size();
                const size_t limit = std::min<size_t>(n, 192);
                for (size_t idx = 0; idx < limit; ++idx) {
                    uint32_t aid = bucket[n - 1 - idx];
                    const FoClause* ac = clauses_[aid].get();
                    if (!ac || ac->is_dead || !ac->is_active || ac->is_frozen || ac == &cl) continue;
                    if (!fv_subsumes_possible(ac->fv, target_fv)) continue;
                    if (!splits_subset(ac->splits, cl.splits)) continue;
                    if (++sub_checks > kMaxSubChecks) return false;
                    if (clause_subsumes(arena_, *ac, cl)) {
                        ++stats_.subsumptions;
                        out_subsumed = true;
                        return true;
                    }
                }
                return false;
            };

            std::array<FoSymId, 24> cl_syms{};
            size_t n_syms = 0;
            auto collect_fast = [&](auto& self, FoTermId t) -> void {
                if (is_var(t) || n_syms >= cl_syms.size()) return;
                FoSymId s = arena_.sym_of(t);
                bool seen = false;
                for (size_t i = 0; i < n_syms; ++i) {
                    if (cl_syms[i] == s) { seen = true; break; }
                }
                if (!seen && n_syms < cl_syms.size()) cl_syms[n_syms++] = s;
                const uint32_t off = arena_.node(t).args_offset;
                const uint16_t ar = arena_.arity_of(t);
                for (uint16_t i = 0; i < ar && n_syms < cl_syms.size(); ++i) {
                    self(self, arena_.arg_at(off, i));
                }
            };
            for (const FoLit& l : cl.lits) {
                collect_fast(collect_fast, l.lhs);
                if (l.is_eq) collect_fast(collect_fast, l.rhs);
            }
            for (size_t si = 0; si < n_syms; ++si) {
                if (sub_checks >= kMaxSubChecks) break;
                if (auto it = active_multi_by_sym_.find(cl_syms[si]); it != active_multi_by_sym_.end()) {
                    if (scan_bucket(it->second)) return any_changed;
                }
            }
            if (sub_checks < kMaxSubChecks && !active_multi_nosym_.empty()) {
                if (scan_bucket(active_multi_nosym_)) return any_changed;
            }
        }

        if (any_changed) {
            if (normalize_clause_lits(arena_, cl.lits)) {
                out_taut = true;
                return true;
            }
        }
        return any_changed;
    }

    // Reallocation-safe term rewriter for a single oriented unit rule `g_lhs -> g_rhs`.
    FoTermId rewrite_term_with_rule(FoTermId t, FoTermId g_lhs, FoTermId g_rhs, bool& rewritten) {
        if (is_var(t)) return t;
        const FoSymId sym = arena_.sym_of(t);
        const uint32_t off = arena_.node(t).args_offset;
        const uint16_t ar = arena_.arity_of(t);
        if (ar > 0) {
            std::array<FoTermId, 8> small_args;
            std::vector<FoTermId> big_args;
            FoTermId* dst = nullptr;
            if (ar <= small_args.size()) {
                dst = small_args.data();
            } else {
                big_args.resize(ar);
                dst = big_args.data();
            }
            bool ch = false;
            for (uint16_t i = 0; i < ar; ++i) {
                FoTermId a = arena_.arg_at(off, i);
                FoTermId na = rewrite_term_with_rule(a, g_lhs, g_rhs, rewritten);
                if (na != a) ch = true;
                dst[i] = na;
            }
            if (ch) {
                t = arena_.mk_app(sym, std::span<const FoTermId>(dst, ar));
            }
        }
        FoSubst sub;
        if (fo_match(arena_, g_lhs, t, sub)) {
            FoTermId ri = fo_apply_match_subst(arena_, g_rhs, sub);
            if (ri != t && kbo_compare(arena_, t, ri) == KboOrd::GT) {
                rewritten = true;
                ++stats_.demodulations;
                return ri;
            }
        }
        return t;
    }

    void backward_simplify(const FoClause& given,
                           std::vector<std::pair<std::vector<FoLit>, std::vector<uint32_t>>>& requeue) {
        const bool is_unit = (given.lits.size() == 1);
        const bool can_bwd_sub = (given.lits.size() <= 4);
        const bool can_bwd_demod_l =
            is_unit && given.lits[0].is_eq && given.lits[0].positive && !is_var(given.lits[0].lhs);
        const bool can_bwd_demod_r =
            is_unit && given.lits[0].is_eq && given.lits[0].positive && !given.is_oriented_unit_eq &&
            given.lits[0].lhs != given.lits[0].rhs && !is_var(given.lits[0].rhs) &&
            kbo_compare(arena_, given.lits[0].lhs, given.lits[0].rhs) == KboOrd::INCOMP;
        if (!can_bwd_sub && !can_bwd_demod_l && !can_bwd_demod_r) return;

        FoTermId g_lhs = (can_bwd_demod_l || can_bwd_demod_r) ? given.lits[0].lhs : kNullTerm;
        FoTermId g_rhs = (can_bwd_demod_l || can_bwd_demod_r) ? given.lits[0].rhs : kNullTerm;

        auto process_candidate = [&](uint32_t aid) {
            FoClause* ac = clauses_[aid].get();
            if (!ac || ac->is_dead || !ac->is_active || ac->is_frozen) return;
            if (!splits_subset(given.splits, ac->splits)) return;

            if (can_bwd_sub && fv_subsumes_possible(given.fv, ac->fv) &&
                clause_subsumes(arena_, given, *ac)) {
                ++stats_.subsumptions;
                ac->is_dead = true;
                ac->is_active = false;
                return;
            }
            // Backward Unit Subsumption Resolution: if unit `given` resolves against `¬L` in `ac`,
            // replace `ac` with the strictly smaller clause `ac \ {¬L}`!
            if (is_unit && ac->lits.size() >= 2) {
                bool resolved_any = false;
                std::vector<FoLit> kept;
                kept.reserve(ac->lits.size());
                for (const FoLit& tl : ac->lits) {
                    if (match_unit_against_lit(given, tl) == -1) {
                        resolved_any = true;
                    } else {
                        kept.push_back(tl);
                    }
                }
                if (resolved_any) {
                    ++stats_.subsumptions;
                    ac->is_dead = true;
                    ac->is_active = false;
                    requeue.emplace_back(std::move(kept), ac->splits);
                    return;
                }
            }
            if (can_bwd_demod_l || can_bwd_demod_r) {
                bool rewritten = false;
                std::vector<FoLit> nlits = ac->lits;
                for (FoLit& l : nlits) {
                    if (can_bwd_demod_l) {
                        l.lhs = rewrite_term_with_rule(l.lhs, g_lhs, g_rhs, rewritten);
                        if (l.is_eq) l.rhs = rewrite_term_with_rule(l.rhs, g_lhs, g_rhs, rewritten);
                    }
                    if (can_bwd_demod_r) {
                        l.lhs = rewrite_term_with_rule(l.lhs, g_rhs, g_lhs, rewritten);
                        if (l.is_eq) l.rhs = rewrite_term_with_rule(l.rhs, g_rhs, g_lhs, rewritten);
                    }
                }
                if (rewritten) {
                    ac->is_dead = true;
                    ac->is_active = false;
                    requeue.emplace_back(std::move(nlits), ac->splits);
                }
            }
        };

        // Pick symbol-indexed candidate bucket(s) instead of scanning ALL active clauses!
        size_t scanned = 0;
        if (can_bwd_demod_l && can_bwd_demod_r) {
            FoSymId sl = arena_.sym_of(g_lhs);
            FoSymId sr = arena_.sym_of(g_rhs);
            if (auto it = active_by_sym_.find(sl); it != active_by_sym_.end()) {
                for (uint32_t aid : it->second) {
                    if ((++scanned & 255u) == 0 && is_expired()) return;
                    process_candidate(aid);
                }
            }
            if (sr != sl) {
                if (auto it = active_by_sym_.find(sr); it != active_by_sym_.end()) {
                    for (uint32_t aid : it->second) {
                        if ((++scanned & 255u) == 0 && is_expired()) return;
                        process_candidate(aid);
                    }
                }
            }
            return;
        }

        // For oriented unit eq (`lhs -> rhs`), unit pred, negative unit eq, or 2-lit subsumption:
        // every matching active clause MUST contain every symbol of `given` -> pick the rarest symbol!
        std::vector<FoSymId> gsyms;
        for (const FoLit& l : given.lits) {
            arena_.collect_syms(l.lhs, gsyms);
            if (l.is_eq && !can_bwd_demod_l) arena_.collect_syms(l.rhs, gsyms);
        }
        if (!gsyms.empty()) {
            const std::vector<uint32_t>* best_bucket = nullptr;
            for (FoSymId s : gsyms) {
                auto it = active_by_sym_.find(s);
                if (it == active_by_sym_.end()) return; // No active clause contains required symbol!
                if (!best_bucket || it->second.size() < best_bucket->size()) {
                    best_bucket = &it->second;
                }
            }
            if (best_bucket) {
                const size_t scan_cap = is_unit ? best_bucket->size() : std::min<size_t>(best_bucket->size(), 384);
                const size_t bn = best_bucket->size();
                for (size_t idx = 0; idx < scan_cap; ++idx) {
                    if ((++scanned & 255u) == 0 && is_expired()) return;
                    process_candidate((*best_bucket)[bn - 1 - idx]);
                }
            }
            return;
        }

        // Fallback when `given` has only variables (e.g. `X = Y` or `X != Y`): scan all active.
        for (uint32_t aid : active_clauses_) {
            if ((++scanned & 255u) == 0 && is_expired()) return;
            process_candidate(aid);
        }
    }

    void compact_dead_indices() {
        auto is_live = [&](uint32_t cid) {
            const FoClause* c = clauses_[cid].get();
            return c && !c->is_dead && c->is_active && !c->is_frozen;
        };
        auto sweep_ids = [&](std::vector<uint32_t>& v) {
            v.erase(std::remove_if(v.begin(), v.end(), [&](uint32_t id) { return !is_live(id); }), v.end());
        };
        sweep_ids(active_clauses_);
        sweep_ids(active_multi_nosym_);
        sweep_ids(unit_eq_var_);
        for (auto& [_, v] : active_by_sym_) sweep_ids(v);
        for (auto& [_, v] : active_multi_by_sym_) sweep_ids(v);
        for (auto& [_, v] : unit_pred_by_sym_) sweep_ids(v);
        for (auto& [_, v] : unit_eq_by_sym_) sweep_ids(v);
        for (auto& [_, v] : sub_demod_by_sym_) {
            v.erase(std::remove_if(v.begin(), v.end(), [&](const SubDemodRule& r) { return !is_live(r.cid); }), v.end());
        }
        demod_tree_.compact([&](const DemodEntry& e) { return is_live(e.clause_id); });
        pos_pred_tree_.compact([&](const PredLitEntry& e) { return is_live(e.cid); });
        neg_pred_tree_.compact([&](const PredLitEntry& e) { return is_live(e.cid); });
        sup_from_tree_.compact([&](const SupFromEntry& e) { return is_live(e.cid); });
        sup_into_tree_.compact([&](const SubtermPos& p) { return is_live(p.cid); });
        sup_from_var_.erase(
            std::remove_if(sup_from_var_.begin(), sup_from_var_.end(),
                           [&](const SupFromEntry& e) { return !is_live(e.cid); }),
            sup_from_var_.end());
        for (auto& [_, v] : sup_into_by_sym_) {
            v.erase(std::remove_if(v.begin(), v.end(), [&](const SubtermPos& p) { return !is_live(p.cid); }), v.end());
        }
    }

    struct SupFromEntry {
        uint32_t cid = 0;
        uint32_t lit_idx = 0;
        TermSig sig;
        FoTermId from_lhs = kNullTerm;
        FoTermId from_rhs = kNullTerm;
    };

    struct SubtermPos {
        uint32_t cid = 0;
        uint32_t lit_idx = 0;
        bool in_rhs = false;
        TermSig sig;
        FoTermId subterm = kNullTerm;
        std::vector<uint16_t> path;
    };

    void index_subterms_of(uint32_t cid, uint32_t lit_idx, bool in_rhs,
                           FoTermId root, std::vector<uint16_t>& path) {
        if (is_var(root)) return;
        FoSymId sym = arena_.sym_of(root);
        SubtermPos pos{cid, lit_idx, in_rhs, compute_term_sig(arena_, root), root, path};
        sup_into_by_sym_[sym].push_back(pos);
        sup_into_tree_.insert(arena_, root, std::move(pos));
        auto args = arena_.args(root);
        for (uint16_t i = 0; i < args.size(); ++i) {
            path.push_back(i);
            index_subterms_of(cid, lit_idx, in_rhs, args[i], path);
            path.pop_back();
        }
    }

    void add_sup_from(uint32_t cid, uint32_t lit_idx, FoTermId from_l, FoTermId from_r) {
        SupFromEntry e{cid, lit_idx, compute_term_sig(arena_, from_l), from_l, from_r};
        if (is_var(from_l)) {
            sup_from_var_.push_back(e);
        } else {
            sup_from_tree_.insert(arena_, from_l, e);
        }
    }

    void activate_clause(uint32_t cid) {
        FoClause* c = clauses_[cid].get();
        c->is_active = true;
        active_clauses_.push_back(cid);

        std::vector<FoSymId> csyms;
        for (const FoLit& l : c->lits) {
            arena_.collect_syms(l.lhs, csyms);
            if (l.is_eq) arena_.collect_syms(l.rhs, csyms);
        }
        for (FoSymId s : csyms) active_by_sym_[s].push_back(cid);
        if (c->lits.size() == 1) {
            const FoLit& ul = c->lits[0];
            if (!ul.is_eq) {
                unit_pred_by_sym_[arena_.sym_of(ul.lhs)].push_back(cid);
            } else {
                if (is_var(ul.lhs) || is_var(ul.rhs)) {
                    unit_eq_var_.push_back(cid);
                } else {
                    FoSymId sl = arena_.sym_of(ul.lhs);
                    FoSymId sr = arena_.sym_of(ul.rhs);
                    unit_eq_by_sym_[sl].push_back(cid);
                    if (sr != sl) unit_eq_by_sym_[sr].push_back(cid);
                }
                // Insert into demodulation tree:
                //   - Oriented unit positive eq: `lhs -> rhs`
                //   - Unoriented unit positive eq: BOTH directions (encompassing demodulation:
                //     `demodulate_term` strictly enforces `kbo_compare(t, rhs_inst) == GT`!)
                if (ul.positive) {
                    if (c->is_oriented_unit_eq) {
                        if (!is_var(ul.lhs)) {
                            demod_tree_.insert(arena_, ul.lhs, DemodEntry{cid, ul.lhs, ul.rhs});
                        }
                    } else if (ul.lhs != ul.rhs) {
                        KboOrd o = kbo_compare(arena_, ul.lhs, ul.rhs);
                        if (o == KboOrd::INCOMP) {
                            if (!is_var(ul.lhs)) demod_tree_.insert(arena_, ul.lhs, DemodEntry{cid, ul.lhs, ul.rhs});
                            if (!is_var(ul.rhs)) demod_tree_.insert(arena_, ul.rhs, DemodEntry{cid, ul.rhs, ul.lhs});
                        }
                    }
                }
            }
        } else {
            // Index multi-literal clauses (lengths 2..8) under their single rarest symbol for
            // Feature-Vector forward subsumption!
            if (c->lits.size() <= 8) {
                if (csyms.empty()) {
                    active_multi_nosym_.push_back(cid);
                } else {
                    FoSymId rarest = csyms[0];
                    uint32_t min_f = arena_.sym_info(rarest).freq;
                    for (size_t si = 1; si < csyms.size(); ++si) {
                        uint32_t f = arena_.sym_info(csyms[si]).freq;
                        if (f < min_f) {
                            min_f = f;
                            rarest = csyms[si];
                        }
                    }
                    active_multi_by_sym_[rarest].push_back(cid);
                }
            }
            // Index 2-literal clauses containing a positive equality for Forward Subsumption Demodulation.
            if (c->lits.size() == 2) {
                for (uint32_t ei = 0; ei < 2; ++ei) {
                    const FoLit& el = c->lits[ei];
                    if (!el.is_eq || !el.positive || el.lhs == el.rhs) continue;
                    KboOrd o = kbo_compare(arena_, el.lhs, el.rhs);
                    if (o == KboOrd::GT && !is_var(el.lhs)) {
                        auto& b = sub_demod_by_sym_[arena_.sym_of(el.lhs)];
                        if (b.size() < 64) b.push_back(SubDemodRule{cid, ei, el.lhs, el.rhs});
                    } else if (o == KboOrd::INCOMP) {
                        if (!is_var(el.lhs)) {
                            auto& b = sub_demod_by_sym_[arena_.sym_of(el.lhs)];
                            if (b.size() < 64) b.push_back(SubDemodRule{cid, ei, el.lhs, el.rhs});
                        }
                        if (!is_var(el.rhs)) {
                            auto& b = sub_demod_by_sym_[arena_.sym_of(el.rhs)];
                            if (b.size() < 64) b.push_back(SubDemodRule{cid, ei, el.rhs, el.lhs});
                        }
                    }
                }
            }
        }

        std::vector<uint16_t> path;
        for (uint32_t li : c->eligible_lits) {
            const FoLit& l = c->lits[li];
            if (!l.is_eq) {
                auto& tree = l.positive ? pos_pred_tree_ : neg_pred_tree_;
                tree.insert(arena_, l.lhs, PredLitEntry{cid, li});
                auto args = arena_.args(l.lhs);
                for (uint16_t i = 0; i < args.size(); ++i) {
                    path.clear();
                    path.push_back(i);
                    index_subterms_of(cid, li, false, args[i], path);
                }
            } else {
                KboOrd ord = kbo_compare(arena_, l.lhs, l.rhs);
                if (l.positive) {
                    if (ord != KboOrd::LT) {
                        add_sup_from(cid, li, l.lhs, l.rhs);
                    }
                    if (ord != KboOrd::GT && l.lhs != l.rhs) {
                        add_sup_from(cid, li, l.rhs, l.lhs);
                    }
                }
                if (ord != KboOrd::LT) {
                    path.clear();
                    index_subterms_of(cid, li, false, l.lhs, path);
                }
                if (ord != KboOrd::GT && l.lhs != l.rhs) {
                    path.clear();
                    index_subterms_of(cid, li, true, l.rhs, path);
                }
            }
        }
    }

    // Perform Superposition of `from_c` (shifted bank 1) into `into_pos` (bank 0).
    void superpose_one(const FoClause& from_c, uint32_t from_li,
                       FoTermId from_l, FoTermId from_r,
                       const TermSig& from_sig,
                       const SubtermPos& into_pos,
                       std::vector<std::pair<std::vector<FoLit>, std::vector<uint32_t>>>& out) {
        const FoClause* into_c = clauses_[into_pos.cid].get();
        if (!into_c || into_c->is_dead || !into_c->is_active || into_c->is_frozen) return;
        if (is_var(into_pos.subterm)) return;

        // O(1) 3-slot term fingerprint filter before touching arena or unification!
        if (!sig_compatible(from_sig, into_pos.sig)) {
            return;
        }

        FoTermId fl_s = arena_.shift_vars(from_l, kBank1);
        FoSubst subst;
        if (!fo_unify(arena_, fl_s, into_pos.subterm, subst)) return;

        FoTermId fr_s = arena_.shift_vars(from_r, kBank1);
        FoTermId l_inst = fo_apply_subst(arena_, fl_s, subst);
        FoTermId r_inst = fo_apply_subst(arena_, fr_s, subst);
        KboOrd lr_ord = kbo_compare(arena_, l_inst, r_inst);
        if (lr_ord == KboOrd::LT || lr_ord == KboOrd::EQ) return;

        const FoLit& into_lit = into_c->lits[into_pos.lit_idx];
        FoLit new_lit = into_lit;
        if (into_lit.is_eq) {
            FoTermId s_inst = fo_apply_subst(arena_, into_lit.lhs, subst);
            FoTermId t_inst = fo_apply_subst(arena_, into_lit.rhs, subst);
            if (!into_pos.in_rhs) {
                KboOrd st_ord = kbo_compare(arena_, s_inst, t_inst);
                if (st_ord == KboOrd::LT || (into_lit.positive && st_ord == KboOrd::EQ)) return;
                FoTermId repl_lhs = arena_.replace_subterm_at(into_lit.lhs, into_pos.path, fr_s);
                new_lit.lhs = fo_apply_subst(arena_, repl_lhs, subst);
                new_lit.rhs = t_inst;
            } else {
                KboOrd ts_ord = kbo_compare(arena_, t_inst, s_inst);
                if (ts_ord == KboOrd::LT || (into_lit.positive && ts_ord == KboOrd::EQ)) return;
                FoTermId repl_rhs = arena_.replace_subterm_at(into_lit.rhs, into_pos.path, fr_s);
                new_lit.lhs = s_inst;
                new_lit.rhs = fo_apply_subst(arena_, repl_rhs, subst);
            }
        } else {
            FoTermId repl_atom = arena_.replace_subterm_at(into_lit.lhs, into_pos.path, fr_s);
            new_lit.lhs = fo_apply_subst(arena_, repl_atom, subst);
        }

        std::vector<FoLit> nlits;
        nlits.reserve(from_c.lits.size() + into_c->lits.size());
        nlits.push_back(new_lit);

        // Superposition literal maximality pruning (Bachmair-Ganzinger completeness-preserving):
        //   - In `from_c`: `from_litσ` must not be strictly KBO-dominated by any other literal of `from_cσ`.
        //   - In `into_c` (when no negative literal was uniquely selected, i.e. `eligible_lits.size() > 1`):
        //     `into_litσ` must not be strictly KBO-dominated by any other literal of `into_cσ`.
        const FoLit from_lit_inst{true, true, l_inst, r_inst};
        const bool check_into_max = (into_c->eligible_lits.size() > 1 && into_c->lits.size() > 1);
        FoLit into_lit_inst = into_lit;
        if (check_into_max) {
            into_lit_inst.lhs = fo_apply_subst(arena_, into_lit.lhs, subst);
            if (into_lit_inst.is_eq) {
                into_lit_inst.rhs = fo_apply_subst(arena_, into_lit.rhs, subst);
                orient_lit(arena_, into_lit_inst);
            }
        }

        for (size_t i = 0; i < from_c.lits.size(); ++i) {
            if (i == from_li) continue;
            FoLit fl = from_c.lits[i];
            fl.lhs = fo_apply_subst(arena_, arena_.shift_vars(fl.lhs, kBank1), subst);
            if (fl.is_eq) {
                fl.rhs = fo_apply_subst(arena_, arena_.shift_vars(fl.rhs, kBank1), subst);
                orient_lit(arena_, fl);
            }
            if (lit_kbo_compare(arena_, fl, from_lit_inst) == KboOrd::GT) return;
            nlits.push_back(fl);
        }
        for (size_t i = 0; i < into_c->lits.size(); ++i) {
            if (i == into_pos.lit_idx) continue;
            FoLit il = into_c->lits[i];
            il.lhs = fo_apply_subst(arena_, il.lhs, subst);
            if (il.is_eq) {
                il.rhs = fo_apply_subst(arena_, il.rhs, subst);
                orient_lit(arena_, il);
            }
            if (check_into_max && lit_kbo_compare(arena_, il, into_lit_inst) == KboOrd::GT) return;
            nlits.push_back(il);
        }
        out.emplace_back(std::move(nlits), merge_splits(from_c.splits, into_c->splits));
    }

    // O(1) pre-check: could ANY active unit (or ER) possibly resolve `lit`?
    bool has_potential_unit_for(const FoLit& lit) const noexcept {
        if (!lit.is_eq) {
            auto it = unit_pred_by_sym_.find(arena_.sym_of(lit.lhs));
            return it != unit_pred_by_sym_.end() && !it->second.empty();
        }
        if (!lit.positive) return true; // ER can resolve negative equalities
        if (!unit_eq_var_.empty()) return true;
        if (!is_var(lit.lhs)) {
            if (auto it = unit_eq_by_sym_.find(arena_.sym_of(lit.lhs)); it != unit_eq_by_sym_.end() && !it->second.empty())
                return true;
        }
        if (!is_var(lit.rhs)) {
            if (auto it = unit_eq_by_sym_.find(arena_.sym_of(lit.rhs)); it != unit_eq_by_sym_.end() && !it->second.empty())
                return true;
        }
        return false;
    }

    // Gather live active unit clauses complementary to `lit` (capped for bounded UR-Resolution).
    void gather_complementary_units(const FoLit& lit, std::vector<uint32_t>& out_units) const {
        out_units.clear();
        constexpr size_t kCap = 24;
        auto push_from = [&](const std::vector<uint32_t>& bucket, const TermSig* lsig) {
            const size_t n = bucket.size();
            const size_t lim = std::min<size_t>(n, 64);
            for (size_t i = 0; i < lim && out_units.size() < kCap; ++i) {
                uint32_t uid = bucket[n - 1 - i];
                const FoClause* uc = clauses_[uid].get();
                if (!uc || uc->is_dead || !uc->is_active || uc->is_frozen) continue;
                const FoLit& ul = uc->lits[0];
                if (ul.is_eq != lit.is_eq || ul.positive == lit.positive) continue;
                if (lsig && !ul.is_eq) {
                    if (!sig_compatible(*lsig, compute_term_sig(arena_, ul.lhs))) continue;
                }
                out_units.push_back(uid);
            }
        };
        if (!lit.is_eq) {
            if (auto it = unit_pred_by_sym_.find(arena_.sym_of(lit.lhs)); it != unit_pred_by_sym_.end()) {
                TermSig lsig = compute_term_sig(arena_, lit.lhs);
                push_from(it->second, &lsig);
            }
        } else {
            if (!is_var(lit.lhs)) {
                if (auto it = unit_eq_by_sym_.find(arena_.sym_of(lit.lhs)); it != unit_eq_by_sym_.end()) {
                    push_from(it->second, nullptr);
                }
            }
            if (out_units.size() < kCap && !is_var(lit.rhs) &&
                (is_var(lit.lhs) || arena_.sym_of(lit.rhs) != arena_.sym_of(lit.lhs))) {
                if (auto it = unit_eq_by_sym_.find(arena_.sym_of(lit.rhs)); it != unit_eq_by_sym_.end()) {
                    push_from(it->second, nullptr);
                }
            }
            if (out_units.size() < kCap && !unit_eq_var_.empty()) {
                push_from(unit_eq_var_, nullptr);
            }
        }
    }

    // Bounded Unit-Resulting Resolution on `c` (`2 <= c.lits.size() <= 5`).
    // If `pinned_lit >= 0`, `c.lits[pinned_lit]` is resolved by `pinned_unit` (not yet in index or already active).
    void run_ur_on_clause(const FoClause& c,
                          int pinned_lit,
                          const FoClause* pinned_unit,
                          std::vector<std::pair<std::vector<FoLit>, std::vector<uint32_t>>>& out,
                          size_t max_out) {
        const size_t k = c.lits.size();
        if (k < 2 || k > 4 || out.size() >= max_out) return;

        // O(1) feasibility check: at most ONE literal may lack potential unit partners!
        size_t missing = 0;
        for (size_t i = 0; i < k; ++i) {
            if (static_cast<int>(i) == pinned_lit) continue;
            if (!has_potential_unit_for(c.lits[i])) {
                if (++missing > 1) return;
            }
        }

        std::array<std::vector<uint32_t>, 5> cands;
        std::array<bool, 5> can_er{};
        size_t empty_cnt = 0;
        for (size_t i = 0; i < k; ++i) {
            if (static_cast<int>(i) == pinned_lit) continue;
            can_er[i] = (c.lits[i].is_eq && !c.lits[i].positive);
            gather_complementary_units(c.lits[i], cands[i]);
            if (cands[i].empty() && !can_er[i]) {
                if (++empty_cnt > 1) return;
            }
        }

        uint32_t steps_left = 96;
        for (size_t keep_idx = 0; keep_idx < k; ++keep_idx) {
            if (static_cast<int>(keep_idx) == pinned_lit) continue;
            if (out.size() >= max_out || steps_left == 0 || is_expired()) return;

            std::vector<size_t> order;
            order.reserve(k - 1);
            bool feasible = true;
            for (size_t i = 0; i < k; ++i) {
                if (i == keep_idx) continue;
                if (static_cast<int>(i) == pinned_lit) {
                    order.push_back(i);
                    continue;
                }
                if (cands[i].empty() && !can_er[i]) {
                    feasible = false;
                    break;
                }
                order.push_back(i);
            }
            if (!feasible) continue;

            // Fail-first ordering: pinned literal first, then smallest unit candidate list.
            std::sort(order.begin(), order.end(), [&](size_t a, size_t b) {
                size_t sa = (static_cast<int>(a) == pinned_lit) ? 0u : (cands[a].size() + (can_er[a] ? 1u : 0u));
                size_t sb = (static_cast<int>(b) == pinned_lit) ? 0u : (cands[b].size() + (can_er[b] ? 1u : 0u));
                return sa < sb;
            });

            FoSubst subst;
            auto dfs = [&](auto& self, size_t pos, const std::vector<uint32_t>& cur_splits) -> void {
                if (out.size() >= max_out || steps_left == 0 || is_expired()) return;
                if (pos == order.size()) {
                    FoLit res = c.lits[keep_idx];
                    res.lhs = fo_apply_subst(arena_, res.lhs, subst);
                    if (res.is_eq) res.rhs = fo_apply_subst(arena_, res.rhs, subst);
                    out.emplace_back(std::vector<FoLit>{res}, cur_splits);
                    ++stats_.ur_resolutions;
                    return;
                }
                const size_t li = order[pos];
                const FoLit& clit = c.lits[li];
                const uint16_t bank = static_cast<uint16_t>((pos + 1u) * 4096u);
                const size_t saved = subst.size();

                auto try_unit = [&](const FoClause& uc) {
                    if (out.size() >= max_out || steps_left == 0) return;
                    --steps_left;
                    const FoLit& ul = uc.lits[0];
                    if (ul.is_eq != clit.is_eq || ul.positive == clit.positive) return;
                    if (!clit.is_eq) {
                        FoTermId ul_s = arena_.shift_vars(ul.lhs, bank);
                        if (fo_unify(arena_, clit.lhs, ul_s, subst)) {
                            self(self, pos + 1, merge_splits(cur_splits, uc.splits));
                        }
                        subst.truncate(saved);
                    } else {
                        FoTermId ul_l = arena_.shift_vars(ul.lhs, bank);
                        FoTermId ul_r = arena_.shift_vars(ul.rhs, bank);
                        if (fo_unify(arena_, clit.lhs, ul_l, subst) &&
                            fo_unify(arena_, clit.rhs, ul_r, subst)) {
                            self(self, pos + 1, merge_splits(cur_splits, uc.splits));
                        }
                        subst.truncate(saved);
                        if (ul.lhs != ul.rhs && out.size() < max_out && steps_left > 0) {
                            if (fo_unify(arena_, clit.lhs, ul_r, subst) &&
                                fo_unify(arena_, clit.rhs, ul_l, subst)) {
                                self(self, pos + 1, merge_splits(cur_splits, uc.splits));
                            }
                            subst.truncate(saved);
                        }
                    }
                };

                if (static_cast<int>(li) == pinned_lit) {
                    try_unit(*pinned_unit);
                    return;
                }
                if (can_er[li]) {
                    --steps_left;
                    if (fo_unify(arena_, clit.lhs, clit.rhs, subst)) {
                        self(self, pos + 1, cur_splits);
                    }
                    subst.truncate(saved);
                }
                for (uint32_t uid : cands[li]) {
                    if (out.size() >= max_out || steps_left == 0) break;
                    const FoClause* uc = clauses_[uid].get();
                    if (!uc || uc->is_dead || !uc->is_active || uc->is_frozen) continue;
                    try_unit(*uc);
                }
            };
            dfs(dfs, 0, c.splits);
        }
    }

    void generate_ur_resolution(const FoClause& g,
                                std::vector<std::pair<std::vector<FoLit>, std::vector<uint32_t>>>& out) {
        if (!cfg_.enable_ur_resolution) return;
        const size_t before = out.size();
        if (g.lits.size() >= 2 && g.lits.size() <= 4) {
            run_ur_on_clause(g, -1, nullptr, out, before + 24);
        } else if (g.lits.size() == 1) {
            // Unit `g` just activated: trigger UR-Resolution on active 2..4-lit clauses containing `g`'s top symbol.
            const FoLit& ul = g.lits[0];
            FoSymId key_sym = UINT32_MAX;
            if (!ul.is_eq) {
                key_sym = arena_.sym_of(ul.lhs);
            } else if (!is_var(ul.lhs)) {
                key_sym = arena_.sym_of(ul.lhs);
            } else if (!is_var(ul.rhs)) {
                key_sym = arena_.sym_of(ul.rhs);
            }
            if (key_sym == UINT32_MAX) return;
            auto it = active_by_sym_.find(key_sym);
            if (it == active_by_sym_.end()) return;
            const auto& bucket = it->second;
            const size_t n = bucket.size();
            const size_t lim = std::min<size_t>(n, 32);
            const size_t max_out = before + 16;
            for (size_t idx = 0; idx < lim && out.size() < max_out; ++idx) {
                if ((idx & 15u) == 0 && is_expired()) return;
                uint32_t cid = bucket[n - 1 - idx];
                if (cid == g.id) continue;
                const FoClause* ac = clauses_[cid].get();
                if (!ac || ac->is_dead || !ac->is_active || ac->is_frozen) continue;
                if (ac->lits.size() < 2 || ac->lits.size() > 4) continue;
                for (size_t li = 0; li < ac->lits.size() && out.size() < max_out; ++li) {
                    const FoLit& al = ac->lits[li];
                    if (al.is_eq != ul.is_eq || al.positive == ul.positive) continue;
                    if (!al.is_eq && arena_.sym_of(al.lhs) != key_sym) continue;
                    run_ur_on_clause(*ac, static_cast<int>(li), &g, out, max_out);
                }
            }
        }
    }

    void generate_inferences(const FoClause& g,
                             std::vector<std::pair<std::vector<FoLit>, std::vector<uint32_t>>>& out) {
        constexpr size_t kMaxOutFrom = 2048;
        constexpr size_t kMaxOutTotal = 4096;

        // 0. UR-Resolution (Unit-Resulting Resolution) — jumps straight to unit clauses!
        generate_ur_resolution(g, out);
        if (is_expired()) return;

        // 1. Equality Resolution on `g`: `s != t ∨ C` -> `Cσ`
        //    For 2-literal clauses, also try ER on non-selected negative equalities
        //    (e.g. `P(x, y) ∨ f(x) != f(y)` -> unit `P(x, x)`): produces at most one
        //    unit clause with zero superposition blowup while preserving reflexivity
        //    derivations when smart selection prefers the positive literal.
        auto try_eq_res = [&](uint32_t li) {
            const FoLit& l = g.lits[li];
            if (!l.is_eq || l.positive) return;
            FoSubst subst;
            if (fo_unify(arena_, l.lhs, l.rhs, subst)) {
                std::vector<FoLit> nlits;
                nlits.reserve(g.lits.size() - 1);
                for (size_t i = 0; i < g.lits.size(); ++i) {
                    if (i == li) continue;
                    FoLit ol = g.lits[i];
                    ol.lhs = fo_apply_subst(arena_, ol.lhs, subst);
                    if (ol.is_eq) ol.rhs = fo_apply_subst(arena_, ol.rhs, subst);
                    nlits.push_back(ol);
                }
                out.emplace_back(std::move(nlits), g.splits);
            }
        };
        if (g.lits.size() == 2) {
            try_eq_res(0);
            try_eq_res(1);
        } else {
            for (uint32_t li : g.eligible_lits) {
                try_eq_res(li);
            }
        }

        // 2. Equality Factoring & Ordered Positive Predicate Factoring on `g`
        if (g.lits.size() >= 2) {
            for (uint32_t li : g.eligible_lits) {
                const FoLit& l1 = g.lits[li];
                if (!l1.positive) continue;

                if (!l1.is_eq) {
                    // Ordered Positive Predicate Factoring: `P(s) ∨ P(t) ∨ C` -> `(P(s) ∨ C)σ`
                    const FoSymId psym = arena_.sym_of(l1.lhs);
                    for (size_t lj = 0; lj < g.lits.size(); ++lj) {
                        if (lj == li) continue;
                        const FoLit& l2 = g.lits[lj];
                        if (l2.is_eq || !l2.positive || arena_.sym_of(l2.lhs) != psym) continue;
                        FoSubst subst;
                        if (!fo_unify(arena_, l1.lhs, l2.lhs, subst)) continue;
                        std::vector<FoLit> nlits;
                        nlits.reserve(g.lits.size() - 1);
                        for (size_t k = 0; k < g.lits.size(); ++k) {
                            if (k == lj) continue;
                            FoLit ol = g.lits[k];
                            ol.lhs = fo_apply_subst(arena_, ol.lhs, subst);
                            if (ol.is_eq) ol.rhs = fo_apply_subst(arena_, ol.rhs, subst);
                            nlits.push_back(ol);
                        }
                        out.emplace_back(std::move(nlits), g.splits);
                    }
                    continue;
                }

                // Equality Factoring
                KboOrd o1 = kbo_compare(arena_, l1.lhs, l1.rhs);
                for (size_t lj = 0; lj < g.lits.size(); ++lj) {
                    if (lj == li) continue;
                    const FoLit& l2 = g.lits[lj];
                    if (!l2.is_eq || !l2.positive) continue;
                    auto try_ef = [&](FoTermId a1, FoTermId b1, FoTermId a2, FoTermId b2) {
                        FoSubst subst;
                        if (!fo_unify(arena_, a1, a2, subst)) return;
                        FoTermId a1s = fo_apply_subst(arena_, a1, subst);
                        FoTermId b1s = fo_apply_subst(arena_, b1, subst);
                        if (kbo_compare(arena_, a1s, b1s) == KboOrd::LT) return;
                        std::vector<FoLit> nlits;
                        nlits.reserve(g.lits.size());
                        nlits.push_back(FoLit{false, true, b1s, fo_apply_subst(arena_, b2, subst)});
                        for (size_t k = 0; k < g.lits.size(); ++k) {
                            if (k == li) continue;
                            FoLit ol = g.lits[k];
                            ol.lhs = fo_apply_subst(arena_, ol.lhs, subst);
                            if (ol.is_eq) ol.rhs = fo_apply_subst(arena_, ol.rhs, subst);
                            nlits.push_back(ol);
                        }
                        out.emplace_back(std::move(nlits), g.splits);
                    };
                    if (o1 != KboOrd::LT) {
                        try_ef(l1.lhs, l1.rhs, l2.lhs, l2.rhs);
                        if (l2.lhs != l2.rhs) try_ef(l1.lhs, l1.rhs, l2.rhs, l2.lhs);
                    }
                    if (o1 != KboOrd::GT && l1.lhs != l1.rhs) {
                        try_ef(l1.rhs, l1.lhs, l2.lhs, l2.rhs);
                        if (l2.lhs != l2.rhs) try_ef(l1.rhs, l1.lhs, l2.rhs, l2.lhs);
                    }
                }
            }
        }

        // 3. Binary Resolution between `g` and Active predicate literals (via Discrimination Tree!)
        std::vector<PredLitEntry> pred_cands;
        for (uint32_t li : g.eligible_lits) {
            const FoLit& l = g.lits[li];
            if (l.is_eq) continue;
            const auto& opp_tree = l.positive ? neg_pred_tree_ : pos_pred_tree_;
            pred_cands.clear();
            opp_tree.query_unifiable(arena_, l.lhs, pred_cands, kMaxOutFrom);
            if (pred_cands.empty()) continue;
            FoTermId gl_s = arena_.shift_vars(l.lhs, kBank1);
            size_t step = 0;
            for (const PredLitEntry& pe : pred_cands) {
                if ((++step & 255u) == 0 && is_expired()) return;
                const FoClause* pc = clauses_[pe.cid].get();
                if (!pc || pc->is_dead || !pc->is_active || pc->is_frozen) continue;
                FoSubst subst;
                if (!fo_unify(arena_, gl_s, pc->lits[pe.lit_idx].lhs, subst)) continue;
                std::vector<FoLit> nlits;
                nlits.reserve(g.lits.size() + pc->lits.size() - 2);
                for (size_t i = 0; i < g.lits.size(); ++i) {
                    if (i == li) continue;
                    FoLit ol = g.lits[i];
                    ol.lhs = fo_apply_subst(arena_, arena_.shift_vars(ol.lhs, kBank1), subst);
                    if (ol.is_eq) ol.rhs = fo_apply_subst(arena_, arena_.shift_vars(ol.rhs, kBank1), subst);
                    nlits.push_back(ol);
                }
                for (size_t i = 0; i < pc->lits.size(); ++i) {
                    if (i == pe.lit_idx) continue;
                    FoLit ol = pc->lits[i];
                    ol.lhs = fo_apply_subst(arena_, ol.lhs, subst);
                    if (ol.is_eq) ol.rhs = fo_apply_subst(arena_, ol.rhs, subst);
                    nlits.push_back(ol);
                }
                out.emplace_back(std::move(nlits), merge_splits(g.splits, pc->splits));
                if (out.size() >= kMaxOutFrom) break;
            }
        }
        if (is_expired()) return;

        // 4A. Superposition FROM `g` INTO Active (via Discrimination Tree for non-variable LHS!)
        std::vector<SubtermPos> into_cands;
        for (uint32_t li : g.eligible_lits) {
            const FoLit& l = g.lits[li];
            if (!l.is_eq || !l.positive) continue;
            KboOrd ord = kbo_compare(arena_, l.lhs, l.rhs);
            auto do_from = [&](FoTermId fl, FoTermId fr) {
                const TermSig f_sig = compute_term_sig(arena_, fl);
                size_t step = 0;
                if (is_var(fl)) {
                    FoSortId vs = var_sort(fl);
                    for (const auto& [sym, vec] : sup_into_by_sym_) {
                        if (arena_.sym_info(sym).ret_sort != vs) continue;
                        for (const auto& pos : vec) {
                            if ((++step & 255u) == 0 && is_expired()) return;
                            superpose_one(g, li, fl, fr, f_sig, pos, out);
                            if (out.size() >= kMaxOutFrom) return;
                        }
                    }
                } else {
                    into_cands.clear();
                    sup_into_tree_.query_unifiable(arena_, fl, into_cands, kMaxOutFrom);
                    for (const auto& pos : into_cands) {
                        if ((++step & 255u) == 0 && is_expired()) return;
                        superpose_one(g, li, fl, fr, f_sig, pos, out);
                        if (out.size() >= kMaxOutFrom) return;
                    }
                }
            };
            if (ord != KboOrd::LT) do_from(l.lhs, l.rhs);
            if (ord != KboOrd::GT && l.lhs != l.rhs) do_from(l.rhs, l.lhs);
        }
        if (is_expired() || out.size() >= kMaxOutTotal) return;

        // 4B. Superposition FROM Active INTO `g` (via Discrimination Tree!)
        std::vector<SubtermPos> g_positions;
        auto collect_g_pos = [&](auto& self, uint32_t li, bool in_rhs,
                                 FoTermId root, std::vector<uint16_t>& path) -> void {
            if (is_var(root)) return;
            g_positions.push_back(
                SubtermPos{g.id, li, in_rhs, compute_term_sig(arena_, root), root, path});
            auto args = arena_.args(root);
            for (uint16_t i = 0; i < args.size(); ++i) {
                path.push_back(i);
                self(self, li, in_rhs, args[i], path);
                path.pop_back();
            }
        };
        std::vector<uint16_t> path;
        for (uint32_t li : g.eligible_lits) {
            const FoLit& l = g.lits[li];
            if (!l.is_eq) {
                auto args = arena_.args(l.lhs);
                for (uint16_t i = 0; i < args.size(); ++i) {
                    path.clear();
                    path.push_back(i);
                    collect_g_pos(collect_g_pos, li, false, args[i], path);
                }
            } else {
                KboOrd ord = kbo_compare(arena_, l.lhs, l.rhs);
                if (ord != KboOrd::LT) {
                    path.clear();
                    collect_g_pos(collect_g_pos, li, false, l.lhs, path);
                }
                if (ord != KboOrd::GT && l.lhs != l.rhs) {
                    path.clear();
                    collect_g_pos(collect_g_pos, li, true, l.rhs, path);
                }
            }
        }
        std::vector<SupFromEntry> from_cands;
        size_t step = 0;
        for (const SubtermPos& pos : g_positions) {
            from_cands.clear();
            sup_from_tree_.query_unifiable(arena_, pos.subterm, from_cands, kMaxOutTotal);
            for (const SupFromEntry& fe : from_cands) {
                if ((++step & 255u) == 0 && is_expired()) return;
                if (fe.cid == g.id) continue; // Already computed in 4A!
                const FoClause* fc = clauses_[fe.cid].get();
                if (!fc || fc->is_dead || !fc->is_active || fc->is_frozen) continue;
                superpose_one(*fc, fe.lit_idx, fe.from_lhs, fe.from_rhs, fe.sig, pos, out);
                if (out.size() >= kMaxOutTotal) return;
            }
            FoSortId psort = arena_.sort_of(pos.subterm);
            for (const SupFromEntry& fe : sup_from_var_) {
                if ((++step & 255u) == 0 && is_expired()) return;
                if (fe.cid == g.id) continue; // Already computed in 4A!
                if (var_sort(fe.from_lhs) != psort) continue;
                const FoClause* fc = clauses_[fe.cid].get();
                if (!fc || fc->is_dead || !fc->is_active || fc->is_frozen) continue;
                superpose_one(*fc, fe.lit_idx, fe.from_lhs, fe.from_rhs, fe.sig, pos, out);
                if (out.size() >= kMaxOutTotal) return;
            }
        }
    }

    FoTermArena& arena_;
    const FoConfig& cfg_;
    FoStats& stats_;
    TimeoutHandler* timeout_;
    TimeoutHandler* parent_timeout_;
    FoAvatar avatar_;

    std::vector<std::unique_ptr<FoClause>> clauses_;
    std::vector<uint32_t> age_q_;
    size_t age_head_ = 0;
    std::priority_queue<WeightItem, std::vector<WeightItem>, std::greater<WeightItem>> weight_q_;

    std::vector<uint32_t> active_clauses_;
    std::unordered_map<FoSymId, std::vector<uint32_t>> active_multi_by_sym_;
    std::vector<uint32_t> active_multi_nosym_;
    std::unordered_map<FoSymId, std::vector<uint32_t>> active_by_sym_;

    // Lightweight Ground Congruence Closure & Ground Global Subsumption over unconditional clauses.
    FoGroundCC ground_cc_;
    FoGlobalSubsumption global_sub_;
    std::vector<DemodEntry> demod_cands_;

    // LRS (Limited Resource Strategy) state.
    std::chrono::steady_clock::time_point slice_start_{};
    int64_t slice_budget_ms_ = 0;
    uint32_t lrs_weight_limit_ = 140;
    uint32_t recent_given_weight_ = 12;
    bool lrs_dropped_any_ = false;

    // Symbol-indexed active unit clauses for fast forward unit subsumption & resolution.
    std::unordered_map<FoSymId, std::vector<uint32_t>> unit_pred_by_sym_;
    std::unordered_map<FoSymId, std::vector<uint32_t>> unit_eq_by_sym_;
    std::vector<uint32_t> unit_eq_var_;

    // 2-literal active clauses indexed for Forward Subsumption Demodulation.
    std::unordered_map<FoSymId, std::vector<SubDemodRule>> sub_demod_by_sym_;

    // Alpha-canonical duplicate clause table: hash(lits) -> clause IDs.
    std::unordered_map<uint64_t, std::vector<uint32_t>> seen_clauses_;

    // Discrimination tree indices for Demodulation, Superposition, and Binary Resolution.
    FoDiscTree<DemodEntry> demod_tree_;
    FoDiscTree<SupFromEntry> sup_from_tree_;
    std::vector<SupFromEntry> sup_from_var_;
    FoDiscTree<SubtermPos> sup_into_tree_;
    std::unordered_map<FoSymId, std::vector<SubtermPos>> sup_into_by_sym_;
    FoDiscTree<PredLitEntry> pos_pred_tree_;
    FoDiscTree<PredLitEntry> neg_pred_tree_;

    // AVATAR bookkeeping
    std::unordered_map<uint32_t, std::vector<uint32_t>> clauses_by_comp_;
    std::unordered_map<uint32_t, std::vector<uint32_t>> frozen_by_comp_;
    std::unordered_map<uint32_t, std::vector<uint32_t>> restore_on_deact_;
    std::unordered_set<uint32_t> comp_seeded_;
    bool saturated_ = false;
};

} // namespace

LBool FoSolver::solve(Theory& th,
                      std::span<Term* const> assertions,
                      bool enable_sine,
                      TimeoutHandler* timeout) {
    stats_ = FoStats{};
    if (assertions.empty()) return LBool::UNKNOWN;

    FoTermArena arena;
    FoClausifyResult cr = clausify_for_fo(th, assertions, arena);
    if (!cr.eligible) return LBool::UNKNOWN;
    if (cr.trivially_unsat) {
        stats_.unsat_proved = true;
        return LBool::UNSAT;
    }
    if (cr.clauses.empty()) return LBool::UNKNOWN;

    FoConfig eff_cfg = cfg_;
    if (enable_sine) eff_cfg.enable_sine = true;

    std::unordered_set<uint32_t> seed_set(cr.seed_clauses.begin(), cr.seed_clauses.end());

    // Time-sliced multi-stage SInE when enabled: try a tight fast slice first, then medium slice,
    // preserving budget for automatic full-clause-set fallback if SInE drops a needed axiom!
    if (eff_cfg.enable_sine) {
        struct SineStage {
            double tol;
            uint32_t depth;
            uint64_t given_cap;
            int64_t time_pct;
            int64_t max_ms;
        };
        const std::array<SineStage, 2> stages{{
            {1.2, 4u, std::min<uint64_t>(2500, eff_cfg.max_given_clauses / 6), 25, 450},
            {eff_cfg.sine_tolerance, eff_cfg.sine_depth, eff_cfg.max_given_clauses / 3, 35, 650},
        }};
        size_t prev_filtered_size = 0;
        for (const auto& st : stages) {
            if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;
            std::vector<std::vector<FoLit>> sine_clauses;
            std::vector<uint32_t> sine_seed_vec;
            if (apply_sine_filter(arena, cr.clauses, cr.seed_clauses, sine_clauses,
                                  sine_seed_vec, st.tol, st.depth)) {
                if (sine_clauses.size() == prev_filtered_size) continue;
                prev_filtered_size = sine_clauses.size();
                std::unordered_set<uint32_t> sine_seeds(sine_seed_vec.begin(), sine_seed_vec.end());
                TimeoutHandler stage_to;
                if (timeout && timeout->has_timeout()) {
                    int64_t rem = timeout->remaining_ms();
                    int64_t slice = std::min<int64_t>(st.max_ms, std::max<int64_t>(60, (rem * st.time_pct) / 100));
                    stage_to.set_timeout_ms(std::min<int64_t>(rem, slice));
                } else {
                    stage_to.set_timeout_ms(st.max_ms);
                }
                SaturationEngine sine_eng(arena, eff_cfg, stats_, &stage_to, timeout);
                if (sine_eng.init(sine_clauses, sine_seeds)) {
                    return LBool::UNSAT;
                }
                if (sine_eng.run(st.given_cap) == LBool::UNSAT) {
                    return LBool::UNSAT;
                }
            }
        }
        if (timeout && timeout->is_termination_requested()) {
            return LBool::UNKNOWN;
        }
    }

    // Multi-strategy Vampire-style portfolio slicing inside FoSolver::solve():
    //   Slice 1 (~32%): Classic negative selection + InvFreq KBO (fastest on Horn/forward-chaining/SMT UF).
    //   Slice 2 (~34%): Smart KBO-aware selection + InvFreq KBO (best on definitional/Sledgehammer problems).
    //   Slice 3 (~34%): Optional SInE focus on large (>150) clause sets, then ReverseArity + LPO diversification!
    auto run_slice = [&](const FoConfig& scfg,
                         const std::vector<std::vector<FoLit>>& cl_vec,
                         const std::unordered_set<uint32_t>& sset,
                         PrecOrder prec_mode,
                         TermOrdering ord_mode,
                         uint64_t given_cap,
                         int64_t slice_ms,
                         bool& out_saturated) -> LBool {
        arena.set_ordering(ord_mode);
        arena.assign_kbo_precedences(prec_mode);
        TimeoutHandler slice_to;
        TimeoutHandler* use_to = timeout;
        TimeoutHandler* parent_to = nullptr;
        if (slice_ms > 0) {
            slice_to.set_timeout_ms(slice_ms);
            use_to = &slice_to;
            parent_to = timeout;
        }
        SaturationEngine eng(arena, scfg, stats_, use_to, parent_to);
        if (eng.init(cl_vec, sset)) {
            return LBool::UNSAT;
        }
        LBool r = eng.run(given_cap);
        out_saturated = eng.saturated();
        return r;
    };

    if (timeout && timeout->has_timeout() && timeout->remaining_ms() >= 250) {
        const int64_t total_rem = timeout->remaining_ms();

        // Slice 1 (45%): Classic negative selection + InvFreq KBO
        {
            FoConfig c1 = eff_cfg;
            c1.smart_selection = false;
            c1.age_weight_ratio = 5;
            bool sat1 = false;
            int64_t ms1 = std::max<int64_t>(80, (total_rem * 45) / 100);
            if (run_slice(c1, cr.clauses, seed_set, PrecOrder::InvFreq, TermOrdering::KBO,
                          eff_cfg.max_given_clauses, ms1, sat1) == LBool::UNSAT) {
                return LBool::UNSAT;
            }
            if (sat1 || timeout->is_termination_requested()) return LBool::UNKNOWN;
        }

        // Slice 2 (30% of total): Smart KBO selection + InvFreq KBO
        {
            int64_t rem = timeout->remaining_ms();
            if (rem <= 20) return LBool::UNKNOWN;
            FoConfig c2 = eff_cfg;
            c2.smart_selection = true;
            c2.age_weight_ratio = 4;
            bool sat2 = false;
            int64_t ms2 = std::max<int64_t>(80, (rem * 55) / 100);
            if (run_slice(c2, cr.clauses, seed_set, PrecOrder::InvFreq, TermOrdering::KBO,
                          eff_cfg.max_given_clauses, ms2, sat2) == LBool::UNSAT) {
                return LBool::UNSAT;
            }
            if (sat2 || timeout->is_termination_requested()) return LBool::UNKNOWN;
        }

        // Slice 3A (half of remaining, only on large >150-clause sets when --fo-sine wasn't already run):
        // Automatic SInE focus slice with smart selection.
        if (!eff_cfg.enable_sine && cr.clauses.size() > 150 && !cr.seed_clauses.empty()) {
            int64_t rem = timeout->remaining_ms();
            if (rem >= 120) {
                std::vector<std::vector<FoLit>> sine_clauses;
                std::vector<uint32_t> sine_seed_vec;
                if (apply_sine_filter(arena, cr.clauses, cr.seed_clauses, sine_clauses,
                                      sine_seed_vec, 1.6, 5u)) {
                    std::unordered_set<uint32_t> sine_seeds(sine_seed_vec.begin(), sine_seed_vec.end());
                    FoConfig cs = eff_cfg;
                    cs.smart_selection = true;
                    bool sats = false;
                    if (run_slice(cs, sine_clauses, sine_seeds, PrecOrder::InvFreq, TermOrdering::KBO,
                                  eff_cfg.max_given_clauses / 3, rem / 2, sats) == LBool::UNSAT) {
                        return LBool::UNSAT;
                    }
                    if (timeout->is_termination_requested()) return LBool::UNKNOWN;
                }
            }
        }

        // Slice 3B (remaining time): Diversified Ordering — ReverseArity + LPO (or KBO on >400-clause inputs)
        {
            int64_t rem = timeout->remaining_ms();
            if (rem <= 15) return LBool::UNKNOWN;
            FoConfig c3 = eff_cfg;
            c3.smart_selection = false;
            c3.age_weight_ratio = 3;
            bool sat3 = false;
            const TermOrdering ord3 = (cr.clauses.size() <= 400) ? TermOrdering::LPO : TermOrdering::KBO;
            return run_slice(c3, cr.clauses, seed_set, PrecOrder::ReverseArity, ord3,
                             eff_cfg.max_given_clauses, 0, sat3);
        }
    }

    // No timeout (or very tiny remaining budget < 250ms): run Slice 1, then fallback slices if limit hit.
    {
        bool sat1 = false;
        FoConfig c1 = eff_cfg;
        c1.smart_selection = false;
        if (run_slice(c1, cr.clauses, seed_set, PrecOrder::InvFreq, TermOrdering::KBO,
                      eff_cfg.max_given_clauses / 2, 0, sat1) == LBool::UNSAT) {
            return LBool::UNSAT;
        }
        if (sat1 || (timeout && timeout->is_termination_requested())) return LBool::UNKNOWN;

        bool sat2 = false;
        FoConfig c2 = eff_cfg;
        c2.smart_selection = true;
        if (run_slice(c2, cr.clauses, seed_set, PrecOrder::InvFreq, TermOrdering::KBO,
                      eff_cfg.max_given_clauses / 3, 0, sat2) == LBool::UNSAT) {
            return LBool::UNSAT;
        }
        if (sat2 || (timeout && timeout->is_termination_requested())) return LBool::UNKNOWN;

        bool sat3 = false;
        FoConfig c3 = eff_cfg;
        c3.smart_selection = false;
        return run_slice(c3, cr.clauses, seed_set, PrecOrder::ReverseArity, TermOrdering::LPO,
                         eff_cfg.max_given_clauses / 4, 0, sat3);
    }
}

} // namespace helix::fo
