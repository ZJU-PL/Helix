#pragma once

#include "fo/fo_avatar.hpp"
#include "fo/fo_clause.hpp"
#include "fo/fo_proof.hpp"
#include "fo/fo_term.hpp"

#include <algorithm>
#include <cstdint>
#include <unordered_map>
#include <utility>
#include <vector>

namespace helix::fo::detail {

constexpr uint32_t kWildArgSig = 0xFFFFFFFFu;

// 7-slot inline term fingerprint covering shallow args AND deep curried `app` left-spines:
//   a0 = arg[0], a1 = arg[1], a00 = arg[0][0], a01 = arg[0][1],
//   a000 = arg[0][0][0], a0000 = arg[0][0][0][0], a10 = arg[1][0].
struct TermSig {
    uint32_t a0 = kWildArgSig;
    uint32_t a1 = kWildArgSig;
    uint32_t a00 = kWildArgSig;
    uint32_t a01 = kWildArgSig;
    uint32_t a000 = kWildArgSig;
    uint32_t a0000 = kWildArgSig;
    uint32_t a10 = kWildArgSig;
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
                if (!is_var(arg00)) {
                    sig.a00 = arena.sym_of(arg00);
                    const auto& n00 = arena.node(arg00);
                    if (n00.arity >= 1) {
                        FoTermId arg000 = arena.arg_at(n00.args_offset, 0);
                        if (!is_var(arg000)) {
                            sig.a000 = arena.sym_of(arg000);
                            const auto& n000 = arena.node(arg000);
                            if (n000.arity >= 1) {
                                FoTermId arg0000 = arena.arg_at(n000.args_offset, 0);
                                if (!is_var(arg0000)) sig.a0000 = arena.sym_of(arg0000);
                            }
                        }
                    }
                }
            }
            if (n0.arity >= 2) {
                FoTermId arg01 = arena.arg_at(n0.args_offset, 1);
                if (!is_var(arg01)) sig.a01 = arena.sym_of(arg01);
            }
        }
    }
    if (n.arity >= 2) {
        FoTermId arg1 = arena.arg_at(n.args_offset, 1);
        if (!is_var(arg1)) {
            sig.a1 = arena.sym_of(arg1);
            const auto& n1 = arena.node(arg1);
            if (n1.arity >= 1) {
                FoTermId arg10 = arena.arg_at(n1.args_offset, 0);
                if (!is_var(arg10)) sig.a10 = arena.sym_of(arg10);
            }
        }
    }
    return sig;
}

inline bool sig_compatible(const TermSig& x, const TermSig& y) noexcept {
    if (x.a0 != kWildArgSig && y.a0 != kWildArgSig && x.a0 != y.a0) return false;
    if (x.a1 != kWildArgSig && y.a1 != kWildArgSig && x.a1 != y.a1) return false;
    if (x.a00 != kWildArgSig && y.a00 != kWildArgSig && x.a00 != y.a00) return false;
    if (x.a01 != kWildArgSig && y.a01 != kWildArgSig && x.a01 != y.a01) return false;
    if (x.a000 != kWildArgSig && y.a000 != kWildArgSig && x.a000 != y.a000) return false;
    if (x.a0000 != kWildArgSig && y.a0000 != kWildArgSig && x.a0000 != y.a0000) return false;
    if (x.a10 != kWildArgSig && y.a10 != kWildArgSig && x.a10 != y.a10) return false;
    return true;
}

struct VecU32Hash {
    size_t operator()(const std::vector<uint32_t>& v) const noexcept {
        uint64_t h = static_cast<uint64_t>(v.size()) * 0x9e3779b97f4a7c15ULL;
        for (uint32_t x : v) {
            h ^= static_cast<uint64_t>(x) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return static_cast<size_t>(h);
    }
};

// Compact Discrimination Tree supporting BOTH generalization queries (Demodulation)
// AND full unification queries (Superposition & Binary Resolution) with dead-entry compaction
// and O(1) root-symbol dispatch / fast-reject before term serialization.
template <typename EntryT>
class FoDiscTree {
public:
    static constexpr uint32_t kWildToken = 0xFFFFFFFFu;

    FoDiscTree() { nodes_.emplace_back(); }

    bool has_entries() const noexcept { return has_any_entries_; }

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
                if (cur == 0) {
                    if (tok == kWildToken) {
                        root_wild_child_ = next_id;
                    } else {
                        if (tok >= root_sym_child_.size()) {
                            root_sym_child_.resize(static_cast<size_t>(tok) + 1, kNoNode);
                        }
                        root_sym_child_[tok] = next_id;
                    }
                }
            }
            cur = next_id;
        }
        nodes_[cur].entries.push_back(std::move(entry));
        has_any_entries_ = true;
    }

    void query_generalizations(const FoTermArena& arena,
                               FoTermId target,
                               std::vector<EntryT>& out) const {
        if (!has_any_entries_ || nodes_.empty() || is_var(target)) return;
        const FoSymId rsym = arena.sym_of(target);
        const uint32_t sc = (rsym < root_sym_child_.size()) ? root_sym_child_[rsym] : kNoNode;
        if (root_wild_child_ == kNoNode && sc == kNoNode) return;
        scratch_tokens_.clear();
        scratch_skip_.clear();
        serialize_with_skips(arena, target, scratch_tokens_, scratch_skip_);
        query_gen_rec(0, 0, scratch_tokens_, scratch_skip_, out);
    }

    // Returns true iff `max_out` truncation cap was reached.
    bool query_unifiable(const FoTermArena& arena,
                         FoTermId query_term,
                         std::vector<EntryT>& out,
                         size_t max_out = 4096) const {
        if (!has_any_entries_ || nodes_.empty()) return false;
        if (!is_var(query_term)) {
            const FoSymId rsym = arena.sym_of(query_term);
            const uint32_t sc = (rsym < root_sym_child_.size()) ? root_sym_child_[rsym] : kNoNode;
            if (root_wild_child_ == kNoNode && sc == kNoNode) return false;
        }
        scratch_tokens_.clear();
        scratch_skip_.clear();
        serialize_with_skips(arena, query_term, scratch_tokens_, scratch_skip_);
        query_unif_rec(0, 0, scratch_tokens_, scratch_skip_, out, max_out);
        return out.size() >= max_out;
    }

    template <typename Pred>
    void compact(Pred&& is_live_entry) {
        bool any = false;
        for (Node& nd : nodes_) {
            if (!nd.entries.empty()) {
                nd.entries.erase(
                    std::remove_if(nd.entries.begin(), nd.entries.end(),
                                   [&](const EntryT& e) { return !is_live_entry(e); }),
                    nd.entries.end());
                if (!nd.entries.empty()) any = true;
            }
        }
        has_any_entries_ = any;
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
        if (node_id == 0) {
            if (tok == kWildToken) return root_wild_child_;
            return (tok < root_sym_child_.size()) ? root_sym_child_[tok] : kNoNode;
        }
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
    std::vector<uint32_t> root_sym_child_;
    uint32_t root_wild_child_ = kNoNode;
    bool has_any_entries_ = false;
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

struct ExtClauseEntry {
    uint32_t cid = 0;
    uint32_t eq_idx = 0;
};

struct NegEqEntry {
    uint32_t cid = 0;
    uint32_t lit_idx = 0;
};

// Compact Feature-Vector & Head-Symbol Clause Index (Vampire FV-index / CodeTree-inspired)
// for multi-literal forward/backward subsumption and subsumption resolution.
// Stores `ClauseFV` inline right beside `cid` to reject non-matching clauses with zero
// pointer chasing into `clauses_[cid]`.
class ClauseFVIndex {
public:
    struct Entry {
        uint32_t cid = 0;
        ClauseFV fv;
    };

    void ensure_syms(size_t n_syms) {
        if (n_syms > by_sym_.size()) by_sym_.resize(n_syms);
        if (n_syms > pos_pred_.size()) pos_pred_.resize(n_syms);
        if (n_syms > neg_pred_.size()) neg_pred_.resize(n_syms);
    }

    bool has_entries() const noexcept { return has_any_ || !nosym_.empty(); }

    void insert(const FoTermArena& arena,
                const FoClause& c,
                const std::vector<FoSymId>& clause_syms) {
        Entry e{c.id, c.fv};
        if (clause_syms.empty()) {
            nosym_.push_back(e);
        } else {
            FoSymId rarest = clause_syms[0];
            uint32_t min_f = arena.sym_info(rarest).freq;
            for (size_t i = 1; i < clause_syms.size(); ++i) {
                uint32_t f = arena.sym_info(clause_syms[i]).freq;
                if (f < min_f) {
                    min_f = f;
                    rarest = clause_syms[i];
                }
            }
            if (rarest >= by_sym_.size()) by_sym_.resize(static_cast<size_t>(rarest) + 1);
            by_sym_[rarest].push_back(e);
            has_any_ = true;
        }
        // Index predicate heads by polarity for fast multi-literal subsumption resolution lookup.
        for (const FoLit& l : c.lits) {
            if (l.is_eq) continue;
            const FoSymId psym = arena.sym_of(l.lhs);
            auto& tbl = l.positive ? pos_pred_ : neg_pred_;
            if (psym >= tbl.size()) tbl.resize(static_cast<size_t>(psym) + 1);
            if (tbl[psym].empty() || tbl[psym].back().cid != c.id) {
                tbl[psym].push_back(e);
            }
        }
    }

    const std::vector<Entry>& bucket_for_sym(FoSymId s) const noexcept {
        static const std::vector<Entry> kEmpty;
        return (s < by_sym_.size()) ? by_sym_[s] : kEmpty;
    }

    const std::vector<Entry>& nosym_bucket() const noexcept { return nosym_; }

    // Clauses containing predicate `psym` with polarity `want_positive`.
    const std::vector<Entry>& pred_bucket(FoSymId psym, bool want_positive) const noexcept {
        static const std::vector<Entry> kEmpty;
        const auto& tbl = want_positive ? pos_pred_ : neg_pred_;
        return (psym < tbl.size()) ? tbl[psym] : kEmpty;
    }

    template <typename Pred>
    void compact(Pred&& is_live_cid) {
        auto sweep = [&](std::vector<Entry>& v) -> bool {
            if (v.empty()) return false;
            v.erase(std::remove_if(v.begin(), v.end(),
                                   [&](const Entry& e) { return !is_live_cid(e.cid); }),
                    v.end());
            return !v.empty();
        };
        bool any = false;
        for (auto& v : by_sym_) {
            if (sweep(v)) any = true;
        }
        sweep(nosym_);
        for (auto& v : pos_pred_) sweep(v);
        for (auto& v : neg_pred_) sweep(v);
        has_any_ = any;
    }

private:
    std::vector<std::vector<Entry>> by_sym_;
    std::vector<Entry> nosym_;
    std::vector<std::vector<Entry>> pos_pred_;
    std::vector<std::vector<Entry>> neg_pred_;
    bool has_any_ = false;
};

struct GenClause {
    std::vector<FoLit> lits;
    std::vector<uint32_t> splits;
    std::vector<uint32_t> origins;
    const char* rule_name = nullptr;
    std::vector<uint32_t> parent_pids;
};

// Lightweight incremental Proof-Producing Ground Congruence Closure over unconditional
// (`splits.empty()`) ground unit equalities, disequalities, and predicates.
class FoGroundCC {
public:
    static constexpr FoTermId kTrueSentinel = 0x7FFFFFFEu;
    static constexpr FoTermId kFalseSentinel = 0x7FFFFFFDu;
    static constexpr size_t kMaxTerms = 16384;

    FoGroundCC();

    bool assert_unit(const FoTermArena& arena,
                     const FoLit& lit,
                     const std::vector<uint32_t>& origins,
                     uint32_t proof_id = kNoProofStep);

    const std::vector<uint32_t>& unsat_origins() const noexcept { return unsat_origins_; }
    const std::vector<uint32_t>& unsat_proof_ids() const noexcept { return unsat_proof_ids_; }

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

    struct MergeReq {
        FoTermId u = kNullTerm;
        FoTermId v = kNullTerm;
        bool is_cong = false;
        std::vector<uint32_t> origins;
        uint32_t proof_id = kNoProofStep;
    };

    struct ProofEdge {
        FoTermId a = kNullTerm;
        FoTermId b = kNullTerm;
        bool is_cong = false;
        std::vector<uint32_t> origins;
        uint32_t proof_id = kNoProofStep;
    };

    struct DiseqRec {
        FoTermId x = kNullTerm;
        FoTermId y = kNullTerm;
        std::vector<uint32_t> origins;
        uint32_t proof_id = kNoProofStep;
    };

    void ensure_node(FoTermId t);
    FoTermId find(FoTermId x) noexcept;
    void reroot_proof(FoTermId x);
    void explain_eq(const FoTermArena& arena, FoTermId x, FoTermId y,
                    std::vector<uint32_t>& out_origins,
                    std::vector<uint32_t>& out_pids) const;
    void register_term(const FoTermArena& arena, FoTermId t);
    bool propagate(const FoTermArena& arena);

    std::unordered_map<FoTermId, FoTermId> uf_parent_;
    std::unordered_map<FoTermId, FoTermId> proof_parent_;
    std::unordered_map<FoTermId, ProofEdge> proof_edge_;
    std::unordered_map<FoTermId, std::vector<FoTermId>> class_members_;
    std::unordered_map<FoTermId, std::vector<FoTermId>> use_list_;
    std::unordered_map<SigKey, FoTermId, SigHash> sig_table_;
    std::vector<MergeReq> pending_merges_;
    std::vector<DiseqRec> diseqs_;
    std::vector<uint32_t> unsat_origins_;
    std::vector<uint32_t> unsat_proof_ids_;
    bool unsat_ = false;
};

// Vampire-style Ground Global Subsumption backed by an independent CaDiCaL instance over
// unconditional (`splits.empty()`) ground clauses, with lazy selector-based UNSAT core
// origin extraction.
class FoGlobalSubsumption {
public:
    static constexpr size_t kMaxGroundClauses = 8192;
    static constexpr size_t kMaxGroundVars = 4096;

    int simplify(const FoTermArena& arena,
                 std::vector<FoLit>& lits,
                 std::vector<uint32_t>& io_origins,
                 std::vector<uint32_t>* out_proof_ids = nullptr);

    bool add_ground_clause(const FoTermArena& arena,
                           const std::vector<FoLit>& lits,
                           const std::vector<uint32_t>& origins,
                           uint32_t proof_id = kNoProofStep);

    const std::vector<uint32_t>& unsat_origins() const noexcept { return unsat_origins_; }
    const std::vector<uint32_t>& unsat_proof_ids() const noexcept { return unsat_proof_ids_; }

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
    struct StoredClause {
        std::vector<int32_t> lits;
        std::vector<uint32_t> origins;
        uint32_t proof_id = kNoProofStep;
    };

    int32_t lookup_lit(const FoLit& l) const noexcept;
    int32_t intern_lit(const FoLit& l);
    int32_t map_to_sel_lit(int32_t sat_lit);
    void sync_selector_sat();
    std::vector<uint32_t> extract_entailment_origins(const std::vector<int32_t>& extra_sat_assumps,
                                                     std::vector<uint32_t>* out_pids = nullptr);

    CadicalSolver sat_;
    std::unordered_map<AtomKey, int32_t, AtomHash> atom_to_var_;
    std::vector<StoredClause> stored_clauses_;
    std::vector<uint32_t> all_origins_;
    std::vector<uint32_t> unsat_origins_;
    std::vector<uint32_t> unsat_proof_ids_;
    CadicalSolver sel_sat_;
    size_t sel_synced_ = 0;
    std::vector<int32_t> sat_var_to_sel_var_;
    std::unordered_map<std::vector<uint32_t>, int32_t, VecU32Hash> orig_to_sel_;
    std::vector<std::pair<int32_t, const std::vector<uint32_t>*>> sel_list_;
    std::vector<std::pair<int32_t, size_t>> clause_sels_;
    size_t clauses_added_ = 0;
    bool unsat_ = false;
    bool has_proof_ids_ = false;
};

} // namespace helix::fo::detail
