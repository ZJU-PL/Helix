#include "fo/fo_solver.hpp"

#include "fo/fo_arith.hpp"
#include "fo/fo_clausifier.hpp"
#include "fo/fo_proof.hpp"
#include "induct/induct_solver.hpp"
#include "induct/induct_term_clone.hpp"
#include "logic/function_symbol.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/sort.hpp"
#include "logic/term.hpp"
#include "logic/term_utils.hpp"
#include "option/option_map.hpp"
#include "smtlib2/helix_solver.hpp"
#include "util/logger.hpp"

#include <algorithm>
#include <array>
#include <chrono>
#include <memory>
#include <queue>
#include <unordered_map>
#include <unordered_set>

namespace helix::fo {

namespace {

thread_local bool g_in_inproc_induct = false;

struct InprocInductGuard {
    bool prev = false;
    InprocInductGuard() noexcept : prev(g_in_inproc_induct) { g_in_inproc_induct = true; }
    ~InprocInductGuard() noexcept { g_in_inproc_induct = prev; }
    InprocInductGuard(const InprocInductGuard&) = delete;
    InprocInductGuard& operator=(const InprocInductGuard&) = delete;
};

struct InprocInductState {
    static constexpr uint32_t kMaxTriggersPerSolve = 3;
    uint32_t triggers_used = 0;
    std::unordered_set<uint64_t> tried_hashes;
};

inline Term* fo_unwrap_annot(Term* t) noexcept {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

bool fo_is_inductive_adt_sort(const Sort* s) noexcept {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    if (!rs->is_datatype_sort()) return false;
    const SortSymbol* sym = rs->symbol();
    if (!sym) return false;
    const auto& ctors = sym->dt_constructors();
    if (ctors.size() < 2) return false;
    for (const auto& c : ctors) {
        for (Sort* ss : c.selector_sorts) {
            if (!ss) continue;
            Sort* inst = (sym->num_params() > 0) ? ss->map_sort(rs->args())->real_sort()
                                                 : ss->real_sort();
            if (inst->equals_sort(rs)) return true;
            if (inst->is_datatype_sort() && inst->symbol() == sym) return true;
        }
    }
    return false;
}

bool is_top_negated_universal_or_exists(const Term* t) noexcept {
    if (!t) return false;
    t = fo_unwrap_annot(const_cast<Term*>(t));
    if (t->is_quantified() && t->as_quant()->is_exists()) return true;
    if (t->is_application()) {
        const auto* app = t->as_app();
        if (app->function()->name() == smtlib::NOT && app->num_params() == 1) {
            Term* inner = fo_unwrap_annot(app->parameters()[0]);
            if (inner && inner->is_quantified() && inner->as_quant()->is_forall()) return true;
        }
    }
    return false;
}

constexpr uint32_t kWildArgSig = 0xFFFFFFFFu;

// 7-slot inline term fingerprint covering shallow args AND deep curried `app` left-spines:
//   a0 = arg[0], a1 = arg[1], a00 = arg[0][0], a01 = arg[0][1],
//   a000 = arg[0][0][0], a0000 = arg[0][0][0][0], a10 = arg[1][0].
// Rejects non-unifiable curried `app(app(app(app(op, X), Y), Z), W)` pairs in a handful of
// register comparisons before any arena allocation or `fo_unify()` call!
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
// and O(1) root-symbol dispatch / fast-reject before term serialization!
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

struct GenClause {
    std::vector<FoLit> lits;
    std::vector<uint32_t> splits;
    std::vector<uint32_t> origins;
    const char* rule_name = nullptr;
    std::vector<uint32_t> parent_pids;
};

// Lightweight incremental Proof-Producing Ground Congruence Closure over unconditional
// (`splits.empty()`) ground unit equalities, disequalities, and predicates
// (Nieuwenhuis-Oliveras proof-forest style for exact UNSAT-core origins & proof IDs!).
class FoGroundCC {
public:
    static constexpr FoTermId kTrueSentinel = 0x7FFFFFFEu;
    static constexpr FoTermId kFalseSentinel = 0x7FFFFFFDu;
    static constexpr size_t kMaxTerms = 16384;

    FoGroundCC() {
        ensure_node(kTrueSentinel);
        ensure_node(kFalseSentinel);
        diseqs_.push_back(DiseqRec{kTrueSentinel, kFalseSentinel, {}, kNoProofStep});
    }

    // Feed an unconditional ground unit literal with its assertion origins & optional proof ID.
    // Returns true iff a congruence contradiction is found (populates `unsat_origins()` / `unsat_proof_ids()`).
    bool assert_unit(const FoTermArena& arena,
                     const FoLit& lit,
                     const std::vector<uint32_t>& origins,
                     uint32_t proof_id = kNoProofStep) {
        if (unsat_) return true;
        if (!arena.is_ground(lit.lhs)) return false;
        if (lit.is_eq && !arena.is_ground(lit.rhs)) return false;
        if (uf_parent_.size() >= kMaxTerms) return false;

        if (lit.is_eq) {
            register_term(arena, lit.lhs);
            register_term(arena, lit.rhs);
            if (lit.positive) {
                pending_merges_.push_back(MergeReq{lit.lhs, lit.rhs, false, origins, proof_id});
            } else {
                diseqs_.push_back(DiseqRec{lit.lhs, lit.rhs, origins, proof_id});
            }
        } else {
            register_term(arena, lit.lhs);
            pending_merges_.push_back(
                MergeReq{lit.lhs, lit.positive ? kTrueSentinel : kFalseSentinel, false, origins, proof_id});
        }
        return propagate(arena);
    }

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

    void ensure_node(FoTermId t) {
        if (uf_parent_.find(t) == uf_parent_.end()) {
            uf_parent_[t] = t;
            proof_parent_[t] = t;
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

    void reroot_proof(FoTermId x) {
        std::vector<FoTermId> chain;
        FoTermId cur = x;
        while (true) {
            chain.push_back(cur);
            auto it = proof_parent_.find(cur);
            if (it == proof_parent_.end() || it->second == cur) break;
            cur = it->second;
        }
        for (size_t i = chain.size(); i > 1; --i) {
            FoTermId child = chain[i - 2];
            FoTermId par = chain[i - 1];
            proof_parent_[par] = child;
            proof_edge_[par] = std::move(proof_edge_[child]);
        }
        proof_parent_[x] = x;
        proof_edge_.erase(x);
    }

    void explain_eq(const FoTermArena& arena, FoTermId x, FoTermId y,
                    std::vector<uint32_t>& out_origins,
                    std::vector<uint32_t>& out_pids) const {
        std::vector<std::pair<FoTermId, FoTermId>> worklist{{x, y}};
        std::unordered_set<uint64_t> seen_pairs;

        auto collect_ancestors = [&](FoTermId start, std::vector<FoTermId>& path) {
            path.clear();
            FoTermId cur = start;
            while (true) {
                path.push_back(cur);
                auto it = proof_parent_.find(cur);
                if (it == proof_parent_.end() || it->second == cur) break;
                cur = it->second;
            }
        };

        std::vector<FoTermId> pa, pb;
        while (!worklist.empty()) {
            auto [u, v] = worklist.back();
            worklist.pop_back();
            if (u == v) continue;
            FoTermId lo = std::min(u, v), hi = std::max(u, v);
            uint64_t pk = (static_cast<uint64_t>(lo) << 32) | static_cast<uint64_t>(hi);
            if (!seen_pairs.insert(pk).second) continue;

            collect_ancestors(u, pa);
            collect_ancestors(v, pb);
            std::unordered_set<FoTermId> in_pa(pa.begin(), pa.end());
            FoTermId lca = kNullTerm;
            for (FoTermId n : pb) {
                if (in_pa.count(n)) {
                    lca = n;
                    break;
                }
            }
            if (lca == kNullTerm) continue;

            auto walk_to_lca = [&](FoTermId start) {
                FoTermId cur = start;
                while (cur != lca) {
                    auto eit = proof_edge_.find(cur);
                    if (eit != proof_edge_.end()) {
                        const ProofEdge& pe = eit->second;
                        if (!pe.is_cong) {
                            out_origins = merge_origins(out_origins, pe.origins);
                            if (pe.proof_id != kNoProofStep) out_pids.push_back(pe.proof_id);
                        } else if (pe.a != kTrueSentinel && pe.a != kFalseSentinel &&
                                   pe.b != kTrueSentinel && pe.b != kFalseSentinel) {
                            auto args_a = arena.args(pe.a);
                            auto args_b = arena.args(pe.b);
                            const size_t ar = std::min(args_a.size(), args_b.size());
                            for (size_t i = 0; i < ar; ++i) {
                                if (args_a[i] != args_b[i]) {
                                    worklist.emplace_back(args_a[i], args_b[i]);
                                }
                            }
                        }
                    }
                    auto pit = proof_parent_.find(cur);
                    if (pit == proof_parent_.end() || pit->second == cur) break;
                    cur = pit->second;
                }
            };
            walk_to_lca(u);
            walk_to_lca(v);
        }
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
                pending_merges_.push_back(MergeReq{t, it->second, true, {}, kNoProofStep});
            }
        } else {
            for (FoTermId r : key.reps) {
                use_list_[r].push_back(t);
            }
        }
    }

    bool propagate(const FoTermArena& arena) {
        while (!pending_merges_.empty()) {
            MergeReq req = std::move(pending_merges_.back());
            pending_merges_.pop_back();
            FoTermId ru = find(req.u);
            FoTermId rv = find(req.v);
            if (ru == rv) continue;

            // Attach smaller class's proof tree to larger class along exact endpoints (u, v)!
            FoTermId attach_from = req.v;
            FoTermId attach_to = req.u;
            if (class_members_[ru].size() < class_members_[rv].size()) {
                std::swap(ru, rv);
                std::swap(attach_from, attach_to);
            }
            reroot_proof(attach_from);
            proof_parent_[attach_from] = attach_to;
            proof_edge_[attach_from] = ProofEdge{
                req.u, req.v, req.is_cong, std::move(req.origins), req.proof_id};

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
                            pending_merges_.push_back(MergeReq{parent, sit->second, true, {}, kNoProofStep});
                        }
                    } else {
                        use_list_[ru].push_back(parent);
                    }
                }
            }
        }

        for (const DiseqRec& d : diseqs_) {
            if (find(d.x) == find(d.y)) {
                unsat_ = true;
                unsat_origins_ = d.origins;
                unsat_proof_ids_.clear();
                if (d.proof_id != kNoProofStep) unsat_proof_ids_.push_back(d.proof_id);
                explain_eq(arena, d.x, d.y, unsat_origins_, unsat_proof_ids_);
                std::sort(unsat_proof_ids_.begin(), unsat_proof_ids_.end());
                unsat_proof_ids_.erase(
                    std::unique(unsat_proof_ids_.begin(), unsat_proof_ids_.end()),
                    unsat_proof_ids_.end());
                return true;
            }
        }
        return false;
    }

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
// origin extraction (zero selector overhead when clauses aren't modified!).
class FoGlobalSubsumption {
public:
    static constexpr size_t kMaxGroundClauses = 8192;
    static constexpr size_t kMaxGroundVars = 4096;

    // Simplify `lits` using unconditional ground clauses accumulated so far.
    // Merges used ground clause origins (and optional proof IDs) whenever `lits` is shrunk.
    // Returns:
    //   0 = unchanged, 1 = modified (caller handles empty `lits` with `splits`/`origins`),
    //   2 = subsumed (drop clause), 3 = global SAT UNSAT proved (populates `unsat_origins()`).
    int simplify(const FoTermArena& arena,
                 std::vector<FoLit>& lits,
                 std::vector<uint32_t>& io_origins,
                 std::vector<uint32_t>* out_proof_ids = nullptr) {
        if (out_proof_ids) out_proof_ids->clear();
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
            std::vector<int32_t> neg_core_slits;
            core.reserve(n_tracked);
            neg_core_slits.reserve(n_tracked);
            for (size_t i = 0; i < n_tracked; ++i) {
                if (sat_.failed(-tracked[i].second)) {
                    core.push_back(lits[tracked[i].first]);
                    neg_core_slits.push_back(-tracked[i].second);
                }
            }
            if (core.empty()) {
                unsat_ = true;
                unsat_origins_ = extract_entailment_origins({}, &unsat_proof_ids_);
                return 3;
            }
            if (core.size() < lits.size()) {
                io_origins = extract_entailment_origins(neg_core_slits, out_proof_ids);
                lits = std::move(core);
                return 1;
            }
            if (all_ground && lits.size() >= 2) {
                return 2;
            }
            return 0;
        }

        // 2. Drop individual tracked ground literals whose negation is unconditionally entailed by `sat_`.
        if (n_tracked <= 6) {
            std::vector<uint8_t> drop(lits.size(), 0);
            std::vector<int32_t> dropped_slits;
            sat_.set_conflict_limit(20);
            for (size_t i = 0; i < n_tracked; ++i) {
                sat_.assume(tracked[i].second);
                if (sat_.solve() == 20) {
                    drop[tracked[i].first] = 1;
                    dropped_slits.push_back(tracked[i].second);
                }
            }
            if (!dropped_slits.empty()) {
                for (int32_t dsl : dropped_slits) {
                    std::vector<uint32_t> step_pids;
                    io_origins = merge_origins(
                        io_origins,
                        extract_entailment_origins({dsl}, out_proof_ids ? &step_pids : nullptr));
                    if (out_proof_ids) {
                        out_proof_ids->insert(out_proof_ids->end(), step_pids.begin(), step_pids.end());
                    }
                }
                std::vector<FoLit> kept;
                kept.reserve(lits.size());
                for (size_t i = 0; i < lits.size(); ++i) {
                    if (!drop[i]) kept.push_back(lits[i]);
                }
                lits = std::move(kept);
                return 1;
            }
        }
        return 0;
    }

    // Add an unconditional (`splits.empty()`) 100%-ground clause into `sat_`.
    // Returns true iff `sat_` proves propositional UNSAT (populates `unsat_origins()` / `unsat_proof_ids()`).
    bool add_ground_clause(const FoTermArena& arena,
                           const std::vector<FoLit>& lits,
                           const std::vector<uint32_t>& origins,
                           uint32_t proof_id = kNoProofStep) {
        if (unsat_) return true;
        if (clauses_added_ >= kMaxGroundClauses || lits.empty() || lits.size() > 12) return false;
        for (const FoLit& l : lits) {
            if (!arena.is_ground(l.lhs) || (l.is_eq && !arena.is_ground(l.rhs))) return false;
        }
        if (atom_to_var_.size() + lits.size() > kMaxGroundVars) return false;

        if (proof_id != kNoProofStep) has_proof_ids_ = true;
        std::vector<int32_t> slits;
        slits.reserve(lits.size());
        for (const FoLit& l : lits) {
            int32_t sl = intern_lit(l);
            slits.push_back(sl);
            sat_.add(sl);
        }
        sat_.add(0);
        stored_clauses_.push_back(StoredClause{std::move(slits), origins, proof_id});
        all_origins_ = merge_origins(all_origins_, origins);
        ++clauses_added_;

        if (lits.size() == 1 || (clauses_added_ & 31u) == 0) {
            sat_.set_conflict_limit(100);
            if (sat_.solve() == 20) {
                unsat_ = true;
                unsat_origins_ = extract_entailment_origins({}, &unsat_proof_ids_);
                return true;
            }
        }
        return false;
    }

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

    int32_t map_to_sel_lit(int32_t sat_lit) {
        int32_t v = sat_lit > 0 ? sat_lit : -sat_lit;
        if (static_cast<size_t>(v) >= sat_var_to_sel_var_.size()) {
            sat_var_to_sel_var_.resize(static_cast<size_t>(v) + 1, 0);
        }
        if (sat_var_to_sel_var_[v] == 0) {
            sat_var_to_sel_var_[v] = sel_sat_.new_var();
        }
        int32_t sv = sat_var_to_sel_var_[v];
        return sat_lit > 0 ? sv : -sv;
    }

    void sync_selector_sat() {
        while (sel_synced_ < stored_clauses_.size()) {
            const size_t idx = sel_synced_++;
            const StoredClause& sc = stored_clauses_[idx];
            if (has_proof_ids_) {
                if (sc.origins.empty() && sc.proof_id == kNoProofStep) {
                    for (int32_t l : sc.lits) sel_sat_.add(map_to_sel_lit(l));
                    sel_sat_.add(0);
                } else {
                    int32_t sel = sel_sat_.new_var();
                    clause_sels_.emplace_back(sel, idx);
                    for (int32_t l : sc.lits) sel_sat_.add(map_to_sel_lit(l));
                    sel_sat_.add(-sel);
                    sel_sat_.add(0);
                }
            } else {
                if (sc.origins.empty()) {
                    for (int32_t l : sc.lits) sel_sat_.add(map_to_sel_lit(l));
                    sel_sat_.add(0);
                } else {
                    auto [it, ins] = orig_to_sel_.emplace(sc.origins, 0);
                    if (ins) {
                        it->second = sel_sat_.new_var();
                        sel_list_.emplace_back(it->second, &it->first);
                    }
                    for (int32_t l : sc.lits) sel_sat_.add(map_to_sel_lit(l));
                    sel_sat_.add(-it->second);
                    sel_sat_.add(0);
                }
            }
        }
    }

    std::vector<uint32_t> extract_entailment_origins(const std::vector<int32_t>& extra_sat_assumps,
                                                     std::vector<uint32_t>* out_pids = nullptr) {
        if (out_pids) out_pids->clear();
        if (all_origins_.empty() && !has_proof_ids_) return {};
        sync_selector_sat();
        if (has_proof_ids_) {
            for (const auto& [sel, _] : clause_sels_) sel_sat_.assume(sel);
            for (int32_t l : extra_sat_assumps) sel_sat_.assume(map_to_sel_lit(l));
            sel_sat_.set_conflict_limit(extra_sat_assumps.empty() ? 50000 : 2000);
            int res = sel_sat_.solve();
            std::vector<uint32_t> used;
            auto collect = [&](const StoredClause& sc) {
                used.insert(used.end(), sc.origins.begin(), sc.origins.end());
                if (out_pids && sc.proof_id != kNoProofStep) out_pids->push_back(sc.proof_id);
            };
            if (res == 20) {
                for (const auto& [sel, idx] : clause_sels_) {
                    if (sel_sat_.failed(sel)) collect(stored_clauses_[idx]);
                }
            } else {
                for (const auto& [_, idx] : clause_sels_) collect(stored_clauses_[idx]);
            }
            std::sort(used.begin(), used.end());
            used.erase(std::unique(used.begin(), used.end()), used.end());
            if (out_pids) {
                std::sort(out_pids->begin(), out_pids->end());
                out_pids->erase(std::unique(out_pids->begin(), out_pids->end()), out_pids->end());
            }
            return used;
        }
        for (const auto& [sel, _] : sel_list_) sel_sat_.assume(sel);
        for (int32_t l : extra_sat_assumps) sel_sat_.assume(map_to_sel_lit(l));
        sel_sat_.set_conflict_limit(extra_sat_assumps.empty() ? 50000 : 2000);
        int res = sel_sat_.solve();
        if (res != 20) {
            return all_origins_;
        }
        std::vector<uint32_t> used;
        for (const auto& [sel, orig_ptr] : sel_list_) {
            if (sel_sat_.failed(sel)) {
                used.insert(used.end(), orig_ptr->begin(), orig_ptr->end());
            }
        }
        std::sort(used.begin(), used.end());
        used.erase(std::unique(used.begin(), used.end()), used.end());
        return used;
    }

    CadicalSolver sat_;
    std::unordered_map<AtomKey, int32_t, AtomHash> atom_to_var_;
    std::vector<StoredClause> stored_clauses_;
    std::vector<uint32_t> all_origins_;
    std::vector<uint32_t> unsat_origins_;
    std::vector<uint32_t> unsat_proof_ids_;
    // Lazy selector-enabled CaDiCaL for tight origin & proof-ID extraction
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

// Discount / Otter-hybrid saturation engine instance (one per saturation pass).
class SaturationEngine {
public:
    SaturationEngine(FoTermArena& arena, const FoConfig& cfg, FoStats& stats,
                     const FoTheoryContext* tctx,
                     FoArithContext* arith_ctx,
                     std::span<Term* const> orig_assertions,
                     InprocInductState* induct_state,
                     FoProofRecorder* proof,
                     const std::unordered_map<uint32_t, uint32_t>* orig_assert_to_pid,
                     TimeoutHandler* timeout, TimeoutHandler* parent_timeout = nullptr,
                     std::span<const uint32_t> origin_map = {})
        : arena_(arena), cfg_(cfg), stats_(stats), tctx_(tctx),
          arith_ctx_(arith_ctx), orig_assertions_(orig_assertions),
          origin_map_(origin_map),
          induct_state_(induct_state), proof_(proof),
          orig_assert_to_pid_(orig_assert_to_pid),
          timeout_(timeout), parent_timeout_(parent_timeout),
          lrs_weight_limit_(cfg.max_clause_weight),
          active_multi_by_sym_(arena.num_syms()),
          active_by_sym_(arena.num_syms()),
          unit_pred_by_sym_(arena.num_syms()),
          unit_eq_by_sym_(arena.num_syms()),
          sub_demod_by_sym_(arena.num_syms()),
          sup_into_by_sym_(arena.num_syms()),
          ext_clauses_by_sort_(arena.num_sorts()),
          neg_eq_by_sort_(arena.num_sorts()),
          goal_syms_(arena.num_syms(), 0u) {
        avatar_.set_timeout(timeout);
        if (tctx_ && tctx_->has_theory) {
            avatar_.set_theory_context(&arena_, tctx_);
        }
        if (timeout && timeout->has_timeout()) {
            slice_budget_ms_ = timeout->remaining_ms();
        }
        for (Term* a : orig_assertions_) {
            if (a && term_contains_quantifier(a)) {
                has_quant_axioms_ = true;
                break;
            }
        }
        slice_start_ = std::chrono::steady_clock::now();
    }

    bool init(const std::vector<std::vector<FoLit>>& init_clauses,
              const std::vector<std::vector<uint32_t>>& init_origins,
              const std::unordered_set<uint32_t>& seed_set,
              const std::vector<uint32_t>* init_proof_ids = nullptr) {
        stats_.input_clauses = init_clauses.size();

        // Collect conjecture / seed symbols for goal-relative weighting (`cfg_.goal_symbol_boost`).
        if (cfg_.goal_symbol_boost && !seed_set.empty()) {
            std::vector<FoSymId> sbuf;
            for (uint32_t sci : seed_set) {
                if (sci >= init_clauses.size()) continue;
                sbuf.clear();
                for (const FoLit& l : init_clauses[sci]) {
                    arena_.collect_syms(l.lhs, sbuf);
                    if (l.is_eq) arena_.collect_syms(l.rhs, sbuf);
                }
                for (FoSymId s : sbuf) {
                    if (s < goal_syms_.size() && !arena_.sym_info(s).is_curried_app) {
                        goal_syms_[s] = 1u;
                    }
                }
            }
        }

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

        const bool has_th = (tctx_ && tctx_->has_theory);
        if (has_th) avatar_.set_defer_theory_check(true);

        for (size_t i : order) {
            if (is_expired()) {
                if (has_th) avatar_.set_defer_theory_check(false);
                return false;
            }
            std::vector<FoLit> copy = init_clauses[i];
            std::vector<uint32_t> orig = (i < init_origins.size()) ? init_origins[i] : std::vector<uint32_t>{};
            uint32_t pid = (init_proof_ids && i < init_proof_ids->size()) ? (*init_proof_ids)[i] : kNoProofStep;
            uint8_t gdist = seed_set.count(static_cast<uint32_t>(i)) ? 0u : 255u;
            if (ingest_clause(std::move(copy), {}, std::move(orig), true, gdist, pid, nullptr, nullptr,
                              /*allow_abs=*/false, /*is_input=*/true)) {
                if (has_th) avatar_.set_defer_theory_check(false);
                stats_.unsat_proved = true;
                return true;
            }
        }

        if (has_th) {
            avatar_.set_defer_theory_check(false);
            auto to = avatar_.check_theory_model();
            stats_.avatar_theory_conflicts = avatar_.num_theory_conflicts();
            if (to.sat_unsat) {
                unsat_origins_ = std::move(to.unsat_origins);
                if (proof_) {
                    uint32_t rpid = proof_->record_step(
                        to.theory_involved ? "avatar_theory_refutation" : "avatar_refutation",
                        to.unsat_proof_ids, {});
                    proof_->set_refutation(rpid);
                }
                stats_.unsat_proved = true;
                return true;
            }
            if (to.model_changed && apply_avatar_diff(to)) {
                stats_.unsat_proved = true;
                return true;
            }
        }
        return false;
    }

    bool saturated() const noexcept {
        return saturated_ && !lrs_dropped_any_ && !limit_dropped_any_ &&
               !inference_truncated_ && !hit_step_cap_;
    }

    // Strict soundness predicate for claiming pure-FO `LBool::SAT` on complete saturation:
    // requires empty passive queue, ZERO drops/pruning/truncations/caps, ZERO AVATAR splits,
    // ZERO subterm abstractions, and clean Discount mode.
    bool saturated_for_sat() const noexcept {
        return saturated() &&
               avatar_.num_splits() == 0 &&
               !cfg_.otter_passive_units &&
               stats_.subterm_abstractions == 0 &&
               !is_expired();
    }

    uint64_t avatar_splits_count() const noexcept { return avatar_.num_splits(); }

    const std::vector<uint32_t>& unsat_origins() const noexcept { return unsat_origins_; }

    LBool run(uint64_t given_limit) {
        saturated_ = false;
        hit_step_cap_ = false;
        uint64_t picks = 0;
        const uint64_t start_given = stats_.given_clauses;
        const uint64_t start_gen = stats_.generated_clauses;
        while (true) {
            if (is_expired()) {
                hit_step_cap_ = true;
                return LBool::UNKNOWN;
            }
            const uint64_t given_in_run = stats_.given_clauses - start_given;
            if (given_in_run >= given_limit ||
                stats_.generated_clauses - start_gen >= cfg_.max_generated_clauses) {
                hit_step_cap_ = true;
                return LBool::UNKNOWN;
            }

            if (cfg_.enable_lrs && slice_budget_ms_ >= 200 && given_in_run >= 300 &&
                (given_in_run & 63u) == 0) {
                update_lrs_limit(given_in_run);
            }

            uint32_t gid = pop_next_passive(picks++);
            if (gid == kNoClause) {
                // Before declaring saturation on an inductive problem, check queued ground goals!
                if (!induct_cand_cids_.empty() && check_inproc_induct_candidates()) {
                    stats_.unsat_proved = true;
                    return LBool::UNSAT;
                }
                if (pop_next_passive(picks) != kNoClause) {
                    continue;
                }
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

            // Re-simplify a COPY of the given clause against current Active set (Discount/Otter loop).
            FoClause simp;
            simp.id = gid;
            simp.lits = g->lits;
            simp.splits = g->splits;
            simp.origins = g->origins;
            simp.proof_id = g->proof_id;
            simp.fv = g->fv;
            bool became_taut = false;
            bool became_subsumed = false;
            bool modified = forward_simplify(simp, became_taut, became_subsumed);
            if (became_taut || became_subsumed) {
                mark_dead(gid);
                continue;
            }
            if (simp.lits.empty()) {
                if (handle_empty_clause_event(simp.splits, simp.origins, simp.proof_id)) {
                    stats_.unsat_proved = true;
                    return LBool::UNSAT;
                }
                mark_dead(gid);
                continue;
            }
            if (modified) {
                uint8_t gd = g->goal_dist;
                mark_dead(gid);
                if (ingest_clause(std::move(simp.lits), std::move(simp.splits),
                                  std::move(simp.origins), true, gd, simp.proof_id)) {
                    stats_.unsat_proved = true;
                    return LBool::UNSAT;
                }
                continue;
            }

            ++stats_.given_clauses;
            maybe_record_induct_candidate(*g);

            // Periodic in-processing induction checkpoints (zero cost on fast non-inductive problems!).
            const uint64_t given_now = stats_.given_clauses - start_given;
            if ((given_now == 12 || given_now == 48 || given_now == 160) &&
                !induct_cand_cids_.empty()) {
                if (check_inproc_induct_candidates()) {
                    stats_.unsat_proved = true;
                    return LBool::UNSAT;
                }
            }

            if ((stats_.given_clauses & 511u) == 0 ||
                (live_passive_count_ > cfg_.soft_retained_clause_watermark &&
                 (stats_.given_clauses & 63u) == 0)) {
                compact_dead_indices(gid);
            }

            // Backward simplification of Active by `g` (only when `g.splits ⊆ target.splits`).
            bwd_requeue_.clear();
            backward_simplify(*g, bwd_requeue_);
            if (is_expired()) {
                hit_step_cap_ = true;
                return LBool::UNKNOWN;
            }

            // Add `g` to Active and indices.
            activate_clause(gid);

            // Re-ingest clauses rewritten by backward demodulation / unit resolution.
            for (GenClause& gc : bwd_requeue_) {
                if (is_expired()) {
                    hit_step_cap_ = true;
                    return LBool::UNKNOWN;
                }
                uint8_t ngd = (g->goal_dist < 4) ? static_cast<uint8_t>(g->goal_dist + 1) : 255u;
                if (ingest_clause(std::move(gc.lits), std::move(gc.splits),
                                  std::move(gc.origins), true, ngd, kNoProofStep,
                                  gc.rule_name, &gc.parent_pids)) {
                    stats_.unsat_proved = true;
                    return LBool::UNSAT;
                }
            }

            if (g->is_dead || g->is_frozen || !g->is_active) continue;

            // Generating inferences between `g` and Active!
            generated_.clear();
            generate_inferences(*g, generated_);
            const uint8_t child_gd = (g->goal_dist < 5) ? static_cast<uint8_t>(g->goal_dist + 1) : 255u;

            for (GenClause& gc : generated_) {
                if (is_expired() || stats_.generated_clauses >= cfg_.max_generated_clauses) {
                    hit_step_cap_ = true;
                    return LBool::UNKNOWN;
                }
                if (ingest_clause(std::move(gc.lits), std::move(gc.splits),
                                  std::move(gc.origins), true, child_gd, kNoProofStep,
                                  gc.rule_name, &gc.parent_pids)) {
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

    // Compact POD subterm occurrence (zero per-entry heap allocations!).
    struct SubtermPos {
        uint32_t cid = 0;
        uint32_t lit_idx = 0;
        uint32_t path_offset = 0;
        uint16_t path_len = 0;
        bool in_rhs = false;
        TermSig sig;
        FoTermId subterm = kNullTerm;
    };

    struct SupFromEntry {
        uint32_t cid = 0;
        uint32_t lit_idx = 0;
        TermSig sig;
        FoTermId from_lhs = kNullTerm;
        FoTermId from_rhs = kNullTerm;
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
        if (bucket.size() > 8) {
            bucket.erase(std::remove_if(bucket.begin(), bucket.end(), [&](uint32_t id) {
                const FoClause* ec = clauses_[id].get();
                return !ec || ec->is_dead || ec->is_backup;
            }), bucket.end());
        }
        bucket.push_back(cid);
    }

    bool shield_abs() const noexcept {
        return cfg_.enable_subterm_abstraction && arith_ctx_ && arith_ctx_->has_uf_and_arith();
    }

    void sync_sym_tables() {
        const size_t nsyms = arena_.num_syms();
        if (nsyms <= active_by_sym_.size()) return;
        active_multi_by_sym_.resize(nsyms);
        active_by_sym_.resize(nsyms);
        unit_pred_by_sym_.resize(nsyms);
        unit_eq_by_sym_.resize(nsyms);
        sub_demod_by_sym_.resize(nsyms);
        sup_into_by_sym_.resize(nsyms);
        goal_syms_.resize(nsyms, 0u);
    }

    void mark_dead(uint32_t cid) noexcept {
        FoClause* c = clauses_[cid].get();
        if (!c || c->is_dead) return;
        if (!c->is_active && !c->is_frozen && !c->is_backup && live_passive_count_ > 0) {
            --live_passive_count_;
        }
        c->is_dead = true;
        c->is_active = false;
    }

    uint32_t alloc_clause(std::vector<FoLit> lits,
                          std::vector<uint32_t> splits,
                          std::vector<uint32_t> origins,
                          bool is_backup = false,
                          uint8_t goal_dist = 255,
                          uint32_t proof_id = kNoProofStep) {
        sync_sym_tables();
        uint32_t id = static_cast<uint32_t>(clauses_.size());
        auto cl = std::make_unique<FoClause>();
        cl->id = id;
        cl->age = id;
        cl->lits = std::move(lits);
        cl->splits = std::move(splits);
        cl->origins = std::move(origins);
        cl->proof_id = proof_id;
        cl->is_backup = is_backup;
        cl->goal_dist = goal_dist;
        if (!is_backup) {
            finalize_clause_meta(arena_, *cl, cfg_.smart_selection, arith_ctx_, shield_abs(), cfg_.lit_selection);
            ++stats_.generated_clauses;
        }
        clauses_.push_back(std::move(cl));
        return id;
    }

    // Index unit clause `cid` into unit subsumption & demodulation tables.
    void index_unit_clause(uint32_t cid) {
        const FoClause* c = clauses_[cid].get();
        if (!c || c->lits.size() != 1) return;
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
    }

    uint32_t compute_goal_relative_weight(const FoClause& c) const noexcept {
        uint32_t w = 0;
        auto walk = [&](auto& self, FoTermId t) noexcept -> void {
            if (is_var(t)) {
                w += 1u;
                return;
            }
            const FoSymId sym = arena_.sym_of(t);
            w += (sym < goal_syms_.size() && goal_syms_[sym]) ? 1u : 3u;
            const uint32_t off = arena_.node(t).args_offset;
            const uint16_t ar = arena_.arity_of(t);
            for (uint16_t i = 0; i < ar; ++i) {
                self(self, arena_.arg_at(off, i));
            }
        };
        for (const FoLit& l : c.lits) {
            walk(walk, l.lhs);
            if (l.is_eq) walk(walk, l.rhs);
            w += 1u;
        }
        return w;
    }

    uint32_t clause_priority_score(const FoClause& c) const noexcept {
        if (cfg_.goal_symbol_boost) {
            uint32_t gw = compute_goal_relative_weight(c);
            uint32_t sc = (c.lits.size() == 1) ? gw : (gw * 2u + static_cast<uint32_t>(c.lits.size()));
            if (c.goal_dist == 0) sc = std::max(1u, sc / 3u);
            else if (c.goal_dist == 1) sc = std::max(1u, sc / 2u);
            else if (c.goal_dist == 2) sc = std::max(1u, (sc * 2u) / 3u);
            return sc;
        }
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
        ++live_passive_count_;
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
        if (!c->is_active && live_passive_count_ > 0) --live_passive_count_;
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
        stats_.avatar_theory_conflicts = avatar_.num_theory_conflicts();
        if (so.sat_unsat) {
            unsat_origins_ = so.unsat_origins;
            if (proof_) {
                uint32_t rpid = proof_->record_step(
                    so.theory_involved ? "avatar_theory_refutation" : "avatar_refutation",
                    so.unsat_proof_ids, {});
                proof_->set_refutation(rpid);
            }
            return true;
        }
        if (!so.model_changed) return false;

        std::vector<uint32_t> to_restore;
        for (uint32_t rcomp : so.removed_comps) {
            if (auto it = clauses_by_comp_.find(rcomp); it != clauses_by_comp_.end()) {
                for (uint32_t cid : it->second) {
                    FoClause* rc = clauses_[cid].get();
                    if (rc && !rc->is_dead && !rc->is_frozen && !rc->is_backup) {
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
                uint32_t comp_pid = kNoProofStep;
                if (proof_) {
                    uint32_t intro_pid = avatar_.comp_intro_proof_id(acomp);
                    std::vector<uint32_t> pp;
                    if (intro_pid != kNoProofStep) pp.push_back(intro_pid);
                    comp_pid = proof_->record_step("avatar_component", std::move(pp), clits);
                }
                // Component assumption `C_j <- {acomp}` carries empty FO origins;
                // the SAT clause that split into `acomp` holds the assertion origins!
                if (ingest_clause(std::move(clits), std::move(csplits), {}, /*allow_split=*/false,
                                  255, comp_pid)) {
                    return true;
                }
            }
        }

        for (uint32_t cid : to_restore) {
            FoClause* c = clauses_[cid].get();
            if (!c || !c->is_backup) continue;
            c->is_backup = false;
            c->is_dead = false;
            c->is_active = false;
            c->is_frozen = false;
            finalize_clause_meta(arena_, *c, cfg_.smart_selection, arith_ctx_, shield_abs(), cfg_.lit_selection);
            for (uint32_t s : c->splits) {
                clauses_by_comp_[s].push_back(cid);
            }
            record_seen_clause(cid);
            if (cfg_.otter_passive_units && c->lits.size() == 1) {
                index_unit_clause(cid);
            }
            if (avatar_.all_active(c->splits)) {
                push_passive(cid);
            } else {
                freeze_clause(cid);
            }
        }
        return false;
    }

    bool handle_empty_clause_event(const std::vector<uint32_t>& splits,
                                   const std::vector<uint32_t>& origins,
                                   uint32_t clause_pid = kNoProofStep) {
        if (!cfg_.enable_avatar || splits.empty()) {
            unsat_origins_ = origins;
            if (proof_) {
                if (clause_pid != kNoProofStep && proof_->step_is_empty(clause_pid)) {
                    proof_->set_refutation(clause_pid);
                } else {
                    std::vector<uint32_t> pp;
                    if (clause_pid != kNoProofStep) pp.push_back(clause_pid);
                    uint32_t rpid = proof_->record_step("equality_resolution", std::move(pp), {});
                    proof_->set_refutation(rpid);
                }
            }
            return true;
        }
        auto so = avatar_.handle_empty_clause(splits, origins, clause_pid);
        if (so.sat_unsat) {
            stats_.avatar_conflicts = avatar_.num_sat_conflicts();
            stats_.avatar_theory_conflicts = avatar_.num_theory_conflicts();
            unsat_origins_ = std::move(so.unsat_origins);
            if (proof_) {
                std::vector<uint32_t> pp = so.unsat_proof_ids;
                if (pp.empty() && clause_pid != kNoProofStep) pp.push_back(clause_pid);
                uint32_t rpid = proof_->record_step(
                    so.theory_involved ? "avatar_theory_refutation" : "avatar_refutation",
                    std::move(pp), {});
                proof_->set_refutation(rpid);
            }
            return true;
        }
        return apply_avatar_diff(so);
    }

    bool ingest_clause(std::vector<FoLit> lits,
                       std::vector<uint32_t> splits,
                       std::vector<uint32_t> origins,
                       bool allow_split = true,
                       uint8_t goal_dist = 255,
                       uint32_t incoming_pid = kNoProofStep,
                       const char* rule_name = nullptr,
                       const std::vector<uint32_t>* parent_pids = nullptr,
                       bool allow_abs = true,
                       bool is_input = false) {
        uint32_t cur_pid = incoming_pid;
        const bool shield = shield_abs();

        // Normalize lits first; if empty from DER on `t != t`, record the inference directly as `$false`!
        if (normalize_clause_lits(arena_, lits, arith_ctx_, shield)) return false; // tautology
        if (proof_ && cur_pid == kNoProofStep && rule_name != nullptr) {
            cur_pid = proof_->record_step(
                rule_name, parent_pids ? *parent_pids : std::vector<uint32_t>{}, lits);
        }
        if (lits.empty()) {
            return handle_empty_clause_event(splits, origins, cur_pid);
        }

        // Non-ground Linear Arithmetic constant folding, cancellation, GVE & INE during saturation!
        if (arith_ctx_ && arith_ctx_->has_arith()) {
            ArithSimpResult asr = arith_ctx_->simplify_clause_arith(
                arena_, lits, &stats_.arith_simplifications);
            sync_sym_tables();
            if (asr == ArithSimpResult::Tautology) return false;
            if (asr == ArithSimpResult::Modified) {
                if (normalize_clause_lits(arena_, lits, arith_ctx_, shield)) return false;
                if (proof_) cur_pid = proof_->record_step("arith_simplify", {cur_pid}, lits);
                if (lits.empty()) return handle_empty_clause_event(splits, origins, cur_pid);
            }
            if (cfg_.enable_gve) {
                ArithSimpResult gr = arith_ctx_->apply_gve(
                    arena_, lits, shield, &stats_.gve_eliminations);
                sync_sym_tables();
                if (gr == ArithSimpResult::Tautology) return false;
                if (gr == ArithSimpResult::Modified) {
                    if (normalize_clause_lits(arena_, lits, arith_ctx_, shield)) return false;
                    if (proof_) cur_pid = proof_->record_step("gve", {cur_pid}, lits);
                    if (lits.empty()) return handle_empty_clause_event(splits, origins, cur_pid);
                }
            }
            if (cfg_.enable_ine) {
                ArithSimpResult ir = arith_ctx_->apply_ine(
                    arena_, lits, /*max_pairs=*/4, &stats_.ine_eliminations);
                sync_sym_tables();
                if (ir == ArithSimpResult::Tautology) return false;
                if (ir == ArithSimpResult::Modified) {
                    if (normalize_clause_lits(arena_, lits, arith_ctx_, shield)) return false;
                    if (proof_) cur_pid = proof_->record_step("ine", {cur_pid}, lits);
                    if (lits.empty()) return handle_empty_clause_event(splits, origins, cur_pid);
                }
            }
            // Bounded subterm abstraction on small derived mixed UF + Arith clauses.
            if (allow_abs && shield && derived_abs_count_ < 64 && lits.size() <= 3) {
                if (arith_ctx_->abstract_clause_subterms(
                        arena_, lits, /*max_abs=*/1, /*max_lits=*/5, &stats_.subterm_abstractions)) {
                    sync_sym_tables();
                    ++derived_abs_count_;
                    if (normalize_clause_lits(arena_, lits, arith_ctx_, true)) return false;
                    if (proof_) cur_pid = proof_->record_step("subterm_abstraction", {cur_pid}, lits);
                }
            }
        }

        // Try AVATAR splitting BEFORE dropping long/heavy clauses so e.g. 201-literal ground
        // EPR goal disjunctions split cleanly into 201 unit components instead of being dropped!
        if (cfg_.enable_avatar && allow_split && lits.size() >= 2 &&
            (is_input || lits.size() > cfg_.max_clause_lits)) {
            uint32_t split_pid = proof_ ? proof_->record_step("avatar_split", {cur_pid}, lits) : kNoProofStep;
            auto so = avatar_.try_split(arena_, lits, splits, origins, split_pid);
            if (so.sat_unsat) {
                stats_.avatar_splits = avatar_.num_splits();
                stats_.avatar_conflicts = avatar_.num_sat_conflicts();
                stats_.avatar_theory_conflicts = avatar_.num_theory_conflicts();
                unsat_origins_ = std::move(so.unsat_origins);
                if (proof_) {
                    std::vector<uint32_t> pp = so.unsat_proof_ids;
                    if (pp.empty() && split_pid != kNoProofStep) pp.push_back(split_pid);
                    uint32_t rpid = proof_->record_step(
                        so.theory_involved ? "avatar_theory_refutation" : "avatar_refutation",
                        std::move(pp), {});
                    proof_->set_refutation(rpid);
                }
                return true;
            }
            if (so.did_split) {
                return apply_avatar_diff(so);
            }
        }

        if (!is_input && lits.size() > cfg_.max_clause_lits) {
            limit_dropped_any_ = true;
            return false;
        }
        if (is_input && lits.size() > 4096) {
            limit_dropped_any_ = true;
            return false;
        }

        if (is_duplicate_clause(lits, splits)) {
            ++stats_.duplicates_dropped;
            return false;
        }

        FoClause tmp;
        tmp.id = kNoClause;
        tmp.lits = std::move(lits);
        tmp.splits = std::move(splits);
        tmp.origins = std::move(origins);
        tmp.proof_id = cur_pid;
        finalize_clause_meta(arena_, tmp, cfg_.smart_selection, arith_ctx_, shield, cfg_.lit_selection);
        if (!is_input && tmp.lits.size() > 1) {
            if (tmp.weight > cfg_.max_clause_weight) {
                limit_dropped_any_ = true;
                return false;
            }
            if (cfg_.enable_lrs && goal_dist > 1 && tmp.weight > lrs_weight_limit_) {
                lrs_dropped_any_ = true;
                ++stats_.lrs_pruned;
                return false;
            }
        }

        // Feed unconditional ground units directly into Proof-Producing Ground Congruence Closure!
        if (cfg_.enable_ground_cc && tmp.lits.size() == 1 && tmp.splits.empty()) {
            if (ground_cc_.assert_unit(arena_, tmp.lits[0], tmp.origins, tmp.proof_id)) {
                ++stats_.ground_cc_unsat;
                unsat_origins_ = ground_cc_.unsat_origins();
                if (proof_) {
                    std::vector<uint32_t> cc_pids = ground_cc_.unsat_proof_ids();
                    if (cc_pids.empty() && tmp.proof_id != kNoProofStep) cc_pids.push_back(tmp.proof_id);
                    uint32_t rpid = proof_->record_step("ground_cc", std::move(cc_pids), {});
                    proof_->set_refutation(rpid);
                }
                return true;
            }
        }

        // Ground Global Subsumption: strengthen/prune ground literals using accumulated ground SAT clauses!
        {
            gs_pids_.clear();
            int gs_rc = global_sub_.simplify(arena_, tmp.lits, tmp.origins, proof_ ? &gs_pids_ : nullptr);
            if (gs_rc == 3) {
                unsat_origins_ = global_sub_.unsat_origins();
                if (proof_) {
                    uint32_t rpid = proof_->record_step(
                        "global_subsumption", global_sub_.unsat_proof_ids(), {});
                    proof_->set_refutation(rpid);
                }
                return true;
            }
            if (gs_rc == 2) {
                ++stats_.subsumptions;
                return false;
            }
            if (gs_rc == 1) {
                if (normalize_clause_lits(arena_, tmp.lits, arith_ctx_, shield)) return false;
                if (proof_) {
                    gs_pids_.push_back(tmp.proof_id);
                    tmp.proof_id = proof_->record_step("global_subsumption", gs_pids_, tmp.lits);
                }
                if (tmp.lits.empty()) return handle_empty_clause_event(tmp.splits, tmp.origins, tmp.proof_id);
                if (is_duplicate_clause(tmp.lits, tmp.splits)) {
                    ++stats_.duplicates_dropped;
                    return false;
                }
                finalize_clause_meta(arena_, tmp, cfg_.smart_selection, arith_ctx_, shield, cfg_.lit_selection);
            }
        }

        if (cfg_.enable_avatar && allow_split && tmp.lits.size() >= 2 && !is_input) {
            uint32_t split_pid = proof_ ? proof_->record_step("avatar_split", {tmp.proof_id}, tmp.lits) : kNoProofStep;
            auto so = avatar_.try_split(arena_, tmp.lits, tmp.splits, tmp.origins, split_pid);
            if (so.sat_unsat) {
                stats_.avatar_splits = avatar_.num_splits();
                stats_.avatar_conflicts = avatar_.num_sat_conflicts();
                stats_.avatar_theory_conflicts = avatar_.num_theory_conflicts();
                unsat_origins_ = std::move(so.unsat_origins);
                if (proof_) {
                    std::vector<uint32_t> pp = so.unsat_proof_ids;
                    if (pp.empty() && split_pid != kNoProofStep) pp.push_back(split_pid);
                    uint32_t rpid = proof_->record_step(
                        so.theory_involved ? "avatar_theory_refutation" : "avatar_refutation",
                        std::move(pp), {});
                    proof_->set_refutation(rpid);
                }
                return true;
            }
            if (so.did_split) {
                return apply_avatar_diff(so);
            }
        }

        // Forward simplify newly derived clause against active (and optionally passive) units.
        bool became_taut = false, became_subsumed = false;
        if (forward_simplify(tmp, became_taut, became_subsumed)) {
            if (became_taut || became_subsumed) return false;
            if (tmp.lits.empty()) return handle_empty_clause_event(tmp.splits, tmp.origins, tmp.proof_id);
            if (is_duplicate_clause(tmp.lits, tmp.splits)) {
                ++stats_.duplicates_dropped;
                return false;
            }
            if (cfg_.enable_avatar && allow_split && tmp.lits.size() >= 2) {
                uint32_t split_pid = proof_ ? proof_->record_step("avatar_split", {tmp.proof_id}, tmp.lits) : kNoProofStep;
                auto so = avatar_.try_split(arena_, tmp.lits, tmp.splits, tmp.origins, split_pid);
                if (so.sat_unsat) {
                    stats_.avatar_splits = avatar_.num_splits();
                    stats_.avatar_conflicts = avatar_.num_sat_conflicts();
                    stats_.avatar_theory_conflicts = avatar_.num_theory_conflicts();
                    unsat_origins_ = std::move(so.unsat_origins);
                    if (proof_) {
                        std::vector<uint32_t> pp = so.unsat_proof_ids;
                        if (pp.empty() && split_pid != kNoProofStep) pp.push_back(split_pid);
                        uint32_t rpid = proof_->record_step(
                            so.theory_involved ? "avatar_theory_refutation" : "avatar_refutation",
                            std::move(pp), {});
                        proof_->set_refutation(rpid);
                    }
                    return true;
                }
                if (so.did_split) return apply_avatar_diff(so);
            }
        } else if (became_taut || became_subsumed) {
            return false;
        }

        if (cfg_.enable_ground_cc && tmp.lits.size() == 1 && tmp.splits.empty()) {
            if (ground_cc_.assert_unit(arena_, tmp.lits[0], tmp.origins, tmp.proof_id)) {
                ++stats_.ground_cc_unsat;
                unsat_origins_ = ground_cc_.unsat_origins();
                if (proof_) {
                    std::vector<uint32_t> cc_pids = ground_cc_.unsat_proof_ids();
                    if (cc_pids.empty() && tmp.proof_id != kNoProofStep) cc_pids.push_back(tmp.proof_id);
                    uint32_t rpid = proof_->record_step("ground_cc", std::move(cc_pids), {});
                    proof_->set_refutation(rpid);
                }
                return true;
            }
        }
        if (tmp.splits.empty() && tmp.lits.size() <= 12) {
            if (global_sub_.add_ground_clause(arena_, tmp.lits, tmp.origins, tmp.proof_id)) {
                unsat_origins_ = global_sub_.unsat_origins();
                if (proof_) {
                    uint32_t rpid = proof_->record_step(
                        "global_subsumption", global_sub_.unsat_proof_ids(), {});
                    proof_->set_refutation(rpid);
                }
                return true;
            }
        }
        if (cfg_.enable_avatar && tmp.lits.size() == 1) {
            const bool intern_th = (tctx_ && tctx_->has_theory);
            auto po = avatar_.propagate_unit_ground(
                arena_, tmp.lits[0], tmp.splits, tmp.origins, intern_th, tmp.proof_id);
            if (po.sat_unsat) {
                stats_.avatar_conflicts = avatar_.num_sat_conflicts();
                stats_.avatar_theory_conflicts = avatar_.num_theory_conflicts();
                unsat_origins_ = std::move(po.unsat_origins);
                if (proof_) {
                    std::vector<uint32_t> pp = po.unsat_proof_ids;
                    if (pp.empty() && tmp.proof_id != kNoProofStep) pp.push_back(tmp.proof_id);
                    uint32_t rpid = proof_->record_step(
                        po.theory_involved ? "avatar_theory_refutation" : "avatar_refutation",
                        std::move(pp), {});
                    proof_->set_refutation(rpid);
                }
                return true;
            }
            if (po.model_changed && apply_avatar_diff(po)) return true;
        }

        uint32_t cid = alloc_clause(
            std::move(tmp.lits), std::move(tmp.splits), std::move(tmp.origins),
            false, goal_dist, tmp.proof_id);
        record_seen_clause(cid);
        maybe_record_induct_candidate(*clauses_[cid]);
        for (uint32_t comp : clauses_[cid]->splits) {
            clauses_by_comp_[comp].push_back(cid);
        }
        if (cfg_.otter_passive_units && clauses_[cid]->lits.size() == 1) {
            index_unit_clause(cid);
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
                             uint32_t target_cid,
                             std::vector<uint32_t>& used_splits,
                             std::vector<uint32_t>& used_origins,
                             std::vector<uint32_t>* used_pids,
                             bool& changed,
                             uint32_t& steps) {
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
            bool arg_changed = false;
            for (uint16_t i = 0; i < ar; ++i) {
                FoTermId a = arena_.arg_at(off, i);
                FoTermId na = demodulate_term(a, target_cid, used_splits, used_origins, used_pids, arg_changed, steps);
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
            const DemodEntry e = demod_cands_[i];
            if (e.clause_id == target_cid) continue;
            FoClause* dc = clauses_[e.clause_id].get();
            if (!dc || dc->is_dead || dc->is_frozen) continue;
            if (!dc->is_active && !cfg_.otter_passive_units) continue;
            FoSubst subst;
            if (fo_match(arena_, e.lhs, t, subst)) {
                FoTermId rhs_inst = fo_apply_match_subst(arena_, e.rhs, subst);
                if (rhs_inst != t && kbo_compare(arena_, t, rhs_inst) == KboOrd::GT) {
                    --steps;
                    ++stats_.demodulations;
                    changed = true;
                    used_splits = merge_splits(used_splits, dc->splits);
                    used_origins = merge_origins(used_origins, dc->origins);
                    if (used_pids && dc->proof_id != kNoProofStep) used_pids->push_back(dc->proof_id);
                    return demodulate_term(rhs_inst, target_cid, used_splits, used_origins, used_pids, changed, steps);
                }
            }
        }
        return t;
    }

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

    FoTermId sub_demod_term(FoTermId t, const FoClause& cl, size_t lit_idx,
                            std::vector<uint32_t>& used_origins,
                            std::vector<uint32_t>* used_pids,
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
                FoTermId na = sub_demod_term(a, cl, lit_idx, used_origins, used_pids, ach, steps);
                dst[i] = na;
            }
            if (ach) {
                changed = true;
                t = arena_.mk_app(sym, std::span<const FoTermId>(dst, ar));
            }
        }
        if (steps == 0) return t;
        const auto& bucket = sub_demod_by_sym_[arena_.sym_of(t)];
        for (const SubDemodRule& r : bucket) {
            if (r.cid == cl.id) continue;
            const FoClause* ac = clauses_[r.cid].get();
            if (!ac || ac->is_dead || !ac->is_active || ac->is_frozen) continue;
            if (!splits_subset(ac->splits, cl.splits)) continue;
            FoSubst sub;
            if (!fo_match(arena_, r.lhs, t, sub)) continue;
            FoTermId rhs_inst = fo_apply_match_subst(arena_, r.rhs, sub);
            if (rhs_inst == t || kbo_compare(arena_, t, rhs_inst) != KboOrd::GT) continue;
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
                used_origins = merge_origins(used_origins, ac->origins);
                if (used_pids && ac->proof_id != kNoProofStep) used_pids->push_back(ac->proof_id);
                return rhs_inst;
            }
        }
        return t;
    }

    bool forward_simplify(FoClause& cl, bool& out_taut, bool& out_subsumed) {
        out_taut = false;
        out_subsumed = false;
        bool any_changed = false;
        const bool shield = shield_abs();

        // 1. Forward Demodulation (skip completely when no demodulators exist; avoid per-clause allocs!)
        if (demod_tree_.has_entries()) {
            const bool need_avatar_backup = cfg_.enable_avatar && avatar_.num_splits() > 0;
            if (need_avatar_backup) {
                fs_orig_splits_ = cl.splits;
                fs_orig_origins_ = cl.origins;
                fs_orig_lits_ = cl.lits;
            }
            const uint32_t orig_pid = cl.proof_id;

            uint32_t steps = 128;
            fs_demod_splits_ = cl.splits;
            fs_demod_origins_ = cl.origins;
            fs_demod_pids_.clear();
            if (proof_ && cl.proof_id != kNoProofStep) fs_demod_pids_.push_back(cl.proof_id);
            bool demod_changed = false;
            for (FoLit& l : cl.lits) {
                l.lhs = demodulate_term(l.lhs, cl.id, fs_demod_splits_, fs_demod_origins_,
                                        proof_ ? &fs_demod_pids_ : nullptr, demod_changed, steps);
                if (l.is_eq) {
                    l.rhs = demodulate_term(l.rhs, cl.id, fs_demod_splits_, fs_demod_origins_,
                                            proof_ ? &fs_demod_pids_ : nullptr, demod_changed, steps);
                }
            }
            if (demod_changed) {
                any_changed = true;
                if (need_avatar_backup && !splits_subset(fs_demod_splits_, fs_orig_splits_)) {
                    uint32_t backup_id = alloc_clause(
                        fs_orig_lits_, fs_orig_splits_, fs_orig_origins_, /*is_backup=*/true, 255, orig_pid);
                    clauses_[backup_id]->is_dead = true;
                    for (uint32_t s : fs_demod_splits_) {
                        if (!std::binary_search(fs_orig_splits_.begin(), fs_orig_splits_.end(), s)) {
                            restore_on_deact_[s].push_back(backup_id);
                        }
                    }
                }
                cl.splits = fs_demod_splits_;
                cl.origins = fs_demod_origins_;
                if (normalize_clause_lits(arena_, cl.lits, arith_ctx_, shield)) {
                    out_taut = true;
                    return true;
                }
                if (proof_) cl.proof_id = proof_->record_step("demodulation", fs_demod_pids_, cl.lits);
                if (cl.lits.empty()) return true;
                // Re-run arithmetic folding, GVE & INE after demodulation exposes numeric terms!
                if (arith_ctx_ && arith_ctx_->has_arith()) {
                    ArithSimpResult asr = arith_ctx_->simplify_clause_arith(
                        arena_, cl.lits, &stats_.arith_simplifications);
                    sync_sym_tables();
                    if (asr == ArithSimpResult::Tautology) { out_taut = true; return true; }
                    if (asr == ArithSimpResult::Modified) {
                        if (normalize_clause_lits(arena_, cl.lits, arith_ctx_, shield)) { out_taut = true; return true; }
                        if (proof_) cl.proof_id = proof_->record_step("arith_simplify", {cl.proof_id}, cl.lits);
                        if (cl.lits.empty()) return true;
                    }
                    if (cfg_.enable_gve) {
                        ArithSimpResult gr = arith_ctx_->apply_gve(
                            arena_, cl.lits, shield, &stats_.gve_eliminations);
                        sync_sym_tables();
                        if (gr == ArithSimpResult::Tautology) { out_taut = true; return true; }
                        if (gr == ArithSimpResult::Modified) {
                            if (normalize_clause_lits(arena_, cl.lits, arith_ctx_, shield)) { out_taut = true; return true; }
                            if (proof_) cl.proof_id = proof_->record_step("gve", {cl.proof_id}, cl.lits);
                            if (cl.lits.empty()) return true;
                        }
                    }
                    if (cfg_.enable_ine) {
                        ArithSimpResult ir = arith_ctx_->apply_ine(
                            arena_, cl.lits, /*max_pairs=*/4, &stats_.ine_eliminations);
                        sync_sym_tables();
                        if (ir == ArithSimpResult::Tautology) { out_taut = true; return true; }
                        if (ir == ArithSimpResult::Modified) {
                            if (normalize_clause_lits(arena_, cl.lits, arith_ctx_, shield)) { out_taut = true; return true; }
                            if (proof_) cl.proof_id = proof_->record_step("ine", {cl.proof_id}, cl.lits);
                            if (cl.lits.empty()) return true;
                        }
                    }
                }
            }
        }

        // 1b. Forward Subsumption Demodulation (2-literal conditional rewrite rules, splits_subset only!)
        if (cl.lits.size() >= 2 && has_sub_demod_rules_) {
            uint32_t sd_steps = 16;
            bool sd_changed = false;
            fs_sd_pids_.clear();
            if (proof_ && cl.proof_id != kNoProofStep) fs_sd_pids_.push_back(cl.proof_id);
            for (size_t li = 0; li < cl.lits.size() && sd_steps > 0; ++li) {
                cl.lits[li].lhs = sub_demod_term(cl.lits[li].lhs, cl, li, cl.origins,
                                                 proof_ ? &fs_sd_pids_ : nullptr, sd_changed, sd_steps);
                if (cl.lits[li].is_eq && sd_steps > 0) {
                    cl.lits[li].rhs = sub_demod_term(cl.lits[li].rhs, cl, li, cl.origins,
                                                     proof_ ? &fs_sd_pids_ : nullptr, sd_changed, sd_steps);
                }
            }
            if (sd_changed) {
                any_changed = true;
                if (normalize_clause_lits(arena_, cl.lits, arith_ctx_, shield)) {
                    out_taut = true;
                    return true;
                }
                if (proof_) cl.proof_id = proof_->record_step("subsumption_demodulation", fs_sd_pids_, cl.lits);
                if (cl.lits.empty()) return true;
            }
        }

        // 2. Symbol-Indexed Forward Unit Subsumption & Unit Subsumption Resolution!
        auto check_unit_bucket = [&](const std::vector<uint32_t>& bucket, size_t lit_idx,
                                     const FoClause*& out_unit) -> int {
            const FoLit& tl = cl.lits[lit_idx];
            for (uint32_t aid : bucket) {
                if (aid == cl.id) continue;
                const FoClause* ac = clauses_[aid].get();
                if (!ac || ac->is_dead || ac->is_frozen) continue;
                if (!ac->is_active) {
                    if (!cfg_.otter_passive_units) continue;
                    if (cl.id != kNoClause && aid >= cl.id) continue;
                }
                if (!splits_subset(ac->splits, cl.splits)) continue;
                int m = match_unit_against_lit(*ac, tl);
                if (m != 0) {
                    out_unit = ac;
                    return m;
                }
            }
            return 0;
        };

        fs_ur_pids_.clear();
        bool unit_res_changed = false;
        if (proof_ && cl.proof_id != kNoProofStep) fs_ur_pids_.push_back(cl.proof_id);
        for (size_t i = 0; i < cl.lits.size(); ) {
            const FoLit& tl = cl.lits[i];
            const FoClause* hit_unit = nullptr;
            int res = 0;
            if (!tl.is_eq) {
                res = check_unit_bucket(unit_pred_by_sym_[arena_.sym_of(tl.lhs)], i, hit_unit);
            } else {
                if (!is_var(tl.lhs)) {
                    res = check_unit_bucket(unit_eq_by_sym_[arena_.sym_of(tl.lhs)], i, hit_unit);
                }
                if (res == 0 && !is_var(tl.rhs) &&
                    (is_var(tl.lhs) || arena_.sym_of(tl.rhs) != arena_.sym_of(tl.lhs))) {
                    res = check_unit_bucket(unit_eq_by_sym_[arena_.sym_of(tl.rhs)], i, hit_unit);
                }
                if (res == 0 && !unit_eq_var_.empty()) {
                    res = check_unit_bucket(unit_eq_var_, i, hit_unit);
                }
            }
            if (res == 1) {
                ++stats_.subsumptions;
                out_subsumed = true;
                return any_changed;
            }
            if (res == -1) {
                cl.lits.erase(cl.lits.begin() + static_cast<std::ptrdiff_t>(i));
                if (hit_unit) {
                    cl.origins = merge_origins(cl.origins, hit_unit->origins);
                    if (proof_ && hit_unit->proof_id != kNoProofStep) fs_ur_pids_.push_back(hit_unit->proof_id);
                }
                any_changed = true;
                unit_res_changed = true;
                if (cl.lits.empty()) {
                    if (proof_) cl.proof_id = proof_->record_step("unit_resolution", fs_ur_pids_, {});
                    return true;
                }
                continue;
            }
            ++i;
        }
        if (unit_res_changed && proof_) {
            cl.proof_id = proof_->record_step("unit_resolution", fs_ur_pids_, cl.lits);
        }

        // 3. Feature-Vector & Rarest-Symbol Indexed Multi-Literal Forward Subsumption (lengths 2..6).
        if (cl.lits.size() >= 2 && cl.lits.size() <= 6 &&
            (has_active_multi_ || !active_multi_nosym_.empty())) {
            const ClauseFV target_fv =
                (!any_changed && cl.fv.num_lits == cl.lits.size())
                    ? cl.fv
                    : compute_clause_fv(arena_, cl.lits);
            size_t sub_checks = 0;
            constexpr size_t kMaxSubChecks = 24;
            auto scan_bucket = [&](const std::vector<uint32_t>& bucket) -> bool {
                const size_t n = bucket.size();
                const size_t limit = std::min<size_t>(n, 192);
                for (size_t idx = 0; idx < limit; ++idx) {
                    uint32_t aid = bucket[n - 1 - idx];
                    if (aid == cl.id) continue;
                    const FoClause* ac = clauses_[aid].get();
                    if (!ac || ac->is_dead || !ac->is_active || ac->is_frozen) continue;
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
                const auto& b = active_multi_by_sym_[cl_syms[si]];
                if (!b.empty() && scan_bucket(b)) return any_changed;
            }
            if (sub_checks < kMaxSubChecks && !active_multi_nosym_.empty()) {
                if (scan_bucket(active_multi_nosym_)) return any_changed;
            }
        }

        if (any_changed) {
            if (normalize_clause_lits(arena_, cl.lits, arith_ctx_, shield)) {
                out_taut = true;
                return true;
            }
        }
        return any_changed;
    }

    FoTermId rewrite_term_with_rule(FoTermId t, FoTermId g_lhs, FoSymId g_lhs_sym,
                                    FoTermId g_rhs, bool& rewritten) {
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
                FoTermId na = rewrite_term_with_rule(a, g_lhs, g_lhs_sym, g_rhs, rewritten);
                if (na != a) ch = true;
                dst[i] = na;
            }
            if (ch) {
                t = arena_.mk_app(sym, std::span<const FoTermId>(dst, ar));
            }
        }
        if (sym != g_lhs_sym) return t;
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

    static inline uint64_t sym_bloom_bit(FoSymId sym) noexcept {
        return 1ULL << (((sym * 0x9e3779b9u) >> 26) & 63u);
    }

    void backward_simplify(const FoClause& given, std::vector<GenClause>& requeue) {
        const bool is_unit = (given.lits.size() == 1);
        const bool can_bwd_sub = (given.lits.size() <= 4);
        const bool can_bwd_demod_l =
            is_unit && given.lits[0].is_eq && given.lits[0].positive && !is_var(given.lits[0].lhs);
        const bool can_bwd_demod_r =
            is_unit && given.lits[0].is_eq && given.lits[0].positive && !given.is_oriented_unit_eq &&
            given.lits[0].lhs != given.lits[0].rhs && !is_var(given.lits[0].rhs) &&
            kbo_compare(arena_, given.lits[0].lhs, given.lits[0].rhs) == KboOrd::INCOMP;
        if (!can_bwd_sub && !can_bwd_demod_l && !can_bwd_demod_r) return;

        const FoTermId g_lhs = (can_bwd_demod_l || can_bwd_demod_r) ? given.lits[0].lhs : kNullTerm;
        const FoTermId g_rhs = (can_bwd_demod_l || can_bwd_demod_r) ? given.lits[0].rhs : kNullTerm;
        const FoSymId g_lhs_sym = can_bwd_demod_l ? arena_.sym_of(g_lhs) : 0u;
        const FoSymId g_rhs_sym = can_bwd_demod_r ? arena_.sym_of(g_rhs) : 0u;
        const uint64_t demod_l_bit = can_bwd_demod_l ? sym_bloom_bit(g_lhs_sym) : 0ULL;
        const uint64_t demod_r_bit = can_bwd_demod_r ? sym_bloom_bit(g_rhs_sym) : 0ULL;
        const bool unit_pos = is_unit ? given.lits[0].positive : false;
        const bool unit_eq = is_unit ? given.lits[0].is_eq : false;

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
            if (is_unit && ac->lits.size() >= 2) {
                // Fast FV pre-filter before scanning literals for backward unit resolution!
                const bool opp_pol_present = unit_pos ? (ac->fv.num_neg > 0) : (ac->fv.num_pos > 0);
                const bool kind_present = unit_eq ? (ac->fv.num_eq > 0) : (ac->fv.num_pred > 0);
                if (opp_pol_present && kind_present &&
                    (given.fv.sym_bloom & ~ac->fv.sym_bloom) == 0ULL) {
                    bool resolved_any = false;
                    bwd_kept_.clear();
                    for (size_t li = 0; li < ac->lits.size(); ++li) {
                        const FoLit& tl = ac->lits[li];
                        if (tl.is_eq == unit_eq && tl.positive != unit_pos &&
                            match_unit_against_lit(given, tl) == -1) {
                            if (!resolved_any) {
                                resolved_any = true;
                                bwd_kept_.insert(bwd_kept_.end(), ac->lits.begin(),
                                                 ac->lits.begin() + static_cast<std::ptrdiff_t>(li));
                            }
                        } else if (resolved_any) {
                            bwd_kept_.push_back(tl);
                        }
                    }
                    if (resolved_any) {
                        ++stats_.subsumptions;
                        ac->is_dead = true;
                        ac->is_active = false;
                        std::vector<uint32_t> pp;
                        if (proof_) pp = {ac->proof_id, given.proof_id};
                        requeue.push_back(GenClause{
                            std::vector<FoLit>(bwd_kept_.begin(), bwd_kept_.end()),
                            ac->splits, merge_origins(ac->origins, given.origins),
                            "unit_resolution", std::move(pp)});
                        return;
                    }
                }
            }
            if (can_bwd_demod_l || can_bwd_demod_r) {
                const bool try_l = can_bwd_demod_l && ((ac->fv.sym_bloom & demod_l_bit) != 0ULL);
                const bool try_r = can_bwd_demod_r && ((ac->fv.sym_bloom & demod_r_bit) != 0ULL);
                if (try_l || try_r) {
                    bool rewritten = false;
                    bwd_nlits_ = ac->lits;
                    for (FoLit& l : bwd_nlits_) {
                        if (try_l) {
                            l.lhs = rewrite_term_with_rule(l.lhs, g_lhs, g_lhs_sym, g_rhs, rewritten);
                            if (l.is_eq) l.rhs = rewrite_term_with_rule(l.rhs, g_lhs, g_lhs_sym, g_rhs, rewritten);
                        }
                        if (try_r) {
                            l.lhs = rewrite_term_with_rule(l.lhs, g_rhs, g_rhs_sym, g_lhs, rewritten);
                            if (l.is_eq) l.rhs = rewrite_term_with_rule(l.rhs, g_rhs, g_rhs_sym, g_lhs, rewritten);
                        }
                    }
                    if (rewritten) {
                        ac->is_dead = true;
                        ac->is_active = false;
                        std::vector<uint32_t> pp;
                        if (proof_) pp = {ac->proof_id, given.proof_id};
                        requeue.push_back(GenClause{
                            std::vector<FoLit>(bwd_nlits_.begin(), bwd_nlits_.end()),
                            ac->splits, merge_origins(ac->origins, given.origins),
                            "demodulation", std::move(pp)});
                    }
                }
            }
        };

        size_t scanned = 0;
        if (can_bwd_demod_l && can_bwd_demod_r) {
            for (uint32_t aid : active_by_sym_[g_lhs_sym]) {
                if ((++scanned & 255u) == 0 && is_expired()) return;
                process_candidate(aid);
            }
            if (g_rhs_sym != g_lhs_sym) {
                for (uint32_t aid : active_by_sym_[g_rhs_sym]) {
                    if ((++scanned & 255u) == 0 && is_expired()) return;
                    process_candidate(aid);
                }
            }
            return;
        }

        bwd_gsyms_.clear();
        for (const FoLit& l : given.lits) {
            arena_.collect_syms(l.lhs, bwd_gsyms_);
            if (l.is_eq && !can_bwd_demod_l) arena_.collect_syms(l.rhs, bwd_gsyms_);
        }
        if (!bwd_gsyms_.empty()) {
            const std::vector<uint32_t>* best_bucket = nullptr;
            for (FoSymId s : bwd_gsyms_) {
                const auto& b = active_by_sym_[s];
                if (b.empty()) return;
                if (!best_bucket || b.size() < best_bucket->size()) {
                    best_bucket = &b;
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

        for (uint32_t aid : active_clauses_) {
            if ((++scanned & 255u) == 0 && is_expired()) return;
            process_candidate(aid);
        }
    }

    uint64_t estimate_memory_bytes() const noexcept {
        uint64_t bytes = static_cast<uint64_t>(arena_.num_nodes()) * 40ULL +
                         static_cast<uint64_t>(live_passive_count_ + active_clauses_.size()) * 256ULL +
                         static_cast<uint64_t>(weight_q_.size()) * 16ULL +
                         static_cast<uint64_t>(age_q_.size()) * 4ULL +
                         static_cast<uint64_t>(subterm_pool_.size()) * sizeof(SubtermPos) +
                         static_cast<uint64_t>(path_pool_.size()) * sizeof(uint16_t);
        return bytes;
    }

    void compact_dead_indices(uint32_t protected_gid = kNoClause) {
        auto is_live = [&](uint32_t cid) noexcept {
            const FoClause* c = clauses_[cid].get();
            return c && !c->is_dead && c->is_active && !c->is_frozen;
        };
        auto is_live_unit = [&](uint32_t cid) noexcept {
            const FoClause* c = clauses_[cid].get();
            if (!c || c->is_dead) return false;
            return cfg_.otter_passive_units ? true : (c->is_active && !c->is_frozen);
        };
        auto sweep_ids = [&](std::vector<uint32_t>& v, auto&& pred) {
            if (!v.empty()) {
                v.erase(std::remove_if(v.begin(), v.end(), [&](uint32_t id) { return !pred(id); }), v.end());
            }
        };
        sweep_ids(active_clauses_, is_live);
        sweep_ids(active_multi_nosym_, is_live);
        sweep_ids(unit_eq_var_, is_live_unit);
        for (auto& v : active_by_sym_) sweep_ids(v, is_live);
        for (auto& v : active_multi_by_sym_) sweep_ids(v, is_live);
        for (auto& v : unit_pred_by_sym_) sweep_ids(v, is_live_unit);
        for (auto& v : unit_eq_by_sym_) sweep_ids(v, is_live_unit);
        for (auto& v : sub_demod_by_sym_) {
            if (!v.empty()) {
                v.erase(std::remove_if(v.begin(), v.end(), [&](const SubDemodRule& r) { return !is_live(r.cid); }), v.end());
            }
        }
        for (auto& v : ext_clauses_by_sort_) {
            if (!v.empty()) {
                v.erase(std::remove_if(v.begin(), v.end(), [&](const ExtClauseEntry& e) { return !is_live(e.cid); }), v.end());
            }
        }
        for (auto& v : neg_eq_by_sort_) {
            if (!v.empty()) {
                v.erase(std::remove_if(v.begin(), v.end(), [&](const NegEqEntry& e) { return !is_live(e.cid); }), v.end());
            }
        }
        demod_tree_.compact([&](const DemodEntry& e) { return is_live_unit(e.clause_id); });
        pos_pred_tree_.compact([&](const PredLitEntry& e) { return is_live(e.cid); });
        neg_pred_tree_.compact([&](const PredLitEntry& e) { return is_live(e.cid); });
        sup_from_tree_.compact([&](const SupFromEntry& e) { return is_live(e.cid); });
        sup_into_tree_.compact([&](uint32_t pid) { return is_live(subterm_pool_[pid].cid); });
        sup_from_var_.erase(
            std::remove_if(sup_from_var_.begin(), sup_from_var_.end(),
                           [&](const SupFromEntry& e) { return !is_live(e.cid); }),
            sup_from_var_.end());
        for (auto& v : sup_into_by_sym_) {
            if (!v.empty()) {
                v.erase(std::remove_if(v.begin(), v.end(),
                                       [&](uint32_t pid) { return !is_live(subterm_pool_[pid].cid); }),
                        v.end());
            }
        }

        // Sweep dead entries from `seen_clauses_` and AVATAR maps, and release dead FoClause memory!
        for (auto it = seen_clauses_.begin(); it != seen_clauses_.end(); ) {
            auto& bucket = it->second;
            bucket.erase(std::remove_if(bucket.begin(), bucket.end(), [&](uint32_t id) {
                const FoClause* c = clauses_[id].get();
                return !c || c->is_dead || c->is_backup;
            }), bucket.end());
            if (bucket.empty()) it = seen_clauses_.erase(it);
            else ++it;
        }
        for (auto& [_, vec] : clauses_by_comp_) {
            vec.erase(std::remove_if(vec.begin(), vec.end(), [&](uint32_t id) {
                const FoClause* c = clauses_[id].get();
                return !c || c->is_dead;
            }), vec.end());
        }
        for (auto& [_, vec] : frozen_by_comp_) {
            vec.erase(std::remove_if(vec.begin(), vec.end(), [&](uint32_t id) {
                const FoClause* c = clauses_[id].get();
                return !c || c->is_dead || !c->is_frozen;
            }), vec.end());
        }

        // Free dead FoClause heap buffers (preserving slot indices as nullptr) and recount live passives.
        uint64_t actual_live_passive = 0;
        for (size_t i = 0; i < clauses_.size(); ++i) {
            if (i == protected_gid) continue;
            FoClause* c = clauses_[i].get();
            if (!c) continue;
            if (c->is_dead && !c->is_backup) {
                clauses_[i].reset();
            } else if (!c->is_dead && !c->is_active && !c->is_frozen && !c->is_backup) {
                ++actual_live_passive;
            }
        }
        live_passive_count_ = actual_live_passive;

        // Compact `age_q_` when head drift grows large.
        if (age_head_ >= 4096 && age_head_ * 2 >= age_q_.size()) {
            std::vector<uint32_t> live_age;
            live_age.reserve(age_q_.size() - age_head_);
            for (size_t i = age_head_; i < age_q_.size(); ++i) {
                uint32_t id = age_q_[i];
                const FoClause* c = clauses_[id].get();
                if (c && !c->is_dead && !c->is_active && !c->is_frozen && !c->is_backup) {
                    live_age.push_back(id);
                }
            }
            age_q_ = std::move(live_age);
            age_head_ = 0;
        }

        // Soft memory watermark: tighten LRS frontier and evict heaviest non-seed passive clauses
        // so long-running (60s–1200s) saturation stays strictly memory-bounded!
        const bool over_clause_wm = (live_passive_count_ > cfg_.soft_retained_clause_watermark);
        const bool over_mem_wm = (estimate_memory_bytes() > cfg_.soft_memory_watermark_bytes);
        if (over_clause_wm || over_mem_wm ||
            (weight_q_.size() > 16384 && weight_q_.size() > (live_passive_count_ + 1024) * 3)) {
            ++stats_.watermark_compactions;

            std::vector<WeightItem> live_items;
            live_items.reserve(static_cast<size_t>(live_passive_count_) + 16);
            while (!weight_q_.empty()) {
                WeightItem wi = weight_q_.top();
                weight_q_.pop();
                const FoClause* c = clauses_[wi.id].get();
                if (c && !c->is_dead && !c->is_active && !c->is_frozen && !c->is_backup) {
                    live_items.push_back(wi);
                }
            }

            const size_t min_evict = std::min<size_t>(1024u, static_cast<size_t>(cfg_.soft_retained_clause_watermark));
            if ((over_clause_wm || over_mem_wm) && live_items.size() > min_evict) {
                // Tighten LRS frontier aggressively and prune heaviest non-unit, non-seed passive clauses!
                uint32_t tightened = std::max<uint32_t>(
                    20u, std::min<uint32_t>(lrs_weight_limit_ - std::max<uint32_t>(1u, lrs_weight_limit_ / 5u),
                                            recent_given_weight_ + 10u));
                if (tightened < lrs_weight_limit_) lrs_weight_limit_ = tightened;

                const size_t target_keep = std::max<size_t>(
                    32u, static_cast<size_t>((cfg_.soft_retained_clause_watermark * 3u) / 4u));
                std::sort(live_items.begin(), live_items.end(), [](const WeightItem& a, const WeightItem& b) {
                    if (a.score != b.score) return a.score < b.score;
                    return a.id < b.id;
                });

                std::vector<WeightItem> kept_items;
                kept_items.reserve(std::min(live_items.size(), target_keep + 256));
                for (size_t k = 0; k < live_items.size(); ++k) {
                    const WeightItem& wi = live_items[k];
                    FoClause* c = clauses_[wi.id].get();
                    if (!c) continue;
                    const bool protect = (wi.id == protected_gid) || (c->lits.size() == 1) || (c->goal_dist == 0);
                    const bool over_frontier = (!protect) &&
                                               (kept_items.size() >= target_keep || c->weight > lrs_weight_limit_);
                    if (over_frontier) {
                        c->is_dead = true;
                        clauses_[wi.id].reset();
                        lrs_dropped_any_ = true;
                        ++stats_.lrs_pruned;
                    } else {
                        kept_items.push_back(wi);
                    }
                }
                live_items = std::move(kept_items);
                live_passive_count_ = live_items.size();
            }

            for (const WeightItem& wi : live_items) {
                weight_q_.push(wi);
            }
        }
    }

    void index_subterms_of(uint32_t cid, uint32_t lit_idx, bool in_rhs,
                           FoTermId root, std::vector<uint16_t>& path) {
        if (is_var(root)) return;
        const FoSymId sym = arena_.sym_of(root);
        const uint32_t p_off = static_cast<uint32_t>(path_pool_.size());
        const uint16_t p_len = static_cast<uint16_t>(path.size());
        path_pool_.insert(path_pool_.end(), path.begin(), path.end());

        const uint32_t pos_id = static_cast<uint32_t>(subterm_pool_.size());
        subterm_pool_.push_back(
            SubtermPos{cid, lit_idx, p_off, p_len, in_rhs, compute_term_sig(arena_, root), root});
        sup_into_by_sym_[sym].push_back(pos_id);
        sup_into_tree_.insert(arena_, root, pos_id);

        const uint32_t aoff = arena_.node(root).args_offset;
        const uint16_t ar = arena_.arity_of(root);
        for (uint16_t i = 0; i < ar; ++i) {
            path.push_back(i);
            index_subterms_of(cid, lit_idx, in_rhs, arena_.arg_at(aoff, i), path);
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
        if (!c || c->is_dead) return;
        if (!c->is_active && !c->is_frozen && !c->is_backup && live_passive_count_ > 0) {
            --live_passive_count_;
        }
        c->is_active = true;
        active_clauses_.push_back(cid);

        act_csyms_.clear();
        for (const FoLit& l : c->lits) {
            arena_.collect_syms(l.lhs, act_csyms_);
            if (l.is_eq) arena_.collect_syms(l.rhs, act_csyms_);
        }
        for (FoSymId s : act_csyms_) active_by_sym_[s].push_back(cid);

        if (c->lits.size() == 1) {
            if (!cfg_.otter_passive_units) {
                index_unit_clause(cid);
            }
        } else {
            if (c->lits.size() <= 8) {
                if (act_csyms_.empty()) {
                    active_multi_nosym_.push_back(cid);
                } else {
                    FoSymId rarest = act_csyms_[0];
                    uint32_t min_f = arena_.sym_info(rarest).freq;
                    for (size_t si = 1; si < act_csyms_.size(); ++si) {
                        uint32_t f = arena_.sym_info(act_csyms_[si]).freq;
                        if (f < min_f) {
                            min_f = f;
                            rarest = act_csyms_[si];
                        }
                    }
                    active_multi_by_sym_[rarest].push_back(cid);
                    has_active_multi_ = true;
                }
            }
            if (c->lits.size() == 2) {
                for (uint32_t ei = 0; ei < 2; ++ei) {
                    const FoLit& el = c->lits[ei];
                    if (!el.is_eq || !el.positive || el.lhs == el.rhs) continue;
                    KboOrd o = kbo_compare(arena_, el.lhs, el.rhs);
                    if (o == KboOrd::GT && !is_var(el.lhs)) {
                        auto& b = sub_demod_by_sym_[arena_.sym_of(el.lhs)];
                        if (b.size() < 64) {
                            b.push_back(SubDemodRule{cid, ei, el.lhs, el.rhs});
                            has_sub_demod_rules_ = true;
                        }
                    } else if (o == KboOrd::INCOMP) {
                        if (!is_var(el.lhs)) {
                            auto& b = sub_demod_by_sym_[arena_.sym_of(el.lhs)];
                            if (b.size() < 64) {
                                b.push_back(SubDemodRule{cid, ei, el.lhs, el.rhs});
                                has_sub_demod_rules_ = true;
                            }
                        }
                        if (!is_var(el.rhs)) {
                            auto& b = sub_demod_by_sym_[arena_.sym_of(el.rhs)];
                            if (b.size() < 64) {
                                b.push_back(SubDemodRule{cid, ei, el.rhs, el.lhs});
                                has_sub_demod_rules_ = true;
                            }
                        }
                    }
                }
            }
            // Index extensionality clauses (`X = Y ∨ C`, distinct vars) for Extensionality Resolution!
            uint32_t ext_eq_idx = 0;
            if (is_extensionality_clause(arena_, *c, ext_eq_idx)) {
                FoSortId es = var_sort(c->lits[ext_eq_idx].lhs);
                if (es < ext_clauses_by_sort_.size() && ext_clauses_by_sort_[es].size() < 64) {
                    ext_clauses_by_sort_[es].push_back(ExtClauseEntry{cid, ext_eq_idx});
                }
            }
        }

        std::vector<uint16_t> path;
        for (uint32_t li : c->eligible_lits) {
            const FoLit& l = c->lits[li];
            if (!l.is_eq) {
                auto& tree = l.positive ? pos_pred_tree_ : neg_pred_tree_;
                tree.insert(arena_, l.lhs, PredLitEntry{cid, li});
                const uint32_t aoff = arena_.node(l.lhs).args_offset;
                const uint16_t ar = arena_.arity_of(l.lhs);
                for (uint16_t i = 0; i < ar; ++i) {
                    path.clear();
                    path.push_back(i);
                    index_subterms_of(cid, li, false, arena_.arg_at(aoff, i), path);
                }
            } else {
                if (!l.positive && !(is_var(l.lhs) && is_var(l.rhs))) {
                    FoSortId ns = arena_.sort_of(l.lhs);
                    if (ns < neg_eq_by_sort_.size() && neg_eq_by_sort_[ns].size() < 256) {
                        neg_eq_by_sort_[ns].push_back(NegEqEntry{cid, li});
                    }
                }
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
                       std::span<const uint16_t> into_path,
                       std::vector<GenClause>& out) {
        const FoClause* into_c = clauses_[into_pos.cid].get();
        if (!into_c || into_c->is_dead || !into_c->is_active || into_c->is_frozen) return;
        if (is_var(into_pos.subterm)) return;

        if (!sig_compatible(from_sig, into_pos.sig)) return;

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
                FoTermId repl_lhs = arena_.replace_subterm_at(into_lit.lhs, into_path, fr_s);
                new_lit.lhs = fo_apply_subst(arena_, repl_lhs, subst);
                new_lit.rhs = t_inst;
            } else {
                KboOrd ts_ord = kbo_compare(arena_, t_inst, s_inst);
                if (ts_ord == KboOrd::LT || (into_lit.positive && ts_ord == KboOrd::EQ)) return;
                FoTermId repl_rhs = arena_.replace_subterm_at(into_lit.rhs, into_path, fr_s);
                new_lit.lhs = s_inst;
                new_lit.rhs = fo_apply_subst(arena_, repl_rhs, subst);
            }
        } else {
            FoTermId repl_atom = arena_.replace_subterm_at(into_lit.lhs, into_path, fr_s);
            new_lit.lhs = fo_apply_subst(arena_, repl_atom, subst);
        }

        std::vector<FoLit> nlits;
        nlits.reserve(from_c.lits.size() + into_c->lits.size());
        nlits.push_back(new_lit);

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
        std::vector<uint32_t> pp;
        if (proof_) pp = {from_c.proof_id, into_c->proof_id};
        out.push_back(GenClause{std::move(nlits),
                                merge_splits(from_c.splits, into_c->splits),
                                merge_origins(from_c.origins, into_c->origins),
                                "superposition", std::move(pp)});
    }

    // Sound Extensionality Resolution: resolve `X = Y ∨ C` with `s != t ∨ D`
    // yielding `C{X -> s, Y -> t} ∨ D` (and swapped `{X -> t, Y -> s}`), without
    // polluting `sup_from_var_`!
    void resolve_ext_pair(const FoClause& ext_c, uint32_t ext_eq_idx,
                          const FoClause& neq_c, uint32_t neq_idx,
                          std::vector<GenClause>& out) {
        const FoLit& exl = ext_c.lits[ext_eq_idx];
        const FoLit& nql = neq_c.lits[neq_idx];
        FoTermId xs = arena_.shift_vars(exl.lhs, kBank1);
        FoTermId ys = arena_.shift_vars(exl.rhs, kBank1);

        auto emit_dir = [&](FoTermId sx, FoTermId sy) {
            FoSubst sub;
            sub.bind(xs, sx);
            sub.bind(ys, sy);
            std::vector<FoLit> nlits;
            nlits.reserve(ext_c.lits.size() + neq_c.lits.size() - 2);
            for (size_t i = 0; i < ext_c.lits.size(); ++i) {
                if (i == ext_eq_idx) continue;
                FoLit l = ext_c.lits[i];
                l.lhs = fo_apply_match_subst(arena_, arena_.shift_vars(l.lhs, kBank1), sub);
                if (l.is_eq) l.rhs = fo_apply_match_subst(arena_, arena_.shift_vars(l.rhs, kBank1), sub);
                nlits.push_back(l);
            }
            for (size_t i = 0; i < neq_c.lits.size(); ++i) {
                if (i == neq_idx) continue;
                nlits.push_back(neq_c.lits[i]);
            }
            std::vector<uint32_t> pp;
            if (proof_) pp = {ext_c.proof_id, neq_c.proof_id};
            out.push_back(GenClause{std::move(nlits),
                                    merge_splits(ext_c.splits, neq_c.splits),
                                    merge_origins(ext_c.origins, neq_c.origins),
                                    "extensionality", std::move(pp)});
            ++stats_.ext_resolutions;
        };
        emit_dir(nql.lhs, nql.rhs);
        if (nql.lhs != nql.rhs) emit_dir(nql.rhs, nql.lhs);
    }

    bool has_potential_unit_for(const FoLit& lit) const noexcept {
        if (!lit.is_eq) {
            return !unit_pred_by_sym_[arena_.sym_of(lit.lhs)].empty();
        }
        if (!lit.positive) return true;
        if (!unit_eq_var_.empty()) return true;
        if (!is_var(lit.lhs) && !unit_eq_by_sym_[arena_.sym_of(lit.lhs)].empty()) return true;
        if (!is_var(lit.rhs) && !unit_eq_by_sym_[arena_.sym_of(lit.rhs)].empty()) return true;
        return false;
    }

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
            TermSig lsig = compute_term_sig(arena_, lit.lhs);
            push_from(unit_pred_by_sym_[arena_.sym_of(lit.lhs)], &lsig);
        } else {
            if (!is_var(lit.lhs)) push_from(unit_eq_by_sym_[arena_.sym_of(lit.lhs)], nullptr);
            if (out_units.size() < kCap && !is_var(lit.rhs) &&
                (is_var(lit.lhs) || arena_.sym_of(lit.rhs) != arena_.sym_of(lit.lhs))) {
                push_from(unit_eq_by_sym_[arena_.sym_of(lit.rhs)], nullptr);
            }
            if (out_units.size() < kCap && !unit_eq_var_.empty()) {
                push_from(unit_eq_var_, nullptr);
            }
        }
    }

    void run_ur_on_clause(const FoClause& c,
                          int pinned_lit,
                          const FoClause* pinned_unit,
                          std::vector<GenClause>& out,
                          size_t max_out) {
        const size_t k = c.lits.size();
        if (k < 2 || k > 4 || out.size() >= max_out) return;

        size_t missing = 0;
        for (size_t i = 0; i < k; ++i) {
            if (static_cast<int>(i) == pinned_lit) continue;
            // Never UR-resolve away a positive equality literal `s = t` against ground disequalities
            // (avoids O(N^2) instantiation of array read-over-write guards `I = J | ...` against `i_a != i_b`!).
            if ((c.lits[i].is_eq && c.lits[i].positive) || !has_potential_unit_for(c.lits[i])) {
                if (++missing > 1) return;
            }
        }

        std::array<std::vector<uint32_t>, 5> cands;
        std::array<bool, 5> can_er{};
        size_t empty_cnt = 0;
        for (size_t i = 0; i < k; ++i) {
            if (static_cast<int>(i) == pinned_lit) continue;
            if (c.lits[i].is_eq && c.lits[i].positive) {
                if (++empty_cnt > 1) return;
                continue;
            }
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

            std::sort(order.begin(), order.end(), [&](size_t a, size_t b) {
                size_t sa = (static_cast<int>(a) == pinned_lit) ? 0u : (cands[a].size() + (can_er[a] ? 1u : 0u));
                size_t sb = (static_cast<int>(b) == pinned_lit) ? 0u : (cands[b].size() + (can_er[b] ? 1u : 0u));
                return sa < sb;
            });

            FoSubst subst;
            std::vector<uint32_t> ur_pids;
            if (proof_ && c.proof_id != kNoProofStep) ur_pids.push_back(c.proof_id);
            auto dfs = [&](auto& self, size_t pos,
                           const std::vector<uint32_t>& cur_splits,
                           const std::vector<uint32_t>& cur_origins) -> void {
                if (out.size() >= max_out || steps_left == 0 || is_expired()) return;
                if (pos == order.size()) {
                    FoLit res = c.lits[keep_idx];
                    res.lhs = fo_apply_subst(arena_, res.lhs, subst);
                    if (res.is_eq) res.rhs = fo_apply_subst(arena_, res.rhs, subst);
                    std::vector<uint32_t> pp;
                    if (proof_) pp = ur_pids;
                    out.push_back(GenClause{std::vector<FoLit>{res}, cur_splits, cur_origins,
                                            "ur_resolution", std::move(pp)});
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
                    const size_t pid_saved = ur_pids.size();
                    if (proof_ && uc.proof_id != kNoProofStep) ur_pids.push_back(uc.proof_id);
                    if (!clit.is_eq) {
                        FoTermId ul_s = arena_.shift_vars(ul.lhs, bank);
                        if (fo_unify(arena_, clit.lhs, ul_s, subst)) {
                            self(self, pos + 1,
                                 merge_splits(cur_splits, uc.splits),
                                 merge_origins(cur_origins, uc.origins));
                        }
                        subst.truncate(saved);
                    } else {
                        FoTermId ul_l = arena_.shift_vars(ul.lhs, bank);
                        FoTermId ul_r = arena_.shift_vars(ul.rhs, bank);
                        if (fo_unify(arena_, clit.lhs, ul_l, subst) &&
                            fo_unify(arena_, clit.rhs, ul_r, subst)) {
                            self(self, pos + 1,
                                 merge_splits(cur_splits, uc.splits),
                                 merge_origins(cur_origins, uc.origins));
                        }
                        subst.truncate(saved);
                        if (ul.lhs != ul.rhs && out.size() < max_out && steps_left > 0) {
                            if (fo_unify(arena_, clit.lhs, ul_r, subst) &&
                                fo_unify(arena_, clit.rhs, ul_l, subst)) {
                                self(self, pos + 1,
                                     merge_splits(cur_splits, uc.splits),
                                     merge_origins(cur_origins, uc.origins));
                            }
                            subst.truncate(saved);
                        }
                    }
                    ur_pids.resize(pid_saved);
                };

                if (static_cast<int>(li) == pinned_lit) {
                    try_unit(*pinned_unit);
                    return;
                }
                if (can_er[li]) {
                    --steps_left;
                    if (fo_unify(arena_, clit.lhs, clit.rhs, subst)) {
                        self(self, pos + 1, cur_splits, cur_origins);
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
            dfs(dfs, 0, c.splits, c.origins);
        }
    }

    void generate_ur_resolution(const FoClause& g, std::vector<GenClause>& out) {
        if (!cfg_.enable_ur_resolution) return;
        const size_t before = out.size();
        if (g.lits.size() >= 2 && g.lits.size() <= 4) {
            run_ur_on_clause(g, -1, nullptr, out, before + 24);
        } else if (g.lits.size() == 1) {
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
            const auto& bucket = active_by_sym_[key_sym];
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
                    if (al.is_eq && al.positive) continue;
                    if (!al.is_eq && arena_.sym_of(al.lhs) != key_sym) continue;
                    run_ur_on_clause(*ac, static_cast<int>(li), &g, out, max_out);
                }
            }
        }
    }

    void generate_inferences(const FoClause& g, std::vector<GenClause>& out) {
        constexpr size_t kMaxOutFrom = 2048;
        constexpr size_t kMaxOutTotal = 4096;

        // 0. UR-Resolution (Unit-Resulting Resolution)
        generate_ur_resolution(g, out);
        if (is_expired()) return;

        // 0b. Extensionality Resolution (`X = Y ∨ C` with `s != t ∨ D`)
        {
            const size_t ext_cap = out.size() + 64;
            uint32_t ext_eq_idx = 0;
            if (is_extensionality_clause(arena_, g, ext_eq_idx)) {
                FoSortId es = var_sort(g.lits[ext_eq_idx].lhs);
                if (es < neg_eq_by_sort_.size()) {
                    for (const NegEqEntry& ne : neg_eq_by_sort_[es]) {
                        if (out.size() >= ext_cap || is_expired()) break;
                        if (ne.cid == g.id) continue;
                        const FoClause* nc = clauses_[ne.cid].get();
                        if (!nc || nc->is_dead || !nc->is_active || nc->is_frozen) continue;
                        resolve_ext_pair(g, ext_eq_idx, *nc, ne.lit_idx, out);
                    }
                }
            }
            for (uint32_t li : g.eligible_lits) {
                const FoLit& l = g.lits[li];
                if (!l.is_eq || l.positive || (is_var(l.lhs) && is_var(l.rhs))) continue;
                FoSortId ns = arena_.sort_of(l.lhs);
                if (ns < ext_clauses_by_sort_.size()) {
                    for (const ExtClauseEntry& ee : ext_clauses_by_sort_[ns]) {
                        if (out.size() >= ext_cap || is_expired()) break;
                        if (ee.cid == g.id) continue;
                        const FoClause* ec = clauses_[ee.cid].get();
                        if (!ec || ec->is_dead || !ec->is_active || ec->is_frozen) continue;
                        resolve_ext_pair(*ec, ee.eq_idx, g, li, out);
                    }
                }
            }
        }
        if (is_expired()) return;

        // 1. Equality Resolution on `g`: `s != t ∨ C` -> `Cσ`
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
                std::vector<uint32_t> pp;
                if (proof_) pp = {g.proof_id};
                out.push_back(GenClause{std::move(nlits), g.splits, g.origins,
                                        "equality_resolution", std::move(pp)});
            }
        };
        if (g.lits.size() == 2) {
            try_eq_res(0);
            try_eq_res(1);
        } else {
            for (uint32_t li : g.eligible_lits) try_eq_res(li);
        }

        // 2. Equality Factoring & Ordered Positive Predicate Factoring on `g`
        if (g.lits.size() >= 2) {
            for (uint32_t li : g.eligible_lits) {
                const FoLit& l1 = g.lits[li];
                if (!l1.positive) continue;

                if (!l1.is_eq) {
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
                        std::vector<uint32_t> pp;
                        if (proof_) pp = {g.proof_id};
                        out.push_back(GenClause{std::move(nlits), g.splits, g.origins,
                                                "predicate_factoring", std::move(pp)});
                    }
                    continue;
                }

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
                        std::vector<uint32_t> pp;
                        if (proof_) pp = {g.proof_id};
                        out.push_back(GenClause{std::move(nlits), g.splits, g.origins,
                                                "equality_factoring", std::move(pp)});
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
        for (uint32_t li : g.eligible_lits) {
            const FoLit& l = g.lits[li];
            if (l.is_eq) continue;
            const auto& opp_tree = l.positive ? neg_pred_tree_ : pos_pred_tree_;
            pred_cands_.clear();
            if (opp_tree.query_unifiable(arena_, l.lhs, pred_cands_, kMaxOutFrom)) {
                inference_truncated_ = true;
            }
            if (pred_cands_.empty()) continue;
            FoTermId gl_s = arena_.shift_vars(l.lhs, kBank1);
            size_t step = 0;
            for (const PredLitEntry& pe : pred_cands_) {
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
                std::vector<uint32_t> pp;
                if (proof_) pp = {g.proof_id, pc->proof_id};
                out.push_back(GenClause{std::move(nlits),
                                        merge_splits(g.splits, pc->splits),
                                        merge_origins(g.origins, pc->origins),
                                        "resolution", std::move(pp)});
                if (out.size() >= kMaxOutFrom) {
                    inference_truncated_ = true;
                    break;
                }
            }
        }
        if (is_expired()) return;

        // 4A. Superposition FROM `g` INTO Active (via zero-alloc Discrimination Tree<uint32_t>!)
        for (uint32_t li : g.eligible_lits) {
            const FoLit& l = g.lits[li];
            if (!l.is_eq || !l.positive) continue;
            KboOrd ord = kbo_compare(arena_, l.lhs, l.rhs);
            auto do_from = [&](FoTermId fl, FoTermId fr) {
                const TermSig f_sig = compute_term_sig(arena_, fl);
                size_t step = 0;
                if (is_var(fl)) {
                    FoSortId vs = var_sort(fl);
                    const uint32_t nsyms = arena_.num_syms();
                    for (uint32_t sym = 0; sym < nsyms; ++sym) {
                        if (sup_into_by_sym_[sym].empty()) continue;
                        if (arena_.sym_info(sym).ret_sort != vs) continue;
                        for (uint32_t pid : sup_into_by_sym_[sym]) {
                            if ((++step & 255u) == 0 && is_expired()) return;
                            const SubtermPos& pos = subterm_pool_[pid];
                            std::span<const uint16_t> pspan(path_pool_.data() + pos.path_offset, pos.path_len);
                            superpose_one(g, li, fl, fr, f_sig, pos, pspan, out);
                            if (out.size() >= kMaxOutFrom) {
                                inference_truncated_ = true;
                                return;
                            }
                        }
                    }
                } else {
                    into_cands_.clear();
                    if (sup_into_tree_.query_unifiable(arena_, fl, into_cands_, kMaxOutFrom)) {
                        inference_truncated_ = true;
                    }
                    for (uint32_t pid : into_cands_) {
                        if ((++step & 255u) == 0 && is_expired()) return;
                        const SubtermPos& pos = subterm_pool_[pid];
                        std::span<const uint16_t> pspan(path_pool_.data() + pos.path_offset, pos.path_len);
                        superpose_one(g, li, fl, fr, f_sig, pos, pspan, out);
                        if (out.size() >= kMaxOutFrom) {
                            inference_truncated_ = true;
                            return;
                        }
                    }
                }
            };
            if (ord != KboOrd::LT) do_from(l.lhs, l.rhs);
            if (ord != KboOrd::GT && l.lhs != l.rhs) do_from(l.rhs, l.lhs);
        }
        if (is_expired()) return;
        if (out.size() >= kMaxOutTotal) {
            inference_truncated_ = true;
            return;
        }

        // 4B. Superposition FROM Active INTO `g` (reusing flat `g_positions_` & `g_path_pool_`!)
        g_positions_.clear();
        g_path_pool_.clear();
        auto collect_g_pos = [&](auto& self, uint32_t li, bool in_rhs,
                                 FoTermId root, std::vector<uint16_t>& path) -> void {
            if (is_var(root)) return;
            const uint32_t p_off = static_cast<uint32_t>(g_path_pool_.size());
            const uint16_t p_len = static_cast<uint16_t>(path.size());
            g_path_pool_.insert(g_path_pool_.end(), path.begin(), path.end());
            g_positions_.push_back(
                SubtermPos{g.id, li, p_off, p_len, in_rhs, compute_term_sig(arena_, root), root});
            const uint32_t aoff = arena_.node(root).args_offset;
            const uint16_t ar = arena_.arity_of(root);
            for (uint16_t i = 0; i < ar; ++i) {
                path.push_back(i);
                self(self, li, in_rhs, arena_.arg_at(aoff, i), path);
                path.pop_back();
            }
        };
        act_path_.clear();
        for (uint32_t li : g.eligible_lits) {
            const FoLit& l = g.lits[li];
            if (!l.is_eq) {
                const uint32_t aoff = arena_.node(l.lhs).args_offset;
                const uint16_t ar = arena_.arity_of(l.lhs);
                for (uint16_t i = 0; i < ar; ++i) {
                    act_path_.clear();
                    act_path_.push_back(i);
                    collect_g_pos(collect_g_pos, li, false, arena_.arg_at(aoff, i), act_path_);
                }
            } else {
                KboOrd ord = kbo_compare(arena_, l.lhs, l.rhs);
                if (ord != KboOrd::LT) {
                    act_path_.clear();
                    collect_g_pos(collect_g_pos, li, false, l.lhs, act_path_);
                }
                if (ord != KboOrd::GT && l.lhs != l.rhs) {
                    act_path_.clear();
                    collect_g_pos(collect_g_pos, li, true, l.rhs, act_path_);
                }
            }
        }
        size_t step = 0;
        for (const SubtermPos& pos : g_positions_) {
            std::span<const uint16_t> pspan(g_path_pool_.data() + pos.path_offset, pos.path_len);
            from_cands_.clear();
            if (sup_from_tree_.query_unifiable(arena_, pos.subterm, from_cands_, kMaxOutTotal)) {
                inference_truncated_ = true;
            }
            for (const SupFromEntry& fe : from_cands_) {
                if ((++step & 255u) == 0 && is_expired()) return;
                if (fe.cid == g.id) continue;
                const FoClause* fc = clauses_[fe.cid].get();
                if (!fc || fc->is_dead || !fc->is_active || fc->is_frozen) continue;
                superpose_one(*fc, fe.lit_idx, fe.from_lhs, fe.from_rhs, fe.sig, pos, pspan, out);
                if (out.size() >= kMaxOutTotal) {
                    inference_truncated_ = true;
                    return;
                }
            }
            FoSortId psort = arena_.sort_of(pos.subterm);
            for (const SupFromEntry& fe : sup_from_var_) {
                if ((++step & 255u) == 0 && is_expired()) return;
                if (fe.cid == g.id) continue;
                if (var_sort(fe.from_lhs) != psort) continue;
                const FoClause* fc = clauses_[fe.cid].get();
                if (!fc || fc->is_dead || !fc->is_active || fc->is_frozen) continue;
                superpose_one(*fc, fe.lit_idx, fe.from_lhs, fe.from_rhs, fe.sig, pos, pspan, out);
                if (out.size() >= kMaxOutTotal) {
                    inference_truncated_ = true;
                    return;
                }
            }
        }
    }

    // =========================================================================
    // In-Processing Induction (guarded by `cfg_.enable_inproc_induct` AND
    // `thread_local g_in_inproc_induct` RAII guard — zero circular recursion!).
    // =========================================================================

    bool is_reconstructible_term(FoTermId t) const noexcept {
        if (is_var(t) || t == kNullTerm) return false;
        const FoSymId sid = arena_.sym_of(t);
        const FoSymInfo& si = arena_.sym_info(sid);
        if (si.is_aux_def) return false;
        if (!tctx_) return false;
        const bool known_const = (sid < tctx_->sym_to_helix_const.size() && tctx_->sym_to_helix_const[sid] != nullptr);
        const bool known_fn = (sid < tctx_->sym_to_helix_fn.size() && tctx_->sym_to_helix_fn[sid] != nullptr);
        const bool bool_c = (sid == tctx_->bool_true_sym || sid == tctx_->bool_false_sym);
        if (!known_const && !known_fn && !bool_c && !si.is_skolem) return false;
        const uint32_t off = arena_.node(t).args_offset;
        const uint16_t ar = arena_.arity_of(t);
        for (uint16_t i = 0; i < ar; ++i) {
            if (!is_reconstructible_term(arena_.arg_at(off, i))) return false;
        }
        return true;
    }

    bool is_inproc_induct_candidate(const FoClause& cl) const noexcept {
        if (!cfg_.enable_inproc_induct || g_in_inproc_induct) return false;
        if (!induct_state_ || induct_state_->triggers_used >= InprocInductState::kMaxTriggersPerSolve) {
            return false;
        }
        if (!tctx_ || !tctx_->has_inductive_sort || !tctx_->src_theory) return false;
        if (!has_quant_axioms_ || orig_assertions_.empty() || orig_assertions_.size() > 80) return false;
        if (!cl.splits.empty()) return false;
        if (cl.lits.empty() || cl.lits.size() > 2) return false;

        bool has_neg_or_lt = false;
        bool has_non_ctor_app = false;
        bool has_ind_nullary = false;

        auto inspect_term = [&](auto& self, FoTermId t) noexcept -> void {
            if (is_var(t) || t == kNullTerm) return;
            const FoSymId sid = arena_.sym_of(t);
            const FoSymInfo& si = arena_.sym_info(sid);
            const uint16_t ar = arena_.arity_of(t);
            if (ar == 0) {
                const bool is_num_const =
                    (sid < tctx_->sym_to_helix_const.size() && tctx_->sym_to_helix_const[sid] != nullptr);
                if (!si.is_ctor && !si.is_dt_builtin && !is_num_const && !si.is_theory) {
                    const FoSortId so = arena_.sort_of(t);
                    if (so < tctx_->sort_to_helix.size() && tctx_->sort_to_helix[so]) {
                        Sort* rs = tctx_->sort_to_helix[so]->real_sort();
                        if (rs->is_int_sort() || fo_is_inductive_adt_sort(rs)) {
                            has_ind_nullary = true;
                        }
                    }
                }
                return;
            }
            if (!si.is_ctor && !si.is_dt_builtin && !si.is_aux_def && !si.is_theory) {
                has_non_ctor_app = true;
            }
            const uint32_t off = arena_.node(t).args_offset;
            for (uint16_t i = 0; i < ar; ++i) {
                self(self, arena_.arg_at(off, i));
            }
        };

        for (const FoLit& l : cl.lits) {
            if (!arena_.is_ground(l.lhs) || (l.is_eq && !arena_.is_ground(l.rhs))) return false;
            if (!is_reconstructible_term(l.lhs)) return false;
            if (l.is_eq && !is_reconstructible_term(l.rhs)) return false;
            if (!l.positive) {
                has_neg_or_lt = true;
            } else if (!l.is_eq) {
                const FoSymId ps = arena_.sym_of(l.lhs);
                if (ps < tctx_->sym_to_helix_fn.size() && tctx_->sym_to_helix_fn[ps]) {
                    const std::string_view nm = tctx_->sym_to_helix_fn[ps]->name();
                    if (nm == smtlib::LT || nm == smtlib::LEQ || nm == smtlib::GT || nm == smtlib::GEQ) {
                        has_neg_or_lt = true;
                    }
                }
            }
            inspect_term(inspect_term, l.lhs);
            if (l.is_eq) inspect_term(inspect_term, l.rhs);
        }
        return has_neg_or_lt && has_non_ctor_app && has_ind_nullary;
    }

    void maybe_record_induct_candidate(const FoClause& cl) {
        if (induct_cand_cids_.size() >= 24) return;
        if (!is_inproc_induct_candidate(cl)) return;
        const uint64_t h = hash_clause_lits(cl.lits);
        if (induct_state_->tried_hashes.count(h)) return;
        for (uint32_t existing : induct_cand_cids_) {
            if (existing == cl.id) return;
        }
        induct_cand_cids_.push_back(cl.id);
    }

    // Attempt to translate a closed universal lemma `forall x... Body` from an isolated
    // InductSolver `Theory` directly into FO clause(s) in `arena_` (Case A: lemma injection).
    bool translate_induct_lemma_to_fo(const Term* lemma,
                                      std::vector<FoLit>& out_lits) {
        out_lits.clear();
        if (!lemma || !tctx_) return false;
        const Term* cur = fo_unwrap_annot(const_cast<Term*>(lemma));
        if (!cur || !cur->is_quantified() || !cur->as_quant()->is_forall()) return false;

        // Build lightweight name-based maps from `tctx_` for matching sorts & functions.
        std::unordered_map<std::string, FoSortId> sort_by_name;
        for (size_t s = 0; s < tctx_->sort_to_helix.size(); ++s) {
            if (tctx_->sort_to_helix[s]) {
                sort_by_name[tctx_->sort_to_helix[s]->real_sort()->to_string()] = static_cast<FoSortId>(s);
            }
        }
        std::unordered_map<std::string, FoSymId> fn_by_sig;
        auto sig_key = [](std::string_view name, std::span<Sort* const> ps, Sort* ret) {
            std::string k(name);
            k.push_back('|');
            for (Sort* s : ps) {
                k += s->real_sort()->to_string();
                k.push_back(',');
            }
            k.push_back('>');
            k += ret->real_sort()->to_string();
            return k;
        };
        for (size_t sid = 0; sid < tctx_->sym_to_helix_fn.size(); ++sid) {
            FunctionSymbol* fn = tctx_->sym_to_helix_fn[sid];
            if (!fn) continue;
            fn_by_sig[sig_key(fn->indexed_name(), fn->param_sorts(), fn->return_sort())] =
                static_cast<FoSymId>(sid);
        }

        std::unordered_map<const TermVariable*, FoTermId> vmap;
        uint16_t next_v = 0;
        const auto* q = cur->as_quant();
        for (TermVariable* tv : q->variables()) {
            auto sit = sort_by_name.find(tv->sort()->real_sort()->to_string());
            if (sit == sort_by_name.end()) return false;
            vmap[tv] = make_var(sit->second, next_v++);
        }

        std::function<bool(const Term*, FoTermId&)> xlat_term = [&](const Term* t, FoTermId& out) -> bool {
            t = fo_unwrap_annot(const_cast<Term*>(t));
            if (!t) return false;
            if (t->is_variable()) {
                auto it = vmap.find(t->as_var());
                if (it == vmap.end()) return false;
                out = it->second;
                return true;
            }
            if (t->is_constant()) {
                const auto* c = t->as_const();
                const auto ck = c->const_kind();
                if ((ck == ConstantKind::Numeral || ck == ConstantKind::Decimal ||
                     ck == ConstantKind::RationalVal) &&
                    c->rational().is_rational()) {
                    const Sort* rs = c->sort()->real_sort();
                    for (size_t sid = 0; sid < tctx_->sym_to_helix_const.size(); ++sid) {
                        Term* hc = tctx_->sym_to_helix_const[sid];
                        if (hc && hc->is_constant() &&
                            hc->sort()->real_sort()->to_string() == rs->to_string() &&
                            hc->as_const()->rational() == c->rational()) {
                            out = arena_.mk_const(static_cast<FoSymId>(sid));
                            return true;
                        }
                    }
                }
                return false;
            }
            if (t->is_application()) {
                const auto* app = t->as_app();
                FunctionSymbol* fn = app->function();
                std::string k = sig_key(fn->indexed_name(), fn->param_sorts(), fn->return_sort());
                auto fit = fn_by_sig.find(k);
                if (fit == fn_by_sig.end()) return false;
                std::vector<FoTermId> args;
                args.reserve(app->num_params());
                for (Term* p : app->parameters()) {
                    FoTermId a = kNullTerm;
                    if (!xlat_term(p, a)) return false;
                    args.push_back(a);
                }
                out = arena_.mk_app(fit->second, args);
                return true;
            }
            return false;
        };

        std::function<bool(const Term*, bool)> xlat_clause = [&](const Term* f, bool pol) -> bool {
            f = fo_unwrap_annot(const_cast<Term*>(f));
            if (!f || !f->is_application()) return false;
            const auto* app = f->as_app();
            FunctionSymbol* fn = app->function();
            const std::string_view nm = fn->name();
            if (nm == smtlib::NOT && app->num_params() == 1) {
                return xlat_clause(app->parameters()[0], !pol);
            }
            if (pol && nm == smtlib::OR) {
                for (Term* p : app->parameters()) {
                    if (!xlat_clause(p, true)) return false;
                }
                return true;
            }
            if (pol && nm == smtlib::IMPLIES && app->num_params() == 2) {
                return xlat_clause(app->parameters()[0], false) &&
                       xlat_clause(app->parameters()[1], true);
            }
            if (nm == smtlib::EQUALS && app->num_params() == 2 &&
                !app->parameters()[0]->sort()->real_sort()->is_bool_sort()) {
                FoTermId lt = kNullTerm, rt = kNullTerm;
                if (!xlat_term(app->parameters()[0], lt) || !xlat_term(app->parameters()[1], rt)) return false;
                out_lits.push_back(FoLit{pol, true, lt, rt});
                return true;
            }
            if (fn->is_intern() && app->num_params() == 2 &&
                (nm == smtlib::LT || nm == smtlib::LEQ || nm == smtlib::GT || nm == smtlib::GEQ)) {
                FoTermId a = kNullTerm, b = kNullTerm;
                if (!xlat_term(app->parameters()[0], a) || !xlat_term(app->parameters()[1], b)) return false;
                // Normalize to `<` using `fn_by_sig`!
                Sort* s0 = app->parameters()[0]->sort()->real_sort();
                std::array<Sort*, 2> ps{s0, s0};
                std::string ltk = sig_key(smtlib::LT, ps, fn->return_sort());
                auto fit = fn_by_sig.find(ltk);
                if (fit == fn_by_sig.end()) return false;
                FoTermId la = a, lb = b;
                bool ep = pol;
                if (nm == smtlib::LEQ) { std::swap(la, lb); ep = !ep; }
                else if (nm == smtlib::GT) { std::swap(la, lb); }
                else if (nm == smtlib::GEQ) { ep = !ep; }
                out_lits.push_back(FoLit{ep, false, arena_.mk_app(fit->second, std::array<FoTermId, 2>{la, lb}), kNullTerm});
                return true;
            }
            if (!fn->is_intern() || fn->is_tester()) {
                std::string k = sig_key(fn->indexed_name(), fn->param_sorts(), fn->return_sort());
                auto fit = fn_by_sig.find(k);
                if (fit == fn_by_sig.end()) return false;
                std::vector<FoTermId> args;
                args.reserve(app->num_params());
                for (Term* p : app->parameters()) {
                    FoTermId a = kNullTerm;
                    if (!xlat_term(p, a)) return false;
                    args.push_back(a);
                }
                out_lits.push_back(FoLit{pol, false, arena_.mk_app(fit->second, args), kNullTerm});
                return true;
            }
            return false;
        };

        return xlat_clause(q->subformula(), true) && !out_lits.empty();
    }

    // Returns true iff UNSAT was proved!
    bool run_inproc_induction(const FoClause& cand) {
        if (!cfg_.enable_inproc_induct || g_in_inproc_induct) return false;
        if (!tctx_ || !tctx_->src_theory || !cand.splits.empty()) return false;

        int64_t budget_ms = 130;
        if (parent_timeout_ && parent_timeout_->has_timeout()) {
            int64_t rem = parent_timeout_->remaining_ms();
            if (rem < 100) return false;
            budget_ms = std::min<int64_t>(budget_ms, std::max<int64_t>(50, rem / 4));
        }
        if (timeout_ && timeout_->has_timeout()) {
            int64_t rem = timeout_->remaining_ms();
            if (rem < 60) return false;
            budget_ms = std::min<int64_t>(budget_ms, std::max<int64_t>(50, rem / 3));
        }

        // Layer 2 recursion guard: strictly prevents any nested FoSolver -> Induct -> FoSolver cycle!
        InprocInductGuard rec_guard;

        try {
            DefaultLogger logger;
            logger.set_loglevel(LogProxy::LOGLEVEL_OFF);
            OptionMap opts(logger, false);
            opts.set(smtlib::PRODUCE_MODELS, false);
            opts.set(smtlib::PRODUCE_PROOFS, false);
            opts.set(smtlib::PRODUCE_UNSAT_CORES, false);
            opts.set(smtlib::PRODUCE_INTERPOLANTS, false);
            opts.set(smtlib::MODEL_CHECK_MODE, false);
            opts.set(smtlib::PROOF_CHECK_MODE, false);
            opts.set(smtlib::STRICT_LOGIC_CHECK, false);
            opts.set(smtlib::SYGUS_INFERENCE, std::string("off"));
            opts.set(smtlib::INDUCT_MODE, std::string("off"));
            opts.set(smtlib::FMB_MODE, std::string("off"));
            opts.set(smtlib::FO_SUP_MODE, std::string("off"));

            HelixSolver ind_hs(opts);
            clone_theory_decls_for_fo(*tctx_->src_theory, ind_hs);

            Theory& dst = ind_hs.theory();
            induct::TermCloner cloner(dst);
            std::unordered_map<FoSymId, FunctionSymbol*> sk_funs;
            std::unordered_map<FoTermId, Term*> recon_cache;

            auto sort_for_fo = [&](FoSortId sid) -> Sort* {
                if (sid == kBoolSortId || sid == tctx_->bool_proxy_sort) return dst.bool_sort();
                if (sid >= tctx_->sort_to_helix.size() || !tctx_->sort_to_helix[sid]) return nullptr;
                return cloner.clone_sort(tctx_->sort_to_helix[sid]);
            };

            std::function<Term*(FoTermId)> recon_term = [&](FoTermId t) -> Term* {
                if (is_var(t) || t == kNullTerm) return nullptr;
                if (auto it = recon_cache.find(t); it != recon_cache.end()) return it->second;
                const FoSymId sid = arena_.sym_of(t);
                const FoSymInfo& si = arena_.sym_info(sid);
                if (si.is_aux_def) { recon_cache[t] = nullptr; return nullptr; }

                Term* res = nullptr;
                if (sid == tctx_->bool_true_sym) {
                    res = dst.true_term();
                } else if (sid == tctx_->bool_false_sym) {
                    res = dst.false_term();
                } else if (sid < tctx_->sym_to_helix_const.size() && tctx_->sym_to_helix_const[sid]) {
                    res = cloner.clone_term(tctx_->sym_to_helix_const[sid]);
                } else {
                    std::vector<Term*> cargs;
                    auto fargs = arena_.args(t);
                    cargs.reserve(fargs.size());
                    for (FoTermId a : fargs) {
                        Term* ca = recon_term(a);
                        if (!ca) { recon_cache[t] = nullptr; return nullptr; }
                        cargs.push_back(ca);
                    }
                    if (sid < tctx_->sym_to_helix_fn.size() && tctx_->sym_to_helix_fn[sid]) {
                        FunctionSymbol* cfn = cloner.clone_fun(tctx_->sym_to_helix_fn[sid]);
                        if (cfn) res = dst.term(cfn, cargs);
                    } else if (si.is_skolem) {
                        FunctionSymbol* sk_fn = nullptr;
                        if (auto sit = sk_funs.find(sid); sit != sk_funs.end()) {
                            sk_fn = sit->second;
                        } else {
                            std::vector<Sort*> ps;
                            ps.reserve(si.arg_sorts.size());
                            bool ok = true;
                            for (FoSortId as : si.arg_sorts) {
                                Sort* hs = sort_for_fo(as);
                                if (!hs) { ok = false; break; }
                                ps.push_back(hs);
                            }
                            Sort* rs = sort_for_fo(si.ret_sort);
                            if (ok && rs) {
                                std::string sk_name = "@fo_ind_sk_" + std::to_string(sid);
                                uint32_t salt = 0;
                                while (dst.get_function(sk_name, ps) != nullptr) {
                                    sk_name = "@fo_ind_sk_" + std::to_string(sid) + "_" + std::to_string(++salt);
                                }
                                sk_fn = dst.declare_fun(sk_name, ps, rs);
                                sk_funs[sid] = sk_fn;
                            }
                        }
                        if (sk_fn) res = dst.term(sk_fn, cargs);
                    }
                }
                recon_cache[t] = res;
                return res;
            };

            // Reconstruct the candidate ground clause `cand` into `goal_term` in `dst`.
            std::vector<Term*> lit_terms;
            lit_terms.reserve(cand.lits.size());
            for (const FoLit& l : cand.lits) {
                Term* hl = nullptr;
                if (l.is_eq) {
                    Term* lt = recon_term(l.lhs);
                    Term* rt = recon_term(l.rhs);
                    if (!lt || !rt) return false;
                    Term* eq = dst.mk_eq(lt, rt);
                    hl = l.positive ? eq : dst.mk_not(eq);
                } else {
                    Term* at = recon_term(l.lhs);
                    if (!at) return false;
                    hl = l.positive ? at : dst.mk_not(at);
                }
                lit_terms.push_back(hl);
            }
            Term* goal_term = (lit_terms.size() == 1) ? lit_terms[0] : dst.mk_or(lit_terms);
            if (!goal_term) return false;

            // Collect nullary constants appearing in `goal_term` so we also pull in relevant
            // ground hypotheses (e.g. `(>= n 0)`, `(P sk)`) from `orig_assertions_`.
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> goal_consts;
            {
                std::vector<const Term*> stk{goal_term};
                std::unordered_set<const Term*> vis;
                while (!stk.empty()) {
                    const Term* t = stk.back();
                    stk.pop_back();
                    if (!t || !vis.insert(t).second) continue;
                    if (t->is_application()) {
                        const auto* app = t->as_app();
                        if (app->num_params() == 0 && !app->function()->is_constructor()) {
                            goal_consts.insert(const_cast<Term*>(t));
                        }
                        for (Term* p : app->parameters()) stk.push_back(p);
                    }
                }
            }

            // Collect sound subset of original input assertions into `ind_asserts`,
            // tracking exact 0-based `ind_to_orig` index mapping for UNSAT-core soundness!
            std::vector<Term*> ind_asserts;
            std::vector<uint32_t> ind_to_orig;
            ind_asserts.reserve(orig_assertions_.size() + 1);
            ind_to_orig.reserve(orig_assertions_.size());

            auto mentions_goal_const = [&](const Term* root) -> bool {
                std::vector<const Term*> stk{root};
                std::unordered_set<const Term*> vis;
                while (!stk.empty()) {
                    const Term* t = stk.back();
                    stk.pop_back();
                    if (!t || !vis.insert(t).second) continue;
                    if (goal_consts.count(const_cast<Term*>(t))) return true;
                    if (t->is_application()) {
                        for (Term* p : t->as_app()->parameters()) stk.push_back(p);
                    } else if (t->is_annotated()) {
                        stk.push_back(t->as_annot()->subterm());
                    }
                }
                return false;
            };

            auto is_int_order_guard = [](const Term* t) noexcept {
                t = fo_unwrap_annot(const_cast<Term*>(t));
                if (!t || !t->is_application()) return false;
                const auto* app = t->as_app();
                if (app->function()->name() == smtlib::NOT && app->num_params() == 1) {
                    t = fo_unwrap_annot(app->parameters()[0]);
                    if (!t || !t->is_application()) return false;
                    app = t->as_app();
                }
                if (!app->function()->is_intern() || app->num_params() != 2) return false;
                const std::string_view nm = app->function()->name();
                if (nm != smtlib::LT && nm != smtlib::LEQ && nm != smtlib::GT && nm != smtlib::GEQ) {
                    return false;
                }
                return app->parameters()[0]->sort()->real_sort()->is_int_sort();
            };

            for (size_t i = 0; i < orig_assertions_.size() && ind_asserts.size() < 64; ++i) {
                Term* a = orig_assertions_[i];
                if (!a) continue;
                Term* ua = fo_unwrap_annot(a);
                if (!ua) continue;
                if (is_top_negated_universal_or_exists(ua)) continue;
                const bool is_q = term_contains_quantifier(ua);
                Term* cloned = cloner.clone_term(ua);
                if (!cloned || cloned == goal_term) continue;
                const uint32_t orig_ai =
                    (!origin_map_.empty() && i < origin_map_.size())
                        ? origin_map_[i]
                        : static_cast<uint32_t>(i);
                if (is_q) {
                    ind_asserts.push_back(cloned);
                    ind_to_orig.push_back(orig_ai);
                } else if (is_int_order_guard(cloned) && mentions_goal_const(cloned)) {
                    // Pull in Int lower/upper bound hints on goal constants (e.g. `(>= k 0)`),
                    // without polluting ADT goals with uninterpreted predicates like `(Tag a)` or `(= a b)`!
                    ind_asserts.push_back(cloned);
                    ind_to_orig.push_back(orig_ai);
                } else if (!mentions_goal_const(cloned) &&
                           cloned->is_application() &&
                           cloned->as_app()->function()->name() == smtlib::EQUALS) {
                    // Pull in ground recursive base-case equations like `(= (sum 0) 0)`!
                    ind_asserts.push_back(cloned);
                    ind_to_orig.push_back(orig_ai);
                }
            }
            if (ind_asserts.empty()) return false;

            const uint32_t goal_idx = static_cast<uint32_t>(ind_asserts.size());
            ind_asserts.push_back(goal_term);

            induct::InductConfig icfg;
            icfg.subgoal_timeout_ms = 55;
            icfg.deep_subgoal_timeout_ms = 55;
            icfg.max_depth = 1;
            icfg.max_candidates = 6;
            icfg.max_subgoal_calls = 32;
            icfg.enable_quickcheck = true;
            induct::InductSolver ind_solver(icfg);

            TimeoutHandler ind_to;
            ind_to.set_timeout_ms(budget_ms);
            LBool ind_res = ind_solver.solve(ind_hs, ind_asserts, {}, {}, &ind_to);

            // Case B: InductSolver proved `Axioms ∧ C => UNSAT`!
            if (ind_res == LBool::UNSAT) {
                ++stats_.inproc_induct_refutations;
                stats_.inproc_induct_lemmas += ind_solver.proved_lemmas().size();

                std::vector<uint32_t> remapped_ax;
                bool used_goal = false;
                for (uint32_t u : ind_solver.used_assertion_indices()) {
                    if (u < goal_idx) {
                        remapped_ax.push_back(ind_to_orig[u]);
                    } else if (u == goal_idx) {
                        used_goal = true;
                    }
                }
                std::sort(remapped_ax.begin(), remapped_ax.end());
                remapped_ax.erase(std::unique(remapped_ax.begin(), remapped_ax.end()), remapped_ax.end());

                // 100% sound UNSAT core: union(remapped induct axioms, C.origins when goal used).
                unsat_origins_ = remapped_ax;
                if (used_goal || unsat_origins_.empty()) {
                    unsat_origins_ = merge_origins(unsat_origins_, cand.origins);
                }

                if (proof_) {
                    std::vector<uint32_t> ax_pids;
                    for (uint32_t oi : remapped_ax) {
                        if (orig_assert_to_pid_) {
                            if (auto pit = orig_assert_to_pid_->find(oi); pit != orig_assert_to_pid_->end()) {
                                ax_pids.push_back(pit->second);
                                continue;
                            }
                        }
                        ax_pids.push_back(proof_->record_custom_step(
                            "axiom", {}, "$true", oi));
                    }
                    std::vector<uint32_t> ref_parents = ax_pids;
                    if (!ind_solver.proved_lemmas().empty()) {
                        std::vector<FoLit> llits;
                        uint32_t lpid = kNoProofStep;
                        if (translate_induct_lemma_to_fo(ind_solver.proved_lemmas().back(), llits)) {
                            lpid = proof_->record_step("inproc_induction_lemma", ax_pids, llits);
                        } else {
                            lpid = proof_->record_custom_step(
                                "inproc_induction_lemma", ax_pids, "$true");
                        }
                        ref_parents = {lpid};
                    }
                    if (cand.proof_id != kNoProofStep) ref_parents.push_back(cand.proof_id);
                    uint32_t rpid = proof_->record_step("inproc_induction", std::move(ref_parents), {});
                    proof_->set_refutation(rpid);
                }
                return true;
            }

            // Case A: InductSolver proved reusable closed universal lemma(s) from `ind_asserts`!
            // Clausify/translate each lemma and inject it into FoSolver with exact sound origins
            // (union of `ind_to_orig` and `cand.origins` so UNSAT cores & proof DAGs stay 100% sound!).
            if (!ind_solver.proved_lemmas().empty()) {
                std::vector<uint32_t> ax_origins = merge_origins(ind_to_orig, cand.origins);

                std::vector<uint32_t> ax_pids;
                if (proof_) {
                    for (uint32_t oi : ind_to_orig) {
                        if (orig_assert_to_pid_) {
                            if (auto pit = orig_assert_to_pid_->find(oi); pit != orig_assert_to_pid_->end()) {
                                ax_pids.push_back(pit->second);
                            }
                        }
                    }
                    if (cand.proof_id != kNoProofStep) {
                        ax_pids.push_back(cand.proof_id);
                    }
                }

                const size_t max_inj = std::min<size_t>(ind_solver.proved_lemmas().size(), 4);
                for (size_t li = 0; li < max_inj; ++li) {
                    std::vector<FoLit> lemma_lits;
                    if (translate_induct_lemma_to_fo(ind_solver.proved_lemmas()[li], lemma_lits)) {
                        ++stats_.inproc_induct_lemmas;
                        if (ingest_clause(std::move(lemma_lits), {}, ax_origins, /*allow_split=*/true,
                                          /*goal_dist=*/0, kNoProofStep, "inproc_induction_lemma",
                                          proof_ ? &ax_pids : nullptr)) {
                            return true;
                        }
                    }
                }
            }
        } catch (const std::exception&) {
            return false;
        }
        return false;
    }

    bool check_inproc_induct_candidates() {
        if (!cfg_.enable_inproc_induct || g_in_inproc_induct) return false;
        if (!induct_state_ || induct_state_->triggers_used >= InprocInductState::kMaxTriggersPerSolve) {
            return false;
        }

        // Pick best untried live candidate (prefer derived unit clauses with smallest weight!).
        uint32_t best_cid = kNoClause;
        bool best_derived = false;
        size_t best_lits = 99;
        uint32_t best_w = UINT32_MAX;
        uint64_t best_hash = 0;

        for (uint32_t cid : induct_cand_cids_) {
            const FoClause* c = clauses_[cid].get();
            if (!c || c->is_dead || c->is_backup || !c->splits.empty()) continue;
            const uint64_t h = hash_clause_lits(c->lits);
            if (induct_state_->tried_hashes.count(h)) continue;
            const bool is_der = (c->age >= stats_.input_clauses);
            if (best_cid == kNoClause ||
                (is_der && !best_derived) ||
                (is_der == best_derived && c->lits.size() < best_lits) ||
                (is_der == best_derived && c->lits.size() == best_lits && c->weight < best_w)) {
                best_cid = cid;
                best_derived = is_der;
                best_lits = c->lits.size();
                best_w = c->weight;
                best_hash = h;
            }
        }
        if (best_cid == kNoClause) return false;

        induct_state_->tried_hashes.insert(best_hash);
        ++induct_state_->triggers_used;
        ++stats_.inproc_induct_triggers;
        return run_inproc_induction(*clauses_[best_cid]);
    }

    FoTermArena& arena_;
    const FoConfig& cfg_;
    FoStats& stats_;
    const FoTheoryContext* tctx_;
    FoArithContext* arith_ctx_ = nullptr;
    std::span<Term* const> orig_assertions_;
    std::span<const uint32_t> origin_map_;
    InprocInductState* induct_state_ = nullptr;
    FoProofRecorder* proof_ = nullptr;
    const std::unordered_map<uint32_t, uint32_t>* orig_assert_to_pid_ = nullptr;
    TimeoutHandler* timeout_;
    TimeoutHandler* parent_timeout_;
    FoAvatar avatar_;
    bool has_quant_axioms_ = false;
    uint32_t derived_abs_count_ = 0;
    std::vector<uint32_t> induct_cand_cids_;

    std::vector<std::unique_ptr<FoClause>> clauses_;
    std::vector<uint32_t> age_q_;
    size_t age_head_ = 0;
    std::priority_queue<WeightItem, std::vector<WeightItem>, std::greater<WeightItem>> weight_q_;
    uint64_t live_passive_count_ = 0;

    std::vector<uint32_t> active_clauses_;
    std::vector<uint32_t> active_multi_nosym_;
    bool has_active_multi_ = false;
    bool has_sub_demod_rules_ = false;

    // Lightweight Proof-Producing Ground CC & Global Subsumption over unconditional clauses.
    FoGroundCC ground_cc_;
    FoGlobalSubsumption global_sub_;

    // Reusable scratch buffers (zero per-clause / per-given heap churn).
    std::vector<DemodEntry> demod_cands_;
    std::vector<PredLitEntry> pred_cands_;
    std::vector<uint32_t> into_cands_;
    std::vector<SupFromEntry> from_cands_;
    std::vector<SubtermPos> g_positions_;
    std::vector<uint16_t> g_path_pool_;
    std::vector<GenClause> bwd_requeue_;
    std::vector<GenClause> generated_;
    std::vector<uint32_t> gs_pids_;
    std::vector<uint32_t> fs_orig_splits_;
    std::vector<uint32_t> fs_orig_origins_;
    std::vector<FoLit> fs_orig_lits_;
    std::vector<uint32_t> fs_demod_splits_;
    std::vector<uint32_t> fs_demod_origins_;
    std::vector<uint32_t> fs_demod_pids_;
    std::vector<uint32_t> fs_sd_pids_;
    std::vector<uint32_t> fs_ur_pids_;
    std::vector<FoLit> bwd_kept_;
    std::vector<FoLit> bwd_nlits_;
    std::vector<FoSymId> bwd_gsyms_;
    std::vector<FoSymId> act_csyms_;
    std::vector<uint16_t> act_path_;

    // LRS & saturation completeness tracking.
    std::chrono::steady_clock::time_point slice_start_{};
    int64_t slice_budget_ms_ = 0;
    uint32_t lrs_weight_limit_ = 140;
    uint32_t recent_given_weight_ = 12;
    bool lrs_dropped_any_ = false;
    bool limit_dropped_any_ = false;
    bool inference_truncated_ = false;
    bool hit_step_cap_ = false;

    // Flat O(1) FoSymId-indexed tables (arena_.num_syms() is constant throughout saturation!).
    std::vector<std::vector<uint32_t>> active_multi_by_sym_;
    std::vector<std::vector<uint32_t>> active_by_sym_;
    std::vector<std::vector<uint32_t>> unit_pred_by_sym_;
    std::vector<std::vector<uint32_t>> unit_eq_by_sym_;
    std::vector<uint32_t> unit_eq_var_;
    std::vector<std::vector<SubDemodRule>> sub_demod_by_sym_;

    // Flat POD subterm pool + path pool + O(1) FoSymId-indexed lookup.
    std::vector<SubtermPos> subterm_pool_;
    std::vector<uint16_t> path_pool_;
    std::vector<std::vector<uint32_t>> sup_into_by_sym_;

    // Extensionality Resolution indices (indexed by FoSortId).
    std::vector<std::vector<ExtClauseEntry>> ext_clauses_by_sort_;
    std::vector<std::vector<NegEqEntry>> neg_eq_by_sort_;

    // Goal/seed symbol flags for Conjecture-Relative Weighting.
    std::vector<uint8_t> goal_syms_;

    // Alpha-canonical duplicate clause table.
    std::unordered_map<uint64_t, std::vector<uint32_t>> seen_clauses_;

    // Discrimination tree indices for Demodulation, Superposition, and Binary Resolution.
    FoDiscTree<DemodEntry> demod_tree_;
    FoDiscTree<SupFromEntry> sup_from_tree_;
    std::vector<SupFromEntry> sup_from_var_;
    FoDiscTree<uint32_t> sup_into_tree_;
    FoDiscTree<PredLitEntry> pos_pred_tree_;
    FoDiscTree<PredLitEntry> neg_pred_tree_;

    // AVATAR bookkeeping & UNSAT core origins.
    std::unordered_map<uint32_t, std::vector<uint32_t>> clauses_by_comp_;
    std::unordered_map<uint32_t, std::vector<uint32_t>> frozen_by_comp_;
    std::unordered_map<uint32_t, std::vector<uint32_t>> restore_on_deact_;
    std::unordered_set<uint32_t> comp_seeded_;
    std::vector<uint32_t> unsat_origins_;
    bool saturated_ = false;
};

} // namespace

LBool FoSolver::solve(Theory& th,
                      std::span<Term* const> assertions,
                      bool enable_sine,
                      TimeoutHandler* timeout) {
    stats_ = FoStats{};
    used_assertion_indices_.clear();
    proof_trace_.clear();
    if (assertions.empty()) return LBool::UNKNOWN;

    FoConfig eff_cfg = cfg_;
    if (enable_sine) eff_cfg.enable_sine = true;

    InprocInductState induct_state;

    auto finalize_unsat_origins = [&](std::vector<uint32_t> orig) {
        used_assertion_indices_ = std::move(orig);
        std::sort(used_assertion_indices_.begin(), used_assertion_indices_.end());
        used_assertion_indices_.erase(
            std::unique(used_assertion_indices_.begin(), used_assertion_indices_.end()),
            used_assertion_indices_.end());
    };

    // Helper: run Formula-Level Pre-Clausification SInE on raw `assertions` BEFORE full clausification!
    // Preserves 100% exact 0-based original assertion indices via `origin_map` (and NEVER claims SAT!).
    auto run_formula_sine_stage = [&](double tol,
                                      uint32_t depth,
                                      bool strong_only,
                                      uint64_t given_cap,
                                      int64_t stage_ms,
                                      size_t& prev_selected_count) -> LBool {
        if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;
        FoFormulaSineResult fs = select_formula_sine_indices(th, assertions, tol, depth, strong_only);
        if (!fs.filtered || fs.selected_indices.size() == prev_selected_count) {
            return LBool::UNKNOWN;
        }
        prev_selected_count = fs.selected_indices.size();

        std::vector<Term*> sub_asserts;
        sub_asserts.reserve(fs.selected_indices.size());
        for (uint32_t idx : fs.selected_indices) sub_asserts.push_back(assertions[idx]);

        TimeoutHandler stage_to;
        if (stage_ms > 0) {
            int64_t eff_ms = stage_ms;
            if (timeout && timeout->has_timeout()) {
                eff_ms = std::min<int64_t>(eff_ms, timeout->remaining_ms());
            }
            if (eff_ms <= 10) return LBool::UNKNOWN;
            stage_to.set_timeout_ms(eff_ms);
        }
        TimeoutHandler* use_to = (stage_ms > 0) ? &stage_to : timeout;
        TimeoutHandler* parent_to = (stage_ms > 0) ? timeout : nullptr;

        FoTermArena sub_arena;
        std::unique_ptr<FoProofRecorder> sub_proof;
        if (eff_cfg.enable_proof_trace) {
            sub_proof = std::make_unique<FoProofRecorder>();
        }

        FoClausifyOptions scopts;
        scopts.enable_gve = eff_cfg.enable_gve;
        scopts.enable_ine = eff_cfg.enable_ine;
        scopts.enable_subterm_abstraction = eff_cfg.enable_subterm_abstraction;
        scopts.origin_map = fs.selected_indices;
        scopts.is_sine_filtered = true;

        FoClausifyResult scr = clausify_for_fo(th, sub_asserts, sub_arena, use_to, scopts, sub_proof.get());
        if (!scr.eligible) return LBool::UNKNOWN;

        stats_.arith_simplifications += scr.arith_simplifications;
        stats_.gve_eliminations += scr.gve_eliminations;
        stats_.ine_eliminations += scr.ine_eliminations;
        stats_.subterm_abstractions += scr.subterm_abstractions;

        const FoTheoryContext* stctx = (scr.has_theory || scr.has_inductive_sort) ? &scr.theory_ctx : nullptr;
        if (scr.trivially_unsat) {
            stats_.unsat_proved = true;
            finalize_unsat_origins(std::move(scr.unsat_origins));
            if (sub_proof) {
                if (scr.unsat_proof_id != kNoProofStep) {
                    sub_proof->set_refutation(scr.unsat_proof_id);
                } else {
                    uint32_t rpid = sub_proof->record_step("clausify", {}, {});
                    sub_proof->set_refutation(rpid);
                }
                proof_trace_ = sub_proof->finalize_reachable(sub_arena, stctx);
            }
            return LBool::UNSAT;
        }
        if (scr.clauses.empty()) return LBool::UNKNOWN;

        FoArithContext sub_arith;
        FoArithContext* sub_arith_ptr = nullptr;
        if (scr.has_theory) {
            sub_arith.init(th, sub_arena, scr.theory_ctx);
            if (sub_arith.has_arith()) sub_arith_ptr = &sub_arith;
        }

        std::unordered_map<uint32_t, uint32_t> sub_orig_to_pid;
        if (sub_proof) {
            for (size_t i = 0; i < scr.clause_origins.size() && i < scr.clause_proof_ids.size(); ++i) {
                if (scr.clause_origins[i].size() == 1 && scr.clause_proof_ids[i] != kNoProofStep) {
                    sub_orig_to_pid.emplace(scr.clause_origins[i][0], scr.clause_proof_ids[i]);
                }
            }
        }
        const size_t sub_ckpt = sub_proof ? sub_proof->checkpoint() : 0;
        std::unordered_set<uint32_t> sub_seeds(scr.seed_clauses.begin(), scr.seed_clauses.end());

        // Split the stage budget across two complementary strategies on the SInE subset:
        // (a) Clean Discount ClassicNeg + InvFreq KBO (fastest on Boogie/Why3/Dafny UFDTLIA VCs!)
        // (b) Otter + Conjecture-relative weight + SmartKBO (crushes goal-directed FOF/CNF!)
        const int64_t pass0_ms = (stage_ms > 0) ? std::max<int64_t>(35, (stage_ms * 55) / 100) : 0;
        for (int pass = 0; pass < 2; ++pass) {
            if (use_to && use_to->is_termination_requested()) break;
            if (parent_to && parent_to->is_termination_requested()) break;
            FoConfig pcfg = eff_cfg;
            pcfg.allow_sat_on_complete_saturation = false; // SInE subset NEVER claims SAT!
            if (pass == 0) {
                pcfg.smart_selection = false;
                pcfg.lit_selection = FoLitSelection::ClassicNeg;
                pcfg.goal_symbol_boost = false;
                pcfg.otter_passive_units = false;
                pcfg.age_weight_ratio = 5;
            } else {
                pcfg.smart_selection = true;
                pcfg.lit_selection = FoLitSelection::SmartKBO;
                pcfg.goal_symbol_boost = true;
                pcfg.otter_passive_units = true;
                pcfg.age_weight_ratio = 3;
            }
            sub_arena.set_ordering(TermOrdering::KBO);
            sub_arena.assign_kbo_precedences(PrecOrder::InvFreq);
            if (sub_proof) sub_proof->truncate(sub_ckpt);

            TimeoutHandler pass_to;
            TimeoutHandler* p_use = use_to;
            TimeoutHandler* p_par = parent_to;
            if (pass == 0 && pass0_ms > 0) {
                pass_to.set_timeout_ms(pass0_ms);
                p_use = &pass_to;
                p_par = use_to;
            }
            SaturationEngine eng(sub_arena, pcfg, stats_, stctx, sub_arith_ptr,
                                 sub_asserts, &induct_state, sub_proof.get(),
                                 sub_proof ? &sub_orig_to_pid : nullptr,
                                 p_use, p_par, fs.selected_indices);
            if (eng.init(scr.clauses, scr.clause_origins, sub_seeds,
                         sub_proof ? &scr.clause_proof_ids : nullptr) ||
                eng.run(given_cap) == LBool::UNSAT) {
                finalize_unsat_origins(eng.unsat_origins());
                if (sub_proof && sub_proof->refutation_id() != kNoProofStep) {
                    proof_trace_ = sub_proof->finalize_reachable(sub_arena, stctx);
                }
                return LBool::UNSAT;
            }
            if (eng.saturated() && !scr.has_theory && !scr.has_inductive_sort) {
                break; // Pure-FO SInE subset saturated without refutation; don't waste Pass 1!
            }
        }
        return LBool::UNKNOWN;
    };

    // 1. Formula-Level Pre-Clausification SInE:
    //    - When `enable_sine == true` and `assertions.size() > 80`: run tight + medium formula SInE FIRST
    //      with bounded budget (~30% total) so full clausification still has ~70% budget if needed!
    //    - When `enable_sine == false`, `!allow_sat_on_complete_saturation`, and `assertions.size() > 1500`:
    //      run one fast tight Pre-Clausification SInE probe FIRST before full clausification.
    bool ran_formula_sine = false;
    size_t prev_formula_sine_n = 0;
    if (eff_cfg.enable_sine && assertions.size() > 80) {
        ran_formula_sine = true;
        int64_t rem0 = (timeout && timeout->has_timeout()) ? timeout->remaining_ms() : 2000;
        int64_t ms_s1 = std::min<int64_t>(240, std::max<int64_t>(60, (rem0 * 14) / 100));
        if (run_formula_sine_stage(1.35, 4u, /*strong_only=*/true,
                                   std::min<uint64_t>(4000, eff_cfg.max_given_clauses / 5),
                                   ms_s1, prev_formula_sine_n) == LBool::UNSAT) {
            return LBool::UNSAT;
        }
        if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;
        int64_t rem1 = (timeout && timeout->has_timeout()) ? timeout->remaining_ms() : 2000;
        int64_t ms_s2 = std::min<int64_t>(280, std::max<int64_t>(60, (rem1 * 18) / 100));
        if (run_formula_sine_stage(eff_cfg.sine_tolerance, eff_cfg.sine_depth, /*strong_only=*/false,
                                   eff_cfg.max_given_clauses / 3,
                                   ms_s2, prev_formula_sine_n) == LBool::UNSAT) {
            return LBool::UNSAT;
        }
        if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;
    } else if (!eff_cfg.enable_sine && !eff_cfg.allow_sat_on_complete_saturation && assertions.size() > 1500) {
        int64_t rem0 = (timeout && timeout->has_timeout()) ? timeout->remaining_ms() : 2000;
        if (rem0 >= 200) {
            ran_formula_sine = true;
            int64_t ms_fast = std::min<int64_t>(180, std::max<int64_t>(60, (rem0 * 10) / 100));
            if (run_formula_sine_stage(1.35, 4u, /*strong_only=*/true,
                                       std::min<uint64_t>(4000, eff_cfg.max_given_clauses / 5),
                                       ms_fast, prev_formula_sine_n) == LBool::UNSAT) {
                return LBool::UNSAT;
            }
            if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;
        }
    }

    // 2. Full Clausification (with automatic Pre-Clausification SInE fallback on clause-limit hit!).
    FoTermArena arena;
    std::unique_ptr<FoProofRecorder> proof_rec;
    if (eff_cfg.enable_proof_trace) {
        proof_rec = std::make_unique<FoProofRecorder>();
    }

    FoClausifyOptions copts;
    copts.enable_gve = eff_cfg.enable_gve;
    copts.enable_ine = eff_cfg.enable_ine;
    copts.enable_subterm_abstraction = eff_cfg.enable_subterm_abstraction;

    FoClausifyResult cr = clausify_for_fo(th, assertions, arena, timeout, copts, proof_rec.get());
    if (!cr.eligible) {
        if (cr.clause_limit_hit && assertions.size() > 80 &&
            !(timeout && timeout->is_termination_requested())) {
            int64_t rem = (timeout && timeout->has_timeout()) ? timeout->remaining_ms() : 2000;
            if (run_formula_sine_stage(1.25, 4u, /*strong_only=*/true,
                                       eff_cfg.max_given_clauses / 3,
                                       std::max<int64_t>(80, rem / 2), prev_formula_sine_n) == LBool::UNSAT) {
                return LBool::UNSAT;
            }
            if (run_formula_sine_stage(eff_cfg.sine_tolerance, eff_cfg.sine_depth, /*strong_only=*/false,
                                       eff_cfg.max_given_clauses / 2,
                                       0, prev_formula_sine_n) == LBool::UNSAT) {
                return LBool::UNSAT;
            }
        }
        return LBool::UNKNOWN;
    }

    stats_.arith_simplifications += cr.arith_simplifications;
    stats_.gve_eliminations += cr.gve_eliminations;
    stats_.ine_eliminations += cr.ine_eliminations;
    stats_.subterm_abstractions += cr.subterm_abstractions;

    const FoTheoryContext* tctx = (cr.has_theory || cr.has_inductive_sort) ? &cr.theory_ctx : nullptr;

    if (cr.trivially_unsat) {
        stats_.unsat_proved = true;
        finalize_unsat_origins(std::move(cr.unsat_origins));
        if (proof_rec) {
            if (cr.unsat_proof_id != kNoProofStep) {
                proof_rec->set_refutation(cr.unsat_proof_id);
            } else {
                uint32_t rpid = proof_rec->record_step("clausify", {}, {});
                proof_rec->set_refutation(rpid);
            }
            proof_trace_ = proof_rec->finalize_reachable(arena, tctx);
        }
        return LBool::UNSAT;
    }
    if (cr.clauses.empty()) {
        if (eff_cfg.allow_sat_on_complete_saturation && cr.sat_complete) {
            stats_.sat_proved = true;
            return LBool::SAT;
        }
        return LBool::UNKNOWN;
    }

    // Detect EPR (Effectively Propositional / Bernays-Schönfinkel): pure FO with zero non-nullary functions!
    bool is_epr = !cr.has_theory && !cr.has_dt && !cr.has_bool_proxy;
    if (is_epr) {
        for (uint32_t s = 0; s < arena.num_syms(); ++s) {
            const auto& si = arena.sym_info(s);
            if (!si.is_pred && !si.arg_sorts.empty()) {
                is_epr = false;
                break;
            }
        }
    }
    uint32_t max_in_lits = 0;
    uint32_t max_in_weight = 0;
    for (const auto& cl : cr.clauses) {
        if (cl.size() > max_in_lits) max_in_lits = static_cast<uint32_t>(cl.size());
        uint32_t w = 0;
        for (const FoLit& l : cl) {
            w += arena.weight_of(l.lhs) + (l.is_eq ? arena.weight_of(l.rhs) : 0u) + 1u;
        }
        if (w > max_in_weight) max_in_weight = w;
    }
    if (is_epr) {
        eff_cfg.max_clause_lits = std::max<uint32_t>(eff_cfg.max_clause_lits, std::max<uint32_t>(256u, max_in_lits * 2u));
        eff_cfg.max_clause_weight = std::max<uint32_t>(eff_cfg.max_clause_weight, std::max<uint32_t>(4096u, max_in_weight * 2u));
        if (max_in_weight > 100u || max_in_lits > 24u) {
            eff_cfg.enable_lrs = false;
        }
    }

    FoArithContext arith_ctx;
    FoArithContext* arith_ptr = nullptr;
    if (cr.has_theory) {
        arith_ctx.init(th, arena, cr.theory_ctx);
        if (arith_ctx.has_arith()) arith_ptr = &arith_ctx;
    }

    std::unordered_map<uint32_t, uint32_t> orig_assert_to_pid;
    if (proof_rec) {
        for (size_t i = 0; i < cr.clause_origins.size() && i < cr.clause_proof_ids.size(); ++i) {
            if (cr.clause_origins[i].size() == 1 && cr.clause_proof_ids[i] != kNoProofStep) {
                orig_assert_to_pid.emplace(cr.clause_origins[i][0], cr.clause_proof_ids[i]);
            }
        }
    }
    const size_t base_proof_ckpt = proof_rec ? proof_rec->checkpoint() : 0;

    auto record_unsat_and_proof = [&](const std::vector<uint32_t>& orig) {
        finalize_unsat_origins(orig);
        if (proof_rec && proof_rec->refutation_id() != kNoProofStep) {
            proof_trace_ = proof_rec->finalize_reachable(arena, tctx);
        }
    };

    std::unordered_set<uint32_t> seed_set(cr.seed_clauses.begin(), cr.seed_clauses.end());

    // Clause-level SInE when explicitly enabled and formula-level SInE wasn't already triggered (80..150 assertions -> >150 clauses).
    if (eff_cfg.enable_sine && !ran_formula_sine) {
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
            std::vector<std::vector<uint32_t>> sine_origins;
            std::vector<uint32_t> sine_seed_vec;
            std::vector<uint32_t> sine_pids;
            if (apply_sine_filter(arena, cr.clauses, cr.clause_origins, cr.seed_clauses,
                                  sine_clauses, sine_origins, sine_seed_vec, st.tol, st.depth,
                                  proof_rec ? &cr.clause_proof_ids : nullptr,
                                  proof_rec ? &sine_pids : nullptr)) {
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
                if (proof_rec) proof_rec->truncate(base_proof_ckpt);
                FoConfig scfg = eff_cfg;
                scfg.allow_sat_on_complete_saturation = false;
                SaturationEngine sine_eng(arena, scfg, stats_, tctx, arith_ptr,
                                          assertions, &induct_state, proof_rec.get(),
                                          proof_rec ? &orig_assert_to_pid : nullptr,
                                          &stage_to, timeout);
                if (sine_eng.init(sine_clauses, sine_origins, sine_seeds, proof_rec ? &sine_pids : nullptr) ||
                    sine_eng.run(st.given_cap) == LBool::UNSAT) {
                    record_unsat_and_proof(sine_eng.unsat_origins());
                    return LBool::UNSAT;
                }
            }
        }
        if (timeout && timeout->is_termination_requested()) {
            return LBool::UNKNOWN;
        }
    }

    struct SliceStatus {
        bool saturated_terminal = false;
        bool sat_proved = false;
        bool needs_split_free_sat_verify = false;
    };

    auto run_slice = [&](const FoConfig& scfg,
                         const std::vector<std::vector<FoLit>>& cl_vec,
                         const std::vector<std::vector<uint32_t>>& orig_vec,
                         const std::vector<uint32_t>* pid_vec,
                         const std::unordered_set<uint32_t>& sset,
                         PrecOrder prec_mode,
                         TermOrdering ord_mode,
                         uint64_t given_cap,
                         int64_t slice_ms,
                         bool is_sine_subset,
                         SliceStatus& out_st) -> LBool {
        out_st = SliceStatus{};
        arena.set_ordering(ord_mode);
        arena.assign_kbo_precedences(prec_mode);
        if (proof_rec) proof_rec->truncate(base_proof_ckpt);
        TimeoutHandler slice_to;
        TimeoutHandler* use_to = timeout;
        TimeoutHandler* parent_to = nullptr;
        if (slice_ms > 0) {
            slice_to.set_timeout_ms(slice_ms);
            use_to = &slice_to;
            parent_to = timeout;
        }
        SaturationEngine eng(arena, scfg, stats_, tctx, arith_ptr,
                             assertions, &induct_state, proof_rec.get(),
                             proof_rec ? &orig_assert_to_pid : nullptr,
                             use_to, parent_to);
        if (eng.init(cl_vec, orig_vec, sset, pid_vec)) {
            record_unsat_and_proof(eng.unsat_origins());
            return LBool::UNSAT;
        }
        LBool r = eng.run(given_cap);
        if (r == LBool::UNSAT) {
            record_unsat_and_proof(eng.unsat_origins());
            return LBool::UNSAT;
        }

        // Strict Sound Pure-FO Complete Saturation SAT check!
        const bool can_claim_sat = eff_cfg.allow_sat_on_complete_saturation &&
                                   cr.sat_complete &&
                                   !is_sine_subset &&
                                   !cr.has_theory && !cr.has_dt &&
                                   !cr.has_bool_proxy && !cr.has_inductive_sort;
        if (can_claim_sat && eng.saturated_for_sat()) {
            out_st.saturated_terminal = true;
            out_st.sat_proved = true;
            stats_.sat_proved = true;
            return LBool::SAT;
        }
        if (can_claim_sat && eng.saturated() &&
            (eng.avatar_splits_count() > 0 || scfg.otter_passive_units)) {
            out_st.needs_split_free_sat_verify = true;
        }

        // Only treat full saturation as terminal on pure FO/UFDT (never skip theory slices!).
        out_st.saturated_terminal = eng.saturated() && !is_sine_subset &&
                                    !cr.has_theory && !cr.has_inductive_sort;
        return r;
    };

    const std::vector<uint32_t>* base_pids = proof_rec ? &cr.clause_proof_ids : nullptr;

    // Helper: if a slice with AVATAR or Otter passive units saturated cleanly on a pure-FO problem
    // and `allow_sat_on_complete_saturation` is true, run a fast dedicated split-free clean Discount
    // verification pass before claiming `LBool::SAT`!
    auto maybe_verify_split_free_sat = [&](const FoConfig& ref_cfg,
                                           PrecOrder prec_mode,
                                           TermOrdering ord_mode) -> LBool {
        if (!eff_cfg.allow_sat_on_complete_saturation || !cr.sat_complete) return LBool::UNKNOWN;
        if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;
        FoConfig vcfg = ref_cfg;
        vcfg.enable_avatar = false;
        vcfg.enable_lrs = false;
        vcfg.otter_passive_units = false;
        vcfg.max_clause_lits = std::max<uint32_t>(vcfg.max_clause_lits, 256u);
        vcfg.max_clause_weight = std::max<uint32_t>(vcfg.max_clause_weight, 1024u);
        int64_t vms = 250;
        if (timeout && timeout->has_timeout()) {
            vms = std::min<int64_t>(vms, timeout->remaining_ms());
            if (vms <= 15) return LBool::UNKNOWN;
        }
        SliceStatus vst;
        return run_slice(vcfg, cr.clauses, cr.clause_origins, base_pids, seed_set,
                         prec_mode, ord_mode, eff_cfg.max_given_clauses, vms,
                         /*is_sine_subset=*/false, vst);
    };

    auto finish_if_terminal = [&](const SliceStatus& st, const FoConfig& ref_cfg,
                                  PrecOrder prec, TermOrdering ord, LBool& out_res) -> bool {
        if (st.sat_proved) {
            out_res = LBool::SAT;
            return true;
        }
        if (st.needs_split_free_sat_verify) {
            LBool vr = maybe_verify_split_free_sat(ref_cfg, prec, ord);
            if (vr == LBool::UNSAT || vr == LBool::SAT) {
                out_res = vr;
                return true;
            }
        }
        if (st.saturated_terminal) {
            out_res = LBool::UNKNOWN;
            return true;
        }
        return false;
    };

    // 3A. Dedicated EPR multi-slice schedule (zero non-nullary functions: AVATAR + generous limits!)
    if (is_epr) {
        const bool has_to = (timeout && timeout->has_timeout() && timeout->remaining_ms() >= 200);
        const int64_t total_rem = has_to ? timeout->remaining_ms() : 0;

        // EPR Slice 1 (45%): ClassicNeg + AVATAR + Otter passive units + low age/weight ratio
        {
            FoConfig e1 = eff_cfg;
            e1.smart_selection = false;
            e1.lit_selection = FoLitSelection::ClassicNeg;
            e1.enable_avatar = true;
            e1.otter_passive_units = true;
            e1.goal_symbol_boost = false;
            e1.age_weight_ratio = 2;
            SliceStatus st1;
            int64_t ms1 = has_to ? std::max<int64_t>(80, (total_rem * 45) / 100) : 0;
            LBool r1 = run_slice(e1, cr.clauses, cr.clause_origins, base_pids, seed_set,
                                 PrecOrder::InvFreq, TermOrdering::KBO,
                                 eff_cfg.max_given_clauses, ms1, false, st1);
            if (r1 == LBool::UNSAT || r1 == LBool::SAT) return r1;
            LBool term_r = LBool::UNKNOWN;
            if (finish_if_terminal(st1, e1, PrecOrder::InvFreq, TermOrdering::KBO, term_r)) return term_r;
            if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;
        }

        // EPR Slice 2 (30%): SmartKBO + Conjecture boost + AVATAR
        {
            int64_t rem = (timeout && timeout->has_timeout()) ? timeout->remaining_ms() : 0;
            if (!has_to || rem > 20) {
                FoConfig e2 = eff_cfg;
                e2.smart_selection = true;
                e2.lit_selection = FoLitSelection::SmartKBO;
                e2.enable_avatar = true;
                e2.otter_passive_units = false;
                e2.goal_symbol_boost = true;
                e2.age_weight_ratio = 3;
                SliceStatus st2;
                int64_t ms2 = has_to ? std::min<int64_t>(rem - 10, std::max<int64_t>(60, (total_rem * 30) / 100)) : 0;
                LBool r2 = run_slice(e2, cr.clauses, cr.clause_origins, base_pids, seed_set,
                                     PrecOrder::InvFreq, TermOrdering::KBO,
                                     eff_cfg.max_given_clauses, ms2, false, st2);
                if (r2 == LBool::UNSAT || r2 == LBool::SAT) return r2;
                LBool term_r = LBool::UNKNOWN;
                if (finish_if_terminal(st2, e2, PrecOrder::InvFreq, TermOrdering::KBO, term_r)) return term_r;
                if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;
            }
        }

        // EPR Slice 3 (remaining): HeavyNegAll + ReverseArity + AVATAR
        {
            int64_t rem = (timeout && timeout->has_timeout()) ? timeout->remaining_ms() : 0;
            if (has_to && rem <= 15) return LBool::UNKNOWN;
            FoConfig e3 = eff_cfg;
            e3.smart_selection = false;
            e3.lit_selection = FoLitSelection::HeavyNegAll;
            e3.enable_avatar = true;
            e3.otter_passive_units = false;
            e3.age_weight_ratio = 1;
            SliceStatus st3;
            LBool r3 = run_slice(e3, cr.clauses, cr.clause_origins, base_pids, seed_set,
                                 PrecOrder::ReverseArity, TermOrdering::KBO,
                                 eff_cfg.max_given_clauses, 0, false, st3);
            if (r3 == LBool::UNSAT || r3 == LBool::SAT) return r3;
            LBool term_r = LBool::UNKNOWN;
            if (finish_if_terminal(st3, e3, PrecOrder::ReverseArity, TermOrdering::KBO, term_r)) return term_r;
            return LBool::UNKNOWN;
        }
    }

    // 3B. Orthogonal FO multi-slice schedule:
    //   Slice 1 (24%): Discount ClassicNeg + InvFreq KBO (fastest on Horn/SMT UF & SAT saturation!)
    //   Slice 2 (20%): Balanced Discount SmartKBO + InvFreq KBO (crushes axiom-heavy UFDTLIA & LCL415!)
    //   Slice 3 (20%): Otter + Conjecture-Relative Weight + SmartKBO (goal-directed algebra & Boogie VCs!)
    //   Slice 4 (14%): Discount HeavyNegAll (no pred bias over neg eq) + Conjecture boost + InvFreq KBO
    //   Slice 5 (half of remaining, large >120 clauses): Automatic formula/clause SInE focus
    //   Slice 6 (remaining): Diversified ReverseArity + LPO (or KBO on >400 clauses) + PureMaximal on tiny sets
    if (timeout && timeout->has_timeout() && timeout->remaining_ms() >= 250) {
        const int64_t total_rem = timeout->remaining_ms();

        // Slice 1 (24%, or fast 120ms cap on tiny <=32-clause SAT-seeking sets): Discount ClassicNeg + InvFreq KBO
        {
            FoConfig c1 = eff_cfg;
            c1.smart_selection = false;
            c1.lit_selection = FoLitSelection::ClassicNeg;
            c1.goal_symbol_boost = false;
            c1.otter_passive_units = false;
            c1.age_weight_ratio = 5;
            SliceStatus st1;
            int64_t ms1 = std::max<int64_t>(70, (total_rem * 24) / 100);
            if (cr.clauses.size() <= 32 && eff_cfg.allow_sat_on_complete_saturation) {
                ms1 = std::min<int64_t>(ms1, 120);
            }
            LBool r1 = run_slice(c1, cr.clauses, cr.clause_origins, base_pids, seed_set,
                                 PrecOrder::InvFreq, TermOrdering::KBO,
                                 eff_cfg.max_given_clauses, ms1, false, st1);
            if (r1 == LBool::UNSAT || r1 == LBool::SAT) return r1;
            LBool term_r = LBool::UNKNOWN;
            if (finish_if_terminal(st1, c1, PrecOrder::InvFreq, TermOrdering::KBO, term_r)) return term_r;
            if (timeout->is_termination_requested()) return LBool::UNKNOWN;
        }

        // Slice 2 (20%): Balanced Discount SmartKBO + InvFreq KBO (no goal bias)
        {
            int64_t rem = timeout->remaining_ms();
            if (rem <= 20) return LBool::UNKNOWN;
            FoConfig c2 = eff_cfg;
            c2.smart_selection = true;
            c2.lit_selection = FoLitSelection::SmartKBO;
            c2.goal_symbol_boost = false;
            c2.otter_passive_units = false;
            c2.age_weight_ratio = 4;
            SliceStatus st2;
            int64_t ms2 = std::min<int64_t>(rem - 10, std::max<int64_t>(65, (total_rem * 20) / 100));
            if (ms2 > 15) {
                LBool r2 = run_slice(c2, cr.clauses, cr.clause_origins, base_pids, seed_set,
                                     PrecOrder::InvFreq, TermOrdering::KBO,
                                     eff_cfg.max_given_clauses, ms2, false, st2);
                if (r2 == LBool::UNSAT || r2 == LBool::SAT) return r2;
                LBool term_r = LBool::UNKNOWN;
                if (finish_if_terminal(st2, c2, PrecOrder::InvFreq, TermOrdering::KBO, term_r)) return term_r;
            }
            if (timeout->is_termination_requested()) return LBool::UNKNOWN;
        }

        // Slice 3 (20%): Conjecture-Relative-Weight + Otter passive unit indexing + SmartKBO
        {
            int64_t rem = timeout->remaining_ms();
            if (rem <= 20) return LBool::UNKNOWN;
            FoConfig c3 = eff_cfg;
            c3.smart_selection = true;
            c3.lit_selection = FoLitSelection::SmartKBO;
            c3.goal_symbol_boost = true;
            c3.otter_passive_units = true;
            c3.age_weight_ratio = 3;
            SliceStatus st3;
            int64_t ms3 = std::min<int64_t>(rem - 10, std::max<int64_t>(65, (total_rem * 20) / 100));
            if (ms3 > 15) {
                LBool r3 = run_slice(c3, cr.clauses, cr.clause_origins, base_pids, seed_set,
                                     PrecOrder::InvFreq, TermOrdering::KBO,
                                     eff_cfg.max_given_clauses, ms3, false, st3);
                if (r3 == LBool::UNSAT || r3 == LBool::SAT) return r3;
                LBool term_r = LBool::UNKNOWN;
                if (finish_if_terminal(st3, c3, PrecOrder::InvFreq, TermOrdering::KBO, term_r)) return term_r;
            }
            if (timeout->is_termination_requested()) return LBool::UNKNOWN;
        }

        // Slice 4 (14%): HeavyNegAll (no +100 predicate bias over neg equalities) + Conjecture boost
        {
            int64_t rem = timeout->remaining_ms();
            if (rem <= 20) return LBool::UNKNOWN;
            FoConfig c4 = eff_cfg;
            c4.smart_selection = false;
            c4.lit_selection = FoLitSelection::HeavyNegAll;
            c4.goal_symbol_boost = true;
            c4.otter_passive_units = false;
            c4.age_weight_ratio = 2;
            SliceStatus st4;
            int64_t ms4 = std::min<int64_t>(rem - 10, std::max<int64_t>(50, (total_rem * 14) / 100));
            if (ms4 > 15) {
                LBool r4 = run_slice(c4, cr.clauses, cr.clause_origins, base_pids, seed_set,
                                     PrecOrder::InvFreq, TermOrdering::KBO,
                                     eff_cfg.max_given_clauses, ms4, false, st4);
                if (r4 == LBool::UNSAT || r4 == LBool::SAT) return r4;
                LBool term_r = LBool::UNKNOWN;
                if (finish_if_terminal(st4, c4, PrecOrder::InvFreq, TermOrdering::KBO, term_r)) return term_r;
            }
            if (timeout->is_termination_requested()) return LBool::UNKNOWN;
        }

        // Slice 5 (half of remaining, only on large >120-clause sets when --fo-sine wasn't already run)
        if (!eff_cfg.enable_sine && cr.clauses.size() > 120) {
            int64_t rem = timeout->remaining_ms();
            if (rem >= 100) {
                if (!ran_formula_sine && assertions.size() > 80) {
                    if (run_formula_sine_stage(1.35, 4u, /*strong_only=*/true,
                                               eff_cfg.max_given_clauses / 3,
                                               rem / 2, prev_formula_sine_n) == LBool::UNSAT) {
                        return LBool::UNSAT;
                    }
                    if (timeout->is_termination_requested()) return LBool::UNKNOWN;
                } else if (!cr.seed_clauses.empty()) {
                    std::vector<std::vector<FoLit>> sine_clauses;
                    std::vector<std::vector<uint32_t>> sine_origins;
                    std::vector<uint32_t> sine_seed_vec;
                    std::vector<uint32_t> sine_pids;
                    if (apply_sine_filter(arena, cr.clauses, cr.clause_origins, cr.seed_clauses,
                                          sine_clauses, sine_origins, sine_seed_vec, 1.5, 5u,
                                          proof_rec ? &cr.clause_proof_ids : nullptr,
                                          proof_rec ? &sine_pids : nullptr)) {
                        std::unordered_set<uint32_t> sine_seeds(sine_seed_vec.begin(), sine_seed_vec.end());
                        FoConfig cs = eff_cfg;
                        cs.smart_selection = true;
                        cs.lit_selection = FoLitSelection::SmartKBO;
                        cs.goal_symbol_boost = true;
                        cs.otter_passive_units = true;
                        cs.age_weight_ratio = 3;
                        SliceStatus sts;
                        if (run_slice(cs, sine_clauses, sine_origins, proof_rec ? &sine_pids : nullptr,
                                      sine_seeds, PrecOrder::InvFreq, TermOrdering::KBO,
                                      eff_cfg.max_given_clauses / 3, rem / 2, true, sts) == LBool::UNSAT) {
                            return LBool::UNSAT;
                        }
                        if (timeout->is_termination_requested()) return LBool::UNKNOWN;
                    }
                }
            }
        }

        // Slice 6 (remaining time): Diversified Ordering — ReverseArity + LPO (or KBO on >400 clauses)
        {
            int64_t rem = timeout->remaining_ms();
            if (rem <= 15) return LBool::UNKNOWN;
            FoConfig c6 = eff_cfg;
            c6.smart_selection = false;
            c6.lit_selection = (cr.clauses.size() <= 32) ? FoLitSelection::PureMaximal : FoLitSelection::ClassicNeg;
            c6.goal_symbol_boost = false;
            c6.otter_passive_units = false;
            c6.age_weight_ratio = 2;
            SliceStatus st6;
            const TermOrdering ord6 = (cr.clauses.size() <= 400) ? TermOrdering::LPO : TermOrdering::KBO;
            LBool r6 = run_slice(c6, cr.clauses, cr.clause_origins, base_pids, seed_set,
                                 PrecOrder::ReverseArity, ord6,
                                 eff_cfg.max_given_clauses, 0, false, st6);
            if (r6 == LBool::UNSAT || r6 == LBool::SAT) return r6;
            LBool term_r = LBool::UNKNOWN;
            if (finish_if_terminal(st6, c6, PrecOrder::ReverseArity, ord6, term_r)) return term_r;
            return LBool::UNKNOWN;
        }
    }

    // No timeout (or tiny budget < 250ms): run classic -> conjecture-otter -> heavy-neg -> smart -> ReverseArity/LPO.
    {
        SliceStatus st1;
        FoConfig c1 = eff_cfg;
        c1.smart_selection = false;
        c1.lit_selection = FoLitSelection::ClassicNeg;
        LBool r1 = run_slice(c1, cr.clauses, cr.clause_origins, base_pids, seed_set,
                             PrecOrder::InvFreq, TermOrdering::KBO,
                             eff_cfg.max_given_clauses / 2, 0, false, st1);
        if (r1 == LBool::UNSAT || r1 == LBool::SAT) return r1;
        LBool term_r = LBool::UNKNOWN;
        if (finish_if_terminal(st1, c1, PrecOrder::InvFreq, TermOrdering::KBO, term_r)) return term_r;
        if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;

        SliceStatus st2;
        FoConfig c2 = eff_cfg;
        c2.smart_selection = true;
        c2.lit_selection = FoLitSelection::SmartKBO;
        c2.goal_symbol_boost = true;
        c2.otter_passive_units = true;
        c2.age_weight_ratio = 3;
        LBool r2 = run_slice(c2, cr.clauses, cr.clause_origins, base_pids, seed_set,
                             PrecOrder::InvFreq, TermOrdering::KBO,
                             eff_cfg.max_given_clauses / 3, 0, false, st2);
        if (r2 == LBool::UNSAT || r2 == LBool::SAT) return r2;
        if (finish_if_terminal(st2, c2, PrecOrder::InvFreq, TermOrdering::KBO, term_r)) return term_r;
        if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;

        SliceStatus st3;
        FoConfig c3 = eff_cfg;
        c3.smart_selection = false;
        c3.lit_selection = FoLitSelection::HeavyNegAll;
        c3.goal_symbol_boost = true;
        LBool r3 = run_slice(c3, cr.clauses, cr.clause_origins, base_pids, seed_set,
                             PrecOrder::InvFreq, TermOrdering::KBO,
                             eff_cfg.max_given_clauses / 4, 0, false, st3);
        if (r3 == LBool::UNSAT || r3 == LBool::SAT) return r3;
        if (finish_if_terminal(st3, c3, PrecOrder::InvFreq, TermOrdering::KBO, term_r)) return term_r;
        if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;

        SliceStatus st4;
        FoConfig c4 = eff_cfg;
        c4.smart_selection = false;
        c4.lit_selection = (cr.clauses.size() <= 32) ? FoLitSelection::PureMaximal : FoLitSelection::ClassicNeg;
        LBool r4 = run_slice(c4, cr.clauses, cr.clause_origins, base_pids, seed_set,
                             PrecOrder::ReverseArity, TermOrdering::LPO,
                             eff_cfg.max_given_clauses / 4, 0, false, st4);
        if (r4 == LBool::UNSAT || r4 == LBool::SAT) return r4;
        if (finish_if_terminal(st4, c4, PrecOrder::ReverseArity, TermOrdering::LPO, term_r)) return term_r;
        return LBool::UNKNOWN;
    }
}

} // namespace helix::fo
