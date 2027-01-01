#include "theory/strings/sft_solver.hpp"

#include "logic/smtlib_constants.hpp"
#include "theory/strings/automata_elim.hpp"
#include "theory/strings/regexp_solver.hpp"
#include "theory/strings/string_rewriter.hpp"

#include <algorithm>
#include <deque>
#include <unordered_map>

namespace helix::strings {

namespace {

constexpr size_t kMaxSftPatternLen = 64;
constexpr size_t kMaxSftReplLen = 64;
constexpr size_t kMaxSftChainLen = 16;
constexpr uint32_t kMaxProductStates = 1024;
constexpr uint32_t kMaxExtractStates = 20;
constexpr uint32_t kMaxExtractReNodes = 96;
constexpr uint32_t kMaxLemmasPerCall = 32;

struct ProdKey {
    uint32_t sft_state = 0;
    ReId re = kReNone;

    bool operator==(const ProdKey& o) const noexcept {
        return sft_state == o.sft_state && re == o.re;
    }
};

struct ProdKeyHash {
    size_t operator()(const ProdKey& k) const noexcept {
        uint64_t h = static_cast<uint64_t>(k.sft_state) * 0x9e3779b97f4a7c15ULL;
        h ^= static_cast<uint64_t>(k.re) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        return static_cast<size_t>(h);
    }
};

} // namespace

// ============================================================================
// KmpSft
// ============================================================================

KmpSft::KmpSft(const UString& from, const UString& to, bool replace_all)
    : replace_all_(replace_all) {
    const size_t m = from.size();
    if (m == 0) {
        State s;
        s.catchall_chars = CharSet::full();
        s.catchall_next = 0;
        states_.push_back(std::move(s));
        return;
    }

    // lps[i] = length of longest proper prefix of from[0..i] that is also a suffix.
    std::vector<size_t> lps(m, 0);
    for (size_t i = 1; i < m; ++i) {
        size_t j = lps[i - 1];
        while (j > 0 && from[i] != from[j]) {
            j = lps[j - 1];
        }
        if (from[i] == from[j]) ++j;
        lps[i] = j;
    }

    const uint32_t done_state = replace_all_ ? 0u : static_cast<uint32_t>(m);
    states_.resize(replace_all_ ? m : m + 1);

    for (size_t k = 0; k < m; ++k) {
        State& st = states_[k];
        std::unordered_set<uint32_t> seen_chars;
        CharSet special;

        // Walk the KMP fallback chain j = k, lps[k-1], ..., 0.
        // The first time a character c = from[j] is seen gives its exact transition.
        size_t j = k;
        while (true) {
            const uint32_t ch = from[j];
            if (seen_chars.insert(ch).second) {
                ExplicitTrans tr;
                tr.chars = CharSet::singleton(ch);
                tr.emit = from.prefix(k - j);
                if (j + 1 == m) {
                    tr.emit.append(to);
                    tr.next_state = done_state;
                } else {
                    tr.next_state = static_cast<uint32_t>(j + 1);
                }
                st.explicit_trans.push_back(std::move(tr));
                special = special.unite(CharSet::singleton(ch));
            }
            if (j == 0) break;
            j = lps[j - 1];
        }

        st.catchall_chars = special.complement();
        st.catchall_emit = from.prefix(k);
        st.catchall_next = 0;
        st.flush_eof = from.prefix(k);
    }

    if (!replace_all_) {
        State& done = states_[m];
        done.catchall_chars = CharSet::full();
        done.catchall_emit = UString{};
        done.catchall_next = static_cast<uint32_t>(m);
        done.flush_eof = UString{};
    }
}

KmpSft::KmpSft(const CharSet& single_char_class, const UString& to, bool replace_all)
    : replace_all_(replace_all) {
    if (single_char_class.empty()) {
        // Identity transducer (re.none or replace_re_all with empty-only regex).
        State s;
        s.catchall_chars = CharSet::full();
        s.catchall_next = 0;
        states_.push_back(std::move(s));
        return;
    }

    const uint32_t done_state = replace_all_ ? 0u : 1u;
    states_.resize(replace_all_ ? 1u : 2u);

    State& s0 = states_[0];
    s0.explicit_trans.push_back(ExplicitTrans{single_char_class, to, done_state});
    s0.catchall_chars = single_char_class.complement();
    s0.catchall_emit = UString{};
    s0.catchall_next = 0u;
    s0.flush_eof = UString{};

    if (!replace_all_) {
        State& done = states_[1];
        done.catchall_chars = CharSet::full();
        done.catchall_emit = UString{};
        done.catchall_next = 1u;
        done.flush_eof = UString{};
    }
}

UString KmpSft::run(const UString& input) const {
    if (states_.empty()) return input;
    UString out;
    out.reserve(input.size() + 4);
    uint32_t q = 0;
    for (uint32_t cp : input) {
        const State& st = states_[q];
        bool matched = false;
        for (const auto& tr : st.explicit_trans) {
            if (tr.chars.contains(cp)) {
                out.append(tr.emit);
                q = tr.next_state;
                matched = true;
                break;
            }
        }
        if (!matched) {
            out.append(st.catchall_emit);
            out.push_back(cp);
            q = st.catchall_next;
        }
    }
    out.append(states_[q].flush_eof);
    return out;
}

KmpSft::PreimageResult KmpSft::preimage(SymbolicDerive& derive,
                                        ReId target_re,
                                        uint32_t max_product_states,
                                        uint32_t max_extract_states,
                                        uint32_t max_re_nodes) const {
    PreimageResult result;
    if (target_re == kInvalidRe || states_.empty()) {
        result.status = PreimageResult::Status::Unknown;
        return result;
    }
    if (target_re == kReNone) {
        result.status = PreimageResult::Status::Empty;
        result.regex = kReNone;
        return result;
    }
    if (target_re == kReAll) {
        result.status = PreimageResult::Status::NonEmpty;
        result.regex = kReAll;
        return result;
    }

    struct ProdEdge {
        uint32_t src = 0;
        uint32_t dst = 0;
        CharSet chars;
    };

    std::vector<ProdKey> pstates;
    std::vector<uint8_t> accepting;
    std::vector<ProdEdge> edges;
    std::unordered_map<ProdKey, uint32_t, ProdKeyHash> state_id;
    std::deque<uint32_t> worklist;
    bool found_accepting = false;
    bool budget_exceeded = false;

    auto get_or_add = [&](uint32_t sft_q, ReId re) -> uint32_t {
        if (re == kReNone) return UINT32_MAX;
        ProdKey key{sft_q, re};
        if (auto it = state_id.find(key); it != state_id.end()) {
            return it->second;
        }
        if (pstates.size() >= max_product_states) {
            budget_exceeded = true;
            return UINT32_MAX;
        }
        const uint32_t id = static_cast<uint32_t>(pstates.size());
        pstates.push_back(key);
        const ReId flushed = derive.derive_word(re, states_[sft_q].flush_eof);
        const bool is_acc = derive.is_nullable(flushed);
        accepting.push_back(is_acc ? 1u : 0u);
        if (is_acc) found_accepting = true;
        state_id.emplace(key, id);
        worklist.push_back(id);
        return id;
    };

    auto add_edge = [&](uint32_t src, uint32_t dst, const CharSet& cs) {
        if (dst == UINT32_MAX || cs.empty()) return;
        for (size_t i = edges.size(); i-- > 0 && edges[i].src == src;) {
            if (edges[i].dst == dst) {
                edges[i].chars = edges[i].chars.unite(cs);
                return;
            }
        }
        edges.push_back(ProdEdge{src, dst, cs});
    };

    if (get_or_add(0, target_re) == UINT32_MAX) {
        result.status = PreimageResult::Status::Unknown;
        return result;
    }

    while (!worklist.empty() && !budget_exceeded) {
        const uint32_t pid = worklist.front();
        worklist.pop_front();
        const uint32_t q = pstates[pid].sft_state;
        const ReId cur_re = pstates[pid].re;
        const State& st = states_[q];

        // Case A: explicit character-class transitions (constant emitted word).
        for (const auto& tr : st.explicit_trans) {
            const ReId next_re = derive.derive_word(cur_re, tr.emit);
            if (next_re == kReNone) continue;
            const uint32_t dst = get_or_add(tr.next_state, next_re);
            if (budget_exceeded) break;
            add_edge(pid, dst, tr.chars);
        }
        if (budget_exceeded) break;

        // Case B: catch-all transition (buffered prefix + echoed input char).
        if (!st.catchall_chars.empty()) {
            const ReId r1 = derive.derive_word(cur_re, st.catchall_emit);
            if (r1 != kReNone) {
                ReTransitionListPtr trans = derive.transitions_shared(r1);
                if (!trans) {
                    budget_exceeded = true;
                    break;
                }
                for (const auto& tr : *trans) {
                    if (tr.target == kReNone) continue;
                    CharSet cs = st.catchall_chars.intersect(tr.chars);
                    if (cs.empty()) continue;
                    const uint32_t dst = get_or_add(st.catchall_next, tr.target);
                    if (budget_exceeded) break;
                    add_edge(pid, dst, cs);
                }
            }
        }

        // Guard against runaway edge count even if state count is moderate.
        if (edges.size() > static_cast<size_t>(max_product_states) * 16u) {
            budget_exceeded = true;
            break;
        }
    }

    result.product_states = static_cast<uint32_t>(pstates.size());

    if (!found_accepting) {
        result.status = budget_exceeded ? PreimageResult::Status::Unknown
                                        : PreimageResult::Status::Empty;
        if (result.status == PreimageResult::Status::Empty) {
            result.regex = kReNone;
        }
        return result;
    }

    result.status = PreimageResult::Status::NonEmpty;
    if (budget_exceeded || pstates.size() > 64) {
        return result;
    }

    // Convert product NFA to SymNfa and reuse shared Arden state elimination.
    SymNfa nfa;
    nfa.num_states = static_cast<uint32_t>(pstates.size());
    nfa.start_state = 0u;
    nfa.accepting = std::move(accepting);
    nfa.edges.reserve(edges.size());
    for (auto& e : edges) {
        nfa.edges.push_back(SymNfaEdge{e.src, e.dst, std::move(e.chars)});
    }
    ReId extracted = sym_nfa_to_regex(nfa, derive, max_extract_states, max_re_nodes);
    if (extracted != kInvalidRe) {
        result.regex = extracted;
    }
    return result;
}

// ============================================================================
// SftSolver
// ============================================================================

SftSolver::SftSolver(StringState& state, RegExpSolver& regexp)
    : state_(state), regexp_(regexp) {}

void SftSolver::dedup_lits(std::vector<Literal>& lits) {
    if (lits.size() <= 1) return;
    std::unordered_set<Literal, LiteralHash> seen;
    seen.reserve(lits.size() * 2);
    size_t w = 0;
    for (Literal l : lits) {
        if (!l.is_null() && seen.insert(l).second) {
            lits[w++] = l;
        }
    }
    lits.resize(w);
}

void SftSolver::append_lits(std::vector<Literal>& dst, const std::vector<Literal>& src) {
    dst.insert(dst.end(), src.begin(), src.end());
}

bool SftSolver::has_replace_ops() const {
    for (CCAppTerm* app : state_.extf_terms()) {
        if (!app || !app->func() || app->func()->is_uninterpreted()) continue;
        std::string_view op = StringRewriter::canonical_op_name(app->func()->name());
        if ((op == smtlib::STR_REPLACE_ALL || op == smtlib::STR_REPLACE ||
             op == smtlib::STR_REPLACE_RE_ALL || op == smtlib::STR_REPLACE_RE) &&
            app->args().size() == 3) {
            return true;
        }
    }
    return false;
}

bool SftSolver::extract_single_char_class(SymbolicDerive& derive, ReId r, CharSet& out_cs) {
    out_cs = CharSet::empty_set();
    if (r == kInvalidRe || r == kReNone || derive.is_nullable(r)) return false;
    const ReNode& nd = derive.node(r);
    if (nd.kind == ReKind::CharClass) {
        out_cs = nd.chars;
        return !out_cs.empty();
    }
    ReTransitionListPtr trans = derive.transitions_shared(r);
    if (!trans) return false;
    CharSet acc;
    for (const auto& tr : *trans) {
        if (tr.target == kReNone) continue;
        if (tr.target != kReEps) return false;
        acc = acc.unite(tr.chars);
    }
    if (acc.empty()) return false;
    out_cs = std::move(acc);
    return true;
}

uint32_t SftSolver::estimate_re_nodes(const SymbolicDerive& derive, ReId r, uint32_t limit) {
    return helix::strings::estimate_re_nodes(derive, r, limit);
}

bool SftSolver::collect_eqc_constraint(CCTerm* eqc_rep,
                                       ReId& out_re,
                                       std::vector<Literal>& out_exp,
                                       bool& out_has_const,
                                       bool& out_has_mem) {
    out_re = kReAll;
    out_has_const = false;
    out_has_mem = false;
    if (!eqc_rep) return false;
    eqc_rep = state_.rep_of(eqc_rep);

    SymbolicDerive& derive = regexp_.derive();
    std::vector<ReId> parts;

    if (Term* c = state_.explain_const_eqc(eqc_rep, out_exp)) {
        if (StringState::is_string_const(c)) {
            parts.push_back(derive.mk_string(from_utf8(c->as_const()->raw_string())));
            out_has_const = true;
        }
    }

    const EqcInfo* info = state_.get_eqc_info(eqc_rep);
    if (info && !info->memberships.empty()) {
        ReId mem_re = regexp_.get_eqc_ground_regex_with_exp(eqc_rep, out_exp);
        if (mem_re == kInvalidRe) {
            // Only fall back to const equality if we have one.
            if (!out_has_const) return false;
        } else if (mem_re != kReAll) {
            parts.push_back(mem_re);
            out_has_mem = true;
        }
    }

    if (parts.empty()) return false;
    out_re = (parts.size() == 1) ? parts[0] : derive.mk_inter(parts);
    return true;
}

Clause* SftSolver::check_sft() {
    if (!has_replace_ops()) return nullptr;

    std::vector<SftEdge> edges;
    std::unordered_map<CCTerm*, std::vector<size_t>> by_out_rep;

    SymbolicDerive& derive = regexp_.derive();

    for (CCAppTerm* app : state_.extf_terms()) {
        if (!app || !app->func() || app->func()->is_uninterpreted()) continue;
        std::string_view op = StringRewriter::canonical_op_name(app->func()->name());
        const bool is_rpa = (op == smtlib::STR_REPLACE_ALL);
        const bool is_rp = (op == smtlib::STR_REPLACE);
        const bool is_rprea = (op == smtlib::STR_REPLACE_RE_ALL);
        const bool is_rpre = (op == smtlib::STR_REPLACE_RE);
        if ((!is_rpa && !is_rp && !is_rprea && !is_rpre) || app->args().size() != 3) continue;

        CCTerm* src = app->args()[0];
        CCTerm* pat_cc = app->args()[1];
        CCTerm* to_cc = app->args()[2];
        if (!src || !pat_cc || !to_cc) continue;

        std::vector<Literal> c_exp;
        Term* to_c = state_.explain_const_eqc(to_cc, c_exp);
        if (!to_c || !StringState::is_string_const(to_c)) continue;
        UString to_u = from_utf8(to_c->as_const()->raw_string());
        if (to_u.size() > kMaxSftReplLen) continue;

        SftEdge edge;
        edge.app = app;
        edge.src = src;
        edge.to_str = std::move(to_u);
        edge.replace_all = (is_rpa || is_rprea);
        edge.from_replace_all_op = is_rpa;

        if (is_rpa || is_rp) {
            Term* from_c = state_.explain_const_eqc(pat_cc, c_exp);
            if (!from_c || !StringState::is_string_const(from_c)) continue;
            UString from_u = from_utf8(from_c->as_const()->raw_string());
            if (from_u.empty() || from_u.size() > kMaxSftPatternLen) continue;
            edge.kind = SftEdge::Kind::Pattern;
            edge.from_str = std::move(from_u);
        } else {
            // Phase 2-lite: only ground RegLan terms reducing to empty, nullable replace_re,
            // singleton string, or single-character class L(r) <= Sigma^1.
            Term* re_term = pat_cc->flat_term();
            ReId raw_r = derive.compile(re_term);
            if (raw_r == kInvalidRe) continue;

            if (is_rpre && derive.is_nullable(raw_r)) {
                edge.kind = SftEdge::Kind::PrependConst;
            } else {
                // SMT-LIB 2.6: replace_re_all ignores empty matches (r_ne = r \ {""}).
                ReId eff_r = is_rprea ? derive.mk_diff(raw_r, kReEps) : raw_r;
                if (eff_r == kReNone) {
                    edge.kind = SftEdge::Kind::SingleChar;
                    edge.char_class = CharSet::empty_set(); // identity
                } else if (auto empty = derive.is_empty(eff_r, 256); empty.has_value() && *empty) {
                    edge.kind = SftEdge::Kind::SingleChar;
                    edge.char_class = CharSet::empty_set(); // identity
                } else if (auto sing = derive.as_singleton_string(eff_r);
                           sing.has_value() && !sing->empty() && sing->size() <= kMaxSftPatternLen) {
                    edge.kind = SftEdge::Kind::Pattern;
                    edge.from_str = std::move(*sing);
                } else {
                    CharSet cs;
                    if (!extract_single_char_class(derive, eff_r, cs)) continue;
                    edge.kind = SftEdge::Kind::SingleChar;
                    edge.char_class = std::move(cs);
                }
            }
        }

        edge.const_exp = std::move(c_exp);
        const size_t idx = edges.size();
        CCTerm* out_rep = state_.rep_of(app);
        edges.push_back(std::move(edge));
        by_out_rep[out_rep].push_back(idx);
    }

    if (edges.empty()) return nullptr;

    uint32_t lemmas_emitted = 0;

    // Cache constructed KmpSft instances per edge index for this check call.
    std::vector<std::optional<KmpSft>> sfts(edges.size());
    auto get_sft = [&](size_t idx) -> const KmpSft& {
        if (!sfts[idx]) {
            const SftEdge& e = edges[idx];
            if (e.kind == SftEdge::Kind::SingleChar) {
                sfts[idx].emplace(e.char_class, e.to_str, e.replace_all);
            } else {
                sfts[idx].emplace(e.from_str, e.to_str, e.replace_all);
            }
        }
        return *sfts[idx];
    };

    // Backward DFS/BFS propagating exact ground regex constraints along SFT chains.
    for (size_t start_idx = 0; start_idx < edges.size(); ++start_idx) {
        const SftEdge& start_e = edges[start_idx];
        CCTerm* out_rep = state_.rep_of(start_e.app);

        ReId cur_re = kReAll;
        std::vector<Literal> base_exp;
        bool has_const = false;
        bool has_mem = false;
        if (!collect_eqc_constraint(out_rep, cur_re, base_exp, has_const, has_mem)) {
            continue;
        }
        // Fast check: if out_rep itself is already contradictory, emit conflict directly.
        if (auto empty = derive.is_empty(cur_re, 512); empty.has_value() && *empty) {
            dedup_lits(base_exp);
            return state_.emit_conflict(base_exp);
        }

        // Skip redundant 1-char str.replace_all with ONLY a constant output (MorphismSolver
        // handles those in O(L) with exact positional CharSets and without regex extraction overhead).
        if (start_e.from_replace_all_op && start_e.kind == SftEdge::Kind::Pattern &&
            start_e.from_str.size() == 1 && !has_mem) {
            continue;
        }

        struct WorkItem {
            size_t edge_idx = 0;
            ReId target_re = kReNone;
            std::vector<Literal> exp;
            CCTerm* prev_consumer_src = nullptr; // nullptr for start edge
            size_t depth = 0;
        };

        std::vector<WorkItem> stack;
        std::unordered_set<CCTerm*> visited_out;
        visited_out.insert(out_rep);

        std::vector<Literal> init_exp = base_exp;
        if (has_mem && start_e.app != out_rep) {
            state_.explain_eq(start_e.app, out_rep, init_exp);
        }
        if (Term* c = state_.get_const_eqc(out_rep)) {
            state_.explain_eq(start_e.app->flat_term(), c, init_exp);
        }
        stack.push_back(WorkItem{start_idx, cur_re, std::move(init_exp), nullptr, 0});

        while (!stack.empty()) {
            WorkItem wi = std::move(stack.back());
            stack.pop_back();
            const SftEdge& e = edges[wi.edge_idx];

            std::vector<Literal> exp = wi.exp;
            append_lits(exp, e.const_exp);
            if (wi.prev_consumer_src != nullptr) {
                state_.explain_eq(wi.prev_consumer_src, e.app, exp);
            }

            KmpSft::PreimageResult pre;
            if (e.kind == SftEdge::Kind::PrependConst) {
                // Exact pre-image of x |-> to_str ++ x under target_re is delta_{to_str}(target_re).
                const ReId d_re = derive.derive_word(wi.target_re, e.to_str);
                pre.regex = d_re;
                pre.status = (d_re == kReNone) ? KmpSft::PreimageResult::Status::Empty
                                               : KmpSft::PreimageResult::Status::NonEmpty;
            } else {
                const KmpSft& sft = get_sft(wi.edge_idx);
                pre = sft.preimage(
                    derive, wi.target_re, kMaxProductStates, kMaxExtractStates, kMaxExtractReNodes);
            }

            if (pre.status == KmpSft::PreimageResult::Status::Empty) {
                dedup_lits(exp);
                return state_.emit_conflict(exp);
            }

            CCTerm* src_rep = state_.rep_of(e.src);
            if (pre.status != KmpSft::PreimageResult::Status::NonEmpty ||
                pre.regex == kInvalidRe || pre.regex == kReAll) {
                continue;
            }

            // Check against existing ground constraint on src_rep.
            ReId src_re = kReAll;
            std::vector<Literal> src_exp;
            bool src_has_const = false;
            bool src_has_mem = false;
            ReId next_target = pre.regex;
            std::vector<Literal> combined_exp = exp;
            if (collect_eqc_constraint(src_rep, src_re, src_exp, src_has_const, src_has_mem)) {
                if (src_has_mem && e.src != src_rep) {
                    state_.explain_eq(e.src, src_rep, src_exp);
                }
                if (Term* sc = state_.get_const_eqc(src_rep)) {
                    state_.explain_eq(e.src->flat_term(), sc, src_exp);
                }
                ReId inter_re = derive.mk_inter(src_re, pre.regex);
                if (auto empty = derive.is_empty(inter_re, 1024); empty.has_value() && *empty) {
                    append_lits(combined_exp, src_exp);
                    dedup_lits(combined_exp);
                    return state_.emit_conflict(combined_exp);
                }
                next_target = inter_re;
                append_lits(combined_exp, src_exp);
            }

            // Emit `e.src = w` or compact `(str.in_re e.src inv_re)` lemma.
            if (lemmas_emitted < kMaxLemmasPerCall) {
                Term* src_term = e.src->flat_term();
                if (src_term && !src_has_const) {
                    // Use the raw pre-image `pre.regex` so `exp` alone justifies the lemma.
                    if (auto sing = derive.as_singleton_string(pre.regex)) {
                        Term* wt = state_.mk_string_const_utf8(to_utf8(*sing));
                        if (!state_.are_equal(src_term, wt)) {
                            const auto key = std::make_pair(
                                src_term, static_cast<uint64_t>(reinterpret_cast<uintptr_t>(wt)));
                            if (emitted_eq_.insert(key).second) {
                                std::vector<Literal> lexp = exp;
                                dedup_lits(lexp);
                                Term* eq = state_.th().mk_eq(src_term, wt);
                                if (state_.emit_lemma(lexp, eq)) {
                                    ++lemmas_emitted;
                                }
                            }
                        }
                    } else if (estimate_re_nodes(derive, pre.regex, kMaxExtractReNodes) <= kMaxExtractReNodes) {
                        bool already_implied = false;
                        if (src_has_mem) {
                            if (auto inc = derive.check_inclusion(src_re, pre.regex, 512);
                                inc.has_value() && *inc) {
                                already_implied = true;
                            }
                        }
                        if (!already_implied) {
                            const auto key = std::make_pair(src_term, static_cast<uint64_t>(pre.regex));
                            if (emitted_re_.insert(key).second) {
                                Term* re_term = derive.to_term(pre.regex, state_.th());
                                if (re_term) {
                                    std::vector<Literal> lexp = exp;
                                    dedup_lits(lexp);
                                    Term* args[2] = {src_term, re_term};
                                    Term* mem = state_.th().term(smtlib::STR_IN_RE, args);
                                    if (state_.emit_lemma(lexp, mem)) {
                                        ++lemmas_emitted;
                                    }
                                }
                            }
                        }
                    }
                }
            }

            // Continue backward along any producer edge whose output EQC is src_rep.
            if (wi.depth + 1 < kMaxSftChainLen && !src_has_const && !visited_out.count(src_rep)) {
                if (auto it = by_out_rep.find(src_rep); it != by_out_rep.end()) {
                    visited_out.insert(src_rep);
                    for (size_t prev_idx : it->second) {
                        if (prev_idx == wi.edge_idx) continue;
                        stack.push_back(WorkItem{prev_idx, next_target, combined_exp, e.src, wi.depth + 1});
                    }
                }
            }
        }
    }

    return nullptr;
}

} // namespace helix::strings
