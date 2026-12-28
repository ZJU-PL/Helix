#include "sygus/sygus_unif.hpp"

#include "logic/bigint.hpp"
#include "logic/exceptions.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_translator.hpp"
#include "logic/term_utils.hpp"
#include "smtlib2/helix_solver.hpp"
#include "sygus/sygus_grammar_norm.hpp"
#include "sygus/sygus_solver.hpp"
#include "util/logger.hpp"

#include <algorithm>
#include <bit>
#include <chrono>
#include <cmath>
#include <limits>
#include <numeric>
#include <unordered_map>

namespace helix::sygus {

namespace {

int64_t now_ms() {
    using namespace std::chrono;
    return duration_cast<milliseconds>(steady_clock::now().time_since_epoch()).count();
}

constexpr uint32_t kMaxFunEvalDepth = 32;

bool contains_point_vec(const std::vector<SamplePoint>& pts, const SamplePoint& target) {
    for (const auto& p : pts) {
        if (p == target) return true;
    }
    return false;
}

bool bv_value_to_bigint(const ConcreteValue& v, BigInt& out, uint32_t& out_width) {
    if (v.is_fast_bv()) {
        out = BigInt(v.bv_u64());
        out_width = v.bv_width();
        return true;
    }
    if (v.is_big_bv()) {
        out = v.bv_bigint();
        out_width = v.bv_width();
        return true;
    }
    return false;
}

BigInt bv_all_ones_mask(uint32_t width) {
    if (width == 0) return BigInt(0);
    return (BigInt(1) << width) - BigInt(1);
}

// Compute a deterministic hash of (subset, remaining string targets) for concat memoization.
size_t hash_concat_state(const ExampleBitSet& subset,
                         const std::vector<strings::UString>& rem_targets) {
    size_t h = subset.hash();
    for (size_t i = subset.first_set(); i < subset.num_bits(); i = subset.next_set(i)) {
        size_t sh = rem_targets[i].hash();
        h ^= sh + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    }
    return h;
}

bool grammar_has_any_constant(const SygusGrammar& g) {
    for (const auto& nt : g.nonterminals) {
        for (const auto& r : nt.rules) {
            if (r.kind == GrammarRule::Kind::ANY_CONSTANT) return true;
        }
    }
    return false;
}

// Generalization preference key for splitting predicates in CegisUnif:
// Prefer (1) smaller AST size, (2) half-space inequalities/relations over point equalities `=`,
// (3) fewer hardcoded numeric/BV constants (variable-vs-variable comparisons generalize better).
struct CondPriority {
    uint32_t size = 0;
    uint8_t is_eq = 0;
    uint8_t num_consts = 0;

    bool operator<(const CondPriority& o) const noexcept {
        if (size != o.size) return size < o.size;
        if (is_eq != o.is_eq) return is_eq < o.is_eq;
        return num_consts < o.num_consts;
    }
};

CondPriority compute_cond_priority(const Term* c, uint32_t sz) {
    CondPriority p{sz, 0, 0};
    if (!c) return p;
    const Term* cur = c;
    while (cur->is_annotated()) cur = cur->as_annot()->subterm();
    if (cur->is_application()) {
        std::string_view nm = cur->as_app()->function()->name();
        if (nm == smtlib::EQUALS) {
            p.is_eq = 1;
        } else if (nm == smtlib::NOT && cur->as_app()->num_params() == 1) {
            const Term* sub = cur->as_app()->param(0);
            if (sub->is_application() && sub->as_app()->function()->name() == smtlib::EQUALS) {
                p.is_eq = 1;
            }
        }
    }
    // Count constant leaves (bounded walk) to prefer variable-vs-variable predicates.
    std::vector<const Term*> stk{cur};
    std::unordered_set<const Term*> vis;
    uint32_t consts = 0;
    while (!stk.empty() && vis.size() < 32) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_constant()) {
            ++consts;
        } else if (t->is_application()) {
            for (Term* ch : t->as_app()->parameters()) stk.push_back(ch);
        }
    }
    p.num_consts = static_cast<uint8_t>(std::min<uint32_t>(consts, 255u));
    return p;
}

} // namespace

// =========================================================================
// ExampleBitSet
// =========================================================================

ExampleBitSet::ExampleBitSet(size_t num_bits, bool init_all_ones)
    : nbits_(num_bits), words_((num_bits + 63) / 64, init_all_ones ? ~uint64_t{0} : uint64_t{0}) {
    if (init_all_ones) mask_tail();
}

void ExampleBitSet::mask_tail() noexcept {
    if (words_.empty()) return;
    size_t rem = nbits_ & 63u;
    if (rem != 0) {
        words_.back() &= (uint64_t{1} << rem) - 1u;
    }
}

void ExampleBitSet::set(size_t idx) noexcept {
    if (idx < nbits_) {
        words_[idx >> 6] |= (uint64_t{1} << (idx & 63u));
    }
}

void ExampleBitSet::reset(size_t idx) noexcept {
    if (idx < nbits_) {
        words_[idx >> 6] &= ~(uint64_t{1} << (idx & 63u));
    }
}

bool ExampleBitSet::test(size_t idx) const noexcept {
    if (idx >= nbits_) return false;
    return ((words_[idx >> 6] >> (idx & 63u)) & 1u) != 0;
}

void ExampleBitSet::set_all() noexcept {
    std::fill(words_.begin(), words_.end(), ~uint64_t{0});
    mask_tail();
}

void ExampleBitSet::clear_all() noexcept {
    std::fill(words_.begin(), words_.end(), uint64_t{0});
}

size_t ExampleBitSet::count() const noexcept {
    size_t c = 0;
    for (uint64_t w : words_) {
        c += static_cast<size_t>(std::popcount(w));
    }
    return c;
}

bool ExampleBitSet::any() const noexcept {
    for (uint64_t w : words_) {
        if (w != 0) return true;
    }
    return false;
}

bool ExampleBitSet::all() const noexcept {
    if (nbits_ == 0) return true;
    for (size_t i = 0; i + 1 < words_.size(); ++i) {
        if (words_[i] != ~uint64_t{0}) return false;
    }
    size_t rem = nbits_ & 63u;
    uint64_t full_last = (rem == 0) ? ~uint64_t{0} : ((uint64_t{1} << rem) - 1u);
    return words_.back() == full_last;
}

bool ExampleBitSet::is_subset_of(const ExampleBitSet& other) const noexcept {
    if (nbits_ != other.nbits_) return false;
    for (size_t i = 0; i < words_.size(); ++i) {
        if ((words_[i] & ~other.words_[i]) != 0) return false;
    }
    return true;
}

bool ExampleBitSet::intersects(const ExampleBitSet& other) const noexcept {
    const size_t n = std::min(words_.size(), other.words_.size());
    for (size_t i = 0; i < n; ++i) {
        if ((words_[i] & other.words_[i]) != 0) return true;
    }
    return false;
}

ExampleBitSet ExampleBitSet::bitwise_and(const ExampleBitSet& other) const {
    ExampleBitSet out(nbits_, false);
    const size_t n = std::min(words_.size(), other.words_.size());
    for (size_t i = 0; i < n; ++i) {
        out.words_[i] = words_[i] & other.words_[i];
    }
    return out;
}

ExampleBitSet ExampleBitSet::bitwise_or(const ExampleBitSet& other) const {
    ExampleBitSet out(nbits_, false);
    const size_t n = std::min(words_.size(), other.words_.size());
    for (size_t i = 0; i < n; ++i) {
        out.words_[i] = words_[i] | other.words_[i];
    }
    out.mask_tail();
    return out;
}

ExampleBitSet ExampleBitSet::bitwise_not() const {
    ExampleBitSet out(nbits_, false);
    for (size_t i = 0; i < words_.size(); ++i) {
        out.words_[i] = ~words_[i];
    }
    out.mask_tail();
    return out;
}

void ExampleBitSet::or_in_place(const ExampleBitSet& other) noexcept {
    const size_t n = std::min(words_.size(), other.words_.size());
    for (size_t i = 0; i < n; ++i) {
        words_[i] |= other.words_[i];
    }
    mask_tail();
}

size_t ExampleBitSet::first_set() const noexcept {
    for (size_t wi = 0; wi < words_.size(); ++wi) {
        if (words_[wi] != 0) {
            return (wi << 6) + static_cast<size_t>(std::countr_zero(words_[wi]));
        }
    }
    return nbits_;
}

size_t ExampleBitSet::next_set(size_t after) const noexcept {
    size_t idx = after + 1;
    if (idx >= nbits_) return nbits_;
    size_t wi = idx >> 6;
    uint64_t masked = words_[wi] & (~uint64_t{0} << (idx & 63u));
    if (masked != 0) {
        return (wi << 6) + static_cast<size_t>(std::countr_zero(masked));
    }
    for (++wi; wi < words_.size(); ++wi) {
        if (words_[wi] != 0) {
            return (wi << 6) + static_cast<size_t>(std::countr_zero(words_[wi]));
        }
    }
    return nbits_;
}

size_t ExampleBitSet::hash() const noexcept {
    size_t h = std::hash<size_t>{}(nbits_);
    for (uint64_t w : words_) {
        h ^= std::hash<uint64_t>{}(w) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    }
    return h;
}

// =========================================================================
// SubsumeTrie
// =========================================================================

SubsumeTrie::SubsumeTrie(size_t num_bits) {
    reset(num_bits);
}

void SubsumeTrie::reset(size_t num_bits) {
    nbits_ = num_bits;
    nodes_.clear();
    entries_.clear();
    Node root;
    root.union_mask = ExampleBitSet(num_bits, false);
    nodes_.push_back(std::move(root));
}

bool SubsumeTrie::is_subsumed_rec(int32_t node_idx, size_t bit_idx,
                                  const ExampleBitSet& mask) const noexcept {
    if (node_idx < 0) return false;
    const Node& nd = nodes_[static_cast<size_t>(node_idx)];
    if (!mask.is_subset_of(nd.union_mask)) return false;
    if (bit_idx == nbits_) {
        return nd.terminal;
    }
    if (mask.test(bit_idx)) {
        // Need a stored mask that ALSO has bit_idx == 1.
        return is_subsumed_rec(nd.child[1], bit_idx + 1, mask);
    }
    // Bit is 0 in `mask`: stored mask may have either 1 or 0 at bit_idx.
    if (nd.child[1] >= 0 && is_subsumed_rec(nd.child[1], bit_idx + 1, mask)) {
        return true;
    }
    return is_subsumed_rec(nd.child[0], bit_idx + 1, mask);
}

bool SubsumeTrie::is_subsumed(const ExampleBitSet& mask) const noexcept {
    if (entries_.empty() || mask.num_bits() != nbits_) return false;
    return is_subsumed_rec(0, 0, mask);
}

bool SubsumeTrie::insert_if_not_subsumed(const ExampleBitSet& mask, Term* term,
                                         uint32_t term_size) {
    if (!term || mask.num_bits() != nbits_) return false;
    if (is_subsumed(mask)) return false;

    int32_t cur = 0;
    nodes_[0].union_mask.or_in_place(mask);
    for (size_t bit = 0; bit < nbits_; ++bit) {
        int b = mask.test(bit) ? 1 : 0;
        if (nodes_[static_cast<size_t>(cur)].child[b] < 0) {
            int32_t next_idx = static_cast<int32_t>(nodes_.size());
            nodes_[static_cast<size_t>(cur)].child[b] = next_idx;
            Node nd;
            nd.union_mask = ExampleBitSet(nbits_, false);
            nodes_.push_back(std::move(nd));
        }
        cur = nodes_[static_cast<size_t>(cur)].child[b];
        nodes_[static_cast<size_t>(cur)].union_mask.or_in_place(mask);
    }
    nodes_[static_cast<size_t>(cur)].terminal = true;
    entries_.push_back(Entry{term, mask, term_size});
    return true;
}

Term* SubsumeTrie::find_covering_term(const ExampleBitSet& subset) const noexcept {
    for (const auto& e : entries_) {
        if (subset.is_subset_of(e.mask)) {
            return e.term;
        }
    }
    return nullptr;
}

// =========================================================================
// SygusUnifStrategy
// =========================================================================

SygusGrammar SygusUnifStrategy::make_subgrammar(const SygusGrammar& grammar, NtId root_nt) {
    SygusGrammar sub = grammar;
    sub.start_nt = root_nt;
    return sub;
}

SygusUnifStrategy SygusUnifStrategy::analyze(const SygusGrammar& grammar) {
    SygusUnifStrategy strat;
    if (grammar.empty() || grammar.start_nt >= grammar.num_nonterminals()) {
        return strat;
    }

    // Step 0: Follow unit-alias chains (e.g., `(Start String (ntString))`) so strategies
    // defined on the target nonterminal are recognized directly.
    NtId cur_start = grammar.start_nt;
    std::unordered_set<NtId> visited_start_nts;
    while (cur_start < grammar.num_nonterminals() && visited_start_nts.insert(cur_start).second) {
        const auto& rules = grammar.nt(cur_start).rules;
        if (rules.size() == 1 &&
            rules[0].kind == GrammarRule::Kind::TEMPLATE_TERM &&
            rules[0].arg_nts.size() == 1 &&
            rules[0].template_slots.size() == 1 &&
            rules[0].payload == rules[0].template_slots[0]) {
            cur_start = rules[0].arg_nts[0];
        } else {
            break;
        }
    }

    strat.start_nt = cur_start;
    strat.leaf_nt = cur_start;
    const Nonterminal& start = grammar.nt(strat.start_nt);
    Sort* start_sort = start.sort ? start.sort->real_sort() : nullptr;

    // 1. Detect STRAT_ITE on start_nt: both plain OP_APP `ite(B, T, E)` and TEMPLATE_TERM
    //    conditional combinators (e.g., `(ite (= slot0 #x1) slot1 slot2)` from `define-fun im/if0`).
    int best_ite_rank = 0; // 3 = both recursive, 2 = one-sided recursive, 1 = non-recursive
    for (size_t ri = 0; ri < start.rules.size(); ++ri) {
        const auto& r = start.rules[ri];
        NtId c_nt = kInvalidNt;
        NtId l_nt = kInvalidNt;
        NtId r_nt = kInvalidNt;
        bool is_tpl_ite = false;
        uint8_t c_pos = 0, t_pos = 1, e_pos = 2;
        Term* cond_body = nullptr;
        TermVariable* cond_slot = nullptr;
        bool has_eq_const = false;
        ConcreteValue eq_const_val;

        if (r.kind == GrammarRule::Kind::OP_APP) {
            if (r.effective_op_name() != smtlib::ITE || r.arg_nts.size() != 3) continue;
            c_nt = r.arg_nts[0];
            l_nt = r.arg_nts[1];
            r_nt = r.arg_nts[2];
        } else if (r.kind == GrammarRule::Kind::TEMPLATE_TERM && r.payload &&
                   r.arg_nts.size() == 3 && r.template_slots.size() == 3) {
            Term* p = strip_annotations(r.payload);
            if (!p || !p->is_application()) continue;
            auto* app = p->as_app();
            if (app->function()->name() != smtlib::ITE || app->num_params() != 3) continue;
            Term* p_cond = strip_annotations(app->param(0));
            Term* p_then = strip_annotations(app->param(1));
            Term* p_else = strip_annotations(app->param(2));
            if (!p_cond || !p_then || !p_else || !p_then->is_variable() || !p_else->is_variable()) {
                continue;
            }
            int ti = -1, fi = -1;
            for (int k = 0; k < 3; ++k) {
                if (r.template_slots[static_cast<size_t>(k)] == p_then->as_var()) ti = k;
                if (r.template_slots[static_cast<size_t>(k)] == p_else->as_var()) fi = k;
            }
            if (ti < 0 || fi < 0 || ti == fi) continue;
            int ci = 3 - ti - fi;
            TermVariable* cslot = r.template_slots[static_cast<size_t>(ci)];
            auto cfvs = p_cond->free_vars();
            if (cfvs.size() != 1 || cfvs[0] != cslot) continue;

            is_tpl_ite = true;
            c_pos = static_cast<uint8_t>(ci);
            t_pos = static_cast<uint8_t>(ti);
            e_pos = static_cast<uint8_t>(fi);
            c_nt = r.arg_nts[static_cast<size_t>(ci)];
            l_nt = r.arg_nts[static_cast<size_t>(ti)];
            r_nt = r.arg_nts[static_cast<size_t>(fi)];
            cond_body = p_cond;
            cond_slot = cslot;

            // Detect fast-path `(= slot_c CONST)` or `(= CONST slot_c)`.
            if (p_cond->is_application() &&
                p_cond->as_app()->function()->name() == smtlib::EQUALS &&
                p_cond->as_app()->num_params() == 2) {
                Term* a0 = strip_annotations(p_cond->as_app()->param(0));
                Term* a1 = strip_annotations(p_cond->as_app()->param(1));
                Term* cst = nullptr;
                if (a0 == cslot && a1 && a1->free_vars().empty()) cst = a1;
                else if (a1 == cslot && a0 && a0->free_vars().empty()) cst = a0;
                if (cst) {
                    ConcreteValue cv = SygusEvaluator::from_term_static(cst);
                    if (cv.is_valid()) {
                        has_eq_const = true;
                        eq_const_val = std::move(cv);
                    }
                }
            }
        } else {
            continue;
        }

        bool l_rec = (l_nt == strat.start_nt);
        bool r_rec = (r_nt == strat.start_nt);

        int rank = 0;
        if (l_rec && r_rec) {
            rank = 3;
        } else if (l_rec || r_rec) {
            rank = 2;
        } else if (l_nt == r_nt) {
            rank = 1;
        }
        // Prefer plain OP_APP ite over template ite at equal rank.
        int score = rank * 2 + (is_tpl_ite ? 0 : 1);
        if (score > best_ite_rank) {
            best_ite_rank = score;
            strat.has_ite = true;
            strat.ite_node = StrategyNode{
                StrategyKind::STRAT_ITE,
                strat.start_nt,
                c_nt,
                l_nt,
                r_nt,
                ri,
                l_rec,
                r_rec,
                is_tpl_ite,
                c_pos,
                t_pos,
                e_pos,
                cond_body,
                cond_slot,
                has_eq_const,
                std::move(eq_const_val),
            };
        }
    }

    // Determine leaf_nt when ITE is one-sided or non-recursive and start_nt has no base rules.
    if (strat.has_ite) {
        bool start_has_non_ite = false;
        for (size_t ri = 0; ri < start.rules.size(); ++ri) {
            if (ri == strat.ite_node.rule_idx) continue;
            const auto& r = start.rules[ri];
            if (!(r.kind == GrammarRule::Kind::OP_APP && r.effective_op_name() == smtlib::ITE)) {
                start_has_non_ite = true;
                break;
            }
        }
        if (!strat.ite_node.left_recursive && strat.ite_node.right_recursive) {
            strat.leaf_nt = strat.ite_node.left_nt;
        } else if (strat.ite_node.left_recursive && !strat.ite_node.right_recursive) {
            strat.leaf_nt = strat.ite_node.right_nt;
        } else if (!strat.ite_node.left_recursive && !strat.ite_node.right_recursive &&
                   !start_has_non_ite) {
            strat.leaf_nt = strat.ite_node.left_nt;
        }
    }

    auto make_basic_node = [](StrategyKind kind, NtId root, NtId cond, NtId left, NtId right,
                              size_t ridx, bool lrec, bool rrec) {
        StrategyNode n;
        n.kind = kind;
        n.root_nt = root;
        n.cond_nt = cond;
        n.left_nt = left;
        n.right_nt = right;
        n.rule_idx = ridx;
        n.left_recursive = lrec;
        n.right_recursive = rrec;
        return n;
    };

    // 2. Detect String STRAT_CONCAT_PREFIX / STRAT_CONCAT_SUFFIX.
    if (start_sort && start_sort->is_string_sort()) {
        for (size_t ri = 0; ri < start.rules.size(); ++ri) {
            const auto& r = start.rules[ri];
            if (r.kind != GrammarRule::Kind::OP_APP) continue;
            if (r.effective_op_name() != smtlib::STR_CONCAT || r.arg_nts.size() != 2) continue;

            NtId a0 = r.arg_nts[0];
            NtId a1 = r.arg_nts[1];
            if (a0 == strat.start_nt && a1 == strat.start_nt) {
                strat.has_concat_prefix = true;
                strat.has_concat_suffix = true;
                strat.concat_prefix_node = make_basic_node(
                    StrategyKind::STRAT_CONCAT_PREFIX, strat.start_nt, kInvalidNt, a0, a1, ri, true, true);
                strat.concat_suffix_node = make_basic_node(
                    StrategyKind::STRAT_CONCAT_SUFFIX, strat.start_nt, kInvalidNt, a0, a1, ri, true, true);
                break;
            }
            if (a1 == strat.start_nt && !strat.has_concat_prefix) {
                strat.has_concat_prefix = true;
                strat.concat_prefix_node = make_basic_node(
                    StrategyKind::STRAT_CONCAT_PREFIX, strat.start_nt, kInvalidNt, a0, a1, ri, false, true);
            }
            if (a0 == strat.start_nt && !strat.has_concat_suffix) {
                strat.has_concat_suffix = true;
                strat.concat_suffix_node = make_basic_node(
                    StrategyKind::STRAT_CONCAT_SUFFIX, strat.start_nt, kInvalidNt, a0, a1, ri, true, false);
            }
        }
    }

    // 3. Detect BitVec STRAT_BV_BITWISE / BVADD rules.
    if (start_sort && start_sort->is_bitvec_sort()) {
        for (size_t ri = 0; ri < start.rules.size(); ++ri) {
            const auto& r = start.rules[ri];
            if (r.kind != GrammarRule::Kind::OP_APP) continue;
            std::string_view op = r.effective_op_name();
            if (r.arg_nts.size() == 2 && r.arg_nts[0] == strat.start_nt &&
                r.arg_nts[1] == strat.start_nt) {
                if (op == smtlib::BVOR) strat.has_bv_or = true;
                else if (op == smtlib::BVAND) strat.has_bv_and = true;
                else if (op == smtlib::BVXOR) strat.has_bv_xor = true;
                else if (op == smtlib::BVADD) strat.has_bv_add = true;
            } else if (r.arg_nts.size() == 1 && r.arg_nts[0] == strat.start_nt) {
                if (op == smtlib::BVNOT) strat.has_bv_not = true;
            }
        }
    }

    // 4. Populate top-level exclusions for the base leaf enumerator and build strategy node list.
    if (strat.has_ite) {
        strat.nodes.push_back(strat.ite_node);
        if (strat.leaf_nt == strat.start_nt) {
            if (strat.ite_node.is_template_ite) {
                strat.leaf_excluded_top_rules.push_back(strat.ite_node.rule_idx);
            } else {
                strat.leaf_excluded_top_ops.insert(smtlib::ITE);
            }
        }
    }
    if (strat.has_concat_prefix) {
        strat.nodes.push_back(strat.concat_prefix_node);
        if (strat.leaf_nt == strat.start_nt) {
            strat.leaf_excluded_top_ops.insert(smtlib::STR_CONCAT);
        }
    }
    if (strat.has_concat_suffix &&
        (!strat.has_concat_prefix ||
         strat.concat_suffix_node.rule_idx != strat.concat_prefix_node.rule_idx)) {
        strat.nodes.push_back(strat.concat_suffix_node);
        if (strat.leaf_nt == strat.start_nt) {
            strat.leaf_excluded_top_ops.insert(smtlib::STR_CONCAT);
        }
    }
    if (strat.has_bv_bitwise()) {
        strat.nodes.push_back(make_basic_node(
            StrategyKind::STRAT_BV_BITWISE, strat.start_nt, kInvalidNt, strat.start_nt,
            strat.start_nt, 0, true, true));
    }
    strat.nodes.push_back(make_basic_node(
        StrategyKind::STRAT_ID, strat.leaf_nt, kInvalidNt, kInvalidNt, kInvalidNt, 0, false, false));

    return strat;
}

// =========================================================================
// PointSeparator (Shannon Entropy / Information Gain ITE Decision Trees)
// =========================================================================

PointSeparator::PointSeparator(Theory& th,
                               const SubsumeTrie& leaves,
                               std::span<const CondEntry> conds,
                               bool left_recursive_ite,
                               bool right_recursive_ite,
                               uint32_t max_depth,
                               LeafFallbackFn leaf_fallback,
                               IteBuilderFn ite_builder)
    : th_(th),
      leaves_(leaves),
      conds_(conds),
      left_recursive_ite_(left_recursive_ite),
      right_recursive_ite_(right_recursive_ite),
      max_depth_(max_depth),
      leaf_fallback_(std::move(leaf_fallback)),
      ite_builder_(std::move(ite_builder)),
      fallback_singleton_cache_(leaves.num_bits(), -1) {}

bool PointSeparator::can_cover_point(size_t pt_idx) const {
    for (const auto& e : leaves_.entries()) {
        if (e.mask.test(pt_idx)) return true;
    }
    if (!leaf_fallback_) return false;
    if (pt_idx < fallback_singleton_cache_.size() && fallback_singleton_cache_[pt_idx] >= 0) {
        return fallback_singleton_cache_[pt_idx] == 1;
    }
    ExampleBitSet single(leaves_.num_bits(), false);
    single.set(pt_idx);
    bool ok = (leaf_fallback_(single) != nullptr);
    if (pt_idx < fallback_singleton_cache_.size()) {
        fallback_singleton_cache_[pt_idx] = ok ? 1 : 0;
    }
    return ok;
}

double PointSeparator::subset_entropy(const ExampleBitSet& subset) const {
    const size_t n = subset.count();
    if (n <= 1) return 0.0;

    // If a single leaf covers the entire subset, entropy is 0.
    if (leaves_.find_covering_term(subset) != nullptr) {
        return 0.0;
    }

    const size_t nbits = subset.num_bits();
    const auto& entries = leaves_.entries();

    // Compute per-point cover multiplicity across available leaves.
    std::vector<uint32_t> cov_count(nbits, 0);
    for (const auto& e : entries) {
        ExampleBitSet inter = subset.bitwise_and(e.mask);
        for (size_t p = inter.first_set(); p < nbits; p = inter.next_set(p)) {
            ++cov_count[p];
        }
    }

    // Accumulate fractional probability mass per leaf label + singleton fallback labels.
    double entropy = 0.0;
    const double inv_n = 1.0 / static_cast<double>(n);

    for (const auto& e : entries) {
        ExampleBitSet inter = subset.bitwise_and(e.mask);
        if (inter.none()) continue;
        double w = 0.0;
        for (size_t p = inter.first_set(); p < nbits; p = inter.next_set(p)) {
            if (cov_count[p] > 0) {
                w += 1.0 / static_cast<double>(cov_count[p]);
            }
        }
        double prob = w * inv_n;
        if (prob > 1e-15) {
            entropy -= prob * std::log2(prob);
        }
    }

    // Any point covered only via leaf_fallback contributes singleton probability 1/n.
    size_t fallback_only = 0;
    for (size_t p = subset.first_set(); p < nbits; p = subset.next_set(p)) {
        if (cov_count[p] == 0) ++fallback_only;
    }
    if (fallback_only > 0) {
        double p_single = inv_n;
        entropy -= static_cast<double>(fallback_only) * p_single * std::log2(p_single);
    }
    return entropy;
}

Term* PointSeparator::build(const ExampleBitSet& active) const {
    if (active.none()) {
        if (!leaves_.empty()) return leaves_.entries().front().term;
        return nullptr;
    }
    // Fast coverability pre-check: every active point must be coverable by a leaf or fallback.
    for (size_t p = active.first_set(); p < active.num_bits(); p = active.next_set(p)) {
        if (!can_cover_point(p)) return nullptr;
    }
    return build_rec(active, 0);
}

Term* PointSeparator::build_rec(const ExampleBitSet& subset, uint32_t depth) const {
    // 1. Direct single-leaf coverage.
    if (Term* direct = leaves_.find_covering_term(subset)) {
        return direct;
    }
    // 2. Fallback compound leaf (e.g., string concat or BV bitwise cover) for this subset.
    if (leaf_fallback_) {
        if (Term* fb = leaf_fallback_(subset)) {
            return fb;
        }
    }
    if (depth >= max_depth_ || conds_.empty()) {
        return nullptr;
    }
    const size_t n = subset.count();
    if (n <= 1) return nullptr;

    // 3. Choose splitting predicate maximizing Shannon information gain
    //    IG(subset, c) = H(subset) - (|S_t|/|subset| * H(S_t) + |S_f|/|subset| * H(S_f))
    //    Equivalently, minimize weighted conditional entropy H(subset | c).
    size_t best_ci = conds_.size();
    double best_cond_entropy = std::numeric_limits<double>::infinity();
    uint32_t best_cond_size = std::numeric_limits<uint32_t>::max();
    ExampleBitSet best_st;
    ExampleBitSet best_sf;

    const double inv_n = 1.0 / static_cast<double>(n);

    for (size_t ci = 0; ci < conds_.size(); ++ci) {
        const auto& ce = conds_[ci];
        ExampleBitSet st = subset.bitwise_and(ce.true_mask);
        if (st.none() || st == subset) continue;
        ExampleBitSet sf = subset.bitwise_and(ce.true_mask.bitwise_not());
        if (sf.none()) continue;

        // Enforce grammar recursion constraints on one-sided ITE rules.
        if (!left_recursive_ite_ && leaves_.find_covering_term(st) == nullptr &&
            !(leaf_fallback_ && leaf_fallback_(st) != nullptr)) {
            continue;
        }
        if (!right_recursive_ite_ && leaves_.find_covering_term(sf) == nullptr &&
            !(leaf_fallback_ && leaf_fallback_(sf) != nullptr)) {
            continue;
        }

        double h_t = subset_entropy(st);
        double h_f = subset_entropy(sf);
        double cond_h = (static_cast<double>(st.count()) * h_t +
                         static_cast<double>(sf.count()) * h_f) * inv_n;

        const bool strictly_better = (cond_h + 1e-9 < best_cond_entropy);
        const bool tie_smaller = (std::abs(cond_h - best_cond_entropy) <= 1e-9 &&
                                  ce.term_size < best_cond_size);
        if (strictly_better || tie_smaller) {
            best_cond_entropy = cond_h;
            best_cond_size = ce.term_size;
            best_ci = ci;
            best_st = std::move(st);
            best_sf = std::move(sf);
        }
    }

    if (best_ci == conds_.size()) return nullptr;

    Term* br_t = left_recursive_ite_
                     ? build_rec(best_st, depth + 1)
                     : (leaves_.find_covering_term(best_st)
                            ? leaves_.find_covering_term(best_st)
                            : (leaf_fallback_ ? leaf_fallback_(best_st) : nullptr));
    if (!br_t) return nullptr;

    Term* br_f = right_recursive_ite_
                     ? build_rec(best_sf, depth + 1)
                     : (leaves_.find_covering_term(best_sf)
                            ? leaves_.find_covering_term(best_sf)
                            : (leaf_fallback_ ? leaf_fallback_(best_sf) : nullptr));
    if (!br_f) return nullptr;

    if (br_t == br_f) return br_t;
    return ite_builder_ ? ite_builder_(conds_[best_ci].cond, br_t, br_f)
                        : th_.mk_ite(conds_[best_ci].cond, br_t, br_f);
}

// =========================================================================
// SygusUnifIo (PBE Divide-and-Conquer Unification)
// =========================================================================

SygusUnifIo::SygusUnifIo(Theory& th,
                         const SynthFunDecl& sf,
                         std::vector<IoExample> examples,
                         UnifOptions opts,
                         const TimeoutHandler* timeout)
    : th_(th),
      sf_(sf),
      examples_(std::move(examples)),
      opts_(std::move(opts)),
      timeout_(timeout),
      strategy_(SygusUnifStrategy::analyze(sf_.grammar)),
      rewriter_(th_, opts_.rewrite_level),
      evaluator_(th_),
      sample_table_(sf_.params),
      leaf_subsume_(examples_.size()),
      covered_pts_mask_(examples_.size(), false) {
    for (const auto& ex : examples_) {
        sample_table_.add_point(ex.inputs);
    }

    // Extract String target outputs when String concat strategy is available.
    if (strategy_.has_concat()) {
        target_strings_.reserve(examples_.size());
        bool all_str = true;
        for (const auto& ex : examples_) {
            if (!ex.output.is_string()) { all_str = false; break; }
            target_strings_.push_back(ex.output.as_string());
        }
        if (!all_str) {
            target_strings_.clear();
            strategy_.has_concat_prefix = false;
            strategy_.has_concat_suffix = false;
        }
    }

    // Extract BitVec target outputs when BV bitwise strategy is available.
    if (strategy_.has_bv_bitwise()) {
        target_bvs_.reserve(examples_.size());
        bool all_bv = true;
        for (const auto& ex : examples_) {
            BigInt bv_val;
            uint32_t w = 0;
            if (!bv_value_to_bigint(ex.output, bv_val, w)) { all_bv = false; break; }
            if (bv_width_ == 0) bv_width_ = w;
            else if (bv_width_ != w) { all_bv = false; break; }
            target_bvs_.push_back(std::move(bv_val));
        }
        if (!all_bv || bv_width_ == 0) {
            target_bvs_.clear();
            bv_width_ = 0;
            strategy_.has_bv_or = false;
            strategy_.has_bv_and = false;
            strategy_.has_bv_xor = false;
            strategy_.has_bv_add = false;
        }
    }

    const bool preserve_syntax = sf_.has_user_grammar;

    // Helper: fast zero-allocation check for whether a term contains any variable.
    auto term_has_var = [](const Term* root) -> bool {
        if (!root) return false;
        std::array<const Term*, 64> small_stk{};
        size_t sp = 0;
        std::vector<const Term*> spill;
        auto push = [&](const Term* x) {
            if (!x) return;
            if (sp < small_stk.size()) small_stk[sp++] = x;
            else spill.push_back(x);
        };
        auto pop = [&]() -> const Term* {
            if (!spill.empty()) {
                const Term* x = spill.back();
                spill.pop_back();
                return x;
            }
            return small_stk[--sp];
        };
        push(root);
        while (sp > 0 || !spill.empty()) {
            const Term* t = pop();
            if (t->is_variable()) return true;
            if (t->is_application()) {
                const auto* app = t->as_app();
                for (Term* p : app->parameters()) push(p);
            } else if (t->is_annotated()) {
                push(t->as_annot()->subterm());
            } else if (t->is_let()) {
                const auto* lt = t->as_let();
                for (Term* v : lt->values()) push(v);
                push(lt->subterm());
            }
        }
        return false;
    };

    // Helper: strip recursive ITE rules across all nonterminals (and optionally recursive str.++
    // rules on String nonterminals) from sub-grammars used for leaf/condition enumeration while
    // preserving well-foundedness.
    auto strip_recursive_rules = [&](SygusGrammar& sub, bool strip_concat) -> bool {
        bool stripped_start_ite = false;
        // 1. Strip template ITE rule on strategy_.start_nt if present.
        if (strategy_.has_ite && strategy_.ite_node.is_template_ite &&
            strategy_.ite_node.left_recursive && strategy_.ite_node.right_recursive) {
            const NtId snt = strategy_.start_nt;
            if (snt < sub.num_nonterminals()) {
                const auto& rules = sub.nt(snt).rules;
                if (strategy_.ite_node.rule_idx < rules.size() && rules.size() > 1) {
                    SygusGrammar trial = sub;
                    auto& trules = trial.nt(snt).rules;
                    trules.erase(trules.begin() + static_cast<ptrdiff_t>(strategy_.ite_node.rule_idx));
                    if (trial.is_well_founded()) {
                        sub = std::move(trial);
                        stripped_start_ite = true;
                    }
                }
            }
        }

        // 2. Strip recursive plain `(ite _ X X)` across every NT (and `(str.++ X X)` when requested).
        for (NtId nid = 0; nid < static_cast<NtId>(sub.num_nonterminals()); ++nid) {
            const auto& nt_def = sub.nt(nid);
            const bool is_str_nt = nt_def.sort && nt_def.sort->is_string_sort();
            for (size_t ri = nt_def.rules.size(); ri > 0; --ri) {
                const size_t idx = ri - 1;
                const auto& r = sub.nt(nid).rules[idx];
                if (r.kind != GrammarRule::Kind::OP_APP) continue;
                std::string_view op = r.effective_op_name();
                bool remove_ite = (op == smtlib::ITE && r.arg_nts.size() == 3 &&
                                   r.arg_nts[1] == nid && r.arg_nts[2] == nid);
                bool remove_concat = strip_concat && is_str_nt &&
                                     (op == smtlib::STR_CONCAT && r.arg_nts.size() == 2 &&
                                      r.arg_nts[0] == nid && r.arg_nts[1] == nid);
                if (!remove_ite && !remove_concat) continue;
                if (sub.nt(nid).rules.size() <= 1) continue;
                SygusGrammar trial = sub;
                auto& trules = trial.nt(nid).rules;
                trules.erase(trules.begin() + static_cast<ptrdiff_t>(idx));
                if (trial.is_well_founded()) {
                    sub = std::move(trial);
                    if (remove_ite && nid == strategy_.start_nt) {
                        stripped_start_ite = true;
                    }
                }
            }
        }
        return stripped_start_ite;
    };

    // Build leaf enumerator (excluding top-level ITE / str.++ when handled by strategy tree).
    {
        SygusGrammar leaf_g = (strategy_.leaf_nt != kInvalidNt &&
                               strategy_.leaf_nt != sf_.grammar.start_nt)
                                  ? SygusUnifStrategy::make_subgrammar(sf_.grammar, strategy_.leaf_nt)
                                  : sf_.grammar;
        const bool stripped_ite = strip_recursive_rules(leaf_g, opts_.strip_inner_concat);

        EnumOptions lopts;
        lopts.enum_any_const_holes = false; // Concrete leaves for arena-free PBE evaluation
        lopts.max_size = (opts_.max_leaf_size > 0) ? opts_.max_leaf_size : 12u;
        // Only pass excluded_top_ops for ops still present on leaf_g.start_nt so we avoid
        // unnecessary separate top_master overhead when recursive rules were already stripped.
        if (!strategy_.leaf_excluded_top_ops.empty() && leaf_g.start_nt < leaf_g.num_nonterminals()) {
            for (const auto& r : leaf_g.nt(leaf_g.start_nt).rules) {
                if (r.kind == GrammarRule::Kind::OP_APP) {
                    std::string op(r.effective_op_name());
                    if (strategy_.leaf_excluded_top_ops.count(op)) {
                        lopts.excluded_top_ops.insert(std::move(op));
                    }
                }
            }
        }
        if (!stripped_ite) {
            lopts.excluded_top_rules = strategy_.leaf_excluded_top_rules;
        }
        if (!preserve_syntax && opts_.rewrite_level != RewriteLevel::NONE) {
            lopts.rewriter = [this](Term* t) { return rewriter_.rewrite(t); };
        }
        const uint32_t num_nts = static_cast<uint32_t>(leaf_g.num_nonterminals());
        const bool has_top_excl_ops = !lopts.excluded_top_ops.empty();
        lopts.filter = [this, preserve_syntax, num_nts, has_top_excl_ops](NtId nt, Term* t) -> bool {
            if (is_timed_out()) return true; // Yield immediately so caller exits on deadline
            uint32_t bucket = nt;
            if (has_top_excl_ops && nt == strategy_.leaf_nt && t && t->is_application() &&
                strategy_.leaf_excluded_top_ops.count(std::string(t->as_app()->function()->name()))) {
                bucket = num_nts + nt;
            }
            // Arena-free observational equivalence over all I/O examples is exact for PBE
            // and orders of magnitude faster than rewriting every raw AST.
            if (!sample_table_.empty()) {
                return leaf_eval_cache_.insert_lazy(bucket, t, evaluator_, sample_table_, sf_.params).inserted;
            }
            if (preserve_syntax && opts_.rewrite_level != RewriteLevel::NONE) {
                Term* rw = rewriter_.rewrite(t);
                if (!leaf_rw_seen_[bucket].insert(rw).second) return false;
            }
            return true;
        };
        leaf_enum_ = std::make_unique<SygusEnumerator>(th_, leaf_g, std::move(lopts));
    }

    // Build condition enumerator if STRAT_ITE is present.
    // When cond_nt == leaf_nt (e.g., `(im Start Start Start)` in PBE-BV), harvest conditions
    // directly from `leaf_enum_` at zero extra enumeration cost!
    if (strategy_.has_ite && strategy_.ite_node.cond_nt != kInvalidNt) {
        if (strategy_.ite_node.cond_nt == strategy_.leaf_nt) {
            share_leaf_as_cond_ = true;
        } else {
            SygusGrammar cond_g = SygusUnifStrategy::make_subgrammar(sf_.grammar, strategy_.ite_node.cond_nt);
            strip_recursive_rules(cond_g, opts_.strip_inner_concat);
            const NtId cond_start_nt = cond_g.start_nt;
            EnumOptions copts;
            copts.enum_any_const_holes = false;
            copts.max_size = (opts_.max_cond_size > 0) ? opts_.max_cond_size : 9u;
            if (!preserve_syntax && opts_.rewrite_level != RewriteLevel::NONE) {
                copts.rewriter = [this](Term* t) { return rewriter_.rewrite(t); };
            }
            copts.filter = [this, preserve_syntax, cond_start_nt, term_has_var](NtId nt, Term* t) -> bool {
                if (is_timed_out()) return true;
                // A ground top-level condition evaluates identically on every I/O example
                // and can never split examples in PointSeparator.
                if (nt == cond_start_nt && !term_has_var(t)) return false;
                if (!sample_table_.empty()) {
                    return cond_eval_cache_.insert_lazy(nt, t, evaluator_, sample_table_, sf_.params).inserted;
                }
                if (preserve_syntax && opts_.rewrite_level != RewriteLevel::NONE) {
                    Term* rw = rewriter_.rewrite(t);
                    if (!cond_rw_seen_[nt].insert(rw).second) return false;
                }
                return true;
            };
            cond_enum_ = std::make_unique<SygusEnumerator>(th_, cond_g, std::move(copts));
        }
    }
}

Term* SygusUnifIo::make_ite_term(Term* cond_raw, Term* br_t, Term* br_f) {
    if (!strategy_.ite_node.is_template_ite) {
        return th_.mk_ite(cond_raw, br_t, br_f);
    }
    const auto& ite_rule = sf_.grammar.nt(strategy_.start_nt).rules[strategy_.ite_node.rule_idx];
    std::array<Term*, 3> args{};
    args[strategy_.ite_node.ite_cond_pos] = cond_raw;
    args[strategy_.ite_node.ite_then_pos] = br_t;
    args[strategy_.ite_node.ite_else_pos] = br_f;
    return SygusGrammar::instantiate_rule(th_, ite_rule, args);
}

void SygusUnifIo::record_cond_candidate(Term* cond_raw, uint32_t csize, const EvalSignature* pre_sig) {
    if (!cond_raw || !strategy_.has_ite) return;
    const size_t n_ex = examples_.size();
    const bool sym_ite = strategy_.ite_node.left_recursive && strategy_.ite_node.right_recursive;
    const size_t max_distinct_splits =
        (n_ex >= 2 && n_ex <= 16)
            ? (sym_ite ? ((size_t{1} << (n_ex - 1)) - 1u) : ((size_t{1} << n_ex) - 2u))
            : std::numeric_limits<size_t>::max();
    if (cond_entries_.size() >= max_distinct_splits) return;
    if (opts_.max_conds > 0 && stats_.conds_kept >= opts_.max_conds) return;

    ExampleBitSet mask(n_ex, false);
    bool all_valid = true;

    if (strategy_.ite_node.is_template_ite) {
        if (strategy_.ite_node.has_cond_eq_const && pre_sig && pre_sig->size() == n_ex) {
            for (size_t i = 0; i < n_ex; ++i) {
                if ((*pre_sig)[i] == strategy_.ite_node.ite_cond_eq_const) mask.set(i);
            }
        } else if (strategy_.ite_node.has_cond_eq_const) {
            for (size_t i = 0; i < n_ex; ++i) {
                ConcreteValue v = evaluator_.eval_point(cond_raw, sample_table_, i);
                if (!v.is_valid()) { all_valid = false; break; }
                if (v == strategy_.ite_node.ite_cond_eq_const) mask.set(i);
            }
        } else if (strategy_.ite_node.ite_cond_body && strategy_.ite_node.ite_cond_slot) {
            std::unordered_map<TermVariable*, Term*> subst;
            subst.emplace(strategy_.ite_node.ite_cond_slot, cond_raw);
            Term* cond_expr = substitute_term(th_, strategy_.ite_node.ite_cond_body, subst);
            for (size_t i = 0; i < n_ex; ++i) {
                ConcreteValue v = evaluator_.eval_point(cond_expr, sample_table_, i);
                if (!v.is_bool()) { all_valid = false; break; }
                if (v.as_bool()) mask.set(i);
            }
        } else {
            return;
        }
    } else if (pre_sig && pre_sig->size() == n_ex) {
        for (size_t i = 0; i < n_ex; ++i) {
            if (!(*pre_sig)[i].is_bool()) { all_valid = false; break; }
            if ((*pre_sig)[i].as_bool()) mask.set(i);
        }
    } else {
        for (size_t i = 0; i < n_ex; ++i) {
            ConcreteValue v = evaluator_.eval_point(cond_raw, sample_table_, i);
            if (!v.is_bool()) { all_valid = false; break; }
            if (v.as_bool()) mask.set(i);
        }
    }

    if (!all_valid || mask.none() || mask.all()) return;
    if (!seen_cond_masks_.insert(mask).second) return;
    if (sym_ite) {
        ExampleBitSet inv = mask.bitwise_not();
        if (seen_cond_masks_.count(inv)) return;
    }

    cond_entries_.push_back(PointSeparator::CondEntry{cond_raw, std::move(mask), csize});
    ++stats_.conds_kept;
    pool_dirty_ = true;
}

bool SygusUnifIo::is_timed_out() const {
    if (timeout_ && timeout_->is_termination_requested()) return true;
    if (deadline_ms_ > 0 && now_ms() >= deadline_ms_) return true;
    return false;
}

void SygusUnifIo::pump_leaves(uint32_t batch_budget) {
    if (!leaf_enum_ || leaf_enum_->is_exhausted()) return;
    const size_t n_ex = examples_.size();
    const bool pure_concat = strategy_.has_concat() && !strategy_.has_ite;

    for (uint32_t step = 0; step < batch_budget; ++step) {
        if (is_timed_out()) break;
        if (opts_.max_leaves > 0 && stats_.leaves_enumerated >= opts_.max_leaves) break;

        Term* cand = leaf_enum_->next();
        if (!cand) break;
        ++stats_.leaves_enumerated;
        uint32_t csize = leaf_enum_->current_size();

        EvalSignature sig;
        if (!evaluator_.eval_all(cand, sample_table_, sf_.params, sig) || sig.size() != n_ex) {
            continue;
        }

        // Exact-match mask against all I/O examples.
        ExampleBitSet sat_mask(n_ex, false);
        for (size_t i = 0; i < n_ex; ++i) {
            if (sig[i] == examples_[i].output) sat_mask.set(i);
        }

        // Record in SubsumeTrie if it satisfies at least one example.
        if (sat_mask.any()) {
            covered_pts_mask_.or_in_place(sat_mask);
            if (leaf_subsume_.insert_if_not_subsumed(sat_mask, cand, csize)) {
                ++stats_.leaves_kept;
                pool_dirty_ = true;
            } else {
                ++stats_.leaves_subsumed;
            }
            if (sat_mask.all()) {
                return; // Immediate single-leaf solution!
            }
        }

        // Zero-cost condition harvesting when cond_nt == leaf_nt (e.g., BV `im`/`if0`).
        if (share_leaf_as_cond_) {
            ++stats_.conds_enumerated;
            record_cond_candidate(cand, csize, &sig);
        }

        // String divide-and-conquer pool with negative-substring invariance pruning.
        if (strategy_.has_concat()) {
            bool all_str = true;
            bool all_substr = true;
            bool any_nonempty_substr = false;
            std::vector<strings::UString> svals;
            svals.reserve(n_ex);

            for (size_t i = 0; i < n_ex; ++i) {
                if (!sig[i].is_string()) { all_str = false; break; }
                const auto& sv = sig[i].as_string();
                bool is_sub = target_strings_[i].contains(sv);
                if (!is_sub) all_substr = false;
                if (is_sub && !sv.empty()) any_nonempty_substr = true;
                svals.push_back(sv);
            }

            if (all_str) {
                bool keep_str = pure_concat ? all_substr : (any_nonempty_substr || sat_mask.any());
                if (!keep_str) {
                    ++stats_.leaves_pruned_substr;
                } else if (seen_str_sigs_.insert(sig).second) {
                    str_leaves_.push_back(StrLeaf{cand, csize, std::move(svals)});
                    concat_subset_cache_.clear();
                    pool_dirty_ = true;
                }
            }
        }

        // Bit-vector divide-and-conquer pool.
        if (strategy_.has_bv_bitwise()) {
            bool all_bv = true;
            std::vector<BigInt> bvals;
            bvals.reserve(n_ex);
            for (size_t i = 0; i < n_ex; ++i) {
                BigInt bv;
                uint32_t w = 0;
                if (!bv_value_to_bigint(sig[i], bv, w) || w != bv_width_) {
                    all_bv = false;
                    break;
                }
                bvals.push_back(std::move(bv));
            }
            if (all_bv && seen_bv_sigs_.insert(sig).second) {
                bv_leaves_.push_back(BvLeaf{cand, csize, bv_width_, std::move(bvals)});
                bv_subset_cache_.clear();
                pool_dirty_ = true;
            }
        }
    }
}

void SygusUnifIo::pump_conds(uint32_t batch_budget) {
    if (share_leaf_as_cond_ || !cond_enum_ || cond_enum_->is_exhausted()) return;
    const size_t n_ex = examples_.size();
    const bool sym_ite = strategy_.ite_node.left_recursive && strategy_.ite_node.right_recursive;

    const size_t max_distinct_splits =
        (n_ex >= 2 && n_ex <= 16)
            ? (sym_ite ? ((size_t{1} << (n_ex - 1)) - 1u) : ((size_t{1} << n_ex) - 2u))
            : std::numeric_limits<size_t>::max();
    if (cond_entries_.size() >= max_distinct_splits) return;

    for (uint32_t step = 0; step < batch_budget; ++step) {
        if (is_timed_out()) break;
        if (cond_entries_.size() >= max_distinct_splits) break;
        if (opts_.max_conds > 0 && stats_.conds_enumerated >= opts_.max_conds) break;

        Term* cond = cond_enum_->next();
        if (!cond) break;
        ++stats_.conds_enumerated;
        record_cond_candidate(cond, cond_enum_->current_size(), nullptr);
    }
}

Term* SygusUnifIo::solve_ite_for_string_targets(
    const ExampleBitSet& subset,
    const std::vector<strings::UString>& rem_targets,
    uint32_t ite_depth,
    uint32_t concat_depth,
    uint32_t& node_budget) {
    if (!strategy_.has_ite || cond_entries_.empty() || subset.count() < 2 || node_budget == 0) {
        return nullptr;
    }
    const size_t n_ex = examples_.size();

    SubsumeTrie local_trie(n_ex);
    for (const auto& sl : str_leaves_) {
        ExampleBitSet mask(n_ex, false);
        for (size_t i = subset.first_set(); i < n_ex; i = subset.next_set(i)) {
            if (sl.vals[i] == rem_targets[i]) mask.set(i);
        }
        if (mask.any()) {
            local_trie.insert_if_not_subsumed(mask, sl.term, sl.size);
        }
    }

    PointSeparator::LeafFallbackFn sub_concat_fb;
    if (concat_depth + 1 < opts_.max_concat_depth) {
        sub_concat_fb = [this, &rem_targets, concat_depth, &node_budget](
                            const ExampleBitSet& sub) -> Term* {
            return solve_string_concat(sub, rem_targets, concat_depth + 1, node_budget);
        };
    }
    if (local_trie.empty() && !sub_concat_fb) return nullptr;

    PointSeparator sep(th_, local_trie, cond_entries_,
                       strategy_.ite_node.left_recursive,
                       strategy_.ite_node.right_recursive,
                       ite_depth,
                       std::move(sub_concat_fb),
                       [this](Term* c, Term* t, Term* e) { return make_ite_term(c, t, e); });
    return sep.build(subset);
}

Term* SygusUnifIo::solve_string_concat(const ExampleBitSet& subset,
                                       const std::vector<strings::UString>& rem_targets,
                                       uint32_t depth,
                                       uint32_t& node_budget) {
    if (is_timed_out() || str_leaves_.empty() || node_budget == 0) return nullptr;
    --node_budget;
    const size_t n_ex = examples_.size();

    // Base case: single string leaf matches every remaining target in `subset`.
    for (const auto& sl : str_leaves_) {
        bool all_match = true;
        for (size_t i = subset.first_set(); i < n_ex; i = subset.next_set(i)) {
            if (sl.vals[i] != rem_targets[i]) { all_match = false; break; }
        }
        if (all_match) return sl.term;
    }

    if (depth >= opts_.max_concat_depth) return nullptr;

    // Memoize failed states in this synthesis round.
    size_t state_key = hash_concat_state(subset, rem_targets);
    if (concat_failed_memo_.count(state_key)) return nullptr;

    // Optional mid-concatenation ITE split if remaining pieces split cleanly under conditions.
    if (depth > 0 && depth <= 3 && strategy_.has_ite && subset.count() >= 2) {
        if (Term* ite_tail = solve_ite_for_string_targets(subset, rem_targets, 3, depth, node_budget)) {
            return ite_tail;
        }
    }

    struct PieceCand {
        size_t idx;
        size_t consumed;
        uint32_t term_size;
    };

    // Prefix divide-and-conquer: find leaf `p` such that `p(x_i)` is a prefix of `rem[i]`
    // for every `i in subset` and consumes >= 1 codepoint overall.
    if (strategy_.has_concat_prefix) {
        std::vector<PieceCand> prefix_cands;
        for (size_t li = 0; li < str_leaves_.size(); ++li) {
            const auto& sl = str_leaves_[li];
            bool ok = true;
            size_t total_consumed = 0;
            for (size_t i = subset.first_set(); i < n_ex; i = subset.next_set(i)) {
                if (!rem_targets[i].starts_with(sl.vals[i])) { ok = false; break; }
                total_consumed += sl.vals[i].size();
            }
            if (ok && total_consumed > 0) {
                prefix_cands.push_back(PieceCand{li, total_consumed, sl.size});
            }
        }

        std::sort(prefix_cands.begin(), prefix_cands.end(), [](const PieceCand& a, const PieceCand& b) {
            if (a.consumed != b.consumed) return a.consumed > b.consumed;
            return a.term_size < b.term_size;
        });

        const size_t max_try = std::min<size_t>(prefix_cands.size(), 8);
        for (size_t k = 0; k < max_try && node_budget > 0; ++k) {
            const auto& sl = str_leaves_[prefix_cands[k].idx];
            std::vector<strings::UString> next_rem = rem_targets;
            for (size_t i = subset.first_set(); i < n_ex; i = subset.next_set(i)) {
                size_t len = sl.vals[i].size();
                next_rem[i] = rem_targets[i].substr(len, rem_targets[i].size() - len);
            }
            if (Term* tail = solve_string_concat(subset, next_rem, depth + 1, node_budget)) {
                return th_.term(smtlib::STR_CONCAT, std::array<Term*, 2>{sl.term, tail});
            }
        }
    }

    // Suffix divide-and-conquer: find leaf `s` such that `s(x_i)` is a suffix of `rem[i]`.
    if (strategy_.has_concat_suffix) {
        std::vector<PieceCand> suffix_cands;
        for (size_t li = 0; li < str_leaves_.size(); ++li) {
            const auto& sl = str_leaves_[li];
            bool ok = true;
            size_t total_consumed = 0;
            for (size_t i = subset.first_set(); i < n_ex; i = subset.next_set(i)) {
                if (!rem_targets[i].ends_with(sl.vals[i])) { ok = false; break; }
                total_consumed += sl.vals[i].size();
            }
            if (ok && total_consumed > 0) {
                suffix_cands.push_back(PieceCand{li, total_consumed, sl.size});
            }
        }

        std::sort(suffix_cands.begin(), suffix_cands.end(), [](const PieceCand& a, const PieceCand& b) {
            if (a.consumed != b.consumed) return a.consumed > b.consumed;
            return a.term_size < b.term_size;
        });

        const size_t max_try = std::min<size_t>(suffix_cands.size(), 8);
        for (size_t k = 0; k < max_try && node_budget > 0; ++k) {
            const auto& sl = str_leaves_[suffix_cands[k].idx];
            std::vector<strings::UString> next_rem = rem_targets;
            for (size_t i = subset.first_set(); i < n_ex; i = subset.next_set(i)) {
                size_t len = sl.vals[i].size();
                next_rem[i] = rem_targets[i].prefix(rem_targets[i].size() - len);
            }
            if (Term* head = solve_string_concat(subset, next_rem, depth + 1, node_budget)) {
                return th_.term(smtlib::STR_CONCAT, std::array<Term*, 2>{head, sl.term});
            }
        }
    }

    concat_failed_memo_.insert(state_key);
    return nullptr;
}

Term* SygusUnifIo::solve_string_concat_for_subset(const ExampleBitSet& subset) {
    if (!strategy_.has_concat() || str_leaves_.empty()) return nullptr;
    if (auto it = concat_subset_cache_.find(subset); it != concat_subset_cache_.end()) {
        return it->second;
    }
    ++stats_.concat_attempts;
    concat_failed_memo_.clear();
    uint32_t node_budget = 4096;
    Term* res = solve_string_concat(subset, target_strings_, 0, node_budget);
    concat_subset_cache_.emplace(subset, res);
    return res;
}

Term* SygusUnifIo::solve_bv_bitwise_for_subset(const ExampleBitSet& subset) {
    if (!strategy_.has_bv_bitwise() || bv_leaves_.empty() || bv_width_ == 0) return nullptr;
    if (auto it = bv_subset_cache_.find(subset); it != bv_subset_cache_.end()) {
        return it->second;
    }
    ++stats_.bv_attempts;

    const size_t n_ex = examples_.size();
    std::vector<size_t> active_pts;
    for (size_t i = subset.first_set(); i < n_ex; i = subset.next_set(i)) {
        active_pts.push_back(i);
    }
    if (active_pts.empty()) return nullptr;

    const BigInt all_ones = bv_all_ones_mask(bv_width_);
    const size_t max_pair_leaves = std::min<size_t>(bv_leaves_.size(), 384);

    // 1. Direct 2-term hash lookup for BVXOR and BVADD (effective AST depth 2x leaf pool!).
    if (strategy_.has_bv_xor || strategy_.has_bv_add) {
        std::unordered_map<EvalSignature, Term*, EvalSignatureHash> val_to_term;
        val_to_term.reserve(max_pair_leaves * 2 + 1);
        for (size_t li = 0; li < max_pair_leaves; ++li) {
            const auto& bl = bv_leaves_[li];
            EvalSignature k;
            k.reserve(active_pts.size());
            for (size_t p : active_pts) {
                k.push_back(ConcreteValue::from_bv(bl.vals[p], bv_width_));
            }
            val_to_term.emplace(std::move(k), bl.term);
        }
        if (strategy_.has_bv_xor) {
            for (size_t li = 0; li < max_pair_leaves; ++li) {
                const auto& bl = bv_leaves_[li];
                EvalSignature need;
                need.reserve(active_pts.size());
                for (size_t p : active_pts) {
                    need.push_back(ConcreteValue::from_bv(target_bvs_[p] ^ bl.vals[p], bv_width_));
                }
                if (auto it = val_to_term.find(need); it != val_to_term.end()) {
                    Term* res = th_.term(smtlib::BVXOR, std::array<Term*, 2>{bl.term, it->second});
                    bv_subset_cache_.emplace(subset, res);
                    return res;
                }
            }
        }
        if (strategy_.has_bv_add) {
            const BigInt modulus = BigInt(1) << bv_width_;
            for (size_t li = 0; li < max_pair_leaves; ++li) {
                const auto& bl = bv_leaves_[li];
                EvalSignature need;
                need.reserve(active_pts.size());
                for (size_t p : active_pts) {
                    BigInt diff = (target_bvs_[p] + modulus - bl.vals[p]) & all_ones;
                    need.push_back(ConcreteValue::from_bv(diff, bv_width_));
                }
                if (auto it = val_to_term.find(need); it != val_to_term.end()) {
                    Term* res = th_.term(smtlib::BVADD, std::array<Term*, 2>{bl.term, it->second});
                    bv_subset_cache_.emplace(subset, res);
                    return res;
                }
            }
        }
    }

    // 2. Greedy BVOR set-cover: keep leaves with `(v_p & ~target_p) == 0` for all active p,
    //    and greedily OR leaves until all 1-bits of `target_p` are covered.
    if (strategy_.has_bv_or) {
        std::vector<size_t> compat;
        for (size_t li = 0; li < bv_leaves_.size(); ++li) {
            const auto& bl = bv_leaves_[li];
            bool ok = true;
            for (size_t p : active_pts) {
                BigInt inv_t = all_ones ^ target_bvs_[p];
                if (!((bl.vals[p] & inv_t).is_zero())) { ok = false; break; }
            }
            if (ok) compat.push_back(li);
        }
        if (!compat.empty()) {
            std::vector<BigInt> rem(active_pts.size());
            for (size_t j = 0; j < active_pts.size(); ++j) rem[j] = target_bvs_[active_pts[j]];

            std::vector<Term*> chosen;
            for (uint32_t step = 0; step < 6; ++step) {
                bool done = true;
                for (const auto& r : rem) {
                    if (!r.is_zero()) { done = false; break; }
                }
                if (done) break;

                size_t best_li = bv_leaves_.size();
                size_t best_gain = 0;
                for (size_t li : compat) {
                    size_t gain = 0;
                    for (size_t j = 0; j < active_pts.size(); ++j) {
                        BigInt cov = bv_leaves_[li].vals[active_pts[j]] & rem[j];
                        if (!cov.is_zero()) {
                            gain += (bv_width_ <= 64)
                                        ? static_cast<size_t>(std::popcount(cov.to_u64()))
                                        : 1u;
                        }
                    }
                    if (gain > best_gain) {
                        best_gain = gain;
                        best_li = li;
                    }
                }
                if (best_li == bv_leaves_.size()) break;
                chosen.push_back(bv_leaves_[best_li].term);
                for (size_t j = 0; j < active_pts.size(); ++j) {
                    rem[j] = rem[j] & (all_ones ^ bv_leaves_[best_li].vals[active_pts[j]]);
                }
            }
            bool all_zero = true;
            for (const auto& r : rem) {
                if (!r.is_zero()) { all_zero = false; break; }
            }
            if (all_zero && !chosen.empty()) {
                Term* acc = chosen[0];
                for (size_t k = 1; k < chosen.size(); ++k) {
                    acc = th_.term(smtlib::BVOR, std::array<Term*, 2>{acc, chosen[k]});
                }
                bv_subset_cache_.emplace(subset, acc);
                return acc;
            }
        }
    }

    // 3. Greedy BVAND set-cover: keep leaves with `(~v_p & target_p) == 0` (i.e., target_p ⊆ v_p)
    //    for all active p, and greedily AND leaves until all 0-bits of `target_p` are cleared.
    if (strategy_.has_bv_and) {
        std::vector<size_t> compat;
        for (size_t li = 0; li < bv_leaves_.size(); ++li) {
            const auto& bl = bv_leaves_[li];
            bool ok = true;
            for (size_t p : active_pts) {
                BigInt inv_v = all_ones ^ bl.vals[p];
                if (!((inv_v & target_bvs_[p]).is_zero())) { ok = false; break; }
            }
            if (ok) compat.push_back(li);
        }
        if (!compat.empty()) {
            std::vector<BigInt> rem_zeros(active_pts.size());
            for (size_t j = 0; j < active_pts.size(); ++j) {
                rem_zeros[j] = all_ones ^ target_bvs_[active_pts[j]];
            }

            std::vector<Term*> chosen;
            for (uint32_t step = 0; step < 6; ++step) {
                bool done = true;
                for (const auto& r : rem_zeros) {
                    if (!r.is_zero()) { done = false; break; }
                }
                if (done) break;

                size_t best_li = bv_leaves_.size();
                size_t best_gain = 0;
                for (size_t li : compat) {
                    size_t gain = 0;
                    for (size_t j = 0; j < active_pts.size(); ++j) {
                        BigInt cleared = (all_ones ^ bv_leaves_[li].vals[active_pts[j]]) & rem_zeros[j];
                        if (!cleared.is_zero()) {
                            gain += (bv_width_ <= 64)
                                        ? static_cast<size_t>(std::popcount(cleared.to_u64()))
                                        : 1u;
                        }
                    }
                    if (gain > best_gain) {
                        best_gain = gain;
                        best_li = li;
                    }
                }
                if (best_li == bv_leaves_.size()) break;
                chosen.push_back(bv_leaves_[best_li].term);
                for (size_t j = 0; j < active_pts.size(); ++j) {
                    rem_zeros[j] = rem_zeros[j] & bv_leaves_[best_li].vals[active_pts[j]];
                }
            }
            bool all_zero = true;
            for (const auto& r : rem_zeros) {
                if (!r.is_zero()) { all_zero = false; break; }
            }
            if (all_zero && !chosen.empty()) {
                Term* acc = chosen[0];
                for (size_t k = 1; k < chosen.size(); ++k) {
                    acc = th_.term(smtlib::BVAND, std::array<Term*, 2>{acc, chosen[k]});
                }
                bv_subset_cache_.emplace(subset, acc);
                return acc;
            }
        }
    }

    bv_subset_cache_.emplace(subset, nullptr);
    return nullptr;
}

Term* SygusUnifIo::try_synthesize_from_pools(bool allow_expensive_fallback) {
    ExampleBitSet all_ex(examples_.size(), true);

    // 1. Direct single-leaf match.
    if (Term* direct = leaf_subsume_.find_covering_term(all_ex)) {
        return direct;
    }

    // 2. Pure String concat or BV bitwise cover over all examples.
    if (strategy_.has_concat()) {
        if (Term* c = solve_string_concat_for_subset(all_ex)) return c;
    }
    if (strategy_.has_bv_bitwise() && allow_expensive_fallback) {
        if (Term* b = solve_bv_bitwise_for_subset(all_ex)) return b;
    }

    // 3. Shannon information-gain ITE decision tree (with concat / BV bitwise leaf fallbacks).
    if (strategy_.has_ite && !cond_entries_.empty()) {
        auto mk_ite = [this](Term* c, Term* t, Term* e) { return make_ite_term(c, t, e); };

        // Fast path: pure-leaf ITE decision tree whenever every example is covered by a leaf.
        if (covered_pts_mask_.all()) {
            ++stats_.tree_attempts;
            PointSeparator sep(th_, leaf_subsume_, cond_entries_,
                               strategy_.ite_node.left_recursive,
                               strategy_.ite_node.right_recursive,
                               opts_.max_ite_depth,
                               nullptr,
                               mk_ite);
            if (Term* tree = sep.build(all_ex)) {
                return tree;
            }
        }

        // Fallback path: ITE decision tree with String concat or BV bitwise branch synthesis.
        if (allow_expensive_fallback && (strategy_.has_concat() || strategy_.has_bv_bitwise())) {
            ++stats_.tree_attempts;
            PointSeparator::LeafFallbackFn fallback;
            if (strategy_.has_concat()) {
                fallback = [this](const ExampleBitSet& sub) -> Term* {
                    return solve_string_concat_for_subset(sub);
                };
            } else if (strategy_.has_bv_bitwise()) {
                fallback = [this](const ExampleBitSet& sub) -> Term* {
                    return solve_bv_bitwise_for_subset(sub);
                };
            }

            PointSeparator sep(th_, leaf_subsume_, cond_entries_,
                               strategy_.ite_node.left_recursive,
                               strategy_.ite_node.right_recursive,
                               opts_.max_ite_depth,
                               std::move(fallback),
                               mk_ite);
            if (Term* tree = sep.build(all_ex)) {
                return tree;
            }
        }
    }

    return nullptr;
}

Term* SygusUnifIo::synthesize() {
    if (examples_.empty()) {
        return leaf_enum_ ? leaf_enum_->next() : nullptr;
    }

    deadline_ms_ = (opts_.time_budget_ms > 0) ? (now_ms() + opts_.time_budget_ms) : 0;

    for (uint32_t round = 0; round < opts_.max_rounds; ++round) {
        if (is_timed_out()) break;

        uint64_t prev_leaves = stats_.leaves_enumerated;
        uint64_t prev_conds = stats_.conds_enumerated;
        pool_dirty_ = false;

        // Interleave leaf and condition enumeration with gradually growing batch sizes.
        uint32_t leaf_batch = (round < 4) ? 32u : (round < 16 ? 96u : (round < 48 ? 192u : 384u));
        uint32_t cond_batch = (round < 4) ? 24u : 64u;

        pump_leaves(leaf_batch);
        if (Term* direct = leaf_subsume_.find_covering_term(ExampleBitSet(examples_.size(), true))) {
            return direct;
        }
        if (strategy_.has_ite && !share_leaf_as_cond_) {
            pump_conds(cond_batch);
        }

        const bool allow_expensive =
            strategy_.has_concat() || (round < 4) || ((round % 2) == 0);
        if (pool_dirty_) {
            if (Term* sol = try_synthesize_from_pools(allow_expensive)) {
                // Double-check solution against all I/O examples arena-free.
                bool all_ok = true;
                for (size_t i = 0; i < examples_.size(); ++i) {
                    ConcreteValue v = evaluator_.eval_point(sol, sample_table_, i);
                    if (v != examples_[i].output) { all_ok = false; break; }
                }
                if (all_ok && (!sf_.has_user_grammar ||
                               SygusSolver::term_matches_grammar(th_, sf_.grammar, sol))) {
                    return sol;
                }
            }
        }

        bool leaf_done = !leaf_enum_ || leaf_enum_->is_exhausted() ||
                         (opts_.max_leaves > 0 && stats_.leaves_enumerated >= opts_.max_leaves);
        bool cond_done = share_leaf_as_cond_ || !cond_enum_ || cond_enum_->is_exhausted() ||
                         (opts_.max_conds > 0 && stats_.conds_enumerated >= opts_.max_conds);
        if (leaf_done && cond_done) break;
        if (stats_.leaves_enumerated == prev_leaves && stats_.conds_enumerated == prev_conds) {
            break;
        }
    }

    return nullptr;
}

// =========================================================================
// CegisUnif (Unification for Non-PBE CEGIS Refinement Lemmas)
// =========================================================================

CegisUnif::CegisUnif(Theory& th,
                     const SynthConjecture& conj,
                     UnifOptions opts,
                     const TimeoutHandler* timeout)
    : th_(th),
      conj_(conj),
      opts_(std::move(opts)),
      timeout_(timeout),
      rewriter_(th_, opts_.rewrite_level),
      evaluator_(th_) {}

bool CegisUnif::is_timed_out() const {
    if (timeout_ && timeout_->is_termination_requested()) return true;
    if (deadline_ms_ > 0 && now_ms() >= deadline_ms_) return true;
    return false;
}

bool CegisUnif::eval_leaf_on_single_call_cex(Term* leaf, size_t cex_idx) {
    const auto& sf = conj_.synth_funs[0];
    ConcreteValue leaf_val = evaluator_.eval_point(leaf, call_inputs_[cex_idx], sf.params);
    if (!leaf_val.is_valid()) return false;

    FunctionSymbol* target_fn = sf.fn;
    evaluator_.set_fun_evaluator(
        [&](FunctionSymbol* fn, std::span<const ConcreteValue>) -> ConcreteValue {
            return (fn == target_fn) ? leaf_val : ConcreteValue::invalid();
        });
    struct ClearGuard {
        SygusEvaluator& ev;
        ~ClearGuard() { ev.set_fun_evaluator(nullptr); }
    } guard{evaluator_};

    const SamplePoint& cex_pt = cex_points_[cex_idx];
    for (Term* a : conj_.assumes) {
        ConcreteValue av = evaluator_.eval_point(a, cex_pt, conj_.vars);
        if (av.is_bool() && !av.as_bool()) return true; // assumption false -> vacuously satisfied
        if (!av.is_bool()) return false;
    }
    for (Term* c : conj_.constraints) {
        ConcreteValue cv = evaluator_.eval_point(c, cex_pt, conj_.vars);
        if (!cv.is_bool() || !cv.as_bool()) return false;
    }
    return true;
}

bool CegisUnif::eval_cond_on_point(Term* cond, const SamplePoint& pt, bool& out_val) {
    const auto& sf = conj_.synth_funs[0];
    ConcreteValue v = evaluator_.eval_point(cond, pt, sf.params);
    if (!v.is_bool()) return false;
    out_val = v.as_bool();
    return true;
}

bool CegisUnif::eval_conjecture_with_body(Term* body, const SamplePoint& cex_pt) {
    const auto& sf = conj_.synth_funs[0];
    FunctionSymbol* target_fn = sf.fn;
    uint32_t rec_depth = 0;

    evaluator_.set_fun_evaluator(
        [&](FunctionSymbol* fn, std::span<const ConcreteValue> args) -> ConcreteValue {
            if (fn != target_fn || rec_depth >= kMaxFunEvalDepth || args.size() != sf.params.size()) {
                return ConcreteValue::invalid();
            }
            SamplePoint arg_pt(args.begin(), args.end());
            ++rec_depth;
            ConcreteValue v = evaluator_.eval_point(body, arg_pt, sf.params);
            --rec_depth;
            return v;
        });
    struct ClearGuard {
        SygusEvaluator& ev;
        ~ClearGuard() { ev.set_fun_evaluator(nullptr); }
    } guard{evaluator_};

    for (Term* a : conj_.assumes) {
        ConcreteValue av = evaluator_.eval_point(a, cex_pt, conj_.vars);
        if (av.is_bool() && !av.as_bool()) return true;
        if (!av.is_bool()) return false;
    }
    for (Term* c : conj_.constraints) {
        ConcreteValue cv = evaluator_.eval_point(c, cex_pt, conj_.vars);
        if (!cv.is_bool() || !cv.as_bool()) return false;
    }
    return true;
}

bool CegisUnif::eval_conjecture_with_point_map(
    const SamplePoint& cex_pt,
    const std::unordered_map<SamplePoint, ConcreteValue, EvalSignatureHash>& pt_vals,
    std::vector<SamplePoint>* out_queried_pts) {
    const auto& sf = conj_.synth_funs[0];
    FunctionSymbol* target_fn = sf.fn;

    evaluator_.set_fun_evaluator(
        [&](FunctionSymbol* fn, std::span<const ConcreteValue> args) -> ConcreteValue {
            if (fn != target_fn || args.size() != sf.params.size()) {
                return ConcreteValue::invalid();
            }
            SamplePoint arg_pt(args.begin(), args.end());
            if (out_queried_pts) out_queried_pts->push_back(arg_pt);
            auto it = pt_vals.find(arg_pt);
            return (it != pt_vals.end()) ? it->second : ConcreteValue::invalid();
        });
    struct ClearGuard {
        SygusEvaluator& ev;
        ~ClearGuard() { ev.set_fun_evaluator(nullptr); }
    } guard{evaluator_};

    for (Term* a : conj_.assumes) {
        ConcreteValue av = evaluator_.eval_point(a, cex_pt, conj_.vars);
        if (av.is_bool() && !av.as_bool()) return true;
        if (!av.is_bool()) return false;
    }
    for (Term* c : conj_.constraints) {
        ConcreteValue cv = evaluator_.eval_point(c, cex_pt, conj_.vars);
        if (!cv.is_bool() || !cv.as_bool()) return false;
    }
    return true;
}

std::optional<SynthResult> CegisUnif::finalize_verified(
    Term* body,
    SynthVerifier& verifier,
    const std::vector<std::vector<Term*>>& blocked_solutions) {
    const auto& sf = conj_.synth_funs[0];
    if (sf.has_user_grammar && !SygusSolver::term_matches_grammar(th_, sf.grammar, body)) {
        return std::nullopt;
    }
    Term* arr[1] = {body};
    for (const auto& prev : blocked_solutions) {
        if (!verifier.are_semantically_distinct(arr, prev, nullptr, opts_.verify_timeout_ms)) {
            return std::nullopt;
        }
    }
    if (opts_.check_synth_sol) {
        std::string err;
        if (!SynthVerifier::verify_solution_strict(
                th_, conj_, arr, err, timeout_, opts_.sat_solver)) {
            throw SMTLIBException("check-synth-sol verification failed (CegisUnif): " + err);
        }
    }
    SynthResult res;
    res.status = SynthStatus::SOLUTION;
    res.solutions.push_back(SynthFunSolution{sf.name, sf.params, sf.ret_sort, body});
    return res;
}

std::optional<SynthResult> CegisUnif::solve_single_call_pure(
    SynthVerifier& verifier,
    const SygusUnifStrategy& strat,
    const std::vector<std::vector<Term*>>& blocked_solutions) {
    const auto& sf = conj_.synth_funs[0];
    const bool preserve_syntax = sf.has_user_grammar;
    const bool has_any_const = grammar_has_any_constant(sf.grammar);

    // Tight caps when AnyConstant rules exist so problems needing constant-hole repair
    // quickly fall through to CegisEngine::SygusRepairConst.
    const uint32_t max_leaf_sz = (opts_.max_leaf_size > 0)
                                     ? opts_.max_leaf_size
                                     : (has_any_const ? 4u : 6u);
    const uint32_t max_cond_sz = (opts_.max_cond_size > 0)
                                     ? opts_.max_cond_size
                                     : (has_any_const ? 5u : 6u);
    const uint64_t leaf_cap = has_any_const ? std::min<uint64_t>(opts_.max_leaves, 160u)
                                            : opts_.max_leaves;
    const uint64_t cond_cap = has_any_const ? std::min<uint64_t>(opts_.max_conds, 512u)
                                            : opts_.max_conds;

    std::unordered_map<NtId, std::unordered_set<Term*, TermPtrHash, TermPtrEq>> leaf_rw_seen;
    std::unordered_map<NtId, std::unordered_set<Term*, TermPtrHash, TermPtrEq>> cond_rw_seen;

    SygusGrammar leaf_g = (strat.leaf_nt != kInvalidNt && strat.leaf_nt != sf.grammar.start_nt)
                              ? SygusUnifStrategy::make_subgrammar(sf.grammar, strat.leaf_nt)
                              : sf.grammar;
    EnumOptions lopts;
    lopts.enum_any_const_holes = false;
    lopts.any_const_per_size_budget = 2;
    lopts.max_size = max_leaf_sz;
    lopts.excluded_top_ops = strat.leaf_excluded_top_ops;
    if (!preserve_syntax && opts_.rewrite_level != RewriteLevel::NONE) {
        lopts.rewriter = [this](Term* t) { return rewriter_.rewrite(t); };
    }
    if (preserve_syntax && opts_.rewrite_level != RewriteLevel::NONE) {
        lopts.filter = [this, &leaf_rw_seen](NtId nt, Term* t) -> bool {
            return leaf_rw_seen[nt].insert(rewriter_.rewrite(t)).second;
        };
    }
    SygusEnumerator leaf_enum(th_, leaf_g, std::move(lopts));

    SygusGrammar cond_g = SygusUnifStrategy::make_subgrammar(sf.grammar, strat.ite_node.cond_nt);
    EnumOptions copts;
    copts.enum_any_const_holes = false;
    copts.any_const_per_size_budget = 1;
    copts.max_size = max_cond_sz;
    if (!preserve_syntax && opts_.rewrite_level != RewriteLevel::NONE) {
        copts.rewriter = [this](Term* t) { return rewriter_.rewrite(t); };
    }
    if (preserve_syntax && opts_.rewrite_level != RewriteLevel::NONE) {
        copts.filter = [this, &cond_rw_seen](NtId nt, Term* t) -> bool {
            return cond_rw_seen[nt].insert(rewriter_.rewrite(t)).second;
        };
    }
    SygusEnumerator cond_enum(th_, cond_g, std::move(copts));

    std::vector<LeafItem> leaves;
    std::vector<CondItem> conds;
    // Cached evaluation matrices: [item_idx][cex_idx]
    std::vector<std::vector<uint8_t>> leaf_sat;
    std::vector<std::vector<int8_t>> cond_val;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> tried_trees;

    auto add_cex = [&](const VerifyResult& vr) -> bool {
        if (vr.call_site_points.empty() || vr.call_site_points[0].empty()) return false;
        if (contains_point_vec(cex_points_, vr.cex_point)) return false;
        const size_t ci = cex_points_.size();
        cex_points_.push_back(vr.cex_point);
        call_inputs_.push_back(vr.call_site_points[0][0]);

        for (size_t li = 0; li < leaves.size(); ++li) {
            leaf_sat[li].push_back(eval_leaf_on_single_call_cex(leaves[li].term, ci) ? 1u : 0u);
        }
        for (size_t qi = 0; qi < conds.size(); ++qi) {
            bool b = false;
            int8_t v = eval_cond_on_point(conds[qi].cond, call_inputs_[ci], b) ? (b ? 1 : 0) : -1;
            cond_val[qi].push_back(v);
        }
        return true;
    };

    Term* pending_leaf = nullptr;
    uint32_t pending_leaf_sz = 0;
    auto pump_leaves_up_to_size = [&](uint32_t target_sz, uint32_t max_add) {
        const size_t n_cex = cex_points_.size();
        uint32_t added = 0;
        while (added < max_add) {
            if (is_timed_out() || leaves.size() >= leaf_cap) break;
            Term* t = pending_leaf;
            uint32_t sz = pending_leaf_sz;
            if (t) {
                pending_leaf = nullptr;
            } else {
                t = leaf_enum.next();
                if (!t) break;
                sz = leaf_enum.current_size();
            }
            if (sz > target_sz) {
                pending_leaf = t;
                pending_leaf_sz = sz;
                break;
            }
            ++stats_.leaves_enumerated;
            std::vector<uint8_t> row(n_cex, 0);
            for (size_t ci = 0; ci < n_cex; ++ci) {
                row[ci] = eval_leaf_on_single_call_cex(t, ci) ? 1u : 0u;
            }
            leaves.push_back(LeafItem{t, sz});
            leaf_sat.push_back(std::move(row));
            ++added;
        }
    };

    Term* pending_cond = nullptr;
    uint32_t pending_cond_sz = 0;
    auto pump_conds_up_to_size = [&](uint32_t target_sz, uint32_t max_add) {
        const size_t n_cex = cex_points_.size();
        uint32_t added = 0;
        while (added < max_add) {
            if (is_timed_out() || conds.size() >= cond_cap) break;
            Term* c = pending_cond;
            uint32_t sz = pending_cond_sz;
            if (c) {
                pending_cond = nullptr;
            } else {
                c = cond_enum.next();
                if (!c) break;
                sz = cond_enum.current_size();
            }
            if (sz > target_sz) {
                pending_cond = c;
                pending_cond_sz = sz;
                break;
            }
            ++stats_.conds_enumerated;
            std::vector<int8_t> row(n_cex, -1);
            for (size_t ci = 0; ci < n_cex; ++ci) {
                bool b = false;
                row[ci] = eval_cond_on_point(c, call_inputs_[ci], b) ? (b ? 1 : 0) : -1;
            }
            conds.push_back(CondItem{c, sz});
            cond_val.push_back(std::move(row));
            ++added;
        }
    };

    // Bootstrap first leaf and verify it to obtain the initial counterexample (or immediate solution).
    pump_leaves_up_to_size(max_leaf_sz, 1);
    if (leaves.empty()) return std::nullopt;
    {
        Term* arr[1] = {leaves[0].term};
        tried_trees.insert(leaves[0].term);
        VerifyResult vr = verifier.verify(arr, opts_.verify_timeout_ms);
        if (vr.status == LBool::UNSAT) {
            if (auto sol = finalize_verified(leaves[0].term, verifier, blocked_solutions)) {
                return sol;
            }
            return std::nullopt;
        }
        if (vr.status != LBool::SAT || !add_cex(vr)) {
            return std::nullopt;
        }
    }

    const bool sym_ite = strat.ite_node.left_recursive && strat.ite_node.right_recursive;

    // Outer size-leveled pool growth loop + inner CEGIS refinement loop.
    // Round 0 loads ONLY size-1 leaves (variables & conjecture constants, avoiding overfitting
    // compound expressions like `(+ x1 x2)`) and ALL size<=3 comparison predicates.
    for (uint32_t round = 0; round < opts_.max_rounds; ++round) {
        if (is_timed_out()) break;

        size_t prev_l = leaves.size();
        size_t prev_c = conds.size();

        uint32_t target_leaf_sz = std::min<uint32_t>(1u + round, max_leaf_sz);
        uint32_t target_cond_sz = std::min<uint32_t>(3u + round, max_cond_sz);
        pump_leaves_up_to_size(target_leaf_sz, (round == 0) ? 32u : 48u);
        pump_conds_up_to_size(target_cond_sz, (round == 0) ? 256u : 128u);

        // Pre-sort condition indices by generalization priority (size, inequality before `=`,
        // variable-vs-variable before constant comparisons).
        std::vector<size_t> cond_order(conds.size());
        std::iota(cond_order.begin(), cond_order.end(), 0);
        std::vector<CondPriority> cond_prios;
        cond_prios.reserve(conds.size());
        for (const auto& ci : conds) {
            cond_prios.push_back(compute_cond_priority(ci.cond, ci.size));
        }
        std::stable_sort(cond_order.begin(), cond_order.end(), [&](size_t a, size_t b) {
            return cond_prios[a] < cond_prios[b];
        });

        // Inner CEGIS loop: refine decision tree against counterexamples using current pools.
        for (uint32_t refine = 0; refine < 64; ++refine) {
            if (is_timed_out()) break;
            const size_t n_cex = cex_points_.size();

            // Rebuild SubsumeTrie over current counterexamples.
            SubsumeTrie trie(n_cex);
            for (size_t li = 0; li < leaves.size(); ++li) {
                ExampleBitSet mask(n_cex, false);
                for (size_t ci = 0; ci < n_cex; ++ci) {
                    if (leaf_sat[li][ci]) mask.set(ci);
                }
                if (mask.any()) {
                    if (trie.insert_if_not_subsumed(mask, leaves[li].term, leaves[li].size)) {
                        ++stats_.leaves_kept;
                    } else {
                        ++stats_.leaves_subsumed;
                    }
                }
            }

            // Build deduplicated splitting predicates in generalization-priority order.
            std::vector<PointSeparator::CondEntry> active_conds;
            std::unordered_set<ExampleBitSet, ExampleBitSetHash> seen_masks;
            for (size_t qi : cond_order) {
                ExampleBitSet mask(n_cex, false);
                bool all_ok = true;
                for (size_t ci = 0; ci < n_cex; ++ci) {
                    if (cond_val[qi][ci] < 0) { all_ok = false; break; }
                    if (cond_val[qi][ci] == 1) mask.set(ci);
                }
                if (!all_ok || mask.none() || mask.all()) continue;
                if (!seen_masks.insert(mask).second) continue;
                if (sym_ite && seen_masks.count(mask.bitwise_not())) continue;
                active_conds.push_back(PointSeparator::CondEntry{
                    conds[qi].cond, std::move(mask), conds[qi].size});
            }

            ++stats_.tree_attempts;
            PointSeparator sep(th_, trie, active_conds,
                               strat.ite_node.left_recursive,
                               strat.ite_node.right_recursive,
                               opts_.max_ite_depth);
            Term* cand = sep.build(ExampleBitSet(n_cex, true));
            if (!cand) {
                break; // Need more leaves or conditions -> pump next batch.
            }
            if (!tried_trees.insert(cand).second) {
                break; // Already verified & refuted -> pump more leaves/conds.
            }

            // Fast arena-free double check on all collected counterexamples.
            bool passes_all = true;
            for (size_t ci = 0; ci < n_cex; ++ci) {
                if (!eval_conjecture_with_body(cand, cex_points_[ci])) {
                    passes_all = false;
                    break;
                }
            }
            if (!passes_all) break;

            Term* arr[1] = {cand};
            int64_t vto = opts_.verify_timeout_ms;
            if (deadline_ms_ > 0) {
                int64_t rem = std::max<int64_t>(1, deadline_ms_ - now_ms());
                vto = (vto > 0) ? std::min(vto, rem) : rem;
            }
            VerifyResult vr = verifier.verify(arr, vto);
            if (vr.status == LBool::UNSAT) {
                if (auto sol = finalize_verified(cand, verifier, blocked_solutions)) {
                    return sol;
                }
                // Blocked by check-synth-next -> let CegisEngine handle next solutions.
                return std::nullopt;
            }
            if (vr.status == LBool::SAT) {
                if (!add_cex(vr)) return std::nullopt;
                continue; // Immediately refine decision tree on new counterexample!
            }
            return std::nullopt; // Verifier UNKNOWN -> fall back to CegisEngine
        }

        bool l_done = (!pending_leaf && leaf_enum.is_exhausted()) || leaves.size() >= leaf_cap;
        bool c_done = (!pending_cond && cond_enum.is_exhausted()) || conds.size() >= cond_cap;
        if (l_done && c_done && target_leaf_sz >= max_leaf_sz && target_cond_sz >= max_cond_sz) {
            break;
        }
        if (leaves.size() == prev_l && conds.size() == prev_c &&
            target_leaf_sz >= max_leaf_sz && target_cond_sz >= max_cond_sz) {
            break;
        }
    }

    return std::nullopt;
}

std::optional<std::vector<ConcreteValue>> CegisUnif::solve_head_selection(
    const std::vector<SamplePoint>& purified_pts,
    const std::vector<LeafItem>& leaves,
    const std::vector<std::vector<ConcreteValue>>& leaf_vals,
    const std::vector<SamplePoint>& cex_pts) {
    const size_t n_pts = purified_pts.size();
    const size_t n_leaves = leaves.size();
    if (n_pts == 0 || n_leaves == 0 || n_pts > 48) return std::nullopt;

    const auto& sf = conj_.synth_funs[0];
    auto logger = std::make_unique<NullLogger>();
    OptionMap wopts(*logger, false);
    wopts.set(smtlib::PRODUCE_MODELS, true);
    if (!opts_.sat_solver.empty() && opts_.sat_solver != "auto") {
        wopts.set(":sat-solver", opts_.sat_solver);
    }

    HelixSolver worker(wopts);
    worker.set_logic("ALL");
    Theory& wth = worker.theory();

    TermTranslator to_w(th_, wth);
    TermTranslator from_w(wth, th_);
    to_w.clone_declarations();

    Sort* w_ret_sort = to_w.translate_sort(sf.ret_sort);

    // Create one symbolic output variable y_p per purified input point p, constrained to the
    // distinct concrete values produced by the leaf pool at p.
    std::vector<Term*> y_vars(n_pts, nullptr);
    std::unordered_map<SamplePoint, size_t, EvalSignatureHash> pt_to_idx;
    pt_to_idx.reserve(n_pts * 2 + 1);

    for (size_t p = 0; p < n_pts; ++p) {
        pt_to_idx[purified_pts[p]] = p;
        FunctionSymbol* yfn = wth.declare_fun("__unif_y_" + std::to_string(p), {}, w_ret_sort);
        y_vars[p] = wth.term(yfn);

        std::unordered_set<ConcreteValue, ConcreteValueHash> distinct_vals;
        std::vector<Term*> disj;
        for (size_t l = 0; l < n_leaves; ++l) {
            const ConcreteValue& v = leaf_vals[p][l];
            if (!v.is_valid()) continue;
            if (!distinct_vals.insert(v).second) continue;
            Term* vt = evaluator_.to_term(v, sf.ret_sort);
            if (!vt) continue;
            disj.push_back(wth.mk_eq(y_vars[p], to_w.translate_term(vt)));
        }
        if (disj.empty()) return std::nullopt;
        worker.assert_term(disj.size() == 1 ? disj[0] : wth.mk_or(disj));
    }

    // Encode each counterexample refinement lemma by substituting conj.vars -> cex_pt and
    // replacing every call `(f arg_tuple)` whose concrete evaluation matches purified_pts[p]
    // with `y_vars[p]`.
    FunctionSymbol* target_fn = sf.fn;
    for (const SamplePoint& cex_pt : cex_pts) {
        std::unordered_map<TermVariable*, Term*> var_subst;
        for (size_t vi = 0; vi < conj_.vars.size() && vi < cex_pt.size(); ++vi) {
            Term* vt = evaluator_.to_term(cex_pt[vi], conj_.vars[vi]->sort());
            if (!vt) return std::nullopt;
            var_subst[conj_.vars[vi]] = vt;
        }

        // Replace concrete calls `(f a1 ... ak)` bottom-up in worker theory.
        bool encode_ok = true;
        std::function<Term*(Term*)> purify_term = [&](Term* t) -> Term* {
            if (!encode_ok || !t) return nullptr;
            if (t->is_variable()) {
                auto it = var_subst.find(t->as_var());
                return (it != var_subst.end()) ? to_w.translate_term(it->second)
                                               : to_w.translate_term(t);
            }
            if (t->is_application()) {
                auto* app = t->as_app();
                if (app->function() == target_fn) {
                    // Evaluate arguments on cex_pt (only pure non-nested calls directly map here;
                    // nested calls return nullptr so we gracefully fall back).
                    SamplePoint arg_pt;
                    arg_pt.reserve(app->num_params());
                    for (Term* p : app->parameters()) {
                        ConcreteValue av = evaluator_.eval_point(p, cex_pt, conj_.vars);
                        if (!av.is_valid()) { encode_ok = false; return nullptr; }
                        arg_pt.push_back(std::move(av));
                    }
                    auto it = pt_to_idx.find(arg_pt);
                    if (it == pt_to_idx.end()) { encode_ok = false; return nullptr; }
                    return y_vars[it->second];
                }
                std::vector<Term*> wargs;
                wargs.reserve(app->num_params());
                for (Term* p : app->parameters()) {
                    Term* wp = purify_term(p);
                    if (!wp) return nullptr;
                    wargs.push_back(wp);
                }
                FunctionSymbol* wfn = to_w.translate_fun(app->function());
                return wth.term(wfn, wargs);
            }
            if (t->is_annotated()) {
                return purify_term(t->as_annot()->subterm());
            }
            return to_w.translate_term(t);
        };

        Term* conj_f = build_conjecture_formula(th_, conj_.assumes, conj_.constraints);
        Term* w_lemma = purify_term(conj_f);
        if (!encode_ok || !w_lemma) return std::nullopt;
        worker.assert_term(w_lemma);
    }

    worker.set_option(smtlib::TIMEOUT, int64_t{300});
    if (worker.check_sat() != LBool::SAT) return std::nullopt;

    std::vector<ConcreteValue> chosen(n_pts);
    for (size_t p = 0; p < n_pts; ++p) {
        auto mv = worker.get_value(std::array<Term*, 1>{y_vars[p]});
        if (mv.empty() || !mv[0].value) return std::nullopt;
        Term* pv = from_w.translate_term(mv[0].value);
        chosen[p] = evaluator_.from_term(pv);
        if (!chosen[p].is_valid()) return std::nullopt;
    }
    return chosen;
}

std::optional<SynthResult> CegisUnif::solve_purified_multi_call(
    SynthVerifier& verifier,
    const SygusUnifStrategy& strat,
    const std::vector<std::vector<Term*>>& blocked_solutions) {
    const auto& sf = conj_.synth_funs[0];
    const bool preserve_syntax = sf.has_user_grammar;
    const bool has_any_const = grammar_has_any_constant(sf.grammar);

    const uint32_t max_leaf_sz = has_any_const ? 3u : 4u;
    const uint32_t max_cond_sz = has_any_const ? 4u : 5u;

    std::unordered_map<NtId, std::unordered_set<Term*, TermPtrHash, TermPtrEq>> leaf_rw_seen;
    std::unordered_map<NtId, std::unordered_set<Term*, TermPtrHash, TermPtrEq>> cond_rw_seen;

    SygusGrammar leaf_g = (strat.leaf_nt != kInvalidNt && strat.leaf_nt != sf.grammar.start_nt)
                              ? SygusUnifStrategy::make_subgrammar(sf.grammar, strat.leaf_nt)
                              : sf.grammar;
    EnumOptions lopts;
    lopts.enum_any_const_holes = false;
    lopts.max_size = max_leaf_sz;
    lopts.excluded_top_ops = strat.leaf_excluded_top_ops;
    if (!preserve_syntax && opts_.rewrite_level != RewriteLevel::NONE) {
        lopts.rewriter = [this](Term* t) { return rewriter_.rewrite(t); };
    }
    if (preserve_syntax && opts_.rewrite_level != RewriteLevel::NONE) {
        lopts.filter = [this, &leaf_rw_seen](NtId nt, Term* t) -> bool {
            return leaf_rw_seen[nt].insert(rewriter_.rewrite(t)).second;
        };
    }
    SygusEnumerator leaf_enum(th_, leaf_g, std::move(lopts));

    SygusGrammar cond_g = SygusUnifStrategy::make_subgrammar(sf.grammar, strat.ite_node.cond_nt);
    EnumOptions copts;
    copts.enum_any_const_holes = false;
    copts.max_size = max_cond_sz;
    if (!preserve_syntax && opts_.rewrite_level != RewriteLevel::NONE) {
        copts.rewriter = [this](Term* t) { return rewriter_.rewrite(t); };
    }
    if (preserve_syntax && opts_.rewrite_level != RewriteLevel::NONE) {
        copts.filter = [this, &cond_rw_seen](NtId nt, Term* t) -> bool {
            return cond_rw_seen[nt].insert(rewriter_.rewrite(t)).second;
        };
    }
    SygusEnumerator cond_enum(th_, cond_g, std::move(copts));

    std::vector<LeafItem> leaves;
    std::vector<CondItem> conds;
    std::vector<SamplePoint> purified_pts;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> tried_trees;

    auto ingest_purified_cex = [&](const VerifyResult& vr, Term* refuted_body) {
        if (!contains_point_vec(cex_points_, vr.cex_point)) {
            cex_points_.push_back(vr.cex_point);
        }
        if (!vr.call_site_points.empty()) {
            for (const SamplePoint& sp : vr.call_site_points[0]) {
                if (!contains_point_vec(purified_pts, sp)) purified_pts.push_back(sp);
            }
        }
        // For nested calls, also collect call-site arguments visited when evaluating refuted_body.
        if (refuted_body) {
            FunctionSymbol* target_fn = sf.fn;
            uint32_t rec_depth = 0;
            evaluator_.set_fun_evaluator(
                [&](FunctionSymbol* fn, std::span<const ConcreteValue> args) -> ConcreteValue {
                    if (fn != target_fn || rec_depth >= kMaxFunEvalDepth ||
                        args.size() != sf.params.size()) {
                        return ConcreteValue::invalid();
                    }
                    SamplePoint arg_pt(args.begin(), args.end());
                    if (!contains_point_vec(purified_pts, arg_pt)) purified_pts.push_back(arg_pt);
                    ++rec_depth;
                    ConcreteValue v = evaluator_.eval_point(refuted_body, arg_pt, sf.params);
                    --rec_depth;
                    return v;
                });
            for (Term* c : conj_.constraints) {
                (void)evaluator_.eval_point(c, vr.cex_point, conj_.vars);
            }
            evaluator_.set_fun_evaluator(nullptr);
        }
    };

    // Bootstrap with first leaf.
    Term* first = leaf_enum.next();
    if (!first) return std::nullopt;
    ++stats_.leaves_enumerated;
    leaves.push_back(LeafItem{first, leaf_enum.current_size()});
    tried_trees.insert(first);
    {
        Term* arr[1] = {first};
        VerifyResult vr = verifier.verify(arr, opts_.verify_timeout_ms);
        if (vr.status == LBool::UNSAT) {
            return finalize_verified(first, verifier, blocked_solutions);
        }
        if (vr.status != LBool::SAT) return std::nullopt;
        ingest_purified_cex(vr, first);
    }

    const bool sym_ite = strat.ite_node.left_recursive && strat.ite_node.right_recursive;

    for (uint32_t round = 0; round < 12; ++round) {
        if (is_timed_out()) break;
        for (uint32_t s = 0; s < 16 && leaves.size() < 48; ++s) {
            Term* t = leaf_enum.next();
            if (!t) break;
            ++stats_.leaves_enumerated;
            leaves.push_back(LeafItem{t, leaf_enum.current_size()});
        }
        for (uint32_t s = 0; s < 32 && conds.size() < 96; ++s) {
            Term* c = cond_enum.next();
            if (!c) break;
            ++stats_.conds_enumerated;
            conds.push_back(CondItem{c, cond_enum.current_size()});
        }

        std::vector<size_t> cond_order(conds.size());
        std::iota(cond_order.begin(), cond_order.end(), 0);
        std::vector<CondPriority> cond_prios;
        cond_prios.reserve(conds.size());
        for (const auto& ci : conds) {
            cond_prios.push_back(compute_cond_priority(ci.cond, ci.size));
        }
        std::stable_sort(cond_order.begin(), cond_order.end(), [&](size_t a, size_t b) {
            return cond_prios[a] < cond_prios[b];
        });

        for (uint32_t refine = 0; refine < 16; ++refine) {
            if (is_timed_out() || purified_pts.empty()) break;
            const size_t n_pts = purified_pts.size();

            // Compute leaf evaluation matrix V[pt][leaf].
            std::vector<std::vector<ConcreteValue>> leaf_vals(
                n_pts, std::vector<ConcreteValue>(leaves.size()));
            for (size_t p = 0; p < n_pts; ++p) {
                for (size_t l = 0; l < leaves.size(); ++l) {
                    leaf_vals[p][l] = evaluator_.eval_point(leaves[l].term, purified_pts[p], sf.params);
                }
            }

            // Pick a consistent target value per purified point satisfying all refinement lemmas.
            auto target_opt = solve_head_selection(purified_pts, leaves, leaf_vals, cex_points_);
            if (!target_opt.has_value()) break;
            const auto& targets = *target_opt;

            SubsumeTrie trie(n_pts);
            for (size_t l = 0; l < leaves.size(); ++l) {
                ExampleBitSet mask(n_pts, false);
                for (size_t p = 0; p < n_pts; ++p) {
                    if (leaf_vals[p][l] == targets[p]) mask.set(p);
                }
                if (mask.any()) {
                    trie.insert_if_not_subsumed(mask, leaves[l].term, leaves[l].size);
                }
            }

            std::vector<PointSeparator::CondEntry> active_conds;
            std::unordered_set<ExampleBitSet, ExampleBitSetHash> seen_masks;
            for (size_t qi : cond_order) {
                const auto& ci = conds[qi];
                ExampleBitSet mask(n_pts, false);
                bool ok = true;
                for (size_t p = 0; p < n_pts; ++p) {
                    bool b = false;
                    if (!eval_cond_on_point(ci.cond, purified_pts[p], b)) { ok = false; break; }
                    if (b) mask.set(p);
                }
                if (!ok || mask.none() || mask.all()) continue;
                if (!seen_masks.insert(mask).second) continue;
                if (sym_ite && seen_masks.count(mask.bitwise_not())) continue;
                active_conds.push_back(PointSeparator::CondEntry{ci.cond, std::move(mask), ci.size});
            }

            ++stats_.tree_attempts;
            PointSeparator sep(th_, trie, active_conds,
                               strat.ite_node.left_recursive,
                               strat.ite_node.right_recursive,
                               opts_.max_ite_depth);
            Term* cand = sep.build(ExampleBitSet(n_pts, true));
            if (!cand || !tried_trees.insert(cand).second) break;

            Term* arr[1] = {cand};
            int64_t vto = opts_.verify_timeout_ms;
            if (deadline_ms_ > 0) {
                int64_t rem = std::max<int64_t>(1, deadline_ms_ - now_ms());
                vto = (vto > 0) ? std::min(vto, rem) : rem;
            }
            VerifyResult vr = verifier.verify(arr, vto);
            if (vr.status == LBool::UNSAT) {
                return finalize_verified(cand, verifier, blocked_solutions);
            }
            if (vr.status == LBool::SAT) {
                ingest_purified_cex(vr, cand);
                continue;
            }
            return std::nullopt;
        }
    }

    return std::nullopt;
}

std::optional<SynthResult> CegisUnif::solve(
    SynthVerifier& verifier,
    const std::vector<std::vector<Term*>>& blocked_solutions) {
    if (conj_.synth_funs.size() != 1) return std::nullopt;
    if (!blocked_solutions.empty()) return std::nullopt; // Let CegisEngine handle check-synth-next

    // Normalize local grammar copy (expanding define-funs and minimizing if requested).
    RewriteFn rw_fn;
    if (opts_.rewrite_level != RewriteLevel::NONE) {
        rw_fn = [this](Term* t) { return rewriter_.rewrite(t); };
    }
    SygusGrammarNorm::normalize(th_, conj_.synth_funs[0].grammar, rw_fn, opts_.minimize_grammar);
    if (!conj_.synth_funs[0].grammar.is_well_founded()) {
        return SynthResult{SynthStatus::NO_SOLUTION, {}};
    }

    SygusUnifStrategy strat = SygusUnifStrategy::analyze(conj_.synth_funs[0].grammar);
    if (!strat.has_ite || strat.ite_node.is_template_ite) {
        return std::nullopt;
    }

    deadline_ms_ = (opts_.time_budget_ms > 0) ? (now_ms() + opts_.time_budget_ms) : 0;

    const auto& cs_info = verifier.call_sites()[0];
    std::optional<SynthResult> res;
    if (cs_info.all_pure && cs_info.arg_tuples.size() == 1) {
        res = solve_single_call_pure(verifier, strat, blocked_solutions);
    } else if (cs_info.all_pure && cs_info.arg_tuples.size() > 1) {
        res = solve_purified_multi_call(verifier, strat, blocked_solutions);
    }

    stats_.verify_calls = verifier.verify_calls();
    stats_.cex_count = cex_points_.size();
    return res;
}

} // namespace helix::sygus
