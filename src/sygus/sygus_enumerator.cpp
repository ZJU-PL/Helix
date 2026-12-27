#include "sygus/sygus_enumerator.hpp"

#include "logic/bigint.hpp"
#include "logic/exceptions.hpp"
#include "logic/rational.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "theory/fp/rounding_mode.hpp"

#include <algorithm>
#include <limits>
#include <numeric>

namespace helix::sygus {

namespace {

bool is_commutative_op_name(std::string_view op) noexcept {
    return op == smtlib::PLUS || op == smtlib::MUL || op == smtlib::EQUALS ||
           op == smtlib::DISTINCT || op == smtlib::AND || op == smtlib::OR ||
           op == smtlib::XOR || op == smtlib::BVADD || op == smtlib::BVMUL ||
           op == smtlib::BVAND || op == smtlib::BVOR || op == smtlib::BVXOR ||
           op == smtlib::BVNAND || op == smtlib::BVNOR || op == smtlib::BVXNOR ||
           op == smtlib::FP_MIN || op == smtlib::FP_MAX || op == smtlib::FP_EQ ||
           op == smtlib::FF_ADD || op == smtlib::FF_MUL;
}

bool is_associative_op_name(std::string_view op) noexcept {
    return op == smtlib::PLUS || op == smtlib::MUL || op == smtlib::AND ||
           op == smtlib::OR || op == smtlib::XOR || op == smtlib::BVADD ||
           op == smtlib::BVMUL || op == smtlib::BVAND || op == smtlib::BVOR ||
           op == smtlib::BVXOR || op == smtlib::STR_CONCAT || op == smtlib::RE_CONCAT ||
           op == smtlib::FF_ADD || op == smtlib::FF_MUL;
}

bool is_app_of(const Term* t, std::string_view op_name, uint32_t arity = 0) noexcept {
    if (!t || !t->is_application()) return false;
    const auto* app = t->as_app();
    if (app->function()->name() != op_name) return false;
    if (arity != 0 && app->num_params() != arity) return false;
    return true;
}

bool is_numeric_zero(const Term* t) noexcept {
    if (!t || !t->is_constant()) return false;
    const Sort* rs = t->sort()->real_sort();
    return (rs->is_int_sort() || rs->is_real_sort()) && t->as_const()->rational().is_zero();
}

bool is_numeric_one(const Term* t) noexcept {
    if (!t || !t->is_constant()) return false;
    const Sort* rs = t->sort()->real_sort();
    return (rs->is_int_sort() || rs->is_real_sort()) && t->as_const()->rational().is_one();
}

bool is_bv_zero(const Term* t) noexcept {
    return t && t->is_constant() && t->as_const()->is_bitvec() &&
           t->as_const()->rational().is_zero();
}

bool is_bv_one(const Term* t) noexcept {
    return t && t->is_constant() && t->as_const()->is_bitvec() &&
           t->as_const()->rational().is_one();
}

bool is_bv_all_ones(const Term* t) {
    if (!t || !t->is_constant() || !t->as_const()->is_bitvec()) return false;
    const uint32_t w = t->sort()->bitvec_width();
    if (w == 0) return false;
    BigInt val = t->as_const()->as_bigint();
    if (w <= 64) {
        if (!val.fits_u64()) return false;
        const uint64_t mask = (w == 64) ? ~uint64_t{0} : ((uint64_t{1} << w) - 1);
        return val.to_u64() == mask;
    }
    return (val + BigInt::one()) == BigInt::pow2(w);
}

bool is_empty_string(const Term* t) noexcept {
    return t && t->is_constant() && t->as_const()->is_string() &&
           t->as_const()->raw_string().empty();
}

// Collects variables in deterministic left-to-right pre-order DFS matching a predicate.
template <typename Pred>
void collect_vars_preorder(const Term* root, Pred&& pred, std::vector<TermVariable*>& out,
                           std::unordered_set<const TermVariable*>& seen) {
    if (!root) return;
    std::vector<const Term*> st{root};
    while (!st.empty()) {
        const Term* t = st.back();
        st.pop_back();
        if (!t) continue;
        switch (t->kind()) {
            case TermKind::Variable: {
                auto* v = const_cast<TermVariable*>(t->as_var());
                if (pred(v) && seen.insert(v).second) {
                    out.push_back(v);
                }
                break;
            }
            case TermKind::Application: {
                const auto* app = t->as_app();
                for (size_t i = app->num_params(); i > 0; --i) {
                    st.push_back(app->param(i - 1));
                }
                break;
            }
            case TermKind::Let: {
                const auto* lt = t->as_let();
                st.push_back(lt->subterm());
                for (size_t i = lt->values().size(); i > 0; --i) {
                    st.push_back(lt->values()[i - 1]);
                }
                break;
            }
            case TermKind::Quantified:
                st.push_back(t->as_quant()->subformula());
                break;
            case TermKind::Annotated:
                st.push_back(t->as_annot()->subterm());
                break;
            case TermKind::Lambda:
                st.push_back(t->as_lambda()->subterm());
                break;
            case TermKind::Match: {
                const auto* mt = t->as_match();
                for (size_t i = mt->cases().size(); i > 0; --i) {
                    st.push_back(mt->cases()[i - 1].body);
                }
                st.push_back(mt->data_term());
                break;
            }
            case TermKind::Constant:
                break;
        }
    }
}

uint32_t saturating_add(uint32_t a, uint32_t b, uint32_t cap) noexcept {
    if (a >= cap || b >= cap) return cap;
    uint64_t sum = static_cast<uint64_t>(a) + static_cast<uint64_t>(b);
    return sum >= cap ? cap : static_cast<uint32_t>(sum);
}

} // namespace

// =============================================================================
// Internal structures
// =============================================================================

struct SygusEnumerator::TermCache {
    std::vector<Term*> terms;
    std::vector<uint32_t> term_sizes;
    std::vector<uint8_t> term_has_ach;
    std::vector<size_t> size_starts{0}; // size_starts[s]..size_starts[s+1] for completed size s
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_rewritten;
    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> term_to_idx;

    bool has_any_term = false;
    bool has_true = false;
    bool has_false = false;
    bool has_numeric_zero = false;
    bool has_bv_zero = false;
    bool has_bv_all_ones = false;
    bool has_empty_string = false;
    uint32_t min_nonempty_size = std::numeric_limits<uint32_t>::max();
    uint32_t max_nonempty_size = 0;

    uint32_t completed_sizes() const noexcept {
        return size_starts.empty() ? 0 : static_cast<uint32_t>(size_starts.size() - 1);
    }

    std::pair<size_t, size_t> slice(uint32_t sz) const noexcept {
        if (sz + 1 < size_starts.size()) {
            return {size_starts[sz], size_starts[sz + 1]};
        }
        if (sz + 1 == size_starts.size()) {
            // Currently in-progress size (only read on weight-0 re-entrancy).
            return {size_starts[sz], terms.size()};
        }
        return {0, 0};
    }

    bool has_terms_at_size(uint32_t sz) const noexcept {
        auto [b, e] = slice(sz);
        return b < e;
    }

    bool contains_term(Term* t) const noexcept {
        return t && (term_to_idx.count(t) > 0 || seen_rewritten.count(t) > 0);
    }

    void record(Term* canon, uint32_t sz, bool has_ach) {
        size_t idx = terms.size();
        terms.push_back(canon);
        term_sizes.push_back(sz);
        term_has_ach.push_back(has_ach ? 1 : 0);
        term_to_idx.emplace(canon, idx);
        if (is_app_of(canon, smtlib::TRUE_SYM) && canon->as_app()->num_params() == 0) {
            has_true = true;
        } else if (is_app_of(canon, smtlib::FALSE_SYM) && canon->as_app()->num_params() == 0) {
            has_false = true;
        } else if (is_numeric_zero(canon)) {
            has_numeric_zero = true;
        } else if (is_bv_zero(canon)) {
            has_bv_zero = true;
        } else if (is_bv_all_ones(canon)) {
            has_bv_all_ones = true;
        } else if (is_empty_string(canon)) {
            has_empty_string = true;
        }
        if (!has_any_term) {
            has_any_term = true;
            min_nonempty_size = sz;
            max_nonempty_size = sz;
        } else {
            if (sz < min_nonempty_size) min_nonempty_size = sz;
            if (sz > max_nonempty_size) max_nonempty_size = sz;
        }
    }
};

struct SygusEnumerator::ConcreteConstState {
    uint64_t next_idx = 0;
    // State for Real rational enumeration (Cantor diagonalization of coprime p/q).
    uint64_t real_sum = 2; // p + q
    uint64_t real_p = 1;
    bool real_neg_pending = false;
    // State for String enumeration (length-lexicographical over compact alphabet).
    uint32_t str_len = 0;
    uint64_t str_lex = 0;
    // State for BitVec sequential scan beyond special constants.
    BigInt bv_seq{0};
    bool bv_specials_done = false;
    uint8_t bv_special_step = 0;
    // State for FP special constants + bit pattern walk.
    uint8_t fp_special_step = 0;
    BigInt fp_seq{0};
    // State for FiniteField.
    BigInt ff_seq{0};

    bool exhausted = false;
};

struct SygusEnumerator::RuleProps {
    size_t rule_idx = 0;
    bool is_virtual_shape_hole = false;
    bool is_any_const = false;
    bool is_commutative = false;
    bool is_associative = false;
    bool is_ite = false;
    std::string op_name;
};

struct SygusEnumerator::ConstructorClass {
    uint32_t weight = 1;
    std::vector<NtId> arg_nts;
    std::vector<RuleProps> rules;
    bool has_concrete_any_const = false;
    bool is_zero_weight_recursive = false;
};

struct SygusEnumerator::TermEnumSlave {
    bool is_nullary = true;
    uint32_t curr_size = 0;
    uint32_t rem_size = 0;

    // Nullary cursor
    size_t nullary_rule_pos = 0;
    uint32_t any_const_emitted_this_size = 0;

    // Compound cursor (partition -> rule -> child tuple)
    std::vector<uint32_t> min_s;
    std::vector<uint32_t> max_s;
    std::vector<uint32_t> min_rem;
    std::vector<uint32_t> max_rem;
    std::vector<uint32_t> part_sizes;
    std::vector<std::pair<size_t, size_t>> slices;
    bool has_partition = false;

    size_t rule_pos = 0;
    std::vector<size_t> child_indices;
    bool has_tuple = false;

    void reset() {
        is_nullary = true;
        curr_size = 0;
        rem_size = 0;
        nullary_rule_pos = 0;
        any_const_emitted_this_size = 0;
        min_s.clear();
        max_s.clear();
        min_rem.clear();
        max_rem.clear();
        part_sizes.clear();
        slices.clear();
        has_partition = false;
        rule_pos = 0;
        child_indices.clear();
        has_tuple = false;
    }

    // Backtracking exact size partitioner: finds first (if !has_partition) or next valid
    // tuple (sz_0, ..., sz_{k-1}) with sum(sz_i) == rem_size and non-empty slices.
    bool advance_partition(const ConstructorClass& cls,
                           const std::vector<std::unique_ptr<TermCache>>& caches) {
        const size_t k = cls.arg_nts.size();
        if (k == 0) return false;

        auto fill_from = [&](size_t start_pos, uint32_t rem) -> bool {
            // Iterative backtracking starting at start_pos.
            size_t pos = start_pos;
            std::vector<uint32_t> rem_at(k + 1, 0);
            rem_at[start_pos] = rem;
            bool descending = true;

            while (true) {
                const NtId cnt = cls.arg_nts[pos];
                const TermCache& tc = *caches[cnt];
                if (pos == k - 1) {
                    const uint32_t need = rem_at[pos];
                    if (need >= min_s[pos] && need <= max_s[pos] && tc.has_terms_at_size(need)) {
                        part_sizes[pos] = need;
                        slices[pos] = tc.slice(need);
                        return true;
                    }
                    // Backtrack.
                    if (pos == start_pos) return false;
                    --pos;
                    descending = false;
                    continue;
                }

                const uint32_t r = rem_at[pos];
                const uint32_t lo = std::max(
                    min_s[pos], (r > max_rem[pos + 1]) ? (r - max_rem[pos + 1]) : uint32_t{0});
                const uint32_t hi =
                    (r >= min_rem[pos + 1]) ? std::min(max_s[pos], r - min_rem[pos + 1]) : 0;

                uint32_t cand = descending ? lo : (part_sizes[pos] + 1);
                bool found = false;
                if (r >= min_rem[pos + 1]) {
                    while (cand <= hi) {
                        if (tc.has_terms_at_size(cand)) {
                            part_sizes[pos] = cand;
                            slices[pos] = tc.slice(cand);
                            rem_at[pos + 1] = r - cand;
                            ++pos;
                            descending = true;
                            found = true;
                            break;
                        }
                        ++cand;
                    }
                }
                if (!found) {
                    if (pos == start_pos) return false;
                    --pos;
                    descending = false;
                }
            }
        };

        if (!has_partition) {
            min_s.assign(k, std::numeric_limits<uint32_t>::max());
            max_s.assign(k, 0);
            for (size_t i = 0; i < k; ++i) {
                const TermCache& tc = *caches[cls.arg_nts[i]];
                if (!tc.has_any_term || tc.min_nonempty_size > rem_size) return false;
                uint32_t best_hi = std::min(tc.max_nonempty_size, rem_size);
                // Find tightest populated min and max <= rem_size.
                uint32_t lo = tc.min_nonempty_size;
                while (lo <= best_hi && !tc.has_terms_at_size(lo)) ++lo;
                if (lo > best_hi) return false;
                uint32_t hi = best_hi;
                while (hi > lo && !tc.has_terms_at_size(hi)) --hi;
                min_s[i] = lo;
                max_s[i] = hi;
            }
            min_rem.assign(k + 1, 0);
            max_rem.assign(k + 1, 0);
            const uint32_t cap = rem_size + 1;
            for (size_t i = k; i > 0; --i) {
                min_rem[i - 1] = saturating_add(min_rem[i], min_s[i - 1], cap);
                max_rem[i - 1] = saturating_add(max_rem[i], max_s[i - 1], cap);
            }
            if (rem_size < min_rem[0] || rem_size > max_rem[0]) return false;

            part_sizes.assign(k, 0);
            slices.assign(k, {0, 0});
            has_partition = fill_from(0, rem_size);
            return has_partition;
        }

        // Advance to lexicographically next valid partition.
        if (k == 1) {
            has_partition = false;
            return false;
        }

        uint32_t prefix_sum = rem_size;
        for (size_t i = k; i > 0; --i) {
            prefix_sum -= part_sizes[i - 1];
            if (i == k) continue; // Last position is determined by earlier positions.
            const size_t pos = i - 1;
            const uint32_t r = rem_size - prefix_sum;
            const uint32_t hi =
                (r >= min_rem[pos + 1]) ? std::min(max_s[pos], r - min_rem[pos + 1]) : 0;
            const TermCache& tc = *caches[cls.arg_nts[pos]];
            if (r >= min_rem[pos + 1]) {
                for (uint32_t cand = part_sizes[pos] + 1; cand <= hi; ++cand) {
                    if (!tc.has_terms_at_size(cand)) continue;
                    part_sizes[pos] = cand;
                    slices[pos] = tc.slice(cand);
                    if (fill_from(pos + 1, r - cand)) {
                        return true;
                    }
                }
            }
        }
        has_partition = false;
        return false;
    }

    bool init_tuple_for_rule(const ConstructorClass& cls, size_t rpos,
                             bool enable_sym_break) noexcept {
        const auto& rp = cls.rules[rpos];
        const size_t k = cls.arg_nts.size();
        if (enable_sym_break && rp.is_commutative && k == 2 &&
            cls.arg_nts[0] == cls.arg_nts[1] && part_sizes[0] > part_sizes[1]) {
            has_tuple = false;
            return false;
        }
        child_indices.resize(k);
        for (size_t i = 0; i < k; ++i) {
            child_indices[i] = slices[i].first;
        }
        has_tuple = true;
        return true;
    }

    bool advance_tuple(const ConstructorClass& cls, size_t rpos,
                       bool enable_sym_break) noexcept {
        const auto& rp = cls.rules[rpos];
        const size_t k = cls.arg_nts.size();
        const bool comm_same_slice = enable_sym_break && rp.is_commutative && k == 2 &&
                                     cls.arg_nts[0] == cls.arg_nts[1] &&
                                     part_sizes[0] == part_sizes[1];

        for (size_t i = k; i > 0; --i) {
            const size_t pos = i - 1;
            if (++child_indices[pos] < slices[pos].second) {
                for (size_t j = pos + 1; j < k; ++j) {
                    child_indices[j] = slices[j].first;
                }
                if (comm_same_slice && pos == 0) {
                    child_indices[1] = child_indices[0];
                }
                return true;
            }
        }
        has_tuple = false;
        return false;
    }
};

struct SygusEnumerator::TermEnumMaster {
    NtId nt = 0;
    TermCache* cache = nullptr;
    bool is_top_virtual = false;
    std::vector<ConstructorClass> classes;
    ConcreteConstState cc_state;

    uint32_t curr_size = 0;
    size_t class_idx = 0;
    TermEnumSlave slave;
    bool slave_active = false;
    bool in_progress = false;
    bool exhausted = false;
    uint32_t min_possible_size = std::numeric_limits<uint32_t>::max();
};

// =============================================================================
// SygusEnumerator implementation
// =============================================================================

SygusEnumerator::SygusEnumerator(Theory& th, const SygusGrammar& grammar, EnumOptions opts)
    : th_(th), grammar_(grammar), opts_(std::move(opts)) {
    init_state();
}

SygusEnumerator::~SygusEnumerator() = default;

void SygusEnumerator::reset() {
    stats_ = EnumStats{};
    any_const_holes_.clear();
    shape_hole_nt_.clear();
    canonical_dedup_vars_.clear();
    start_filter_memo_.clear();
    top_cursor_ = 0;
    last_emitted_size_ = 0;
    exhausted_ = false;
    init_state();
}

void SygusEnumerator::collect_reserved_names() {
    reserved_var_names_.clear();
    for (TermVariable* fp : grammar_.formal_params) {
        if (fp) reserved_var_names_.emplace(fp->name());
    }
    for (const auto& nt_desc : grammar_.nonterminals) {
        for (const auto& r : nt_desc.rules) {
            if (r.payload) {
                for (TermVariable* fv : r.payload->free_vars()) {
                    reserved_var_names_.emplace(fv->name());
                }
            }
            for (TermVariable* sl : r.template_slots) {
                if (sl) reserved_var_names_.emplace(sl->name());
            }
        }
    }
}

SygusEnumerator::RuleProps SygusEnumerator::analyze_rule(NtId lhs_nt, size_t rule_idx,
                                                         const GrammarRule& rule) const {
    RuleProps rp;
    rp.rule_idx = rule_idx;
    rp.is_any_const = (rule.kind == GrammarRule::Kind::ANY_CONSTANT);
    if (rule.kind == GrammarRule::Kind::OP_APP) {
        std::string_view op = rule.effective_op_name();
        rp.op_name = std::string(op);
        if (rule.arg_nts.size() == 2) {
            rp.is_commutative = is_commutative_op_name(op);
            rp.is_associative = is_associative_op_name(op) &&
                                rule.arg_nts[0] == lhs_nt && rule.arg_nts[1] == lhs_nt;
        } else if (rule.arg_nts.size() == 3 && op == smtlib::ITE) {
            rp.is_ite = true;
        }
    }
    return rp;
}

void SygusEnumerator::build_classes_for_master(TermEnumMaster& master, NtId nt,
                                               bool apply_top_exclusions) {
    master.classes.clear();
    const auto& rules = grammar_.nt(nt).rules;

    std::unordered_set<size_t> excluded_idx;
    if (apply_top_exclusions) {
        excluded_idx.insert(opts_.excluded_top_rules.begin(), opts_.excluded_top_rules.end());
    }

    auto is_excluded = [&](size_t idx, const GrammarRule& r) -> bool {
        if (!apply_top_exclusions) return false;
        if (excluded_idx.count(idx)) return true;
        if (r.kind == GrammarRule::Kind::OP_APP && !opts_.excluded_top_ops.empty()) {
            std::string_view op = r.effective_op_name();
            if (opts_.excluded_top_ops.count(std::string(op))) return true;
        }
        return false;
    };

    // Group rules by (weight, arg_nts).
    auto find_or_add_class = [&](uint32_t weight, const std::vector<NtId>& arg_nts) -> ConstructorClass& {
        for (auto& cls : master.classes) {
            if (cls.weight == weight && cls.arg_nts == arg_nts) return cls;
        }
        ConstructorClass cls;
        cls.weight = weight;
        cls.arg_nts = arg_nts;
        cls.is_zero_weight_recursive = (weight == 0 && !arg_nts.empty());
        master.classes.push_back(std::move(cls));
        return master.classes.back();
    };

    if (opts_.enum_shapes) {
        // In Shape mode, every productive NT gets a single virtual shape-hole leaf rule
        // at the minimum leaf weight of this NT (default 1), plus all compound rules.
        uint32_t hole_weight = std::numeric_limits<uint32_t>::max();
        for (size_t i = 0; i < rules.size(); ++i) {
            if (rules[i].arg_nts.empty()) {
                hole_weight = std::min(hole_weight, rules[i].weight);
            }
        }
        if (hole_weight == std::numeric_limits<uint32_t>::max()) {
            hole_weight = 1;
        }
        {
            RuleProps hole_rp;
            hole_rp.is_virtual_shape_hole = true;
            auto& cls = find_or_add_class(hole_weight, {});
            cls.rules.push_back(std::move(hole_rp));
        }
        for (size_t i = 0; i < rules.size(); ++i) {
            const auto& r = rules[i];
            if (r.arg_nts.empty()) continue;
            if (is_excluded(i, r)) continue;
            auto& cls = find_or_add_class(r.weight, r.arg_nts);
            cls.rules.push_back(analyze_rule(nt, i, r));
        }
    } else {
        for (size_t i = 0; i < rules.size(); ++i) {
            const auto& r = rules[i];
            if (is_excluded(i, r)) continue;
            auto& cls = find_or_add_class(r.weight, r.arg_nts);
            RuleProps rp = analyze_rule(nt, i, r);
            if (rp.is_any_const && !opts_.enum_any_const_holes) {
                cls.has_concrete_any_const = true;
            }
            cls.rules.push_back(std::move(rp));
        }
    }

    // Order classes:
    //  1. Nullary (arity 0) first (ascending weight),
    //  2. Positive-weight compound classes (ascending weight, then ascending arity),
    //  3. Zero-weight compound classes last (so weight-0 mutual recursion sees positive-weight
    //     base terms of the current size first).
    std::stable_sort(master.classes.begin(), master.classes.end(),
                     [](const ConstructorClass& a, const ConstructorClass& b) {
                         auto rank = [](const ConstructorClass& c) -> int {
                             if (c.arg_nts.empty()) return 0;
                             if (!c.is_zero_weight_recursive) return 1;
                             return 2;
                         };
                         const int ra = rank(a);
                         const int rb = rank(b);
                         if (ra != rb) return ra < rb;
                         if (a.weight != b.weight) return a.weight < b.weight;
                         return a.arg_nts.size() < b.arg_nts.size();
                     });
}

void SygusEnumerator::init_state() {
    caches_.clear();
    masters_.clear();
    top_cache_.reset();
    top_master_.reset();
    use_separate_top_master_ = false;
    reachable_nts_.clear();
    exhausted_ = false;

    if (grammar_.empty() || grammar_.start_nt >= grammar_.num_nonterminals()) {
        exhausted_ = true;
        return;
    }

    collect_reserved_names();

    const size_t n = grammar_.num_nonterminals();
    caches_.reserve(n);
    masters_.reserve(n);
    for (size_t i = 0; i < n; ++i) {
        caches_.push_back(std::make_unique<TermCache>());
        auto m = std::make_unique<TermEnumMaster>();
        m->nt = static_cast<NtId>(i);
        m->cache = caches_[i].get();
        build_classes_for_master(*m, static_cast<NtId>(i), false);
        masters_.push_back(std::move(m));
    }

    use_separate_top_master_ =
        !opts_.excluded_top_rules.empty() || !opts_.excluded_top_ops.empty();
    if (use_separate_top_master_) {
        top_cache_ = std::make_unique<TermCache>();
        top_master_ = std::make_unique<TermEnumMaster>();
        top_master_->nt = grammar_.start_nt;
        top_master_->cache = top_cache_.get();
        top_master_->is_top_virtual = true;
        build_classes_for_master(*top_master_, grammar_.start_nt, true);
    }

    // Compute minimum possible size lower bound per NT (shortest-path fixpoint).
    constexpr uint32_t kInf = std::numeric_limits<uint32_t>::max();
    for (size_t i = 0; i < n; ++i) {
        for (const auto& cls : masters_[i]->classes) {
            if (cls.arg_nts.empty()) {
                masters_[i]->min_possible_size =
                    std::min(masters_[i]->min_possible_size, cls.weight);
            }
        }
    }
    bool changed = true;
    while (changed) {
        changed = false;
        for (size_t i = 0; i < n; ++i) {
            for (const auto& cls : masters_[i]->classes) {
                if (cls.arg_nts.empty()) continue;
                uint64_t sum = cls.weight;
                bool ok = true;
                for (NtId c : cls.arg_nts) {
                    if (c >= n || masters_[c]->min_possible_size == kInf) {
                        ok = false;
                        break;
                    }
                    sum += masters_[c]->min_possible_size;
                    if (sum >= kInf) {
                        ok = false;
                        break;
                    }
                }
                if (ok && static_cast<uint32_t>(sum) < masters_[i]->min_possible_size) {
                    masters_[i]->min_possible_size = static_cast<uint32_t>(sum);
                    changed = true;
                }
            }
        }
    }

    // Compute NTs reachable from the active top master's classes.
    reachable_nts_.assign(n, false);
    std::vector<NtId> worklist;
    const TermEnumMaster& root_m =
        use_separate_top_master_ ? *top_master_ : *masters_[grammar_.start_nt];
    if (!use_separate_top_master_) {
        reachable_nts_[grammar_.start_nt] = true;
        worklist.push_back(grammar_.start_nt);
    } else {
        for (const auto& cls : root_m.classes) {
            for (NtId c : cls.arg_nts) {
                if (c < n && !reachable_nts_[c]) {
                    reachable_nts_[c] = true;
                    worklist.push_back(c);
                }
            }
        }
    }
    while (!worklist.empty()) {
        NtId cur = worklist.back();
        worklist.pop_back();
        for (const auto& cls : masters_[cur]->classes) {
            for (NtId c : cls.arg_nts) {
                if (c < n && !reachable_nts_[c]) {
                    reachable_nts_[c] = true;
                    worklist.push_back(c);
                }
            }
        }
    }
}

TermVariable* SygusEnumerator::mk_fresh_any_const_hole(Sort* sort) {
    const std::string prefix = opts_.any_const_hole_prefix + "_";
    while (true) {
        TermVariable* tv = th_.create_fresh_term_variable(prefix, sort->real_sort());
        if (reserved_var_names_.count(std::string(tv->name()))) continue;
        any_const_holes_.insert(tv);
        return tv;
    }
}

TermVariable* SygusEnumerator::mk_fresh_shape_hole(NtId nt) {
    Sort* sort = grammar_.nt(nt).sort;
    const std::string prefix = opts_.shape_hole_prefix + "_";
    while (true) {
        TermVariable* tv = th_.create_fresh_term_variable(prefix, sort->real_sort());
        if (reserved_var_names_.count(std::string(tv->name()))) continue;
        shape_hole_nt_[tv] = nt;
        return tv;
    }
}

Term* SygusEnumerator::freshen_child_any_const_holes(
    Term* child, std::unordered_set<TermVariable*>& used_holes) {
    if (!child || any_const_holes_.empty()) return child;
    std::vector<TermVariable*> child_holes;
    std::unordered_set<const TermVariable*> seen;
    collect_vars_preorder(child, [&](const TermVariable* v) { return any_const_holes_.count(v) > 0; },
                          child_holes, seen);
    if (child_holes.empty()) return child;

    std::unordered_map<TermVariable*, Term*> subst;
    for (TermVariable* h : child_holes) {
        if (!used_holes.insert(h).second) {
            TermVariable* fresh = mk_fresh_any_const_hole(h->sort());
            used_holes.insert(fresh);
            subst[h] = fresh;
        }
    }
    return subst.empty() ? child : substitute_term(th_, child, subst);
}

Term* SygusEnumerator::freshen_child_shape_holes(Term* child) {
    if (!child || shape_hole_nt_.empty()) return child;
    std::vector<TermVariable*> child_holes;
    std::unordered_set<const TermVariable*> seen;
    collect_vars_preorder(child, [&](const TermVariable* v) { return shape_hole_nt_.count(v) > 0; },
                          child_holes, seen);
    if (child_holes.empty()) return child;

    std::unordered_map<TermVariable*, Term*> subst;
    subst.reserve(child_holes.size() * 2 + 1);
    for (TermVariable* h : child_holes) {
        NtId h_nt = shape_hole_nt_[h];
        subst[h] = mk_fresh_shape_hole(h_nt);
    }
    return substitute_term(th_, child, subst);
}

Term* SygusEnumerator::canonicalize_for_dedup(Term* t) {
    if (!t) return nullptr;
    if (!opts_.enum_shapes && any_const_holes_.empty()) return t;

    auto get_canon_var = [&](bool is_shape, uint32_t tag, uint32_t pos, Sort* s) -> TermVariable* {
        uint64_t key = (static_cast<uint64_t>(is_shape ? 1u : 0u) << 63) |
                       (static_cast<uint64_t>(tag) << 31) | static_cast<uint64_t>(pos);
        auto it = canonical_dedup_vars_.find(key);
        if (it != canonical_dedup_vars_.end()) return it->second;
        std::string prefix = std::string(is_shape ? "__sygus_sh_" : "__sygus_ach_") +
                             std::to_string(tag) + "_" + std::to_string(pos);
        TermVariable* tv = th_.create_fresh_term_variable(prefix, s->real_sort());
        canonical_dedup_vars_[key] = tv;
        return tv;
    };

    if (opts_.enum_shapes) {
        std::vector<TermVariable*> holes;
        std::unordered_set<const TermVariable*> seen;
        collect_vars_preorder(
            t, [&](const TermVariable* v) { return shape_hole_nt_.count(v) > 0; }, holes, seen);
        if (holes.empty()) return t;
        std::unordered_map<NtId, uint32_t> nt_ctr;
        std::unordered_map<TermVariable*, Term*> subst;
        subst.reserve(holes.size() * 2 + 1);
        for (TermVariable* h : holes) {
            NtId h_nt = shape_hole_nt_[h];
            subst[h] = get_canon_var(true, h_nt, nt_ctr[h_nt]++, h->sort());
        }
        return substitute_term(th_, t, subst);
    }

    // AnyConstant hole canonicalization.
    bool has_ach = false;
    for (TermVariable* fv : t->free_vars()) {
        if (any_const_holes_.count(fv)) {
            has_ach = true;
            break;
        }
    }
    if (!has_ach) return t;

    std::vector<TermVariable*> holes;
    std::unordered_set<const TermVariable*> seen;
    collect_vars_preorder(
        t, [&](const TermVariable* v) { return any_const_holes_.count(v) > 0; }, holes, seen);
    if (holes.empty()) return t;

    std::unordered_map<uint32_t, uint32_t> sort_ctr;
    std::unordered_map<TermVariable*, Term*> subst;
    subst.reserve(holes.size() * 2 + 1);
    for (TermVariable* h : holes) {
        uint32_t sid = h->sort()->id();
        subst[h] = get_canon_var(false, sid, sort_ctr[sid]++, h->sort());
    }
    return substitute_term(th_, t, subst);
}

Term* SygusEnumerator::next_concrete_const(NtId /*nt*/, Sort* sort, ConcreteConstState& st) {
    if (st.exhausted || !sort) return nullptr;
    Sort* rs = sort->real_sort();

    if (rs->is_bool_sort()) {
        const uint64_t idx = st.next_idx++;
        if (idx == 0) return th_.true_term();
        if (idx == 1) return th_.false_term();
        st.exhausted = true;
        return nullptr;
    }

    if (rs->is_int_sort()) {
        const uint64_t idx = st.next_idx++;
        if (idx == 0) return th_.numeral(int64_t{0}, rs);
        const int64_t mag = static_cast<int64_t>((idx + 1) / 2);
        const int64_t val = (idx & 1u) ? mag : -mag;
        return th_.numeral(val, rs);
    }

    if (rs->is_real_sort()) {
        const uint64_t idx = st.next_idx++;
        if (idx == 0) return th_.constant(Rational::zero(), rs);
        if (st.real_neg_pending) {
            st.real_neg_pending = false;
            const uint64_t q = st.real_sum - st.real_p;
            Rational r = Rational::value_of(-static_cast<int64_t>(st.real_p),
                                            static_cast<int64_t>(q));
            // Advance to next coprime (p, q).
            ++st.real_p;
            return th_.constant(r, rs);
        }
        while (true) {
            if (st.real_p >= st.real_sum) {
                ++st.real_sum;
                st.real_p = 1;
            }
            const uint64_t p = st.real_p;
            const uint64_t q = st.real_sum - p;
            if (std::gcd(p, q) == 1) {
                st.real_neg_pending = true;
                return th_.constant(
                    Rational::value_of(static_cast<int64_t>(p), static_cast<int64_t>(q)), rs);
            }
            ++st.real_p;
        }
    }

    if (rs->is_bitvec_sort()) {
        const uint32_t w = rs->bitvec_width();
        if (w == 0) {
            st.exhausted = true;
            return nullptr;
        }
        if (w == 1) {
            const uint64_t idx = st.next_idx++;
            if (idx == 0) return th_.bitvec_const(BigInt::zero(), 1);
            if (idx == 1) return th_.bitvec_const(BigInt::one(), 1);
            st.exhausted = true;
            return nullptr;
        }
        if (w == 2) {
            // Exactly 4 distinct values: 0, 1, 3 (~0), 2 (minSigned).
            constexpr uint64_t kBv2[4] = {0, 1, 3, 2};
            const uint64_t idx = st.next_idx++;
            if (idx < 4) return th_.bitvec_const(BigInt(kBv2[idx]), 2);
            st.exhausted = true;
            return nullptr;
        }
        const BigInt all_ones = BigInt::pow2(w) - BigInt::one();
        const BigInt min_signed = BigInt::pow2(w - 1);
        const BigInt max_signed = min_signed - BigInt::one();
        if (!st.bv_specials_done) {
            const uint8_t step = st.bv_special_step++;
            if (step == 0) return th_.bitvec_const(BigInt::zero(), w);
            if (step == 1) return th_.bitvec_const(BigInt::one(), w);
            if (step == 2) return th_.bitvec_const(all_ones, w);
            if (step == 3) return th_.bitvec_const(min_signed, w);
            if (step == 4) {
                st.bv_specials_done = true;
                st.bv_seq = BigInt(2);
                return th_.bitvec_const(max_signed, w);
            }
        }
        while (st.bv_seq < all_ones) {
            BigInt v = st.bv_seq;
            st.bv_seq += BigInt::one();
            if (v == max_signed || v == min_signed) continue;
            return th_.bitvec_const(v, w);
        }
        st.exhausted = true;
        return nullptr;
    }

    if (rs->is_rm_sort()) {
        constexpr fp::RoundingMode kModes[5] = {
            fp::RoundingMode::RNE, fp::RoundingMode::RNA, fp::RoundingMode::RTP,
            fp::RoundingMode::RTN, fp::RoundingMode::RTZ,
        };
        const uint64_t idx = st.next_idx++;
        if (idx < 5) return th_.rm_const(kModes[idx]);
        st.exhausted = true;
        return nullptr;
    }

    if (rs->is_fp_sort()) {
        const uint32_t eb = rs->fp_exp_width();
        const uint32_t sb = rs->fp_sig_width();
        const BigInt one_bits = (BigInt::pow2(eb - 1) - BigInt::one()) << (sb - 1);
        const BigInt sign_bit = BigInt::pow2(eb + sb - 1);
        switch (st.fp_special_step) {
            case 0: ++st.fp_special_step; return th_.fp_pos_zero(eb, sb);
            case 1: ++st.fp_special_step; return th_.fp_neg_zero(eb, sb);
            case 2: ++st.fp_special_step; return th_.fp_const(one_bits, eb, sb);
            case 3: ++st.fp_special_step; return th_.fp_const(sign_bit | one_bits, eb, sb);
            case 4: ++st.fp_special_step; return th_.fp_pos_inf(eb, sb);
            case 5: ++st.fp_special_step; return th_.fp_neg_inf(eb, sb);
            case 6: ++st.fp_special_step; return th_.fp_nan(eb, sb);
            default: break;
        }
        const BigInt limit = BigInt::pow2(eb + sb);
        if (st.fp_seq < limit) {
            BigInt v = st.fp_seq;
            st.fp_seq += BigInt::one();
            return th_.fp_const(v, eb, sb);
        }
        st.exhausted = true;
        return nullptr;
    }

    if (rs->is_string_sort()) {
        static constexpr std::string_view kAlphabet = "abc012 A";
        constexpr uint64_t kBase = 8;
        if (st.str_len == 0) {
            st.str_len = 1;
            st.str_lex = 0;
            return th_.string_lit("");
        }
        std::string s(st.str_len, 'a');
        uint64_t v = st.str_lex;
        for (uint32_t i = st.str_len; i > 0; --i) {
            s[i - 1] = kAlphabet[static_cast<size_t>(v % kBase)];
            v /= kBase;
        }
        ++st.str_lex;
        uint64_t total = 1;
        for (uint32_t i = 0; i < st.str_len; ++i) total *= kBase;
        if (st.str_lex >= total) {
            ++st.str_len;
            st.str_lex = 0;
        }
        return th_.string_lit(s);
    }

    if (rs->is_finite_field_sort()) {
        const BigInt order = rs->ff_order();
        if (st.ff_seq < order) {
            BigInt v = st.ff_seq;
            st.ff_seq += BigInt::one();
            return th_.ff_const(v, order);
        }
        st.exhausted = true;
        return nullptr;
    }

    st.exhausted = true;
    return nullptr;
}

bool SygusEnumerator::should_prune_symmetry(const TermEnumMaster& master,
                                            const ConstructorClass& cls,
                                            const RuleProps& rp,
                                            std::span<Term* const> children,
                                            std::span<const size_t> child_indices,
                                            std::span<const uint8_t> child_has_ach) const noexcept {
    if (!opts_.enable_symmetry_breaking) return false;
    if (rp.op_name.empty()) return false;
    const std::string_view op = rp.op_name;
    const TermCache& lhs_cache = *master.cache;

    // Unary involutions & trivial unary identities.
    // Soundness guard: only prune f(x) -> target when `target` is already represented in lhs_cache.
    if (children.size() == 1) {
        Term* c0 = children[0];
        auto can_prune_involution = [&](Term* inner) -> bool {
            if (opts_.enum_shapes && cls.arg_nts[0] == master.nt) return true;
            return lhs_cache.contains_term(inner);
        };
        if (op == smtlib::NOT && is_app_of(c0, smtlib::NOT, 1)) {
            return can_prune_involution(c0->as_app()->param(0));
        }
        if (op == smtlib::MINUS) {
            if (is_app_of(c0, smtlib::MINUS, 1)) {
                return can_prune_involution(c0->as_app()->param(0));
            }
            if (!opts_.enum_shapes && is_numeric_zero(c0)) {
                return lhs_cache.has_numeric_zero;
            }
        }
        if (op == smtlib::BVNOT && is_app_of(c0, smtlib::BVNOT, 1)) {
            return can_prune_involution(c0->as_app()->param(0));
        }
        if (op == smtlib::BVNEG) {
            if (is_app_of(c0, smtlib::BVNEG, 1)) {
                return can_prune_involution(c0->as_app()->param(0));
            }
            if (!opts_.enum_shapes && is_bv_zero(c0)) {
                return lhs_cache.has_bv_zero;
            }
        }
        if (op == smtlib::FP_NEG && is_app_of(c0, smtlib::FP_NEG, 1)) {
            return can_prune_involution(c0->as_app()->param(0));
        }
        if (op == smtlib::FP_ABS && is_app_of(c0, smtlib::FP_ABS, 1)) {
            return can_prune_involution(c0);
        }
        if (op == smtlib::ABS && is_app_of(c0, smtlib::ABS, 1)) {
            return can_prune_involution(c0);
        }
        return false;
    }

    // Binary associative & trivial identity pruning.
    if (children.size() == 2) {
        Term* c0 = children[0];
        Term* c1 = children[1];
        const bool same_concrete = (c0 == c1) && !child_has_ach[0] && !child_has_ach[1];

        // Associativity symmetry breaking:
        //  - Commutative + associative (with idx0 <= idx1 enforced in the tuple generator):
        //    canonical form is a right-nested index-sorted chain a op (b op c).
        //    Skip left-nested ((a op b) op c) and out-of-order chains where idx0 > min(idx(b), idx(c)).
        //  - Non-commutative associative (e.g., str.++):
        //    canonical form is left-nested ((a ++ b) ++ c); skip right-nested (a ++ (b ++ c)).
        if (rp.is_associative) {
            if (rp.is_commutative) {
                if (is_app_of(c0, op, 2)) return true;
                if (is_app_of(c1, op, 2)) {
                    const auto* app1 = c1->as_app();
                    const TermCache& tc = *caches_[cls.arg_nts[1]];
                    auto it0 = tc.term_to_idx.find(app1->param(0));
                    auto it1 = tc.term_to_idx.find(app1->param(1));
                    if (it0 != tc.term_to_idx.end() && it1 != tc.term_to_idx.end()) {
                        const size_t min_inner = std::min(it0->second, it1->second);
                        if (child_indices[0] > min_inner) return true;
                    }
                }
            } else {
                if (is_app_of(c1, op, 2)) return true;
            }
        }

        // Trivial identities (disabled in Shape mode because cached holes are freshened per arg).
        // Each identity prune verifies the simplified target is already present in lhs_cache
        // so restricted/template grammars never lose reachable semantics.
        if (opts_.enum_shapes) return false;

        if (op == smtlib::PLUS) {
            return (is_numeric_zero(c0) && lhs_cache.contains_term(c1)) ||
                   (is_numeric_zero(c1) && lhs_cache.contains_term(c0));
        }
        if (op == smtlib::MINUS) {
            return (same_concrete && lhs_cache.has_numeric_zero) ||
                   (is_numeric_zero(c1) && lhs_cache.contains_term(c0));
        }
        if (op == smtlib::MUL) {
            if ((is_numeric_zero(c0) || is_numeric_zero(c1)) && lhs_cache.has_numeric_zero) {
                return true;
            }
            return (is_numeric_one(c0) && lhs_cache.contains_term(c1)) ||
                   (is_numeric_one(c1) && lhs_cache.contains_term(c0));
        }
        if (op == smtlib::DIVIDE || op == smtlib::DIV) {
            return is_numeric_zero(c1) || (is_numeric_one(c1) && lhs_cache.contains_term(c0));
        }
        if (op == smtlib::MOD) {
            return is_numeric_zero(c1) || (is_numeric_one(c1) && lhs_cache.has_numeric_zero);
        }
        if (op == smtlib::EQUALS || op == smtlib::LEQ || op == smtlib::GEQ ||
            op == smtlib::BVULE || op == smtlib::BVUGE ||
            op == smtlib::BVSLE || op == smtlib::BVSGE) {
            return same_concrete && lhs_cache.has_true;
        }
        if (op == smtlib::DISTINCT || op == smtlib::LT || op == smtlib::GT ||
            op == smtlib::BVULT || op == smtlib::BVUGT ||
            op == smtlib::BVSLT || op == smtlib::BVSGT) {
            return same_concrete && lhs_cache.has_false;
        }
        if (op == smtlib::AND) {
            Term* tt = th_.true_term();
            Term* ff = th_.false_term();
            if (same_concrete && lhs_cache.contains_term(c0)) return true;
            if ((c0 == ff || c1 == ff) && lhs_cache.has_false) return true;
            return (c0 == tt && lhs_cache.contains_term(c1)) ||
                   (c1 == tt && lhs_cache.contains_term(c0));
        }
        if (op == smtlib::OR) {
            Term* tt = th_.true_term();
            Term* ff = th_.false_term();
            if (same_concrete && lhs_cache.contains_term(c0)) return true;
            if ((c0 == tt || c1 == tt) && lhs_cache.has_true) return true;
            return (c0 == ff && lhs_cache.contains_term(c1)) ||
                   (c1 == ff && lhs_cache.contains_term(c0));
        }
        if (op == smtlib::XOR) {
            Term* ff = th_.false_term();
            if (same_concrete && lhs_cache.has_false) return true;
            return (c0 == ff && lhs_cache.contains_term(c1)) ||
                   (c1 == ff && lhs_cache.contains_term(c0));
        }
        if (op == smtlib::IMPLIES) {
            Term* tt = th_.true_term();
            Term* ff = th_.false_term();
            if ((same_concrete || c0 == ff || c1 == tt) && lhs_cache.has_true) return true;
            return c0 == tt && lhs_cache.contains_term(c1);
        }
        if (op == smtlib::BVADD) {
            return (is_bv_zero(c0) && lhs_cache.contains_term(c1)) ||
                   (is_bv_zero(c1) && lhs_cache.contains_term(c0));
        }
        if (op == smtlib::BVSUB) {
            return (same_concrete && lhs_cache.has_bv_zero) ||
                   (is_bv_zero(c1) && lhs_cache.contains_term(c0));
        }
        if (op == smtlib::BVMUL) {
            if ((is_bv_zero(c0) || is_bv_zero(c1)) && lhs_cache.has_bv_zero) return true;
            return (is_bv_one(c0) && lhs_cache.contains_term(c1)) ||
                   (is_bv_one(c1) && lhs_cache.contains_term(c0));
        }
        if (op == smtlib::BVAND) {
            if (same_concrete && lhs_cache.contains_term(c0)) return true;
            if ((is_bv_zero(c0) || is_bv_zero(c1)) && lhs_cache.has_bv_zero) return true;
            return (is_bv_all_ones(c0) && lhs_cache.contains_term(c1)) ||
                   (is_bv_all_ones(c1) && lhs_cache.contains_term(c0));
        }
        if (op == smtlib::BVOR) {
            if (same_concrete && lhs_cache.contains_term(c0)) return true;
            if ((is_bv_all_ones(c0) || is_bv_all_ones(c1)) && lhs_cache.has_bv_all_ones) {
                return true;
            }
            return (is_bv_zero(c0) && lhs_cache.contains_term(c1)) ||
                   (is_bv_zero(c1) && lhs_cache.contains_term(c0));
        }
        if (op == smtlib::BVXOR) {
            if (same_concrete && lhs_cache.has_bv_zero) return true;
            return (is_bv_zero(c0) && lhs_cache.contains_term(c1)) ||
                   (is_bv_zero(c1) && lhs_cache.contains_term(c0));
        }
        if (op == smtlib::BVSHL || op == smtlib::BVLSHR || op == smtlib::BVASHR) {
            return (is_bv_zero(c0) && lhs_cache.has_bv_zero) ||
                   (is_bv_zero(c1) && lhs_cache.contains_term(c0));
        }
        if (op == smtlib::STR_CONCAT) {
            return (is_empty_string(c0) && lhs_cache.contains_term(c1)) ||
                   (is_empty_string(c1) && lhs_cache.contains_term(c0));
        }
        return false;
    }

    // Ternary ITE identities.
    if (children.size() == 3 && rp.is_ite && !opts_.enum_shapes) {
        Term* cond = children[0];
        Term* tbr = children[1];
        Term* ebr = children[2];
        if (tbr == ebr && !child_has_ach[1] && !child_has_ach[2] && lhs_cache.contains_term(tbr)) {
            return true;
        }
        if (cond == th_.true_term() && lhs_cache.contains_term(tbr)) return true;
        if (cond == th_.false_term() && lhs_cache.contains_term(ebr)) return true;
    }
    return false;
}

std::pair<size_t, size_t> SygusEnumerator::slice_for_size(NtId nt, uint32_t sz) const noexcept {
    if (nt >= caches_.size()) return {0, 0};
    return caches_[nt]->slice(sz);
}

void SygusEnumerator::ensure_nt_size(NtId nt, uint32_t target_size) {
    if (nt >= masters_.size()) return;
    TermEnumMaster& m = *masters_[nt];
    if (m.exhausted || m.in_progress) return;
    if (m.cache->completed_sizes() > target_size) return;

    while (!m.exhausted && m.cache->completed_sizes() <= target_size) {
        uint32_t sz = 0;
        Term* produced = master_step_one(m, sz);
        if (!produced) {
            // Either exhausted, blocked by re-entrancy, or finished target_size.
            if (m.curr_size > target_size || m.exhausted) break;
        }
    }
}

bool SygusEnumerator::can_master_produce_at_or_above(TermEnumMaster& master, uint32_t next_size) {
    if (opts_.max_size > 0 && next_size > opts_.max_size) return false;

    const size_t n = masters_.size();

    auto class_directly_fireable = [&](const TermEnumMaster& m, const ConstructorClass& cls,
                                       uint32_t min_sz,
                                       const std::vector<bool>& can_grow) -> bool {
        if (cls.arg_nts.empty()) {
            if (cls.weight >= min_sz) return true;
            if (cls.has_concrete_any_const && !m.cc_state.exhausted) return true;
            return false;
        }
        uint64_t max_sum = cls.weight;
        bool any_child_grows = false;
        for (NtId c : cls.arg_nts) {
            if (c >= n) return false;
            const bool c_nonempty = caches_[c]->has_any_term;
            const bool c_grows = can_grow[c];
            if (!c_nonempty && !c_grows) return false;
            if (c_grows) any_child_grows = true;
            if (c_nonempty) max_sum += caches_[c]->max_nonempty_size;
        }
        return any_child_grows || max_sum >= min_sz;
    };

    // Fast path: check if `master` already has a directly fireable class using current caches.
    {
        std::vector<bool> none_growing(n, false);
        for (const auto& cls : master.classes) {
            if (class_directly_fireable(master, cls, next_size, none_growing)) {
                return true;
            }
        }
    }

    // Before declaring exhaustion, ensure every reachable NT has materialized sizes < next_size
    // so we don't miss lazily unexpanded child NTs (e.g., Bool for ITE at small sizes).
    if (next_size > 0) {
        const uint32_t prep_target = next_size - 1;
        for (size_t i = 0; i < n; ++i) {
            if (!reachable_nts_[i]) continue;
            if (!master.is_top_virtual && i == master.nt) continue;
            if (masters_[i]->in_progress || masters_[i]->exhausted) continue;
            if (caches_[i]->completed_sizes() <= prep_target) {
                ensure_nt_size(static_cast<NtId>(i), prep_target);
            }
        }
    }

    // Exact dynamic exhaustion fixpoint:
    // Compute the set of reachable NTs that can still produce at least one term at size >= next_size.
    std::vector<bool> can_grow(n, false);
    bool changed = true;
    while (changed) {
        changed = false;
        for (size_t i = 0; i < n; ++i) {
            if (!reachable_nts_[i] || can_grow[i]) continue;
            const TermEnumMaster& m = *masters_[i];
            if (m.exhausted) continue;
            for (const auto& cls : m.classes) {
                if (class_directly_fireable(m, cls, next_size, can_grow)) {
                    can_grow[i] = true;
                    changed = true;
                    break;
                }
            }
        }
    }

    if (!master.is_top_virtual) {
        return can_grow[master.nt];
    }
    for (const auto& cls : master.classes) {
        if (class_directly_fireable(master, cls, next_size, can_grow)) {
            return true;
        }
    }
    return false;
}

bool SygusEnumerator::passes_filter(NtId nt, Term* canon, Term* dedup_key) {
    if (!opts_.filter) return true;
    if (use_separate_top_master_ && nt == grammar_.start_nt) {
        auto it = start_filter_memo_.find(dedup_key);
        if (it != start_filter_memo_.end()) return it->second;
        bool ok = opts_.filter(nt, canon);
        start_filter_memo_.emplace(dedup_key, ok);
        return ok;
    }
    return opts_.filter(nt, canon);
}

Term* SygusEnumerator::master_step_one(TermEnumMaster& master, uint32_t& out_size) {
    if (master.exhausted || master.in_progress) return nullptr;

    struct InProgressGuard {
        bool& flag;
        explicit InProgressGuard(bool& f) : flag(f) { flag = true; }
        ~InProgressGuard() { flag = false; }
    } guard(master.in_progress);

    const bool is_root_master =
        use_separate_top_master_ ? master.is_top_virtual : (master.nt == grammar_.start_nt);

    while (true) {
        if (opts_.max_size > 0 && master.curr_size > opts_.max_size) {
            master.exhausted = true;
            return nullptr;
        }

        while (master.class_idx < master.classes.size()) {
            const ConstructorClass& cls = master.classes[master.class_idx];

            // Initialize slave for this class at master.curr_size if not active.
            if (!master.slave_active) {
                master.slave.reset();
                master.slave.curr_size = master.curr_size;
                if (cls.arg_nts.empty()) {
                    const bool fire_normal = (master.curr_size == cls.weight);
                    const bool fire_concrete =
                        cls.has_concrete_any_const && master.curr_size >= cls.weight &&
                        !master.cc_state.exhausted;
                    if (!fire_normal && !fire_concrete) {
                        ++master.class_idx;
                        continue;
                    }
                    master.slave.is_nullary = true;
                    master.slave_active = true;
                } else {
                    if (master.curr_size < cls.weight) {
                        ++master.class_idx;
                        continue;
                    }
                    const uint32_t rem = master.curr_size - cls.weight;

                    // Compute tight child size lower-bound sum to prune impossible sizes
                    // and avoid over-generating child NTs.
                    uint64_t total_min = 0;
                    bool feasible = true;
                    for (NtId c : cls.arg_nts) {
                        if (c >= masters_.size() ||
                            masters_[c]->min_possible_size == std::numeric_limits<uint32_t>::max()) {
                            feasible = false;
                            break;
                        }
                        total_min += masters_[c]->min_possible_size;
                        if (total_min > rem) {
                            feasible = false;
                            break;
                        }
                    }
                    if (!feasible) {
                        ++master.class_idx;
                        continue;
                    }

                    // Ensure every child NT has completed all sizes it could possibly use here.
                    for (NtId c : cls.arg_nts) {
                        const uint64_t other_min = total_min - masters_[c]->min_possible_size;
                        const uint32_t max_child_sz = static_cast<uint32_t>(rem - other_min);
                        if (caches_[c]->completed_sizes() <= max_child_sz) {
                            ensure_nt_size(c, max_child_sz);
                        }
                    }

                    master.slave.is_nullary = false;
                    master.slave.rem_size = rem;
                    if (!master.slave.advance_partition(cls, caches_)) {
                        ++master.class_idx;
                        continue;
                    }
                    master.slave.rule_pos = 0;
                    master.slave.has_tuple = false;
                    master.slave_active = true;
                }
            }

            // Step the active slave until it produces a surviving term or completes.
            if (master.slave.is_nullary) {
                while (master.slave.nullary_rule_pos < cls.rules.size()) {
                    const RuleProps& rp = cls.rules[master.slave.nullary_rule_pos];
                    Term* raw = nullptr;
                    bool produced_ach = false;

                    if (rp.is_virtual_shape_hole) {
                        ++master.slave.nullary_rule_pos;
                        if (master.curr_size != cls.weight) continue;
                        raw = mk_fresh_shape_hole(master.nt);
                    } else if (rp.is_any_const) {
                        if (opts_.enum_any_const_holes) {
                            ++master.slave.nullary_rule_pos;
                            if (master.curr_size != cls.weight) continue;
                            raw = mk_fresh_any_const_hole(grammar_.nt(master.nt).sort);
                            produced_ach = true;
                        } else {
                            const uint32_t budget =
                                std::max<uint32_t>(1, opts_.any_const_per_size_budget);
                            if (master.slave.any_const_emitted_this_size >= budget ||
                                master.cc_state.exhausted) {
                                master.slave.any_const_emitted_this_size = 0;
                                ++master.slave.nullary_rule_pos;
                                continue;
                            }
                            raw = next_concrete_const(master.nt, grammar_.nt(master.nt).sort,
                                                      master.cc_state);
                            if (!raw) {
                                master.slave.any_const_emitted_this_size = 0;
                                ++master.slave.nullary_rule_pos;
                                continue;
                            }
                            ++master.slave.any_const_emitted_this_size;
                        }
                    } else {
                        ++master.slave.nullary_rule_pos;
                        if (master.curr_size != cls.weight) continue;
                        const GrammarRule& rule = grammar_.nt(master.nt).rules[rp.rule_idx];
                        raw = SygusGrammar::instantiate_rule(th_, rule, {});
                    }

                    if (!raw) continue;
                    ++stats_.candidates_generated;

                    Term* canon = opts_.rewriter ? opts_.rewriter(raw) : raw;
                    if (!canon) continue;

                    Term* dedup_key = canonicalize_for_dedup(canon);
                    if (!master.cache->seen_rewritten.insert(dedup_key).second) {
                        ++stats_.pruned_rewriter_dedup;
                        continue;
                    }
                    if (!passes_filter(master.nt, canon, dedup_key)) {
                        ++stats_.pruned_filter;
                        continue;
                    }
                    master.cache->record(canon, master.curr_size, produced_ach);
                    out_size = master.curr_size;
                    return canon;
                }
                master.slave_active = false;
                ++master.class_idx;
            } else {
                // Compound slave: iterate (partition -> rule -> child tuple).
                const size_t k = cls.arg_nts.size();
                std::vector<Term*> raw_children(k);
                std::vector<uint8_t> child_has_ach(k, 0);

                while (master.slave.has_partition) {
                    while (master.slave.rule_pos < cls.rules.size()) {
                        if (!master.slave.has_tuple) {
                            if (!master.slave.init_tuple_for_rule(
                                    cls, master.slave.rule_pos, opts_.enable_symmetry_breaking)) {
                                ++master.slave.rule_pos;
                                continue;
                            }
                        } else {
                            if (!master.slave.advance_tuple(
                                    cls, master.slave.rule_pos, opts_.enable_symmetry_breaking)) {
                                ++master.slave.rule_pos;
                                continue;
                            }
                        }

                        const RuleProps& rp = cls.rules[master.slave.rule_pos];
                        uint32_t ach_children = 0;
                        for (size_t i = 0; i < k; ++i) {
                            const TermCache& ctc = *caches_[cls.arg_nts[i]];
                            const size_t idx = master.slave.child_indices[i];
                            raw_children[i] = ctc.terms[idx];
                            child_has_ach[i] = ctc.term_has_ach[idx];
                            if (child_has_ach[i]) ++ach_children;
                        }

                        ++stats_.candidates_generated;

                        if (should_prune_symmetry(master, cls, rp, raw_children,
                                                  master.slave.child_indices, child_has_ach)) {
                            ++stats_.pruned_symmetry;
                            continue;
                        }

                        // Freshen holes when needed to keep Shape holes strictly linear
                        // and AnyConstant holes independent across sibling subterms.
                        if (opts_.enum_shapes) {
                            for (size_t i = 0; i < k; ++i) {
                                raw_children[i] = freshen_child_shape_holes(raw_children[i]);
                            }
                        } else if (ach_children >= 2) {
                            std::unordered_set<TermVariable*> used_holes;
                            for (size_t i = 0; i < k; ++i) {
                                if (caches_[cls.arg_nts[i]]
                                        ->term_has_ach[master.slave.child_indices[i]]) {
                                    raw_children[i] =
                                        freshen_child_any_const_holes(raw_children[i], used_holes);
                                }
                            }
                        }

                        const GrammarRule& rule = grammar_.nt(master.nt).rules[rp.rule_idx];
                        Term* raw = SygusGrammar::instantiate_rule(th_, rule, raw_children);
                        if (!raw) continue;

                        Term* canon = opts_.rewriter ? opts_.rewriter(raw) : raw;
                        if (!canon) continue;

                        Term* dedup_key = canonicalize_for_dedup(canon);
                        if (!master.cache->seen_rewritten.insert(dedup_key).second) {
                            ++stats_.pruned_rewriter_dedup;
                            continue;
                        }
                        if (!passes_filter(master.nt, canon, dedup_key)) {
                            ++stats_.pruned_filter;
                            continue;
                        }

                        bool canon_has_ach = false;
                        if (ach_children > 0 && !any_const_holes_.empty()) {
                            for (TermVariable* fv : canon->free_vars()) {
                                if (any_const_holes_.count(fv)) {
                                    canon_has_ach = true;
                                    break;
                                }
                            }
                        }
                        master.cache->record(canon, master.curr_size, canon_has_ach);
                        out_size = master.curr_size;
                        return canon;
                    }

                    // Move to next size partition for this ConstructorClass.
                    master.slave.rule_pos = 0;
                    master.slave.has_tuple = false;
                    master.slave.advance_partition(cls, caches_);
                }
                master.slave_active = false;
                ++master.class_idx;
            }
        }

        // All classes at master.curr_size finished: finalize size bucket in TermCache.
        master.cache->size_starts.push_back(master.cache->terms.size());
        ++master.curr_size;
        master.class_idx = 0;
        master.slave_active = false;

        if (!is_root_master) {
            // Child NT returns control to ensure_nt_size after completing each size level.
            return nullptr;
        }

        if (opts_.max_size > 0 && master.curr_size > opts_.max_size) {
            master.exhausted = true;
            return nullptr;
        }

        if (!can_master_produce_at_or_above(master, master.curr_size)) {
            master.exhausted = true;
            return nullptr;
        }
    }
}

Term* SygusEnumerator::next() {
    if (exhausted_) return nullptr;

    TermEnumMaster* root_m =
        use_separate_top_master_ ? top_master_.get() : masters_[grammar_.start_nt].get();
    TermCache* root_c = root_m->cache;

    if (top_cursor_ < root_c->terms.size()) {
        Term* t = root_c->terms[top_cursor_];
        last_emitted_size_ = root_c->term_sizes[top_cursor_];
        ++top_cursor_;
        ++stats_.terms_emitted;
        return t;
    }

    uint32_t sz = 0;
    Term* t = master_step_one(*root_m, sz);
    if (!t) {
        exhausted_ = true;
        return nullptr;
    }

    top_cursor_ = root_c->terms.size();
    last_emitted_size_ = sz;
    ++stats_.terms_emitted;
    return t;
}

bool SygusEnumerator::is_any_const_hole(const TermVariable* v) const noexcept {
    return v && any_const_holes_.count(v) > 0;
}

bool SygusEnumerator::is_shape_hole(const TermVariable* v) const noexcept {
    return v && shape_hole_nt_.count(v) > 0;
}

NtId SygusEnumerator::shape_hole_nt(const TermVariable* v) const noexcept {
    if (!v) return kInvalidNt;
    auto it = shape_hole_nt_.find(v);
    return (it != shape_hole_nt_.end()) ? it->second : kInvalidNt;
}

std::vector<TermVariable*> SygusEnumerator::collect_any_const_holes(const Term* t) const {
    std::vector<TermVariable*> out;
    if (!t || any_const_holes_.empty()) return out;
    std::unordered_set<const TermVariable*> seen;
    collect_vars_preorder(
        t, [&](const TermVariable* v) { return any_const_holes_.count(v) > 0; }, out, seen);
    return out;
}

std::vector<TermVariable*> SygusEnumerator::collect_shape_holes(const Term* t) const {
    std::vector<TermVariable*> out;
    if (!t || shape_hole_nt_.empty()) return out;
    std::unordered_set<const TermVariable*> seen;
    collect_vars_preorder(
        t, [&](const TermVariable* v) { return shape_hole_nt_.count(v) > 0; }, out, seen);
    return out;
}

std::span<Term* const> SygusEnumerator::cached_terms(NtId nt) const noexcept {
    if (nt >= caches_.size()) return {};
    return caches_[nt]->terms;
}

} // namespace helix::sygus
