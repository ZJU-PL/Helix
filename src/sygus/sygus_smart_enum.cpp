#include "sygus/sygus_smart_enum.hpp"

#include "logic/bigint.hpp"
#include "logic/exceptions.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_translator.hpp"
#include "logic/term_utils.hpp"
#include "option/option_map.hpp"
#include "smtlib2/helix_solver.hpp"
#include "sygus/sygus_eval.hpp"
#include "sygus/sygus_grammar_norm.hpp"
#include "util/logger.hpp"

#include <algorithm>
#include <array>
#include <limits>
#include <unordered_map>
#include <unordered_set>

namespace helix::sygus {

namespace {

constexpr uint32_t kInfSize = std::numeric_limits<uint32_t>::max() / 4;
constexpr uint32_t kHardMaxSlotBudget = 64;

enum class ConstTag : uint8_t { NONE = 0, ZERO, ONE, TRUE_VAL, FALSE_VAL, EMPTY_STR };
constexpr uint8_t kHasZero = 1u << 0;
constexpr uint8_t kHasTrue = 1u << 1;
constexpr uint8_t kHasFalse = 1u << 2;
constexpr uint8_t kHasAnyConst = 1u << 3;

bool is_concrete_const_sort(const Sort* s) noexcept {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    return rs->is_bool_sort() || rs->is_int_sort() || rs->is_real_sort() ||
           rs->is_bitvec_sort() || rs->is_string_sort() ||
           rs->is_fp_sort() || rs->is_rm_sort();
}

bool is_supported_sort(const Sort* s) noexcept {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    if (is_concrete_const_sort(rs)) return true;
    if (rs->is_array_sort()) {
        return rs->args().size() == 2 &&
               is_supported_sort(rs->args()[0]) &&
               is_supported_sort(rs->args()[1]);
    }
    return !rs->is_internal() && !rs->is_datatype_sort() && !rs->is_parametric() &&
           !rs->is_reglan_sort() && !rs->is_finite_field_sort();
}

// Generic DAG walker returning false as soon as `visit(t)` returns false.
template <typename Fn>
bool walk_term(const Term* root, Fn&& visit) {
    if (!root) return true;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (!visit(t)) return false;
        switch (t->kind()) {
            case TermKind::Application:
                for (Term* p : t->as_app()->parameters()) stk.push_back(p);
                break;
            case TermKind::Annotated: stk.push_back(t->as_annot()->subterm()); break;
            case TermKind::Let:
                for (Term* v : t->as_let()->values()) stk.push_back(v);
                stk.push_back(t->as_let()->subterm());
                break;
            case TermKind::Quantified: stk.push_back(t->as_quant()->subformula()); break;
            case TermKind::Lambda: stk.push_back(t->as_lambda()->subterm()); break;
            case TermKind::Match:
                stk.push_back(t->as_match()->data_term());
                for (const auto& c : t->as_match()->cases()) stk.push_back(c.body);
                break;
            default: break;
        }
    }
    return true;
}

bool term_is_supported_rec(const Term* root,
                           std::unordered_set<const FunctionSymbol*>& visited_defs) {
    return walk_term(root, [&](const Term* t) {
        if (!is_supported_sort(t->sort())) return false;
        if (t->is_quantified() || t->is_lambda() || t->is_match()) return false;
        if (t->is_application()) {
            const FunctionSymbol* fn = t->as_app()->function();
            if (fn->is_constructor() || fn->is_selector() || fn->is_tester()) return false;
            if (fn->is_defined() && fn->definition() && visited_defs.insert(fn).second) {
                if (!term_is_supported_rec(fn->definition(), visited_defs)) return false;
            }
        }
        return true;
    });
}

bool term_is_supported(const Term* root) {
    std::unordered_set<const FunctionSymbol*> visited_defs;
    return term_is_supported_rec(root, visited_defs);
}

bool term_is_ground_constant_safe(const Term* root) {
    if (!root || !root->free_vars().empty()) return false;
    return walk_term(root, [](const Term* t) {
        if (t->is_quantified() || t->is_lambda() || t->is_match() || t->is_let()) return false;
        if (t->is_application()) {
            const FunctionSymbol* fn = t->as_app()->function();
            if (fn->is_model_value() || (fn->is_uninterpreted() && !fn->is_defined()) ||
                fn->name().starts_with("@")) {
                return false;
            }
        }
        return true;
    });
}

bool is_commutative_op(std::string_view op) noexcept {
    return op == smtlib::AND || op == smtlib::OR || op == smtlib::XOR || op == smtlib::EQUALS ||
           op == smtlib::PLUS || op == smtlib::MUL || op == smtlib::BVAND || op == smtlib::BVOR ||
           op == smtlib::BVXOR || op == smtlib::BVADD || op == smtlib::BVMUL ||
           op == smtlib::BVNAND || op == smtlib::BVNOR || op == smtlib::BVXNOR || op == smtlib::BVCOMP;
}

bool is_associative_op(std::string_view op) noexcept {
    return op == smtlib::PLUS || op == smtlib::MUL || op == smtlib::AND || op == smtlib::OR ||
           op == smtlib::XOR || op == smtlib::BVADD || op == smtlib::BVMUL || op == smtlib::BVAND ||
           op == smtlib::BVOR || op == smtlib::BVXOR || op == smtlib::STR_CONCAT;
}

bool is_total_builtin_op(std::string_view op) noexcept {
    return op == smtlib::PLUS || op == smtlib::MINUS || op == smtlib::MUL || op == smtlib::ABS ||
           op == smtlib::LT || op == smtlib::LEQ || op == smtlib::GT || op == smtlib::GEQ ||
           op == smtlib::EQUALS || op == smtlib::DISTINCT ||
           op == smtlib::AND || op == smtlib::OR || op == smtlib::XOR || op == smtlib::NOT ||
           op == smtlib::IMPLIES || op == smtlib::ITE ||
           op == smtlib::BVADD || op == smtlib::BVSUB || op == smtlib::BVMUL ||
           op == smtlib::BVAND || op == smtlib::BVOR || op == smtlib::BVXOR ||
           op == smtlib::BVNAND || op == smtlib::BVNOR || op == smtlib::BVXNOR ||
           op == smtlib::BVNEG || op == smtlib::BVNOT || op == smtlib::BVCOMP ||
           op == smtlib::BVSHL || op == smtlib::BVLSHR || op == smtlib::BVASHR ||
           op == smtlib::BVULT || op == smtlib::BVULE || op == smtlib::BVUGT || op == smtlib::BVUGE ||
           op == smtlib::BVSLT || op == smtlib::BVSLE || op == smtlib::BVSGT || op == smtlib::BVSGE ||
           op == smtlib::CONCAT || op == smtlib::EXTRACT ||
           op == smtlib::ZERO_EXTEND || op == smtlib::SIGN_EXTEND ||
           op == smtlib::STR_CONCAT || op == smtlib::STR_LEN ||
           op == smtlib::STR_PREFIXOF || op == smtlib::STR_SUFFIXOF ||
           op == smtlib::STR_CONTAINS || op == smtlib::STR_REPLACE ||
           op == smtlib::STR_SUBSTR || op == smtlib::STR_INDEXOF || op == smtlib::STR_AT;
}

ConstTag classify_rule_const(const GrammarRule& r) {
    if (r.kind == GrammarRule::Kind::OP_APP && r.arg_nts.empty()) {
        if (r.effective_op_name() == smtlib::TRUE_SYM) return ConstTag::TRUE_VAL;
        if (r.effective_op_name() == smtlib::FALSE_SYM) return ConstTag::FALSE_VAL;
        return ConstTag::NONE;
    }
    if (r.kind != GrammarRule::Kind::CONSTANT || !r.payload) return ConstTag::NONE;
    ConcreteValue cv = SygusEvaluator::from_term_static(r.payload);
    if (!cv.is_valid()) return ConstTag::NONE;
    if (cv.is_bool()) return cv.as_bool() ? ConstTag::TRUE_VAL : ConstTag::FALSE_VAL;
    if (cv.is_int64()) return cv.as_i64() == 0 ? ConstTag::ZERO : (cv.as_i64() == 1 ? ConstTag::ONE : ConstTag::NONE);
    if (cv.is_real()) return cv.as_real().is_zero() ? ConstTag::ZERO : (cv.as_real() == Rational::one() ? ConstTag::ONE : ConstTag::NONE);
    if (cv.is_fast_bv()) return cv.bv_u64() == 0 ? ConstTag::ZERO : (cv.bv_u64() == 1 ? ConstTag::ONE : ConstTag::NONE);
    if (cv.is_big_bv()) {
        BigInt b = cv.bv_bigint();
        return b.is_zero() ? ConstTag::ZERO : (b == BigInt::one() ? ConstTag::ONE : ConstTag::NONE);
    }
    return (cv.is_string() && cv.as_string().empty()) ? ConstTag::EMPTY_STR : ConstTag::NONE;
}

// Flattened rule metadata and exact derivable-size DP for one normalized grammar.
struct FlatRule {
    NtId nt = 0;
    size_t local_idx = 0;
    int32_t var_param_idx = -1;
    ConstTag const_tag = ConstTag::NONE;
};

struct GrammarInfo {
    const SynthFunDecl* sf = nullptr;
    std::vector<FlatRule> flat_rules;
    std::vector<std::vector<uint32_t>> nt_flat_rules;
    std::vector<uint32_t> min_size, max_tree_size;
    std::vector<uint8_t> nt_const_mask;
    std::vector<std::vector<uint8_t>> can_derive;
    uint32_t max_computed_sz = 0;
    bool is_finite = false;
    bool is_acyclic = false;

    const GrammarRule& rule(uint32_t fid) const {
        return sf->grammar.nt(flat_rules[fid].nt).rules[flat_rules[fid].local_idx];
    }

    void init(const SynthFunDecl& decl) {
        sf = &decl;
        const auto& g = decl.grammar;
        const size_t n = g.num_nonterminals();
        is_finite = g.is_finite();
        nt_flat_rules.assign(n, {});
        nt_const_mask.assign(n, 0);

        for (NtId nt = 0; nt < n; ++nt) {
            const auto& rules = g.nt(nt).rules;
            for (size_t ri = 0; ri < rules.size(); ++ri) {
                const auto& r = rules[ri];
                FlatRule fr{nt, ri, -1, classify_rule_const(r)};
                if (r.kind == GrammarRule::Kind::VAR) {
                    for (size_t pi = 0; pi < decl.params.size(); ++pi)
                        if (decl.params[pi] == r.payload) { fr.var_param_idx = static_cast<int32_t>(pi); break; }
                }
                if (r.kind == GrammarRule::Kind::ANY_CONSTANT) {
                    Sort* rs = g.nt(nt).sort->real_sort();
                    if (is_concrete_const_sort(rs)) nt_const_mask[nt] |= kHasAnyConst;
                    if (rs->is_bool_sort()) nt_const_mask[nt] |= (kHasTrue | kHasFalse);
                    else if (rs->is_int_sort() || rs->is_real_sort() || rs->is_bitvec_sort()) nt_const_mask[nt] |= kHasZero;
                } else {
                    if (fr.const_tag == ConstTag::ZERO) nt_const_mask[nt] |= kHasZero;
                    if (fr.const_tag == ConstTag::TRUE_VAL) nt_const_mask[nt] |= kHasTrue;
                    if (fr.const_tag == ConstTag::FALSE_VAL) nt_const_mask[nt] |= kHasFalse;
                }
                nt_flat_rules[nt].push_back(static_cast<uint32_t>(flat_rules.size()));
                flat_rules.push_back(fr);
            }
        }

        min_size.assign(n, kInfSize);
        for (bool changed = true; changed;) {
            changed = false;
            for (NtId nt = 0; nt < n; ++nt) {
                for (uint32_t fid : nt_flat_rules[nt]) {
                    uint32_t sum = 1;
                    for (NtId c : rule(fid).arg_nts) sum = std::min<uint32_t>(kInfSize, sum + min_size[c]);
                    if (sum < min_size[nt]) { min_size[nt] = sum; changed = true; }
                }
            }
        }

        max_tree_size.assign(n, 0);
        std::vector<uint8_t> color(n, 0);
        bool has_cycle = false;
        std::function<uint32_t(NtId)> dfs_max = [&](NtId nt) -> uint32_t {
            if (color[nt] == 1) { has_cycle = true; return kInfSize; }
            if (color[nt] == 2) return max_tree_size[nt];
            color[nt] = 1;
            uint32_t best = 0;
            for (uint32_t fid : nt_flat_rules[nt]) {
                uint32_t sum = 1;
                for (NtId c : rule(fid).arg_nts) sum = std::min<uint32_t>(kInfSize, sum + dfs_max(c));
                best = std::max(best, sum);
            }
            color[nt] = 2;
            return max_tree_size[nt] = best;
        };
        if (g.start_nt < n) dfs_max(g.start_nt);
        is_acyclic = !has_cycle;
        can_derive.assign(n, std::vector<uint8_t>(1, 0));
    }

    bool rule_can_derive_size(const GrammarRule& r, uint32_t sz) const {
        const size_t a = r.arg_nts.size();
        if (a == 0) return sz == 1;
        if (sz <= a) return false;
        const uint32_t target = sz - 1;
        std::vector<uint8_t> prev(target + 1, 0), cur(target + 1, 0);
        prev[0] = 1;
        for (size_t c = 0; c < a; ++c) {
            std::fill(cur.begin(), cur.end(), 0);
            const auto& dc = can_derive[r.arg_nts[c]];
            for (uint32_t used = 0; used < target; ++used) {
                if (!prev[used]) continue;
                for (uint32_t sc = 1; used + sc <= target; ++sc)
                    if (dc[sc]) cur[used + sc] = 1;
            }
            prev.swap(cur);
        }
        return prev[target] != 0;
    }

    void ensure_can_derive(uint32_t max_sz) {
        if (max_sz <= max_computed_sz) return;
        for (auto& row : can_derive) row.resize(max_sz + 1, 0);
        for (uint32_t sz = max_computed_sz + 1; sz <= max_sz; ++sz) {
            for (NtId nt = 0; nt < sf->grammar.num_nonterminals(); ++nt) {
                for (uint32_t fid : nt_flat_rules[nt]) {
                    if (rule_can_derive_size(rule(fid), sz)) { can_derive[nt][sz] = 1; break; }
                }
            }
        }
        max_computed_sz = max_sz;
    }

    std::pair<uint32_t, uint32_t> child_slot_range(const GrammarRule& r, size_t c,
                                                   uint32_t u, uint32_t K) const {
        uint32_t pref = 0, suff = 0;
        for (size_t k = 0; k < c; ++k) pref += min_size[r.arg_nts[k]];
        for (size_t k = c; k < r.arg_nts.size(); ++k) suff += min_size[r.arg_nts[k]];
        return {u + 1 + pref, (K >= suff) ? (K - suff) : 0u};
    }
};

std::vector<std::vector<Term*>> build_seed_points(Theory& th, const SynthConjecture& conj) {
    std::vector<std::vector<Term*>> seeds;
    if (conj.vars.empty()) { seeds.push_back({}); return seeds; }
    auto mk_val = [&](Sort* s, int64_t idx, size_t pos) -> Term* {
        Sort* rs = s->real_sort();
        if (rs->is_bool_sort()) return (((idx + static_cast<int64_t>(pos)) & 1) != 0) ? th.true_term() : th.false_term();
        if (rs->is_int_sort() || rs->is_real_sort()) {
            int64_t v = (idx == 0) ? 0 : (idx == 1 ? static_cast<int64_t>(pos + 1) : -static_cast<int64_t>(pos + 1));
            if (rs->is_real_sort()) return th.constant(Rational::value_of(v, 1), rs);
            return v >= 0 ? static_cast<Term*>(th.numeral(v, rs))
                          : th.term(smtlib::MINUS, std::array<Term*, 1>{th.numeral(-v, rs)});
        }
        if (rs->is_bitvec_sort()) {
            uint64_t v = (idx == 0) ? 0u : static_cast<uint64_t>(idx + static_cast<int64_t>(pos));
            return th.bitvec_const(BigInt(v), rs->bitvec_width());
        }
        if (rs->is_string_sort()) {
            if (idx == 0) return th.string_lit("");
            std::string lit(1, static_cast<char>('a' + ((pos + static_cast<size_t>(idx)) % 26)));
            if (idx == 2) lit.push_back('b');
            return th.string_lit(lit);
        }
        return default_term_value_for_sort(th, rs);
    };
    SygusEvaluator eval(th);
    for (int64_t k = 0; k < 3; ++k) {
        std::vector<Term*> pt;
        SamplePoint sp;
        for (size_t vi = 0; vi < conj.vars.size(); ++vi) {
            Term* v = mk_val(conj.vars[vi]->sort(), k, vi);
            pt.push_back(v);
            sp.push_back(SygusEvaluator::from_term_static(v));
        }
        bool assume_false = false;
        for (Term* a : conj.assumes) {
            ConcreteValue av = eval.eval_point(a, sp, conj.vars);
            if (av.is_bool() && !av.as_bool()) { assume_false = true; break; }
        }
        if (!assume_false && std::find(seeds.begin(), seeds.end(), pt) == seeds.end()) {
            seeds.push_back(std::move(pt));
        }
    }

    // Also harvest concrete literals occurring in constraints (e.g., direct PBE/point values)
    // as up to 4 additional domain-relevant seed points.
    std::unordered_map<const Sort*, std::vector<Term*>> sort_lits;
    auto record_lit = [&](Term* t) {
        if (!t || !t->sort()) return;
        Sort* rs = t->sort()->real_sort();
        if (!rs->is_int_sort() && !rs->is_real_sort() && !rs->is_bitvec_sort() && !rs->is_string_sort()) return;
        auto& vec = sort_lits[rs];
        if (vec.size() < 6 && std::find(vec.begin(), vec.end(), t) == vec.end()) vec.push_back(t);
    };
    for (Term* c : conj.constraints) {
        walk_term(c, [&](const Term* t) {
            if (t->is_constant()) {
                record_lit(const_cast<Term*>(t));
            } else if (t->is_application()) {
                const auto* app = t->as_app();
                if (app->function()->name() == smtlib::MINUS && app->num_params() == 1 &&
                    app->param(0)->is_constant()) {
                    record_lit(const_cast<Term*>(t));
                }
            }
            return true;
        });
    }
    if (!sort_lits.empty()) {
        size_t max_lits = 0;
        for (TermVariable* v : conj.vars) {
            auto it = sort_lits.find(v->sort()->real_sort());
            if (it != sort_lits.end()) max_lits = std::max(max_lits, it->second.size());
        }
        size_t added = 0;
        for (size_t li = 0; li < max_lits && added < 4; ++li) {
            std::vector<Term*> pt;
            SamplePoint sp;
            bool used_lit = false;
            for (size_t vi = 0; vi < conj.vars.size(); ++vi) {
                Sort* rs = conj.vars[vi]->sort()->real_sort();
                Term* v = nullptr;
                if (auto it = sort_lits.find(rs); it != sort_lits.end() && !it->second.empty()) {
                    v = it->second[(li + vi) % it->second.size()];
                    used_lit = true;
                } else {
                    v = mk_val(rs, static_cast<int64_t>(li % 3), vi);
                }
                pt.push_back(v);
                sp.push_back(SygusEvaluator::from_term_static(v));
            }
            if (!used_lit || std::find(seeds.begin(), seeds.end(), pt) != seeds.end()) continue;
            bool assume_false = false;
            for (Term* a : conj.assumes) {
                ConcreteValue av = eval.eval_point(a, sp, conj.vars);
                if (av.is_bool() && !av.as_bool()) { assume_false = true; break; }
            }
            if (!assume_false) {
                seeds.push_back(std::move(pt));
                ++added;
            }
        }
    }
    return seeds;
}

std::string select_worker_logic(const SynthConjecture& conj,
                                std::span<Term* const> prep_assumes,
                                std::span<Term* const> prep_constraints,
                                const std::vector<GrammarInfo>& ginfos) {
    bool has_int = false, has_real = false, has_bv = false, has_str = false;
    bool has_arr = false, has_fp = false, has_uf = false, has_nl = false;

    std::unordered_set<const FunctionSymbol*> synth_set;
    for (const auto& sf : conj.synth_funs) if (sf.fn) synth_set.insert(sf.fn);

    auto inspect_sort = [&](auto& self, const Sort* s) -> void {
        if (!s) return;
        const Sort* rs = s->real_sort();
        if (rs->is_int_sort()) has_int = true;
        else if (rs->is_real_sort()) has_real = true;
        else if (rs->is_bitvec_sort()) has_bv = true;
        else if (rs->is_string_sort()) has_str = true;
        else if (rs->is_fp_sort() || rs->is_rm_sort()) has_fp = true;
        else if (rs->is_array_sort()) {
            has_arr = true;
            for (const Sort* a : rs->args()) self(self, a);
        } else if (!rs->is_bool_sort()) {
            has_uf = true;
        }
    };
    auto inspect_op = [&](std::string_view op, const FunctionSymbol* fn) {
        if (op == smtlib::MUL || op == smtlib::DIV || op == smtlib::MOD || op == smtlib::DIVIDE ||
            op == smtlib::TO_INT || op == smtlib::TO_REAL) {
            has_nl = true;
        }
        if (fn && fn->is_uninterpreted() && !fn->is_defined() && !synth_set.count(fn) &&
            fn->num_params() > 0) {
            has_uf = true;
        }
    };
    auto inspect_term = [&](const Term* root) {
        walk_term(root, [&](const Term* t) {
            inspect_sort(inspect_sort, t->sort());
            if (t->is_application()) {
                const FunctionSymbol* fn = t->as_app()->function();
                inspect_op(fn->name(), fn);
            }
            return true;
        });
    };

    for (TermVariable* v : conj.vars) inspect_sort(inspect_sort, v->sort());
    for (Term* a : prep_assumes) inspect_term(a);
    for (Term* c : prep_constraints) inspect_term(c);
    for (const auto& gi : ginfos) {
        const auto& g = gi.sf->grammar;
        inspect_sort(inspect_sort, gi.sf->ret_sort);
        for (TermVariable* p : gi.sf->params) inspect_sort(inspect_sort, p->sort());
        for (const auto& nt : g.nonterminals) {
            inspect_sort(inspect_sort, nt.sort);
            for (const auto& r : nt.rules) {
                if (r.payload) inspect_term(r.payload);
                if (r.kind == GrammarRule::Kind::OP_APP) inspect_op(r.effective_op_name(), r.op_sym);
            }
        }
    }

    if (has_fp) {
        if (!has_int && !has_real && !has_str && !has_uf) {
            if (has_arr) return "QF_ABVFP";
            if (has_bv) return "QF_BVFP";
            return "QF_FP";
        }
        return "ALL";
    }
    if (has_str) {
        if (!has_real && !has_bv && !has_arr && !has_uf && !has_nl) return "QF_SLIA";
        return "QF_ALL";
    }
    if ((has_int && has_real) || (has_bv && (has_int || has_real))) return "QF_ALL";
    if (has_arr) {
        if (has_bv) return "QF_AUFBV";
        if (has_int) return has_nl ? "QF_AUFNIA" : "QF_AUFLIA";
        if (has_real) return has_nl ? "QF_ALL" : "QF_AUFLRA";
        return "QF_ALL";
    }
    if (has_bv) return has_uf ? "QF_UFBV" : "QF_BV";
    if (has_int) return has_nl ? (has_uf ? "QF_UFNIA" : "QF_NIA") : (has_uf ? "QF_UFLIA" : "QF_LIA");
    if (has_real) return has_nl ? (has_uf ? "QF_UFNRA" : "QF_NRA") : (has_uf ? "QF_UFLRA" : "QF_LRA");
    return "QF_UF";
}

Term* mk_and_vec(Theory& th, std::span<Term* const> a) {
    return a.empty() ? th.true_term() : (a.size() == 1 ? a[0] : th.mk_and(a));
}
Term* mk_or_vec(Theory& th, std::span<Term* const> a) {
    return a.empty() ? th.false_term() : (a.size() == 1 ? a[0] : th.mk_or(a));
}

void assert_at_most_one(HelixSolver& s, Theory& th, std::span<Term* const> lits, const std::string& tag) {
    const size_t n = lits.size();
    if (n <= 1) return;
    if (n <= 6) {
        for (size_t i = 0; i < n; ++i)
            for (size_t j = i + 1; j < n; ++j)
                s.assert_term(th.mk_or(th.mk_not(lits[i]), th.mk_not(lits[j])));
        return;
    }
    std::vector<Term*> seq(n - 1);
    for (size_t i = 0; i + 1 < n; ++i)
        seq[i] = th.term(th.declare_fun(tag + "_s" + std::to_string(i), {}, th.bool_sort()));
    s.assert_term(th.mk_implies(lits[0], seq[0]));
    for (size_t i = 1; i + 1 < n; ++i) {
        s.assert_term(th.mk_implies(lits[i], seq[i]));
        s.assert_term(th.mk_implies(seq[i - 1], seq[i]));
        s.assert_term(th.mk_implies(seq[i - 1], th.mk_not(lits[i])));
    }
    s.assert_term(th.mk_implies(seq[n - 2], th.mk_not(lits[n - 1])));
}

void assert_exactly_one(HelixSolver& s, Theory& th, std::span<Term* const> lits, const std::string& tag) {
    if (lits.empty()) { s.assert_term(th.false_term()); return; }
    if (lits.size() == 1) { s.assert_term(lits[0]); return; }
    s.assert_term(mk_or_vec(th, lits));
    assert_at_most_one(s, th, lits, tag);
}

// Isolated HelixSolver encoding one fixed AST size partition (K_0, ..., K_{m-1}).
class PartitionEncoder {
public:
    struct FunEnc {
        uint32_t K = 0, max_arity = 0;
        std::vector<std::vector<uint32_t>> eligible_rules;
        std::vector<std::unordered_map<uint32_t, Term*>> sel;
        std::vector<std::unordered_map<NtId, Term*>> nt_var;
        std::vector<std::unordered_map<uint32_t, Term*>> sub_end;
        std::vector<std::vector<std::unordered_map<uint32_t, Term*>>> edge;
        std::vector<std::vector<Sort*>> slot_sorts;
        std::vector<std::unordered_map<Sort*, Term*>> holes;
        std::vector<std::vector<std::vector<Sort*>>> child_sorts;
    };

    PartitionEncoder(Theory& parent_th, const SynthConjecture& conj,
                     const std::vector<GrammarInfo>& ginfos,
                     const std::vector<uint32_t>& ks, const SmartEnumOptions& opts)
        : parent_th_(parent_th), conj_(conj), ginfos_(ginfos), ks_(ks), opts_(opts),
          logger_(std::make_unique<NullLogger>()),
          wopts_(std::make_unique<OptionMap>(*logger_, false)),
          parent_eval_(parent_th) {
        wopts_->set(smtlib::STRICT_LOGIC_CHECK, false);
        wopts_->set(smtlib::GLOBAL_DECLARATIONS, true);
        wopts_->set(smtlib::PRODUCE_MODELS, true);
        wopts_->set(":ef-solver", std::string("off"));
        if (!opts_.sat_solver.empty() && opts_.sat_solver != "auto")
            wopts_->set(":sat-solver", opts_.sat_solver);

        solver_ = std::make_unique<HelixSolver>(*wopts_);
        auto prep = [&](Term* t) {
            Term* r = strip_annotations(formula_unlet(t));
            return parent_th_.has_defined_funs() ? expand_definitions(parent_th_, r) : r;
        };
        for (Term* a : conj_.assumes) prep_assumes_.push_back(prep(a));
        for (Term* c : conj_.constraints) prep_constraints_.push_back(prep(c));

        solver_->set_logic(select_worker_logic(conj_, prep_assumes_, prep_constraints_, ginfos_));
        TermTranslatorOptions tropts{true, false, true};
        to_w_ = std::make_unique<TermTranslator>(parent_th_, solver_->theory(), tropts);
        from_w_ = std::make_unique<TermTranslator>(solver_->theory(), parent_th_, tropts);
        to_w_->clone_declarations();

        for (size_t j = 0; j < conj_.synth_funs.size(); ++j) fn_to_idx_[conj_.synth_funs[j].fn] = j;

        encs_.resize(conj_.synth_funs.size());
        for (size_t j = 0; j < conj_.synth_funs.size(); ++j) {
            if (!build_fun_structure(j)) { statically_unsat_ = true; return; }
        }
    }

    bool is_statically_unsat() const noexcept { return statically_unsat_; }
    bool has_unlowered_rule() const noexcept { return has_unlowered_rule_; }
    void assert_term(Term* t) { solver_->assert_term(t); }

    bool assert_distinct_from_solution(const std::vector<Term*>& prev_bodies) {
        if (statically_unsat_ || prev_bodies.size() != conj_.synth_funs.size()) return false;
        Theory& wth = solver_->theory();
        std::vector<Term*> disjs;
        bool all_ok = true;
        for (size_t j = 0; j < conj_.synth_funs.size(); ++j) {
            if (!term_is_supported(prev_bodies[j])) { all_ok = false; continue; }
            const auto& sf = conj_.synth_funs[j];
            std::vector<Term*> wargs;
            TermTranslator prev_tr(parent_th_, wth, to_w_->options());
            for (size_t pi = 0; pi < sf.params.size(); ++pi) {
                Term* arg = wth.term(wth.declare_fun(
                    "@se_blk_" + std::to_string(blk_id_) + "_" + std::to_string(j) + "_" + std::to_string(pi),
                    {}, prev_tr.translate_sort(sf.params[pi]->sort())));
                wargs.push_back(arg);
                prev_tr.bind_var(sf.params[pi], arg);
            }
            disjs.push_back(wth.mk_not(wth.mk_eq(build_call_eval(j, wargs), prev_tr.translate_term(prev_bodies[j]))));
        }
        ++blk_id_;
        if (!disjs.empty()) solver_->assert_term(mk_or_vec(wth, disjs));
        return all_ok && !has_unlowered_rule_;
    }

    void encode_point(const std::vector<Term*>& cex_terms) {
        if (statically_unsat_) return;
        Theory& wth = solver_->theory();
        std::unordered_map<const TermVariable*, Term*> var_to_w;
        std::unordered_map<const TermVariable*, ConcreteValue> var_to_cv;
        for (size_t i = 0; i < conj_.vars.size() && i < cex_terms.size(); ++i) {
            var_to_w[conj_.vars[i]] = to_w_->translate_term(cex_terms[i]);
            var_to_cv[conj_.vars[i]] = SygusEvaluator::from_term_static(cex_terms[i]);
        }

        std::unordered_map<const Term*, std::pair<Term*, bool>> memo;
        std::unordered_map<std::string, Term*> call_cache;
        std::function<std::pair<Term*, bool>(Term*)> lower = [&](Term* t) -> std::pair<Term*, bool> {
            while (t && t->is_annotated()) t = t->as_annot()->subterm();
            if (auto it = memo.find(t); it != memo.end()) return it->second;
            std::pair<Term*, bool> res{nullptr, false};
            if (t->is_constant()) {
                res = {to_w_->translate_term(t), false};
            } else if (t->is_variable()) {
                auto vit = var_to_w.find(t->as_var());
                res = {vit != var_to_w.end() ? vit->second : to_w_->translate_term(t), false};
            } else if (t->is_application()) {
                auto* app = t->as_app();
                std::vector<Term*> wargs;
                bool any_synth = false;
                for (Term* p : app->parameters()) {
                    auto [wp, hs] = lower(p);
                    wargs.push_back(wp);
                    any_synth |= hs;
                }
                FunctionSymbol* fn = app->function();
                if (auto fit = fn_to_idx_.find(fn); fit != fn_to_idx_.end()) {
                    std::string ck = std::to_string(fit->second);
                    for (Term* a : wargs) { ck.push_back(':'); ck += std::to_string(a->id()); }
                    auto& slot = call_cache[ck];
                    if (!slot) slot = build_call_eval(fit->second, wargs);
                    res = {slot, true};
                } else {
                    if (!any_synth) {
                        ConcreteValue cv = parent_eval_.eval_with_env(t, var_to_cv);
                        if (cv.is_valid()) {
                            if (Term* f = SygusEvaluator::to_term(parent_th_, cv, t->sort()))
                                res = {to_w_->translate_term(f), false};
                        }
                    }
                    if (!res.first) res = {wth.term(to_w_->translate_fun(fn), wargs), any_synth};
                }
            } else {
                has_unlowered_rule_ = true;
                res = {to_w_->translate_term(t), false};
            }
            return memo[t] = res;
        };

        std::vector<Term*> wa, wc;
        for (Term* a : prep_assumes_) wa.push_back(lower(a).first);
        for (Term* c : prep_constraints_) wc.push_back(lower(c).first);
        Term* phi_e = build_conjecture_formula(wth, wa, wc);
        if (phi_e != wth.true_term()) solver_->assert_term(phi_e);
    }

    LBool check_sat(int64_t timeout_ms) {
        if (has_unlowered_rule_) return LBool::UNKNOWN;
        if (statically_unsat_) return LBool::UNSAT;
        solver_->set_option(smtlib::TIMEOUT, timeout_ms > 0 ? timeout_ms : int64_t{0});
        try { return solver_->check_sat(); } catch (const SMTLIBException&) { return LBool::UNKNOWN; }
    }

    struct DecodedCandidate {
        bool ok = false;
        std::vector<Term*> bodies;
        Term* exact_block_clause = nullptr;
    };

    DecodedCandidate decode_model() {
        DecodedCandidate out;
        Theory& wth = solver_->theory();
        std::vector<Term*> query;
        for (const auto& fe : encs_) {
            for (uint32_t u = 0; u < fe.K; ++u) {
                for (uint32_t r : fe.eligible_rules[u]) {
                    Term* sv = fe.sel[u].at(r);
                    if (sv != wth.true_term() && sv != wth.false_term()) query.push_back(sv);
                }
                for (uint32_t c = 1; c < fe.max_arity; ++c)
                    for (const auto& [v, ev] : fe.edge[u][c])
                        if (ev != wth.true_term() && ev != wth.false_term()) query.push_back(ev);
                for (const auto& [ps, hv] : fe.holes[u]) query.push_back(hv);
            }
        }

        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> vmap;
        if (!query.empty()) {
            std::vector<GetValueResult> gvs;
            try { gvs = solver_->get_value(query); } catch (const SMTLIBException&) { return out; }
            if (gvs.size() != query.size()) return out;
            for (size_t i = 0; i < query.size(); ++i) vmap[query[i]] = gvs[i].value;
        }
        auto is_t = [&](Term* t) {
            return t == wth.true_term() || (t != wth.false_term() && vmap.count(t) && vmap[t] == wth.true_term());
        };

        std::vector<Term*> active_lits;
        out.bodies.resize(encs_.size(), nullptr);
        for (size_t j = 0; j < encs_.size(); ++j) {
            const auto& fe = encs_[j];
            const auto& gi = ginfos_[j];
            std::vector<uint32_t> ch_rule(fe.K, kInfSize);
            std::vector<std::vector<uint32_t>> ch_kids(fe.K);

            for (uint32_t u = 0; u < fe.K; ++u) {
                for (uint32_t r : fe.eligible_rules[u]) {
                    Term* sv = fe.sel[u].at(r);
                    if (is_t(sv)) {
                        ch_rule[u] = r;
                        if (sv != wth.true_term()) active_lits.push_back(sv);
                        break;
                    }
                }
                if (ch_rule[u] == kInfSize) return out;
                const size_t a = gi.rule(ch_rule[u]).arg_nts.size();
                ch_kids[u].resize(a, 0);
                if (a >= 1) ch_kids[u][0] = u + 1;
                for (size_t c = 1; c < a; ++c) {
                    bool found = false;
                    for (const auto& [v, ev] : fe.edge[u][c]) {
                        if (is_t(ev)) {
                            ch_kids[u][c] = v;
                            if (ev != wth.true_term()) active_lits.push_back(ev);
                            found = true;
                            break;
                        }
                    }
                    if (!found) return out;
                }
            }

            std::function<Term*(uint32_t)> build_ast = [&](uint32_t u) -> Term* {
                const uint32_t fid = ch_rule[u];
                const auto& gr = gi.rule(fid);
                if (gr.kind == GrammarRule::Kind::CONSTANT || gr.kind == GrammarRule::Kind::VAR) return gr.payload;
                if (gr.kind == GrammarRule::Kind::ANY_CONSTANT) {
                    Sort* ps = gi.sf->grammar.nt(gi.flat_rules[fid].nt).sort->real_sort();
                    Term* hv = fe.holes[u].at(ps);
                    auto vit = vmap.find(hv);
                    if (vit == vmap.end() || !vit->second) return nullptr;
                    Term* pval = from_w_->translate_term(vit->second);
                    if (!term_is_ground_constant_safe(pval)) return nullptr;
                    if (ConcreteValue cv = SygusEvaluator::from_term_static(pval); cv.is_valid()) {
                        if (Term* c = SygusEvaluator::to_term(parent_th_, cv, ps)) pval = c;
                    }
                    active_lits.push_back(wth.mk_eq(hv, vit->second));
                    return pval;
                }
                std::vector<Term*> kids;
                for (uint32_t v : ch_kids[u]) {
                    Term* ch = build_ast(v);
                    if (!ch) return nullptr;
                    kids.push_back(ch);
                }
                return SygusGrammar::instantiate_rule(parent_th_, gr, kids);
            };
            if (!(out.bodies[j] = build_ast(0))) return out;
        }
        out.exact_block_clause =
            active_lits.empty() ? wth.false_term() : wth.mk_not(mk_and_vec(wth, active_lits));
        out.ok = true;
        return out;
    }

private:
    Term* mk_bool(const std::string& nm) {
        Theory& wth = solver_->theory();
        return wth.term(wth.declare_fun(nm, {}, wth.bool_sort()));
    }
    void add_imp(Term* a, Term* b) {
        Theory& wth = solver_->theory();
        if (a == wth.false_term() || b == wth.true_term()) return;
        solver_->assert_term(a == wth.true_term() ? b : wth.mk_implies(a, b));
    }
    void forbid(std::span<Term* const> lits) {
        Theory& wth = solver_->theory();
        std::vector<Term*> neg;
        for (Term* l : lits) {
            if (l == wth.false_term()) return;
            if (l != wth.true_term()) neg.push_back(wth.mk_not(l));
        }
        solver_->assert_term(mk_or_vec(wth, neg));
    }

    Term* instantiate_rule_in_worker(size_t j, const GrammarRule& rule,
                                     std::span<Term* const> fun_wargs,
                                     std::span<Term* const> cvals) {
        Theory& wth = solver_->theory();
        if (rule.kind == GrammarRule::Kind::CONSTANT) return to_w_->translate_term(rule.payload);
        if (rule.kind == GrammarRule::Kind::OP_APP) {
            if (rule.op_sym) {
                FunctionSymbol* wfs = to_w_->translate_fun(rule.op_sym);
                bool ok = (cvals.size() == wfs->num_params()) ||
                          (cvals.size() >= 2 && (wfs->is_left_assoc() || wfs->is_right_assoc() ||
                                                 wfs->is_chainable() || wfs->is_pairwise()));
                if (ok) return wth.term(wfs, cvals);
                Sort* wr = wfs->is_return_overload()
                               ? wfs->return_sort()
                               : (rule.op_return_sort ? to_w_->translate_sort(rule.op_return_sort) : nullptr);
                return wth.term(wfs->name(), wfs->indices(), wr, cvals);
            }
            std::vector<std::string_view> idxs(rule.op_indices.begin(), rule.op_indices.end());
            Sort* wr = rule.op_return_sort ? to_w_->translate_sort(rule.op_return_sort) : nullptr;
            return wth.term(rule.op_name, idxs, wr, cvals);
        }
        if (rule.kind == GrammarRule::Kind::TEMPLATE_TERM && rule.payload) {
            if (rule.template_slots.size() == 1 && rule.payload == rule.template_slots[0]) return cvals[0];
            TermTranslator rtr(parent_th_, wth, to_w_->options());
            const auto& ps = conj_.synth_funs[j].params;
            for (size_t k = 0; k < ps.size() && k < fun_wargs.size(); ++k) rtr.bind_var(ps[k], fun_wargs[k]);
            for (size_t c = 0; c < rule.template_slots.size() && c < cvals.size(); ++c)
                rtr.bind_var(rule.template_slots[c], cvals[c]);
            return rtr.translate_term(rule.payload);
        }
        return nullptr;
    }

    bool build_fun_structure(size_t j) {
        Theory& wth = solver_->theory();
        const auto& gi = ginfos_[j];
        const auto& g = gi.sf->grammar;
        const uint32_t K = ks_[j];
        auto& fe = encs_[j];
        fe.K = K;
        if (!gi.can_derive[g.start_nt][K]) return false;

        const size_t n_nts = g.num_nonterminals();
        for (uint32_t fid = 0; fid < gi.flat_rules.size(); ++fid)
            fe.max_arity = std::max<uint32_t>(fe.max_arity, static_cast<uint32_t>(gi.rule(fid).arg_nts.size()));

        // Forward NT reachability per slot.
        std::vector<std::vector<uint8_t>> nt_poss(K, std::vector<uint8_t>(n_nts, 0));
        nt_poss[0][g.start_nt] = 1;
        for (uint32_t u = 0; u < K; ++u) {
            for (NtId nt = 0; nt < n_nts; ++nt) {
                if (!nt_poss[u][nt]) continue;
                for (uint32_t fid : gi.nt_flat_rules[nt]) {
                    const auto& r = gi.rule(fid);
                    if (r.arg_nts.empty()) continue;
                    auto [lo0, hi0] = gi.child_slot_range(r, 0, u, K);
                    if (lo0 > hi0) continue;
                    nt_poss[u + 1][r.arg_nts[0]] = 1;
                    for (size_t c = 1; c < r.arg_nts.size(); ++c) {
                        auto [lo, hi] = gi.child_slot_range(r, c, u, K);
                        for (uint32_t v = lo; v <= hi; ++v) nt_poss[v][r.arg_nts[c]] = 1;
                    }
                }
            }
        }

        const uint32_t ma = std::max<uint32_t>(fe.max_arity, 1);
        fe.eligible_rules.resize(K);
        fe.sel.resize(K);
        fe.nt_var.resize(K);
        fe.sub_end.resize(K);
        fe.edge.assign(K, std::vector<std::unordered_map<uint32_t, Term*>>(ma));
        fe.slot_sorts.resize(K);
        fe.holes.resize(K);
        fe.child_sorts.assign(K, std::vector<std::vector<Sort*>>(ma));
        const std::string pfx = "@se_f" + std::to_string(j) + "_";

        // Allocate sel, nt_var, holes, and sub_end per slot.
        for (uint32_t u = 0; u < K; ++u) {
            std::unordered_set<Sort*> seen_sorts;
            std::vector<NtId> active_nts;
            for (NtId nt = 0; nt < n_nts; ++nt) {
                if (!nt_poss[u][nt]) continue;
                bool any = false;
                for (uint32_t fid : gi.nt_flat_rules[nt]) {
                    const auto& r = gi.rule(fid);
                    bool fits = (u == 0) ? gi.rule_can_derive_size(r, K)
                                         : (u == K - 1 ? r.is_leaf() : false);
                    if (u > 0 && u < K - 1) {
                        for (uint32_t e = u + 1; e <= K && !fits; ++e)
                            fits = gi.rule_can_derive_size(r, e - u);
                    }
                    if (!fits) continue;
                    fe.eligible_rules[u].push_back(fid);
                    any = true;
                    Sort* rs = g.nt(nt).sort->real_sort();
                    if (seen_sorts.insert(rs).second) fe.slot_sorts[u].push_back(rs);
                    if (r.kind == GrammarRule::Kind::ANY_CONSTANT && !fe.holes[u].count(rs)) {
                        fe.holes[u][rs] = wth.term(wth.declare_fun(
                            pfx + "h_" + std::to_string(u) + "_" + std::to_string(fe.holes[u].size()),
                            {}, to_w_->translate_sort(rs)));
                    }
                }
                if (any) active_nts.push_back(nt);
            }
            if (fe.eligible_rules[u].empty()) return false;

            std::vector<Term*> sel_lits;
            for (uint32_t fid : fe.eligible_rules[u]) {
                Term* sv = (fe.eligible_rules[u].size() == 1)
                               ? static_cast<Term*>(wth.true_term())
                               : mk_bool(pfx + "r_" + std::to_string(u) + "_" + std::to_string(fid));
                fe.sel[u][fid] = sv;
                sel_lits.push_back(sv);
            }
            assert_exactly_one(*solver_, wth, sel_lits, pfx + "eo_r_" + std::to_string(u));

            if (active_nts.size() == 1) {
                fe.nt_var[u][active_nts[0]] = wth.true_term();
            } else {
                std::vector<Term*> nt_lits;
                for (NtId nt : active_nts) {
                    Term* nv = mk_bool(pfx + "nt_" + std::to_string(u) + "_" + std::to_string(nt));
                    fe.nt_var[u][nt] = nv;
                    nt_lits.push_back(nv);
                }
                assert_exactly_one(*solver_, wth, nt_lits, pfx + "eo_nt_" + std::to_string(u));
                for (uint32_t fid : fe.eligible_rules[u])
                    add_imp(fe.sel[u][fid], fe.nt_var[u][gi.flat_rules[fid].nt]);
            }

            std::vector<uint32_t> ends;
            if (u == 0 || u == K - 1) ends.push_back(K);
            else {
                for (uint32_t e = u + 1; e <= K; ++e) {
                    for (uint32_t fid : fe.eligible_rules[u]) {
                        if (gi.rule_can_derive_size(gi.rule(fid), e - u)) { ends.push_back(e); break; }
                    }
                }
            }
            if (ends.empty()) return false;
            std::vector<Term*> end_lits;
            for (uint32_t e : ends) {
                Term* ev = (ends.size() == 1) ? static_cast<Term*>(wth.true_term())
                                              : mk_bool(pfx + "e_" + std::to_string(u) + "_" + std::to_string(e));
                fe.sub_end[u][e] = ev;
                end_lits.push_back(ev);
            }
            assert_exactly_one(*solver_, wth, end_lits, pfx + "eo_e_" + std::to_string(u));
        }

        auto edge_valid = [&](const GrammarRule& r, size_t c, uint32_t u, uint32_t v) {
            auto [lo, hi] = gi.child_slot_range(r, c, u, K);
            return v >= lo && v <= hi && fe.nt_var[v].count(r.arg_nts[c]) &&
                   (c != 1 || fe.sub_end[u + 1].count(v));
        };
        auto link_end = [&](Term* cond, uint32_t child_slot, uint32_t target_end, Term* target_lit) {
            auto se = (target_end > child_slot) ? fe.sub_end[child_slot].find(target_end)
                                                : fe.sub_end[child_slot].end();
            if (se != fe.sub_end[child_slot].end()) add_imp(wth.mk_and(cond, target_lit), se->second);
            else add_imp(cond, wth.mk_not(target_lit));
        };

        // Allocate edge[u][c][v] for c >= 1.
        for (uint32_t u = 0; u < K; ++u) {
            for (uint32_t c = 1; c < fe.max_arity; ++c) {
                std::unordered_set<uint32_t> vs;
                std::unordered_set<Sort*> cs_seen;
                for (uint32_t fid : fe.eligible_rules[u]) {
                    const auto& r = gi.rule(fid);
                    if (r.arg_nts.size() <= c) continue;
                    Sort* cs = g.nt(r.arg_nts[c]).sort->real_sort();
                    if (cs_seen.insert(cs).second) fe.child_sorts[u][c].push_back(cs);
                    auto [lo, hi] = gi.child_slot_range(r, c, u, K);
                    for (uint32_t v = lo; v <= hi; ++v)
                        if (edge_valid(r, c, u, v)) vs.insert(v);
                }
                std::vector<uint32_t> svs(vs.begin(), vs.end());
                std::sort(svs.begin(), svs.end());
                std::vector<Term*> elits;
                for (uint32_t v : svs) {
                    Term* ev = mk_bool(pfx + "c_" + std::to_string(u) + "_" + std::to_string(c) + "_" + std::to_string(v));
                    fe.edge[u][c][v] = ev;
                    elits.push_back(ev);
                }
                assert_at_most_one(*solver_, wth, elits, pfx + "amo_c_" + std::to_string(u) + "_" + std::to_string(c));
            }
        }

        // Pre-order tree & nonterminal wiring clauses.
        for (uint32_t u = 0; u < K; ++u) {
            for (uint32_t fid : fe.eligible_rules[u]) {
                const auto& r = gi.rule(fid);
                const size_t a = r.arg_nts.size();
                Term* sr = fe.sel[u][fid];
                for (uint32_t c = static_cast<uint32_t>(std::max<size_t>(1, a)); c < fe.max_arity; ++c)
                    for (const auto& [v, ev] : fe.edge[u][c]) add_imp(sr, wth.mk_not(ev));

                if (a == 0) {
                    auto eit = fe.sub_end[u].find(u + 1);
                    add_imp(sr, eit != fe.sub_end[u].end() ? eit->second : wth.false_term());
                    continue;
                }
                auto nt0 = fe.nt_var[u + 1].find(r.arg_nts[0]);
                if (nt0 == fe.nt_var[u + 1].end()) { solver_->assert_term(wth.mk_not(sr)); continue; }
                add_imp(sr, nt0->second);

                if (a == 1) {
                    for (const auto& [e, eu] : fe.sub_end[u]) link_end(sr, u + 1, e, eu);
                    continue;
                }

                std::vector<std::vector<uint32_t>> vvs(a);
                bool viable = true;
                for (size_t c = 1; c < a; ++c) {
                    std::vector<Term*> allowed;
                    for (const auto& [v, ev] : fe.edge[u][c]) {
                        if (edge_valid(r, c, u, v)) {
                            vvs[c].push_back(v);
                            allowed.push_back(ev);
                            add_imp(wth.mk_and(sr, ev), fe.nt_var[v].at(r.arg_nts[c]));
                            if (c == 1) add_imp(wth.mk_and(sr, ev), fe.sub_end[u + 1].at(v));
                        } else {
                            add_imp(sr, wth.mk_not(ev));
                        }
                    }
                    if (allowed.empty()) { viable = false; break; }
                    add_imp(sr, mk_or_vec(wth, allowed));
                }
                if (!viable) { solver_->assert_term(wth.mk_not(sr)); continue; }

                for (size_t c = 1; c + 1 < a; ++c)
                    for (uint32_t v : vvs[c])
                        for (uint32_t w : vvs[c + 1])
                            link_end(wth.mk_and(sr, fe.edge[u][c].at(v)), v, w, fe.edge[u][c + 1].at(w));
                for (uint32_t v : vvs[a - 1])
                    for (const auto& [e, eu] : fe.sub_end[u])
                        link_end(wth.mk_and(sr, fe.edge[u][a - 1].at(v)), v, e, eu);
            }
        }
        if (opts_.enable_symmetry_breaking) add_symmetry_breaking(j);
        return true;
    }

    // Sound symmetry breaking: prunes only when an equivalent strictly smaller (or
    // earlier same-size commutative) derivation is guaranteed in the same nonterminal.
    void add_symmetry_breaking(size_t j) {
        const auto& gi = ginfos_[j];
        const auto& fe = encs_[j];
        const uint32_t K = fe.K;

        auto forbid_same_leaves = [&](uint32_t u1, uint32_t u2, NtId n1, NtId n2,
                                      std::span<Term* const> guard) {
            std::vector<Term*> lits(guard.begin(), guard.end());
            lits.resize(guard.size() + 2);
            for (uint32_t r1 : fe.eligible_rules[u1]) {
                const auto& g1 = gi.rule(r1);
                if (gi.flat_rules[r1].nt != n1 ||
                    (g1.kind != GrammarRule::Kind::VAR && g1.kind != GrammarRule::Kind::CONSTANT)) continue;
                for (uint32_t r2 : fe.eligible_rules[u2]) {
                    const auto& g2 = gi.rule(r2);
                    if (gi.flat_rules[r2].nt == n2 && g2.kind == g1.kind && g2.payload == g1.payload) {
                        lits[guard.size()] = fe.sel[u1].at(r1);
                        lits[guard.size() + 1] = fe.sel[u2].at(r2);
                        forbid(lits);
                    }
                }
            }
        };

        for (uint32_t u = 0; u < K; ++u) {
            for (uint32_t fid : fe.eligible_rules[u]) {
                const NtId nt = gi.flat_rules[fid].nt;
                const uint8_t cmask = gi.nt_const_mask[nt];
                const auto& r = gi.rule(fid);
                if (r.kind != GrammarRule::Kind::OP_APP) continue;
                const std::string_view op = r.effective_op_name();
                Term* sr = fe.sel[u].at(fid);
                const size_t a = r.arg_nts.size();

                const bool total_builtin =
                    is_total_builtin_op(op) &&
                    (!r.op_sym || (!r.op_sym->is_uninterpreted() && !r.op_sym->is_defined()));

                // 1. Unary operators: double negation op(op(X)) -> X, and pure const/hole folding.
                if (a == 1 && u + 1 < K) {
                    const bool is_involution =
                        (op == smtlib::NOT || op == smtlib::BVNOT || op == smtlib::BVNEG || op == smtlib::MINUS);
                    for (uint32_t cfid : fe.eligible_rules[u + 1]) {
                        if (gi.flat_rules[cfid].nt != r.arg_nts[0]) continue;
                        const auto& cr = gi.rule(cfid);
                        if (is_involution && cr.kind == GrammarRule::Kind::OP_APP &&
                            cr.arg_nts.size() == 1 && cr.effective_op_name() == op && cr.arg_nts[0] == nt) {
                            forbid(std::array<Term*, 2>{sr, fe.sel[u + 1].at(cfid)});
                        } else if ((cmask & kHasAnyConst) != 0 && total_builtin &&
                                   (cr.kind == GrammarRule::Kind::CONSTANT ||
                                    cr.kind == GrammarRule::Kind::ANY_CONSTANT)) {
                            forbid(std::array<Term*, 2>{sr, fe.sel[u + 1].at(cfid)});
                        }
                    }
                }

                // 2. Binary operators.
                if (a == 2 && u + 2 < K) {
                    const NtId n0 = r.arg_nts[0], n1 = r.arg_nts[1];
                    // 2a. Commutative child ordering (only when n0 == n1): size(left) <= size(right).
                    if (n0 == n1 && is_commutative_op(op)) {
                        for (const auto& [v1, ev1] : fe.edge[u][1]) {
                            for (const auto& [e, eu] : fe.sub_end[u]) {
                                if (e > v1 && (v1 - (u + 1)) > (e - v1))
                                    forbid(std::array<Term*, 3>{sr, ev1, eu});
                            }
                        }
                        auto eit = fe.sub_end[u].find(u + 3);
                        auto vit = fe.edge[u][1].find(u + 2);
                        if (eit != fe.sub_end[u].end() && vit != fe.edge[u][1].end() &&
                            gi.nt_flat_rules[n0].size() <= 20) {
                            for (uint32_t r0 : fe.eligible_rules[u + 1]) {
                                if (gi.flat_rules[r0].nt != n0 || !gi.rule(r0).is_leaf()) continue;
                                for (uint32_t r1 : fe.eligible_rules[u + 2]) {
                                    if (gi.flat_rules[r1].nt == n0 && gi.rule(r1).is_leaf() && r0 > r1)
                                        forbid(std::array<Term*, 5>{sr, vit->second, eit->second,
                                                                    fe.sel[u + 1].at(r0), fe.sel[u + 2].at(r1)});
                                }
                            }
                        }
                    }

                    // 2a-bis. Associativity right-spine canonicalization: forbid left-nesting
                    // op(op(A, B), C) when all child NTs equal `nt`. Strictly compatible with 2a's
                    // size(left) <= size(right) since every multiset sorted non-decreasingly fits a right-spine.
                    if (is_associative_op(op) && n0 == nt && n1 == nt) {
                        for (uint32_t cfid : fe.eligible_rules[u + 1]) {
                            if (gi.flat_rules[cfid].nt != nt) continue;
                            const auto& cr = gi.rule(cfid);
                            if (cr.kind == GrammarRule::Kind::OP_APP && cr.arg_nts.size() == 2 &&
                                cr.effective_op_name() == op && cr.arg_nts[0] == nt && cr.arg_nts[1] == nt) {
                                forbid(std::array<Term*, 2>{sr, fe.sel[u + 1].at(cfid)});
                            }
                        }
                    }

                    // 2b. Identity & absorbing constants.
                    auto prune_const = [&](ConstTag ct, bool is_left) -> bool {
                        if (ct == ConstTag::NONE) return false;
                        const NtId other_nt = is_left ? n1 : n0;
                        bool is_id =
                            (ct == ConstTag::ZERO && (op == smtlib::PLUS || op == smtlib::BVADD ||
                                                      op == smtlib::BVOR || op == smtlib::BVXOR ||
                                                      (!is_left && (op == smtlib::MINUS || op == smtlib::BVSUB)))) ||
                            (ct == ConstTag::ONE && (op == smtlib::MUL || op == smtlib::BVMUL)) ||
                            (ct == ConstTag::FALSE_VAL && (op == smtlib::OR || op == smtlib::XOR)) ||
                            (ct == ConstTag::TRUE_VAL && (op == smtlib::AND || (is_left && op == smtlib::IMPLIES))) ||
                            (ct == ConstTag::EMPTY_STR && op == smtlib::STR_CONCAT);
                        if (is_id && other_nt == nt) return true;
                        if (ct == ConstTag::ZERO && (op == smtlib::MUL || op == smtlib::BVMUL || op == smtlib::BVAND))
                            return (cmask & kHasZero) != 0;
                        if (ct == ConstTag::FALSE_VAL && op == smtlib::AND) return (cmask & kHasFalse) != 0;
                        if (ct == ConstTag::TRUE_VAL && op == smtlib::OR) return (cmask & kHasTrue) != 0;
                        return false;
                    };
                    for (uint32_t r0 : fe.eligible_rules[u + 1]) {
                        if (gi.flat_rules[r0].nt == n0 && prune_const(gi.flat_rules[r0].const_tag, true))
                            forbid(std::array<Term*, 2>{sr, fe.sel[u + 1].at(r0)});
                    }
                    for (const auto& [v1, ev1] : fe.edge[u][1]) {
                        for (uint32_t r1 : fe.eligible_rules[v1]) {
                            if (gi.flat_rules[r1].nt == n1 && prune_const(gi.flat_rules[r1].const_tag, false))
                                forbid(std::array<Term*, 3>{sr, ev1, fe.sel[v1].at(r1)});
                        }
                    }

                    // 2b-bis. Pure constant/hole folding: if parent NT has AnyConstant,
                    // op(const/hole, const/hole) collapses to a single size-1 AnyConstant.
                    if ((cmask & kHasAnyConst) != 0 && total_builtin &&
                        gi.nt_flat_rules[n0].size() <= 24 && gi.nt_flat_rules[n1].size() <= 24) {
                        if (auto vit = fe.edge[u][1].find(u + 2); vit != fe.edge[u][1].end()) {
                            for (uint32_t r0 : fe.eligible_rules[u + 1]) {
                                const auto& g0 = gi.rule(r0);
                                if (gi.flat_rules[r0].nt != n0 ||
                                    (g0.kind != GrammarRule::Kind::CONSTANT &&
                                     g0.kind != GrammarRule::Kind::ANY_CONSTANT)) continue;
                                for (uint32_t r1 : fe.eligible_rules[u + 2]) {
                                    const auto& g1 = gi.rule(r1);
                                    if (gi.flat_rules[r1].nt != n1 ||
                                        (g1.kind != GrammarRule::Kind::CONSTANT &&
                                         g1.kind != GrammarRule::Kind::ANY_CONSTANT)) continue;
                                    forbid(std::array<Term*, 4>{sr, vit->second,
                                                                fe.sel[u + 1].at(r0), fe.sel[u + 2].at(r1)});
                                }
                            }
                        }
                    }

                    // 2c. Self-canceling / idempotent leaf pairs op(x, x).
                    if (auto vit = fe.edge[u][1].find(u + 2); vit != fe.edge[u][1].end()) {
                        bool same_prunable =
                            ((op == smtlib::AND || op == smtlib::OR || op == smtlib::BVAND || op == smtlib::BVOR) && n0 == nt) ||
                            ((op == smtlib::MINUS || op == smtlib::BVSUB || op == smtlib::BVXOR) && (cmask & kHasZero)) ||
                            ((op == smtlib::XOR || op == smtlib::LT || op == smtlib::GT || op == smtlib::DISTINCT ||
                              op == smtlib::BVULT || op == smtlib::BVUGT || op == smtlib::BVSLT || op == smtlib::BVSGT) &&
                             (cmask & kHasFalse)) ||
                            ((op == smtlib::EQUALS || op == smtlib::LEQ || op == smtlib::GEQ || op == smtlib::IMPLIES ||
                              op == smtlib::BVULE || op == smtlib::BVUGE || op == smtlib::BVSLE || op == smtlib::BVSGE) &&
                             (cmask & kHasTrue));
                        if (same_prunable) {
                            forbid_same_leaves(u + 1, u + 2, n0, n1, std::array<Term*, 2>{sr, vit->second});
                        }
                    }
                }

                // 3. Redundant ite: ite(true/false, t, e) and ite(c, leaf, leaf).
                if (a == 3 && op == smtlib::ITE && u + 3 < K) {
                    const NtId nc = r.arg_nts[0], nt1 = r.arg_nts[1], nt2 = r.arg_nts[2];
                    for (uint32_t rc : fe.eligible_rules[u + 1]) {
                        if (gi.flat_rules[rc].nt != nc) continue;
                        ConstTag ct = gi.flat_rules[rc].const_tag;
                        if ((ct == ConstTag::TRUE_VAL && nt1 == nt) || (ct == ConstTag::FALSE_VAL && nt2 == nt))
                            forbid(std::array<Term*, 2>{sr, fe.sel[u + 1].at(rc)});
                    }
                    if (nt1 == nt) {
                        for (const auto& [v1, ev1] : fe.edge[u][1]) {
                            if (auto v2_it = fe.edge[u][2].find(v1 + 1); v2_it != fe.edge[u][2].end()) {
                                forbid_same_leaves(v1, v1 + 1, nt1, nt2,
                                                   std::array<Term*, 3>{sr, ev1, v2_it->second});
                            }
                        }
                    }
                }
            }
        }
    }

    Term* build_call_eval(size_t j, std::span<Term* const> wargs) {
        Theory& wth = solver_->theory();
        const auto& gi = ginfos_[j];
        const auto& g = gi.sf->grammar;
        const auto& fe = encs_[j];
        const uint32_t K = fe.K;
        const std::string pfx = "@se_v" + std::to_string(next_call_id_++) + "_";

        std::vector<std::unordered_map<Sort*, Term*>> val(K);
        for (uint32_t u = 0; u < K; ++u)
            for (size_t si = 0; si < fe.slot_sorts[u].size(); ++si) {
                Sort* ps = fe.slot_sorts[u][si];
                val[u][ps] = wth.term(wth.declare_fun(
                    pfx + std::to_string(u) + "_" + std::to_string(si), {}, to_w_->translate_sort(ps)));
            }

        std::vector<std::vector<std::unordered_map<Sort*, Term*>>> carg(
            K, std::vector<std::unordered_map<Sort*, Term*>>(std::max<uint32_t>(fe.max_arity, 1)));
        for (uint32_t u = 0; u < K; ++u) {
            for (uint32_t c = 1; c < fe.max_arity; ++c) {
                for (size_t si = 0; si < fe.child_sorts[u][c].size(); ++si) {
                    Sort* ps = fe.child_sorts[u][c][si];
                    Term* mv = wth.term(wth.declare_fun(
                        pfx + "m_" + std::to_string(u) + "_" + std::to_string(c) + "_" + std::to_string(si),
                        {}, to_w_->translate_sort(ps)));
                    carg[u][c][ps] = mv;
                    for (const auto& [v, ev] : fe.edge[u][c])
                        if (auto vit = val[v].find(ps); vit != val[v].end())
                            add_imp(ev, wth.mk_eq(mv, vit->second));
                }
            }
        }

        for (uint32_t u = 0; u < K; ++u) {
            for (uint32_t fid : fe.eligible_rules[u]) {
                const auto& fr = gi.flat_rules[fid];
                const auto& r = gi.rule(fid);
                Sort* ps = g.nt(fr.nt).sort->real_sort();
                Term* rhs = nullptr;
                if (r.kind == GrammarRule::Kind::VAR) {
                    if (fr.var_param_idx >= 0 && static_cast<size_t>(fr.var_param_idx) < wargs.size())
                        rhs = wargs[static_cast<size_t>(fr.var_param_idx)];
                    else if (r.payload && r.payload->free_vars().empty())
                        rhs = to_w_->translate_term(r.payload);
                } else if (r.kind == GrammarRule::Kind::ANY_CONSTANT) {
                    rhs = fe.holes[u].at(ps);
                } else {
                    std::vector<Term*> cvals;
                    bool ok = true;
                    for (size_t c = 0; c < r.arg_nts.size(); ++c) {
                        Sort* cs = g.nt(r.arg_nts[c]).sort->real_sort();
                        const auto& tbl = (c == 0) ? val[u + 1] : carg[u][c];
                        auto it = tbl.find(cs);
                        if (it == tbl.end()) { ok = false; break; }
                        cvals.push_back(it->second);
                    }
                    if (ok) rhs = instantiate_rule_in_worker(j, r, wargs, cvals);
                }
                if (rhs) {
                    add_imp(fe.sel[u].at(fid), wth.mk_eq(val[u].at(ps), rhs));
                } else {
                    // Soundness guard: NEVER silently ban an eligible rule on lowering failure.
                    has_unlowered_rule_ = true;
                    return val[0].at(gi.sf->ret_sort->real_sort());
                }
            }
        }
        return val[0].at(gi.sf->ret_sort->real_sort());
    }

    Theory& parent_th_;
    const SynthConjecture& conj_;
    const std::vector<GrammarInfo>& ginfos_;
    std::vector<uint32_t> ks_;
    SmartEnumOptions opts_;
    std::unique_ptr<NullLogger> logger_;
    std::unique_ptr<OptionMap> wopts_;
    std::unique_ptr<HelixSolver> solver_;
    std::unique_ptr<TermTranslator> to_w_, from_w_;
    SygusEvaluator parent_eval_;
    std::unordered_map<const FunctionSymbol*, size_t> fn_to_idx_;
    std::vector<Term*> prep_assumes_, prep_constraints_;
    std::vector<FunEnc> encs_;
    uint32_t next_call_id_ = 0, blk_id_ = 0;
    bool statically_unsat_ = false;
    bool has_unlowered_rule_ = false;
};

} // namespace

// =========================================================================
// SmartAstEnumerator
// =========================================================================

SmartAstEnumerator::SmartAstEnumerator(Theory& th, SynthConjecture conj,
                                       SmartEnumOptions opts, const TimeoutHandler* timeout)
    : th_(th), conj_(std::move(conj)), opts_(std::move(opts)), parent_timeout_(timeout) {
    if (opts_.time_budget_ms > 0) {
        int64_t eff = opts_.time_budget_ms;
        if (parent_timeout_ && parent_timeout_->has_timeout())
            eff = std::min(eff, parent_timeout_->remaining_ms());
        local_timeout_.set_timeout_ms(eff);
        has_local_timeout_ = true;
    }
}

bool SmartAstEnumerator::is_timed_out() const noexcept {
    return (parent_timeout_ && parent_timeout_->is_termination_requested()) ||
           (has_local_timeout_ && local_timeout_.is_termination_requested());
}

int64_t SmartAstEnumerator::remaining_budget_ms() const noexcept {
    int64_t rem = (parent_timeout_ && parent_timeout_->has_timeout()) ? parent_timeout_->remaining_ms() : 0;
    if (has_local_timeout_ && local_timeout_.has_timeout()) {
        int64_t lrem = local_timeout_.remaining_ms();
        rem = (rem > 0) ? std::min(rem, lrem) : lrem;
    }
    return rem;
}

bool SmartAstEnumerator::is_supported(const SynthConjecture& conj) {
    if (conj.synth_funs.empty() || !conj.rec_fun_axioms.empty()) return false;
    for (TermVariable* v : conj.vars) if (!v || !is_supported_sort(v->sort())) return false;
    for (Term* a : conj.assumes) if (!term_is_supported(a)) return false;
    for (Term* c : conj.constraints) if (!term_is_supported(c)) return false;
    for (const auto& sf : conj.synth_funs) {
        if (!sf.fn || !is_supported_sort(sf.ret_sort)) return false;
        for (TermVariable* p : sf.params) if (!p || !is_supported_sort(p->sort())) return false;
        Theory* sf_th = sf.ret_sort ? sf.ret_sort->theory() : nullptr;
        for (const auto& nt : sf.grammar.nonterminals) {
            if (!is_supported_sort(nt.sort)) return false;
            for (const auto& r : nt.rules) {
                if (r.kind == GrammarRule::Kind::ANY_CONSTANT && !is_concrete_const_sort(nt.sort)) return false;
                if (r.kind == GrammarRule::Kind::VAR) {
                    if (!r.payload) return false;
                    bool is_param = std::find(sf.params.begin(), sf.params.end(), r.payload) != sf.params.end();
                    if (!is_param && !r.payload->free_vars().empty()) return false;
                }
                if (r.payload && !term_is_supported(r.payload)) return false;
                FunctionSymbol* fs = r.op_sym;
                if (!fs && r.kind == GrammarRule::Kind::OP_APP && !r.op_name.empty() && sf_th) {
                    fs = sf_th->lookup_declared_fun(r.op_name);
                }
                if (fs) {
                    if (fs->is_constructor() || fs->is_selector() || fs->is_tester()) return false;
                    if (fs->is_defined() && fs->definition() && !term_is_supported(fs->definition())) return false;
                }
            }
        }
    }
    return true;
}

bool SmartAstEnumerator::is_coupled_multi_fun(const SynthConjecture& conj) {
    if (conj.synth_funs.size() < 2) return false;
    std::unordered_map<const FunctionSymbol*, size_t> fn_to_idx;
    for (size_t i = 0; i < conj.synth_funs.size(); ++i)
        if (conj.synth_funs[i].fn) fn_to_idx[conj.synth_funs[i].fn] = i;
    auto has_two = [&](const Term* root) {
        std::unordered_set<size_t> seen;
        walk_term(root, [&](const Term* t) {
            if (t->is_application()) {
                if (auto it = fn_to_idx.find(t->as_app()->function()); it != fn_to_idx.end()) {
                    seen.insert(it->second);
                    if (seen.size() >= 2) return false;
                }
            }
            return true;
        });
        return seen.size() >= 2;
    };
    for (Term* c : conj.constraints) if (has_two(c)) return true;
    for (Term* a : conj.assumes) if (has_two(a)) return true;
    return false;
}

bool SmartAstEnumerator::has_any_constant_grammar(const SynthConjecture& conj) {
    for (const auto& sf : conj.synth_funs) {
        for (const auto& nt : sf.grammar.nonterminals) {
            for (const auto& r : nt.rules) {
                if (r.kind == GrammarRule::Kind::ANY_CONSTANT) return true;
            }
        }
    }
    return false;
}

SynthResult SmartAstEnumerator::finalize_solution(std::span<Term* const> bodies) {
    if (opts_.check_synth_sol) {
        std::string err;
        if (!SynthVerifier::verify_solution_strict(th_, conj_, bodies, err, parent_timeout_, opts_.sat_solver))
            throw SMTLIBException("check-synth-sol failed: " + err);
    }
    SynthResult out{SynthStatus::SOLUTION, {}};
    for (size_t i = 0; i < conj_.synth_funs.size(); ++i) {
        const auto& sf = conj_.synth_funs[i];
        out.solutions.push_back(SynthFunSolution{sf.name, sf.params, sf.ret_sort, bodies[i]});
    }
    return out;
}

std::optional<SynthResult> SmartAstEnumerator::solve(
    const std::vector<std::vector<Term*>>& blocked_solutions) {
    if (!is_supported(conj_)) return std::nullopt;

    SygusRewriter rewriter(th_, opts_.rewrite_level);
    RewriteFn rw_fn;
    if (opts_.rewrite_level != RewriteLevel::NONE)
        rw_fn = [&rewriter](Term* t) { return rewriter.rewrite(t); };

    const size_t m = conj_.synth_funs.size();
    std::vector<GrammarInfo> ginfos(m);
    bool all_finite = true;
    uint32_t min_total = 0, max_finite_total = 0;

    for (size_t j = 0; j < m; ++j) {
        auto& sf = conj_.synth_funs[j];
        SygusGrammarNorm::normalize(th_, sf.grammar, rw_fn, opts_.minimize_grammar);
    }

    // Re-check support after grammar normalization and define-fun expansion so any
    // unsupported construct exposed by expansion falls back cleanly to CegisEngine.
    if (!is_supported(conj_)) return std::nullopt;
    auto check_expanded = [&](Term* t) {
        Term* r = strip_annotations(formula_unlet(t));
        if (th_.has_defined_funs()) r = expand_definitions(th_, r);
        return term_is_supported(r);
    };
    for (Term* a : conj_.assumes) if (!check_expanded(a)) return std::nullopt;
    for (Term* c : conj_.constraints) if (!check_expanded(c)) return std::nullopt;

    for (size_t j = 0; j < m; ++j) {
        auto& sf = conj_.synth_funs[j];
        if (!sf.grammar.is_well_founded()) return SynthResult{SynthStatus::NO_SOLUTION, {}};
        ginfos[j].init(sf);
        all_finite &= (ginfos[j].is_finite && ginfos[j].is_acyclic);
        uint32_t mk = ginfos[j].min_size[sf.grammar.start_nt];
        if (mk >= kInfSize) return SynthResult{SynthStatus::NO_SOLUTION, {}};
        min_total += mk;
        uint32_t mtk = ginfos[j].max_tree_size[sf.grammar.start_nt];
        max_finite_total = (mtk >= kInfSize) ? kInfSize : std::min<uint32_t>(kInfSize, max_finite_total + mtk);
    }

    uint32_t max_total = kHardMaxSlotBudget;
    if (all_finite && max_finite_total < max_total) max_total = max_finite_total;
    if (opts_.max_total_size > 0) max_total = std::min(max_total, opts_.max_total_size);
    if (opts_.max_size > 0)
        max_total = std::min<uint32_t>(max_total, static_cast<uint32_t>(std::min<uint64_t>(kHardMaxSlotBudget, static_cast<uint64_t>(opts_.max_size) * m)));

    std::vector<uint32_t> max_k(m, kHardMaxSlotBudget);
    for (size_t j = 0; j < m; ++j) {
        uint32_t mtk = ginfos[j].max_tree_size[conj_.synth_funs[j].grammar.start_nt];
        if (ginfos[j].is_acyclic) max_k[j] = std::min(max_k[j], mtk);
        if (opts_.max_size > 0) max_k[j] = std::min(max_k[j], opts_.max_size);
    }

    SynthVerifier verifier(th_, conj_, parent_timeout_, opts_.sat_solver);
    std::vector<std::vector<Term*>> cex_pool = build_seed_points(th_, conj_);
    std::unordered_set<std::string> failed_rw_keys;
    auto make_rw_key = [&](const std::vector<Term*>& bodies) -> std::string {
        std::string key;
        for (Term* b : bodies) {
            Term* rb = (opts_.rewrite_level != RewriteLevel::NONE) ? rewriter.rewrite(b) : b;
            if (!rb) rb = b;
            if (!key.empty()) key.push_back(':');
            key += std::to_string(rb->id());
        }
        return key;
    };
    bool saw_incomplete = false;

    for (uint32_t total_S = min_total; total_S <= max_total; ++total_S) {
        if (is_timed_out()) break;
        for (size_t j = 0; j < m; ++j) {
            uint32_t other_min = min_total - ginfos[j].min_size[conj_.synth_funs[j].grammar.start_nt];
            ginfos[j].ensure_can_derive(total_S >= other_min ? std::min(max_k[j], total_S - other_min) : 0u);
        }

        std::vector<uint32_t> suffix_min(m + 1, 0);
        for (size_t j = m; j > 0; --j) {
            suffix_min[j - 1] =
                suffix_min[j] + ginfos[j - 1].min_size[conj_.synth_funs[j - 1].grammar.start_nt];
        }

        std::vector<std::vector<uint32_t>> partitions;
        std::vector<uint32_t> cur_ks(m, 0);
        std::function<void(size_t, uint32_t)> gen_parts = [&](size_t idx, uint32_t rem) {
            const NtId snt = conj_.synth_funs[idx].grammar.start_nt;
            const uint32_t lo = ginfos[idx].min_size[snt];
            const uint32_t rem_for_rest = suffix_min[idx + 1];
            if (rem < lo + rem_for_rest) return;
            const uint32_t hi = std::min(max_k[idx], rem - rem_for_rest);
            const auto& cd = ginfos[idx].can_derive[snt];
            if (idx + 1 == m) {
                if (rem >= lo && rem <= hi && rem < cd.size() && cd[rem]) {
                    cur_ks[idx] = rem;
                    partitions.push_back(cur_ks);
                }
                return;
            }
            for (uint32_t k = lo; k <= hi && k < cd.size(); ++k) {
                if (!cd[k]) continue;
                cur_ks[idx] = k;
                gen_parts(idx + 1, rem - k);
            }
        };
        gen_parts(0, total_S);
        std::stable_sort(partitions.begin(), partitions.end(),
                         [](const auto& a, const auto& b) {
                             return *std::max_element(a.begin(), a.end()) < *std::max_element(b.begin(), b.end());
                         });

        for (const auto& ks : partitions) {
            if (is_timed_out()) break;
            ++stats_.partitions_tried;
            PartitionEncoder enc(th_, conj_, ginfos, ks, opts_);
            if (enc.is_statically_unsat()) continue;

            bool all_blocked_encoded = true;
            for (const auto& prev : blocked_solutions)
                all_blocked_encoded &= enc.assert_distinct_from_solution(prev);
            for (const auto& pt : cex_pool) enc.encode_point(pt);
            if (enc.has_unlowered_rule()) { saw_incomplete = true; continue; }

            bool partition_done = false;
            for (uint32_t iter = 0; iter < opts_.max_cegis_iters_per_partition; ++iter) {
                if (is_timed_out()) break;
                ++stats_.smt_calls;
                LBool st = enc.check_sat(remaining_budget_ms());
                if (st == LBool::UNSAT) { partition_done = true; break; }
                if (st != LBool::SAT) { saw_incomplete = true; partition_done = true; break; }

                auto dec = enc.decode_model();
                if (!dec.ok) { saw_incomplete = true; partition_done = true; break; }
                ++stats_.candidates_decoded;

                bool is_blocked = false;
                for (const auto& prev : blocked_solutions) {
                    if (!verifier.are_semantically_distinct(dec.bodies, prev, nullptr, opts_.verify_timeout_ms)) {
                        is_blocked = true;
                        break;
                    }
                }
                if (is_blocked) {
                    // Since assert_distinct_from_solution already enforced semantic distinctness
                    // in SMT, hitting is_blocked indicates timeout/incompleteness in the distinctness check.
                    if (all_blocked_encoded) saw_incomplete = true;
                    enc.assert_term(dec.exact_block_clause);
                    continue;
                }

                std::string rw_key = make_rw_key(dec.bodies);
                if (failed_rw_keys.count(rw_key) > 0) {
                    enc.assert_term(dec.exact_block_clause);
                    continue;
                }

                int64_t v_to = opts_.verify_timeout_ms;
                if (int64_t rem = remaining_budget_ms(); rem > 0)
                    v_to = (v_to > 0) ? std::min(v_to, rem) : rem;

                VerifyResult vr = verifier.verify(dec.bodies, v_to);
                if (vr.status == LBool::UNSAT) {
                    stats_.verify_calls = verifier.verify_calls();
                    stats_.cex_count = cex_pool.size();
                    stats_.solved_total_size = total_S;
                    return finalize_solution(dec.bodies);
                }
                enc.assert_term(dec.exact_block_clause);
                if (vr.status == LBool::SAT) {
                    failed_rw_keys.insert(std::move(rw_key));
                    if (!conj_.vars.empty() && vr.cex_terms.size() == conj_.vars.size() &&
                        std::find(cex_pool.begin(), cex_pool.end(), vr.cex_terms) == cex_pool.end()) {
                        cex_pool.push_back(vr.cex_terms);
                        enc.encode_point(vr.cex_terms);
                        if (enc.has_unlowered_rule()) { saw_incomplete = true; partition_done = true; break; }
                    }
                } else {
                    saw_incomplete = true;
                }
            }
            if (!partition_done) saw_incomplete = true;
        }
    }

    stats_.verify_calls = verifier.verify_calls();
    stats_.cex_count = cex_pool.size();
    bool hit_cap = !all_finite || max_finite_total > max_total || opts_.max_size > 0;
    if (all_finite && !hit_cap && !saw_incomplete && !is_timed_out())
        return SynthResult{SynthStatus::NO_SOLUTION, {}};
    return SynthResult{SynthStatus::UNKNOWN, {}};
}

} // namespace helix::sygus
