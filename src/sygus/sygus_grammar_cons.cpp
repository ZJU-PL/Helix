#include "sygus/sygus_grammar_cons.hpp"

#include "logic/bigint.hpp"
#include "logic/exceptions.hpp"
#include "logic/rational.hpp"
#include "logic/smtlib_constants.hpp"
#include "theory/fp/rounding_mode.hpp"

#include <algorithm>
#include <cctype>
#include <deque>
#include <string>
#include <unordered_map>
#include <unordered_set>

namespace helix::sygus {

namespace {

std::string sanitize_nt_name(std::string_view raw) {
    std::string out;
    out.reserve(raw.size() + 4);
    for (unsigned char c : raw) {
        if (std::isalnum(c) || c == '_') {
            out.push_back(static_cast<char>(c));
        } else {
            out.push_back('_');
        }
    }
    if (out.empty() || std::isdigit(static_cast<unsigned char>(out[0]))) {
        out.insert(out.begin(), 'N');
    }
    return out;
}

std::string default_nt_name_for_sort(Sort* s, bool is_start,
                                     std::unordered_set<std::string>& used_names) {
    std::string base;
    if (is_start) {
        base = "Start";
    } else if (s->is_bool_sort()) {
        base = "B";
    } else if (s->is_int_sort()) {
        base = "I";
    } else if (s->is_real_sort()) {
        base = "R";
    } else if (s->is_string_sort()) {
        base = "S";
    } else if (s->is_rm_sort()) {
        base = "RM";
    } else if (s->is_bitvec_sort()) {
        base = "BV" + std::to_string(s->bitvec_width());
    } else if (s->is_fp_sort()) {
        base = "FP" + std::to_string(s->fp_exp_width()) + "_" + std::to_string(s->fp_sig_width());
    } else if (s->is_finite_field_sort()) {
        base = "FF" + s->ff_order().to_string();
    } else if (s->is_reglan_sort()) {
        base = "RegLan";
    } else {
        base = "NT_" + sanitize_nt_name(s->to_string());
    }

    if (used_names.insert(base).second) return base;
    for (uint32_t k = 1;; ++k) {
        std::string cand = base + "_" + std::to_string(k);
        if (used_names.insert(cand).second) return cand;
    }
}

FunctionSymbol* try_resolve_fun(Theory& th, std::string_view name,
                                std::span<Sort* const> param_sorts,
                                Sort* ret_sort = nullptr) {
    try {
        return th.get_function_with_result(name, {}, ret_sort, param_sorts);
    } catch (const SMTLIBException&) {
        return nullptr;
    }
}

bool add_unique_const(SygusGrammar& g, NtId nt, Term* c,
                      std::vector<std::unordered_set<Term*, TermPtrHash, TermPtrEq>>& seen_leaves) {
    if (!c) return false;
    if (!seen_leaves[nt].insert(c).second) return false;
    g.add_rule(nt, GrammarRule::make_constant(c));
    return true;
}

bool add_unique_var(SygusGrammar& g, NtId nt, Term* v,
                    std::vector<std::unordered_set<Term*, TermPtrHash, TermPtrEq>>& seen_leaves) {
    if (!v) return false;
    if (!seen_leaves[nt].insert(v).second) return false;
    g.add_rule(nt, GrammarRule::make_var(v));
    return true;
}

void add_op_if_valid(SygusGrammar& g, NtId nt, FunctionSymbol* fs, std::vector<NtId> arg_nts) {
    if (!fs) return;
    g.add_rule(nt, GrammarRule::make_op(fs, std::move(arg_nts)));
}

void add_named_op(Theory& th, SygusGrammar& g, NtId nt, std::string_view name,
                  std::initializer_list<NtId> arg_nts) {
    std::vector<NtId> nts(arg_nts);
    std::vector<Sort*> ps;
    ps.reserve(nts.size());
    for (NtId c : nts) ps.push_back(g.nt(c).sort);
    if (FunctionSymbol* fs = try_resolve_fun(th, name, ps)) {
        g.add_rule(nt, GrammarRule::make_op(fs, std::move(nts)));
    }
}

} // namespace

SygusGrammar SygusGrammarCons::mk_default_grammar(Theory& th,
                                                  Sort* range_sort,
                                                  std::span<TermVariable* const> formal_params,
                                                  const GrammarConsOptions& opts) {
    if (!range_sort) {
        throw SMTLIBException("SygusGrammarCons::mk_default_grammar: null range_sort");
    }

    SygusGrammar g;
    g.formal_params.assign(formal_params.begin(), formal_params.end());
    g.start_nt = 0;

    const bool use_ite = opts.use_disj && opts.include_ite;
    const bool concise = (opts.mode == GrammarConsMode::ANY_TERM_CONCISE);
    const bool any_term = (opts.mode == GrammarConsMode::ANY_TERM);
    const bool add_any_const = (opts.mode != GrammarConsMode::SIMPLE);
    const bool nonlinear = opts.include_nonlinear || th.logic().is_nonlinear_arithmetic();

    // Collect effective extra functions (explicit opts.extra_funs + optional declared UFs).
    std::vector<FunctionSymbol*> eff_funs;
    std::unordered_set<FunctionSymbol*> seen_funs;
    for (FunctionSymbol* fs : opts.extra_funs) {
        if (fs && seen_funs.insert(fs).second) eff_funs.push_back(fs);
    }
    if (opts.include_declared_funs) {
        for (FunctionSymbol* fs : th.all_declared_funs_order()) {
            if (!fs || fs->is_intern() || fs->is_constructor() || fs->is_selector() ||
                fs->is_tester() || fs->is_model_value()) {
                continue;
            }
            if (seen_funs.insert(fs).second) eff_funs.push_back(fs);
        }
    }

    // -------------------------------------------------------------------------
    // Phase 1: Recursively collect all reachable component sorts.
    // -------------------------------------------------------------------------
    std::vector<Sort*> ordered_sorts;
    std::unordered_set<Sort*> visited_sorts;
    std::deque<Sort*> worklist;

    auto enqueue_sort = [&](Sort* s) {
        if (!s) return;
        Sort* rs = s->real_sort();
        if (visited_sorts.insert(rs).second) {
            ordered_sorts.push_back(rs);
            worklist.push_back(rs);
        }
    };

    Sort* start_rs = range_sort->real_sort();
    enqueue_sort(start_rs);

    for (TermVariable* tv : formal_params) {
        if (tv) enqueue_sort(tv->sort());
    }
    for (Term* t : opts.extra_terms) {
        if (t) enqueue_sort(t->sort());
    }
    for (FunctionSymbol* fs : eff_funs) {
        enqueue_sort(fs->return_sort());
        for (Sort* ps : fs->param_sorts()) enqueue_sort(ps);
    }
    if (use_ite) {
        enqueue_sort(th.bool_sort());
    }

    while (!worklist.empty()) {
        Sort* s = worklist.front();
        worklist.pop_front();

        if (s->is_array_sort()) {
            enqueue_sort(s->args()[0]);
            enqueue_sort(s->args()[1]);
        } else if (s->is_fp_sort()) {
            enqueue_sort(th.get_rm_sort());
        } else if (s->is_string_sort()) {
            if (th.int_sort() != nullptr) {
                enqueue_sort(th.int_sort());
            }
        } else if (s->is_datatype_sort()) {
            SortSymbol* sym = s->symbol();
            auto dt_args = s->args();
            for (const auto& c : sym->dt_constructors()) {
                for (Sort* sel_s : c.selector_sorts) {
                    Sort* inst_s = (sym->num_params() > 0)
                                       ? sel_s->map_sort(dt_args)->real_sort()
                                       : sel_s->real_sort();
                    enqueue_sort(inst_s);
                }
            }
        }
    }

    // -------------------------------------------------------------------------
    // Phase 2: Allocate one nonterminal per collected sort (Start = NtId 0).
    // -------------------------------------------------------------------------
    std::unordered_map<Sort*, NtId> sort_to_nt;
    std::unordered_set<std::string> used_nt_names;
    for (size_t i = 0; i < ordered_sorts.size(); ++i) {
        Sort* s = ordered_sorts[i];
        std::string name = default_nt_name_for_sort(s, i == 0, used_nt_names);
        NtId id = g.add_nonterminal(std::move(name), s);
        sort_to_nt[s] = id;
    }

    auto find_nt = [&](Sort* s) -> NtId {
        if (!s) return kInvalidNt;
        auto it = sort_to_nt.find(s->real_sort());
        return (it != sort_to_nt.end()) ? it->second : kInvalidNt;
    };

    const NtId bool_nt = find_nt(th.bool_sort());
    const NtId int_nt = find_nt(th.int_sort());
    const NtId real_nt = find_nt(th.real_sort());
    const NtId str_nt = find_nt(th.string_sort());
    const NtId rm_nt = find_nt(th.rm_sort());

    std::vector<std::unordered_set<Term*, TermPtrHash, TermPtrEq>> seen_leaves(g.num_nonterminals());

    // -------------------------------------------------------------------------
    // Phase 3: Formal parameters and extra_terms (placed first so leaves are small).
    // -------------------------------------------------------------------------
    for (TermVariable* tv : formal_params) {
        if (!tv) continue;
        NtId nt = find_nt(tv->sort());
        if (nt != kInvalidNt) {
            add_unique_var(g, nt, tv, seen_leaves);
        }
    }
    for (Term* t : opts.extra_terms) {
        if (!t) continue;
        NtId nt = find_nt(t->sort());
        if (nt == kInvalidNt) continue;
        if (t->is_variable()) {
            add_unique_var(g, nt, t, seen_leaves);
        } else if (t->free_vars().empty()) {
            add_unique_const(g, nt, t, seen_leaves);
        } else if (seen_leaves[nt].insert(t).second) {
            g.add_rule(nt, GrammarRule::make_template(t, {}, {}));
        }
    }

    // -------------------------------------------------------------------------
    // Phase 4: Theory-specific constants and operators for every sort.
    // -------------------------------------------------------------------------
    for (size_t i = 0; i < ordered_sorts.size(); ++i) {
        Sort* s = ordered_sorts[i];
        const NtId nt = static_cast<NtId>(i);

        if (s->is_bool_sort()) {
            add_unique_const(g, nt, th.true_term(), seen_leaves);
            add_unique_const(g, nt, th.false_term(), seen_leaves);
            add_op_if_valid(g, nt, th.not_fun(), {nt});
            add_op_if_valid(g, nt, th.and_fun(), {nt, nt});
            if (opts.use_disj) {
                add_op_if_valid(g, nt, th.or_fun(), {nt, nt});
            }
            if (any_term) {
                add_op_if_valid(g, nt, th.xor_fun(), {nt, nt});
                add_op_if_valid(g, nt, th.implies_fun(), {nt, nt});
            }
        } else if (s->is_int_sort()) {
            add_unique_const(g, nt, th.numeral(0, s), seen_leaves);
            add_unique_const(g, nt, th.numeral(1, s), seen_leaves);
            if (add_any_const) {
                g.add_rule(nt, GrammarRule::make_any_constant());
            }
            add_named_op(th, g, nt, smtlib::PLUS, {nt, nt});
            add_named_op(th, g, nt, smtlib::MINUS, {nt, nt});
            if (!concise) {
                add_named_op(th, g, nt, smtlib::MINUS, {nt});
            }
            if (nonlinear) {
                add_named_op(th, g, nt, smtlib::MUL, {nt, nt});
            }
            if (opts.include_div_mod || any_term) {
                add_named_op(th, g, nt, smtlib::DIV, {nt, nt});
                add_named_op(th, g, nt, smtlib::MOD, {nt, nt});
                add_named_op(th, g, nt, smtlib::ABS, {nt});
            }
            if (str_nt != kInvalidNt) {
                add_named_op(th, g, nt, smtlib::STR_LEN, {str_nt});
                add_named_op(th, g, nt, smtlib::STR_INDEXOF, {str_nt, str_nt, nt});
                if (!concise) {
                    add_named_op(th, g, nt, smtlib::STR_TO_INT, {str_nt});
                }
            }
            if (any_term && real_nt != kInvalidNt && th.is_ira()) {
                add_op_if_valid(g, nt, th.get_to_int_fun(), {real_nt});
            }
            if (use_ite && bool_nt != kInvalidNt) {
                add_op_if_valid(g, nt, th.get_ite_fun(s), {bool_nt, nt, nt});
            }
        } else if (s->is_real_sort()) {
            add_unique_const(g, nt, th.constant(Rational::zero(), s), seen_leaves);
            add_unique_const(g, nt, th.constant(Rational::one(), s), seen_leaves);
            if (add_any_const) {
                g.add_rule(nt, GrammarRule::make_any_constant());
            }
            add_named_op(th, g, nt, smtlib::PLUS, {nt, nt});
            add_named_op(th, g, nt, smtlib::MINUS, {nt, nt});
            if (!concise) {
                add_named_op(th, g, nt, smtlib::MINUS, {nt});
            }
            if (nonlinear) {
                add_named_op(th, g, nt, smtlib::MUL, {nt, nt});
                if (any_term) {
                    add_named_op(th, g, nt, smtlib::DIVIDE, {nt, nt});
                }
            }
            if (int_nt != kInvalidNt && th.is_ira()) {
                add_op_if_valid(g, nt, th.get_to_real_fun(), {int_nt});
            }
            if (use_ite && bool_nt != kInvalidNt) {
                add_op_if_valid(g, nt, th.get_ite_fun(s), {bool_nt, nt, nt});
            }
        } else if (s->is_bitvec_sort()) {
            const uint32_t w = s->bitvec_width();
            add_unique_const(g, nt, th.bitvec_const(BigInt::zero(), w), seen_leaves);
            add_unique_const(g, nt, th.bitvec_const(BigInt::one(), w), seen_leaves);
            if (opts.add_bv_special_consts && w >= 2) {
                BigInt all_ones = BigInt::pow2(w) - BigInt::one();
                BigInt min_signed = BigInt::pow2(w - 1);
                BigInt max_signed = min_signed - BigInt::one();
                add_unique_const(g, nt, th.bitvec_const(all_ones, w), seen_leaves);
                add_unique_const(g, nt, th.bitvec_const(min_signed, w), seen_leaves);
                add_unique_const(g, nt, th.bitvec_const(max_signed, w), seen_leaves);
            }
            if (add_any_const) {
                g.add_rule(nt, GrammarRule::make_any_constant());
            }
            add_named_op(th, g, nt, smtlib::BVNOT, {nt});
            add_named_op(th, g, nt, smtlib::BVNEG, {nt});
            add_named_op(th, g, nt, smtlib::BVAND, {nt, nt});
            add_named_op(th, g, nt, smtlib::BVADD, {nt, nt});
            add_named_op(th, g, nt, smtlib::BVSHL, {nt, nt});
            add_named_op(th, g, nt, smtlib::BVLSHR, {nt, nt});
            if (!concise) {
                add_named_op(th, g, nt, smtlib::BVOR, {nt, nt});
                add_named_op(th, g, nt, smtlib::BVXOR, {nt, nt});
                add_named_op(th, g, nt, smtlib::BVSUB, {nt, nt});
                add_named_op(th, g, nt, smtlib::BVMUL, {nt, nt});
                add_named_op(th, g, nt, smtlib::BVASHR, {nt, nt});
                add_named_op(th, g, nt, smtlib::BVUDIV, {nt, nt});
                add_named_op(th, g, nt, smtlib::BVUREM, {nt, nt});
            }
            if (any_term) {
                add_named_op(th, g, nt, smtlib::BVSDIV, {nt, nt});
                add_named_op(th, g, nt, smtlib::BVSREM, {nt, nt});
                add_named_op(th, g, nt, smtlib::BVNAND, {nt, nt});
                add_named_op(th, g, nt, smtlib::BVNOR, {nt, nt});
                add_named_op(th, g, nt, smtlib::BVXNOR, {nt, nt});
            }
            if (use_ite && bool_nt != kInvalidNt) {
                add_op_if_valid(g, nt, th.get_ite_fun(s), {bool_nt, nt, nt});
            }
        } else if (s->is_rm_sort()) {
            add_unique_const(g, nt, th.rm_const(fp::RoundingMode::RNE), seen_leaves);
            add_unique_const(g, nt, th.rm_const(fp::RoundingMode::RNA), seen_leaves);
            add_unique_const(g, nt, th.rm_const(fp::RoundingMode::RTP), seen_leaves);
            add_unique_const(g, nt, th.rm_const(fp::RoundingMode::RTN), seen_leaves);
            add_unique_const(g, nt, th.rm_const(fp::RoundingMode::RTZ), seen_leaves);
            if (any_term && use_ite && bool_nt != kInvalidNt) {
                add_op_if_valid(g, nt, th.get_ite_fun(s), {bool_nt, nt, nt});
            }
        } else if (s->is_fp_sort()) {
            const uint32_t eb = s->fp_exp_width();
            const uint32_t sb = s->fp_sig_width();
            add_unique_const(g, nt, th.fp_pos_zero(eb, sb), seen_leaves);
            if (!concise) {
                add_unique_const(g, nt, th.fp_neg_zero(eb, sb), seen_leaves);
                add_unique_const(g, nt, th.fp_pos_inf(eb, sb), seen_leaves);
                add_unique_const(g, nt, th.fp_neg_inf(eb, sb), seen_leaves);
                add_unique_const(g, nt, th.fp_nan(eb, sb), seen_leaves);
                // IEEE-754 +1.0: sign = 0, exp = 2^(eb-1) - 1, sig = 0.
                BigInt one_bits = (BigInt::pow2(eb - 1) - BigInt::one()) << (sb - 1);
                add_unique_const(g, nt, th.fp_const(one_bits, eb, sb), seen_leaves);
            }
            if (add_any_const) {
                g.add_rule(nt, GrammarRule::make_any_constant());
            }
            add_named_op(th, g, nt, smtlib::FP_NEG, {nt});
            add_named_op(th, g, nt, smtlib::FP_ABS, {nt});
            if (!concise) {
                add_named_op(th, g, nt, smtlib::FP_MIN, {nt, nt});
                add_named_op(th, g, nt, smtlib::FP_MAX, {nt, nt});
            }
            if (rm_nt != kInvalidNt) {
                add_named_op(th, g, nt, smtlib::FP_ADD, {rm_nt, nt, nt});
                add_named_op(th, g, nt, smtlib::FP_SUB, {rm_nt, nt, nt});
                add_named_op(th, g, nt, smtlib::FP_MUL, {rm_nt, nt, nt});
                add_named_op(th, g, nt, smtlib::FP_DIV, {rm_nt, nt, nt});
                if (!concise) {
                    add_named_op(th, g, nt, smtlib::FP_SQRT, {rm_nt, nt});
                }
                if (any_term) {
                    add_named_op(th, g, nt, smtlib::FP_RTI, {rm_nt, nt});
                }
            }
            if (use_ite && bool_nt != kInvalidNt) {
                add_op_if_valid(g, nt, th.get_ite_fun(s), {bool_nt, nt, nt});
            }
        } else if (s->is_string_sort()) {
            add_unique_const(g, nt, th.string_lit(""), seen_leaves);
            if (!concise && seen_leaves[nt].size() <= 1) {
                add_unique_const(g, nt, th.string_lit("a"), seen_leaves);
            }
            if (add_any_const) {
                g.add_rule(nt, GrammarRule::make_any_constant());
            }
            add_named_op(th, g, nt, smtlib::STR_CONCAT, {nt, nt});
            add_named_op(th, g, nt, smtlib::STR_REPLACE, {nt, nt, nt});
            if (any_term) {
                add_named_op(th, g, nt, smtlib::STR_REPLACE_ALL, {nt, nt, nt});
            }
            if (int_nt != kInvalidNt) {
                add_named_op(th, g, nt, smtlib::STR_SUBSTR, {nt, int_nt, int_nt});
                if (!concise) {
                    add_named_op(th, g, nt, smtlib::STR_AT, {nt, int_nt});
                    add_named_op(th, g, nt, smtlib::STR_FROM_INT, {int_nt});
                }
            }
            if (use_ite && bool_nt != kInvalidNt) {
                add_op_if_valid(g, nt, th.get_ite_fun(s), {bool_nt, nt, nt});
            }
        } else if (s->is_array_sort()) {
            const NtId idx_nt = find_nt(s->args()[0]);
            const NtId elem_nt = find_nt(s->args()[1]);
            if (elem_nt != kInvalidNt) {
                add_op_if_valid(g, nt, th.get_const_array_fun(s), {elem_nt});
            }
            if (idx_nt != kInvalidNt && elem_nt != kInvalidNt) {
                add_op_if_valid(g, nt, th.get_store_fun(s), {nt, idx_nt, elem_nt});
                add_op_if_valid(g, elem_nt, th.get_select_fun(s), {nt, idx_nt});
            }
            if (use_ite && bool_nt != kInvalidNt) {
                add_op_if_valid(g, nt, th.get_ite_fun(s), {bool_nt, nt, nt});
            }
        } else if (s->is_datatype_sort()) {
            SortSymbol* sym = s->symbol();
            auto dt_args = s->args();
            const auto& ctors = sym->dt_constructors();
            for (size_t ci = 0; ci < ctors.size(); ++ci) {
                FunctionSymbol* ctor_fs = th.instantiate_dt_constructor(sym, ci, dt_args);
                std::vector<NtId> arg_nts;
                bool ok = true;
                for (Sort* ps : ctor_fs->param_sorts()) {
                    NtId cnt = find_nt(ps);
                    if (cnt == kInvalidNt) {
                        ok = false;
                        break;
                    }
                    arg_nts.push_back(cnt);
                }
                if (ok) {
                    if (arg_nts.empty()) {
                        add_unique_const(g, nt, th.term(ctor_fs), seen_leaves);
                    } else {
                        add_op_if_valid(g, nt, ctor_fs, std::move(arg_nts));
                    }
                }
                for (size_t si = 0; si < ctors[ci].selectors.size(); ++si) {
                    FunctionSymbol* sel_fs = th.instantiate_dt_selector(sym, ci, si, dt_args);
                    NtId sel_ret_nt = find_nt(sel_fs->return_sort());
                    if (sel_ret_nt != kInvalidNt) {
                        add_op_if_valid(g, sel_ret_nt, sel_fs, {nt});
                    }
                }
            }
            if (use_ite && bool_nt != kInvalidNt) {
                add_op_if_valid(g, nt, th.get_ite_fun(s), {bool_nt, nt, nt});
            }
        } else if (s->is_finite_field_sort()) {
            BigInt order = s->ff_order();
            add_unique_const(g, nt, th.ff_const(BigInt::zero(), order), seen_leaves);
            add_unique_const(g, nt, th.ff_const(BigInt::one(), order), seen_leaves);
            if (add_any_const) {
                g.add_rule(nt, GrammarRule::make_any_constant());
            }
            add_named_op(th, g, nt, smtlib::FF_ADD, {nt, nt});
            add_named_op(th, g, nt, smtlib::FF_MUL, {nt, nt});
            add_named_op(th, g, nt, smtlib::FF_NEG, {nt});
            if (any_term) {
                add_named_op(th, g, nt, smtlib::FF_SUB, {nt, nt});
            }
            if (use_ite && bool_nt != kInvalidNt) {
                add_op_if_valid(g, nt, th.get_ite_fun(s), {bool_nt, nt, nt});
            }
        } else {
            // Uninterpreted or RegLan sort: add ITE if enabled; leaves come from params/extra_terms/extra_funs.
            if (use_ite && bool_nt != kInvalidNt) {
                add_op_if_valid(g, nt, th.get_ite_fun(s), {bool_nt, nt, nt});
            }
        }

        // Cross-sort Boolean predicates & comparisons added to bool_nt.
        if (bool_nt != kInvalidNt && !s->is_bool_sort()) {
            add_op_if_valid(g, bool_nt, th.get_equals_fun(s), {nt, nt});
            if (s->is_int_sort() || s->is_real_sort()) {
                add_named_op(th, g, bool_nt, smtlib::LEQ, {nt, nt});
                if (!concise) {
                    add_named_op(th, g, bool_nt, smtlib::LT, {nt, nt});
                }
                if (any_term) {
                    add_named_op(th, g, bool_nt, smtlib::GEQ, {nt, nt});
                    add_named_op(th, g, bool_nt, smtlib::GT, {nt, nt});
                }
            } else if (s->is_bitvec_sort()) {
                add_named_op(th, g, bool_nt, smtlib::BVULT, {nt, nt});
                add_named_op(th, g, bool_nt, smtlib::BVSLT, {nt, nt});
                if (!concise) {
                    add_named_op(th, g, bool_nt, smtlib::BVULE, {nt, nt});
                    add_named_op(th, g, bool_nt, smtlib::BVSLE, {nt, nt});
                }
            } else if (s->is_fp_sort()) {
                add_named_op(th, g, bool_nt, smtlib::FP_LEQ, {nt, nt});
                add_named_op(th, g, bool_nt, smtlib::FP_IS_NAN, {nt});
                if (!concise) {
                    add_named_op(th, g, bool_nt, smtlib::FP_LT, {nt, nt});
                    add_named_op(th, g, bool_nt, smtlib::FP_EQ, {nt, nt});
                    add_named_op(th, g, bool_nt, smtlib::FP_IS_ZERO, {nt});
                    add_named_op(th, g, bool_nt, smtlib::FP_IS_INFINITE, {nt});
                }
                if (any_term) {
                    add_named_op(th, g, bool_nt, smtlib::FP_IS_NORMAL, {nt});
                    add_named_op(th, g, bool_nt, smtlib::FP_IS_SUBNORMAL, {nt});
                    add_named_op(th, g, bool_nt, smtlib::FP_IS_NEGATIVE, {nt});
                    add_named_op(th, g, bool_nt, smtlib::FP_IS_POSITIVE, {nt});
                }
            } else if (s->is_string_sort()) {
                add_named_op(th, g, bool_nt, smtlib::STR_CONTAINS, {nt, nt});
                if (!concise) {
                    add_named_op(th, g, bool_nt, smtlib::STR_PREFIXOF, {nt, nt});
                    add_named_op(th, g, bool_nt, smtlib::STR_SUFFIXOF, {nt, nt});
                }
                if (any_term) {
                    add_named_op(th, g, bool_nt, smtlib::STR_LT, {nt, nt});
                    add_named_op(th, g, bool_nt, smtlib::STR_LEQ, {nt, nt});
                    add_named_op(th, g, bool_nt, smtlib::STR_IS_DIGIT, {nt});
                }
            } else if (s->is_datatype_sort()) {
                SortSymbol* sym = s->symbol();
                const auto& ctors = sym->dt_constructors();
                if (ctors.size() > 1) {
                    for (const auto& c : ctors) {
                        add_op_if_valid(g, bool_nt, th.instantiate_dt_tester(sym, c.name, s), {nt});
                    }
                }
            }
        }
    }

    // -------------------------------------------------------------------------
    // Phase 5: Uninterpreted / extra function applications.
    // -------------------------------------------------------------------------
    for (FunctionSymbol* fs : eff_funs) {
        NtId ret_nt = find_nt(fs->return_sort());
        if (ret_nt == kInvalidNt) continue;
        std::vector<NtId> arg_nts;
        bool ok = true;
        for (Sort* ps : fs->param_sorts()) {
            NtId cnt = find_nt(ps);
            if (cnt == kInvalidNt) {
                ok = false;
                break;
            }
            arg_nts.push_back(cnt);
        }
        if (!ok) continue;
        if (arg_nts.empty()) {
            add_unique_const(g, ret_nt, th.term(fs), seen_leaves);
        } else {
            add_op_if_valid(g, ret_nt, fs, std::move(arg_nts));
        }
    }

    g.prune_unproductive();
    return g;
}

} // namespace helix::sygus
