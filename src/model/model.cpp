#include "model/model.hpp"
#include "logic/pb_utils.hpp"
#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "proof/model_prover.hpp"
#include "theory/fp/fp_rewriter.hpp"
#include "theory/fp/fp_value.hpp"
#include "theory/strings/string_model.hpp"
#include "theory/strings/string_rewriter.hpp"
#include "theory/strings/string_theory.hpp"
#include "theory/strings/unicode_string.hpp"

#include <sstream>
#include <unordered_set>

namespace helix {

ModelBuilder::ModelBuilder(Theory& theory, DPLLEngine& engine, CClosure& cc,
                           LinArSolve& linar, Clausifier& clausifier, bool partial)
    : th_(theory), engine_(engine), cc_(cc), linar_(linar),
      clausifier_(clausifier), partial_(partial) {}

Term* ModelBuilder::get_default_value(Sort* sort) {
    std::unordered_set<Sort*> visiting;
    return get_default_value(sort, visiting);
}

Term* ModelBuilder::get_default_value(Sort* sort, std::unordered_set<Sort*>& visiting) {
    Sort* rs = sort->real_sort();
    if (rs->is_bool_sort()) return th_.false_term();
    if (rs->is_int_sort()) return th_.numeral(0, rs);
    if (rs->is_real_sort()) return th_.constant(Rational::zero(), rs);
    if (rs->is_bitvec_sort()) return th_.bitvec_const(BigInt(0), rs->bitvec_width());
    if (rs->is_fp_sort()) return th_.fp_pos_zero(rs->fp_exp_width(), rs->fp_sig_width());
    if (rs->is_rm_sort()) return th_.rm_const(fp::RoundingMode::RNE);
    if (rs->is_finite_field_sort()) return th_.ff_const(BigInt(0), rs->ff_order());
    if (rs->is_string_sort()) return th_.string_lit("");
    if (rs->is_reglan_sort()) {
        if (FunctionSymbol* rn = th_.get_function(smtlib::RE_NONE)) return th_.term(rn);
        return th_.term(th_.get_or_create_model_value("@re0", rs));
    }
    if (rs->is_array_sort()) {
        if (visiting.size() >= 16 || !visiting.insert(rs).second) {
            return th_.term(th_.get_or_create_model_value("@0", rs));
        }
        Term* elem = get_default_value(rs->args()[1], visiting);
        visiting.erase(rs);
        FunctionSymbol* cf = th_.get_const_array_fun(rs);
        return th_.term(cf, elem);
    }
    if (rs->is_datatype_sort()) {
        if (visiting.size() >= 16 || !visiting.insert(rs).second) {
            return th_.term(th_.get_or_create_model_value("@0", rs));
        }
        const auto& ctors = rs->symbol()->dt_constructors();
        // Prefer nullary constructors first.
        for (const auto& c : ctors) {
            if (c.selector_sorts.empty()) {
                visiting.erase(rs);
                FunctionSymbol* cf = th_.get_function_with_result(c.name, {}, rs, {});
                return th_.term(cf);
            }
        }
        // Otherwise pick a constructor that does not directly recurse into any active sort.
        for (const auto& c : ctors) {
            bool hits_cycle = false;
            for (Sort* s : c.selector_sorts) {
                Sort* ms = s->map_sort(rs->args())->real_sort();
                if (visiting.count(ms)) { hits_cycle = true; break; }
            }
            if (!hits_cycle) {
                std::vector<Term*> args;
                std::vector<Sort*> ss;
                args.reserve(c.selector_sorts.size());
                ss.reserve(c.selector_sorts.size());
                for (Sort* s : c.selector_sorts) {
                    Sort* ms = s->map_sort(rs->args())->real_sort();
                    ss.push_back(ms);
                    args.push_back(get_default_value(ms, visiting));
                }
                visiting.erase(rs);
                FunctionSymbol* cf = th_.get_function_with_result(c.name, {}, rs, ss);
                return th_.term(cf, args);
            }
        }
        visiting.erase(rs);
        FunctionSymbol* mv = th_.get_or_create_model_value("@0", rs);
        return th_.term(mv);
    }
    // Uninterpreted sort: return @0
    FunctionSymbol* mv = th_.get_or_create_model_value("@0", rs);
    return th_.term(mv);
}

Term* ModelBuilder::build_dt_value(CCTerm* rep, std::unordered_set<CCTerm*>& visiting) {
    if (auto it = class_vals_.find(rep); it != class_vals_.end()) return it->second;
    if (!visiting.insert(rep).second) return get_default_value(rep->sort());
    for (CCTerm* m : rep->members) {
        if (m->is_app() && m->as_app()->func()->is_constructor()) {
            CCAppTerm* app = m->as_app();
            std::vector<Term*> args;
            args.reserve(app->num_args());
            for (CCTerm* a : app->args()) {
                CCTerm* ar = a->rep();
                Term* av = ar->sort()->is_datatype_sort()
                    ? build_dt_value(ar, visiting)
                    : get_class_value(ar);
                args.push_back(av);
            }
            Term* v = th_.term(app->func(), args);
            class_vals_[rep] = v;
            visiting.erase(rep);
            return v;
        }
    }
    visiting.erase(rep);
    Term* v = get_default_value(rep->sort());
    class_vals_[rep] = v;
    return v;
}

static size_t array_sort_depth(Sort* s) {
    if (!s) return 0;
    Sort* rs = s->real_sort();
    if (!rs->is_array_sort()) return 0;
    size_t kd = array_sort_depth(rs->args()[0]);
    size_t vd = array_sort_depth(rs->args()[1]);
    return 1 + (kd > vd ? kd : vd);
}

static void collect_store_indices(Term* arr, std::unordered_set<Term*>& out) {
    while (arr && arr->is_application()) {
        auto* aa = arr->as_app();
        if (aa->function()->name() != smtlib::STORE) break;
        out.insert(aa->param(1));
        arr = aa->param(0);
    }
}

Term* ModelBuilder::canonical_store(Term* base, Term* idx, Term* val) {
    Sort* rs = base->sort()->real_sort();
    std::vector<std::pair<Term*, Term*>> entries;
    entries.emplace_back(idx, val);
    Term* cur = base;
    while (cur->is_application() && cur->as_app()->function()->name() == smtlib::STORE) {
        auto* sa = cur->as_app();
        Term* si = sa->param(1);
        Term* sv = sa->param(2);
        bool seen = false;
        for (const auto& [k, _] : entries) {
            if (model_values_equal(k, si)) { seen = true; break; }
        }
        if (!seen) entries.emplace_back(si, sv);
        cur = sa->param(0);
    }
    Term* base_default = nullptr;
    if (cur->is_application() && cur->as_app()->function()->name() == smtlib::CONST_SYM) {
        base_default = cur->as_app()->param(0);
    }
    std::vector<std::pair<Term*, Term*>> filtered;
    for (auto& [k, v] : entries) {
        if (base_default && model_values_equal(v, base_default)) continue;
        filtered.emplace_back(k, v);
    }
    std::sort(filtered.begin(), filtered.end(), [](const auto& a, const auto& b) {
        return a.first->to_string() < b.first->to_string();
    });
    FunctionSymbol* store_f = th_.get_store_fun(rs);
    Term* res = cur;
    for (auto& [k, v] : filtered) {
        res = th_.term(store_f, res, k, v);
    }
    return res;
}

Term* ModelBuilder::make_reglan_candidate(uint64_t idx, Sort* rs) {
    if (idx == 0) {
        if (FunctionSymbol* rn = th_.get_function(smtlib::RE_NONE)) return th_.term(rn);
    }
    Sort* ss = th_.get_string_sort();
    Sort* p1[1] = {ss};
    FunctionSymbol* to_re = ss ? th_.get_function(smtlib::STR_TO_RE, p1) : nullptr;
    if (!to_re) {
        return th_.term(th_.get_or_create_model_value("@re" + std::to_string(idx), rs));
    }
    if (idx == 1) return th_.term(to_re, th_.string_lit(""));
    uint64_t n = idx - 2;
    std::string s;
    do {
        s.push_back(static_cast<char>('a' + (n % 26ULL)));
        n /= 26ULL;
    } while (n > 0);
    return th_.term(to_re, th_.string_lit(s));
}

Term* ModelBuilder::build_reglan_value(CCTerm* rep,
                                       std::unordered_set<CCTerm*>& visiting,
                                       std::vector<Term*>& used_reglans) {
    if (!rep) return get_default_value(th_.get_reglan_sort());
    rep = rep->rep();
    if (auto it = class_vals_.find(rep); it != class_vals_.end()) return it->second;
    if (!visiting.insert(rep).second) return get_default_value(rep->sort());

    // 1. Prefer resolving a built-in RegLan constructor/constant member in this EQC.
    for (CCTerm* m : rep->members) {
        Term* ft = m->flat_term();
        if (!ft || !ft->is_application()) continue;
        auto* app = ft->as_app();
        FunctionSymbol* fn = app->function();
        if (fn->is_uninterpreted() || !strings::StringState::is_string_or_regex_op_name(fn->name())) {
            continue;
        }
        if (app->num_params() == 0) {
            class_vals_[rep] = ft;
            used_reglans.push_back(ft);
            visiting.erase(rep);
            return ft;
        }
        if (m->is_app()) {
            CCAppTerm* ca = m->as_app();
            bool has_cycle = false;
            for (CCTerm* a : ca->args()) {
                if (a->sort()->real_sort()->is_reglan_sort() && visiting.count(a->rep())) {
                    has_cycle = true;
                    break;
                }
            }
            if (has_cycle) continue;
            std::vector<Term*> args;
            args.reserve(ca->num_args());
            for (CCTerm* a : ca->args()) {
                if (a->sort()->real_sort()->is_reglan_sort()) {
                    args.push_back(build_reglan_value(a->rep(), visiting, used_reglans));
                } else {
                    args.push_back(get_class_value(a->rep()));
                }
            }
            Term* v = th_.term(ca->func(), args);
            class_vals_[rep] = v;
            used_reglans.push_back(v);
            visiting.erase(rep);
            return v;
        }
    }

    // 2. Leaf RegLan EQC (variable / UF / selector): pick a fresh concrete ground RegLan value
    // avoiding hard-disequal EQCs and softly avoiding already-used RegLan values.
    std::vector<Term*> forbidden;
    for (const auto& d : cc_.diseq_stack()) {
        if (!d.a || !d.b || !d.a->sort()->real_sort()->is_reglan_sort()) continue;
        CCTerm* ra = d.a->rep();
        CCTerm* rb = d.b->rep();
        CCTerm* other = (ra == rep && rb != rep) ? rb : ((rb == rep && ra != rep) ? ra : nullptr);
        if (!other) continue;
        if (auto it = class_vals_.find(other); it != class_vals_.end()) {
            forbidden.push_back(it->second);
        }
    }
    auto conflicts_with = [&](Term* cand, const std::vector<Term*>& avoid) -> bool {
        for (Term* av : avoid) {
            if (model_values_equal(cand, av)) return true;
        }
        return false;
    };

    Sort* rs = rep->sort()->real_sort();
    Term* chosen = nullptr;
    const uint64_t soft_limit = static_cast<uint64_t>(used_reglans.size() + forbidden.size() + 32);
    for (uint64_t i = 0; i < soft_limit; ++i) {
        Term* cand = make_reglan_candidate(i, rs);
        if (!conflicts_with(cand, forbidden) && !conflicts_with(cand, used_reglans)) {
            chosen = cand;
            break;
        }
    }
    if (!chosen) {
        const uint64_t hard_limit = static_cast<uint64_t>(forbidden.size() + 32);
        for (uint64_t i = 0; i < hard_limit; ++i) {
            Term* cand = make_reglan_candidate(i, rs);
            if (!conflicts_with(cand, forbidden)) {
                chosen = cand;
                break;
            }
        }
    }
    if (!chosen) chosen = get_default_value(rs);

    class_vals_[rep] = chosen;
    used_reglans.push_back(chosen);
    visiting.erase(rep);
    return chosen;
}

Term* ModelBuilder::pick_distinct_value(Sort* sort, Term* avoid) {
    Sort* rs = sort->real_sort();
    if (rs->is_bool_sort()) {
        return avoid == th_.true_term() ? th_.false_term() : th_.true_term();
    }
    if (rs->is_int_sort()) {
        Term* z = th_.numeral(0, rs);
        return avoid == z ? th_.numeral(1, rs) : z;
    }
    if (rs->is_real_sort()) {
        Term* z = th_.constant(Rational::zero(), rs);
        return avoid == z ? th_.constant(Rational::one(), rs) : z;
    }
    if (rs->is_bitvec_sort()) {
        uint32_t w = rs->bitvec_width();
        Term* z = th_.bitvec_const(BigInt(0), w);
        return avoid == z ? th_.bitvec_const(BigInt(1), w) : z;
    }
    if (rs->is_fp_sort()) {
        uint32_t eb = rs->fp_exp_width();
        uint32_t sb = rs->fp_sig_width();
        Term* pz = th_.fp_pos_zero(eb, sb);
        return avoid == pz ? th_.fp_neg_zero(eb, sb) : pz;
    }
    if (rs->is_rm_sort()) {
        Term* rne = th_.rm_const(fp::RoundingMode::RNE);
        return avoid == rne ? th_.rm_const(fp::RoundingMode::RNA) : rne;
    }
    if (rs->is_finite_field_sort()) {
        BigInt order = rs->ff_order();
        Term* z = th_.ff_const(BigInt(0), order);
        return avoid == z ? th_.ff_const(BigInt(1), order) : z;
    }
    if (rs->is_string_sort()) {
        Term* emp = th_.string_lit("");
        return avoid == emp ? th_.string_lit("a") : emp;
    }
    if (rs->is_reglan_sort()) {
        for (uint64_t i = 0; i < 64; ++i) {
            Term* cand = make_reglan_candidate(i, rs);
            if (!avoid || !model_values_equal(cand, avoid)) return cand;
        }
        return make_reglan_candidate(1, rs);
    }
    if (rs->is_array_sort()) {
        std::unordered_set<Term*> forb;
        if (avoid) forb.insert(avoid);
        return pick_fresh_value(rs, forb);
    }
    if (rs->is_datatype_sort()) {
        const auto& ctors = rs->symbol()->dt_constructors();
        for (const auto& c : ctors) {
            std::vector<Term*> args;
            std::vector<Sort*> ss;
            for (Sort* s : c.selector_sorts) {
                Sort* ms = s->map_sort(rs->args())->real_sort();
                ss.push_back(ms);
                args.push_back(get_default_value(ms));
            }
            FunctionSymbol* cf = th_.get_function_with_result(c.name, {}, rs, ss);
            Term* cand = th_.term(cf, args);
            if (cand != avoid) return cand;
        }
        return nullptr;
    }
    Term* m0 = th_.term(th_.get_or_create_model_value("@0", rs));
    if (m0 != avoid) return m0;
    return th_.term(th_.get_or_create_model_value("@1", rs));
}

Term* ModelBuilder::pick_fresh_value(Sort* sort, const std::unordered_set<Term*>& forbidden) {
    Sort* rs = sort->real_sort();
    if (rs->is_bool_sort()) {
        if (!forbidden.count(th_.false_term())) return th_.false_term();
        if (!forbidden.count(th_.true_term())) return th_.true_term();
        return nullptr;
    }
    if (rs->is_int_sort() || rs->is_real_sort()) {
        auto& used = rs->is_int_sort() ? used_int_vals_ : used_real_vals_;
        int64_t& ctr = rs->is_int_sort() ? fresh_int_ctr_ : fresh_real_ctr_;
        for (int tries = 0; tries < 100000; ++tries) {
            Rational r = Rational::value_of(ctr++, 1);
            if (used.count(r)) continue;
            Term* cand = normalize_constant(th_, th_.constant(r, rs));
            if (forbidden.count(cand)) continue;
            used.insert(r);
            return cand;
        }
        return nullptr;
    }
    if (rs->is_bitvec_sort()) {
        uint32_t w = rs->bitvec_width();
        uint64_t limit = (w < 16) ? (1ULL << w) : 65536ULL;
        for (uint64_t i = 0; i < limit; ++i) {
            Term* cand = th_.bitvec_const(BigInt(std::to_string(i)), w);
            if (!forbidden.count(cand)) return cand;
        }
        return nullptr;
    }
    if (rs->is_fp_sort()) {
        uint32_t eb = rs->fp_exp_width();
        uint32_t sb = rs->fp_sig_width();
        uint32_t tot = eb + sb;
        uint64_t limit = (tot < 16) ? (1ULL << tot) : 65536ULL;
        for (uint64_t i = 0; i < limit; ++i) {
            Term* cand = th_.fp_const(BigInt(i), eb, sb);
            if (!forbidden.count(cand)) return cand;
        }
        return nullptr;
    }
    if (rs->is_rm_sort()) {
        for (fp::RoundingMode rm : {fp::RoundingMode::RNE, fp::RoundingMode::RNA,
                                    fp::RoundingMode::RTP, fp::RoundingMode::RTN,
                                    fp::RoundingMode::RTZ}) {
            Term* cand = th_.rm_const(rm);
            if (!forbidden.count(cand)) return cand;
        }
        return nullptr;
    }
    if (rs->is_finite_field_sort()) {
        BigInt order = rs->ff_order();
        uint64_t limit = 65536ULL;
        for (uint64_t i = 0; i < limit && BigInt(std::to_string(i)).compare(order) < 0; ++i) {
            Term* cand = th_.ff_const(BigInt(std::to_string(i)), order);
            if (!forbidden.count(cand)) return cand;
        }
        return nullptr;
    }
    if (rs->is_string_sort()) {
        std::unordered_set<strings::UString, strings::UStringHash> forb_u;
        for (Term* f : forbidden) {
            if (f && f->is_constant() && f->as_const()->is_string()) {
                forb_u.insert(strings::from_utf8(f->as_const()->raw_string()));
            }
        }
        strings::UString s = strings::StringModelBuilder::synthesize_string(std::nullopt, forb_u, {});
        return th_.string_lit(s.to_utf8());
    }
    if (rs->is_reglan_sort()) {
        const uint64_t limit = static_cast<uint64_t>(forbidden.size() + 64);
        for (uint64_t i = 0; i < limit; ++i) {
            Term* cand = make_reglan_candidate(i, rs);
            bool conflict = false;
            for (Term* f : forbidden) {
                if (model_values_equal(cand, f)) { conflict = true; break; }
            }
            if (!conflict) return cand;
        }
        return nullptr;
    }
    if (rs->is_array_sort()) {
        auto& used = used_arr_vals_by_sort_[rs];
        Term* def_arr = get_default_value(rs);
        if (!forbidden.count(def_arr) && !used.count(def_arr)) {
            used.insert(def_arr);
            return def_arr;
        }
        Sort* ks = rs->args()[0]->real_sort();
        Sort* vs = rs->args()[1]->real_sort();
        Term* def_v = get_default_value(vs);
        std::unordered_set<Term*> k_forb;
        for (Term* f : forbidden) collect_store_indices(f, k_forb);
        for (Term* u : used) collect_store_indices(u, k_forb);
        for (int attempt = 0; attempt < 16; ++attempt) {
            Term* fk = pick_fresh_value(ks, k_forb);
            if (!fk) break;
            k_forb.insert(fk);
            Term* alt = pick_distinct_value(vs, def_v);
            if (!alt) break;
            Term* cand = canonical_store(def_arr, fk, alt);
            if (!forbidden.count(cand) && !used.count(cand)) {
                used.insert(cand);
                return cand;
            }
        }
        // Finite/nested key fallback: enumerate concrete keys of `ks` (including already-used
        // array values of `ks` when `ks` itself is an array sort!) and try 1-key / 2-key stores.
        std::vector<Term*> cand_ks;
        auto push_k = [&](Term* k) {
            if (!k) return;
            for (Term* e : cand_ks) {
                if (e == k || model_values_equal(e, k)) return;
            }
            cand_ks.push_back(k);
        };
        if (ks->is_bool_sort()) {
            push_k(th_.false_term());
            push_k(th_.true_term());
        } else if (ks->is_bitvec_sort()) {
            uint32_t w = ks->bitvec_width();
            uint64_t lim = (w < 8) ? (1ULL << w) : 16ULL;
            for (uint64_t i = 0; i < lim && cand_ks.size() < 16; ++i) {
                push_k(th_.bitvec_const(BigInt(std::to_string(i)), w));
            }
        } else if (ks->is_array_sort()) {
            push_k(get_default_value(ks));
            if (auto uit = used_arr_vals_by_sort_.find(ks); uit != used_arr_vals_by_sort_.end()) {
                for (Term* uk : uit->second) {
                    push_k(uk);
                    if (cand_ks.size() >= 16) break;
                }
            }
            if (Term* dk = pick_distinct_value(ks, get_default_value(ks))) push_k(dk);
        }
        std::vector<Term*> cand_vs;
        auto push_v = [&](Term* v) {
            if (!v || model_values_equal(v, def_v)) return;
            for (Term* e : cand_vs) {
                if (e == v || model_values_equal(e, v)) return;
            }
            cand_vs.push_back(v);
        };
        push_v(pick_distinct_value(vs, def_v));
        if (vs->is_array_sort()) {
            if (auto vit = used_arr_vals_by_sort_.find(vs); vit != used_arr_vals_by_sort_.end()) {
                for (Term* uv : vit->second) {
                    push_v(uv);
                    if (cand_vs.size() >= 8) break;
                }
            }
        }
        auto is_fresh = [&](Term* c) {
            if (forbidden.count(c) || used.count(c)) return false;
            if (ks->is_bool_sort() || (ks->is_bitvec_sort() && ks->bitvec_width() <= 4)) {
                for (Term* f : forbidden) if (model_values_equal(c, f)) return false;
                for (Term* u : used) if (model_values_equal(c, u)) return false;
            }
            return true;
        };
        for (Term* k : cand_ks) {
            for (Term* v : cand_vs) {
                Term* c1 = canonical_store(def_arr, k, v);
                if (is_fresh(c1)) { used.insert(c1); return c1; }
            }
        }
        for (size_t i = 0; i < cand_ks.size() && i < 8; ++i) {
            for (size_t j = i + 1; j < cand_ks.size() && j < 8; ++j) {
                for (Term* v1 : cand_vs) {
                    for (Term* v2 : cand_vs) {
                        Term* c2 = canonical_store(canonical_store(def_arr, cand_ks[i], v1), cand_ks[j], v2);
                        if (is_fresh(c2)) { used.insert(c2); return c2; }
                    }
                }
            }
        }
        return nullptr;
    }
    if (rs->is_datatype_sort()) {
        std::function<Term*(Sort*, const std::unordered_set<Term*>&, int)> pick_dt =
            [&](Sort* s_in, const std::unordered_set<Term*>& forb, int depth) -> Term* {
            Sort* drs = s_in->real_sort();
            const auto& ctors = drs->symbol()->dt_constructors();
            auto build_ctor_args = [&](const DataTypeConstructor& c,
                                       std::vector<Sort*>& out_ss,
                                       std::vector<Term*>& out_args) {
                out_ss.clear();
                out_args.clear();
                for (Sort* s : c.selector_sorts) {
                    Sort* ms = s->map_sort(drs->args())->real_sort();
                    out_ss.push_back(ms);
                    out_args.push_back(get_default_value(ms));
                }
            };
            // 1) Try each constructor with default arguments.
            for (const auto& c : ctors) {
                std::vector<Term*> args;
                std::vector<Sort*> ss;
                build_ctor_args(c, ss, args);
                FunctionSymbol* cf = th_.get_function_with_result(c.name, {}, drs, ss);
                Term* cand = th_.term(cf, args);
                if (!forb.count(cand)) return cand;
            }
            const size_t max_tries = forb.size() + 4;
            // 2) Vary one non-DT argument per constructor (without mutating global used_* sets).
            for (const auto& c : ctors) {
                if (c.selector_sorts.empty()) continue;
                std::vector<Term*> base_args;
                std::vector<Sort*> ss;
                build_ctor_args(c, ss, base_args);
                FunctionSymbol* cf = th_.get_function_with_result(c.name, {}, drs, ss);
                for (size_t i = 0; i < ss.size(); ++i) {
                    Sort* s = ss[i];
                    if (s->is_datatype_sort()) continue;
                    if (s->is_bool_sort()) {
                        for (Term* bv : {th_.false_term(), th_.true_term()}) {
                            if (bv == base_args[i]) continue;
                            std::vector<Term*> args = base_args;
                            args[i] = bv;
                            Term* cand = th_.term(cf, args);
                            if (!forb.count(cand)) return cand;
                        }
                    } else if (s->is_int_sort() || s->is_real_sort()) {
                        for (size_t k = 1; k <= max_tries; ++k) {
                            std::vector<Term*> args = base_args;
                            args[i] = normalize_constant(th_, th_.constant(Rational::value_of(static_cast<int64_t>(k), 1), s));
                            Term* cand = th_.term(cf, args);
                            if (!forb.count(cand)) return cand;
                        }
                    } else if (s->is_bitvec_sort()) {
                        uint32_t w = s->bitvec_width();
                        uint64_t limit = (w < 16) ? (1ULL << w) : max_tries;
                        for (uint64_t k = 1; k <= max_tries && k < limit; ++k) {
                            std::vector<Term*> args = base_args;
                            args[i] = th_.bitvec_const(BigInt(std::to_string(k)), w);
                            Term* cand = th_.term(cf, args);
                            if (!forb.count(cand)) return cand;
                        }
                    } else if (s->is_finite_field_sort()) {
                        BigInt order = s->ff_order();
                        for (uint64_t k = 1; k <= max_tries && BigInt(std::to_string(k)).compare(order) < 0; ++k) {
                            std::vector<Term*> args = base_args;
                            args[i] = th_.ff_const(BigInt(std::to_string(k)), order);
                            Term* cand = th_.term(cf, args);
                            if (!forb.count(cand)) return cand;
                        }
                    } else if (s->is_fp_sort()) {
                        uint32_t eb = s->fp_exp_width();
                        uint32_t sb = s->fp_sig_width();
                        uint32_t tot = eb + sb;
                        uint64_t limit = (tot < 16) ? (1ULL << tot) : (max_tries + 1);
                        for (uint64_t k = 1; k <= max_tries && k < limit; ++k) {
                            std::vector<Term*> args = base_args;
                            args[i] = th_.fp_const(BigInt(k), eb, sb);
                            Term* cand = th_.term(cf, args);
                            if (!forb.count(cand)) return cand;
                        }
                    } else if (s->is_rm_sort()) {
                        for (fp::RoundingMode rm : {fp::RoundingMode::RNE, fp::RoundingMode::RNA,
                                                    fp::RoundingMode::RTP, fp::RoundingMode::RTN,
                                                    fp::RoundingMode::RTZ}) {
                            Term* rv = th_.rm_const(rm);
                            if (rv == base_args[i]) continue;
                            std::vector<Term*> args = base_args;
                            args[i] = rv;
                            Term* cand = th_.term(cf, args);
                            if (!forb.count(cand)) return cand;
                        }
                    } else if (s->is_string_sort()) {
                        for (size_t k = 1; k <= max_tries; ++k) {
                            std::vector<Term*> args = base_args;
                            args[i] = th_.string_lit(std::string(k, 'a'));
                            Term* cand = th_.term(cf, args);
                            if (!forb.count(cand)) return cand;
                        }
                    } else if (s->is_reglan_sort()) {
                        for (size_t k = 0; k <= max_tries; ++k) {
                            std::vector<Term*> args = base_args;
                            args[i] = make_reglan_candidate(k, s);
                            Term* cand = th_.term(cf, args);
                            bool conflict = forb.count(cand) > 0;
                            if (!conflict && strings_) {
                                for (Term* f : forb) {
                                    if (model_values_equal(cand, f)) { conflict = true; break; }
                                }
                            }
                            if (!conflict) return cand;
                        }
                    } else if (!s->is_array_sort()) {
                        for (size_t k = 1; k <= max_tries; ++k) {
                            std::string mv_name = "@" + std::to_string(k);
                            std::vector<Term*> args = base_args;
                            args[i] = th_.term(th_.get_or_create_model_value(mv_name, s));
                            Term* cand = th_.term(cf, args);
                            if (!forb.count(cand)) return cand;
                        }
                    }
                }
            }
            // 3) Recurse into datatype-sorted fields (handles both self-recursive and mutually recursive sorts)
            // by projecting `forb` onto matching constructor applications whose other args equal `base_args`.
            if (depth < 16) {
                for (const auto& c : ctors) {
                    if (c.selector_sorts.empty()) continue;
                    std::vector<Term*> base_args;
                    std::vector<Sort*> ss;
                    build_ctor_args(c, ss, base_args);
                    FunctionSymbol* cf = th_.get_function_with_result(c.name, {}, drs, ss);
                    for (size_t i = 0; i < ss.size(); ++i) {
                        if (!ss[i]->is_datatype_sort()) continue;
                        std::unordered_set<Term*> sub_forb;
                        for (Term* f : forb) {
                            if (!f || !f->is_application()) continue;
                            auto* fa = f->as_app();
                            if (fa->function() != cf || fa->num_params() != ss.size()) continue;
                            bool others_match = true;
                            for (size_t j = 0; j < ss.size(); ++j) {
                                if (j != i && fa->param(j) != base_args[j]) { others_match = false; break; }
                            }
                            if (others_match) sub_forb.insert(fa->param(i));
                        }
                        if (Term* sub_v = pick_dt(ss[i], sub_forb, depth + 1)) {
                            std::vector<Term*> args = base_args;
                            args[i] = sub_v;
                            Term* cand = th_.term(cf, args);
                            if (!forb.count(cand)) return cand;
                        }
                    }
                }
            }
            return nullptr;
        };
        return pick_dt(rs, forbidden, 0);
    }
    // Uninterpreted sort: prefer existing model values not in forbidden, then fresh @k
    for (const auto& [_, cv] : class_vals_) {
        if (cv->sort()->real_sort()->equals_sort(rs) && !forbidden.count(cv)) return cv;
    }
    for (int tries = 0; tries < 100000; ++tries) {
        std::string mv_name = "@" + std::to_string(fresh_val_ctr_++);
        Term* cand = th_.term(th_.get_or_create_model_value(mv_name, rs));
        if (!forbidden.count(cand)) return cand;
    }
    return nullptr;
}

void ModelBuilder::build_arrays_bottom_up() {
    // Map BV-lowered array CC representatives to their original (idx_bw, elem_bw) bit-widths
    // so disambiguation never chooses an out-of-range integer index/value that wraps modulo 2^w.
    std::unordered_map<CCTerm*, std::pair<uint32_t, uint32_t>> bv_arr_bw_by_rep;
    for (const auto& [orig_arr, lifted_arr] : clausifier_.bv_to_int().arr_cache()) {
        if (!orig_arr || !lifted_arr) continue;
        Sort* os = orig_arr->sort()->real_sort();
        if (!os->is_array_sort()) continue;
        Sort* oks = os->args()[0]->real_sort();
        Sort* ovs = os->args()[1]->real_sort();
        uint32_t ibw = oks->is_bitvec_sort() ? oks->bitvec_width() : 0;
        uint32_t ebw = ovs->is_bitvec_sort() ? ovs->bitvec_width() : 0;
        if (ibw == 0 && ebw == 0) continue;
        if (CCTerm* ct = cc_.get_cc_term(lifted_arr)) {
            bv_arr_bw_by_rep[ct->rep()] = {ibw, ebw};
        }
    }

    std::unordered_map<Sort*, std::vector<CCTerm*>> reps_by_sort;
    std::vector<Sort*> arr_sorts;
    for (CCTerm* rep : cc_.representatives()) {
        Sort* rs = rep->sort()->real_sort();
        if (!rs->is_array_sort()) continue;
        auto& vec = reps_by_sort[rs];
        if (vec.empty()) arr_sorts.push_back(rs);
        vec.push_back(rep);
    }
    std::sort(arr_sorts.begin(), arr_sorts.end(), [](Sort* a, Sort* b) {
        size_t da = array_sort_depth(a), db = array_sort_depth(b);
        if (da != db) return da < db;
        return a->to_string() < b->to_string();
    });

    struct StoreAdj { CCTerm* to_rep; CCTerm* idx_rep; CCTerm* val_rep; bool is_forward; };
    for (Sort* rs : arr_sorts) {
        const auto& reps = reps_by_sort[rs];
        Sort* ks = rs->args()[0]->real_sort();
        Sort* vs = rs->args()[1]->real_sort();

        // Build store adjacency for this array sort once.
        std::unordered_map<CCTerm*, std::vector<StoreAdj>> store_adj;
        std::vector<CCAppTerm*> sort_selects;
        for (CCTerm* t : cc_.all_terms()) {
            if (!t->is_app()) continue;
            CCAppTerm* app = t->as_app();
            if (t->is_store_app && app->sort()->real_sort()->equals_sort(rs)) {
                CCTerm* sr = app->rep();
                CCTerm* br = app->arg(0)->rep();
                CCTerm* ir = app->arg(1)->rep();
                CCTerm* vr = app->arg(2)->rep();
                if (sr != br) {
                    store_adj[sr].push_back({br, ir, vr, false});
                    store_adj[br].push_back({sr, ir, vr, true});
                }
            } else if (t->is_select_app && app->arg(0)->sort()->real_sort()->equals_sort(rs)) {
                sort_selects.push_back(app);
            }
        }

        // Partition reps of sort rs into store-connected components.
        std::unordered_map<CCTerm*, int> comp_of;
        std::vector<std::vector<CCTerm*>> comps;
        std::vector<bool> comp_has_const;
        for (CCTerm* rep : reps) {
            if (comp_of.count(rep)) continue;
            int cid = static_cast<int>(comps.size());
            std::vector<CCTerm*> members{rep};
            comp_of[rep] = cid;
            bool has_c = false;
            for (size_t i = 0; i < members.size(); ++i) {
                CCTerm* cur = members[i];
                for (CCTerm* m : cur->members) {
                    if (m->is_const_array && m->is_app()) { has_c = true; break; }
                }
                auto ait = store_adj.find(cur);
                if (ait == store_adj.end()) continue;
                for (const StoreAdj& e : ait->second) {
                    if (!comp_of.count(e.to_rep)) {
                        comp_of[e.to_rep] = cid;
                        members.push_back(e.to_rep);
                    }
                }
            }
            comps.push_back(std::move(members));
            comp_has_const.push_back(has_c);
        }

        // Precompute direct overrides and store-edge indices per component.
        std::vector<std::unordered_set<Term*>> comp_indices(comps.size());
        std::unordered_map<CCTerm*, std::vector<std::pair<Term*, Term*>>> direct_overrides;
        std::unordered_map<CCTerm*, std::unordered_set<Term*>> direct_idx_set;
        for (CCAppTerm* sel : sort_selects) {
            CCTerm* ar = sel->arg(0)->rep();
            Term* iv = get_class_value(sel->arg(1)->rep());
            Term* vv = get_class_value(sel->rep());
            auto cit = comp_of.find(ar);
            if (cit != comp_of.end()) comp_indices[cit->second].insert(iv);
            direct_idx_set[ar].insert(iv);
            auto& ov = direct_overrides[ar];
            bool found = false;
            for (auto& [k, v] : ov) {
                if (k == iv) { v = vv; found = true; break; }
            }
            if (!found) ov.emplace_back(iv, vv);
        }
        for (size_t cid = 0; cid < comps.size(); ++cid) {
            for (CCTerm* r : comps[cid]) {
                auto ait = store_adj.find(r);
                if (ait == store_adj.end()) continue;
                for (const StoreAdj& e : ait->second) {
                    comp_indices[cid].insert(get_class_value(e.idx_rep));
                }
            }
        }

        // Propagate const-array bases and store writes along store-connected components
        // (preferring forward store edges from const-array roots before backward edges).
        std::unordered_map<CCTerm*, Term*> base_of;
        std::unordered_map<CCTerm*, std::vector<std::pair<Term*, Term*>>> store_ov_of;
        std::deque<CCTerm*> cbfs;
        for (CCTerm* rep : reps) {
            if (class_vals_.count(rep)) continue;
            for (CCTerm* m : rep->members) {
                if (m->is_const_array && m->is_app()) {
                    Term* elem = get_class_value(m->as_app()->arg(0)->rep());
                    base_of[rep] = th_.term(th_.get_const_array_fun(rs), elem);
                    store_ov_of[rep] = {};
                    cbfs.push_back(rep);
                    break;
                }
            }
        }
        while (!cbfs.empty()) {
            CCTerm* cur = cbfs.front();
            cbfs.pop_front();
            auto ait = store_adj.find(cur);
            if (ait == store_adj.end()) continue;
            for (const StoreAdj& e : ait->second) {
                if (base_of.count(e.to_rep)) continue;
                base_of[e.to_rep] = base_of[cur];
                std::vector<std::pair<Term*, Term*>> nov = store_ov_of[cur];
                Term* iv = get_class_value(e.idx_rep);
                if (e.is_forward) {
                    Term* vv = get_class_value(e.val_rep);
                    bool found = false;
                    for (auto& [k, v] : nov) {
                        if (model_values_equal(k, iv)) { v = vv; found = true; break; }
                    }
                    if (!found) nov.emplace_back(iv, vv);
                    store_ov_of[e.to_rep] = std::move(nov);
                    cbfs.push_front(e.to_rep);
                } else {
                    nov.erase(std::remove_if(nov.begin(), nov.end(),
                                             [&](const auto& kv) { return model_values_equal(kv.first, iv); }),
                              nov.end());
                    store_ov_of[e.to_rep] = std::move(nov);
                    cbfs.push_back(e.to_rep);
                }
            }
        }

        // Build initial canonical array values for each rep of sort rs.
        for (CCTerm* rep : reps) {
            if (class_vals_.count(rep)) continue;
            Term* base = nullptr;
            if (auto bit = base_of.find(rep); bit != base_of.end()) {
                base = bit->second;
            } else {
                base = get_default_value(rs);
            }
            std::vector<std::pair<Term*, Term*>> overrides;
            if (auto sit = store_ov_of.find(rep); sit != store_ov_of.end()) {
                overrides = sit->second;
            }
            for (const auto& [dk, dv] : direct_overrides[rep]) {
                bool found = false;
                for (auto& [k, v] : overrides) {
                    if (model_values_equal(k, dk)) { v = dv; found = true; break; }
                }
                if (!found) overrides.emplace_back(dk, dv);
            }
            const auto& didxs = direct_idx_set[rep];
            auto is_direct_idx = [&](Term* iv) -> bool {
                if (didxs.count(iv)) return true;
                if (ks->is_reglan_sort() || ks->is_datatype_sort() || ks->is_array_sort()) {
                    for (Term* d : didxs) {
                        if (model_values_equal(d, iv)) return true;
                    }
                }
                return false;
            };
            auto record_prop = [&](Term* iv, Term* vv) {
                if (is_direct_idx(iv)) return;
                for (auto& [k, v] : overrides) {
                    if (model_values_equal(k, iv)) { v = vv; return; }
                }
                overrides.emplace_back(iv, vv);
            };
            if (!store_adj.empty()) {
                for (CCAppTerm* sel : sort_selects) {
                    CCTerm* start = sel->arg(0)->rep();
                    if (start == rep) continue;
                    Term* idx_val = get_class_value(sel->arg(1)->rep());
                    if (is_direct_idx(idx_val)) continue;
                    std::vector<CCTerm*> work{start};
                    std::unordered_set<CCTerm*> seen{start};
                    bool hit = false;
                    while (!work.empty() && !hit) {
                        CCTerm* cur = work.back(); work.pop_back();
                        auto ait = store_adj.find(cur);
                        if (ait == store_adj.end()) continue;
                        for (const StoreAdj& e : ait->second) {
                            if (model_values_equal(get_class_value(e.idx_rep), idx_val)) continue;
                            if (e.to_rep == rep) {
                                record_prop(idx_val, get_class_value(sel->rep()));
                                hit = true;
                                break;
                            }
                            if (seen.insert(e.to_rep).second) work.push_back(e.to_rep);
                        }
                    }
                }
            }
            Term* base_default = nullptr;
            if (base->is_application() && base->as_app()->function()->name() == smtlib::CONST_SYM) {
                base_default = base->as_app()->param(0);
            }
            std::vector<std::pair<Term*, Term*>> filtered;
            for (auto& [iv, vv] : overrides) {
                if (base_default && model_values_equal(vv, base_default)) continue;
                filtered.emplace_back(iv, vv);
            }
            std::sort(filtered.begin(), filtered.end(), [](const auto& a, const auto& b) {
                return a.first->to_string() < b.first->to_string();
            });
            FunctionSymbol* store_f = th_.get_store_fun(rs);
            Term* cur = base;
            for (auto& [iv, vv] : filtered) {
                cur = th_.term(store_f, cur, iv, vv);
            }
            class_vals_[rep] = cur;
        }

        // Order components: const-array components first (never mutate), then most-constrained
        // components first (so unconstrained singletons pick fresh values last without disturbing
        // finite-domain components whose indices are already saturated).
        std::vector<size_t> comp_order(comps.size());
        for (size_t cid = 0; cid < comps.size(); ++cid) comp_order[cid] = cid;
        std::stable_sort(comp_order.begin(), comp_order.end(), [&](size_t a, size_t b) {
            if (comp_has_const[a] != comp_has_const[b]) return comp_has_const[a] > comp_has_const[b];
            if (comp_indices[a].size() != comp_indices[b].size()) {
                return comp_indices[a].size() > comp_indices[b].size();
            }
            return comps[a].size() > comps[b].size();
        });

        std::unordered_set<Term*> global_k_vals;
        for (CCTerm* r : cc_.representatives()) {
            if (r->sort()->real_sort()->equals_sort(ks)) {
                if (auto it = class_vals_.find(r); it != class_vals_.end()) {
                    global_k_vals.insert(it->second);
                }
            }
        }
        auto& used_arr_vals = used_arr_vals_by_sort_[rs];
        std::unordered_set<Term*> used_ext_indices;
        for (size_t cid : comp_order) {
            // Detect BV-lowered index/element bit-widths for this component (if any).
            uint32_t comp_idx_bw = 0;
            uint32_t comp_elem_bw = 0;
            for (CCTerm* r : comps[cid]) {
                if (auto bit = bv_arr_bw_by_rep.find(r); bit != bv_arr_bw_by_rep.end()) {
                    comp_idx_bw = std::max(comp_idx_bw, bit->second.first);
                    comp_elem_bw = std::max(comp_elem_bw, bit->second.second);
                }
            }
            auto enumerate_finite_sort_vals = [&](auto&& self, Sort* s, uint32_t bv_bw,
                                                  size_t max_card, std::vector<Term*>& out) -> bool {
                Sort* srs = s->real_sort();
                if (srs->is_bool_sort()) {
                    if (max_card < 2) return false;
                    out.push_back(th_.false_term());
                    out.push_back(th_.true_term());
                    return true;
                }
                if (srs->is_bitvec_sort()) {
                    uint32_t w = srs->bitvec_width();
                    if (w >= 63 || (1ULL << w) > max_card) return false;
                    uint64_t lim = 1ULL << w;
                    for (uint64_t i = 0; i < lim; ++i) out.push_back(th_.bitvec_const(BigInt(i), w));
                    return true;
                }
                if (bv_bw > 0 && srs->is_int_sort()) {
                    if (bv_bw >= 63 || (1ULL << bv_bw) > max_card) return false;
                    uint64_t lim = 1ULL << bv_bw;
                    for (uint64_t i = 0; i < lim; ++i) {
                        out.push_back(normalize_constant(th_, th_.constant(Rational::value_of(static_cast<int64_t>(i), 1), srs)));
                    }
                    return true;
                }
                if (srs->is_array_sort()) {
                    std::vector<Term*> eks, evs;
                    if (!self(self, srs->args()[0], 0, 8, eks)) return false;
                    if (!self(self, srs->args()[1], 0, 8, evs)) return false;
                    uint64_t card = 1;
                    for (size_t i = 0; i < eks.size(); ++i) {
                        if (card > max_card / evs.size()) return false;
                        card *= evs.size();
                    }
                    Term* base_def = th_.term(th_.get_const_array_fun(srs), evs[0]);
                    std::vector<size_t> digits(eks.size(), 0);
                    while (true) {
                        Term* arr = base_def;
                        for (size_t i = 0; i < eks.size(); ++i) {
                            if (digits[i] != 0) arr = canonical_store(arr, eks[i], evs[digits[i]]);
                        }
                        out.push_back(arr);
                        size_t pos = 0;
                        while (pos < digits.size() && ++digits[pos] == evs.size()) {
                            digits[pos] = 0;
                            ++pos;
                        }
                        if (pos == digits.size()) break;
                    }
                    return true;
                }
                return false;
            };
            std::vector<Term*> nested_finite_keys;
            const bool nested_finite_arr =
                ks->is_array_sort() && enumerate_finite_sort_vals(enumerate_finite_sort_vals, ks, 0, 16, nested_finite_keys);
            const bool finite_ext_eq =
                ks->is_bool_sort() || (ks->is_bitvec_sort() && ks->bitvec_width() <= 8) ||
                (comp_idx_bw > 0 && comp_idx_bw <= 8) || nested_finite_arr;
            auto arr_in_used = [&](Term* cand) -> bool {
                if (used_arr_vals.count(cand)) return true;
                if (finite_ext_eq) {
                    for (Term* u : used_arr_vals) {
                        if (model_values_equal(cand, u)) return true;
                    }
                }
                return false;
            };
            if (!comp_has_const[cid]) {
                auto has_collision = [&]() {
                    for (CCTerm* r : comps[cid]) {
                        if (arr_in_used(class_vals_[r])) return true;
                    }
                    return false;
                };
                if (has_collision() && finite_ext_eq) {
                    // Finite-index disambiguation (Bool, small BitVec, or small BV-lowered Int):
                    // enumerate all free indices in-domain (never out-of-range!) and try 1-key,
                    // 2-key, and multi-key combinations without permanently banning indices.
                    auto idx_in_comp = [&](Term* k) {
                        if (comp_indices[cid].count(k)) return true;
                        for (Term* ix : comp_indices[cid]) {
                            if (model_values_equal(ix, k)) return true;
                        }
                        return false;
                    };
                    std::vector<Term*> free_ks;
                    if (ks->is_bool_sort()) {
                        for (Term* b : {th_.false_term(), th_.true_term()}) {
                            if (!idx_in_comp(b)) free_ks.push_back(b);
                        }
                    } else if (ks->is_bitvec_sort()) {
                        uint32_t w = ks->bitvec_width();
                        uint64_t lim = 1ULL << w;
                        for (uint64_t i = 0; i < lim && free_ks.size() < 32; ++i) {
                            Term* k = th_.bitvec_const(BigInt(std::to_string(i)), w);
                            if (!idx_in_comp(k)) free_ks.push_back(k);
                        }
                    } else if (comp_idx_bw > 0 && ks->is_int_sort()) {
                        uint64_t lim = 1ULL << comp_idx_bw;
                        for (uint64_t i = 0; i < lim && free_ks.size() < 32; ++i) {
                            Term* k = normalize_constant(th_, th_.constant(Rational::value_of(static_cast<int64_t>(i), 1), ks));
                            if (!idx_in_comp(k)) free_ks.push_back(k);
                        }
                    } else if (nested_finite_arr) {
                        for (Term* k : nested_finite_keys) {
                            if (!idx_in_comp(k)) free_ks.push_back(k);
                        }
                    }
                    Term* def_v = get_default_value(vs);
                    std::vector<Term*> cand_alts;
                    auto push_alt = [&](Term* v) {
                        if (!v || model_values_equal(v, def_v)) return;
                        for (Term* e : cand_alts) {
                            if (e == v || model_values_equal(e, v)) return;
                        }
                        cand_alts.push_back(v);
                    };
                    if (comp_elem_bw > 0 && vs->is_int_sort()) {
                        uint64_t elim = (comp_elem_bw < 16) ? (1ULL << comp_elem_bw) : 16ULL;
                        for (uint64_t v = 1; v < elim && cand_alts.size() < 8; ++v) {
                            push_alt(normalize_constant(th_, th_.constant(Rational::value_of(static_cast<int64_t>(v), 1), vs)));
                        }
                    } else {
                        push_alt(pick_distinct_value(vs, def_v));
                        std::unordered_set<Term*> v_forb{def_v};
                        for (Term* ca : cand_alts) v_forb.insert(ca);
                        for (int k = 0; k < 4; ++k) {
                            Term* nv = pick_fresh_value(vs, v_forb);
                            if (!nv) break;
                            v_forb.insert(nv);
                            push_alt(nv);
                        }
                    }
                    bool resolved = false;
                    // 1-key search
                    for (Term* fk : free_ks) {
                        for (Term* alt : cand_alts) {
                            bool still_collides = false;
                            std::vector<std::pair<CCTerm*, Term*>> updated;
                            updated.reserve(comps[cid].size());
                            for (CCTerm* r : comps[cid]) {
                                Term* nv = canonical_store(class_vals_[r], fk, alt);
                                if (arr_in_used(nv)) still_collides = true;
                                updated.emplace_back(r, nv);
                            }
                            if (!still_collides) {
                                for (auto& [r, nv] : updated) class_vals_[r] = nv;
                                resolved = true;
                                break;
                            }
                        }
                        if (resolved) break;
                    }
                    // 2-key search (e.g. (true, true) on (Array Bool Bool) or (1, 1) on (Array BV1 BV1))
                    if (!resolved && free_ks.size() >= 2 && !cand_alts.empty()) {
                        const size_t lim_k = std::min<size_t>(free_ks.size(), 8);
                        for (size_t i = 0; i < lim_k && !resolved; ++i) {
                            for (size_t j = i + 1; j < lim_k && !resolved; ++j) {
                                for (Term* a1 : cand_alts) {
                                    for (Term* a2 : cand_alts) {
                                        bool still_collides = false;
                                        std::vector<std::pair<CCTerm*, Term*>> updated;
                                        updated.reserve(comps[cid].size());
                                        for (CCTerm* r : comps[cid]) {
                                            Term* nv = canonical_store(canonical_store(class_vals_[r], free_ks[i], a1),
                                                                       free_ks[j], a2);
                                            if (arr_in_used(nv)) still_collides = true;
                                            updated.emplace_back(r, nv);
                                        }
                                        if (!still_collides) {
                                            for (auto& [r, nv] : updated) class_vals_[r] = nv;
                                            resolved = true;
                                            break;
                                        }
                                    }
                                    if (resolved) break;
                                }
                            }
                        }
                    }
                    // Multi-key subset fallback for small finite domains (up to 6 free keys)
                    if (!resolved && free_ks.size() >= 3 && !cand_alts.empty()) {
                        const size_t bits = std::min<size_t>(free_ks.size(), 6);
                        const uint32_t max_mask = 1u << bits;
                        Term* alt = cand_alts[0];
                        for (uint32_t mask = 7u; mask < max_mask && !resolved; ++mask) {
                            if (__builtin_popcount(mask) < 3) continue;
                            bool still_collides = false;
                            std::vector<std::pair<CCTerm*, Term*>> updated;
                            updated.reserve(comps[cid].size());
                            for (CCTerm* r : comps[cid]) {
                                Term* nv = class_vals_[r];
                                for (size_t bi = 0; bi < bits; ++bi) {
                                    if (mask & (1u << bi)) nv = canonical_store(nv, free_ks[bi], alt);
                                }
                                if (arr_in_used(nv)) still_collides = true;
                                updated.emplace_back(r, nv);
                            }
                            if (!still_collides) {
                                for (auto& [r, nv] : updated) class_vals_[r] = nv;
                                resolved = true;
                            }
                        }
                    }
                } else {
                    for (int tries = 0; tries < 16 && has_collision(); ++tries) {
                        std::unordered_set<Term*> forb = used_ext_indices;
                        for (Term* ix : comp_indices[cid]) forb.insert(ix);
                        if (tries == 0) {
                            for (Term* gv : global_k_vals) forb.insert(gv);
                        }
                        Term* fk = nullptr;
                        if (comp_idx_bw > 0 && ks->is_int_sort()) {
                            uint64_t lim = (comp_idx_bw < 16) ? (1ULL << comp_idx_bw) : 65536ULL;
                            for (uint64_t i = 0; i < lim; ++i) {
                                Term* cand = normalize_constant(
                                    th_, th_.constant(Rational::value_of(static_cast<int64_t>(i), 1), ks));
                                if (!forb.count(cand)) { fk = cand; break; }
                            }
                            if (!fk && tries == 0) {
                                forb = used_ext_indices;
                                for (Term* ix : comp_indices[cid]) forb.insert(ix);
                                for (uint64_t i = 0; i < lim; ++i) {
                                    Term* cand = normalize_constant(
                                        th_, th_.constant(Rational::value_of(static_cast<int64_t>(i), 1), ks));
                                    if (!forb.count(cand)) { fk = cand; break; }
                                }
                            }
                        } else {
                            fk = pick_fresh_value(ks, forb);
                            if (!fk && tries == 0) {
                                forb = used_ext_indices;
                                for (Term* ix : comp_indices[cid]) forb.insert(ix);
                                fk = pick_fresh_value(ks, forb);
                            }
                        }
                        if (!fk) break;
                        Term* def_v = get_default_value(vs);
                        Term* alt = nullptr;
                        if (comp_elem_bw > 0 && vs->is_int_sort()) {
                            alt = normalize_constant(th_, th_.constant(Rational::value_of(1, 1), vs));
                        } else {
                            alt = pick_distinct_value(vs, def_v);
                        }
                        if (!alt) break;
                        used_ext_indices.insert(fk);
                        bool still_collides = false;
                        std::vector<std::pair<CCTerm*, Term*>> updated;
                        updated.reserve(comps[cid].size());
                        for (CCTerm* r : comps[cid]) {
                            Term* nv = canonical_store(class_vals_[r], fk, alt);
                            if (arr_in_used(nv)) still_collides = true;
                            updated.emplace_back(r, nv);
                        }
                        if (!still_collides) {
                            for (auto& [r, nv] : updated) class_vals_[r] = nv;
                            break;
                        }
                        // If a single store at `fk` still collided, try a fresh alternative value at `fk`
                        // before chaining an additional key on the next retry.
                        if (!(comp_elem_bw > 0 && vs->is_int_sort())) {
                            std::unordered_set<Term*> v_forb{def_v, alt};
                            for (int vt = 0; vt < 4 && still_collides; ++vt) {
                                Term* alt2 = pick_fresh_value(vs, v_forb);
                                if (!alt2) break;
                                v_forb.insert(alt2);
                                still_collides = false;
                                updated.clear();
                                for (CCTerm* r : comps[cid]) {
                                    Term* nv = canonical_store(class_vals_[r], fk, alt2);
                                    if (arr_in_used(nv)) still_collides = true;
                                    updated.emplace_back(r, nv);
                                }
                                if (!still_collides) {
                                    for (auto& [r, nv] : updated) class_vals_[r] = nv;
                                    break;
                                }
                            }
                            if (!still_collides) break;
                        }
                    }
                }
            }
            for (CCTerm* r : comps[cid]) {
                used_arr_vals.insert(class_vals_[r]);
            }
        }
    }
}

Term* ModelBuilder::build_array_value(CCTerm* rep) {
    if (auto it = class_vals_.find(rep); it != class_vals_.end()) return it->second;
    Sort* rs = rep->sort()->real_sort();
    Term* base = nullptr;
    // Check if class contains a const array
    for (CCTerm* m : rep->members) {
        if (m->is_const_array && m->is_app()) {
            Term* elem = get_class_value(m->as_app()->arg(0)->rep());
            base = th_.term(th_.get_const_array_fun(rs), elem);
            break;
        }
    }
    struct StoreAdj { CCTerm* to_rep; CCTerm* idx_rep; CCTerm* val_rep; bool is_forward; };
    std::unordered_map<CCTerm*, std::vector<StoreAdj>> store_adj;
    for (CCTerm* t : cc_.all_terms()) {
        if (!t->is_store_app || !t->is_app()) continue;
        CCAppTerm* st = t->as_app();
        if (!st->sort()->real_sort()->equals_sort(rs)) continue;
        CCTerm* sr = st->rep();
        CCTerm* br = st->arg(0)->rep();
        CCTerm* ir = st->arg(1)->rep();
        CCTerm* vr = st->arg(2)->rep();
        if (sr != br) {
            store_adj[sr].push_back({br, ir, vr, false});
            store_adj[br].push_back({sr, ir, vr, true});
        }
    }

    std::vector<std::pair<Term*, Term*>> overrides;
    if (!base) {
        // BFS store_adj to inherit const-array base and store writes from any connected const array.
        std::unordered_map<CCTerm*, std::vector<std::pair<Term*, Term*>>> path_ov;
        std::deque<CCTerm*> cbfs;
        std::unordered_set<CCTerm*> seen;
        for (CCTerm* t : cc_.all_terms()) {
            if (!t->is_const_array || !t->is_app()) continue;
            if (!t->sort()->real_sort()->equals_sort(rs)) continue;
            CCTerm* cr = t->rep();
            if (!seen.insert(cr).second) continue;
            Term* elem = get_class_value(t->as_app()->arg(0)->rep());
            path_ov[cr] = {};
            cbfs.push_back(cr);
            if (!base && cr == rep) {
                base = th_.term(th_.get_const_array_fun(rs), elem);
                break;
            }
            // Store root elem in case BFS reaches rep.
            (void)elem;
        }
        if (!base && !cbfs.empty()) {
            std::unordered_map<CCTerm*, Term*> base_map;
            for (CCTerm* cr : cbfs) {
                for (CCTerm* m : cr->members) {
                    if (m->is_const_array && m->is_app()) {
                        Term* elem = get_class_value(m->as_app()->arg(0)->rep());
                        base_map[cr] = th_.term(th_.get_const_array_fun(rs), elem);
                        break;
                    }
                }
            }
            while (!cbfs.empty()) {
                CCTerm* cur = cbfs.front();
                cbfs.pop_front();
                if (cur == rep) {
                    base = base_map[cur];
                    overrides = path_ov[cur];
                    break;
                }
                auto ait = store_adj.find(cur);
                if (ait == store_adj.end()) continue;
                for (const StoreAdj& e : ait->second) {
                    if (base_map.count(e.to_rep)) continue;
                    base_map[e.to_rep] = base_map[cur];
                    std::vector<std::pair<Term*, Term*>> nov = path_ov[cur];
                    Term* iv = get_class_value(e.idx_rep);
                    if (e.is_forward) {
                        Term* vv = get_class_value(e.val_rep);
                        bool found = false;
                        for (auto& [k, v] : nov) {
                            if (model_values_equal(k, iv)) { v = vv; found = true; break; }
                        }
                        if (!found) nov.emplace_back(iv, vv);
                        path_ov[e.to_rep] = std::move(nov);
                        cbfs.push_front(e.to_rep);
                    } else {
                        nov.erase(std::remove_if(nov.begin(), nov.end(),
                                                 [&](const auto& kv) { return model_values_equal(kv.first, iv); }),
                                  nov.end());
                        path_ov[e.to_rep] = std::move(nov);
                        cbfs.push_back(e.to_rep);
                    }
                }
            }
        }
        if (!base) base = get_default_value(rs);
    }

    // Gather all select(a, i) where a->rep() == rep OR propagates through bidirectional
    // store chains (store(b, k, v) <-> b) with val(k) != val(i) (weak-i equivalence class!).
    Sort* idx_sort = rs->args()[0]->real_sort();
    std::unordered_set<Term*> direct_idxs;
    auto is_direct_idx = [&](Term* iv) -> bool {
        if (direct_idxs.count(iv)) return true;
        if (idx_sort->is_reglan_sort() || idx_sort->is_datatype_sort() || idx_sort->is_array_sort()) {
            for (Term* d : direct_idxs) {
                if (model_values_equal(d, iv)) return true;
            }
        }
        return false;
    };
    auto record_override = [&](Term* iv, Term* vv, bool is_direct) {
        if (!is_direct && is_direct_idx(iv)) return;
        if (is_direct) direct_idxs.insert(iv);
        for (auto& [k, v] : overrides) {
            if (model_values_equal(k, iv)) { v = vv; return; }
        }
        overrides.emplace_back(iv, vv);
    };
    for (CCTerm* t : cc_.all_terms()) {
        if (!t->is_select_app || !t->is_app()) continue;
        CCAppTerm* sel = t->as_app();
        if (!sel->arg(0)->sort()->real_sort()->equals_sort(rs)) continue;
        if (sel->arg(0)->rep() == rep) {
            record_override(get_class_value(sel->arg(1)->rep()), get_class_value(sel->rep()), true);
        }
    }
    if (!store_adj.empty()) {
        for (CCTerm* t : cc_.all_terms()) {
            if (!t->is_select_app || !t->is_app()) continue;
            CCAppTerm* sel = t->as_app();
            if (!sel->arg(0)->sort()->real_sort()->equals_sort(rs)) continue;
            CCTerm* start = sel->arg(0)->rep();
            if (start == rep) continue;
            Term* idx_val = get_class_value(sel->arg(1)->rep());
            if (is_direct_idx(idx_val)) continue;
            std::vector<CCTerm*> work{start};
            std::unordered_set<CCTerm*> seen{start};
            bool hit = false;
            while (!work.empty() && !hit) {
                CCTerm* cur = work.back(); work.pop_back();
                auto ait = store_adj.find(cur);
                if (ait == store_adj.end()) continue;
                for (const StoreAdj& e : ait->second) {
                    if (model_values_equal(get_class_value(e.idx_rep), idx_val)) continue;
                    if (e.to_rep == rep) {
                        record_override(idx_val, get_class_value(sel->rep()), false);
                        hit = true;
                        break;
                    }
                    if (seen.insert(e.to_rep).second) work.push_back(e.to_rep);
                }
            }
        }
    }
    Term* base_default = nullptr;
    if (base->is_application() && base->as_app()->function()->name() == smtlib::CONST_SYM) {
        base_default = base->as_app()->param(0);
    }
    std::vector<std::pair<Term*, Term*>> filtered;
    for (auto& [iv, vv] : overrides) {
        if (base_default && model_values_equal(vv, base_default)) continue;
        filtered.emplace_back(iv, vv);
    }
    std::sort(filtered.begin(), filtered.end(), [](const auto& a, const auto& b) {
        return a.first->to_string() < b.first->to_string();
    });
    FunctionSymbol* store_f = th_.get_store_fun(rs);
    Term* cur = base;
    for (auto& [iv, vv] : filtered) {
        cur = th_.term(store_f, cur, iv, vv);
    }
    class_vals_[rep] = cur;
    return cur;
}

Term* ModelBuilder::get_class_value(CCTerm* rep) {
    rep = rep->rep();
    if (auto it = class_vals_.find(rep); it != class_vals_.end()) return it->second;

    if (rep == cc_.true_cc()->rep()) {
        class_vals_[rep] = th_.true_term();
        return th_.true_term();
    }
    if (rep == cc_.false_cc()->rep()) {
        class_vals_[rep] = th_.false_term();
        return th_.false_term();
    }

    Sort* rs = rep->sort()->real_sort();
    if (rs->is_bool_sort()) {
        class_vals_[rep] = th_.false_term();
        return th_.false_term();
    }
    if (rs->is_numeric_sort()) {
        // Check if any member is a constant (including unary minus / constant arithmetic) or has a LinAr variable
        auto& used = rs->is_int_sort() ? used_int_vals_ : used_real_vals_;
        for (CCTerm* m : rep->members) {
            if (m->flat_term()->is_constant()) {
                Rational r = m->flat_term()->as_const()->rational();
                used.insert(r);
                Term* v = normalize_constant(th_, th_.constant(r, rs));
                class_vals_[rep] = v;
                return v;
            }
            if (m->flat_term()->is_application()) {
                SMTAffineTerm aff = SMTAffineTerm::from_term(m->flat_term());
                if (aff.is_constant()) {
                    Rational r = aff.constant();
                    used.insert(r);
                    Term* v = normalize_constant(th_, th_.constant(r, rs));
                    class_vals_[rep] = v;
                    return v;
                }
            }
            if (m->shared_la) {
                LinVar* lv = reinterpret_cast<LinVar*>(m->shared_la);
                if (!lv->bounds.empty() || !lv->equalities.empty() || lv->is_basic ||
                    !lv->col_rows.empty() || lv->lower.is_finite() || lv->upper.is_finite() ||
                    nl_terms_.count(m->flat_term()) > 0) {
                    Rational r = linar_.get_var_value(lv);
                    used.insert(r);
                    Term* v = normalize_constant(th_, th_.constant(r, rs));
                    class_vals_[rep] = v;
                    return v;
                }
            } else if (linar_.has_var(m->flat_term()) || nl_terms_.count(m->flat_term()) > 0) {
                Rational r = linar_.get_model_value(m->flat_term());
                used.insert(r);
                Term* v = normalize_constant(th_, th_.constant(r, rs));
                class_vals_[rep] = v;
                return v;
            }
        }
        // Unconstrained numeric CC class: allocate a distinct unused integer value so CC disequalities hold!
        int64_t& ctr = rs->is_int_sort() ? fresh_int_ctr_ : fresh_real_ctr_;
        Rational r = Rational::value_of(ctr++, 1);
        while (used.count(r)) {
            r = Rational::value_of(ctr++, 1);
        }
        used.insert(r);
        Term* v = normalize_constant(th_, th_.constant(r, rs));
        class_vals_[rep] = v;
        return v;
    }
    if (rs->is_bitvec_sort()) {
        for (CCTerm* m : rep->members) {
            Term* ft = m->flat_term();
            if (ft && ft->is_constant()) {
                Term* v = normalize_constant(th_, ft);
                class_vals_[rep] = v;
                return v;
            }
        }
        const auto& ucache = clausifier_.bv_to_int().uint_cache();
        for (CCTerm* m : rep->members) {
            Term* ft = m->flat_term();
            if (ft && ft->is_application()) {
                auto* fa = ft->as_app();
                if (fa->function()->is_uninterpreted_internal() &&
                    fa->function()->name().starts_with("@int2bv_dt.") && fa->num_params() == 1) {
                    Term* iv = eval_lowered_int_term(fa->param(0));
                    if (iv && iv->is_constant()) {
                        Term* v = mk_bv_const(iv->as_const()->rational().numerator(), rs->bitvec_width());
                        class_vals_[rep] = v;
                        return v;
                    }
                }
            }
            auto it = ucache.find(ft);
            if (it != ucache.end() && it->second) {
                Term* iv = eval_lowered_int_term(it->second);
                if (iv && iv->is_constant()) {
                    Term* v = mk_bv_const(iv->as_const()->rational().numerator(), rs->bitvec_width());
                    class_vals_[rep] = v;
                    return v;
                }
            }
        }
        // Check if any parent application `ubv_to_int(m)` already has an Int value in CC/LinAr.
        for (CCAppTerm* p : rep->parents) {
            if (!p || p->num_args() != 1) continue;
            std::string_view pnm = p->func()->name();
            if (pnm == smtlib::UBV_TO_INT || pnm == smtlib::BV2NAT) {
                Term* iv = eval_lowered_int_term(p->flat_term());
                if (iv && iv->is_constant()) {
                    Term* v = mk_bv_const(iv->as_const()->rational().numerator(), rs->bitvec_width());
                    class_vals_[rep] = v;
                    return v;
                }
            }
        }
        Term* v = get_default_value(rs);
        class_vals_[rep] = v;
        return v;
    }
    if (rs->is_datatype_sort()) {
        std::unordered_set<CCTerm*> visiting;
        return build_dt_value(rep, visiting);
    }
    if (rs->is_array_sort()) {
        return build_array_value(rep);
    }
    if (rs->is_string_sort()) {
        for (CCTerm* m : rep->members) {
            if (m->flat_term() && m->flat_term()->is_constant() && m->flat_term()->as_const()->is_string()) {
                class_vals_[rep] = m->flat_term();
                return m->flat_term();
            }
        }
        Term* v = get_default_value(rs);
        class_vals_[rep] = v;
        return v;
    }
    if (rs->is_reglan_sort()) {
        std::unordered_set<CCTerm*> visiting;
        std::vector<Term*> used;
        return build_reglan_value(rep, visiting, used);
    }
    // Uninterpreted sort: fresh distinct model value @k
    std::string mv_name = "@" + std::to_string(fresh_val_ctr_++);
    FunctionSymbol* mv = th_.get_or_create_model_value(mv_name, rs);
    Term* v = th_.term(mv);
    class_vals_[rep] = v;
    return v;
}

void ModelBuilder::build() {
    class_vals_.clear();
    fun_tables_.clear();
    fun_defaults_.clear();
    eval_memo_.clear();
    div_zero_table_.clear();
    unmaterialized_string_funs_.clear();
    used_int_vals_.clear();
    used_real_vals_.clear();
    used_arr_vals_by_sort_.clear();
    nl_terms_.clear();
    linar_.collect_nl_terms(nl_terms_);
    // Reserve @0 for get_default_value() of uninterpreted sorts so distinct CC classes
    // never collide with default element values in arrays (e.g. store(B, i, x) collapsing to B).
    fresh_val_ctr_ = 1;
    fresh_int_ctr_ = 0;
    fresh_real_ctr_ = 0;

    // 1a. Seed constrained numeric classes first so they reserve their values in used_*_vals_
    std::unordered_map<FunctionSymbol*, Term*> forced_to_real_consts;
    auto sync_to_real_members = [&](CCTerm* rep, Term* val) {
        if (!rep || !val || !rep->sort()->real_sort()->is_real_sort() || !val->is_constant()) return;
        Rational r = val->as_const()->rational();
        if (!r.is_integral()) return;
        Term* iv = th_.numeral(r.numerator(), th_.int_sort());
        for (CCTerm* m : rep->members) {
            Term* ft = m->flat_term();
            if (!ft || !ft->is_application()) continue;
            auto* app = ft->as_app();
            if (app->function()->name() != smtlib::TO_REAL || app->num_params() != 1) continue;
            Term* arg = app->param(0);
            if (!arg->sort()->real_sort()->is_int_sort()) continue;
            if (CCTerm* ac = cc_.get_cc_term(arg)) {
                if (!class_vals_.count(ac->rep())) {
                    class_vals_[ac->rep()] = iv;
                    used_int_vals_.insert(r);
                }
            } else if (arg->is_application() && arg->as_app()->num_params() == 0 &&
                       arg->as_app()->function()->is_uninterpreted()) {
                forced_to_real_consts[arg->as_app()->function()] = iv;
                used_int_vals_.insert(r);
            }
        }
    };
    auto has_to_real_member = [](CCTerm* rep) -> bool {
        for (CCTerm* m : rep->members) {
            Term* ft = m->flat_term();
            if (ft && ft->is_application() &&
                ft->as_app()->function()->name() == smtlib::TO_REAL &&
                ft->as_app()->num_params() == 1) {
                return true;
            }
        }
        return false;
    };
    for (CCTerm* rep : cc_.representatives()) {
        Sort* rs = rep->sort()->real_sort();
        if (!rs->is_numeric_sort()) continue;
        for (CCTerm* m : rep->members) {
            if (m->flat_term()->is_constant() ||
                (m->flat_term()->is_application() && SMTAffineTerm::from_term(m->flat_term()).is_constant())) {
                Term* v = get_class_value(rep);
                sync_to_real_members(rep, v);
                break;
            }
            if (m->shared_la) {
                LinVar* lv = reinterpret_cast<LinVar*>(m->shared_la);
                if (!lv->bounds.empty() || !lv->equalities.empty() || lv->is_basic ||
                    !lv->col_rows.empty() || lv->lower.is_finite() || lv->upper.is_finite() ||
                    nl_terms_.count(m->flat_term()) > 0) {
                    Term* v = get_class_value(rep);
                    sync_to_real_members(rep, v);
                    break;
                }
            } else if (linar_.has_var(m->flat_term()) || nl_terms_.count(m->flat_term()) > 0) {
                Term* v = get_class_value(rep);
                sync_to_real_members(rep, v);
                break;
            }
        }
    }
    // 1a-bis. Seed unconstrained Real classes containing (to_real x) before fresh Int classes
    // so x and (to_real x) receive the exact same unused integral value (e.g. store A (to_real x) v).
    for (CCTerm* rep : cc_.representatives()) {
        Sort* rs = rep->sort()->real_sort();
        if (!rs->is_real_sort() || class_vals_.count(rep) || !has_to_real_member(rep)) continue;
        Rational r = Rational::value_of(fresh_real_ctr_++, 1);
        while (used_real_vals_.count(r) || used_int_vals_.count(r)) {
            r = Rational::value_of(fresh_real_ctr_++, 1);
        }
        used_real_vals_.insert(r);
        used_int_vals_.insert(r);
        Term* v = normalize_constant(th_, th_.constant(r, rs));
        class_vals_[rep] = v;
        sync_to_real_members(rep, v);
    }
    // 1b. Seed booleans, remaining unconstrained numeric classes, and uninterpreted equivalence classes
    for (CCTerm* rep : cc_.representatives()) {
        Sort* rs = rep->sort()->real_sort();
        if (rs->is_bool_sort() || rs->is_numeric_sort() ||
            (!rs->is_array_sort() && !rs->is_datatype_sort() && !rs->is_string_sort() && !rs->is_reglan_sort())) {
            get_class_value(rep);
        }
    }
    // 1c. Build concrete String models topologically (using assigned Int lengths + NormalForms + regex witnesses),
    // then resolve RegLan EQCs (built-in regex expressions first, then leaf RegLan variables avoiding collisions).
    if (strings_) {
        strings_->build_model(class_vals_);
    }
    for (CCTerm* rep : cc_.representatives()) {
        Sort* rs = rep->sort()->real_sort();
        if (rs->is_string_sort() && !class_vals_.count(rep)) {
            get_class_value(rep);
        }
    }
    {
        std::unordered_set<CCTerm*> rl_visiting;
        std::vector<Term*> used_reglans;
        auto has_builtin_reglan = [](CCTerm* rep) -> bool {
            for (CCTerm* m : rep->members) {
                Term* ft = m->flat_term();
                if (!ft || !ft->is_application()) continue;
                FunctionSymbol* fn = ft->as_app()->function();
                if (!fn->is_uninterpreted() &&
                    strings::StringState::is_string_or_regex_op_name(fn->name())) {
                    return true;
                }
            }
            return false;
        };
        for (CCTerm* rep : cc_.representatives()) {
            if (rep->sort()->real_sort()->is_reglan_sort() && !class_vals_.count(rep) &&
                has_builtin_reglan(rep)) {
                build_reglan_value(rep, rl_visiting, used_reglans);
            }
        }
        for (CCTerm* rep : cc_.representatives()) {
            if (rep->sort()->real_sort()->is_reglan_sort() && !class_vals_.count(rep)) {
                build_reglan_value(rep, rl_visiting, used_reglans);
            }
        }
    }
    // 2. Datatypes: assign ground/ready constructor classes bottom-up first,
    // then assign non-constructor classes while respecting CC disequalities
    // (avoiding default-value collisions like `x0 = nil` under `(not (= x0 nil))`),
    // then finalize remaining constructor-backed classes.
    {
        std::vector<CCTerm*> dt_reps;
        std::unordered_map<CCTerm*, CCAppTerm*> ctor_of;
        for (CCTerm* rep : cc_.representatives()) {
            if (!rep->sort()->real_sort()->is_datatype_sort()) continue;
            dt_reps.push_back(rep);
            for (CCTerm* m : rep->members) {
                if (m->is_app() && m->as_app()->func()->is_constructor()) {
                    ctor_of[rep] = m->as_app();
                    break;
                }
            }
        }
        std::unordered_map<CCTerm*, std::vector<CCTerm*>> dt_diseqs;
        for (const auto& d : cc_.diseq_stack()) {
            CCTerm* ra = d.a->rep();
            CCTerm* rb = d.b->rep();
            if (ra == rb || !ra->sort()->real_sort()->is_datatype_sort()) continue;
            dt_diseqs[ra].push_back(rb);
            dt_diseqs[rb].push_back(ra);
        }
        std::unordered_map<Sort*, std::unordered_set<Term*>> used_dt_vals;
        // 2a. Fixpoint for constructor classes whose DT arguments are already assigned.
        bool progress = true;
        while (progress) {
            progress = false;
            for (CCTerm* rep : dt_reps) {
                if (class_vals_.count(rep)) continue;
                auto cit = ctor_of.find(rep);
                if (cit == ctor_of.end()) continue;
                CCAppTerm* app = cit->second;
                bool ready = true;
                for (CCTerm* a : app->args()) {
                    CCTerm* ar = a->rep();
                    if (ar->sort()->real_sort()->is_datatype_sort() && !class_vals_.count(ar)) {
                        ready = false;
                        break;
                    }
                }
                if (!ready) continue;
                std::vector<Term*> args;
                args.reserve(app->num_args());
                for (CCTerm* a : app->args()) args.push_back(get_class_value(a->rep()));
                Term* v = th_.term(app->func(), args);
                class_vals_[rep] = v;
                used_dt_vals[rep->sort()->real_sort()].insert(v);
                progress = true;
            }
        }
        // 2b. Non-constructor DT classes: avoid already-assigned disequal values
        // (and softly avoid already-used values of the same sort for infinite sorts).
        for (CCTerm* rep : dt_reps) {
            if (class_vals_.count(rep) || ctor_of.count(rep)) continue;
            Sort* rs = rep->sort()->real_sort();
            std::unordered_set<Term*> forb;
            if (auto dit = dt_diseqs.find(rep); dit != dt_diseqs.end()) {
                for (CCTerm* other : dit->second) {
                    if (auto vit = class_vals_.find(other); vit != class_vals_.end()) {
                        forb.insert(vit->second);
                    }
                }
            }
            Term* v = nullptr;
            if (!forb.empty() || used_dt_vals[rs].count(get_default_value(rs))) {
                std::unordered_set<Term*> soft_forb = forb;
                if (auto uit = used_dt_vals.find(rs); uit != used_dt_vals.end()) {
                    soft_forb.insert(uit->second.begin(), uit->second.end());
                }
                v = pick_fresh_value(rs, soft_forb);
                if (!v) v = pick_fresh_value(rs, forb);
            }
            if (!v) v = get_default_value(rs);
            class_vals_[rep] = v;
            used_dt_vals[rs].insert(v);
        }
        // 2c. Remaining constructor-backed DT classes.
        for (CCTerm* rep : dt_reps) {
            if (!class_vals_.count(rep)) get_class_value(rep);
        }
        // 2d. Repair any remaining disequality collisions between a non-constructor DT class
        // and a constructor-backed class whose argument was chosen later (e.g. `x1 != (a x2)`).
        auto rebuild_ctor_deps = [&]() {
            bool changed = true;
            while (changed) {
                changed = false;
                for (CCTerm* rep : dt_reps) {
                    auto cit = ctor_of.find(rep);
                    if (cit == ctor_of.end()) continue;
                    CCAppTerm* app = cit->second;
                    std::vector<Term*> args;
                    args.reserve(app->num_args());
                    for (CCTerm* a : app->args()) args.push_back(get_class_value(a->rep()));
                    Term* nv = th_.term(app->func(), args);
                    if (class_vals_[rep] != nv) {
                        class_vals_[rep] = nv;
                        changed = true;
                    }
                }
            }
        };
        for (int round = 0; round < 16; ++round) {
            bool repaired = false;
            for (const auto& d : cc_.diseq_stack()) {
                CCTerm* ra = d.a->rep();
                CCTerm* rb = d.b->rep();
                if (ra == rb || !ra->sort()->real_sort()->is_datatype_sort()) continue;
                if (!model_values_equal(class_vals_[ra], class_vals_[rb])) continue;
                CCTerm* bad = !ctor_of.count(ra) ? ra : (!ctor_of.count(rb) ? rb : nullptr);
                if (!bad) continue;
                Sort* rs = bad->sort()->real_sort();
                std::unordered_set<Term*> forb{class_vals_[bad]};
                if (auto dit = dt_diseqs.find(bad); dit != dt_diseqs.end()) {
                    for (CCTerm* other : dit->second) {
                        if (auto vit = class_vals_.find(other); vit != class_vals_.end()) forb.insert(vit->second);
                    }
                }
                if (Term* nv = pick_fresh_value(rs, forb)) {
                    class_vals_[bad] = nv;
                    used_dt_vals[rs].insert(nv);
                    rebuild_ctor_deps();
                    repaired = true;
                    break;
                }
            }
            if (!repaired) break;
        }
    }
    // 3. Arrays (bottom-up by nesting depth, disambiguating colliding non-const classes)
    build_arrays_bottom_up();

    // 4. Populate uninterpreted function tables from CCAppTerms
    for (CCTerm* t : cc_.all_terms()) {
        if (!t->is_app()) continue;
        CCAppTerm* app = t->as_app();
        FunctionSymbol* fn = app->func();
        if (!fn->is_uninterpreted() || fn->is_constructor() || fn->is_selector() || fn->is_model_value()) continue;
        std::vector<Term*> args;
        args.reserve(app->num_args());
        for (CCTerm* a : app->args()) args.push_back(get_class_value(a->rep()));
        Term* ret = get_class_value(app->rep());
        if (strings_ && strings_->is_unmaterialized_string_rep(app->rep())) {
            unmaterialized_string_funs_.insert(fn);
        }
        auto& tbl = fun_tables_[fn];
        bool exists = false;
        for (const auto& e : tbl) {
            if (e.args.size() != args.size()) continue;
            bool match = true;
            for (size_t i = 0; i < args.size(); ++i) {
                if (!model_values_equal(e.args[i], args[i])) { match = false; break; }
            }
            if (match) { exists = true; break; }
        }
        if (!exists) tbl.push_back({std::move(args), ret});
    }

    // 5. Defaults for all declared uninterpreted symbols
    for (FunctionSymbol* fn : th_.all_declared_funs_order()) {
        if (!fn->is_uninterpreted() || fn->is_defined() || fn->is_constructor() || fn->is_selector()) continue;
        if (fn->num_params() == 0) {
            CCTerm* ct = cc_.get_cc_term(th_.term(fn));
            if (ct) {
                if (strings_ && strings_->is_unmaterialized_string_rep(ct->rep())) {
                    unmaterialized_string_funs_.insert(fn);
                }
                fun_defaults_[fn] = get_class_value(ct->rep());
            } else if (auto fit = forced_to_real_consts.find(fn); fit != forced_to_real_consts.end()) {
                fun_defaults_[fn] = fit->second;
            } else if (fn->return_sort()->is_numeric_sort()) {
                Term* ft = th_.term(fn);
                fun_defaults_[fn] = linar_.has_var(ft)
                    ? normalize_constant(th_, th_.constant(linar_.get_model_value(ft), fn->return_sort()))
                    : get_default_value(fn->return_sort());
            } else if (fn->return_sort()->is_bool_sort()) {
                Literal lit = clausifier_.find_literal(th_.term(fn));
                if (!lit.is_null() && engine_.is_true(lit)) fun_defaults_[fn] = th_.true_term();
                else fun_defaults_[fn] = th_.false_term();
            } else {
                fun_defaults_[fn] = get_default_value(fn->return_sort());
            }
        } else {
            if (auto oit = fun_default_overrides_.find(fn);
                oit != fun_default_overrides_.end() && oit->second) {
                fun_defaults_[fn] = oit->second;
            } else {
                auto it = fun_tables_.find(fn);
                if (it != fun_tables_.end() && !it->second.empty()) {
                    fun_defaults_[fn] = it->second.back().ret;
                } else {
                    fun_defaults_[fn] = get_default_value(fn->return_sort());
                }
            }
        }
    }

    // 5.5. Reconstruct concrete BitVec / BV-array / BV-UF models from bv_to_int mappings.
    build_bv_models();

    // 5.6. Collect model values for div/mod/divide terms whose divisor evaluates to 0
    //      so define-fun expansions and snapshot evaluators stay consistent with LinAr/CC.
    {
        auto record_div_zero = [&](Term* t, Term* val_src) {
            if (!t || !t->is_application()) return;
            auto* a = t->as_app();
            std::string_view nm = a->function()->name();
            if ((nm != smtlib::DIV && nm != smtlib::MOD && nm != smtlib::DIVIDE) || a->num_params() != 2) return;
            Term* v1 = evaluate(a->param(1));
            if (!v1 || !v1->is_constant() || !v1->as_const()->rational().is_zero()) return;
            Term* v0 = evaluate(a->param(0));
            if (!v0 || !v0->is_constant()) return;
            Term* mv = nullptr;
            if (CCTerm* ct = val_src ? cc_.get_cc_term(val_src) : nullptr) {
                mv = normalize_constant(th_, get_class_value(ct->rep()));
            } else if (val_src && linar_.has_var(val_src)) {
                mv = normalize_constant(th_, th_.constant(linar_.get_model_value(val_src), t->sort()));
            }
            if (!mv) return;
            Rational dv = v0->as_const()->rational();
            for (const auto& e : div_zero_table_) {
                if (e.op == nm && e.dividend == dv) return;
            }
            div_zero_table_.push_back({std::string(nm), dv, mv});
        };
        for (CCTerm* ct : cc_.all_terms()) {
            if (ct && ct->flat_term()) record_div_zero(ct->flat_term(), ct->flat_term());
        }
        for (const auto& [orig, aux] : clausifier_.arith_aux_map()) {
            record_div_zero(orig, aux ? aux : orig);
        }
        eval_memo_.clear();
    }

    // 6. Recover symbols eliminated by level-0 preprocessing:
    //    6a. First replay Z3-style unconstrained_simp constructive right-inverses
    //        (core_subst ran before unconstrained_simp, so core_subst RHSes may reference
    //         variables/UFs eliminated later by unconstrained_simp).
    elim_map_.clear();
    for (const auto& step : unc_model_steps_) {
        if (step.kind == UnconstrainedModelStep::Kind::ScalarDef) {
            if (!step.var_term || !step.rhs_term) continue;
            Term* val = normalize_constant(th_, evaluate(step.rhs_term));
            elim_map_[step.var_term] = val;
            if (step.var_term->is_application() && step.var_term->as_app()->num_params() == 0) {
                fun_defaults_[step.var_term->as_app()->function()] = val;
            }
            eval_memo_.clear();
        } else if (step.kind == UnconstrainedModelStep::Kind::UfConstDef) {
            if (!step.uf_fun || !step.rhs_term) continue;
            Term* val = normalize_constant(th_, evaluate(step.rhs_term));
            fun_tables_.erase(step.uf_fun);
            fun_defaults_[step.uf_fun] = val;
            eval_memo_.clear();
        }
    }
    //    6b. Then recover constants eliminated by core_subst in reverse-topological order.
    for (const auto& [var, rhs] : elim_defs_) {
        if (var && rhs) elim_map_[var] = rhs;
        if (var && var->is_application() && var->as_app()->num_params() == 0) {
            if (strings_ && term_has_unmaterialized_string(rhs)) {
                unmaterialized_string_funs_.insert(var->as_app()->function());
            }
            fun_defaults_[var->as_app()->function()] = evaluate(rhs);
            eval_memo_.clear();
        }
    }
}

bool ModelBuilder::term_has_unmaterialized_string(Term* t) const {
    if (!t || !strings_) return false;
    std::vector<Term*> work{t};
    std::unordered_set<Term*> seen;
    while (!work.empty()) {
        Term* cur = work.back();
        work.pop_back();
        if (!cur || !seen.insert(cur).second) continue;
        while (cur->is_annotated()) cur = cur->as_annot()->subterm();
        if (cur->sort()->real_sort()->is_string_sort()) {
            if (CCTerm* ct = cc_.get_cc_term(cur);
                ct && strings_->is_unmaterialized_string_rep(ct->rep())) {
                return true;
            }
        }
        if (cur->is_application()) {
            auto* app = cur->as_app();
            if (unmaterialized_string_funs_.count(app->function())) return true;
            for (Term* p : app->parameters()) work.push_back(p);
        }
    }
    return false;
}

Term* ModelBuilder::lookup_div_zero_value(ApplicationTerm* app, Sort* rs) {
    auto try_lookup = [&](Term* t) -> Term* {
        if (!t) return nullptr;
        Term* aux = clausifier_.find_arith_aux(t);
        Term* lookup = aux ? aux : t;
        if (CCTerm* ct = cc_.get_cc_term(lookup)) return get_class_value(ct->rep());
        if (linar_.has_var(lookup)) return th_.constant(linar_.get_model_value(lookup), rs);
        return nullptr;
    };
    if (Term* v = try_lookup(app)) return v;
    if (!elim_map_.empty()) {
        std::function<Term*(Term*, int)> apply_elim = [&](Term* t, int depth) -> Term* {
            if (!t || depth <= 0) return t;
            while (t->is_annotated()) t = t->as_annot()->subterm();
            if (auto it = elim_map_.find(t); it != elim_map_.end() && it->second != t) {
                return apply_elim(it->second, depth - 1);
            }
            if (!t->is_application()) return t;
            auto* a = t->as_app();
            std::vector<Term*> nps;
            nps.reserve(a->num_params());
            bool ch = false;
            for (Term* p : a->parameters()) {
                Term* np = apply_elim(p, depth - 1);
                if (np != p) ch = true;
                nps.push_back(np);
            }
            return ch ? th_.term(a->function(), nps) : t;
        };
        Term* rewritten = apply_elim(app, 16);
        if (rewritten != app) {
            if (Term* v = try_lookup(rewritten)) return v;
            if (rewritten->is_application() && rewritten->as_app()->num_params() == 2) {
                auto* ra = rewritten->as_app();
                Term* p0 = ra->param(0);
                Term* p1 = ra->param(1);
                Term* n0 = SMTAffineTerm::from_term(p0).to_term(th_, p0->sort());
                Term* n1 = SMTAffineTerm::from_term(p1).to_term(th_, p1->sort());
                if (n0 != p0 || n1 != p1) {
                    if (Term* v = try_lookup(th_.term(ra->function(), n0, n1))) return v;
                }
            }
        }
    }
    if (!div_zero_table_.empty() && app && app->num_params() == 2) {
        Term* v0 = evaluate(app->param(0));
        if (v0 && v0->is_constant()) {
            Rational dv = v0->as_const()->rational();
            std::string_view nm = app->function()->name();
            for (const auto& e : div_zero_table_) {
                if (e.op == nm && e.dividend == dv && e.value) return e.value;
            }
        }
    }
    return rs->is_int_sort() ? th_.numeral(0, rs) : th_.constant(Rational::zero(), rs);
}

Term* ModelBuilder::eval_uf(FunctionSymbol* fn, const std::vector<Term*>& arg_vals) {
    if (fn->num_params() == 0) {
        if (auto it = fun_defaults_.find(fn); it != fun_defaults_.end()) return it->second;
        if (fn->is_uninterpreted_internal()) {
            Term* ft = th_.term(fn);
            if (CCTerm* ct = cc_.get_cc_term(ft)) {
                return get_class_value(ct->rep());
            }
            if (fn->return_sort()->is_numeric_sort() && linar_.has_var(ft)) {
                return normalize_constant(th_, th_.constant(linar_.get_model_value(ft), fn->return_sort()));
            }
            if (fn->return_sort()->is_bool_sort()) {
                Literal lit = clausifier_.find_literal(ft);
                if (!lit.is_null() && engine_.is_true(lit)) return th_.true_term();
                return th_.false_term();
            }
        }
        return get_default_value(fn->return_sort());
    }
    if (auto it = fun_tables_.find(fn); it != fun_tables_.end()) {
        for (const auto& e : it->second) {
            if (e.args.size() != arg_vals.size()) continue;
            bool match = true;
            for (size_t i = 0; i < arg_vals.size(); ++i) {
                if (!model_values_equal(e.args[i], arg_vals[i])) {
                    match = false;
                    break;
                }
            }
            if (match) return e.ret;
        }
    }
    if (auto it = fun_defaults_.find(fn); it != fun_defaults_.end()) return it->second;
    return get_default_value(fn->return_sort());
}

void ModelBuilder::model_unwrap_array(Term* t, Term*& base_out,
                                      std::vector<std::pair<Term*, Term*>>& entries,
                                      bool& verifiable) {
    Term* cur = t;
    while (cur && cur->is_application()) {
        auto* app = cur->as_app();
        if (app->function()->name() != smtlib::STORE || app->num_params() != 3) break;
        Term* k = app->param(1);
        Term* v = app->param(2);
        bool seen = false;
        for (const auto& [ek, _] : entries) {
            bool ok = true;
            if (model_values_equal_checked(ek, k, ok)) { seen = true; break; }
            if (!ok) verifiable = false;
        }
        if (!seen) entries.emplace_back(k, v);
        cur = app->param(0);
    }
    base_out = cur;
}

bool ModelBuilder::model_values_equal(Term* a, Term* b) {
    bool ok = true;
    return model_values_equal_checked(a, b, ok);
}

bool ModelBuilder::model_values_equal_checked(Term* a, Term* b, bool& verifiable) {
    if (a == b) return true;
    if (!a || !b) return false;
    Sort* sa = a->sort()->real_sort();
    Sort* sb = b->sort()->real_sort();
    if (sa->is_reglan_sort() && sb->is_reglan_sort()) {
        if (strings_) {
            if (auto eq = strings_->check_regex_equiv(a, b); eq.has_value()) {
                return *eq;
            }
        }
        verifiable = false;
        return false;
    }
    if (a->is_constant() && b->is_constant()) {
        if (sa->is_numeric_sort() && sb->is_numeric_sort()) {
            return a->as_const()->rational() == b->as_const()->rational();
        }
        if (a->as_const()->is_fp() && b->as_const()->is_fp()) {
            return sa->equals_sort(sb) &&
                   a->as_const()->as_bigint() == b->as_const()->as_bigint();
        }
        if (a->as_const()->is_finite_field() && b->as_const()->is_finite_field()) {
            return sa->equals_sort(sb) &&
                   a->as_const()->as_bigint() == b->as_const()->as_bigint();
        }
        if (a->as_const()->is_string() && b->as_const()->is_string()) {
            return a->as_const()->raw_string() == b->as_const()->raw_string();
        }
    }
    fp::RoundingMode rma, rmb;
    if (Theory::is_rm_const(a, &rma) && Theory::is_rm_const(b, &rmb)) {
        return rma == rmb;
    }
    if (a->is_application() && b->is_application()) {
        auto* aa = a->as_app();
        auto* ab = b->as_app();
        if (aa->function()->is_constructor() && ab->function()->is_constructor()) {
            if (aa->function() != ab->function() || aa->num_params() != ab->num_params()) return false;
            for (size_t i = 0; i < aa->num_params(); ++i) {
                if (!model_values_equal_checked(aa->param(i), ab->param(i), verifiable)) return false;
            }
            return true;
        }
    }
    if (!sa->is_array_sort() || !sb->is_array_sort() || !sa->equals_sort(sb)) return false;

    Term* ba = nullptr;
    Term* bb = nullptr;
    std::vector<std::pair<Term*, Term*>> ea, eb;
    model_unwrap_array(a, ba, ea, verifiable);
    model_unwrap_array(b, bb, eb, verifiable);

    auto is_const_arr = [](Term* t, Term*& def_out) -> bool {
        if (t && t->is_application() && t->as_app()->function()->name() == smtlib::CONST_SYM &&
            t->as_app()->num_params() == 1) {
            def_out = t->as_app()->param(0);
            return true;
        }
        return false;
    };
    Term* da = nullptr;
    Term* db = nullptr;
    bool ca = is_const_arr(ba, da);
    bool cb = is_const_arr(bb, db);

    auto find_entry = [&](const std::vector<std::pair<Term*, Term*>>& es, Term* idx) -> Term* {
        for (const auto& [k, v] : es) {
            bool ok = true;
            if (model_values_equal_checked(k, idx, ok)) return v;
            if (!ok) verifiable = false;
        }
        return nullptr;
    };

    Sort* idx_s = sa->args()[0]->real_sort();
    if (ca && cb && idx_s->is_bool_sort()) {
        auto lookup_bool = [&](const std::vector<std::pair<Term*, Term*>>& es, Term* def, bool bval) -> Term* {
            for (const auto& [k, v] : es) {
                if (k->is_application() && k->as_app()->num_params() == 0) {
                    std::string_view nm = k->as_app()->function()->name();
                    if ((bval && nm == smtlib::TRUE_SYM) || (!bval && nm == smtlib::FALSE_SYM)) return v;
                }
            }
            return def;
        };
        return model_values_equal_checked(lookup_bool(ea, da, false), lookup_bool(eb, db, false), verifiable) &&
               model_values_equal_checked(lookup_bool(ea, da, true), lookup_bool(eb, db, true), verifiable);
    }
    if (ca && cb && idx_s->is_bitvec_sort() && idx_s->bitvec_width() <= 8) {
        const uint32_t w = idx_s->bitvec_width();
        const uint64_t card = 1ULL << w;
        for (uint64_t i = 0; i < card; ++i) {
            Term* dval = th_.bitvec_const(BigInt(i), w);
            Term* va = find_entry(ea, dval);
            if (!va) va = da;
            Term* vb = find_entry(eb, dval);
            if (!vb) vb = db;
            if (!model_values_equal_checked(va, vb, verifiable)) return false;
        }
        return true;
    }
    if (ca && cb && !idx_s->is_internal() && !idx_s->is_datatype_sort()) {
        // For arrays over an uninterpreted sort U, SMT-LIB permits a finite universe
        // consisting of the U-values present in the model; verify pointwise agreement.
        std::vector<Term*> u_vals;
        auto add_u = [&](Term* v) {
            if (!v || !v->sort() || !v->sort()->real_sort()->equals_sort(idx_s)) return;
            for (Term* prev : u_vals) {
                if (prev == v) return;
            }
            u_vals.push_back(v);
        };
        for (const auto& [_, cv] : class_vals_) add_u(cv);
        for (const auto& [_, dv] : fun_defaults_) add_u(dv);
        for (const auto& [_, tbl] : fun_tables_) {
            for (const auto& [__, tv] : tbl) add_u(tv);
        }
        for (const auto& [k, _] : ea) add_u(k);
        for (const auto& [k, _] : eb) add_u(k);
        if (!u_vals.empty()) {
            bool all_eq = true;
            for (Term* uv : u_vals) {
                Term* va = find_entry(ea, uv);
                if (!va) va = da;
                Term* vb = find_entry(eb, uv);
                if (!vb) vb = db;
                if (!model_values_equal_checked(va, vb, verifiable)) {
                    all_eq = false;
                    break;
                }
            }
            if (all_eq) return true;
        }
    }
    if (ca && cb && idx_s->is_datatype_sort()) {
        auto subst_dt_sort = [&](auto&& self, Sort* s, const std::vector<Sort*>& params,
                                 const std::span<Sort* const>& args) -> Sort* {
            if (!s) return s;
            Sort* rs = s->real_sort();
            if (rs->symbol()->is_sort_variable()) {
                for (size_t i = 0; i < params.size() && i < args.size(); ++i) {
                    if (rs == params[i]) return args[i];
                }
                return rs;
            }
            if (rs->num_args() == 0) return rs;
            std::vector<Sort*> new_args;
            bool changed = false;
            for (Sort* a : rs->args()) {
                Sort* na = self(self, a, params, args);
                if (na != a) changed = true;
                new_args.push_back(na);
            }
            return changed ? th_.get_sort(rs->symbol(), rs->indices(), new_args) : rs;
        };
        auto enum_finite = [&](auto&& self, Sort* s, size_t max_card,
                               std::vector<Sort*>& active_stack, std::vector<Term*>& out) -> bool {
            Sort* rs = s->real_sort();
            if (rs->is_bool_sort()) {
                if (max_card < 2) return false;
                out.push_back(th_.false_term());
                out.push_back(th_.true_term());
                return true;
            }
            if (rs->is_bitvec_sort()) {
                uint32_t w = rs->bitvec_width();
                if (w >= 63 || (1ULL << w) > max_card) return false;
                for (uint64_t i = 0; i < (1ULL << w); ++i) out.push_back(th_.bitvec_const(BigInt(i), w));
                return true;
            }
            if (!rs->is_datatype_sort()) return false;
            for (Sort* a : active_stack) {
                if (a == rs) return false; // recursive datatype -> infinite
            }
            active_stack.push_back(rs);
            const auto& params = rs->symbol()->dt_params();
            const auto& ctors = rs->symbol()->dt_constructors();
            const auto args = rs->args();
            for (size_t ci = 0; ci < ctors.size(); ++ci) {
                const auto& c = ctors[ci];
                FunctionSymbol* csym = args.empty() ? c.ctor_sym
                                                    : th_.instantiate_dt_constructor(rs->symbol(), ci, args);
                if (!csym) { active_stack.pop_back(); return false; }
                std::vector<std::vector<Term*>> field_doms;
                field_doms.reserve(c.selector_sorts.size());
                for (Sort* fs : c.selector_sorts) {
                    Sort* inst_fs = subst_dt_sort(subst_dt_sort, fs, params, args);
                    std::vector<Term*> fd;
                    if (!self(self, inst_fs, max_card, active_stack, fd) || fd.empty()) {
                        active_stack.pop_back();
                        return false;
                    }
                    field_doms.push_back(std::move(fd));
                }
                std::vector<Term*> chosen(field_doms.size(), nullptr);
                auto build_ctor = [&](auto&& rec, size_t fi) -> bool {
                    if (fi == field_doms.size()) {
                        if (out.size() >= max_card) return false;
                        out.push_back(th_.term(csym, chosen));
                        return true;
                    }
                    for (Term* fv : field_doms[fi]) {
                        chosen[fi] = fv;
                        if (!rec(rec, fi + 1)) return false;
                    }
                    return true;
                };
                if (!build_ctor(build_ctor, 0)) {
                    active_stack.pop_back();
                    return false;
                }
            }
            active_stack.pop_back();
            return !out.empty();
        };
        std::vector<Sort*> stk;
        std::vector<Term*> dom;
        if (enum_finite(enum_finite, idx_s, 32, stk, dom)) {
            for (Term* dval : dom) {
                Term* va = find_entry(ea, dval);
                if (!va) va = da;
                Term* vb = find_entry(eb, dval);
                if (!vb) vb = db;
                if (!model_values_equal_checked(va, vb, verifiable)) return false;
            }
            return true;
        }
    }

    if (ca && cb) {
        if (!model_values_equal_checked(da, db, verifiable)) return false;
    } else if (!model_values_equal_checked(ba, bb, verifiable)) {
        return false;
    }
    for (const auto& [k, va] : ea) {
        Term* vb = find_entry(eb, k);
        if (vb) {
            if (!model_values_equal_checked(va, vb, verifiable)) return false;
        } else if (cb) {
            if (!model_values_equal_checked(va, db, verifiable)) return false;
        } else {
            return false;
        }
    }
    for (const auto& [k, vb] : eb) {
        if (find_entry(ea, k)) continue;
        if (ca) {
            if (!model_values_equal_checked(vb, da, verifiable)) return false;
        } else {
            return false;
        }
    }
    return true;
}

Term* ModelBuilder::eval_app(ApplicationTerm* app) {
    FunctionSymbol* fn = app->function();
    std::string_view name = fn->name();
    auto ps = app->parameters();

    if (fn->is_defined()) {
        std::unordered_map<TermVariable*, Term*> sub;
        for (size_t i = 0; i < fn->definition_vars().size() && i < ps.size(); ++i) {
            sub[fn->definition_vars()[i]] = evaluate(ps[i]);
        }
        return evaluate(substitute_term(th_, fn->definition(), sub));
    }

    if (fn->is_model_value()) return app;

    // User-declared (uninterpreted) functions may legally share names with built-ins
    // (e.g. `(declare-fun mod () Bool)` in QF_UF); dispatch them before built-in checks.
    if (fn->is_uninterpreted() && !fn->is_constructor() && !fn->is_selector() && !fn->is_tester()) {
        std::vector<Term*> av;
        av.reserve(ps.size());
        for (Term* p : ps) av.push_back(evaluate(p));
        return eval_uf(fn, av);
    }

    if (name == smtlib::TRUE_SYM) return th_.true_term();
    if (name == smtlib::FALSE_SYM) return th_.false_term();
    fp::RoundingMode rm_val;
    if (Theory::is_rm_const(app, &rm_val)) return th_.rm_const(rm_val);
    if (name == smtlib::NOT) return evaluate(ps[0]) == th_.true_term() ? th_.false_term() : th_.true_term();
    if (name == smtlib::AND) {
        for (Term* p : ps) if (evaluate(p) == th_.false_term()) return th_.false_term();
        return th_.true_term();
    }
    if (name == smtlib::OR) {
        for (Term* p : ps) if (evaluate(p) == th_.true_term()) return th_.true_term();
        return th_.false_term();
    }
    if (name == smtlib::IMPLIES) {
        for (size_t i = 0; i + 1 < ps.size(); ++i) {
            if (evaluate(ps[i]) == th_.false_term()) return th_.true_term();
        }
        return evaluate(ps.back());
    }
    if (name == smtlib::XOR) {
        bool res = false;
        for (Term* p : ps) if (evaluate(p) == th_.true_term()) res = !res;
        return res ? th_.true_term() : th_.false_term();
    }
    if (name == smtlib::ITE) {
        return evaluate(ps[0]) == th_.true_term() ? evaluate(ps[1]) : evaluate(ps[2]);
    }
    if (name == smtlib::EQUALS) {
        Term* prev = evaluate(ps[0]);
        for (size_t i = 1; i < ps.size(); ++i) {
            Term* cur = evaluate(ps[i]);
            bool eq_ok = true;
            if (!model_values_equal_checked(prev, cur, eq_ok)) return th_.false_term();
            prev = cur;
        }
        return th_.true_term();
    }
    if (name == smtlib::DISTINCT) {
        std::vector<Term*> vals;
        for (Term* p : ps) vals.push_back(evaluate(p));
        for (size_t i = 0; i < vals.size(); ++i) {
            for (size_t j = i + 1; j < vals.size(); ++j) {
                bool eq_ok = true;
                if (model_values_equal_checked(vals[i], vals[j], eq_ok)) return th_.false_term();
            }
        }
        return th_.true_term();
    }

    // Arithmetic
    if (name == smtlib::PLUS) {
        Rational sum = Rational::zero();
        for (Term* p : ps) sum = sum.add(evaluate(p)->as_const()->rational());
        return th_.constant(sum, app->sort());
    }
    if (name == smtlib::MINUS) {
        if (ps.size() == 1) {
            return th_.constant(evaluate(ps[0])->as_const()->rational().negate(), app->sort());
        }
        Rational acc = evaluate(ps[0])->as_const()->rational();
        for (size_t i = 1; i < ps.size(); ++i) acc = acc.sub(evaluate(ps[i])->as_const()->rational());
        return th_.constant(acc, app->sort());
    }
    if (name == smtlib::MUL) {
        Rational prod = Rational::one();
        for (Term* p : ps) prod = prod.mul(evaluate(p)->as_const()->rational());
        return th_.constant(prod, app->sort());
    }
    if (name == smtlib::DIVIDE) {
        Sort* rs = app->sort();
        Sort* r2[2] = {rs, rs};
        FunctionSymbol* bin_f = (ps.size() > 2) ? th_.get_function(smtlib::DIVIDE, r2) : fn;
        Term* acc_t = ps[0];
        Rational acc = evaluate(ps[0])->as_const()->rational();
        for (size_t i = 1; i < ps.size(); ++i) {
            Rational d = evaluate(ps[i])->as_const()->rational();
            if (d.is_zero()) {
                Term* bin_app = (ps.size() > 2 && bin_f) ? th_.term(bin_f, acc_t, ps[i]) : app;
                Term* v = lookup_div_zero_value(bin_app->as_app(), rs);
                acc_t = bin_app;
                acc = v->as_const()->rational();
            } else {
                acc = acc.div(d);
                acc_t = (ps.size() > 2 && bin_f) ? th_.term(bin_f, acc_t, ps[i]) : nullptr;
            }
        }
        return th_.constant(acc, rs);
    }
    if (name == smtlib::DIV) {
        Sort* is = th_.int_sort();
        Sort* i2[2] = {is, is};
        FunctionSymbol* bin_f = (ps.size() > 2) ? th_.get_function(smtlib::DIV, i2) : fn;
        Term* acc_t = ps[0];
        BigInt acc = evaluate(ps[0])->as_const()->rational().numerator();
        for (size_t i = 1; i < ps.size(); ++i) {
            BigInt d = evaluate(ps[i])->as_const()->rational().numerator();
            if (d.is_zero()) {
                Term* bin_app = (ps.size() > 2 && bin_f) ? th_.term(bin_f, acc_t, ps[i]) : app;
                Term* v = lookup_div_zero_value(bin_app->as_app(), is);
                acc_t = bin_app;
                acc = v->as_const()->rational().numerator();
            } else {
                acc = BigInt::smt_div(acc, d);
                acc_t = (ps.size() > 2 && bin_f) ? th_.term(bin_f, acc_t, ps[i]) : nullptr;
            }
        }
        return th_.numeral(acc, is);
    }
    if (name == smtlib::MOD) {
        BigInt a = evaluate(ps[0])->as_const()->rational().numerator();
        BigInt b = evaluate(ps[1])->as_const()->rational().numerator();
        if (b.is_zero()) return lookup_div_zero_value(app, th_.int_sort());
        return th_.numeral(BigInt::smt_mod(a, b), th_.int_sort());
    }
    if (name == smtlib::ABS) {
        return th_.constant(evaluate(ps[0])->as_const()->rational().abs(), app->sort());
    }
    if (name == smtlib::TO_REAL) {
        return th_.constant(evaluate(ps[0])->as_const()->rational(), th_.real_sort());
    }
    if (name == smtlib::TO_INT) {
        return th_.numeral(evaluate(ps[0])->as_const()->rational().floor().numerator(), th_.int_sort());
    }
    if (name == smtlib::IS_INT) {
        return evaluate(ps[0])->as_const()->rational().is_integral() ? th_.true_term() : th_.false_term();
    }
    if (name == smtlib::DIVISIBLE && !fn->indices().empty()) {
        BigInt k(fn->indices()[0]);
        BigInt a = evaluate(ps[0])->as_const()->rational().numerator();
        if (k.is_zero()) return a.is_zero() ? th_.true_term() : th_.false_term();
        return BigInt::smt_mod(a, k).is_zero() ? th_.true_term() : th_.false_term();
    }
    if (pb::is_pb_op(name)) {
        std::vector<uint8_t> vals;
        vals.reserve(ps.size());
        for (Term* p : ps) vals.push_back(evaluate(p) == th_.true_term() ? 1u : 0u);
        return pb::eval_pb(name, fn->indices(), vals) ? th_.true_term() : th_.false_term();
    }
    if (name == smtlib::LEQ || name == smtlib::LT || name == smtlib::GEQ || name == smtlib::GT) {
        for (size_t i = 0; i + 1 < ps.size(); ++i) {
            Rational a = evaluate(ps[i])->as_const()->rational();
            Rational b = evaluate(ps[i + 1])->as_const()->rational();
            int c = a.compare_to(b);
            bool ok = (name == smtlib::LEQ) ? (c <= 0) :
                      (name == smtlib::LT)  ? (c < 0)  :
                      (name == smtlib::GEQ) ? (c >= 0) : (c > 0);
            if (!ok) return th_.false_term();
        }
        return th_.true_term();
    }

    // Arrays
    if (name == smtlib::SELECT) {
        Term* arr = evaluate(ps[0]);
        Term* idx = evaluate(ps[1]);
        while (arr->is_application()) {
            auto* aa = arr->as_app();
            if (aa->function()->name() == smtlib::STORE) {
                if (model_values_equal(evaluate(aa->param(1)), idx)) return evaluate(aa->param(2));
                arr = aa->param(0);
            } else if (aa->function()->name() == smtlib::CONST_SYM) {
                return evaluate(aa->param(0));
            } else {
                break;
            }
        }
        return get_default_value(app->sort());
    }
    if (name == smtlib::STORE) {
        Term* base = evaluate(ps[0]);
        Term* idx = evaluate(ps[1]);
        Term* val = evaluate(ps[2]);
        // Canonicalize store chain (outermost write wins, drop no-op writes to const base, sort keys)
        std::vector<std::pair<Term*, Term*>> entries;
        entries.emplace_back(idx, val);
        Term* cur = base;
        while (cur->is_application() && cur->as_app()->function()->name() == smtlib::STORE) {
            auto* sa = cur->as_app();
            Term* si = sa->param(1);
            Term* sv = sa->param(2);
            bool seen = false;
            for (const auto& [k, _] : entries) {
                if (model_values_equal(k, si)) { seen = true; break; }
            }
            if (!seen) entries.emplace_back(si, sv);
            cur = sa->param(0);
        }
        Term* base_default = nullptr;
        if (cur->is_application() && cur->as_app()->function()->name() == smtlib::CONST_SYM) {
            base_default = cur->as_app()->param(0);
        }
        std::vector<std::pair<Term*, Term*>> filtered;
        for (auto& [k, v] : entries) {
            if (base_default && model_values_equal(v, base_default)) continue;
            filtered.emplace_back(k, v);
        }
        std::sort(filtered.begin(), filtered.end(), [](const auto& a, const auto& b) {
            return a.first->to_string() < b.first->to_string();
        });
        Term* res = cur;
        for (auto& [k, v] : filtered) {
            res = th_.term(fn, res, k, v);
        }
        return res;
    }
    if (name == smtlib::CONST_SYM && app->sort()->is_array_sort()) {
        return th_.term(fn, evaluate(ps[0]));
    }

    // BV <-> Int conversions and BitVec operations (shared with snapshot model evaluator)
    if (Term* bv_res = eval_bv_app(th_, app, [this](Term* p) { return evaluate(p); })) {
        return bv_res;
    }

    // FloatingPoint operations, comparisons, predicates, and conversions
    if (Term* fp_res = eval_fp_app(th_, app, [this](Term* p) { return evaluate(p); }, false)) {
        return fp_res;
    }

    // FiniteField operations (shared with snapshot model evaluator)
    if (Term* ff_res = eval_ff_app(th_, app, [this](Term* p) { return evaluate(p); })) {
        return ff_res;
    }

    // String & RegLan operations (SMT-LIB 2.6)
    {
        std::function<std::optional<bool>(std::string_view, Term*)> re_cb;
        if (strings_) {
            auto rfn = strings_->regex_match_fn();
            if (rfn) {
                re_cb = [rfn = std::move(rfn)](std::string_view utf8, Term* re_t) {
                    return rfn(strings::from_utf8(utf8), re_t);
                };
            }
        }
        if (Term* str_res = eval_string_app(th_, app, [this](Term* p) { return evaluate(p); }, re_cb)) {
            return str_res;
        }
    }

    // Datatypes
    if (fn->is_constructor()) {
        std::vector<Term*> av;
        for (Term* p : ps) av.push_back(evaluate(p));
        return th_.term(fn, av);
    }
    if (fn->is_selector()) {
        Term* dv = evaluate(ps[0]);
        if (dv->is_application() && dv->as_app()->function()->is_constructor()) {
            SortSymbol* dsym = dv->sort()->real_sort()->symbol();
            for (const auto& dc : dsym->dt_constructors()) {
                if (dc.name != dv->as_app()->function()->name()) continue;
                for (size_t k = 0; k < dc.selectors.size(); ++k) {
                    if (dc.selectors[k] == name) return dv->as_app()->param(k);
                }
            }
        }
        // Wrong-constructor selector application is uninterpreted in SMT-LIB;
        // recover its assigned value from the congruence closure / linear solver.
        if (CCTerm* ct = cc_.get_cc_term(app)) {
            return get_class_value(ct->rep());
        }
        if (app->sort()->is_numeric_sort() && linar_.has_var(app)) {
            return normalize_constant(th_, th_.constant(linar_.get_model_value(app), app->sort()));
        }
        for (CCTerm* t : cc_.all_terms()) {
            if (!t->is_app()) continue;
            CCAppTerm* ca = t->as_app();
            if (ca->func() == fn && ca->num_args() == 1 &&
                model_values_equal(get_class_value(ca->args()[0]->rep()), dv)) {
                return get_class_value(ca->rep());
            }
        }
        return get_default_value(app->sort());
    }
    if (fn->is_tester() && !fn->indices().empty()) {
        Term* dv = evaluate(ps[0]);
        if (dv->is_application() && dv->as_app()->function()->is_constructor()) {
            return dv->as_app()->function()->name() == fn->indices()[0]
                ? th_.true_term() : th_.false_term();
        }
        return th_.false_term();
    }

    // BitVec fallback via value lookup
    if (fn->is_uninterpreted()) {
        std::vector<Term*> av;
        av.reserve(ps.size());
        for (Term* p : ps) av.push_back(evaluate(p));
        return eval_uf(fn, av);
    }

    if (CCTerm* ct = cc_.get_cc_term(app)) {
        return get_class_value(ct->rep());
    }
    return get_default_value(app->sort());
}

Term* ModelBuilder::eval_checked(Term* term, bool& verifiable) {
    if (!term) return th_.false_term();
    if (term->is_annotated()) return eval_checked(term->as_annot()->subterm(), verifiable);
    if (term->is_let()) return eval_checked(formula_unlet(term), verifiable);
    if (strings_) {
        if (term->sort()->real_sort()->is_string_sort()) {
            if (CCTerm* ct = cc_.get_cc_term(term);
                ct && strings_->is_unmaterialized_string_rep(ct->rep())) {
                verifiable = false;
                return get_default_value(term->sort());
            }
        }
        if (term->is_application() && unmaterialized_string_funs_.count(term->as_app()->function())) {
            verifiable = false;
            return get_default_value(term->sort());
        }
    }
    if (term->is_lambda()) {
        // Lambdas denote (possibly infinite) arrays that have no finite model value here.
        verifiable = false;
        return get_default_value(term->sort());
    }
    if (term->is_match()) {
        auto* mt = term->as_match();
        Term* dv = eval_checked(mt->data_term(), verifiable);
        if (!verifiable) return get_default_value(term->sort());
        if (dv && dv->is_application() && dv->as_app()->function()->is_constructor()) {
            auto* dapp = dv->as_app();
            FunctionSymbol* dfn = dapp->function();
            for (const auto& mc : mt->cases()) {
                if (!mc.constructor) {
                    std::unordered_map<TermVariable*, Term*> sub;
                    if (!mc.vars.empty()) sub[mc.vars[0]] = dv;
                    return eval_checked(substitute_term(th_, mc.body, sub), verifiable);
                }
                if (mc.constructor->name() == dfn->name()) {
                    std::unordered_map<TermVariable*, Term*> sub;
                    for (size_t k = 0; k < mc.vars.size() && k < dapp->num_params(); ++k) {
                        sub[mc.vars[k]] = dapp->param(k);
                    }
                    return eval_checked(substitute_term(th_, mc.body, sub), verifiable);
                }
            }
        }
        verifiable = false;
        return get_default_value(term->sort());
    }
    if (term->is_quantified()) {
        auto* q = term->as_quant();
        Term* body = q->subformula();
        auto fvs = body->free_vars();
        std::unordered_set<TermVariable*> fvset(fvs.begin(), fvs.end());
        std::vector<TermVariable*> used;
        bool all_bool = true;
        for (TermVariable* v : q->variables()) {
            if (fvset.count(v)) {
                used.push_back(v);
                if (!v->sort()->real_sort()->is_bool_sort()) all_bool = false;
            }
        }
        if (used.empty()) {
            return eval_checked(body, verifiable);
        }
        if (all_bool && used.size() <= 4) {
            const bool is_ex = q->is_exists();
            const size_t n = used.size();
            const size_t total = 1u << n;
            bool any_unknown = false;
            for (size_t mask = 0; mask < total; ++mask) {
                std::unordered_map<TermVariable*, Term*> sub;
                for (size_t i = 0; i < n; ++i) {
                    sub[used[i]] = ((mask >> i) & 1u) ? th_.true_term() : th_.false_term();
                }
                bool ok = true;
                Term* v = eval_checked(substitute_term(th_, body, sub), ok);
                if (!ok) {
                    any_unknown = true;
                    continue;
                }
                if (is_ex && v == th_.true_term()) return th_.true_term();
                if (!is_ex && v == th_.false_term()) return th_.false_term();
            }
            if (any_unknown) {
                verifiable = false;
                return th_.false_term();
            }
            return is_ex ? th_.false_term() : th_.true_term();
        }
        verifiable = false;
        return th_.false_term();
    }
    if (term->is_application()) {
        auto* app = term->as_app();
        FunctionSymbol* fn = app->function();
        if (fn->is_defined()) {
            std::unordered_map<TermVariable*, Term*> sub;
            auto ps = app->parameters();
            bool args_ok = true;
            for (size_t i = 0; i < fn->definition_vars().size() && i < ps.size(); ++i) {
                bool ok = true;
                sub[fn->definition_vars()[i]] = eval_checked(ps[i], ok);
                if (!ok) args_ok = false;
            }
            if (!args_ok) { verifiable = false; return get_default_value(app->sort()); }
            return eval_checked(substitute_term(th_, fn->definition(), sub), verifiable);
        }
        std::string_view name = fn->name();
        auto ps = app->parameters();
        if (fn->is_intern() && !fn->is_uninterpreted_internal()) {
        if (name == smtlib::NOT && ps.size() == 1) {
            bool ok = true;
            Term* v = eval_checked(ps[0], ok);
            if (!ok) { verifiable = false; return th_.false_term(); }
            return v == th_.true_term() ? th_.false_term() : th_.true_term();
        }
        if (name == smtlib::AND) {
            bool any_unk = false;
            for (Term* p : ps) {
                bool ok = true;
                Term* v = eval_checked(p, ok);
                if (!ok) any_unk = true;
                else if (v == th_.false_term()) return th_.false_term();
            }
            if (any_unk) { verifiable = false; return th_.false_term(); }
            return th_.true_term();
        }
        if (name == smtlib::OR) {
            bool any_unk = false;
            for (Term* p : ps) {
                bool ok = true;
                Term* v = eval_checked(p, ok);
                if (!ok) any_unk = true;
                else if (v == th_.true_term()) return th_.true_term();
            }
            if (any_unk) { verifiable = false; return th_.false_term(); }
            return th_.false_term();
        }
        if (name == smtlib::IMPLIES && ps.size() >= 1) {
            bool any_unk = false;
            for (size_t i = 0; i + 1 < ps.size(); ++i) {
                bool ok = true;
                Term* v = eval_checked(ps[i], ok);
                if (!ok) any_unk = true;
                else if (v == th_.false_term()) return th_.true_term();
            }
            bool ok = true;
            Term* last = eval_checked(ps.back(), ok);
            if (ok && last == th_.true_term()) return th_.true_term();
            if (any_unk || !ok) { verifiable = false; return th_.false_term(); }
            return th_.false_term();
        }
        if (name == smtlib::XOR) {
            bool res = false;
            for (Term* p : ps) {
                bool ok = true;
                Term* v = eval_checked(p, ok);
                if (!ok) { verifiable = false; return th_.false_term(); }
                if (v == th_.true_term()) res = !res;
            }
            return res ? th_.true_term() : th_.false_term();
        }
        if (name == smtlib::ITE && ps.size() == 3) {
            bool cok = true;
            Term* c = eval_checked(ps[0], cok);
            if (!cok) { verifiable = false; return get_default_value(app->sort()); }
            return eval_checked(c == th_.true_term() ? ps[1] : ps[2], verifiable);
        }
        if (name == smtlib::EQUALS && app->sort()->is_bool_sort()) {
            bool ok0 = true;
            Term* prev = eval_checked(ps[0], ok0);
            if (!ok0) { verifiable = false; return th_.false_term(); }
            for (size_t i = 1; i < ps.size(); ++i) {
                bool oki = true;
                Term* cur = eval_checked(ps[i], oki);
                if (!oki) { verifiable = false; return th_.false_term(); }
                bool eq_ok = true;
                bool eq_res = model_values_equal_checked(prev, cur, eq_ok);
                if (!eq_ok) { verifiable = false; return th_.false_term(); }
                if (!eq_res) {
                    return th_.false_term();
                }
                prev = cur;
            }
            return th_.true_term();
        }
        if (name == smtlib::DISTINCT && app->sort()->is_bool_sort()) {
            std::vector<Term*> vals;
            vals.reserve(ps.size());
            for (Term* p : ps) {
                bool ok = true;
                Term* v = eval_checked(p, ok);
                if (!ok) { verifiable = false; return th_.false_term(); }
                vals.push_back(v);
            }
            for (size_t i = 0; i < vals.size(); ++i) {
                for (size_t j = i + 1; j < vals.size(); ++j) {
                    bool eq_ok = true;
                    bool eq_res = model_values_equal_checked(vals[i], vals[j], eq_ok);
                    if (!eq_ok) { verifiable = false; return th_.false_term(); }
                    if (eq_res) {
                        return th_.false_term();
                    }
                }
            }
            return th_.true_term();
        }
        } // fn->is_intern() && !fn->is_uninterpreted_internal()
        for (Term* p : ps) {
            bool ok = true;
            eval_checked(p, ok);
            if (!ok) {
                verifiable = false;
                return get_default_value(app->sort());
            }
        }
        return evaluate(term);
    }
    return evaluate(term);
}

Term* ModelBuilder::evaluate(Term* term) {
    if (!term) return th_.false_term();
    if (auto it = eval_memo_.find(term); it != eval_memo_.end()) return it->second;
    Term* res = evaluate_uncached(term);
    eval_memo_[term] = res;
    return res;
}

bool ModelBuilder::is_verified_true(Term* term) {
    if (!term) return false;
    bool ok = true;
    Term* v = eval_checked(term, ok);
    return ok && v == th_.true_term();
}

Term* ModelBuilder::evaluate_uncached(Term* term) {
    if (!term) return th_.false_term();
    if (term->is_annotated()) return evaluate(term->as_annot()->subterm());
    if (term->is_let()) return evaluate(formula_unlet(term));
    if (term->is_match()) {
        bool ok = true;
        Term* v = eval_checked(term, ok);
        if (ok) return normalize_constant(th_, v);
        return get_default_value(term->sort());
    }
    if (term->is_quantified()) {
        bool ok = true;
        Term* v = eval_checked(term, ok);
        if (ok) return normalize_constant(th_, v);
        return get_default_value(term->sort());
    }
    if (term->is_constant()) {
        return normalize_constant(th_, term);
    }
    if (term->is_application()) {
        return normalize_constant(th_, eval_app(term->as_app()));
    }
    if (CCTerm* ct = cc_.get_cc_term(term)) {
        return normalize_constant(th_, get_class_value(ct->rep()));
    }
    if (term->sort()->is_numeric_sort() && linar_.has_var(term)) {
        return normalize_constant(th_, th_.constant(linar_.get_model_value(term), term->sort()));
    }
    return get_default_value(term->sort());
}

std::string ModelBuilder::format_model() {
    std::ostringstream os;
    os << "(";
    bool first = true;
    for (FunctionSymbol* fn : th_.all_declared_funs_order()) {
        if (!fn->is_uninterpreted() || fn->is_defined() || fn->is_constructor() || fn->is_selector()) continue;
        if (!first) os << "\n ";
        first = false;
        os << "(define-fun " << print_term::quote_identifier(fn->name()) << " (";
        std::vector<std::string> pnames;
        for (uint32_t i = 0; i < fn->num_params(); ++i) {
            if (i > 0) os << " ";
            std::string pn = "x" + std::to_string(i);
            pnames.push_back(pn);
            os << "(" << pn << " " << fn->param_sorts()[i]->to_string() << ")";
        }
        os << ") " << fn->return_sort()->to_string() << "\n  ";
        Term* body = normalize_constant(th_, fun_defaults_.count(fn) ? fun_defaults_[fn] : get_default_value(fn->return_sort()));
        if (fn->num_params() > 0) {
            if (auto it = fun_tables_.find(fn); it != fun_tables_.end()) {
                for (auto rit = it->second.rbegin(); rit != it->second.rend(); ++rit) {
                    os << "(ite (and";
                    for (uint32_t i = 0; i < fn->num_params(); ++i) {
                        os << " (= " << pnames[i] << " " << print_term::format_term(normalize_constant(th_, rit->args[i]), false) << ")";
                    }
                    os << ") " << print_term::format_term(normalize_constant(th_, rit->ret), false) << " ";
                }
                os << print_term::format_term(body, false);
                for (size_t i = 0; i < it->second.size(); ++i) os << ")";
                os << ")";
                continue;
            }
        }
        os << print_term::format_term(body, false) << ")";
    }
    os << ")";
    return os.str();
}

bool ModelBuilder::check_assertions(const std::vector<Term*>& assertions, std::string& out_error) {
    for (Term* a : assertions) {
        bool verifiable = true;
        Term* v = eval_checked(a, verifiable);
        if (!verifiable) continue;
        if (v != th_.true_term()) {
            out_error = "Model check failed for assertion: " + print_term::format_term(a, true) +
                        " (evaluated to " + print_term::format_term(v, false) + ")";
            return false;
        }
    }
    return true;
}

Term* ModelBuilder::normalize_constant(Theory& th, Term* t) {
    if (!t) return t;
    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (t->is_constant()) {
        Sort* rs = t->sort()->real_sort();
        Rational r = t->as_const()->rational();
        if (rs->is_bitvec_sort()) {
            uint32_t w = rs->bitvec_width();
            BigInt mod = BigInt::pow2(w);
            BigInt m = BigInt::smt_mod(r.numerator(), mod);
            if (m.signum() < 0) m = m + mod;
            return th.bitvec_const(m, w);
        }
        if (rs->is_int_sort() && r.is_integral()) return th.numeral(r.numerator(), rs);
        if (rs->is_real_sort()) return th.constant(r, rs);
        return t;
    }
    if (t->is_application()) {
        auto* app = t->as_app();
        std::string_view name = app->function()->name();
        if (name == smtlib::MINUS && app->num_params() == 1 && app->param(0)->is_constant()) {
            Rational r = app->param(0)->as_const()->rational().negate();
            Sort* rs = t->sort()->real_sort();
            return (rs->is_int_sort() && r.is_integral()) ? th.numeral(r.numerator(), rs) : th.constant(r, rs);
        }
        if (name == smtlib::DIVIDE && app->num_params() == 2 &&
            app->param(0)->is_constant() && app->param(1)->is_constant()) {
            Rational d = app->param(1)->as_const()->rational();
            if (!d.is_zero()) {
                return th.constant(app->param(0)->as_const()->rational().div(d), t->sort()->real_sort());
            }
        }
        if (name == smtlib::TO_REAL && app->num_params() == 1 && app->param(0)->is_constant()) {
            return th.constant(app->param(0)->as_const()->rational(), th.real_sort());
        }
        if (name == smtlib::TO_INT && app->num_params() == 1 && app->param(0)->is_constant()) {
            return th.numeral(app->param(0)->as_const()->rational().floor().numerator(), th.int_sort());
        }
    }
    return t;
}

static bool sort_matches_lifted(const Sort* orig, const Sort* lifted) {
    if (!orig || !lifted) return false;
    const Sort* ro = orig->real_sort();
    const Sort* rl = lifted->real_sort();
    if (ro->is_bitvec_sort()) return rl->is_int_sort();
    if (ro->is_array_sort()) {
        return rl->is_array_sort() &&
               sort_matches_lifted(ro->args()[0], rl->args()[0]) &&
               sort_matches_lifted(ro->args()[1], rl->args()[1]);
    }
    return ro->equals_sort(rl);
}

Term* ModelBuilder::mk_bv_const(const BigInt& val, uint32_t width) {
    BigInt mod = BigInt::pow2(width);
    BigInt m = BigInt::smt_mod(val, mod);
    if (m.signum() < 0) m = m + mod;
    return th_.bitvec_const(m, width);
}

Term* ModelBuilder::eval_lowered_int_term(Term* int_term) {
    if (!int_term) return nullptr;
    if (int_term->is_constant()) {
        return normalize_constant(th_, int_term);
    }
    if (CCTerm* ct = cc_.get_cc_term(int_term)) {
        return normalize_constant(th_, get_class_value(ct->rep()));
    }
    if (linar_.has_var(int_term)) {
        return normalize_constant(th_, th_.constant(linar_.get_model_value(int_term), int_term->sort()));
    }
    return nullptr;
}

Term* ModelBuilder::lift_model_val_to_sort(Term* val, Sort* target_sort) {
    if (!target_sort) return val;
    Sort* rs = target_sort->real_sort();
    if (rs->is_bitvec_sort()) {
        if (!val) return get_default_value(rs);
        Term* nv = normalize_constant(th_, val);
        if (nv && nv->is_constant()) {
            return mk_bv_const(nv->as_const()->rational().numerator(), rs->bitvec_width());
        }
        return get_default_value(rs);
    }
    if (rs->is_array_sort()) {
        Sort* ks = rs->args()[0]->real_sort();
        Sort* vs = rs->args()[1]->real_sort();
        if (val && val->is_application()) {
            auto* app = val->as_app();
            std::string_view nm = app->function()->name();
            if (nm == smtlib::CONST_SYM && app->num_params() == 1) {
                Term* elem = lift_model_val_to_sort(app->param(0), vs);
                return th_.term(th_.get_const_array_fun(rs), elem);
            }
            if (nm == smtlib::STORE && app->num_params() == 3) {
                Term* base = lift_model_val_to_sort(app->param(0), rs);
                Term* idx = lift_model_val_to_sort(app->param(1), ks);
                Term* elem = lift_model_val_to_sort(app->param(2), vs);
                return canonical_store(base, idx, elem);
            }
        }
        return get_default_value(rs);
    }
    return val ? normalize_constant(th_, val) : get_default_value(rs);
}

void ModelBuilder::build_bv_models() {
    const auto& bv2int = clausifier_.bv_to_int();
    if (bv2int.uint_cache().empty() && bv2int.arr_cache().empty()) return;

    // 1. Reconstruct 0-ary uninterpreted BitVec constants from uint_cache_
    for (const auto& [bv_term, int_term] : bv2int.uint_cache()) {
        if (!bv_term || !bv_term->is_application()) continue;
        auto* app = bv_term->as_app();
        FunctionSymbol* fn = app->function();
        const bool is_unc_aux = fn->is_uninterpreted_internal() && fn->name().starts_with("@unc");
        if (app->num_params() != 0 || (!fn->is_uninterpreted() && !is_unc_aux) ||
            fn->is_defined() || (!is_unc_aux && fn->is_intern()) || fn->is_model_value()) {
            continue;
        }
        Sort* rs = bv_term->sort()->real_sort();
        if (!rs->is_bitvec_sort()) continue;
        Term* iv = eval_lowered_int_term(int_term);
        if (iv && iv->is_constant()) {
            fun_defaults_[fn] = mk_bv_const(iv->as_const()->rational().numerator(), rs->bitvec_width());
        } else {
            fun_defaults_[fn] = get_default_value(rs);
        }
    }

    // 2. Reconstruct 0-ary uninterpreted BV-array constants from arr_cache_
    for (const auto& [arr_term, lifted_arr] : bv2int.arr_cache()) {
        if (!arr_term || !arr_term->is_application()) continue;
        auto* app = arr_term->as_app();
        FunctionSymbol* fn = app->function();
        const bool is_unc_aux = fn->is_uninterpreted_internal() && fn->name().starts_with("@unc");
        if (app->num_params() != 0 || (!fn->is_uninterpreted() && !is_unc_aux) ||
            fn->is_defined() || (!is_unc_aux && fn->is_intern()) || fn->is_model_value()) {
            continue;
        }
        Sort* rs = arr_term->sort()->real_sort();
        if (!rs->is_array_sort() || !BvToIntUtils::sort_has_bv(rs)) continue;
        Term* lifted_val = nullptr;
        if (lifted_arr) {
            if (CCTerm* ct = cc_.get_cc_term(lifted_arr)) {
                lifted_val = get_class_value(ct->rep());
            } else {
                lifted_val = get_default_value(lifted_arr->sort());
            }
        }
        fun_defaults_[fn] = lift_model_val_to_sort(lifted_val, rs);
    }

    // 3. Reconstruct uninterpreted functions with BV / BV-array arguments or return sorts from @bvuf.<name>
    std::unordered_map<std::string_view, std::vector<FunctionSymbol*>> mirror_funs;
    for (const auto& [mf, _] : fun_tables_) {
        if (mf && mf->is_uninterpreted_internal() && mf->name().starts_with("@bvuf.")) {
            mirror_funs[mf->name().substr(6)].push_back(mf);
        }
    }
    if (mirror_funs.empty()) return;

    for (FunctionSymbol* fn : th_.all_declared_funs_order()) {
        if (!fn->is_uninterpreted() || fn->is_defined() || fn->is_constructor() ||
            fn->is_selector() || fn->num_params() == 0) {
            continue;
        }
        bool has_bv = BvToIntUtils::sort_has_bv(fn->return_sort());
        if (!has_bv) {
            for (Sort* ps : fn->param_sorts()) {
                if (BvToIntUtils::sort_has_bv(ps)) { has_bv = true; break; }
            }
        }
        if (!has_bv) continue;
        auto mit = mirror_funs.find(fn->name());
        if (mit == mirror_funs.end()) continue;
        for (FunctionSymbol* mf : mit->second) {
            if (mf->num_params() != fn->num_params()) continue;
            if (!sort_matches_lifted(fn->return_sort(), mf->return_sort())) continue;
            bool ok = true;
            for (uint32_t i = 0; i < fn->num_params(); ++i) {
                if (!sort_matches_lifted(fn->param_sorts()[i], mf->param_sorts()[i])) {
                    ok = false;
                    break;
                }
            }
            if (!ok) continue;
            auto& dst_tbl = fun_tables_[fn];
            dst_tbl.clear();
            for (const auto& entry : fun_tables_[mf]) {
                std::vector<Term*> bv_args;
                bv_args.reserve(entry.args.size());
                for (uint32_t i = 0; i < fn->num_params(); ++i) {
                    bv_args.push_back(lift_model_val_to_sort(entry.args[i], fn->param_sorts()[i]));
                }
                Term* bv_ret = lift_model_val_to_sort(entry.ret, fn->return_sort());
                bool exists = false;
                for (const auto& e : dst_tbl) {
                    if (e.args == bv_args) { exists = true; break; }
                }
                if (!exists) dst_tbl.push_back({std::move(bv_args), bv_ret});
            }
            if (!dst_tbl.empty()) {
                fun_defaults_[fn] = dst_tbl.back().ret;
            }
            break;
        }
    }
}

Term* ModelBuilder::eval_ff_app(Theory& th, ApplicationTerm* app,
                                const std::function<Term*(Term*)>& eval_child) {
    FunctionSymbol* fn = app->function();
    if (!fn->is_intern() || fn->is_uninterpreted_internal()) return nullptr;
    Sort* rs = app->sort()->real_sort();
    if (!rs->is_finite_field_sort()) return nullptr;
    std::string_view name = fn->name();
    if (name != smtlib::FF_ADD && name != smtlib::FF_SUB && name != smtlib::FF_NEG &&
        name != smtlib::FF_MUL && name != smtlib::FF_BITSUM) {
        return nullptr;
    }
    auto ps = app->parameters();
    if (ps.empty()) return nullptr;
    const BigInt& p = rs->ff_order();
    auto ff_val = [&](Term* arg, BigInt& out) -> bool {
        Term* v = eval_child(arg);
        if (!v || !v->is_constant() || !v->as_const()->is_finite_field()) return false;
        mpz_mod(out.raw(), v->as_const()->as_bigint().raw(), p.raw());
        return true;
    };

    BigInt acc = BigInt::zero();
    if (name == smtlib::FF_NEG) {
        if (ps.size() != 1 || !ff_val(ps[0], acc)) return nullptr;
        if (!acc.is_zero()) mpz_sub(acc.raw(), p.raw(), acc.raw());
        return th.ff_const(acc, p);
    }
    if (name == smtlib::FF_ADD) {
        if (!ff_val(ps[0], acc)) return nullptr;
        for (size_t i = 1; i < ps.size(); ++i) {
            BigInt v;
            if (!ff_val(ps[i], v)) return nullptr;
            mpz_add(acc.raw(), acc.raw(), v.raw());
            mpz_mod(acc.raw(), acc.raw(), p.raw());
        }
        return th.ff_const(acc, p);
    }
    if (name == smtlib::FF_SUB) {
        if (!ff_val(ps[0], acc)) return nullptr;
        for (size_t i = 1; i < ps.size(); ++i) {
            BigInt v;
            if (!ff_val(ps[i], v)) return nullptr;
            mpz_sub(acc.raw(), acc.raw(), v.raw());
            mpz_mod(acc.raw(), acc.raw(), p.raw());
        }
        return th.ff_const(acc, p);
    }
    if (name == smtlib::FF_MUL) {
        if (!ff_val(ps[0], acc)) return nullptr;
        for (size_t i = 1; i < ps.size(); ++i) {
            BigInt v;
            if (!ff_val(ps[i], v)) return nullptr;
            mpz_mul(acc.raw(), acc.raw(), v.raw());
            mpz_mod(acc.raw(), acc.raw(), p.raw());
        }
        return th.ff_const(acc, p);
    }
    if (name == smtlib::FF_BITSUM) {
        BigInt weight = BigInt::one();
        BigInt two(2);
        BigInt tmp;
        for (size_t i = 0; i < ps.size(); ++i) {
            BigInt v;
            if (!ff_val(ps[i], v)) return nullptr;
            mpz_mul(tmp.raw(), v.raw(), weight.raw());
            mpz_add(acc.raw(), acc.raw(), tmp.raw());
            mpz_mod(acc.raw(), acc.raw(), p.raw());
            mpz_mul(weight.raw(), weight.raw(), two.raw());
            mpz_mod(weight.raw(), weight.raw(), p.raw());
        }
        return th.ff_const(acc, p);
    }
    return nullptr;
}

Term* ModelBuilder::eval_bv_app(Theory& th, ApplicationTerm* app,
                                const std::function<Term*(Term*)>& eval_child) {
    FunctionSymbol* fn = app->function();
    if (!fn->is_intern() || fn->is_uninterpreted_internal()) return nullptr;
    std::string_view name = fn->name();
    auto ps = app->parameters();
    auto mk_bv = [&](const BigInt& val, uint32_t width) -> Term* {
        BigInt mod = BigInt::pow2(width);
        BigInt m = BigInt::smt_mod(val, mod);
        if (m.signum() < 0) m = m + mod;
        return th.bitvec_const(m, width);
    };
    auto bv_num = [&](Term* p, BigInt& out) -> bool {
        Term* v = eval_child(p);
        if (!v || !v->is_constant()) return false;
        out = v->as_const()->rational().numerator();
        return true;
    };
    auto parse_idx = [&](size_t idx, uint32_t& out) -> bool {
        if (idx >= fn->indices().size()) return false;
        out = static_cast<uint32_t>(std::stoul(std::string(fn->indices()[idx])));
        return true;
    };
    auto to_signed = [](const BigInt& x, uint32_t bw) -> BigInt {
        if (bw == 0) return BigInt(0);
        BigInt half = BigInt::pow2(bw - 1);
        return x >= half ? (x - BigInt::pow2(bw)) : x;
    };

    if ((name == smtlib::BV2NAT || name == smtlib::UBV_TO_INT) && ps.size() == 1) {
        Term* v = eval_child(ps[0]);
        if (v && v->is_constant()) return th.numeral(v->as_const()->rational().numerator(), th.int_sort());
    }
    if (name == smtlib::SBV_TO_INT && ps.size() == 1 && ps[0]->sort()->real_sort()->is_bitvec_sort()) {
        Term* v = eval_child(ps[0]);
        if (v && v->is_constant()) {
            uint32_t pw = ps[0]->sort()->real_sort()->bitvec_width();
            return th.numeral(to_signed(v->as_const()->rational().numerator(), pw), th.int_sort());
        }
    }
    if ((name == smtlib::NAT2BV || name == smtlib::INT_TO_BV) && ps.size() == 1 &&
        app->sort()->real_sort()->is_bitvec_sort()) {
        Term* v = eval_child(ps[0]);
        if (v && v->is_constant()) {
            return mk_bv(v->as_const()->rational().numerator(), app->sort()->real_sort()->bitvec_width());
        }
    }
    if (app->sort()->real_sort()->is_bitvec_sort() && !ps.empty() && !fn->is_uninterpreted()) {
        uint32_t w = app->sort()->real_sort()->bitvec_width();
        BigInt mod = BigInt::pow2(w);
        BigInt a, b;
        if (name == smtlib::BVNOT && ps.size() == 1 && bv_num(ps[0], a)) return mk_bv((mod - BigInt(1)) - a, w);
        if (name == smtlib::BVNEG && ps.size() == 1 && bv_num(ps[0], a)) return mk_bv(mod - a, w);
        if (name == smtlib::BVAND && bv_num(ps[0], a)) {
            bool ok = true;
            for (size_t i = 1; i < ps.size() && ok; ++i) { ok = bv_num(ps[i], b); a = a & b; }
            if (ok) return mk_bv(a, w);
        }
        if (name == smtlib::BVOR && bv_num(ps[0], a)) {
            bool ok = true;
            for (size_t i = 1; i < ps.size() && ok; ++i) { ok = bv_num(ps[i], b); a = a | b; }
            if (ok) return mk_bv(a, w);
        }
        if (name == smtlib::BVXOR && bv_num(ps[0], a)) {
            bool ok = true;
            for (size_t i = 1; i < ps.size() && ok; ++i) { ok = bv_num(ps[i], b); a = a ^ b; }
            if (ok) return mk_bv(a, w);
        }
        if (name == smtlib::BVNAND && ps.size() == 2 && bv_num(ps[0], a) && bv_num(ps[1], b)) return mk_bv((mod - BigInt(1)) - (a & b), w);
        if (name == smtlib::BVNOR && ps.size() == 2 && bv_num(ps[0], a) && bv_num(ps[1], b)) return mk_bv((mod - BigInt(1)) - (a | b), w);
        if (name == smtlib::BVXNOR && ps.size() == 2 && bv_num(ps[0], a) && bv_num(ps[1], b)) return mk_bv((mod - BigInt(1)) - (a ^ b), w);
        if (name == smtlib::BVCOMP && ps.size() == 2 && bv_num(ps[0], a) && bv_num(ps[1], b)) return mk_bv(a == b ? BigInt(1) : BigInt(0), 1);
        if (name == smtlib::BVADD && bv_num(ps[0], a)) {
            bool ok = true;
            for (size_t i = 1; i < ps.size() && ok; ++i) { ok = bv_num(ps[i], b); a = a + b; }
            if (ok) return mk_bv(a, w);
        }
        if (name == smtlib::BVSUB && ps.size() == 2 && bv_num(ps[0], a) && bv_num(ps[1], b)) return mk_bv(a - b, w);
        if (name == smtlib::BVMUL && bv_num(ps[0], a)) {
            bool ok = true;
            for (size_t i = 1; i < ps.size() && ok; ++i) { ok = bv_num(ps[i], b); a = a * b; }
            if (ok) return mk_bv(a, w);
        }
        if (name == smtlib::BVUDIV && ps.size() == 2 && bv_num(ps[0], a) && bv_num(ps[1], b)) return mk_bv(b.is_zero() ? (mod - BigInt(1)) : BigInt::smt_div(a, b), w);
        if (name == smtlib::BVUREM && ps.size() == 2 && bv_num(ps[0], a) && bv_num(ps[1], b)) return mk_bv(b.is_zero() ? a : BigInt::smt_mod(a, b), w);
        if (name == smtlib::BVSDIV && ps.size() == 2 && w > 0 && bv_num(ps[0], a) && bv_num(ps[1], b)) {
            bool sa = a >= BigInt::pow2(w - 1), sb = b >= BigInt::pow2(w - 1);
            BigInt aa = sa ? (mod - a) : a, ab = sb ? (mod - b) : b;
            BigInt u = ab.is_zero() ? (mod - BigInt(1)) : BigInt::smt_div(aa, ab);
            return mk_bv(sa == sb ? u : (mod - u), w);
        }
        if (name == smtlib::BVSREM && ps.size() == 2 && w > 0 && bv_num(ps[0], a) && bv_num(ps[1], b)) {
            bool sa = a >= BigInt::pow2(w - 1), sb = b >= BigInt::pow2(w - 1);
            BigInt aa = sa ? (mod - a) : a, ab = sb ? (mod - b) : b;
            BigInt u = ab.is_zero() ? aa : BigInt::smt_mod(aa, ab);
            return mk_bv(sa ? (mod - u) : u, w);
        }
        if (name == smtlib::BVSMOD && ps.size() == 2 && w > 0 && bv_num(ps[0], a) && bv_num(ps[1], b)) {
            bool sa = a >= BigInt::pow2(w - 1), sb = b >= BigInt::pow2(w - 1);
            BigInt aa = sa ? (mod - a) : a, ab = sb ? (mod - b) : b;
            BigInt u = ab.is_zero() ? aa : BigInt::smt_mod(aa, ab);
            if (u.is_zero()) return mk_bv(BigInt(0), w);
            if (!sa && !sb) return mk_bv(u, w);
            if (sa && !sb) return mk_bv((mod - u) + b, w);
            if (!sa && sb) return mk_bv(u + b, w);
            return mk_bv(mod - u, w);
        }
        if (name == smtlib::BVSHL && ps.size() == 2 && bv_num(ps[0], a) && bv_num(ps[1], b)) {
            if (b >= BigInt(w)) return mk_bv(BigInt(0), w);
            return mk_bv(a * BigInt::pow2(static_cast<uint32_t>(b.to_u64())), w);
        }
        if (name == smtlib::BVLSHR && ps.size() == 2 && bv_num(ps[0], a) && bv_num(ps[1], b)) {
            if (b >= BigInt(w)) return mk_bv(BigInt(0), w);
            return mk_bv(BigInt::smt_div(a, BigInt::pow2(static_cast<uint32_t>(b.to_u64()))), w);
        }
        if (name == smtlib::BVASHR && ps.size() == 2 && w > 0 && bv_num(ps[0], a) && bv_num(ps[1], b)) {
            bool neg = a >= BigInt::pow2(w - 1);
            if (b >= BigInt(w)) return mk_bv(neg ? (mod - BigInt(1)) : BigInt(0), w);
            uint32_t sh = static_cast<uint32_t>(b.to_u64());
            if (sh == 0) return mk_bv(a, w);
            BigInt q = BigInt::smt_div(a, BigInt::pow2(sh));
            return mk_bv(neg ? (mod - BigInt::pow2(w - sh) + q) : q, w);
        }
        if (name == smtlib::CONCAT && bv_num(ps[0], a)) {
            bool ok = true;
            for (size_t i = 1; i < ps.size() && ok; ++i) {
                ok = bv_num(ps[i], b);
                a = (a * BigInt::pow2(ps[i]->sort()->real_sort()->bitvec_width())) + b;
            }
            if (ok) return mk_bv(a, w);
        }
        uint32_t idx0 = 0, idx1 = 0;
        if (name == smtlib::EXTRACT && ps.size() == 1 && parse_idx(0, idx0) && parse_idx(1, idx1) &&
            idx0 >= idx1 && bv_num(ps[0], a)) {
            return mk_bv(BigInt::smt_div(a, BigInt::pow2(idx1)), idx0 - idx1 + 1);
        }
        if (name == smtlib::ZERO_EXTEND && ps.size() == 1 && bv_num(ps[0], a)) return mk_bv(a, w);
        if (name == smtlib::SIGN_EXTEND && ps.size() == 1 && bv_num(ps[0], a)) {
            return mk_bv(to_signed(a, ps[0]->sort()->real_sort()->bitvec_width()), w);
        }
        if (name == smtlib::REPEAT && ps.size() == 1 && parse_idx(0, idx0) && bv_num(ps[0], a)) {
            uint32_t pw = ps[0]->sort()->real_sort()->bitvec_width();
            BigInt r = a;
            for (uint32_t i = 1; i < idx0; ++i) r = r * BigInt::pow2(pw) + a;
            return mk_bv(r, w);
        }
        if ((name == smtlib::ROTATE_LEFT || name == smtlib::ROTATE_RIGHT) &&
            ps.size() == 1 && w > 0 && parse_idx(0, idx0) && bv_num(ps[0], a)) {
            uint32_t k = idx0 % w;
            if (name == smtlib::ROTATE_RIGHT) k = (w - k) % w;
            return mk_bv(BigInt::smt_mod(a * BigInt::pow2(k), mod) + BigInt::smt_div(a, BigInt::pow2(w - k)), w);
        }
    }
    if ((name == smtlib::BVULT || name == smtlib::BVULE || name == smtlib::BVUGT || name == smtlib::BVUGE ||
         name == smtlib::BVSLT || name == smtlib::BVSLE || name == smtlib::BVSGT || name == smtlib::BVSGE) &&
        ps.size() == 2 && ps[0]->sort()->real_sort()->is_bitvec_sort()) {
        BigInt a, b;
        if (bv_num(ps[0], a) && bv_num(ps[1], b)) {
            uint32_t pw = ps[0]->sort()->real_sort()->bitvec_width();
            BigInt sa = to_signed(a, pw), sb = to_signed(b, pw);
            bool r = (name == smtlib::BVULT) ? (a < b) : (name == smtlib::BVULE) ? (a <= b) :
                     (name == smtlib::BVUGT) ? (a > b) : (name == smtlib::BVUGE) ? (a >= b) :
                     (name == smtlib::BVSLT) ? (sa < sb) : (name == smtlib::BVSLE) ? (sa <= sb) :
                     (name == smtlib::BVSGT) ? (sa > sb) : (sa >= sb);
            return r ? th.true_term() : th.false_term();
        }
    }
    if (name == smtlib::BVNEGO && ps.size() == 1 && ps[0]->sort()->real_sort()->is_bitvec_sort()) {
        BigInt a;
        if (bv_num(ps[0], a)) {
            uint32_t pw = ps[0]->sort()->real_sort()->bitvec_width();
            return (pw > 0 && a == BigInt::pow2(pw - 1)) ? th.true_term() : th.false_term();
        }
    }
    if ((name == smtlib::BVUADDO || name == smtlib::BVSADDO || name == smtlib::BVUSUBO ||
         name == smtlib::BVSSUBO || name == smtlib::BVUMULO || name == smtlib::BVSMULO ||
         name == smtlib::BVSDIVO) && ps.size() == 2 && ps[0]->sort()->real_sort()->is_bitvec_sort()) {
        BigInt va, vb;
        if (bv_num(ps[0], va) && bv_num(ps[1], vb)) {
            uint32_t pw = ps[0]->sort()->real_sort()->bitvec_width();
            BigInt mod = BigInt::pow2(pw);
            BigInt half = (pw > 0) ? BigInt::pow2(pw - 1) : BigInt(0);
            BigInt max_s = half - BigInt(1);
            BigInt min_s = -half;
            BigInt sa = to_signed(va, pw), sb = to_signed(vb, pw);
            bool r = false;
            if (name == smtlib::BVUADDO) r = (va + vb) >= mod;
            else if (name == smtlib::BVSADDO) { BigInt s = sa + sb; r = s > max_s || s < min_s; }
            else if (name == smtlib::BVUSUBO) r = va < vb;
            else if (name == smtlib::BVSSUBO) { BigInt s = sa - sb; r = s > max_s || s < min_s; }
            else if (name == smtlib::BVUMULO) r = (va * vb) >= mod;
            else if (name == smtlib::BVSMULO) { BigInt p = sa * sb; r = p > max_s || p < min_s; }
            else r = (pw > 0 && va == half && vb == mod - BigInt(1));
            return r ? th.true_term() : th.false_term();
        }
    }
    return nullptr;
}

Term* ModelBuilder::eval_fp_app(Theory& th, ApplicationTerm* app,
                                const std::function<Term*(Term*)>& eval_child,
                                bool default_on_unspecified,
                                const std::vector<FpPartialEntry>* fp_partials) {
    FunctionSymbol* fn = app->function();
    if (!fn->is_intern() || fn->is_uninterpreted_internal()) return nullptr;
    std::string_view name = fn->name();
    if (!fp::is_fp_operator_name(name)) return nullptr;
    auto ps = app->parameters();

    auto eval_fp_v = [&](Term* p, fp::FpValue& out) -> bool {
        Term* v = eval_child(p);
        return fp::get_fp_constant(v, out);
    };
    auto eval_rm_v = [&](Term* p, fp::RoundingMode& out) -> bool {
        Term* v = eval_child(p);
        return Theory::is_rm_const(v, &out);
    };
    auto eval_bv_v = [&](Term* p, BigInt& out) -> bool {
        Term* v = eval_child(p);
        if (!v || !v->is_constant() || !v->as_const()->is_bitvec()) return false;
        out = v->as_const()->as_bigint();
        return true;
    };
    auto eval_rat_v = [&](Term* p, Rational& out) -> bool {
        Term* v = eval_child(p);
        if (v && v->is_constant() && v->sort()->real_sort()->is_numeric_sort()) {
            out = v->as_const()->rational();
            if (out.is_rational()) return true;
        }
        return fp::eval_const_rational(p, out);
    };

    if (name == smtlib::FP && ps.size() == 3 &&
        ps[0]->sort()->real_sort()->is_bitvec_sort() &&
        ps[1]->sort()->real_sort()->is_bitvec_sort() &&
        ps[2]->sort()->real_sort()->is_bitvec_sort()) {
        BigInt s_v, e_v, m_v;
        if (eval_bv_v(ps[0], s_v) && eval_bv_v(ps[1], e_v) && eval_bv_v(ps[2], m_v)) {
            uint32_t eb = ps[1]->sort()->real_sort()->bitvec_width();
            uint32_t mw = ps[2]->sort()->real_sort()->bitvec_width();
            return fp::mk_fp_constant(th, fp::FpValue::from_components(!s_v.is_zero(), eb, e_v, mw, m_v));
        }
        return nullptr;
    }
    if ((name == smtlib::FP_ABS || name == smtlib::FP_NEG) && ps.size() == 1) {
        fp::FpValue fa(2, 2, BigInt::zero());
        if (!eval_fp_v(ps[0], fa)) return nullptr;
        return fp::mk_fp_constant(th, name == smtlib::FP_ABS ? fa.fp_abs() : fa.fp_neg());
    }
    if (ps.size() == 1 &&
        (name == smtlib::FP_IS_NORMAL || name == smtlib::FP_IS_SUBNORMAL ||
         name == smtlib::FP_IS_ZERO || name == smtlib::FP_IS_INFINITE ||
         name == smtlib::FP_IS_NAN || name == smtlib::FP_IS_NEGATIVE ||
         name == smtlib::FP_IS_POSITIVE)) {
        fp::FpValue fa(2, 2, BigInt::zero());
        if (!eval_fp_v(ps[0], fa)) return nullptr;
        bool r = false;
        if (name == smtlib::FP_IS_NORMAL) r = fa.is_normal();
        else if (name == smtlib::FP_IS_SUBNORMAL) r = fa.is_subnormal();
        else if (name == smtlib::FP_IS_ZERO) r = fa.is_zero();
        else if (name == smtlib::FP_IS_INFINITE) r = fa.is_inf();
        else if (name == smtlib::FP_IS_NAN) r = fa.is_nan();
        else if (name == smtlib::FP_IS_NEGATIVE) r = fa.is_neg();
        else r = fa.is_pos();
        return r ? th.true_term() : th.false_term();
    }
    if ((name == smtlib::FP_LEQ || name == smtlib::FP_LT || name == smtlib::FP_GEQ ||
         name == smtlib::FP_GT || name == smtlib::FP_EQ) && ps.size() >= 2) {
        std::vector<fp::FpValue> vals;
        vals.reserve(ps.size());
        for (Term* p : ps) {
            fp::FpValue fv(2, 2, BigInt::zero());
            if (!eval_fp_v(p, fv)) return nullptr;
            vals.push_back(std::move(fv));
        }
        for (size_t i = 0; i + 1 < vals.size(); ++i) {
            if (vals[i].eb() != vals[i + 1].eb() || vals[i].sb() != vals[i + 1].sb()) return nullptr;
            bool ok = false;
            if (name == smtlib::FP_LEQ) ok = vals[i].fp_leq(vals[i + 1]);
            else if (name == smtlib::FP_LT) ok = vals[i].fp_lt(vals[i + 1]);
            else if (name == smtlib::FP_GEQ) ok = vals[i].fp_geq(vals[i + 1]);
            else if (name == smtlib::FP_GT) ok = vals[i].fp_gt(vals[i + 1]);
            else ok = vals[i].fp_eq(vals[i + 1]);
            if (!ok) return th.false_term();
        }
        return th.true_term();
    }
    if ((name == smtlib::FP_MIN || name == smtlib::FP_MAX) && ps.size() == 2) {
        fp::FpValue fa(2, 2, BigInt::zero()), fb(2, 2, BigInt::zero());
        if (!eval_fp_v(ps[0], fa) || !eval_fp_v(ps[1], fb)) return nullptr;
        if (fa.eb() != fb.eb() || fa.sb() != fb.sb()) return nullptr;
        bool is_min = (name == smtlib::FP_MIN);
        if (fp::FpValue::is_min_max_unspecified(fa, fb)) {
            if (fp_partials) {
                FpPartialEntry::Op target_op = is_min ? FpPartialEntry::Op::Min : FpPartialEntry::Op::Max;
                BigInt a_bits = fa.as_ieee_bv();
                BigInt b_bits = fb.as_ieee_bv();
                for (const auto& e : *fp_partials) {
                    if (e.op == target_op && e.eb == fa.eb() && e.sb == fa.sb() &&
                        e.arg0 == a_bits && e.arg1 == b_bits) {
                        bool zbit = !e.result.is_zero();
                        return fp::mk_fp_constant(th, is_min ? (zbit ? fa : fb) : (zbit ? fb : fa));
                    }
                }
            }
            if (!default_on_unspecified) return nullptr;
        }
        return fp::mk_fp_constant(th, is_min ? fa.fp_min(fb) : fa.fp_max(fb));
    }
    if ((name == smtlib::FP_ADD || name == smtlib::FP_SUB ||
         name == smtlib::FP_MUL || name == smtlib::FP_DIV) && ps.size() == 3) {
        fp::RoundingMode rm;
        fp::FpValue fa(2, 2, BigInt::zero()), fb(2, 2, BigInt::zero());
        if (!eval_rm_v(ps[0], rm) || !eval_fp_v(ps[1], fa) || !eval_fp_v(ps[2], fb)) return nullptr;
        if (fa.eb() != fb.eb() || fa.sb() != fb.sb()) return nullptr;
        if (name == smtlib::FP_ADD) return fp::mk_fp_constant(th, fa.fp_add(rm, fb));
        if (name == smtlib::FP_SUB) return fp::mk_fp_constant(th, fa.fp_sub(rm, fb));
        if (name == smtlib::FP_MUL) return fp::mk_fp_constant(th, fa.fp_mul(rm, fb));
        return fp::mk_fp_constant(th, fa.fp_div(rm, fb));
    }
    if (name == smtlib::FP_FMA && ps.size() == 4) {
        fp::RoundingMode rm;
        fp::FpValue fa(2, 2, BigInt::zero()), fb(2, 2, BigInt::zero()), fc(2, 2, BigInt::zero());
        if (!eval_rm_v(ps[0], rm) || !eval_fp_v(ps[1], fa) ||
            !eval_fp_v(ps[2], fb) || !eval_fp_v(ps[3], fc)) return nullptr;
        if (fa.eb() != fb.eb() || fa.sb() != fb.sb() ||
            fa.eb() != fc.eb() || fa.sb() != fc.sb()) return nullptr;
        return fp::mk_fp_constant(th, fa.fp_fma(rm, fb, fc));
    }
    if ((name == smtlib::FP_SQRT || name == smtlib::FP_RTI) && ps.size() == 2) {
        fp::RoundingMode rm;
        fp::FpValue fa(2, 2, BigInt::zero());
        if (!eval_rm_v(ps[0], rm) || !eval_fp_v(ps[1], fa)) return nullptr;
        return fp::mk_fp_constant(th, name == smtlib::FP_SQRT ? fa.fp_sqrt(rm) : fa.fp_rti(rm));
    }
    if (name == smtlib::FP_REM && ps.size() == 2) {
        fp::FpValue fa(2, 2, BigInt::zero()), fb(2, 2, BigInt::zero());
        if (!eval_fp_v(ps[0], fa) || !eval_fp_v(ps[1], fb)) return nullptr;
        if (fa.eb() != fb.eb() || fa.sb() != fb.sb()) return nullptr;
        return fp::mk_fp_constant(th, fa.fp_rem(fb));
    }
    if (name == smtlib::TO_FP) {
        const Sort* ret = app->sort()->real_sort();
        if (!ret->is_fp_sort()) return nullptr;
        uint32_t eb = ret->fp_exp_width();
        uint32_t sb = ret->fp_sig_width();
        if (ps.size() == 1 && ps[0]->sort()->real_sort()->is_bitvec_sort()) {
            BigInt bv;
            if (eval_bv_v(ps[0], bv)) return fp::mk_fp_constant(th, fp::FpValue(eb, sb, bv));
            return nullptr;
        }
        if (ps.size() == 2) {
            fp::RoundingMode rm;
            if (!eval_rm_v(ps[0], rm)) return nullptr;
            const Sort* s1 = ps[1]->sort()->real_sort();
            if (s1->is_fp_sort()) {
                fp::FpValue fa(2, 2, BigInt::zero());
                if (eval_fp_v(ps[1], fa)) return fp::mk_fp_constant(th, fp::FpValue::from_fp(eb, sb, rm, fa));
                return nullptr;
            }
            if (s1->is_bitvec_sort()) {
                BigInt bv;
                if (eval_bv_v(ps[1], bv)) {
                    return fp::mk_fp_constant(th, fp::FpValue::from_sbv(eb, sb, rm, bv, s1->bitvec_width()));
                }
                return nullptr;
            }
            if (s1->is_real_sort() || s1->is_int_sort()) {
                Rational rat;
                if (eval_rat_v(ps[1], rat)) {
                    return fp::mk_fp_constant(th, fp::FpValue::from_rational(eb, sb, rm, rat));
                }
                return nullptr;
            }
        }
        return nullptr;
    }
    if (name == smtlib::TO_FP_UNSIGNED && ps.size() == 2) {
        const Sort* ret = app->sort()->real_sort();
        const Sort* s1 = ps[1]->sort()->real_sort();
        if (!ret->is_fp_sort() || !s1->is_bitvec_sort()) return nullptr;
        fp::RoundingMode rm;
        BigInt bv;
        if (!eval_rm_v(ps[0], rm) || !eval_bv_v(ps[1], bv)) return nullptr;
        return fp::mk_fp_constant(th, fp::FpValue::from_ubv(
            ret->fp_exp_width(), ret->fp_sig_width(), rm, bv, s1->bitvec_width()));
    }
    if ((name == smtlib::FP_TO_SBV || name == smtlib::FP_TO_UBV) && ps.size() == 2) {
        const Sort* ret = app->sort()->real_sort();
        if (!ret->is_bitvec_sort()) return nullptr;
        fp::RoundingMode rm;
        fp::FpValue fa(2, 2, BigInt::zero());
        if (!eval_rm_v(ps[0], rm) || !eval_fp_v(ps[1], fa)) return nullptr;
        uint32_t bv_w = ret->bitvec_width();
        bool is_signed = (name == smtlib::FP_TO_SBV);
        if (auto res = fa.to_bv(rm, bv_w, is_signed); res.has_value()) {
            return th.bitvec_const(*res, bv_w);
        }
        if (fp_partials) {
            FpPartialEntry::Op target_op = is_signed ? FpPartialEntry::Op::ToSbv : FpPartialEntry::Op::ToUbv;
            BigInt rm_bits(static_cast<uint64_t>(rm));
            BigInt fp_bits = fa.as_ieee_bv();
            for (const auto& e : *fp_partials) {
                if (e.op == target_op && e.eb == fa.eb() && e.sb == fa.sb() &&
                    e.bv_width == bv_w && e.arg0 == rm_bits && e.arg1 == fp_bits) {
                    return th.bitvec_const(e.result, bv_w);
                }
            }
        }
        return default_on_unspecified ? th.bitvec_const(BigInt::zero(), bv_w) : nullptr;
    }
    if (name == smtlib::FP_TO_REAL && ps.size() == 1) {
        fp::FpValue fa(2, 2, BigInt::zero());
        if (!eval_fp_v(ps[0], fa)) return nullptr;
        if (auto q = fa.to_rational(); q.has_value() && th.real_sort()) {
            return th.constant(*q, th.real_sort());
        }
        return (default_on_unspecified && th.real_sort())
            ? th.constant(Rational::zero(), th.real_sort())
            : nullptr;
    }
    return nullptr;
}

Term* ModelBuilder::eval_string_app(
    Theory& th, ApplicationTerm* app,
    const std::function<Term*(Term*)>& eval_child,
    const std::function<std::optional<bool>(std::string_view, Term*)>& re_match) {
    FunctionSymbol* fn = app->function();
    if (!fn->is_intern() || fn->is_uninterpreted_internal()) return nullptr;
    std::string_view name = fn->name();
    if (!strings::StringState::is_string_or_regex_op_name(name)) return nullptr;

    // Evaluate RegLan terms by recursively evaluating String-sorted subterms (e.g. str.to_re(x))
    // while keeping RegLan constructors intact.
    std::function<Term*(Term*)> eval_arg = [&](Term* t) -> Term* {
        if (!t) return nullptr;
        Sort* rs = t->sort()->real_sort();
        if (rs->is_reglan_sort()) {
            if (!t->is_application()) return eval_child(t);
            auto* ra = t->as_app();
            if (ra->function()->is_uninterpreted() ||
                !strings::StringState::is_string_or_regex_op_name(ra->function()->name())) {
                return eval_child(t);
            }
            std::vector<Term*> nps;
            nps.reserve(ra->num_params());
            bool changed = false;
            for (Term* p : ra->parameters()) {
                Term* np = eval_arg(p);
                if (!np) return nullptr;
                if (np != p) changed = true;
                nps.push_back(np);
            }
            return changed ? th.term(ra->function(), nps) : t;
        }
        return eval_child(t);
    };

    std::vector<Term*> eval_ps;
    eval_ps.reserve(app->num_params());
    for (Term* p : app->parameters()) {
        Term* ep = eval_arg(p);
        if (!ep) return nullptr;
        eval_ps.push_back(ep);
    }

    // Return evaluated RegLan term directly if this application constructs a RegLan value.
    if (app->sort()->real_sort()->is_reglan_sort()) {
        return th.term(fn, eval_ps);
    }

    Term* ground_app = th.term(fn, eval_ps);
    strings::RegexMatchFn rw_re_cb;
    if (re_match) {
        rw_re_cb = [&re_match](const strings::UString& u, Term* r) -> std::optional<bool> {
            return re_match(u.to_utf8(), r);
        };
    }
    strings::StringRewriter rw(th, std::move(rw_re_cb));
    if (Term* res = rw.eval_ground(ground_app)) {
        return res;
    }
    return nullptr;
}

Term* ModelBuilder::build_model_proof(const std::vector<Term*>& assertions) {
    Term* conj = assertions.empty() ? th_.true_term() : (assertions.size() == 1 ? assertions[0] : th_.mk_and(assertions));
    auto res = ModelProver::simplify_with_proof(th_, conj);
    return res.eq_proof;
}

std::vector<ModelBuilder::FuncInterpData> ModelBuilder::get_func_interps() {
    std::vector<FuncInterpData> out;
    for (FunctionSymbol* fn : th_.all_declared_funs_order()) {
        if (!fn->is_uninterpreted() || fn->is_defined() || fn->is_constructor() ||
            fn->is_selector() || fn->is_tester() || fn->num_params() == 0) {
            continue;
        }
        FuncInterpData d;
        d.fun = fn;
        if (auto it = fun_tables_.find(fn); it != fun_tables_.end()) {
            d.entries.reserve(it->second.size());
            for (const auto& e : it->second) {
                std::vector<Term*> nargs;
                nargs.reserve(e.args.size());
                for (Term* a : e.args) nargs.push_back(normalize_constant(th_, a));
                d.entries.push_back({std::move(nargs), normalize_constant(th_, e.ret)});
            }
        }
        Term* def = fun_defaults_.count(fn) ? fun_defaults_[fn] : get_default_value(fn->return_sort());
        d.else_val = normalize_constant(th_, def);
        out.push_back(std::move(d));
    }
    return out;
}

std::vector<std::pair<Sort*, std::vector<Term*>>> ModelBuilder::get_sort_universes() {
    std::vector<std::pair<Sort*, std::vector<Term*>>> out;
    std::unordered_map<Sort*, std::unordered_set<Term*>> seen;
    std::unordered_map<Sort*, std::vector<Term*>> vals;
    std::vector<Sort*> sorts;
    std::unordered_set<Sort*> sort_set;

    for (const auto& e : th_.declared_sorts()) {
        SortSymbol* ss = e.value;
        if (ss->is_internal() || ss->is_datatype() || ss->num_params() != 0) continue;
        Sort* s = th_.get_sort(ss, {}, {})->real_sort();
        if (sort_set.insert(s).second) sorts.push_back(s);
    }
    if (sorts.empty()) return out;

    std::unordered_set<Term*> visited;
    auto collect = [&](auto&& self, Term* t) -> void {
        if (!t || !visited.insert(t).second) return;
        Sort* rs = t->sort()->real_sort();
        if (sort_set.count(rs) && seen[rs].insert(t).second) {
            vals[rs].push_back(t);
        }
        if (t->is_application()) {
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            if (fn->is_constructor() || fn->name() == smtlib::STORE || fn->name() == smtlib::CONST_SYM) {
                for (Term* p : app->parameters()) self(self, p);
            }
        }
    };

    for (const auto& [_, cv] : class_vals_) collect(collect, cv);
    for (const auto& [_, dv] : fun_defaults_) collect(collect, dv);
    for (const auto& [_, tbl] : fun_tables_) {
        for (const auto& e : tbl) {
            for (Term* a : e.args) collect(collect, a);
            collect(collect, e.ret);
        }
    }

    for (Sort* s : sorts) {
        auto& u = vals[s];
        if (u.empty()) u.push_back(get_default_value(s));
        std::sort(u.begin(), u.end(), [](Term* a, Term* b) {
            return a->to_string() < b->to_string();
        });
        out.emplace_back(s, std::move(u));
    }
    return out;
}

} // namespace helix
