#include "chc/encoding/chc_bv_encoding.hpp"

#include "chc/chc_verifier.hpp"
#include "convert/bv_to_int.hpp"
#include "convert/smt_affine_term.hpp"
#include "logic/bigint.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <atomic>
#include <cctype>
#include <cmath>
#include <functional>
#include <unordered_set>

namespace helix::chc {

namespace {

std::atomic<uint64_t> g_bvdt_counter{0};

uint32_t bigint_bit_length(const BigInt& v) {
    BigInt x = v.is_negative() ? -v : v;
    if (x.is_zero()) return 1;
    uint32_t bits = 0;
    BigInt p(1);
    while (p <= x) {
        p = p + p;
        ++bits;
        if (bits >= 1024) break;
    }
    return bits;
}

BigInt to_signed_bigint(const BigInt& u, uint32_t w) {
    if (w == 0) return BigInt(0);
    BigInt half = BigInt::pow2(w - 1);
    BigInt mod = BigInt::pow2(w);
    BigInt r = BigInt::smt_mod(u, mod);
    return (r >= half) ? (r - mod) : r;
}

BigInt bitwise_big(const BigInt& a, const BigInt& b, uint32_t w, int mode) {
    // mode: 0 = AND, 1 = OR, 2 = XOR
    BigInt res(0);
    for (uint32_t i = 0; i < w; ++i) {
        bool ba = a.test_bit(i);
        bool bb = b.test_bit(i);
        bool r = (mode == 0) ? (ba && bb) : ((mode == 1) ? (ba || bb) : (ba != bb));
        if (r) res = res + BigInt::pow2(i);
    }
    return res;
}

std::string sanitize_ident(std::string_view sv) {
    std::string out;
    out.reserve(sv.size());
    for (char ch : sv) {
        if (std::isalnum(static_cast<unsigned char>(ch)) || ch == '_') {
            out.push_back(ch);
        } else {
            out.push_back('_');
        }
    }
    if (out.empty()) out = "dt";
    return out;
}

// =========================================================================
// Unified Sort & Datatype Lifting Context (BV, BV-Arrays, BV-ADTs)
// =========================================================================

struct LiftedDtInfo {
    Sort* orig_sort = nullptr;
    Sort* lifted_sort = nullptr;
    SortSymbol* orig_sym = nullptr;
    SortSymbol* lifted_sym = nullptr;

    struct CtorInfo {
        FunctionSymbol* orig_ctor = nullptr;
        FunctionSymbol* lifted_ctor = nullptr;
        FunctionSymbol* orig_tester = nullptr;
        FunctionSymbol* lifted_tester = nullptr;
        std::vector<FunctionSymbol*> orig_sels;
        std::vector<FunctionSymbol*> lifted_sels;
        std::vector<Sort*> orig_sel_sorts;
        std::vector<Sort*> lifted_sel_sorts;
    };
    std::vector<CtorInfo> ctors;
};

struct BvLiftContext {
    Theory& th;
    Sort* int_s = nullptr;

    // Concrete original sort -> lifted sort (exact for BV, Array, and DT sorts)
    std::unordered_map<Sort*, Sort*> orig_to_lifted_sort;
    // Shadow DT sorts (each shadow DT sort has a unique SortSymbol)
    std::vector<std::unique_ptr<LiftedDtInfo>> dt_infos;
    std::unordered_map<Sort*, LiftedDtInfo*> orig_dt_map;
    std::unordered_map<Sort*, LiftedDtInfo*> lifted_dt_map;

    // Forward lookup: (orig_dt_sort, orig_ctor/sel/tester name or FunctionSymbol) -> lifted
    std::unordered_map<FunctionSymbol*, std::pair<LiftedDtInfo*, size_t>> orig_ctor_map;
    std::unordered_map<FunctionSymbol*, std::tuple<LiftedDtInfo*, size_t, size_t>> orig_sel_map;
    std::unordered_map<FunctionSymbol*, std::pair<LiftedDtInfo*, size_t>> orig_tester_map;

    // Reverse lookup: lifted ctor/sel/tester -> (LiftedDtInfo*, ctor_idx [, sel_idx])
    std::unordered_map<FunctionSymbol*, std::pair<LiftedDtInfo*, size_t>> lifted_ctor_map;
    std::unordered_map<FunctionSymbol*, std::tuple<LiftedDtInfo*, size_t, size_t>> lifted_sel_map;
    std::unordered_map<FunctionSymbol*, std::pair<LiftedDtInfo*, size_t>> lifted_tester_map;

    explicit BvLiftContext(Theory& theory) : th(theory), int_s(theory.int_sort()) {}

    // Collect all concrete BV-containing datatype sorts reachable from `root_s`.
    void collect_bv_dt_closure(Sort* root_s, std::vector<Sort*>& out,
                               std::unordered_set<Sort*>& visited) {
        if (!root_s) return;
        Sort* rs = root_s->real_sort();
        if (!visited.insert(rs).second) return;
        if (rs->is_bitvec_sort()) return;
        if (rs->is_array_sort()) {
            collect_bv_dt_closure(rs->args()[0], out, visited);
            collect_bv_dt_closure(rs->args()[1], out, visited);
            return;
        }
        if (rs->is_datatype_sort()) {
            if (sort_has_bv_rec(rs) && !orig_dt_map.count(rs)) {
                out.push_back(rs);
            }
            for (Sort* a : rs->args()) {
                collect_bv_dt_closure(a, out, visited);
            }
            SortSymbol* dsym = rs->symbol();
            for (const auto& ctor : dsym->dt_constructors()) {
                for (Sort* ss : ctor.selector_sorts) {
                    Sort* inst = ss->map_sort(rs->args())->real_sort();
                    collect_bv_dt_closure(inst, out, visited);
                }
            }
        }
    }

    // Create shadow monomorphic datatypes for all BV-containing DT sorts in the closure of `dt_s`.
    void ensure_dt_group_lifted(Sort* dt_s) {
        Sort* rs = dt_s->real_sort();
        if (orig_dt_map.count(rs)) return;

        std::vector<Sort*> group;
        std::unordered_set<Sort*> visited;
        collect_bv_dt_closure(rs, group, visited);
        if (group.empty()) return;

        // Phase 1: declare all shadow datatype SortSymbols so mutual recursion resolves cleanly.
        std::vector<LiftedDtInfo*> created;
        created.reserve(group.size());
        for (Sort* orig_dt : group) {
            auto info = std::make_unique<LiftedDtInfo>();
            info->orig_sort = orig_dt;
            info->orig_sym = orig_dt->symbol();

            uint64_t uid = 0;
            std::string dt_name;
            do {
                uid = g_bvdt_counter.fetch_add(1, std::memory_order_relaxed);
                dt_name = "bvdt$" + sanitize_ident(orig_dt->name()) + "_" + std::to_string(uid);
            } while (th.lookup_sort_symbol(dt_name) != nullptr);

            info->lifted_sym = th.declare_datatype_symbol(dt_name, 0);
            info->lifted_sort = th.get_sort(info->lifted_sym, {}, {});

            LiftedDtInfo* raw = info.get();
            orig_to_lifted_sort[orig_dt] = raw->lifted_sort;
            orig_dt_map[orig_dt] = raw;
            lifted_dt_map[raw->lifted_sort] = raw;
            dt_infos.push_back(std::move(info));
            created.push_back(raw);
        }

        // Phase 2: lift every selector sort and register constructors for each shadow datatype.
        for (LiftedDtInfo* info : created) {
            Sort* orig_dt = info->orig_sort;
            SortSymbol* orig_sym = info->orig_sym;
            const auto& orig_ctors = orig_sym->dt_constructors();
            std::string base_tag = std::string(info->lifted_sym->name());

            std::vector<DataTypeConstructor> lifted_ctors;
            lifted_ctors.reserve(orig_ctors.size());
            info->ctors.resize(orig_ctors.size());

            for (size_t ci = 0; ci < orig_ctors.size(); ++ci) {
                const auto& oc = orig_ctors[ci];
                auto& cm = info->ctors[ci];
                cm.orig_ctor = th.instantiate_dt_constructor(orig_sym, ci, orig_dt->args());
                cm.orig_tester = th.instantiate_dt_tester(orig_sym, oc.name, orig_dt);

                DataTypeConstructor lc;
                std::string cname = base_tag + "$c" + std::to_string(ci) + "_" + sanitize_ident(oc.name);
                lc.name = th.intern_string(cname);

                cm.orig_sels.reserve(oc.selectors.size());
                cm.orig_sel_sorts.reserve(oc.selectors.size());
                cm.lifted_sel_sorts.reserve(oc.selectors.size());
                for (size_t si = 0; si < oc.selectors.size(); ++si) {
                    FunctionSymbol* osel = th.instantiate_dt_selector(orig_sym, ci, si, orig_dt->args());
                    Sort* oss = osel->return_sort()->real_sort();
                    Sort* lss = lift_sort(oss);
                    cm.orig_sels.push_back(osel);
                    cm.orig_sel_sorts.push_back(oss);
                    cm.lifted_sel_sorts.push_back(lss);

                    std::string sname = base_tag + "$s" + std::to_string(ci) + "_" + std::to_string(si) +
                                        "_" + sanitize_ident(oc.selectors[si]);
                    lc.selectors.push_back(th.intern_string(sname));
                    lc.selector_sorts.push_back(lss);
                }
                lifted_ctors.push_back(std::move(lc));
            }

            th.register_datatype_constructors(info->lifted_sym, {}, std::move(lifted_ctors));

            // Phase 3: bind forward & reverse ctor / selector / tester tables.
            const auto& reg_ctors = info->lifted_sym->dt_constructors();
            for (size_t ci = 0; ci < reg_ctors.size(); ++ci) {
                auto& cm = info->ctors[ci];
                cm.lifted_ctor = th.instantiate_dt_constructor(info->lifted_sym, ci, {});
                cm.lifted_tester = th.instantiate_dt_tester(info->lifted_sym, reg_ctors[ci].name, info->lifted_sort);

                orig_ctor_map[cm.orig_ctor] = {info, ci};
                lifted_ctor_map[cm.lifted_ctor] = {info, ci};
                orig_tester_map[cm.orig_tester] = {info, ci};
                lifted_tester_map[cm.lifted_tester] = {info, ci};

                cm.lifted_sels.reserve(reg_ctors[ci].selectors.size());
                for (size_t si = 0; si < reg_ctors[ci].selectors.size(); ++si) {
                    FunctionSymbol* lsel = th.instantiate_dt_selector(info->lifted_sym, ci, si, {});
                    cm.lifted_sels.push_back(lsel);
                    orig_sel_map[cm.orig_sels[si]] = {info, ci, si};
                    lifted_sel_map[lsel] = {info, ci, si};
                }
            }
        }
    }

    Sort* lift_sort(Sort* s) {
        if (!s) return nullptr;
        Sort* rs = s->real_sort();
        if (auto it = orig_to_lifted_sort.find(rs); it != orig_to_lifted_sort.end()) {
            return it->second;
        }
        if (rs->is_bitvec_sort()) {
            return orig_to_lifted_sort[rs] = int_s;
        }
        if (rs->is_array_sort()) {
            Sort* li = lift_sort(rs->args()[0]);
            Sort* le = lift_sort(rs->args()[1]);
            Sort* la = th.get_array_sort(li, le);
            return orig_to_lifted_sort[rs] = la;
        }
        if (rs->is_datatype_sort() && sort_has_bv_rec(rs)) {
            ensure_dt_group_lifted(rs);
            if (auto it = orig_to_lifted_sort.find(rs); it != orig_to_lifted_sort.end()) {
                return it->second;
            }
        }
        return orig_to_lifted_sort[rs] = rs;
    }

    FunctionSymbol* find_lifted_ctor(Sort* orig_dt_sort, FunctionSymbol* orig_ctor) {
        Sort* rs = orig_dt_sort->real_sort();
        ensure_dt_group_lifted(rs);
        if (auto it = orig_ctor_map.find(orig_ctor); it != orig_ctor_map.end()) {
            return it->second.first->ctors[it->second.second].lifted_ctor;
        }
        auto dit = orig_dt_map.find(rs);
        if (dit == orig_dt_map.end()) return nullptr;
        LiftedDtInfo* info = dit->second;
        const auto& octors = info->orig_sym->dt_constructors();
        for (size_t ci = 0; ci < octors.size(); ++ci) {
            if (octors[ci].name == orig_ctor->name()) {
                orig_ctor_map[orig_ctor] = {info, ci};
                return info->ctors[ci].lifted_ctor;
            }
        }
        return nullptr;
    }

    FunctionSymbol* find_lifted_sel(Sort* orig_dt_sort, FunctionSymbol* orig_sel) {
        Sort* rs = orig_dt_sort->real_sort();
        ensure_dt_group_lifted(rs);
        if (auto it = orig_sel_map.find(orig_sel); it != orig_sel_map.end()) {
            auto [info, ci, si] = it->second;
            return info->ctors[ci].lifted_sels[si];
        }
        auto dit = orig_dt_map.find(rs);
        if (dit == orig_dt_map.end()) return nullptr;
        LiftedDtInfo* info = dit->second;
        const auto& octors = info->orig_sym->dt_constructors();
        for (size_t ci = 0; ci < octors.size(); ++ci) {
            for (size_t si = 0; si < octors[ci].selectors.size(); ++si) {
                if (octors[ci].selectors[si] == orig_sel->name()) {
                    orig_sel_map[orig_sel] = {info, ci, si};
                    return info->ctors[ci].lifted_sels[si];
                }
            }
        }
        return nullptr;
    }

    FunctionSymbol* find_lifted_tester(Sort* orig_dt_sort, FunctionSymbol* orig_tester) {
        Sort* rs = orig_dt_sort->real_sort();
        ensure_dt_group_lifted(rs);
        if (auto it = orig_tester_map.find(orig_tester); it != orig_tester_map.end()) {
            return it->second.first->ctors[it->second.second].lifted_tester;
        }
        auto dit = orig_dt_map.find(rs);
        if (dit == orig_dt_map.end()) return nullptr;
        LiftedDtInfo* info = dit->second;
        std::string_view target_cname;
        if (orig_tester->indices().size() == 1) {
            target_cname = orig_tester->indices()[0];
        } else if (orig_tester->name().starts_with("is-")) {
            target_cname = orig_tester->name().substr(3);
        }
        const auto& octors = info->orig_sym->dt_constructors();
        for (size_t ci = 0; ci < octors.size(); ++ci) {
            if (octors[ci].name == target_cname) {
                orig_tester_map[orig_tester] = {info, ci};
                return info->ctors[ci].lifted_tester;
            }
        }
        return nullptr;
    }
};

// =========================================================================
// Per-clause Word-Level BV -> Int Translator
// =========================================================================

class ClauseBvEncoder {
public:
    ClauseBvEncoder(BvLiftContext& lift, uint32_t cid, std::vector<BvOpSite>& sites, bool& has_uf)
        : lift_(lift), th_(lift.th), int_s_(lift.int_s), cid_(cid), sites_(sites), has_uf_(has_uf) {}

    Sort* lift_sort(Sort* s) { return lift_.lift_sort(s); }

    Term* mk_pow2(uint32_t w) { return th_.numeral(BigInt::pow2(w), int_s_); }

    void add_range(Term* x, uint32_t w) {
        if (!x || x->is_constant()) return;
        if (!bounded_.insert(x).second) return;
        Sort* i2[2] = {int_s_, int_s_};
        axioms_.push_back(th_.term(th_.get_function(smtlib::LEQ, i2), th_.numeral(0, int_s_), x));
        axioms_.push_back(th_.term(th_.get_function(smtlib::LT, i2), x, mk_pow2(w)));
    }

    // Introduce a fresh Int variable equal to (ite cond then_t else_t) without term-level ITEs,
    // keeping generated Int formulas flat QF_LIA for clean proof-based interpolation.
    Term* mk_ite_var(Term* cond, Term* then_t, Term* else_t, std::optional<uint32_t> range_w = std::nullopt) {
        if (cond == th_.true_term()) return then_t;
        if (cond == th_.false_term()) return else_t;
        if (then_t == else_t) return then_t;
        TermVariable* v = th_.create_fresh_term_variable("bvt", int_s_);
        if (range_w.has_value()) add_range(v, *range_w);
        axioms_.push_back(th_.mk_implies(cond, th_.mk_eq(v, then_t)));
        axioms_.push_back(th_.mk_implies(th_.mk_not(cond), th_.mk_eq(v, else_t)));
        return v;
    }

    Term* to_sint(Term* u, uint32_t w) {
        if (u->is_constant()) {
            return th_.numeral(to_signed_bigint(u->as_const()->as_bigint(), w), int_s_);
        }
        Sort* i2[2] = {int_s_, int_s_};
        Term* half = mk_pow2(w - 1);
        Term* mod = mk_pow2(w);
        return mk_ite_var(
            th_.term(th_.get_function(smtlib::LT, i2), u, half),
            u,
            th_.term(th_.get_function(smtlib::MINUS, i2), u, mod));
    }

    Term* encode_signed_cmp(std::string_view cmp, Term* a, Term* b, uint32_t w) {
        Sort* i2[2] = {int_s_, int_s_};
        FunctionSymbol* lt_f = th_.get_function(smtlib::LT, i2);
        FunctionSymbol* leq_f = th_.get_function(smtlib::LEQ, i2);
        FunctionSymbol* gt_f = th_.get_function(smtlib::GT, i2);
        FunctionSymbol* geq_f = th_.get_function(smtlib::GEQ, i2);
        BigInt half_v = BigInt::pow2(w - 1);
        Term* half = th_.numeral(half_v, int_s_);

        // Fast direct QF_LIA encoding when RHS is a constant (no fresh vars, minimal branches)
        if (b->is_constant() && !a->is_constant()) {
            BigInt ku = b->as_const()->as_bigint();
            bool k_nonneg = (ku < half_v);
            if (cmp == smtlib::BVSLE) {
                return k_nonneg
                           ? th_.mk_or(th_.term(leq_f, a, b), th_.term(geq_f, a, half))
                           : th_.mk_and(th_.term(geq_f, a, half), th_.term(leq_f, a, b));
            }
            if (cmp == smtlib::BVSLT) {
                return k_nonneg
                           ? th_.mk_or(th_.term(lt_f, a, b), th_.term(geq_f, a, half))
                           : th_.mk_and(th_.term(geq_f, a, half), th_.term(lt_f, a, b));
            }
            if (cmp == smtlib::BVSGT) {
                return k_nonneg
                           ? th_.mk_and(th_.term(gt_f, a, b), th_.term(lt_f, a, half))
                           : th_.mk_or(th_.term(lt_f, a, half), th_.term(gt_f, a, b));
            }
            if (cmp == smtlib::BVSGE) {
                return k_nonneg
                           ? th_.mk_and(th_.term(geq_f, a, b), th_.term(lt_f, a, half))
                           : th_.mk_or(th_.term(lt_f, a, half), th_.term(geq_f, a, b));
            }
        }
        // Symmetric case when LHS is a constant
        if (a->is_constant() && !b->is_constant()) {
            if (cmp == smtlib::BVSLE) return encode_signed_cmp(smtlib::BVSGE, b, a, w);
            if (cmp == smtlib::BVSLT) return encode_signed_cmp(smtlib::BVSGT, b, a, w);
            if (cmp == smtlib::BVSGT) return encode_signed_cmp(smtlib::BVSLT, b, a, w);
            if (cmp == smtlib::BVSGE) return encode_signed_cmp(smtlib::BVSLE, b, a, w);
        }
        Term* sa = to_sint(a, w);
        Term* sb = to_sint(b, w);
        if (cmp == smtlib::BVSLT) return th_.term(lt_f, sa, sb);
        if (cmp == smtlib::BVSLE) return th_.term(leq_f, sa, sb);
        if (cmp == smtlib::BVSGT) return th_.term(gt_f, sa, sb);
        return th_.term(geq_f, sa, sb);
    }

    Term* linear_mod_pow2(Term* expr, uint32_t w,
                          std::optional<BigInt> lo_q = std::nullopt,
                          std::optional<BigInt> hi_q = std::nullopt) {
        if (w == 0) return th_.numeral(0, int_s_);
        if (expr->is_constant()) {
            return th_.numeral(BigInt::smt_mod(expr->as_const()->as_bigint(), BigInt::pow2(w)), int_s_);
        }
        Sort* i2[2] = {int_s_, int_s_};
        TermVariable* r = th_.create_fresh_term_variable("bmr", int_s_);
        TermVariable* q = th_.create_fresh_term_variable("bmq", int_s_);
        add_range(r, w);
        if (lo_q.has_value()) {
            axioms_.push_back(th_.term(th_.get_function(smtlib::GEQ, i2), q, th_.numeral(*lo_q, int_s_)));
        }
        if (hi_q.has_value()) {
            axioms_.push_back(th_.term(th_.get_function(smtlib::LEQ, i2), q, th_.numeral(*hi_q, int_s_)));
        }
        Term* qm = th_.term(th_.get_function(smtlib::MUL, i2), q, mk_pow2(w));
        axioms_.push_back(th_.mk_eq(expr, th_.term(th_.get_function(smtlib::PLUS, i2), qm, r)));
        return r;
    }

    // Flatten modular linear sums (bvadd, bvsub, bvneg, small-signed bvmul(const, x)) into a
    // single small-coefficient sum with tight wrap bounds, avoiding huge 2^w-1 coefficients and
    // exponential nested ITE chains on n-ary bitvector sums.
    Term* encode_bv_affine_sum(Term* root, uint32_t w) {
        BigInt mod = BigInt::pow2(w);
        BigInt cnst(0);
        std::vector<std::pair<Term*, BigInt>> raw_terms;

        auto extract_bv_const = [](const Term* t, BigInt& out) -> bool {
            if (t && t->is_constant() && t->as_const()->is_bitvec()) {
                out = t->as_const()->as_bigint();
                return true;
            }
            return false;
        };

        std::function<void(Term*, const BigInt&)> collect = [&](Term* node, const BigInt& mult) {
            if (mult.is_zero()) return;
            BigInt cv;
            if (extract_bv_const(node, cv)) {
                cnst = cnst + mult * cv;
                return;
            }
            if (node->is_application()) {
                auto* app = node->as_app();
                std::string_view fn = app->function()->name();
                auto ps = app->parameters();
                if (fn == smtlib::BVADD && ps.size() >= 2) {
                    for (Term* p : ps) collect(p, mult);
                    return;
                }
                if (fn == smtlib::BVSUB && ps.size() == 2) {
                    collect(ps[0], mult);
                    collect(ps[1], -mult);
                    return;
                }
                if (fn == smtlib::BVNEG && ps.size() == 1) {
                    collect(ps[0], -mult);
                    return;
                }
                if (fn == smtlib::BVMUL && ps.size() == 2) {
                    BigInt k;
                    Term* other = nullptr;
                    if (extract_bv_const(ps[0], k)) other = ps[1];
                    else if (extract_bv_const(ps[1], k)) other = ps[0];
                    if (other) {
                        BigInt sk = to_signed_bigint(k, w);
                        BigInt abs_sk = sk.is_negative() ? -sk : sk;
                        if (abs_sk <= BigInt(8)) {
                            collect(other, mult * sk);
                            return;
                        }
                    }
                }
            }
            Term* enc = encode_bv_to_uint(node);
            if (enc->is_constant()) {
                cnst = cnst + mult * enc->as_const()->as_bigint();
            } else {
                raw_terms.emplace_back(enc, mult);
            }
        };

        collect(root, BigInt(1));

        // Combine identical terms and normalize coefficients to signed [-2^(w-1), 2^(w-1)-1]
        std::vector<std::pair<Term*, BigInt>> terms;
        std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> pos_map;
        for (const auto& [tm, k] : raw_terms) {
            auto it = pos_map.find(tm);
            if (it == pos_map.end()) {
                pos_map[tm] = terms.size();
                terms.emplace_back(tm, k);
            } else {
                terms[it->second].second = terms[it->second].second + k;
            }
        }
        std::vector<std::pair<Term*, BigInt>> compact;
        compact.reserve(terms.size());
        for (auto& [tm, k] : terms) {
            BigInt sk = to_signed_bigint(k, w);
            if (!sk.is_zero()) compact.emplace_back(tm, sk);
        }
        BigInt sc = to_signed_bigint(cnst, w);
        // For a pure positive constant addition (all terms positive, e.g. x + 1), keep small
        // positive constants positive; `to_signed_bigint` already leaves [0, 2^(w-1)-1] positive
        // and maps [2^(w-1), 2^w-1] to small negatives like -1, -2, -3.
        if (compact.empty()) {
            return th_.numeral(BigInt::smt_mod(cnst, mod), int_s_);
        }
        if (compact.size() == 1 && compact[0].second == BigInt(1) && sc.is_zero()) {
            return compact[0].first;
        }

        // Exact min/max of S = sc + sum k_i * t_i over t_i in [0, 2^w - 1]
        BigInt vmax = mod - BigInt(1);
        BigInt smin = sc;
        BigInt smax = sc;
        for (const auto& [tm, k] : compact) {
            (void)tm;
            if (!k.is_negative()) smax = smax + k * vmax;
            else smin = smin + k * vmax;
        }
        BigInt lo_q = smin >> w;
        BigInt hi_q = smax >> w;

        Sort* i2[2] = {int_s_, int_s_};
        FunctionSymbol* plus_f = th_.get_function(smtlib::PLUS, i2);
        FunctionSymbol* minus_f = th_.get_function(smtlib::MINUS, i2);
        FunctionSymbol* mul_f = th_.get_function(smtlib::MUL, i2);
        FunctionSymbol* geq_f = th_.get_function(smtlib::GEQ, i2);

        // Build clean linear Int term for S - q * mod
        auto build_shifted_sum = [&](const BigInt& q) -> Term* {
            BigInt adj_c = sc - q * mod;
            Term* acc = nullptr;
            auto add_part = [&](Term* p) {
                acc = acc ? th_.term(plus_f, acc, p) : p;
            };
            for (const auto& [tm, k] : compact) {
                if (k == BigInt(1)) {
                    add_part(tm);
                } else if (k == BigInt(-1)) {
                    if (acc) {
                        acc = th_.term(minus_f, acc, tm);
                    } else {
                        acc = th_.term(mul_f, th_.numeral(-1, int_s_), tm);
                    }
                } else {
                    add_part(th_.term(mul_f, th_.numeral(k, int_s_), tm));
                }
            }
            if (!adj_c.is_zero() || !acc) {
                if (acc && adj_c.is_negative()) {
                    acc = th_.term(minus_f, acc, th_.numeral(-adj_c, int_s_));
                } else {
                    add_part(th_.numeral(adj_c, int_s_));
                }
            }
            return acc;
        };

        BigInt span = hi_q - lo_q;
        if (span.is_zero()) {
            Term* r = build_shifted_sum(lo_q);
            add_range(r, w);
            return r;
        }
        Term* base_sum = build_shifted_sum(BigInt(0));
        if (span == BigInt(1)) {
            BigInt cut = hi_q * mod;
            Term* cond = th_.term(geq_f, base_sum, th_.numeral(cut, int_s_));
            return mk_ite_var(cond, build_shifted_sum(hi_q), build_shifted_sum(lo_q), w);
        }
        if (span == BigInt(2)) {
            BigInt mid_q = lo_q + BigInt(1);
            BigInt cut1 = mid_q * mod;
            BigInt cut2 = hi_q * mod;
            Term* cond2 = th_.term(geq_f, base_sum, th_.numeral(cut2, int_s_));
            Term* hi_branch = mk_ite_var(cond2, build_shifted_sum(hi_q), build_shifted_sum(mid_q), w);
            Term* cond1 = th_.term(geq_f, base_sum, th_.numeral(cut1, int_s_));
            return mk_ite_var(cond1, hi_branch, build_shifted_sum(lo_q), w);
        }
        return linear_mod_pow2(base_sum, w, lo_q, hi_q);
    }

    Term* mk_uf_bv_op(std::string_view op, uint32_t w, Term* a, Term* b, Term* orig_bv) {
        // Constant fold if both args are constants
        if (a->is_constant() && b->is_constant()) {
            BigInt rv;
            if (ChcBvEncoding::eval_concrete_bv_op(
                    op, w, a->as_const()->as_bigint(), b->as_const()->as_bigint(), rv)) {
                return th_.numeral(rv, int_s_);
            }
        }
        // Exact QF_LIA lowering for common `bvand` constant masks (zero UF abstraction)
        if (op == smtlib::BVAND && (a->is_constant() || b->is_constant())) {
            Term* var_arg = b->is_constant() ? a : b;
            BigInt mask = (b->is_constant() ? b : a)->as_const()->as_bigint();
            BigInt full = BigInt::pow2(w) - BigInt(1);
            if (mask.is_zero()) return th_.numeral(0, int_s_);
            if (mask == full) return var_arg;
            for (uint32_t k = 1; k < w; ++k) {
                if (mask == BigInt::pow2(k) - BigInt(1)) {
                    return linear_mod_pow2(var_arg, k, BigInt(0), BigInt::pow2(w - k) - BigInt(1));
                }
            }
            for (uint32_t k = 1; k < w; ++k) {
                if (mask == BigInt::pow2(w) - BigInt::pow2(k)) {
                    Sort* i2_loc[2] = {int_s_, int_s_};
                    TermVariable* r = th_.create_fresh_term_variable("bamr", int_s_);
                    TermVariable* q = th_.create_fresh_term_variable("bamq", int_s_);
                    add_range(r, k);
                    Term* hi = th_.term(th_.get_function(smtlib::MUL, i2_loc), q, mk_pow2(k));
                    axioms_.push_back(th_.mk_eq(var_arg, th_.term(th_.get_function(smtlib::PLUS, i2_loc), hi, r)));
                    add_range(hi, w);
                    return hi;
                }
            }
            uint32_t mbits = bigint_bit_length(mask);
            if (mbits <= 8 && mbits <= w) {
                Sort* i2_loc[2] = {int_s_, int_s_};
                Term* lo = (mbits == w) ? var_arg : linear_mod_pow2(var_arg, mbits);
                Term* zero_t = th_.numeral(0, int_s_);
                Term* lo_sum = zero_t;
                Term* res_sum = zero_t;
                bool any_res = false;
                for (uint32_t bi = 0; bi < mbits; ++bi) {
                    TermVariable* bv = th_.create_fresh_term_variable("bmb", th_.bool_sort());
                    Term* term_b = mk_ite_var(bv, mk_pow2(bi), zero_t);
                    lo_sum = (bi == 0) ? term_b : th_.term(th_.get_function(smtlib::PLUS, i2_loc), lo_sum, term_b);
                    if (mask.test_bit(bi)) {
                        res_sum = !any_res ? term_b : th_.term(th_.get_function(smtlib::PLUS, i2_loc), res_sum, term_b);
                        any_res = true;
                    }
                }
                axioms_.push_back(th_.mk_eq(lo, lo_sum));
                return res_sum;
            }
        }
        has_uf_ = true;
        Sort* i2[2] = {int_s_, int_s_};
        std::string uname = "@chc_bv_" + std::string(op) + "_" + std::to_string(w);
        FunctionSymbol* uf = th_.get_or_create_instantiated_fun(
            uname, {}, i2, int_s_,
            FunctionSymbol::INTERNAL | FunctionSymbol::UNINTERPRETEDINTERNAL);
        Term* res = th_.term(uf, a, b);
        add_range(res, w);

        // Emit sound linear base axioms to sharpen abstraction immediately
        Term* zero = th_.numeral(0, int_s_);
        Term* one = th_.numeral(1, int_s_);
        Term* maxv = th_.numeral(BigInt::pow2(w) - BigInt(1), int_s_);
        FunctionSymbol* leq_f = th_.get_function(smtlib::LEQ, i2);
        FunctionSymbol* geq_f = th_.get_function(smtlib::GEQ, i2);

        if (op == smtlib::BVAND) {
            axioms_.push_back(th_.term(leq_f, res, a));
            axioms_.push_back(th_.term(leq_f, res, b));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(a, zero), th_.mk_eq(res, zero)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(b, zero), th_.mk_eq(res, zero)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(a, maxv), th_.mk_eq(res, b)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(b, maxv), th_.mk_eq(res, a)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(a, b), th_.mk_eq(res, a)));
            auto add_mask_axioms = [&](const BigInt& mask) {
                if (mask.is_zero()) {
                    axioms_.push_back(th_.mk_eq(res, zero));
                    return;
                }
                uint32_t tz = 0;
                while (tz < w && !mask.test_bit(tz)) ++tz;
                if (tz > 0) {
                    TermVariable* k = th_.create_fresh_term_variable("mk", int_s_);
                    axioms_.push_back(th_.mk_eq(
                        res, th_.term(th_.get_function(smtlib::MUL, i2), k, mk_pow2(tz))));
                }
            };
            if (b->is_constant()) add_mask_axioms(b->as_const()->as_bigint());
            else if (a->is_constant()) add_mask_axioms(a->as_const()->as_bigint());
        } else if (op == smtlib::BVOR) {
            axioms_.push_back(th_.term(leq_f, a, res));
            axioms_.push_back(th_.term(leq_f, b, res));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(a, zero), th_.mk_eq(res, b)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(b, zero), th_.mk_eq(res, a)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(a, b), th_.mk_eq(res, a)));
        } else if (op == smtlib::BVXOR) {
            axioms_.push_back(th_.mk_implies(th_.mk_eq(a, zero), th_.mk_eq(res, b)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(b, zero), th_.mk_eq(res, a)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(a, b), th_.mk_eq(res, zero)));
        } else if (op == smtlib::BVMUL) {
            axioms_.push_back(th_.mk_implies(th_.mk_eq(a, zero), th_.mk_eq(res, zero)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(b, zero), th_.mk_eq(res, zero)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(a, one), th_.mk_eq(res, b)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(b, one), th_.mk_eq(res, a)));
        } else if (op == smtlib::BVSHL) {
            axioms_.push_back(th_.mk_implies(th_.mk_eq(b, zero), th_.mk_eq(res, a)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(a, zero), th_.mk_eq(res, zero)));
            axioms_.push_back(th_.mk_implies(th_.term(geq_f, b, th_.numeral(static_cast<int64_t>(w), int_s_)),
                                             th_.mk_eq(res, zero)));
        } else if (op == smtlib::BVLSHR) {
            axioms_.push_back(th_.term(leq_f, res, a));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(b, zero), th_.mk_eq(res, a)));
            axioms_.push_back(th_.mk_implies(th_.term(geq_f, b, th_.numeral(static_cast<int64_t>(w), int_s_)),
                                             th_.mk_eq(res, zero)));
        } else if (op == smtlib::BVASHR) {
            axioms_.push_back(th_.mk_implies(th_.mk_eq(b, zero), th_.mk_eq(res, a)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(a, zero), th_.mk_eq(res, zero)));
        } else if (op == smtlib::BVUDIV) {
            axioms_.push_back(th_.mk_implies(th_.mk_eq(b, zero), th_.mk_eq(res, maxv)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(b, one), th_.mk_eq(res, a)));
            axioms_.push_back(th_.mk_implies(th_.term(geq_f, b, one), th_.term(leq_f, res, a)));
        } else if (op == smtlib::BVUREM) {
            axioms_.push_back(th_.mk_implies(th_.mk_eq(b, zero), th_.mk_eq(res, a)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(b, one), th_.mk_eq(res, zero)));
            axioms_.push_back(th_.term(leq_f, res, a));
        }

        sites_.push_back(BvOpSite{cid_, std::string(op), w, a, b, res, orig_bv, 0});
        return res;
    }

    Term* encode_var(TermVariable* v) {
        if (auto it = var_map_.find(v); it != var_map_.end()) return it->second;
        Sort* rs = v->sort()->real_sort();
        if (rs->is_bitvec_sort()) {
            TermVariable* iv = th_.create_fresh_term_variable("bvi", int_s_);
            var_map_[v] = iv;
            add_range(iv, rs->bitvec_width());
            return iv;
        }
        if (sort_has_bv_rec(rs)) {
            TermVariable* lv = th_.create_fresh_term_variable(
                rs->is_datatype_sort() ? "bvd" : "bva", lift_sort(rs));
            var_map_[v] = lv;
            return lv;
        }
        var_map_[v] = v;
        return v;
    }

    Term* encode_bv_to_uint(Term* t) {
        if (auto it = cache_.find(t); it != cache_.end()) return it->second;
        const uint32_t w = t->sort()->real_sort()->bitvec_width();
        Sort* i2[2] = {int_s_, int_s_};
        Term* res = nullptr;

        if (t->is_constant() && t->as_const()->is_bitvec()) {
            res = th_.numeral(t->as_const()->as_bigint(), int_s_);
        } else if (t->is_variable()) {
            res = encode_var(t->as_var());
        } else if (t->is_application()) {
            auto* app = t->as_app();
            FunctionSymbol* fs = app->function();
            std::string_view fn = fs->name();
            auto ps = app->parameters();

            if (fn == smtlib::ITE && ps.size() == 3) {
                res = mk_ite_var(encode_term(ps[0]), encode_bv_to_uint(ps[1]), encode_bv_to_uint(ps[2]), w);
            } else if ((fn == smtlib::INT_TO_BV || fn == smtlib::NAT2BV || fn == "int2bv") && ps.size() == 1) {
                res = linear_mod_pow2(encode_term(ps[0]), w);
            } else if ((fn == smtlib::BVADD && ps.size() >= 2) ||
                       (fn == smtlib::BVSUB && ps.size() == 2) ||
                       (fn == smtlib::BVNEG && ps.size() == 1)) {
                res = encode_bv_affine_sum(t, w);
            } else if (fn == smtlib::BVNOT && ps.size() == 1) {
                Term* a = encode_bv_to_uint(ps[0]);
                BigInt maxv = BigInt::pow2(w) - BigInt(1);
                if (a->is_constant()) {
                    res = th_.numeral(maxv - a->as_const()->as_bigint(), int_s_);
                } else {
                    res = th_.term(th_.get_function(smtlib::MINUS, i2), th_.numeral(maxv, int_s_), a);
                }
            } else if (fn == smtlib::BVMUL && ps.size() >= 2) {
                Term* acc = encode_bv_to_uint(ps[0]);
                for (size_t i = 1; i < ps.size(); ++i) {
                    Term* b = encode_bv_to_uint(ps[i]);
                    if (acc->is_constant() && b->is_constant()) {
                        acc = th_.numeral(BigInt::smt_mod(acc->as_const()->as_bigint() * b->as_const()->as_bigint(),
                                                          BigInt::pow2(w)), int_s_);
                    } else if (acc->is_constant() || b->is_constant()) {
                        Term* varg = acc->is_constant() ? b : acc;
                        BigInt ku = (acc->is_constant() ? acc : b)->as_const()->as_bigint();
                        BigInt sk = to_signed_bigint(ku, w);
                        BigInt mod = BigInt::pow2(w);
                        if (sk.is_zero()) {
                            acc = th_.numeral(0, int_s_);
                        } else if (sk == BigInt(1)) {
                            acc = varg;
                        } else if (sk == BigInt(-1)) {
                            Term* zero = th_.numeral(0, int_s_);
                            acc = mk_ite_var(th_.mk_eq(varg, zero), zero,
                                             th_.term(th_.get_function(smtlib::MINUS, i2), mk_pow2(w), varg), w);
                        } else {
                            BigInt vmax = mod - BigInt(1);
                            BigInt smin = sk.is_negative() ? (sk * vmax) : BigInt(0);
                            BigInt smax = sk.is_negative() ? BigInt(0) : (sk * vmax);
                            Term* prod = th_.term(th_.get_function(smtlib::MUL, i2), th_.numeral(sk, int_s_), varg);
                            acc = linear_mod_pow2(prod, w, smin >> w, smax >> w);
                        }
                    } else {
                        acc = mk_uf_bv_op(smtlib::BVMUL, w, acc, b, t);
                    }
                }
                res = acc;
            } else if (fn == smtlib::ZERO_EXTEND && ps.size() == 1) {
                res = encode_bv_to_uint(ps[0]);
            } else if (fn == smtlib::SIGN_EXTEND && ps.size() == 1) {
                uint32_t ow = ps[0]->sort()->real_sort()->bitvec_width();
                Term* a = encode_bv_to_uint(ps[0]);
                if (w == ow) {
                    res = a;
                } else if (a->is_constant()) {
                    BigInt v = a->as_const()->as_bigint();
                    if (v >= BigInt::pow2(ow - 1)) v = v + (BigInt::pow2(w) - BigInt::pow2(ow));
                    res = th_.numeral(v, int_s_);
                } else {
                    BigInt delta = BigInt::pow2(w) - BigInt::pow2(ow);
                    res = mk_ite_var(
                        th_.term(th_.get_function(smtlib::LT, i2), a, mk_pow2(ow - 1)),
                        a,
                        th_.term(th_.get_function(smtlib::PLUS, i2), a, th_.numeral(delta, int_s_)), w);
                }
            } else if (fn == smtlib::CONCAT && ps.size() >= 2) {
                // Flatten arbitrarily nested concat chains into ordered MSB-to-LSB pieces
                std::vector<Term*> pieces;
                std::function<void(Term*)> collect_concat = [&](Term* node) {
                    if (node->is_application() && node->as_app()->function()->name() == smtlib::CONCAT &&
                        node->as_app()->num_params() >= 2) {
                        for (Term* p : node->as_app()->parameters()) collect_concat(p);
                    } else {
                        pieces.push_back(node);
                    }
                };
                collect_concat(t);

                // Recognize sign-extension encoded as repeated concat of the sign bit:
                // (concat ((_ extract (ow-1) (ow-1)) X) ... ((_ extract (ow-1) (ow-1)) X) X)
                bool is_sext = false;
                if (pieces.size() >= 2) {
                    Term* base = pieces.back();
                    uint32_t ow = base->sort()->real_sort()->bitvec_width();
                    if (ow >= 1) {
                        std::string msb_s = std::to_string(ow - 1);
                        is_sext = true;
                        for (size_t pi = 0; pi + 1 < pieces.size(); ++pi) {
                            Term* p = pieces[pi];
                            if (!p->is_application() ||
                                p->as_app()->function()->name() != smtlib::EXTRACT ||
                                p->as_app()->num_params() != 1 ||
                                p->as_app()->param(0) != base ||
                                p->as_app()->function()->indices().size() != 2 ||
                                p->as_app()->function()->indices()[0] != msb_s ||
                                p->as_app()->function()->indices()[1] != msb_s) {
                                is_sext = false;
                                break;
                            }
                        }
                    }
                }
                if (is_sext) {
                    Term* base = pieces.back();
                    uint32_t ow = base->sort()->real_sort()->bitvec_width();
                    Term* a = encode_bv_to_uint(base);
                    if (w == ow) {
                        res = a;
                    } else if (a->is_constant()) {
                        BigInt v = a->as_const()->as_bigint();
                        if (v >= BigInt::pow2(ow - 1)) v = v + (BigInt::pow2(w) - BigInt::pow2(ow));
                        res = th_.numeral(v, int_s_);
                    } else {
                        BigInt delta = BigInt::pow2(w) - BigInt::pow2(ow);
                        res = mk_ite_var(
                            th_.term(th_.get_function(smtlib::LT, i2), a, mk_pow2(ow - 1)),
                            a,
                            th_.term(th_.get_function(smtlib::PLUS, i2), a, th_.numeral(delta, int_s_)), w);
                    }
                } else {
                    // Build a single flat linear combination merging identical pieces & constants
                    BigInt c_acc(0);
                    std::vector<std::pair<Term*, BigInt>> terms;
                    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> pos_map;
                    uint32_t shift = 0;
                    for (size_t pi = pieces.size(); pi-- > 0;) {
                        Term* p = pieces[pi];
                        uint32_t pw = p->sort()->real_sort()->bitvec_width();
                        Term* ep = encode_bv_to_uint(p);
                        BigInt weight = BigInt::pow2(shift);
                        if (ep->is_constant()) {
                            c_acc = c_acc + ep->as_const()->as_bigint() * weight;
                        } else {
                            auto it = pos_map.find(ep);
                            if (it == pos_map.end()) {
                                pos_map[ep] = terms.size();
                                terms.emplace_back(ep, weight);
                            } else {
                                terms[it->second].second = terms[it->second].second + weight;
                            }
                        }
                        shift += pw;
                    }
                    Term* acc = nullptr;
                    FunctionSymbol* plus_f = th_.get_function(smtlib::PLUS, i2);
                    FunctionSymbol* mul_f = th_.get_function(smtlib::MUL, i2);
                    for (const auto& [et, wt] : terms) {
                        Term* part = (wt == BigInt(1)) ? et : th_.term(mul_f, et, th_.numeral(wt, int_s_));
                        acc = acc ? th_.term(plus_f, acc, part) : part;
                    }
                    if (!c_acc.is_zero() || !acc) {
                        Term* ct = th_.numeral(c_acc, int_s_);
                        acc = acc ? th_.term(plus_f, acc, ct) : ct;
                    }
                    res = acc;
                }
            } else if (fn == smtlib::EXTRACT && ps.size() == 1 && fs->indices().size() == 2) {
                uint32_t hi = static_cast<uint32_t>(std::stoul(std::string(fs->indices()[0])));
                uint32_t lo = static_cast<uint32_t>(std::stoul(std::string(fs->indices()[1])));
                uint32_t ow = ps[0]->sort()->real_sort()->bitvec_width();
                Term* a = encode_bv_to_uint(ps[0]);
                if (lo == 0 && hi == ow - 1) {
                    res = a;
                } else if (a->is_constant()) {
                    BigInt v = a->as_const()->as_bigint();
                    BigInt out(0);
                    for (uint32_t b = lo; b <= hi; ++b) {
                        if (v.test_bit(b)) out = out + BigInt::pow2(b - lo);
                    }
                    res = th_.numeral(out, int_s_);
                } else if (lo == ow - 1 && hi == ow - 1) {
                    // Sign-bit extraction without introducing division variables
                    res = mk_ite_var(
                        th_.term(th_.get_function(smtlib::LT, i2), a, mk_pow2(ow - 1)),
                        th_.numeral(0, int_s_),
                        th_.numeral(1, int_s_), 1);
                } else {
                    uint32_t rw = hi - lo + 1;
                    TermVariable* mid = th_.create_fresh_term_variable("exm", int_s_);
                    add_range(mid, rw);
                    Term* rhs = th_.term(th_.get_function(smtlib::MUL, i2), mid, mk_pow2(lo));
                    if (lo > 0) {
                        TermVariable* lor = th_.create_fresh_term_variable("exl", int_s_);
                        add_range(lor, lo);
                        rhs = th_.term(th_.get_function(smtlib::PLUS, i2), rhs, lor);
                    }
                    if (hi + 1 < ow) {
                        TermVariable* hiq = th_.create_fresh_term_variable("exh", int_s_);
                        add_range(hiq, ow - (hi + 1));
                        rhs = th_.term(th_.get_function(smtlib::PLUS, i2),
                                       th_.term(th_.get_function(smtlib::MUL, i2), hiq, mk_pow2(hi + 1)),
                                       rhs);
                    }
                    axioms_.push_back(th_.mk_eq(a, rhs));
                    res = mid;
                }
            } else if (fn == smtlib::BVSHL && ps.size() == 2) {
                Term* a = encode_bv_to_uint(ps[0]);
                Term* b = encode_bv_to_uint(ps[1]);
                if (b->is_constant()) {
                    BigInt k = b->as_const()->as_bigint();
                    if (k >= BigInt(w)) res = th_.numeral(0, int_s_);
                    else {
                        uint32_t ku = static_cast<uint32_t>(k.to_i64());
                        res = linear_mod_pow2(th_.term(th_.get_function(smtlib::MUL, i2), a, mk_pow2(ku)),
                                              w, BigInt(0), BigInt::pow2(ku) - BigInt(1));
                    }
                } else {
                    res = mk_uf_bv_op(smtlib::BVSHL, w, a, b, t);
                }
            } else if (fn == smtlib::BVLSHR && ps.size() == 2) {
                Term* a = encode_bv_to_uint(ps[0]);
                Term* b = encode_bv_to_uint(ps[1]);
                if (b->is_constant()) {
                    BigInt k = b->as_const()->as_bigint();
                    if (k >= BigInt(w)) res = th_.numeral(0, int_s_);
                    else if (k.is_zero()) res = a;
                    else {
                        uint32_t ku = static_cast<uint32_t>(k.to_i64());
                        TermVariable* q = th_.create_fresh_term_variable("srq", int_s_);
                        TermVariable* r = th_.create_fresh_term_variable("srr", int_s_);
                        add_range(r, ku);
                        add_range(q, w - ku);
                        axioms_.push_back(th_.mk_eq(
                            a, th_.term(th_.get_function(smtlib::PLUS, i2),
                                        th_.term(th_.get_function(smtlib::MUL, i2), q, mk_pow2(ku)), r)));
                        res = q;
                    }
                } else {
                    res = mk_uf_bv_op(smtlib::BVLSHR, w, a, b, t);
                }
            } else if ((fn == smtlib::BVUDIV || fn == smtlib::BVUREM) && ps.size() == 2) {
                Term* a = encode_bv_to_uint(ps[0]);
                Term* b = encode_bv_to_uint(ps[1]);
                if (b->is_constant() && !b->as_const()->as_bigint().is_zero()) {
                    BigInt c = b->as_const()->as_bigint();
                    TermVariable* q = th_.create_fresh_term_variable("dvq", int_s_);
                    TermVariable* r = th_.create_fresh_term_variable("dvr", int_s_);
                    axioms_.push_back(th_.term(th_.get_function(smtlib::LEQ, i2), th_.numeral(0, int_s_), r));
                    axioms_.push_back(th_.term(th_.get_function(smtlib::LT, i2), r, th_.numeral(c, int_s_)));
                    axioms_.push_back(th_.term(th_.get_function(smtlib::LEQ, i2), th_.numeral(0, int_s_), q));
                    axioms_.push_back(th_.mk_eq(
                        a, th_.term(th_.get_function(smtlib::PLUS, i2),
                                    th_.term(th_.get_function(smtlib::MUL, i2), q, th_.numeral(c, int_s_)), r)));
                    res = (fn == smtlib::BVUDIV) ? static_cast<Term*>(q) : static_cast<Term*>(r);
                } else {
                    res = mk_uf_bv_op(fn, w, a, b, t);
                }
            } else if (fn == smtlib::BVASHR && ps.size() == 2) {
                Term* a = encode_bv_to_uint(ps[0]);
                Term* b = encode_bv_to_uint(ps[1]);
                if (b->is_constant()) {
                    BigInt k = b->as_const()->as_bigint();
                    Term* half = mk_pow2(w - 1);
                    Term* is_nonneg = th_.term(th_.get_function(smtlib::LT, i2), a, half);
                    if (k.is_zero()) {
                        res = a;
                    } else if (k >= BigInt(w)) {
                        res = mk_ite_var(is_nonneg, th_.numeral(0, int_s_),
                                         th_.numeral(BigInt::pow2(w) - BigInt(1), int_s_), w);
                    } else {
                        uint32_t ku = static_cast<uint32_t>(k.to_i64());
                        TermVariable* q = th_.create_fresh_term_variable("arq", int_s_);
                        TermVariable* r = th_.create_fresh_term_variable("arr", int_s_);
                        add_range(r, ku);
                        add_range(q, w - ku);
                        axioms_.push_back(th_.mk_eq(
                            a, th_.term(th_.get_function(smtlib::PLUS, i2),
                                        th_.term(th_.get_function(smtlib::MUL, i2), q, mk_pow2(ku)), r)));
                        BigInt fill = BigInt::pow2(w) - BigInt::pow2(w - ku);
                        Term* q_neg = th_.term(th_.get_function(smtlib::PLUS, i2), q, th_.numeral(fill, int_s_));
                        res = mk_ite_var(is_nonneg, q, q_neg, w);
                    }
                } else {
                    res = mk_uf_bv_op(smtlib::BVASHR, w, a, b, t);
                }
            } else if ((fn == smtlib::BVSDIV || fn == smtlib::BVSREM || fn == smtlib::BVSMOD) && ps.size() == 2) {
                Term* a = encode_bv_to_uint(ps[0]);
                Term* b = encode_bv_to_uint(ps[1]);
                if (b->is_constant()) {
                    BigInt bu = b->as_const()->as_bigint();
                    BigInt sb = to_signed_bigint(bu, w);
                    Term* mod = mk_pow2(w);
                    Term* zero = th_.numeral(0, int_s_);
                    if (sb.is_zero()) {
                        if (fn == smtlib::BVSDIV) {
                            Term* is_nonneg = th_.term(th_.get_function(smtlib::LT, i2), a, mk_pow2(w - 1));
                            res = mk_ite_var(is_nonneg,
                                             th_.numeral(BigInt::pow2(w) - BigInt(1), int_s_),
                                             th_.numeral(1, int_s_), w);
                        } else {
                            res = a;
                        }
                    } else {
                        BigInt ab = sb.is_negative() ? -sb : sb;
                        Term* sa = to_sint(a, w);
                        Term* sa_nonneg = th_.term(th_.get_function(smtlib::GEQ, i2), sa, zero);
                        Term* neg_sa = th_.term(th_.get_function(smtlib::MINUS, i2), zero, sa);
                        Term* aa = mk_ite_var(sa_nonneg, sa, neg_sa);
                        TermVariable* q = th_.create_fresh_term_variable("sdq", int_s_);
                        TermVariable* r = th_.create_fresh_term_variable("sdr", int_s_);
                        axioms_.push_back(th_.term(th_.get_function(smtlib::LEQ, i2), zero, r));
                        axioms_.push_back(th_.term(th_.get_function(smtlib::LT, i2), r, th_.numeral(ab, int_s_)));
                        axioms_.push_back(th_.term(th_.get_function(smtlib::LEQ, i2), zero, q));
                        axioms_.push_back(th_.mk_eq(
                            aa, th_.term(th_.get_function(smtlib::PLUS, i2),
                                         th_.term(th_.get_function(smtlib::MUL, i2), q, th_.numeral(ab, int_s_)), r)));
                        if (fn == smtlib::BVSDIV) {
                            Term* neg_q = th_.term(th_.get_function(smtlib::MINUS, i2), zero, q);
                            Term* same_sign = sb.is_negative() ? th_.mk_not(sa_nonneg) : sa_nonneg;
                            Term* sq = mk_ite_var(same_sign, q, neg_q);
                            // Exact for all sb != 0 including INT_MIN / -1 (sq = +2^(w-1) in [0, 2^w-1])
                            res = mk_ite_var(th_.term(th_.get_function(smtlib::GEQ, i2), sq, zero),
                                             sq, th_.term(th_.get_function(smtlib::PLUS, i2), sq, mod), w);
                        } else if (fn == smtlib::BVSREM) {
                            Term* neg_r = th_.term(th_.get_function(smtlib::MINUS, i2), zero, r);
                            Term* sr = mk_ite_var(sa_nonneg, r, neg_r);
                            res = mk_ite_var(th_.term(th_.get_function(smtlib::GEQ, i2), sr, zero),
                                             sr, th_.term(th_.get_function(smtlib::PLUS, i2), sr, mod), w);
                        } else {
                            Term* r_zero = th_.mk_eq(r, zero);
                            Term* ab_t = th_.numeral(ab, int_s_);
                            Term* non_zero_sm = nullptr;
                            if (!sb.is_negative()) {
                                non_zero_sm = mk_ite_var(sa_nonneg, r,
                                                         th_.term(th_.get_function(smtlib::MINUS, i2), ab_t, r));
                            } else {
                                non_zero_sm = mk_ite_var(sa_nonneg,
                                                         th_.term(th_.get_function(smtlib::MINUS, i2), r, ab_t),
                                                         th_.term(th_.get_function(smtlib::MINUS, i2), zero, r));
                            }
                            Term* sm = mk_ite_var(r_zero, zero, non_zero_sm);
                            res = mk_ite_var(th_.term(th_.get_function(smtlib::GEQ, i2), sm, zero),
                                             sm, th_.term(th_.get_function(smtlib::PLUS, i2), sm, mod), w);
                        }
                    }
                } else {
                    res = mk_uf_bv_op(fn, w, a, b, t);
                }
            } else if ((fn == smtlib::ROTATE_LEFT || fn == smtlib::ROTATE_RIGHT) &&
                       ps.size() == 1 && fs->indices().size() == 1) {
                uint32_t k = static_cast<uint32_t>(std::stoul(std::string(fs->indices()[0])));
                uint32_t rl = (w > 0) ? (k % w) : 0;
                if (fn == smtlib::ROTATE_RIGHT && rl > 0) rl = w - rl;
                Term* a = encode_bv_to_uint(ps[0]);
                if (rl == 0) {
                    res = a;
                } else {
                    uint32_t lo_w = w - rl;
                    TermVariable* hi = th_.create_fresh_term_variable("rth", int_s_);
                    TermVariable* lo = th_.create_fresh_term_variable("rtl", int_s_);
                    add_range(hi, rl);
                    add_range(lo, lo_w);
                    axioms_.push_back(th_.mk_eq(
                        a, th_.term(th_.get_function(smtlib::PLUS, i2),
                                    th_.term(th_.get_function(smtlib::MUL, i2), hi, mk_pow2(lo_w)), lo)));
                    res = th_.term(th_.get_function(smtlib::PLUS, i2),
                                   th_.term(th_.get_function(smtlib::MUL, i2), lo, mk_pow2(rl)), hi);
                    add_range(res, w);
                }
            } else if (fn == smtlib::REPEAT && ps.size() == 1 && fs->indices().size() == 1) {
                uint32_t rep = static_cast<uint32_t>(std::stoul(std::string(fs->indices()[0])));
                uint32_t ow = ps[0]->sort()->real_sort()->bitvec_width();
                Term* a = encode_bv_to_uint(ps[0]);
                if (rep <= 1) {
                    res = a;
                } else {
                    BigInt mult(0);
                    for (uint32_t ri = 0; ri < rep; ++ri) mult = mult + BigInt::pow2(ri * ow);
                    res = th_.term(th_.get_function(smtlib::MUL, i2), a, th_.numeral(mult, int_s_));
                    add_range(res, w);
                }
            } else if (fn == smtlib::BVAND || fn == smtlib::BVOR || fn == smtlib::BVXOR) {
                Term* acc = encode_bv_to_uint(ps[0]);
                for (size_t i = 1; i < ps.size(); ++i) {
                    acc = mk_uf_bv_op(fn, w, acc, encode_bv_to_uint(ps[i]), t);
                }
                res = acc;
            } else if (fn == smtlib::BVNAND && ps.size() == 2) {
                Term* a = mk_uf_bv_op(smtlib::BVAND, w, encode_bv_to_uint(ps[0]), encode_bv_to_uint(ps[1]), t);
                res = th_.term(th_.get_function(smtlib::MINUS, i2),
                               th_.numeral(BigInt::pow2(w) - BigInt(1), int_s_), a);
            } else if (fn == smtlib::BVNOR && ps.size() == 2) {
                Term* a = mk_uf_bv_op(smtlib::BVOR, w, encode_bv_to_uint(ps[0]), encode_bv_to_uint(ps[1]), t);
                res = th_.term(th_.get_function(smtlib::MINUS, i2),
                               th_.numeral(BigInt::pow2(w) - BigInt(1), int_s_), a);
            } else if (fn == smtlib::BVXNOR && ps.size() == 2) {
                Term* a = mk_uf_bv_op(smtlib::BVXOR, w, encode_bv_to_uint(ps[0]), encode_bv_to_uint(ps[1]), t);
                res = th_.term(th_.get_function(smtlib::MINUS, i2),
                               th_.numeral(BigInt::pow2(w) - BigInt(1), int_s_), a);
            } else if (fn == smtlib::BVCOMP && ps.size() == 2) {
                res = mk_ite_var(th_.mk_eq(encode_bv_to_uint(ps[0]), encode_bv_to_uint(ps[1])),
                                 th_.numeral(1, int_s_), th_.numeral(0, int_s_), 1);
            } else if (fn == smtlib::SELECT && ps.size() == 2) {
                Term* la = encode_term(ps[0]);
                Term* li = encode_term(ps[1]);
                res = th_.term(th_.get_select_fun(la->sort()), la, li);
                add_range(res, w);
            } else if (fs->is_selector() && ps.size() == 1 && sort_has_bv_rec(ps[0]->sort())) {
                FunctionSymbol* lsel = lift_.find_lifted_sel(ps[0]->sort(), fs);
                if (lsel) {
                    res = th_.term(lsel, encode_term(ps[0]));
                    add_range(res, w);
                }
            } else {
                // Fallback: uninterpreted function / unknown BV op -> fresh lifted UF
                std::vector<Sort*> lps;
                std::vector<Term*> largs;
                for (Term* p : ps) {
                    lps.push_back(lift_sort(p->sort()));
                    largs.push_back(encode_term(p));
                }
                FunctionSymbol* lf = th_.get_or_create_instantiated_fun(
                    "@chc_bvu_" + std::string(fn) + "_" + std::to_string(w), {}, lps, int_s_,
                    FunctionSymbol::INTERNAL | FunctionSymbol::UNINTERPRETEDINTERNAL);
                res = th_.term(lf, largs);
                add_range(res, w);
                if (!fs->is_uninterpreted()) has_uf_ = true;
            }
        }
        if (!res) {
            TermVariable* fv = th_.create_fresh_term_variable("bvf", int_s_);
            add_range(fv, w);
            res = fv;
            has_uf_ = true;
        }
        cache_[t] = res;
        return res;
    }

    Term* encode_term(Term* t) {
        if (!t) return nullptr;
        if (t->sort()->real_sort()->is_bitvec_sort()) return encode_bv_to_uint(t);
        if (auto it = cache_.find(t); it != cache_.end()) return it->second;

        Sort* i2[2] = {int_s_, int_s_};
        Term* res = t;

        if (t->is_variable()) {
            res = encode_var(t->as_var());
        } else if (t->is_application()) {
            auto* app = t->as_app();
            FunctionSymbol* fs = app->function();
            std::string_view fn = fs->name();
            auto ps = app->parameters();

            if ((fn == smtlib::BV2NAT || fn == smtlib::UBV_TO_INT) && ps.size() == 1) {
                res = encode_bv_to_uint(ps[0]);
            } else if ((fn == smtlib::SBV_TO_INT || fn == "bv2int") && ps.size() == 1) {
                res = to_sint(encode_bv_to_uint(ps[0]), ps[0]->sort()->real_sort()->bitvec_width());
            } else if (fn == smtlib::BVULT && ps.size() == 2) {
                res = th_.term(th_.get_function(smtlib::LT, i2), encode_bv_to_uint(ps[0]), encode_bv_to_uint(ps[1]));
            } else if (fn == smtlib::BVULE && ps.size() == 2) {
                res = th_.term(th_.get_function(smtlib::LEQ, i2), encode_bv_to_uint(ps[0]), encode_bv_to_uint(ps[1]));
            } else if (fn == smtlib::BVUGT && ps.size() == 2) {
                res = th_.term(th_.get_function(smtlib::GT, i2), encode_bv_to_uint(ps[0]), encode_bv_to_uint(ps[1]));
            } else if (fn == smtlib::BVUGE && ps.size() == 2) {
                res = th_.term(th_.get_function(smtlib::GEQ, i2), encode_bv_to_uint(ps[0]), encode_bv_to_uint(ps[1]));
            } else if (fn == smtlib::BVSLT && ps.size() == 2) {
                uint32_t w = ps[0]->sort()->real_sort()->bitvec_width();
                res = encode_signed_cmp(smtlib::BVSLT, encode_bv_to_uint(ps[0]), encode_bv_to_uint(ps[1]), w);
            } else if (fn == smtlib::BVSLE && ps.size() == 2) {
                uint32_t w = ps[0]->sort()->real_sort()->bitvec_width();
                res = encode_signed_cmp(smtlib::BVSLE, encode_bv_to_uint(ps[0]), encode_bv_to_uint(ps[1]), w);
            } else if (fn == smtlib::BVSGT && ps.size() == 2) {
                uint32_t w = ps[0]->sort()->real_sort()->bitvec_width();
                res = encode_signed_cmp(smtlib::BVSGT, encode_bv_to_uint(ps[0]), encode_bv_to_uint(ps[1]), w);
            } else if (fn == smtlib::BVSGE && ps.size() == 2) {
                uint32_t w = ps[0]->sort()->real_sort()->bitvec_width();
                res = encode_signed_cmp(smtlib::BVSGE, encode_bv_to_uint(ps[0]), encode_bv_to_uint(ps[1]), w);
            } else if (fs->is_constructor() && sort_has_bv_rec(t->sort())) {
                FunctionSymbol* lctor = lift_.find_lifted_ctor(t->sort(), fs);
                std::vector<Term*> largs;
                largs.reserve(ps.size());
                for (Term* p : ps) largs.push_back(encode_term(p));
                res = lctor ? static_cast<Term*>(th_.term(lctor, largs)) : t;
            } else if (fs->is_selector() && ps.size() == 1 && sort_has_bv_rec(ps[0]->sort())) {
                FunctionSymbol* lsel = lift_.find_lifted_sel(ps[0]->sort(), fs);
                res = lsel ? static_cast<Term*>(th_.term(lsel, encode_term(ps[0]))) : t;
            } else if (fs->is_tester() && ps.size() == 1 && sort_has_bv_rec(ps[0]->sort())) {
                FunctionSymbol* ltst = lift_.find_lifted_tester(ps[0]->sort(), fs);
                res = ltst ? static_cast<Term*>(th_.term(ltst, encode_term(ps[0]))) : t;
            } else if (fn == "_size" && ps.size() == 1 && sort_has_bv_rec(ps[0]->sort())) {
                Term* ld = encode_term(ps[0]);
                Term* a1[1] = {ld};
                res = th_.term("_size", a1);
            } else if (fn == smtlib::EQUALS && ps.size() >= 2 && sort_has_bv_rec(ps[0]->sort())) {
                if (ps.size() == 2) {
                    res = th_.mk_eq(encode_term(ps[0]), encode_term(ps[1]));
                } else {
                    std::vector<Term*> eqs;
                    eqs.reserve(ps.size() - 1);
                    Term* prev = encode_term(ps[0]);
                    for (size_t i = 1; i < ps.size(); ++i) {
                        Term* cur_e = encode_term(ps[i]);
                        eqs.push_back(th_.mk_eq(prev, cur_e));
                        prev = cur_e;
                    }
                    res = mk_conj(th_, eqs);
                }
            } else if (fn == smtlib::DISTINCT && ps.size() >= 2 && sort_has_bv_rec(ps[0]->sort())) {
                std::vector<Term*> args;
                args.reserve(ps.size());
                for (Term* p : ps) args.push_back(encode_term(p));
                res = th_.mk_distinct(args);
            } else if (fn == smtlib::STORE && ps.size() == 3 && sort_has_bv_rec(t->sort())) {
                Term* la = encode_term(ps[0]);
                res = th_.term(th_.get_store_fun(la->sort()), la, encode_term(ps[1]), encode_term(ps[2]));
            } else if (fn == smtlib::SELECT && ps.size() == 2 && sort_has_bv_rec(ps[0]->sort())) {
                Term* la = encode_term(ps[0]);
                res = th_.term(th_.get_select_fun(la->sort()), la, encode_term(ps[1]));
            } else if (fn == smtlib::CONST_SYM && ps.size() == 1 && sort_has_bv_rec(t->sort())) {
                Sort* ls = lift_sort(t->sort());
                res = th_.term(th_.get_const_array_fun(ls), encode_term(ps[0]));
            } else if (fn == smtlib::ITE && ps.size() == 3) {
                res = th_.mk_ite(encode_term(ps[0]), encode_term(ps[1]), encode_term(ps[2]));
            } else {
                bool changed = false;
                std::vector<Term*> args;
                args.reserve(ps.size());
                for (Term* p : ps) {
                    Term* np = encode_term(p);
                    if (np != p) changed = true;
                    args.push_back(np);
                }
                if (changed) {
                    if (fs->is_uninterpreted()) {
                        std::vector<Sort*> lps;
                        for (Term* a : args) lps.push_back(a->sort());
                        FunctionSymbol* lf = th_.get_or_create_instantiated_fun(
                            "@chc_bvf_" + std::string(fn), {}, lps, lift_sort(t->sort()),
                            FunctionSymbol::INTERNAL | FunctionSymbol::UNINTERPRETEDINTERNAL);
                        res = th_.term(lf, args);
                    } else {
                        res = th_.term(fs, args);
                    }
                }
            }
        }
        cache_[t] = res;
        return res;
    }

    const std::vector<Term*>& axioms() const noexcept { return axioms_; }

private:
    BvLiftContext& lift_;
    Theory& th_;
    Sort* int_s_;
    uint32_t cid_;
    std::vector<BvOpSite>& sites_;
    bool& has_uf_;
    std::vector<Term*> axioms_;
    std::unordered_map<TermVariable*, Term*> var_map_;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> cache_;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> bounded_;
};

// =========================================================================
// Unified Pure-BV / BV-Array / BV-DT Formula Back-Translator
// =========================================================================

class IntToBvBackTranslator {
public:
    IntToBvBackTranslator(
        Theory& th,
        const BvLiftContext* lift,
        const std::unordered_map<TermVariable*, std::pair<TermVariable*, uint32_t>>& bv_vars,
        const std::unordered_map<TermVariable*, std::pair<TermVariable*, Sort*>>& lifted_vars)
        : th_(th), lift_(lift), bv_vars_(bv_vars), lifted_vars_(lifted_vars) {}

    Term* translate_formula(Term* root) {
        if (!root) return nullptr;
        Term* simplified = simplify_chc_term(th_, root);
        Term* translated = translate_node(simplified);
        return simplify_chc_term(th_, translated);
    }

private:
    static bool extract_int_const(const Term* t, BigInt& out) {
        if (!t) return false;
        if (t->is_constant()) {
            const auto* c = t->as_const();
            if (c->is_numeral()) {
                out = c->as_bigint();
                return true;
            }
            if (c->const_kind() == ConstantKind::RationalVal && c->rational().is_integral()) {
                out = c->rational().numerator();
                return true;
            }
        }
        if (t->is_application() && t->as_app()->function()->name() == smtlib::MINUS &&
            t->as_app()->num_params() == 1 && extract_int_const(t->as_app()->param(0), out)) {
            out = -out;
            return true;
        }
        return false;
    }

    Term* resize_bv(Term* bv_term, uint32_t target_w) {
        uint32_t cur_w = bv_term->sort()->real_sort()->bitvec_width();
        if (cur_w == target_w) return bv_term;
        if (cur_w < target_w) {
            std::string ks = std::to_string(target_w - cur_w);
            std::string_view idx[1] = {ks};
            Term* a[1] = {bv_term};
            return th_.term(smtlib::ZERO_EXTEND, idx, nullptr, a);
        }
        std::string hi = std::to_string(target_w - 1);
        std::string_view idxs[2] = {hi, "0"};
        Term* a[1] = {bv_term};
        return th_.term(smtlib::EXTRACT, idxs, nullptr, a);
    }

    // Infer the original BV-containing sort of a lifted Int / Array / DT term, or nullptr if plain.
    Sort* infer_orig_sort(Term* t) const {
        if (!t) return nullptr;
        if (t->is_variable()) {
            TermVariable* v = t->as_var();
            if (auto it = bv_vars_.find(v); it != bv_vars_.end()) {
                return th_.get_bitvec_sort(it->second.second);
            }
            if (auto it = lifted_vars_.find(v); it != lifted_vars_.end()) {
                return it->second.second->real_sort();
            }
            return nullptr;
        }
        if (t->is_application()) {
            auto* app = t->as_app();
            FunctionSymbol* fs = app->function();
            std::string_view fn = fs->name();
            auto ps = app->parameters();
            if (lift_) {
                if (auto it = lift_->lifted_ctor_map.find(fs); it != lift_->lifted_ctor_map.end()) {
                    return it->second.first->orig_sort;
                }
                if (auto it = lift_->lifted_sel_map.find(fs); it != lift_->lifted_sel_map.end()) {
                    auto [info, ci, si] = it->second;
                    return info->ctors[ci].orig_sel_sorts[si]->real_sort();
                }
                if (auto it = lift_->lifted_dt_map.find(t->sort()->real_sort());
                    it != lift_->lifted_dt_map.end()) {
                    return it->second->orig_sort;
                }
            }
            if (fn == smtlib::SELECT && ps.size() == 2) {
                Sort* as = infer_orig_sort(ps[0]);
                if (as && as->is_array_sort()) {
                    return as->args()[1]->real_sort();
                }
            }
            if (fn == smtlib::STORE && ps.size() == 3) {
                return infer_orig_sort(ps[0]);
            }
            if (fn == smtlib::ITE && ps.size() == 3) {
                Sort* s1 = infer_orig_sort(ps[1]);
                return s1 ? s1 : infer_orig_sort(ps[2]);
            }
        }
        return nullptr;
    }

    // Check whether an Int term is a pure BV-origin leaf (lifted BV var, BV-valued select,
    // BV-valued DT selector, or ITE of BV-origin terms of matching BV width).
    bool is_bv_origin_int_leaf(Term* t, uint32_t& out_w) const {
        if (!t || !t->sort()->real_sort()->is_int_sort()) return false;
        Sort* os = infer_orig_sort(t);
        if (os && os->is_bitvec_sort()) {
            out_w = os->bitvec_width();
            return true;
        }
        return false;
    }

    // Translate a lifted term `t` to a term of the exact original sort `target_orig_sort`.
    // Sets `out_of_range = true` if a literal Int constant fell outside `[0, 2^w - 1]` for a BV slot.
    Term* translate_to_sort(Term* t, Sort* target_orig_sort, bool& out_of_range) {
        if (!t || !target_orig_sort) return t;
        Sort* ts = target_orig_sort->real_sort();

        // 1. Target is BitVec(w)
        if (ts->is_bitvec_sort()) {
            const uint32_t w = ts->bitvec_width();
            BigInt cv;
            if (extract_int_const(t, cv)) {
                BigInt mod = BigInt::pow2(w);
                if (cv.is_negative() || cv >= mod) out_of_range = true;
                return th_.bitvec_const(BigInt::smt_mod(cv, mod), w);
            }
            if (t->is_variable()) {
                if (auto it = bv_vars_.find(t->as_var()); it != bv_vars_.end()) {
                    return resize_bv(it->second.first, w);
                }
            }
            if (t->is_application()) {
                auto* app = t->as_app();
                FunctionSymbol* fs = app->function();
                std::string_view fn = fs->name();
                auto ps = app->parameters();

                if (fn == smtlib::ITE && ps.size() == 3) {
                    Term* c = translate_node(ps[0]);
                    bool oor1 = false, oor2 = false;
                    Term* tb = translate_to_sort(ps[1], ts, oor1);
                    Term* eb = translate_to_sort(ps[2], ts, oor2);
                    if (oor1 || oor2) out_of_range = true;
                    return th_.mk_ite(c, tb, eb);
                }
                if (fn == smtlib::SELECT && ps.size() == 2) {
                    Sort* as = infer_orig_sort(ps[0]);
                    if (as && as->is_array_sort() && as->args()[1]->real_sort()->is_bitvec_sort()) {
                        Term* oa = translate_to_sort(ps[0], as, out_of_range);
                        Term* oi = translate_to_sort(ps[1], as->args()[0]->real_sort(), out_of_range);
                        Term* sel = th_.term(th_.get_select_fun(as), oa, oi);
                        return resize_bv(sel, w);
                    }
                }
                if (lift_) {
                    if (auto it = lift_->lifted_sel_map.find(fs); it != lift_->lifted_sel_map.end()) {
                        auto [info, ci, si] = it->second;
                        if (info->ctors[ci].orig_sel_sorts[si]->real_sort()->is_bitvec_sort()) {
                            Term* od = translate_to_sort(ps[0], info->orig_sort, out_of_range);
                            Term* sel = th_.term(info->ctors[ci].orig_sels[si], od);
                            return resize_bv(sel, w);
                        }
                    }
                }
                // Pure affine Int combination of BV-origin leaves -> modular BV ring homomorphism
                if (fn == smtlib::PLUS || fn == smtlib::MINUS || fn == smtlib::MUL) {
                    if (Term* bv_aff = try_translate_affine_to_bv(t, w)) {
                        return bv_aff;
                    }
                }
            }
            // Mixed Int/BV fallback: ((_ int_to_bv w) translated_int_expr)
            Term* it = translate_node(t);
            std::string ws = std::to_string(w);
            std::string_view idx[1] = {ws};
            Term* a[1] = {it};
            return th_.term(smtlib::INT_TO_BV, idx, nullptr, a);
        }

        // 2. Target is Array(K, V)
        if (ts->is_array_sort() && sort_has_bv_rec(ts)) {
            if (t->is_variable()) {
                if (auto it = lifted_vars_.find(t->as_var()); it != lifted_vars_.end()) {
                    return it->second.first;
                }
            }
            if (t->is_application()) {
                auto* app = t->as_app();
                FunctionSymbol* fs = app->function();
                std::string_view fn = fs->name();
                auto ps = app->parameters();

                if (fn == smtlib::STORE && ps.size() == 3) {
                    Term* oa = translate_to_sort(ps[0], ts, out_of_range);
                    Term* oi = translate_to_sort(ps[1], ts->args()[0]->real_sort(), out_of_range);
                    Term* ov = translate_to_sort(ps[2], ts->args()[1]->real_sort(), out_of_range);
                    return th_.term(th_.get_store_fun(ts), oa, oi, ov);
                }
                if (fn == smtlib::CONST_SYM && ps.size() == 1) {
                    Term* ov = translate_to_sort(ps[0], ts->args()[1]->real_sort(), out_of_range);
                    return th_.term(th_.get_const_array_fun(ts), ov);
                }
                if (fn == smtlib::SELECT && ps.size() == 2) {
                    Sort* outer_as = infer_orig_sort(ps[0]);
                    if (outer_as && outer_as->is_array_sort()) {
                        Term* oa = translate_to_sort(ps[0], outer_as, out_of_range);
                        Term* oi = translate_to_sort(ps[1], outer_as->args()[0]->real_sort(), out_of_range);
                        return th_.term(th_.get_select_fun(outer_as), oa, oi);
                    }
                }
                if (fn == smtlib::ITE && ps.size() == 3) {
                    Term* c = translate_node(ps[0]);
                    Term* tb = translate_to_sort(ps[1], ts, out_of_range);
                    Term* eb = translate_to_sort(ps[2], ts, out_of_range);
                    return th_.mk_ite(c, tb, eb);
                }
                if (lift_) {
                    if (auto it = lift_->lifted_sel_map.find(fs); it != lift_->lifted_sel_map.end()) {
                        auto [info, ci, si] = it->second;
                        Term* od = translate_to_sort(ps[0], info->orig_sort, out_of_range);
                        return th_.term(info->ctors[ci].orig_sels[si], od);
                    }
                }
            }
            return translate_node(t);
        }

        // 3. Target is BV-containing Datatype D
        if (ts->is_datatype_sort() && sort_has_bv_rec(ts)) {
            if (t->is_variable()) {
                if (auto it = lifted_vars_.find(t->as_var()); it != lifted_vars_.end()) {
                    return it->second.first;
                }
            }
            if (t->is_application()) {
                auto* app = t->as_app();
                FunctionSymbol* fs = app->function();
                std::string_view fn = fs->name();
                auto ps = app->parameters();

                if (lift_) {
                    if (auto it = lift_->lifted_ctor_map.find(fs); it != lift_->lifted_ctor_map.end()) {
                        auto [info, ci] = it->second;
                        const auto& cm = info->ctors[ci];
                        std::vector<Term*> oargs;
                        oargs.reserve(ps.size());
                        for (size_t si = 0; si < ps.size() && si < cm.orig_sel_sorts.size(); ++si) {
                            oargs.push_back(translate_to_sort(ps[si], cm.orig_sel_sorts[si], out_of_range));
                        }
                        return th_.term(cm.orig_ctor, oargs);
                    }
                    if (auto it = lift_->lifted_sel_map.find(fs); it != lift_->lifted_sel_map.end()) {
                        auto [info, ci, si] = it->second;
                        Term* od = translate_to_sort(ps[0], info->orig_sort, out_of_range);
                        return th_.term(info->ctors[ci].orig_sels[si], od);
                    }
                }
                if (fn == smtlib::SELECT && ps.size() == 2) {
                    Sort* outer_as = infer_orig_sort(ps[0]);
                    if (outer_as && outer_as->is_array_sort()) {
                        Term* oa = translate_to_sort(ps[0], outer_as, out_of_range);
                        Term* oi = translate_to_sort(ps[1], outer_as->args()[0]->real_sort(), out_of_range);
                        return th_.term(th_.get_select_fun(outer_as), oa, oi);
                    }
                }
                if (fn == smtlib::ITE && ps.size() == 3) {
                    Term* c = translate_node(ps[0]);
                    Term* tb = translate_to_sort(ps[1], ts, out_of_range);
                    Term* eb = translate_to_sort(ps[2], ts, out_of_range);
                    return th_.mk_ite(c, tb, eb);
                }
            }
            return translate_node(t);
        }

        // 4. Plain non-BV target sort (Int, Bool, Real, plain DT, plain Array)
        return translate_node(t);
    }

    // Check if an Int subtree contains ONLY affine ops (+, -, * by const), constants, and BV-origin leaves.
    bool is_pure_bv_affine(Term* root) const {
        std::vector<Term*> stk{root};
        while (!stk.empty()) {
            Term* t = stk.back();
            stk.pop_back();
            if (!t) continue;
            BigInt cv;
            if (extract_int_const(t, cv)) continue;
            uint32_t lw = 0;
            if (is_bv_origin_int_leaf(t, lw)) continue;
            if (t->is_application()) {
                std::string_view fn = t->as_app()->function()->name();
                if (fn == smtlib::PLUS || fn == smtlib::MINUS || fn == smtlib::MUL) {
                    for (Term* p : t->as_app()->parameters()) stk.push_back(p);
                    continue;
                }
            }
            return false;
        }
        return true;
    }

    // Translate an Int affine term over BV-origin leaves modulo 2^w into pure QF_BV.
    Term* try_translate_affine_to_bv(Term* expr, uint32_t w) {
        if (!is_pure_bv_affine(expr)) return nullptr;
        SMTAffineTerm aff = SMTAffineTerm::from_term(expr);
        if (!aff.constant().is_integral()) return nullptr;
        BigInt mod = BigInt::pow2(w);
        std::vector<Term*> parts;
        for (const auto& entry : aff.summands()) {
            Term* st = entry.key;
            const Rational& coeff = entry.value;
            if (!st || !coeff.is_integral()) return nullptr;
            uint32_t lw = 0;
            if (!is_bv_origin_int_leaf(st, lw)) return nullptr;
            BigInt k = BigInt::smt_mod(coeff.numerator(), mod);
            if (k.is_zero()) continue;
            bool dummy_oor = false;
            Term* bv_leaf = translate_to_sort(st, th_.get_bitvec_sort(lw), dummy_oor);
            Term* resized = resize_bv(bv_leaf, w);
            if (k == BigInt(1)) {
                parts.push_back(resized);
            } else {
                Term* ma[2] = {th_.bitvec_const(k, w), resized};
                parts.push_back(th_.term(smtlib::BVMUL, ma));
            }
        }
        BigInt c = BigInt::smt_mod(aff.constant().numerator(), mod);
        if (!c.is_zero() || parts.empty()) {
            parts.push_back(th_.bitvec_const(c, w));
        }
        Term* acc = parts[0];
        for (size_t i = 1; i < parts.size(); ++i) {
            Term* aa[2] = {acc, parts[i]};
            acc = th_.term(smtlib::BVADD, aa);
        }
        return acc;
    }

    // Translate a linear Int atom `lhs op rhs` over ONLY BV-origin leaves into a pure BitVec atom!
    Term* translate_pure_bv_arith_atom(std::string_view op, Term* lhs, Term* rhs) {
        if (!is_pure_bv_affine(lhs) || !is_pure_bv_affine(rhs)) return nullptr;

        Sort* int_s = th_.int_sort();
        Sort* i2[2] = {int_s, int_s};
        Term* diff_t = th_.term(th_.get_function(smtlib::MINUS, i2), lhs, rhs);
        SMTAffineTerm aff = SMTAffineTerm::from_term(diff_t);
        if (!aff.constant().is_integral()) return nullptr;

        std::vector<std::pair<Term*, BigInt>> pos_terms, neg_terms;
        uint32_t max_orig_w = 1;
        BigInt pos_max(0), neg_max(0);

        for (const auto& entry : aff.summands()) {
            Term* st = entry.key;
            const Rational& coeff = entry.value;
            if (!st || !coeff.is_integral()) return nullptr;
            uint32_t w = 0;
            if (!is_bv_origin_int_leaf(st, w)) return nullptr;
            BigInt c = coeff.numerator();
            if (c.is_zero()) continue;

            bool oor = false;
            Term* bv_leaf = translate_to_sort(st, th_.get_bitvec_sort(w), oor);
            if (oor || !bv_leaf || !bv_leaf->sort()->real_sort()->is_bitvec_sort()) return nullptr;

            max_orig_w = std::max(max_orig_w, w);
            BigInt vmax = BigInt::pow2(w) - BigInt(1);
            if (!c.is_negative()) {
                pos_terms.emplace_back(bv_leaf, c);
                pos_max = pos_max + c * vmax;
            } else {
                BigInt ac = -c;
                neg_terms.emplace_back(bv_leaf, ac);
                neg_max = neg_max + ac * vmax;
            }
        }

        BigInt cnst = aff.constant().numerator();
        BigInt pos_c = (!cnst.is_zero() && !cnst.is_negative()) ? cnst : BigInt(0);
        BigInt neg_c = cnst.is_negative() ? -cnst : BigInt(0);
        pos_max = pos_max + pos_c;
        neg_max = neg_max + neg_c;

        bool swap_sides = (op == smtlib::GEQ || op == smtlib::GT);
        if (swap_sides) {
            std::swap(pos_terms, neg_terms);
            std::swap(pos_c, neg_c);
            std::swap(pos_max, neg_max);
            op = (op == smtlib::GEQ) ? smtlib::LEQ : smtlib::LT;
        }

        // Fast native-width clean forms:
        if (pos_terms.size() == 1 && pos_terms[0].second == BigInt(1) && pos_c.is_zero() && neg_terms.empty()) {
            Term* bv = pos_terms[0].first;
            uint32_t w = bv->sort()->real_sort()->bitvec_width();
            BigInt mod = BigInt::pow2(w);
            if (op == smtlib::EQUALS) {
                if (neg_c.is_negative() || neg_c >= mod) return th_.false_term();
                return th_.mk_eq(bv, th_.bitvec_const(neg_c, w));
            }
            if (op == smtlib::LEQ) {
                if (neg_c >= mod - BigInt(1)) return th_.true_term();
                Term* args[2] = {bv, th_.bitvec_const(neg_c, w)};
                return th_.term(smtlib::BVULE, args);
            }
            if (op == smtlib::LT) {
                if (neg_c.is_zero()) return th_.false_term();
                if (neg_c >= mod) return th_.true_term();
                Term* args[2] = {bv, th_.bitvec_const(neg_c, w)};
                return th_.term(smtlib::BVULT, args);
            }
        }
        if (neg_terms.size() == 1 && neg_terms[0].second == BigInt(1) && neg_c.is_zero() && pos_terms.empty()) {
            Term* bv = neg_terms[0].first;
            uint32_t w = bv->sort()->real_sort()->bitvec_width();
            BigInt mod = BigInt::pow2(w);
            if (op == smtlib::EQUALS) {
                if (pos_c.is_negative() || pos_c >= mod) return th_.false_term();
                return th_.mk_eq(bv, th_.bitvec_const(pos_c, w));
            }
            if (op == smtlib::LEQ) {
                if (pos_c.is_zero()) return th_.true_term();
                if (pos_c >= mod) return th_.false_term();
                Term* args[2] = {bv, th_.bitvec_const(pos_c, w)};
                return th_.term(smtlib::BVUGE, args);
            }
            if (op == smtlib::LT) {
                if (pos_c >= mod - BigInt(1)) return th_.false_term();
                Term* args[2] = {bv, th_.bitvec_const(pos_c, w)};
                return th_.term(smtlib::BVUGT, args);
            }
        }
        if (pos_terms.size() == 1 && neg_terms.size() == 1 &&
            pos_terms[0].second == BigInt(1) && neg_terms[0].second == BigInt(1) &&
            pos_c.is_zero() && neg_c.is_zero() &&
            pos_terms[0].first->sort()->equals_sort(neg_terms[0].first->sort())) {
            Term* args[2] = {pos_terms[0].first, neg_terms[0].first};
            if (op == smtlib::EQUALS) return th_.mk_eq(args[0], args[1]);
            if (op == smtlib::LEQ) return th_.term(smtlib::BVULE, args);
            if (op == smtlib::LT) return th_.term(smtlib::BVULT, args);
        }

        // General exact overflow-free unsigned widening to width W
        BigInt peak = (pos_max > neg_max) ? pos_max : neg_max;
        uint32_t W = std::max(max_orig_w, bigint_bit_length(peak + BigInt(1)));
        if (W > 256) return nullptr;

        auto build_side = [&](const std::vector<std::pair<Term*, BigInt>>& terms,
                              const BigInt& c) -> Term* {
            std::vector<Term*> parts;
            for (const auto& [bv, k] : terms) {
                Term* z = resize_bv(bv, W);
                if (k == BigInt(1)) {
                    parts.push_back(z);
                } else {
                    Term* mul_args[2] = {th_.bitvec_const(k, W), z};
                    parts.push_back(th_.term(smtlib::BVMUL, mul_args));
                }
            }
            if (!c.is_zero() || parts.empty()) {
                parts.push_back(th_.bitvec_const(c, W));
            }
            Term* acc = parts[0];
            for (size_t i = 1; i < parts.size(); ++i) {
                Term* add_args[2] = {acc, parts[i]};
                acc = th_.term(smtlib::BVADD, add_args);
            }
            return acc;
        };

        Term* bv_lhs = build_side(pos_terms, pos_c);
        Term* bv_rhs = build_side(neg_terms, neg_c);
        Term* cmp_args[2] = {bv_lhs, bv_rhs};
        if (op == smtlib::EQUALS) return th_.mk_eq(bv_lhs, bv_rhs);
        if (op == smtlib::LEQ) return th_.term(smtlib::BVULE, cmp_args);
        if (op == smtlib::LT) return th_.term(smtlib::BVULT, cmp_args);
        return nullptr;
    }

    // Translate `expr mod d == rem` (including `(_ divisible d) expr` when rem == 0) over pure
    // BV-origin affine expressions into pure QF_BV without any `ubv_to_int` fallback.
    Term* translate_pure_bv_divisible(const BigInt& d, Term* expr, const BigInt& rem) {
        if (d <= BigInt(0)) return nullptr;
        if (rem.is_negative() || rem >= d) return th_.false_term();
        if (d == BigInt(1)) return th_.true_term();
        if (!is_pure_bv_affine(expr)) return nullptr;

        // Fast exact power-of-two case: d == 2^k => (expr mod 2^k) == rem in k-bit BV arithmetic!
        uint32_t k = bigint_bit_length(d) - 1;
        if (k >= 1 && k <= 256 && d == BigInt::pow2(k)) {
            if (Term* bv_mod = try_translate_affine_to_bv(expr, k)) {
                return th_.mk_eq(bv_mod, th_.bitvec_const(rem, k));
            }
        }

        // General exact signed-remainder case (d > 1, rem == 0): widen past peak(|expr|, d) + 1 sign bit.
        if (!rem.is_zero()) return nullptr;
        SMTAffineTerm aff = SMTAffineTerm::from_term(expr);
        if (!aff.constant().is_integral()) return nullptr;
        std::vector<std::pair<Term*, BigInt>> pos_terms, neg_terms;
        uint32_t max_orig_w = 1;
        BigInt pos_max(0), neg_max(0);
        for (const auto& entry : aff.summands()) {
            Term* st = entry.key;
            const Rational& coeff = entry.value;
            if (!st || !coeff.is_integral()) return nullptr;
            uint32_t lw = 0;
            if (!is_bv_origin_int_leaf(st, lw)) return nullptr;
            BigInt c = coeff.numerator();
            if (c.is_zero()) continue;
            bool oor = false;
            Term* bv_leaf = translate_to_sort(st, th_.get_bitvec_sort(lw), oor);
            if (oor || !bv_leaf || !bv_leaf->sort()->real_sort()->is_bitvec_sort()) return nullptr;
            max_orig_w = std::max(max_orig_w, lw);
            BigInt vmax = BigInt::pow2(lw) - BigInt(1);
            if (!c.is_negative()) {
                pos_terms.emplace_back(bv_leaf, c);
                pos_max = pos_max + c * vmax;
            } else {
                BigInt ac = -c;
                neg_terms.emplace_back(bv_leaf, ac);
                neg_max = neg_max + ac * vmax;
            }
        }
        BigInt cnst = aff.constant().numerator();
        BigInt pos_c = (!cnst.is_zero() && !cnst.is_negative()) ? cnst : BigInt(0);
        BigInt neg_c = cnst.is_negative() ? -cnst : BigInt(0);
        pos_max = pos_max + pos_c;
        neg_max = neg_max + neg_c;

        BigInt peak = (pos_max > neg_max) ? pos_max : neg_max;
        if (d > peak) peak = d;
        uint32_t W = std::max(max_orig_w, bigint_bit_length(peak + BigInt(1)) + 1);
        if (W > 256) return nullptr;

        auto build_side = [&](const std::vector<std::pair<Term*, BigInt>>& terms,
                              const BigInt& c) -> Term* {
            std::vector<Term*> parts;
            for (const auto& [bv, coeff] : terms) {
                Term* z = resize_bv(bv, W);
                if (coeff == BigInt(1)) {
                    parts.push_back(z);
                } else {
                    Term* ma[2] = {th_.bitvec_const(coeff, W), z};
                    parts.push_back(th_.term(smtlib::BVMUL, ma));
                }
            }
            if (!c.is_zero() || parts.empty()) {
                parts.push_back(th_.bitvec_const(c, W));
            }
            Term* acc = parts[0];
            for (size_t i = 1; i < parts.size(); ++i) {
                Term* aa[2] = {acc, parts[i]};
                acc = th_.term(smtlib::BVADD, aa);
            }
            return acc;
        };

        Term* bv_pos = build_side(pos_terms, pos_c);
        Term* bv_neg = build_side(neg_terms, neg_c);
        Term* sub_args[2] = {bv_pos, bv_neg};
        Term* bv_val = neg_terms.empty() && neg_c.is_zero()
                           ? bv_pos
                           : static_cast<Term*>(th_.term(smtlib::BVSUB, sub_args));
        Term* rem_args[2] = {bv_val, th_.bitvec_const(d, W)};
        Term* bv_rem = th_.term(smtlib::BVSREM, rem_args);
        return th_.mk_eq(bv_rem, th_.bitvec_const(BigInt(0), W));
    }

    // Translate any formula or non-lifted term bottom-up / structurally.
    Term* translate_node(Term* cur) {
        if (!cur) return nullptr;
        if (auto it = memo_.find(cur); it != memo_.end()) return it->second;

        Term* res = cur;
        if (cur->is_variable()) {
            TermVariable* v = cur->as_var();
            if (auto it = bv_vars_.find(v); it != bv_vars_.end()) {
                // Bare lifted BV var in Int context -> (ubv_to_int orig_bv)
                Term* a[1] = {it->second.first};
                res = th_.term(smtlib::UBV_TO_INT, a);
            } else if (auto it = lifted_vars_.find(v); it != lifted_vars_.end()) {
                res = it->second.first;
            }
        } else if (cur->is_application()) {
            auto* app = cur->as_app();
            FunctionSymbol* fs = app->function();
            std::string_view fn = fs->name();
            auto ps = app->parameters();

            // 1. Tester on lifted DT: ((_ is lifted_C) dt) -> ((_ is orig_C) orig_dt)
            if (lift_) {
                if (auto it = lift_->lifted_tester_map.find(fs); it != lift_->lifted_tester_map.end()) {
                    auto [info, ci] = it->second;
                    bool oor = false;
                    Term* od = translate_to_sort(ps[0], info->orig_sort, oor);
                    res = th_.term(info->ctors[ci].orig_tester, od);
                    memo_[cur] = res;
                    return res;
                }
                // 2. Selector on lifted DT
                if (auto it = lift_->lifted_sel_map.find(fs); it != lift_->lifted_sel_map.end()) {
                    auto [info, ci, si] = it->second;
                    bool oor = false;
                    Term* od = translate_to_sort(ps[0], info->orig_sort, oor);
                    Term* osel = th_.term(info->ctors[ci].orig_sels[si], od);
                    if (info->ctors[ci].orig_sel_sorts[si]->real_sort()->is_bitvec_sort()) {
                        Term* a[1] = {osel};
                        res = th_.term(smtlib::UBV_TO_INT, a);
                    } else {
                        res = osel;
                    }
                    memo_[cur] = res;
                    return res;
                }
                // 3. Constructor of lifted DT
                if (auto it = lift_->lifted_ctor_map.find(fs); it != lift_->lifted_ctor_map.end()) {
                    bool oor = false;
                    res = translate_to_sort(cur, it->second.first->orig_sort, oor);
                    memo_[cur] = res;
                    return res;
                }
            }

            // 4. `_size` on lifted DT
            if (fn == "_size" && ps.size() == 1) {
                if (Sort* os = infer_orig_sort(ps[0])) {
                    if (os->is_datatype_sort()) {
                        bool oor = false;
                        Term* od = translate_to_sort(ps[0], os, oor);
                        Term* a[1] = {od};
                        res = th_.term("_size", a);
                        memo_[cur] = res;
                        return res;
                    }
                }
            }

            // 5. Select on lifted BV-Array
            if (fn == smtlib::SELECT && ps.size() == 2) {
                if (Sort* os = infer_orig_sort(ps[0])) {
                    if (os->is_array_sort()) {
                        bool oor = false;
                        Term* oa = translate_to_sort(ps[0], os, oor);
                        Term* oi = translate_to_sort(ps[1], os->args()[0]->real_sort(), oor);
                        Term* sel = th_.term(th_.get_select_fun(os), oa, oi);
                        if (os->args()[1]->real_sort()->is_bitvec_sort()) {
                            Term* a[1] = {sel};
                            res = th_.term(smtlib::UBV_TO_INT, a);
                        } else {
                            res = sel;
                        }
                        memo_[cur] = res;
                        return res;
                    }
                }
            }

            // 6. Equality / Distinct on lifted Array or lifted DT
            if ((fn == smtlib::EQUALS || fn == smtlib::DISTINCT) && ps.size() >= 2) {
                Sort* orig_s = nullptr;
                for (Term* p : ps) {
                    Sort* cand = infer_orig_sort(p);
                    if (cand && (cand->is_array_sort() || cand->is_datatype_sort())) {
                        orig_s = cand;
                        break;
                    }
                }
                if (orig_s) {
                    if (ps.size() == 2) {
                        bool oor0 = false, oor1 = false;
                        Term* o0 = translate_to_sort(ps[0], orig_s, oor0);
                        Term* o1 = translate_to_sort(ps[1], orig_s, oor1);
                        if (oor0 != oor1) {
                            res = (fn == smtlib::EQUALS) ? static_cast<Term*>(th_.false_term())
                                                         : static_cast<Term*>(th_.true_term());
                        } else {
                            res = (fn == smtlib::EQUALS) ? th_.mk_eq(o0, o1)
                                                         : th_.mk_distinct(std::array<Term*, 2>{o0, o1});
                        }
                    } else {
                        std::vector<Term*> oargs;
                        oargs.reserve(ps.size());
                        bool any_oor = false;
                        for (Term* p : ps) oargs.push_back(translate_to_sort(p, orig_s, any_oor));
                        if (fn == smtlib::EQUALS) {
                            std::vector<Term*> eqs;
                            for (size_t i = 0; i + 1 < oargs.size(); ++i) {
                                eqs.push_back(th_.mk_eq(oargs[i], oargs[i + 1]));
                            }
                            res = mk_conj(th_, eqs);
                        } else {
                            res = th_.mk_distinct(oargs);
                        }
                    }
                    memo_[cur] = res;
                    return res;
                }
            }

            // 7. Int arithmetic atoms over BV-origin leaves (including mod 2^k and distinct!)
            if (ps.size() >= 2 && ps[0]->sort()->real_sort()->is_int_sort() &&
                fn == smtlib::DISTINCT) {
                std::vector<Term*> neqs;
                bool all_ok = true;
                for (size_t i = 0; i < ps.size() && all_ok; ++i) {
                    for (size_t j = i + 1; j < ps.size() && all_ok; ++j) {
                        Term* eq_bv = translate_pure_bv_arith_atom(smtlib::EQUALS, ps[i], ps[j]);
                        if (!eq_bv) {
                            all_ok = false;
                            break;
                        }
                        neqs.push_back(th_.mk_not(eq_bv));
                    }
                }
                if (all_ok && !neqs.empty()) {
                    res = mk_conj(th_, neqs);
                    memo_[cur] = res;
                    return res;
                }
            }
            if (fn == smtlib::DIVISIBLE && ps.size() == 1 && app->function()->indices().size() == 1 &&
                ps[0]->sort()->real_sort()->is_int_sort()) {
                std::string_view d_str = app->function()->indices()[0];
                bool all_digits = !d_str.empty();
                for (char ch : d_str) {
                    if (ch < '0' || ch > '9') { all_digits = false; break; }
                }
                if (all_digits) {
                    BigInt d{std::string(d_str)};
                    if (Term* bv_div = translate_pure_bv_divisible(d, ps[0], BigInt(0))) {
                        memo_[cur] = bv_div;
                        return bv_div;
                    }
                }
            }
            if (ps.size() == 2 && ps[0]->sort()->real_sort()->is_int_sort() &&
                (fn == smtlib::LEQ || fn == smtlib::LT || fn == smtlib::GEQ ||
                 fn == smtlib::GT || fn == smtlib::EQUALS)) {
                if (fn == smtlib::EQUALS) {
                    Term* mod_side = nullptr;
                    Term* rem_side = nullptr;
                    if (ps[0]->is_application() && ps[0]->as_app()->function()->name() == smtlib::MOD &&
                        ps[0]->as_app()->num_params() == 2 && ps[1]->is_constant()) {
                        mod_side = ps[0]; rem_side = ps[1];
                    } else if (ps[1]->is_application() && ps[1]->as_app()->function()->name() == smtlib::MOD &&
                               ps[1]->as_app()->num_params() == 2 && ps[0]->is_constant()) {
                        mod_side = ps[1]; rem_side = ps[0];
                    }
                    if (mod_side) {
                        BigInt m, rv;
                        uint32_t bw = 0;
                        if (extract_int_const(mod_side->as_app()->param(1), m) &&
                            extract_int_const(rem_side, rv)) {
                            if (is_bv_origin_int_leaf(mod_side->as_app()->param(0), bw)) {
                                bool oor = false;
                                Term* bv_leaf = translate_to_sort(mod_side->as_app()->param(0),
                                                                  th_.get_bitvec_sort(bw), oor);
                                if (!oor) {
                                    for (uint32_t k = 1; k <= bw; ++k) {
                                        if (m == BigInt::pow2(k)) {
                                            if (rv.is_negative() || rv >= m) {
                                                res = th_.false_term();
                                            } else if (k == bw) {
                                                res = th_.mk_eq(bv_leaf, th_.bitvec_const(rv, bw));
                                            } else {
                                                std::string hi_s = std::to_string(k - 1);
                                                std::string_view idxs[2] = {hi_s, "0"};
                                                Term* ea[1] = {bv_leaf};
                                                Term* ex = th_.term(smtlib::EXTRACT, idxs, nullptr, ea);
                                                res = th_.mk_eq(ex, th_.bitvec_const(rv, k));
                                            }
                                            memo_[cur] = res;
                                            return res;
                                        }
                                    }
                                }
                            }
                            if (Term* bv_div = translate_pure_bv_divisible(m, mod_side->as_app()->param(0), rv)) {
                                memo_[cur] = bv_div;
                                return bv_div;
                            }
                        }
                    }
                }
                if (Term* bv_atom = translate_pure_bv_arith_atom(fn, ps[0], ps[1])) {
                    memo_[cur] = bv_atom;
                    return bv_atom;
                }
            }

            // 8. General recursive rebuild (Boolean ops, mixed Int ops, etc.)
            bool changed = false;
            std::vector<Term*> nargs;
            nargs.reserve(ps.size());
            for (Term* p : ps) {
                Term* np = translate_node(p);
                if (np != p) changed = true;
                nargs.push_back(np);
            }
            if (changed) {
                if (fn == smtlib::AND) res = mk_conj(th_, nargs);
                else if (fn == smtlib::OR) res = mk_disj(th_, nargs);
                else if (fn == smtlib::NOT && nargs.size() == 1) res = th_.mk_not(nargs[0]);
                else if (fn == smtlib::IMPLIES && nargs.size() == 2) res = th_.mk_implies(nargs[0], nargs[1]);
                else if (fn == smtlib::ITE && nargs.size() == 3) res = th_.mk_ite(nargs[0], nargs[1], nargs[2]);
                else if (fn == smtlib::EQUALS && nargs.size() == 2) res = th_.mk_eq(nargs[0], nargs[1]);
                else if (fn == smtlib::DISTINCT) res = th_.mk_distinct(nargs);
                else res = th_.term(fs, nargs);
            }
        } else if (cur->is_quantified()) {
            auto* q = cur->as_quant();
            Term* nbody = translate_node(q->subformula());
            if (nbody != q->subformula()) {
                res = th_.quantified_formula(q->quantifier(), q->variables(), nbody);
            }
        } else if (cur->is_let()) {
            Term* unl = formula_unlet(cur);
            res = translate_node(unl);
        } else if (cur->is_annotated()) {
            res = translate_node(cur->as_annot()->subterm());
        }

        memo_[cur] = res;
        return res;
    }

    Theory& th_;
    const BvLiftContext* lift_;
    const std::unordered_map<TermVariable*, std::pair<TermVariable*, uint32_t>>& bv_vars_;
    const std::unordered_map<TermVariable*, std::pair<TermVariable*, Sort*>>& lifted_vars_;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo_;
};

// Emit parametric linear axioms for a refined UF site when one operand takes a concrete value `c`,
// replacing many pointwise axioms with a single universally valid linear specification.
Term* build_parametric_bv_refinement_axiom(Theory& th, const BvOpSite& site,
                                           const BigInt& va, const BigInt& vb) {
    Sort* int_s = th.int_sort();
    Sort* i2[2] = {int_s, int_s};
    FunctionSymbol* plus_f = th.get_function(smtlib::PLUS, i2);
    FunctionSymbol* mul_f = th.get_function(smtlib::MUL, i2);
    FunctionSymbol* leq_f = th.get_function(smtlib::LEQ, i2);
    FunctionSymbol* lt_f = th.get_function(smtlib::LT, i2);
    FunctionSymbol* geq_f = th.get_function(smtlib::GEQ, i2);
    const uint32_t w = site.width;
    if (w == 0 || w > 128) return nullptr;
    BigInt mod = BigInt::pow2(w);
    Term* mod_t = th.numeral(mod, int_s);
    Term* zero_t = th.numeral(0, int_s);

    if (site.op_name == smtlib::BVMUL) {
        // Check if either operand has a small signed magnitude (e.g. x in [2..64] or [-64..-2])
        auto try_const_side = [&](Term* c_arg, const BigInt& cu, Term* v_arg) -> Term* {
            BigInt sc = to_signed_bigint(cu, w);
            BigInt ac = sc.is_negative() ? -sc : sc;
            if (ac < BigInt(2) || ac > BigInt(64)) return nullptr;
            BigInt vmax = mod - BigInt(1);
            BigInt smin = sc.is_negative() ? (sc * vmax) : BigInt(0);
            BigInt smax = sc.is_negative() ? BigInt(0) : (sc * vmax);
            TermVariable* q = th.create_fresh_term_variable("rmq", int_s);
            Term* prod = th.term(mul_f, th.numeral(sc, int_s), v_arg);
            Term* rhs = th.term(plus_f, th.term(mul_f, q, mod_t), site.uf_app);
            std::vector<Term*> body;
            body.push_back(th.term(geq_f, q, th.numeral(smin >> w, int_s)));
            body.push_back(th.term(leq_f, q, th.numeral(smax >> w, int_s)));
            body.push_back(th.mk_eq(prod, rhs));
            return th.mk_implies(th.mk_eq(c_arg, th.numeral(cu, int_s)), mk_conj(th, body));
        };
        if (Term* ax = try_const_side(site.arg0_int, va, site.arg1_int)) return ax;
        if (Term* ax = try_const_side(site.arg1_int, vb, site.arg0_int)) return ax;
    } else if (site.op_name == smtlib::BVSHL) {
        if (!vb.is_negative() && vb < BigInt(w)) {
            uint32_t k = static_cast<uint32_t>(vb.to_i64());
            if (k == 0) {
                return th.mk_implies(th.mk_eq(site.arg1_int, zero_t), th.mk_eq(site.uf_app, site.arg0_int));
            }
            TermVariable* q = th.create_fresh_term_variable("rsq", int_s);
            Term* prod = th.term(mul_f, site.arg0_int, th.numeral(BigInt::pow2(k), int_s));
            Term* rhs = th.term(plus_f, th.term(mul_f, q, mod_t), site.uf_app);
            std::vector<Term*> body;
            body.push_back(th.term(geq_f, q, zero_t));
            body.push_back(th.term(lt_f, q, th.numeral(BigInt::pow2(k), int_s)));
            body.push_back(th.mk_eq(prod, rhs));
            return th.mk_implies(th.mk_eq(site.arg1_int, th.numeral(vb, int_s)), mk_conj(th, body));
        }
    } else if (site.op_name == smtlib::BVLSHR) {
        if (!vb.is_negative() && vb < BigInt(w)) {
            uint32_t k = static_cast<uint32_t>(vb.to_i64());
            if (k == 0) {
                return th.mk_implies(th.mk_eq(site.arg1_int, zero_t), th.mk_eq(site.uf_app, site.arg0_int));
            }
            TermVariable* r = th.create_fresh_term_variable("rlr", int_s);
            Term* rhs = th.term(plus_f, th.term(mul_f, site.uf_app, th.numeral(BigInt::pow2(k), int_s)), r);
            std::vector<Term*> body;
            body.push_back(th.term(geq_f, r, zero_t));
            body.push_back(th.term(lt_f, r, th.numeral(BigInt::pow2(k), int_s)));
            body.push_back(th.mk_eq(site.arg0_int, rhs));
            return th.mk_implies(th.mk_eq(site.arg1_int, th.numeral(vb, int_s)), mk_conj(th, body));
        }
    } else if ((site.op_name == smtlib::BVUDIV || site.op_name == smtlib::BVUREM) &&
               !vb.is_negative() && !vb.is_zero()) {
        TermVariable* other = th.create_fresh_term_variable("rdo", int_s);
        Term* q_t = (site.op_name == smtlib::BVUDIV) ? site.uf_app : static_cast<Term*>(other);
        Term* r_t = (site.op_name == smtlib::BVUREM) ? site.uf_app : static_cast<Term*>(other);
        Term* rhs = th.term(plus_f, th.term(mul_f, q_t, th.numeral(vb, int_s)), r_t);
        std::vector<Term*> body;
        body.push_back(th.term(geq_f, q_t, zero_t));
        body.push_back(th.term(geq_f, r_t, zero_t));
        body.push_back(th.term(lt_f, r_t, th.numeral(vb, int_s)));
        body.push_back(th.mk_eq(site.arg0_int, rhs));
        return th.mk_implies(th.mk_eq(site.arg1_int, th.numeral(vb, int_s)), mk_conj(th, body));
    }
    return nullptr;
}

} // namespace

bool ChcBvEncoding::eval_concrete_bv_op(std::string_view op, uint32_t width,
                                        const BigInt& a_in, const BigInt& b_in, BigInt& out) {
    if (width == 0 || width > 256) return false;
    BigInt mod = BigInt::pow2(width);
    BigInt a = BigInt::smt_mod(a_in, mod);
    BigInt b = BigInt::smt_mod(b_in, mod);

    if (op == smtlib::BVAND) { out = bitwise_big(a, b, width, 0); return true; }
    if (op == smtlib::BVOR)  { out = bitwise_big(a, b, width, 1); return true; }
    if (op == smtlib::BVXOR) { out = bitwise_big(a, b, width, 2); return true; }
    if (op == smtlib::BVMUL) { out = BigInt::smt_mod(a * b, mod); return true; }
    if (op == smtlib::BVSHL) {
        if (b >= BigInt(width)) { out = BigInt(0); return true; }
        out = BigInt::smt_mod(a * BigInt::pow2(static_cast<uint32_t>(b.to_i64())), mod);
        return true;
    }
    if (op == smtlib::BVLSHR) {
        if (b >= BigInt(width)) { out = BigInt(0); return true; }
        uint32_t sh = static_cast<uint32_t>(b.to_i64());
        BigInt res(0);
        for (uint32_t i = sh; i < width; ++i) {
            if (a.test_bit(i)) res = res + BigInt::pow2(i - sh);
        }
        out = res;
        return true;
    }
    if (op == smtlib::BVASHR) {
        bool sign = a.test_bit(width - 1);
        if (b >= BigInt(width)) {
            out = sign ? (mod - BigInt(1)) : BigInt(0);
            return true;
        }
        uint32_t sh = static_cast<uint32_t>(b.to_i64());
        BigInt res(0);
        for (uint32_t i = sh; i < width; ++i) {
            if (a.test_bit(i)) res = res + BigInt::pow2(i - sh);
        }
        if (sign) {
            for (uint32_t i = width - sh; i < width; ++i) res = res + BigInt::pow2(i);
        }
        out = res;
        return true;
    }
    if (op == smtlib::BVUDIV) {
        out = b.is_zero() ? (mod - BigInt(1)) : BigInt::smt_div(a, b);
        return true;
    }
    if (op == smtlib::BVUREM) {
        out = b.is_zero() ? a : BigInt::smt_mod(a, b);
        return true;
    }
    if (op == smtlib::BVSDIV || op == smtlib::BVSREM || op == smtlib::BVSMOD) {
        BigInt sa = to_signed_bigint(a, width);
        BigInt sb = to_signed_bigint(b, width);
        if (sb.is_zero()) {
            if (op == smtlib::BVSDIV) out = sa.is_negative() ? BigInt(1) : (mod - BigInt(1));
            else out = a;
            return true;
        }
        BigInt aa = sa.is_negative() ? -sa : sa;
        BigInt ab = sb.is_negative() ? -sb : sb;
        BigInt q = BigInt::smt_div(aa, ab);
        BigInt r = BigInt::smt_mod(aa, ab);
        if (op == smtlib::BVSDIV) {
            if (sa.is_negative() != sb.is_negative()) q = -q;
            out = BigInt::smt_mod(q, mod);
            return true;
        }
        if (op == smtlib::BVSREM) {
            if (sa.is_negative()) r = -r;
            out = BigInt::smt_mod(r, mod);
            return true;
        }
        if (r.is_zero()) { out = BigInt(0); return true; }
        if (!sa.is_negative() && !sb.is_negative()) out = r;
        else if (sa.is_negative() && !sb.is_negative()) out = BigInt::smt_mod(ab - r, mod);
        else if (!sa.is_negative() && sb.is_negative()) out = BigInt::smt_mod(r - ab, mod);
        else out = BigInt::smt_mod(-r, mod);
        return true;
    }
    return false;
}

Term* ChcBvEncoding::translate_int_formula_to_bv(
    Theory& th,
    Term* int_formula,
    const std::unordered_map<TermVariable*, std::pair<TermVariable*, uint32_t>>& int_to_bv_var) {
    if (!int_formula || int_to_bv_var.empty()) return int_formula;
    static const std::unordered_map<TermVariable*, std::pair<TermVariable*, Sort*>> empty_lifted;
    IntToBvBackTranslator bt(th, nullptr, int_to_bv_var, empty_lifted);
    return bt.translate_formula(int_formula);
}

BvEncodeResult ChcBvEncoding::encode(const ChcProblem& orig) {
    BvEncodeResult res;
    Theory& th = *orig.th;
    res.int_problem = std::make_unique<ChcProblem>(th);
    ChcProblem& ip = *res.int_problem;

    auto lift = std::make_shared<BvLiftContext>(th);

    struct RelBvMap {
        uint32_t rel_id = 0;
        FunctionSymbol* orig_fn = nullptr;
        std::vector<TermVariable*> orig_params;
        std::vector<TermVariable*> int_params;
        // (lifted_int_param, (orig_bv_param, bit_width))
        std::unordered_map<TermVariable*, std::pair<TermVariable*, uint32_t>> bv_param_map;
        // (lifted_arr_or_dt_param, (orig_param, orig_sort))
        std::unordered_map<TermVariable*, std::pair<TermVariable*, Sort*>> lifted_param_map;
        // Non-BV params direct mapping
        std::unordered_map<TermVariable*, Term*> other_param_map;
    };
    std::vector<RelBvMap> rel_maps;
    rel_maps.reserve(orig.rels.size());

    for (const RelSym& r : orig.rels) {
        std::vector<Sort*> lsorts;
        lsorts.reserve(r.arity());
        for (Sort* s : r.arg_sorts) lsorts.push_back(lift->lift_sort(s));

        uint32_t nid = ip.add_fresh_rel("@bvi_" + r.name, lsorts);
        RelBvMap rm;
        rm.rel_id = nid;
        rm.orig_fn = r.fn;
        rm.orig_params = r.canonical_params;
        rm.int_params = ip.rels[nid].canonical_params;
        for (size_t i = 0; i < r.arity(); ++i) {
            Sort* rs = r.arg_sorts[i]->real_sort();
            if (rs->is_bitvec_sort()) {
                rm.bv_param_map[rm.int_params[i]] = {rm.orig_params[i], rs->bitvec_width()};
            } else if (sort_has_bv_rec(rs)) {
                // BV-indexed/valued Array or BV-containing Datatype parameter
                rm.lifted_param_map[rm.int_params[i]] = {rm.orig_params[i], rs};
            } else {
                rm.other_param_map[rm.int_params[i]] = rm.orig_params[i];
            }
        }
        rel_maps.push_back(std::move(rm));
    }

    // Encode each Horn clause
    for (uint32_t ci = 0; ci < orig.clauses.size(); ++ci) {
        const HornClause& oc = orig.clauses[ci];
        ClauseBvEncoder enc(*lift, ci, res.uf_sites, res.has_uf_abstractions);

        HornClause ic;
        ic.name = oc.name;
        if (oc.head.has_value()) {
            RelApp nh;
            nh.rel_id = oc.head->rel_id;
            nh.args.reserve(oc.head->args.size());
            for (Term* a : oc.head->args) nh.args.push_back(enc.encode_term(a));
            ic.head = std::move(nh);
        }
        ic.body.reserve(oc.body.size());
        for (const RelApp& ob : oc.body) {
            RelApp nb;
            nb.rel_id = ob.rel_id;
            nb.args.reserve(ob.args.size());
            for (Term* a : ob.args) nb.args.push_back(enc.encode_term(a));
            ic.body.push_back(std::move(nb));
        }

        std::vector<Term*> cparts;
        if (oc.constraint && oc.constraint != th.true_term()) {
            cparts.push_back(enc.encode_term(oc.constraint));
        }
        for (Term* ax : enc.axioms()) cparts.push_back(ax);
        ic.constraint = simplify_chc_term(th, mk_conj(th, cparts));
        ip.add_clause(std::move(ic));
    }

    res.back_translator = std::make_unique<LambdaBackTranslator>(
        [maps = std::move(rel_maps), lift](Theory& th_bt, const ChcSolution& int_sol) {
            ChcSolution bv_sol;
            for (const auto& rm : maps) {
                const RelInvariant* inv = int_sol.find(rm.rel_id);
                Term* body = th_bt.false_term();
                if (inv && inv->body) {
                    std::unordered_map<TermVariable*, Term*> rename;
                    for (size_t i = 0; i < inv->params.size() && i < rm.int_params.size(); ++i) {
                        rename[inv->params[i]] = rm.int_params[i];
                    }
                    Term* aligned = substitute_term(th_bt, inv->body, rename);
                    if (!rm.other_param_map.empty()) {
                        aligned = substitute_term(th_bt, aligned, rm.other_param_map);
                    }
                    IntToBvBackTranslator bt(th_bt, lift.get(), rm.bv_param_map, rm.lifted_param_map);
                    body = bt.translate_formula(aligned);
                }
                bv_sol.set(rm.rel_id, rm.orig_fn, rm.orig_params, body);
            }
            return bv_sol;
        },
        [](Theory&, const ChcCounterexample& cex) {
            // Clause IDs are 1-to-1 with orig
            return cex;
        });

    return res;
}

std::tuple<LBool, ChcSolution, ChcCounterexample> ChcBvEncoding::solve_with_refinement(
    const ChcProblem& orig,
    const IntSolverFn& int_solver,
    const TimeoutHandler* timeout,
    const std::string& sat_solver,
    uint32_t max_uf_refinements) {
    Theory& th = *orig.th;
    BvEncodeResult enc = encode(orig);
    if (!enc.supported || !enc.int_problem) {
        return {LBool::UNKNOWN, {}, {}};
    }

    ChcProblem& int_prob = *enc.int_problem;
    // Track parametric axioms already added per (site_idx, operand_val) to avoid duplicates
    std::unordered_set<std::string> emitted_param_axioms;

    for (uint32_t round = 0; round <= max_uf_refinements; ++round) {
        if (timeout && timeout->is_termination_requested()) {
            return {LBool::UNKNOWN, {}, {}};
        }

        auto [status, int_sol, int_cex] = int_solver(int_prob);

        if (status == LBool::SAT) {
            ChcSolution bv_sol = enc.back_translator->translate_solution(th, int_sol);
            return {LBool::SAT, std::move(bv_sol), {}};
        }
        if (status == LBool::UNKNOWN) {
            return {LBool::UNKNOWN, {}, {}};
        }

        // UNSAT in Int abstraction: verify counterexample natively on ORIGINAL BV clauses!
        ChcCounterexample bv_cex = enc.back_translator->translate_cex(th, int_cex);
        std::string verr;
        if (ChcVerifier::verify_counterexample(orig, bv_cex, verr, timeout, sat_solver)) {
            return {LBool::UNSAT, {}, std::move(bv_cex)};
        }

        // If there were NO UF abstractions, the Int encoding was bit-exact
        if (!enc.has_uf_abstractions || enc.uf_sites.empty() || round == max_uf_refinements) {
            return {LBool::UNKNOWN, {}, {}};
        }

        // Spurious CEX caused by UF abstraction of bitwise / nonlinear BV op
        std::unordered_set<uint32_t> cex_clauses;
        for (const CexNode& n : int_cex.nodes) cex_clauses.insert(n.clause_id);

        auto add_site_refinement = [&](size_t site_idx, BvOpSite& site,
                                       Term* va_t, Term* vb_t, const BigInt& exact) {
            BigInt va = va_t->as_const()->as_bigint();
            BigInt vb = vb_t->as_const()->as_bigint();
            Term* guard = th.mk_and(th.mk_eq(site.arg0_int, va_t), th.mk_eq(site.arg1_int, vb_t));
            Term* concl = th.mk_eq(site.uf_app, th.numeral(exact, th.int_sort()));
            Term* ax = th.mk_implies(guard, concl);
            HornClause& ic = int_prob.clauses[site.clause_id];
            std::vector<Term*> parts{ic.constraint, ax};

            std::string pkey = std::to_string(site_idx) + ":" + va.to_string() + ":" + vb.to_string();
            if (emitted_param_axioms.insert(pkey).second) {
                if (Term* pax = build_parametric_bv_refinement_axiom(th, site, va, vb)) {
                    parts.push_back(pax);
                }
            }
            ic.constraint = simplify_chc_term(th, mk_conj(th, parts));
            int_prob.refresh_clause_vars(ic);
            ++site.refine_count;
        };

        uint32_t axioms_added = 0;
        for (size_t si = 0; si < enc.uf_sites.size(); ++si) {
            BvOpSite& site = enc.uf_sites[si];
            if (!cex_clauses.count(site.clause_id)) continue;

            for (const CexNode& n : int_cex.nodes) {
                if (n.clause_id != site.clause_id) continue;
                if (n.model_subst.empty()) continue;

                Term* va = simplify_chc_term(th, substitute_term(th, site.arg0_int, n.model_subst));
                Term* vb = simplify_chc_term(th, substitute_term(th, site.arg1_int, n.model_subst));
                Term* vr = simplify_chc_term(th, substitute_term(th, site.uf_app, n.model_subst));
                if (!va || !vb || !vr || !va->is_constant() || !vb->is_constant() || !vr->is_constant()) {
                    continue;
                }
                BigInt exact;
                if (!eval_concrete_bv_op(site.op_name, site.width,
                                         va->as_const()->as_bigint(), vb->as_const()->as_bigint(),
                                         exact)) {
                    continue;
                }
                if (vr->as_const()->as_bigint() != exact) {
                    add_site_refinement(si, site, va, vb, exact);
                    ++axioms_added;
                    break;
                }
            }
        }

        if (axioms_added == 0) {
            ChcWorkerSolver w(th, WorkerMode::Standard, 200, timeout, sat_solver);
            std::vector<std::pair<uint32_t, std::unordered_map<TermVariable*, Term*>>> node_renames;
            std::function<std::vector<Term*>(uint32_t)> unfold = [&](uint32_t nid) -> std::vector<Term*> {
                const CexNode& n = int_cex.nodes[nid];
                const HornClause& c = int_prob.clauses[n.clause_id];
                std::unordered_map<TermVariable*, Term*> ren;
                for (TermVariable* v : c.vars) ren[v] = th.create_fresh_term_variable("ur", v->sort());
                w.assert_formula(substitute_term(th, c.constraint, ren));
                for (size_t k = 0; k < c.body.size(); ++k) {
                    auto ch = unfold(n.children[k]);
                    for (size_t j = 0; j < ch.size(); ++j) {
                        w.assert_formula(th.mk_eq(substitute_term(th, c.body[k].args[j], ren), ch[j]));
                    }
                }
                node_renames.emplace_back(n.clause_id, ren);
                std::vector<Term*> ha;
                if (c.head.has_value()) {
                    for (Term* a : c.head->args) ha.push_back(substitute_term(th, a, ren));
                }
                return ha;
            };
            unfold(int_cex.root);
            if (w.check_sat() == LBool::SAT) {
                for (const auto& [cid, ren] : node_renames) {
                    for (size_t si = 0; si < enc.uf_sites.size(); ++si) {
                        BvOpSite& site = enc.uf_sites[si];
                        if (site.clause_id != cid) continue;
                        Term* va = w.eval(substitute_term(th, site.arg0_int, ren));
                        Term* vb = w.eval(substitute_term(th, site.arg1_int, ren));
                        Term* vr = w.eval(substitute_term(th, site.uf_app, ren));
                        if (!va || !vb || !vr || !va->is_constant() || !vb->is_constant() || !vr->is_constant()) {
                            continue;
                        }
                        BigInt exact;
                        if (eval_concrete_bv_op(site.op_name, site.width,
                                                va->as_const()->as_bigint(), vb->as_const()->as_bigint(),
                                                exact) &&
                            vr->as_const()->as_bigint() != exact) {
                            add_site_refinement(si, site, va, vb, exact);
                            ++axioms_added;
                        }
                    }
                }
            }
        }

        // Trigger exact bit-level Int decomposition if pointwise axioms didn't fire OR
        // if any bitwise UF site in the CEX has been pointwise-refined >= 3 times
        bool need_bit_decomp = (axioms_added == 0);
        if (!need_bit_decomp) {
            for (const BvOpSite& site : enc.uf_sites) {
                if (cex_clauses.count(site.clause_id) && site.refine_count >= 3 &&
                    site.width <= 32 &&
                    (site.op_name == smtlib::BVAND || site.op_name == smtlib::BVOR ||
                     site.op_name == smtlib::BVXOR)) {
                    need_bit_decomp = true;
                    break;
                }
            }
        }
        if (need_bit_decomp) {
            bool any_bit_expanded = false;
            for (BvOpSite& site : enc.uf_sites) {
                if (!cex_clauses.count(site.clause_id) || !site.orig_bv_term || site.width > 32) continue;
                if (axioms_added > 0 && site.refine_count < 3) continue;
                Sort* int_s = th.int_sort();
                Sort* i2[2] = {int_s, int_s};
                auto mk_bit_val = [&](Term* bit_b, uint32_t bi, std::vector<Term*>& ax) -> Term* {
                    TermVariable* iv = th.create_fresh_term_variable("bdv", int_s);
                    Term* zero = th.numeral(0, int_s);
                    Term* p2 = th.numeral(BigInt::pow2(bi), int_s);
                    ax.push_back(th.mk_implies(bit_b, th.mk_eq(iv, p2)));
                    ax.push_back(th.mk_implies(th.mk_not(bit_b), th.mk_eq(iv, zero)));
                    return iv;
                };
                auto decompose_bits = [&](Term* x, std::vector<Term*>& axioms) -> std::vector<Term*> {
                    std::vector<Term*> bits(site.width);
                    Term* zero = th.numeral(0, int_s);
                    Term* sum = zero;
                    for (uint32_t bi = 0; bi < site.width; ++bi) {
                        TermVariable* bv = th.create_fresh_term_variable("bt", th.bool_sort());
                        bits[bi] = bv;
                        Term* term_b = mk_bit_val(bv, bi, axioms);
                        sum = (bi == 0) ? term_b : th.term(th.get_function(smtlib::PLUS, i2), sum, term_b);
                    }
                    axioms.push_back(th.mk_eq(x, sum));
                    return bits;
                };
                if (site.op_name == smtlib::BVAND || site.op_name == smtlib::BVOR ||
                    site.op_name == smtlib::BVXOR) {
                    std::vector<Term*> bit_axioms;
                    auto ba = decompose_bits(site.arg0_int, bit_axioms);
                    auto bb = decompose_bits(site.arg1_int, bit_axioms);
                    Term* zero = th.numeral(0, int_s);
                    Term* rsum = zero;
                    for (uint32_t bi = 0; bi < site.width; ++bi) {
                        Term* rb = (site.op_name == smtlib::BVAND)
                                       ? th.mk_and(ba[bi], bb[bi])
                                       : ((site.op_name == smtlib::BVOR)
                                              ? th.mk_or(ba[bi], bb[bi])
                                              : th.mk_xor(ba[bi], bb[bi]));
                        Term* term_b = mk_bit_val(rb, bi, bit_axioms);
                        rsum = (bi == 0) ? term_b : th.term(th.get_function(smtlib::PLUS, i2), rsum, term_b);
                    }
                    bit_axioms.push_back(th.mk_eq(site.uf_app, rsum));
                    HornClause& ic = int_prob.clauses[site.clause_id];
                    bit_axioms.push_back(ic.constraint);
                    ic.constraint = simplify_chc_term(th, mk_conj(th, bit_axioms));
                    int_prob.refresh_clause_vars(ic);
                    site.orig_bv_term = nullptr;
                    any_bit_expanded = true;
                }
            }
            if (axioms_added == 0 && !any_bit_expanded) {
                return {LBool::UNKNOWN, {}, {}};
            }
        }
    }

    return {LBool::UNKNOWN, {}, {}};
}

} // namespace helix::chc
