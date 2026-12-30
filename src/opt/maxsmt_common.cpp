#include "opt/maxsmt_common.hpp"
#include "logic/pb_utils.hpp"
#include "logic/smtlib_constants.hpp"
#include "theory/fp/fp_rewriter.hpp"

#include <algorithm>
#include <unordered_map>
#include <unordered_set>

namespace helix::opt {

void capture_solver_model(HelixSolver& s,
                          std::vector<std::pair<FunctionSymbol*, Term*>>& out_consts,
                          std::string& out_model_str,
                          std::vector<ModelBuilder::FuncInterpData>& out_fis,
                          std::vector<std::pair<Sort*, std::vector<Term*>>>& out_univs,
                          std::vector<ModelBuilder::DivZeroEntry>& out_dz,
                          std::vector<ModelBuilder::FpPartialEntry>& out_fp_partials,
                          std::vector<FunctionSymbol*>& out_unmat_strings) {
    out_consts.clear();
    out_model_str = s.get_model_string();
    Theory& th = s.theory();
    std::vector<FunctionSymbol*> cfuns;
    std::vector<Term*> cterms;
    for (FunctionSymbol* f : th.all_declared_funs_order()) {
        if (f->num_params() != 0 || !f->is_uninterpreted() || f->is_defined() ||
            f->is_constructor() || f->is_selector() || f->is_tester()) continue;
        cfuns.push_back(f);
        cterms.push_back(th.term(f));
    }
    if (!cterms.empty()) {
        auto vals = s.get_value(cterms);
        out_consts.reserve(vals.size());
        for (size_t i = 0; i < vals.size(); ++i) {
            out_consts.emplace_back(cfuns[i], vals[i].value);
        }
    }
    out_fis = s.get_model_func_interps();
    out_univs = s.get_model_sort_universes();
    out_dz = s.get_model_div_zero_interps();
    out_fp_partials = s.get_model_fp_partial_interps();
    out_unmat_strings = s.get_model_unmaterialized_string_funs();
}

OptModelSnapshot capture_solver_model_snapshot(HelixSolver& s) {
    OptModelSnapshot snap;
    snap.available = true;
    capture_solver_model(s, snap.const_interps, snap.model_string,
                         snap.func_interps, snap.sort_universes,
                         snap.div_zero_interps, snap.fp_partial_interps,
                         snap.unmaterialized_strings);
    return snap;
}

bool term_contains_fp(const Term* root) {
    if (!root) return false;
    auto sort_has_fp = [](auto&& self, const Sort* s) -> bool {
        if (!s) return false;
        const Sort* rs = s->real_sort();
        if (rs->is_fp_sort() || rs->is_rm_sort()) return true;
        for (const Sort* arg : rs->args()) {
            if (self(self, arg)) return true;
        }
        return false;
    };
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (sort_has_fp(sort_has_fp, t->sort())) return true;
        if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_quantified()) {
            for (TermVariable* tv : t->as_quant()->variables()) {
                if (sort_has_fp(sort_has_fp, tv->sort())) return true;
            }
            stk.push_back(t->as_quant()->subformula());
        } else if (t->is_lambda()) {
            for (TermVariable* tv : t->as_lambda()->variables()) {
                if (sort_has_fp(sort_has_fp, tv->sort())) return true;
            }
            stk.push_back(t->as_lambda()->subterm());
        } else if (t->is_match()) {
            stk.push_back(t->as_match()->data_term());
            for (const auto& c : t->as_match()->cases()) stk.push_back(c.body);
        } else if (t->is_application()) {
            const auto* app = t->as_app();
            const FunctionSymbol* fn = app->function();
            if (fn->is_intern() && fp::is_fp_operator_name(fn->name())) return true;
            if (fn->is_defined() && fn->definition()) stk.push_back(fn->definition());
            for (Term* p : app->parameters()) stk.push_back(p);
        }
    }
    return false;
}

bool terms_use_bv_cost(const Theory& th,
                       std::span<Term* const> assertions,
                       const std::vector<SoftConstraint>& softs) {
    if (th.has_logic() && th.logic().name() != "ALL" && th.logic().is_floating_point()) {
        return true;
    }
    for (const auto& sc : softs) {
        if (term_contains_fp(sc.formula)) return true;
    }
    for (Term* a : assertions) {
        if (term_contains_fp(a)) return true;
    }
    std::vector<Term*> sfs;
    sfs.reserve(softs.size());
    for (const auto& sc : softs) {
        if (sc.formula) sfs.push_back(sc.formula);
    }
    auto scan = fp::scan_pure_bv_fp(assertions, sfs,
                                    /*allow_quant=*/true, /*allow_lambda=*/true);
    return scan.supported && scan.saw_bv_or_fp;
}

namespace maxsmt_detail {

BvCostSum::BvCostSum(Theory& th, const std::vector<SoftConstraint>& softs) {
    for (const auto& sc : softs) {
        if (sc.weight.is_zero()) continue;
        BigInt d = sc.weight.denominator();
        BigInt g = BigInt::gcd(scale_lcm, d);
        scale_lcm = BigInt::smt_div(scale_lcm, g) * d;
    }
    std::vector<std::pair<Term*, BigInt>> scaled_items;
    scaled_items.reserve(softs.size());
    for (const auto& sc : softs) {
        if (sc.weight.is_zero()) continue;
        BigInt wi = sc.weight.mul(Rational::value_of(scale_lcm)).numerator();
        if (wi.signum() <= 0) continue;
        total_weight = total_weight + wi;
        pos_formulas.push_back(sc.formula);
        scaled_items.emplace_back(sc.formula, std::move(wi));
    }
    if (scaled_items.empty()) {
        sum_bv = th.bitvec_const(BigInt::zero(), 1);
        return;
    }
    bw = static_cast<uint32_t>(mpz_sizeinbase(total_weight.raw(), 2));
    if (bw == 0) bw = 1;
    Sort* bvs = th.get_bitvec_sort(bw);
    Term* zero_bv = th.bitvec_const(BigInt::zero(), bw);
    std::vector<Term*> parts;
    parts.reserve(scaled_items.size());
    for (const auto& [f, wi] : scaled_items) {
        parts.push_back(th.mk_ite(f, zero_bv, th.bitvec_const(wi, bw)));
    }
    Sort* bv2[2] = {bvs, bvs};
    FunctionSymbol* bvadd_f = th.get_function(smtlib::BVADD, bv2);
    while (parts.size() > 1) {
        std::vector<Term*> next;
        next.reserve((parts.size() + 1) / 2);
        for (size_t i = 0; i < parts.size(); i += 2) {
            if (i + 1 < parts.size()) {
                next.push_back(th.term(bvadd_f, parts[i], parts[i + 1]));
            } else {
                next.push_back(parts[i]);
            }
        }
        parts = std::move(next);
    }
    sum_bv = parts[0];
}

Term* BvCostSum::mk_bound(Theory& th, const Rational& bound, bool strict) const {
    Rational scaled_b = bound.mul(Rational::value_of(scale_lcm));
    BigInt max_allowed;
    if (!strict) {
        if (scaled_b.is_negative()) return th.false_term();
        max_allowed = scaled_b.floor().numerator();
    } else {
        if (scaled_b.signum() <= 0) return th.false_term();
        max_allowed = scaled_b.ceil().numerator() - BigInt::one();
    }
    if (max_allowed.is_negative()) return th.false_term();
    if (max_allowed >= total_weight) return th.true_term();
    if (max_allowed.is_zero()) {
        if (pos_formulas.empty()) return th.true_term();
        return pos_formulas.size() == 1 ? pos_formulas[0] : th.mk_and(pos_formulas);
    }
    Sort* bvs = th.get_bitvec_sort(bw);
    Sort* bv2[2] = {bvs, bvs};
    return th.term(th.get_function(smtlib::BVULE, bv2), sum_bv, th.bitvec_const(max_allowed, bw));
}

Term* build_pb_cost_bound(Theory& th,
                          const std::vector<SoftConstraint>& softs,
                          const Rational& bound,
                          bool strict) {
    BigInt scale_lcm = BigInt::one();
    for (const auto& sc : softs) {
        if (sc.weight.is_zero()) continue;
        BigInt d = sc.weight.denominator();
        BigInt g = BigInt::gcd(scale_lcm, d);
        scale_lcm = BigInt::smt_div(scale_lcm, g) * d;
    }
    BigInt total_weight = BigInt::zero();
    std::vector<Term*> pos_formulas;
    std::vector<Term*> neg_formulas;
    std::vector<std::string> idx_strs;
    std::vector<Sort*> arg_sorts;
    for (const auto& sc : softs) {
        if (sc.weight.is_zero()) continue;
        BigInt wi = sc.weight.mul(Rational::value_of(scale_lcm)).numerator();
        if (wi.signum() <= 0) continue;
        total_weight += wi;
        pos_formulas.push_back(sc.formula);
        neg_formulas.push_back(th.mk_not(sc.formula));
        idx_strs.push_back(wi.to_string());
        arg_sorts.push_back(th.bool_sort());
    }
    Rational scaled_b = bound.mul(Rational::value_of(scale_lcm));
    BigInt max_allowed;
    if (!strict) {
        if (scaled_b.is_negative()) return th.false_term();
        max_allowed = scaled_b.floor().numerator();
    } else {
        if (scaled_b.signum() <= 0) return th.false_term();
        max_allowed = scaled_b.ceil().numerator() - BigInt::one();
    }
    if (max_allowed.is_negative()) return th.false_term();
    if (max_allowed >= total_weight) return th.true_term();
    if (max_allowed.is_zero()) {
        if (pos_formulas.empty()) return th.true_term();
        return pos_formulas.size() == 1 ? pos_formulas[0] : th.mk_and(pos_formulas);
    }
    std::vector<std::string> all_idx;
    all_idx.reserve(1 + idx_strs.size());
    all_idx.push_back(max_allowed.to_string());
    for (auto& s : idx_strs) all_idx.push_back(std::move(s));
    std::vector<std::string_view> idx_views;
    idx_views.reserve(all_idx.size());
    for (const auto& s : all_idx) idx_views.push_back(s);
    FunctionSymbol* pble_f = th.get_function_with_result(smtlib::PBLE, idx_views, th.bool_sort(), arg_sorts);
    return th.term(pble_f, neg_formulas);
}


Term* mk_fresh_bool(Theory& th, std::string_view prefix, uint64_t& ctr) {
    std::string nm;
    do {
        nm = std::string(prefix) + std::to_string(ctr++);
    } while (th.lookup_declared_fun(nm));
    FunctionSymbol* fn = th.get_or_create_fresh_aux_fun(nm, {}, th.bool_sort());
    return th.term(fn);
}

bool contains_unverifiable_term(Term* root) {
    if (!root) return false;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
    std::vector<Term*> stk{root};
    while (!stk.empty()) {
        Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_quantified() || t->is_lambda() || t->is_match()) return true;
        if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_let()) {
            auto* lt = t->as_let();
            for (Term* v : lt->values()) stk.push_back(v);
            stk.push_back(lt->subterm());
        } else if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) stk.push_back(p);
        }
    }
    return false;
}

Rational eval_penalty(HelixSolver& s,
                      const std::vector<SoftConstraint>& softs,
                      const std::vector<Term*>* orig_sels) {
    if (softs.empty()) return Rational::zero();
    Term* t_true = s.theory().true_term();
    Rational cost = Rational::zero();
    if (orig_sels && orig_sels->size() == softs.size()) {
        auto rvals = s.get_value(*orig_sels);
        for (size_t i = 0; i < softs.size(); ++i) {
            if (rvals[i].value == t_true) continue;
            if (!s.is_verified_true(softs[i].formula)) {
                cost = cost.add(softs[i].weight);
            }
        }
        return cost;
    }
    for (const auto& sc : softs) {
        if (!s.is_verified_true(sc.formula)) {
            cost = cost.add(sc.weight);
        }
    }
    return cost;
}

Term* build_cost_term(Theory& th, const std::vector<SoftConstraint>& softs) {
    bool all_int = true;
    for (const auto& sc : softs) {
        if (!sc.weight.is_integral()) {
            all_int = false;
            break;
        }
    }
    Sort* s = (all_int && th.int_sort()) ? th.int_sort() : th.real_sort();
    Term* zero = th.constant(Rational::zero(), s);
    if (softs.empty()) return zero;
    std::vector<Term*> parts;
    parts.reserve(softs.size());
    for (const auto& sc : softs) {
        Term* w = th.constant(sc.weight, s);
        parts.push_back(th.mk_ite(sc.formula, zero, w));
    }
    if (parts.size() == 1) return parts[0];
    Sort* s2[2] = {s, s};
    return th.term(th.get_function(smtlib::PLUS, s2), parts);
}

void assert_cost_le(HelixSolver& s, Term* cost_term, const Rational& bound) {
    Theory& th = s.theory();
    Sort* st = cost_term->sort();
    Sort* s2[2] = {st, st};
    Term* bterm = th.constant(bound, st);
    s.assert_term(th.term(th.get_function(smtlib::LEQ, s2), cost_term, bterm));
}

void assert_cost_lt(HelixSolver& s, Term* cost_term, const Rational& bound) {
    Theory& th = s.theory();
    Sort* st = cost_term->sort();
    Sort* s2[2] = {st, st};
    Term* bterm = th.constant(bound, st);
    s.assert_term(th.term(th.get_function(smtlib::LT, s2), cost_term, bterm));
}

Term* strip_not(Term* t, bool& negated) {
    negated = false;
    while (t) {
        while (t->is_annotated()) t = t->as_annot()->subterm();
        if (t->is_application() && t->as_app()->function()->name() == smtlib::NOT &&
            t->as_app()->num_params() == 1) {
            negated = !negated;
            t = t->as_app()->param(0);
        } else {
            break;
        }
    }
    return t;
}

std::vector<SoftConstraint> merge_softs(Theory& th,
                                        const std::vector<SoftConstraint>& raw,
                                        bool elim_01,
                                        Rational& out_base_cost) {
    out_base_cost = Rational::zero();
    if (!elim_01) {
        std::vector<SoftConstraint> out;
        std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> idx;
        for (const auto& sc : raw) {
            if (sc.weight.is_zero()) continue;
            if (sc.weight.is_negative()) {
                throw SMTLIBException("Soft constraint weight must be non-negative");
            }
            auto it = idx.find(sc.formula);
            if (it == idx.end()) {
                idx.emplace(sc.formula, out.size());
                out.push_back(sc);
            } else {
                out[it->second].weight = out[it->second].weight.add(sc.weight);
            }
        }
        return out;
    }

    struct SignedWeight {
        Term* atom = nullptr;
        Rational pos_w = Rational::zero();
        Rational neg_w = Rational::zero();
    };
    std::vector<SignedWeight> entries;
    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> idx;
    Term* tt = th.true_term();
    Term* ff = th.false_term();
    for (const auto& sc : raw) {
        if (sc.weight.is_zero()) continue;
        if (sc.weight.is_negative()) {
            throw SMTLIBException("Soft constraint weight must be non-negative");
        }
        bool neg = false;
        Term* atom = strip_not(sc.formula, neg);
        if (atom == tt) {
            if (neg) out_base_cost = out_base_cost.add(sc.weight);
            continue;
        }
        if (atom == ff) {
            if (!neg) out_base_cost = out_base_cost.add(sc.weight);
            continue;
        }
        auto it = idx.find(atom);
        if (it == idx.end()) {
            idx.emplace(atom, entries.size());
            SignedWeight sw;
            sw.atom = atom;
            if (neg) sw.neg_w = sc.weight;
            else sw.pos_w = sc.weight;
            entries.push_back(std::move(sw));
        } else {
            auto& sw = entries[it->second];
            if (neg) sw.neg_w = sw.neg_w.add(sc.weight);
            else sw.pos_w = sw.pos_w.add(sc.weight);
        }
    }
    std::vector<SoftConstraint> out;
    out.reserve(entries.size());
    for (const auto& sw : entries) {
        if (sw.pos_w.is_zero() && sw.neg_w.is_zero()) continue;
        if (sw.pos_w.is_zero()) {
            out.push_back({th.mk_not(sw.atom), sw.neg_w});
        } else if (sw.neg_w.is_zero()) {
            out.push_back({sw.atom, sw.pos_w});
        } else if (sw.pos_w >= sw.neg_w) {
            out_base_cost = out_base_cost.add(sw.neg_w);
            Rational rem = sw.pos_w.sub(sw.neg_w);
            if (!rem.is_zero()) out.push_back({sw.atom, rem});
        } else {
            out_base_cost = out_base_cost.add(sw.pos_w);
            Rational rem = sw.neg_w.sub(sw.pos_w);
            if (!rem.is_zero()) out.push_back({th.mk_not(sw.atom), rem});
        }
    }
    return out;
}

// Syntactic primal & dual mutex preprocessing for general SMT soft constraints.
void preprocess_smt_mutexes(HelixSolver& s,
                            std::vector<SoftConstraint>& softs,
                            Rational& base_cost) {
    if (softs.size() < 2 || softs.size() > 256) return;
    Theory& th = s.theory();

    auto canon_lit = [&](Term* t) -> std::pair<Term*, bool> {
        bool neg = false;
        Term* a = strip_not(t, neg);
        return {a, neg};
    };

    auto run_pass = [&](bool dual) -> bool {
        if (softs.size() < 2) return false;
        struct LitKey {
            Term* atom;
            bool neg;
            bool operator==(const LitKey& o) const noexcept { return atom == o.atom && neg == o.neg; }
        };
        struct LitHash {
            size_t operator()(const LitKey& k) const noexcept {
                return TermPtrHash{}(k.atom) ^ (k.neg ? 0x9e3779b97f4a7c15ULL : 0ULL);
            }
        };

        std::unordered_map<LitKey, size_t, LitHash> lit_to_idx;
        lit_to_idx.reserve(softs.size() * 2 + 1);
        for (size_t i = 0; i < softs.size(); ++i) {
            auto [a, neg] = canon_lit(softs[i].formula);
            lit_to_idx[{a, dual ? !neg : neg}] = i;
        }

        std::vector<std::unordered_set<size_t>> adj(softs.size());
        auto add_edge = [&](size_t i, size_t j) {
            if (i != j) {
                adj[i].insert(j);
                adj[j].insert(i);
            }
        };

        // Scan top-level hard assertions for binary clauses, implications, at-most-1, pble.
        auto scan_hard = [&](auto&& self, Term* f) -> void {
            if (!f) return;
            while (f->is_annotated()) f = f->as_annot()->subterm();
            if (!f->is_application()) return;
            auto* app = f->as_app();
            std::string_view nm = app->function()->name();
            auto ps = app->parameters();
            if (nm == smtlib::AND) {
                for (Term* p : ps) self(self, p);
                return;
            }
            if (nm == smtlib::OR && ps.size() == 2) {
                auto [a0, n0] = canon_lit(ps[0]);
                auto [a1, n1] = canon_lit(ps[1]);
                auto i0 = lit_to_idx.find({a0, !n0});
                auto i1 = lit_to_idx.find({a1, !n1});
                if (i0 != lit_to_idx.end() && i1 != lit_to_idx.end()) {
                    add_edge(i0->second, i1->second);
                }
                return;
            }
            if (nm == smtlib::IMPLIES && ps.size() == 2) {
                auto [a0, n0] = canon_lit(ps[0]);
                auto [a1, n1] = canon_lit(ps[1]);
                auto i0 = lit_to_idx.find({a0, n0});
                auto i1 = lit_to_idx.find({a1, !n1});
                if (i0 != lit_to_idx.end() && i1 != lit_to_idx.end()) {
                    add_edge(i0->second, i1->second);
                }
                return;
            }
            if (nm == smtlib::NOT && ps.size() == 1) {
                Term* sub = ps[0];
                while (sub->is_annotated()) sub = sub->as_annot()->subterm();
                if (sub->is_application() && sub->as_app()->function()->name() == smtlib::AND &&
                    sub->as_app()->num_params() == 2) {
                    auto [a0, n0] = canon_lit(sub->as_app()->param(0));
                    auto [a1, n1] = canon_lit(sub->as_app()->param(1));
                    auto i0 = lit_to_idx.find({a0, n0});
                    auto i1 = lit_to_idx.find({a1, n1});
                    if (i0 != lit_to_idx.end() && i1 != lit_to_idx.end()) {
                        add_edge(i0->second, i1->second);
                    }
                }
                return;
            }
            if (pb::is_pb_op(nm)) {
                std::vector<pb::NormalizedPbLe> ineqs;
                if (!pb::normalize_pb_to_le(nm, app->function()->indices(), ps, ineqs)) return;
                for (const auto& le : ineqs) {
                    if (le.lits.size() > 64) continue;
                    std::vector<std::pair<size_t, BigInt>> matched;
                    for (size_t k = 0; k < le.lits.size(); ++k) {
                        auto [ak, nk] = canon_lit(le.lits[k].first);
                        if (le.lits[k].second) nk = !nk;
                        auto it = lit_to_idx.find({ak, nk});
                        if (it != lit_to_idx.end()) matched.emplace_back(it->second, le.weights[k]);
                    }
                    for (size_t a = 0; a < matched.size(); ++a) {
                        for (size_t b = a + 1; b < matched.size(); ++b) {
                            if (matched[a].second + matched[b].second > le.rhs) {
                                add_edge(matched[a].first, matched[b].first);
                            }
                        }
                    }
                }
            }
        };

        for (Term* hf : s.get_assertions()) scan_hard(scan_hard, hf);

        std::vector<size_t> order;
        for (size_t i = 0; i < softs.size(); ++i) {
            if (!adj[i].empty()) order.push_back(i);
        }
        if (order.empty()) return false;
        std::sort(order.begin(), order.end(), [&](size_t a, size_t b) {
            if (adj[a].size() != adj[b].size()) return adj[a].size() > adj[b].size();
            return softs[a].weight > softs[b].weight;
        });

        std::vector<bool> used(softs.size(), false);
        std::vector<std::vector<size_t>> cliques;
        for (size_t seed : order) {
            if (used[seed]) continue;
            std::vector<size_t> clq{seed};
            used[seed] = true;
            std::vector<size_t> cands;
            for (size_t nb : adj[seed]) {
                if (!used[nb]) cands.push_back(nb);
            }
            std::sort(cands.begin(), cands.end(), [&](size_t a, size_t b) {
                if (adj[a].size() != adj[b].size()) return adj[a].size() > adj[b].size();
                return softs[a].weight > softs[b].weight;
            });
            for (size_t c : cands) {
                if (used[c]) continue;
                bool ok = true;
                for (size_t m : clq) {
                    if (!adj[c].count(m)) { ok = false; break; }
                }
                if (ok) { clq.push_back(c); used[c] = true; }
            }
            if (clq.size() >= 2) cliques.push_back(std::move(clq));
            else used[seed] = false;
        }
        if (cliques.empty()) return false;

        std::vector<SoftConstraint> next_softs;
        next_softs.reserve(softs.size());
        for (size_t i = 0; i < softs.size(); ++i) {
            if (!used[i]) next_softs.push_back(softs[i]);
        }
        for (auto& clq : cliques) {
            std::sort(clq.begin(), clq.end(), [&](size_t a, size_t b) {
                return softs[a].weight > softs[b].weight;
            });
            Rational prev_w = Rational::zero();
            for (size_t idx = clq.size(); idx-- > 0;) {
                const Rational& w = softs[clq[idx]].weight;
                Rational delta = w.sub(prev_w);
                if (!delta.is_zero()) {
                    if (!dual) {
                        base_cost = base_cost.add(delta.mul(Rational::value_of(static_cast<int64_t>(idx))));
                    }
                    std::vector<Term*> members;
                    members.reserve(idx + 1);
                    for (size_t j = 0; j <= idx; ++j) members.push_back(softs[clq[j]].formula);
                    Term* folded = (members.size() == 1)
                        ? members[0]
                        : (dual ? th.mk_and(members) : th.mk_or(members));
                    next_softs.push_back({folded, delta});
                }
                while (idx > 0 && softs[clq[idx - 1]].weight == w) --idx;
                prev_w = w;
            }
        }
        softs = std::move(next_softs);
        return true;
    };

    if (!run_pass(/*dual=*/false)) {
        (void)run_pass(/*dual=*/true);
    }
}

Totalizer::Totalizer(HelixSolver& s, const std::vector<Term*>& inputs, uint64_t& ctr)
    : solver(s), th(s.theory()), aux_ctr(ctr) {
    root = build(inputs, 0, inputs.size());
}


Term* Totalizer::output(size_t idx) {
    ensure_bound(idx + 1);
    return root->outputs[idx];
}

void Totalizer::ensure_bound(size_t bound) {
    if (!root) return;
    increase_node(root.get(), std::min(bound, root->num_inputs));
}

std::unique_ptr<Totalizer::Node> Totalizer::build(const std::vector<Term*>& inputs, size_t lo, size_t hi) {
    auto n = std::make_unique<Node>();
    size_t len = hi - lo;
    n->num_inputs = len;
    if (len == 1) {
        n->outputs.push_back(inputs[lo]);
        n->emitted_bound = 1;
        return n;
    }
    size_t mid = lo + len / 2;
    n->left = build(inputs, lo, mid);
    n->right = build(inputs, mid, hi);
    return n;
}

void Totalizer::increase_node(Node* n, size_t bound) {
    if (!n || bound <= n->emitted_bound || n->num_inputs <= 1) return;
    size_t target = std::min(bound, n->num_inputs);
    while (n->outputs.size() < target) {
        n->outputs.push_back(mk_fresh_bool(th, "@opt_tot_o_", aux_ctr));
    }
    size_t l_max = std::min(n->left->num_inputs, target);
    size_t r_max = std::min(n->right->num_inputs, target);
    increase_node(n->left.get(), l_max);
    increase_node(n->right.get(), r_max);

    for (size_t a = 0; a <= l_max; ++a) {
        for (size_t b = 0; b <= r_max; ++b) {
            size_t sum = a + b;
            if (sum == 0 || sum > target) continue;
            uint64_t key = (static_cast<uint64_t>(a) << 32) | static_cast<uint64_t>(b);
            if (!n->emitted_pairs.insert(key).second) continue;
            Term* out_lit = n->outputs[sum - 1];
            if (a > 0 && b == 0) {
                solver.assert_term(th.mk_implies(n->left->outputs[a - 1], out_lit));
            } else if (a == 0 && b > 0) {
                solver.assert_term(th.mk_implies(n->right->outputs[b - 1], out_lit));
            } else {
                solver.assert_term(th.mk_or(std::vector<Term*>{
                    th.mk_not(n->left->outputs[a - 1]),
                    th.mk_not(n->right->outputs[b - 1]),
                    out_lit,
                }));
            }
        }
    }
    n->emitted_bound = target;
}

void assert_soft_cost_le(HelixSolver& s,
                         const std::vector<SoftConstraint>& softs,
                         const Rational& bound,
                         bool use_bv_cost,
                         bool use_pb_cost) {
    Theory& th = s.theory();
    if (use_pb_cost) {
        s.assert_term(build_pb_cost_bound(th, softs, bound, false));
        return;
    }
    if (use_bv_cost) {
        s.assert_term(build_bv_cost_bound(th, softs, bound, false));
        return;
    }
    Term* cost_term = build_cost_term(th, softs);
    assert_cost_le(s, cost_term, bound);
}

bool fire_on_model(HelixSolver& s,
                   const MaxSmtConfig& cfg,
                   const MaxSmtResult& res,
                   bool& out_extra_added,
                   std::vector<Term*>* out_new_hard,
                   bool assert_into_solver) {
    out_extra_added = false;
    if (!cfg.on_model) return false;
    OptModelSnapshot snap;
    snap.available = true;
    snap.const_interps = res.const_model;
    snap.model_string = res.model_string;
    snap.func_interps = res.func_interps;
    snap.sort_universes = res.sort_universes;
    snap.div_zero_interps = res.div_zero_interps;
    snap.fp_partial_interps = res.fp_partial_interps;
    snap.unmaterialized_strings = res.unmaterialized_strings;
    cfg.on_model(snap);
    if (cfg.drain_extra_hard) {
        auto extra = cfg.drain_extra_hard();
        if (!extra.empty()) {
            const auto existing = s.get_assertions();
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen(existing.begin(), existing.end());
            bool added_new = false;
            for (Term* ef : extra) {
                if (seen.insert(ef).second) {
                    if (assert_into_solver) s.assert_term(ef);
                    if (out_new_hard) out_new_hard->push_back(ef);
                    added_new = true;
                }
            }
            if (added_new) {
                out_extra_added = true;
                return true;
            }
        }
    }
    return false;
}

void persist_extra_hard(HelixSolver& s, const std::vector<Term*>& persisted) {
    if (persisted.empty()) return;
    const auto existing = s.get_assertions();
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen(existing.begin(), existing.end());
    for (Term* ef : persisted) {
        if (seen.insert(ef).second) {
            s.assert_term(ef);
        }
    }
}

} // namespace maxsmt_detail

Term* build_bv_cost_bound(Theory& th,
                          const std::vector<SoftConstraint>& softs,
                          const Rational& bound,
                          bool strict) {
    maxsmt_detail::BvCostSum bv_cost(th, softs);
    return bv_cost.mk_bound(th, bound, strict);
}

} // namespace helix::opt
