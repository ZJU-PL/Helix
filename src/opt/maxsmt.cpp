#include "opt/maxsmt.hpp"
#include "logic/smtlib_constants.hpp"
#include "opt/optsmt.hpp"
#include "theory/fp/fp_rewriter.hpp"

#include <algorithm>
#include <functional>
#include <memory>
#include <unordered_map>
#include <unordered_set>

namespace helix::opt {

namespace {

inline std::string opt_reason_to_string(ReasonUnknown r) {
    switch (r) {
        case ReasonUnknown::NONE: return "";
        case ReasonUnknown::MEMOUT: return "memout";
        case ReasonUnknown::TIMEOUT: return "timeout";
        case ReasonUnknown::INCOMPLETE: return "incomplete";
        case ReasonUnknown::CANCELLED: return "cancelled";
        case ReasonUnknown::CRASHED: return "crashed";
        case ReasonUnknown::RESOURCE_OUT: return "resource out";
    }
    return "unknown";
}

} // namespace

void capture_solver_model(HelixSolver& s,
                          std::vector<std::pair<FunctionSymbol*, Term*>>& out_consts,
                          std::string& out_model_str,
                          std::vector<ModelBuilder::FuncInterpData>& out_fis,
                          std::vector<std::pair<Sort*, std::vector<Term*>>>& out_univs,
                          std::vector<ModelBuilder::DivZeroEntry>& out_dz,
                          std::vector<ModelBuilder::FpPartialEntry>& out_fp_partials) {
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

namespace {

struct BvCostSum {
    BigInt scale_lcm = BigInt::one();
    BigInt total_weight = BigInt::zero();
    uint32_t bw = 1;
    std::vector<Term*> pos_formulas;
    Term* sum_bv = nullptr;

    BvCostSum(Theory& th, const std::vector<SoftConstraint>& softs) {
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

    Term* mk_bound(Theory& th, const Rational& bound, bool strict) const {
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
};

bool solver_or_softs_has_fp(HelixSolver& s, const std::vector<SoftConstraint>& softs) {
    if (s.theory().has_logic() && s.theory().logic().name() != "ALL" &&
        s.theory().logic().is_floating_point()) {
        return true;
    }
    for (const auto& sc : softs) {
        if (term_contains_fp(sc.formula)) return true;
    }
    for (Term* a : s.get_assertions()) {
        if (term_contains_fp(a)) return true;
    }
    return false;
}

} // namespace

Term* build_bv_cost_bound(Theory& th,
                          const std::vector<SoftConstraint>& softs,
                          const Rational& bound,
                          bool strict) {
    BvCostSum bv_cost(th, softs);
    return bv_cost.mk_bound(th, bound, strict);
}

namespace {

struct ScopedPop {
    HelixSolver& s;
    bool active = true;
    explicit ScopedPop(HelixSolver& solver) : s(solver) { s.push(1); }
    ~ScopedPop() {
        if (active) s.pop(1);
    }
};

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
                      const std::vector<Term*>* orig_sels = nullptr) {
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
    Sort* s = all_int ? th.int_sort() : th.real_sort();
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

    // elim_01: fold true/false softs, merge duplicates, and cancel complementary pairs
    // (f, w1) + (not f, w2) -> min(w1, w2) into base_cost plus residual |w1 - w2|.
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

// Fast LP-relaxation lower bound for pure propositional CNF MaxSAT instances.
// Returns a sound lower bound (>= 0) on violation penalty of `softs`, or 0 if not applicable.
Rational compute_cnf_lp_lower_bound(HelixSolver& s, const std::vector<SoftConstraint>& softs) {
    if (softs.size() < 3) return Rational::zero();
    std::vector<Term*> hard = s.get_assertions();
    if (hard.empty() || hard.size() > 256) return Rational::zero();

    auto is_bool_atom = [](Term* t) {
        return t && t->is_application() && t->as_app()->num_params() == 0 &&
               t->sort()->is_bool_sort() && !t->is_constant() &&
               t->as_app()->function()->is_uninterpreted();
    };
    auto extract_clause = [&](Term* f, std::vector<std::pair<Term*, bool>>& out_cl) -> bool {
        out_cl.clear();
        bool neg = false;
        Term* core = strip_not(f, neg);
        if (is_bool_atom(core)) {
            out_cl.emplace_back(core, neg);
            return true;
        }
        if (!core || !core->is_application()) return false;
        auto* app = core->as_app();
        std::string_view nm = app->function()->name();
        if (!neg && nm == smtlib::OR) {
            for (Term* p : app->parameters()) {
                bool pn = false;
                Term* pa = strip_not(p, pn);
                if (!is_bool_atom(pa)) return false;
                out_cl.emplace_back(pa, pn);
            }
            return !out_cl.empty();
        }
        if (neg && nm == smtlib::AND) {
            for (Term* p : app->parameters()) {
                bool pn = false;
                Term* pa = strip_not(p, pn);
                if (!is_bool_atom(pa)) return false;
                out_cl.emplace_back(pa, !pn);
            }
            return !out_cl.empty();
        }
        return false;
    };

    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> var_ids;
    std::vector<std::vector<std::pair<size_t, bool>>> clauses;
    clauses.reserve(hard.size());
    std::vector<std::pair<Term*, bool>> tmp_cl;
    for (Term* hf : hard) {
        if (!extract_clause(hf, tmp_cl)) return Rational::zero();
        std::vector<std::pair<size_t, bool>> cids;
        cids.reserve(tmp_cl.size());
        for (const auto& [atom, neg] : tmp_cl) {
            auto [it, inserted] = var_ids.emplace(atom, var_ids.size());
            if (inserted && var_ids.size() > 128) return Rational::zero();
            cids.emplace_back(it->second, neg);
        }
        clauses.push_back(std::move(cids));
    }

    struct SoftLit {
        size_t vid;
        bool neg;
        Rational w;
    };
    std::vector<SoftLit> slits;
    slits.reserve(softs.size());
    bool all_int = true;
    for (const auto& sc : softs) {
        bool neg = false;
        Term* atom = strip_not(sc.formula, neg);
        if (!is_bool_atom(atom)) return Rational::zero();
        auto [it, inserted] = var_ids.emplace(atom, var_ids.size());
        if (inserted && var_ids.size() > 128) return Rational::zero();
        if (!sc.weight.is_integral()) all_int = false;
        slits.push_back({it->second, neg, sc.weight});
    }

    // Build continuous LP relaxation: 0 <= r_i <= 1, clause sum >= 1, maximize -penalty.
    HelixSolver lp;
    lp.set_option(":print-success", false);
    lp.set_option(":produce-models", true);
    lp.set_option(":diff-logic-fast", false);
    lp.set_option(":core-preproc", false);
    lp.theory().set_logic(Logics::all_logic());
    Theory& lth = lp.theory();
    Sort* R = lth.real_sort();
    Sort* r2[2] = {R, R};
    Term* zero = lth.constant(Rational::zero(), R);
    Term* one = lth.constant(Rational::one(), R);

    std::vector<Term*> rvars;
    rvars.reserve(var_ids.size());
    for (size_t i = 0; i < var_ids.size(); ++i) {
        Term* rv = lth.term(lth.declare_fun("r" + std::to_string(i), {}, R));
        lp.assert_term(lth.term(lth.get_function(smtlib::GEQ, r2), rv, zero));
        lp.assert_term(lth.term(lth.get_function(smtlib::LEQ, r2), rv, one));
        rvars.push_back(rv);
    }
    for (const auto& cl : clauses) {
        std::vector<Term*> terms;
        terms.reserve(cl.size());
        for (const auto& [vid, neg] : cl) {
            terms.push_back(neg ? lth.term(lth.get_function(smtlib::MINUS, r2), one, rvars[vid]) : rvars[vid]);
        }
        Term* lhs = terms.size() == 1 ? terms[0] : lth.term(lth.get_function(smtlib::PLUS, r2), terms);
        lp.assert_term(lth.term(lth.get_function(smtlib::GEQ, r2), lhs, one));
    }

    // Objective variable: obj = sum w_i * (satisfied_i - 1) = -penalty.
    std::vector<Term*> oterms;
    oterms.reserve(slits.size());
    for (const auto& sl : slits) {
        Term* sat_r = sl.neg
            ? lth.term(lth.get_function(smtlib::MINUS, r2), one, rvars[sl.vid])
            : rvars[sl.vid];
        Term* viol = lth.term(lth.get_function(smtlib::MINUS, r2), sat_r, one);
        oterms.push_back(lth.term(lth.get_function(smtlib::MUL, r2), lth.constant(sl.w, R), viol));
    }
    Term* obj_expr = oterms.size() == 1 ? oterms[0] : lth.term(lth.get_function(smtlib::PLUS, r2), oterms);
    Term* obj_var = lth.term(lth.declare_fun("lp_obj", {}, R));
    lp.assert_term(lth.mk_eq(obj_var, obj_expr));

    OptSmtResult or_res = optimize_objective(lp, obj_var, true, {}, false, true);
    if (or_res.status != LBool::SAT || !or_res.upper.is_finite()) return Rational::zero();
    Rational lb = or_res.upper.finite.negate();
    if (lb.is_negative() || lb.is_zero()) return Rational::zero();
    return all_int ? lb.ceil() : lb;
}

// Lazy balanced binary-tree Totalizer encoding `sum(inputs) >= k` (outputs[k-1]).
// Only emits forward implication clauses `L[a] & R[b] => O[a+b+1]` lazily as `bound` grows.
struct Totalizer {
    struct Node {
        std::unique_ptr<Node> left;
        std::unique_ptr<Node> right;
        std::vector<Term*> outputs; // outputs[j] represents "at least j+1 inputs are TRUE"
        size_t num_inputs = 0;
        size_t emitted_bound = 0;
        std::unordered_set<uint64_t> emitted_pairs;
    };

    HelixSolver& solver;
    Theory& th;
    uint64_t& aux_ctr;
    std::unique_ptr<Node> root;

    Totalizer(HelixSolver& s, const std::vector<Term*>& inputs, uint64_t& ctr)
        : solver(s), th(s.theory()), aux_ctr(ctr) {
        root = build(inputs, 0, inputs.size());
    }

    size_t size() const noexcept { return root ? root->num_inputs : 0; }

    Term* output(size_t idx) {
        ensure_bound(idx + 1);
        return root->outputs[idx];
    }

    void ensure_bound(size_t bound) {
        if (!root) return;
        size_t clamped = std::min(bound, root->num_inputs);
        increase_node(root.get(), clamped);
    }

private:
    std::unique_ptr<Node> build(const std::vector<Term*>& inputs, size_t lo, size_t hi) {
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

    void increase_node(Node* n, size_t bound) {
        if (!n || bound <= n->emitted_bound || n->num_inputs <= 1) return;
        size_t target = std::min(bound, n->num_inputs);
        while (n->outputs.size() < target) {
            n->outputs.push_back(mk_fresh_bool(th, "@tot_o_", aux_ctr));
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
};

// Lightweight subset trimming for small-to-medium cores; also harvests free SAT models
// whenever dropping a necessary literal yields a feasible assignment!
std::vector<Term*> trim_core(HelixSolver& s,
                             std::vector<Term*> core,
                             const std::vector<SoftConstraint>& softs,
                             bool& have_model,
                             Rational& upper,
                             MaxSmtResult& res,
                             bool enable_rotate,
                             const std::vector<Term*>* orig_sels = nullptr) {
    if (core.size() <= 2 || core.size() > 12) return core;
    std::vector<Term*> trial;
    trial.reserve(core.size());
    size_t i = 0;
    uint32_t budget = enable_rotate ? 16 : 12;
    while (i < core.size() && core.size() > 1 && budget > 0) {
        trial.clear();
        for (size_t j = 0; j < core.size(); ++j) {
            if (j != i) trial.push_back(core[j]);
        }
        --budget;
        LBool r = s.check_sat_assuming(trial);
        if (r == LBool::UNSAT) {
            core = trial;
        } else {
            if (enable_rotate && r == LBool::SAT) {
                Rational cur = eval_penalty(s, softs, orig_sels);
                if (!have_model || cur < upper) {
                    upper = cur;
                    have_model = true;
                    capture_solver_model(s, res.const_model, res.model_string,
                                         res.func_interps, res.sort_universes, res.div_zero_interps,
                                         res.fp_partial_interps);
                }
            }
            ++i;
        }
    }
    return core;
}

template <typename ActiveVec>
bool max_weight_below(const ActiveVec& active, bool has_cap, const Rational& cap, Rational& out) {
    bool found = false;
    for (const auto& a : active) {
        if (has_cap && !(a.weight < cap)) continue;
        if (!found || a.weight > out) {
            out = a.weight;
            found = true;
        }
    }
    return found;
}

template <typename ActiveVec>
Rational min_weight_of(const ActiveVec& active) {
    Rational m = active[0].weight;
    for (size_t i = 1; i < active.size(); ++i) {
        if (active[i].weight < m) m = active[i].weight;
    }
    return m;
}

void assert_soft_cost_le(HelixSolver& s,
                         const std::vector<SoftConstraint>& softs,
                         const Rational& bound,
                         bool use_bv_cost) {
    Theory& th = s.theory();
    if (use_bv_cost) {
        s.assert_term(build_bv_cost_bound(th, softs, bound, false));
        return;
    }
    Term* cost_term = build_cost_term(th, softs);
    assert_cost_le(s, cost_term, bound);
}

MaxSmtResult solve_linear(HelixSolver& s,
                          const std::vector<SoftConstraint>& softs,
                          bool commit_optimal,
                          bool use_bv_cost) {
    MaxSmtResult res;
    Theory& th = s.theory();
    Rational best = Rational::zero();
    bool have_model = false;
    uint64_t aux_ctr = 0;

    {
        ScopedPop scope(s);
        bool any_unver = false;
        for (const auto& sc : softs) {
            if (contains_unverifiable_term(sc.formula)) {
                any_unver = true;
                break;
            }
        }
        std::vector<Term*> orig_sels;
        std::vector<SoftConstraint> sel_softs;
        if (any_unver) {
            orig_sels.reserve(softs.size());
            sel_softs.reserve(softs.size());
            for (const auto& sc : softs) {
                if (contains_unverifiable_term(sc.formula)) {
                    Term* r = mk_fresh_bool(th, "@lin_r_", aux_ctr);
                    s.assert_term(th.mk_implies(r, sc.formula));
                    orig_sels.push_back(r);
                    sel_softs.push_back({r, sc.weight});
                } else {
                    orig_sels.push_back(sc.formula);
                    sel_softs.push_back(sc);
                }
            }
        }
        const auto& active_softs = any_unver ? sel_softs : softs;
        Term* cost_term = use_bv_cost ? nullptr : build_cost_term(th, active_softs);
        std::unique_ptr<BvCostSum> bv_cost = use_bv_cost
            ? std::make_unique<BvCostSum>(th, active_softs)
            : nullptr;
        const std::vector<Term*>* sel_ptr = any_unver ? &orig_sels : nullptr;
        while (true) {
            LBool r = s.check_sat();
            if (r == LBool::UNKNOWN) {
                if (!have_model) {
                    res.status = LBool::UNKNOWN;
                    res.reason_unknown = opt_reason_to_string(s.reason_unknown());
                    return res;
                }
                res.status = LBool::UNKNOWN;
                res.lower = OptValue::zero();
                res.upper = OptValue::from_rational(best);
                res.reason_unknown = opt_reason_to_string(s.reason_unknown());
                return res;
            }
            if (r == LBool::UNSAT) {
                if (!have_model) {
                    res.status = LBool::UNSAT;
                    return res;
                }
                res.status = LBool::SAT;
                res.lower = OptValue::from_rational(best);
                res.upper = OptValue::from_rational(best);
                break;
            }
            Rational cur = eval_penalty(s, softs, sel_ptr);
            if (have_model && !(cur < best)) {
                res.status = LBool::UNKNOWN;
                res.lower = OptValue::zero();
                res.upper = OptValue::from_rational(best);
                res.reason_unknown = "linear MaxSMT progress stalled";
                return res;
            }
            best = cur;
            have_model = true;
            capture_solver_model(s, res.const_model, res.model_string,
                                 res.func_interps, res.sort_universes, res.div_zero_interps,
                                 res.fp_partial_interps);
            if (best.is_zero()) {
                res.status = LBool::SAT;
                res.lower = OptValue::zero();
                res.upper = OptValue::zero();
                break;
            }
            if (use_bv_cost) {
                s.assert_term(bv_cost->mk_bound(th, best, true));
            } else {
                assert_cost_lt(s, cost_term, best);
            }
        }
    }

    if (commit_optimal && res.status == LBool::SAT) {
        assert_soft_cost_le(s, softs, best, use_bv_cost);
    }
    return res;
}

// Stratified core-guided MaxRes with disjoint-core batching and lightweight core trimming.
MaxSmtResult solve_maxres(HelixSolver& s,
                          const std::vector<SoftConstraint>& softs,
                          bool commit_optimal,
                          const MaxSmtConfig& cfg,
                          bool use_bv_cost) {
    MaxSmtResult res;
    Theory& th = s.theory();

    struct ActiveSoft {
        Term* lit = nullptr;
        Rational weight;
    };

    Rational core_lower = Rational::zero();
    const Rational lp_lower = cfg.lp_relaxation ? compute_cnf_lp_lower_bound(s, softs) : Rational::zero();
    auto best_lb = [&]() { return core_lower > lp_lower ? core_lower : lp_lower; };
    Rational upper = Rational::zero();
    bool have_model = false;
    uint64_t aux_ctr = 0;

    std::vector<ActiveSoft> active;
    active.reserve(softs.size());
    std::vector<Term*> orig_sels;
    orig_sels.reserve(softs.size());

    {
        ScopedPop scope(s);

        for (const auto& sc : softs) {
            upper = upper.add(sc.weight);
            Term* r = mk_fresh_bool(th, "@maxres_r_", aux_ctr);
            s.assert_term(th.mk_implies(r, sc.formula));
            orig_sels.push_back(r);
            active.push_back({r, sc.weight});
        }

        Rational cur_weight = Rational::zero();
        bool stratified = max_weight_below(active, false, Rational::zero(), cur_weight);

        while (!active.empty()) {
            if (have_model && best_lb() >= upper) {
                res.status = LBool::SAT;
                res.lower = OptValue::from_rational(upper);
                res.upper = OptValue::from_rational(upper);
                break;
            }

            if (stratified) {
                Rational min_w = min_weight_of(active);
                if (cur_weight < min_w) cur_weight = min_w;
            }

            // Collect soft assumptions at or above the current stratification tier.
            std::vector<size_t> tier_indices;
            std::vector<Term*> tier_assumps;
            tier_indices.reserve(active.size());
            tier_assumps.reserve(active.size());
            for (size_t i = 0; i < active.size(); ++i) {
                if (!stratified || !(active[i].weight < cur_weight)) {
                    tier_indices.push_back(i);
                    tier_assumps.push_back(active[i].lit);
                }
            }
            if (tier_assumps.empty()) {
                if (!max_weight_below(active, true, cur_weight, cur_weight)) {
                    stratified = false;
                }
                continue;
            }

            // Disjoint core batching: harvest multiple disjoint cores within this tier before transforming.
            std::vector<std::vector<Term*>> batch_cores;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> blocked_lits;
            bool aborted = false;

            while (true) {
                std::vector<Term*> assumps;
                assumps.reserve(tier_assumps.size());
                for (Term* t : tier_assumps) {
                    if (!blocked_lits.count(t)) assumps.push_back(t);
                }
                if (assumps.empty()) break;

                LBool r = s.check_sat_assuming(assumps);
                if (r == LBool::UNKNOWN) {
                    if (!have_model) {
                        res.status = LBool::UNKNOWN;
                        res.reason_unknown = opt_reason_to_string(s.reason_unknown());
                        return res;
                    }
                    res.status = LBool::UNKNOWN;
                    res.lower = OptValue::from_rational(best_lb());
                    res.upper = OptValue::from_rational(upper);
                    res.reason_unknown = opt_reason_to_string(s.reason_unknown());
                    return res;
                }
                if (r == LBool::SAT) {
                    Rational cur = eval_penalty(s, softs, &orig_sels);
                    if (assumps.size() == active.size() && core_lower < cur) {
                        cur = core_lower;
                    }
                    if (!have_model || cur < upper) {
                        upper = cur;
                        have_model = true;
                        capture_solver_model(s, res.const_model, res.model_string,
                                             res.func_interps, res.sort_universes, res.div_zero_interps,
                                             res.fp_partial_interps);
                    }
                    if (have_model && best_lb() >= upper) {
                        res.status = LBool::SAT;
                        res.lower = OptValue::from_rational(upper);
                        res.upper = OptValue::from_rational(upper);
                        aborted = true;
                        break;
                    }
                    if (batch_cores.empty()) {
                        // All literals in this tier are simultaneously satisfiable.
                        if (assumps.size() == active.size()) {
                            res.status = LBool::SAT;
                            res.lower = OptValue::from_rational(core_lower);
                            res.upper = OptValue::from_rational(core_lower);
                            aborted = true;
                        } else {
                            Rational next_w;
                            if (max_weight_below(active, true, cur_weight, next_w)) {
                                cur_weight = next_w;
                            } else {
                                res.status = LBool::SAT;
                                res.lower = OptValue::from_rational(upper);
                                res.upper = OptValue::from_rational(upper);
                                aborted = true;
                            }
                        }
                    }
                    break;
                }

                // UNSAT: extract core and optionally trim small cores.
                std::vector<Term*> core = s.get_unsat_assumptions();
                if (core.empty()) {
                    res.status = LBool::UNSAT;
                    return res;
                }
                if (core.size() > 2 && core.size() <= 12) {
                    core = trim_core(s, std::move(core), softs, have_model, upper, res, cfg.enable_core_rotate, &orig_sels);
                }
                if (have_model && best_lb() >= upper) {
                    res.status = LBool::SAT;
                    res.lower = OptValue::from_rational(upper);
                    res.upper = OptValue::from_rational(upper);
                    aborted = true;
                    break;
                }
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
                std::vector<Term*> dedup;
                for (Term* ct : core) {
                    if (seen.insert(ct).second) {
                        dedup.push_back(ct);
                        blocked_lits.insert(ct);
                    }
                }
                batch_cores.push_back(std::move(dedup));
                // Hard cap per round to keep solving responsive on dense formulas.
                if (batch_cores.size() >= 64) break;
            }

            if (aborted && res.status == LBool::SAT) break;
            if (batch_cores.empty()) continue;

            // Transform every harvested disjoint core via exact MaxRes compensation.
            std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> lit_to_idx;
            auto rebuild_map = [&]() {
                lit_to_idx.clear();
                lit_to_idx.reserve(active.size() * 2 + 1);
                for (size_t i = 0; i < active.size(); ++i) lit_to_idx[active[i].lit] = i;
            };
            rebuild_map();

            for (const auto& core_lits : batch_cores) {
                std::vector<size_t> core_idxs;
                core_idxs.reserve(core_lits.size());
                for (Term* ct : core_lits) {
                    auto it = lit_to_idx.find(ct);
                    if (it != lit_to_idx.end()) core_idxs.push_back(it->second);
                }
                if (core_idxs.empty()) continue;

                if (core_idxs.size() == 1) {
                    size_t ci = core_idxs[0];
                    core_lower = core_lower.add(active[ci].weight);
                    active.erase(active.begin() + static_cast<ptrdiff_t>(ci));
                    rebuild_map();
                    continue;
                }

                Rational w_min = active[core_idxs[0]].weight;
                for (size_t i = 1; i < core_idxs.size(); ++i) {
                    if (active[core_idxs[i]].weight < w_min) {
                        w_min = active[core_idxs[i]].weight;
                    }
                }
                core_lower = core_lower.add(w_min);

                std::vector<Term*> lits;
                lits.reserve(core_idxs.size());
                for (size_t ci : core_idxs) {
                    lits.push_back(active[ci].lit);
                    active[ci].weight = active[ci].weight.sub(w_min);
                }

                std::sort(core_idxs.begin(), core_idxs.end(), std::greater<size_t>());
                for (size_t ci : core_idxs) {
                    if (active[ci].weight.is_zero()) {
                        active.erase(active.begin() + static_cast<ptrdiff_t>(ci));
                    }
                }

                // Narodytska & Bacchus 2014 compensation clauses.
                Term* prev_q = lits[0];
                for (size_t j = 1; j < lits.size(); ++j) {
                    Term* dj = mk_fresh_bool(th, "@maxres_d_", aux_ctr);
                    s.assert_term(th.mk_implies(dj, th.mk_or(std::vector<Term*>{lits[j], prev_q})));
                    active.push_back({dj, w_min});
                    if (j + 1 < lits.size()) {
                        Term* next_q = mk_fresh_bool(th, "@maxres_q_", aux_ctr);
                        s.assert_term(th.mk_implies(next_q, prev_q));
                        s.assert_term(th.mk_implies(next_q, lits[j]));
                        s.assert_term(th.mk_or(std::vector<Term*>{th.mk_not(prev_q), th.mk_not(lits[j]), next_q}));
                        prev_q = next_q;
                    }
                }
                rebuild_map();
            }
        }

        if (res.status != LBool::SAT && res.status != LBool::UNSAT) {
            if (have_model && best_lb() >= upper) {
                res.status = LBool::SAT;
                res.lower = OptValue::from_rational(upper);
                res.upper = OptValue::from_rational(upper);
            } else if (active.empty()) {
                LBool fr = s.check_sat();
                if (fr == LBool::SAT) {
                    Rational cur = eval_penalty(s, softs, &orig_sels);
                    if (core_lower < cur) cur = core_lower;
                    capture_solver_model(s, res.const_model, res.model_string,
                                         res.func_interps, res.sort_universes, res.div_zero_interps,
                                         res.fp_partial_interps);
                    res.status = LBool::SAT;
                    res.lower = OptValue::from_rational(cur);
                    res.upper = OptValue::from_rational(cur);
                } else {
                    res.status = fr;
                    if (fr == LBool::UNKNOWN) res.reason_unknown = opt_reason_to_string(s.reason_unknown());
                }
            }
        }
    }

    if (commit_optimal && res.status == LBool::SAT) {
        assert_soft_cost_le(s, softs, res.upper.finite, use_bv_cost);
    }
    return res;
}

// Stratified RC2 (Ignatiev, Morgado, Marques-Silva 2019) using lazy balanced Totalizers.
MaxSmtResult solve_rc2(HelixSolver& s,
                       const std::vector<SoftConstraint>& softs,
                       bool commit_optimal,
                       const MaxSmtConfig& cfg,
                       bool use_bv_cost) {
    MaxSmtResult res;
    Theory& th = s.theory();

    struct ActiveSoft {
        Term* lit = nullptr;     // assumption literal (must be TRUE to avoid penalty)
        Rational weight;
        Totalizer* tot = nullptr; // non-null if lit == not tot->output(out_idx)
        size_t out_idx = 0;
    };

    Rational core_lower = Rational::zero();
    const Rational lp_lower = cfg.lp_relaxation ? compute_cnf_lp_lower_bound(s, softs) : Rational::zero();
    auto best_lb = [&]() { return core_lower > lp_lower ? core_lower : lp_lower; };
    Rational upper = Rational::zero();
    bool have_model = false;
    uint64_t aux_ctr = 0;

    std::vector<std::unique_ptr<Totalizer>> totalizers;
    std::vector<ActiveSoft> active;
    active.reserve(softs.size());
    std::vector<Term*> orig_sels;
    orig_sels.reserve(softs.size());

    {
        ScopedPop scope(s);

        for (const auto& sc : softs) {
            upper = upper.add(sc.weight);
            Term* r = mk_fresh_bool(th, "@rc2_r_", aux_ctr);
            s.assert_term(th.mk_implies(r, sc.formula));
            orig_sels.push_back(r);
            active.push_back({r, sc.weight, nullptr, 0});
        }

        Rational cur_weight = Rational::zero();
        bool stratified = max_weight_below(active, false, Rational::zero(), cur_weight);

        while (!active.empty()) {
            if (have_model && best_lb() >= upper) {
                res.status = LBool::SAT;
                res.lower = OptValue::from_rational(upper);
                res.upper = OptValue::from_rational(upper);
                break;
            }

            if (stratified) {
                Rational min_w = min_weight_of(active);
                if (cur_weight < min_w) cur_weight = min_w;
            }

            std::vector<Term*> assumps;
            assumps.reserve(active.size());
            for (const auto& a : active) {
                if (!stratified || !(a.weight < cur_weight)) {
                    assumps.push_back(a.lit);
                }
            }
            if (assumps.empty()) {
                if (!max_weight_below(active, true, cur_weight, cur_weight)) {
                    stratified = false;
                }
                continue;
            }

            LBool r = s.check_sat_assuming(assumps);
            if (r == LBool::UNKNOWN) {
                if (!have_model) {
                    res.status = LBool::UNKNOWN;
                    res.reason_unknown = opt_reason_to_string(s.reason_unknown());
                    return res;
                }
                res.status = LBool::UNKNOWN;
                res.lower = OptValue::from_rational(best_lb());
                res.upper = OptValue::from_rational(upper);
                res.reason_unknown = opt_reason_to_string(s.reason_unknown());
                return res;
            }
            if (r == LBool::SAT) {
                Rational cur = eval_penalty(s, softs, &orig_sels);
                if (assumps.size() == active.size() && core_lower < cur) {
                    cur = core_lower;
                }
                if (!have_model || cur < upper) {
                    upper = cur;
                    have_model = true;
                    capture_solver_model(s, res.const_model, res.model_string,
                                         res.func_interps, res.sort_universes, res.div_zero_interps,
                                         res.fp_partial_interps);
                }
                if ((have_model && best_lb() >= upper) || assumps.size() == active.size()) {
                    const Rational opt_c = (assumps.size() == active.size() && core_lower < upper) ? core_lower : upper;
                    res.status = LBool::SAT;
                    res.lower = OptValue::from_rational(opt_c);
                    res.upper = OptValue::from_rational(opt_c);
                    break;
                }
                Rational next_w;
                if (max_weight_below(active, true, cur_weight, next_w)) {
                    cur_weight = next_w;
                } else {
                    res.status = LBool::SAT;
                    res.lower = OptValue::from_rational(upper);
                    res.upper = OptValue::from_rational(upper);
                    break;
                }
                continue;
            }

            std::vector<Term*> core = s.get_unsat_assumptions();
            if (core.empty()) {
                res.status = LBool::UNSAT;
                return res;
            }
            if (core.size() > 2 && core.size() <= 12) {
                core = trim_core(s, std::move(core), softs, have_model, upper, res, cfg.enable_core_rotate, &orig_sels);
            }
            if (have_model && best_lb() >= upper) {
                res.status = LBool::SAT;
                res.lower = OptValue::from_rational(upper);
                res.upper = OptValue::from_rational(upper);
                break;
            }

            std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> lit_to_idx;
            lit_to_idx.reserve(active.size() * 2 + 1);
            for (size_t i = 0; i < active.size(); ++i) lit_to_idx[active[i].lit] = i;

            std::vector<size_t> core_idxs;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
            for (Term* ct : core) {
                if (!seen.insert(ct).second) continue;
                auto it = lit_to_idx.find(ct);
                if (it != lit_to_idx.end()) core_idxs.push_back(it->second);
            }
            if (core_idxs.empty()) {
                res.status = LBool::UNSAT;
                return res;
            }

            Rational w_min = active[core_idxs[0]].weight;
            for (size_t i = 1; i < core_idxs.size(); ++i) {
                if (active[core_idxs[i]].weight < w_min) w_min = active[core_idxs[i]].weight;
            }
            core_lower = core_lower.add(w_min);

            // Snapshot core metadata before mutating `active`.
            struct CoreItem {
                Term* lit;
                Totalizer* tot;
                size_t out_idx;
            };
            std::vector<CoreItem> items;
            items.reserve(core_idxs.size());
            for (size_t ci : core_idxs) {
                items.push_back({active[ci].lit, active[ci].tot, active[ci].out_idx});
                active[ci].weight = active[ci].weight.sub(w_min);
            }

            std::sort(core_idxs.begin(), core_idxs.end(), std::greater<size_t>());
            for (size_t ci : core_idxs) {
                if (active[ci].weight.is_zero()) {
                    active.erase(active.begin() + static_cast<ptrdiff_t>(ci));
                }
            }

            // Relax every totalizer output that participated in the core (O[k] -> O[k+1]).
            for (const auto& ci : items) {
                if (ci.tot && ci.out_idx + 1 < ci.tot->size()) {
                    size_t next_idx = ci.out_idx + 1;
                    Term* relaxed = th.mk_not(ci.tot->output(next_idx));
                    // Merge into existing active entry for the same relaxed literal if present.
                    bool merged = false;
                    for (auto& a : active) {
                        if (a.lit == relaxed) {
                            a.weight = a.weight.add(w_min);
                            merged = true;
                            break;
                        }
                    }
                    if (!merged) {
                        active.push_back({relaxed, w_min, ci.tot, next_idx});
                    }
                }
            }

            // For multi-literal cores, introduce a lazy balanced Totalizer over violated literals.
            if (items.size() >= 2) {
                std::vector<Term*> violated;
                violated.reserve(items.size());
                for (const auto& ci : items) violated.push_back(th.mk_not(ci.lit));
                auto tot = std::make_unique<Totalizer>(s, violated, aux_ctr);
                Term* next_assump = th.mk_not(tot->output(1)); // sum(violated) <= 1
                Totalizer* raw_tot = tot.get();
                totalizers.push_back(std::move(tot));
                active.push_back({next_assump, w_min, raw_tot, 1});
            }
        }

        if (res.status != LBool::SAT && res.status != LBool::UNSAT) {
            if (have_model && best_lb() >= upper) {
                res.status = LBool::SAT;
                res.lower = OptValue::from_rational(upper);
                res.upper = OptValue::from_rational(upper);
            } else if (active.empty()) {
                LBool fr = s.check_sat();
                if (fr == LBool::SAT) {
                    Rational cur = eval_penalty(s, softs, &orig_sels);
                    if (core_lower < cur) cur = core_lower;
                    capture_solver_model(s, res.const_model, res.model_string,
                                         res.func_interps, res.sort_universes, res.div_zero_interps,
                                         res.fp_partial_interps);
                    res.status = LBool::SAT;
                    res.lower = OptValue::from_rational(cur);
                    res.upper = OptValue::from_rational(cur);
                } else {
                    res.status = fr;
                    if (fr == LBool::UNKNOWN) res.reason_unknown = opt_reason_to_string(s.reason_unknown());
                }
            }
        }
    }

    if (commit_optimal && res.status == LBool::SAT) {
        assert_soft_cost_le(s, softs, res.upper.finite, use_bv_cost);
    }
    return res;
}

MaxSmtResult solve_engine(HelixSolver& s,
                          const std::vector<SoftConstraint>& softs,
                          std::string_view engine,
                          bool commit_optimal,
                          const MaxSmtConfig& cfg,
                          bool use_bv_cost) {
    if (engine == "linear") return solve_linear(s, softs, commit_optimal, use_bv_cost);
    if (engine == "rc2") return solve_rc2(s, softs, commit_optimal, cfg, use_bv_cost);
    return solve_maxres(s, softs, commit_optimal, cfg, use_bv_cost);
}

// Lexicographic decomposition (maxlex): when a weight tier strictly dominates the sum
// of all strictly lower tiers, solve higher tiers first and commit their exact optimal cost.
bool try_solve_maxlex(HelixSolver& s,
                      const std::vector<SoftConstraint>& softs,
                      std::string_view engine,
                      const MaxSmtConfig& cfg,
                      bool use_bv_cost,
                      MaxSmtResult& out) {
    if (softs.size() < 2) return false;
    std::vector<Rational> weights;
    weights.reserve(softs.size());
    for (const auto& sc : softs) weights.push_back(sc.weight);
    std::sort(weights.begin(), weights.end(), std::greater<Rational>());
    weights.erase(std::unique(weights.begin(), weights.end()), weights.end());
    if (weights.size() < 2) return false;

    std::vector<Rational> tier_sum(weights.size(), Rational::zero());
    for (const auto& sc : softs) {
        for (size_t t = 0; t < weights.size(); ++t) {
            if (sc.weight == weights[t]) {
                tier_sum[t] = tier_sum[t].add(sc.weight);
                break;
            }
        }
    }
    std::vector<Rational> suffix(weights.size(), Rational::zero());
    for (size_t t = weights.size(); t-- > 1;) {
        suffix[t - 1] = suffix[t].add(tier_sum[t]);
    }

    // Partition into strictly dominating blocks: a split after tier t is exact iff EVERY
    // nonzero cost difference within the block exceeds suffix[t]. For integral weights that
    // holds whenever gcd(weights[0..t]) > suffix[t] (and for equal rational weights, w_t > suffix[t]).
    std::vector<std::vector<SoftConstraint>> blocks;
    std::vector<SoftConstraint> cur_block;
    bool cur_all_int = true;
    BigInt cur_gcd(0);
    bool cur_single_tier = true;
    for (size_t t = 0; t < weights.size(); ++t) {
        if (!cur_block.empty()) cur_single_tier = false;
        if (weights[t].is_integral()) {
            BigInt wi = weights[t].numerator().abs();
            cur_gcd = cur_gcd.is_zero() ? wi : BigInt::gcd(cur_gcd, wi);
        } else {
            cur_all_int = false;
        }
        for (const auto& sc : softs) {
            if (sc.weight == weights[t]) cur_block.push_back(sc);
        }
        bool can_split = false;
        if (t + 1 < weights.size()) {
            if (cur_single_tier) {
                can_split = (weights[t] > suffix[t]);
            } else if (cur_all_int && !cur_gcd.is_zero()) {
                can_split = (Rational::value_of(cur_gcd) > suffix[t]);
            }
        }
        if (can_split) {
            blocks.push_back(std::move(cur_block));
            cur_block.clear();
            cur_all_int = true;
            cur_gcd = BigInt(0);
            cur_single_tier = true;
        }
    }
    if (blocks.empty()) return false; // no strict lexicographic dominance
    if (!cur_block.empty()) blocks.push_back(std::move(cur_block));

    Rational total_cost = Rational::zero();
    ScopedPop sc(s);
    MaxSmtConfig sub_cfg = cfg;
    sub_cfg.maxlex_enable = false;
    for (size_t b = 0; b < blocks.size(); ++b) {
        bool is_last = (b + 1 == blocks.size());
        MaxSmtResult br = solve_engine(s, blocks[b], engine, false, sub_cfg, use_bv_cost);
        if (br.status == LBool::UNSAT) {
            out = br;
            return true;
        }
        if (br.status == LBool::UNKNOWN) {
            out = br;
            out.lower = OptValue::from_rational(total_cost.add(br.lower.finite));
            out.upper = OptValue::pos_inf();
            return true;
        }
        if (!is_last) {
            Rational block_sum = Rational::zero();
            for (const auto& sc_item : blocks[b]) block_sum = block_sum.add(sc_item.weight);
            if (br.upper.finite < block_sum) {
                assert_soft_cost_le(s, blocks[b], br.upper.finite, use_bv_cost);
            }
        }
        total_cost = total_cost.add(br.upper.finite);
        out.const_model = std::move(br.const_model);
        out.model_string = std::move(br.model_string);
        out.func_interps = std::move(br.func_interps);
        out.sort_universes = std::move(br.sort_universes);
        out.div_zero_interps = std::move(br.div_zero_interps);
        out.fp_partial_interps = std::move(br.fp_partial_interps);
    }
    out.status = LBool::SAT;
    out.lower = OptValue::from_rational(total_cost);
    out.upper = OptValue::from_rational(total_cost);
    return true;
}

} // namespace

MaxSmtResult solve_maxsmt(HelixSolver& base_solver,
                          const std::vector<SoftConstraint>& raw_softs,
                          std::string_view engine,
                          bool commit_optimal,
                          const OptValue* max_cost_bound,
                          const MaxSmtConfig& cfg) {
    Rational base_cost = Rational::zero();
    const bool use_bv_cost = solver_or_softs_has_fp(base_solver, raw_softs);
    auto softs = merge_softs(base_solver.theory(), raw_softs, cfg.elim_01, base_cost);
    auto finish = [&](MaxSmtResult res) {
        if (res.status == LBool::SAT) {
            res.lower = OptValue::from_rational(res.lower.finite.add(base_cost));
            res.upper = OptValue::from_rational(res.upper.finite.add(base_cost));
            if (commit_optimal) {
                assert_soft_cost_le(base_solver, raw_softs, res.upper.finite, use_bv_cost);
            }
        } else if (res.status == LBool::UNKNOWN && !base_cost.is_zero()) {
            if (res.lower.is_finite()) res.lower = OptValue::from_rational(res.lower.finite.add(base_cost));
            if (res.upper.is_finite()) res.upper = OptValue::from_rational(res.upper.finite.add(base_cost));
        }
        return res;
    };

    if (softs.empty()) {
        MaxSmtResult res;
        LBool r = base_solver.check_sat();
        res.status = r;
        if (r == LBool::SAT) {
            res.lower = OptValue::zero();
            res.upper = OptValue::zero();
            capture_solver_model(base_solver, res.const_model, res.model_string,
                                 res.func_interps, res.sort_universes, res.div_zero_interps,
                                 res.fp_partial_interps);
        } else if (r == LBool::UNKNOWN) {
            res.reason_unknown = opt_reason_to_string(base_solver.reason_unknown());
        }
        return finish(std::move(res));
    }

    if (max_cost_bound && max_cost_bound->is_finite()) {
        ScopedPop sc(base_solver);
        assert_soft_cost_le(base_solver, raw_softs, max_cost_bound->finite, use_bv_cost);
        MaxSmtResult r;
        if (cfg.maxlex_enable && try_solve_maxlex(base_solver, softs, engine, cfg, use_bv_cost, r)) {
            return finish(std::move(r));
        }
        return finish(solve_engine(base_solver, softs, engine, false, cfg, use_bv_cost));
    }

    MaxSmtResult r;
    if (cfg.maxlex_enable && try_solve_maxlex(base_solver, softs, engine, cfg, use_bv_cost, r)) {
        return finish(std::move(r));
    }
    return finish(solve_engine(base_solver, softs, engine, false, cfg, use_bv_cost));
}

} // namespace helix::opt
