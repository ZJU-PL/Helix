#include "chc/engines/ts_common/chc_linear_ts_internal.hpp"

#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "model/mbp/lra_qe.hpp"

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <functional>
#include <memory>
#include <optional>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::chc::ts_detail {

// =========================================================================
// Compact Multi-Location LinearTS (Acyclic Helpers + Linear Chain Inlining)
// =========================================================================


// Instantiate a VirtualClause with fresh variables so two virtual clauses never collide.
VirtualClause clone_virtual_fresh(Theory& th, const VirtualClause& vc, std::string_view pfx) {
    VirtualClause out;
    out.origins = vc.origins;
    std::unordered_map<TermVariable*, Term*> subst;
    auto map_term = [&](Term* t) -> Term* {
        if (!t) return nullptr;
        for (TermVariable* fv : t->free_vars()) {
            if (!subst.count(fv)) {
                subst[fv] = th.create_fresh_term_variable(pfx, fv->sort());
            }
        }
        return substitute_term(th, t, subst);
    };
    if (vc.body.has_value()) {
        RelApp nb;
        nb.rel_id = vc.body->rel_id;
        nb.args.reserve(vc.body->args.size());
        for (Term* a : vc.body->args) nb.args.push_back(map_term(a));
        out.body = std::move(nb);
    }
    if (vc.head.has_value()) {
        RelApp nh;
        nh.rel_id = vc.head->rel_id;
        nh.args.reserve(vc.head->args.size());
        for (Term* a : vc.head->args) nh.args.push_back(map_term(a));
        out.head = std::move(nh);
    }
    out.constraint = vc.constraint ? map_term(vc.constraint) : th.true_term();
    return out;
}

namespace {

// Compose `c_in` (body_in => Q(h_args)) and `c_out` (Q(b_args) => head_out) by unifying `h_args = b_args`.
VirtualClause compose_linear_clauses(Theory& th,
                                     const VirtualClause& c_in_raw,
                                     const VirtualClause& c_out_raw,
                                     const TimeoutHandler* timeout) {
    VirtualClause c_in = clone_virtual_fresh(th, c_in_raw, "ci");
    VirtualClause c_out = clone_virtual_fresh(th, c_out_raw, "co");

    VirtualClause out;
    out.body = c_in.body;
    out.head = c_out.head;
    out.origins.reserve(c_in.origins.size() + c_out.origins.size());
    out.origins.insert(out.origins.end(), c_in.origins.begin(), c_in.origins.end());
    out.origins.insert(out.origins.end(), c_out.origins.begin(), c_out.origins.end());

    std::vector<Term*> parts;
    if (c_in.constraint && c_in.constraint != th.true_term()) parts.push_back(c_in.constraint);
    if (c_out.constraint && c_out.constraint != th.true_term()) parts.push_back(c_out.constraint);

    const auto& ha = c_in.head->args;
    const auto& ba = c_out.body->args;
    const size_t n = std::min(ha.size(), ba.size());
    for (size_t i = 0; i < n; ++i) {
        parts.push_back(th.mk_eq(ha[i], ba[i]));
    }

    // Keep all variables appearing in out.body and out.head, eliminate intermediate Q vars!
    std::unordered_set<TermVariable*> keep;
    if (out.body.has_value()) {
        for (Term* a : out.body->args) {
            for (TermVariable* fv : a->free_vars()) keep.insert(fv);
        }
    }
    if (out.head.has_value()) {
        for (Term* a : out.head->args) {
            for (TermVariable* fv : a->free_vars()) keep.insert(fv);
        }
    }
    bool exact = false;
    Term* raw = simplify_chc_term(th, mk_conj(th, parts));
    out.constraint = eq_elim_non_keep(th, raw, keep, exact, timeout);
    return out;
}


} // namespace

std::vector<TermVariable*> LinearTS::make_fresh_state(std::string_view prefix) const {
    std::vector<TermVariable*> out;
    out.reserve(x.size());
    for (size_t i = 0; i < x.size(); ++i) {
        out.push_back(th->create_fresh_term_variable(
            std::string(prefix) + "_" + std::to_string(i), x[i]->sort()));
    }
    return out;
}

Term* LinearTS::loc_eq_formula(uint32_t active_idx, const std::vector<TermVariable*>& st) const {
    if (loc_enc == LocEncoding::None) return th->true_term();
    if (loc_enc == LocEncoding::IntLoc) {
        return th->mk_eq(st[0], th->numeral(static_cast<int64_t>(active_idx), th->int_sort()));
    }
    if (loc_enc == LocEncoding::RealLoc) {
        return th->mk_eq(st[0], th->constant(Rational::value_of(static_cast<int64_t>(active_idx)),
                                             th->real_sort()));
    }
    std::vector<Term*> bits;
    bits.reserve(loc_var_count);
    for (uint32_t b = 0; b < loc_var_count; ++b) {
        bool bit = ((active_idx >> b) & 1u) != 0;
        bits.push_back(bit ? static_cast<Term*>(st[b]) : th->mk_not(st[b]));
    }
    return mk_conj(*th, bits);
}

Term* LinearTS::loc_domain_formula(const std::vector<TermVariable*>& st) const {
    if (loc_enc == LocEncoding::IntLoc) {
        Sort* is = th->int_sort();
        Sort* i2[2] = {is, is};
        FunctionSymbol* leq = th->get_function(smtlib::LEQ, i2);
        Term* lo = th->term(leq, th->numeral(0, is), st[0]);
        Term* hi = th->term(leq, st[0],
                            th->numeral(static_cast<int64_t>(active_rels.size() - 1), is));
        return th->mk_and(lo, hi);
    }
    if (loc_enc == LocEncoding::RealLoc) {
        Sort* rs = th->real_sort();
        Sort* r2[2] = {rs, rs};
        FunctionSymbol* leq = th->get_function(smtlib::LEQ, r2);
        Term* lo = th->term(leq, th->constant(Rational::zero(), rs), st[0]);
        Term* hi = th->term(
            leq, st[0],
            th->constant(Rational::value_of(static_cast<int64_t>(active_rels.size() - 1)), rs));
        return th->mk_and(lo, hi);
    }
    return th->true_term();
}

Term* LinearTS::instantiate_init(const std::vector<TermVariable*>& st,
                       std::vector<Term*>* out_selectors,
                       std::string_view prefix) const {
    if (facts.empty()) return th->false_term();
    if (facts.size() == 1) {
        Term* f = rename_state_vars(*th, facts[0].formula, x, st, facts[0].local_vars, prefix);
        if (out_selectors) out_selectors->clear();
        return f;
    }
    if (!out_selectors) {
        std::vector<Term*> disjs;
        disjs.reserve(facts.size());
        for (size_t i = 0; i < facts.size(); ++i) {
            disjs.push_back(rename_state_vars(
                *th, facts[i].formula, x, st, facts[i].local_vars,
                std::string(prefix) + "_" + std::to_string(i)));
        }
        return simplify_chc_term(*th, mk_disj(*th, disjs));
    }
    out_selectors->clear();
    out_selectors->reserve(facts.size());
    std::vector<Term*> parts;
    parts.reserve(facts.size() + 1);
    for (size_t i = 0; i < facts.size(); ++i) {
        Term* sel = th->create_fresh_term_variable(
            std::string(prefix) + "_sel_" + std::to_string(i), th->bool_sort());
        out_selectors->push_back(sel);
        Term* f = rename_state_vars(*th, facts[i].formula, x, st, facts[i].local_vars,
                                    std::string(prefix) + "_" + std::to_string(i));
        parts.push_back(th->mk_implies(sel, f));
    }
    parts.push_back(mk_disj(*th, *out_selectors));
    return mk_conj(*th, parts);
}

Term* LinearTS::instantiate_trans(const std::vector<TermVariable*>& st,
                        const std::vector<TermVariable*>& st_next,
                        std::vector<Term*>* out_selectors,
                        std::string_view prefix) const {
    if (trans.empty()) return th->false_term();
    if (trans.size() == 1) {
        Term* f = rename_state_and_primed(*th, trans[0].formula, x, st, xp, st_next,
                                          trans[0].local_vars, prefix);
        if (out_selectors) out_selectors->clear();
        return f;
    }
    if (!out_selectors) {
        std::vector<Term*> disjs;
        disjs.reserve(trans.size());
        for (size_t i = 0; i < trans.size(); ++i) {
            disjs.push_back(rename_state_and_primed(
                *th, trans[i].formula, x, st, xp, st_next, trans[i].local_vars,
                std::string(prefix) + "_" + std::to_string(i)));
        }
        return simplify_chc_term(*th, mk_disj(*th, disjs));
    }
    out_selectors->clear();
    out_selectors->reserve(trans.size());
    std::vector<Term*> parts;
    parts.reserve(trans.size() + 1);
    for (size_t i = 0; i < trans.size(); ++i) {
        Term* sel = th->create_fresh_term_variable(
            std::string(prefix) + "_sel_" + std::to_string(i), th->bool_sort());
        out_selectors->push_back(sel);
        Term* f = rename_state_and_primed(*th, trans[i].formula, x, st, xp, st_next,
                                          trans[i].local_vars,
                                          std::string(prefix) + "_" + std::to_string(i));
        parts.push_back(th->mk_implies(sel, f));
    }
    parts.push_back(mk_disj(*th, *out_selectors));
    return mk_conj(*th, parts);
}

Term* LinearTS::instantiate_bad(const std::vector<TermVariable*>& st,
                      std::vector<Term*>* out_selectors,
                      std::string_view prefix) const {
    if (bads.empty()) return th->false_term();
    if (bads.size() == 1) {
        Term* f = rename_state_vars(*th, bads[0].formula, x, st, bads[0].local_vars, prefix);
        if (out_selectors) out_selectors->clear();
        return f;
    }
    if (!out_selectors) {
        std::vector<Term*> disjs;
        disjs.reserve(bads.size());
        for (size_t i = 0; i < bads.size(); ++i) {
            disjs.push_back(rename_state_vars(
                *th, bads[i].formula, x, st, bads[i].local_vars,
                std::string(prefix) + "_" + std::to_string(i)));
        }
        return simplify_chc_term(*th, mk_disj(*th, disjs));
    }
    out_selectors->clear();
    out_selectors->reserve(bads.size());
    std::vector<Term*> parts;
    parts.reserve(bads.size() + 1);
    for (size_t i = 0; i < bads.size(); ++i) {
        Term* sel = th->create_fresh_term_variable(
            std::string(prefix) + "_sel_" + std::to_string(i), th->bool_sort());
        out_selectors->push_back(sel);
        Term* f = rename_state_vars(*th, bads[i].formula, x, st, bads[i].local_vars,
                                    std::string(prefix) + "_" + std::to_string(i));
        parts.push_back(th->mk_implies(sel, f));
    }
    parts.push_back(mk_disj(*th, *out_selectors));
    return mk_conj(*th, parts);
}

Term* LinearTS::instantiate_bad_qf(const std::vector<TermVariable*>& st) const {
    std::vector<Term*> disjs;
    disjs.reserve(bads.size());
    for (const BadEntry& be : bads) {
        if (be.qf_formula) {
            disjs.push_back(rename_state_vars(*th, be.qf_formula, x, st));
        }
    }
    if (disjs.empty()) return th->false_term();
    return simplify_chc_term(*th, mk_disj(*th, disjs));
}

Term* LinearTS::lift_rel_pred(uint32_t rel_id, Term* rel_pred) const {
    if (!rel_pred) return nullptr;
    auto it = rel_to_active_idx.find(rel_id);
    if (it == rel_to_active_idx.end()) return nullptr;
    const uint32_t aidx = it->second;
    const RelSym& rs = prob->rels[rel_id];
    std::unordered_map<TermVariable*, Term*> subst;
    subst.reserve(rs.arity() * 2 + 1);
    for (size_t j = 0; j < rs.arity(); ++j) {
        subst[rs.canonical_params[j]] = x[active_param_slot[aidx][j]];
    }
    Term* mapped = simplify_chc_term(*th, substitute_term(*th, rel_pred, subst));
    if (!is_pure_over_vars(mapped, x_set)) return nullptr;
    if (!use_loc()) return mapped;
    return simplify_chc_term(*th, th->mk_implies(loc_eq_formula(aidx, x), mapped));
}

// Attempt to extract exact piecewise-functional update branches from `trans`.
// Upgraded: supports up to `max_branches` (default 32), linear arithmetic & BV offset
// inversion (`x_i = xp_i + c`, `x_i = bvadd(c, xp_i)` -> `xp_i = bvsub(x_i, c)`),
// and Bool disequality inversion.
bool LinearTS::extract_functional_branches(std::vector<FunctionalBranch>& out_branches,
                                 size_t max_branches) const {
    out_branches.clear();
    if (trans.empty()) return true;

    std::vector<Term*> raw_branches;
    for (const TransEntry& te : trans) {
        if (!te.local_vars.empty()) return false;
        std::vector<Term*> disjs;
        flatten_disjunction(te.formula, disjs);
        for (Term* d : disjs) {
            raw_branches.push_back(d);
            if (raw_branches.size() > max_branches) return false;
        }
    }

    const size_t n = x.size();
    for (Term* br : raw_branches) {
        std::vector<Term*> conjs;
        flatten_conjunction(br, conjs);

        std::unordered_map<TermVariable*, Term*> xp_def;
        std::vector<Term*> guards;
        std::vector<bool> used(conjs.size(), false);
        auto is_unbound_xp = [&](TermVariable* v) -> bool {
            return xp_set.count(v) && !xp_def.count(v);
        };

        bool progress = true;
        while (progress) {
            progress = false;
            for (size_t ci = 0; ci < conjs.size(); ++ci) {
                if (used[ci]) continue;
                Term* c = conjs[ci];
                if (!c || c == th->true_term()) {
                    used[ci] = true;
                    continue;
                }
                Term* cur = xp_def.empty() ? c : substitute_term(*th, c, xp_def);
                TermVariable* ev = nullptr;
                Term* repl = nullptr;
                if (try_solve_atom_for_var(*th, cur, is_unbound_xp, ev, repl, 192)) {
                    Term* sub_e = xp_def.empty() ? repl : substitute_term(*th, repl, xp_def);
                    if (is_pure_over_vars(sub_e, x_set)) {
                        xp_def[ev] = simplify_chc_term(*th, sub_e);
                        used[ci] = true;
                        progress = true;
                        continue;
                    }
                }
            }
        }

        if (xp_def.size() != n) return false;

        for (size_t ci = 0; ci < conjs.size(); ++ci) {
            if (used[ci]) continue;
            Term* g = simplify_chc_term(*th, substitute_term(*th, conjs[ci], xp_def));
            if (!is_pure_over_vars(g, x_set)) return false;
            if (g != th->true_term()) guards.push_back(g);
        }

        FunctionalBranch fb;
        fb.guard = simplify_chc_term(*th, mk_conj(*th, guards));
        fb.next.resize(n, nullptr);
        for (size_t i = 0; i < n; ++i) {
            fb.next[i] = xp_def[xp[i]];
            if (!fb.next[i]) return false;
        }
        out_branches.push_back(std::move(fb));
    }
    return !out_branches.empty();
}

bool LinearTS::build(const ChcProblem& prob,
                  bool allow_bv,
                  bool inline_chains,
                  const TimeoutHandler* timeout,
                  const std::string& sat_solver,
                  LinearTS& out) {
    out = LinearTS{};
    out.prob = &prob;
    out.th = prob.th;
    out.allow_bv = allow_bv;
    Theory& th = *prob.th;

    if (prob.has_quantifiers_in_constraints() || prob.has_arrays() || prob.has_datatypes()) {
        out.reject_reason = "unsupported-theory";
        return false;
    }
    if (!allow_bv && prob.has_bv()) {
        out.reject_reason = "bv-not-supported";
        return false;
    }
    for (const RelSym& r : prob.rels) {
        for (Sort* s : r.arg_sorts) {
            if (!sort_supported_for_ts(s, allow_bv)) {
                out.reject_reason = "unsupported-rel-sort";
                return false;
            }
        }
    }
    out.pure_bv = prob.has_bv() && !prob.has_ints() && !prob.has_reals();

    // 1. No queries -> trivially SAT
    if (!prob.has_queries()) {
        out.trivial_sat = true;
        for (const RelSym& r : prob.rels) {
            out.trivial_solution.set(r.id, r.fn, r.canonical_params, th.true_term());
        }
        return true;
    }

    // 2. Check 0-body query clauses (`phi => false`)
    bool has_unknown_nullary_query = false;
    for (const HornClause& c : prob.clauses) {
        if (!c.is_query() || !c.body.empty()) continue;
        if (is_timed_out(timeout)) {
            out.reject_reason = "timeout";
            return false;
        }
        Term* phi = c.constraint ? simplify_chc_term(th, c.constraint) : th.true_term();
        if (phi == th.false_term()) continue;
        ChcWorkerSolver w(th, out.worker_mode(), 0, timeout, sat_solver);
        w.assert_formula(phi);
        LBool r = w.check_sat();
        if (r == LBool::SAT) {
            ChcCounterexample cex;
            cex.valid = true;
            cex.root = 0;
            CexNode n;
            n.id = 0;
            n.clause_id = c.id;
            cex.nodes.push_back(std::move(n));
            out.trivial_unsat = true;
            out.trivial_cex = std::move(cex);
            return true;
        }
        if (r != LBool::UNSAT) has_unknown_nullary_query = true;
    }
    if (has_unknown_nullary_query) {
        out.reject_reason = "unknown-nullary-query";
        return false;
    }

    const uint32_t num_rels = static_cast<uint32_t>(prob.rels.size());

    // 3. Acyclic Non-Recursive Helper Predicate Inlining (linearizes modular synchronous-dataflow CHCs!)
    std::vector<VirtualClause> vclauses;
    if (!prob.is_linear()) {
        if (!inline_chains) {
            out.reject_reason = "nonlinear-chc";
            return false;
        }
        // Build dependency graph (body rel -> head rel) and compute SCCs via Tarjan
        std::vector<std::vector<uint32_t>> dep(num_rels);
        std::vector<std::vector<uint32_t>> def_clauses(num_rels);
        std::vector<bool> self_loop(num_rels, false);
        for (const HornClause& c : prob.clauses) {
            if (c.head.has_value()) {
                uint32_t h = c.head->rel_id;
                def_clauses[h].push_back(c.id);
                for (const RelApp& b : c.body) {
                    dep[b.rel_id].push_back(h);
                    if (b.rel_id == h) self_loop[h] = true;
                }
            }
        }
        std::vector<int> idx(num_rels, -1), low(num_rels, 0), comp(num_rels, -1);
        std::vector<bool> on_stk(num_rels, false);
        std::vector<uint32_t> stk;
        int cur_idx = 0;
        std::vector<uint32_t> comp_size;
        std::function<void(uint32_t)> tarjan = [&](uint32_t u) {
            idx[u] = low[u] = cur_idx++;
            stk.push_back(u);
            on_stk[u] = true;
            for (uint32_t v : dep[u]) {
                if (idx[v] == -1) {
                    tarjan(v);
                    low[u] = std::min(low[u], low[v]);
                } else if (on_stk[v]) {
                    low[u] = std::min(low[u], idx[v]);
                }
            }
            if (low[u] == idx[u]) {
                uint32_t cid = static_cast<uint32_t>(comp_size.size());
                uint32_t sz = 0;
                while (true) {
                    uint32_t w = stk.back();
                    stk.pop_back();
                    on_stk[w] = false;
                    comp[w] = static_cast<int>(cid);
                    ++sz;
                    if (w == u) break;
                }
                comp_size.push_back(sz);
            }
        };
        for (uint32_t r = 0; r < num_rels; ++r) {
            if (idx[r] == -1) tarjan(r);
        }
        std::vector<bool> is_rec(num_rels, false);
        for (uint32_t r = 0; r < num_rels; ++r) {
            if (self_loop[r] || comp_size[comp[r]] > 1) is_rec[r] = true;
        }

        // Iteratively mark acyclic helpers (1..32 defining clauses) whose body atoms are all helpers!
        std::vector<bool> is_helper(num_rels, false);
        std::vector<uint32_t> helper_order;
        bool changed = true;
        while (changed) {
            changed = false;
            for (uint32_t r = 0; r < num_rels; ++r) {
                if (is_helper[r] || is_rec[r] || def_clauses[r].empty() ||
                    def_clauses[r].size() > 32) {
                    continue;
                }
                bool all_body_helpers = true;
                for (uint32_t dcid : def_clauses[r]) {
                    const HornClause& dc = prob.clauses[dcid];
                    for (const RelApp& b : dc.body) {
                        if (!is_helper[b.rel_id]) {
                            all_body_helpers = false;
                            break;
                        }
                    }
                    if (!all_body_helpers) break;
                }
                if (all_body_helpers) {
                    is_helper[r] = true;
                    helper_order.push_back(r);
                    changed = true;
                }
            }
        }

        // Build exact inlined definition for each helper (single- or multi-clause) bottom-up
        for (uint32_t h : helper_order) {
            if (is_timed_out(timeout)) {
                out.reject_reason = "timeout";
                return false;
            }
            const RelSym& hrs = prob.rels[h];
            std::unordered_set<TermVariable*> h_keep(hrs.canonical_params.begin(),
                                                     hrs.canonical_params.end());
            auto orig = std::make_shared<CexOrigin>();
            orig->branches.reserve(def_clauses[h].size());
            std::vector<Term*> br_formulas;
            br_formulas.reserve(def_clauses[h].size());
            bool helper_ok = true;
            bool all_br_exact = true;
            size_t total_br_dag = 0;

            for (uint32_t dcid : def_clauses[h]) {
                const HornClause& dc = prob.clauses[dcid];
                std::unordered_map<TermVariable*, Term*> csub;
                auto fresh_c = [&](Term* term) -> Term* {
                    if (!term) return th.true_term();
                    for (TermVariable* fv : term->free_vars()) {
                        if (!csub.count(fv)) {
                            csub[fv] = th.create_fresh_term_variable("hdef", fv->sort());
                        }
                    }
                    return substitute_term(th, term, csub);
                };

                std::vector<Term*> parts;
                if (dc.constraint && dc.constraint != th.true_term()) {
                    parts.push_back(fresh_c(dc.constraint));
                }
                HelperBranchOrigin br_orig;
                br_orig.orig_clause_id = dc.id;
                br_orig.slot_children.reserve(dc.body.size());

                for (const RelApp& ba : dc.body) {
                    auto hit = out.rel_to_helper_idx.find(ba.rel_id);
                    if (hit == out.rel_to_helper_idx.end()) {
                        helper_ok = false;
                        break;
                    }
                    const InlinedHelperRec& ch = out.inlined_helpers[hit->second];
                    const RelSym& crs = prob.rels[ch.rel_id];
                    std::unordered_map<TermVariable*, Term*> bsub;
                    bsub.reserve(crs.arity() + ch.local_vars.size() + 1);
                    for (size_t j = 0; j < crs.arity() && j < ba.args.size(); ++j) {
                        bsub[crs.canonical_params[j]] = fresh_c(ba.args[j]);
                    }
                    for (TermVariable* lv : ch.local_vars) {
                        bsub[lv] = th.create_fresh_term_variable("hl", lv->sort());
                    }
                    parts.push_back(substitute_term(th, ch.formula, bsub));
                    br_orig.slot_children.push_back(ch.origin);
                }
                if (!helper_ok) break;

                for (size_t j = 0; j < hrs.arity() && j < dc.head->args.size(); ++j) {
                    parts.push_back(th.mk_eq(hrs.canonical_params[j], fresh_c(dc.head->args[j])));
                }
                Term* raw = simplify_chc_term(th, mk_conj(th, parts));
                total_br_dag += dag_size(raw);
                if (total_br_dag > 30000) {
                    helper_ok = false;
                    break;
                }
                bool br_exact = false;
                Term* elim = eq_elim_non_keep(th, raw, h_keep, br_exact, timeout);
                if (!br_exact) all_br_exact = false;
                br_formulas.push_back(elim);
                orig->branches.push_back(std::move(br_orig));
            }
            if (!helper_ok || br_formulas.empty()) continue;
            if (!all_br_exact && (out.pure_bv || prob.has_bv())) continue;

            Term* merged = simplify_chc_term(th, mk_disj(th, br_formulas));
            if (dag_size(merged) > 30000) continue;

            InlinedHelperRec rec;
            rec.rel_id = h;
            rec.def_clause_ids = def_clauses[h];
            rec.formula = merged;
            rec.is_qf_exact = all_br_exact;
            for (TermVariable* fv : merged->free_vars()) {
                if (!h_keep.count(fv)) rec.local_vars.push_back(fv);
            }
            rec.origin = std::move(orig);
            out.rel_to_helper_idx[h] = out.inlined_helpers.size();
            out.inlined_helpers.push_back(std::move(rec));
        }

        // Rewrite all non-helper clauses into virtual linear clauses
        for (const HornClause& c : prob.clauses) {
            if (c.head.has_value() && out.rel_to_helper_idx.count(c.head->rel_id)) continue;
            if (c.is_query() && c.body.empty()) continue;

            std::unordered_map<TermVariable*, Term*> csub;
            auto fresh_c = [&](Term* term) -> Term* {
                if (!term) return th.true_term();
                for (TermVariable* fv : term->free_vars()) {
                    if (!csub.count(fv)) {
                        csub[fv] = th.create_fresh_term_variable("vc", fv->sort());
                    }
                }
                return substitute_term(th, term, csub);
            };

            VirtualClause vc;
            std::vector<Term*> parts;
            if (c.constraint && c.constraint != th.true_term()) {
                parts.push_back(fresh_c(c.constraint));
            }
            HelperBranchOrigin br_orig;
            br_orig.orig_clause_id = c.id;
            br_orig.slot_children.reserve(c.body.size());

            uint32_t non_helper_cnt = 0;
            for (const RelApp& ba : c.body) {
                if (auto hit = out.rel_to_helper_idx.find(ba.rel_id);
                    hit != out.rel_to_helper_idx.end()) {
                    const InlinedHelperRec& ch = out.inlined_helpers[hit->second];
                    const RelSym& crs = prob.rels[ch.rel_id];
                    std::unordered_map<TermVariable*, Term*> bsub;
                    bsub.reserve(crs.arity() + ch.local_vars.size() + 1);
                    for (size_t j = 0; j < crs.arity() && j < ba.args.size(); ++j) {
                        bsub[crs.canonical_params[j]] = fresh_c(ba.args[j]);
                    }
                    for (TermVariable* lv : ch.local_vars) {
                        bsub[lv] = th.create_fresh_term_variable("vhl", lv->sort());
                    }
                    parts.push_back(substitute_term(th, ch.formula, bsub));
                    br_orig.slot_children.push_back(ch.origin);
                } else {
                    ++non_helper_cnt;
                    if (non_helper_cnt > 1) {
                        out.reject_reason = "nonlinear-chc";
                        return false;
                    }
                    RelApp nb{ba.rel_id, {}};
                    nb.args.reserve(ba.args.size());
                    for (Term* arg : ba.args) nb.args.push_back(fresh_c(arg));
                    vc.body = std::move(nb);
                    br_orig.slot_children.push_back(nullptr);
                }
            }
            if (c.head.has_value()) {
                RelApp nh{c.head->rel_id, {}};
                nh.args.reserve(c.head->args.size());
                for (Term* arg : c.head->args) nh.args.push_back(fresh_c(arg));
                vc.head = std::move(nh);
            }

            std::unordered_set<TermVariable*> keep;
            if (vc.body.has_value()) {
                for (Term* a : vc.body->args)
                    for (TermVariable* fv : a->free_vars()) keep.insert(fv);
            }
            if (vc.head.has_value()) {
                for (Term* a : vc.head->args)
                    for (TermVariable* fv : a->free_vars()) keep.insert(fv);
            }
            Term* raw = simplify_chc_term(th, mk_conj(th, parts));
            if (dag_size(raw) > 35000) {
                out.reject_reason = "nonlinear-chc";
                return false;
            }
            bool exact = false;
            vc.constraint = eq_elim_non_keep(th, raw, keep, exact, timeout);
            CexOrigin orig;
            orig.branches.push_back(std::move(br_orig));
            vc.origins.push_back(std::move(orig));

            // Check if helper inlining created a 0-body query!
            if (!vc.head.has_value() && !vc.body.has_value()) {
                if (vc.constraint == th.false_term()) continue;
                ChcWorkerSolver qw(th, out.worker_mode(), 0, timeout, sat_solver);
                qw.assert_formula(vc.constraint);
                LBool qr = qw.check_sat();
                if (qr == LBool::SAT) {
                    if (auto cex = resolve_origin_chain_cex(
                            prob, out.worker_mode(), vc.origins, timeout, sat_solver)) {
                        out.trivial_unsat = true;
                        out.trivial_cex = std::move(*cex);
                        return true;
                    }
                }
                if (qr != LBool::UNSAT) {
                    out.reject_reason = "unknown-nullary-query";
                    return false;
                }
                continue;
            }
            vclauses.push_back(std::move(vc));
        }
    } else {
        // Input is already linear: lift directly to VirtualClauses
        vclauses.reserve(prob.clauses.size());
        for (const HornClause& c : prob.clauses) {
            if (c.is_query() && c.body.empty()) continue;
            VirtualClause vc;
            if (c.body.size() == 1) vc.body = c.body[0];
            vc.head = c.head;
            vc.constraint = c.constraint ? c.constraint : th.true_term();
            std::vector<std::shared_ptr<const CexOrigin>> ch;
            if (c.body.size() == 1) ch.push_back(nullptr);
            vc.origins.push_back(CexOrigin::single(c.id, std::move(ch)));
            vclauses.push_back(std::move(vc));
        }
    }

    // 4. Forward AND Backward Reachability Pruning!
    std::vector<bool> fwd(num_rels, false), bwd(num_rels, false);
    std::vector<std::vector<uint32_t>> adj_fwd(num_rels), adj_bwd(num_rels);
    std::vector<uint32_t> fq, bq;
    for (const VirtualClause& vc : vclauses) {
        if (!vc.body.has_value() && vc.head.has_value()) {
            uint32_t h = vc.head->rel_id;
            if (!fwd[h]) {
                fwd[h] = true;
                fq.push_back(h);
            }
        } else if (vc.body.has_value() && !vc.head.has_value()) {
            uint32_t b = vc.body->rel_id;
            if (!bwd[b]) {
                bwd[b] = true;
                bq.push_back(b);
            }
        } else if (vc.body.has_value() && vc.head.has_value()) {
            adj_fwd[vc.body->rel_id].push_back(vc.head->rel_id);
            adj_bwd[vc.head->rel_id].push_back(vc.body->rel_id);
        }
    }
    for (size_t i = 0; i < fq.size(); ++i) {
        for (uint32_t v : adj_fwd[fq[i]]) {
            if (!fwd[v]) {
                fwd[v] = true;
                fq.push_back(v);
            }
        }
    }
    for (size_t i = 0; i < bq.size(); ++i) {
        for (uint32_t u : adj_bwd[bq[i]]) {
            if (!bwd[u]) {
                bwd[u] = true;
                bq.push_back(u);
            }
        }
    }
    for (uint32_t r = 0; r < num_rels; ++r) {
        if (fwd[r]) out.fwd_reachable_rels.insert(r);
        if (bwd[r]) out.bwd_reachable_rels.insert(r);
    }

    std::vector<bool> live(num_rels, false);
    uint32_t live_count = 0;
    for (uint32_t r = 0; r < num_rels; ++r) {
        if (fwd[r] && bwd[r] && !out.rel_to_helper_idx.count(r)) {
            live[r] = true;
            ++live_count;
        }
    }
    if (live_count == 0) {
        // No path from any fact to any query!
        auto sol = out.build_solution(th.true_term(), timeout, sat_solver);
        if (sol.has_value()) {
            out.trivial_sat = true;
            out.trivial_solution = std::move(*sol);
            return true;
        }
        out.reject_reason = "trivial-reconstruct-failed";
        return false;
    }

    // Filter virtual clauses to live relations only
    {
        std::vector<VirtualClause> kept;
        kept.reserve(vclauses.size());
        for (VirtualClause& vc : vclauses) {
            if (vc.body.has_value() && !live[vc.body->rel_id]) continue;
            if (vc.head.has_value() && !live[vc.head->rel_id]) continue;
            kept.push_back(std::move(vc));
        }
        vclauses = std::move(kept);
    }

    // 5. Peel 0-ary pure query sinks (e.g. `inv(...) /\ bad => fail`, `fail => false`)
    std::vector<bool> has_fact(num_rels, false), has_out_tr(num_rels, false);
    std::vector<std::optional<size_t>> true_q_vidx(num_rels);
    for (size_t i = 0; i < vclauses.size(); ++i) {
        const VirtualClause& vc = vclauses[i];
        if (!vc.body.has_value() && vc.head.has_value()) {
            has_fact[vc.head->rel_id] = true;
        } else if (vc.body.has_value() && vc.head.has_value()) {
            has_out_tr[vc.body->rel_id] = true;
        } else if (vc.body.has_value() && !vc.head.has_value()) {
            Term* q = vc.constraint ? simplify_chc_term(th, vc.constraint) : th.true_term();
            if (q == th.true_term() && !true_q_vidx[vc.body->rel_id].has_value()) {
                true_q_vidx[vc.body->rel_id] = i;
            }
        }
    }
    for (uint32_t r = 0; r < num_rels; ++r) {
        if (live[r] && prob.rels[r].arity() == 0 && !has_fact[r] && !has_out_tr[r] &&
            true_q_vidx[r].has_value()) {
            out.peeled_sink_rels.insert(r);
            live[r] = false;
        }
    }
    if (!out.peeled_sink_rels.empty()) {
        std::vector<VirtualClause> peeled;
        peeled.reserve(vclauses.size());
        for (size_t i = 0; i < vclauses.size(); ++i) {
            const VirtualClause& vc = vclauses[i];
            if (vc.body.has_value() && out.peeled_sink_rels.count(vc.body->rel_id)) continue;
            if (vc.head.has_value() && out.peeled_sink_rels.count(vc.head->rel_id)) {
                VirtualClause qv = vc;
                qv.head.reset();
                const auto& qorigs = vclauses[*true_q_vidx[vc.head->rel_id]].origins;
                qv.origins.insert(qv.origins.end(), qorigs.begin(), qorigs.end());
                peeled.push_back(std::move(qv));
            } else {
                peeled.push_back(vc);
            }
        }
        vclauses = std::move(peeled);
    }

    // 6. Linear Chain Inlining: collapse `P(x) /\ phi => Q(y)` when Q is non-self-looping
    //    and has single incoming or single outgoing edge (shrinks CFGs to loop heads!)
    if (inline_chains) {
        uint32_t cur_live = 0;
        for (uint32_t r = 0; r < num_rels; ++r) {
            if (live[r]) ++cur_live;
        }
        bool did_inline = true;
        uint32_t inline_rounds = 0;
        while (did_inline && cur_live > 1 && inline_rounds < 512 && !is_timed_out(timeout)) {
            did_inline = false;
            ++inline_rounds;

            std::vector<std::vector<size_t>> in_idx(num_rels), out_idx(num_rels);
            std::vector<bool> has_self(num_rels, false);
            for (size_t ci = 0; ci < vclauses.size(); ++ci) {
                const VirtualClause& vc = vclauses[ci];
                if (vc.body.has_value() && vc.head.has_value() &&
                    vc.body->rel_id == vc.head->rel_id) {
                    has_self[vc.body->rel_id] = true;
                }
                if (vc.head.has_value()) in_idx[vc.head->rel_id].push_back(ci);
                if (vc.body.has_value()) out_idx[vc.body->rel_id].push_back(ci);
            }

            // Prefer true 1-in-1-out nodes first, then 1-in-k-out / k-in-1-out (product <= 4)
            std::optional<uint32_t> pick;
            size_t best_cost = 999999;
            for (uint32_t r = 0; r < num_rels; ++r) {
                if (!live[r] || has_self[r]) continue;
                size_t nin = in_idx[r].size();
                size_t nout = out_idx[r].size();
                if (nin == 0 || nout == 0) continue;
                if (!((nin == 1 && nout <= 4) || (nout == 1 && nin <= 4))) continue;
                size_t prod = nin * nout;
                if (vclauses.size() - nin - nout + prod > 256) continue;

                // Estimate DAG size of composed clauses
                size_t max_in_dag = 0, max_out_dag = 0;
                for (size_t ii : in_idx[r])
                    max_in_dag = std::max(max_in_dag, dag_size(vclauses[ii].constraint));
                for (size_t oi : out_idx[r])
                    max_out_dag = std::max(max_out_dag, dag_size(vclauses[oi].constraint));
                if (max_in_dag + max_out_dag > 2048) continue;

                // For BV, require exact QF WP or SP reconstructibility before inlining!
                if (out.pure_bv || prob.has_bv()) {
                    const RelSym& qr = prob.rels[r];
                    std::unordered_set<TermVariable*> qset(qr.canonical_params.begin(),
                                                           qr.canonical_params.end());
                    bool exact_out = true;
                    for (size_t oi : out_idx[r]) {
                        VirtualClause oc = clone_virtual_fresh(th, vclauses[oi], "bchk");
                        std::vector<Term*> ps;
                        if (oc.constraint && oc.constraint != th.true_term())
                            ps.push_back(oc.constraint);
                        for (size_t j = 0; j < qr.arity() && j < oc.body->args.size(); ++j)
                            ps.push_back(th.mk_eq(qr.canonical_params[j], oc.body->args[j]));
                        std::unordered_set<TermVariable*> keep_out = qset;
                        if (oc.head.has_value()) {
                            for (Term* a : oc.head->args)
                                for (TermVariable* fv : a->free_vars()) keep_out.insert(fv);
                        }
                        bool ex = false;
                        (void)eq_elim_non_keep(th, mk_conj(th, ps), keep_out, ex, timeout);
                        if (!ex) {
                            exact_out = false;
                            break;
                        }
                    }
                    bool exact_in = true;
                    if (!exact_out) {
                        for (size_t ii : in_idx[r]) {
                            VirtualClause ic = clone_virtual_fresh(th, vclauses[ii], "bchki");
                            std::vector<Term*> ps;
                            if (ic.constraint && ic.constraint != th.true_term())
                                ps.push_back(ic.constraint);
                            for (size_t j = 0; j < qr.arity() && j < ic.head->args.size(); ++j)
                                ps.push_back(th.mk_eq(qr.canonical_params[j], ic.head->args[j]));
                            bool ex = false;
                            (void)eq_elim_non_keep(th, mk_conj(th, ps), qset, ex, timeout);
                            if (!ex) {
                                exact_in = false;
                                break;
                            }
                        }
                    }
                    if (!exact_out && !exact_in) continue;
                }

                size_t cost = prod * 1000 + max_in_dag + max_out_dag;
                if (cost < best_cost) {
                    best_cost = cost;
                    pick = r;
                }
            }

            if (!pick.has_value()) break;
            uint32_t q = *pick;

            LinearInlineRec rec;
            rec.rel_id = q;
            std::unordered_set<size_t> removed_idx;
            for (size_t ii : in_idx[q]) {
                rec.in_clauses.push_back(vclauses[ii]);
                removed_idx.insert(ii);
            }
            for (size_t oi : out_idx[q]) {
                rec.out_clauses.push_back(vclauses[oi]);
                removed_idx.insert(oi);
            }

            std::vector<VirtualClause> next_vclauses;
            next_vclauses.reserve(vclauses.size() + rec.in_clauses.size() * rec.out_clauses.size());
            for (size_t ci = 0; ci < vclauses.size(); ++ci) {
                if (!removed_idx.count(ci)) next_vclauses.push_back(std::move(vclauses[ci]));
            }

            bool composed_unsat_direct = false;
            ChcCounterexample direct_cex;
            bool composed_unknown_nullary = false;
            for (const VirtualClause& ic : rec.in_clauses) {
                for (const VirtualClause& oc : rec.out_clauses) {
                    VirtualClause comp = compose_linear_clauses(th, ic, oc, timeout);
                    if (comp.constraint == th.false_term()) continue;
                    if (!comp.body.has_value() && !comp.head.has_value()) {
                        // Composed fact -> query (0-step direct path!)
                        ChcWorkerSolver qw(th, out.worker_mode(), 0, timeout, sat_solver);
                        qw.assert_formula(comp.constraint);
                        LBool qr = qw.check_sat();
                        if (qr == LBool::SAT) {
                            if (auto cex = resolve_origin_chain_cex(
                                    prob, out.worker_mode(), comp.origins, timeout, sat_solver)) {
                                composed_unsat_direct = true;
                                direct_cex = std::move(*cex);
                                break;
                            }
                        } else if (qr != LBool::UNSAT) {
                            composed_unknown_nullary = true;
                        }
                        continue;
                    }
                    next_vclauses.push_back(std::move(comp));
                }
                if (composed_unsat_direct) break;
            }
            if (composed_unsat_direct) {
                out.trivial_unsat = true;
                out.trivial_cex = std::move(direct_cex);
                return true;
            }
            if (composed_unknown_nullary) {
                out.reject_reason = "unknown-composed-query";
                return false;
            }

            live[q] = false;
            --cur_live;
            out.linear_inlined_rels.insert(q);
            out.linear_inline_stack.push_back(std::move(rec));
            vclauses = std::move(next_vclauses);
            did_inline = true;
        }
    }

    // Collect final active relations
    for (uint32_t r = 0; r < num_rels; ++r) {
        if (live[r]) {
            out.rel_to_active_idx[r] = static_cast<uint32_t>(out.active_rels.size());
            out.active_rels.push_back(r);
        }
    }
    if (out.active_rels.empty()) {
        // All relations were inlined and all fact->query compositions were UNSAT!
        auto sol = out.build_solution(th.true_term(), timeout, sat_solver);
        if (sol.has_value()) {
            out.trivial_sat = true;
            out.trivial_solution = std::move(*sol);
            return true;
        }
        out.reject_reason = "no-active-relations";
        return false;
    }
    if (out.active_rels.size() > kMaxActiveRels) {
        out.reject_reason = "too-many-relations";
        return false;
    }

    // 7. Allocate canonical state variables `x` and `xp` with compact location encoding!
    if (out.active_rels.size() == 1) {
        out.loc_enc = LocEncoding::None;
        out.loc_var_count = 0;
        const RelSym& rs = prob.rels[out.active_rels[0]];
        out.active_param_slot.resize(1);
        out.active_param_slot[0].resize(rs.arity());
        for (size_t j = 0; j < rs.arity(); ++j) {
            Sort* ps = rs.canonical_params[j]->sort();
            TermVariable* xv = th.create_fresh_term_variable("ts_x_" + std::to_string(j), ps);
            TermVariable* xpv = th.create_fresh_term_variable("ts_xp_" + std::to_string(j), ps);
            out.active_param_slot[0][j] = static_cast<uint32_t>(j);
            out.x.push_back(xv);
            out.xp.push_back(xpv);
            out.x_set.insert(xv);
            out.xp_set.insert(xpv);
        }
    } else {
        uint32_t m = static_cast<uint32_t>(out.active_rels.size());
        if (!prob.has_bv() && prob.has_ints()) {
            out.loc_enc = LocEncoding::IntLoc;
            out.loc_var_count = 1;
            TermVariable* lv = th.create_fresh_term_variable("loc", th.int_sort());
            TermVariable* lpv = th.create_fresh_term_variable("locp", th.int_sort());
            out.x.push_back(lv);
            out.xp.push_back(lpv);
            out.x_set.insert(lv);
            out.xp_set.insert(lpv);
        } else if (!prob.has_bv() && prob.has_reals()) {
            out.loc_enc = LocEncoding::RealLoc;
            out.loc_var_count = 1;
            TermVariable* lv = th.create_fresh_term_variable("loc", th.real_sort());
            TermVariable* lpv = th.create_fresh_term_variable("locp", th.real_sort());
            out.x.push_back(lv);
            out.xp.push_back(lpv);
            out.x_set.insert(lv);
            out.xp_set.insert(lpv);
        } else {
            out.loc_enc = LocEncoding::BoolBits;
            out.loc_var_count = 1;
            while ((1u << out.loc_var_count) < m) ++out.loc_var_count;
            for (uint32_t b = 0; b < out.loc_var_count; ++b) {
                TermVariable* lv = th.create_fresh_term_variable(
                    "loc_" + std::to_string(b), th.bool_sort());
                TermVariable* lpv = th.create_fresh_term_variable(
                    "locp_" + std::to_string(b), th.bool_sort());
                out.x.push_back(lv);
                out.xp.push_back(lpv);
                out.x_set.insert(lv);
                out.xp_set.insert(lpv);
            }
        }

        // Sort-pooled data slots across active relations
        std::vector<Sort*> pool_sorts;
        std::vector<uint32_t> pool_counts;
        auto find_or_add_sort = [&](Sort* s) -> size_t {
            Sort* rs = s->real_sort();
            for (size_t i = 0; i < pool_sorts.size(); ++i) {
                if (pool_sorts[i]->equals_sort(rs)) return i;
            }
            pool_sorts.push_back(rs);
            pool_counts.push_back(0);
            return pool_sorts.size() - 1;
        };
        for (uint32_t rid : out.active_rels) {
            std::vector<uint32_t> local_cnt(pool_sorts.size(), 0);
            for (Sort* s : prob.rels[rid].arg_sorts) {
                size_t si = find_or_add_sort(s);
                if (si >= local_cnt.size()) local_cnt.resize(si + 1, 0);
                ++local_cnt[si];
                if (local_cnt[si] > pool_counts[si]) pool_counts[si] = local_cnt[si];
            }
        }
        std::vector<uint32_t> sort_base_slot(pool_sorts.size(), 0);
        for (size_t si = 0; si < pool_sorts.size(); ++si) {
            sort_base_slot[si] = static_cast<uint32_t>(out.x.size());
            for (uint32_t k = 0; k < pool_counts[si]; ++k) {
                TermVariable* sv = th.create_fresh_term_variable(
                    "s_" + std::to_string(si) + "_" + std::to_string(k), pool_sorts[si]);
                TermVariable* spv = th.create_fresh_term_variable(
                    "sp_" + std::to_string(si) + "_" + std::to_string(k), pool_sorts[si]);
                out.x.push_back(sv);
                out.xp.push_back(spv);
                out.x_set.insert(sv);
                out.xp_set.insert(spv);
            }
        }

        out.active_param_slot.resize(out.active_rels.size());
        for (size_t aidx = 0; aidx < out.active_rels.size(); ++aidx) {
            const RelSym& rs = prob.rels[out.active_rels[aidx]];
            out.active_param_slot[aidx].resize(rs.arity());
            std::vector<uint32_t> used_cnt(pool_sorts.size(), 0);
            for (size_t j = 0; j < rs.arity(); ++j) {
                size_t si = find_or_add_sort(rs.arg_sorts[j]);
                out.active_param_slot[aidx][j] = sort_base_slot[si] + used_cnt[si]++;
            }
        }
    }

    auto emit_unused_defaults = [&](uint32_t aidx, const std::vector<TermVariable*>& st,
                                    std::vector<Term*>& parts) {
        if (!out.use_loc()) return;
        std::vector<bool> used(st.size(), false);
        for (uint32_t s : out.active_param_slot[aidx]) used[s] = true;
        for (size_t s = out.loc_var_count; s < st.size(); ++s) {
            if (!used[s]) {
                parts.push_back(th.mk_eq(st[s], default_const_for_sort(th, st[s]->sort())));
            }
        }
    };

    auto collect_locals = [&](Term* f, const std::unordered_set<TermVariable*>& exclude_a,
                              const std::unordered_set<TermVariable*>* exclude_b) {
        std::vector<TermVariable*> locals;
        for (TermVariable* fv : f->free_vars()) {
            if (exclude_a.count(fv)) continue;
            if (exclude_b && exclude_b->count(fv)) continue;
            locals.push_back(fv);
        }
        return locals;
    };

    std::unordered_set<TermVariable*> keep_xxp = out.x_set;
    keep_xxp.insert(out.xp_set.begin(), out.xp_set.end());

    // 8. Encode virtual clauses into FactEntry / TransEntry / BadEntry
    for (const VirtualClause& vc : vclauses) {
        if (is_timed_out(timeout)) {
            out.reject_reason = "timeout";
            return false;
        }
        if (!vc.body.has_value() && vc.head.has_value()) {
            auto it = out.rel_to_active_idx.find(vc.head->rel_id);
            if (it == out.rel_to_active_idx.end()) continue;
            const uint32_t aidx = it->second;

            std::unordered_map<TermVariable*, Term*> subst;
            std::vector<std::pair<Term*, Term*>> deferred_eqs;
            for (size_t j = 0; j < vc.head->args.size(); ++j) {
                Term* arg = vc.head->args[j];
                TermVariable* sx = out.x[out.active_param_slot[aidx][j]];
                if (arg->is_variable() && !subst.count(arg->as_var())) {
                    subst[arg->as_var()] = sx;
                } else {
                    deferred_eqs.emplace_back(sx, arg);
                }
            }
            std::vector<Term*> parts;
            if (out.use_loc()) {
                parts.push_back(out.loc_eq_formula(aidx, out.x));
                emit_unused_defaults(aidx, out.x, parts);
            }
            if (vc.constraint && vc.constraint != th.true_term()) {
                parts.push_back(substitute_term(th, vc.constraint, subst));
            }
            for (const auto& [lhs, rhs] : deferred_eqs) {
                parts.push_back(th.mk_eq(lhs, substitute_term(th, rhs, subst)));
            }
            Term* f = normalize_arith_terms(th, simplify_chc_term(th, mk_conj(th, parts)), timeout);
            if (f == th.false_term()) continue;
            bool exact = false;
            Term* elim = eq_elim_non_keep(th, f, out.x_set, exact, timeout);
            FactEntry fe;
            fe.origins = vc.origins;
            fe.formula = elim;
            fe.local_vars = collect_locals(fe.formula, out.x_set, nullptr);
            out.facts.push_back(std::move(fe));
        } else if (vc.body.has_value() && vc.head.has_value()) {
            auto it1 = out.rel_to_active_idx.find(vc.body->rel_id);
            auto it2 = out.rel_to_active_idx.find(vc.head->rel_id);
            if (it1 == out.rel_to_active_idx.end() || it2 == out.rel_to_active_idx.end()) continue;
            const uint32_t a1 = it1->second;
            const uint32_t a2 = it2->second;

            std::unordered_map<TermVariable*, Term*> subst;
            std::vector<std::pair<Term*, Term*>> deferred_eqs;
            for (size_t j = 0; j < vc.body->args.size(); ++j) {
                Term* arg = vc.body->args[j];
                TermVariable* sx = out.x[out.active_param_slot[a1][j]];
                if (arg->is_variable() && !subst.count(arg->as_var())) {
                    subst[arg->as_var()] = sx;
                } else {
                    deferred_eqs.emplace_back(sx, arg);
                }
            }
            for (size_t j = 0; j < vc.head->args.size(); ++j) {
                Term* arg = vc.head->args[j];
                TermVariable* sxp = out.xp[out.active_param_slot[a2][j]];
                if (arg->is_variable() && !subst.count(arg->as_var())) {
                    subst[arg->as_var()] = sxp;
                } else {
                    deferred_eqs.emplace_back(sxp, arg);
                }
            }
            std::vector<Term*> parts;
            if (out.use_loc()) {
                parts.push_back(out.loc_eq_formula(a1, out.x));
                emit_unused_defaults(a1, out.x, parts);
                parts.push_back(out.loc_eq_formula(a2, out.xp));
                emit_unused_defaults(a2, out.xp, parts);
            }
            if (vc.constraint && vc.constraint != th.true_term()) {
                parts.push_back(substitute_term(th, vc.constraint, subst));
            }
            for (const auto& [lhs, rhs] : deferred_eqs) {
                parts.push_back(th.mk_eq(lhs, substitute_term(th, rhs, subst)));
            }
            Term* raw_conj = mk_conj(th, parts);
            Term* f = (dag_size(raw_conj) > 4000)
                          ? normalize_arith_terms(th, raw_conj, timeout)
                          : normalize_arith_terms(th, simplify_chc_term(th, raw_conj), timeout);
            if (f == th.false_term()) continue;
            bool exact = false;
            Term* elim = eq_elim_non_keep(th, f, keep_xxp, exact, timeout);

            TransEntry te;
            te.origins = vc.origins;
            te.formula = elim;
            te.local_vars = collect_locals(te.formula, out.x_set, &out.xp_set);
            out.trans.push_back(std::move(te));
        } else if (vc.body.has_value() && !vc.head.has_value()) {
            auto it = out.rel_to_active_idx.find(vc.body->rel_id);
            if (it == out.rel_to_active_idx.end()) continue;
            const uint32_t aidx = it->second;

            std::unordered_map<TermVariable*, Term*> subst;
            std::vector<std::pair<Term*, Term*>> deferred_eqs;
            for (size_t j = 0; j < vc.body->args.size(); ++j) {
                Term* arg = vc.body->args[j];
                TermVariable* sx = out.x[out.active_param_slot[aidx][j]];
                if (arg->is_variable() && !subst.count(arg->as_var())) {
                    subst[arg->as_var()] = sx;
                } else {
                    deferred_eqs.emplace_back(sx, arg);
                }
            }
            std::vector<Term*> parts;
            if (out.use_loc()) {
                parts.push_back(out.loc_eq_formula(aidx, out.x));
                emit_unused_defaults(aidx, out.x, parts);
            }
            if (vc.constraint && vc.constraint != th.true_term()) {
                parts.push_back(substitute_term(th, vc.constraint, subst));
            }
            for (const auto& [lhs, rhs] : deferred_eqs) {
                parts.push_back(th.mk_eq(lhs, substitute_term(th, rhs, subst)));
            }
            Term* f = normalize_arith_terms(th, simplify_chc_term(th, mk_conj(th, parts)), timeout);
            if (f == th.false_term()) continue;

            BadEntry be;
            be.origins = vc.origins;
            bool exact = false;
            Term* elim = eq_elim_non_keep(th, f, out.x_set, exact, timeout);
            be.formula = elim;
            be.local_vars = collect_locals(be.formula, out.x_set, nullptr);
            if (exact) {
                be.qf_formula = elim;
            } else {
                bool all_real_locals = !be.local_vars.empty() && !prob.has_ints() && !prob.has_bv();
                for (TermVariable* lv : be.local_vars) {
                    if (!lv->sort()->real_sort()->is_real_sort()) {
                        all_real_locals = false;
                        break;
                    }
                }
                if (all_real_locals && be.local_vars.size() <= 3 && dag_size(be.formula) <= 96) {
                    bool changed = false;
                    Term* qe = mbp::eliminate_lra_quantifiers(
                        th, th.exists(be.local_vars, be.formula), changed);
                    if (qe && !term_contains_quantifier(qe) && is_pure_over_vars(qe, out.x_set)) {
                        be.qf_formula = simplify_chc_term(th, qe);
                        be.formula = be.qf_formula;
                        be.local_vars.clear();
                    }
                }
            }
            if (!be.qf_formula) out.bad_qf_exact = false;
            out.bads.push_back(std::move(be));
        }
    }

    if (out.facts.empty()) {
        auto sol = out.build_solution(th.false_term(), timeout, sat_solver);
        if (sol.has_value()) {
            out.trivial_sat = true;
            out.trivial_solution = std::move(*sol);
            return true;
        }
        out.reject_reason = "empty-facts-reconstruct-failed";
        return false;
    }
    if (out.bads.empty()) {
        auto sol = out.build_solution(th.true_term(), timeout, sat_solver);
        if (sol.has_value()) {
            out.trivial_sat = true;
            out.trivial_solution = std::move(*sol);
            return true;
        }
        out.reject_reason = "empty-bads-reconstruct-failed";
        return false;
    }

    return true;
}


} // namespace helix::chc::ts_detail
