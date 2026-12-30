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

// Reconstruct exact invariants for all inlined linear chain relations (LIFO)
// and all inlined acyclic helpers!
bool LinearTS::reconstruct_inlined_relations(ChcSolution& sol,
                                   const TimeoutHandler* timeout,
                                   const std::string& sat_solver) const {
    Theory& t = *th;

    // 1. LIFO reconstruction of inlined linear chain relations
    for (auto it = linear_inline_stack.rbegin(); it != linear_inline_stack.rend(); ++it) {
        if (is_timed_out(timeout)) return false;
        const LinearInlineRec& rec = *it;
        const RelSym& qr = prob->rels[rec.rel_id];
        std::unordered_set<TermVariable*> q_set(qr.canonical_params.begin(),
                                                qr.canonical_params.end());

        // 1a. Try exact Weakest Precondition (all outgoing edges exact WP -> O(1), works for BV too!)
        bool wp_ok = !rec.out_clauses.empty();
        std::vector<Term*> wp_conjs;
        for (const VirtualClause& oc_raw : rec.out_clauses) {
            VirtualClause oc = clone_virtual_fresh(t, oc_raw, "rwp");
            std::vector<Term*> neg_parts;
            if (oc.constraint && oc.constraint != t.true_term()) neg_parts.push_back(oc.constraint);
            for (size_t j = 0; j < qr.arity() && j < oc.body->args.size(); ++j) {
                neg_parts.push_back(t.mk_eq(qr.canonical_params[j], oc.body->args[j]));
            }
            if (oc.head.has_value()) {
                Term* h_inv = sol.substitute_app(t, *prob, *oc.head);
                neg_parts.push_back(t.mk_not(h_inv));
            }
            bool exact = false;
            Term* neg_bad = eq_elim_non_keep(t, simplify_chc_term(t, mk_conj(t, neg_parts)),
                                             q_set, exact, timeout);
            if (!exact) {
                wp_ok = false;
                break;
            }
            wp_conjs.push_back(simplify_chc_term(t, t.mk_not(neg_bad)));
        }
        if (wp_ok) {
            Term* iq = simplify_chc_term(t, mk_conj(t, wp_conjs));
            if (is_pure_over_vars(iq, q_set)) {
                sol.set(qr.id, qr.fn, qr.canonical_params, iq);
                continue;
            }
        }

        // 1b. Try exact Strongest Postcondition (all incoming edges exact SP -> O(1), works for BV too!)
        bool sp_ok = !rec.in_clauses.empty();
        std::vector<Term*> sp_disjs;
        for (const VirtualClause& ic_raw : rec.in_clauses) {
            VirtualClause ic = clone_virtual_fresh(t, ic_raw, "rsp");
            std::vector<Term*> pos_parts;
            if (ic.constraint && ic.constraint != t.true_term()) pos_parts.push_back(ic.constraint);
            if (ic.body.has_value()) {
                pos_parts.push_back(sol.substitute_app(t, *prob, *ic.body));
            }
            for (size_t j = 0; j < qr.arity() && j < ic.head->args.size(); ++j) {
                pos_parts.push_back(t.mk_eq(qr.canonical_params[j], ic.head->args[j]));
            }
            bool exact = false;
            Term* sp = eq_elim_non_keep(t, simplify_chc_term(t, mk_conj(t, pos_parts)),
                                        q_set, exact, timeout);
            if (!exact) {
                sp_ok = false;
                break;
            }
            sp_disjs.push_back(sp);
        }
        if (sp_ok) {
            Term* iq = simplify_chc_term(t, mk_disj(t, sp_disjs));
            if (is_pure_over_vars(iq, q_set)) {
                sol.set(qr.id, qr.fn, qr.canonical_params, iq);
                continue;
            }
        }

        // 1c. General Craig interpolant between incoming SP (A) and outgoing negated WP (B)
        if (pure_bv || prob->has_bv()) return false;
        std::vector<Term*> a_disjs;
        for (const VirtualClause& ic_raw : rec.in_clauses) {
            VirtualClause ic = clone_virtual_fresh(t, ic_raw, "ria");
            std::vector<Term*> p;
            if (ic.constraint && ic.constraint != t.true_term()) p.push_back(ic.constraint);
            if (ic.body.has_value()) p.push_back(sol.substitute_app(t, *prob, *ic.body));
            for (size_t j = 0; j < qr.arity() && j < ic.head->args.size(); ++j) {
                p.push_back(t.mk_eq(qr.canonical_params[j], ic.head->args[j]));
            }
            a_disjs.push_back(simplify_chc_term(t, mk_conj(t, p)));
        }
        std::vector<Term*> b_disjs;
        for (const VirtualClause& oc_raw : rec.out_clauses) {
            VirtualClause oc = clone_virtual_fresh(t, oc_raw, "rib");
            std::vector<Term*> p;
            if (oc.constraint && oc.constraint != t.true_term()) p.push_back(oc.constraint);
            for (size_t j = 0; j < qr.arity() && j < oc.body->args.size(); ++j) {
                p.push_back(t.mk_eq(qr.canonical_params[j], oc.body->args[j]));
            }
            if (oc.head.has_value()) {
                p.push_back(t.mk_not(sol.substitute_app(t, *prob, *oc.head)));
            }
            b_disjs.push_back(simplify_chc_term(t, mk_conj(t, p)));
        }
        Term* form_a = simplify_chc_term(t, mk_disj(t, a_disjs));
        Term* form_b = simplify_chc_term(t, mk_disj(t, b_disjs));
        Term* itp = compute_clean_interpolant(t, form_a, form_b, qr.canonical_params,
                                              ItpStrength::Direct, timeout, sat_solver, 300);
        if (!itp) return false;
        sol.set(qr.id, qr.fn, qr.canonical_params, itp);
    }

    // 2. Reconstruct inlined acyclic helper relations!
    //    Pass 2a (bottom-up): every helper whose definition is already QF exact gets exact def!
    std::vector<size_t> pending_helpers;
    for (size_t hi = 0; hi < inlined_helpers.size(); ++hi) {
        const InlinedHelperRec& hr = inlined_helpers[hi];
        const RelSym& rs = prob->rels[hr.rel_id];
        if (hr.is_qf_exact && hr.formula) {
            sol.set(rs.id, rs.fn, rs.canonical_params, hr.formula);
        } else {
            pending_helpers.push_back(hi);
        }
    }
    //    Pass 2b (top-down for any non-QF helper with existential locals):
    //    Because callers are processed before callees, every head relation already has `sol[head]`.
    for (auto it = pending_helpers.rbegin(); it != pending_helpers.rend(); ++it) {
        if (is_timed_out(timeout)) return false;
        const InlinedHelperRec& hr = inlined_helpers[*it];
        const RelSym& rs = prob->rels[hr.rel_id];
        std::unordered_set<TermVariable*> h_set(rs.canonical_params.begin(),
                                                rs.canonical_params.end());
        // Build defining formula A from all original clauses in `def_clause_ids`
        std::vector<Term*> a_disjs;
        a_disjs.reserve(hr.def_clause_ids.size());
        bool all_br_exact = !hr.def_clause_ids.empty();
        for (uint32_t dcid : hr.def_clause_ids) {
            const HornClause& dc = prob->clauses[dcid];
            std::unordered_map<TermVariable*, Term*> dsub;
            auto fresh_d = [&](Term* term) -> Term* {
                if (!term) return t.true_term();
                for (TermVariable* fv : term->free_vars()) {
                    if (!dsub.count(fv)) dsub[fv] = t.create_fresh_term_variable("hd", fv->sort());
                }
                return substitute_term(t, term, dsub);
            };
            std::vector<Term*> a_parts;
            if (dc.constraint && dc.constraint != t.true_term()) {
                a_parts.push_back(fresh_d(dc.constraint));
            }
            for (const RelApp& ba : dc.body) {
                RelApp mapped_ba{ba.rel_id, {}};
                for (Term* arg : ba.args) mapped_ba.args.push_back(fresh_d(arg));
                if (sol.find(ba.rel_id)) {
                    a_parts.push_back(sol.substitute_app(t, *prob, mapped_ba));
                } else if (auto hit = rel_to_helper_idx.find(ba.rel_id);
                           hit != rel_to_helper_idx.end()) {
                    const InlinedHelperRec& ch = inlined_helpers[hit->second];
                    const RelSym& crs = prob->rels[ch.rel_id];
                    std::unordered_map<TermVariable*, Term*> csub;
                    for (size_t j = 0; j < crs.arity() && j < mapped_ba.args.size(); ++j) {
                        csub[crs.canonical_params[j]] = mapped_ba.args[j];
                    }
                    for (TermVariable* lv : ch.local_vars) {
                        csub[lv] = t.create_fresh_term_variable("hcl", lv->sort());
                    }
                    a_parts.push_back(substitute_term(t, ch.formula, csub));
                }
            }
            for (size_t j = 0; j < rs.arity() && j < dc.head->args.size(); ++j) {
                a_parts.push_back(t.mk_eq(rs.canonical_params[j], fresh_d(dc.head->args[j])));
            }
            bool br_exact = false;
            Term* br_elim = eq_elim_non_keep(t, simplify_chc_term(t, mk_conj(t, a_parts)),
                                             h_set, br_exact, timeout);
            if (!br_exact) all_br_exact = false;
            a_disjs.push_back(br_elim);
        }
        Term* form_a = simplify_chc_term(t, mk_disj(t, a_disjs));
        if (all_br_exact && is_pure_over_vars(form_a, h_set)) {
            sol.set(rs.id, rs.fn, rs.canonical_params, form_a);
            continue;
        }
        if (pure_bv || prob->has_bv()) return false;

        // Build B as disjunction of all call-site obligations where `hr.rel_id` appears in body
        std::vector<Term*> b_disjs;
        for (const HornClause& cc : prob->clauses) {
            for (size_t bi = 0; bi < cc.body.size(); ++bi) {
                if (cc.body[bi].rel_id != hr.rel_id) continue;
                std::unordered_map<TermVariable*, Term*> csub;
                auto fresh_c = [&](Term* term) -> Term* {
                    if (!term) return t.true_term();
                    for (TermVariable* fv : term->free_vars()) {
                        if (!csub.count(fv)) csub[fv] = t.create_fresh_term_variable("hc", fv->sort());
                    }
                    return substitute_term(t, term, csub);
                };
                std::vector<Term*> bp;
                if (cc.constraint && cc.constraint != t.true_term()) bp.push_back(fresh_c(cc.constraint));
                for (size_t j = 0; j < rs.arity() && j < cc.body[bi].args.size(); ++j) {
                    bp.push_back(t.mk_eq(rs.canonical_params[j], fresh_c(cc.body[bi].args[j])));
                }
                for (size_t bj = 0; bj < cc.body.size(); ++bj) {
                    if (bj == bi) continue;
                    RelApp mb{cc.body[bj].rel_id, {}};
                    for (Term* arg : cc.body[bj].args) mb.args.push_back(fresh_c(arg));
                    if (sol.find(mb.rel_id)) {
                        bp.push_back(sol.substitute_app(t, *prob, mb));
                    } else if (auto hit = rel_to_helper_idx.find(mb.rel_id);
                               hit != rel_to_helper_idx.end()) {
                        const InlinedHelperRec& sib = inlined_helpers[hit->second];
                        const RelSym& srs = prob->rels[sib.rel_id];
                        std::unordered_map<TermVariable*, Term*> ssub;
                        for (size_t j = 0; j < srs.arity() && j < mb.args.size(); ++j) {
                            ssub[srs.canonical_params[j]] = mb.args[j];
                        }
                        for (TermVariable* lv : sib.local_vars) {
                            ssub[lv] = t.create_fresh_term_variable("hsl", lv->sort());
                        }
                        bp.push_back(substitute_term(t, sib.formula, ssub));
                    }
                }
                if (cc.head.has_value()) {
                    RelApp mh{cc.head->rel_id, {}};
                    for (Term* arg : cc.head->args) mh.args.push_back(fresh_c(arg));
                    bp.push_back(t.mk_not(sol.substitute_app(t, *prob, mh)));
                }
                b_disjs.push_back(simplify_chc_term(t, mk_conj(t, bp)));
            }
        }
        if (b_disjs.empty()) {
            sol.set(rs.id, rs.fn, rs.canonical_params, t.true_term());
            continue;
        }
        Term* form_b = simplify_chc_term(t, mk_disj(t, b_disjs));
        Term* itp = compute_clean_interpolant(t, form_a, form_b, rs.canonical_params,
                                              ItpStrength::Strong, timeout, sat_solver, 300);
        if (!itp) return false;
        sol.set(rs.id, rs.fn, rs.canonical_params, itp);
    }
    return true;
}

std::optional<ChcSolution> LinearTS::build_solution(Term* ts_inv,
                                          const TimeoutHandler* timeout,
                                          const std::string& sat_solver) const {
    ChcSolution sol;
    for (const RelSym& r : prob->rels) {
        if (rel_to_helper_idx.count(r.id) || linear_inlined_rels.count(r.id)) continue;
        auto it = rel_to_active_idx.find(r.id);
        if (it == rel_to_active_idx.end()) {
            // !fwd_reachable or peeled 0-ary sink -> false; fwd_reachable && !bwd_reachable -> true!
            bool dead_safe_true = fwd_reachable_rels.count(r.id) &&
                                  !bwd_reachable_rels.count(r.id) &&
                                  !peeled_sink_rels.count(r.id);
            sol.set(r.id, r.fn, r.canonical_params,
                    dead_safe_true ? th->true_term() : th->false_term());
            continue;
        }
        const uint32_t aidx = it->second;
        std::unordered_map<TermVariable*, Term*> subst;
        subst.reserve(x.size() * 2 + 1);
        if (loc_enc == LocEncoding::IntLoc) {
            subst[x[0]] = th->numeral(static_cast<int64_t>(aidx), th->int_sort());
        } else if (loc_enc == LocEncoding::RealLoc) {
            subst[x[0]] = th->constant(Rational::value_of(static_cast<int64_t>(aidx)),
                                       th->real_sort());
        } else if (loc_enc == LocEncoding::BoolBits) {
            for (uint32_t b = 0; b < loc_var_count; ++b) {
                bool bit = ((aidx >> b) & 1u) != 0;
                subst[x[b]] = bit ? th->true_term() : th->false_term();
            }
        }
        std::vector<bool> slot_used(x.size(), false);
        for (size_t j = 0; j < r.arity(); ++j) {
            uint32_t s = active_param_slot[aidx][j];
            subst[x[s]] = r.canonical_params[j];
            slot_used[s] = true;
        }
        for (size_t s = loc_var_count; s < x.size(); ++s) {
            if (!slot_used[s]) {
                subst[x[s]] = default_const_for_sort(*th, x[s]->sort());
            }
        }
        Term* body = simplify_chc_term(*th, substitute_term(*th, ts_inv, subst));
        sol.set(r.id, r.fn, r.canonical_params, body);
    }
    if (!reconstruct_inlined_relations(sol, timeout, sat_solver)) {
        return std::nullopt;
    }
    return sol;
}

bool LinearTS::origin_is_deterministic(const CexOrigin& orig) {
    if (orig.branches.size() != 1) return false;
    for (const auto& sc : orig.branches[0].slot_children) {
        if (sc && !origin_is_deterministic(*sc)) return false;
    }
    return true;
}

bool LinearTS::emit_origin_step(ChcCounterexample& cex,
                             const CexOrigin& orig,
                             std::optional<uint32_t> linear_prev,
                             uint32_t& out_node_id,
                             size_t max_nodes) {
    if (cex.nodes.size() >= max_nodes || orig.branches.size() != 1) return false;
    const HelperBranchOrigin& br = orig.branches[0];
    std::vector<uint32_t> children;
    children.reserve(br.slot_children.size());
    for (const auto& sc : br.slot_children) {
        if (sc) {
            uint32_t cid = 0;
            if (!emit_origin_step(cex, *sc, std::nullopt, cid, max_nodes)) return false;
            children.push_back(cid);
        } else {
            if (!linear_prev.has_value()) return false;
            children.push_back(*linear_prev);
        }
    }
    if (cex.nodes.size() >= max_nodes) return false;
    CexNode node;
    node.id = static_cast<uint32_t>(cex.nodes.size());
    node.clause_id = br.orig_clause_id;
    node.children = std::move(children);
    out_node_id = node.id;
    cex.nodes.push_back(std::move(node));
    return true;
}

// Resolve a concrete derivation chain containing multi-clause acyclic helpers into a pure
// single-clause tree ChcCounterexample via one fast SAT query with per-branch selectors.
std::optional<ChcCounterexample> LinearTS::resolve_origin_chain_cex(
    const ChcProblem& prob,
    WorkerMode mode,
    const std::vector<CexOrigin>& all_steps,
    const TimeoutHandler* timeout,
    const std::string& sat_solver,
    size_t max_nodes) {
    if (all_steps.empty()) return std::nullopt;
    bool all_det = true;
    for (const CexOrigin& st : all_steps) {
        if (!origin_is_deterministic(st)) {
            all_det = false;
            break;
        }
    }
    if (all_det) {
        ChcCounterexample cex;
        cex.valid = true;
        std::optional<uint32_t> prev;
        for (const CexOrigin& step : all_steps) {
            uint32_t nid = 0;
            if (!emit_origin_step(cex, step, prev, nid, max_nodes)) return std::nullopt;
            prev = nid;
        }
        if (!prev.has_value()) return std::nullopt;
        cex.root = *prev;
        return cex;
    }

    // General path: encode multi-branch helper choices with Boolean selectors in 1 SMT call!
    Theory& t = *prob.th;
    struct EncNode {
        const CexOrigin* orig = nullptr;
        std::vector<Term*> branch_sels; // empty if single-branch
        std::vector<std::vector<std::unique_ptr<EncNode>>> branch_children;
    };

    uint32_t vctr = 0;
    auto mk_rel_vars = [&](uint32_t rid) -> std::vector<TermVariable*> {
        std::vector<TermVariable*> vs;
        const auto& sorts = prob.rels[rid].arg_sorts;
        vs.reserve(sorts.size());
        for (Sort* s : sorts) {
            vs.push_back(t.create_fresh_term_variable("cx_" + std::to_string(vctr++), s));
        }
        return vs;
    };

    std::function<Term*(const CexOrigin&,
                        const std::vector<TermVariable*>&,
                        const std::vector<TermVariable*>&,
                        EncNode&)>
        encode = [&](const CexOrigin& orig,
                     const std::vector<TermVariable*>& head_vars,
                     const std::vector<TermVariable*>& lin_prev_vars,
                     EncNode& out_enc) -> Term* {
        out_enc.orig = &orig;
        const size_t nb = orig.branches.size();
        out_enc.branch_children.resize(nb);
        if (nb > 1) out_enc.branch_sels.reserve(nb);

        std::vector<Term*> top_parts;
        for (size_t bi = 0; bi < nb; ++bi) {
            const HelperBranchOrigin& br = orig.branches[bi];
            const HornClause& c = prob.clauses[br.orig_clause_id];
            std::unordered_map<TermVariable*, Term*> csub;
            auto fresh_c = [&](Term* term) -> Term* {
                if (!term) return t.true_term();
                for (TermVariable* fv : term->free_vars()) {
                    if (!csub.count(fv)) {
                        csub[fv] = t.create_fresh_term_variable("cv_" + std::to_string(vctr++),
                                                                fv->sort());
                    }
                }
                return substitute_term(t, term, csub);
            };

            std::vector<Term*> bparts;
            if (c.constraint && c.constraint != t.true_term()) {
                bparts.push_back(fresh_c(c.constraint));
            }
            if (c.head.has_value()) {
                for (size_t j = 0; j < head_vars.size() && j < c.head->args.size(); ++j) {
                    bparts.push_back(t.mk_eq(head_vars[j], fresh_c(c.head->args[j])));
                }
            }
            out_enc.branch_children[bi].resize(br.slot_children.size());
            for (size_t sj = 0; sj < br.slot_children.size(); ++sj) {
                const RelApp& ba = c.body[sj];
                if (br.slot_children[sj]) {
                    auto ch_vars = mk_rel_vars(ba.rel_id);
                    for (size_t j = 0; j < ch_vars.size() && j < ba.args.size(); ++j) {
                        bparts.push_back(t.mk_eq(ch_vars[j], fresh_c(ba.args[j])));
                    }
                    out_enc.branch_children[bi][sj] = std::make_unique<EncNode>();
                    bparts.push_back(encode(*br.slot_children[sj], ch_vars, {},
                                            *out_enc.branch_children[bi][sj]));
                } else {
                    for (size_t j = 0; j < lin_prev_vars.size() && j < ba.args.size(); ++j) {
                        bparts.push_back(t.mk_eq(lin_prev_vars[j], fresh_c(ba.args[j])));
                    }
                }
            }
            Term* bf = mk_conj(t, bparts);
            if (nb == 1) {
                top_parts.push_back(bf);
            } else {
                Term* sel = t.create_fresh_term_variable("csel_" + std::to_string(vctr++),
                                                         t.bool_sort());
                out_enc.branch_sels.push_back(sel);
                top_parts.push_back(t.mk_implies(sel, bf));
            }
        }
        if (nb > 1) top_parts.push_back(mk_disj(t, out_enc.branch_sels));
        return mk_conj(t, top_parts);
    };

    ChcWorkerSolver w(t, mode, 0, timeout, sat_solver);
    std::vector<EncNode> step_encs(all_steps.size());
    std::vector<TermVariable*> prev_vars;
    for (size_t si = 0; si < all_steps.size(); ++si) {
        const CexOrigin& st = all_steps[si];
        if (st.branches.empty()) return std::nullopt;
        const HornClause& c0 = prob.clauses[st.branches[0].orig_clause_id];
        std::vector<TermVariable*> cur_vars;
        if (c0.head.has_value()) cur_vars = mk_rel_vars(c0.head->rel_id);
        w.assert_formula(encode(st, cur_vars, prev_vars, step_encs[si]));
        prev_vars = std::move(cur_vars);
    }
    if (w.check_sat() != LBool::SAT) return std::nullopt;

    ChcCounterexample cex;
    cex.valid = true;
    std::function<bool(const EncNode&, std::optional<uint32_t>, uint32_t&)> emit_enc =
        [&](const EncNode& en, std::optional<uint32_t> lin_prev, uint32_t& out_id) -> bool {
        if (cex.nodes.size() >= max_nodes) return false;
        size_t chosen = 0;
        if (!en.branch_sels.empty()) {
            for (size_t bi = 0; bi < en.branch_sels.size(); ++bi) {
                if (w.eval(en.branch_sels[bi]) == t.true_term()) {
                    chosen = bi;
                    break;
                }
            }
        }
        const HelperBranchOrigin& br = en.orig->branches[chosen];
        std::vector<uint32_t> children;
        children.reserve(br.slot_children.size());
        for (size_t sj = 0; sj < br.slot_children.size(); ++sj) {
            if (en.branch_children[chosen][sj]) {
                uint32_t cid = 0;
                if (!emit_enc(*en.branch_children[chosen][sj], std::nullopt, cid)) return false;
                children.push_back(cid);
            } else {
                if (!lin_prev.has_value()) return false;
                children.push_back(*lin_prev);
            }
        }
        if (cex.nodes.size() >= max_nodes) return false;
        CexNode node;
        node.id = static_cast<uint32_t>(cex.nodes.size());
        node.clause_id = br.orig_clause_id;
        node.children = std::move(children);
        out_id = node.id;
        cex.nodes.push_back(std::move(node));
        return true;
    };

    std::optional<uint32_t> prev;
    for (size_t si = 0; si < step_encs.size(); ++si) {
        uint32_t nid = 0;
        if (!emit_enc(step_encs[si], prev, nid)) return std::nullopt;
        prev = nid;
    }
    if (!prev.has_value()) return std::nullopt;
    cex.root = *prev;
    return cex;
}

std::optional<ChcCounterexample> LinearTS::build_cex(size_t fact_idx,
                                           const std::vector<size_t>& trans_indices,
                                           size_t bad_idx,
                                           const TimeoutHandler* timeout,
                                           const std::string& sat_solver) const {
    if (fact_idx >= facts.size() || bad_idx >= bads.size()) return std::nullopt;
    std::vector<CexOrigin> all_steps;
    all_steps.insert(all_steps.end(), facts[fact_idx].origins.begin(),
                     facts[fact_idx].origins.end());
    for (size_t tidx : trans_indices) {
        if (tidx >= trans.size()) return std::nullopt;
        all_steps.insert(all_steps.end(), trans[tidx].origins.begin(),
                         trans[tidx].origins.end());
    }
    all_steps.insert(all_steps.end(), bads[bad_idx].origins.begin(),
                     bads[bad_idx].origins.end());
    return resolve_origin_chain_cex(*prob, worker_mode(), all_steps, timeout, sat_solver);
}

// =========================================================================
// Houdini 1-Inductive Auxiliary Invariant Discovery (Guarded & Fast)
// =========================================================================

AuxInvResult discover_aux_invariants(const LinearTS& ts,
                                     bool use_karr,
                                     bool use_interval,
                                     const TimeoutHandler* timeout,
                                     const std::string& sat_solver) {
    AuxInvResult res;
    Theory& th = *ts.th;
    res.conjunction = th.true_term();
    const ChcProblem& prob = *ts.prob;

    // Seed location domain invariant (`0 <= loc <= m-1`) when using Int/Real location encoding
    if (ts.loc_enc == LocEncoding::IntLoc || ts.loc_enc == LocEncoding::RealLoc) {
        Term* dom = ts.loc_domain_formula(ts.x);
        if (dom && dom != th.true_term()) {
            res.invariants.push_back(dom);
            res.conjunction = dom;
        }
    }

    if (is_timed_out(timeout)) return res;

    // On truly massive transition systems (very high arity or giant DAG), keep aux mining
    // lightweight so we don't burn the solver budget before Split-TPA / k-Induction starts!
    size_t total_tr_dag = 0;
    for (const TransEntry& te : ts.trans) total_tr_dag += dag_size(te.formula);
    const bool huge_ts = (ts.x.size() > 256 || total_tr_dag > 18000);

    std::vector<Term*> candidates;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
    auto add_cand = [&](Term* t) {
        if (!t || candidates.size() >= (huge_ts ? 48u : 160u)) return;
        t = simplify_chc_term(th, t);
        if (t == th.true_term() || t == th.false_term()) return;
        if (!is_pure_over_vars(t, ts.x_set)) return;
        if (dag_size(t) > 64) return;
        if (seen.insert(t).second) candidates.push_back(t);
    };

    int64_t karr_ms = compute_slice_ms(timeout, 90, 25, 8);
    int64_t houdini_ms = compute_slice_ms(timeout, huge_ts ? 100 : 220, 45, 5);

    std::vector<Term*> karr_cands;
    if (use_karr && !huge_ts && ts.x.size() <= 120 && total_tr_dag <= 12000 &&
        (prob.has_ints() || prob.has_reals()) && !prob.has_bv() && prob.rels.size() <= 128 &&
        ts.inlined_helpers.empty() && !is_timed_out(timeout)) {
        ScopedSliceTimeout karr_tmo(timeout, karr_ms);
        auto karr_invs = KarrAffineAnalyzer::analyze(prob, &karr_tmo);
        auto exported = KarrAffineAnalyzer::export_invariants(
            prob, karr_invs, /*include_unreachable_false=*/false);
        for (const auto& [rid, list] : exported) {
            for (Term* inv : list) {
                std::vector<Term*> conjs;
                flatten_conjunction(inv, conjs);
                for (Term* c : conjs) {
                    if (Term* lifted = ts.lift_rel_pred(rid, c)) {
                        size_t prev_sz = candidates.size();
                        add_cand(lifted);
                        if (candidates.size() > prev_sz) karr_cands.push_back(candidates.back());
                    }
                }
            }
        }
    }

    if (use_interval && !huge_ts && ts.x.size() <= 64 && total_tr_dag <= 3500 &&
        prob.clauses.size() <= 64 && (prob.has_ints() || prob.has_reals()) &&
        !prob.has_bv() && prob.rels.size() <= 64 && ts.inlined_helpers.empty() &&
        !is_timed_out(timeout)) {
        PredStore store(prob);
        IntervalPropagator::mine_predicates(prob, store, /*run_karr=*/false);
        for (uint32_t rid : ts.active_rels) {
            for (Term* p : store.preds(rid)) {
                if (Term* lifted = ts.lift_rel_pred(rid, p)) add_cand(lifted);
            }
        }
    }

    // Direct Init conjuncts + numeric directional relaxations + negated Bad_qf conjuncts
    if (ts.facts.size() == 1) {
        std::vector<Term*> iconjs;
        flatten_conjunction(ts.facts[0].formula, iconjs);
        for (Term* c : iconjs) {
            if (!is_pure_over_vars(c, ts.x_set)) continue;
            add_cand(c);
            if (!huge_ts && c->is_application() &&
                c->as_app()->function()->name() == smtlib::EQUALS &&
                c->as_app()->num_params() == 2) {
                Term* a = c->as_app()->param(0);
                Term* b = c->as_app()->param(1);
                Sort* rs = a->sort()->real_sort();
                if (rs->is_int_sort() || rs->is_real_sort()) {
                    Sort* s2[2] = {rs, rs};
                    FunctionSymbol* leq = th.get_function(smtlib::LEQ, s2);
                    add_cand(th.term(leq, a, b));
                    add_cand(th.term(leq, b, a));
                }
            }
        }
    }
    if (!ts.use_loc()) {
        for (const BadEntry& be : ts.bads) {
            if (!be.qf_formula) continue;
            std::vector<Term*> bconjs;
            flatten_conjunction(be.qf_formula, bconjs);
            if (bconjs.size() <= 6) {
                for (Term* bc : bconjs) add_cand(th.mk_not(bc));
            }
        }
    }

    if (candidates.empty() || is_timed_out(timeout)) return res;

    ScopedSliceTimeout houdini_tmo(timeout, houdini_ms);
    std::vector<bool> alive(candidates.size(), true);
    size_t alive_count = candidates.size();

    // 4a. Batch initiation filter
    {
        ChcWorkerSolver init_w(th, ts.worker_mode(), 0, &houdini_tmo, sat_solver);
        init_w.assert_formula(ts.instantiate_init(ts.x, nullptr, "h_init"));
        bool init_ok = true;
        while (alive_count > 0 && !is_timed_out(&houdini_tmo)) {
            std::vector<Term*> negs;
            negs.reserve(alive_count);
            for (size_t i = 0; i < candidates.size(); ++i) {
                if (alive[i]) negs.push_back(th.mk_not(candidates[i]));
            }
            init_w.push(1);
            init_w.assert_formula(mk_disj(th, negs));
            LBool r = init_w.check_sat();
            if (r == LBool::UNSAT) {
                init_w.pop(1);
                break;
            }
            if (r == LBool::SAT) {
                size_t dropped = 0;
                for (size_t i = 0; i < candidates.size(); ++i) {
                    if (!alive[i]) continue;
                    Term* ev = init_w.eval(candidates[i]);
                    if (ev == th.false_term()) {
                        alive[i] = false;
                        --alive_count;
                        ++dropped;
                    }
                }
                init_w.pop(1);
                if (dropped == 0) {
                    for (size_t i = 0; i < candidates.size() && !is_timed_out(&houdini_tmo); ++i) {
                        if (!alive[i]) continue;
                        init_w.push(1);
                        init_w.assert_formula(th.mk_not(candidates[i]));
                        LBool ri = init_w.check_sat();
                        init_w.pop(1);
                        if (ri != LBool::UNSAT) {
                            alive[i] = false;
                            --alive_count;
                            break;
                        }
                    }
                }
            } else {
                init_w.pop(1);
                init_ok = false;
                break;
            }
        }
        if (!init_ok || is_timed_out(&houdini_tmo)) alive_count = 0;
    }

    if (alive_count == 0 || is_timed_out(&houdini_tmo)) return res;

    // 4b. Batch consecution fixedpoint filter
    std::vector<Term*> primed_cands(candidates.size(), nullptr);
    for (size_t i = 0; i < candidates.size(); ++i) {
        if (alive[i]) primed_cands[i] = rename_state_vars(th, candidates[i], ts.x, ts.xp);
    }

    ChcWorkerSolver step_w(th, ts.worker_mode(), 0, &houdini_tmo, sat_solver);
    if (res.conjunction != th.true_term()) step_w.assert_formula(res.conjunction);
    step_w.assert_formula(ts.instantiate_trans(ts.x, ts.xp, nullptr, "h_tr"));
    std::vector<Term*> act_lits(candidates.size(), nullptr);
    for (size_t i = 0; i < candidates.size(); ++i) {
        if (!alive[i]) continue;
        Term* al = th.create_fresh_term_variable("h_act_" + std::to_string(i), th.bool_sort());
        act_lits[i] = al;
        step_w.assert_formula(th.mk_implies(al, candidates[i]));
    }

    bool converged = false;
    while (alive_count > 0 && !is_timed_out(&houdini_tmo)) {
        std::vector<Term*> assumps;
        std::vector<Term*> neg_primed;
        assumps.reserve(alive_count);
        neg_primed.reserve(alive_count);
        for (size_t i = 0; i < candidates.size(); ++i) {
            if (alive[i]) {
                assumps.push_back(act_lits[i]);
                neg_primed.push_back(th.mk_not(primed_cands[i]));
            }
        }
        step_w.push(1);
        step_w.assert_formula(mk_disj(th, neg_primed));
        LBool r = step_w.check_sat_assuming(assumps);
        if (r == LBool::UNSAT) {
            step_w.pop(1);
            converged = true;
            break;
        }
        if (r == LBool::SAT) {
            size_t dropped = 0;
            for (size_t i = 0; i < candidates.size(); ++i) {
                if (!alive[i]) continue;
                Term* ev = step_w.eval(primed_cands[i]);
                if (ev == th.false_term()) {
                    alive[i] = false;
                    --alive_count;
                    ++dropped;
                }
            }
            step_w.pop(1);
            if (dropped == 0) {
                for (size_t i = 0; i < candidates.size() && !is_timed_out(&houdini_tmo); ++i) {
                    if (!alive[i]) continue;
                    step_w.push(1);
                    step_w.assert_formula(th.mk_not(primed_cands[i]));
                    LBool ri = step_w.check_sat_assuming(assumps);
                    step_w.pop(1);
                    if (ri != LBool::UNSAT) {
                        alive[i] = false;
                        --alive_count;
                        break;
                    }
                }
            }
        } else {
            step_w.pop(1);
            break;
        }
    }

    if (!converged) {
        if (!karr_cands.empty() && !is_timed_out(timeout)) {
            Term* kc = simplify_chc_term(th, mk_conj(th, karr_cands));
            ScopedSliceTimeout ktmo(timeout, 50);
            ChcWorkerSolver wi(th, ts.worker_mode(), 0, &ktmo, sat_solver);
            wi.assert_formula(ts.instantiate_init(ts.x, nullptr, "hk_i"));
            wi.assert_formula(th.mk_not(kc));
            if (wi.check_sat() == LBool::UNSAT &&
                check_ts_consecution(ts, kc, nullptr, nullptr, &ktmo, sat_solver)) {
                for (Term* k : karr_cands) res.invariants.push_back(k);
                res.conjunction = simplify_chc_term(th, mk_conj(th, res.invariants));
            }
        }
        return res;
    }

    for (size_t i = 0; i < candidates.size(); ++i) {
        if (alive[i]) res.invariants.push_back(candidates[i]);
    }
    res.conjunction = simplify_chc_term(th, mk_conj(th, res.invariants));
    return res;
}


// =========================================================================
// 1-Inductive Invariant Verification & Model Helpers on LinearTS
// =========================================================================

bool check_ts_1inductive(const LinearTS& ts,
                         Term* inv,
                         const TimeoutHandler* timeout,
                         const std::string& sat_solver) {
    if (!inv) return false;
    Theory& th = *ts.th;
    if (!is_pure_over_vars(inv, ts.x_set)) return false;

    ChcWorkerSolver w(th, ts.worker_mode(), 0, timeout, sat_solver);
    // 1. Init(x) /\ !inv(x) UNSAT
    w.push(1);
    w.assert_formula(ts.instantiate_init(ts.x, nullptr, "chk_i"));
    w.assert_formula(th.mk_not(inv));
    LBool r1 = w.check_sat();
    w.pop(1);
    if (r1 != LBool::UNSAT) return false;

    // 2. inv(x) /\ Bad(x) UNSAT
    w.push(1);
    w.assert_formula(inv);
    w.assert_formula(ts.instantiate_bad(ts.x, nullptr, "chk_b"));
    LBool r2 = w.check_sat();
    w.pop(1);
    if (r2 != LBool::UNSAT) return false;

    // 3. inv(x) /\ T(x, x') /\ !inv(x') UNSAT
    if (!ts.trans.empty()) {
        w.assert_formula(inv);
        w.assert_formula(ts.instantiate_trans(ts.x, ts.xp, nullptr, "chk_t"));
        w.assert_formula(th.mk_not(rename_state_vars(th, inv, ts.x, ts.xp)));
        if (w.check_sat() != LBool::UNSAT) return false;
    }
    return true;
}

bool check_ts_consecution(const LinearTS& ts,
                          Term* inv,
                          Term* extra_ctx_x,
                          Term* extra_ctx_xp,
                          const TimeoutHandler* timeout,
                          const std::string& sat_solver) {
    if (!inv) return false;
    if (ts.trans.empty()) return true;
    Theory& th = *ts.th;
    ChcWorkerSolver w(th, ts.worker_mode(), 0, timeout, sat_solver);
    if (extra_ctx_x && extra_ctx_x != th.true_term()) w.assert_formula(extra_ctx_x);
    w.assert_formula(inv);
    w.assert_formula(ts.instantiate_trans(ts.x, ts.xp, nullptr, "cons_t"));
    if (extra_ctx_xp && extra_ctx_xp != th.true_term()) w.assert_formula(extra_ctx_xp);
    w.assert_formula(th.mk_not(rename_state_vars(th, inv, ts.x, ts.xp)));
    return w.check_sat() == LBool::UNSAT;
}

size_t pick_firing_index(Theory& th,
                         ChcWorkerSolver& worker,
                         const std::vector<Term*>& selectors,
                         size_t num_entries) {
    if (num_entries <= 1 || selectors.empty()) return 0;
    for (size_t i = 0; i < selectors.size(); ++i) {
        Term* ev = worker.eval(selectors[i]);
        if (ev == th.true_term()) return i;
    }
    return 0;
}

// Extract a pure conjunctive, `or`-free, `ite`-free prime implicant of `formulas` along the
// active SAT model `eval_fn`:
//   - Collapses `(or ...)`, `(implies ...)`, Boolean `(ite ...)`, Boolean `(= ...)` to active branch
//   - Resolves term-level `(ite c t e)` to `t` (+ implicant of `c`) or `e` (+ implicant of `!c`)
// Guarantees O(active-branch size) work even on giant multi-phase / concurrent transition relations!

namespace {

bool extract_model_implicant(Theory& th,
                             const mbp::EvalFn& eval_fn,
                             const std::vector<Term*>& formulas,
                             std::vector<Term*>& out_lits,
                             size_t max_lits = 256) {
    out_lits.clear();
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_pos, seen_neg, lit_set;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> term_memo;
    std::vector<std::pair<Term*, bool>> work;
    work.reserve(formulas.size() + 32);
    for (Term* f : formulas) {
        if (f && f != th.true_term()) work.emplace_back(f, true);
    }

    // Resolve all term-level `(ite c t e)` inside a term along `eval_fn`, pushing guard obligations
    // onto `work`!
    std::function<Term*(Term*)> resolve_term_ites = [&](Term* t) -> Term* {
        if (!t || t->is_constant() || t->is_variable()) return t;
        if (auto it = term_memo.find(t); it != term_memo.end()) return it->second;
        Term* res = t;
        if (t->is_application()) {
            auto* app = t->as_app();
            std::string_view fn = app->function()->name();
            if (fn == smtlib::ITE && app->num_params() == 3) {
                Term* cond = app->param(0);
                Term* cv = eval_fn(cond);
                if (cv == th.true_term()) {
                    work.emplace_back(cond, true);
                    res = resolve_term_ites(app->param(1));
                } else if (cv == th.false_term()) {
                    work.emplace_back(cond, false);
                    res = resolve_term_ites(app->param(2));
                } else {
                    res = nullptr;
                }
            } else {
                std::vector<Term*> args;
                args.reserve(app->num_params());
                bool changed = false;
                for (Term* p : app->parameters()) {
                    Term* np = resolve_term_ites(p);
                    if (!np) {
                        res = nullptr;
                        break;
                    }
                    if (np != p) changed = true;
                    args.push_back(np);
                }
                if (res && changed) res = th.term(app->function(), args);
            }
        } else if (t->is_annotated()) {
            res = resolve_term_ites(t->as_annot()->subterm());
        } else if (t->is_let()) {
            res = nullptr;
        }
        term_memo[t] = res;
        return res;
    };

    size_t steps = 0;
    while (!work.empty()) {
        if (++steps > 4096 || out_lits.size() > max_lits) return false;
        auto [t, pos] = work.back();
        work.pop_back();
        if (!t) continue;
        if (t->is_annotated()) {
            work.emplace_back(t->as_annot()->subterm(), pos);
            continue;
        }
        if (t == th.true_term()) {
            if (!pos) return false;
            continue;
        }
        if (t == th.false_term()) {
            if (pos) return false;
            continue;
        }
        auto& vis = pos ? seen_pos : seen_neg;
        if (!vis.insert(t).second) continue;

        if (t->is_variable()) {
            Term* lit = pos ? t : th.mk_not(t);
            if (lit_set.insert(lit).second) out_lits.push_back(lit);
            continue;
        }
        if (!t->is_application()) return false;

        auto* app = t->as_app();
        std::string_view fn = app->function()->name();
        if (fn == smtlib::NOT && app->num_params() == 1) {
            work.emplace_back(app->param(0), !pos);
            continue;
        }
        if (fn == smtlib::AND) {
            if (pos) {
                for (Term* p : app->parameters()) work.emplace_back(p, true);
            } else {
                bool picked = false;
                for (Term* p : app->parameters()) {
                    if (eval_fn(p) == th.false_term()) {
                        work.emplace_back(p, false);
                        picked = true;
                        break;
                    }
                }
                if (!picked) return false;
            }
            continue;
        }
        if (fn == smtlib::OR) {
            if (!pos) {
                for (Term* p : app->parameters()) work.emplace_back(p, false);
            } else {
                bool picked = false;
                for (Term* p : app->parameters()) {
                    if (eval_fn(p) == th.true_term()) {
                        work.emplace_back(p, true);
                        picked = true;
                        break;
                    }
                }
                if (!picked) return false;
            }
            continue;
        }
        if (fn == smtlib::IMPLIES && app->num_params() == 2) {
            Term* a = app->param(0);
            Term* b = app->param(1);
            if (!pos) {
                work.emplace_back(a, true);
                work.emplace_back(b, false);
            } else {
                if (eval_fn(a) == th.false_term()) work.emplace_back(a, false);
                else if (eval_fn(b) == th.true_term()) work.emplace_back(b, true);
                else return false;
            }
            continue;
        }
        if (fn == smtlib::XOR && app->num_params() == 2) {
            Term* a = app->param(0);
            Term* b = app->param(1);
            Term* av = eval_fn(a);
            if (av == th.true_term()) {
                work.emplace_back(a, true);
                work.emplace_back(b, !pos);
            } else if (av == th.false_term()) {
                work.emplace_back(a, false);
                work.emplace_back(b, pos);
            } else {
                return false;
            }
            continue;
        }
        if (fn == smtlib::ITE && app->num_params() == 3 && t->sort()->real_sort()->is_bool_sort()) {
            Term* cond = app->param(0);
            Term* cv = eval_fn(cond);
            if (cv == th.true_term()) {
                work.emplace_back(cond, true);
                work.emplace_back(app->param(1), pos);
            } else if (cv == th.false_term()) {
                work.emplace_back(cond, false);
                work.emplace_back(app->param(2), pos);
            } else {
                return false;
            }
            continue;
        }
        if (fn == smtlib::EQUALS && app->num_params() == 2 &&
            app->param(0)->sort()->real_sort()->is_bool_sort()) {
            Term* a = app->param(0);
            Term* b = app->param(1);
            Term* av = eval_fn(a);
            if (av == th.true_term()) {
                work.emplace_back(a, true);
                work.emplace_back(b, pos);
            } else if (av == th.false_term()) {
                work.emplace_back(a, false);
                work.emplace_back(b, !pos);
            } else {
                return false;
            }
            continue;
        }

        // Atomic theory predicate (resolve any nested term-level ITEs along the model!)
        Term* resolved = resolve_term_ites(t);
        if (!resolved) return false;
        Term* lit = pos ? resolved : th.mk_not(resolved);
        if (lit_set.insert(lit).second) out_lits.push_back(lit);
    }
    return !out_lits.empty() && out_lits.size() <= max_lits;
}

// Project a SAT model of `formulas` onto `keep_vars` via:
//   1) `extract_model_implicant` (collapses ALL `or`/`implies`/`ite` to 1 linear conjunctive path!)
//   2) `eq_elim_non_keep` (eliminates 90%+ primed/local equalities in O(N) time!)
//   3) Guarded `mbp::generalize_model` ONLY when <= 16 elim vars remain (zero FM blowup/hang!)

} // namespace

Term* project_implicant_mbp(Theory& th,
                            const mbp::EvalFn& eval_fn,
                            const std::vector<Term*>& formulas,
                            const std::vector<TermVariable*>& keep_vars,
                            const std::vector<TermVariable*>& canon_vars,
                            size_t max_out_dag,
                            bool allow_bv) {
    if (formulas.empty()) return nullptr;
    for (Term* f : formulas) {
        if (f && term_contains_quantifier(f)) return nullptr;
    }

    std::vector<Term*> imp_lits;
    if (!extract_model_implicant(th, eval_fn, formulas, imp_lits, 200)) return nullptr;

    std::unordered_set<TermVariable*> keep_set(keep_vars.begin(), keep_vars.end());
    Term* imp_conj = mk_conj(th, imp_lits);
    bool exact = false;
    Term* reduced = eq_elim_non_keep(th, imp_conj, keep_set, exact);
    if (!reduced || reduced == th.false_term()) return nullptr;
    if (reduced == th.true_term()) return nullptr;

    if (exact) {
        Term* simp = simplify_chc_term(th, reduced);
        if (simp && simp != th.true_term() && simp != th.false_term() &&
            is_pure_over_vars(simp, keep_set) && dag_size(simp) <= max_out_dag) {
            return rename_state_vars(th, simp, keep_vars, canon_vars);
        }
        return nullptr;
    }

    // Collect remaining variables to eliminate via MBP (strictly capped to avoid FM blowup!)
    std::vector<Term*> red_lits;
    flatten_conjunction(reduced, red_lits);
    if (red_lits.empty() || red_lits.size() > 160) return nullptr;

    std::vector<Term*> elim_terms;
    std::unordered_set<TermVariable*> seen_elim;
    for (Term* l : red_lits) {
        for (TermVariable* fv : l->free_vars()) {
            if (keep_set.count(fv)) continue;
            Sort* rs = fv->sort()->real_sort();
            if (!rs->is_int_sort() && !rs->is_real_sort() && !rs->is_bool_sort() &&
                !(allow_bv && rs->is_bitvec_sort())) {
                return nullptr;
            }
            if (seen_elim.insert(fv).second) elim_terms.push_back(fv);
        }
    }
    if (elim_terms.empty()) {
        Term* simp = simplify_chc_term(th, reduced);
        if (simp && simp != th.true_term() && simp != th.false_term() &&
            is_pure_over_vars(simp, keep_set) && dag_size(simp) <= max_out_dag) {
            return rename_state_vars(th, simp, keep_vars, canon_vars);
        }
        return nullptr;
    }
    if (elim_terms.size() > 16) return nullptr;

    try {
        Term* proj = mbp::generalize_model(th, eval_fn, red_lits, elim_terms,
                                           mbp::GenMode::PROJ_LOCAL, 8);
        if (proj && proj != th.false_term() && proj != th.true_term() &&
            is_pure_over_vars(proj, keep_set) && dag_size(proj) <= max_out_dag) {
            Term* simp = simplify_chc_term(th, proj);
            if (simp && simp != th.true_term() && simp != th.false_term()) {
                return rename_state_vars(th, simp, keep_vars, canon_vars);
            }
        }
    } catch (const std::exception&) {
    }
    return nullptr;
}

// Extract a generalized cube over canonical `ts.x` from an active SAT model in `w`,
// projecting `formulas_over_state` onto `keep_vars` via implicant+MBP (with point-model fallback).

Term* extract_mbp_state_cube(const LinearTS& ts,
                             ChcWorkerSolver& w,
                             const std::vector<TermVariable*>& keep_vars,
                             const std::vector<Term*>& formulas,
                             bool allow_mbp) {
    Theory& th = *ts.th;

    if (allow_mbp && !formulas.empty()) {
        mbp::EvalFn eval_fn = [&](Term* t) -> Term* { return w.eval(t); };
        if (Term* proj = project_implicant_mbp(th, eval_fn, formulas, keep_vars, ts.x, 512, true)) {
            return proj;
        }
    }

    // Fallback: exact concrete point cube over `keep_vars` renamed to `ts.x`
    std::vector<Term*> eqs;
    eqs.reserve(keep_vars.size());
    for (size_t i = 0; i < keep_vars.size() && i < ts.x.size(); ++i) {
        Term* ev = w.eval(keep_vars[i]);
        if (!ev || !ev->free_vars().empty()) return nullptr;
        eqs.push_back(th.mk_eq(ts.x[i], ev));
    }
    return simplify_chc_term(th, mk_conj(th, eqs));
}

} // namespace helix::chc::ts_detail
