#include "fo/fo_clausifier_internal.hpp"

#include "fo/fo_arith.hpp"
#include "logic/function_symbol.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <array>
#include <unordered_map>
#include <unordered_set>

namespace helix::fo::detail {

void FoClausifier::emit_dt_axioms() {
    std::unordered_set<Sort*> done;
    const bool small_problem = (res_.clauses.size() < 120);
    for (size_t dti = 0; dti < seen_dt_sorts_.size(); ++dti) {
        Sort* rs = seen_dt_sorts_[dti];
        if (!done.insert(rs).second) continue;
        SortSymbol* sym = rs->symbol();
        auto dt_args = rs->args();
        const auto& ctors = sym->dt_constructors();
        const size_t nc = ctors.size();
        if (nc == 0 || nc > 16) continue;

        const FoSortId dt_sort_id = get_or_add_sort(rs, true);
        std::vector<FoSymId> ctor_syms(nc);
        std::vector<std::vector<FoSortId>> ctor_arg_sorts(nc);
        bool all_ok = true;
        for (size_t ci = 0; ci < nc; ++ci) {
            FunctionSymbol* cfn = th_.instantiate_dt_constructor(sym, ci, dt_args);
            for (Sort* ps : cfn->param_sorts()) {
                if (!is_fo_sort_supported(ps)) {
                    all_ok = false;
                    break;
                }
            }
            if (!all_ok) break;
            ctor_syms[ci] = get_or_add_sym(cfn, false);
            ctor_arg_sorts[ci] = arena_.sym_info(ctor_syms[ci]).arg_sorts;
        }
        if (!all_ok) continue;

        // 1. Constructor distinctness: `C_i(x) != C_j(y)` for i < j
        for (size_t i = 0; i < nc; ++i) {
            for (size_t j = i + 1; j < nc; ++j) {
                uint16_t vc = 0;
                std::vector<FoTermId> xi, xj;
                for (FoSortId s : ctor_arg_sorts[i]) xi.push_back(make_var(s, vc++));
                for (FoSortId s : ctor_arg_sorts[j]) xj.push_back(make_var(s, vc++));
                FoTermId ti = arena_.mk_app(ctor_syms[i], xi);
                FoTermId tj = arena_.mk_app(ctor_syms[j], xj);
                emit_clause({FoLit{false, true, ti, tj}});
            }
        }

        // 2. Constructor injectivity & 1-step acyclicity
        for (size_t i = 0; i < nc; ++i) {
            const size_t ar = ctor_arg_sorts[i].size();
            if (ar == 0) continue;
            uint16_t vc = 0;
            std::vector<FoTermId> x, y;
            for (FoSortId s : ctor_arg_sorts[i]) x.push_back(make_var(s, vc++));
            for (FoSortId s : ctor_arg_sorts[i]) y.push_back(make_var(s, vc++));
            FoTermId tx = arena_.mk_app(ctor_syms[i], x);
            FoTermId ty = arena_.mk_app(ctor_syms[i], y);
            for (size_t m = 0; m < ar; ++m) {
                emit_clause({FoLit{false, true, tx, ty}, FoLit{true, true, x[m], y[m]}});
            }
            for (size_t m = 0; m < ar; ++m) {
                if (ctor_arg_sorts[i][m] == dt_sort_id) {
                    emit_clause({FoLit{false, true, x[m], tx}});
                }
            }
        }

        // 3. Selector & tester laws for symbols referenced in the problem.
        bool any_tester_used = false;
        bool any_selector_used = false;
        std::vector<FoSymId> tester_syms(nc, UINT32_MAX);
        std::vector<std::vector<FoSymId>> sel_syms(nc);
        std::vector<bool> ctor_sels_non_bool(nc, true);
        for (size_t i = 0; i < nc; ++i) {
            uint16_t vc = 0;
            std::vector<FoTermId> x;
            for (FoSortId s : ctor_arg_sorts[i]) x.push_back(make_var(s, vc++));
            FoTermId tx = arena_.mk_app(ctor_syms[i], x);

            sel_syms[i].assign(ctors[i].selectors.size(), UINT32_MAX);
            for (size_t m = 0; m < ctors[i].selectors.size(); ++m) {
                FunctionSymbol* sfn = th_.instantiate_dt_selector(sym, i, m, dt_args);
                if (sfn->return_sort()->real_sort()->is_bool_sort()) {
                    ctor_sels_non_bool[i] = false;
                }
                auto sit = sym_map_.find(sfn);
                if (sit != sym_map_.end()) {
                    any_selector_used = true;
                    sel_syms[i][m] = sit->second;
                    if (arena_.sym_info(sit->second).is_pred) {
                        FoTermId sel_atom = arena_.mk_app(sit->second, std::array<FoTermId, 1>{tx});
                        FoTermId tt = arena_.mk_const(bool_true_sym_);
                        FoTermId ff = arena_.mk_const(bool_false_sym_);
                        emit_clause({FoLit{false, false, sel_atom, kNullTerm}, FoLit{true, true, x[m], tt}});
                        emit_clause({FoLit{true, false, sel_atom, kNullTerm}, FoLit{true, true, x[m], ff}});
                    } else {
                        FoTermId sel_app = arena_.mk_app(sit->second, std::array<FoTermId, 1>{tx});
                        emit_clause({FoLit{true, true, sel_app, x[m]}});
                    }
                }
            }
            FunctionSymbol* tfn = th_.instantiate_dt_tester(sym, ctors[i].name, rs);
            auto tit = sym_map_.find(tfn);
            if (tit != sym_map_.end()) {
                any_tester_used = true;
                tester_syms[i] = tit->second;
                emit_clause({FoLit{true, false, arena_.mk_app(tit->second, std::array<FoTermId, 1>{tx}), kNullTerm}});
                for (size_t j = 0; j < nc; ++j) {
                    if (j == i) continue;
                    uint16_t v2 = 0;
                    std::vector<FoTermId> y;
                    for (FoSortId s : ctor_arg_sorts[j]) y.push_back(make_var(s, v2++));
                    FoTermId ty = arena_.mk_app(ctor_syms[j], y);
                    emit_clause({FoLit{false, false, arena_.mk_app(tit->second, std::array<FoTermId, 1>{ty}), kNullTerm}});
                }
            }
        }

        // Helper: build `C_i(sel_0(xv), ..., sel_{k-1}(xv))` for a non-Bool-field constructor `i`.
        auto build_ctor_reconstruct = [&](size_t i, FoTermId xv) -> FoTermId {
            const size_t ar = ctor_arg_sorts[i].size();
            if (ar == 0) return arena_.mk_const(ctor_syms[i]);
            if (!ctor_sels_non_bool[i] || ar > 8) return kNullTerm;
            std::vector<FoTermId> sargs;
            sargs.reserve(ar);
            for (size_t m = 0; m < ar; ++m) {
                if (sel_syms[i][m] == UINT32_MAX) {
                    FunctionSymbol* sfn = th_.instantiate_dt_selector(sym, i, m, dt_args);
                    sel_syms[i][m] = get_or_add_sym(sfn, false);
                    // Also emit selector projection law `sel_m(C_i(x...)) = x_m`!
                    uint16_t vc = 0;
                    std::vector<FoTermId> x;
                    for (FoSortId s : ctor_arg_sorts[i]) x.push_back(make_var(s, vc++));
                    FoTermId tx = arena_.mk_app(ctor_syms[i], x);
                    FoTermId sel_app = arena_.mk_app(sel_syms[i][m], std::array<FoTermId, 1>{tx});
                    emit_clause({FoLit{true, true, sel_app, x[m]}});
                }
                sargs.push_back(arena_.mk_app(sel_syms[i][m], std::array<FoTermId, 1>{xv}));
            }
            return arena_.mk_app(ctor_syms[i], sargs);
        };

        // 4. Singleton / 1-constructor DT exhaustiveness & discriminator axioms (ALWAYS sound & tiny!):
        //    - `nc == 1, ar == 0` (Unit type): `∀x. x = C_0`
        //    - `nc == 1, ar >= 1` (1-ctor record): `∀x. x = C_0(sel_1(x), ..., sel_k(x))` and `∀x. (_ is C_0)(x)`
        if (nc == 1) {
            FoTermId xv = make_var(dt_sort_id, 0);
            if (tester_syms[0] != UINT32_MAX) {
                emit_clause({FoLit{true, false, arena_.mk_app(tester_syms[0], std::array<FoTermId, 1>{xv}), kNullTerm}});
            }
            if (ctor_arg_sorts[0].empty()) {
                emit_clause({FoLit{true, true, xv, arena_.mk_const(ctor_syms[0])}});
            } else if (ctor_sels_non_bool[0] && ctor_arg_sorts[0].size() <= 6 &&
                       (any_selector_used || any_tester_used || ctor_arg_sorts[0].size() <= 3)) {
                FoTermId recon = build_ctor_reconstruct(0, xv);
                if (recon != kNullTerm) {
                    emit_clause({FoLit{true, true, xv, recon}});
                }
            }
        }

        // 5. Multi-constructor DT exhaustiveness & tester-to-constructor bridge:
        //    - Whenever any tester `(_ is C_i)` is referenced and `nc <= 8`:
        //      emit exhaustiveness `(_ is C_0)(x) ∨ ... ∨ (_ is C_{nc-1})(x)` AND
        //      `¬(_ is C_i)(x) ∨ x = C_i(sel_1(x), ..., sel_k(x))` for used testers!
        //    - For finite enumerations (`2 <= nc <= 4`, all 0-ary ctors): emit `x = C_0 ∨ ... ∨ x = C_{nc-1}`!
        if (nc >= 2 && any_tester_used && nc <= (small_problem ? 8u : 6u)) {
            FoTermId xv = make_var(dt_sort_id, 0);
            std::vector<FoLit> exh;
            exh.reserve(nc);
            for (size_t i = 0; i < nc; ++i) {
                const bool was_used = (tester_syms[i] != UINT32_MAX);
                if (!was_used) {
                    FunctionSymbol* tfn = th_.instantiate_dt_tester(sym, ctors[i].name, rs);
                    tester_syms[i] = get_or_add_sym(tfn, true);
                    uint16_t vc = 0;
                    std::vector<FoTermId> x;
                    for (FoSortId s : ctor_arg_sorts[i]) x.push_back(make_var(s, vc++));
                    FoTermId tx = arena_.mk_app(ctor_syms[i], x);
                    emit_clause({FoLit{true, false, arena_.mk_app(tester_syms[i], std::array<FoTermId, 1>{tx}), kNullTerm}});
                    for (size_t j = 0; j < nc; ++j) {
                        if (j == i) continue;
                        uint16_t v2 = 0;
                        std::vector<FoTermId> y;
                        for (FoSortId s : ctor_arg_sorts[j]) y.push_back(make_var(s, v2++));
                        FoTermId ty = arena_.mk_app(ctor_syms[j], y);
                        emit_clause({FoLit{false, false, arena_.mk_app(tester_syms[i], std::array<FoTermId, 1>{ty}), kNullTerm}});
                    }
                }
                FoTermId tatom = arena_.mk_app(tester_syms[i], std::array<FoTermId, 1>{xv});
                exh.push_back(FoLit{true, false, tatom, kNullTerm});
                if (was_used && ctor_sels_non_bool[i] && ctor_arg_sorts[i].size() <= 4) {
                    FoTermId recon = build_ctor_reconstruct(i, xv);
                    if (recon != kNullTerm) {
                        emit_clause({FoLit{false, false, tatom, kNullTerm}, FoLit{true, true, xv, recon}});
                    }
                }
            }
            emit_clause(std::move(exh));
        } else if (nc >= 2 && nc <= 4) {
            bool all_nullary = true;
            for (size_t i = 0; i < nc; ++i) {
                if (!ctor_arg_sorts[i].empty()) { all_nullary = false; break; }
            }
            if (all_nullary) {
                FoTermId xv = make_var(dt_sort_id, 0);
                std::vector<FoLit> exh;
                exh.reserve(nc);
                for (size_t i = 0; i < nc; ++i) {
                    exh.push_back(FoLit{true, true, xv, arena_.mk_const(ctor_syms[i])});
                }
                emit_clause(std::move(exh));
            }
        }
    }
}


FoTermId FoClausifier::rewrite_consts(FoTermId t,
                        const std::unordered_map<FoTermId, FoTermId>& rep_map,
                        const std::unordered_map<FoTermId, std::vector<uint32_t>>& rep_orig,
                        std::vector<uint32_t>& out_orig) {
    if (is_var(t)) return t;
    const uint16_t ar = arena_.arity_of(t);
    if (ar == 0) {
        auto it = rep_map.find(t);
        if (it != rep_map.end()) {
            if (auto oit = rep_orig.find(t); oit != rep_orig.end()) {
                out_orig = merge_origins(out_orig, oit->second);
            }
            return it->second;
        }
        return t;
    }
    const FoSymId sym = arena_.sym_of(t);
    const uint32_t off = arena_.node(t).args_offset;
    std::array<FoTermId, 8> small_args;
    std::vector<FoTermId> big_args;
    FoTermId* dst = nullptr;
    if (ar <= small_args.size()) {
        dst = small_args.data();
    } else {
        big_args.resize(ar);
        dst = big_args.data();
    }
    bool changed = false;
    for (uint16_t i = 0; i < ar; ++i) {
        FoTermId a = arena_.arg_at(off, i);
        FoTermId na = rewrite_consts(a, rep_map, rep_orig, out_orig);
        if (na != a) changed = true;
        dst[i] = na;
    }
    return changed ? arena_.mk_app(sym, std::span<const FoTermId>(dst, ar)) : t;
}


bool FoClausifier::term_contains_sym(FoTermId t, FoSymId target) const noexcept {
    if (is_var(t)) return false;
    if (arena_.sym_of(t) == target) return true;
    const uint32_t off = arena_.node(t).args_offset;
    const uint16_t ar = arena_.arity_of(t);
    for (uint16_t i = 0; i < ar; ++i) {
        if (term_contains_sym(arena_.arg_at(off, i), target)) return true;
    }
    return false;
}


bool FoClausifier::has_distinct_var_args(FoTermId atom, std::vector<FoTermId>& out_vars) const {
    out_vars.clear();
    if (is_var(atom)) return false;
    const uint32_t off = arena_.node(atom).args_offset;
    const uint16_t ar = arena_.arity_of(atom);
    out_vars.reserve(ar);
    for (uint16_t i = 0; i < ar; ++i) {
        FoTermId a = arena_.arg_at(off, i);
        if (!is_var(a)) return false;
        if (std::find(out_vars.begin(), out_vars.end(), a) != out_vars.end()) return false;
        out_vars.push_back(a);
    }
    return true;
}


bool FoClausifier::vars_subset_of(FoTermId t, const std::vector<FoTermId>& allowed) const noexcept {
    if (is_var(t)) {
        return std::find(allowed.begin(), allowed.end(), t) != allowed.end();
    }
    if (arena_.is_ground(t)) return true;
    const uint32_t off = arena_.node(t).args_offset;
    const uint16_t ar = arena_.arity_of(t);
    for (uint16_t i = 0; i < ar; ++i) {
        if (!vars_subset_of(arena_.arg_at(off, i), allowed)) return false;
    }
    return true;
}

// Bottom-up rewriting of acyclic function definition `def_sym(def_vars...) -> def_rhs`.

FoTermId FoClausifier::rewrite_func_def(FoTermId t,
                          FoSymId def_sym,
                          const std::vector<FoTermId>& def_vars,
                          FoTermId def_rhs,
                          bool& changed,
                          bool& hit_cap) {
    if (is_var(t)) return t;
    const FoSymId sym = arena_.sym_of(t);
    const uint32_t off = arena_.node(t).args_offset;
    const uint16_t ar = arena_.arity_of(t);
    std::array<FoTermId, 8> small_args;
    std::vector<FoTermId> big_args;
    FoTermId* dst = nullptr;
    if (ar <= small_args.size()) {
        dst = small_args.data();
    } else {
        big_args.resize(ar);
        dst = big_args.data();
    }
    bool arg_ch = false;
    for (uint16_t i = 0; i < ar; ++i) {
        FoTermId a = arena_.arg_at(off, i);
        FoTermId na = rewrite_func_def(a, def_sym, def_vars, def_rhs, arg_ch, hit_cap);
        dst[i] = na;
    }
    if (arg_ch) {
        changed = true;
        t = arena_.mk_app(sym, std::span<const FoTermId>(dst, ar));
    }
    if (sym == def_sym && ar == def_vars.size()) {
        FoSubst sub;
        for (uint16_t i = 0; i < ar; ++i) {
            sub.bind(def_vars[i], dst[i]);
        }
        FoTermId repl = fo_apply_match_subst(arena_, def_rhs, sub);
        if (arena_.weight_of(repl) <= 80u) {
            changed = true;
            return repl;
        }
        hit_cap = true;
    }
    return t;
}


void FoClausifier::mark_term_syms_impure(FoTermId t, std::vector<uint8_t>& impure) const {
    if (is_var(t)) return;
    const FoSymId sym = arena_.sym_of(t);
    if (sym < impure.size()) impure[sym] = 1;
    const uint32_t off = arena_.node(t).args_offset;
    const uint16_t ar = arena_.arity_of(t);
    for (uint16_t i = 0; i < ar; ++i) {
        mark_term_syms_impure(arena_.arg_at(off, i), impure);
    }
}


bool FoClausifier::is_direct_tautology(const std::vector<FoLit>& lits) noexcept {
    for (size_t i = 0; i < lits.size(); ++i) {
        const FoLit& a = lits[i];
        if (a.is_eq && a.positive && a.lhs == a.rhs) return true;
        for (size_t j = i + 1; j < lits.size(); ++j) {
            const FoLit& b = lits[j];
            if (a.is_eq == b.is_eq && a.positive != b.positive &&
                a.lhs == b.lhs && a.rhs == b.rhs) {
                return true;
            }
        }
    }
    return false;
}


void FoClausifier::preprocess_clauses() {
    if (res_.trivially_unsat || res_.clauses.empty()) return;

    FoArithContext arith;
    if (has_theory_) {
        arith.init(th_, arena_, res_.theory_ctx);
    }

    std::vector<uint8_t> is_seed(res_.clauses.size(), 0);
    for (uint32_t sci : res_.seed_clauses) {
        if (sci < is_seed.size()) is_seed[sci] = 1;
    }

    auto pid_of = [&](size_t i) noexcept -> uint32_t {
        return (proof_ && i < res_.clause_proof_ids.size()) ? res_.clause_proof_ids[i] : kNoProofStep;
    };

    for (int round = 0; round < 4; ++round) {
        if (is_expired()) break;
        bool changed = false;

        // 0. Non-ground Linear Arithmetic Constant Folding, Cancellation, & GVE!
        if (arith.has_arith()) {
            std::vector<std::vector<FoLit>> next_cl;
            std::vector<std::vector<uint32_t>> next_orig;
            std::vector<uint32_t> next_pid;
            std::vector<uint8_t> next_seed;
            next_cl.reserve(res_.clauses.size());
            next_orig.reserve(res_.clauses.size());
            if (proof_) next_pid.reserve(res_.clauses.size());
            next_seed.reserve(res_.clauses.size());

            for (size_t i = 0; i < res_.clauses.size(); ++i) {
                auto& cl = res_.clauses[i];
                auto& orig = res_.clause_origins[i];
                uint32_t cpid = pid_of(i);
                bool cl_taut = false;

                ArithSimpResult asr = arith.simplify_clause_arith(arena_, cl, &res_.arith_simplifications);
                if (asr == ArithSimpResult::Tautology) {
                    changed = true;
                    continue;
                }
                if (asr == ArithSimpResult::Modified) {
                    changed = true;
                    if (cl.empty()) {
                        res_.trivially_unsat = true;
                        res_.unsat_origins = std::move(orig);
                        if (proof_) res_.unsat_proof_id = proof_->record_step("arith_simplify", {cpid}, {});
                        return;
                    }
                    if (normalize_clause_lits(arena_, cl)) {
                        continue;
                    }
                    if (proof_) cpid = proof_->record_step("arith_simplify", {cpid}, cl);
                    if (cl.empty()) {
                        res_.trivially_unsat = true;
                        res_.unsat_origins = std::move(orig);
                        if (proof_) res_.unsat_proof_id = cpid;
                        return;
                    }
                }

                if (opts_.enable_gve) {
                    ArithSimpResult gr = arith.apply_gve(
                        arena_, cl, /*shield_abstraction=*/false, &res_.gve_eliminations);
                    if (gr == ArithSimpResult::Tautology) {
                        changed = true;
                        cl_taut = true;
                    } else if (gr == ArithSimpResult::Modified) {
                        changed = true;
                        if (cl.empty()) {
                            res_.trivially_unsat = true;
                            res_.unsat_origins = std::move(orig);
                            if (proof_) res_.unsat_proof_id = proof_->record_step("gve", {cpid}, {});
                            return;
                        }
                        if (normalize_clause_lits(arena_, cl)) {
                            cl_taut = true;
                        } else {
                            if (proof_) cpid = proof_->record_step("gve", {cpid}, cl);
                            if (cl.empty()) {
                                res_.trivially_unsat = true;
                                res_.unsat_origins = std::move(orig);
                                if (proof_) res_.unsat_proof_id = cpid;
                                return;
                            }
                        }
                    }
                }
                if (!cl_taut && opts_.enable_ine) {
                    ArithSimpResult ir = arith.apply_ine(
                        arena_, cl, /*max_pairs=*/4, &res_.ine_eliminations);
                    if (ir == ArithSimpResult::Tautology) {
                        changed = true;
                        cl_taut = true;
                    } else if (ir == ArithSimpResult::Modified) {
                        changed = true;
                        if (cl.empty()) {
                            res_.trivially_unsat = true;
                            res_.unsat_origins = std::move(orig);
                            if (proof_) res_.unsat_proof_id = proof_->record_step("ine", {cpid}, {});
                            return;
                        }
                        if (normalize_clause_lits(arena_, cl)) {
                            cl_taut = true;
                        } else {
                            if (proof_) cpid = proof_->record_step("ine", {cpid}, cl);
                            if (cl.empty()) {
                                res_.trivially_unsat = true;
                                res_.unsat_origins = std::move(orig);
                                if (proof_) res_.unsat_proof_id = cpid;
                                return;
                            }
                        }
                    }
                }
                if (cl_taut) continue;
                next_cl.push_back(std::move(cl));
                next_orig.push_back(std::move(orig));
                if (proof_) next_pid.push_back(cpid);
                next_seed.push_back(is_seed[i]);
            }
            res_.clauses = std::move(next_cl);
            res_.clause_origins = std::move(next_orig);
            if (proof_) res_.clause_proof_ids = std::move(next_pid);
            is_seed = std::move(next_seed);
            if (res_.clauses.empty()) break;
        }

        // 1. Exact duplicate clause elimination (preserving seed flag & smaller origin set).
        {
            std::unordered_map<uint64_t, std::vector<size_t>> seen;
            seen.reserve(res_.clauses.size());
            std::vector<std::vector<FoLit>> next_cl;
            std::vector<std::vector<uint32_t>> next_orig;
            std::vector<uint32_t> next_pid;
            std::vector<uint8_t> next_seed;
            next_cl.reserve(res_.clauses.size());
            next_orig.reserve(res_.clauses.size());
            if (proof_) next_pid.reserve(res_.clauses.size());
            next_seed.reserve(res_.clauses.size());
            for (size_t i = 0; i < res_.clauses.size(); ++i) {
                const uint64_t h = hash_clause_lits(res_.clauses[i]);
                bool dup = false;
                auto& bucket = seen[h];
                for (size_t idx : bucket) {
                    if (next_cl[idx] == res_.clauses[i]) {
                        next_seed[idx] |= is_seed[i];
                        if (res_.clause_origins[i].size() < next_orig[idx].size()) {
                            next_orig[idx] = std::move(res_.clause_origins[i]);
                            if (proof_) next_pid[idx] = pid_of(i);
                        }
                        dup = true;
                        break;
                    }
                }
                if (!dup) {
                    bucket.push_back(next_cl.size());
                    next_cl.push_back(std::move(res_.clauses[i]));
                    next_orig.push_back(std::move(res_.clause_origins[i]));
                    if (proof_) next_pid.push_back(pid_of(i));
                    next_seed.push_back(is_seed[i]);
                }
            }
            res_.clauses = std::move(next_cl);
            res_.clause_origins = std::move(next_orig);
            if (proof_) res_.clause_proof_ids = std::move(next_pid);
            is_seed = std::move(next_seed);
        }

        // 2. Ground constant-equality union-find propagation (`c1 = c2` for 0-ary constants).
        //    Tracks exact UF spanning-tree origins and NEVER collapses two theory constants
        //    (e.g. `0 = 1`) into a tautology!
        {
            struct UfNode {
                FoTermId parent = kNullTerm;
                std::vector<uint32_t> edge_orig;
                std::vector<uint32_t> edge_pids;
            };
            std::unordered_map<FoTermId, UfNode> uf;
            auto find_rep = [&](auto& self, FoTermId x) -> std::tuple<FoTermId, std::vector<uint32_t>, std::vector<uint32_t>> {
                auto it = uf.find(x);
                if (it == uf.end() || it->second.parent == x) {
                    return {x, {}, {}};
                }
                auto [r, porig, ppids] = self(self, it->second.parent);
                it->second.parent = r;
                it->second.edge_orig = merge_origins(it->second.edge_orig, porig);
                if (proof_) it->second.edge_pids = merge_origins(it->second.edge_pids, ppids);
                return {r, it->second.edge_orig, it->second.edge_pids};
            };
            for (size_t ci = 0; ci < res_.clauses.size(); ++ci) {
                const auto& cl = res_.clauses[ci];
                if (cl.size() != 1 || !cl[0].is_eq || !cl[0].positive) continue;
                FoTermId a = cl[0].lhs;
                FoTermId b = cl[0].rhs;
                if (is_var(a) || is_var(b) || a == b) continue;
                if (arena_.arity_of(a) != 0 || arena_.arity_of(b) != 0) continue;
                const auto& sa = arena_.sym_info(arena_.sym_of(a));
                const auto& sb = arena_.sym_info(arena_.sym_of(b));
                const bool a_prot = sa.is_theory || sa.is_ctor || sa.is_dt_builtin;
                const bool b_prot = sb.is_theory || sb.is_ctor || sb.is_dt_builtin;
                if (a_prot && b_prot) continue; // Never collapse `0 = 1` or `nil = c`!
                if (!uf.count(a)) uf[a] = UfNode{a, {}, {}};
                if (!uf.count(b)) uf[b] = UfNode{b, {}, {}};
                auto [ra, oa, pa] = find_rep(find_rep, a);
                auto [rb, ob, pb] = find_rep(find_rep, b);
                if (ra != rb) {
                    const auto& sra = arena_.sym_info(arena_.sym_of(ra));
                    const auto& srb = arena_.sym_info(arena_.sym_of(rb));
                    const bool ra_prot = sra.is_theory || sra.is_ctor || sra.is_dt_builtin;
                    const bool rb_prot = srb.is_theory || srb.is_ctor || srb.is_dt_builtin;
                    if (ra_prot && rb_prot) continue;
                    std::vector<uint32_t> link_orig = merge_origins(merge_origins(oa, ob), res_.clause_origins[ci]);
                    std::vector<uint32_t> link_pids;
                    if (proof_) {
                        link_pids = merge_origins(pa, pb);
                        uint32_t cpid = pid_of(ci);
                        if (cpid != kNoProofStep) link_pids = merge_origins(link_pids, {cpid});
                    }
                    const bool keep_a = ra_prot ? true : (rb_prot ? false : (ra < rb));
                    if (keep_a) {
                        uf[rb].parent = ra;
                        uf[rb].edge_orig = std::move(link_orig);
                        uf[rb].edge_pids = std::move(link_pids);
                    } else {
                        uf[ra].parent = rb;
                        uf[ra].edge_orig = std::move(link_orig);
                        uf[ra].edge_pids = std::move(link_pids);
                    }
                }
            }
            std::unordered_map<FoTermId, FoTermId> rep_map;
            std::unordered_map<FoTermId, std::vector<uint32_t>> rep_orig;
            std::unordered_map<FoTermId, std::vector<uint32_t>> rep_pids;
            for (const auto& [k, _] : uf) {
                auto [r, o, p] = find_rep(find_rep, k);
                if (r != k) {
                    rep_map[k] = r;
                    rep_orig[k] = std::move(o);
                    if (proof_) rep_pids[k] = std::move(p);
                }
            }
            if (!rep_map.empty()) {
                changed = true;
                std::vector<std::vector<FoLit>> next_cl;
                std::vector<std::vector<uint32_t>> next_orig;
                std::vector<uint32_t> next_pid;
                std::vector<uint8_t> next_seed;
                next_cl.reserve(res_.clauses.size());
                next_orig.reserve(res_.clauses.size());
                if (proof_) next_pid.reserve(res_.clauses.size());
                next_seed.reserve(res_.clauses.size());
                for (size_t i = 0; i < res_.clauses.size(); ++i) {
                    auto& cl = res_.clauses[i];
                    auto& orig = res_.clause_origins[i];
                    uint32_t cpid = pid_of(i);
                    std::vector<uint32_t> used_pids;
                    if (proof_ && cpid != kNoProofStep) used_pids.push_back(cpid);
                    bool cl_mod = false;
                    for (FoLit& l : cl) {
                        FoTermId nl = rewrite_consts(l.lhs, rep_map, rep_orig, orig);
                        if (nl != l.lhs) {
                            if (proof_) rewrite_consts(l.lhs, rep_map, rep_pids, used_pids);
                            l.lhs = nl;
                            cl_mod = true;
                        }
                        if (l.is_eq) {
                            FoTermId nr = rewrite_consts(l.rhs, rep_map, rep_orig, orig);
                            if (nr != l.rhs) {
                                if (proof_) rewrite_consts(l.rhs, rep_map, rep_pids, used_pids);
                                l.rhs = nr;
                                cl_mod = true;
                            }
                        }
                    }
                    if (cl_mod) {
                        if (normalize_clause_lits(arena_, cl)) continue; // tautology
                        if (proof_) cpid = proof_->record_step("demodulation", used_pids, cl);
                        if (cl.empty()) {
                            res_.trivially_unsat = true;
                            res_.unsat_origins = std::move(orig);
                            if (proof_) res_.unsat_proof_id = cpid;
                            return;
                        }
                    }
                    next_cl.push_back(std::move(cl));
                    next_orig.push_back(std::move(orig));
                    if (proof_) next_pid.push_back(cpid);
                    next_seed.push_back(is_seed[i]);
                }
                res_.clauses = std::move(next_cl);
                res_.clause_origins = std::move(next_orig);
                if (proof_) res_.clause_proof_ids = std::move(next_pid);
                is_seed = std::move(next_seed);
            }
        }

        // 3. Ground unit literal subsumption & unit resolution (tracking exact origins).
        {
            struct GroundUnitInfo {
                uint8_t mask = 0;
                std::vector<uint32_t> pos_orig;
                std::vector<uint32_t> neg_orig;
                uint32_t pos_pid = kNoProofStep;
                uint32_t neg_pid = kNoProofStep;
            };
            std::unordered_map<GroundAtomKey, GroundUnitInfo, GroundAtomHash> g_units;
            for (size_t ci = 0; ci < res_.clauses.size(); ++ci) {
                const auto& cl = res_.clauses[ci];
                if (cl.size() != 1) continue;
                const FoLit& l = cl[0];
                if (!arena_.is_ground(l.lhs)) continue;
                if (l.is_eq && !arena_.is_ground(l.rhs)) continue;
                GroundAtomKey key{l.is_eq, l.lhs, l.is_eq ? l.rhs : kNullTerm};
                auto& info = g_units[key];
                if (l.positive) {
                    if (!(info.mask & 1u) || res_.clause_origins[ci].size() < info.pos_orig.size()) {
                        info.pos_orig = res_.clause_origins[ci];
                        info.pos_pid = pid_of(ci);
                    }
                    info.mask |= 1u;
                } else {
                    if (!(info.mask & 2u) || res_.clause_origins[ci].size() < info.neg_orig.size()) {
                        info.neg_orig = res_.clause_origins[ci];
                        info.neg_pid = pid_of(ci);
                    }
                    info.mask |= 2u;
                }
                if (info.mask == 3u) {
                    res_.trivially_unsat = true;
                    res_.unsat_origins = merge_origins(info.pos_orig, info.neg_orig);
                    if (proof_) {
                        res_.unsat_proof_id = proof_->record_step(
                            "resolution", {info.pos_pid, info.neg_pid}, {});
                    }
                    return;
                }
            }
            if (!g_units.empty()) {
                std::vector<std::vector<FoLit>> next_cl;
                std::vector<std::vector<uint32_t>> next_orig;
                std::vector<uint32_t> next_pid;
                std::vector<uint8_t> next_seed;
                next_cl.reserve(res_.clauses.size());
                next_orig.reserve(res_.clauses.size());
                if (proof_) next_pid.reserve(res_.clauses.size());
                next_seed.reserve(res_.clauses.size());
                for (size_t i = 0; i < res_.clauses.size(); ++i) {
                    auto& cl = res_.clauses[i];
                    auto& orig = res_.clause_origins[i];
                    uint32_t cpid = pid_of(i);
                    if (cl.size() <= 1) {
                        next_cl.push_back(std::move(cl));
                        next_orig.push_back(std::move(orig));
                        if (proof_) next_pid.push_back(cpid);
                        next_seed.push_back(is_seed[i]);
                        continue;
                    }
                    bool subsumed = false;
                    bool shrunk = false;
                    std::vector<FoLit> kept;
                    std::vector<uint32_t> res_pids;
                    if (proof_ && cpid != kNoProofStep) res_pids.push_back(cpid);
                    kept.reserve(cl.size());
                    for (const FoLit& l : cl) {
                        if (arena_.is_ground(l.lhs) && (!l.is_eq || arena_.is_ground(l.rhs))) {
                            GroundAtomKey key{l.is_eq, l.lhs, l.is_eq ? l.rhs : kNullTerm};
                            if (auto it = g_units.find(key); it != g_units.end()) {
                                const uint8_t need = l.positive ? 1u : 2u;
                                if (it->second.mask & need) {
                                    subsumed = true;
                                    break;
                                } else {
                                    shrunk = true;
                                    orig = merge_origins(orig, l.positive ? it->second.neg_orig
                                                                          : it->second.pos_orig);
                                    if (proof_) {
                                        uint32_t upid = l.positive ? it->second.neg_pid : it->second.pos_pid;
                                        if (upid != kNoProofStep) res_pids.push_back(upid);
                                    }
                                    continue;
                                }
                            }
                        }
                        kept.push_back(l);
                    }
                    if (subsumed) {
                        changed = true;
                        continue;
                    }
                    if (shrunk) {
                        changed = true;
                        if (kept.empty()) {
                            res_.trivially_unsat = true;
                            res_.unsat_origins = std::move(orig);
                            if (proof_) res_.unsat_proof_id = proof_->record_step("unit_resolution", res_pids, {});
                            return;
                        }
                        if (normalize_clause_lits(arena_, kept)) continue;
                        if (proof_) cpid = proof_->record_step("unit_resolution", res_pids, kept);
                        if (kept.empty()) {
                            res_.trivially_unsat = true;
                            res_.unsat_origins = std::move(orig);
                            if (proof_) res_.unsat_proof_id = cpid;
                            return;
                        }
                        next_cl.push_back(std::move(kept));
                        next_orig.push_back(std::move(orig));
                        if (proof_) next_pid.push_back(cpid);
                        next_seed.push_back(is_seed[i]);
                    } else {
                        next_cl.push_back(std::move(cl));
                        next_orig.push_back(std::move(orig));
                        if (proof_) next_pid.push_back(cpid);
                        next_seed.push_back(is_seed[i]);
                    }
                }
                res_.clauses = std::move(next_cl);
                res_.clause_origins = std::move(next_orig);
                if (proof_) res_.clause_proof_ids = std::move(next_pid);
                is_seed = std::move(next_seed);
            }
        }

        // 4. Acyclic Function Definition Elimination:
        //    Unit positive equation `f(x1..xk) = rhs` where `f` is uninterpreted,
        //    `x1..xk` are distinct vars, `vars(rhs) ⊆ {x1..xk}`, and `f ∉ rhs`.
        if (res_.clauses.size() <= 4000) {
            const uint32_t nsyms = arena_.num_syms();
            std::vector<uint32_t> sym_clause_occ(nsyms, 0u);
            std::vector<FoSymId> tmp_syms;
            for (const auto& cl : res_.clauses) {
                tmp_syms.clear();
                for (const FoLit& l : cl) {
                    arena_.collect_syms(l.lhs, tmp_syms);
                    if (l.is_eq) arena_.collect_syms(l.rhs, tmp_syms);
                }
                for (FoSymId s : tmp_syms) {
                    if (s < nsyms) ++sym_clause_occ[s];
                }
            }

            std::vector<uint8_t> dead(res_.clauses.size(), 0);
            uint32_t elim_count = 0;
            std::vector<FoTermId> def_vars;
            for (size_t ci = 0; ci < res_.clauses.size() && elim_count < 48; ++ci) {
                if (dead[ci] || res_.clauses[ci].size() != 1) continue;
                const FoLit& ul = res_.clauses[ci][0];
                if (!ul.is_eq || !ul.positive) continue;

                auto try_def = [&](FoTermId cand_lhs, FoTermId cand_rhs) -> bool {
                    if (is_var(cand_lhs)) return false;
                    const FoSymId fsym = arena_.sym_of(cand_lhs);
                    const auto& fsi = arena_.sym_info(fsym);
                    if (fsi.is_pred || fsi.is_ctor || fsi.is_theory || fsi.is_dt_builtin) return false;
                    const uint32_t rhs_w = arena_.weight_of(cand_rhs);
                    const uint32_t lhs_w = arena_.weight_of(cand_lhs);
                    if (rhs_w > 8u) return false;
                    if (!has_distinct_var_args(cand_lhs, def_vars)) return false;
                    if (term_contains_sym(cand_rhs, fsym)) return false;
                    if (!vars_subset_of(cand_rhs, def_vars)) return false;
                    const uint32_t occ = (fsym < nsyms) ? sym_clause_occ[fsym] : 0u;
                    if (def_vars.empty() && rhs_w > 1u && occ > 3u) return false;
                    if (occ > 32u && rhs_w > lhs_w) return false;

                    const std::vector<uint32_t> def_orig = res_.clause_origins[ci];
                    const uint32_t def_pid = pid_of(ci);
                    bool hit_cap = false;
                    bool any_rewrote = false;
                    for (size_t j = 0; j < res_.clauses.size(); ++j) {
                        if (j == ci || dead[j]) continue;
                        bool mod = false;
                        for (FoLit& l : res_.clauses[j]) {
                            l.lhs = rewrite_func_def(l.lhs, fsym, def_vars, cand_rhs, mod, hit_cap);
                            if (l.is_eq) {
                                l.rhs = rewrite_func_def(l.rhs, fsym, def_vars, cand_rhs, mod, hit_cap);
                            }
                        }
                        if (mod) {
                            any_rewrote = true;
                            res_.clause_origins[j] = merge_origins(res_.clause_origins[j], def_orig);
                            if (normalize_clause_lits(arena_, res_.clauses[j])) {
                                dead[j] = 1;
                            } else {
                                if (proof_) {
                                    res_.clause_proof_ids[j] = proof_->record_step(
                                        "demodulation", {pid_of(j), def_pid}, res_.clauses[j]);
                                }
                                if (res_.clauses[j].empty()) {
                                    res_.trivially_unsat = true;
                                    res_.unsat_origins = res_.clause_origins[j];
                                    if (proof_) res_.unsat_proof_id = res_.clause_proof_ids[j];
                                    return true;
                                }
                            }
                        }
                    }
                    if (!hit_cap) {
                        dead[ci] = 1;
                        changed = true;
                        ++elim_count;
                        return true;
                    }
                    if (any_rewrote) {
                        changed = true;
                        ++elim_count;
                        return true;
                    }
                    return false;
                };

                if (try_def(ul.lhs, ul.rhs)) {
                    if (res_.trivially_unsat) return;
                } else if (try_def(ul.rhs, ul.lhs)) {
                    if (res_.trivially_unsat) return;
                }
            }
            if (elim_count > 0) {
                std::vector<std::vector<FoLit>> next_cl;
                std::vector<std::vector<uint32_t>> next_orig;
                std::vector<uint32_t> next_pid;
                std::vector<uint8_t> next_seed;
                next_cl.reserve(res_.clauses.size());
                next_orig.reserve(res_.clauses.size());
                if (proof_) next_pid.reserve(res_.clauses.size());
                next_seed.reserve(res_.clauses.size());
                for (size_t i = 0; i < res_.clauses.size(); ++i) {
                    if (dead[i]) continue;
                    next_cl.push_back(std::move(res_.clauses[i]));
                    next_orig.push_back(std::move(res_.clause_origins[i]));
                    if (proof_) next_pid.push_back(pid_of(i));
                    next_seed.push_back(is_seed[i]);
                }
                res_.clauses = std::move(next_cl);
                res_.clause_origins = std::move(next_orig);
                if (proof_) res_.clause_proof_ids = std::move(next_pid);
                is_seed = std::move(next_seed);
            }
        }

        // 5. Acyclic Predicate Definition Elimination:
        //    Phase A: Single-literal equivalences `P(x1..xk) <=> L(x1..xk)`.
        //    Phase B: Bounded 1-vs-N acyclic predicate elimination by flat resolution.
        if (res_.clauses.size() <= 4000) {
            const uint32_t nsyms = arena_.num_syms();
            std::vector<uint8_t> impure(nsyms, 0);
            std::vector<uint32_t> pred_occ(nsyms, 0);
            for (const auto& cl : res_.clauses) {
                for (const FoLit& l : cl) {
                    if (l.is_eq) {
                        mark_term_syms_impure(l.lhs, impure);
                        mark_term_syms_impure(l.rhs, impure);
                    } else {
                        const FoSymId ps = arena_.sym_of(l.lhs);
                        if (ps < nsyms) ++pred_occ[ps];
                        for (FoTermId a : arena_.args(l.lhs)) {
                            mark_term_syms_impure(a, impure);
                        }
                    }
                }
            }

            // Phase A: detect pairs `¬P(x) ∨ L` and `P(y) ∨ ¬L[y/x]`.
            struct HalfDef {
                size_t cid = 0;
                bool p_pos = false;
                std::vector<FoTermId> vars;
                FoLit other;
            };
            std::unordered_map<FoSymId, std::vector<HalfDef>> half_defs;
            std::vector<FoTermId> tmp_vars;
            for (size_t ci = 0; ci < res_.clauses.size(); ++ci) {
                const auto& cl = res_.clauses[ci];
                if (cl.size() != 2) continue;
                for (size_t li = 0; li < 2; ++li) {
                    const FoLit& pl = cl[li];
                    const FoLit& ol = cl[1 - li];
                    if (pl.is_eq) continue;
                    const FoSymId ps = arena_.sym_of(pl.lhs);
                    const auto& psi = arena_.sym_info(ps);
                    if (!psi.is_pred || psi.is_theory || psi.is_dt_builtin || impure[ps]) continue;
                    if (pred_occ[ps] > 80u) continue;
                    if (!has_distinct_var_args(pl.lhs, tmp_vars)) continue;
                    if (term_contains_sym(ol.lhs, ps) || (ol.is_eq && term_contains_sym(ol.rhs, ps))) continue;
                    if (!vars_subset_of(ol.lhs, tmp_vars) || (ol.is_eq && !vars_subset_of(ol.rhs, tmp_vars))) continue;
                    const uint32_t ow = arena_.weight_of(ol.lhs) + (ol.is_eq ? arena_.weight_of(ol.rhs) : 0u);
                    if (ow > 12u) continue;
                    half_defs[ps].push_back(HalfDef{ci, pl.positive, tmp_vars, ol});
                }
            }

            std::vector<uint8_t> dead(res_.clauses.size(), 0);
            std::vector<uint8_t> cl_modified(res_.clauses.size(), 0);
            uint32_t pred_elim = 0;
            for (const auto& [ps, hlist] : half_defs) {
                if (pred_elim >= 48) break;
                const HalfDef* neg_d = nullptr;
                const HalfDef* pos_d = nullptr;
                for (const HalfDef& a : hlist) {
                    if (a.p_pos || dead[a.cid] || cl_modified[a.cid]) continue;
                    for (const HalfDef& b : hlist) {
                        if (!b.p_pos || dead[b.cid] || cl_modified[b.cid] || b.cid == a.cid) continue;
                        if (a.other.is_eq != b.other.is_eq || a.other.positive == b.other.positive) continue;
                        FoSubst ren;
                        for (size_t k = 0; k < b.vars.size(); ++k) ren.bind(b.vars[k], a.vars[k]);
                        FoLit bo = b.other;
                        bo.lhs = fo_apply_match_subst(arena_, bo.lhs, ren);
                        if (bo.is_eq) {
                            bo.rhs = fo_apply_match_subst(arena_, bo.rhs, ren);
                            orient_lit(arena_, bo);
                        }
                        FoLit ao = a.other;
                        if (ao.is_eq) orient_lit(arena_, ao);
                        if (ao.lhs == bo.lhs && ao.rhs == bo.rhs) {
                            neg_d = &a;
                            pos_d = &b;
                            break;
                        }
                    }
                    if (neg_d) break;
                }
                if (!neg_d || !pos_d) continue;

                const FoLit l_pos = neg_d->other;
                FoLit l_neg = l_pos;
                l_neg.positive = !l_pos.positive;
                const std::vector<FoTermId>& dvars = neg_d->vars;
                const std::vector<uint32_t> orig_when_pos = res_.clause_origins[neg_d->cid];
                const std::vector<uint32_t> orig_when_neg = res_.clause_origins[pos_d->cid];
                const uint32_t pid_when_pos = pid_of(neg_d->cid);
                const uint32_t pid_when_neg = pid_of(pos_d->cid);

                dead[neg_d->cid] = 1;
                dead[pos_d->cid] = 1;
                changed = true;
                ++pred_elim;

                for (size_t j = 0; j < res_.clauses.size(); ++j) {
                    if (dead[j]) continue;
                    bool mod = false;
                    std::vector<uint32_t> used_pids;
                    if (proof_) used_pids.push_back(pid_of(j));
                    for (FoLit& l : res_.clauses[j]) {
                        if (l.is_eq || arena_.sym_of(l.lhs) != ps) continue;
                        FoSubst sub;
                        auto args = arena_.args(l.lhs);
                        for (size_t k = 0; k < dvars.size(); ++k) sub.bind(dvars[k], args[k]);
                        const FoLit& tmpl = l.positive ? l_pos : l_neg;
                        FoLit nl = tmpl;
                        nl.lhs = fo_apply_match_subst(arena_, tmpl.lhs, sub);
                        if (nl.is_eq) {
                            nl.rhs = fo_apply_match_subst(arena_, tmpl.rhs, sub);
                            orient_lit(arena_, nl);
                        }
                        res_.clause_origins[j] = merge_origins(
                            res_.clause_origins[j], l.positive ? orig_when_pos : orig_when_neg);
                        if (proof_) used_pids.push_back(l.positive ? pid_when_pos : pid_when_neg);
                        l = nl;
                        mod = true;
                    }
                    if (mod) {
                        cl_modified[j] = 1;
                        if (normalize_clause_lits(arena_, res_.clauses[j])) {
                            dead[j] = 1;
                        } else {
                            if (proof_) {
                                res_.clause_proof_ids[j] = proof_->record_step(
                                    "resolution", used_pids, res_.clauses[j]);
                            }
                            if (res_.clauses[j].empty()) {
                                res_.trivially_unsat = true;
                                res_.unsat_origins = res_.clause_origins[j];
                                if (proof_) res_.unsat_proof_id = res_.clause_proof_ids[j];
                                return;
                            }
                        }
                    }
                }
            }
            if (pred_elim > 0) {
                std::vector<std::vector<FoLit>> next_cl;
                std::vector<std::vector<uint32_t>> next_orig;
                std::vector<uint32_t> next_pid;
                std::vector<uint8_t> next_seed;
                next_cl.reserve(res_.clauses.size());
                next_orig.reserve(res_.clauses.size());
                if (proof_) next_pid.reserve(res_.clauses.size());
                next_seed.reserve(res_.clauses.size());
                for (size_t i = 0; i < res_.clauses.size(); ++i) {
                    if (dead[i]) continue;
                    next_cl.push_back(std::move(res_.clauses[i]));
                    next_orig.push_back(std::move(res_.clause_origins[i]));
                    if (proof_) next_pid.push_back(pid_of(i));
                    next_seed.push_back(is_seed[i]);
                }
                res_.clauses = std::move(next_cl);
                res_.clause_origins = std::move(next_orig);
                if (proof_) res_.clause_proof_ids = std::move(next_pid);
                is_seed = std::move(next_seed);
            }

            // Phase B: Bounded 1-vs-N acyclic predicate elimination by flat resolution
            // (eliminates Tseitin `@fo_def_k` & small multi-clause predicate definitions!).
            {
                std::vector<uint8_t> imp2(nsyms, 0), multi_in_cl(nsyms, 0);
                std::vector<std::vector<std::pair<size_t, size_t>>> pos_cls(nsyms), neg_cls(nsyms);
                for (size_t ci = 0; ci < res_.clauses.size(); ++ci) {
                    const auto& cl = res_.clauses[ci];
                    for (size_t li = 0; li < cl.size(); ++li) {
                        const FoLit& l = cl[li];
                        if (l.is_eq) {
                            mark_term_syms_impure(l.lhs, imp2);
                            mark_term_syms_impure(l.rhs, imp2);
                        } else {
                            const FoSymId ps = arena_.sym_of(l.lhs);
                            if (ps < nsyms) {
                                for (size_t lj = li + 1; lj < cl.size(); ++lj) {
                                    if (!cl[lj].is_eq && arena_.sym_of(cl[lj].lhs) == ps) {
                                        multi_in_cl[ps] = 1;
                                    }
                                }
                                if (l.positive) pos_cls[ps].emplace_back(ci, li);
                                else neg_cls[ps].emplace_back(ci, li);
                            }
                            for (FoTermId a : arena_.args(l.lhs)) mark_term_syms_impure(a, imp2);
                        }
                    }
                }

                std::vector<uint8_t> dead2(res_.clauses.size(), 0);
                std::vector<std::vector<FoLit>> added_cl;
                std::vector<std::vector<uint32_t>> added_orig;
                std::vector<uint32_t> added_pid;
                std::vector<uint8_t> added_seed;
                uint32_t res_elims = 0;
                for (uint32_t ps = 0; ps < nsyms && res_elims < 48; ++ps) {
                    const auto& psi = arena_.sym_info(ps);
                    if (!psi.is_pred || psi.is_theory || psi.is_dt_builtin ||
                        imp2[ps] || multi_in_cl[ps]) continue;
                    const auto& plist = pos_cls[ps];
                    const auto& nlist = neg_cls[ps];
                    if (plist.empty() || nlist.empty()) continue;
                    if (plist.size() + nlist.size() > 8) continue;
                    if (plist.size() * nlist.size() > plist.size() + nlist.size()) continue;

                    bool any_dead = false;
                    for (const auto& [ci, _] : plist) if (dead2[ci]) any_dead = true;
                    for (const auto& [ci, _] : nlist) if (dead2[ci]) any_dead = true;
                    if (any_dead) continue;

                    bool pos_all_flat = true;
                    for (const auto& [ci, li] : plist) {
                        if (!has_distinct_var_args(res_.clauses[ci][li].lhs, tmp_vars)) {
                            pos_all_flat = false;
                            break;
                        }
                    }
                    bool neg_all_flat = false;
                    if (!pos_all_flat) {
                        neg_all_flat = true;
                        for (const auto& [ci, li] : nlist) {
                            if (!has_distinct_var_args(res_.clauses[ci][li].lhs, tmp_vars)) {
                                neg_all_flat = false;
                                break;
                            }
                        }
                    }
                    if (!pos_all_flat && !neg_all_flat) continue;

                    std::vector<std::vector<FoLit>> cand_cl;
                    std::vector<std::vector<uint32_t>> cand_orig;
                    std::vector<uint32_t> cand_pid;
                    std::vector<uint8_t> cand_seed;
                    bool size_ok = true;
                    for (const auto& [pci, pli] : plist) {
                        for (const auto& [nci, nli] : nlist) {
                            const size_t flat_ci = pos_all_flat ? pci : nci;
                            const size_t flat_li = pos_all_flat ? pli : nli;
                            const size_t oth_ci = pos_all_flat ? nci : pci;
                            const size_t oth_li = pos_all_flat ? nli : pli;

                            const auto& fcl = res_.clauses[flat_ci];
                            const auto& ocl = res_.clauses[oth_ci];
                            if (fcl.size() + ocl.size() - 2 > 12) { size_ok = false; break; }

                            constexpr uint16_t kB1 = 32768u;
                            FoTermId flat_atom_s = arena_.shift_vars(fcl[flat_li].lhs, kB1);
                            FoSubst sub;
                            auto fargs = arena_.args(flat_atom_s);
                            auto oargs = arena_.args(ocl[oth_li].lhs);
                            for (size_t k = 0; k < fargs.size(); ++k) {
                                sub.bind(fargs[k], oargs[k]);
                            }
                            std::vector<FoLit> rlits;
                            rlits.reserve(fcl.size() + ocl.size() - 2);
                            for (size_t k = 0; k < fcl.size(); ++k) {
                                if (k == flat_li) continue;
                                FoLit nl = fcl[k];
                                nl.lhs = fo_apply_match_subst(arena_, arena_.shift_vars(nl.lhs, kB1), sub);
                                if (nl.is_eq) nl.rhs = fo_apply_match_subst(arena_, arena_.shift_vars(nl.rhs, kB1), sub);
                                rlits.push_back(nl);
                            }
                            for (size_t k = 0; k < ocl.size(); ++k) {
                                if (k == oth_li) continue;
                                rlits.push_back(ocl[k]);
                            }
                            if (normalize_clause_lits(arena_, rlits)) continue; // tautology
                            std::vector<uint32_t> rorig = merge_origins(res_.clause_origins[pci], res_.clause_origins[nci]);
                            uint32_t rpid = proof_ ? proof_->record_step(
                                                         "resolution", {pid_of(pci), pid_of(nci)}, rlits)
                                                   : kNoProofStep;
                            if (rlits.empty()) {
                                res_.trivially_unsat = true;
                                res_.unsat_origins = std::move(rorig);
                                if (proof_) res_.unsat_proof_id = rpid;
                                return;
                            }
                            uint32_t rw = 0;
                            for (const FoLit& rl : rlits) {
                                rw += arena_.weight_of(rl.lhs) + (rl.is_eq ? arena_.weight_of(rl.rhs) : 0u) + 1u;
                            }
                            if (rlits.size() > 12 || rw > 120u) { size_ok = false; break; }
                            cand_cl.push_back(std::move(rlits));
                            cand_orig.push_back(std::move(rorig));
                            if (proof_) cand_pid.push_back(rpid);
                            cand_seed.push_back(static_cast<uint8_t>(is_seed[pci] | is_seed[nci]));
                        }
                        if (!size_ok) break;
                    }
                    if (!size_ok) continue;

                    for (const auto& [ci, _] : plist) dead2[ci] = 1;
                    for (const auto& [ci, _] : nlist) dead2[ci] = 1;
                    for (size_t k = 0; k < cand_cl.size(); ++k) {
                        added_cl.push_back(std::move(cand_cl[k]));
                        added_orig.push_back(std::move(cand_orig[k]));
                        if (proof_) added_pid.push_back(cand_pid[k]);
                        added_seed.push_back(cand_seed[k]);
                    }
                    changed = true;
                    ++res_elims;
                }
                if (res_elims > 0) {
                    std::vector<std::vector<FoLit>> next_cl;
                    std::vector<std::vector<uint32_t>> next_orig;
                    std::vector<uint32_t> next_pid;
                    std::vector<uint8_t> next_seed;
                    next_cl.reserve(res_.clauses.size() + added_cl.size());
                    next_orig.reserve(res_.clauses.size() + added_orig.size());
                    if (proof_) next_pid.reserve(res_.clauses.size() + added_pid.size());
                    next_seed.reserve(res_.clauses.size() + added_seed.size());
                    for (size_t i = 0; i < res_.clauses.size(); ++i) {
                        if (dead2[i]) continue;
                        next_cl.push_back(std::move(res_.clauses[i]));
                        next_orig.push_back(std::move(res_.clause_origins[i]));
                        if (proof_) next_pid.push_back(pid_of(i));
                        next_seed.push_back(is_seed[i]);
                    }
                    for (size_t i = 0; i < added_cl.size(); ++i) {
                        next_cl.push_back(std::move(added_cl[i]));
                        next_orig.push_back(std::move(added_orig[i]));
                        if (proof_) next_pid.push_back(added_pid[i]);
                        next_seed.push_back(added_seed[i]);
                    }
                    res_.clauses = std::move(next_cl);
                    res_.clause_origins = std::move(next_orig);
                    if (proof_) res_.clause_proof_ids = std::move(next_pid);
                    is_seed = std::move(next_seed);
                }
            }
        }

        // 6. Pure Predicate Elimination (equisatisfiable for UNSAT proving;
        //    NEVER eliminates interpreted theory predicates or DT testers!).
        {
            const uint32_t nsyms = arena_.num_syms();
            std::vector<uint8_t> pos_seen(nsyms, 0), neg_seen(nsyms, 0), impure(nsyms, 0);
            for (const auto& cl : res_.clauses) {
                for (const FoLit& l : cl) {
                    if (l.is_eq) {
                        mark_term_syms_impure(l.lhs, impure);
                        mark_term_syms_impure(l.rhs, impure);
                    } else {
                        const FoSymId psym = arena_.sym_of(l.lhs);
                        if (psym < nsyms) {
                            if (l.positive) pos_seen[psym] = 1;
                            else neg_seen[psym] = 1;
                        }
                        for (FoTermId a : arena_.args(l.lhs)) {
                            mark_term_syms_impure(a, impure);
                        }
                    }
                }
            }
            std::vector<uint8_t> is_pure(nsyms, 0);
            bool any_pure = false;
            for (uint32_t s = 0; s < nsyms; ++s) {
                const auto& si = arena_.sym_info(s);
                if (si.is_pred && !si.is_theory && !si.is_dt_builtin && !impure[s] &&
                    (pos_seen[s] != neg_seen[s])) {
                    is_pure[s] = 1;
                    any_pure = true;
                }
            }
            if (any_pure) {
                changed = true;
                std::vector<std::vector<FoLit>> next_cl;
                std::vector<std::vector<uint32_t>> next_orig;
                std::vector<uint32_t> next_pid;
                std::vector<uint8_t> next_seed;
                next_cl.reserve(res_.clauses.size());
                next_orig.reserve(res_.clauses.size());
                if (proof_) next_pid.reserve(res_.clauses.size());
                next_seed.reserve(res_.clauses.size());
                for (size_t i = 0; i < res_.clauses.size(); ++i) {
                    bool drop = false;
                    for (const FoLit& l : res_.clauses[i]) {
                        if (!l.is_eq && is_pure[arena_.sym_of(l.lhs)]) {
                            drop = true;
                            break;
                        }
                    }
                    if (!drop) {
                        next_cl.push_back(std::move(res_.clauses[i]));
                        next_orig.push_back(std::move(res_.clause_origins[i]));
                        if (proof_) next_pid.push_back(pid_of(i));
                        next_seed.push_back(is_seed[i]);
                    }
                }
                res_.clauses = std::move(next_cl);
                res_.clause_origins = std::move(next_orig);
                if (proof_) res_.clause_proof_ids = std::move(next_pid);
                is_seed = std::move(next_seed);
            }
        }

        // 7. Bounded Equality-Sound First-Order Blocked Clause Elimination (BCE):
        //    Eliminates blocked clauses on uninterpreted predicates using flat-argument
        //    resolvent tautology checks (100% sound with equality, DT, and theories!).
        if (res_.clauses.size() >= 2 && res_.clauses.size() <= 4000) {
            const uint32_t nsyms = arena_.num_syms();
            std::vector<uint8_t> impure(nsyms, 0);
            std::vector<std::vector<uint32_t>> pos_occs(nsyms), neg_occs(nsyms);
            for (size_t ci = 0; ci < res_.clauses.size(); ++ci) {
                const auto& cl = res_.clauses[ci];
                for (const FoLit& l : cl) {
                    if (l.is_eq) {
                        mark_term_syms_impure(l.lhs, impure);
                        mark_term_syms_impure(l.rhs, impure);
                    } else {
                        const FoSymId ps = arena_.sym_of(l.lhs);
                        if (ps < nsyms) {
                            auto& vec = l.positive ? pos_occs[ps] : neg_occs[ps];
                            if (vec.empty() || vec.back() != ci) vec.push_back(static_cast<uint32_t>(ci));
                        }
                        for (FoTermId a : arena_.args(l.lhs)) mark_term_syms_impure(a, impure);
                    }
                }
            }

            std::vector<uint8_t> dead(res_.clauses.size(), 0);
            uint32_t checks_left = 8000;
            uint32_t bce_dropped = 0;
            std::vector<FoLit> res_lits;
            constexpr uint16_t kB1 = 32768u;

            for (size_t ci = 0; ci < res_.clauses.size() && checks_left > 0; ++ci) {
                if (dead[ci]) continue;
                const auto& cl = res_.clauses[ci];
                for (size_t li = 0; li < cl.size() && checks_left > 0; ++li) {
                    const FoLit& l = cl[li];
                    if (l.is_eq) continue;
                    const FoSymId ps = arena_.sym_of(l.lhs);
                    const auto& psi = arena_.sym_info(ps);
                    if (!psi.is_pred || psi.is_theory || psi.is_dt_builtin || impure[ps]) continue;

                    bool unique_in_cl = true;
                    for (size_t k = 0; k < cl.size(); ++k) {
                        if (k != li && !cl[k].is_eq && arena_.sym_of(cl[k].lhs) == ps) {
                            unique_in_cl = false;
                            break;
                        }
                    }
                    if (!unique_in_cl) continue;

                    const auto& opp_list = l.positive ? neg_occs[ps] : pos_occs[ps];
                    if (opp_list.size() > 32) continue;

                    bool all_taut = true;
                    FoTermId li_atom_s = arena_.shift_vars(l.lhs, kB1);
                    const uint16_t ar = arena_.arity_of(li_atom_s);

                    for (uint32_t cj : opp_list) {
                        if (cj == ci || dead[cj]) continue;
                        const auto& dcl = res_.clauses[cj];
                        for (size_t lj = 0; lj < dcl.size(); ++lj) {
                            const FoLit& dl = dcl[lj];
                            if (dl.is_eq || dl.positive == l.positive || arena_.sym_of(dl.lhs) != ps) continue;
                            if (checks_left == 0) { all_taut = false; break; }
                            --checks_left;

                            FoSubst sub;
                            std::array<uint8_t, 16> is_bound_pos{};
                            std::vector<uint8_t> big_bound;
                            if (ar > is_bound_pos.size()) big_bound.assign(ar, 0);
                            auto set_bound = [&](uint16_t m) {
                                if (ar <= is_bound_pos.size()) is_bound_pos[m] = 1;
                                else big_bound[m] = 1;
                            };
                            auto get_bound = [&](uint16_t m) noexcept {
                                return (ar <= is_bound_pos.size()) ? is_bound_pos[m] : big_bound[m];
                            };

                            const uint32_t off_i = arena_.node(li_atom_s).args_offset;
                            const uint32_t off_j = arena_.node(dl.lhs).args_offset;
                            for (uint16_t m = 0; m < ar; ++m) {
                                FoTermId ai = arena_.arg_at(off_i, m);
                                FoTermId aj = arena_.arg_at(off_j, m);
                                FoTermId existing = kNullTerm;
                                if (is_var(ai) && !sub.find_val(ai, existing)) {
                                    sub.bind(ai, aj);
                                    set_bound(m);
                                }
                            }

                            res_lits.clear();
                            res_lits.reserve(cl.size() + dcl.size() + ar);
                            for (uint16_t m = 0; m < ar; ++m) {
                                if (get_bound(m)) continue;
                                FoTermId ai_sub = fo_apply_match_subst(arena_, arena_.arg_at(off_i, m), sub);
                                FoTermId aj = arena_.arg_at(off_j, m);
                                if (ai_sub != aj) {
                                    FoLit neq{false, true, ai_sub, aj};
                                    orient_lit(arena_, neq);
                                    res_lits.push_back(neq);
                                }
                            }
                            for (size_t k = 0; k < cl.size(); ++k) {
                                if (k == li) continue;
                                FoLit nl = cl[k];
                                nl.lhs = fo_apply_match_subst(arena_, arena_.shift_vars(nl.lhs, kB1), sub);
                                if (nl.is_eq) {
                                    nl.rhs = fo_apply_match_subst(arena_, arena_.shift_vars(nl.rhs, kB1), sub);
                                    orient_lit(arena_, nl);
                                }
                                res_lits.push_back(nl);
                            }
                            for (size_t k = 0; k < dcl.size(); ++k) {
                                if (k == lj) continue;
                                FoLit nl = dcl[k];
                                if (nl.is_eq) orient_lit(arena_, nl);
                                res_lits.push_back(nl);
                            }
                            if (!is_direct_tautology(res_lits)) {
                                all_taut = false;
                                break;
                            }
                        }
                        if (!all_taut) break;
                    }
                    if (all_taut) {
                        dead[ci] = 1;
                        changed = true;
                        ++bce_dropped;
                        break;
                    }
                }
            }
            if (bce_dropped > 0) {
                std::vector<std::vector<FoLit>> next_cl;
                std::vector<std::vector<uint32_t>> next_orig;
                std::vector<uint32_t> next_pid;
                std::vector<uint8_t> next_seed;
                next_cl.reserve(res_.clauses.size());
                next_orig.reserve(res_.clauses.size());
                if (proof_) next_pid.reserve(res_.clauses.size());
                next_seed.reserve(res_.clauses.size());
                for (size_t i = 0; i < res_.clauses.size(); ++i) {
                    if (dead[i]) continue;
                    next_cl.push_back(std::move(res_.clauses[i]));
                    next_orig.push_back(std::move(res_.clause_origins[i]));
                    if (proof_) next_pid.push_back(pid_of(i));
                    next_seed.push_back(is_seed[i]);
                }
                res_.clauses = std::move(next_cl);
                res_.clause_origins = std::move(next_orig);
                if (proof_) res_.clause_proof_ids = std::move(next_pid);
                is_seed = std::move(next_seed);
            }
        }

        if (!changed || res_.clauses.empty()) break;
    }

    // 8. Bounded Subterm Abstraction on mixed UF + Arithmetic clauses (post-fixpoint):
    //    Selectively abstracts `f(t_arith)` -> `v != t_arith ∨ f(v)` (strictly bounded).
    if (opts_.enable_subterm_abstraction && arith.has_uf_and_arith()) {
        uint32_t abs_clauses = 0;
        constexpr uint32_t kMaxAbsClauses = 256;
        for (size_t i = 0; i < res_.clauses.size() && abs_clauses < kMaxAbsClauses; ++i) {
            auto& cl = res_.clauses[i];
            if (arith.abstract_clause_subterms(arena_, cl, /*max_abs=*/2, /*max_lits=*/6,
                                               &res_.subterm_abstractions)) {
                normalize_clause_lits(arena_, cl, &arith, /*shield_abstraction=*/true);
                if (proof_) {
                    res_.clause_proof_ids[i] = proof_->record_step(
                        "subterm_abstraction", {pid_of(i)}, cl);
                }
                ++abs_clauses;
            }
        }
    }

    res_.seed_clauses.clear();
    for (size_t i = 0; i < is_seed.size(); ++i) {
        if (is_seed[i]) res_.seed_clauses.push_back(static_cast<uint32_t>(i));
    }
    // Fallback for CNF problems whose negated conjectures have free variables (e.g. TPTP CNF):
    // mark all-negative clauses as conjecture seeds when explicit seeds are scarce!
    if (res_.seed_clauses.size() < 4) {
        std::vector<uint32_t> neg_cands;
        for (size_t i = 0; i < res_.clauses.size(); ++i) {
            if (is_seed[i] || res_.clauses[i].empty()) continue;
            bool all_neg = true;
            for (const FoLit& l : res_.clauses[i]) {
                if (l.positive) { all_neg = false; break; }
            }
            if (all_neg) neg_cands.push_back(static_cast<uint32_t>(i));
        }
        if (neg_cands.size() <= 32) {
            for (uint32_t ci : neg_cands) res_.seed_clauses.push_back(ci);
        } else {
            for (uint32_t ci : neg_cands) {
                if (res_.clauses[ci].size() == 1) res_.seed_clauses.push_back(ci);
            }
        }
    }
}


} // namespace helix::fo::detail
