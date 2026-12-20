#include "theory/quant/ematching.hpp"

#include <algorithm>
#include <functional>
#include <unordered_set>

namespace helix {

namespace {

bool is_ground_wrt(Term* t, const std::unordered_set<TermVariable*>& qvars) {
    if (!t) return true;
    for (TermVariable* fv : t->free_vars()) {
        if (qvars.count(fv)) return false;
    }
    return true;
}

bool has_nonvar_or_seen(Term* t,
                        const std::unordered_set<TermVariable*>& qvars,
                        const std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq>& term_reg) {
    if (!t) return false;
    if (term_reg.count(t) || is_ground_wrt(t, qvars)) return true;
    return !t->is_variable() && t->is_application();
}

} // namespace

EMatchingProgram EMatchingEngine::compile(CClosure& cc,
                                          const std::vector<TermVariable*>& vars,
                                          const std::vector<Term*>& patterns) {
    EMatchingProgram prog;
    prog.vars = vars;
    if (vars.empty() || patterns.empty()) return prog;

    std::unordered_set<TermVariable*> qvars(vars.begin(), vars.end());
    std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq> term_reg;
    std::vector<CCTerm*> ground_init;
    uint32_t next_reg = 0;

    auto alloc_reg = [&]() -> uint32_t {
        ground_init.push_back(nullptr);
        return next_reg++;
    };

    auto get_ground_reg = [&](Term* gt) -> uint32_t {
        if (auto it = term_reg.find(gt); it != term_reg.end()) return it->second;
        CCTerm* ct = cc.get_cc_term(gt);
        if (!ct) return UINT32_MAX;
        uint32_t r = alloc_reg();
        ground_init[r] = ct;
        term_reg[gt] = r;
        return r;
    };

    // Recursively compile a pattern term `pat`:
    //   - If `parent_reg != UINT32_MAX`, `pat` is already loaded in `parent_reg`.
    //   - Otherwise emit REVERSE (if an arg is already bound/ground) or FIND.
    std::function<bool(Term*, uint32_t)> compile_pat = [&](Term* pat, uint32_t known_reg) -> bool {
        if (!pat) return false;
        if (pat->is_annotated()) pat = pat->as_annot()->subterm();

        if (is_ground_wrt(pat, qvars)) {
            uint32_t gr = get_ground_reg(pat);
            if (gr == UINT32_MAX) return false;
            if (known_reg != UINT32_MAX && known_reg != gr) {
                EMInstr cmp;
                cmp.op = EMInstr::Op::COMPARE;
                cmp.src_reg = known_reg;
                cmp.cmp_reg = gr;
                prog.code.push_back(cmp);
            }
            return true;
        }

        if (pat->is_variable()) {
            auto it = term_reg.find(pat);
            if (it == term_reg.end()) {
                if (known_reg == UINT32_MAX) return false; // cannot FIND a bare variable
                term_reg[pat] = known_reg;
            } else if (known_reg != UINT32_MAX && known_reg != it->second) {
                EMInstr cmp;
                cmp.op = EMInstr::Op::COMPARE;
                cmp.src_reg = known_reg;
                cmp.cmp_reg = it->second;
                prog.code.push_back(cmp);
            }
            return true;
        }

        if (!pat->is_application()) return false;
        auto* app = pat->as_app();
        FunctionSymbol* fn = app->function();
        uint32_t arity = static_cast<uint32_t>(app->num_params());
        if (arity == 0) return false;

        uint32_t app_reg = UINT32_MAX;
        int start_arg = -1;

        if (auto it = term_reg.find(pat); it != term_reg.end()) {
            if (known_reg != UINT32_MAX) {
                if (known_reg != it->second) {
                    EMInstr cmp;
                    cmp.op = EMInstr::Op::COMPARE;
                    cmp.src_reg = known_reg;
                    cmp.cmp_reg = it->second;
                    prog.code.push_back(cmp);
                }
                return true;
            }
            app_reg = it->second;
        } else if (known_reg != UINT32_MAX) {
            // TRUE E-matching: `known_reg` may hold ANY member of the equivalence class (e.g. `s` where `s = g(b)`).
            // Iterate all members matching (fn, arity) via MATCH_CLASS!
            app_reg = alloc_reg();
            term_reg[pat] = app_reg;
            EMInstr mc;
            mc.op = EMInstr::Op::MATCH_CLASS;
            mc.fn = fn;
            mc.arity = arity;
            mc.src_reg = known_reg;
            mc.out_reg = app_reg;
            prog.code.push_back(mc);
        } else {
                // Choose best startArg for REVERSE parent-lookup (PatternCompiler.java heuristic):
                //   1) already-seen term, 2) ground term already in CClosure, 3) non-var nested subterm
                for (uint32_t i = 0; i < arity; ++i) {
                    Term* a = app->param(i);
                    if (term_reg.count(a)) { start_arg = static_cast<int>(i); break; }
                }
                if (start_arg < 0) {
                    for (uint32_t i = 0; i < arity; ++i) {
                        Term* a = app->param(i);
                        if (is_ground_wrt(a, qvars) && cc.get_cc_term(a) != nullptr) {
                            start_arg = static_cast<int>(i);
                            break;
                        }
                    }
                }
                app_reg = alloc_reg();
                term_reg[pat] = app_reg;
                if (start_arg >= 0) {
                    Term* sa = app->param(static_cast<size_t>(start_arg));
                    uint32_t src_r = term_reg.count(sa) ? term_reg[sa] : get_ground_reg(sa);
                    if (src_r == UINT32_MAX) {
                        EMInstr fi;
                        fi.op = EMInstr::Op::FIND;
                        fi.fn = fn;
                        fi.arity = arity;
                        fi.out_reg = app_reg;
                        prog.code.push_back(fi);
                        start_arg = -1;
                    } else {
                        EMInstr ri;
                        ri.op = EMInstr::Op::REVERSE;
                        ri.fn = fn;
                        ri.arity = arity;
                        ri.arg_pos = static_cast<uint32_t>(start_arg);
                        ri.src_reg = src_r;
                        ri.out_reg = app_reg;
                        prog.code.push_back(ri);
                    }
                } else {
                    EMInstr fi;
                    fi.op = EMInstr::Op::FIND;
                    fi.fn = fn;
                    fi.arity = arity;
                    fi.out_reg = app_reg;
                    prog.code.push_back(fi);
                }
        }

        // Order remaining arguments: unseen vars -> ground/seen -> nested non-var subterms
        std::vector<uint32_t> arg_order;
        arg_order.reserve(arity);
        std::vector<bool> used(arity, false);
        if (start_arg >= 0) used[static_cast<size_t>(start_arg)] = true;
        for (uint32_t i = 0; i < arity; ++i) {
            if (!used[i] && app->param(i)->is_variable() && !term_reg.count(app->param(i))) {
                arg_order.push_back(i);
                used[i] = true;
            }
        }
        for (uint32_t i = 0; i < arity; ++i) {
            if (!used[i] && (term_reg.count(app->param(i)) || is_ground_wrt(app->param(i), qvars))) {
                arg_order.push_back(i);
                used[i] = true;
            }
        }
        for (uint32_t i = 0; i < arity; ++i) {
            if (!used[i] && has_nonvar_or_seen(app->param(i), qvars, term_reg)) {
                arg_order.push_back(i);
                used[i] = true;
            }
        }
        for (uint32_t i = 0; i < arity; ++i) {
            if (!used[i]) arg_order.push_back(i);
        }

        // Defer recursive nested patterns until cheap vars/comparisons have been emitted
        std::vector<std::pair<Term*, uint32_t>> nested;
        for (uint32_t ai : arg_order) {
            Term* arg_t = app->param(ai);
            if (arg_t->is_annotated()) arg_t = arg_t->as_annot()->subterm();
            if (is_ground_wrt(arg_t, qvars)) {
                uint32_t gr = get_ground_reg(arg_t);
                if (gr == UINT32_MAX) return false;
                uint32_t tr = alloc_reg();
                EMInstr ga;
                ga.op = EMInstr::Op::GET_ARG;
                ga.src_reg = app_reg;
                ga.arg_pos = ai;
                ga.out_reg = tr;
                prog.code.push_back(ga);
                EMInstr cm;
                cm.op = EMInstr::Op::COMPARE;
                cm.src_reg = tr;
                cm.cmp_reg = gr;
                prog.code.push_back(cm);
            } else if (arg_t->is_variable()) {
                auto it = term_reg.find(arg_t);
                if (it == term_reg.end()) {
                    uint32_t vr = alloc_reg();
                    term_reg[arg_t] = vr;
                    EMInstr ga;
                    ga.op = EMInstr::Op::GET_ARG;
                    ga.src_reg = app_reg;
                    ga.arg_pos = ai;
                    ga.out_reg = vr;
                    prog.code.push_back(ga);
                } else {
                    uint32_t tr = alloc_reg();
                    EMInstr ga;
                    ga.op = EMInstr::Op::GET_ARG;
                    ga.src_reg = app_reg;
                    ga.arg_pos = ai;
                    ga.out_reg = tr;
                    prog.code.push_back(ga);
                    EMInstr cm;
                    cm.op = EMInstr::Op::COMPARE;
                    cm.src_reg = tr;
                    cm.cmp_reg = it->second;
                    prog.code.push_back(cm);
                }
            } else {
                uint32_t tr = alloc_reg();
                EMInstr ga;
                ga.op = EMInstr::Op::GET_ARG;
                ga.src_reg = app_reg;
                ga.arg_pos = ai;
                ga.out_reg = tr;
                prog.code.push_back(ga);
                nested.emplace_back(arg_t, tr);
            }
        }
        for (auto [nt, nr] : nested) {
            if (!compile_pat(nt, nr)) return false;
        }
        return true;
    };

    for (Term* pat : patterns) {
        if (!compile_pat(pat, UINT32_MAX)) return prog;
    }

    prog.var_regs.reserve(vars.size());
    for (TermVariable* v : vars) {
        auto it = term_reg.find(v);
        if (it == term_reg.end()) return prog; // pattern does not cover all quantified variables
        prog.var_regs.push_back(it->second);
    }

    EMInstr y;
    y.op = EMInstr::Op::YIELD;
    prog.code.push_back(y);
    prog.num_regs = next_reg;
    prog.init_regs = std::move(ground_init);
    prog.valid = true;
    return prog;
}

void EMatchingEngine::execute(CClosure& cc,
                              const EMatchingProgram& prog,
                              const Dawg<CCTerm*, uint8_t>* seen_dawg,
                              const Dawg<CCTerm*, uint8_t>::Node* seen_root,
                              uint8_t skip_val,
                              size_t max_results,
                              std::vector<EMatchResult>& out_results,
                              UintLearner* term_learner) {
    if (!prog.valid || max_results == 0) return;

    // Pre-index CCAppTerm* by FunctionSymbol* once per execution for fast FIND instructions
    bool needs_find = false;
    for (const auto& ins : prog.code) {
        if (ins.op == EMInstr::Op::FIND) { needs_find = true; break; }
    }
    std::unordered_map<FunctionSymbol*, std::vector<CCAppTerm*>> by_func;
    if (needs_find) {
        for (CCTerm* t : cc.all_terms()) {
            if (!t->is_app()) continue;
            CCAppTerm* app = t->as_app();
            by_func[app->func()].push_back(app);
        }
    }

    std::vector<CCTerm*> regs = prog.init_regs;
    std::vector<CCTerm*> rep_key(prog.vars.size(), nullptr);
    std::unordered_set<uint64_t> local_seen;
    std::vector<uint32_t> cur_term_ids;

    // Reorder a candidate CCAppTerm* vector by term_learner Q-values (epsilon-greedy) when active.
    auto order_apps = [&](std::vector<CCAppTerm*>& apps) {
        if (!term_learner || apps.size() <= 1) return;
        std::vector<uint32_t> order;
        order.reserve(apps.size());
        std::unordered_map<uint32_t, CCAppTerm*> id_to_app;
        id_to_app.reserve(apps.size() * 2);
        for (CCAppTerm* app : apps) {
            uint32_t id = app->id();
            order.push_back(id);
            id_to_app.emplace(id, app);
        }
        term_learner->order_candidates(order);
        for (size_t i = 0; i < order.size(); ++i) {
            apps[i] = id_to_app[order[i]];
        }
    };

    std::function<void(size_t)> run = [&](size_t pc) {
        if (out_results.size() >= max_results || pc >= prog.code.size()) return;
        const EMInstr& ins = prog.code[pc];
        switch (ins.op) {
            case EMInstr::Op::FIND: {
                auto it = by_func.find(ins.fn);
                if (it == by_func.end()) return;
                if (term_learner && it->second.size() > 1) {
                    order_apps(it->second);
                }
                for (CCAppTerm* app : it->second) {
                    if (app->num_args() != ins.arity) continue;
                    regs[ins.out_reg] = app;
                    if (term_learner) cur_term_ids.push_back(app->id());
                    run(pc + 1);
                    if (term_learner) cur_term_ids.pop_back();
                    if (out_results.size() >= max_results) return;
                }
                return;
            }
            case EMInstr::Op::REVERSE: {
                CCTerm* src = regs[ins.src_reg];
                if (!src) return;
                CCTerm* srep = src->rep();
                std::unordered_set<CCAppTerm*> visited_p;
                std::vector<CCAppTerm*> cands;
                for (CCAppTerm* p : srep->parents) {
                    if (!visited_p.insert(p).second) continue;
                    if (p->func() != ins.fn || p->num_args() != ins.arity) continue;
                    if (ins.arg_pos >= p->num_args() || p->arg(ins.arg_pos)->rep() != srep) continue;
                    cands.push_back(p);
                }
                order_apps(cands);
                for (CCAppTerm* p : cands) {
                    regs[ins.out_reg] = p;
                    if (term_learner) cur_term_ids.push_back(p->id());
                    run(pc + 1);
                    if (term_learner) cur_term_ids.pop_back();
                    if (out_results.size() >= max_results) return;
                }
                return;
            }
            case EMInstr::Op::MATCH_CLASS: {
                CCTerm* src = regs[ins.src_reg];
                if (!src) return;
                CCTerm* srep = src->rep();
                std::vector<CCAppTerm*> cands;
                for (CCTerm* m : srep->members) {
                    if (!m->is_app()) continue;
                    CCAppTerm* app = m->as_app();
                    if (app->func() != ins.fn || app->num_args() != ins.arity) continue;
                    cands.push_back(app);
                }
                order_apps(cands);
                for (CCAppTerm* app : cands) {
                    regs[ins.out_reg] = app;
                    if (term_learner) cur_term_ids.push_back(app->id());
                    run(pc + 1);
                    if (term_learner) cur_term_ids.pop_back();
                    if (out_results.size() >= max_results) return;
                }
                return;
            }
            case EMInstr::Op::GET_ARG: {
                CCTerm* src = regs[ins.src_reg];
                if (!src || !src->is_app() || ins.arg_pos >= src->as_app()->num_args()) return;
                regs[ins.out_reg] = src->as_app()->arg(ins.arg_pos);
                run(pc + 1);
                return;
            }
            case EMInstr::Op::COMPARE: {
                CCTerm* a = regs[ins.src_reg];
                CCTerm* b = regs[ins.cmp_reg];
                if (!a || !b || a->rep() != b->rep()) return;
                run(pc + 1);
                return;
            }
            case EMInstr::Op::YIELD: {
                uint64_t h = 0;
                for (size_t i = 0; i < prog.var_regs.size(); ++i) {
                    CCTerm* r = regs[prog.var_regs[i]];
                    if (!r) return;
                    CCTerm* rp = r->rep();
                    rep_key[i] = rp;
                    h ^= static_cast<uint64_t>(rp->id()) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
                }
                if (seen_dawg && seen_root && seen_dawg->get_value(seen_root, rep_key) == skip_val) {
                    return;
                }
                if (!local_seen.insert(h).second) return;
                EMatchResult er;
                er.rep_tuple = rep_key;
                if (term_learner) er.matched_term_ids = cur_term_ids;
                for (size_t i = 0; i < prog.vars.size(); ++i) {
                    er.subst[prog.vars[i]] = regs[prog.var_regs[i]]->flat_term();
                }
                out_results.push_back(std::move(er));
                return;
            }
        }
    };

    run(0);
}

} // namespace helix
