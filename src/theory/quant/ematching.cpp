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

struct RepTupleHash {
    size_t operator()(const std::vector<CCTerm*>& v) const noexcept {
        size_t h = v.size() * 0x9e3779b97f4a7c15ULL;
        for (CCTerm* t : v) {
            uint64_t id = t ? static_cast<uint64_t>(t->id()) : 0ULL;
            h ^= static_cast<size_t>(id) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return h;
    }
};

struct FuncArityKey {
    FunctionSymbol* fn = nullptr;
    uint32_t arity = 0;
    bool operator==(const FuncArityKey& o) const noexcept {
        return fn == o.fn && arity == o.arity;
    }
};

struct FuncArityHash {
    size_t operator()(const FuncArityKey& k) const noexcept {
        size_t h = std::hash<FunctionSymbol*>{}(k.fn);
        return h ^ (static_cast<size_t>(k.arity) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2));
    }
};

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
    bool func_counts_ready = false;
    std::unordered_map<FuncArityKey, size_t, FuncArityHash> func_counts;

    auto get_func_count = [&](FunctionSymbol* fn, uint32_t arity) -> size_t {
        if (!func_counts_ready) {
            func_counts_ready = true;
            for (CCTerm* t : cc.all_terms()) {
                if (!t->is_app()) continue;
                CCAppTerm* app = t->as_app();
                func_counts[{app->func(), static_cast<uint32_t>(app->num_args())}]++;
            }
        }
        auto it = func_counts.find({fn, arity});
        return it == func_counts.end() ? 0 : it->second;
    };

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

    // Choose the best REVERSE start argument among seen terms and ground terms already in CClosure.
    auto pick_reverse_arg = [&](ApplicationTerm* app, int& out_arg, size_t& out_cost) {
        out_arg = -1;
        out_cost = SIZE_MAX;
        uint32_t arity = static_cast<uint32_t>(app->num_params());
        for (uint32_t i = 0; i < arity; ++i) {
            Term* a = app->param(i);
            if (a->is_annotated()) a = a->as_annot()->subterm();
            if (is_ground_wrt(a, qvars)) {
                CCTerm* ct = cc.get_cc_term(a);
                if (!ct) continue;
                size_t cost = ct->rep()->parents.size();
                if (cost < out_cost) {
                    out_cost = cost;
                    out_arg = static_cast<int>(i);
                }
            } else if (term_reg.count(a)) {
                // Bound variables have unknown runtime parent count; prefer over huge ground hubs
                // (cost threshold 1024) while preferring earlier index on ties.
                constexpr size_t kBoundVarCost = 1024;
                if (kBoundVarCost < out_cost) {
                    out_cost = kBoundVarCost;
                    out_arg = static_cast<int>(i);
                }
            }
        }
    };

    struct WorkItem {
        Term* pat = nullptr;
        uint32_t known_reg = UINT32_MAX;
    };

    std::vector<WorkItem> worklist;
    worklist.reserve(patterns.size() * 2);
    for (Term* pat : patterns) {
        if (!pat) return prog;
        if (pat->is_annotated()) pat = pat->as_annot()->subterm();
        worklist.push_back({pat, UINT32_MAX});
    }

    // 4-bucket priority scheduling (re-evaluated dynamically as bindings grow):
    //   0: COMPARE / ground / variable / already-bound term (O(1), zero branching)
    //   1: CHECK   / MATCH_CLASS when known_reg is already loaded (local class scan)
    //   2: FILTER  / REVERSE when at least one argument is ground or already bound (parent lookup)
    //   3: OTHERS  / FIND global function scan (ordered by smallest current CCAppTerm count)
    auto classify_item = [&](const WorkItem& wi, int& out_bucket, size_t& out_score) {
        Term* pat = wi.pat;
        if (is_ground_wrt(pat, qvars) || pat->is_variable() || term_reg.count(pat)) {
            out_bucket = 0;
            out_score = 0;
            return;
        }
        if (!pat->is_application()) {
            out_bucket = 3;
            out_score = SIZE_MAX;
            return;
        }
        auto* app = pat->as_app();
        uint32_t arity = static_cast<uint32_t>(app->num_params());
        if (wi.known_reg != UINT32_MAX) {
            out_bucket = 1;
            size_t unbound = 0;
            for (uint32_t i = 0; i < arity; ++i) {
                Term* a = app->param(i);
                if (a->is_annotated()) a = a->as_annot()->subterm();
                if (!term_reg.count(a) && !is_ground_wrt(a, qvars)) ++unbound;
            }
            out_score = unbound;
            return;
        }
        int rev_arg = -1;
        size_t rev_cost = SIZE_MAX;
        pick_reverse_arg(app, rev_arg, rev_cost);
        if (rev_arg >= 0) {
            out_bucket = 2;
            out_score = rev_cost;
            return;
        }
        out_bucket = 3;
        out_score = get_func_count(app->function(), arity);
    };

    while (!worklist.empty()) {
        size_t best_idx = 0;
        int best_bucket = 4;
        size_t best_score = SIZE_MAX;
        for (size_t i = 0; i < worklist.size(); ++i) {
            int b = 4;
            size_t sc = SIZE_MAX;
            classify_item(worklist[i], b, sc);
            if (b < best_bucket || (b == best_bucket && sc < best_score)) {
                best_bucket = b;
                best_score = sc;
                best_idx = i;
                if (best_bucket == 0) break;
            }
        }
        WorkItem wi = worklist[best_idx];
        worklist.erase(worklist.begin() + static_cast<ptrdiff_t>(best_idx));

        Term* pat = wi.pat;
        uint32_t known_reg = wi.known_reg;
        if (pat->is_annotated()) pat = pat->as_annot()->subterm();

        if (is_ground_wrt(pat, qvars)) {
            uint32_t gr = get_ground_reg(pat);
            if (gr == UINT32_MAX) return prog;
            if (known_reg != UINT32_MAX && known_reg != gr) {
                EMInstr cmp;
                cmp.op = EMInstr::Op::COMPARE;
                cmp.src_reg = known_reg;
                cmp.cmp_reg = gr;
                prog.code.push_back(cmp);
            }
            continue;
        }

        if (pat->is_variable()) {
            auto it = term_reg.find(pat);
            if (it == term_reg.end()) {
                if (known_reg == UINT32_MAX) return prog; // cannot FIND a bare variable
                term_reg[pat] = known_reg;
            } else if (known_reg != UINT32_MAX && known_reg != it->second) {
                EMInstr cmp;
                cmp.op = EMInstr::Op::COMPARE;
                cmp.src_reg = known_reg;
                cmp.cmp_reg = it->second;
                prog.code.push_back(cmp);
            }
            continue;
        }

        if (!pat->is_application()) return prog;
        auto* app = pat->as_app();
        FunctionSymbol* fn = app->function();
        uint32_t arity = static_cast<uint32_t>(app->num_params());
        if (arity == 0) return prog;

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
                continue;
            }
            app_reg = it->second;
        } else if (known_reg != UINT32_MAX) {
            // TRUE E-matching: `known_reg` may hold ANY member of the equivalence class.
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
            size_t rev_cost = SIZE_MAX;
            pick_reverse_arg(app, start_arg, rev_cost);
            (void)rev_cost;
            app_reg = alloc_reg();
            term_reg[pat] = app_reg;
            if (start_arg >= 0) {
                Term* sa = app->param(static_cast<size_t>(start_arg));
                if (sa->is_annotated()) sa = sa->as_annot()->subterm();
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

        // Order remaining arguments: unseen vars -> ground/seen -> nested non-var subterms.
        std::vector<uint32_t> arg_order;
        arg_order.reserve(arity);
        std::vector<bool> used(arity, false);
        if (start_arg >= 0) used[static_cast<size_t>(start_arg)] = true;
        for (uint32_t i = 0; i < arity; ++i) {
            Term* a = app->param(i);
            if (a->is_annotated()) a = a->as_annot()->subterm();
            if (!used[i] && a->is_variable() && !term_reg.count(a)) {
                arg_order.push_back(i);
                used[i] = true;
            }
        }
        for (uint32_t i = 0; i < arity; ++i) {
            Term* a = app->param(i);
            if (a->is_annotated()) a = a->as_annot()->subterm();
            if (!used[i] && (term_reg.count(a) || is_ground_wrt(a, qvars))) {
                arg_order.push_back(i);
                used[i] = true;
            }
        }
        for (uint32_t i = 0; i < arity; ++i) {
            Term* a = app->param(i);
            if (a->is_annotated()) a = a->as_annot()->subterm();
            if (!used[i] && has_nonvar_or_seen(a, qvars, term_reg)) {
                arg_order.push_back(i);
                used[i] = true;
            }
        }
        for (uint32_t i = 0; i < arity; ++i) {
            if (!used[i]) arg_order.push_back(i);
        }

        // Emit cheap GET_ARG / COMPARE immediately; feed nested subpatterns back into the
        // shared 4-bucket worklist so tighter constraints across sibling patterns run first.
        for (uint32_t ai : arg_order) {
            Term* arg_t = app->param(ai);
            if (arg_t->is_annotated()) arg_t = arg_t->as_annot()->subterm();
            if (is_ground_wrt(arg_t, qvars)) {
                uint32_t gr = get_ground_reg(arg_t);
                if (gr == UINT32_MAX) return prog;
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
                worklist.push_back({arg_t, tr});
            }
        }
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
                              UintLearner* term_learner,
                              const std::function<bool()>& should_stop) {
    if (!prog.valid || max_results == 0) return;

    // Pre-index CCAppTerm* by (FunctionSymbol*, arity) once per execution for FIND instructions.
    std::unordered_map<FuncArityKey, std::vector<CCAppTerm*>, FuncArityHash> by_func;
    for (const auto& ins : prog.code) {
        if (ins.op == EMInstr::Op::FIND) {
            by_func.try_emplace({ins.fn, ins.arity});
        }
    }
    if (!by_func.empty()) {
        for (CCTerm* t : cc.all_terms()) {
            if (!t->is_app()) continue;
            CCAppTerm* app = t->as_app();
            auto it = by_func.find({app->func(), static_cast<uint32_t>(app->num_args())});
            if (it != by_func.end()) it->second.push_back(app);
        }
    }

    std::vector<CCTerm*> regs = prog.init_regs;
    std::vector<CCTerm*> rep_key(prog.vars.size(), nullptr);
    std::unordered_set<std::vector<CCTerm*>, RepTupleHash> local_seen;
    std::vector<uint32_t> cur_term_ids;
    std::vector<uint32_t> order_buf;
    std::vector<std::pair<uint32_t, CCAppTerm*>> app_map_buf;

    // Reorder a candidate CCAppTerm* vector by term_learner Q-values (epsilon-greedy) without
    // allocating a hash map per instruction.
    auto order_apps = [&](std::vector<CCAppTerm*>& apps) {
        if (!term_learner || apps.size() <= 1) return;
        order_buf.clear();
        order_buf.reserve(apps.size());
        app_map_buf.clear();
        app_map_buf.reserve(apps.size());
        for (CCAppTerm* app : apps) {
            uint32_t id = app->id();
            order_buf.push_back(id);
            app_map_buf.emplace_back(id, app);
        }
        std::sort(app_map_buf.begin(), app_map_buf.end(),
                  [](const auto& a, const auto& b) { return a.first < b.first; });
        term_learner->order_candidates(order_buf);
        for (size_t i = 0; i < order_buf.size(); ++i) {
            uint32_t id = order_buf[i];
            auto it = std::lower_bound(app_map_buf.begin(), app_map_buf.end(), id,
                                       [](const auto& p, uint32_t key) { return p.first < key; });
            apps[i] = it->second;
        }
    };

    size_t steps = 0;
    bool aborted = false;

    std::function<void(size_t)> run = [&](size_t pc) {
        if (aborted || out_results.size() >= max_results || pc >= prog.code.size()) return;
        if ((++steps & 1023u) == 0 && should_stop && should_stop()) {
            aborted = true;
            return;
        }
        const EMInstr& ins = prog.code[pc];
        switch (ins.op) {
            case EMInstr::Op::FIND: {
                auto it = by_func.find({ins.fn, ins.arity});
                if (it == by_func.end()) return;
                if (term_learner && it->second.size() > 1) {
                    order_apps(it->second);
                }
                for (CCAppTerm* app : it->second) {
                    regs[ins.out_reg] = app;
                    if (term_learner) cur_term_ids.push_back(app->id());
                    run(pc + 1);
                    if (term_learner) cur_term_ids.pop_back();
                    if (aborted || out_results.size() >= max_results) return;
                }
                return;
            }
            case EMInstr::Op::REVERSE: {
                CCTerm* src = regs[ins.src_reg];
                if (!src) return;
                CCTerm* srep = src->rep();
                std::vector<CCAppTerm*> cands;
                const auto& parents = srep->parents;
                if (parents.size() <= 16) {
                    for (CCAppTerm* p : parents) {
                        if (p->func() != ins.fn || p->num_args() != ins.arity) continue;
                        if (ins.arg_pos >= p->num_args() || p->arg(ins.arg_pos)->rep() != srep) continue;
                        if (std::find(cands.begin(), cands.end(), p) == cands.end()) {
                            cands.push_back(p);
                        }
                    }
                } else {
                    for (CCAppTerm* p : parents) {
                        if (p->func() != ins.fn || p->num_args() != ins.arity) continue;
                        if (ins.arg_pos >= p->num_args() || p->arg(ins.arg_pos)->rep() != srep) continue;
                        cands.push_back(p);
                    }
                    std::sort(cands.begin(), cands.end(), [](CCAppTerm* a, CCAppTerm* b) {
                        return a->id() < b->id();
                    });
                    cands.erase(std::unique(cands.begin(), cands.end()), cands.end());
                }
                order_apps(cands);
                for (CCAppTerm* p : cands) {
                    regs[ins.out_reg] = p;
                    if (term_learner) cur_term_ids.push_back(p->id());
                    run(pc + 1);
                    if (term_learner) cur_term_ids.pop_back();
                    if (aborted || out_results.size() >= max_results) return;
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
                    if (aborted || out_results.size() >= max_results) return;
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
                for (size_t i = 0; i < prog.var_regs.size(); ++i) {
                    CCTerm* r = regs[prog.var_regs[i]];
                    if (!r) return;
                    rep_key[i] = r->rep();
                }
                if (seen_dawg && seen_root && seen_dawg->get_value(seen_root, rep_key) == skip_val) {
                    return;
                }
                if (!local_seen.insert(rep_key).second) return;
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
