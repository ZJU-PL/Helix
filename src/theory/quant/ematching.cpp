#include "theory/quant/ematching.hpp"
#include "convert/smt_affine_term.hpp"
#include "logic/smtlib_constants.hpp"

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

// Recognize linear constant-offset patterns `sign * x + offset` where `x` is a quantified
// Int/Real variable, `sign in {+1, -1}`, and `offset` is a concrete Rational (integral for Int).
// Only matches non-bare-variable arithmetic expressions (`+`, `-`, `*` with unit coeff).
bool parse_linear_offset_pat(Term* t,
                             const std::unordered_set<TermVariable*>& qvars,
                             TermVariable*& out_var,
                             int8_t& out_sign,
                             Rational& out_offset) {
    if (!t) return false;
    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (!t->is_application() || !t->sort()->real_sort()->is_numeric_sort()) return false;
    std::string_view fn = t->as_app()->function()->name();
    if (fn != smtlib::PLUS && fn != smtlib::MINUS && fn != smtlib::MUL) return false;

    SMTAffineTerm aff = SMTAffineTerm::from_term(t);
    if (aff.summands().size() != 1) return false;
    const auto& se = *aff.summands().begin();
    if (!se.key || !se.key->is_variable()) return false;
    TermVariable* tv = se.key->as_var();
    if (!qvars.count(tv)) return false;
    if (!tv->sort()->real_sort()->equals_sort(t->sort()->real_sort())) return false;
    if (se.value == Rational::one()) {
        out_sign = 1;
    } else if (se.value == Rational::mone()) {
        out_sign = -1;
    } else {
        return false;
    }
    const Rational& c = aff.constant();
    if (!c.is_rational()) return false;
    if (tv->sort()->real_sort()->is_int_sort() && !c.is_integral()) return false;
    out_var = tv;
    out_offset = c;
    return true;
}

struct VarBinding {
    uint32_t reg = UINT32_MAX;
    int8_t sign = 1;
    Rational offset = Rational::zero();
    bool is_direct() const noexcept { return sign == 1 && offset.is_zero(); }
};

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

struct TermTupleHash {
    size_t operator()(const std::vector<Term*>& v) const noexcept {
        size_t h = v.size() * 0x9e3779b97f4a7c15ULL;
        for (Term* t : v) {
            uint64_t id = t ? static_cast<uint64_t>(t->id()) : 0ULL;
            h ^= static_cast<size_t>(id) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return h;
    }
};

bool check_affine_relation(const CClosure& cc, CCTerm* a, CCTerm* b,
                           int8_t rel_sign, const Rational& rel_offset) {
    if (!a || !b) return false;
    if (rel_sign == 1) {
        if (rel_offset.is_zero()) return a->rep() == b->rep();
        Rational diff;
        if (cc.are_affine_equal(a, b, diff) && diff == rel_offset) return true;
        // Fallback: check concrete affine difference across class representatives / flat terms.
        auto try_flat_diff = [&](Term* ta, Term* tb) -> bool {
            if (!ta || !tb || !ta->sort()->real_sort()->is_numeric_sort() ||
                !tb->sort()->real_sort()->is_numeric_sort()) {
                return false;
            }
            SMTAffineTerm d = SMTAffineTerm::from_term(ta);
            d.add(Rational::mone(), SMTAffineTerm::from_term(tb));
            return d.summands().empty() && d.constant() == rel_offset;
        };
        if (try_flat_diff(a->flat_term(), b->flat_term())) return true;
        if (try_flat_diff(a->rep()->flat_term(), b->rep()->flat_term())) return true;
        // Check constants in a->rep() and b->rep()
        const Rational* ca = nullptr;
        const Rational* cb = nullptr;
        for (CCTerm* m : a->rep()->members) {
            if (m->flat_term()->is_constant() && m->flat_term()->sort()->real_sort()->is_numeric_sort()) {
                ca = &m->flat_term()->as_const()->rational();
                break;
            }
        }
        if (ca) {
            for (CCTerm* m : b->rep()->members) {
                if (m->flat_term()->is_constant() && m->flat_term()->sort()->real_sort()->is_numeric_sort()) {
                    cb = &m->flat_term()->as_const()->rational();
                    break;
                }
            }
            if (cb && ca->sub(*cb) == rel_offset) return true;
        }
        return false;
    }
    // rel_sign == -1: check a + b == rel_offset
    auto try_flat_sum = [&](Term* ta, Term* tb) -> bool {
        if (!ta || !tb || !ta->sort()->real_sort()->is_numeric_sort() ||
            !tb->sort()->real_sort()->is_numeric_sort()) {
            return false;
        }
        SMTAffineTerm s = SMTAffineTerm::from_term(ta);
        s.add(Rational::one(), SMTAffineTerm::from_term(tb));
        return s.summands().empty() && s.constant() == rel_offset;
    };
    if (try_flat_sum(a->flat_term(), b->flat_term())) return true;
    if (try_flat_sum(a->rep()->flat_term(), b->rep()->flat_term())) return true;
    const Rational* ca = nullptr;
    for (CCTerm* m : a->rep()->members) {
        if (m->flat_term()->is_constant() && m->flat_term()->sort()->real_sort()->is_numeric_sort()) {
            ca = &m->flat_term()->as_const()->rational();
            break;
        }
    }
    if (ca) {
        for (CCTerm* m : b->rep()->members) {
            if (m->flat_term()->is_constant() && m->flat_term()->sort()->real_sort()->is_numeric_sort()) {
                if (ca->add(m->flat_term()->as_const()->rational()) == rel_offset) return true;
                break;
            }
        }
    }
    return false;
}

} // namespace

EMatchingProgram EMatchingEngine::compile(CClosure& cc,
                                          const std::vector<TermVariable*>& vars,
                                          const std::vector<Term*>& patterns,
                                          const EMatchIndex* index) {
    EMatchingProgram prog;
    prog.vars = vars;
    if (vars.empty() || patterns.empty()) return prog;

    std::unordered_set<TermVariable*> qvars(vars.begin(), vars.end());
    std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq> term_reg;
    std::unordered_map<TermVariable*, VarBinding> var_bindings;
    std::vector<Term*> ground_init;
    uint32_t next_reg = 0;
    bool func_counts_ready = false;
    std::unordered_map<EMatchFuncKey, size_t, EMatchFuncKeyHash> func_counts;

    auto get_func_count = [&](FunctionSymbol* fn, uint32_t arity) -> size_t {
        if (index) return index->count(fn, arity);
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
        uint32_t r = alloc_reg();
        ground_init[r] = gt;
        term_reg[gt] = r;
        return r;
    };

    auto is_direct_bound = [&](Term* a) -> bool {
        if (a->is_variable()) {
            auto it = var_bindings.find(a->as_var());
            return it != var_bindings.end() && it->second.is_direct();
        }
        return term_reg.count(a) > 0;
    };

    // Choose the best REVERSE start argument among directly bound terms and ground terms.
    auto pick_reverse_arg = [&](ApplicationTerm* app, int& out_arg, size_t& out_cost) {
        out_arg = -1;
        out_cost = SIZE_MAX;
        uint32_t arity = static_cast<uint32_t>(app->num_params());
        for (uint32_t i = 0; i < arity; ++i) {
            Term* a = app->param(i);
            while (a && a->is_annotated()) a = a->as_annot()->subterm();
            if (is_ground_wrt(a, qvars)) {
                CCTerm* ct = cc.get_cc_term(a);
                // If ground arg is not yet in CClosure, REVERSE from it returns 0 in O(1) until it arrives!
                size_t cost = ct ? ct->rep()->parents.size() : 0;
                if (cost < out_cost) {
                    out_cost = cost;
                    out_arg = static_cast<int>(i);
                }
            } else if (is_direct_bound(a)) {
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
        while (pat && pat->is_annotated()) pat = pat->as_annot()->subterm();
        worklist.push_back({pat, UINT32_MAX});
    }

    // 4-bucket priority scheduling (re-evaluated dynamically as bindings grow):
    //   0: COMPARE / ground / variable / offset-var / already-bound term (O(1), zero branching)
    //   1: CHECK   / MATCH_CLASS when known_reg is already loaded (local class scan)
    //   2: FILTER  / REVERSE when at least one argument is ground or directly bound (parent lookup)
    //   3: OTHERS  / FIND global function scan (ordered by smallest current CCAppTerm count)
    auto classify_item = [&](const WorkItem& wi, int& out_bucket, size_t& out_score) {
        Term* pat = wi.pat;
        if (is_ground_wrt(pat, qvars) || pat->is_variable() || term_reg.count(pat)) {
            out_bucket = 0;
            out_score = 0;
            return;
        }
        if (wi.known_reg != UINT32_MAX) {
            TermVariable* ov = nullptr;
            int8_t os = 1;
            Rational oc;
            if (parse_linear_offset_pat(pat, qvars, ov, os, oc)) {
                // Slightly after direct vars (score 1) so bare vars bind directly first.
                out_bucket = 0;
                out_score = 1;
                return;
            }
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
                while (a && a->is_annotated()) a = a->as_annot()->subterm();
                if (!is_direct_bound(a) && !is_ground_wrt(a, qvars)) ++unbound;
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

    auto emit_var_bind_or_compare = [&](TermVariable* tv, int8_t sign, const Rational& off,
                                        uint32_t target_reg) {
        auto it = var_bindings.find(tv);
        if (it == var_bindings.end()) {
            var_bindings[tv] = VarBinding{target_reg, sign, off};
            if (sign == 1 && off.is_zero()) {
                term_reg[tv] = target_reg;
            }
        } else {
            const VarBinding& prev = it->second;
            if (prev.reg == target_reg && prev.sign == sign && prev.offset == off) {
                return;
            }
            // prev: x = prev.sign * R0 - prev.sign * prev.offset
            // cur : R1 = sign * x + off = (sign * prev.sign) * R0 + (off - sign * prev.sign * prev.offset)
            int8_t rel_sign = static_cast<int8_t>(sign * prev.sign);
            Rational rel_off = off.sub(prev.offset.mul(Rational::value_of(rel_sign, 1)));
            if (rel_sign == 1 && rel_off.is_zero()) {
                EMInstr cmp;
                cmp.op = EMInstr::Op::COMPARE;
                cmp.src_reg = target_reg;
                cmp.cmp_reg = prev.reg;
                prog.code.push_back(cmp);
            } else {
                EMInstr cmp;
                cmp.op = EMInstr::Op::COMPARE_OFFSET;
                cmp.src_reg = target_reg;
                cmp.cmp_reg = prev.reg;
                cmp.offset_sign = rel_sign;
                cmp.offset = rel_off;
                prog.code.push_back(cmp);
            }
            // If prev was an offset binding and cur is a direct binding (`sign == 1 && off == 0`),
            // upgrade var_bindings[tv] to the direct binding so subsequent REVERSEs can use it!
            if (sign == 1 && off.is_zero() && !prev.is_direct()) {
                var_bindings[tv] = VarBinding{target_reg, 1, Rational::zero()};
                term_reg[tv] = target_reg;
            }
        }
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
                if (best_bucket == 0 && best_score == 0) break;
            }
        }
        WorkItem wi = worklist[best_idx];
        worklist.erase(worklist.begin() + static_cast<ptrdiff_t>(best_idx));

        Term* pat = wi.pat;
        uint32_t known_reg = wi.known_reg;
        while (pat && pat->is_annotated()) pat = pat->as_annot()->subterm();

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
            if (known_reg == UINT32_MAX) return prog; // cannot FIND a bare variable
            emit_var_bind_or_compare(pat->as_var(), 1, Rational::zero(), known_reg);
            continue;
        }

        // Check linear constant-offset subpattern `sign * x + c` when matched against a known register.
        if (known_reg != UINT32_MAX) {
            TermVariable* ov = nullptr;
            int8_t os = 1;
            Rational oc;
            if (parse_linear_offset_pat(pat, qvars, ov, os, oc)) {
                emit_var_bind_or_compare(ov, os, oc, known_reg);
                continue;
            }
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
                while (sa && sa->is_annotated()) sa = sa->as_annot()->subterm();
                uint32_t src_r = UINT32_MAX;
                if (sa->is_variable()) {
                    auto vb = var_bindings.find(sa->as_var());
                    if (vb != var_bindings.end() && vb->second.is_direct()) src_r = vb->second.reg;
                } else if (auto tr = term_reg.find(sa); tr != term_reg.end()) {
                    src_r = tr->second;
                } else if (is_ground_wrt(sa, qvars)) {
                    src_r = get_ground_reg(sa);
                }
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

        // Order remaining arguments: unseen bare vars -> ground/seen -> offset vars -> nested subterms.
        std::vector<uint32_t> arg_order;
        arg_order.reserve(arity);
        std::vector<bool> used(arity, false);
        if (start_arg >= 0) used[static_cast<size_t>(start_arg)] = true;
        for (uint32_t i = 0; i < arity; ++i) {
            Term* a = app->param(i);
            while (a && a->is_annotated()) a = a->as_annot()->subterm();
            if (!used[i] && a->is_variable() && !var_bindings.count(a->as_var())) {
                arg_order.push_back(i);
                used[i] = true;
            }
        }
        for (uint32_t i = 0; i < arity; ++i) {
            Term* a = app->param(i);
            while (a && a->is_annotated()) a = a->as_annot()->subterm();
            if (!used[i] && (is_direct_bound(a) || is_ground_wrt(a, qvars) ||
                             (a->is_variable() && var_bindings.count(a->as_var())))) {
                arg_order.push_back(i);
                used[i] = true;
            }
        }
        for (uint32_t i = 0; i < arity; ++i) {
            Term* a = app->param(i);
            while (a && a->is_annotated()) a = a->as_annot()->subterm();
            if (!used[i] && has_nonvar_or_seen(a, qvars, term_reg)) {
                arg_order.push_back(i);
                used[i] = true;
            }
        }
        for (uint32_t i = 0; i < arity; ++i) {
            if (!used[i]) arg_order.push_back(i);
        }

        // Emit cheap GET_ARG / COMPARE immediately; feed nested subpatterns (and offset subpatterns)
        // back into the shared 4-bucket worklist so tighter constraints across sibling patterns run first.
        for (uint32_t ai : arg_order) {
            Term* arg_t = app->param(ai);
            while (arg_t && arg_t->is_annotated()) arg_t = arg_t->as_annot()->subterm();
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
                TermVariable* tv = arg_t->as_var();
                auto it = var_bindings.find(tv);
                if (it == var_bindings.end()) {
                    uint32_t vr = alloc_reg();
                    EMInstr ga;
                    ga.op = EMInstr::Op::GET_ARG;
                    ga.src_reg = app_reg;
                    ga.arg_pos = ai;
                    ga.out_reg = vr;
                    prog.code.push_back(ga);
                    emit_var_bind_or_compare(tv, 1, Rational::zero(), vr);
                } else {
                    uint32_t tr = alloc_reg();
                    EMInstr ga;
                    ga.op = EMInstr::Op::GET_ARG;
                    ga.src_reg = app_reg;
                    ga.arg_pos = ai;
                    ga.out_reg = tr;
                    prog.code.push_back(ga);
                    emit_var_bind_or_compare(tv, 1, Rational::zero(), tr);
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
    prog.var_signs.reserve(vars.size());
    prog.var_offsets.reserve(vars.size());
    for (TermVariable* v : vars) {
        auto it = var_bindings.find(v);
        if (it == var_bindings.end()) return prog; // pattern does not cover all quantified variables
        prog.var_regs.push_back(it->second.reg);
        prog.var_signs.push_back(it->second.sign);
        prog.var_offsets.push_back(it->second.offset);
        if (!it->second.is_direct()) prog.has_offset_vars = true;
    }

    EMInstr y;
    y.op = EMInstr::Op::YIELD;
    prog.code.push_back(y);
    prog.num_regs = next_reg;
    prog.init_terms = std::move(ground_init);
    for (const auto& ins : prog.code) {
        if (ins.op == EMInstr::Op::FIND || ins.op == EMInstr::Op::REVERSE ||
            ins.op == EMInstr::Op::MATCH_CLASS) {
            ++prog.num_branching_ops;
        }
        if (!prog.first_find_fn && ins.op == EMInstr::Op::FIND) {
            prog.first_find_fn = ins.fn;
            prog.first_find_arity = ins.arity;
            prog.compiled_first_find_count = get_func_count(ins.fn, ins.arity);
        }
    }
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
                              const std::function<bool()>& should_stop,
                              const EMatchIndex* index) {
    if (!prog.valid || max_results == 0) return;

    // Resolve pop-safe ground Term* registers live against current CClosure.
    // If any ground term referenced by the pattern is absent from CClosure, 0 matches exist.
    std::vector<CCTerm*> regs(prog.num_regs, nullptr);
    for (uint32_t r = 0; r < prog.init_terms.size(); ++r) {
        if (!prog.init_terms[r]) continue;
        CCTerm* ct = cc.get_cc_term(prog.init_terms[r]);
        if (!ct) return;
        regs[r] = ct;
    }

    // Fast-fail O(1) pre-check: if any FIND instruction in prog.code has 0 ground terms in CC,
    // the entire conjunction of patterns has 0 matches (avoids wasting steps on earlier loops!).
    if (index) {
        for (const auto& ins : prog.code) {
            if (ins.op == EMInstr::Op::FIND && index->count(ins.fn, ins.arity) == 0) {
                return;
            }
        }
    }

    // Build local index ONLY if caller did not supply a shared EMatchIndex.
    std::unordered_map<EMatchFuncKey, std::vector<CCAppTerm*>, EMatchFuncKeyHash> local_by_func;
    if (!index) {
        for (const auto& ins : prog.code) {
            if (ins.op == EMInstr::Op::FIND) {
                local_by_func.try_emplace({ins.fn, ins.arity});
            }
        }
        if (!local_by_func.empty()) {
            for (CCTerm* t : cc.all_terms()) {
                if (!t->is_app()) continue;
                CCAppTerm* app = t->as_app();
                auto it = local_by_func.find({app->func(), static_cast<uint32_t>(app->num_args())});
                if (it != local_by_func.end()) it->second.push_back(app);
            }
            for (const auto& [k, vec] : local_by_func) {
                (void)k;
                if (vec.empty()) return;
            }
        }
    }

    std::vector<CCTerm*> rep_key(prog.vars.size(), nullptr);
    std::vector<Term*> subst_terms(prog.vars.size(), nullptr);
    std::unordered_set<std::vector<CCTerm*>, RepTupleHash> local_seen_reps;
    std::unordered_set<std::vector<Term*>, TermTupleHash> local_seen_terms;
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

    constexpr size_t kMaxSteps = 65536;
    size_t steps = 0;
    bool aborted = false;
    Theory& th = cc.smt_theory();

    std::function<void(size_t)> run = [&](size_t pc) {
        if (aborted || out_results.size() >= max_results || pc >= prog.code.size()) return;
        if (++steps >= kMaxSteps) {
            aborted = true;
            return;
        }
        if ((steps & 255u) == 0 && should_stop && should_stop()) {
            aborted = true;
            return;
        }
        const EMInstr& ins = prog.code[pc];
        switch (ins.op) {
            case EMInstr::Op::FIND: {
                const std::vector<CCAppTerm*>* src_apps = nullptr;
                if (index) {
                    src_apps = index->apps(ins.fn, ins.arity);
                } else {
                    auto it = local_by_func.find({ins.fn, ins.arity});
                    if (it != local_by_func.end()) src_apps = &it->second;
                }
                if (!src_apps || src_apps->empty()) return;
                if (term_learner && src_apps->size() > 1) {
                    std::vector<CCAppTerm*> cands = *src_apps;
                    order_apps(cands);
                    for (CCAppTerm* app : cands) {
                        regs[ins.out_reg] = app;
                        cur_term_ids.push_back(app->id());
                        run(pc + 1);
                        cur_term_ids.pop_back();
                        if (aborted || out_results.size() >= max_results) return;
                    }
                    return;
                }
                for (CCAppTerm* app : *src_apps) {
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
            case EMInstr::Op::COMPARE_OFFSET: {
                CCTerm* a = regs[ins.src_reg];
                CCTerm* b = regs[ins.cmp_reg];
                if (!check_affine_relation(cc, a, b, ins.offset_sign, ins.offset)) return;
                run(pc + 1);
                return;
            }
            case EMInstr::Op::YIELD: {
                bool all_have_rep = true;
                for (size_t i = 0; i < prog.var_regs.size(); ++i) {
                    CCTerm* r = regs[prog.var_regs[i]];
                    if (!r) return;
                    TermVariable* v = prog.vars[i];
                    if (!r->sort()->real_sort()->equals_sort(v->sort()->real_sort())) return;
                    const int8_t sign = prog.var_signs[i];
                    const Rational& off = prog.var_offsets[i];
                    if (sign == 1 && off.is_zero()) {
                        rep_key[i] = r->rep();
                        subst_terms[i] = r->flat_term();
                    } else {
                        // Synthesize normalized x = sign * (r - off) = sign * r - sign * off.
                        // Prefer a constant member in r->rep() if one exists so e.g. a == 5 gives 4!
                        Term* base_t = r->flat_term();
                        for (CCTerm* m : r->rep()->members) {
                            if (m->flat_term()->is_constant() &&
                                m->flat_term()->sort()->real_sort()->equals_sort(v->sort()->real_sort())) {
                                base_t = m->flat_term();
                                break;
                            }
                        }
                        SMTAffineTerm aff = SMTAffineTerm::from_term(base_t);
                        if (sign < 0) aff.negate();
                        aff.add(sign > 0 ? off.negate() : off);
                        if (v->sort()->real_sort()->is_int_sort()) {
                            if (!aff.is_integral()) return;
                            for (const auto& se : aff.summands()) {
                                if (!se.key->sort()->real_sort()->is_int_sort()) return;
                            }
                        }
                        Term* xt = aff.to_term(th, v->sort());
                        subst_terms[i] = xt;
                        CCTerm* xct = cc.get_cc_term(xt);
                        rep_key[i] = xct ? xct->rep() : nullptr;
                        if (!rep_key[i]) all_have_rep = false;
                    }
                }
                if (all_have_rep) {
                    if (seen_dawg && seen_root && seen_dawg->get_value(seen_root, rep_key) == skip_val) {
                        return;
                    }
                    if (!local_seen_reps.insert(rep_key).second) return;
                } else {
                    std::vector<Term*> key_terms(prog.vars.size());
                    for (size_t i = 0; i < prog.vars.size(); ++i) {
                        key_terms[i] = rep_key[i] ? rep_key[i]->flat_term() : subst_terms[i];
                    }
                    if (!local_seen_terms.insert(std::move(key_terms)).second) return;
                }
                EMatchResult er;
                er.rep_tuple = rep_key;
                er.source_terms.reserve(prog.var_regs.size());
                if (term_learner) er.matched_term_ids = cur_term_ids;
                for (size_t i = 0; i < prog.vars.size(); ++i) {
                    er.subst[prog.vars[i]] = subst_terms[i];
                    if (CCTerm* sr = regs[prog.var_regs[i]]) {
                        er.source_terms.push_back(sr->flat_term());
                    }
                }
                out_results.push_back(std::move(er));
                return;
            }
        }
    };

    run(0);
}

} // namespace helix
