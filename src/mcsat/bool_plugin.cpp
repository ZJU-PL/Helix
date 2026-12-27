#include "mcsat/bool_plugin.hpp"

#include <algorithm>
#include <cassert>
#include <cmath>
#include <unordered_map>
#include <unordered_set>

namespace helix::mcsat {

void BoolPlugin::construct(PluginContext* ctx) {
    ctx_ = ctx;
}

bool BoolPlugin::lit_has_value(BoolLit l) const noexcept {
    return ctx_->trail().has_value(lit_var(l));
}

bool BoolPlugin::lit_is_true(BoolLit l) const noexcept {
    const VariableId v = lit_var(l);
    if (!ctx_->trail().has_value(v)) return false;
    return ctx_->trail().get_bool_value(v) != lit_is_neg(l);
}

bool BoolPlugin::lit_is_false(BoolLit l) const noexcept {
    const VariableId v = lit_var(l);
    if (!ctx_->trail().has_value(v)) return false;
    return ctx_->trail().get_bool_value(v) == lit_is_neg(l);
}

uint32_t BoolPlugin::lit_level(BoolLit l) const noexcept {
    return ctx_->trail().get_level(lit_var(l));
}

TermId BoolPlugin::lit_to_term(BoolLit l) const noexcept {
    TermId t = ctx_->var_db().get_term(lit_var(l));
    return lit_is_neg(l) ? negate_term(t) : t;
}

BoolPlugin::BoolLit BoolPlugin::term_to_lit(TermId t) {
    const TermId pos = unsigned_term(t);
    const VariableId v = ctx_->var_db().get_or_create_var(pos);
    ensure_watches_for(v);
    return mk_lit(v, is_neg_term(t));
}

void BoolPlugin::ensure_watches_for(VariableId v) {
    assert(v >= 0);
    const size_t need_lits = (static_cast<size_t>(v) + 1) * 2;
    if (watches_.size() < need_lits) {
        watches_.resize(need_lits);
    }
    const size_t need_vars = static_cast<size_t>(v) + 1;
    if (reason_.size() < need_vars) {
        reason_.resize(need_vars, kNullClause);
    }
}

void BoolPlugin::add_watch(BoolLit watch_lit, ClauseRef cref, bool is_binary, BoolLit blocker) {
    ensure_watches_for(lit_var(watch_lit));
    watches_[watch_lit].push_back(Watcher{cref, blocker, is_binary});
}

BoolPlugin::ClauseRef BoolPlugin::create_clause(std::vector<BoolLit> lits, bool is_lemma) {
    // Deduplicate and check tautology (l and ~l).
    std::sort(lits.begin(), lits.end());
    lits.erase(std::unique(lits.begin(), lits.end()), lits.end());
    for (size_t i = 0; i + 1 < lits.size(); ++i) {
        if (lits[i] == lit_negate(lits[i + 1])) {
            return kNullClause; // Tautology
        }
    }
    ClauseRef cref = static_cast<ClauseRef>(clauses_.size());
    Clause c;
    c.lits = std::move(lits);
    c.is_lemma = is_lemma;
    c.deleted = false;
    c.base_level = is_lemma ? ctx_->trail().decision_level_base() : 0u;
    c.score = is_lemma ? clause_score_inc_ : 0.0f;
    c.used = is_lemma ? (c.lits.size() <= 2 ? 2u : 1u) : 0u;
    clauses_.push_back(std::move(c));
    clauses_to_add_.push_back(cref);
    if (is_lemma) {
        lemmas_.push_back(cref);
    }
    return cref;
}

void BoolPlugin::convert_term_to_cnf(TermId pos_term) {
    const size_t tidx = term_index(pos_term);
    if (tidx < cnf_converted_.size() && cnf_converted_[tidx]) return;
    if (tidx >= cnf_converted_.size()) {
        cnf_converted_.resize(tidx + 1, 0);
    }
    cnf_converted_[tidx] = 1;

    const auto& terms = ctx_->terms();
    const TermKind k = terms.kind(pos_term);
    if (k != TermKind::OR && k != TermKind::BOOL_EQ && k != TermKind::BOOL_ITE) {
        return;
    }

    const BoolLit x = term_to_lit(pos_term);
    const BoolLit nx = lit_negate(x);
    const auto& ch = terms.node(pos_term).children;

    if (k == TermKind::OR) {
        // x <=> (c_0 \/ c_1 \/ ... \/ c_{m-1})
        std::vector<BoolLit> big;
        big.reserve(ch.size() + 1);
        big.push_back(nx);
        for (TermId ci : ch) {
            BoolLit li = term_to_lit(ci);
            big.push_back(li);
            create_clause({x, lit_negate(li)}, false);
        }
        create_clause(std::move(big), false);
    } else if (k == TermKind::BOOL_EQ) {
        // x <=> (a <=> b)
        BoolLit a = term_to_lit(ch[0]);
        BoolLit b = term_to_lit(ch[1]);
        BoolLit na = lit_negate(a);
        BoolLit nb = lit_negate(b);
        create_clause({nx, na, b}, false);
        create_clause({nx, a, nb}, false);
        create_clause({x, a, b}, false);
        create_clause({x, na, nb}, false);
    } else if (k == TermKind::BOOL_ITE) {
        // x <=> ite(c, t, e)
        BoolLit c = term_to_lit(ch[0]);
        BoolLit t = term_to_lit(ch[1]);
        BoolLit e = term_to_lit(ch[2]);
        BoolLit nc = lit_negate(c);
        BoolLit nt = lit_negate(t);
        BoolLit ne = lit_negate(e);
        create_clause({nc, nt, x}, false);
        create_clause({nc, t, nx}, false);
        create_clause({c, ne, x}, false);
        create_clause({c, e, nx}, false);
        // Redundant consensus clauses
        create_clause({nt, ne, x}, false);
        create_clause({t, e, nx}, false);
    }
}

void BoolPlugin::new_term_notify(TermId pos_term, TrailToken& prop) {
    if (!ctx_->terms().is_bool(pos_term)) return;
    const VariableId v = ctx_->var_db().get_or_create_var(pos_term);
    ensure_watches_for(v);

    if (pos_term == kTrueTerm) {
        if (!ctx_->trail().has_value(v)) {
            prop.add_at_level(v, McsatValue::from_bool(true), ctx_->trail().decision_level_base());
        }
        return;
    }

    convert_term_to_cnf(pos_term);
}

void BoolPlugin::new_lemma_notify(const std::vector<TermId>& lemma, TrailToken& prop) {
    (void)prop;
    std::vector<BoolLit> lits;
    lits.reserve(lemma.size());
    for (TermId t : lemma) {
        if (t == kTrueTerm) return;
        if (t == kFalseTerm) continue;
        lits.push_back(term_to_lit(t));
    }
    create_clause(std::move(lits), true);
}

void BoolPlugin::attach_clause(ClauseRef cref, TrailToken& prop) {
    Clause& c = clauses_[cref];
    if (c.deleted) return;

    // Sort literals: true (increasing level) < unassigned < false (decreasing level).
    std::sort(c.lits.begin(), c.lits.end(), [&](BoolLit a, BoolLit b) {
        const bool ah = lit_has_value(a);
        const bool bh = lit_has_value(b);
        if (!ah && !bh) return a < b;
        if (!ah) return !lit_is_true(b);
        if (!bh) return lit_is_true(a);
        const bool at = lit_is_true(a);
        const bool bt = lit_is_true(b);
        if (at != bt) return at;
        const uint32_t al = lit_level(a);
        const uint32_t bl = lit_level(b);
        if (al != bl) return at ? (al < bl) : (al > bl);
        return a < b;
    });

    // Trim literals that are permanently false at level <= c.base_level.
    // For Tseitin defs (base_level == 0) this only trims level-0 false literals,
    // which remain false across all user pops.
    while (!c.lits.empty()) {
        BoolLit last = c.lits.back();
        if (lit_is_false(last) && lit_level(last) <= c.base_level) {
            c.lits.pop_back();
        } else {
            break;
        }
    }

    if (c.lits.empty()) {
        report_conflict(prop, cref);
        return;
    }

    // If first literal is true at <= c.base_level, clause is permanently satisfied.
    if (lit_is_true(c.lits[0]) && lit_level(c.lits[0]) <= c.base_level) {
        return;
    }

    if (c.lits.size() == 1) {
        const BoolLit l = c.lits[0];
        if (lit_is_false(l)) {
            if (lit_level(l) > c.base_level) {
                clauses_to_repropagate_.push_back(cref);
            }
            report_conflict(prop, cref);
            return;
        }
        if (!lit_has_value(l)) {
            propagate_literal(l, ctx_->trail().decision_level(), prop, cref);
        }
        // Keep 1-literal clause for repropagation if assigned above its base_level.
        if (lit_has_value(l) && lit_level(l) > c.base_level) {
            clauses_to_repropagate_.push_back(cref);
        }
        return;
    }

    // Attach 2 watches on ~c[0] and ~c[1].
    const bool is_bin = (c.lits.size() == 2);
    add_watch(lit_negate(c.lits[0]), cref, is_bin, c.lits[1]);
    add_watch(lit_negate(c.lits[1]), cref, is_bin, c.lits[0]);

    if (lit_is_false(c.lits[0])) {
        // Every literal is false!
        report_conflict(prop, cref);
    } else if (!lit_has_value(c.lits[0]) && lit_is_false(c.lits[1])) {
        // Unit clause: propagate c[0] at current decision_level so reason_ stays scoped with push/pop.
        propagate_literal(c.lits[0], ctx_->trail().decision_level(), prop, cref);
    }
}

void BoolPlugin::add_new_clauses(TrailToken& prop) {
    if (clauses_to_add_.empty()) return;
    size_t i = 0;
    while (i < clauses_to_add_.size() && ctx_->trail().is_consistent()) {
        attach_clause(clauses_to_add_[i++], prop);
    }
    if (i == clauses_to_add_.size()) {
        clauses_to_add_.clear();
    } else {
        clauses_to_add_.erase(clauses_to_add_.begin(),
                              clauses_to_add_.begin() + static_cast<std::ptrdiff_t>(i));
    }
}

void BoolPlugin::repropagate_units(TrailToken& prop) {
    const Trail& trail = ctx_->trail();
    size_t keep = 0;
    size_t i = 0;
    for (; i < clauses_to_repropagate_.size(); ++i) {
        const ClauseRef cref = clauses_to_repropagate_[i];
        const Clause& c = clauses_[cref];
        if (c.deleted || c.lits.size() != 1) continue;
        const BoolLit l = c.lits[0];
        if (!lit_has_value(l)) {
            propagate_literal(l, trail.decision_level(), prop, cref);
            if (trail.decision_level() > c.base_level) {
                clauses_to_repropagate_[keep++] = cref;
            }
        } else if (lit_is_false(l)) {
            report_conflict(prop, cref);
            break;
        } else if (lit_level(l) > c.base_level) {
            clauses_to_repropagate_[keep++] = cref;
        }
    }
    need_repropagate_ = (i < clauses_to_repropagate_.size());
    for (; i < clauses_to_repropagate_.size(); ++i) {
        clauses_to_repropagate_[keep++] = clauses_to_repropagate_[i];
    }
    clauses_to_repropagate_.resize(keep);
}

void BoolPlugin::propagate_literal(BoolLit l, uint32_t level, TrailToken& prop, ClauseRef cref) {
    assert(cref != kNullClause);
    (void)level;
    const VariableId v = lit_var(l);
    assert(!ctx_->trail().has_value(v));
    ensure_watches_for(v);
    ++stat_propagations_;
    prop.add(v, McsatValue::from_bool(!lit_is_neg(l)));
    propagated_.push_back(v);
    reason_[static_cast<size_t>(v)] = cref;
}

void BoolPlugin::report_conflict(TrailToken& prop, ClauseRef cref) {
    if (cref != kNullClause && clauses_[cref].is_lemma) {
        bump_clause(clauses_[cref]);
    }
    conflict_clause_ = cref;
    prop.conflict();
    ++stat_conflicts_;
}

void BoolPlugin::propagate(TrailToken& prop) {
    const Trail& trail = ctx_->trail();

    // Attach newly created clauses (if conflict happens mid-way, preserve remaining).
    add_new_clauses(prop);

    if (need_repropagate_ && trail.is_consistent()) {
        repropagate_units(prop);
    }

    while (trail.is_consistent() && trail_i_ < trail.size()) {
        const VariableId var = trail.at(trail_i_++);
        if (!ctx_->var_db().is_bool(var)) continue;

        ensure_watches_for(var);
        const bool val = trail.get_bool_value(var);
        // Trigger clauses watching the literal that just became TRUE (i.e. ~lit became false).
        const BoolLit true_lit = mk_lit(var, !val);
        const BoolLit false_lit = lit_negate(true_lit);

        auto& wlist = watches_[true_lit];
        size_t i = 0, out = 0;
        while (i < wlist.size()) {
            Watcher w = wlist[i++];
            if (clauses_[w.cref].deleted) {
                continue; // Lazily drop deleted clauses
            }
            if (lit_is_true(w.blocker)) {
                wlist[out++] = w;
                continue;
            }
            if (w.is_binary) {
                if (lit_is_false(w.blocker)) {
                    wlist[out++] = w;
                    report_conflict(prop, w.cref);
                    break;
                }
                if (!lit_has_value(w.blocker)) {
                    propagate_literal(w.blocker, trail.decision_level(), prop, w.cref);
                }
                wlist[out++] = w;
                continue;
            }

            Clause& c = clauses_[w.cref];
            if (c.lits[0] == false_lit) {
                std::swap(c.lits[0], c.lits[1]);
            }
            assert(c.lits[1] == false_lit);

            if (lit_is_true(c.lits[0])) {
                w.blocker = c.lits[0];
                wlist[out++] = w;
                continue;
            }

            bool found_watch = false;
            for (size_t k = 2; k < c.lits.size(); ++k) {
                if (!lit_is_false(c.lits[k])) {
                    std::swap(c.lits[1], c.lits[k]);
                    add_watch(lit_negate(c.lits[1]), w.cref, false, c.lits[0]);
                    found_watch = true;
                    break;
                }
            }

            if (found_watch) {
                continue; // Removed from current watch list
            }

            // No replacement watch: clause is unit or conflicting.
            wlist[out++] = w;
            const BoolLit first = c.lits[0];
            if (lit_is_false(first)) {
                report_conflict(prop, w.cref);
                break;
            }
            if (!lit_has_value(first)) {
                propagate_literal(first, trail.decision_level(), prop, w.cref);
            }
        }
        while (i < wlist.size()) {
            wlist[out++] = wlist[i++];
        }
        wlist.resize(out);
    }
}

void BoolPlugin::decide(VariableId x, TrailToken& decide_token, bool must) {
    (void)must;
    assert(!ctx_->trail().has_value(x));
    bool val = false;
    if (ctx_->trail().has_cached_value(x)) {
        val = ctx_->trail().get_cached_value(x).bool_value();
    }
    decide_token.add(x, McsatValue::from_bool(val));
}

void BoolPlugin::decide_assignment(VariableId x, const McsatValue& value, TrailToken& decide_token) {
    decide_token.add(x, value);
}

void BoolPlugin::get_conflict(std::vector<TermId>& out_conflict) {
    assert(conflict_clause_ != kNullClause);
    const Clause& c = clauses_[conflict_clause_];
    for (BoolLit l : c.lits) {
        // Clause (l_1 \/ ... \/ l_k) is false => conjunction (~l_1 /\ ... /\ ~l_k) => false.
        out_conflict.push_back(negate_term(lit_to_term(l)));
    }
}

TermId BoolPlugin::explain_propagation(VariableId var, std::vector<TermId>& out_reasons) {
    assert(ctx_->trail().has_value(var));
    const bool val = ctx_->trail().get_bool_value(var);
    const ClauseRef cref = reason_[static_cast<size_t>(var)];
    assert(cref != kNullClause);
    Clause& c = clauses_[cref];
    for (BoolLit l : c.lits) {
        const VariableId v = lit_var(l);
        if (v == var) continue;
        out_reasons.push_back(negate_term(lit_to_term(l)));
        ctx_->bump_variable(v, kBoolVarBumpFactor);
    }
    if (c.is_lemma) {
        bump_clause(c);
    }
    return val ? kTrueTerm : kFalseTerm;
}

bool BoolPlugin::explain_evaluation(TermId t, const McsatValue& expected,
                                    std::vector<VariableId>& out_vars) const {
    if (!expected.is_bool() || t == kNullTerm) return false;

    const auto& terms = ctx_->terms();
    const auto& var_db = ctx_->var_db();
    const Trail& trail = ctx_->trail();

    const TermId root_pos = unsigned_term(t);
    if (!terms.is_bool(root_pos)) return false;

    const bool root_neg = is_neg_term(t);
    const bool want_pos = root_neg ? !expected.bool_value() : expected.bool_value();

    // Constant Boolean terms evaluate unconditionally with no frontier variables.
    const TermKind root_kind = terms.kind(root_pos);
    if (root_kind == TermKind::BOOL_CONST) {
        return want_pos;
    }

    // Fast path: root term is directly assigned on the trail.
    bool skip_root_trail = false;
    const VariableId root_var = var_db.find_var(root_pos);
    if (root_var != kNullVar && trail.has_value(root_var)) {
        if (trail.get_bool_value(root_var) == want_pos) {
            out_vars.push_back(root_var);
            return true;
        }
        if (root_kind == TermKind::BOOL_VAR) {
            return false;
        }
        skip_root_trail = true;
    } else if (root_kind == TermKind::BOOL_VAR) {
        return false;
    }

    if (root_kind == TermKind::POLY_EQ0 || root_kind == TermKind::POLY_GE0 ||
        root_kind == TermKind::ROOT_ATOM || root_kind == TermKind::TERM_EQ) {
        const Evaluator* ev = ctx_->evaluator();
        return ev != nullptr && ev->evaluates(root_pos, McsatValue::from_bool(want_pos), out_vars);
    }

    if (root_kind != TermKind::OR && root_kind != TermKind::XOR &&
        root_kind != TermKind::BOOL_EQ && root_kind != TermKind::BOOL_ITE) {
        return false;
    }

    enum class EvalState : uint8_t { UNKNOWN = 0, FALSE = 1, TRUE = 2 };
    struct EvalCost {
        bool has_vars = false;
        uint32_t max_level = 0;
        uint32_t max_index = 0;
        bool operator<(const EvalCost& o) const noexcept {
            if (has_vars != o.has_vars) return !has_vars;
            if (max_level != o.max_level) return max_level < o.max_level;
            return max_index < o.max_index;
        }
    };
    auto combine_cost = [](const EvalCost& a, const EvalCost& b) noexcept -> EvalCost {
        if (!a.has_vars) return b;
        if (!b.has_vars) return a;
        if (a.max_level != b.max_level) return (a.max_level > b.max_level) ? a : b;
        return (a.max_index >= b.max_index) ? a : b;
    };
    auto var_cost = [&](VariableId v) noexcept -> EvalCost {
        return EvalCost{true, trail.get_level(v), trail.get_index(v)};
    };
    auto vars_cost = [&](const std::vector<VariableId>& vs) noexcept -> EvalCost {
        EvalCost c;
        for (VariableId v : vs) {
            if (trail.has_value(v)) c = combine_cost(c, var_cost(v));
        }
        return c;
    };

    struct NodeEval {
        EvalState state = EvalState::UNKNOWN;
        VariableId direct_var = kNullVar;
        // For OR == TRUE: chosen child index.
        // For BOOL_ITE: 1 = (cond + then), 2 = (cond + else), 3 = consensus (then + else).
        uint32_t chosen_mode = 0;
        EvalCost cost;
        std::vector<VariableId> atom_vars;
    };

    std::unordered_map<TermId, NodeEval> memo;
    struct Frame {
        TermId pos;
        bool expanded;
    };
    std::vector<Frame> stk;
    stk.push_back(Frame{root_pos, false});

    auto signed_state = [](EvalState st, bool neg) noexcept -> EvalState {
        if (st == EvalState::UNKNOWN || !neg) return st;
        return (st == EvalState::TRUE) ? EvalState::FALSE : EvalState::TRUE;
    };

    // Phase 1: Iterative, memoized bottom-up evaluation over the Boolean DAG.
    while (!stk.empty()) {
        const Frame f = stk.back();
        stk.pop_back();
        const TermId pos = f.pos;
        if (memo.find(pos) != memo.end()) continue;

        const TermKind k = terms.kind(pos);
        if (!f.expanded) {
            if (k == TermKind::BOOL_CONST) {
                NodeEval ne;
                ne.state = EvalState::TRUE;
                memo.emplace(pos, std::move(ne));
                continue;
            }

            if (!(pos == root_pos && skip_root_trail)) {
                const VariableId tv = var_db.find_var(pos);
                if (tv != kNullVar && trail.has_value(tv)) {
                    NodeEval ne;
                    ne.state = trail.get_bool_value(tv) ? EvalState::TRUE : EvalState::FALSE;
                    ne.direct_var = tv;
                    ne.cost = var_cost(tv);
                    memo.emplace(pos, std::move(ne));
                    continue;
                }
            }

            if (k == TermKind::BOOL_VAR) {
                memo.emplace(pos, NodeEval{});
                continue;
            }

            if (k == TermKind::POLY_EQ0 || k == TermKind::POLY_GE0 ||
                k == TermKind::ROOT_ATOM || k == TermKind::TERM_EQ) {
                NodeEval ne;
                if (const Evaluator* ev = ctx_->evaluator()) {
                    std::vector<VariableId> av;
                    if (ev->evaluates(pos, McsatValue::from_bool(true), av)) {
                        ne.state = EvalState::TRUE;
                        ne.cost = vars_cost(av);
                        ne.atom_vars = std::move(av);
                    } else {
                        av.clear();
                        if (ev->evaluates(pos, McsatValue::from_bool(false), av)) {
                            ne.state = EvalState::FALSE;
                            ne.cost = vars_cost(av);
                            ne.atom_vars = std::move(av);
                        }
                    }
                }
                memo.emplace(pos, std::move(ne));
                continue;
            }

            if (k == TermKind::OR || k == TermKind::XOR ||
                k == TermKind::BOOL_EQ || k == TermKind::BOOL_ITE) {
                stk.push_back(Frame{pos, true});
                const auto& ch = terms.node(pos).children;
                for (size_t i = ch.size(); i-- > 0;) {
                    const TermId cp = unsigned_term(ch[i]);
                    if (memo.find(cp) == memo.end()) {
                        stk.push_back(Frame{cp, false});
                    }
                }
                continue;
            }

            memo.emplace(pos, NodeEval{});
            continue;
        }

        const auto& ch = terms.node(pos).children;
        NodeEval ne;

        if (k == TermKind::OR) {
            bool found_true = false;
            uint32_t best_idx = 0;
            EvalCost best_true_cost;
            bool all_false = true;
            EvalCost all_false_cost;

            for (size_t i = 0; i < ch.size(); ++i) {
                const TermId ci = ch[i];
                const NodeEval& cne = memo.at(unsigned_term(ci));
                const EvalState cs = signed_state(cne.state, is_neg_term(ci));
                if (cs == EvalState::TRUE) {
                    if (!found_true || cne.cost < best_true_cost) {
                        found_true = true;
                        best_idx = static_cast<uint32_t>(i);
                        best_true_cost = cne.cost;
                    }
                } else if (cs == EvalState::FALSE) {
                    if (all_false) all_false_cost = combine_cost(all_false_cost, cne.cost);
                } else {
                    all_false = false;
                }
            }

            if (found_true) {
                ne.state = EvalState::TRUE;
                ne.chosen_mode = best_idx;
                ne.cost = best_true_cost;
            } else if (all_false) {
                ne.state = EvalState::FALSE;
                ne.cost = all_false_cost;
            }
        } else if (k == TermKind::XOR) {
            bool all_known = true;
            bool parity = false;
            EvalCost total_cost;
            for (TermId ci : ch) {
                const NodeEval& cne = memo.at(unsigned_term(ci));
                const EvalState cs = signed_state(cne.state, is_neg_term(ci));
                if (cs == EvalState::UNKNOWN) {
                    all_known = false;
                    break;
                }
                if (cs == EvalState::TRUE) parity = !parity;
                total_cost = combine_cost(total_cost, cne.cost);
            }
            if (all_known) {
                ne.state = parity ? EvalState::TRUE : EvalState::FALSE;
                ne.cost = total_cost;
            }
        } else if (k == TermKind::BOOL_EQ) {
            if (ch.size() == 2) {
                const NodeEval& ne0 = memo.at(unsigned_term(ch[0]));
                const NodeEval& ne1 = memo.at(unsigned_term(ch[1]));
                const EvalState s0 = signed_state(ne0.state, is_neg_term(ch[0]));
                const EvalState s1 = signed_state(ne1.state, is_neg_term(ch[1]));
                if (s0 != EvalState::UNKNOWN && s1 != EvalState::UNKNOWN) {
                    ne.state = (s0 == s1) ? EvalState::TRUE : EvalState::FALSE;
                    ne.cost = combine_cost(ne0.cost, ne1.cost);
                }
            }
        } else if (k == TermKind::BOOL_ITE) {
            if (ch.size() == 3) {
                const NodeEval& nec = memo.at(unsigned_term(ch[0]));
                const NodeEval& net = memo.at(unsigned_term(ch[1]));
                const NodeEval& nee = memo.at(unsigned_term(ch[2]));
                const EvalState sc = signed_state(nec.state, is_neg_term(ch[0]));
                const EvalState st = signed_state(net.state, is_neg_term(ch[1]));
                const EvalState se = signed_state(nee.state, is_neg_term(ch[2]));

                bool have_cand = false;
                EvalState cand_state = EvalState::UNKNOWN;
                uint32_t cand_mode = 0;
                EvalCost cand_cost;

                if (sc == EvalState::TRUE && st != EvalState::UNKNOWN) {
                    have_cand = true;
                    cand_state = st;
                    cand_mode = 1;
                    cand_cost = combine_cost(nec.cost, net.cost);
                } else if (sc == EvalState::FALSE && se != EvalState::UNKNOWN) {
                    have_cand = true;
                    cand_state = se;
                    cand_mode = 2;
                    cand_cost = combine_cost(nec.cost, nee.cost);
                }

                // Consensus: (t == e) determines ite(c, t, e) even if c is unassigned or higher-level.
                if (st != EvalState::UNKNOWN && se != EvalState::UNKNOWN && st == se) {
                    const EvalCost cons_cost = combine_cost(net.cost, nee.cost);
                    if (!have_cand || cons_cost < cand_cost) {
                        have_cand = true;
                        cand_state = st;
                        cand_mode = 3;
                        cand_cost = cons_cost;
                    }
                }

                if (have_cand) {
                    ne.state = cand_state;
                    ne.chosen_mode = cand_mode;
                    ne.cost = cand_cost;
                }
            }
        }

        memo.emplace(pos, std::move(ne));
    }

    const EvalState want_state = want_pos ? EvalState::TRUE : EvalState::FALSE;
    auto rit = memo.find(root_pos);
    if (rit == memo.end() || rit->second.state != want_state) {
        return false;
    }

    // Phase 2: Iteratively collect frontier variables along the chosen witness subgraph.
    std::vector<TermId> work{root_pos};
    std::unordered_set<TermId> visited_nodes;
    std::unordered_set<VariableId> emitted_vars;

    auto emit_var = [&](VariableId v) {
        if (emitted_vars.insert(v).second) {
            out_vars.push_back(v);
        }
    };

    while (!work.empty()) {
        const TermId pos = work.back();
        work.pop_back();
        if (!visited_nodes.insert(pos).second) continue;

        const NodeEval& ne = memo.at(pos);
        if (ne.direct_var != kNullVar) {
            emit_var(ne.direct_var);
            continue;
        }
        if (!ne.atom_vars.empty()) {
            for (VariableId v : ne.atom_vars) emit_var(v);
            continue;
        }

        const TermKind k = terms.kind(pos);
        if (k == TermKind::BOOL_CONST) {
            continue;
        }
        const auto& ch = terms.node(pos).children;
        if (k == TermKind::OR) {
            if (ne.state == EvalState::TRUE) {
                work.push_back(unsigned_term(ch[ne.chosen_mode]));
            } else {
                for (TermId ci : ch) work.push_back(unsigned_term(ci));
            }
        } else if (k == TermKind::XOR || k == TermKind::BOOL_EQ) {
            for (TermId ci : ch) work.push_back(unsigned_term(ci));
        } else if (k == TermKind::BOOL_ITE) {
            if (ne.chosen_mode == 1) {
                work.push_back(unsigned_term(ch[0]));
                work.push_back(unsigned_term(ch[1]));
            } else if (ne.chosen_mode == 2) {
                work.push_back(unsigned_term(ch[0]));
                work.push_back(unsigned_term(ch[2]));
            } else if (ne.chosen_mode == 3) {
                work.push_back(unsigned_term(ch[1]));
                work.push_back(unsigned_term(ch[2]));
            }
        }
    }

    return true;
}

void BoolPlugin::push() {
    scopes_.push_back(ScopeEntry{trail_i_, static_cast<uint32_t>(propagated_.size())});
}

void BoolPlugin::pop() {
    assert(!scopes_.empty());
    const ScopeEntry s = scopes_.back();
    scopes_.pop_back();
    trail_i_ = s.trail_i;
    while (propagated_.size() > s.propagated_size) {
        const VariableId v = propagated_.back();
        propagated_.pop_back();
        reason_[static_cast<size_t>(v)] = kNullClause;
    }
    conflict_clause_ = kNullClause;
    if (!clauses_to_repropagate_.empty()) {
        need_repropagate_ = true;
    }
}

void BoolPlugin::on_user_pop(uint32_t new_base_level) {
    bool any_deleted = false;
    size_t keep = 0;
    for (size_t i = 0; i < lemmas_.size(); ++i) {
        ClauseRef cref = lemmas_[i];
        Clause& c = clauses_[cref];
        if (c.deleted || c.base_level > new_base_level) {
            c.deleted = true;
            any_deleted = true;
        } else {
            lemmas_[keep++] = cref;
        }
    }
    lemmas_.resize(keep);

    keep = 0;
    for (size_t i = 0; i < clauses_to_repropagate_.size(); ++i) {
        ClauseRef cref = clauses_to_repropagate_[i];
        Clause& c = clauses_[cref];
        if (!c.deleted && c.base_level <= new_base_level) {
            clauses_to_repropagate_[keep++] = cref;
        }
    }
    clauses_to_repropagate_.resize(keep);

    keep = 0;
    for (size_t i = 0; i < clauses_to_add_.size(); ++i) {
        ClauseRef cref = clauses_to_add_[i];
        if (!clauses_[cref].deleted && clauses_[cref].base_level <= new_base_level) {
            clauses_to_add_[keep++] = cref;
        }
    }
    clauses_to_add_.resize(keep);

    if (any_deleted) {
        scrub_deleted_watches();
    }
}

void BoolPlugin::bump_clause(Clause& c) {
    c.score += clause_score_inc_;
    c.used = (c.lits.size() <= 2) ? 2u : 1u;
    if (c.score > kClauseScoreLimit) {
        rescale_clause_scores();
    }
}

void BoolPlugin::decay_clause_scores() {
    clause_score_inc_ /= kClauseScoreDecay;
    if (clause_score_inc_ > kClauseScoreLimit) {
        rescale_clause_scores();
    }
}

void BoolPlugin::rescale_clause_scores() {
    for (ClauseRef cref : lemmas_) {
        if (!clauses_[cref].deleted) {
            clauses_[cref].score /= kClauseScoreLimit;
        }
    }
    clause_score_inc_ /= kClauseScoreLimit;
}

void BoolPlugin::scrub_deleted_watches() {
    for (auto& wlist : watches_) {
        size_t out = 0;
        for (size_t i = 0; i < wlist.size(); ++i) {
            if (!clauses_[wlist[i].cref].deleted) {
                wlist[out++] = wlist[i];
            }
        }
        wlist.resize(out);
    }
}

void BoolPlugin::reduce_db() {
    if (lemmas_.size() < 64) {
        reduce_requested_ = false;
        return;
    }

    // Protect all clauses currently used as propagation reasons on trail.
    std::unordered_set<ClauseRef> protected_refs;
    for (VariableId v : propagated_) {
        ClauseRef r = reason_[static_cast<size_t>(v)];
        if (r != kNullClause) protected_refs.insert(r);
    }

    std::sort(lemmas_.begin(), lemmas_.end(), [&](ClauseRef a, ClauseRef b) {
        return clauses_[a].score > clauses_[b].score;
    });

    const size_t half = lemmas_.size() / 2;
    size_t keep = 0;
    bool any_deleted = false;

    for (size_t i = 0; i < lemmas_.size(); ++i) {
        ClauseRef cref = lemmas_[i];
        Clause& c = clauses_[cref];
        if (c.deleted) continue;

        bool keep_it = (i < half) || (c.lits.size() <= 2) ||
                       (protected_refs.count(cref) > 0);
        if (c.used > 0) {
            keep_it = true;
            if (reduce_requested_) --c.used;
        }

        if (keep_it) {
            lemmas_[keep++] = cref;
        } else {
            c.deleted = true;
            any_deleted = true;
        }
    }
    lemmas_.resize(keep);
    reduce_requested_ = false;

    if (any_deleted) {
        scrub_deleted_watches();
    }
}

void BoolPlugin::gc_mark(GcInfo& gc) {
    for (const Clause& c : clauses_) {
        if (c.deleted) continue;
        for (BoolLit l : c.lits) {
            gc.mark(lit_var(l));
        }
    }
    for (ClauseRef cref : clauses_to_add_) {
        if (cref < clauses_.size() && !clauses_[cref].deleted) {
            for (BoolLit l : clauses_[cref].lits) {
                gc.mark(lit_var(l));
            }
        }
    }
}

void BoolPlugin::gc_sweep(const GcInfo& gc) {
    const VariableDB& vdb = ctx_->var_db();
    for (uint32_t vi = 0; vi < gc.num_vars(); ++vi) {
        const VariableId v = static_cast<VariableId>(vi);
        if (gc.is_marked(v)) continue;
        const size_t w0 = static_cast<size_t>(mk_lit(v, false));
        const size_t w1 = static_cast<size_t>(mk_lit(v, true));
        if (w0 < watches_.size()) watches_[w0].clear();
        if (w1 < watches_.size()) watches_[w1].clear();
        if (vi < reason_.size()) reason_[vi] = kNullClause;
        if (vdb.is_alive(v)) {
            const TermId pos_t = vdb.get_term(v);
            if (pos_t != kNullTerm) {
                const size_t tidx = term_index(pos_t);
                if (tidx < cnf_converted_.size()) {
                    cnf_converted_[tidx] = 0;
                }
            }
        }
    }
    size_t keep = 0;
    for (ClauseRef cref : clauses_to_repropagate_) {
        if (cref < clauses_.size() && !clauses_[cref].deleted) {
            clauses_to_repropagate_[keep++] = cref;
        }
    }
    clauses_to_repropagate_.resize(keep);
}

void BoolPlugin::event_notify(PluginEvent ev) {
    switch (ev) {
        case PluginEvent::SOLVER_START:
            reduce_threshold_ = conflicts_ + 300;
            break;
        case PluginEvent::SOLVER_RESTART:
            break;
        case PluginEvent::SOLVER_CONFLICT:
            ++conflicts_;
            decay_clause_scores();
            if (conflicts_ >= reduce_threshold_) {
                ctx_->request_gc();
                reduce_requested_ = true;
                reduce_threshold_ = conflicts_ +
                    static_cast<uint64_t>(25.0 * std::sqrt(static_cast<double>(conflicts_)));
            }
            break;
        case PluginEvent::SOLVER_POP:
            break;
    }
}

} // namespace helix::mcsat
