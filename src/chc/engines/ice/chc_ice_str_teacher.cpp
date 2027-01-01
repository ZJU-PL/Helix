#include "chc/engines/ice/chc_ice_str_teacher.hpp"

#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <unordered_map>
#include <unordered_set>

namespace helix::chc {

namespace {

using namespace helix::strings;

// Recursively expand TermKind::Let bindings so HornStr's (let ((r ...)) (str.in_re x r))
// compiles cleanly into SymbolicDerive and structural matchers.
Term* expand_lets(Theory& th, Term* root,
                  std::unordered_map<TermVariable*, Term*>& env) {
    if (!root) return nullptr;
    root = strip_annotations(root);
    if (!root) return nullptr;

    switch (root->kind()) {
        case TermKind::Constant:
            return root;
        case TermKind::Variable: {
            auto* tv = root->as_var();
            if (auto it = env.find(tv); it != env.end()) return it->second;
            return root;
        }
        case TermKind::Let: {
            auto* lt = root->as_let();
            auto vars = lt->variables();
            auto vals = lt->values();
            std::vector<std::pair<TermVariable*, Term*>> prev;
            prev.reserve(vars.size());
            std::vector<Term*> eval_vals;
            eval_vals.reserve(vals.size());
            for (Term* v : vals) {
                eval_vals.push_back(expand_lets(th, v, env));
            }
            for (size_t i = 0; i < vars.size() && i < eval_vals.size(); ++i) {
                auto it = env.find(vars[i]);
                prev.emplace_back(vars[i], it != env.end() ? it->second : nullptr);
                env[vars[i]] = eval_vals[i];
            }
            Term* res = expand_lets(th, lt->subterm(), env);
            for (const auto& [v, old_t] : prev) {
                if (old_t) env[v] = old_t;
                else env.erase(v);
            }
            return res;
        }
        case TermKind::Application: {
            auto* app = root->as_app();
            auto ps = app->parameters();
            std::vector<Term*> nps;
            nps.reserve(ps.size());
            bool changed = false;
            for (Term* p : ps) {
                Term* np = expand_lets(th, p, env);
                if (np != p) changed = true;
                nps.push_back(np);
            }
            return changed ? th.term(app->function(), nps) : root;
        }
        default:
            return root;
    }
}

Term* expand_lets(Theory& th, Term* root) {
    std::unordered_map<TermVariable*, Term*> env;
    return expand_lets(th, root, env);
}

bool extract_str_const(Term* t, UString& out) {
    t = strip_annotations(t);
    if (!t || !t->is_constant() || !t->as_const()->is_string()) return false;
    out = from_utf8(t->as_const()->raw_string());
    return true;
}

// Compile a single boolean formula over `target_var` into a ReId (kInvalidRe if unsupported).
ReId compile_single_var_formula(SymbolicDerive& derive, Term* f, TermVariable* target_var) {
    f = strip_annotations(f);
    if (!f) return kInvalidRe;
    if (f->is_constant()) {
        return kInvalidRe;
    }
    if (!f->is_application()) return kInvalidRe;
    auto* app = f->as_app();
    FunctionSymbol* fn = app->function();
    std::string_view name = fn->name();
    auto ps = app->parameters();

    if (name == "true" && ps.empty()) return kReAll;
    if (name == "false" && ps.empty()) return kReNone;

    if (name == smtlib::NOT && ps.size() == 1) {
        ReId inner = compile_single_var_formula(derive, ps[0], target_var);
        if (inner == kInvalidRe) return kInvalidRe;
        return derive.mk_comp(inner);
    }
    if (name == smtlib::AND) {
        std::vector<ReId> parts;
        parts.reserve(ps.size());
        for (Term* p : ps) {
            ReId r = compile_single_var_formula(derive, p, target_var);
            if (r == kInvalidRe) return kInvalidRe;
            parts.push_back(r);
        }
        return derive.mk_inter(parts);
    }
    if (name == smtlib::OR) {
        std::vector<ReId> parts;
        parts.reserve(ps.size());
        for (Term* p : ps) {
            ReId r = compile_single_var_formula(derive, p, target_var);
            if (r == kInvalidRe) return kInvalidRe;
            parts.push_back(r);
        }
        return derive.mk_union(parts);
    }
    if ((name == smtlib::STR_IN_RE || name == smtlib::STR_IN_RE_LEGACY) && ps.size() == 2) {
        if (strip_annotations(ps[0]) != target_var) return kInvalidRe;
        return derive.compile(ps[1]);
    }
    if (name == smtlib::EQUALS && ps.size() == 2) {
        UString c;
        if (strip_annotations(ps[0]) == target_var && extract_str_const(ps[1], c)) {
            return derive.mk_string(c);
        }
        if (strip_annotations(ps[1]) == target_var && extract_str_const(ps[0], c)) {
            return derive.mk_string(c);
        }
        return kInvalidRe;
    }
    if (name == smtlib::DISTINCT && ps.size() == 2) {
        UString c;
        if (strip_annotations(ps[0]) == target_var && extract_str_const(ps[1], c)) {
            return derive.mk_comp(derive.mk_string(c));
        }
        if (strip_annotations(ps[1]) == target_var && extract_str_const(ps[0], c)) {
            return derive.mk_comp(derive.mk_string(c));
        }
        return kInvalidRe;
    }
    if (name == smtlib::STR_PREFIXOF && ps.size() == 2) {
        UString c;
        if (strip_annotations(ps[1]) == target_var && extract_str_const(ps[0], c)) {
            return derive.mk_concat(derive.mk_string(c), kReAll);
        }
        return kInvalidRe;
    }
    if (name == smtlib::STR_SUFFIXOF && ps.size() == 2) {
        UString c;
        if (strip_annotations(ps[1]) == target_var && extract_str_const(ps[0], c)) {
            return derive.mk_concat(kReAll, derive.mk_string(c));
        }
        return kInvalidRe;
    }
    if (name == smtlib::STR_CONTAINS && ps.size() == 2) {
        UString c;
        if (strip_annotations(ps[0]) == target_var && extract_str_const(ps[1], c)) {
            if (c.empty()) return kReAll;
            return derive.mk_concat(derive.mk_concat(kReAll, derive.mk_string(c)), kReAll);
        }
        return kInvalidRe;
    }
    return kInvalidRe;
}

// Flatten a String expression into a sequence of (optional variable, or constant UString).
struct FlatAtom {
    TermVariable* var = nullptr; // non-null iff variable
    UString lit;                 // valid iff var == nullptr
};

bool flatten_str_concat(Term* t, std::vector<FlatAtom>& out) {
    t = strip_annotations(t);
    if (!t) return false;
    if (t->is_variable() && t->sort()->real_sort()->is_string_sort()) {
        out.push_back(FlatAtom{t->as_var(), {}});
        return true;
    }
    UString c;
    if (extract_str_const(t, c)) {
        if (!c.empty()) out.push_back(FlatAtom{nullptr, std::move(c)});
        return true;
    }
    if (t->is_application() && t->as_app()->function()->name() == smtlib::STR_CONCAT) {
        for (Term* p : t->as_app()->parameters()) {
            if (!flatten_str_concat(p, out)) return false;
        }
        return true;
    }
    return false;
}

// Coalesce adjacent constant atoms into single UString literals.
std::vector<FlatAtom> coalesce_flat(const std::vector<FlatAtom>& raw) {
    std::vector<FlatAtom> res;
    for (const auto& a : raw) {
        if (!a.var) {
            if (a.lit.empty()) continue;
            if (!res.empty() && !res.back().var) {
                res.back().lit.append(a.lit);
            } else {
                res.push_back(a);
            }
        } else {
            res.push_back(a);
        }
    }
    return res;
}

// Check if `flat` represents a single ground regex when variables have known ReIds.
ReId compile_flat_regex(SymbolicDerive& derive,
                        const std::vector<FlatAtom>& flat,
                        const std::unordered_map<TermVariable*, ReId>& var_res) {
    std::vector<ReId> parts;
    parts.reserve(flat.size());
    for (const auto& a : flat) {
        if (!a.var) {
            parts.push_back(derive.mk_string(a.lit));
        } else {
            auto it = var_res.find(a.var);
            if (it == var_res.end()) return kInvalidRe;
            parts.push_back(it->second);
        }
    }
    if (parts.empty()) return kReEps;
    return derive.mk_concat(parts);
}

bool extract_single_char_class(SymbolicDerive& derive, ReId r, CharSet& out_cs) {
    out_cs = CharSet::empty_set();
    if (r == kInvalidRe || r == kReNone || derive.is_nullable(r)) return false;
    const ReNode& nd = derive.node(r);
    if (nd.kind == ReKind::CharClass) {
        out_cs = nd.chars;
        return !out_cs.empty();
    }
    auto trans = derive.transitions_shared(r);
    if (!trans) return false;
    CharSet acc;
    for (const auto& tr : *trans) {
        if (tr.target == kReNone) continue;
        if (tr.target != kReEps) return false;
        acc = acc.unite(tr.chars);
    }
    if (acc.empty()) return false;
    out_cs = std::move(acc);
    return true;
}

// Try to compile a replace* application `rhs` whose first arg is `expected_src` into a KmpSft.
std::optional<KmpSft> try_compile_sft(SymbolicDerive& derive, Term* rhs, TermVariable* expected_src) {
    rhs = strip_annotations(rhs);
    if (!rhs || !rhs->is_application()) return std::nullopt;
    auto* app = rhs->as_app();
    std::string_view op = app->function()->name();
    auto ps = app->parameters();
    if (ps.size() != 3) return std::nullopt;
    if (strip_annotations(ps[0]) != expected_src) return std::nullopt;

    const bool is_rpa = (op == smtlib::STR_REPLACE_ALL);
    const bool is_rp = (op == smtlib::STR_REPLACE);
    const bool is_rprea = (op == smtlib::STR_REPLACE_RE_ALL);
    const bool is_rpre = (op == smtlib::STR_REPLACE_RE);
    if (!is_rpa && !is_rp && !is_rprea && !is_rpre) return std::nullopt;

    UString to_u;
    if (!extract_str_const(ps[2], to_u) || to_u.size() > 64) return std::nullopt;

    if (is_rpa || is_rp) {
        UString from_u;
        if (!extract_str_const(ps[1], from_u) || from_u.empty() || from_u.size() > 64) {
            return std::nullopt;
        }
        return KmpSft(from_u, to_u, is_rpa);
    }

    ReId raw_r = derive.compile(ps[1]);
    if (raw_r == kInvalidRe) return std::nullopt;
    if (is_rpre && derive.is_nullable(raw_r)) {
        return std::nullopt; // PrependConst handled as rewrite rule
    }
    ReId eff_r = is_rprea ? derive.mk_diff(raw_r, kReEps) : raw_r;
    if (eff_r == kReNone) return KmpSft(CharSet::empty_set(), to_u, is_rprea);
    if (auto empty = derive.is_empty(eff_r, 256); empty.has_value() && *empty) {
        return KmpSft(CharSet::empty_set(), to_u, is_rprea);
    }
    if (auto sing = derive.as_singleton_string(eff_r);
        sing.has_value() && !sing->empty() && sing->size() <= 64) {
        return KmpSft(*sing, to_u, is_rprea);
    }
    CharSet cs;
    if (!extract_single_char_class(derive, eff_r, cs)) return std::nullopt;
    return KmpSft(cs, to_u, is_rprea);
}

// Match a flat sequence as `pre ++ v1 ++ mid ++ v2 ++ suf` (up to swap).
bool match_two_var_concat(const std::vector<FlatAtom>& flat,
                          TermVariable* v1, TermVariable* v2,
                          UString& pre, UString& mid, UString& suf, bool& swapped) {
    size_t pos1 = SIZE_MAX, pos2 = SIZE_MAX;
    for (size_t i = 0; i < flat.size(); ++i) {
        if (flat[i].var == v1) {
            if (pos1 != SIZE_MAX) return false;
            pos1 = i;
        } else if (flat[i].var == v2) {
            if (pos2 != SIZE_MAX) return false;
            pos2 = i;
        } else if (flat[i].var != nullptr) {
            return false; // extra variable
        }
    }
    if (pos1 == SIZE_MAX || pos2 == SIZE_MAX) return false;
    swapped = (pos2 < pos1);
    const size_t lo = std::min(pos1, pos2);
    const size_t hi = std::max(pos1, pos2);
    pre = UString{};
    mid = UString{};
    suf = UString{};
    for (size_t i = 0; i < lo; ++i) pre.append(flat[i].lit);
    for (size_t i = lo + 1; i < hi; ++i) mid.append(flat[i].lit);
    for (size_t i = hi + 1; i < flat.size(); ++i) suf.append(flat[i].lit);
    return true;
}

// Try to build a RewriteStepData from flattened LHS (`x`) and RHS (`y`).
// Requires every variable appearing on BOTH sides to appear linearly once on each side
// in the exact same relative order. Variables on only one side are also allowed!
bool build_rewrite_spec(const std::vector<FlatAtom>& lhs_raw,
                        const std::vector<FlatAtom>& rhs_raw,
                        const std::unordered_map<TermVariable*, ReId>& var_res,
                        std::vector<RewriteSegSpec>& out_segs,
                        std::vector<UString>& out_lhs_lits,
                        std::vector<UString>& out_rhs_lits) {
    const auto lhs = coalesce_flat(lhs_raw);
    const auto rhs = coalesce_flat(rhs_raw);

    std::unordered_map<TermVariable*, uint32_t> lcount, rcount;
    std::vector<TermVariable*> lvars, rvars;
    for (const auto& a : lhs) {
        if (a.var) {
            if (++lcount[a.var] > 1) return false;
            lvars.push_back(a.var);
        }
    }
    for (const auto& a : rhs) {
        if (a.var) {
            if (++rcount[a.var] > 1) return false;
            rvars.push_back(a.var);
        }
    }

    // Collect shared variables in order and ensure identical relative order on LHS and RHS.
    std::vector<TermVariable*> shared_l, shared_r;
    for (TermVariable* v : lvars) if (rcount.count(v)) shared_l.push_back(v);
    for (TermVariable* v : rvars) if (lcount.count(v)) shared_r.push_back(v);
    if (shared_l != shared_r) return false;

    auto get_re = [&](TermVariable* v) -> ReId {
        auto it = var_res.find(v);
        return (it != var_res.end()) ? it->second : kReAll;
    };

    out_segs.clear();
    out_lhs_lits.clear();
    out_rhs_lits.clear();

    // Synchronize cursor across LHS and RHS around each shared variable.
    size_t li = 0, ri = 0;
    auto push_between = [&](TermVariable* stop_shared) {
        UString l_lit, r_lit;
        // Consume LHS-only segments and literals up to `stop_shared`.
        while (li < lhs.size() && (!stop_shared || lhs[li].var != stop_shared)) {
            if (!lhs[li].var) {
                l_lit.append(lhs[li].lit);
            } else {
                // LHS-only variable: flush current literal then add (on_lhs=true, on_rhs=false).
                out_lhs_lits.push_back(std::move(l_lit));
                out_rhs_lits.push_back(UString{});
                l_lit = UString{};
                out_segs.push_back(RewriteSegSpec{get_re(lhs[li].var), true, false});
            }
            ++li;
        }
        // Consume RHS-only segments and literals up to `stop_shared`.
        while (ri < rhs.size() && (!stop_shared || rhs[ri].var != stop_shared)) {
            if (!rhs[ri].var) {
                r_lit.append(rhs[ri].lit);
            } else {
                out_lhs_lits.push_back(UString{});
                out_rhs_lits.push_back(std::move(r_lit));
                r_lit = UString{};
                out_segs.push_back(RewriteSegSpec{get_re(rhs[ri].var), false, true});
            }
            ++ri;
        }
        if (stop_shared) {
            out_lhs_lits.push_back(std::move(l_lit));
            out_rhs_lits.push_back(std::move(r_lit));
            out_segs.push_back(RewriteSegSpec{get_re(stop_shared), true, true});
            ++li;
            ++ri;
        } else if (!l_lit.empty() || !r_lit.empty() || out_segs.empty()) {
            out_lhs_lits.push_back(std::move(l_lit));
            out_rhs_lits.push_back(std::move(r_lit));
            out_segs.push_back(RewriteSegSpec{kReEps, false, false});
        }
    };

    // Seed with dummy leading empty segment so every call to push_between appends (lit, seg).
    out_segs.push_back(RewriteSegSpec{kReEps, false, false});
    for (TermVariable* sv : shared_l) {
        push_between(sv);
    }
    push_between(nullptr);

    // Sanity check invariant: lhs_lits.size() + 1 == segs.size() == rhs_lits.size() + 1.
    return out_segs.size() >= 1 &&
           out_lhs_lits.size() + 1 == out_segs.size() &&
           out_rhs_lits.size() + 1 == out_segs.size();
}

} // namespace

// =========================================================================
// ChcStrExactTeacher
// =========================================================================

ChcStrExactTeacher::ChcStrExactTeacher(const ChcProblem& prob, uint32_t max_product_states)
    : prob_(prob),
      th_(*prob.th),
      default_max_product_states_(max_product_states) {
    compiled_.reserve(prob.clauses.size());
    for (const HornClause& c : prob.clauses) {
        CompiledClause cc = compile_clause(c);
        if (cc.kind != ClauseKind::FallbackSmt) ++num_exact_;
        compiled_.push_back(std::move(cc));
    }
}

bool ChcStrExactTeacher::is_unary_string_rel(uint32_t rel_id) const noexcept {
    if (rel_id >= prob_.rels.size()) return false;
    const auto& sorts = prob_.rels[rel_id].arg_sorts;
    return sorts.size() == 1 && sorts[0] && sorts[0]->real_sort()->is_string_sort();
}

ReId ChcStrExactTeacher::compile_regex_term(Term* re_term) {
    if (!re_term) return kInvalidRe;
    Term* expanded = expand_lets(th_, re_term);
    return derive_.compile(expanded);
}

ReId ChcStrExactTeacher::compile_rel_invariant(uint32_t rel_id, Term* body) {
    if (!is_unary_string_rel(rel_id) || !body) return kInvalidRe;
    Term* exp = expand_lets(th_, body);
    if (exp == th_.true_term()) return kReAll;
    if (exp == th_.false_term()) return kReNone;
    return compile_single_var_formula(derive_, exp, prob_.rels[rel_id].canonical_params[0]);
}

ChcStrExactTeacher::CompiledClause ChcStrExactTeacher::compile_clause(const HornClause& c) {
    Term* constr = c.constraint ? expand_lets(th_, c.constraint) : th_.true_term();
    return compile_clause_with_constraint(c, constr, 0u);
}

ChcStrExactTeacher::CompiledClause ChcStrExactTeacher::compile_clause_with_constraint(
    const HornClause& c, Term* constr, uint32_t split_depth) {
    CompiledClause cc;
    if (!prob_.has_strings()) return cc;

    // Require all relations in head and body to be unary String.
    if (c.head.has_value() && !is_unary_string_rel(c.head->rel_id)) return cc;
    for (const RelApp& b : c.body) {
        if (!is_unary_string_rel(b.rel_id)) return cc;
    }

    if (constr == th_.false_term()) {
        // Vacuously satisfied — represent as ExactFact with empty language / ExactQuery with empty.
        if (c.is_fact()) {
            cc.kind = ClauseKind::ExactFact;
            cc.fact_re = kReNone;
        } else if (c.is_query()) {
            cc.kind = ClauseKind::ExactQuery;
            cc.query_shared_var = true;
            cc.query_re = kReNone;
        } else if (c.body.size() >= 1 && c.head.has_value()) {
            cc.kind = ClauseKind::ExactSameVarImplication;
            cc.same_var_guard = kReNone;
        }
        return cc;
    }

    // Collect top-level conjuncts and classify into per-var regex guards vs equalities.
    std::vector<Term*> conjs;
    if (constr && constr != th_.true_term()) {
        flatten_conjunction(constr, conjs);
    }

    std::unordered_map<TermVariable*, ReId> var_res;
    auto add_var_re = [&](TermVariable* v, ReId r) {
        auto it = var_res.find(v);
        var_res[v] = (it == var_res.end()) ? r : derive_.mk_inter(it->second, r);
    };

    // Uninterpreted/structured equalities (= lhs rhs)
    std::vector<std::pair<Term*, Term*>> eqs;
    std::vector<Term*> unknown_conjs;
    for (Term* cj : conjs) {
        cj = strip_annotations(cj);
        if (!cj || cj == th_.true_term()) continue;
        if (cj == th_.false_term()) {
            if (c.is_fact()) { cc.kind = ClauseKind::ExactFact; cc.fact_re = kReNone; return cc; }
            if (c.is_query()) { cc.kind = ClauseKind::ExactQuery; cc.query_shared_var = true; cc.query_re = kReNone; return cc; }
            cc.kind = ClauseKind::ExactSameVarImplication; cc.same_var_guard = kReNone; return cc;
        }

        // Single-variable regex/string formula?
        auto fvs = cj->free_vars();
        if (fvs.empty() && cj->is_application()) {
            auto* app = cj->as_app();
            std::string_view an = app->function()->name();
            if ((an == smtlib::STR_IN_RE || an == smtlib::STR_IN_RE_LEGACY) && app->num_params() == 2) {
                UString lit;
                ReId re = derive_.compile(app->param(1));
                if (extract_str_const(app->param(0), lit) && re != kInvalidRe) {
                    if (derive_.matches(lit, re)) continue;
                    if (c.is_fact()) { cc.kind = ClauseKind::ExactFact; cc.fact_re = kReNone; return cc; }
                    if (c.is_query()) { cc.kind = ClauseKind::ExactQuery; cc.query_shared_var = true; cc.query_re = kReNone; return cc; }
                    cc.kind = ClauseKind::ExactSameVarImplication; cc.same_var_guard = kReNone; return cc;
                }
            }
        }
        if (fvs.size() == 1 && fvs[0]->sort()->real_sort()->is_string_sort()) {
            ReId r = compile_single_var_formula(derive_, cj, fvs[0]);
            if (r != kInvalidRe) {
                add_var_re(fvs[0], r);
                continue;
            }
        }
        if (cj->is_application() && cj->as_app()->function()->name() == smtlib::EQUALS &&
            cj->as_app()->num_params() == 2) {
            Term* l = strip_annotations(cj->as_app()->param(0));
            Term* r = strip_annotations(cj->as_app()->param(1));
            if (l->sort()->real_sort()->is_string_sort()) {
                eqs.emplace_back(l, r);
                continue;
            }
        }
        unknown_conjs.push_back(cj);
    }
    if (!unknown_conjs.empty()) {
        // Sound disjunctive splitting: a premise containing (or d1 ... dk) holds iff
        // every sub-clause obtained by replacing that conjunct with d_i holds.
        if (split_depth < 2u) {
            for (size_t i = 0; i < conjs.size(); ++i) {
                Term* cj = strip_annotations(conjs[i]);
                if (!cj || !cj->is_application() ||
                    cj->as_app()->function()->name() != smtlib::OR) {
                    continue;
                }
                std::vector<Term*> disjs;
                flatten_disjunction(cj, disjs);
                if (disjs.size() < 2u || disjs.size() > 6u) continue;
                bool is_unknown = false;
                for (Term* u : unknown_conjs) {
                    if (strip_annotations(u) == cj) { is_unknown = true; break; }
                }
                if (!is_unknown) continue;

                std::vector<CompiledClause> subs;
                subs.reserve(disjs.size());
                bool all_ok = true;
                for (Term* dj : disjs) {
                    std::vector<Term*> sub_conjs = conjs;
                    sub_conjs[i] = dj;
                    Term* sub_constr = mk_conj(th_, sub_conjs);
                    CompiledClause sc = compile_clause_with_constraint(c, sub_constr, split_depth + 1u);
                    if (sc.kind == ClauseKind::FallbackSmt) { all_ok = false; break; }
                    subs.push_back(std::move(sc));
                }
                if (all_ok && !subs.empty()) {
                    cc.kind = ClauseKind::ExactDisjunction;
                    cc.sub_clauses = std::move(subs);
                    return cc;
                }
            }
        }
        return cc;
    }

    // Helper: check if all vars referenced in `var_res` are either consumed or non-empty.
    auto get_var_re = [&](TermVariable* v) -> ReId {
        auto it = var_res.find(v);
        return (it != var_res.end()) ? it->second : kReAll;
    };

    // Build simple variable-alias map from `(= v1 v2)` equalities.
    std::unordered_map<TermVariable*, TermVariable*> alias;
    std::function<TermVariable*(TermVariable*)> find_alias = [&](TermVariable* v) -> TermVariable* {
        auto it = alias.find(v);
        if (it == alias.end() || it->second == v) return v;
        return it->second = find_alias(it->second);
    };

    // -----------------------------------------------------------------
    // Case 1: ExactFact (body empty, head = R(h_arg))
    // -----------------------------------------------------------------
    if (c.is_fact()) {
        Term* h_arg = strip_annotations(c.head->args[0]);
        std::vector<FlatAtom> h_flat;
        if (!flatten_str_concat(h_arg, h_flat)) return cc;

        // Allow optional `(= h_var <flat>)` equalities defining free vars in h_arg.
        std::unordered_map<TermVariable*, std::vector<FlatAtom>> def_map;
        for (const auto& [l, r] : eqs) {
            std::vector<FlatAtom> lf, rf;
            if (l->is_variable() && flatten_str_concat(r, rf)) {
                def_map[l->as_var()] = std::move(rf);
            } else if (r->is_variable() && flatten_str_concat(l, lf)) {
                def_map[r->as_var()] = std::move(lf);
            } else {
                return cc;
            }
        }
        // Simple 1-pass expansion of def_map into h_flat.
        std::vector<FlatAtom> expanded;
        for (const auto& a : h_flat) {
            if (a.var) {
                if (auto dit = def_map.find(a.var); dit != def_map.end()) {
                    for (const auto& d : dit->second) expanded.push_back(d);
                    continue;
                }
            }
            expanded.push_back(a);
        }
        // Check that all variables in expanded are unconstrained or have var_res (unconstrained = kReAll).
        std::unordered_map<TermVariable*, ReId> eff_res;
        std::unordered_set<TermVariable*> used_vars;
        TermVariable* dup_fact_var = nullptr;
        for (const auto& a : expanded) {
            if (a.var) {
                if (!used_vars.insert(a.var).second) {
                    if (!dup_fact_var) dup_fact_var = a.var;
                }
                eff_res[a.var] = get_var_re(a.var);
            }
        }
        if (dup_fact_var) {
            if (split_depth < 2u) {
                if (auto fset = derive_.as_finite_strings(get_var_re(dup_fact_var), 8u);
                    fset.has_value() && !fset->empty()) {
                    std::vector<CompiledClause> subs;
                    subs.reserve(fset->size());
                    bool all_ok = true;
                    for (const UString& sv : *fset) {
                        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> repl;
                        repl.emplace(dup_fact_var, th_.string_lit(to_utf8(sv)));
                        Term* sub_constr = substitute_terms_map(th_, constr, repl);
                        CompiledClause sc = compile_clause_with_constraint(
                            c, sub_constr, split_depth + 1u);
                        if (sc.kind == ClauseKind::FallbackSmt) { all_ok = false; break; }
                        subs.push_back(std::move(sc));
                    }
                    if (all_ok && !subs.empty()) {
                        cc.kind = ClauseKind::ExactDisjunction;
                        cc.sub_clauses = std::move(subs);
                        return cc;
                    }
                }
            }
            return cc;
        }
        // Ensure any variable in var_res with an empty constraint also blocks the fact.
        for (const auto& [v, r] : var_res) {
            if (!used_vars.count(v)) {
                if (auto em = derive_.is_empty(r, 256); em.has_value() && *em) {
                    cc.kind = ClauseKind::ExactFact;
                    cc.fact_re = kReNone;
                    return cc;
                }
                return cc;
            }
        }
        ReId fre = compile_flat_regex(derive_, expanded, eff_res);
        if (fre == kInvalidRe) return cc;
        cc.kind = ClauseKind::ExactFact;
        cc.fact_re = fre;
        return cc;
    }

    // -----------------------------------------------------------------
    // Case 2: ExactQuery (head nullopt)
    // -----------------------------------------------------------------
    if (c.is_query()) {
        // Check if all body apps share the exact same variable `x` (handles unary & HornStr one_token_pass!).
        Term* b0 = strip_annotations(c.body[0].args[0]);
        bool all_same_var = b0 && b0->is_variable();
        if (all_same_var) {
            for (size_t i = 1; i < c.body.size(); ++i) {
                if (strip_annotations(c.body[i].args[0]) != b0) {
                    all_same_var = false;
                    break;
                }
            }
        }
        if (all_same_var && eqs.empty()) {
            TermVariable* bv = b0->as_var();
            for (const auto& [v, _] : var_res) {
                if (v != bv) return cc;
            }
            cc.kind = ClauseKind::ExactQuery;
            cc.query_shared_var = true;
            cc.query_re = get_var_re(bv);
            return cc;
        }
        // Single-body query with `(= x const)` or `(= x (str.++ ...))` or inline constant.
        if (c.body.size() == 1 && b0 && b0->is_constant()) {
            UString u;
            if (extract_str_const(b0, u) && eqs.empty() && var_res.empty()) {
                cc.kind = ClauseKind::ExactQuery;
                cc.query_shared_var = true;
                cc.query_re = derive_.mk_string(u);
                return cc;
            }
        }
        if (c.body.size() == 1 && b0 && b0->is_variable() && eqs.size() == 1) {
            TermVariable* bv = b0->as_var();
            Term* l = eqs[0].first;
            Term* r = eqs[0].second;
            std::vector<FlatAtom> flat;
            bool ok_flat = false;
            if (l == bv && flatten_str_concat(r, flat)) ok_flat = true;
            else if (r == bv && flatten_str_concat(l, flat)) ok_flat = true;
            if (ok_flat) {
                std::unordered_map<TermVariable*, ReId> eff_res;
                std::unordered_set<TermVariable*> used_vars;
                bool linear = true;
                for (const auto& a : flat) {
                    if (a.var) {
                        if (a.var == bv || !used_vars.insert(a.var).second) { linear = false; break; }
                        eff_res[a.var] = get_var_re(a.var);
                    }
                }
                bool stray = false;
                for (const auto& [v, rr] : var_res) {
                    if (v != bv && !used_vars.count(v)) {
                        if (auto em = derive_.is_empty(rr, 256); em.has_value() && *em) {
                            cc.kind = ClauseKind::ExactQuery;
                            cc.query_shared_var = true;
                            cc.query_re = kReNone;
                            return cc;
                        }
                        if (auto em = derive_.is_empty(rr, 256); !em.has_value()) {
                            stray = true;
                            break;
                        }
                    }
                }
                if (linear && !stray) {
                    ReId fre = compile_flat_regex(derive_, flat, eff_res);
                    if (fre != kInvalidRe) {
                        cc.kind = ClauseKind::ExactQuery;
                        cc.query_shared_var = true;
                        cc.query_re = derive_.mk_inter(get_var_re(bv), fre);
                        return cc;
                    }
                }
            }
        }
        // 2-body distinct vars query: P1(x) /\ P2(y) /\ z = x ++ y /\ z in R_z => false.
        if (c.body.size() == 2 && eqs.size() == 1) {
            Term* ba = strip_annotations(c.body[0].args[0]);
            Term* bb = strip_annotations(c.body[1].args[0]);
            if (ba && bb && ba->is_variable() && bb->is_variable() && ba != bb) {
                TermVariable* va = ba->as_var();
                TermVariable* vb = bb->as_var();
                Term* lhs = eqs[0].first;
                Term* rhs = eqs[0].second;
                TermVariable* zvar = nullptr;
                std::vector<FlatAtom> flat;
                if (lhs->is_variable() && lhs->as_var() != va && lhs->as_var() != vb &&
                    flatten_str_concat(rhs, flat)) {
                    zvar = lhs->as_var();
                } else if (rhs->is_variable() && rhs->as_var() != va && rhs->as_var() != vb &&
                           flatten_str_concat(lhs, flat)) {
                    zvar = rhs->as_var();
                }
                if (zvar) {
                    ConcatStepData cd;
                    if (match_two_var_concat(flat, va, vb, cd.pre, cd.mid, cd.suf, cd.swapped)) {
                        for (const auto& [v, _] : var_res) {
                            if (v != va && v != vb && v != zvar) return cc;
                        }
                        cd.a_guard = get_var_re(va);
                        cd.b_guard = get_var_re(vb);
                        cd.dst_guard = get_var_re(zvar);
                        cc.kind = ClauseKind::ExactQuery;
                        cc.query_is_concat = true;
                        cc.query_concat = std::move(cd);
                        return cc;
                    }
                }
            }
        }
        return cc;
    }

    // -----------------------------------------------------------------
    // Case 3: Multi-body same-variable implication (P1(x) /\ ... /\ Pr(x) => Q(x))
    // -----------------------------------------------------------------
    if (c.head.has_value() && c.body.size() >= 1 && eqs.empty()) {
        Term* h0 = strip_annotations(c.head->args[0]);
        bool same_v = h0 && h0->is_variable();
        if (same_v) {
            for (const auto& b : c.body) {
                if (strip_annotations(b.args[0]) != h0) {
                    same_v = false;
                    break;
                }
            }
        }
        if (same_v) {
            TermVariable* sv = h0->as_var();
            for (const auto& [v, _] : var_res) {
                if (v != sv) return cc;
            }
            cc.kind = ClauseKind::ExactSameVarImplication;
            cc.same_var_guard = get_var_re(sv);
            return cc;
        }
    }

    // -----------------------------------------------------------------
    // Case 4: Unary step (P(x) /\ constraint => Q(y)): SFT or Contextual Rewrite
    // -----------------------------------------------------------------
    if (c.body.size() == 1 && c.head.has_value()) {
        Term* bx = strip_annotations(c.body[0].args[0]);
        Term* hy = strip_annotations(c.head->args[0]);
        if (!bx || !hy) return cc;

        // 4a. Direct SFT step: P(x) /\ x in R_gx /\ y = T(x) /\ y in R_gy => Q(y)
        if (bx->is_variable() && hy->is_variable() && eqs.size() == 1) {
            TermVariable* vx = bx->as_var();
            TermVariable* vy = hy->as_var();
            Term* l = eqs[0].first;
            Term* r = eqs[0].second;
            Term* sft_rhs = nullptr;
            if (l == vy) sft_rhs = r;
            else if (r == vy) sft_rhs = l;
            if (sft_rhs) {
                if (auto sft = try_compile_sft(derive_, sft_rhs, vx)) {
                    for (const auto& [v, _] : var_res) {
                        if (v != vx && v != vy) return cc;
                    }
                    cc.kind = ClauseKind::ExactSftStep;
                    cc.sft_src_guard = get_var_re(vx);
                    cc.sft_dst_guard = get_var_re(vy);
                    cc.sft = std::move(*sft);
                    return cc;
                }
            }
        }
        // Inline SFT in head: P(x) /\ x in R_gx => Q(T(x))
        if (bx->is_variable() && eqs.empty()) {
            TermVariable* vx = bx->as_var();
            if (auto sft = try_compile_sft(derive_, hy, vx)) {
                for (const auto& [v, _] : var_res) {
                    if (v != vx) return cc;
                }
                cc.kind = ClauseKind::ExactSftStep;
                cc.sft_src_guard = get_var_re(vx);
                cc.sft_dst_guard = kReAll;
                cc.sft = std::move(*sft);
                return cc;
            }
        }

        // 4b. Guarded nondeterministic linear contextual rewrite (muzzle, rmc_examples, etc.)
        // Pattern:
        //   P(x) /\ x = <lhs_concat> /\ y = <rhs_concat> /\ r_i in R_i => Q(y)
        //   or inline: P(x) /\ x = <lhs_concat> => Q(<rhs_concat>)
        //   or inline: P(<lhs_concat>) => Q(<rhs_concat>)
        std::vector<FlatAtom> lhs_flat, rhs_flat;
        ReId src_g = kReAll, dst_g = kReAll;
        std::unordered_set<TermVariable*> eq_defined;
        bool has_lhs = false, has_rhs = false;

        if (bx->is_variable()) {
            TermVariable* vx = bx->as_var();
            src_g = get_var_re(vx);
            // Look for eq defining vx.
            for (const auto& [l, r] : eqs) {
                if (l == vx && flatten_str_concat(r, lhs_flat)) {
                    has_lhs = true;
                    eq_defined.insert(vx);
                    break;
                }
                if (r == vx && flatten_str_concat(l, lhs_flat)) {
                    has_lhs = true;
                    eq_defined.insert(vx);
                    break;
                }
            }
            if (!has_lhs) {
                lhs_flat.push_back(FlatAtom{vx, {}});
                has_lhs = true;
            }
        } else if (flatten_str_concat(bx, lhs_flat)) {
            has_lhs = true;
        }

        if (hy->is_variable()) {
            TermVariable* vy = hy->as_var();
            dst_g = get_var_re(vy);
            if (bx->is_variable() && vy == bx->as_var()) {
                // Self-copy with constraints: x = y
                rhs_flat = lhs_flat;
                has_rhs = true;
            } else {
                for (const auto& [l, r] : eqs) {
                    if (l == vy && flatten_str_concat(r, rhs_flat)) {
                        has_rhs = true;
                        eq_defined.insert(vy);
                        break;
                    }
                    if (r == vy && flatten_str_concat(l, rhs_flat)) {
                        has_rhs = true;
                        eq_defined.insert(vy);
                        break;
                    }
                }
                if (!has_rhs) {
                    rhs_flat.push_back(FlatAtom{vy, {}});
                    has_rhs = true;
                }
            }
        } else if (flatten_str_concat(hy, rhs_flat)) {
            has_rhs = true;
        }

        if (has_lhs && has_rhs && eqs.size() <= eq_defined.size()) {
            // Inline references to body variable `vx` inside `rhs_flat` using `lhs_flat`
            // (handles HornStr's `(= Y (str.++ A "0")) /\ (= X (str.++ Y "1"))` idiom!).
            if (bx->is_variable() && eq_defined.count(bx->as_var())) {
                TermVariable* vx = bx->as_var();
                std::vector<FlatAtom> inlined;
                bool changed = false;
                for (const auto& a : rhs_flat) {
                    if (a.var == vx) {
                        for (const auto& la : lhs_flat) inlined.push_back(la);
                        changed = true;
                    } else {
                        inlined.push_back(a);
                    }
                }
                if (changed) rhs_flat = std::move(inlined);
            }
            // Collect segment regexes; allow unused satisfiable guards (e.g. HornStr's stray `(str.in_re A ...)`).
            std::unordered_set<TermVariable*> seg_vars;
            for (const auto& a : lhs_flat) if (a.var) seg_vars.insert(a.var);
            for (const auto& a : rhs_flat) if (a.var) seg_vars.insert(a.var);
            bool stray = false;
            for (const auto& [v, rr] : var_res) {
                if (!seg_vars.count(v) && !eq_defined.count(v)) {
                    auto em = derive_.is_empty(rr, 256);
                    if (!em.has_value()) {
                        stray = true;
                        break;
                    }
                    if (*em) {
                        cc.kind = ClauseKind::ExactSameVarImplication;
                        cc.same_var_guard = kReNone;
                        return cc;
                    }
                }
            }
            if (!stray) {
                RewriteStepData rd;
                rd.src_guard = src_g;
                rd.dst_guard = dst_g;
                if (build_rewrite_spec(lhs_flat, rhs_flat, var_res,
                                       rd.segs, rd.lhs_lits, rd.rhs_lits)) {
                    cc.kind = ClauseKind::ExactRewriteStep;
                    cc.rewrite = std::move(rd);
                    return cc;
                }
                // 4c. Duplicating rewrite rule (e.g. MU puzzle `Mx -> Mxx`):
                //   lhs = lhs_pre ++ v ++ lhs_suf, rhs = rhs_pre ++ v ++ rhs_mid ++ v ++ rhs_suf.
                const auto lco = coalesce_flat(lhs_flat);
                const auto rco = coalesce_flat(rhs_flat);
                TermVariable* dup_v = nullptr;
                size_t lpos = SIZE_MAX;
                bool ok_l = true;
                for (size_t i = 0; i < lco.size(); ++i) {
                    if (lco[i].var) {
                        if (dup_v) { ok_l = false; break; }
                        dup_v = lco[i].var;
                        lpos = i;
                    }
                }
                if (ok_l && dup_v) {
                    std::vector<size_t> rpos;
                    bool ok_r = true;
                    for (size_t i = 0; i < rco.size(); ++i) {
                        if (rco[i].var == dup_v) rpos.push_back(i);
                        else if (rco[i].var != nullptr) { ok_r = false; break; }
                    }
                    if (ok_r && rpos.size() == 2) {
                        DupStepData dd;
                        dd.src_guard = src_g;
                        dd.dst_guard = dst_g;
                        dd.var_guard = get_var_re(dup_v);
                        for (size_t i = 0; i < lpos; ++i) dd.lhs_pre.append(lco[i].lit);
                        for (size_t i = lpos + 1; i < lco.size(); ++i) dd.lhs_suf.append(lco[i].lit);
                        for (size_t i = 0; i < rpos[0]; ++i) dd.rhs_pre.append(rco[i].lit);
                        for (size_t i = rpos[0] + 1; i < rpos[1]; ++i) dd.rhs_mid.append(rco[i].lit);
                        for (size_t i = rpos[1] + 1; i < rco.size(); ++i) dd.rhs_suf.append(rco[i].lit);
                        cc.kind = ClauseKind::ExactDupStep;
                        cc.dup = std::move(dd);
                        return cc;
                    }
                }
                // 4d. Finite-domain variable splitting (e.g. `(= EQ (str.++ A X "=" A Y))` with A in {"a","b"}):
                //   When a variable repeats across LHS/RHS and has a small finite regex guard,
                //   substitute each concrete value and split into exact linear rewrite sub-clauses.
                if (split_depth < 2u) {
                    TermVariable* split_v = nullptr;
                    std::vector<UString> split_vals;
                    std::unordered_map<TermVariable*, uint32_t> lc, rc;
                    for (const auto& a : lco) if (a.var) ++lc[a.var];
                    for (const auto& a : rco) if (a.var) ++rc[a.var];
                    for (const auto& [v, rr] : var_res) {
                        if (lc[v] + rc[v] < 2u) continue;
                        if (lc[v] <= 1u && rc[v] <= 1u) continue;
                        if (auto fset = derive_.as_finite_strings(rr, 8u);
                            fset.has_value() && !fset->empty()) {
                            split_v = v;
                            split_vals = std::move(*fset);
                            break;
                        }
                    }
                    if (split_v) {
                        std::vector<CompiledClause> subs;
                        subs.reserve(split_vals.size());
                        bool all_ok = true;
                        for (const UString& sv : split_vals) {
                            std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> repl;
                            repl.emplace(split_v, th_.string_lit(to_utf8(sv)));
                            Term* sub_constr = substitute_terms_map(th_, constr, repl);
                            CompiledClause sc = compile_clause_with_constraint(
                                c, sub_constr, split_depth + 1u);
                            if (sc.kind == ClauseKind::FallbackSmt) { all_ok = false; break; }
                            subs.push_back(std::move(sc));
                        }
                        if (all_ok && !subs.empty()) {
                            cc.kind = ClauseKind::ExactDisjunction;
                            cc.sub_clauses = std::move(subs);
                            return cc;
                        }
                    }
                }
            }
        }
    }

    // -----------------------------------------------------------------
    // Case 5: Non-linear binary concat (P1(x) /\ P2(y) /\ z = x ++ y => Q(z))
    // -----------------------------------------------------------------
    if (c.body.size() == 2 && c.head.has_value()) {
        Term* ba = strip_annotations(c.body[0].args[0]);
        Term* bb = strip_annotations(c.body[1].args[0]);
        Term* hz = strip_annotations(c.head->args[0]);
        if (!ba || !bb || !hz || !ba->is_variable() || !bb->is_variable()) return cc;
        TermVariable* va = ba->as_var();
        TermVariable* vb = bb->as_var();
        if (va == vb) return cc;

        std::vector<FlatAtom> flat;
        TermVariable* vz = nullptr;
        if (hz->is_variable() && eqs.size() == 1) {
            vz = hz->as_var();
            Term* l = eqs[0].first;
            Term* r = eqs[0].second;
            if (l == vz && flatten_str_concat(r, flat)) {
                // ok
            } else if (r == vz && flatten_str_concat(l, flat)) {
                // ok
            } else {
                return cc;
            }
        } else if (eqs.empty() && flatten_str_concat(hz, flat)) {
            // inline concat in head
        } else {
            return cc;
        }

        ConcatStepData cd;
        if (match_two_var_concat(flat, va, vb, cd.pre, cd.mid, cd.suf, cd.swapped)) {
            for (const auto& [v, _] : var_res) {
                if (v != va && v != vb && v != vz) return cc;
            }
            cd.a_guard = get_var_re(va);
            cd.b_guard = get_var_re(vb);
            cd.dst_guard = vz ? get_var_re(vz) : kReAll;
            cc.kind = ClauseKind::ExactConcatStep;
            cc.concat = std::move(cd);
            return cc;
        }
    }

    return cc;
}

ChcStrExactTeacher::CheckResult ChcStrExactTeacher::check_clause(
    uint32_t cid,
    const std::vector<ReId>& rel_res,
    uint32_t max_product_states) {
    if (cid >= compiled_.size()) return CheckResult{};
    const uint32_t budget = max_product_states > 0 ? max_product_states : default_max_product_states_;
    return check_compiled(prob_.clauses[cid], compiled_[cid], rel_res, budget);
}

ChcStrExactTeacher::CheckResult ChcStrExactTeacher::check_compiled(
    const HornClause& c,
    const CompiledClause& cc,
    const std::vector<ReId>& rel_res,
    uint32_t budget) {
    CheckResult res;
    if (cc.kind == ClauseKind::FallbackSmt) {
        res.status = CheckResult::Status::Fallback;
        return res;
    }

    auto get_rel_re = [&](uint32_t rid) -> ReId {
        if (rid >= rel_res.size() || rel_res[rid] == kInvalidRe) return kInvalidRe;
        return rel_res[rid];
    };

    switch (cc.kind) {
        case ClauseKind::FallbackSmt:
            res.status = CheckResult::Status::Fallback;
            return res;

        case ClauseKind::ExactFact: {
            const ReId dst = get_rel_re(c.head->rel_id);
            if (dst == kInvalidRe) { res.status = CheckResult::Status::Fallback; return res; }
            const ReId diff = derive_.mk_diff(cc.fact_re, dst);
            static const std::unordered_set<UString> kNoForb;
            auto w = derive_.find_witness(diff, std::nullopt, kNoForb, budget);
            if (w.impossible()) {
                res.status = CheckResult::Status::Included;
            } else if (w.found()) {
                res.status = CheckResult::Status::Counterexample;
                res.head_word = std::move(w.witness);
            } else {
                res.status = CheckResult::Status::Unknown;
            }
            return res;
        }

        case ClauseKind::ExactQuery: {
            if (cc.query_is_concat) {
                const ReId r0 = get_rel_re(c.body[0].rel_id);
                const ReId r1 = get_rel_re(c.body[1].rel_id);
                if (r0 == kInvalidRe || r1 == kInvalidRe) {
                    res.status = CheckResult::Status::Fallback;
                    return res;
                }
                const auto& cd = cc.query_concat;
                ReId left_re = cd.swapped ? derive_.mk_inter(r1, cd.b_guard)
                                          : derive_.mk_inter(r0, cd.a_guard);
                ReId right_re = cd.swapped ? derive_.mk_inter(r0, cd.a_guard)
                                           : derive_.mk_inter(r1, cd.b_guard);
                if (!cd.pre.empty()) left_re = derive_.mk_concat(derive_.mk_string(cd.pre), left_re);
                if (!cd.mid.empty()) left_re = derive_.mk_concat(left_re, derive_.mk_string(cd.mid));
                if (!cd.suf.empty()) right_re = derive_.mk_concat(right_re, derive_.mk_string(cd.suf));
                auto inc = check_concat_inclusion(derive_, left_re, right_re, cd.dst_guard, kReNone, budget);
                if (inc.status == InclusionWitnessResult::Status::Included) {
                    res.status = CheckResult::Status::Included;
                } else if (inc.status == InclusionWitnessResult::Status::Counterexample &&
                           inc.witnesses.size() >= 2) {
                    UString wl = inc.witnesses[0];
                    UString wr = inc.witnesses[1];
                    // Strip pre/mid/suf wrappers.
                    if (wl.size() >= cd.pre.size() + cd.mid.size() && wr.size() >= cd.suf.size()) {
                        wl = wl.substr(cd.pre.size(), wl.size() - cd.pre.size() - cd.mid.size());
                        wr = wr.prefix(wr.size() - cd.suf.size());
                    }
                    res.status = CheckResult::Status::Counterexample;
                    res.body_words = cd.swapped ? std::vector<UString>{wr, wl}
                                                : std::vector<UString>{wl, wr};
                } else {
                    res.status = CheckResult::Status::Unknown;
                }
                return res;
            }
            // Shared-var query: intersection of all body relations and query_re.
            std::vector<ReId> parts;
            parts.reserve(c.body.size() + 1);
            parts.push_back(cc.query_re);
            for (const RelApp& b : c.body) {
                ReId r = get_rel_re(b.rel_id);
                if (r == kInvalidRe) { res.status = CheckResult::Status::Fallback; return res; }
                parts.push_back(r);
            }
            const ReId inter = derive_.mk_inter(parts);
            static const std::unordered_set<UString> kNoForb;
            auto w = derive_.find_witness(inter, std::nullopt, kNoForb, budget);
            if (w.impossible()) {
                res.status = CheckResult::Status::Included;
            } else if (w.found()) {
                res.status = CheckResult::Status::Counterexample;
                res.body_words.assign(c.body.size(), w.witness);
            } else {
                res.status = CheckResult::Status::Unknown;
            }
            return res;
        }

        case ClauseKind::ExactSameVarImplication: {
            const ReId dst = get_rel_re(c.head->rel_id);
            if (dst == kInvalidRe) { res.status = CheckResult::Status::Fallback; return res; }
            std::vector<ReId> parts;
            parts.reserve(c.body.size() + 2);
            parts.push_back(cc.same_var_guard);
            for (const RelApp& b : c.body) {
                ReId r = get_rel_re(b.rel_id);
                if (r == kInvalidRe) { res.status = CheckResult::Status::Fallback; return res; }
                parts.push_back(r);
            }
            parts.push_back(derive_.mk_comp(dst));
            const ReId bad = derive_.mk_inter(parts);
            static const std::unordered_set<UString> kNoForb;
            auto w = derive_.find_witness(bad, std::nullopt, kNoForb, budget);
            if (w.impossible()) {
                res.status = CheckResult::Status::Included;
            } else if (w.found()) {
                res.status = CheckResult::Status::Counterexample;
                res.body_words.assign(c.body.size(), w.witness);
                res.head_word = w.witness;
            } else {
                res.status = CheckResult::Status::Unknown;
            }
            return res;
        }

        case ClauseKind::ExactSftStep: {
            const ReId src = get_rel_re(c.body[0].rel_id);
            const ReId dst = get_rel_re(c.head->rel_id);
            if (src == kInvalidRe || dst == kInvalidRe || !cc.sft.has_value()) {
                res.status = CheckResult::Status::Fallback;
                return res;
            }
            const ReId eff_src = derive_.mk_inter(src, cc.sft_src_guard);
            auto inc = check_sft_inclusion(*cc.sft, derive_, eff_src, dst, budget, cc.sft_dst_guard);
            if (inc.status == InclusionWitnessResult::Status::Included) {
                res.status = CheckResult::Status::Included;
            } else if (inc.status == InclusionWitnessResult::Status::Counterexample &&
                       inc.witnesses.size() >= 2) {
                res.status = CheckResult::Status::Counterexample;
                res.body_words = {inc.witnesses[0]};
                res.head_word = inc.witnesses[1];
            } else {
                res.status = CheckResult::Status::Unknown;
            }
            return res;
        }

        case ClauseKind::ExactConcatStep: {
            const ReId r0 = get_rel_re(c.body[0].rel_id);
            const ReId r1 = get_rel_re(c.body[1].rel_id);
            const ReId dst = get_rel_re(c.head->rel_id);
            if (r0 == kInvalidRe || r1 == kInvalidRe || dst == kInvalidRe) {
                res.status = CheckResult::Status::Fallback;
                return res;
            }
            const auto& cd = cc.concat;
            ReId left_re = cd.swapped ? derive_.mk_inter(r1, cd.b_guard)
                                      : derive_.mk_inter(r0, cd.a_guard);
            ReId right_re = cd.swapped ? derive_.mk_inter(r0, cd.a_guard)
                                       : derive_.mk_inter(r1, cd.b_guard);
            if (!cd.pre.empty()) left_re = derive_.mk_concat(derive_.mk_string(cd.pre), left_re);
            if (!cd.mid.empty()) left_re = derive_.mk_concat(left_re, derive_.mk_string(cd.mid));
            if (!cd.suf.empty()) right_re = derive_.mk_concat(right_re, derive_.mk_string(cd.suf));
            auto inc = check_concat_inclusion(derive_, left_re, right_re, cd.dst_guard, dst, budget);
            if (inc.status == InclusionWitnessResult::Status::Included) {
                res.status = CheckResult::Status::Included;
            } else if (inc.status == InclusionWitnessResult::Status::Counterexample &&
                       inc.witnesses.size() >= 3) {
                UString wl = inc.witnesses[0];
                UString wr = inc.witnesses[1];
                if (wl.size() >= cd.pre.size() + cd.mid.size() && wr.size() >= cd.suf.size()) {
                    wl = wl.substr(cd.pre.size(), wl.size() - cd.pre.size() - cd.mid.size());
                    wr = wr.prefix(wr.size() - cd.suf.size());
                }
                res.status = CheckResult::Status::Counterexample;
                res.body_words = cd.swapped ? std::vector<UString>{wr, wl}
                                            : std::vector<UString>{wl, wr};
                res.head_word = inc.witnesses[2];
            } else {
                res.status = CheckResult::Status::Unknown;
            }
            return res;
        }

        case ClauseKind::ExactRewriteStep: {
            const ReId src = get_rel_re(c.body[0].rel_id);
            const ReId dst = get_rel_re(c.head->rel_id);
            if (src == kInvalidRe || dst == kInvalidRe) {
                res.status = CheckResult::Status::Fallback;
                return res;
            }
            const auto& rd = cc.rewrite;
            const ReId eff_src = derive_.mk_inter(src, rd.src_guard);
            auto inc = check_rewrite_inclusion(
                derive_, eff_src, rd.segs, rd.lhs_lits, rd.rhs_lits, dst, budget, rd.dst_guard);
            if (inc.status == InclusionWitnessResult::Status::Included) {
                res.status = CheckResult::Status::Included;
            } else if (inc.status == InclusionWitnessResult::Status::Counterexample &&
                       inc.witnesses.size() >= 2) {
                res.status = CheckResult::Status::Counterexample;
                res.body_words = {inc.witnesses[0]};
                res.head_word = inc.witnesses[1];
            } else {
                res.status = CheckResult::Status::Unknown;
            }
            return res;
        }

        case ClauseKind::ExactDupStep: {
            const ReId src = get_rel_re(c.body[0].rel_id);
            const ReId dst = get_rel_re(c.head->rel_id);
            if (src == kInvalidRe || dst == kInvalidRe) {
                res.status = CheckResult::Status::Fallback;
                return res;
            }
            const auto& dd = cc.dup;
            const ReId eff_src = derive_.mk_inter(src, dd.src_guard);
            const ReId eff_dst = (dd.dst_guard == kReAll)
                                     ? dst
                                     : derive_.mk_union(dst, derive_.mk_comp(dd.dst_guard));
            auto inc = check_dup_inclusion(
                derive_, eff_src, eff_dst,
                dd.lhs_pre, dd.lhs_suf,
                dd.rhs_pre, dd.rhs_mid, dd.rhs_suf,
                dd.var_guard, 16u, budget);
            if (inc.status == InclusionWitnessResult::Status::Included) {
                res.status = CheckResult::Status::Included;
            } else if (inc.status == InclusionWitnessResult::Status::Counterexample &&
                       inc.witnesses.size() >= 2) {
                res.status = CheckResult::Status::Counterexample;
                res.body_words = {inc.witnesses[0]};
                res.head_word = inc.witnesses[1];
            } else {
                res.status = CheckResult::Status::Unknown;
            }
            return res;
        }

        case ClauseKind::ExactDisjunction: {
            for (const CompiledClause& sub : cc.sub_clauses) {
                CheckResult sr = check_compiled(c, sub, rel_res, budget);
                if (sr.status != CheckResult::Status::Included) {
                    return sr;
                }
            }
            res.status = CheckResult::Status::Included;
            return res;
        }
    }
    return res;
}

} // namespace helix::chc
