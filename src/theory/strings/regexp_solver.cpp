#include "theory/strings/regexp_solver.hpp"

#include "logic/smtlib_constants.hpp"

#include <algorithm>
#include <deque>
#include <functional>
#include <limits>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>

namespace helix::strings {

namespace {

inline Term* strip_annots(Term* t) noexcept {
    while (t && t->is_annotated()) {
        t = t->as_annot()->subterm();
    }
    return t;
}

inline bool parse_u32(std::string_view sv, uint32_t& out) noexcept {
    if (sv.empty()) return false;
    uint64_t val = 0;
    for (unsigned char c : sv) {
        if (c < '0' || c > '9') return false;
        val = val * 10u + static_cast<uint64_t>(c - '0');
        if (val > std::numeric_limits<uint32_t>::max()) return false;
    }
    out = static_cast<uint32_t>(val);
    return true;
}

inline std::string_view app_name(Term* t) noexcept {
    t = strip_annots(t);
    if (!t || !t->is_application()) return {};
    return t->as_app()->function()->name();
}

inline bool is_re_none_term(Term* t) noexcept {
    auto n = app_name(t);
    return n == smtlib::RE_NONE || n == smtlib::RE_NOSTR_LEGACY;
}

inline bool is_re_all_term(Term* t) noexcept {
    t = strip_annots(t);
    auto n = app_name(t);
    if (n == smtlib::RE_ALL) return true;
    if (n == smtlib::RE_STAR && t->as_app()->num_params() == 1) {
        return app_name(t->as_app()->param(0)) == smtlib::RE_ALLCHAR;
    }
    return false;
}

inline bool is_to_re_term(Term* t) noexcept {
    auto n = app_name(t);
    return n == smtlib::STR_TO_RE || n == smtlib::STR_TO_RE_LEGACY;
}

void flatten_re_concat(Term* r, std::vector<Term*>& out) {
    r = strip_annots(r);
    if (!r) return;
    if (app_name(r) == smtlib::RE_CONCAT) {
        for (Term* p : r->as_app()->parameters()) {
            flatten_re_concat(p, out);
        }
        return;
    }
    out.push_back(r);
}

bool extract_char_range(Term* r, uint32_t& lo, uint32_t& hi) {
    r = strip_annots(r);
    if (!r || !r->is_application()) return false;
    auto n = r->as_app()->function()->name();
    if (n == smtlib::RE_ALLCHAR) {
        lo = 0;
        hi = kMaxCodePoint;
        return true;
    }
    if (n == smtlib::RE_RANGE && r->as_app()->num_params() == 2) {
        Term* p0 = strip_annots(r->as_app()->param(0));
        Term* p1 = strip_annots(r->as_app()->param(1));
        if (!StringState::is_string_const(p0) || !StringState::is_string_const(p1)) return false;
        UString u0 = from_utf8(p0->as_const()->raw_string());
        UString u1 = from_utf8(p1->as_const()->raw_string());
        if (u0.size() != 1 || u1.size() != 1 || u0[0] > u1[0]) return false;
        lo = u0[0];
        hi = u1[0];
        return true;
    }
    if (is_to_re_term(r) && r->as_app()->num_params() == 1) {
        Term* p0 = strip_annots(r->as_app()->param(0));
        if (!StringState::is_string_const(p0)) return false;
        UString u0 = from_utf8(p0->as_const()->raw_string());
        if (u0.size() != 1) return false;
        lo = hi = u0[0];
        return true;
    }
    return false;
}

void collect_string_subterms_in_regex(Term* r, CClosure& cc,
                                      std::unordered_set<CCTerm*>& out_reps) {
    if (!r) return;
    std::vector<Term*> stack = {r};
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
    while (!stack.empty()) {
        Term* cur = strip_annots(stack.back());
        stack.pop_back();
        if (!cur || !seen.insert(cur).second) continue;
        if (!cur->is_application()) continue;
        ApplicationTerm* app = cur->as_app();
        std::string_view name = app->function()->name();
        if (name == smtlib::STR_TO_RE || name == smtlib::STR_TO_RE_LEGACY ||
            name == smtlib::RE_RANGE) {
            for (Term* p : app->parameters()) {
                Term* sp = strip_annots(p);
                if (!StringState::is_string_const(sp)) {
                    if (CCTerm* ct = cc.get_cc_term(sp)) {
                        out_reps.insert(ct->rep());
                    }
                }
            }
        } else {
            for (Term* p : app->parameters()) {
                stack.push_back(p);
            }
        }
    }
}

bool is_string_builtin_parent(FunctionSymbol* fn) noexcept {
    if (!fn) return false;
    std::string_view n = fn->name();
    return n == smtlib::EQUALS || n == smtlib::DISTINCT ||
           StringState::is_string_or_regex_op_name(n);
}

} // namespace

RegExpSolver::RegExpSolver(StringState& state)
    : state_(state), derive_(), len_abs_(state_, derive_) {}

// ---------------------------------------------------------------------------
// Syntactic Regular Expression Entailment (cvc5 RegExpEntail)
// ---------------------------------------------------------------------------

std::optional<bool> RegExpSolver::syntactic_nullable(Term* r) {
    r = strip_annots(r);
    if (!r || !r->is_application()) return std::nullopt;
    ApplicationTerm* app = r->as_app();
    std::string_view name = app->function()->name();
    auto params = app->parameters();

    if (name == smtlib::RE_NONE || name == smtlib::RE_NOSTR_LEGACY ||
        name == smtlib::RE_ALLCHAR || name == smtlib::RE_RANGE) {
        return false;
    }
    if (name == smtlib::RE_ALL || name == smtlib::RE_STAR || name == smtlib::RE_OPT) {
        return true;
    }
    if (name == smtlib::STR_TO_RE || name == smtlib::STR_TO_RE_LEGACY) {
        if (params.size() != 1) return std::nullopt;
        Term* s = strip_annots(params[0]);
        if (StringState::is_string_const(s)) {
            return StringState::is_empty_string_const(s);
        }
        return std::nullopt;
    }
    if (name == smtlib::RE_COMP) {
        if (params.size() != 1) return std::nullopt;
        auto sub = syntactic_nullable(params[0]);
        return sub.has_value() ? std::optional<bool>(!*sub) : std::nullopt;
    }
    if (name == smtlib::RE_PLUS) {
        if (params.size() != 1) return std::nullopt;
        return syntactic_nullable(params[0]);
    }
    if (name == smtlib::RE_UNION) {
        bool any_unknown = false;
        for (Term* p : params) {
            auto sub = syntactic_nullable(p);
            if (sub == true) return true;
            if (!sub.has_value()) any_unknown = true;
        }
        return any_unknown ? std::nullopt : std::optional<bool>(false);
    }
    if (name == smtlib::RE_CONCAT || name == smtlib::RE_INTER) {
        bool any_unknown = false;
        for (Term* p : params) {
            auto sub = syntactic_nullable(p);
            if (sub == false) return false;
            if (!sub.has_value()) any_unknown = true;
        }
        return any_unknown ? std::nullopt : std::optional<bool>(true);
    }
    if (name == smtlib::RE_DIFF) {
        if (params.size() < 2) return std::nullopt;
        auto first = syntactic_nullable(params[0]);
        if (first == false) return false;
        bool any_unknown = !first.has_value();
        for (size_t i = 1; i < params.size(); ++i) {
            auto sub = syntactic_nullable(params[i]);
            if (sub == true) return false;
            if (!sub.has_value()) any_unknown = true;
        }
        return any_unknown ? std::nullopt : std::optional<bool>(true);
    }
    if (name == smtlib::RE_POWER) {
        auto idxs = app->function()->indices();
        uint32_t n = 0;
        if (params.size() != 1 || idxs.size() != 1 || !parse_u32(idxs[0], n)) return std::nullopt;
        if (n == 0) return true;
        return syntactic_nullable(params[0]);
    }
    if (name == smtlib::RE_LOOP) {
        auto idxs = app->function()->indices();
        uint32_t lo = 0, hi = 0;
        if (params.size() != 1 || idxs.size() != 2 ||
            !parse_u32(idxs[0], lo) || !parse_u32(idxs[1], hi)) return std::nullopt;
        if (lo > hi) return false;
        if (lo == 0) return true;
        return syntactic_nullable(params[0]);
    }
    return std::nullopt;
}

bool RegExpSolver::syntactic_includes(Term* r_sup, Term* r_sub) {
    return syntactic_includes_rec(r_sup, r_sub, 0);
}

bool RegExpSolver::syntactic_includes_rec(Term* r_sup, Term* r_sub, uint32_t depth) {
    r_sup = strip_annots(r_sup);
    r_sub = strip_annots(r_sub);
    if (!r_sup || !r_sub || depth > 32) return false;
    if (r_sup == r_sub) return true;
    if (is_re_none_term(r_sub) || is_re_all_term(r_sup)) return true;

    std::string_view n1 = app_name(r_sup);
    std::string_view n2 = app_name(r_sub);

    // Union on LHS: r_sub <= (A | B) if r_sub <= A or r_sub <= B
    if (n1 == smtlib::RE_UNION) {
        for (Term* c : r_sup->as_app()->parameters()) {
            if (syntactic_includes_rec(c, r_sub, depth + 1)) return true;
        }
    }
    // Union on RHS: (A | B) <= r_sup if A <= r_sup and B <= r_sup
    if (n2 == smtlib::RE_UNION) {
        bool all = true;
        for (Term* c : r_sub->as_app()->parameters()) {
            if (!syntactic_includes_rec(r_sup, c, depth + 1)) {
                all = false;
                break;
            }
        }
        if (all) return true;
    }
    // Inter on RHS: (A & B) <= r_sup if A <= r_sup or B <= r_sup
    if (n2 == smtlib::RE_INTER) {
        for (Term* c : r_sub->as_app()->parameters()) {
            if (syntactic_includes_rec(r_sup, c, depth + 1)) return true;
        }
    }
    // Inter on LHS: r_sub <= (A & B) if r_sub <= A and r_sub <= B
    if (n1 == smtlib::RE_INTER) {
        bool all = true;
        for (Term* c : r_sup->as_app()->parameters()) {
            if (!syntactic_includes_rec(c, r_sub, depth + 1)) {
                all = false;
                break;
            }
        }
        if (all) return true;
    }
    // Diff on RHS: (A \ B) <= r_sup if A <= r_sup
    if (n2 == smtlib::RE_DIFF && r_sub->as_app()->num_params() >= 1) {
        if (syntactic_includes_rec(r_sup, r_sub->as_app()->param(0), depth + 1)) return true;
    }
    // Complement duality: ~A <= ~B iff B <= A
    if (n1 == smtlib::RE_COMP && n2 == smtlib::RE_COMP &&
        r_sup->as_app()->num_params() == 1 && r_sub->as_app()->num_params() == 1) {
        return syntactic_includes_rec(r_sub->as_app()->param(0),
                                      r_sup->as_app()->param(0), depth + 1);
    }
    // Star/Plus/Opt monotonicity
    if (n1 == smtlib::RE_STAR && r_sup->as_app()->num_params() == 1) {
        Term* body1 = r_sup->as_app()->param(0);
        if (is_to_re_term(r_sub) && r_sub->as_app()->num_params() == 1 &&
            StringState::is_empty_string_const(strip_annots(r_sub->as_app()->param(0)))) {
            return true;
        }
        if ((n2 == smtlib::RE_STAR || n2 == smtlib::RE_PLUS || n2 == smtlib::RE_OPT) &&
            r_sub->as_app()->num_params() == 1) {
            if (syntactic_includes_rec(body1, r_sub->as_app()->param(0), depth + 1)) return true;
        }
        if (syntactic_includes_rec(body1, r_sub, depth + 1)) return true;
    }
    if (n1 == smtlib::RE_OPT && r_sup->as_app()->num_params() == 1) {
        if (syntactic_includes_rec(r_sup->as_app()->param(0), r_sub, depth + 1)) return true;
        if (is_to_re_term(r_sub) && r_sub->as_app()->num_params() == 1 &&
            StringState::is_empty_string_const(strip_annots(r_sub->as_app()->param(0)))) {
            return true;
        }
    }
    if (n1 == smtlib::RE_PLUS && r_sup->as_app()->num_params() == 1) {
        Term* body1 = r_sup->as_app()->param(0);
        if (n2 == smtlib::RE_PLUS && r_sub->as_app()->num_params() == 1) {
            if (syntactic_includes_rec(body1, r_sub->as_app()->param(0), depth + 1)) return true;
        }
        if (syntactic_includes_rec(body1, r_sub, depth + 1)) return true;
    }

    // Character range inclusion (re.allchar / re.range / singleton str.to_re)
    uint32_t lo1 = 0, hi1 = 0, lo2 = 0, hi2 = 0;
    if (extract_char_range(r_sup, lo1, hi1) && extract_char_range(r_sub, lo2, hi2)) {
        return lo1 <= lo2 && hi2 <= hi1;
    }

    // Component-wise concat matching with Sigma* wildcard absorption (cvc5 RegExpEntail)
    if (n1 == smtlib::RE_CONCAT || n2 == smtlib::RE_CONCAT) {
        std::vector<Term*> v1, v2;
        flatten_re_concat(r_sup, v1);
        flatten_re_concat(r_sub, v2);
        if (v1.size() <= 16 && v2.size() <= 16) {
            std::unordered_set<size_t> cur = {0}, nxt;
            for (Term* c2 : v2) {
                // Expand skipping Sigma* in v1
                std::vector<size_t> idxs;
                for (size_t idx : cur) {
                    size_t k = idx;
                    while (k < v1.size()) {
                        idxs.push_back(k);
                        if (!is_re_all_term(v1[k])) break;
                        ++k;
                    }
                }
                nxt.clear();
                for (size_t idx : idxs) {
                    if (is_re_all_term(v1[idx])) {
                        nxt.insert(idx);
                        nxt.insert(idx + 1);
                    } else if (syntactic_includes_rec(v1[idx], c2, depth + 1)) {
                        nxt.insert(idx + 1);
                    }
                }
                cur.swap(nxt);
                if (cur.empty()) return false;
            }
            for (size_t idx : cur) {
                size_t k = idx;
                while (k < v1.size() && is_re_all_term(v1[k])) ++k;
                if (k == v1.size()) return true;
            }
        }
    }

    return false;
}

bool RegExpSolver::simple_regexp_consume(std::vector<Term*>& str_parts,
                                         std::vector<Term*>& re_parts,
                                         int dir) {
    // Strips matching concrete prefixes (t == 1) and suffixes (t == 0).
    // Returns false iff a definite prefix/suffix mismatch is proved.
    int tmin = dir < 0 ? 0 : dir;
    int tmax = dir < 0 ? 1 : dir;

    for (int t = 0; t < 2; ++t) {
        if (t >= tmin && t <= tmax) {
            if (t == 1) {
                std::reverse(str_parts.begin(), str_parts.end());
                std::reverse(re_parts.begin(), re_parts.end());
            }
            bool progress = true;
            while (progress && !str_parts.empty() && !re_parts.empty()) {
                progress = false;
                Term* sc = strip_annots(str_parts.back());
                Term* rc = strip_annots(re_parts.back());

                if (StringState::is_empty_string_const(sc)) {
                    str_parts.pop_back();
                    progress = true;
                    continue;
                }
                if (is_to_re_term(rc) && rc->as_app()->num_params() == 1) {
                    Term* rs = strip_annots(rc->as_app()->param(0));
                    if (sc == rs) {
                        str_parts.pop_back();
                        re_parts.pop_back();
                        progress = true;
                        continue;
                    }
                    if (StringState::is_empty_string_const(rs)) {
                        re_parts.pop_back();
                        progress = true;
                        continue;
                    }
                    if (StringState::is_string_const(sc) && StringState::is_string_const(rs)) {
                        UString us = from_utf8(sc->as_const()->raw_string());
                        UString ur = from_utf8(rs->as_const()->raw_string());
                        size_t common = (t == 1) ? us.common_prefix_len(ur)
                                                 : us.common_suffix_len(ur);
                        size_t min_len = std::min(us.size(), ur.size());
                        if (common < min_len) {
                            return false; // definite mismatch!
                        }
                        str_parts.pop_back();
                        re_parts.pop_back();
                        if (us.size() > ur.size()) {
                            UString rem = (t == 1) ? us.suffix(us.size() - common)
                                                   : us.prefix(us.size() - common);
                            str_parts.push_back(sc->theory()->string_lit(to_utf8(rem)));
                        } else if (ur.size() > us.size()) {
                            UString rem = (t == 1) ? ur.suffix(ur.size() - common)
                                                   : ur.prefix(ur.size() - common);
                            Term* lit = sc->theory()->string_lit(to_utf8(rem));
                            Term* args[1] = {lit};
                            re_parts.push_back(sc->theory()->term(smtlib::STR_TO_RE, args));
                        }
                        progress = true;
                        continue;
                    }
                } else if (StringState::is_string_const(sc)) {
                    uint32_t lo = 0, hi = 0;
                    if (extract_char_range(rc, lo, hi)) {
                        UString us = from_utf8(sc->as_const()->raw_string());
                        uint32_t ch = (t == 1) ? us.front() : us.back();
                        if (ch < lo || ch > hi) {
                            return false; // character outside range!
                        }
                        str_parts.pop_back();
                        re_parts.pop_back();
                        if (us.size() > 1) {
                            UString rem = (t == 1) ? us.suffix(us.size() - 1)
                                                   : us.prefix(us.size() - 1);
                            str_parts.push_back(sc->theory()->string_lit(to_utf8(rem)));
                        }
                        progress = true;
                        continue;
                    }
                }
            }
            if (t == 1) {
                std::reverse(str_parts.begin(), str_parts.end());
                std::reverse(re_parts.begin(), re_parts.end());
            }
        }
    }
    return true;
}

// ---------------------------------------------------------------------------
// Regex Term Resolution & Helpers
// ---------------------------------------------------------------------------

Term* RegExpSolver::resolve_regex_term(Term* r, std::vector<Literal>& out_exp, bool use_nf) {
    std::unordered_set<CCTerm*> visiting_reglan;
    return resolve_regex_term_rec(r, out_exp, use_nf, visiting_reglan, 0);
}

Term* RegExpSolver::resolve_regex_term_rec(Term* r, std::vector<Literal>& out_exp, bool use_nf,
                                           std::unordered_set<CCTerm*>& visiting_reglan,
                                           uint32_t depth) {
    r = strip_annots(r);
    if (!r || depth > 64) return r;

    auto is_builtin_re_app = [](Term* t) noexcept -> bool {
        if (!t || !t->is_application()) return false;
        FunctionSymbol* f = t->as_app()->function();
        if (f->is_uninterpreted()) return false;
        std::string_view n = f->name();
        return n == smtlib::RE_NONE || n == smtlib::RE_NOSTR_LEGACY ||
               n == smtlib::RE_ALL || n == smtlib::RE_ALLCHAR ||
               n == smtlib::STR_TO_RE || n == smtlib::STR_TO_RE_LEGACY ||
               n == smtlib::RE_RANGE || n == smtlib::RE_CONCAT ||
               n == smtlib::RE_UNION || n == smtlib::RE_INTER ||
               n == smtlib::RE_DIFF || n == smtlib::RE_STAR ||
               n == smtlib::RE_PLUS || n == smtlib::RE_OPT ||
               n == smtlib::RE_COMP || n == smtlib::RE_POWER ||
               n == smtlib::RE_LOOP;
    };

    // Resolve RegLan variables / uninterpreted terms via their CClosure EQC!
    // Crucial for benchmarks declaring `(declare-fun r () RegLan) (assert (= r (re.++ ...)))`.
    if (!is_builtin_re_app(r)) {
        if (r->sort()->real_sort()->is_reglan_sort()) {
            if (CCTerm* cr = state_.cc().get_cc_term(r)) {
                CCTerm* rep = cr->rep();
                if (visiting_reglan.insert(rep).second) {
                    CCTerm* def_m = nullptr;
                    for (CCTerm* m : rep->members) {
                        Term* mt = strip_annots(m->flat_term());
                        if (is_builtin_re_app(mt)) {
                            def_m = m;
                            break;
                        }
                    }
                    if (def_m) {
                        if (cr != def_m) state_.explain_eq(cr, def_m, out_exp);
                        Term* resolved = resolve_regex_term_rec(
                            def_m->flat_term(), out_exp, use_nf, visiting_reglan, depth + 1);
                        visiting_reglan.erase(rep);
                        return resolved;
                    }
                    visiting_reglan.erase(rep);
                }
            }
        }
        return r;
    }

    ApplicationTerm* app = r->as_app();
    FunctionSymbol* fs = app->function();
    std::string_view name = fs->name();
    auto params = app->parameters();

    auto resolve_str_arg = [&](Term* s) -> Term* {
        s = strip_annots(s);
        if (!s || StringState::is_string_const(s)) return s;
        CCTerm* cs = state_.cc().get_cc_term(s);
        if (!cs) return s;
        if (Term* sc = state_.get_const_eqc(cs)) {
            state_.explain_const_eqc(cs, out_exp);
            return sc;
        }
        if (use_nf) {
            std::vector<Literal> nf_exp;
            Term* ns = state_.get_normal_string(cs, nf_exp);
            if (ns && ns != s && StringState::is_string_const(ns)) {
                out_exp.insert(out_exp.end(), nf_exp.begin(), nf_exp.end());
                return ns;
            }
        }
        return s;
    };

    if (name == smtlib::STR_TO_RE || name == smtlib::STR_TO_RE_LEGACY) {
        if (params.size() != 1) return r;
        Term* ns = resolve_str_arg(params[0]);
        if (ns == params[0]) return r;
        Term* args[1] = {ns};
        return state_.th().term(smtlib::STR_TO_RE, args);
    }
    if (name == smtlib::RE_RANGE) {
        if (params.size() != 2) return r;
        Term* n0 = resolve_str_arg(params[0]);
        Term* n1 = resolve_str_arg(params[1]);
        if (n0 == params[0] && n1 == params[1]) return r;
        Term* args[2] = {n0, n1};
        return state_.th().term(smtlib::RE_RANGE, args);
    }
    if (name == smtlib::RE_NONE || name == smtlib::RE_NOSTR_LEGACY ||
        name == smtlib::RE_ALL || name == smtlib::RE_ALLCHAR) {
        return r;
    }

    bool is_compound =
        name == smtlib::RE_CONCAT || name == smtlib::RE_UNION ||
        name == smtlib::RE_INTER || name == smtlib::RE_DIFF ||
        name == smtlib::RE_STAR || name == smtlib::RE_PLUS ||
        name == smtlib::RE_OPT || name == smtlib::RE_COMP ||
        name == smtlib::RE_POWER || name == smtlib::RE_LOOP;
    if (!is_compound) return r;

    bool changed = false;
    std::vector<Term*> new_params;
    new_params.reserve(params.size());
    for (Term* p : params) {
        Term* np = resolve_regex_term_rec(p, out_exp, use_nf, visiting_reglan, depth + 1);
        if (np != p) changed = true;
        new_params.push_back(np);
    }
    if (!changed) return r;
    return state_.th().term(fs, new_params);
}

ReId RegExpSolver::get_eqc_ground_regex(CCTerm* eqc_rep) {
    if (!eqc_rep) return kReAll;
    const EqcInfo* info = state_.get_eqc_info(eqc_rep);
    if (!info || info->memberships.empty()) return kReAll;

    std::vector<ReId> parts;
    parts.reserve(info->memberships.size());
    for (const auto& m : info->memberships) {
        std::vector<Literal> dummy_exp;
        Term* res_re = resolve_regex_term(m.re_term, dummy_exp, /*use_nf=*/true);
        ReId rid = derive_.compile(res_re);
        if (rid == kInvalidRe) return kInvalidRe;
        parts.push_back(m.polarity ? rid : derive_.mk_comp(rid));
    }
    return derive_.mk_inter(parts);
}

ReId RegExpSolver::get_eqc_ground_regex_with_exp(CCTerm* eqc_rep, std::vector<Literal>& out_exp) {
    if (!eqc_rep) return kReAll;
    const EqcInfo* info = state_.get_eqc_info(eqc_rep);
    if (!info || info->memberships.empty()) return kReAll;

    std::vector<ReId> parts;
    parts.reserve(info->memberships.size());
    std::vector<Literal> local_exp;
    for (const auto& m : info->memberships) {
        Term* res_re = resolve_regex_term(m.re_term, local_exp, /*use_nf=*/true);
        ReId rid = derive_.compile(res_re);
        if (rid == kInvalidRe) return kInvalidRe;
        if (!m.lit.is_null()) local_exp.push_back(m.lit);
        if (m.str_term && m.str_term != eqc_rep) {
            state_.explain_eq(m.str_term, eqc_rep, local_exp);
        }
        parts.push_back(m.polarity ? rid : derive_.mk_comp(rid));
    }
    out_exp.insert(out_exp.end(), local_exp.begin(), local_exp.end());
    return derive_.mk_inter(parts);
}

std::optional<UString> RegExpSolver::synthesize_witness(
    const std::vector<ActiveMembership>& memberships,
    std::optional<size_t> exact_len,
    const std::unordered_set<UString, UStringHash>& forbidden) {
    if (memberships.empty()) return std::nullopt;
    std::vector<ReId> parts;
    parts.reserve(memberships.size());
    for (const auto& m : memberships) {
        std::vector<Literal> dummy_exp;
        Term* res_re = resolve_regex_term(m.re_term, dummy_exp, /*use_nf=*/true);
        ReId rid = derive_.compile(res_re);
        if (rid == kInvalidRe) return std::nullopt;
        parts.push_back(m.polarity ? rid : derive_.mk_comp(rid));
    }
    ReId r_all = derive_.mk_inter(parts);
    WitnessResult res = derive_.find_witness(r_all, exact_len, forbidden, 8192);
    if (res.found()) {
        return std::move(res.witness);
    }
    return std::nullopt;
}

Term* RegExpSolver::mk_charset_constraint(Term* ch_term, const CharSet& cs) {
    Theory& th = state_.th();
    if (cs.empty()) return th.false_term();
    if (cs.is_full()) return th.true_term();

    Term* code = state_.mk_to_code(ch_term);
    const auto& ivs = cs.intervals();
    CharSet comp = cs.complement();
    const auto& civs = comp.intervals();

    // Use compact excluded-intervals encoding when complement has strictly fewer intervals
    // and positive set has more than 4 intervals.
    if (ivs.size() > 4 && civs.size() < ivs.size()) {
        std::vector<Term*> conjs;
        conjs.reserve(civs.size() + 2);
        conjs.push_back(state_.mk_int_ge(code, state_.mk_int(0)));
        conjs.push_back(state_.mk_int_le(code, state_.mk_int(static_cast<int64_t>(kMaxCodePoint))));
        for (const auto& [lo, hi] : civs) {
            if (lo == hi) {
                conjs.push_back(th.mk_not(th.mk_eq(code, state_.mk_int(static_cast<int64_t>(lo)))));
            } else {
                Term* lt = state_.mk_int_lt(code, state_.mk_int(static_cast<int64_t>(lo)));
                Term* gt = state_.mk_int_gt(code, state_.mk_int(static_cast<int64_t>(hi)));
                conjs.push_back(th.mk_or(lt, gt));
            }
        }
        return th.mk_and(conjs);
    }

    std::vector<Term*> disjs;
    disjs.reserve(ivs.size());
    for (const auto& [lo, hi] : ivs) {
        if (lo == hi) {
            disjs.push_back(th.mk_eq(code, state_.mk_int(static_cast<int64_t>(lo))));
        } else {
            Term* ge = state_.mk_int_ge(code, state_.mk_int(static_cast<int64_t>(lo)));
            Term* le = state_.mk_int_le(code, state_.mk_int(static_cast<int64_t>(hi)));
            disjs.push_back(th.mk_and(ge, le));
        }
    }
    return disjs.size() == 1 ? disjs[0] : th.mk_or(disjs);
}

// ---------------------------------------------------------------------------
// Eager Regular Expression Membership Checks
// ---------------------------------------------------------------------------

Clause* RegExpSolver::check_reglan_equalities() {
    CClosure& cc = state_.cc();
    DPLLEngine& eng = state_.engine();

    auto decide_equiv = [&](ReId r1, ReId r2) -> std::optional<bool> {
        if (r1 == r2) return true;
        if (r1 == kReNone) return derive_.is_empty(r2, 8192);
        if (r2 == kReNone) return derive_.is_empty(r1, 8192);
        return derive_.check_equiv(r1, r2, 8192);
    };

    // 1. Check all decided RegLan CCEquality atoms directly.
    for (CCEquality* eq : cc.all_equalities()) {
        if (!eq || !eq->lhs() || !eq->rhs()) continue;
        if (!eq->lhs()->sort()->real_sort()->is_reglan_sort()) continue;

        Literal pos = eq->get_pos_lit();
        bool is_pos = eng.is_true(pos);
        bool is_neg = eng.is_false(pos);
        if (!is_pos && !is_neg) continue;

        std::vector<Literal> el, er;
        Term* tl = resolve_regex_term(eq->lhs()->flat_term(), el, /*use_nf=*/true);
        Term* tr = resolve_regex_term(eq->rhs()->flat_term(), er, /*use_nf=*/true);
        ReId r1 = derive_.compile(tl);
        ReId r2 = derive_.compile(tr);
        if (r1 == kInvalidRe || r2 == kInvalidRe) {
            state_.set_incomplete();
            continue;
        }

        auto eqv = decide_equiv(r1, r2);
        if (!eqv.has_value()) {
            state_.set_incomplete();
            continue;
        }
        if (*eqv != is_pos) {
            std::vector<Literal> exp = {is_pos ? pos : eq->get_neg_lit()};
            exp.insert(exp.end(), el.begin(), el.end());
            exp.insert(exp.end(), er.begin(), er.end());
            return state_.emit_conflict(exp);
        }
    }

    // 2. Check transitive RegLan EQC consistency (e.g., R1 = x /\ x = R2) and active RegLan diseqs.
    std::unordered_map<CCTerm*, std::tuple<CCTerm*, ReId, std::vector<Literal>>> ground_rep;
    for (CCTerm* rep : cc.representatives()) {
        if (!rep || !rep->sort()->real_sort()->is_reglan_sort()) continue;
        for (CCTerm* m : rep->members) {
            std::vector<Literal> re_exp;
            Term* resolved = resolve_regex_term(m->flat_term(), re_exp, /*use_nf=*/true);
            ReId rid = derive_.compile(resolved);
            if (rid == kInvalidRe) continue;

            auto it = ground_rep.find(rep);
            if (it == ground_rep.end()) {
                ground_rep.emplace(rep, std::make_tuple(m, rid, std::move(re_exp)));
            } else {
                auto& [prev_m, prev_r, prev_exp] = it->second;
                auto eqv = decide_equiv(prev_r, rid);
                if (!eqv.has_value()) {
                    state_.set_incomplete();
                } else if (!*eqv) {
                    std::vector<Literal> exp;
                    state_.explain_eq(prev_m, m, exp);
                    exp.insert(exp.end(), prev_exp.begin(), prev_exp.end());
                    exp.insert(exp.end(), re_exp.begin(), re_exp.end());
                    return state_.emit_conflict(exp);
                }
            }
        }
    }

    for (const auto& de : cc.diseq_stack()) {
        if (!de.a || !de.b || !de.a->sort()->real_sort()->is_reglan_sort()) continue;
        auto ita = ground_rep.find(de.a->rep());
        auto itb = ground_rep.find(de.b->rep());
        if (ita == ground_rep.end() || itb == ground_rep.end()) {
            continue;
        }
        auto& [ga, ra, expa] = ita->second;
        auto& [gb, rb, expb] = itb->second;
        auto eqv = decide_equiv(ra, rb);
        if (!eqv.has_value()) {
            state_.set_incomplete();
        } else if (*eqv) {
            std::vector<Literal> exp;
            state_.explain_diseq(de.a, de.b, exp);
            if (de.a != ga) state_.explain_eq(de.a, ga, exp);
            if (de.b != gb) state_.explain_eq(de.b, gb, exp);
            exp.insert(exp.end(), expa.begin(), expa.end());
            exp.insert(exp.end(), expb.begin(), expb.end());
            return state_.emit_conflict(exp);
        }
    }

    // 3. Nelson-Oppen equality propagation across distinct RegLan EQCs participating
    //    in non-string-builtin applications (UF / Datatypes / Arrays), so congruence
    //    closure merges semantically equivalent regexes (e.g., (re.++ (re.* "A") "A") == (re.+ "A")).
    struct ExtGroundRegLan {
        CCTerm* rep;
        CCTerm* member;
        ReId rid;
        const std::vector<Literal>* exp;
    };
    std::vector<ExtGroundRegLan> ext_eqcs;
    for (auto& [rep, tup] : ground_rep) {
        bool has_ext = false;
        for (CCTerm* m : rep->members) {
            for (CCAppTerm* papp : m->parents) {
                if (papp && !is_string_builtin_parent(papp->func())) {
                    has_ext = true;
                    break;
                }
            }
            if (has_ext) break;
        }
        if (has_ext) {
            ext_eqcs.push_back({rep, std::get<0>(tup), std::get<1>(tup), &std::get<2>(tup)});
        }
    }
    if (ext_eqcs.size() >= 2) {
        std::sort(ext_eqcs.begin(), ext_eqcs.end(),
                  [](const ExtGroundRegLan& a, const ExtGroundRegLan& b) {
                      return a.rep->id() < b.rep->id();
                  });
        for (size_t i = 0; i < ext_eqcs.size(); ++i) {
            for (size_t j = i + 1; j < ext_eqcs.size(); ++j) {
                auto eqv = decide_equiv(ext_eqcs[i].rid, ext_eqcs[j].rid);
                if (!eqv.has_value()) {
                    state_.set_incomplete();
                } else if (*eqv) {
                    std::vector<Literal> exp = *ext_eqcs[i].exp;
                    exp.insert(exp.end(), ext_eqcs[j].exp->begin(), ext_eqcs[j].exp->end());
                    Term* eq_t = state_.th().mk_eq(
                        ext_eqcs[i].member->flat_term(), ext_eqcs[j].member->flat_term());
                    bool emitted = state_.emit_lemma(exp, eq_t, /*is_split=*/false);
                    if (state_.has_conflict()) return state_.take_conflict();
                    if (emitted) return nullptr;
                }
            }
        }
    }

    return nullptr;
}

Clause* RegExpSolver::check_memberships_eager() {
    if (Clause* conf = check_reglan_equalities()) {
        return conf;
    }
    if (state_.active_memberships().empty()) return nullptr;

    // Precompute which String EQCs participate as arguments of a CONSTRAINED active str.++ term
    // (one whose EQC faces a constant, another concat, a regex membership, or nests inside a
    // parent concat — skipping unconstrained output concats like `s3 = s1 ++ s2` on ReDoS loops).
    std::unordered_set<CCTerm*> eqcs_in_concat;
    for (CCAppTerm* cat : state_.concat_terms()) {
        if (!cat) continue;
        CCTerm* crep = cat->rep();
        const EqcInfo* cinfo = state_.get_eqc_info(crep);
        bool constrained = cinfo && (cinfo->const_term != nullptr ||
                                     cinfo->inferred_const != nullptr ||
                                     cinfo->concat_terms.size() >= 2 ||
                                     !cinfo->memberships.empty());
        if (!constrained) {
            for (CCTerm* m : crep->members) {
                for (CCAppTerm* papp : m->parents) {
                    if (papp && !papp->func()->is_uninterpreted() &&
                        papp->func()->name() == smtlib::STR_CONCAT) {
                        constrained = true;
                        break;
                    }
                }
                if (constrained) break;
            }
        }
        if (!constrained) continue;
        for (CCTerm* a : cat->args()) {
            if (a) eqcs_in_concat.insert(a->rep());
        }
    }

    for (CCTerm* rep : state_.string_eqcs()) {
        EqcInfo* info = state_.get_eqc_info(rep);
        if (!info || info->memberships.empty()) continue;

        std::vector<CompiledMem> compiled;
        compiled.reserve(info->memberships.size());
        for (const auto& m : info->memberships) {
            CompiledMem cm;
            cm.mem = &m;
            cm.resolved_re = resolve_regex_term(m.re_term, cm.re_exp, /*use_nf=*/false);
            cm.raw_rid = derive_.compile(cm.resolved_re);
            if (cm.raw_rid != kInvalidRe) {
                cm.eff_rid = m.polarity ? cm.raw_rid : derive_.mk_comp(cm.raw_rid);
            }
            compiled.push_back(std::move(cm));
        }

        // 1. Constant EQC evaluation via SymbolicDerive::matches.
        Term* const_t = state_.get_const_eqc(rep);
        if (const_t != nullptr) {
            UString s = from_utf8(const_t->as_const()->raw_string());
            for (const auto& cm : compiled) {
                if (cm.raw_rid != kInvalidRe) {
                    bool ok = derive_.matches(s, cm.raw_rid);
                    if (ok != cm.mem->polarity) {
                        std::vector<Literal> exp = {cm.mem->lit};
                        exp.insert(exp.end(), cm.re_exp.begin(), cm.re_exp.end());
                        state_.explain_const_eqc(cm.mem->str_term, exp);
                        return state_.emit_conflict(exp);
                    }
                    state_.mark_reduced_sat(mem_red_key(*cm.mem));
                } else if (s.empty()) {
                    auto sn = syntactic_nullable(cm.resolved_re);
                    if (sn.has_value()) {
                        if (*sn != cm.mem->polarity) {
                            std::vector<Literal> exp = {cm.mem->lit};
                            exp.insert(exp.end(), cm.re_exp.begin(), cm.re_exp.end());
                            state_.explain_const_eqc(cm.mem->str_term, exp);
                            return state_.emit_conflict(exp);
                        }
                        state_.mark_reduced_sat(mem_red_key(*cm.mem));
                    }
                }
            }
            continue; // Constant EQC fully evaluated for ground regexes
        }

        // 2. Single-membership emptiness / tautology check & symbolic mandatory-factor length bound.
        for (const auto& cm : compiled) {
            if (cm.eff_rid == kInvalidRe) {
                if (cm.mem->polarity) {
                    Term* rr = strip_annots(cm.resolved_re);
                    std::vector<Term*> mandatory_strs;
                    auto collect_mandatory = [&](Term* node) {
                        node = strip_annots(node);
                        if (app_name(node) == smtlib::RE_PLUS && node->as_app()->num_params() == 1) {
                            node = strip_annots(node->as_app()->param(0));
                        }
                        if (is_to_re_term(node) && node->as_app()->num_params() == 1) {
                            mandatory_strs.push_back(strip_annots(node->as_app()->param(0)));
                        }
                    };
                    if (app_name(rr) == smtlib::RE_CONCAT) {
                        std::vector<Term*> rparts;
                        flatten_re_concat(rr, rparts);
                        for (Term* rp : rparts) collect_mandatory(rp);
                    } else {
                        collect_mandatory(rr);
                    }
                    if (!mandatory_strs.empty()) {
                        std::vector<Term*> len_parts;
                        len_parts.reserve(mandatory_strs.size());
                        for (Term* ms : mandatory_strs) {
                            len_parts.push_back(state_.mk_len(ms));
                        }
                        Term* min_len = (len_parts.size() == 1)
                            ? len_parts[0]
                            : state_.mk_int_add(len_parts);
                        Term* x_t = cm.mem->str_term->flat_term();
                        std::vector<Literal> exp = {cm.mem->lit};
                        exp.insert(exp.end(), cm.re_exp.begin(), cm.re_exp.end());
                        Term* ge_len = state_.mk_int_ge(state_.mk_len(x_t), min_len);
                        if (state_.emit_lemma(exp, ge_len, /*is_split=*/false)) {
                            if (state_.has_conflict()) return state_.take_conflict();
                            return nullptr;
                        }
                    }
                }
                continue;
            }
            if (cm.eff_rid == kReAll) {
                state_.mark_reduced_sat(mem_red_key(*cm.mem));
                continue;
            }
            if (derive_.is_empty(cm.eff_rid, 2048) == true) {
                std::vector<Literal> exp = {cm.mem->lit};
                exp.insert(exp.end(), cm.re_exp.begin(), cm.re_exp.end());
                return state_.emit_conflict(exp);
            }
        }

        // 3. Positive/negative inclusion conflicts (x in R1 /\ ~(x in R2) with R1 <= R2).
        for (size_t i = 0; i < compiled.size(); ++i) {
            for (size_t j = i + 1; j < compiled.size(); ++j) {
                if (compiled[i].mem->polarity == compiled[j].mem->polarity) continue;
                const CompiledMem& pos = compiled[i].mem->polarity ? compiled[i] : compiled[j];
                const CompiledMem& neg = compiled[i].mem->polarity ? compiled[j] : compiled[i];

                bool included = syntactic_includes(neg.resolved_re, pos.resolved_re);
                if (!included && pos.raw_rid != kInvalidRe && neg.raw_rid != kInvalidRe) {
                    included = (derive_.check_inclusion(pos.raw_rid, neg.raw_rid, 2048) == true);
                }
                if (included) {
                    std::vector<Literal> exp = {pos.mem->lit, neg.mem->lit};
                    state_.explain_eq(pos.mem->str_term, neg.mem->str_term, exp);
                    exp.insert(exp.end(), pos.re_exp.begin(), pos.re_exp.end());
                    exp.insert(exp.end(), neg.re_exp.begin(), neg.re_exp.end());
                    return state_.emit_conflict(exp);
                }
                // Positive-entails-negative subsumption: if R_pos /\ R_neg == empty, then
                // (x in R_pos) logically implies ~(x in R_neg), so the negative membership is
                // automatically satisfied on this SAT branch!
                if (pos.raw_rid != kInvalidRe && neg.raw_rid != kInvalidRe &&
                    !is_mem_reduced(*neg.mem)) {
                    if (derive_.is_empty(derive_.mk_inter(pos.raw_rid, neg.raw_rid), 512) == true) {
                        state_.mark_reduced_sat(mem_red_key(*neg.mem));
                    }
                }
            }
        }

        // 4. Pairwise & full EQC intersection emptiness conflicts.
        std::vector<size_t> ground_idxs;
        ground_idxs.reserve(compiled.size());
        for (size_t i = 0; i < compiled.size(); ++i) {
            if (compiled[i].eff_rid != kInvalidRe && compiled[i].eff_rid != kReAll) {
                ground_idxs.push_back(i);
            }
        }

        // Pairwise checks yield minimal 2-literal conflict clauses.
        for (size_t a = 0; a < ground_idxs.size(); ++a) {
            const auto& ca = compiled[ground_idxs[a]];
            for (size_t b = a + 1; b < ground_idxs.size(); ++b) {
                const auto& cb = compiled[ground_idxs[b]];
                ReId inter2 = derive_.mk_inter(ca.eff_rid, cb.eff_rid);
                if (derive_.is_empty(inter2, 2048) == true) {
                    std::vector<Literal> exp = {ca.mem->lit, cb.mem->lit};
                    state_.explain_eq(ca.mem->str_term, cb.mem->str_term, exp);
                    exp.insert(exp.end(), ca.re_exp.begin(), ca.re_exp.end());
                    exp.insert(exp.end(), cb.re_exp.begin(), cb.re_exp.end());
                    return state_.emit_conflict(exp);
                }
            }
        }

        if (ground_idxs.empty()) continue;

        std::vector<ReId> eff_rids;
        eff_rids.reserve(ground_idxs.size());
        std::vector<Literal> all_exp;
        for (size_t idx : ground_idxs) {
            const auto& cm = compiled[idx];
            eff_rids.push_back(cm.eff_rid);
            all_exp.push_back(cm.mem->lit);
            if (cm.mem->str_term != rep) {
                state_.explain_eq(cm.mem->str_term, rep, all_exp);
            }
            all_exp.insert(all_exp.end(), cm.re_exp.begin(), cm.re_exp.end());
        }

        ReId r_all = derive_.mk_inter(eff_rids);
        if (ground_idxs.size() >= 3 && derive_.is_empty(r_all, 4096) == true) {
            return state_.emit_conflict(all_exp);
        }

        // 5. Fast singleton-string inference (e.g. x in (re.++ (str.to_re "a") (str.to_re "b"))).
        if (auto single = derive_.as_singleton_string(r_all)) {
            Term* lit_t = state_.mk_string_const_utf8(to_utf8(*single));
            Term* eq_t = state_.th().mk_eq(rep->flat_term(), lit_t);
            state_.emit_lemma(all_exp, eq_t, /*is_split=*/false);
            for (size_t idx : ground_idxs) {
                state_.mark_reduced_sat(mem_red_key(*compiled[idx].mem));
            }
            if (state_.has_conflict()) return state_.take_conflict();
            continue;
        }

        // 5b. Small finite-language expansion for variables participating in concatenations
        //     (e.g. x83 in (("%27" | "'") ++ "union") => x83 = "%27union" \/ x83 = "'union").
        //     Exposing concrete constants BEFORE CoreSolver lets STRINGS_SSPLIT_CST_PROP
        //     skip entire 50-char prefixes in one step instead of single-char peeling!
        const bool rep_in_cat = eqcs_in_concat.count(rep) != 0;
        if (rep_in_cat) {
            if (auto fin = derive_.as_finite_strings(r_all, 8); fin.has_value() && fin->size() >= 2) {
                std::vector<Term*> disj;
                disj.reserve(fin->size());
                for (const UString& w : *fin) {
                    disj.push_back(state_.th().mk_eq(rep->flat_term(), state_.mk_string_const_utf8(to_utf8(w))));
                }
                if (state_.emit_lemma(all_exp, state_.th().mk_or(disj), /*is_split=*/true)) {
                    for (size_t idx : ground_idxs) {
                        state_.mark_reduced_sat(mem_red_key(*compiled[idx].mem));
                    }
                    if (state_.has_conflict()) return state_.take_conflict();
                    return nullptr;
                }
            }
        }

        // 5c. Mandatory constant prefix/suffix extraction for positive re.++ on variables
        //     participating in concatenations (e.g. x23 in ("exec" ++ ("s"|"+")+ ++ ("s"|"x") ++ "p")
        //     => x23 = "exec" ++ sk ++ "p" /\ sk in (("s"|"+")+ ++ ("s"|"x"))).
        //     Zero branching, deterministic Skolem, terminates in 1 step!
        if (rep_in_cat) {
            auto has_large_re_loop = [](auto&& self, Term* t, uint32_t depth) -> bool {
                if (!t || depth > 32) return false;
                t = strip_annots(t);
                if (!t->is_application() || t->as_app()->function()->is_uninterpreted()) return false;
                auto* app = t->as_app();
                std::string_view nm = app->function()->name();
                if (nm == smtlib::RE_LOOP || nm == smtlib::RE_POWER) {
                    for (std::string_view idx_sv : app->function()->indices()) {
                        uint32_t v = 0;
                        if (parse_u32(idx_sv, v) && v > 16) return true;
                    }
                }
                for (Term* p : app->parameters()) {
                    if (self(self, p, depth + 1)) return true;
                }
                return false;
            };
            for (const auto& cm : compiled) {
                if (!cm.mem->polarity || is_mem_reduced(*cm.mem)) continue;
                Term* rr = strip_annots(cm.resolved_re);
                if (app_name(rr) != smtlib::RE_CONCAT) continue;
                if (has_large_re_loop(has_large_re_loop, rr, 0)) continue;
                std::vector<Term*> rparts;
                flatten_re_concat(rr, rparts);
                if (rparts.size() < 2) continue;

                auto extract_nonempty_to_re = [&](Term* rp, std::string& out_utf8) -> bool {
                    rp = strip_annots(rp);
                    if (!is_to_re_term(rp) || rp->as_app()->num_params() != 1) return false;
                    Term* s = strip_annots(rp->as_app()->param(0));
                    if (!StringState::is_string_const(s)) return false;
                    std::string_view raw = s->as_const()->raw_string();
                    if (raw.empty()) return false;
                    out_utf8.append(raw);
                    return true;
                };

                size_t lo = 0, hi = rparts.size();
                std::string pre_utf8, suf_utf8;
                while (lo < hi && extract_nonempty_to_re(rparts[lo], pre_utf8)) ++lo;
                std::vector<std::string> suf_chunks;
                while (hi > lo) {
                    std::string chunk;
                    if (!extract_nonempty_to_re(rparts[hi - 1], chunk)) break;
                    suf_chunks.push_back(std::move(chunk));
                    --hi;
                }
                for (size_t k = suf_chunks.size(); k-- > 0;) suf_utf8.append(suf_chunks[k]);

                if ((pre_utf8.empty() && suf_utf8.empty()) || lo >= hi) continue;

                Term* mid_re = (hi - lo == 1)
                    ? rparts[lo]
                    : state_.th().term(smtlib::RE_CONCAT,
                                       std::span<Term* const>(rparts.data() + lo, hi - lo));
                Term* x_term = cm.mem->str_term->flat_term();
                // Key uniquely by (x_term, pre_t, suf_t): since pre_t and suf_t are fixed
                // constant strings, `x_term = pre_t ++ sk_mid ++ suf_t` uniquely determines
                // `sk_mid`, while distinct prefix/suffix pairs (e.g. `.* ++ "ba"` vs `.* ++ "a"`)
                // never collide on the same Skolem!
                Term* pre_t = state_.mk_string_const_utf8(pre_utf8);
                Term* suf_t = state_.mk_string_const_utf8(suf_utf8);
                Term* key[3] = {x_term, pre_t, suf_t};
                Term* sk_mid = state_.get_or_create_skolem("re_ps_mid", key, state_.string_sort());
                state_.register_skolem_parent(sk_mid, rep);

                std::vector<Term*> cat_parts;
                if (!pre_utf8.empty()) cat_parts.push_back(pre_t);
                cat_parts.push_back(sk_mid);
                if (!suf_utf8.empty()) cat_parts.push_back(suf_t);

                std::vector<Literal> exp = {cm.mem->lit};
                exp.insert(exp.end(), cm.re_exp.begin(), cm.re_exp.end());
                Term* eq_t = state_.th().mk_eq(x_term, state_.mk_concat(cat_parts));
                Term* mid_in = state_.mk_in_re(sk_mid, mid_re);
                if (state_.emit_lemma(exp, state_.th().mk_and(eq_t, mid_in), /*is_split=*/false)) {
                    state_.mark_reduced_sat(mem_red_key(*cm.mem));
                    if (state_.has_conflict()) return state_.take_conflict();
                    return nullptr;
                }
            }
        }

        // 6. Ostrich RegexLengthAbs (narrow-range conflict + general semilinear LIA lemmas).
        if (Clause* conf = len_abs_.check_eqc(rep, r_all, all_exp)) {
            return conf;
        }
    }

    // 7. Factor-closed CharClass* projection & concat-term regex inclusion conflicts.
    if (Clause* conf = check_concat_regex_conflicts(/*use_nf=*/false)) {
        return conf;
    }

    return nullptr;
}

Clause* RegExpSolver::check_concat_regex_conflicts(bool use_nf) {
    if (state_.active_memberships().empty()) return nullptr;

    // 1. Collect active ground regexes per EQC (both combined intersection and CharClass* facts).
    struct EqcReFact {
        ReId rid = kReAll;
        std::vector<Literal> exp; // true literals proving rep in L(rid)
    };
    std::unordered_map<CCTerm*, std::vector<EqcReFact>> eqc_facts;
    std::unordered_map<CCTerm*, std::vector<CompiledMem>> eqc_mems;

    // Worklist for transitive top-down projection of factor-closed Star(CharClass(C)).
    struct StarProj {
        CCTerm* rep;
        ReId star_rid;
        std::vector<Literal> exp; // true literals proving rep in L(star_rid)
    };
    std::deque<StarProj> star_work;
    std::unordered_set<uint64_t> star_seen;

    auto is_subset_charset = [](const CharSet& sub, const CharSet& sup) -> bool {
        return sub.intersect(sup.complement()).empty();
    };

    auto extract_charclass_star = [&](ReId rid) -> ReId {
        if (rid == kInvalidRe || rid == kReAll || rid >= derive_.num_nodes()) return kInvalidRe;
        const ReNode& nd = derive_.node(rid);
        if (nd.kind == ReKind::Star && nd.a != kReAllChar &&
            derive_.node(nd.a).kind == ReKind::CharClass) {
            return rid;
        }
        // C+ == Concat(CharClass(C), Star(CharClass(C))) implies every factor is in C*.
        if (nd.kind == ReKind::Concat &&
            nd.a != kReAllChar &&
            derive_.node(nd.a).kind == ReKind::CharClass &&
            derive_.node(nd.b).kind == ReKind::Star &&
            derive_.node(nd.b).a == nd.a) {
            return nd.b;
        }
        // C* ++ D ++ C* with D subset C (e.g. [0-9]* [1-9] [0-9]* from str.to_int(s) > 0)
        // implies every factor is in C*.
        if (nd.kind == ReKind::Concat) {
            ReId s1 = nd.a, rest = nd.b;
            if (s1 != kReAll && s1 < derive_.num_nodes() &&
                derive_.node(s1).kind == ReKind::Star &&
                derive_.node(s1).a != kReAllChar &&
                derive_.node(derive_.node(s1).a).kind == ReKind::CharClass &&
                rest < derive_.num_nodes() &&
                derive_.node(rest).kind == ReKind::Concat &&
                derive_.node(rest).b == s1 &&
                derive_.node(rest).a < derive_.num_nodes() &&
                derive_.node(derive_.node(rest).a).kind == ReKind::CharClass) {
                const CharSet& cs_c = derive_.node(derive_.node(s1).a).chars;
                const CharSet& cs_d = derive_.node(derive_.node(rest).a).chars;
                if (is_subset_charset(cs_d, cs_c)) return s1;
            }
        }
        return kInvalidRe;
    };

    // Pre-index str.substr / str.at applications by their base string EQC so factor-closed
    // CharClass* facts propagate onto substrings BEFORE str.substr/str.at are even reduced!
    std::unordered_map<CCTerm*, std::vector<CCAppTerm*>> substr_children;
    for (CCAppTerm* app : state_.extf_terms()) {
        if (!app || !app->flat_term() || !app->flat_term()->is_application()) continue;
        std::string_view fn = app->func()->name();
        if ((fn == smtlib::STR_SUBSTR && app->num_args() == 3) ||
            (fn == smtlib::STR_AT && app->num_args() == 2)) {
            if (app->arg(0)) {
                substr_children[app->arg(0)->rep()].push_back(app);
            }
        }
    }

    auto push_star = [&](CCTerm* rep, ReId star_rid, std::vector<Literal> exp) {
        uint64_t key = (static_cast<uint64_t>(rep->id()) << 32) | star_rid;
        if (star_seen.insert(key).second) {
            star_work.push_back({rep, star_rid, std::move(exp)});
        }
    };

    for (CCTerm* rep : state_.string_eqcs()) {
        const EqcInfo* info = state_.get_eqc_info(rep);
        if (!info || info->memberships.empty()) continue;

        auto& cmems = eqc_mems[rep];
        cmems.reserve(info->memberships.size());
        for (const auto& m : info->memberships) {
            CompiledMem cm;
            cm.mem = &m;
            cm.resolved_re = resolve_regex_term(m.re_term, cm.re_exp, use_nf);
            cm.raw_rid = derive_.compile(cm.resolved_re);
            if (cm.raw_rid != kInvalidRe) {
                cm.eff_rid = m.polarity ? cm.raw_rid : derive_.mk_comp(cm.raw_rid);
            }
            if (cm.eff_rid != kInvalidRe && cm.eff_rid != kReAll) {
                std::vector<Literal> fexp = {m.lit};
                if (m.str_term != rep) state_.explain_eq(m.str_term, rep, fexp);
                fexp.insert(fexp.end(), cm.re_exp.begin(), cm.re_exp.end());
                eqc_facts[rep].push_back({cm.eff_rid, fexp});
                ReId star_rid = extract_charclass_star(cm.eff_rid);
                if (star_rid != kInvalidRe) {
                    push_star(rep, star_rid, std::move(fexp));
                }
            }
            cmems.push_back(std::move(cm));
        }
    }

    // 2. Transitive factor-closed projection: if `rep in C*` and `rep == c_0 ++ ... ++ c_{k-1}`,
    //    then every factor `c_i` is ALSO in `C*`!
    while (!star_work.empty()) {
        StarProj sp = std::move(star_work.front());
        star_work.pop_front();
        const EqcInfo* info = state_.get_eqc_info(sp.rep);
        if (!info) continue;

        auto project_component = [&](CCTerm* comp_cc, const std::vector<Literal>& base_exp) -> Clause* {
            if (!comp_cc) return nullptr;
            Term* ct = comp_cc->flat_term();
            if (StringState::is_string_const(ct)) {
                UString u = from_utf8(ct->as_const()->raw_string());
                if (!derive_.matches(u, sp.star_rid)) {
                    return state_.emit_conflict(base_exp);
                }
                return nullptr;
            }
            CCTerm* crep = comp_cc->rep();
            if (Term* cval = state_.get_const_eqc(crep)) {
                UString u = from_utf8(cval->as_const()->raw_string());
                if (!derive_.matches(u, sp.star_rid)) {
                    std::vector<Literal> conf = base_exp;
                    state_.explain_const_eqc(comp_cc, conf);
                    return state_.emit_conflict(conf);
                }
                return nullptr;
            }
            std::vector<Literal> cexp = base_exp;
            if (comp_cc != crep) state_.explain_eq(comp_cc, crep, cexp);
            // Check immediate conflict between projected C* and any active membership on `crep`
            // (e.g. `x in [0-9]+` projected onto `substr(x, 1, 3)` conflicts with `prefixof("-", substr)`!).
            if (auto mit = eqc_mems.find(crep); mit != eqc_mems.end()) {
                for (const auto& cm : mit->second) {
                    if (cm.eff_rid == kInvalidRe || cm.eff_rid == kReAll) continue;
                    ReId inter = derive_.mk_inter(sp.star_rid, cm.eff_rid);
                    if (derive_.is_empty(inter, 512) == true) {
                        std::vector<Literal> conf = cexp;
                        conf.push_back(cm.mem->lit);
                        if (cm.mem->str_term && cm.mem->str_term != crep) {
                            state_.explain_eq(cm.mem->str_term, crep, conf);
                        }
                        conf.insert(conf.end(), cm.re_exp.begin(), cm.re_exp.end());
                        return state_.emit_conflict(conf);
                    }
                }
            }
            uint64_t key = (static_cast<uint64_t>(crep->id()) << 32) | sp.star_rid;
            if (star_seen.insert(key).second) {
                eqc_facts[crep].push_back({sp.star_rid, cexp});
                star_work.push_back({crep, sp.star_rid, std::move(cexp)});
            }
            return nullptr;
        };

        for (CCAppTerm* cat : info->concat_terms) {
            std::vector<Literal> cexp = sp.exp;
            if (cat != sp.rep) state_.explain_eq(sp.rep, cat, cexp);
            for (CCTerm* arg : cat->args()) {
                if (Clause* conf = project_component(arg, cexp)) return conf;
            }
        }
        // Every str.substr(s, i, n) and str.at(s, i) is a factor of `s`, so s in C* => sub in C*!
        if (auto sit = substr_children.find(sp.rep); sit != substr_children.end()) {
            for (CCAppTerm* sub_app : sit->second) {
                std::vector<Literal> sexp = sp.exp;
                if (sub_app->arg(0) != sp.rep) {
                    state_.explain_eq(sp.rep, sub_app->arg(0), sexp);
                }
                if (Clause* conf = project_component(sub_app, sexp)) return conf;
            }
        }
        if (use_nf) {
            if (const NormalForm* nf = state_.get_normal_form(sp.rep)) {
                std::vector<Literal> nf_exp = sp.exp;
                if (nf->base && nf->base != sp.rep) state_.explain_eq(sp.rep, nf->base, nf_exp);
                nf_exp.insert(nf_exp.end(), nf->exp.begin(), nf->exp.end());
                for (Term* comp : nf->components) {
                    if (StringState::is_string_const(comp)) {
                        UString u = from_utf8(comp->as_const()->raw_string());
                        if (!derive_.matches(u, sp.star_rid)) {
                            return state_.emit_conflict(nf_exp);
                        }
                    } else if (CCTerm* cc = state_.cc().get_cc_term(comp)) {
                        if (Clause* conf = project_component(cc, nf_exp)) return conf;
                    }
                }
            }
        }
    }

    // 2a. Eager CharClass* predicate refutation:
    //     If `s in C*` (including projected onto str.substr / str.at) and an active positive
    //     str.prefixof(p, s) / str.suffixof(p, s) / str.contains(s, p) has constant `p`
    //     containing any character outside C, emit an immediate conflict!
    for (const ActivePred& ap : state_.active_preds()) {
        if (!ap.polarity || !ap.term || !ap.cc_app || ap.cc_app->num_args() != 2) continue;
        std::string_view fn = ap.term->function()->name();
        CCTerm* str_arg = nullptr;
        CCTerm* pat_arg = nullptr;
        if (fn == smtlib::STR_PREFIXOF || fn == smtlib::STR_SUFFIXOF) {
            pat_arg = ap.cc_app->arg(0);
            str_arg = ap.cc_app->arg(1);
        } else if (fn == smtlib::STR_CONTAINS) {
            str_arg = ap.cc_app->arg(0);
            pat_arg = ap.cc_app->arg(1);
        } else {
            continue;
        }
        auto fit = eqc_facts.find(str_arg->rep());
        if (fit == eqc_facts.end()) continue;
        std::vector<Literal> pexp;
        Term* pc = state_.explain_const_eqc(pat_arg, pexp);
        if (!pc) continue;
        UString up = from_utf8(pc->as_const()->raw_string());
        if (up.empty()) continue;

        for (const auto& f : fit->second) {
            ReId star_rid = extract_charclass_star(f.rid);
            if (star_rid == kInvalidRe) continue;
            if (!derive_.matches(up, star_rid)) {
                std::vector<Literal> conf = f.exp;
                conf.push_back(ap.lit);
                conf.insert(conf.end(), pexp.begin(), pexp.end());
                if (str_arg != str_arg->rep()) {
                    state_.explain_eq(str_arg, str_arg->rep(), conf);
                }
                return state_.emit_conflict(conf);
            }
        }
    }

    // 2b. Propagate CharClass* character-code LIA bounds to any EQC that has an active
    //     str.to_code term: `crep in C* /\ len(crep) == 1 => to_code(crep) in C`!
    //     (E.g. `x in [0-1]+`, `A = str.at(x, i)` => `48 <= to_code(A) <= 49`, immediately
    //      pruning impossible digit values in add_binary / addStrings / restoreIpAddresses!)
    for (CCTerm* crep : state_.string_eqcs()) {
        const EqcInfo* info = state_.get_eqc_info(crep);
        if (!info || !info->code_term || !info->code_arg) continue;
        auto fit = eqc_facts.find(crep);
        if (fit == eqc_facts.end()) continue;
        for (const auto& f : fit->second) {
            ReId star_rid = extract_charclass_star(f.rid);
            if (star_rid == kInvalidRe) continue;
            const ReNode& snd = derive_.node(star_rid);
            if (snd.kind != ReKind::Star || derive_.node(snd.a).kind != ReKind::CharClass) continue;
            const CharSet& cs = derive_.node(snd.a).chars;
            if (cs.empty() || cs.is_full() || cs.intervals().size() > 4) continue;
            Term* arg_t = info->code_arg->flat_term();
            Term* cs_c = mk_charset_constraint(arg_t, cs);
            if (cs_c == state_.th().true_term()) continue;
            std::vector<Literal> lexp = f.exp;
            if (info->code_arg != crep) state_.explain_eq(crep, info->code_arg, lexp);
            LenBounds lb = state_.get_len_bounds(crep);
            Term* concl = nullptr;
            if (lb.has_lb && lb.has_ub && lb.lb == BigInt(1) && lb.ub == BigInt(1)) {
                lexp.insert(lexp.end(), lb.lb_reasons.begin(), lb.lb_reasons.end());
                lexp.insert(lexp.end(), lb.ub_reasons.begin(), lb.ub_reasons.end());
                concl = cs_c;
            } else {
                Term* len1 = state_.th().mk_eq(state_.mk_len(arg_t), state_.mk_int(1));
                concl = state_.th().mk_implies(len1, cs_c);
            }
            state_.emit_lemma(lexp, concl, /*is_split=*/false);
            if (state_.has_conflict()) return state_.take_conflict();
        }
    }

    // Build per-EQC combined known regex (excluding `rep` itself when evaluating `rep`'s concat).
    auto get_eqc_known_re = [&](CCTerm* crep, std::vector<Literal>& out_exp) -> ReId {
        if (Term* cval = state_.get_const_eqc(crep)) {
            state_.explain_const_eqc(crep, out_exp);
            return derive_.mk_string(from_utf8(cval->as_const()->raw_string()));
        }
        auto it = eqc_facts.find(crep);
        if (it == eqc_facts.end() || it->second.empty()) return kReAll;
        std::vector<ReId> rids;
        rids.reserve(it->second.size());
        for (const auto& f : it->second) {
            rids.push_back(f.rid);
            out_exp.insert(out_exp.end(), f.exp.begin(), f.exp.end());
        }
        return derive_.mk_inter(rids);
    };

    // Helper: recursively flatten nested str.++ CCAppTerms into leaf CCTerms.
    std::function<void(CCTerm*, std::vector<CCTerm*>&,
                       std::unordered_set<CCTerm*>&, uint32_t)> flatten_cc_concat =
        [&](CCTerm* t, std::vector<CCTerm*>& out_args,
            std::unordered_set<CCTerm*>& visiting, uint32_t depth) {
            if (!t || depth > 32) {
                if (t) out_args.push_back(t);
                return;
            }
            if (t->is_app() && !t->as_app()->func()->is_uninterpreted() &&
                t->as_app()->func()->name() == smtlib::STR_CONCAT &&
                visiting.insert(t->rep()).second) {
                for (CCTerm* a : t->as_app()->args()) {
                    flatten_cc_concat(a, out_args, visiting, depth + 1);
                }
                visiting.erase(t->rep());
                return;
            }
            out_args.push_back(t);
        };

    // 3. For each EQC with active ground memberships and a concat/NF decomposition,
    //    check whether the component-derived language R_nf conflicts with any membership on `rep`.
    for (const auto& [rep, cmems] : eqc_mems) {
        const EqcInfo* info = state_.get_eqc_info(rep);
        if (!info) continue;

        auto check_components = [&](const std::vector<CCTerm*>& comps,
                                    const std::vector<Term*>& term_comps,
                                    CCTerm* base_term,
                                    const std::vector<Literal>& decomp_exp) -> Clause* {
            std::vector<ReId> part_rids;
            std::vector<Literal> comp_exp;
            bool any_nontrivial = false;

            if (!comps.empty()) {
                part_rids.reserve(comps.size());
                for (CCTerm* c : comps) {
                    if (!c) { part_rids.push_back(kReAll); continue; }
                    if (StringState::is_string_const(c->flat_term())) {
                        part_rids.push_back(derive_.mk_string(from_utf8(c->flat_term()->as_const()->raw_string())));
                        any_nontrivial = true;
                        continue;
                    }
                    CCTerm* cr = c->rep();
                    if (cr == rep) { part_rids.push_back(kReAll); continue; }
                    std::vector<Literal> cexp;
                    ReId rid = get_eqc_known_re(cr, cexp);
                    if (rid != kReAll) {
                        any_nontrivial = true;
                        if (c != cr) state_.explain_eq(c, cr, comp_exp);
                        comp_exp.insert(comp_exp.end(), cexp.begin(), cexp.end());
                    }
                    part_rids.push_back(rid);
                }
            } else {
                part_rids.reserve(term_comps.size());
                for (Term* t : term_comps) {
                    if (!t) { part_rids.push_back(kReAll); continue; }
                    if (StringState::is_string_const(t)) {
                        part_rids.push_back(derive_.mk_string(from_utf8(t->as_const()->raw_string())));
                        any_nontrivial = true;
                        continue;
                    }
                    CCTerm* c = state_.cc().get_cc_term(t);
                    if (!c || c->rep() == rep) { part_rids.push_back(kReAll); continue; }
                    CCTerm* cr = c->rep();
                    std::vector<Literal> cexp;
                    ReId rid = get_eqc_known_re(cr, cexp);
                    if (rid != kReAll) {
                        any_nontrivial = true;
                        if (c != cr) state_.explain_eq(c, cr, comp_exp);
                        comp_exp.insert(comp_exp.end(), cexp.begin(), cexp.end());
                    }
                    part_rids.push_back(rid);
                }
            }

            if (!any_nontrivial) return nullptr;
            ReId r_nf = derive_.mk_concat(part_rids);
            if (r_nf == kReAll) return nullptr;

            for (const auto& cm : cmems) {
                if (cm.eff_rid == kInvalidRe || cm.eff_rid == kReAll) continue;
                const bool already_red = is_mem_reduced(*cm.mem);
                ReId inter = derive_.mk_inter(r_nf, cm.eff_rid);
                if (derive_.is_empty(inter, already_red ? 128 : 2048) == true) {
                    std::vector<Literal> conf = {cm.mem->lit};
                    conf.insert(conf.end(), cm.re_exp.begin(), cm.re_exp.end());
                    if (base_term && cm.mem->str_term != base_term) {
                        state_.explain_eq(cm.mem->str_term, base_term, conf);
                    }
                    conf.insert(conf.end(), decomp_exp.begin(), decomp_exp.end());
                    conf.insert(conf.end(), comp_exp.begin(), comp_exp.end());
                    return state_.emit_conflict(conf);
                }
            }
            return nullptr;
        };

        for (CCAppTerm* cat : info->concat_terms) {
            std::vector<CCTerm*> flat_args;
            std::unordered_set<CCTerm*> visiting;
            flatten_cc_concat(cat, flat_args, visiting, 0);
            if (flat_args.size() >= 2) {
                if (Clause* conf = check_components(flat_args, {}, cat, {})) return conf;
            }
        }
        if (use_nf) {
            if (const NormalForm* nf = state_.get_normal_form(rep);
                nf && nf->components.size() >= 2) {
                if (Clause* conf = check_components({}, nf->components, nf->base, nf->exp)) {
                    return conf;
                }
            }
        }
    }

    return nullptr;
}

// ---------------------------------------------------------------------------
// Full Regular Expression Membership Solving (Normal Forms + Unfolding)
// ---------------------------------------------------------------------------

Clause* RegExpSolver::unfold_ground_eqc(
    CCTerm* rep, ReId r_all,
    const std::vector<Literal>& all_exp,
    const std::vector<const ActiveMembership*>& to_mark) {
    Theory& th = state_.th();
    Term* x_term = rep->flat_term();

    // Direct singleton-string shortcut (no Skolem variables needed!)
    if (auto single = derive_.as_singleton_string(r_all)) {
        Term* lit_t = state_.mk_string_const_utf8(to_utf8(*single));
        state_.emit_lemma(all_exp, th.mk_eq(x_term, lit_t), /*is_split=*/false);
        for (const auto* m : to_mark) state_.mark_reduced_sat(mem_red_key(*m));
        return state_.has_conflict() ? state_.take_conflict() : nullptr;
    }

    // Structural Concat unfolding (cvc5 RE_UNFOLD_POS_CONCAT):
    // When r_all is a positive Concat containing Sigma*, a non-tail Star, a large Loop,
    // or a multi-char literal (e.g. `.* ++ "<SCRIPT" ++ .*`, `(a|z)* ++ "b"`), decompose
    // directly into `x = seg_0 ++ ... ++ seg_{k-1}` instead of 1-char self-loop peeling!
    if (derive_.node(r_all).kind == ReKind::Concat) {
        std::vector<ReId> spine;
        ReId cur = r_all;
        while (derive_.node(cur).kind == ReKind::Concat) {
            spine.push_back(derive_.node(cur).a);
            cur = derive_.node(cur).b;
        }
        spine.push_back(cur);

        struct Seg {
            bool is_lit = false;
            UString lit;
            ReId re = kInvalidRe;
        };
        std::vector<Seg> segs;
        UString pending_lit;
        auto flush_lit = [&]() {
            if (!pending_lit.empty()) {
                segs.push_back({true, std::move(pending_lit), kInvalidRe});
                pending_lit = UString{};
            }
        };
        for (ReId f : spine) {
            const ReNode& fnd = derive_.node(f);
            if (f == kReEps) continue;
            if (fnd.kind == ReKind::CharClass && fnd.chars.is_singleton()) {
                pending_lit.push_back(*fnd.chars.min_char());
            } else {
                flush_lit();
                segs.push_back({false, {}, f});
            }
        }
        flush_lit();

        bool worth_concat_unfold = false;
        bool has_large_loop = false;
        if (segs.size() >= 2) {
            for (size_t i = 0; i < segs.size(); ++i) {
                if (segs[i].is_lit) {
                    if (segs[i].lit.size() >= 2) { worth_concat_unfold = true; }
                } else {
                    const ReNode& snd = derive_.node(segs[i].re);
                    if (snd.kind == ReKind::Loop && snd.hi > 4) {
                        worth_concat_unfold = true;
                        has_large_loop = true;
                    } else if (segs[i].re == kReAll ||
                               (snd.kind == ReKind::Star && i + 1 < segs.size())) {
                        worth_concat_unfold = true;
                    }
                }
            }
        }

        // Guard: on tiny length-bounded EQCs (e.g. len(x) <= 16 with 4+ segments
        // and indexof constraints), 1-char derivative unfolding avoids multi-Skolem Nielsen blowup.
        if (worth_concat_unfold && !has_large_loop && segs.size() >= 4) {
            LenBounds lb = state_.get_len_bounds(rep);
            if (lb.has_ub && lb.ub <= BigInt(16)) {
                worth_concat_unfold = false;
            }
        }

        if (worth_concat_unfold) {
            std::vector<Term*> cat_parts;
            std::vector<Term*> conjs;
            cat_parts.reserve(segs.size());
            conjs.reserve(segs.size() + 1);
            Term* r_id_t = state_.mk_int(static_cast<int64_t>(r_all));
            for (size_t i = 0; i < segs.size(); ++i) {
                if (segs[i].is_lit) {
                    cat_parts.push_back(state_.mk_string_const_utf8(to_utf8(segs[i].lit)));
                } else {
                    Term* key[3] = {x_term, r_id_t, state_.mk_int(static_cast<int64_t>(i))};
                    Term* sk = state_.get_or_create_skolem("re_gcat", key, state_.string_sort());
                    state_.register_skolem_parent(sk, rep);
                    cat_parts.push_back(sk);
                    if (segs[i].re != kReAll) {
                        conjs.push_back(state_.mk_in_re(sk, derive_.to_term(segs[i].re, th)));
                    }
                }
            }
            conjs.insert(conjs.begin(), th.mk_eq(x_term, state_.mk_concat(cat_parts)));
            Term* concl = conjs.size() == 1 ? conjs[0] : th.mk_and(conjs);
            state_.emit_lemma(all_exp, concl, /*is_split=*/true);
            for (const auto* m : to_mark) state_.mark_reduced_sat(mem_red_key(*m));
            return state_.has_conflict() ? state_.take_conflict() : nullptr;
        }
    }

    ReTransitionListPtr trs = derive_.transitions_shared(r_all);

    std::vector<ReTransition> live;
    live.reserve(trs->size());
    for (const auto& tr : *trs) {
        if (tr.target == kReNone) continue;
        // Drop provably-empty derivative states to avoid dead branches!
        if (derive_.is_empty(tr.target, 256) == true) continue;
        live.push_back(tr);
    }

    const bool nullable = derive_.is_nullable(r_all);
    if (!nullable && live.empty()) {
        return state_.emit_conflict(all_exp);
    }

    // Lazily allocate shared head-character and tail Skolems for `x_term`.
    Term* hd_sk = nullptr;
    Term* tl_sk = nullptr;
    auto get_hd = [&]() -> Term* {
        if (!hd_sk) {
            Term* key[1] = {x_term};
            hd_sk = state_.get_or_create_skolem("re_hd", key, state_.string_sort());
            state_.register_skolem_parent(hd_sk, rep);
        }
        return hd_sk;
    };
    auto get_tl = [&]() -> Term* {
        if (!tl_sk) {
            Term* key[1] = {x_term};
            tl_sk = state_.get_or_create_skolem("re_tl", key, state_.string_sort());
            state_.register_skolem_parent(tl_sk, rep);
        }
        return tl_sk;
    };

    std::vector<Term*> disjs;
    disjs.reserve(live.size() + (nullable ? 1 : 0));

    if (nullable) {
        disjs.push_back(th.mk_eq(x_term, state_.mk_empty_string()));
    }

    for (const auto& tr : live) {
        if (tr.chars.is_singleton()) {
            uint32_t cp = *tr.chars.min_char();
            if (tr.target == kReEps) {
                Term* ch_t = state_.mk_string_const_utf8(to_utf8(UString::from_char(cp)));
                disjs.push_back(th.mk_eq(x_term, ch_t));
            } else if (auto tail_s = derive_.as_singleton_string(tr.target)) {
                UString full_s = UString::from_char(cp).concat(*tail_s);
                Term* full_t = state_.mk_string_const_utf8(to_utf8(full_s));
                disjs.push_back(th.mk_eq(x_term, full_t));
            } else {
                Term* ch_t = state_.mk_string_const_utf8(to_utf8(UString::from_char(cp)));
                Term* tl = get_tl();
                Term* eq_t = th.mk_eq(x_term, state_.mk_concat(ch_t, tl));
                if (tr.target == kReAll) {
                    disjs.push_back(eq_t);
                } else {
                    Term* mem_t = state_.mk_in_re(tl, derive_.to_term(tr.target, th));
                    disjs.push_back(th.mk_and(eq_t, mem_t));
                }
            }
        } else if (tr.target == kReEps) {
            Term* len1 = th.mk_eq(state_.mk_len(x_term), state_.mk_int(1));
            Term* cc_t = mk_charset_constraint(x_term, tr.chars);
            disjs.push_back(cc_t == th.true_term() ? len1 : th.mk_and(len1, cc_t));
        } else {
            Term* hd = get_hd();
            Term* tl = get_tl();
            std::vector<Term*> conjs;
            conjs.reserve(4);
            conjs.push_back(th.mk_eq(x_term, state_.mk_concat(hd, tl)));
            conjs.push_back(th.mk_eq(state_.mk_len(hd), state_.mk_int(1)));
            Term* cc_t = mk_charset_constraint(hd, tr.chars);
            if (cc_t != th.true_term()) {
                conjs.push_back(cc_t);
            }
            if (tr.target != kReAll) {
                conjs.push_back(state_.mk_in_re(tl, derive_.to_term(tr.target, th)));
            }
            disjs.push_back(th.mk_and(conjs));
        }
    }

    Term* concl = disjs.size() == 1 ? disjs[0] : th.mk_or(disjs);
    bool is_split = (disjs.size() > 1) || (tl_sk != nullptr);
    state_.emit_lemma(all_exp, concl, is_split);
    for (const auto* m : to_mark) {
        state_.mark_reduced_sat(mem_red_key(*m));
    }
    return state_.has_conflict() ? state_.take_conflict() : nullptr;
}

Clause* RegExpSolver::unfold_symbolic_membership(
    const ActiveMembership& m, Term* resolved_re, const std::vector<Literal>& re_exp) {
    Theory& th = state_.th();
    Term* x_term = m.str_term->flat_term();
    Term* r = strip_annots(resolved_re);

    std::vector<Literal> exp = {m.lit};
    exp.insert(exp.end(), re_exp.begin(), re_exp.end());

    if (!r || !r->is_application()) {
        state_.set_incomplete();
        return nullptr;
    }

    ApplicationTerm* app = r->as_app();
    FunctionSymbol* fs = app->function();
    std::string_view name = fs->name();
    auto params = app->parameters();
    const bool pol = m.polarity;

    auto finish_lemma = [&](Term* concl, bool is_split) -> Clause* {
        state_.emit_lemma(exp, concl, is_split);
        // Key by polarity because `exp` guards only the current polarity `m.lit`!
        Term* rkey = mem_red_key(m);
        if (re_exp.empty()) state_.mark_reduced_global(rkey);
        else state_.mark_reduced_sat(rkey);
        return state_.has_conflict() ? state_.take_conflict() : nullptr;
    };

    if (name == smtlib::RE_NONE || name == smtlib::RE_NOSTR_LEGACY) {
        if (pol) return state_.emit_conflict(exp);
        state_.mark_reduced_sat(mem_red_key(m));
        return nullptr;
    }
    if (name == smtlib::RE_ALL) {
        if (!pol) return state_.emit_conflict(exp);
        state_.mark_reduced_sat(mem_red_key(m));
        return nullptr;
    }
    if (name == smtlib::RE_ALLCHAR) {
        Term* eq1 = th.mk_eq(state_.mk_len(x_term), state_.mk_int(1));
        return finish_lemma(pol ? eq1 : th.mk_not(eq1), false);
    }
    if (name == smtlib::STR_TO_RE || name == smtlib::STR_TO_RE_LEGACY) {
        if (params.size() != 1) { state_.set_incomplete(); return nullptr; }
        Term* eq = th.mk_eq(x_term, params[0]);
        return finish_lemma(pol ? eq : th.mk_not(eq), false);
    }
    if (name == smtlib::RE_RANGE) {
        if (params.size() != 2) { state_.set_incomplete(); return nullptr; }
        Term* a = params[0];
        Term* b = params[1];
        Term* one = state_.mk_int(1);
        Term* c_parts[5] = {
            th.mk_eq(state_.mk_len(a), one),
            th.mk_eq(state_.mk_len(b), one),
            th.mk_eq(state_.mk_len(x_term), one),
            state_.mk_int_le(state_.mk_to_code(a), state_.mk_to_code(x_term)),
            state_.mk_int_le(state_.mk_to_code(x_term), state_.mk_to_code(b)),
        };
        Term* c_cond = th.mk_and(c_parts);
        return finish_lemma(pol ? c_cond : th.mk_not(c_cond), !pol);
    }
    if (name == smtlib::RE_COMP) {
        if (params.size() != 1) { state_.set_incomplete(); return nullptr; }
        Term* sub = state_.mk_in_re(x_term, params[0]);
        return finish_lemma(pol ? th.mk_not(sub) : sub, false);
    }
    if (name == smtlib::RE_UNION) {
        std::vector<Term*> parts;
        parts.reserve(params.size());
        for (Term* p : params) {
            Term* sub = state_.mk_in_re(x_term, p);
            parts.push_back(pol ? sub : th.mk_not(sub));
        }
        Term* concl = pol ? th.mk_or(parts) : th.mk_and(parts);
        return finish_lemma(concl, pol && parts.size() > 1);
    }
    if (name == smtlib::RE_INTER) {
        std::vector<Term*> parts;
        parts.reserve(params.size());
        for (Term* p : params) {
            Term* sub = state_.mk_in_re(x_term, p);
            parts.push_back(pol ? sub : th.mk_not(sub));
        }
        Term* concl = pol ? th.mk_and(parts) : th.mk_or(parts);
        return finish_lemma(concl, !pol && parts.size() > 1);
    }
    if (name == smtlib::RE_DIFF) {
        if (params.size() < 2) { state_.set_incomplete(); return nullptr; }
        std::vector<Term*> parts;
        parts.reserve(params.size());
        Term* first = state_.mk_in_re(x_term, params[0]);
        parts.push_back(pol ? first : th.mk_not(first));
        for (size_t i = 1; i < params.size(); ++i) {
            Term* sub = state_.mk_in_re(x_term, params[i]);
            parts.push_back(pol ? th.mk_not(sub) : sub);
        }
        Term* concl = pol ? th.mk_and(parts) : th.mk_or(parts);
        return finish_lemma(concl, !pol);
    }
    if (name == smtlib::RE_OPT) {
        if (params.size() != 1) { state_.set_incomplete(); return nullptr; }
        Term* emp = th.mk_eq(x_term, state_.mk_empty_string());
        Term* sub = state_.mk_in_re(x_term, params[0]);
        Term* concl = pol ? th.mk_or(emp, sub) : th.mk_and(th.mk_not(emp), th.mk_not(sub));
        return finish_lemma(concl, pol);
    }
    if (pol && name == smtlib::RE_CONCAT) {
        std::vector<Term*> rparts;
        flatten_re_concat(r, rparts);
        if (rparts.empty()) {
            return finish_lemma(th.mk_eq(x_term, state_.mk_empty_string()), false);
        }
        if (rparts.size() == 1) {
            return finish_lemma(state_.mk_in_re(x_term, rparts[0]), false);
        }
        std::vector<Term*> sks;
        std::vector<Term*> conjs;
        sks.reserve(rparts.size());
        conjs.reserve(rparts.size() + 1);
        for (size_t i = 0; i < rparts.size(); ++i) {
            Term* key[3] = {x_term, r, state_.mk_int(static_cast<int64_t>(i))};
            Term* sk = state_.get_or_create_skolem("re_cat", key, state_.string_sort());
            state_.register_skolem_parent(sk, m.str_term->rep());
            sks.push_back(sk);
        }
        conjs.push_back(th.mk_eq(x_term, state_.mk_concat(sks)));
        for (size_t i = 0; i < rparts.size(); ++i) {
            conjs.push_back(state_.mk_in_re(sks[i], rparts[i]));
        }
        return finish_lemma(th.mk_and(conjs), true);
    }
    if (pol && (name == smtlib::RE_STAR || name == smtlib::RE_PLUS)) {
        if (params.size() != 1) { state_.set_incomplete(); return nullptr; }
        Term* body = params[0];
        Term* key1[2] = {x_term, r};
        Term* k1 = state_.get_or_create_skolem("re_st1", key1, state_.string_sort());
        Term* k2 = state_.get_or_create_skolem("re_st2", key1, state_.string_sort());
        state_.register_skolem_parent(k1, m.str_term->rep());
        state_.register_skolem_parent(k2, m.str_term->rep());

        Term* emp = state_.mk_empty_string();
        Term* single_match = state_.mk_in_re(x_term, body);
        Term* rec_parts[5] = {
            th.mk_eq(x_term, state_.mk_concat(k1, k2)),
            th.mk_not(th.mk_eq(k1, emp)),
            th.mk_not(th.mk_eq(k2, emp)),
            state_.mk_in_re(k1, body),
            state_.mk_in_re(k2, r),
        };
        Term* rec_match = th.mk_and(rec_parts);
        Term* star_parts[3] = {th.mk_eq(x_term, emp), single_match, rec_match};
        Term* concl = (name == smtlib::RE_STAR)
            ? th.mk_or(star_parts)
            : th.mk_or(single_match, rec_match);
        return finish_lemma(concl, true);
    }
    if (name == smtlib::RE_POWER || name == smtlib::RE_LOOP) {
        auto idxs = fs->indices();
        uint32_t lo = 0, hi = 0;
        if (params.size() != 1) { state_.set_incomplete(); return nullptr; }
        if (name == smtlib::RE_POWER) {
            if (idxs.size() != 1 || !parse_u32(idxs[0], lo)) { state_.set_incomplete(); return nullptr; }
            hi = lo;
        } else {
            if (idxs.size() != 2 || !parse_u32(idxs[0], lo) || !parse_u32(idxs[1], hi)) {
                state_.set_incomplete();
                return nullptr;
            }
        }
        if (lo > hi) {
            if (pol) return state_.emit_conflict(exp);
            state_.mark_reduced_sat(mem_red_key(m));
            return nullptr;
        }
        if (hi == 0) {
            Term* eq_emp = th.mk_eq(x_term, state_.mk_empty_string());
            return finish_lemma(pol ? eq_emp : th.mk_not(eq_emp), false);
        }
        if (lo == 1 && hi == 1) {
            Term* sub = state_.mk_in_re(x_term, params[0]);
            return finish_lemma(pol ? sub : th.mk_not(sub), false);
        }
        if (pol) {
            Term* key[2] = {x_term, r};
            Term* k1 = state_.get_or_create_skolem("re_lp1", key, state_.string_sort());
            Term* k2 = state_.get_or_create_skolem("re_lp2", key, state_.string_sort());
            state_.register_skolem_parent(k1, m.str_term->rep());
            state_.register_skolem_parent(k2, m.str_term->rep());

            uint32_t nlo = lo > 0 ? lo - 1 : 0;
            uint32_t nhi = hi - 1;
            std::string s1 = std::to_string(nlo);
            std::string s2 = std::to_string(nhi);
            std::string_view nidx[2] = {s1, s2};
            Term* rargs[1] = {params[0]};
            Term* emp_arg[1] = {state_.mk_empty_string()};
            Term* tail_re = (nlo == 0 && nhi == 0)
                ? th.term(smtlib::STR_TO_RE, emp_arg)
                : th.term(smtlib::RE_LOOP, nidx, th.get_reglan_sort(), rargs);

            Term* step_parts[3] = {
                th.mk_eq(x_term, state_.mk_concat(k1, k2)),
                state_.mk_in_re(k1, params[0]),
                state_.mk_in_re(k2, tail_re),
            };
            Term* step = th.mk_and(step_parts);
            Term* concl = (lo == 0)
                ? th.mk_or(th.mk_eq(x_term, state_.mk_empty_string()), step)
                : step;
            return finish_lemma(concl, true);
        }
    }

    // Negative symbolic concat/star/loop without ground reduction cannot be finitely unfolded in general.
    state_.set_incomplete();
    return nullptr;
}

Clause* RegExpSolver::check_memberships() {
    if (state_.active_memberships().empty()) return nullptr;

    // 0. Re-check eager conflicts & length abstraction with up-to-date CoreSolver/LinAr state.
    if (Clause* conf = check_memberships_eager()) {
        return conf;
    }
    if (state_.sent_lemma()) {
        return nullptr;
    }

    // 0b. Check NF-aware factor-closed Star(CharClass) projection & concat regex conflicts.
    if (Clause* conf = check_concat_regex_conflicts(/*use_nf=*/true)) {
        return conf;
    }

    // 1. Evaluate and advance active memberships over CoreSolver normal forms.
    for (CCTerm* rep : state_.string_eqcs()) {
        EqcInfo* info = state_.get_eqc_info(rep);
        if (!info || info->memberships.empty()) continue;

        const NormalForm* nf = state_.get_normal_form(rep);
        if (!nf) continue;

        // Batched Case 1b-star: for a multi-component NormalForm `c_0 ++ ... ++ c_{k-1}`,
        // factor-closed `CharClass*` (and `CharClass+`) memberships decompose EXACTLY across
        // components WITHOUT character-by-character derivative unfolding!
        //   c_0 ++ ... ++ c_{k-1} in C*  <=>  /\_{i} (c_i in C*)
        //   c_0 ++ ... ++ c_{k-1} in C+  <=>  (len >= 1) /\ /\_{i} (c_i in C*)
        // Intersecting all such memberships on `rep` first collapses N negative single-char
        // `~contains` constraints into ONE single `CharClass*` membership per component!
        if (nf->components.size() >= 2) {
            struct StarItem {
                const ActiveMembership* mem = nullptr;
                ReId star_rid = kInvalidRe;
                bool needs_nonempty = false;
                std::vector<Literal> re_exp;
            };
            std::vector<StarItem> star_items;
            for (const auto& m : info->memberships) {
                if (is_mem_reduced(m)) continue;
                std::vector<Literal> re_exp;
                Term* res_re = resolve_regex_term(m.re_term, re_exp, /*use_nf=*/true);
                ReId raw_rid = derive_.compile(res_re);
                if (raw_rid == kInvalidRe) continue;
                ReId eff_rid = m.polarity ? raw_rid : derive_.mk_comp(raw_rid);
                if (eff_rid == kReAll || eff_rid == kReNone || eff_rid >= derive_.num_nodes()) continue;
                const ReNode& nd = derive_.node(eff_rid);
                ReId srid = kInvalidRe;
                bool need_ne = false;
                if (nd.kind == ReKind::Star && nd.a != kReAllChar &&
                    derive_.node(nd.a).kind == ReKind::CharClass) {
                    srid = eff_rid;
                } else if (nd.kind == ReKind::Concat && nd.a != kReAllChar &&
                           derive_.node(nd.a).kind == ReKind::CharClass &&
                           derive_.node(nd.b).kind == ReKind::Star &&
                           derive_.node(nd.b).a == nd.a) {
                    srid = nd.b;
                    need_ne = true;
                }
                if (srid != kInvalidRe) {
                    star_items.push_back({&m, srid, need_ne, std::move(re_exp)});
                }
            }
            if (!star_items.empty()) {
                std::vector<ReId> sids;
                sids.reserve(star_items.size());
                std::vector<Literal> sexps;
                bool any_need_ne = false;
                for (const auto& si : star_items) {
                    sids.push_back(si.star_rid);
                    if (si.needs_nonempty) any_need_ne = true;
                    sexps.push_back(si.mem->lit);
                    sexps.insert(sexps.end(), si.re_exp.begin(), si.re_exp.end());
                    if (nf->base && si.mem->str_term != nf->base) {
                        state_.explain_eq(si.mem->str_term, nf->base, sexps);
                    }
                }
                sexps.insert(sexps.end(), nf->exp.begin(), nf->exp.end());
                ReId combined_star = derive_.mk_inter(sids);
                // Check all constant components first (catches immediate conflicts cleanly).
                bool has_nonempty_const = false;
                for (Term* comp : nf->components) {
                    if (StringState::is_string_const(comp)) {
                        UString uc = from_utf8(comp->as_const()->raw_string());
                        if (!uc.empty()) has_nonempty_const = true;
                        if (!derive_.matches(uc, combined_star)) {
                            return state_.emit_conflict(sexps);
                        }
                    }
                }
                std::vector<Term*> conjs;
                if (any_need_ne && !has_nonempty_const) {
                    conjs.push_back(state_.mk_int_ge(state_.mk_len(rep->flat_term()), state_.mk_int(1)));
                }
                if (combined_star == kReEps) {
                    Term* emp = state_.mk_empty_string();
                    for (Term* comp : nf->components) {
                        if (!StringState::is_string_const(comp)) {
                            conjs.push_back(state_.th().mk_eq(comp, emp));
                        }
                    }
                } else if (combined_star != kReAll) {
                    Term* star_term = derive_.to_term(combined_star, state_.th());
                    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_comp;
                    for (Term* comp : nf->components) {
                        if (!StringState::is_string_const(comp) && seen_comp.insert(comp).second) {
                            conjs.push_back(state_.mk_in_re(comp, star_term));
                        }
                    }
                }
                if (!conjs.empty()) {
                    Term* concl = (conjs.size() == 1) ? conjs[0] : state_.th().mk_and(conjs);
                    state_.emit_lemma(sexps, concl, /*is_split=*/false);
                    if (state_.has_conflict()) return state_.take_conflict();
                }
                for (const auto& si : star_items) {
                    state_.mark_reduced_sat(mem_red_key(*si.mem));
                }
            }

            // Factor-closed character-avoidance shortcut for composite EQCs with multi-char
            // negative substring memberships `~(c_0 ++ ... ++ c_{k-1} in .* W .*)` (|W| >= 2,
            // e.g. `~contains(s, ".sock")`). Emits the 100% sound tautology split
            // `(rep in [^ch]*) \/ ~(rep in [^ch]*)` (preferring TRUE) for a char `ch` of `W`
            // absent from all constant components of `nf`. On the TRUE branch, Step 3 immediately
            // subsumes `~(rep in .* W .*)` and Batched Case 1b-star projects `[^ch]*` across
            // components with zero character-by-character unfolding; on FALSE, CDCL falls back
            // cleanly to full derivative unfolding!
            if (!state_.sent_lemma()) {
                auto extract_forbidden_word = [&](Term* re_t, UString& out_w) -> bool {
                    Term* rr = strip_annots(re_t);
                    if (app_name(rr) != smtlib::RE_CONCAT) return false;
                    std::vector<Term*> parts;
                    flatten_re_concat(rr, parts);
                    if (parts.size() != 3) return false;
                    if (app_name(strip_annots(parts[0])) != smtlib::RE_ALL ||
                        app_name(strip_annots(parts[2])) != smtlib::RE_ALL) {
                        return false;
                    }
                    Term* mid = strip_annots(parts[1]);
                    if (!is_to_re_term(mid) || mid->as_app()->num_params() != 1) return false;
                    Term* w_t = strip_annots(mid->as_app()->param(0));
                    if (!StringState::is_string_const(w_t)) return false;
                    out_w = from_utf8(w_t->as_const()->raw_string());
                    return out_w.size() >= 2 && out_w.size() <= 32;
                };

                std::unordered_set<uint32_t> const_chars;
                for (Term* comp : nf->components) {
                    if (StringState::is_string_const(comp)) {
                        UString uc = from_utf8(comp->as_const()->raw_string());
                        for (uint32_t cp : uc) const_chars.insert(cp);
                    }
                }

                for (const auto& m : info->memberships) {
                    if (m.polarity) continue;
                    if (is_mem_reduced(m)) continue;
                    std::vector<Literal> re_exp;
                    Term* res_re = resolve_regex_term(m.re_term, re_exp, /*use_nf=*/true);
                    UString w;
                    if (!extract_forbidden_word(res_re, w)) continue;

                    // Deduplicate candidate chars of `w` not present in any constant component,
                    // prioritizing punctuation/rare chars first (e.g. '.' in ".sock").
                    std::vector<uint32_t> cand_cps;
                    std::unordered_set<uint32_t> seen_cp;
                    for (uint32_t cp : w) {
                        if (!const_chars.count(cp) && seen_cp.insert(cp).second) {
                            cand_cps.push_back(cp);
                        }
                    }
                    std::stable_sort(cand_cps.begin(), cand_cps.end(), [](uint32_t a, uint32_t b) {
                        auto is_alnum = [](uint32_t c) {
                            return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9');
                        };
                        return !is_alnum(a) && is_alnum(b);
                    });

                    for (uint32_t ch : cand_cps) {
                        ReId avoid_rid = derive_.mk_star(
                            derive_.mk_char_class(CharSet::singleton(ch).complement()));
                        Term* avoid_re = derive_.to_term(avoid_rid, state_.th());
                        Term* avoid_mem = state_.mk_in_re(rep->flat_term(), avoid_re);
                        Literal lit = state_.clausifier().find_literal(avoid_mem);
                        if (!lit.is_null() && state_.engine().is_false(lit)) {
                            continue; // Already tried avoiding `ch` and refuted; try next char!
                        }
                        if (!lit.is_null() && state_.engine().is_true(lit)) {
                            break; // Already active (will be subsumed on next check)
                        }
                        Term* taut = state_.th().mk_or(avoid_mem, state_.th().mk_not(avoid_mem));
                        if (state_.emit_global_lemma(taut, /*is_split=*/true)) {
                            Literal alit = state_.clausifier().find_literal(avoid_mem);
                            if (!alit.is_null() && state_.engine().is_undecided(alit)) {
                                state_.engine().set_preferred_sign(alit.get_atom(), alit.is_negated());
                                state_.engine().bump_atom_activity(alit.get_atom());
                                state_.suggest_decision_term(avoid_mem);
                            }
                            if (state_.has_conflict()) return state_.take_conflict();
                            return nullptr;
                        }
                    }
                }
            }
        }

        // Batched Case 1b: when `nf` has >= 2 components starting with a concrete constant
        // prefix `s_head`, intersect all unreduced ground memberships on `rep`, differentiate
        // ONCE by `s_head`, and emit a single combined membership on `tail` instead of
        // duplicating N separate negative-contains memberships on every tail step!
        if (nf->components.size() >= 2 && StringState::is_string_const(nf->components[0])) {
            UString s_head = from_utf8(nf->components[0]->as_const()->raw_string());
            struct BatchItem {
                const ActiveMembership* mem = nullptr;
                ReId eff_rid = kInvalidRe;
                std::vector<Literal> re_exp;
            };
            std::vector<BatchItem> batch;
            batch.reserve(info->memberships.size());
            for (const auto& m : info->memberships) {
                if (is_mem_reduced(m)) continue;
                std::vector<Literal> re_exp;
                Term* res_re = resolve_regex_term(m.re_term, re_exp, /*use_nf=*/true);
                ReId raw_rid = derive_.compile(res_re);
                if (raw_rid == kInvalidRe) continue;
                ReId eff_rid = m.polarity ? raw_rid : derive_.mk_comp(raw_rid);
                // First check single-membership derivative for minimal conflict / instant entailment.
                ReId d_single = derive_.derive_word(eff_rid, s_head);
                if (d_single == kReNone || derive_.is_empty(d_single, 2048) == true) {
                    std::vector<Literal> exp = {m.lit};
                    exp.insert(exp.end(), re_exp.begin(), re_exp.end());
                    if (nf->base && m.str_term != nf->base) {
                        state_.explain_eq(m.str_term, nf->base, exp);
                    }
                    exp.insert(exp.end(), nf->exp.begin(), nf->exp.end());
                    return state_.emit_conflict(exp);
                }
                if (d_single == kReAll) {
                    state_.mark_reduced_sat(mem_red_key(m));
                    continue;
                }
                batch.push_back({&m, eff_rid, std::move(re_exp)});
            }
            if (batch.size() >= 2) {
                std::vector<ReId> effs;
                effs.reserve(batch.size());
                std::vector<Literal> batch_exp;
                for (const auto& b : batch) {
                    effs.push_back(b.eff_rid);
                    batch_exp.push_back(b.mem->lit);
                    batch_exp.insert(batch_exp.end(), b.re_exp.begin(), b.re_exp.end());
                    if (nf->base && b.mem->str_term != nf->base) {
                        state_.explain_eq(b.mem->str_term, nf->base, batch_exp);
                    }
                }
                batch_exp.insert(batch_exp.end(), nf->exp.begin(), nf->exp.end());
                ReId r_all = derive_.mk_inter(effs);
                ReId d_all = derive_.derive_word(r_all, s_head);
                if (d_all == kReNone || derive_.is_empty(d_all, 2048) == true) {
                    return state_.emit_conflict(batch_exp);
                }
                if (d_all != kReAll) {
                    std::span<Term* const> tail_span(nf->components.data() + 1,
                                                     nf->components.size() - 1);
                    Term* tail = state_.mk_concat(tail_span);
                    Term* next_mem = (derive_.node(d_all).kind == ReKind::Comp)
                        ? state_.th().mk_not(
                              state_.mk_in_re(tail, derive_.to_term(derive_.node(d_all).a, state_.th())))
                        : state_.mk_in_re(tail, derive_.to_term(d_all, state_.th()));
                    state_.emit_lemma(batch_exp, next_mem, /*is_split=*/false);
                    if (state_.has_conflict()) return state_.take_conflict();
                }
                for (const auto& b : batch) {
                    state_.mark_reduced_sat(mem_red_key(*b.mem));
                }
            }
        }

        for (const auto& m : info->memberships) {
            if (is_mem_reduced(m)) continue;

            std::vector<Literal> re_exp;
            Term* res_re = resolve_regex_term(m.re_term, re_exp, /*use_nf=*/true);
            ReId raw_rid = derive_.compile(res_re);

            // Helper building full explanation for `m` + `re_exp` + `nf`.
            auto make_nf_exp = [&]() -> std::vector<Literal> {
                std::vector<Literal> exp = {m.lit};
                exp.insert(exp.end(), re_exp.begin(), re_exp.end());
                if (nf->base && m.str_term != nf->base) {
                    state_.explain_eq(m.str_term, nf->base, exp);
                }
                exp.insert(exp.end(), nf->exp.begin(), nf->exp.end());
                return exp;
            };

            // Case 1a: Empty normal form (rep == "")
            if (nf->is_empty()) {
                std::optional<bool> is_null;
                if (raw_rid != kInvalidRe) is_null = derive_.is_nullable(raw_rid);
                else is_null = syntactic_nullable(res_re);

                if (is_null.has_value()) {
                    if (*is_null != m.polarity) {
                        return state_.emit_conflict(make_nf_exp());
                    }
                    state_.mark_reduced_sat(mem_red_key(m));
                    continue;
                }
            }

            // Case 1b: Ground regex over normal form with concrete string or leading constant prefix
            if (raw_rid != kInvalidRe && !nf->components.empty()) {
                if (nf->components.size() == 1 && StringState::is_string_const(nf->components[0])) {
                    UString s = from_utf8(nf->components[0]->as_const()->raw_string());
                    bool ok = derive_.matches(s, raw_rid);
                    if (ok != m.polarity) {
                        return state_.emit_conflict(make_nf_exp());
                    }
                    state_.mark_reduced_sat(mem_red_key(m));
                    continue;
                }
                if (nf->components.size() >= 2 && StringState::is_string_const(nf->components[0])) {
                    UString s_head = from_utf8(nf->components[0]->as_const()->raw_string());
                    ReId d_raw = derive_.derive_word(raw_rid, s_head);
                    if (m.polarity) {
                        if (d_raw == kReNone || derive_.is_empty(d_raw, 2048) == true) {
                            return state_.emit_conflict(make_nf_exp());
                        }
                        if (d_raw == kReAll) {
                            state_.mark_reduced_sat(mem_red_key(m));
                            continue;
                        }
                        std::span<Term* const> tail_span(nf->components.data() + 1,
                                                         nf->components.size() - 1);
                        Term* tail = state_.mk_concat(tail_span);
                        Term* next_mem = state_.mk_in_re(tail, derive_.to_term(d_raw, state_.th()));
                        state_.emit_lemma(make_nf_exp(), next_mem, /*is_split=*/false);
                        state_.mark_reduced_sat(mem_red_key(m));
                        if (state_.has_conflict()) return state_.take_conflict();
                        continue;
                    } else {
                        // ~(s_head ++ tail in raw_rid)  <=>  ~(tail in delta_{s_head}(raw_rid))
                        if (d_raw == kReNone || derive_.is_empty(d_raw, 2048) == true) {
                            state_.mark_reduced_sat(mem_red_key(m));
                            continue;
                        }
                        if (d_raw == kReAll) {
                            return state_.emit_conflict(make_nf_exp());
                        }
                        std::span<Term* const> tail_span(nf->components.data() + 1,
                                                         nf->components.size() - 1);
                        Term* tail = state_.mk_concat(tail_span);
                        Term* next_mem = state_.th().mk_not(
                            state_.mk_in_re(tail, derive_.to_term(d_raw, state_.th())));
                        state_.emit_lemma(make_nf_exp(), next_mem, /*is_split=*/false);
                        state_.mark_reduced_sat(mem_red_key(m));
                        if (state_.has_conflict()) return state_.take_conflict();
                        continue;
                    }
                }
            }

            // Case 1c: Prefix/suffix syntactic consume check (works for both ground & symbolic regexes!)
            if (m.polarity && !nf->components.empty()) {
                std::vector<Term*> s_parts = nf->components;
                std::vector<Term*> r_parts;
                flatten_re_concat(res_re, r_parts);
                if (!simple_regexp_consume(s_parts, r_parts, -1)) {
                    return state_.emit_conflict(make_nf_exp());
                }
            }
        }
    }

    if (state_.sent_lemma()) {
        return nullptr;
    }

    // 2. Analyze graph dependencies for sound leaf-variable witness shortcut.
    const size_t total_string_eqcs = std::max<size_t>(state_.string_eqcs().size(), 1u);

    std::unordered_map<CCTerm*, std::vector<CCTerm*>> concat_parents;
    std::unordered_set<CCTerm*> has_external_parent;
    std::unordered_set<CCTerm*> has_active_diseq;
    std::unordered_set<CCTerm*> in_sym_regex;
    std::unordered_set<CCTerm*> in_unreduced_extf;

    // Record parent concat EQCs & UF/Array parents
    for (CCTerm* rep : state_.string_eqcs()) {
        const EqcInfo* info = state_.get_eqc_info(rep);
        if (!info) continue;
        for (CCAppTerm* cat : info->concat_terms) {
            for (CCTerm* arg : cat->args()) {
                if (arg && arg->rep() != rep) {
                    concat_parents[arg->rep()].push_back(rep);
                }
            }
        }
        if (const NormalForm* nf = state_.get_normal_form(rep)) {
            if (nf->components.size() >= 2) {
                for (Term* comp : nf->components) {
                    if (CCTerm* cr = state_.rep_of(comp); cr && cr != rep) {
                        concat_parents[cr].push_back(rep);
                    }
                }
            }
        }
        // Check if any member of this EQC is an argument to a non-string-builtin function (UF/Array/etc.)
        for (CCAppTerm* parent_app : rep->parents) {
            if (parent_app && !is_string_builtin_parent(parent_app->func())) {
                has_external_parent.insert(rep);
                break;
            }
        }
        for (const auto& m : info->memberships) {
            collect_string_subterms_in_regex(m.re_term, state_.cc(), in_sym_regex);
        }
    }

    std::unordered_map<CCTerm*, std::vector<CCTerm*>> diseq_peers;
    for (const auto& de : state_.active_string_diseqs()) {
        if (de.a) has_active_diseq.insert(de.a->rep());
        if (de.b) has_active_diseq.insert(de.b->rep());
        if (de.a && de.b && de.a->rep() != de.b->rep()) {
            CCTerm* ra = de.a->rep();
            CCTerm* rb = de.b->rep();
            auto& pa = diseq_peers[ra];
            if (std::find(pa.begin(), pa.end(), rb) == pa.end()) pa.push_back(rb);
            auto& pb = diseq_peers[rb];
            if (std::find(pb.begin(), pb.end(), ra) == pb.end()) pb.push_back(ra);
        }
    }

    for (CCAppTerm* ext : state_.extf_terms()) {
        if (!ext || state_.is_reduced_global(ext->flat_term()) ||
            state_.is_reduced_sat(ext->flat_term()) ||
            state_.is_simplified_this_check(ext->flat_term())) {
            continue;
        }
        in_unreduced_extf.insert(ext->rep());
        for (CCTerm* arg : ext->args()) {
            if (arg && arg->sort()->is_string_sort()) {
                in_unreduced_extf.insert(arg->rep());
            }
        }
    }

    for (const auto& pred : state_.active_preds()) {
        if (!pred.term || !pred.cc_app) continue;
        std::string_view pname = pred.term->function()->name();
        if (pname == smtlib::STR_IN_RE || pname == smtlib::STR_IN_RE_LEGACY) continue;
        Term* pred_rk = state_.pred_red_key(pred);
        if (state_.is_reduced_global(pred_rk) || state_.is_reduced_sat(pred_rk) ||
            state_.is_simplified_this_check(pred.term)) continue;
        for (CCTerm* arg : pred.cc_app->args()) {
            if (arg && arg->sort()->is_string_sort()) {
                in_unreduced_extf.insert(arg->rep());
            }
        }
    }

    auto is_safe_witness_leaf = [&](CCTerm* rep) -> bool {
        const EqcInfo* info = state_.get_eqc_info(rep);
        if (!info) return false;
        if (info->const_term || info->inferred_const) return false;
        // Allow trivial singular concats (e.g. `"" ++ x ++ ""`) whose only non-empty arg is `rep`.
        for (CCAppTerm* cat : info->concat_terms) {
            CCTerm* non_empty_arg = nullptr;
            for (CCTerm* arg : cat->args()) {
                if (!arg || state_.is_equal_empty(arg)) continue;
                if (non_empty_arg || arg->rep() != rep) return false;
                non_empty_arg = arg;
            }
        }
        if (info->code_term) {
            // str.to_code(x) ONLY constrains x's character value when len(x) == 1!
            // When the current LIA length model assigns len(x) != 1 (0 or >= 2),
            // CoreSolver::check_codes enforces str.to_code(x) == -1 for EVERY string of that length.
            BigInt mlen;
            if (!state_.get_len_model_value(rep, mlen) || mlen == BigInt(1)) {
                return false;
            }
        }
        if (in_sym_regex.count(rep) || in_unreduced_extf.count(rep)) return false;
        if (const NormalForm* nf = state_.get_normal_form(rep)) {
            if (nf->components.size() != 1 || state_.rep_of(nf->components[0]) != rep) {
                return false;
            }
        }
        // Verify no ancestor concat EQC imposes additional value constraints that could collide.
        auto has_colliding_diseq = [&](CCTerm* eqc) -> bool {
            auto it = diseq_peers.find(eqc);
            if (it == diseq_peers.end() || it->second.empty()) return false;
            BigInt my_len;
            const bool have_my_len = state_.get_len_model_value(eqc, my_len);
            for (CCTerm* peer : it->second) {
                BigInt plen;
                if (have_my_len && state_.get_len_model_value(peer, plen) && plen != my_len) {
                    continue; // Different model lengths cannot collide (e.g. p != "" when len(p) > 0)!
                }
                return true;
            }
            return false;
        };
        auto pit = concat_parents.find(rep);
        if (pit != concat_parents.end()) {
            std::unordered_set<CCTerm*> visited;
            std::deque<CCTerm*> q;
            for (CCTerm* p : pit->second) {
                if (visited.insert(p).second) q.push_back(p);
            }
            while (!q.empty()) {
                CCTerm* p = q.front();
                q.pop_front();
                const EqcInfo* pinfo = state_.get_eqc_info(p);
                if (!pinfo) return false;
                bool has_unreduced_mem = false;
                for (const auto& pm : pinfo->memberships) {
                    if (!is_mem_reduced(pm)) {
                        has_unreduced_mem = true;
                        break;
                    }
                }
                if (pinfo->const_term || pinfo->inferred_const ||
                    (pinfo->concat_terms.size() > 1 && !state_.get_normal_form(p)) ||
                    has_unreduced_mem || pinfo->code_term ||
                    (pinfo->length_term && !info->length_term) ||
                    has_colliding_diseq(p) || has_external_parent.count(p) ||
                    in_sym_regex.count(p) || in_unreduced_extf.count(p)) {
                    return false;
                }
                if (auto ppit = concat_parents.find(p); ppit != concat_parents.end()) {
                    for (CCTerm* gp : ppit->second) {
                        if (visited.insert(gp).second) q.push_back(gp);
                    }
                }
            }
        }
        return true;
    };

    // 3. Collect unreduced EQCs, check model-length feasibility & leaf witness shortcut.
    struct PendingGroundEqc {
        CCTerm* rep = nullptr;
        uint32_t depth = 0;
        bool is_composite = false;
        ReId r_all = kReAll;
        std::vector<Literal> all_exp;
        std::vector<const ActiveMembership*> unreduced;
    };
    struct PendingSymMem {
        CCTerm* rep = nullptr;
        uint32_t depth = 0;
        const ActiveMembership* mem = nullptr;
        Term* resolved_re = nullptr;
        std::vector<Literal> re_exp;
    };

    std::vector<PendingGroundEqc> pending_ground;
    std::vector<PendingSymMem> pending_sym;

    for (CCTerm* rep : state_.string_eqcs()) {
        EqcInfo* info = state_.get_eqc_info(rep);
        if (!info || info->memberships.empty()) continue;

        std::vector<const ActiveMembership*> unreduced_ground;
        std::vector<ReId> all_ground_rids;
        std::vector<Literal> all_ground_exp;
        bool has_any_unreduced_ground = false;
        bool has_any_unreduced_sym = false;

        for (const auto& m : info->memberships) {
            bool is_red = is_mem_reduced(m);
            std::vector<Literal> re_exp;
            Term* res_re = resolve_regex_term(m.re_term, re_exp, /*use_nf=*/true);
            ReId raw_rid = derive_.compile(res_re);

            if (raw_rid == kInvalidRe) {
                if (!is_red) {
                    has_any_unreduced_sym = true;
                    pending_sym.push_back({rep, state_.skolem_depth(rep), &m, res_re, std::move(re_exp)});
                }
                continue;
            }

            ReId eff_rid = m.polarity ? raw_rid : derive_.mk_comp(raw_rid);
            if (eff_rid == kReAll) {
                if (!is_red) state_.mark_reduced_sat(mem_red_key(m));
                continue;
            }
            // Include ALL active ground memberships on this EQC in the intersection `R_all`
            // so witness counting and derivative unfolding respect every active regex simultaneously.
            all_ground_rids.push_back(eff_rid);
            all_ground_exp.push_back(m.lit);
            if (m.str_term != rep) {
                state_.explain_eq(m.str_term, rep, all_ground_exp);
            }
            all_ground_exp.insert(all_ground_exp.end(), re_exp.begin(), re_exp.end());

            if (!is_red) {
                has_any_unreduced_ground = true;
                unreduced_ground.push_back(&m);
            }
        }

        if (!has_any_unreduced_ground) continue;

        ReId r_all = derive_.mk_inter(all_ground_rids);
        if (derive_.is_empty(r_all, 4096) == true) {
            return state_.emit_conflict(all_ground_exp);
        }

        // Check leaf witness shortcut & model-length feasibility (only when no symbolic regexes on same EQC).
        const bool safe_leaf = !has_any_unreduced_sym && is_safe_witness_leaf(rep);
        const auto dp_it = diseq_peers.find(rep);
        const size_t total_diseq_peers = (dp_it != diseq_peers.end()) ? dp_it->second.size() : 0u;
        const uint64_t need_for_leaf = has_external_parent.count(rep)
            ? static_cast<uint64_t>(total_string_eqcs)
            : static_cast<uint64_t>(1u + total_diseq_peers);
        BigInt model_len;
        if (state_.get_len_model_value(rep, model_len)) {
            // Only disequal peers that could also have length `model_len` can collide!
            uint64_t need_at_L = static_cast<uint64_t>(total_string_eqcs);
            if (!has_external_parent.count(rep)) {
                size_t same_len_peers = 0;
                if (dp_it != diseq_peers.end()) {
                    for (CCTerm* peer : dp_it->second) {
                        BigInt plen;
                        if (state_.get_len_model_value(peer, plen) && plen != model_len) {
                            continue; // Different model lengths cannot collide!
                        }
                        ++same_len_peers;
                    }
                }
                need_at_L = static_cast<uint64_t>(1u + same_len_peers);
            }
            if (safe_leaf && need_at_L == 1 && model_len > BigInt(64) && model_len <= BigInt(500000)) {
                // Fast O(|AST|) exact-length witness check for large lengths (e.g. re.loop 500..10000)
                // before attempting layered DFA counting!
                const size_t L = static_cast<size_t>(model_len.to_u64());
                static const std::unordered_set<UString> kEmptyForb;
                if (derive_.find_witness(r_all, L, kEmptyForb, 2048).found()) {
                    continue;
                }
            }
            if (model_len >= BigInt(0) && model_len <= BigInt(2048)) {
                const size_t L = static_cast<size_t>(model_len.to_u64());
                const uint64_t need_cap = std::max<uint64_t>(need_at_L, 5u);
                auto cnt = derive_.count_strings_of_len(r_all, L, need_cap, 4096);
                if (cnt.has_value()) {
                    LenBounds bounds = state_.get_len_bounds(rep);
                    CCTerm* x_cc = bounds.len_arg ? bounds.len_arg : rep;
                    Term* x_term = x_cc->flat_term();
                    std::vector<Literal> len_exp = all_ground_exp;
                    if (x_cc != rep) state_.explain_eq(x_cc, rep, len_exp);

                    if (*cnt == 0) {
                        // Current LinArSolve model length L is NOT accepted by R_all -> block L in LIA!
                        Term* block = state_.th().mk_not(
                            state_.th().mk_eq(state_.mk_len(x_term),
                                              state_.mk_int(static_cast<int64_t>(L))));
                        bool emitted = state_.emit_lemma(len_exp, block, /*is_split=*/false);
                        if (state_.has_conflict()) return state_.take_conflict();
                        if (emitted) continue;
                    }
                    if (safe_leaf && *cnt >= need_at_L) {
                        // Guaranteed length-compatible witness avoiding all colliding EQCs!
                        // Skip unnecessary star-unrolling!
                        continue;
                    }
                    if (safe_leaf && *cnt <= 4 && L <= 32) {
                        // Exact small candidate set at length L: emit direct value disjunction.
                        if (auto words = derive_.enumerate_strings_of_len(r_all, L, 4, 4096);
                            words.has_value() && !words->empty()) {
                            std::vector<Term*> disjs;
                            disjs.reserve(words->size() + 1);
                            disjs.push_back(state_.th().mk_not(
                                state_.th().mk_eq(state_.mk_len(x_term),
                                                  state_.mk_int(static_cast<int64_t>(L)))));
                            for (const UString& w : *words) {
                                disjs.push_back(state_.th().mk_eq(
                                    x_term, state_.mk_string_const_utf8(to_utf8(w))));
                            }
                            bool emitted = state_.emit_lemma(len_exp, state_.th().mk_or(disjs), /*is_split=*/true);
                            if (state_.has_conflict()) return state_.take_conflict();
                            if (emitted || state_.is_incomplete()) continue;
                        }
                    }
                }
            }
        } else if (safe_leaf) {
            // No length term registered for `rep`: StringModelBuilder is free to pick any length.
            bool enough = false;
            if (need_for_leaf == 1) {
                // Zero disequalities, zero external parents, unconstrained length:
                // any witness in L(r_all) is valid!
                auto emp = derive_.is_empty(r_all, 4096);
                if (emp == false) {
                    enough = true;
                }
            }
            if (!enough) {
                const LengthAbsInfo& linfo = len_abs_.analyze(r_all);
                if (linfo.complete && !linfo.is_empty && !linfo.is_finite) {
                    enough = true;
                } else {
                    uint64_t total_cnt = 0;
                    for (size_t l = 0; l <= 16 && total_cnt < need_for_leaf; ++l) {
                        auto c = derive_.count_strings_of_len(r_all, l, need_for_leaf, 2048);
                        if (!c.has_value()) break;
                        total_cnt += *c;
                    }
                    enough = (total_cnt >= need_for_leaf);
                }
            }
            if (enough) {
                continue; // Guaranteed witness avoiding conflicting EQCs without unfolding!
            }
        }

        uint32_t eff_depth = state_.skolem_depth(rep);
        bool is_comp = !info->concat_terms.empty();
        if (const NormalForm* nf = state_.get_normal_form(rep)) {
            if (nf->components.size() >= 2) {
                is_comp = true;
                for (Term* comp : nf->components) {
                    if (CCTerm* cc = state_.cc().get_cc_term(comp)) {
                        eff_depth = std::max(eff_depth, state_.skolem_depth(cc->rep()));
                    }
                }
            }
        }
        pending_ground.push_back({
            rep, eff_depth, is_comp, r_all,
            std::move(all_ground_exp), std::move(unreduced_ground)
        });
    }

    if (state_.sent_lemma()) {
        return nullptr;
    }

    // 4. Depth-fair symbolic unfolding: prioritize lowest effective skolem_depth, then leaf EQCs
    //    before composite concat EQCs (avoids unfolding `tl ++ "ba"` before leaf `tl`).
    if (!pending_ground.empty()) {
        std::sort(pending_ground.begin(), pending_ground.end(),
                  [](const PendingGroundEqc& a, const PendingGroundEqc& b) {
                      if (a.depth != b.depth) return a.depth < b.depth;
                      if (a.is_composite != b.is_composite) return !a.is_composite;
                      return a.rep->id() < b.rep->id();
                  });

        for (const auto& pg : pending_ground) {
            if (Clause* conf = unfold_ground_eqc(pg.rep, pg.r_all, pg.all_exp, pg.unreduced)) {
                return conf;
            }
            if (state_.sent_lemma() || state_.is_incomplete()) {
                return nullptr; // Let DPLL + CoreSolver + LinArSolve propagate immediately
            }
        }
    }

    if (!pending_sym.empty()) {
        std::sort(pending_sym.begin(), pending_sym.end(),
                  [](const PendingSymMem& a, const PendingSymMem& b) {
                      if (a.depth != b.depth) return a.depth < b.depth;
                      if (a.mem->polarity != b.mem->polarity) return a.mem->polarity;
                      return a.mem->term->id() < b.mem->term->id();
                  });
        for (const auto& ps : pending_sym) {
            if (Clause* conf = unfold_symbolic_membership(*ps.mem, ps.resolved_re, ps.re_exp)) {
                return conf;
            }
            if (state_.sent_lemma()) {
                return nullptr;
            }
        }
    }

    return nullptr;
}

} // namespace helix::strings
