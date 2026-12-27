#include "theory/strings/periodic_rewriter.hpp"

#include "convert/smt_affine_term.hpp"
#include "logic/smtlib_constants.hpp"

#include <algorithm>
#include <charconv>
#include <unordered_set>

namespace helix::strings {

namespace {

constexpr uint32_t kMaxRegexDepth = 64;
constexpr size_t kMaxConstPowerLen = 4096;

bool parse_uint64(std::string_view sv, uint64_t& out) noexcept {
    if (sv.empty()) return false;
    uint64_t val = 0;
    const char* begin = sv.data();
    const char* end = sv.data() + sv.size();
    auto res = std::from_chars(begin, end, val);
    if (res.ec != std::errc{} || res.ptr != end) return false;
    out = val;
    return true;
}

} // namespace

PeriodicRewriter::PeriodicRewriter(StringState& state) : state_(state) {}

void PeriodicRewriter::dedup_lits(std::vector<Literal>& lits) {
    if (lits.size() <= 1) {
        if (lits.size() == 1 && lits[0].is_null()) lits.clear();
        return;
    }
    std::unordered_set<Literal, LiteralHash> seen;
    seen.reserve(lits.size());
    size_t w = 0;
    for (Literal l : lits) {
        if (!l.is_null() && seen.insert(l).second) {
            lits[w++] = l;
        }
    }
    lits.resize(w);
}

void PeriodicRewriter::append_lits(std::vector<Literal>& dst, const std::vector<Literal>& src) {
    dst.insert(dst.end(), src.begin(), src.end());
}

UString PeriodicRewriter::compute_primitive_root(const UString& w) {
    const size_t n = w.size();
    if (n == 0) return UString{};
    if (n == 1) return w;

    // KMP prefix function in O(n).
    // Smallest period is p = n - pi[n - 1]; by Fine-Wilf, w is a non-trivial
    // power iff p divides n, in which case w[0..p-1] is the unique primitive root.
    std::vector<size_t> pi(n, 0);
    for (size_t i = 1; i < n; ++i) {
        size_t j = pi[i - 1];
        while (j > 0 && w[i] != w[j]) {
            j = pi[j - 1];
        }
        if (w[i] == w[j]) ++j;
        pi[i] = j;
    }
    const size_t p = n - pi[n - 1];
    const size_t root_len = (n % p == 0) ? p : n;
    return w.prefix(root_len);
}

std::optional<UString> PeriodicRewriter::try_extract_const_regex(const Term* re_term, uint32_t depth) {
    if (!re_term || depth > kMaxRegexDepth || !re_term->is_application()) {
        return std::nullopt;
    }
    const auto* app = re_term->as_app();
    const std::string_view fn = app->function()->name();

    if (fn == smtlib::STR_TO_RE || fn == smtlib::STR_TO_RE_LEGACY) {
        if (app->num_params() == 1 && StringState::is_string_const(app->param(0))) {
            return from_utf8(app->param(0)->as_const()->raw_string());
        }
        return std::nullopt;
    }
    if (fn == smtlib::RE_RANGE) {
        if (app->num_params() == 2 &&
            StringState::is_string_const(app->param(0)) &&
            StringState::is_string_const(app->param(1))) {
            UString c1 = from_utf8(app->param(0)->as_const()->raw_string());
            UString c2 = from_utf8(app->param(1)->as_const()->raw_string());
            if (c1.size() == 1 && c2.size() == 1 && c1[0] == c2[0]) {
                return c1;
            }
        }
        return std::nullopt;
    }
    if (fn == smtlib::RE_CONCAT) {
        UString acc;
        for (Term* child : app->parameters()) {
            auto sub = try_extract_const_regex(child, depth + 1);
            if (!sub.has_value()) return std::nullopt;
            if (acc.size() + sub->size() > kMaxConstPowerLen) return std::nullopt;
            acc.append(*sub);
        }
        return acc;
    }
    if (fn == smtlib::RE_POWER) {
        auto idxs = app->function()->indices();
        uint64_t k = 0;
        if (idxs.size() != 1 || !parse_uint64(idxs[0], k) || app->num_params() != 1) {
            return std::nullopt;
        }
        if (k == 0) return UString{};
        auto sub = try_extract_const_regex(app->param(0), depth + 1);
        if (!sub.has_value()) return std::nullopt;
        if (sub->empty()) return UString{};
        if (k > kMaxConstPowerLen || sub->size() * k > kMaxConstPowerLen) {
            return std::nullopt;
        }
        UString acc;
        acc.reserve(static_cast<size_t>(sub->size() * k));
        for (uint64_t i = 0; i < k; ++i) {
            acc.append(*sub);
        }
        return acc;
    }
    return std::nullopt;
}

PeriodicRewriter::RePeriodicResult PeriodicRewriter::analyze_regex(const Term* re_term) {
    RegexCache cache;
    return analyze_regex_impl(re_term, cache, 0);
}

PeriodicRewriter::RePeriodicResult PeriodicRewriter::analyze_regex_impl(
    const Term* re_term, RegexCache& cache, uint32_t depth) {
    if (!re_term || depth > kMaxRegexDepth) {
        return {RePeriodicKind::Unknown, {}, false};
    }
    if (auto it = cache.find(re_term); it != cache.end()) {
        return it->second;
    }
    RePeriodicResult res{RePeriodicKind::Unknown, {}, false};
    if (!re_term->is_application()) {
        cache.emplace(re_term, res);
        return res;
    }

    const auto* app = re_term->as_app();
    const std::string_view fn = app->function()->name();

    if (fn == smtlib::RE_NONE || fn == smtlib::RE_NOSTR_LEGACY) {
        res = {RePeriodicKind::EmptyLang, {}, true};
    } else if (fn == smtlib::RE_ALL || fn == smtlib::RE_ALLCHAR || fn == smtlib::RE_COMP) {
        res = {RePeriodicKind::Unknown, {}, false};
    } else if (fn == smtlib::STR_TO_RE || fn == smtlib::STR_TO_RE_LEGACY) {
        if (app->num_params() == 1 && StringState::is_string_const(app->param(0))) {
            UString u = from_utf8(app->param(0)->as_const()->raw_string());
            if (u.empty()) {
                res = {RePeriodicKind::EpsOnly, {}, false};
            } else {
                res = {RePeriodicKind::Periodic, compute_primitive_root(u), true};
            }
        }
    } else if (fn == smtlib::RE_RANGE) {
        if (app->num_params() == 2 &&
            StringState::is_string_const(app->param(0)) &&
            StringState::is_string_const(app->param(1))) {
            UString c1 = from_utf8(app->param(0)->as_const()->raw_string());
            UString c2 = from_utf8(app->param(1)->as_const()->raw_string());
            if (c1.size() != 1 || c2.size() != 1 || c1[0] > c2[0]) {
                res = {RePeriodicKind::EmptyLang, {}, true};
            } else if (c1[0] == c2[0]) {
                res = {RePeriodicKind::Periodic, std::move(c1), true};
            }
        }
    } else if (fn == smtlib::RE_STAR && app->num_params() == 1) {
        auto sub = analyze_regex_impl(app->param(0), cache, depth + 1);
        if (sub.kind == RePeriodicKind::EmptyLang || sub.kind == RePeriodicKind::EpsOnly) {
            res = {RePeriodicKind::EpsOnly, {}, false};
        } else if (sub.kind == RePeriodicKind::Periodic) {
            res = {RePeriodicKind::Periodic, std::move(sub.root), false};
        }
    } else if (fn == smtlib::RE_PLUS && app->num_params() == 1) {
        auto sub = analyze_regex_impl(app->param(0), cache, depth + 1);
        if (sub.kind == RePeriodicKind::EmptyLang) {
            res = {RePeriodicKind::EmptyLang, {}, true};
        } else if (sub.kind == RePeriodicKind::EpsOnly) {
            res = {RePeriodicKind::EpsOnly, {}, false};
        } else if (sub.kind == RePeriodicKind::Periodic) {
            res = {RePeriodicKind::Periodic, std::move(sub.root), sub.must_be_nonempty};
        }
    } else if (fn == smtlib::RE_OPT && app->num_params() == 1) {
        auto sub = analyze_regex_impl(app->param(0), cache, depth + 1);
        if (sub.kind == RePeriodicKind::EmptyLang || sub.kind == RePeriodicKind::EpsOnly) {
            res = {RePeriodicKind::EpsOnly, {}, false};
        } else if (sub.kind == RePeriodicKind::Periodic) {
            res = {RePeriodicKind::Periodic, std::move(sub.root), false};
        }
    } else if (fn == smtlib::RE_POWER && app->num_params() == 1) {
        auto idxs = app->function()->indices();
        uint64_t k = 0;
        if (idxs.size() == 1 && parse_uint64(idxs[0], k)) {
            if (k == 0) {
                res = {RePeriodicKind::EpsOnly, {}, false};
            } else {
                auto sub = analyze_regex_impl(app->param(0), cache, depth + 1);
                if (sub.kind == RePeriodicKind::EmptyLang) {
                    res = {RePeriodicKind::EmptyLang, {}, true};
                } else if (sub.kind == RePeriodicKind::EpsOnly) {
                    res = {RePeriodicKind::EpsOnly, {}, false};
                } else if (sub.kind == RePeriodicKind::Periodic) {
                    res = {RePeriodicKind::Periodic, std::move(sub.root), sub.must_be_nonempty};
                }
            }
        }
    } else if (fn == smtlib::RE_LOOP && app->num_params() == 1) {
        auto idxs = app->function()->indices();
        uint64_t lo = 0, hi = 0;
        if (idxs.size() == 2 && parse_uint64(idxs[0], lo) && parse_uint64(idxs[1], hi)) {
            if (lo > hi) {
                res = {RePeriodicKind::EmptyLang, {}, true};
            } else if (hi == 0) {
                res = {RePeriodicKind::EpsOnly, {}, false};
            } else {
                auto sub = analyze_regex_impl(app->param(0), cache, depth + 1);
                if (sub.kind == RePeriodicKind::EmptyLang) {
                    res = (lo == 0) ? RePeriodicResult{RePeriodicKind::EpsOnly, {}, false}
                                    : RePeriodicResult{RePeriodicKind::EmptyLang, {}, true};
                } else if (sub.kind == RePeriodicKind::EpsOnly) {
                    res = {RePeriodicKind::EpsOnly, {}, false};
                } else if (sub.kind == RePeriodicKind::Periodic) {
                    res = {RePeriodicKind::Periodic, std::move(sub.root),
                           lo >= 1 && sub.must_be_nonempty};
                }
            }
        }
    } else if (fn == smtlib::RE_CONCAT) {
        // First check if the entire concatenation collapses to a single constant word
        // (e.g. re.++(str.to_re("a"), str.to_re("b")) -> root "ab").
        if (auto cword = try_extract_const_regex(re_term, depth)) {
            if (cword->empty()) {
                res = {RePeriodicKind::EpsOnly, {}, false};
            } else {
                res = {RePeriodicKind::Periodic, compute_primitive_root(*cword), true};
            }
        } else {
            bool has_root = false;
            UString shared_root;
            bool any_nonempty = false;
            bool empty_lang = false;
            bool unknown = false;
            for (Term* child : app->parameters()) {
                auto sub = analyze_regex_impl(child, cache, depth + 1);
                if (sub.kind == RePeriodicKind::EmptyLang) {
                    empty_lang = true;
                    break;
                }
                if (sub.kind == RePeriodicKind::Unknown) {
                    unknown = true;
                    break;
                }
                if (sub.kind == RePeriodicKind::Periodic) {
                    if (!has_root) {
                        shared_root = std::move(sub.root);
                        has_root = true;
                    } else if (shared_root != sub.root) {
                        unknown = true;
                        break;
                    }
                    if (sub.must_be_nonempty) any_nonempty = true;
                }
            }
            if (empty_lang) {
                res = {RePeriodicKind::EmptyLang, {}, true};
            } else if (!unknown) {
                if (!has_root) {
                    res = {RePeriodicKind::EpsOnly, {}, false};
                } else {
                    res = {RePeriodicKind::Periodic, std::move(shared_root), any_nonempty};
                }
            }
        }
    } else if (fn == smtlib::RE_UNION) {
        bool has_root = false;
        UString shared_root;
        bool has_eps = false;
        bool all_periodic_nonempty = true;
        bool any_live = false;
        bool unknown = false;
        for (Term* child : app->parameters()) {
            auto sub = analyze_regex_impl(child, cache, depth + 1);
            if (sub.kind == RePeriodicKind::EmptyLang) continue;
            any_live = true;
            if (sub.kind == RePeriodicKind::Unknown) {
                unknown = true;
                break;
            }
            if (sub.kind == RePeriodicKind::EpsOnly) {
                has_eps = true;
                all_periodic_nonempty = false;
            } else if (sub.kind == RePeriodicKind::Periodic) {
                if (!has_root) {
                    shared_root = std::move(sub.root);
                    has_root = true;
                } else if (shared_root != sub.root) {
                    unknown = true;
                    break;
                }
                if (!sub.must_be_nonempty) all_periodic_nonempty = false;
            }
        }
        if (!any_live) {
            res = {RePeriodicKind::EmptyLang, {}, true};
        } else if (!unknown) {
            if (!has_root) {
                res = {RePeriodicKind::EpsOnly, {}, false};
            } else {
                res = {RePeriodicKind::Periodic, std::move(shared_root),
                       !has_eps && all_periodic_nonempty};
            }
        }
    } else if (fn == smtlib::RE_INTER) {
        bool has_root = false;
        UString shared_root;
        bool has_eps_only = false;
        bool conflicting_roots = false;
        bool any_nonempty = false;
        bool empty_lang = false;
        for (Term* child : app->parameters()) {
            auto sub = analyze_regex_impl(child, cache, depth + 1);
            if (sub.kind == RePeriodicKind::EmptyLang) {
                empty_lang = true;
                break;
            }
            if (sub.kind == RePeriodicKind::EpsOnly) {
                has_eps_only = true;
            } else if (sub.kind == RePeriodicKind::Periodic) {
                if (sub.must_be_nonempty) any_nonempty = true;
                if (!has_root) {
                    shared_root = std::move(sub.root);
                    has_root = true;
                } else if (shared_root != sub.root) {
                    // p1* \cap p2* = {""} for distinct primitive roots p1 != p2.
                    conflicting_roots = true;
                }
            }
        }
        if (empty_lang || ((has_eps_only || conflicting_roots) && any_nonempty)) {
            res = {RePeriodicKind::EmptyLang, {}, true};
        } else if (has_eps_only || conflicting_roots) {
            res = {RePeriodicKind::EpsOnly, {}, false};
        } else if (has_root) {
            res = {RePeriodicKind::Periodic, std::move(shared_root), any_nonempty};
        }
    } else if (fn == smtlib::RE_DIFF && app->num_params() == 2) {
        // L(R1 \ R2) <= L(R1)
        res = analyze_regex_impl(app->param(0), cache, depth + 1);
    }

    cache.emplace(re_term, res);
    return res;
}

bool PeriodicRewriter::add_root(CCTerm* rep,
                                const UString& root,
                                std::vector<Literal> exp,
                                bool nonempty,
                                std::vector<Literal> nonempty_exp,
                                CCTerm* empty_cc,
                                std::unordered_map<CCTerm*, EqcRoot>& roots,
                                Clause*& out_conflict) {
    if (!rep || root.empty()) return false;
    dedup_lits(exp);
    if (nonempty) dedup_lits(nonempty_exp);

    auto it = roots.find(rep);
    if (it != roots.end()) {
        EqcRoot& existing = it->second;
        if (existing.root == root) {
            if (!existing.is_nonempty && nonempty) {
                existing.is_nonempty = true;
                existing.nonempty_exp = std::move(nonempty_exp);
                return true;
            }
            return false;
        }
        // Distinct primitive roots p1 != p2: p1* \cap p2* = {""}.
        std::vector<Literal> all_exp = existing.exp;
        append_lits(all_exp, exp);
        if (existing.is_nonempty) {
            append_lits(all_exp, existing.nonempty_exp);
            dedup_lits(all_exp);
            out_conflict = state_.emit_conflict(all_exp);
            return false;
        }
        if (nonempty) {
            append_lits(all_exp, nonempty_exp);
            dedup_lits(all_exp);
            out_conflict = state_.emit_conflict(all_exp);
            return false;
        }
        if (empty_cc && state_.are_disequal(rep, empty_cc)) {
            state_.explain_diseq(rep, empty_cc, all_exp);
            dedup_lits(all_exp);
            out_conflict = state_.emit_conflict(all_exp);
            return false;
        }
        LenBounds b = state_.get_len_bounds(rep);
        if (b.has_lb && b.lb >= BigInt(1)) {
            append_lits(all_exp, b.lb_reasons);
            dedup_lits(all_exp);
            out_conflict = state_.emit_conflict(all_exp);
            return false;
        }
        if (!state_.is_equal_empty(rep)) {
            dedup_lits(all_exp);
            Term* eq_emp = state_.th().mk_eq(rep->flat_term(), state_.mk_empty_string());
            state_.emit_lemma(all_exp, eq_emp, /*is_split=*/false);
            if (state_.has_conflict()) {
                out_conflict = state_.take_conflict();
            }
        }
        return false;
    }

    // Check if rep is already known non-empty via CClosure or LinArSolve bounds.
    if (!nonempty) {
        if (empty_cc && state_.are_disequal(rep, empty_cc)) {
            nonempty = true;
            state_.explain_diseq(rep, empty_cc, nonempty_exp);
            dedup_lits(nonempty_exp);
        } else {
            LenBounds b = state_.get_len_bounds(rep);
            if (b.has_lb && b.lb >= BigInt(1)) {
                nonempty = true;
                nonempty_exp = std::move(b.lb_reasons);
                dedup_lits(nonempty_exp);
            }
        }
    }

    roots.emplace(rep, EqcRoot{root, std::move(exp), nonempty, std::move(nonempty_exp)});
    return true;
}

PeriodicRewriter::LenRel PeriodicRewriter::check_len_rel_linar(
    CCTerm* short_cc,
    CCTerm* long_cc,
    Term* short_t,
    Term* long_t,
    std::vector<Literal>& out_reasons) const {
    // Check an existing LinArSolve affine variable for (len_s - len_l) across
    // direct (str.len short_t, str.len long_t) and EQC representative length terms.
    auto probe_pair = [&](Term* ls, Term* ll,
                          CCTerm* ls_arg, CCTerm* ll_arg) -> LenRel {
        if (!ls || !ll) return LenRel::Unknown;
        SMTAffineTerm diff = SMTAffineTerm::from_term(ls);
        diff.add(Rational::mone(), SMTAffineTerm::from_term(ll));
        Rational offset, scale;
        LinVar* lv = state_.linar().find_existing_affine_var(diff, offset, scale);
        if (!lv || scale.is_zero()) return LenRel::Unknown;

        auto append_arg_eqs = [&]() {
            if (short_cc && ls_arg && short_cc != ls_arg) {
                state_.explain_eq(short_cc, ls_arg, out_reasons);
            }
            if (long_cc && ll_arg && long_cc != ll_arg) {
                state_.explain_eq(long_cc, ll_arg, out_reasons);
            }
        };

        if (!scale.is_negative()) {
            // diff = scale * lv + offset, scale > 0
            if (lv->upper.is_finite() && !lv->upper_reason.is_null() &&
                state_.engine().is_true(lv->upper_reason)) {
                Rational hi = scale.mul(lv->upper.real()).add(offset);
                if (hi.is_negative() || (hi.is_zero() && lv->upper.eps() < 0)) {
                    append_arg_eqs();
                    out_reasons.push_back(lv->upper_reason);
                    return LenRel::Less;
                }
            }
            if (lv->lower.is_finite() && !lv->lower_reason.is_null() &&
                state_.engine().is_true(lv->lower_reason)) {
                Rational lo = scale.mul(lv->lower.real()).add(offset);
                if (!lo.is_negative() && (!lo.is_zero() || lv->lower.eps() >= 0)) {
                    append_arg_eqs();
                    out_reasons.push_back(lv->lower_reason);
                    return LenRel::GreaterEq;
                }
            }
        } else {
            // diff = scale * lv + offset, scale < 0
            if (lv->lower.is_finite() && !lv->lower_reason.is_null() &&
                state_.engine().is_true(lv->lower_reason)) {
                Rational hi = scale.mul(lv->lower.real()).add(offset);
                if (hi.is_negative() || (hi.is_zero() && lv->lower.eps() > 0)) {
                    append_arg_eqs();
                    out_reasons.push_back(lv->lower_reason);
                    return LenRel::Less;
                }
            }
            if (lv->upper.is_finite() && !lv->upper_reason.is_null() &&
                state_.engine().is_true(lv->upper_reason)) {
                Rational lo = scale.mul(lv->upper.real()).add(offset);
                if (!lo.is_negative() && (!lo.is_zero() || lv->upper.eps() <= 0)) {
                    append_arg_eqs();
                    out_reasons.push_back(lv->upper_reason);
                    return LenRel::GreaterEq;
                }
            }
        }
        return LenRel::Unknown;
    };

    Term* direct_ls = short_t ? state_.mk_len(short_t) : nullptr;
    Term* direct_ll = long_t ? state_.mk_len(long_t) : nullptr;
    if (LenRel r = probe_pair(direct_ls, direct_ll, nullptr, nullptr); r != LenRel::Unknown) {
        return r;
    }

    const EqcInfo* is = short_cc ? state_.get_eqc_info(short_cc) : nullptr;
    const EqcInfo* il = long_cc ? state_.get_eqc_info(long_cc) : nullptr;
    if (is && il && is->length_term && il->length_term) {
        Term* eqc_ls = is->length_term->flat_term();
        Term* eqc_ll = il->length_term->flat_term();
        if (eqc_ls != direct_ls || eqc_ll != direct_ll) {
            if (LenRel r = probe_pair(eqc_ls, eqc_ll, is->length_arg, il->length_arg);
                r != LenRel::Unknown) {
                return r;
            }
        }
    }
    return LenRel::Unknown;
}

bool PeriodicRewriter::have_same_root(CCTerm* a,
                                      CCTerm* b,
                                      const std::unordered_map<CCTerm*, EqcRoot>& roots,
                                      std::vector<Literal>& out_exp) const {
    if (!a || !b) return false;
    CCTerm* ra = a->rep();
    CCTerm* rb = b->rep();

    auto ita = roots.find(ra);
    auto itb = roots.find(rb);
    if (ita != roots.end() && itb != roots.end()) {
        if (ita->second.root != itb->second.root) return false;
        state_.explain_eq(a, ra, out_exp);
        append_lits(out_exp, ita->second.exp);
        state_.explain_eq(b, rb, out_exp);
        append_lits(out_exp, itb->second.exp);
        dedup_lits(out_exp);
        return true;
    }

    // Empty string "" belongs to p* for every primitive root p.
    if (ita != roots.end() && state_.is_equal_empty(rb)) {
        state_.explain_eq(a, ra, out_exp);
        append_lits(out_exp, ita->second.exp);
        state_.explain_empty(b, out_exp);
        dedup_lits(out_exp);
        return true;
    }
    if (itb != roots.end() && state_.is_equal_empty(ra)) {
        state_.explain_empty(a, out_exp);
        state_.explain_eq(b, rb, out_exp);
        append_lits(out_exp, itb->second.exp);
        dedup_lits(out_exp);
        return true;
    }
    if (state_.is_equal_empty(ra) && state_.is_equal_empty(rb)) {
        state_.explain_empty(a, out_exp);
        state_.explain_empty(b, out_exp);
        dedup_lits(out_exp);
        return true;
    }
    return false;
}

Clause* PeriodicRewriter::check_periodic() {
    if (!state_.config().strings_periodic) return nullptr;

    const auto& eqcs = state_.string_eqcs();
    if (eqcs.empty()) return nullptr;
    if (state_.concat_terms().empty() && state_.active_memberships().empty()) return nullptr;

    CCTerm* empty_cc = state_.cc().get_cc_term(state_.mk_empty_string());

    std::unordered_map<CCTerm*, EqcRoot> roots;
    roots.reserve(eqcs.size());
    RegexCache regex_cache;

    Clause* conflict = nullptr;

    // ------------------------------------------------------------------
    // Phase 1: Base facts (string constants & positive regex memberships)
    // ------------------------------------------------------------------
    for (CCTerm* rep : eqcs) {
        // Source 1: Non-empty string constant in this EQC.
        std::vector<Literal> cexp;
        Term* c = state_.explain_const_eqc(rep, cexp);
        if (c && !StringState::is_empty_string_const(c) &&
            c->as_const()->raw_string().size() <= 4096) {
            UString u = from_utf8(c->as_const()->raw_string());
            UString p = compute_primitive_root(u);
            std::vector<Literal> ne_exp = cexp;
            add_root(rep, p, std::move(cexp), /*nonempty=*/true, std::move(ne_exp),
                     empty_cc, roots, conflict);
            if (conflict) return conflict;
        }

        // Source 2: Positive regex memberships x in R where L(R) <= p*.
        const EqcInfo* info = state_.get_eqc_info(rep);
        if (!info) continue;
        for (const ActiveMembership& mem : info->memberships) {
            if (!mem.polarity) continue;
            RePeriodicResult rres = analyze_regex_impl(mem.re_term, regex_cache, 0);
            if (rres.kind == RePeriodicKind::EmptyLang) {
                return state_.emit_conflict({mem.lit});
            }
            if (rres.kind == RePeriodicKind::EpsOnly) {
                std::vector<Literal> exp = {mem.lit};
                state_.explain_eq(rep, mem.str_term, exp);
                if (c && !StringState::is_empty_string_const(c) &&
            c->as_const()->raw_string().size() <= 4096) {
                    std::vector<Literal> cexp2;
                    state_.explain_const_eqc(rep, cexp2);
                    append_lits(exp, cexp2);
                    dedup_lits(exp);
                    return state_.emit_conflict(exp);
                }
                if (empty_cc && state_.are_disequal(rep, empty_cc)) {
                    state_.explain_diseq(rep, empty_cc, exp);
                    dedup_lits(exp);
                    return state_.emit_conflict(exp);
                }
                if (!state_.is_equal_empty(rep)) {
                    dedup_lits(exp);
                    Term* eq_emp = state_.th().mk_eq(mem.str_term->flat_term(), state_.mk_empty_string());
                    state_.emit_lemma(exp, eq_emp, /*is_split=*/false);
                    if (state_.has_conflict()) return state_.take_conflict();
                }
                continue;
            }
            if (rres.kind == RePeriodicKind::Periodic) {
                std::vector<Literal> exp = {mem.lit};
                state_.explain_eq(rep, mem.str_term, exp);
                std::vector<Literal> ne_exp;
                if (rres.must_be_nonempty) ne_exp = exp;
                add_root(rep, rres.root, std::move(exp), rres.must_be_nonempty, std::move(ne_exp),
                         empty_cc, roots, conflict);
                if (conflict) return conflict;
            }
        }
    }

    // ------------------------------------------------------------------
    // Phase 2: Well-founded fixed-point (concat closure & commutation)
    // ------------------------------------------------------------------
    struct FlatCat {
        CCAppTerm* cat = nullptr;
        std::vector<CCTerm*> items;
        std::vector<Literal> drop_exp;
    };

    // Pre-extract filtered concat terms per EQC for fast commutation & closure checks.
    std::unordered_map<CCTerm*, std::vector<FlatCat>> eqc_flat_cats;
    for (CCTerm* rep : eqcs) {
        const EqcInfo* info = state_.get_eqc_info(rep);
        if (!info || info->concat_terms.empty()) continue;
        auto& vec = eqc_flat_cats[rep];
        vec.reserve(info->concat_terms.size());
        for (CCAppTerm* cat : info->concat_terms) {
            FlatCat fc;
            fc.cat = cat;
            for (CCTerm* arg : cat->args()) {
                if (state_.is_equal_empty(arg)) {
                    state_.explain_empty(arg, fc.drop_exp);
                } else {
                    fc.items.push_back(arg);
                }
            }
            dedup_lits(fc.drop_exp);
            vec.push_back(std::move(fc));
        }
    }

    const size_t max_iters = 2 * eqcs.size() + 4;
    for (size_t iter = 0; iter < max_iters; ++iter) {
        bool changed = false;

        // Source 3: Concat closure (x = y1 ++ ... ++ yk where all non-empty yi share root p).
        for (const auto& [rep, flat_cats] : eqc_flat_cats) {
            for (const FlatCat& fc : flat_cats) {
                if (fc.items.empty()) continue;
                bool ok = true;
                bool has_p = false;
                UString shared_p;
                int nonempty_idx = -1;

                for (size_t i = 0; i < fc.items.size(); ++i) {
                    CCTerm* r_arg = fc.items[i]->rep();
                    // Avoid circular self-justification.
                    if (r_arg == rep) {
                        ok = false;
                        break;
                    }
                    auto it = roots.find(r_arg);
                    if (it == roots.end()) {
                        ok = false;
                        break;
                    }
                    if (!has_p) {
                        shared_p = it->second.root;
                        has_p = true;
                    } else if (shared_p != it->second.root) {
                        ok = false;
                        break;
                    }
                    if (it->second.is_nonempty && nonempty_idx < 0) {
                        nonempty_idx = static_cast<int>(i);
                    }
                }
                if (!ok || !has_p) continue;

                // Quick skip if rep already has this exact root and non-emptiness status.
                auto existing_it = roots.find(rep);
                if (existing_it != roots.end() && existing_it->second.root == shared_p &&
                    (existing_it->second.is_nonempty || nonempty_idx < 0)) {
                    continue;
                }

                std::vector<Literal> exp = fc.drop_exp;
                state_.explain_eq(rep, fc.cat, exp);
                for (CCTerm* item : fc.items) {
                    CCTerm* r_arg = item->rep();
                    state_.explain_eq(item, r_arg, exp);
                    append_lits(exp, roots.at(r_arg).exp);
                }

                std::vector<Literal> ne_exp;
                bool cat_nonempty = (nonempty_idx >= 0);
                if (cat_nonempty) {
                    CCTerm* ne_item = fc.items[static_cast<size_t>(nonempty_idx)];
                    CCTerm* r_ne = ne_item->rep();
                    state_.explain_eq(rep, fc.cat, ne_exp);
                    state_.explain_eq(ne_item, r_ne, ne_exp);
                    append_lits(ne_exp, roots.at(r_ne).nonempty_exp);
                }

                if (add_root(rep, shared_p, std::move(exp), cat_nonempty, std::move(ne_exp),
                             empty_cc, roots, conflict)) {
                    changed = true;
                }
                if (conflict) return conflict;
            }
        }

        // Source 4: Commutation x ++ w = w ++ x with w in p+ (Lyndon-Schutzenberger).
        for (const auto& [rep, flat_cats] : eqc_flat_cats) {
            if (flat_cats.size() < 2) continue;
            for (size_t a = 0; a < flat_cats.size(); ++a) {
                const FlatCat& fc1 = flat_cats[a];
                const size_t m = fc1.items.size();
                if (m < 2) continue;
                for (size_t b = a + 1; b < flat_cats.size(); ++b) {
                    const FlatCat& fc2 = flat_cats[b];
                    if (fc2.items.size() != m) continue;

                    // Test cyclic splits s in {1, m - 1} where one side is a single unknown EQC
                    // and the other side consists of factors all in p* with at least one in p+.
                    const size_t splits[2] = {1, m - 1};
                    const size_t num_splits = (m == 2) ? 1 : 2;
                    for (size_t si = 0; si < num_splits; ++si) {
                        const size_t s = splits[si];
                        const size_t r = m - s;

                        // Check fc1[0..s-1] == fc2[r..m-1] and fc1[s..m-1] == fc2[0..r-1] by EQC rep.
                        bool match = true;
                        for (size_t i = 0; i < s; ++i) {
                            if (fc1.items[i]->rep() != fc2.items[r + i]->rep()) {
                                match = false;
                                break;
                            }
                        }
                        if (!match) continue;
                        for (size_t j = 0; j < r; ++j) {
                            if (fc1.items[s + j]->rep() != fc2.items[j]->rep()) {
                                match = false;
                                break;
                            }
                        }
                        if (!match) continue;

                        // Helper lambda: try deducing single_item in p* from slice `known` in p+.
                        auto try_commute_deduce = [&](CCTerm* target1, CCTerm* target2,
                                                      size_t known1_off, size_t known2_off,
                                                      size_t known_len) -> bool {
                            CCTerm* r_target = target1->rep();
                            bool has_p = false;
                            UString shared_p;
                            int nonempty_j = -1;
                            for (size_t j = 0; j < known_len; ++j) {
                                CCTerm* rk = fc1.items[known1_off + j]->rep();
                                if (rk == r_target) return false; // avoid self-dependency
                                auto it = roots.find(rk);
                                if (it == roots.end()) return false;
                                if (!has_p) {
                                    shared_p = it->second.root;
                                    has_p = true;
                                } else if (shared_p != it->second.root) {
                                    return false;
                                }
                                if (it->second.is_nonempty && nonempty_j < 0) {
                                    nonempty_j = static_cast<int>(j);
                                }
                            }
                            if (!has_p || nonempty_j < 0) return false;

                            auto ex_it = roots.find(r_target);
                            if (ex_it != roots.end() && ex_it->second.root == shared_p) {
                                return false;
                            }

                            std::vector<Literal> exp = fc1.drop_exp;
                            append_lits(exp, fc2.drop_exp);
                            state_.explain_eq(fc1.cat, fc2.cat, exp);
                            state_.explain_eq(target1, target2, exp);
                            state_.explain_eq(r_target, target1, exp);
                            for (size_t j = 0; j < known_len; ++j) {
                                CCTerm* k1 = fc1.items[known1_off + j];
                                CCTerm* k2 = fc2.items[known2_off + j];
                                CCTerm* rk = k1->rep();
                                state_.explain_eq(k1, k2, exp);
                                state_.explain_eq(k1, rk, exp);
                                append_lits(exp, roots.at(rk).exp);
                            }
                            CCTerm* r_ne = fc1.items[known1_off + static_cast<size_t>(nonempty_j)]->rep();
                            append_lits(exp, roots.at(r_ne).nonempty_exp);

                            return add_root(r_target, shared_p, std::move(exp),
                                            /*nonempty=*/false, {},
                                            empty_cc, roots, conflict);
                        };

                        if (s == 1) {
                            if (try_commute_deduce(fc1.items[0], fc2.items[r], 1, 0, r)) {
                                changed = true;
                            }
                            if (conflict) return conflict;
                        }
                        if (r == 1) {
                            if (try_commute_deduce(fc1.items[s], fc2.items[0], 0, 1, s)) {
                                changed = true;
                            }
                            if (conflict) return conflict;
                        }
                    }
                }
            }
        }

        if (!changed) break;
    }

    if (roots.empty()) {
        return nullptr;
    }

    // ------------------------------------------------------------------
    // Phase 3: Collapse negative contains / prefixof / suffixof / diseq
    //          between EQCs sharing a primitive periodic root into LIA.
    // ------------------------------------------------------------------

    // 3a. Negative str.contains / str.prefixof / str.suffixof
    for (const ActivePred& pred : state_.active_preds()) {
        if (pred.polarity) continue; // Only negative predicates collapse cleanly
        if (!pred.term || !pred.cc_app || pred.term->num_params() != 2 || pred.cc_app->num_args() != 2) {
            continue;
        }
        const std::string_view fn = pred.term->function()->name();
        const bool is_contains = (fn == smtlib::STR_CONTAINS);
        const bool is_fix = (fn == smtlib::STR_PREFIXOF || fn == smtlib::STR_SUFFIXOF);
        if (!is_contains && !is_fix) continue;

        CCTerm* a0 = pred.cc_app->arg(0);
        CCTerm* a1 = pred.cc_app->arg(1);
        Term* t0 = pred.term->param(0);
        Term* t1 = pred.term->param(1);

        // If the two arguments are already equal in CC, ~(contains/prefixof/suffixof x x) is UNSAT.
        if (a0->rep() == a1->rep()) {
            std::vector<Literal> cfl = {pred.lit};
            state_.explain_eq(a0, a1, cfl);
            dedup_lits(cfl);
            return state_.emit_conflict(cfl);
        }

        std::vector<Literal> root_exp;
        if (!have_same_root(a0, a1, roots, root_exp)) continue;

        // Target LIA inequality:
        //   ~(str.contains t0 t1) => len(t0) < len(t1)
        //   ~(str.prefixof t0 t1) => len(t0) > len(t1)  (i.e. len(t1) < len(t0))
        //   ~(str.suffixof t0 t1) => len(t0) > len(t1)  (i.e. len(t1) < len(t0))
        CCTerm* short_cc = is_contains ? a0 : a1;
        CCTerm* long_cc = is_contains ? a1 : a0;
        Term* short_t = is_contains ? t0 : t1;
        Term* long_t = is_contains ? t1 : t0;

        Term* lt_term = state_.mk_int_lt(state_.mk_len(short_t), state_.mk_len(long_t));
        Term* lt_pre = state_.clausifier().preprocess(lt_term);
        if (lt_pre == state_.th().true_term()) {
            state_.mark_simplified_this_check(pred.term);
            continue;
        }
        if (lt_pre == state_.th().false_term()) {
            root_exp.push_back(pred.lit);
            dedup_lits(root_exp);
            return state_.emit_conflict(root_exp);
        }
        Literal lt_lit = state_.clausifier().find_literal(lt_term);
        if (lt_lit.is_null() && lt_pre != lt_term) {
            lt_lit = state_.clausifier().find_literal(lt_pre);
        }
        if (!lt_lit.is_null()) {
            if (state_.engine().is_true(lt_lit)) {
                // len(short) < len(long) already holds on the SAT trail => predicate is entailed!
                state_.mark_simplified_this_check(pred.term);
                continue;
            }
            if (state_.engine().is_false(lt_lit)) {
                root_exp.push_back(pred.lit);
                root_exp.push_back(lt_lit.negate());
                dedup_lits(root_exp);
                return state_.emit_conflict(root_exp);
            }
        }

        // Check LinArSolve difference slack directly (handles top-level asserted `<`/`>`/`<=`
        // that Clausifier::assert_worklist does not insert into lit_cache_).
        std::vector<Literal> rel_reasons;
        LenRel lrel = check_len_rel_linar(short_cc, long_cc, short_t, long_t, rel_reasons);
        if (lrel == LenRel::Less) {
            state_.mark_simplified_this_check(pred.term);
            continue;
        }
        if (lrel == LenRel::GreaterEq) {
            root_exp.push_back(pred.lit);
            append_lits(root_exp, rel_reasons);
            dedup_lits(root_exp);
            return state_.emit_conflict(root_exp);
        }

        // Check if LinAr / CClosure already entails len(short) >= len(long) (immediate conflict)
        // or len(short) < len(long) (already satisfied).
        std::vector<Literal> len_eq_exp;
        if (state_.are_len_equal(short_cc, long_cc, &len_eq_exp)) {
            root_exp.push_back(pred.lit);
            append_lits(root_exp, len_eq_exp);
            dedup_lits(root_exp);
            return state_.emit_conflict(root_exp);
        }
        LenBounds b_short = state_.get_len_bounds(short_cc);
        LenBounds b_long = state_.get_len_bounds(long_cc);
        if (b_short.has_lb && b_long.has_ub && b_short.lb >= b_long.ub) {
            root_exp.push_back(pred.lit);
            append_lits(root_exp, b_short.lb_reasons);
            append_lits(root_exp, b_long.ub_reasons);
            dedup_lits(root_exp);
            return state_.emit_conflict(root_exp);
        }
        if (b_short.has_ub && b_long.has_lb && b_short.ub < b_long.lb) {
            state_.mark_simplified_this_check(pred.term);
            continue;
        }

        // Emit sound LIA implication lemma: (root_exp /\ pred.lit) => (str.len short) < (str.len long).
        root_exp.push_back(pred.lit);
        dedup_lits(root_exp);
        state_.emit_lemma(root_exp, lt_term, /*is_split=*/false);
        if (state_.has_conflict()) return state_.take_conflict();
    }

    // 3b. Active string disequalities: x != y => len(x) != len(y)
    for (const CClosure::DiseqEntry& d : state_.active_string_diseqs()) {
        if (!d.a || !d.b || d.reason.is_null()) continue;
        if (d.a->rep() == d.b->rep()) {
            std::vector<Literal> cfl = {d.reason};
            state_.explain_eq(d.a, d.b, cfl);
            dedup_lits(cfl);
            return state_.emit_conflict(cfl);
        }

        std::vector<Literal> root_exp;
        if (!have_same_root(d.a, d.b, roots, root_exp)) continue;

        if (state_.are_len_disequal(d.a, d.b)) {
            continue;
        }
        {
            std::vector<Literal> dummy_r;
            if (check_len_rel_linar(d.a, d.b, d.a->flat_term(), d.b->flat_term(), dummy_r) == LenRel::Less ||
                check_len_rel_linar(d.b, d.a, d.b->flat_term(), d.a->flat_term(), dummy_r) == LenRel::Less) {
                continue; // len(a) != len(b) is already entailed by LinArSolve
            }
        }

        std::vector<Literal> len_eq_exp;
        if (state_.are_len_equal(d.a, d.b, &len_eq_exp)) {
            root_exp.push_back(d.reason);
            append_lits(root_exp, len_eq_exp);
            dedup_lits(root_exp);
            return state_.emit_conflict(root_exp);
        }

        LenBounds b0 = state_.get_len_bounds(d.a);
        LenBounds b1 = state_.get_len_bounds(d.b);
        if (b0.has_lb && b0.has_ub && b1.has_lb && b1.has_ub &&
            b0.lb == b0.ub && b1.lb == b1.ub && b0.lb == b1.lb) {
            root_exp.push_back(d.reason);
            append_lits(root_exp, b0.lb_reasons);
            append_lits(root_exp, b0.ub_reasons);
            append_lits(root_exp, b1.lb_reasons);
            append_lits(root_exp, b1.ub_reasons);
            dedup_lits(root_exp);
            return state_.emit_conflict(root_exp);
        }

        Term* len_eq = state_.th().mk_eq(
            state_.mk_len(d.a->flat_term()), state_.mk_len(d.b->flat_term()));
        Term* eq_pre = state_.clausifier().preprocess(len_eq);
        if (eq_pre == state_.th().false_term()) {
            continue; // len(a) != len(b) holds unconditionally
        }
        if (eq_pre == state_.th().true_term()) {
            root_exp.push_back(d.reason);
            dedup_lits(root_exp);
            return state_.emit_conflict(root_exp);
        }
        Literal eq_lit = state_.clausifier().find_literal(len_eq);
        if (eq_lit.is_null() && eq_pre != len_eq) {
            eq_lit = state_.clausifier().find_literal(eq_pre);
        }
        if (!eq_lit.is_null()) {
            if (state_.engine().is_false(eq_lit)) {
                continue; // len(a) != len(b) already holds
            }
            if (state_.engine().is_true(eq_lit)) {
                root_exp.push_back(d.reason);
                root_exp.push_back(eq_lit);
                dedup_lits(root_exp);
                return state_.emit_conflict(root_exp);
            }
        }

        root_exp.push_back(d.reason);
        dedup_lits(root_exp);
        state_.emit_lemma(root_exp, state_.th().mk_not(len_eq), /*is_split=*/false);
        if (state_.has_conflict()) return state_.take_conflict();
    }

    return nullptr;
}

} // namespace helix::strings
