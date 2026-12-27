#include "theory/strings/string_rewriter.hpp"
#include "logic/smtlib_constants.hpp"

#include <algorithm>
#include <unordered_set>

namespace helix::strings {

namespace {

uint32_t parse_u32_fast(std::string_view s) noexcept {
    uint64_t val = 0;
    for (char c : s) {
        if (c < '0' || c > '9') return 0;
        val = val * 10u + static_cast<uint64_t>(c - '0');
        if (val > UINT32_MAX) return UINT32_MAX;
    }
    return static_cast<uint32_t>(val);
}

bool is_zero_const(const Term* t) {
    BigInt v;
    return StringRewriter::extract_int_const(t, v) && v.is_zero();
}

bool is_len_of(const Term* t, const Term* expected_str) noexcept {
    if (!t || !t->is_application()) return false;
    const auto* app = t->as_app();
    return app->function()->is_intern() &&
           app->function()->name() == smtlib::STR_LEN &&
           app->num_params() == 1 &&
           app->param(0) == expected_str;
}

bool is_indexof_zero(const Term* t, Term*& out_s, Term*& out_sub) {
    if (!t || !t->is_application()) return false;
    const auto* app = t->as_app();
    if (!app->function()->is_intern() ||
        app->function()->name() != smtlib::STR_INDEXOF ||
        app->num_params() != 3) {
        return false;
    }
    if (!is_zero_const(app->param(2))) return false;
    out_s = app->param(0);
    out_sub = app->param(1);
    return true;
}

bool has_non_empty_const_component(const std::vector<Term*>& comps) {
    for (Term* c : comps) {
        if (StringRewriter::is_string_const(c) && !StringRewriter::is_empty_string(c)) {
            return true;
        }
    }
    return false;
}

size_t sum_const_component_lens(const std::vector<Term*>& comps) {
    size_t total = 0;
    UString u;
    for (Term* c : comps) {
        if (StringRewriter::extract_string_const(c, u)) {
            total += u.size();
        }
    }
    return total;
}

bool all_const_components_contained_in(const std::vector<Term*>& comps, const UString& target) {
    UString u;
    for (Term* c : comps) {
        if (StringRewriter::extract_string_const(c, u)) {
            if (!target.contains(u)) return false;
        }
    }
    return true;
}

} // namespace

// ============================================================================
// Construction & static helpers
// ============================================================================

StringRewriter::StringRewriter(Theory& th, RegexMatchFn re_match)
    : th_(th), re_match_(std::move(re_match)) {}

bool StringRewriter::is_string_const(const Term* t) noexcept {
    return t && t->is_constant() && t->as_const()->is_string();
}

bool StringRewriter::is_empty_string(const Term* t) noexcept {
    return is_string_const(t) && t->as_const()->raw_string().empty();
}

bool StringRewriter::extract_string_const(const Term* t, UString& out) {
    if (!is_string_const(t)) return false;
    out = from_utf8(t->as_const()->raw_string());
    return true;
}

bool StringRewriter::extract_int_const(const Term* t, BigInt& out) {
    if (!t) return false;
    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (t->is_constant() && t->sort()->is_int_sort() && t->as_const()->rational().is_integral()) {
        out = t->as_const()->rational().numerator();
        return true;
    }
    if (t->is_application()) {
        const auto* app = t->as_app();
        if (!app->function()->is_intern()) return false;
        std::string_view fn = app->function()->name();
        const auto params = app->parameters();
        if (fn == smtlib::MINUS && params.size() == 1) {
            BigInt inner;
            if (extract_int_const(params[0], inner)) {
                out = -inner;
                return true;
            }
        } else if (fn == smtlib::MINUS && params.size() >= 2) {
            BigInt acc, cur;
            if (!extract_int_const(params[0], acc)) return false;
            for (size_t i = 1; i < params.size(); ++i) {
                if (!extract_int_const(params[i], cur)) return false;
                acc -= cur;
            }
            out = std::move(acc);
            return true;
        } else if (fn == smtlib::PLUS && params.size() >= 2) {
            BigInt acc(0), cur;
            for (Term* p : params) {
                if (!extract_int_const(p, cur)) return false;
                acc += cur;
            }
            out = std::move(acc);
            return true;
        } else if (fn == smtlib::MUL && params.size() >= 2) {
            BigInt acc(1), cur;
            for (Term* p : params) {
                if (!extract_int_const(p, cur)) return false;
                acc *= cur;
            }
            out = std::move(acc);
            return true;
        }
    }
    return false;
}

std::string_view StringRewriter::canonical_op_name(std::string_view name) noexcept {
    if (name == smtlib::STR_IN_RE_LEGACY) return smtlib::STR_IN_RE;
    if (name == smtlib::STR_TO_RE_LEGACY) return smtlib::STR_TO_RE;
    if (name == smtlib::STR_TO_INT_LEGACY) return smtlib::STR_TO_INT;
    if (name == smtlib::STR_FROM_INT_LEGACY) return smtlib::STR_FROM_INT;
    if (name == smtlib::RE_NOSTR_LEGACY) return smtlib::RE_NONE;
    return name;
}

void StringRewriter::flatten_concat(Term* t, std::vector<Term*>& out) {
    if (!t || is_empty_string(t)) return;
    if (t->is_application()) {
        auto* app = t->as_app();
        if (app->function()->is_intern() && app->function()->name() == smtlib::STR_CONCAT) {
            for (Term* p : app->parameters()) {
                flatten_concat(p, out);
            }
            return;
        }
    }
    out.push_back(t);
}

Term* StringRewriter::mk_string(const UString& u) const {
    return th_.string_lit(to_utf8(u));
}

Term* StringRewriter::mk_empty_string() const {
    return th_.string_lit("");
}

Term* StringRewriter::mk_int(const BigInt& v) const {
    if (!th_.int_sort()) {
        Term* p[1] = {mk_empty_string()};
        (void)th_.term(smtlib::STR_LEN, p);
    }
    return th_.numeral(v, th_.int_sort());
}

Term* StringRewriter::mk_int(int64_t v) const {
    if (!th_.int_sort()) {
        Term* p[1] = {mk_empty_string()};
        (void)th_.term(smtlib::STR_LEN, p);
    }
    return th_.numeral(v, th_.int_sort());
}

Term* StringRewriter::mk_int_add(std::span<Term* const> args) const {
    if (args.empty()) return mk_int(0);
    if (args.size() == 1) return args[0];
    return th_.term(smtlib::PLUS, args);
}

Term* StringRewriter::mk_int_le(Term* a, Term* b) const {
    Term* p[2] = {a, b};
    return th_.term(smtlib::LEQ, p);
}

Term* StringRewriter::mk_concat_norm(std::span<Term* const> parts) {
    std::vector<Term*> flat;
    flat.reserve(parts.size());
    for (Term* p : parts) {
        flatten_concat(p, flat);
    }
    std::vector<Term*> merged;
    merged.reserve(flat.size());
    UString cur_const;
    bool has_const = false;
    for (Term* c : flat) {
        UString u;
        if (extract_string_const(c, u)) {
            if (!u.empty()) {
                cur_const.append(u);
                has_const = true;
            }
        } else {
            if (has_const) {
                merged.push_back(mk_string(cur_const));
                cur_const = UString{};
                has_const = false;
            }
            merged.push_back(c);
        }
    }
    if (has_const) {
        merged.push_back(mk_string(cur_const));
    }
    if (merged.empty()) return mk_empty_string();
    if (merged.size() == 1) return merged[0];
    return th_.term(smtlib::STR_CONCAT, merged);
}

// ============================================================================
// Regex helpers
// ============================================================================

Term* StringRewriter::mk_re_none() const {
    return th_.term(smtlib::RE_NONE);
}

Term* StringRewriter::mk_re_all() const {
    return th_.term(smtlib::RE_ALL);
}

Term* StringRewriter::mk_re_allchar() const {
    return th_.term(smtlib::RE_ALLCHAR);
}

Term* StringRewriter::mk_re_empty_str() const {
    Term* p[1] = {mk_empty_string()};
    return th_.term(smtlib::STR_TO_RE, p);
}

Term* StringRewriter::mk_re_to_re(Term* s) const {
    Term* p[1] = {s};
    return th_.term(smtlib::STR_TO_RE, p);
}

bool StringRewriter::is_re_none(const Term* t) noexcept {
    if (!t || !t->is_application()) return false;
    const auto* app = t->as_app();
    if (!app->function()->is_intern() || app->num_params() != 0) return false;
    std::string_view n = app->function()->name();
    return n == smtlib::RE_NONE || n == smtlib::RE_NOSTR_LEGACY;
}

bool StringRewriter::is_re_all(const Term* t) noexcept {
    if (!t || !t->is_application()) return false;
    const auto* app = t->as_app();
    return app->function()->is_intern() && app->num_params() == 0 &&
           app->function()->name() == smtlib::RE_ALL;
}

bool StringRewriter::is_re_allchar(const Term* t) noexcept {
    if (!t || !t->is_application()) return false;
    const auto* app = t->as_app();
    return app->function()->is_intern() && app->num_params() == 0 &&
           app->function()->name() == smtlib::RE_ALLCHAR;
}

bool StringRewriter::is_re_empty_str(const Term* t) noexcept {
    if (!t || !t->is_application()) return false;
    const auto* app = t->as_app();
    if (!app->function()->is_intern() || app->num_params() != 1) return false;
    std::string_view n = app->function()->name();
    return (n == smtlib::STR_TO_RE || n == smtlib::STR_TO_RE_LEGACY) &&
           is_empty_string(app->param(0));
}

std::optional<bool> StringRewriter::eval_regex_nullable(const Term* r) {
    if (!r || !r->is_application()) return std::nullopt;
    const auto* app = r->as_app();
    if (!app->function()->is_intern()) return std::nullopt;
    std::string_view op = canonical_op_name(app->function()->name());

    if (op == smtlib::RE_NONE) return false;
    if (op == smtlib::RE_ALL) return true;
    if (op == smtlib::RE_ALLCHAR) return false;
    if (op == smtlib::STR_TO_RE && app->num_params() == 1) {
        UString u;
        if (extract_string_const(app->param(0), u)) return u.empty();
        return std::nullopt;
    }
    if (op == smtlib::RE_RANGE && app->num_params() == 2) {
        return false; // range only matches single characters (or none)
    }
    if (op == smtlib::RE_STAR && app->num_params() == 1) return true;
    if (op == smtlib::RE_OPT && app->num_params() == 1) return true;
    if (op == smtlib::RE_PLUS && app->num_params() == 1) {
        return eval_regex_nullable(app->param(0));
    }
    if (op == smtlib::RE_COMP && app->num_params() == 1) {
        auto inner = eval_regex_nullable(app->param(0));
        return inner ? std::optional<bool>(!*inner) : std::nullopt;
    }
    if (op == smtlib::RE_CONCAT) {
        bool unknown = false;
        for (Term* p : app->parameters()) {
            auto sub = eval_regex_nullable(p);
            if (!sub) unknown = true;
            else if (!*sub) return false;
        }
        return unknown ? std::nullopt : std::optional<bool>(true);
    }
    if (op == smtlib::RE_UNION) {
        bool unknown = false;
        for (Term* p : app->parameters()) {
            auto sub = eval_regex_nullable(p);
            if (!sub) unknown = true;
            else if (*sub) return true;
        }
        return unknown ? std::nullopt : std::optional<bool>(false);
    }
    if (op == smtlib::RE_INTER) {
        bool unknown = false;
        for (Term* p : app->parameters()) {
            auto sub = eval_regex_nullable(p);
            if (!sub) unknown = true;
            else if (!*sub) return false;
        }
        return unknown ? std::nullopt : std::optional<bool>(true);
    }
    if (op == smtlib::RE_DIFF && app->num_params() >= 2) {
        auto acc = eval_regex_nullable(app->param(0));
        if (acc && !*acc) return false;
        bool unknown = !acc.has_value();
        for (uint32_t i = 1; i < app->num_params(); ++i) {
            auto sub = eval_regex_nullable(app->param(i));
            if (!sub) unknown = true;
            else if (*sub) return false;
        }
        return unknown ? std::nullopt : std::optional<bool>(true);
    }
    if (op == smtlib::RE_POWER && app->num_params() == 1 && app->function()->indices().size() == 1) {
        uint32_t n = parse_u32_fast(app->function()->indices()[0]);
        if (n == 0) return true;
        return eval_regex_nullable(app->param(0));
    }
    if (op == smtlib::RE_LOOP && app->num_params() == 1 && app->function()->indices().size() == 2) {
        uint32_t lo = parse_u32_fast(app->function()->indices()[0]);
        uint32_t hi = parse_u32_fast(app->function()->indices()[1]);
        if (lo > hi) return false;
        if (lo == 0) return true;
        return eval_regex_nullable(app->param(0));
    }
    return std::nullopt;
}

std::optional<bool> StringRewriter::eval_regex_builtin(const UString& s, const Term* r, uint32_t depth) const {
    if (depth > 64 || !r || !r->is_application()) return std::nullopt;
    const auto* app = r->as_app();
    if (!app->function()->is_intern()) return std::nullopt;
    std::string_view op = canonical_op_name(app->function()->name());

    if (op == smtlib::RE_NONE) return false;
    if (op == smtlib::RE_ALL) return true;
    if (op == smtlib::RE_ALLCHAR) return s.size() == 1;
    if (op == smtlib::STR_TO_RE && app->num_params() == 1) {
        UString c;
        if (!extract_string_const(app->param(0), c)) return std::nullopt;
        return s == c;
    }
    if (op == smtlib::RE_RANGE && app->num_params() == 2) {
        UString lo, hi;
        if (!extract_string_const(app->param(0), lo) || !extract_string_const(app->param(1), hi)) {
            return std::nullopt;
        }
        if (lo.size() != 1 || hi.size() != 1 || lo[0] > hi[0]) return false;
        return s.size() == 1 && s[0] >= lo[0] && s[0] <= hi[0];
    }
    if (op == smtlib::RE_COMP && app->num_params() == 1) {
        auto sub = eval_regex_builtin(s, app->param(0), depth + 1);
        return sub ? std::optional<bool>(!*sub) : std::nullopt;
    }
    if (op == smtlib::RE_OPT && app->num_params() == 1) {
        if (s.empty()) return true;
        return eval_regex_builtin(s, app->param(0), depth + 1);
    }
    if (op == smtlib::RE_UNION) {
        bool unknown = false;
        for (Term* p : app->parameters()) {
            auto sub = eval_regex_builtin(s, p, depth + 1);
            if (!sub) unknown = true;
            else if (*sub) return true;
        }
        return unknown ? std::nullopt : std::optional<bool>(false);
    }
    if (op == smtlib::RE_INTER) {
        bool unknown = false;
        for (Term* p : app->parameters()) {
            auto sub = eval_regex_builtin(s, p, depth + 1);
            if (!sub) unknown = true;
            else if (!*sub) return false;
        }
        return unknown ? std::nullopt : std::optional<bool>(true);
    }
    if (op == smtlib::RE_DIFF && app->num_params() >= 2) {
        auto first = eval_regex_builtin(s, app->param(0), depth + 1);
        if (first && !*first) return false;
        bool unknown = !first.has_value();
        for (uint32_t i = 1; i < app->num_params(); ++i) {
            auto sub = eval_regex_builtin(s, app->param(i), depth + 1);
            if (!sub) unknown = true;
            else if (*sub) return false;
        }
        return unknown ? std::nullopt : std::optional<bool>(true);
    }
    if (op == smtlib::RE_CONCAT) {
        // Recursive split DP for modest string lengths when no external matcher is attached
        if (s.size() > 64) return std::nullopt;
        const auto params = app->parameters();
        const size_t k = params.size();
        const size_t n = s.size();
        // dp[i] = can match prefix s[0..i) with params[0..idx]
        std::vector<uint8_t> dp(n + 1, 0), next_dp(n + 1, 0);
        dp[0] = 1;
        for (size_t idx = 0; idx < k; ++idx) {
            std::fill(next_dp.begin(), next_dp.end(), 0);
            for (size_t start = 0; start <= n; ++start) {
                if (!dp[start]) continue;
                for (size_t end = start; end <= n; ++end) {
                    if (next_dp[end]) continue;
                    auto m = eval_regex_builtin(s.substr(start, end - start), params[idx], depth + 1);
                    if (!m) return std::nullopt;
                    if (*m) next_dp[end] = 1;
                }
            }
            dp.swap(next_dp);
        }
        return dp[n] != 0;
    }
    if ((op == smtlib::RE_STAR || op == smtlib::RE_PLUS) && app->num_params() == 1) {
        if (s.empty()) {
            if (op == smtlib::RE_STAR) return true;
            return eval_regex_nullable(app->param(0));
        }
        if (s.size() > 64) return std::nullopt;
        const size_t n = s.size();
        std::vector<uint8_t> dp(n + 1, 0);
        dp[0] = 1;
        for (size_t end = 1; end <= n; ++end) {
            for (size_t start = 0; start < end; ++start) {
                if (!dp[start]) continue;
                auto m = eval_regex_builtin(s.substr(start, end - start), app->param(0), depth + 1);
                if (!m) return std::nullopt;
                if (*m) {
                    dp[end] = 1;
                    break;
                }
            }
        }
        return dp[n] != 0;
    }
    if ((op == smtlib::RE_POWER || op == smtlib::RE_LOOP) && app->num_params() == 1) {
        uint32_t lo = 0, hi = 0;
        if (op == smtlib::RE_POWER && app->function()->indices().size() == 1) {
            lo = hi = parse_u32_fast(app->function()->indices()[0]);
        } else if (op == smtlib::RE_LOOP && app->function()->indices().size() == 2) {
            lo = parse_u32_fast(app->function()->indices()[0]);
            hi = parse_u32_fast(app->function()->indices()[1]);
        } else {
            return std::nullopt;
        }
        if (lo > hi) return false;
        if (s.empty()) {
            if (lo == 0) return true;
            return eval_regex_nullable(app->param(0));
        }
        if (s.size() > 64 || hi > 64) return std::nullopt;
        const size_t n = s.size();
        std::vector<uint8_t> dp(n + 1, 0), next_dp(n + 1, 0);
        dp[0] = 1;
        bool matched = (lo == 0 && n == 0);
        for (uint32_t rep = 1; rep <= hi; ++rep) {
            std::fill(next_dp.begin(), next_dp.end(), 0);
            for (size_t start = 0; start <= n; ++start) {
                if (!dp[start]) continue;
                for (size_t end = start; end <= n; ++end) {
                    if (next_dp[end]) continue;
                    auto m = eval_regex_builtin(s.substr(start, end - start), app->param(0), depth + 1);
                    if (!m) return std::nullopt;
                    if (*m) next_dp[end] = 1;
                }
            }
            dp.swap(next_dp);
            if (rep >= lo && dp[n]) matched = true;
        }
        return matched;
    }
    return std::nullopt;
}

std::optional<bool> StringRewriter::eval_in_re_ground(const UString& s, Term* r) const {
    if (re_match_) {
        if (auto res = re_match_(s, r); res.has_value()) {
            return res;
        }
    }
    return eval_regex_builtin(s, r, 0);
}

Term* StringRewriter::eval_replace_re_ground(const UString& s, Term* r, const UString& to) const {
    auto empty_m = eval_in_re_ground(UString{}, r);
    if (!empty_m) return nullptr;
    if (*empty_m) {
        return mk_string(to.concat(s));
    }
    const size_t n = s.size();
    for (size_t i = 0; i < n; ++i) {
        for (size_t len = 1; len <= n - i; ++len) {
            auto m = eval_in_re_ground(s.substr(i, len), r);
            if (!m) return nullptr;
            if (*m) {
                UString out = s.prefix(i);
                out.append(to);
                out.append(s.substr(i + len, n - (i + len)));
                return mk_string(out);
            }
        }
    }
    return mk_string(s);
}

Term* StringRewriter::eval_replace_re_all_ground(const UString& s, Term* r, const UString& to) const {
    const size_t n = s.size();
    UString out;
    size_t cur = 0;
    while (cur < n) {
        bool found = false;
        for (size_t i = cur; i < n && !found; ++i) {
            for (size_t len = 1; len <= n - i; ++len) {
                auto m = eval_in_re_ground(s.substr(i, len), r);
                if (!m) return nullptr;
                if (*m) {
                    out.append(s.substr(cur, i - cur));
                    out.append(to);
                    cur = i + len;
                    found = true;
                    break;
                }
            }
        }
        if (!found) {
            out.append(s.substr(cur, n - cur));
            break;
        }
    }
    return mk_string(out);
}

// ============================================================================
// Ground constant evaluator
// ============================================================================

Term* StringRewriter::eval_ground(Term* t) const {
    if (!t || !t->is_application()) return nullptr;
    return eval_ground(t->as_app());
}

Term* StringRewriter::eval_ground(const ApplicationTerm* app) const {
    if (!app || !app->function()->is_intern()) return nullptr;
    std::string_view op = canonical_op_name(app->function()->name());
    const auto params = app->parameters();

    if (op == smtlib::STR_CONCAT && params.size() >= 2) {
        UString acc, cur;
        for (Term* p : params) {
            if (!extract_string_const(p, cur)) return nullptr;
            acc.append(cur);
        }
        return mk_string(acc);
    }
    if (op == smtlib::STR_LEN && params.size() == 1) {
        UString s;
        if (!extract_string_const(params[0], s)) return nullptr;
        return mk_int(BigInt(static_cast<uint64_t>(s.size())));
    }
    if ((op == smtlib::STR_LT || op == smtlib::STR_LEQ) && params.size() >= 2) {
        bool strict = (op == smtlib::STR_LT);
        UString prev, cur;
        if (!extract_string_const(params[0], prev)) return nullptr;
        for (size_t i = 1; i < params.size(); ++i) {
            if (!extract_string_const(params[i], cur)) return nullptr;
            bool ok = strict ? (prev < cur) : (prev <= cur);
            if (!ok) return th_.false_term();
            prev = std::move(cur);
        }
        return th_.true_term();
    }
    if (op == smtlib::STR_AT && params.size() == 2) {
        UString s;
        BigInt idx;
        if (!extract_string_const(params[0], s) || !extract_int_const(params[1], idx)) return nullptr;
        if (idx.is_negative() || !idx.fits_u64() || idx.to_u64() >= s.size()) {
            return mk_empty_string();
        }
        return mk_string(UString::from_char(s[static_cast<size_t>(idx.to_u64())]));
    }
    if (op == smtlib::STR_SUBSTR && params.size() == 3) {
        UString s;
        BigInt idx, len;
        if (!extract_string_const(params[0], s) ||
            !extract_int_const(params[1], idx) ||
            !extract_int_const(params[2], len)) {
            return nullptr;
        }
        if (idx.is_negative() || !idx.fits_u64() || idx.to_u64() >= s.size() || len <= BigInt(0)) {
            return mk_empty_string();
        }
        size_t start = static_cast<size_t>(idx.to_u64());
        size_t avail = s.size() - start;
        size_t count = (len.fits_u64() && len.to_u64() < avail)
                           ? static_cast<size_t>(len.to_u64())
                           : avail;
        return mk_string(s.substr(start, count));
    }
    if (op == smtlib::STR_PREFIXOF && params.size() == 2) {
        UString p, s;
        if (!extract_string_const(params[0], p) || !extract_string_const(params[1], s)) return nullptr;
        return s.starts_with(p) ? th_.true_term() : th_.false_term();
    }
    if (op == smtlib::STR_SUFFIXOF && params.size() == 2) {
        UString p, s;
        if (!extract_string_const(params[0], p) || !extract_string_const(params[1], s)) return nullptr;
        return s.ends_with(p) ? th_.true_term() : th_.false_term();
    }
    if (op == smtlib::STR_CONTAINS && params.size() == 2) {
        UString s, sub;
        if (!extract_string_const(params[0], s) || !extract_string_const(params[1], sub)) return nullptr;
        return s.contains(sub) ? th_.true_term() : th_.false_term();
    }
    if (op == smtlib::STR_INDEXOF && params.size() == 3) {
        UString s, sub;
        BigInt idx;
        if (!extract_string_const(params[0], s) ||
            !extract_string_const(params[1], sub) ||
            !extract_int_const(params[2], idx)) {
            return nullptr;
        }
        if (idx.is_negative() || !idx.fits_u64() || idx.to_u64() > s.size()) {
            return mk_int(-1);
        }
        size_t start = static_cast<size_t>(idx.to_u64());
        auto pos = s.find(sub, start);
        if (!pos) return mk_int(-1);
        return mk_int(BigInt(static_cast<uint64_t>(*pos)));
    }
    if (op == smtlib::STR_REPLACE && params.size() == 3) {
        UString s, from, to;
        if (!extract_string_const(params[0], s) ||
            !extract_string_const(params[1], from) ||
            !extract_string_const(params[2], to)) {
            return nullptr;
        }
        return mk_string(s.replace_first(from, to));
    }
    if (op == smtlib::STR_REPLACE_ALL && params.size() == 3) {
        UString s, from, to;
        if (!extract_string_const(params[0], s) ||
            !extract_string_const(params[1], from) ||
            !extract_string_const(params[2], to)) {
            return nullptr;
        }
        return mk_string(s.replace_all(from, to));
    }
    if (op == smtlib::STR_REPLACE_RE && params.size() == 3) {
        UString s, to;
        if (!extract_string_const(params[0], s) || !extract_string_const(params[2], to)) return nullptr;
        return eval_replace_re_ground(s, params[1], to);
    }
    if (op == smtlib::STR_REPLACE_RE_ALL && params.size() == 3) {
        UString s, to;
        if (!extract_string_const(params[0], s) || !extract_string_const(params[2], to)) return nullptr;
        return eval_replace_re_all_ground(s, params[1], to);
    }
    if (op == smtlib::STR_IS_DIGIT && params.size() == 1) {
        UString s;
        if (!extract_string_const(params[0], s)) return nullptr;
        return (s.size() == 1 && is_ascii_digit(s[0])) ? th_.true_term() : th_.false_term();
    }
    if (op == smtlib::STR_TO_CODE && params.size() == 1) {
        UString s;
        if (!extract_string_const(params[0], s)) return nullptr;
        if (s.size() != 1) return mk_int(-1);
        return mk_int(BigInt(static_cast<uint64_t>(s[0])));
    }
    if (op == smtlib::STR_FROM_CODE && params.size() == 1) {
        BigInt n;
        if (!extract_int_const(params[0], n)) return nullptr;
        if (n.is_negative() || !n.fits_u64() || n.to_u64() > kMaxCodePoint) {
            return mk_empty_string();
        }
        return mk_string(UString::from_char(static_cast<uint32_t>(n.to_u64())));
    }
    if (op == smtlib::STR_TO_INT && params.size() == 1) {
        UString s;
        if (!extract_string_const(params[0], s)) return nullptr;
        if (s.empty()) return mk_int(-1);
        std::string digits;
        digits.reserve(s.size());
        for (uint32_t cp : s) {
            if (!is_ascii_digit(cp)) return mk_int(-1);
            digits.push_back(static_cast<char>(cp));
        }
        return mk_int(BigInt(digits, 10));
    }
    if (op == smtlib::STR_FROM_INT && params.size() == 1) {
        BigInt n;
        if (!extract_int_const(params[0], n)) return nullptr;
        if (n.is_negative()) return mk_empty_string();
        return mk_string(UString::from_ascii(n.to_string(10)));
    }
    if (op == smtlib::STR_IN_RE && params.size() == 2) {
        UString s;
        if (!extract_string_const(params[0], s)) return nullptr;
        auto m = eval_in_re_ground(s, params[1]);
        if (!m) return nullptr;
        return *m ? th_.true_term() : th_.false_term();
    }
    return nullptr;
}

// ============================================================================
// Legacy alias normalization
// ============================================================================

Term* StringRewriter::normalize_legacy_alias(Term* t) {
    if (!t || !t->is_application()) return t;
    auto* app = t->as_app();
    if (!app->function()->is_intern()) return t;
    std::string_view name = app->function()->name();
    std::string_view canon = canonical_op_name(name);
    if (canon == name) return t;
    return th_.term(canon, app->parameters());
}

// ============================================================================
// Full bottom-up fixed-point driver
// ============================================================================

Term* StringRewriter::rewrite(Term* t) {
    if (!t) return nullptr;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
    return rewrite_rec(t, memo);
}

Term* StringRewriter::rewrite_rec(Term* t, std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& memo) {
    if (!t) return nullptr;
    if (auto it = memo.find(t); it != memo.end()) return it->second;

    Term* res = t;
    switch (t->kind()) {
        case TermKind::Constant:
        case TermKind::Variable:
            break;
        case TermKind::Annotated: {
            auto* at = t->as_annot();
            Term* sub = rewrite_rec(at->subterm(), memo);
            res = (sub == at->subterm()) ? t : th_.annotated_term(at->annotations(), sub);
            break;
        }
        case TermKind::Let: {
            auto* lt = t->as_let();
            bool changed = false;
            std::vector<Term*> vals;
            vals.reserve(lt->values().size());
            for (Term* v : lt->values()) {
                Term* rv = rewrite_rec(v, memo);
                if (rv != v) changed = true;
                vals.push_back(rv);
            }
            Term* body = rewrite_rec(lt->subterm(), memo);
            if (body != lt->subterm()) changed = true;
            res = changed ? th_.let(lt->variables(), vals, body) : t;
            break;
        }
        case TermKind::Quantified: {
            auto* q = t->as_quant();
            Term* body = rewrite_rec(q->subformula(), memo);
            res = (body == q->subformula()) ? t : th_.quantified_formula(q->quantifier(), q->variables(), body);
            break;
        }
        case TermKind::Lambda: {
            auto* lm = t->as_lambda();
            Term* body = rewrite_rec(lm->subterm(), memo);
            res = (body == lm->subterm()) ? t : th_.lambda(lm->variables(), body);
            break;
        }
        case TermKind::Match: {
            auto* mt = t->as_match();
            Term* dt = rewrite_rec(mt->data_term(), memo);
            bool changed = (dt != mt->data_term());
            std::vector<MatchTerm::Case> cases;
            cases.reserve(mt->cases().size());
            for (const auto& c : mt->cases()) {
                MatchTerm::Case nc = c;
                nc.body = rewrite_rec(c.body, memo);
                if (nc.body != c.body) changed = true;
                cases.push_back(std::move(nc));
            }
            res = changed ? th_.match(dt, cases) : t;
            break;
        }
        case TermKind::Application: {
            auto* app = t->as_app();
            bool changed = false;
            std::vector<Term*> args;
            args.reserve(app->num_params());
            for (Term* p : app->parameters()) {
                Term* rp = rewrite_rec(p, memo);
                if (rp != p) changed = true;
                args.push_back(rp);
            }
            Term* rebuilt = changed ? th_.term(app->function(), args) : t;
            res = rewrite_head(rebuilt);
            if (res != rebuilt) {
                // Ensure newly synthesized subterms are also normalized
                res = rewrite_rec(res, memo);
            }
            break;
        }
    }

    memo[t] = res;
    return res;
}

Term* StringRewriter::rewrite_head(Term* t) {
    if (!t || !t->is_application()) return t;
    Term* cur = t;
    for (int iter = 0; iter < 32; ++iter) {
        if (!cur->is_application()) break;
        Term* next = rewrite_app_head(cur->as_app());
        if (next == cur) break;
        cur = next;
    }
    return cur;
}

Term* StringRewriter::rewrite_app_head(ApplicationTerm* app) {
    if (!app->function()->is_intern()) return app;

    // Normalize legacy aliases first
    std::string_view raw_name = app->function()->name();
    std::string_view op = canonical_op_name(raw_name);
    if (op != raw_name) {
        Term* norm = th_.term(op, app->parameters());
        if (norm->is_application()) app = norm->as_app();
        else return norm;
    }

    const auto params = app->parameters();

    // Trivial boolean simplification so rewritten subterms fold cleanly
    if (op == smtlib::NOT && params.size() == 1) {
        return th_.mk_not(params[0]);
    }
    if (op == smtlib::AND && params.size() >= 2) {
        bool need_fold = false;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> pos_seen;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> neg_seen;
        for (Term* p : params) {
            if (p == th_.false_term()) return th_.false_term();
            if (p == th_.true_term()) { need_fold = true; continue; }
            if (p->is_application() && p->as_app()->function()->is_intern() &&
                p->as_app()->function()->name() == smtlib::NOT &&
                p->as_app()->num_params() == 1) {
                Term* inner = p->as_app()->param(0);
                if (pos_seen.count(inner)) return th_.false_term();
                if (!neg_seen.insert(inner).second) need_fold = true;
            } else {
                if (neg_seen.count(p)) return th_.false_term();
                if (!pos_seen.insert(p).second) need_fold = true;
            }
        }
        if (need_fold) {
            std::vector<Term*> kept;
            kept.reserve(params.size());
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> emitted;
            for (Term* p : params) {
                if (p == th_.true_term()) continue;
                if (emitted.insert(p).second) kept.push_back(p);
            }
            if (kept.empty()) return th_.true_term();
            if (kept.size() == 1) return kept[0];
            return th_.mk_and(kept);
        }
        return app;
    }
    if (op == smtlib::OR && params.size() >= 2) {
        bool need_fold = false;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> pos_seen;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> neg_seen;
        for (Term* p : params) {
            if (p == th_.true_term()) return th_.true_term();
            if (p == th_.false_term()) { need_fold = true; continue; }
            if (p->is_application() && p->as_app()->function()->is_intern() &&
                p->as_app()->function()->name() == smtlib::NOT &&
                p->as_app()->num_params() == 1) {
                Term* inner = p->as_app()->param(0);
                if (pos_seen.count(inner)) return th_.true_term();
                if (!neg_seen.insert(inner).second) need_fold = true;
            } else {
                if (neg_seen.count(p)) return th_.true_term();
                if (!pos_seen.insert(p).second) need_fold = true;
            }
        }
        if (need_fold) {
            std::vector<Term*> kept;
            kept.reserve(params.size());
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> emitted;
            for (Term* p : params) {
                if (p == th_.false_term()) continue;
                if (emitted.insert(p).second) kept.push_back(p);
            }
            if (kept.empty()) return th_.false_term();
            if (kept.size() == 1) return kept[0];
            return th_.mk_or(kept);
        }
        return app;
    }
    if (op == smtlib::ITE && params.size() == 3) {
        Term* cond = params[0];
        Term* tbr = params[1];
        Term* fbr = params[2];
        if (cond == th_.true_term()) return tbr;
        if (cond == th_.false_term()) return fbr;
        if (tbr == fbr) return tbr;
        if (tbr->sort()->is_bool_sort()) {
            if (tbr == th_.true_term() && fbr == th_.false_term()) return cond;
            if (tbr == th_.false_term() && fbr == th_.true_term()) return th_.mk_not(cond);
            if (tbr == th_.true_term()) return th_.mk_or(cond, fbr);
            if (tbr == th_.false_term()) return th_.mk_and(th_.mk_not(cond), fbr);
            if (fbr == th_.true_term()) return th_.mk_or(th_.mk_not(cond), tbr);
            if (fbr == th_.false_term()) return th_.mk_and(cond, tbr);
        }
        return app;
    }

    // Equality & arithmetic comparisons involving string ops
    if (op == smtlib::EQUALS && params.size() == 2) {
        if (params[0] == params[1]) return th_.true_term();
        if (params[0]->sort()->is_bool_sort() && params[1]->sort()->is_bool_sort()) {
            if (params[0] == th_.true_term()) return params[1];
            if (params[1] == th_.true_term()) return params[0];
            if (params[0] == th_.false_term()) return th_.mk_not(params[1]);
            if (params[1] == th_.false_term()) return th_.mk_not(params[0]);
            return app;
        }
        if (params[0]->sort()->is_string_sort() && params[1]->sort()->is_string_sort()) {
            return rewrite_str_eq(params[0], params[1]);
        }
        if (params[0]->sort()->is_int_sort() && params[1]->sort()->is_int_sort()) {
            return rewrite_int_eq(params[0], params[1]);
        }
        return app;
    }
    if ((op == smtlib::GEQ || op == smtlib::GT || op == smtlib::LEQ || op == smtlib::LT) &&
        params.size() == 2 &&
        params[0]->sort()->is_int_sort() && params[1]->sort()->is_int_sort()) {
        return rewrite_arith_cmp(op, params[0], params[1]);
    }
    if (op == smtlib::MINUS && params.size() == 2 &&
        params[0]->sort()->is_int_sort() && params[1]->sort()->is_int_sort()) {
        if (params[0] == params[1]) return mk_int(0);
        BigInt v1;
        if (extract_int_const(params[1], v1) && v1.is_zero()) {
            return params[0];
        }
        BigInt v0;
        if (extract_int_const(params[0], v0) && extract_int_const(params[1], v1)) {
            return mk_int(v0 - v1);
        }
        // Affine cancellation for (- A B): e.g. (- (+ len(a) len(b) 1) (+ len(a) 1)) -> len(b).
        BigInt csum(0);
        std::unordered_map<Term*, int64_t, TermPtrHash, TermPtrEq> coeffs;
        size_t pos_orig = 0, neg_orig = 0;
        auto collect_lin = [&](auto&& self, Term* x, int64_t sign, uint32_t d) -> void {
            if (!x) return;
            if (d > 32) {
                coeffs[x] += sign;
                if (sign > 0) ++pos_orig;
                else ++neg_orig;
                return;
            }
            BigInt cv;
            if (extract_int_const(x, cv)) {
                csum = (sign > 0) ? (csum + cv) : (csum - cv);
                return;
            }
            if (x->is_application() && x->as_app()->function()->is_intern() &&
                x->as_app()->num_params() >= 1 &&
                x->as_app()->param(0)->sort()->is_int_sort()) {
                std::string_view fn = x->as_app()->function()->name();
                if (fn == smtlib::PLUS && x->as_app()->num_params() >= 2) {
                    for (Term* ch : x->as_app()->parameters()) self(self, ch, sign, d + 1);
                    return;
                }
                if (fn == smtlib::MINUS && x->as_app()->num_params() == 1) {
                    self(self, x->as_app()->param(0), -sign, d + 1);
                    return;
                }
                if (fn == smtlib::MINUS && x->as_app()->num_params() >= 2) {
                    self(self, x->as_app()->param(0), sign, d + 1);
                    for (uint32_t i = 1; i < x->as_app()->num_params(); ++i) {
                        self(self, x->as_app()->param(i), -sign, d + 1);
                    }
                    return;
                }
            }
            coeffs[x] += sign;
            if (sign > 0) ++pos_orig;
            else ++neg_orig;
        };
        collect_lin(collect_lin, params[0], +1, 0);
        collect_lin(collect_lin, params[1], -1, 0);
        std::vector<Term*> pos_terms, neg_terms;
        size_t rem_nonconst = 0;
        for (const auto& [tm, cf] : coeffs) {
            if (cf > 0) {
                for (int64_t k = 0; k < cf; ++k) pos_terms.push_back(tm);
                rem_nonconst += static_cast<size_t>(cf);
            } else if (cf < 0) {
                for (int64_t k = 0; k < -cf; ++k) neg_terms.push_back(tm);
                rem_nonconst += static_cast<size_t>(-cf);
            }
        }
        if (rem_nonconst == 0) {
            return mk_int(csum);
        }
        if (rem_nonconst < pos_orig + neg_orig) {
            auto cmp_id = [](const Term* a, const Term* b) { return a->id() < b->id(); };
            std::sort(pos_terms.begin(), pos_terms.end(), cmp_id);
            std::sort(neg_terms.begin(), neg_terms.end(), cmp_id);
            if (neg_terms.empty()) {
                if (!csum.is_zero()) pos_terms.push_back(mk_int(csum));
                return mk_int_add(pos_terms);
            }
            if (pos_terms.empty() && csum.is_zero()) {
                Term* p[1] = {mk_int_add(neg_terms)};
                return th_.term(smtlib::MINUS, p);
            }
            if (csum > BigInt(0)) pos_terms.push_back(mk_int(csum));
            else if (csum < BigInt(0)) neg_terms.push_back(mk_int(-csum));
            Term* p[2] = {mk_int_add(pos_terms), mk_int_add(neg_terms)};
            return th_.term(smtlib::MINUS, p);
        }
        return app;
    }
    if (op == smtlib::PLUS && params.size() >= 2 && params[0]->sort()->is_int_sort()) {
        // Canonicalize integer `+`: flatten nested `+`, combine all constants, sort non-constant
        // summands by Term::id(), and place any non-zero constant last. Eliminates 2^depth
        // DAG duplication from commuted summands like (+ 1 (str.indexof ...)) vs (+ (str.indexof ...) 1).
        BigInt csum(0), v;
        std::vector<Term*> non_const;
        non_const.reserve(params.size());
        bool flattened = false;
        size_t const_cnt = 0;
        std::vector<Term*> work(params.rbegin(), params.rend());
        while (!work.empty()) {
            Term* p = work.back();
            work.pop_back();
            if (extract_int_const(p, v)) {
                csum += v;
                ++const_cnt;
            } else if (p->is_application() && p->as_app()->function()->is_intern() &&
                       p->as_app()->function()->name() == smtlib::PLUS &&
                       p->as_app()->num_params() >= 2 &&
                       p->as_app()->param(0)->sort()->is_int_sort()) {
                flattened = true;
                auto sub = p->as_app()->parameters();
                for (size_t i = sub.size(); i-- > 0;) work.push_back(sub[i]);
            } else {
                non_const.push_back(p);
            }
        }
        if (non_const.empty()) return mk_int(csum);
        std::sort(non_const.begin(), non_const.end(), [](const Term* a, const Term* b) {
            return a->id() < b->id();
        });
        if (!csum.is_zero()) {
            non_const.push_back(mk_int(csum));
        }
        bool changed = flattened || (non_const.size() != params.size()) || (const_cnt >= 2);
        if (!changed) {
            for (size_t i = 0; i < params.size(); ++i) {
                if (non_const[i] != params[i]) { changed = true; break; }
            }
        }
        if (changed) {
            return mk_int_add(non_const);
        }
        return app;
    }

    // Regex operators
    if (app->sort()->is_reglan_sort()) {
        return rewrite_regex(app);
    }

    // String operators
    if (op == smtlib::STR_CONCAT) return rewrite_concat(app);
    if (op == smtlib::STR_LEN) return rewrite_len(app);
    if (op == smtlib::STR_CONTAINS && params.size() == 2) return rewrite_contains(params[0], params[1]);
    if (op == smtlib::STR_PREFIXOF && params.size() == 2) return rewrite_prefixof(params[0], params[1]);
    if (op == smtlib::STR_SUFFIXOF && params.size() == 2) return rewrite_suffixof(params[0], params[1]);
    if (op == smtlib::STR_AT && params.size() == 2) return rewrite_at(params[0], params[1]);
    if (op == smtlib::STR_SUBSTR && params.size() == 3) return rewrite_substr(params[0], params[1], params[2]);
    if (op == smtlib::STR_INDEXOF && params.size() == 3) return rewrite_indexof(params[0], params[1], params[2]);
    if (op == smtlib::STR_REPLACE && params.size() == 3) return rewrite_replace(params[0], params[1], params[2]);
    if (op == smtlib::STR_REPLACE_ALL && params.size() == 3) return rewrite_replace_all(params[0], params[1], params[2]);
    if (op == smtlib::STR_REPLACE_RE && params.size() == 3) return rewrite_replace_re(params[0], params[1], params[2]);
    if (op == smtlib::STR_REPLACE_RE_ALL && params.size() == 3) return rewrite_replace_re_all(params[0], params[1], params[2]);
    if (op == smtlib::STR_LT) return rewrite_str_lt(app);
    if (op == smtlib::STR_LEQ) return rewrite_str_leq(app);
    if (op == smtlib::STR_IS_DIGIT && params.size() == 1) return rewrite_is_digit(params[0]);
    if (op == smtlib::STR_TO_CODE && params.size() == 1) return rewrite_to_code(params[0]);
    if (op == smtlib::STR_FROM_CODE && params.size() == 1) return rewrite_from_code(params[0]);
    if (op == smtlib::STR_TO_INT && params.size() == 1) return rewrite_to_int(params[0]);
    if (op == smtlib::STR_FROM_INT && params.size() == 1) return rewrite_from_int(params[0]);
    if (op == smtlib::STR_IN_RE && params.size() == 2) return rewrite_in_re(params[0], params[1]);

    return app;
}

// ============================================================================
// String operator rewrites
// ============================================================================

Term* StringRewriter::rewrite_concat(ApplicationTerm* app) {
    return mk_concat_norm(app->parameters());
}

Term* StringRewriter::rewrite_len(ApplicationTerm* app) {
    if (app->num_params() != 1) return app;
    Term* arg = app->param(0);
    UString u;
    if (extract_string_const(arg, u)) {
        return mk_int(BigInt(static_cast<uint64_t>(u.size())));
    }
    if (arg->is_application() && arg->as_app()->function()->is_intern()) {
        auto* inner = arg->as_app();
        std::string_view iname = canonical_op_name(inner->function()->name());
        if (iname == smtlib::STR_CONCAT) {
            std::vector<Term*> comps;
            flatten_concat(arg, comps);
            BigInt const_len(0);
            std::vector<Term*> sum_args;
            for (Term* c : comps) {
                if (extract_string_const(c, u)) {
                    const_len += BigInt(static_cast<uint64_t>(u.size()));
                } else {
                    Term* lp[1] = {c};
                    sum_args.push_back(th_.term(smtlib::STR_LEN, lp));
                }
            }
            if (!const_len.is_zero() || sum_args.empty()) {
                sum_args.push_back(mk_int(const_len));
            }
            return mk_int_add(sum_args);
        }
        if (iname == smtlib::STR_FROM_CODE && inner->num_params() == 1) {
            Term* n = inner->param(0);
            Term* c1 = mk_int_le(mk_int(0), n);
            Term* c2 = mk_int_le(n, mk_int(static_cast<int64_t>(kMaxCodePoint)));
            return th_.mk_ite(th_.mk_and(c1, c2), mk_int(1), mk_int(0));
        }
        if ((iname == smtlib::STR_REPLACE || iname == smtlib::STR_REPLACE_ALL) &&
            inner->num_params() == 3) {
            UString from, to;
            if (extract_string_const(inner->param(1), from) &&
                extract_string_const(inner->param(2), to)) {
                if (from.size() == to.size() && (!from.empty() || iname == smtlib::STR_REPLACE_ALL)) {
                    Term* lp[1] = {inner->param(0)};
                    return th_.term(smtlib::STR_LEN, lp);
                }
            }
        }
    }
    return app;
}

Term* StringRewriter::rewrite_str_eq(Term* lhs, Term* rhs) {
    if (lhs == rhs) return th_.true_term();
    UString ul, ur;
    if (extract_string_const(lhs, ul) && extract_string_const(rhs, ur)) {
        return (ul == ur) ? th_.true_term() : th_.false_term();
    }

    // Invertible constant equalities: (= (str.from_int n) const) and (= (str.from_code n) const)
    auto try_from_op_eq_const = [&](Term* fn_term, Term* const_term) -> Term* {
        UString c;
        if (!extract_string_const(const_term, c)) return nullptr;
        if (!fn_term->is_application() || !fn_term->as_app()->function()->is_intern() ||
            fn_term->as_app()->num_params() != 1) {
            return nullptr;
        }
        std::string_view op = canonical_op_name(fn_term->as_app()->function()->name());
        Term* n = fn_term->as_app()->param(0);
        if (op == smtlib::STR_FROM_INT) {
            if (c.empty()) {
                Term* lt_p[2] = {n, mk_int(0)};
                return th_.term(smtlib::LT, lt_p);
            }
            if (c.size() == 1 && c[0] == '0') {
                return th_.mk_eq(n, mk_int(0));
            }
            // Canonical positive decimal string: [1-9][0-9]* (no leading zero)
            if (c[0] < '1' || c[0] > '9') return th_.false_term();
            std::string digits;
            digits.reserve(c.size());
            for (uint32_t cp : c) {
                if (!is_ascii_digit(cp)) return th_.false_term();
                digits.push_back(static_cast<char>(cp));
            }
            return th_.mk_eq(n, mk_int(BigInt(digits, 10)));
        }
        if (op == smtlib::STR_FROM_CODE) {
            if (c.empty()) {
                Term* lt0[2] = {n, mk_int(0)};
                Term* gt_max[2] = {n, mk_int(static_cast<int64_t>(kMaxCodePoint))};
                return th_.mk_or(th_.term(smtlib::LT, lt0), th_.term(smtlib::GT, gt_max));
            }
            if (c.size() == 1) {
                return th_.mk_eq(n, mk_int(BigInt(static_cast<uint64_t>(c[0]))));
            }
            return th_.false_term();
        }
        return nullptr;
    };
    if (Term* inv = try_from_op_eq_const(lhs, rhs)) return inv;
    if (Term* inv = try_from_op_eq_const(rhs, lhs)) return inv;

    std::vector<Term*> L, R;
    flatten_concat(lhs, L);
    flatten_concat(rhs, R);

    auto make_empty_eqs = [&](const std::vector<Term*>& side) -> Term* {
        if (has_non_empty_const_component(side)) return th_.false_term();
        if (side.empty()) return th_.true_term();
        std::vector<Term*> conj;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
        Term* emp = mk_empty_string();
        for (Term* c : side) {
            if (seen.insert(c).second) {
                conj.push_back(th_.mk_eq(c, emp));
            }
        }
        return th_.mk_and(conj);
    };

    if (L.empty()) return make_empty_eqs(R);
    if (R.empty()) return make_empty_eqs(L);

    size_t l_begin = 0, l_end = L.size();
    size_t r_begin = 0, r_end = R.size();
    bool stripped = false;

    // Strip matching prefixes (identical terms or constant prefixes)
    while (l_begin < l_end && r_begin < r_end) {
        if (L[l_begin] == R[r_begin]) {
            ++l_begin;
            ++r_begin;
            stripped = true;
            continue;
        }
        if (extract_string_const(L[l_begin], ul) && extract_string_const(R[r_begin], ur)) {
            size_t cp = ul.common_prefix_len(ur);
            if (cp == 0 || (cp < ul.size() && cp < ur.size())) {
                return th_.false_term();
            }
            stripped = true;
            if (cp == ul.size() && cp == ur.size()) {
                ++l_begin;
                ++r_begin;
            } else if (cp == ul.size()) {
                ++l_begin;
                R[r_begin] = mk_string(ur.substr(cp, ur.size() - cp));
            } else {
                ++r_begin;
                L[l_begin] = mk_string(ul.substr(cp, ul.size() - cp));
            }
            continue;
        }
        break;
    }

    // Strip matching suffixes (identical terms or constant suffixes)
    while (l_begin < l_end && r_begin < r_end) {
        if (L[l_end - 1] == R[r_end - 1]) {
            --l_end;
            --r_end;
            stripped = true;
            continue;
        }
        if (extract_string_const(L[l_end - 1], ul) && extract_string_const(R[r_end - 1], ur)) {
            size_t cs = ul.common_suffix_len(ur);
            if (cs == 0 || (cs < ul.size() && cs < ur.size())) {
                return th_.false_term();
            }
            stripped = true;
            if (cs == ul.size() && cs == ur.size()) {
                --l_end;
                --r_end;
            } else if (cs == ul.size()) {
                --l_end;
                R[r_end - 1] = mk_string(ur.prefix(ur.size() - cs));
            } else {
                --r_end;
                L[l_end - 1] = mk_string(ul.prefix(ul.size() - cs));
            }
            continue;
        }
        break;
    }

    std::vector<Term*> Ln(L.begin() + static_cast<std::ptrdiff_t>(l_begin),
                          L.begin() + static_cast<std::ptrdiff_t>(l_end));
    std::vector<Term*> Rn(R.begin() + static_cast<std::ptrdiff_t>(r_begin),
                          R.begin() + static_cast<std::ptrdiff_t>(r_end));

    if (Ln.empty() && Rn.empty()) return th_.true_term();
    if (Ln.empty()) return make_empty_eqs(Rn);
    if (Rn.empty()) return make_empty_eqs(Ln);

    // Constant length/substring conflict check against opposite side
    if (Ln.size() == 1 && extract_string_const(Ln[0], ul)) {
        if (sum_const_component_lens(Rn) > ul.size() || !all_const_components_contained_in(Rn, ul)) {
            return th_.false_term();
        }
    }
    if (Rn.size() == 1 && extract_string_const(Rn[0], ur)) {
        if (sum_const_component_lens(Ln) > ur.size() || !all_const_components_contained_in(Ln, ur)) {
            return th_.false_term();
        }
    }

    // Immediate self-cycle conflict: x = ... ++ x ++ ... ++ non_empty_const
    if (Ln.size() == 1 && !is_string_const(Ln[0])) {
        if (std::find(Rn.begin(), Rn.end(), Ln[0]) != Rn.end() && has_non_empty_const_component(Rn)) {
            return th_.false_term();
        }
    }
    if (Rn.size() == 1 && !is_string_const(Rn[0])) {
        if (std::find(Ln.begin(), Ln.end(), Rn[0]) != Ln.end() && has_non_empty_const_component(Ln)) {
            return th_.false_term();
        }
    }

    if (!stripped) {
        return th_.mk_eq(lhs, rhs);
    }
    return th_.mk_eq(mk_concat_norm(Ln), mk_concat_norm(Rn));
}

Term* StringRewriter::rewrite_int_eq(Term* lhs, Term* rhs) {
    // (= (str.indexof s t 0) (- 1)) <=> (not (str.contains s t))
    // (= (str.len s) 0) <=> (= s "")
    // (= (str.to_code s) c) <=> exact char / length condition
    // (= (str.to_int s) c) <=> exact regex condition
    auto try_oriented = [&](Term* a, Term* b) -> Term* {
        BigInt val;
        if (!extract_int_const(b, val)) return nullptr;
        // Fold (= (ite c k1 k2) k) when k1, k2, k are integer constants (huge win on PyEx/Leetcode).
        if (a->is_application() && a->as_app()->function()->is_intern() &&
            a->as_app()->function()->name() == smtlib::ITE && a->as_app()->num_params() == 3) {
            BigInt k1, k2;
            if (extract_int_const(a->as_app()->param(1), k1) &&
                extract_int_const(a->as_app()->param(2), k2)) {
                const bool m1 = (k1 == val);
                const bool m2 = (k2 == val);
                if (m1 && m2) return th_.true_term();
                if (m1 && !m2) return a->as_app()->param(0);
                if (!m1 && m2) return th_.mk_not(a->as_app()->param(0));
                return th_.false_term();
            }
        }
        Term* s = nullptr;
        Term* sub = nullptr;
        if (is_indexof_zero(a, s, sub) && val == BigInt(-1)) {
            Term* cp[2] = {s, sub};
            return th_.mk_not(th_.term(smtlib::STR_CONTAINS, cp));
        }
        if (a->is_application() && a->as_app()->function()->is_intern() &&
            a->as_app()->num_params() == 1) {
            std::string_view op = canonical_op_name(a->as_app()->function()->name());
            Term* arg = a->as_app()->param(0);
            if (op == smtlib::STR_LEN) {
                if (val.is_negative()) return th_.false_term();
                if (val.is_zero()) return th_.mk_eq(arg, mk_empty_string());
                if (val >= BigInt(2) && arg->is_application() && arg->as_app()->function()->is_intern() &&
                    arg->as_app()->function()->name() == smtlib::STR_AT) {
                    return th_.false_term();
                }
            } else if (op == smtlib::STR_TO_CODE) {
                if (val < BigInt(-1) || val > BigInt(static_cast<uint64_t>(kMaxCodePoint))) {
                    return th_.false_term();
                }
                if (val == BigInt(-1)) {
                    Term* lp[1] = {arg};
                    return th_.mk_not(th_.mk_eq(th_.term(smtlib::STR_LEN, lp), mk_int(1)));
                }
                return th_.mk_eq(arg, mk_string(UString::from_char(static_cast<uint32_t>(val.to_u64()))));
            } else if (op == smtlib::STR_TO_INT) {
                if (val < BigInt(-1)) return th_.false_term();
                if (val == BigInt(-1)) {
                    Term* rng_p[2] = {th_.string_lit("0"), th_.string_lit("9")};
                    Term* dig = th_.term(smtlib::RE_RANGE, rng_p);
                    Term* re_digits = mk_re_concat_norm({dig, mk_re_star_norm(dig)});
                    Term* in_p[2] = {arg, re_digits};
                    return th_.mk_not(th_.term(smtlib::STR_IN_RE, in_p));
                }
                Term* re_zero = mk_re_to_re(th_.string_lit("0"));
                if (val.is_zero()) {
                    Term* re_zeros = mk_re_concat_norm({re_zero, mk_re_star_norm(re_zero)});
                    Term* in_p[2] = {arg, re_zeros};
                    return th_.term(smtlib::STR_IN_RE, in_p);
                }
                Term* re_val = mk_re_to_re(mk_string(UString::from_ascii(val.to_string(10))));
                Term* re_pat = mk_re_concat_norm({mk_re_star_norm(re_zero), re_val});
                Term* in_p[2] = {arg, re_pat};
                return th_.term(smtlib::STR_IN_RE, in_p);
            }
        }
        return nullptr;
    };
    if (Term* r = try_oriented(lhs, rhs)) return r;
    if (Term* r = try_oriented(rhs, lhs)) return r;
    return th_.mk_eq(lhs, rhs);
}

Term* StringRewriter::rewrite_arith_cmp(std::string_view op, Term* lhs, Term* rhs) {
    // Constant-constant integer comparison folding (cleans up trivial (<= 0 0) / (>= 0 0) guards).
    BigInt cl, cr;
    if (extract_int_const(lhs, cl) && extract_int_const(rhs, cr)) {
        bool ok = false;
        if (op == smtlib::LT) ok = (cl < cr);
        else if (op == smtlib::LEQ) ok = (cl <= cr);
        else if (op == smtlib::GT) ok = (cl > cr);
        else if (op == smtlib::GEQ) ok = (cl >= cr);
        return ok ? th_.true_term() : th_.false_term();
    }

    auto flip_cmp = [](std::string_view cmp) -> std::string_view {
        if (cmp == smtlib::LT) return smtlib::GT;
        if (cmp == smtlib::LEQ) return smtlib::GEQ;
        if (cmp == smtlib::GT) return smtlib::LT;
        return smtlib::LEQ;
    };

    // Push constant comparisons into string-valued integer ITEs (e.g. Python signed str.to_int):
    //   cmp(ite(C, t1, t2), k) -> ite(C, cmp(t1, k), cmp(t2, k))
    //   cmp((- x), k)          -> flip_cmp(cmp)(x, -k)
    auto is_string_int_expr = [](const Term* x) -> bool {
        if (!x || !x->is_application() || !x->as_app()->function()->is_intern()) return false;
        const auto* a = x->as_app();
        std::string_view fn = canonical_op_name(a->function()->name());
        if (fn == smtlib::MINUS && a->num_params() == 1) {
            Term* inner = a->param(0);
            if (!inner || !inner->is_application() || !inner->as_app()->function()->is_intern()) return false;
            fn = canonical_op_name(inner->as_app()->function()->name());
        }
        return fn == smtlib::STR_TO_INT || fn == smtlib::STR_TO_CODE ||
               fn == smtlib::STR_LEN || fn == smtlib::STR_INDEXOF;
    };
    auto try_push_ite_or_neg = [&](Term* expr, std::string_view cmp, const BigInt& k) -> Term* {
        if (!expr || !expr->is_application() || !expr->as_app()->function()->is_intern()) return nullptr;
        const auto* a = expr->as_app();
        std::string_view fn = a->function()->name();
        if (fn == smtlib::MINUS && a->num_params() == 1 && is_string_int_expr(a->param(0))) {
            Term* p[2] = {a->param(0), mk_int(-k)};
            return th_.term(flip_cmp(cmp), p);
        }
        if (fn == smtlib::ITE && a->num_params() == 3 &&
            (is_string_int_expr(a->param(1)) || is_string_int_expr(a->param(2)))) {
            Term* kt = mk_int(k);
            Term* p1[2] = {a->param(1), kt};
            Term* p2[2] = {a->param(2), kt};
            return th_.mk_ite(a->param(0), th_.term(cmp, p1), th_.term(cmp, p2));
        }
        return nullptr;
    };
    if (extract_int_const(rhs, cr)) {
        if (Term* r = try_push_ite_or_neg(lhs, op, cr)) return r;
    }
    if (extract_int_const(lhs, cl)) {
        if (Term* r = try_push_ite_or_neg(rhs, flip_cmp(op), cl)) return r;
    }

    // (>= (str.indexof s t 0) 0) <=> (str.contains s t)
    // (<  (str.indexof s t 0) 0) <=> (not (str.contains s t))
    // (<= 0 (str.indexof s t 0)) <=> (str.contains s t)
    // (>  0 (str.indexof s t 0)) <=> (not (str.contains s t))
    // (>  (str.indexof s t 0) (- 1)) <=> (str.contains s t)
    // (<= (str.indexof s t 0) (- 1)) <=> (not (str.contains s t))
    Term* s = nullptr;
    Term* sub = nullptr;
    BigInt c;
    if (is_indexof_zero(lhs, s, sub) && extract_int_const(rhs, c)) {
        Term* cp[2] = {s, sub};
        if ((op == smtlib::GEQ && c.is_zero()) || (op == smtlib::GT && c == BigInt(-1))) {
            return th_.term(smtlib::STR_CONTAINS, cp);
        }
        if ((op == smtlib::LT && c.is_zero()) || (op == smtlib::LEQ && c == BigInt(-1))) {
            return th_.mk_not(th_.term(smtlib::STR_CONTAINS, cp));
        }
    }
    if (is_indexof_zero(rhs, s, sub) && extract_int_const(lhs, c)) {
        Term* cp[2] = {s, sub};
        if ((op == smtlib::LEQ && c.is_zero()) || (op == smtlib::LT && c == BigInt(-1))) {
            return th_.term(smtlib::STR_CONTAINS, cp);
        }
        if ((op == smtlib::GT && c.is_zero()) || (op == smtlib::GEQ && c == BigInt(-1))) {
            return th_.mk_not(th_.term(smtlib::STR_CONTAINS, cp));
        }
    }
    // (<= 0 (str.len s)) / (>= (str.len s) 0) -> true; (< (str.len s) 0) -> false
    auto is_len = [](const Term* x) {
        return x->is_application() && x->as_app()->function()->is_intern() &&
               x->as_app()->function()->name() == smtlib::STR_LEN && x->as_app()->num_params() == 1;
    };
    auto is_str_at = [](const Term* x) {
        return x && x->is_application() && x->as_app()->function()->is_intern() &&
               x->as_app()->function()->name() == smtlib::STR_AT;
    };
    if (is_len(lhs) && extract_int_const(rhs, c)) {
        Term* sarg = lhs->as_app()->param(0);
        if (op == smtlib::GEQ && c <= BigInt(0)) return th_.true_term();
        if (op == smtlib::GT && c < BigInt(0)) return th_.true_term();
        if (op == smtlib::LT && c <= BigInt(0)) return th_.false_term();
        if (op == smtlib::LEQ && c < BigInt(0)) return th_.false_term();
        if (is_str_at(sarg)) {
            // 0 <= len(str.at(s, i)) <= 1 always holds!
            if ((op == smtlib::GT && c >= BigInt(1)) || (op == smtlib::GEQ && c >= BigInt(2))) {
                return th_.false_term();
            }
            if ((op == smtlib::LEQ && c >= BigInt(1)) || (op == smtlib::LT && c >= BigInt(2))) {
                return th_.true_term();
            }
        }
        if (op == smtlib::LEQ && c.is_zero()) {
            return th_.mk_eq(sarg, mk_empty_string());
        }
        if (op == smtlib::GT && c.is_zero()) {
            return th_.mk_not(th_.mk_eq(sarg, mk_empty_string()));
        }
    }
    if (is_len(rhs) && extract_int_const(lhs, c)) {
        Term* sarg = rhs->as_app()->param(0);
        if (op == smtlib::LEQ && c <= BigInt(0)) return th_.true_term();
        if (op == smtlib::LT && c < BigInt(0)) return th_.true_term();
        if (op == smtlib::GT && c <= BigInt(0)) return th_.false_term();
        if (op == smtlib::GEQ && c < BigInt(0)) return th_.false_term();
        if (is_str_at(sarg)) {
            if ((op == smtlib::LT && c >= BigInt(1)) || (op == smtlib::LEQ && c >= BigInt(2))) {
                return th_.false_term();
            }
            if ((op == smtlib::GEQ && c >= BigInt(1)) || (op == smtlib::GT && c >= BigInt(2))) {
                return th_.true_term();
            }
        }
        if (op == smtlib::GEQ && c.is_zero()) {
            return th_.mk_eq(sarg, mk_empty_string());
        }
        if (op == smtlib::LT && c.is_zero()) {
            return th_.mk_not(th_.mk_eq(sarg, mk_empty_string()));
        }
    }

    // Constant comparisons against str.to_int(s) and str.to_code(s)
    auto rewrite_unary_cmp = [&](Term* x, std::string_view cmp, const BigInt& k) -> Term* {
        if (!x->is_application() || !x->as_app()->function()->is_intern() ||
            x->as_app()->num_params() != 1) {
            return nullptr;
        }
        std::string_view fn = canonical_op_name(x->as_app()->function()->name());
        Term* arg = x->as_app()->param(0);
        if (fn == smtlib::STR_TO_INT) {
            if ((cmp == smtlib::LT && k <= BigInt(-1)) || (cmp == smtlib::LEQ && k <= BigInt(-2))) {
                return th_.false_term();
            }
            if ((cmp == smtlib::GEQ && k <= BigInt(-1)) || (cmp == smtlib::GT && k <= BigInt(-2))) {
                return th_.true_term();
            }
            auto mk_is_digits = [&]() -> Term* {
                Term* rng_p[2] = {th_.string_lit("0"), th_.string_lit("9")};
                Term* dig = th_.term(smtlib::RE_RANGE, rng_p);
                Term* re_digits = mk_re_concat_norm({dig, mk_re_star_norm(dig)});
                Term* in_p[2] = {arg, re_digits};
                return th_.term(smtlib::STR_IN_RE, in_p);
            };
            auto mk_is_pos_int = [&]() -> Term* {
                Term* rng09[2] = {th_.string_lit("0"), th_.string_lit("9")};
                Term* dig = th_.term(smtlib::RE_RANGE, rng09);
                Term* dig_star = mk_re_star_norm(dig);
                Term* rng19[2] = {th_.string_lit("1"), th_.string_lit("9")};
                Term* nz = th_.term(smtlib::RE_RANGE, rng19);
                Term* re_pos = mk_re_concat_norm({dig_star, nz, dig_star});
                Term* in_p[2] = {arg, re_pos};
                return th_.term(smtlib::STR_IN_RE, in_p);
            };
            if ((cmp == smtlib::GEQ && k.is_zero()) || (cmp == smtlib::GT && k == BigInt(-1))) {
                return mk_is_digits();
            }
            if ((cmp == smtlib::LT && k.is_zero()) || (cmp == smtlib::LEQ && k == BigInt(-1))) {
                return th_.mk_not(mk_is_digits());
            }
            if ((cmp == smtlib::GT && k.is_zero()) || (cmp == smtlib::GEQ && k == BigInt(1))) {
                return mk_is_pos_int();
            }
            if ((cmp == smtlib::LEQ && k.is_zero()) || (cmp == smtlib::LT && k == BigInt(1))) {
                return th_.mk_not(mk_is_pos_int());
            }
        } else if (fn == smtlib::STR_TO_CODE) {
            const BigInt max_cp(static_cast<uint64_t>(kMaxCodePoint));
            if ((cmp == smtlib::LT && k <= BigInt(-1)) || (cmp == smtlib::LEQ && k <= BigInt(-2)) ||
                (cmp == smtlib::GT && k >= max_cp) || (cmp == smtlib::GEQ && k > max_cp)) {
                return th_.false_term();
            }
            if ((cmp == smtlib::GEQ && k <= BigInt(-1)) || (cmp == smtlib::GT && k <= BigInt(-2)) ||
                (cmp == smtlib::LEQ && k >= max_cp) || (cmp == smtlib::LT && k > max_cp)) {
                return th_.true_term();
            }
            if ((cmp == smtlib::GEQ && k.is_zero()) || (cmp == smtlib::GT && k == BigInt(-1))) {
                Term* lp[1] = {arg};
                return th_.mk_eq(th_.term(smtlib::STR_LEN, lp), mk_int(1));
            }
            if ((cmp == smtlib::LT && k.is_zero()) || (cmp == smtlib::LEQ && k == BigInt(-1))) {
                Term* lp[1] = {arg};
                return th_.mk_not(th_.mk_eq(th_.term(smtlib::STR_LEN, lp), mk_int(1)));
            }
        }
        return nullptr;
    };
    if (extract_int_const(rhs, c)) {
        if (Term* r = rewrite_unary_cmp(lhs, op, c)) return r;
    }
    if (extract_int_const(lhs, c)) {
        if (Term* r = rewrite_unary_cmp(rhs, flip_cmp(op), c)) return r;
    }
    Term* p[2] = {lhs, rhs};
    return th_.term(op, p);
}

Term* StringRewriter::rewrite_contains(Term* s, Term* sub) {
    if (s == sub || is_empty_string(sub)) return th_.true_term();
    UString us, usub;
    bool s_const = extract_string_const(s, us);
    bool sub_const = extract_string_const(sub, usub);
    if (s_const && sub_const) {
        return us.contains(usub) ? th_.true_term() : th_.false_term();
    }
    if (is_empty_string(s)) {
        return th_.mk_eq(sub, mk_empty_string());
    }

    std::vector<Term*> S, T;
    flatten_concat(s, S);
    flatten_concat(sub, T);

    // Check if T is a contiguous subsequence of S
    if (!T.empty() && T.size() <= S.size()) {
        auto it = std::search(S.begin(), S.end(), T.begin(), T.end());
        if (it != S.end()) return th_.true_term();
    }

    // If sub is a constant, check if any constant component of S contains it,
    // and strip non-overlapping leading/trailing constant characters from S.
    if (sub_const) {
        UString c;
        for (Term* comp : S) {
            if (extract_string_const(comp, c) && c.contains(usub)) {
                return th_.true_term();
            }
        }
        bool changed = false;
        const size_t k = usub.size(); // k >= 1 since empty handled above
        if (!S.empty() && extract_string_const(S.front(), c)) {
            if (c.size() >= k) {
                // Keep at most k - 1 trailing chars of c (longest suffix that could overlap prefix of usub)
                size_t keep = k - 1;
                while (keep > 0 && !usub.starts_with(c.suffix(keep))) --keep;
                if (keep < c.size()) {
                    changed = true;
                    if (keep == 0) S.erase(S.begin());
                    else S.front() = mk_string(c.suffix(keep));
                }
            } else {
                size_t keep = c.size();
                while (keep > 0 && !usub.starts_with(c.suffix(keep))) --keep;
                if (keep < c.size()) {
                    changed = true;
                    if (keep == 0) S.erase(S.begin());
                    else S.front() = mk_string(c.suffix(keep));
                }
            }
        }
        if (!S.empty() && extract_string_const(S.back(), c)) {
            size_t keep = std::min(c.size(), k - 1);
            while (keep > 0 && !usub.ends_with(c.prefix(keep))) --keep;
            if (keep < c.size()) {
                changed = true;
                if (keep == 0) S.pop_back();
                else S.back() = mk_string(c.prefix(keep));
            }
        }
        if (changed) {
            Term* cp[2] = {mk_concat_norm(S), sub};
            return th_.term(smtlib::STR_CONTAINS, cp);
        }
    }

    if (s_const) {
        if (sum_const_component_lens(T) > us.size() || !all_const_components_contained_in(T, us)) {
            return th_.false_term();
        }
        // str.contains(const_str, str.at(x, i)): since len(str.at(x, i)) <= 1,
        // rewrite directly to a compact 1-state regex `str.in_re(sub, "" | CharSet(const_str))`
        // instead of creating symbolic prefix/suffix Skolems and N-way word splits.
        if (!us.empty() && us.size() <= 128 &&
            sub->is_application() && sub->as_app()->function()->is_intern() &&
            sub->as_app()->function()->name() == smtlib::STR_AT) {
            std::vector<uint32_t> cps;
            cps.reserve(us.size());
            for (uint32_t cp : us) cps.push_back(cp);
            std::sort(cps.begin(), cps.end());
            cps.erase(std::unique(cps.begin(), cps.end()), cps.end());

            std::vector<Term*> alts;
            alts.push_back(mk_re_empty_str());
            for (size_t i = 0; i < cps.size(); ) {
                size_t j = i;
                while (j + 1 < cps.size() && cps[j + 1] == cps[j] + 1) ++j;
                if (i == j) {
                    alts.push_back(mk_re_to_re(mk_string(UString::from_char(cps[i]))));
                } else {
                    Term* rp[2] = {
                        mk_string(UString::from_char(cps[i])),
                        mk_string(UString::from_char(cps[j]))
                    };
                    alts.push_back(th_.term(smtlib::RE_RANGE, rp));
                }
                i = j + 1;
            }
            Term* re_u = (alts.size() == 1) ? alts[0] : th_.term(smtlib::RE_UNION, alts);
            Term* ip[2] = {sub, re_u};
            return th_.term(smtlib::STR_IN_RE, ip);
        }
    }

    Term* cp[2] = {s, sub};
    return th_.term(smtlib::STR_CONTAINS, cp);
}

Term* StringRewriter::rewrite_prefixof(Term* p, Term* s) {
    if (p == s || is_empty_string(p)) return th_.true_term();
    UString up, us;
    if (extract_string_const(p, up) && extract_string_const(s, us)) {
        return us.starts_with(up) ? th_.true_term() : th_.false_term();
    }
    if (is_empty_string(s)) {
        return th_.mk_eq(p, mk_empty_string());
    }
    // str.prefixof(const_c, str.at(x, i)): since len(str.at(x, i)) <= 1,
    // |const_c| >= 2 is always false and |const_c| == 1 is equivalent to (= str.at(x, i) const_c).
    if (extract_string_const(p, up) && !up.empty() &&
        s->is_application() && s->as_app()->function()->is_intern() &&
        s->as_app()->function()->name() == smtlib::STR_AT) {
        if (up.size() >= 2) return th_.false_term();
        return th_.mk_eq(s, p);
    }

    std::vector<Term*> P, S;
    flatten_concat(p, P);
    flatten_concat(s, S);

    size_t pi = 0, si = 0;
    bool stripped = false;
    while (pi < P.size() && si < S.size()) {
        if (P[pi] == S[si]) {
            ++pi;
            ++si;
            stripped = true;
            continue;
        }
        if (extract_string_const(P[pi], up) && extract_string_const(S[si], us)) {
            size_t cp = up.common_prefix_len(us);
            if (cp == 0 || (cp < up.size() && cp < us.size())) {
                return th_.false_term();
            }
            stripped = true;
            if (cp == up.size() && cp == us.size()) {
                ++pi;
                ++si;
            } else if (cp == up.size()) {
                ++pi;
                S[si] = mk_string(us.substr(cp, us.size() - cp));
            } else {
                ++si;
                P[pi] = mk_string(up.substr(cp, up.size() - cp));
            }
            continue;
        }
        break;
    }

    if (pi == P.size()) return th_.true_term();
    if (si == S.size()) {
        std::vector<Term*> prem(P.begin() + static_cast<std::ptrdiff_t>(pi), P.end());
        return th_.mk_eq(mk_concat_norm(prem), mk_empty_string());
    }
    if (extract_string_const(s, us)) {
        std::vector<Term*> prem(P.begin() + static_cast<std::ptrdiff_t>(pi), P.end());
        if (sum_const_component_lens(prem) > us.size()) return th_.false_term();
    }
    if (stripped) {
        std::vector<Term*> prem(P.begin() + static_cast<std::ptrdiff_t>(pi), P.end());
        std::vector<Term*> srem(S.begin() + static_cast<std::ptrdiff_t>(si), S.end());
        Term* args[2] = {mk_concat_norm(prem), mk_concat_norm(srem)};
        return th_.term(smtlib::STR_PREFIXOF, args);
    }
    Term* args[2] = {p, s};
    return th_.term(smtlib::STR_PREFIXOF, args);
}

Term* StringRewriter::rewrite_suffixof(Term* p, Term* s) {
    if (p == s || is_empty_string(p)) return th_.true_term();
    UString up, us;
    if (extract_string_const(p, up) && extract_string_const(s, us)) {
        return us.ends_with(up) ? th_.true_term() : th_.false_term();
    }
    if (is_empty_string(s)) {
        return th_.mk_eq(p, mk_empty_string());
    }
    // str.suffixof(const_c, str.at(x, i)): since len(str.at(x, i)) <= 1,
    // |const_c| >= 2 is always false and |const_c| == 1 is equivalent to (= str.at(x, i) const_c).
    if (extract_string_const(p, up) && !up.empty() &&
        s->is_application() && s->as_app()->function()->is_intern() &&
        s->as_app()->function()->name() == smtlib::STR_AT) {
        if (up.size() >= 2) return th_.false_term();
        return th_.mk_eq(s, p);
    }

    std::vector<Term*> P, S;
    flatten_concat(p, P);
    flatten_concat(s, S);

    size_t pe = P.size(), se = S.size();
    bool stripped = false;
    while (pe > 0 && se > 0) {
        if (P[pe - 1] == S[se - 1]) {
            --pe;
            --se;
            stripped = true;
            continue;
        }
        if (extract_string_const(P[pe - 1], up) && extract_string_const(S[se - 1], us)) {
            size_t cs = up.common_suffix_len(us);
            if (cs == 0 || (cs < up.size() && cs < us.size())) {
                return th_.false_term();
            }
            stripped = true;
            if (cs == up.size() && cs == us.size()) {
                --pe;
                --se;
            } else if (cs == up.size()) {
                --pe;
                S[se - 1] = mk_string(us.prefix(us.size() - cs));
            } else {
                --se;
                P[pe - 1] = mk_string(up.prefix(up.size() - cs));
            }
            continue;
        }
        break;
    }

    if (pe == 0) return th_.true_term();
    if (se == 0) {
        std::vector<Term*> prem(P.begin(), P.begin() + static_cast<std::ptrdiff_t>(pe));
        return th_.mk_eq(mk_concat_norm(prem), mk_empty_string());
    }
    if (extract_string_const(s, us)) {
        std::vector<Term*> prem(P.begin(), P.begin() + static_cast<std::ptrdiff_t>(pe));
        if (sum_const_component_lens(prem) > us.size()) return th_.false_term();
    }
    if (stripped) {
        std::vector<Term*> prem(P.begin(), P.begin() + static_cast<std::ptrdiff_t>(pe));
        std::vector<Term*> srem(S.begin(), S.begin() + static_cast<std::ptrdiff_t>(se));
        Term* args[2] = {mk_concat_norm(prem), mk_concat_norm(srem)};
        return th_.term(smtlib::STR_SUFFIXOF, args);
    }
    Term* args[2] = {p, s};
    return th_.term(smtlib::STR_SUFFIXOF, args);
}

Term* StringRewriter::rewrite_at(Term* s, Term* idx) {
    if (is_empty_string(s)) return mk_empty_string();
    BigInt iv;
    bool has_idx = extract_int_const(idx, iv);
    if (has_idx && iv.is_negative()) return mk_empty_string();

    UString us;
    if (extract_string_const(s, us) && has_idx) {
        if (!iv.fits_u64() || iv.to_u64() >= us.size()) return mk_empty_string();
        return mk_string(UString::from_char(us[static_cast<size_t>(iv.to_u64())]));
    }

    if (has_idx && iv.fits_u64()) {
        // str.at(str.substr(s0, i0, n0), iv) -> str.at(s0, i0 + iv) when i0 >= 0 and (iv < n0 or n0 == len(s0) - i0)
        if (s->is_application() && s->as_app()->function()->is_intern() &&
            s->as_app()->function()->name() == smtlib::STR_SUBSTR &&
            s->as_app()->num_params() == 3) {
            Term* s0 = s->as_app()->param(0);
            Term* i0_t = s->as_app()->param(1);
            Term* n0_t = s->as_app()->param(2);
            BigInt i0, n0;
            if (extract_int_const(i0_t, i0) && !i0.is_negative()) {
                if (extract_int_const(n0_t, n0) && !n0.is_negative()) {
                    if (iv >= n0) return mk_empty_string();
                    Term* args[2] = {s0, mk_int(i0 + iv)};
                    return th_.term(smtlib::STR_AT, args);
                }
                if (n0_t->is_application() && n0_t->as_app()->function()->is_intern() &&
                    n0_t->as_app()->function()->name() == smtlib::MINUS &&
                    n0_t->as_app()->num_params() == 2 &&
                    is_len_of(n0_t->as_app()->param(0), s0)) {
                    BigInt sub_c;
                    if (extract_int_const(n0_t->as_app()->param(1), sub_c) && sub_c == i0) {
                        Term* args[2] = {s0, mk_int(i0 + iv)};
                        return th_.term(smtlib::STR_AT, args);
                    }
                }
            }
        }
        std::vector<Term*> comps;
        flatten_concat(s, comps);
        uint64_t pos = iv.to_u64();
        size_t consumed = 0;
        while (consumed < comps.size()) {
            UString c;
            if (!extract_string_const(comps[consumed], c)) break;
            if (pos < c.size()) {
                return mk_string(UString::from_char(c[static_cast<size_t>(pos)]));
            }
            pos -= c.size();
            ++consumed;
        }
        if (consumed > 0) {
            std::vector<Term*> rem(comps.begin() + static_cast<std::ptrdiff_t>(consumed), comps.end());
            Term* args[2] = {mk_concat_norm(rem), mk_int(BigInt(pos))};
            return th_.term(smtlib::STR_AT, args);
        }
    } else {
        // Symbolic prefix-length matching over flattened concat components of `s`:
        //   str.at(a_0 ++ ... ++ a_{m-1} ++ rest, len(a_0) + ... + len(a_{m-1}) + k) -> str.at(rest, k)
        //   str.at(prefix ++ const_c, len(prefix ++ const_c) - 1) -> const_c.back()
        std::vector<Term*> comps;
        flatten_concat(s, comps);
        if (comps.size() >= 2) {
            BigInt target_c(0);
            std::unordered_map<Term*, int64_t, TermPtrHash, TermPtrEq> target_vars;
            auto parse_len_sum = [&](auto&& self, Term* e, uint32_t d) -> bool {
                if (!e || d > 12) return false;
                BigInt cv;
                if (extract_int_const(e, cv)) {
                    target_c += cv;
                    return true;
                }
                if (!e->is_application() || !e->as_app()->function()->is_intern()) return false;
                std::string_view fn = e->as_app()->function()->name();
                if (fn == smtlib::STR_LEN && e->as_app()->num_params() == 1) {
                    ++target_vars[e->as_app()->param(0)];
                    return true;
                }
                if (fn == smtlib::PLUS && e->as_app()->num_params() >= 2) {
                    for (Term* ch : e->as_app()->parameters()) {
                        if (!self(self, ch, d + 1)) return false;
                    }
                    return true;
                }
                return false;
            };
            if (parse_len_sum(parse_len_sum, idx, 0) && !target_vars.empty()) {
                BigInt cur_c(0);
                std::unordered_map<Term*, int64_t, TermPtrHash, TermPtrEq> cur_vars;
                for (size_t m = 1; m <= comps.size(); ++m) {
                    UString cu;
                    if (extract_string_const(comps[m - 1], cu)) {
                        cur_c += BigInt(static_cast<uint64_t>(cu.size()));
                    } else {
                        ++cur_vars[comps[m - 1]];
                    }
                    if (cur_vars == target_vars && target_c >= cur_c) {
                        if (m >= comps.size()) return mk_empty_string();
                        std::vector<Term*> rest(comps.begin() + static_cast<std::ptrdiff_t>(m), comps.end());
                        Term* args[2] = {mk_concat_norm(rest), mk_int(target_c - cur_c)};
                        return th_.term(smtlib::STR_AT, args);
                    }
                }
                // Check last character of a concat ending in a non-empty constant:
                // `idx == sum(len(comps)) - 1` => `comps.back().back()`!
                UString last_c;
                if (extract_string_const(comps.back(), last_c) && !last_c.empty() &&
                    cur_vars == target_vars && target_c == cur_c - BigInt(1)) {
                    return mk_string(UString::from_char(last_c.back()));
                }
            }
        }
    }

    Term* args[2] = {s, idx};
    return th_.term(smtlib::STR_AT, args);
}

Term* StringRewriter::rewrite_substr(Term* s, Term* idx, Term* len) {
    if (is_empty_string(s)) return mk_empty_string();
    BigInt iv, lv;
    bool has_i = extract_int_const(idx, iv);
    bool has_l = extract_int_const(len, lv);
    if (has_i && iv.is_negative()) return mk_empty_string();
    if (has_l && lv <= BigInt(0)) return mk_empty_string();

    // Exact SMT-LIB 2.6 identity: str.substr(s, idx, 1) === str.at(s, idx) for ALL s, idx.
    if (has_l && lv == BigInt(1)) {
        return rewrite_at(s, idx);
    }

    UString us;
    if (extract_string_const(s, us) && has_i && has_l) {
        if (!iv.fits_u64() || iv.to_u64() >= us.size()) return mk_empty_string();
        size_t start = static_cast<size_t>(iv.to_u64());
        size_t avail = us.size() - start;
        size_t count = (lv.fits_u64() && lv.to_u64() < avail)
                           ? static_cast<size_t>(lv.to_u64())
                           : avail;
        return mk_string(us.substr(start, count));
    }

    // str.substr(s, len(s), n) -> ""
    if (is_len_of(idx, s)) return mk_empty_string();

    // str.substr(s, 0, len(s)) -> s
    if (has_i && iv.is_zero() && is_len_of(len, s)) return s;

    // str.substr(str.at(x, i0), k, n) -> "" for any constant k >= 1 (since len(str.at) <= 1).
    if (has_i && iv >= BigInt(1) &&
        s->is_application() && s->as_app()->function()->is_intern() &&
        s->as_app()->function()->name() == smtlib::STR_AT) {
        return mk_empty_string();
    }

    // Helper: matches `(- (str.len target) k)` or `(+ (str.len target) (- k))` / `(+ (- k) (str.len target))`.
    auto match_len_minus_const = [&](Term* expr, Term* target, BigInt& out_k) -> bool {
        if (!expr || !expr->is_application() || !expr->as_app()->function()->is_intern() ||
            expr->as_app()->num_params() != 2) {
            return false;
        }
        std::string_view fn = expr->as_app()->function()->name();
        Term* p0 = expr->as_app()->param(0);
        Term* p1 = expr->as_app()->param(1);
        if (fn == smtlib::MINUS && is_len_of(p0, target) && extract_int_const(p1, out_k)) {
            return true;
        }
        if (fn == smtlib::PLUS) {
            BigInt cv;
            if (is_len_of(p0, target) && extract_int_const(p1, cv)) {
                out_k = -cv;
                return true;
            }
            if (is_len_of(p1, target) && extract_int_const(p0, cv)) {
                out_k = -cv;
                return true;
            }
        }
        return false;
    };

    // Nested str.substr composition:
    //   1) str.substr(str.substr(s0, i0, n0), i1, n1) with const i0,i1,n0,n1 >= 0
    //      -> "" if i1 >= n0 else str.substr(s0, i0 + i1, min(n1, n0 - i1))
    //   2) str.substr(str.substr(s0, i0, n0), i1, len(inner) - i1) with const i0,i1,n0 >= 0
    //      -> "" if i1 >= n0 else str.substr(s0, i0 + i1, n0 - i1)
    //   3) str.substr(str.substr(s0, i0, len(s0) - i0), i1, len) with const i0, i1 >= 0
    //      -> str.substr(s0, i0 + i1, len)
    if (has_i && !iv.is_negative() && s->is_application() &&
        s->as_app()->function()->is_intern() &&
        s->as_app()->function()->name() == smtlib::STR_SUBSTR &&
        s->as_app()->num_params() == 3) {
        Term* s0 = s->as_app()->param(0);
        Term* i0_t = s->as_app()->param(1);
        Term* n0_t = s->as_app()->param(2);
        BigInt i0, n0, sub_c;
        if (extract_int_const(i0_t, i0) && !i0.is_negative()) {
            if (extract_int_const(n0_t, n0) && !n0.is_negative()) {
                if (iv >= n0) return mk_empty_string();
                if (has_l) {
                    BigInt rem = n0 - iv;
                    BigInt eff = (lv < rem) ? lv : rem;
                    Term* args[3] = {s0, mk_int(i0 + iv), mk_int(eff)};
                    return th_.term(smtlib::STR_SUBSTR, args);
                }
                if (match_len_minus_const(len, s, sub_c) && sub_c == iv) {
                    Term* args[3] = {s0, mk_int(i0 + iv), mk_int(n0 - iv)};
                    return th_.term(smtlib::STR_SUBSTR, args);
                }
            } else if (match_len_minus_const(n0_t, s0, sub_c) && sub_c == i0) {
                Term* args[3] = {s0, mk_int(i0 + iv), len};
                return th_.term(smtlib::STR_SUBSTR, args);
            }
        }
        // Keep symbolic i0 == 0, iv == 0, lv <= n0 shortcut too
        if (iv.is_zero() && has_l && extract_int_const(n0_t, n0) && lv <= n0) {
            Term* args[3] = {s0, i0_t, len};
            return th_.term(smtlib::STR_SUBSTR, args);
        }
    }

    // Signed linear length-expression parser: parses +, -, constant *, and (str.len concat)
    // into `out_c + sum(coeff * len(comp))` (with zero-coefficient entries erased).
    using LenMap = std::unordered_map<Term*, int64_t, TermPtrHash, TermPtrEq>;
    auto parse_signed_len = [&](Term* expr, BigInt& out_c, LenMap& out_vars) -> bool {
        out_c = BigInt(0);
        out_vars.clear();
        auto add_var = [&](Term* t, int64_t delta) {
            if (delta == 0) return;
            auto it = out_vars.find(t);
            if (it == out_vars.end()) {
                out_vars.emplace(t, delta);
            } else {
                it->second += delta;
                if (it->second == 0) out_vars.erase(it);
            }
        };
        auto rec = [&](auto&& self, Term* e, int64_t mult, uint32_t d) -> bool {
            if (!e || d > 16) return false;
            BigInt cv;
            if (extract_int_const(e, cv)) {
                out_c += cv * BigInt(mult);
                return true;
            }
            if (!e->is_application() || !e->as_app()->function()->is_intern()) return false;
            std::string_view fn = e->as_app()->function()->name();
            const uint32_t np = e->as_app()->num_params();
            if (fn == smtlib::STR_LEN && np == 1) {
                std::vector<Term*> ucomps;
                flatten_concat(e->as_app()->param(0), ucomps);
                for (Term* uc : ucomps) {
                    UString cu;
                    if (extract_string_const(uc, cu)) {
                        out_c += BigInt(static_cast<int64_t>(cu.size())) * BigInt(mult);
                    } else {
                        add_var(uc, mult);
                    }
                }
                return true;
            }
            if (fn == smtlib::PLUS && np >= 1) {
                for (Term* ch : e->as_app()->parameters()) {
                    if (!self(self, ch, mult, d + 1)) return false;
                }
                return true;
            }
            if (fn == smtlib::MINUS && np >= 1) {
                if (np == 1) return self(self, e->as_app()->param(0), -mult, d + 1);
                if (!self(self, e->as_app()->param(0), mult, d + 1)) return false;
                for (uint32_t i = 1; i < np; ++i) {
                    if (!self(self, e->as_app()->param(i), -mult, d + 1)) return false;
                }
                return true;
            }
            if (fn == smtlib::MUL && np == 2) {
                BigInt k;
                if (extract_int_const(e->as_app()->param(0), k) && k.fits_i64()) {
                    int64_t kv = k.to_i64();
                    if (kv >= -1000 && kv <= 1000 && mult >= -1000 && mult <= 1000) {
                        return self(self, e->as_app()->param(1), mult * kv, d + 1);
                    }
                }
                if (extract_int_const(e->as_app()->param(1), k) && k.fits_i64()) {
                    int64_t kv = k.to_i64();
                    if (kv >= -1000 && kv <= 1000 && mult >= -1000 && mult <= 1000) {
                        return self(self, e->as_app()->param(0), mult * kv, d + 1);
                    }
                }
            }
            return false;
        };
        return rec(rec, expr, 1, 0);
    };

    // Fold pure-constant arithmetic expressions in idx/len (e.g. `(- 21 0)` -> `21`, `(- 0 0)` -> `0`).
    BigInt idx_lin_c(0), len_lin_c(0);
    LenMap idx_lin_vars, len_lin_vars;
    const bool idx_is_lin = parse_signed_len(idx, idx_lin_c, idx_lin_vars);
    const bool len_is_lin = parse_signed_len(len, len_lin_c, len_lin_vars);
    if (!has_i && idx_is_lin && idx_lin_vars.empty()) {
        iv = idx_lin_c;
        has_i = true;
        idx = mk_int(iv);
        if (iv.is_negative()) return mk_empty_string();
    }
    if (!has_l && len_is_lin && len_lin_vars.empty()) {
        lv = len_lin_c;
        has_l = true;
        len = mk_int(lv);
        if (lv <= BigInt(0)) return mk_empty_string();
        if (lv == BigInt(1)) return rewrite_at(s, idx);
    }

    // Symbolic prefix-length & whole-string matching over flattened concat components of `s`:
    //   - str.substr(s, 0, len(s) + nonneg) -> s
    //   - str.substr(a_0 ++ ... ++ a_{m-1} ++ rest, 0, len(a_0)+...+len(a_{m-1})) -> a_0 ++ ... ++ a_{m-1}
    //   - str.substr(a_0 ++ ... ++ a_{m-1} ++ rest, len(a_0)+...+len(a_{m-1}), n)
    //       -> rewrite_substr(rest, 0, n)
    {
        std::vector<Term*> comps;
        flatten_concat(s, comps);
        if (!comps.empty()) {
            // Check exact match against prefix sums of `comps`.
            auto match_prefix_len_sum = [&](const BigInt& target_c, const LenMap& target_vars,
                                            size_t& out_m) -> bool {
                if (target_c.is_negative() && target_vars.empty()) return false;
                if (target_vars.empty() && target_c.is_zero()) return false;
                BigInt cur_c(0);
                LenMap cur_vars;
                for (size_t m = 1; m <= comps.size(); ++m) {
                    UString cu;
                    if (extract_string_const(comps[m - 1], cu)) {
                        cur_c += BigInt(static_cast<uint64_t>(cu.size()));
                    } else {
                        ++cur_vars[comps[m - 1]];
                    }
                    if (cur_c == target_c && cur_vars == target_vars) {
                        out_m = m;
                        return true;
                    }
                }
                return false;
            };

            size_t m = 0;
            if (has_i && iv.is_zero() && len_is_lin) {
                // Check whole-string identity: len >= len(s) (target_c >= all_c and all coeffs >= all_vars).
                BigInt all_c(0);
                LenMap all_vars;
                for (Term* c_i : comps) {
                    UString cu;
                    if (extract_string_const(c_i, cu)) {
                        all_c += BigInt(static_cast<uint64_t>(cu.size()));
                    } else {
                        ++all_vars[c_i];
                    }
                }
                if (len_lin_c >= all_c) {
                    bool covers_all = true;
                    for (const auto& [vt, cnt] : all_vars) {
                        auto it = len_lin_vars.find(vt);
                        if (it == len_lin_vars.end() || it->second < cnt) {
                            covers_all = false;
                            break;
                        }
                    }
                    if (covers_all) {
                        for (const auto& [vt, cnt] : len_lin_vars) {
                            if (cnt < 0) { covers_all = false; break; }
                        }
                    }
                    if (covers_all) return s;
                }
                if (comps.size() >= 2 && match_prefix_len_sum(len_lin_c, len_lin_vars, m)) {
                    std::vector<Term*> pref(comps.begin(), comps.begin() + static_cast<std::ptrdiff_t>(m));
                    return mk_concat_norm(pref);
                }
            } else if ((!has_i || !iv.is_zero()) && idx_is_lin) {
                if (match_prefix_len_sum(idx_lin_c, idx_lin_vars, m)) {
                    if (m >= comps.size()) return mk_empty_string();
                    std::vector<Term*> rest(comps.begin() + static_cast<std::ptrdiff_t>(m), comps.end());
                    return rewrite_substr(mk_concat_norm(rest), mk_int(0), len);
                }
            }
        }
    }

    // Prefix constant consumption when idx is a non-negative constant
    if (has_i && iv.fits_u64()) {
        std::vector<Term*> comps;
        flatten_concat(s, comps);
        uint64_t pos = iv.to_u64();

        // str.substr(a ++ ..., 0, len(a)) -> a
        if (pos == 0 && !comps.empty() && is_len_of(len, comps[0])) {
            return comps[0];
        }

        size_t consumed = 0;
        while (consumed < comps.size()) {
            UString c;
            if (!extract_string_const(comps[consumed], c)) break;
            if (pos >= c.size()) {
                pos -= c.size();
                ++consumed;
            } else {
                // pos < c.size()
                if (has_l && lv.fits_u64() && pos + lv.to_u64() <= c.size()) {
                    return mk_string(c.substr(static_cast<size_t>(pos), static_cast<size_t>(lv.to_u64())));
                }
                if (pos > 0) {
                    comps[consumed] = mk_string(c.substr(static_cast<size_t>(pos), c.size() - static_cast<size_t>(pos)));
                    pos = 0;
                    std::vector<Term*> rem(comps.begin() + static_cast<std::ptrdiff_t>(consumed), comps.end());
                    return rewrite_substr(mk_concat_norm(rem), mk_int(0), len);
                }
                break;
            }
        }
        if (consumed > 0) {
            std::vector<Term*> rem(comps.begin() + static_cast<std::ptrdiff_t>(consumed), comps.end());
            return rewrite_substr(mk_concat_norm(rem), mk_int(BigInt(pos)), len);
        }
    }

    Term* args[3] = {s, idx, len};
    return th_.term(smtlib::STR_SUBSTR, args);
}

Term* StringRewriter::rewrite_indexof(Term* s, Term* sub, Term* idx) {
    BigInt iv;
    bool has_i = extract_int_const(idx, iv);
    if (has_i && iv.is_negative()) return mk_int(-1);

    // Fast zero-allocation ASCII path for ground str.indexof (byte index == codepoint index).
    if (has_i && is_string_const(s) && is_string_const(sub)) {
        if (!iv.fits_u64()) return mk_int(-1);
        std::string_view s_raw = s->as_const()->raw_string();
        std::string_view sub_raw = sub->as_const()->raw_string();
        auto is_pure_ascii = [](std::string_view sv) noexcept {
            for (unsigned char ch : sv) if (ch >= 0x80) return false;
            return true;
        };
        if (is_pure_ascii(s_raw) && is_pure_ascii(sub_raw)) {
            uint64_t st = iv.to_u64();
            if (st > s_raw.size()) return mk_int(-1);
            if (sub_raw.empty()) return mk_int(BigInt(st));
            size_t pos = find_utf8_kmp(s_raw, sub_raw, static_cast<size_t>(st));
            return (pos != std::string_view::npos) ? mk_int(BigInt(static_cast<uint64_t>(pos))) : mk_int(-1);
        }
    }

    UString us, usub;
    bool s_const = extract_string_const(s, us);
    bool sub_const = extract_string_const(sub, usub);
    if (s_const && sub_const && has_i) {
        if (!iv.fits_u64() || iv.to_u64() > us.size()) return mk_int(-1);
        auto pos = us.find(usub, static_cast<size_t>(iv.to_u64()));
        return pos ? mk_int(BigInt(static_cast<uint64_t>(*pos))) : mk_int(-1);
    }

    if (has_i && iv.is_zero()) {
        if (s == sub || is_empty_string(sub)) return mk_int(0);
    }

    if (is_empty_string(s)) {
        std::vector<Term*> T;
        flatten_concat(sub, T);
        if (has_non_empty_const_component(T)) return mk_int(-1);
    }

    if (has_i && iv.is_zero() && sub_const && !usub.empty()) {
        std::vector<Term*> S;
        flatten_concat(s, S);
        UString c;
        if (!S.empty() && extract_string_const(S.front(), c)) {
            if (auto pos = c.find(usub, 0); pos.has_value()) {
                return mk_int(BigInt(static_cast<uint64_t>(*pos)));
            }
        }
    }

    Term* args[3] = {s, sub, idx};
    return th_.term(smtlib::STR_INDEXOF, args);
}

Term* StringRewriter::rewrite_replace(Term* s, Term* from, Term* to) {
    if (from == to) return s;
    if (is_empty_string(from)) {
        Term* p[2] = {to, s};
        return mk_concat_norm(p);
    }
    if (s == from) return to;

    // Fast zero-allocation raw UTF-8 ground str.replace (UTF-8 is self-synchronizing, so
    // byte-level first occurrence is 100% identical to codepoint-level first occurrence!).
    if (is_string_const(s) && is_string_const(from) && is_string_const(to)) {
        std::string_view s_raw = s->as_const()->raw_string();
        std::string_view from_raw = from->as_const()->raw_string();
        std::string_view to_raw = to->as_const()->raw_string();
        size_t pos = find_utf8_kmp(s_raw, from_raw, 0);
        if (pos == std::string_view::npos) return s;
        std::string out;
        out.reserve(s_raw.size() - from_raw.size() + to_raw.size());
        out.append(s_raw.data(), pos);
        out.append(to_raw.data(), to_raw.size());
        out.append(s_raw.data() + pos + from_raw.size(), s_raw.size() - pos - from_raw.size());
        return th_.string_lit(out);
    }

    UString us, ufrom, uto;
    bool s_const = extract_string_const(s, us);
    bool from_const = extract_string_const(from, ufrom);
    bool to_const = extract_string_const(to, uto);
    if (s_const && from_const && to_const) {
        return mk_string(us.replace_first(ufrom, uto));
    }

    if (is_empty_string(s)) {
        std::vector<Term*> F;
        flatten_concat(from, F);
        if (has_non_empty_const_component(F)) return mk_empty_string();
    }

    std::vector<Term*> S;
    flatten_concat(s, S);
    if (!S.empty() && S.front() == from) {
        S[0] = to;
        return mk_concat_norm(S);
    }
    if (from_const && !ufrom.empty() && !S.empty()) {
        UString c;
        if (extract_string_const(S.front(), c)) {
            if (auto pos = c.find(ufrom, 0); pos.has_value()) {
                std::vector<Term*> res;
                if (*pos > 0) res.push_back(mk_string(c.prefix(*pos)));
                res.push_back(to);
                size_t after = *pos + ufrom.size();
                if (after < c.size()) res.push_back(mk_string(c.substr(after, c.size() - after)));
                for (size_t i = 1; i < S.size(); ++i) res.push_back(S[i]);
                return mk_concat_norm(res);
            }
            // Strip non-overlapping prefix of c outside str.replace
            size_t keep = std::min(c.size(), ufrom.size() - 1);
            while (keep > 0 && !ufrom.starts_with(c.suffix(keep))) --keep;
            if (keep < c.size()) {
                Term* pfx = mk_string(c.prefix(c.size() - keep));
                if (keep == 0) S.erase(S.begin());
                else S[0] = mk_string(c.suffix(keep));
                Term* rargs[3] = {mk_concat_norm(S), from, to};
                Term* rep = th_.term(smtlib::STR_REPLACE, rargs);
                Term* cat[2] = {pfx, rep};
                return mk_concat_norm(cat);
            }
        }
    }

    Term* args[3] = {s, from, to};
    return th_.term(smtlib::STR_REPLACE, args);
}

Term* StringRewriter::rewrite_replace_all(Term* s, Term* from, Term* to) {
    if (from == to || is_empty_string(from)) return s;
    if (is_empty_string(s)) return mk_empty_string();

    UString us, ufrom, uto;
    if (extract_string_const(s, us) &&
        extract_string_const(from, ufrom) &&
        extract_string_const(to, uto)) {
        return mk_string(us.replace_all(ufrom, uto));
    }
    if (s == from && is_string_const(from)) {
        // Non-empty constant from == s
        return to;
    }

    Term* args[3] = {s, from, to};
    return th_.term(smtlib::STR_REPLACE_ALL, args);
}

Term* StringRewriter::rewrite_replace_re(Term* s, Term* r, Term* to) {
    r = rewrite_regex(r);
    if (is_re_none(r)) return s;
    if (r->is_application() && r->as_app()->function()->is_intern() &&
        canonical_op_name(r->as_app()->function()->name()) == smtlib::STR_TO_RE &&
        r->as_app()->num_params() == 1) {
        return rewrite_replace(s, r->as_app()->param(0), to);
    }
    if (auto nul = eval_regex_nullable(r); nul && *nul) {
        Term* p[2] = {to, s};
        return mk_concat_norm(p);
    }
    UString us, uto;
    if (extract_string_const(s, us) && extract_string_const(to, uto)) {
        if (Term* ev = eval_replace_re_ground(us, r, uto)) return ev;
    }
    Term* args[3] = {s, r, to};
    return th_.term(smtlib::STR_REPLACE_RE, args);
}

Term* StringRewriter::rewrite_replace_re_all(Term* s, Term* r, Term* to) {
    r = rewrite_regex(r);
    if (is_re_none(r) || is_re_empty_str(r) || is_empty_string(s)) return s;
    if (is_empty_string(to)) {
        // Under SMT-LIB 2.6 shortest-non-empty-match semantics, if `r` matches every single
        // character (re.allchar, re.all, or re.+ re.allchar), every char is replaced by "" -> ""!
        if (is_re_allchar(r) || is_re_all(r)) return mk_empty_string();
        if (r->is_application() && r->as_app()->function()->is_intern() &&
            r->as_app()->function()->name() == smtlib::RE_PLUS &&
            r->as_app()->num_params() == 1 && is_re_allchar(r->as_app()->param(0))) {
            return mk_empty_string();
        }
    }
    if (r->is_application() && r->as_app()->function()->is_intern() &&
        canonical_op_name(r->as_app()->function()->name()) == smtlib::STR_TO_RE &&
        r->as_app()->num_params() == 1) {
        return rewrite_replace_all(s, r->as_app()->param(0), to);
    }
    UString us, uto;
    if (extract_string_const(s, us) && extract_string_const(to, uto)) {
        if (Term* ev = eval_replace_re_all_ground(us, r, uto)) return ev;
    }
    Term* args[3] = {s, r, to};
    return th_.term(smtlib::STR_REPLACE_RE_ALL, args);
}

Term* StringRewriter::rewrite_str_cmp_pair(bool strict, Term* a, Term* b) {
    if (a == b) return strict ? th_.false_term() : th_.true_term();
    UString ua, ub;
    if (extract_string_const(a, ua) && extract_string_const(b, ub)) {
        bool res = strict ? (ua < ub) : (ua <= ub);
        return res ? th_.true_term() : th_.false_term();
    }
    if (is_empty_string(a)) {
        return strict ? th_.mk_not(th_.mk_eq(b, mk_empty_string())) : th_.true_term();
    }
    if (is_empty_string(b)) {
        return strict ? th_.false_term() : th_.mk_eq(a, mk_empty_string());
    }

    std::vector<Term*> A, B;
    flatten_concat(a, A);
    flatten_concat(b, B);
    size_t ai = 0, bi = 0;
    bool stripped = false;
    while (ai < A.size() && bi < B.size()) {
        if (A[ai] == B[bi]) {
            ++ai;
            ++bi;
            stripped = true;
            continue;
        }
        if (extract_string_const(A[ai], ua) && extract_string_const(B[bi], ub)) {
            size_t cp = ua.common_prefix_len(ub);
            if (cp < ua.size() && cp < ub.size()) {
                return (ua[cp] < ub[cp]) ? th_.true_term() : th_.false_term();
            }
            if (cp > 0) {
                stripped = true;
                if (cp == ua.size()) ++ai;
                else A[ai] = mk_string(ua.substr(cp, ua.size() - cp));
                if (cp == ub.size()) ++bi;
                else B[bi] = mk_string(ub.substr(cp, ub.size() - cp));
                continue;
            }
        }
        break;
    }
    if (stripped) {
        std::vector<Term*> An(A.begin() + static_cast<std::ptrdiff_t>(ai), A.end());
        std::vector<Term*> Bn(B.begin() + static_cast<std::ptrdiff_t>(bi), B.end());
        return rewrite_str_cmp_pair(strict, mk_concat_norm(An), mk_concat_norm(Bn));
    }
    Term* args[2] = {a, b};
    return th_.term(strict ? smtlib::STR_LT : smtlib::STR_LEQ, args);
}

Term* StringRewriter::rewrite_str_lt(ApplicationTerm* app) {
    const auto params = app->parameters();
    if (params.size() == 2) return rewrite_str_cmp_pair(true, params[0], params[1]);
    std::vector<Term*> conj;
    conj.reserve(params.size() - 1);
    for (size_t i = 0; i + 1 < params.size(); ++i) {
        conj.push_back(rewrite_str_cmp_pair(true, params[i], params[i + 1]));
    }
    return th_.mk_and(conj);
}

Term* StringRewriter::rewrite_str_leq(ApplicationTerm* app) {
    const auto params = app->parameters();
    if (params.size() == 2) return rewrite_str_cmp_pair(false, params[0], params[1]);
    std::vector<Term*> conj;
    conj.reserve(params.size() - 1);
    for (size_t i = 0; i + 1 < params.size(); ++i) {
        conj.push_back(rewrite_str_cmp_pair(false, params[i], params[i + 1]));
    }
    return th_.mk_and(conj);
}

Term* StringRewriter::rewrite_is_digit(Term* s) {
    UString u;
    if (extract_string_const(s, u)) {
        return (u.size() == 1 && is_ascii_digit(u[0])) ? th_.true_term() : th_.false_term();
    }
    std::vector<Term*> comps;
    flatten_concat(s, comps);
    if (sum_const_component_lens(comps) >= 2) return th_.false_term();
    for (Term* c : comps) {
        if (extract_string_const(c, u)) {
            for (uint32_t cp : u) {
                if (!is_ascii_digit(cp)) return th_.false_term();
            }
        }
    }
    Term* p[1] = {s};
    return th_.term(smtlib::STR_IS_DIGIT, p);
}

Term* StringRewriter::rewrite_to_code(Term* s) {
    UString u;
    if (extract_string_const(s, u)) {
        return (u.size() == 1) ? mk_int(BigInt(static_cast<uint64_t>(u[0]))) : mk_int(-1);
    }
    std::vector<Term*> comps;
    flatten_concat(s, comps);
    if (sum_const_component_lens(comps) >= 2) return mk_int(-1);
    Term* p[1] = {s};
    return th_.term(smtlib::STR_TO_CODE, p);
}

Term* StringRewriter::rewrite_from_code(Term* n) {
    BigInt v;
    if (extract_int_const(n, v)) {
        if (v.is_negative() || !v.fits_u64() || v.to_u64() > kMaxCodePoint) {
            return mk_empty_string();
        }
        return mk_string(UString::from_char(static_cast<uint32_t>(v.to_u64())));
    }
    Term* p[1] = {n};
    return th_.term(smtlib::STR_FROM_CODE, p);
}

Term* StringRewriter::rewrite_to_int(Term* s) {
    UString u;
    if (extract_string_const(s, u)) {
        if (u.empty()) return mk_int(-1);
        std::string digits;
        digits.reserve(u.size());
        for (uint32_t cp : u) {
            if (!is_ascii_digit(cp)) return mk_int(-1);
            digits.push_back(static_cast<char>(cp));
        }
        return mk_int(BigInt(digits, 10));
    }
    std::vector<Term*> comps;
    flatten_concat(s, comps);
    for (Term* c : comps) {
        if (extract_string_const(c, u)) {
            for (uint32_t cp : u) {
                if (!is_ascii_digit(cp)) return mk_int(-1);
            }
        }
    }
    Term* p[1] = {s};
    return th_.term(smtlib::STR_TO_INT, p);
}

Term* StringRewriter::rewrite_from_int(Term* n) {
    BigInt v;
    if (extract_int_const(n, v)) {
        if (v.is_negative()) return mk_empty_string();
        return mk_string(UString::from_ascii(v.to_string(10)));
    }
    Term* p[1] = {n};
    return th_.term(smtlib::STR_FROM_INT, p);
}

Term* StringRewriter::rewrite_in_re(Term* s, Term* r) {
    r = rewrite_regex(r);
    if (is_re_none(r)) return th_.false_term();
    if (is_re_all(r)) return th_.true_term();
    if (is_re_allchar(r)) {
        Term* lp[1] = {s};
        return th_.mk_eq(th_.term(smtlib::STR_LEN, lp), mk_int(1));
    }
    if (r->is_application() && r->as_app()->function()->is_intern()) {
        auto* rapp = r->as_app();
        std::string_view rop = canonical_op_name(rapp->function()->name());
        if (rop == smtlib::STR_TO_RE && rapp->num_params() == 1) {
            return rewrite_str_eq(s, rapp->param(0));
        }
    }
    UString us;
    if (extract_string_const(s, us)) {
        if (us.empty()) {
            if (auto nul = eval_regex_nullable(r); nul.has_value()) {
                return *nul ? th_.true_term() : th_.false_term();
            }
        }
        if (auto m = eval_in_re_ground(us, r); m.has_value()) {
            return *m ? th_.true_term() : th_.false_term();
        }
    }
    Term* args[2] = {s, r};
    return th_.term(smtlib::STR_IN_RE, args);
}

// ============================================================================
// Regex ACI normalization
// ============================================================================

Term* StringRewriter::rewrite_regex(Term* r) {
    if (!r || !r->is_application()) return r;
    auto* app = r->as_app();
    if (!app->function()->is_intern()) return r;

    std::string_view raw_op = app->function()->name();
    std::string_view op = canonical_op_name(raw_op);
    if (op == smtlib::RE_NONE) return mk_re_none();
    if (op == smtlib::RE_ALL) return mk_re_all();
    if (op == smtlib::RE_ALLCHAR) return mk_re_allchar();

    const auto params = app->parameters();

    if (op == smtlib::STR_TO_RE && params.size() == 1) {
        if (raw_op != op) return mk_re_to_re(params[0]);
        return r;
    }
    if (op == smtlib::RE_RANGE && params.size() == 2) {
        UString a, b;
        if (extract_string_const(params[0], a) && extract_string_const(params[1], b)) {
            if (a.size() != 1 || b.size() != 1 || a[0] > b[0]) return mk_re_none();
            if (a[0] == b[0]) return mk_re_to_re(params[0]);
            if (a[0] == 0u && b[0] == kMaxCodePoint) return mk_re_allchar();
        }
        return r;
    }
    if (op == smtlib::RE_STAR && params.size() == 1) {
        return mk_re_star_norm(params[0]);
    }
    if (op == smtlib::RE_PLUS && params.size() == 1) {
        Term* x = params[0];
        if (is_re_none(x)) return mk_re_none();
        if (is_re_all(x)) return mk_re_all();
        if (is_re_empty_str(x)) return mk_re_empty_str();
        return mk_re_concat_norm({x, mk_re_star_norm(x)});
    }
    if (op == smtlib::RE_OPT && params.size() == 1) {
        return mk_re_union_norm({mk_re_empty_str(), params[0]});
    }
    if (op == smtlib::RE_COMP && params.size() == 1) {
        return mk_re_comp_norm(params[0]);
    }
    if (op == smtlib::RE_CONCAT && params.size() >= 2) {
        return mk_re_concat_norm(std::vector<Term*>(params.begin(), params.end()));
    }
    if (op == smtlib::RE_UNION && params.size() >= 2) {
        return mk_re_union_norm(std::vector<Term*>(params.begin(), params.end()));
    }
    if (op == smtlib::RE_INTER && params.size() >= 2) {
        return mk_re_inter_norm(std::vector<Term*>(params.begin(), params.end()));
    }
    if (op == smtlib::RE_DIFF && params.size() >= 2) {
        // Left-associative: re.diff(a, b, c) == re.inter(a, re.comp(b), re.comp(c))
        std::vector<Term*> parts;
        parts.reserve(params.size());
        parts.push_back(params[0]);
        for (size_t i = 1; i < params.size(); ++i) {
            parts.push_back(mk_re_comp_norm(params[i]));
        }
        return mk_re_inter_norm(std::move(parts));
    }
    if (op == smtlib::RE_POWER && params.size() == 1 && app->function()->indices().size() == 1) {
        uint32_t n = parse_u32_fast(app->function()->indices()[0]);
        return mk_re_power_norm(params[0], n);
    }
    if (op == smtlib::RE_LOOP && params.size() == 1 && app->function()->indices().size() == 2) {
        uint32_t lo = parse_u32_fast(app->function()->indices()[0]);
        uint32_t hi = parse_u32_fast(app->function()->indices()[1]);
        return mk_re_loop_norm(params[0], lo, hi);
    }
    return r;
}

Term* StringRewriter::mk_re_comp_norm(Term* r) {
    if (is_re_none(r)) return mk_re_all();
    if (is_re_all(r)) return mk_re_none();
    if (r->is_application() && r->as_app()->function()->is_intern() &&
        r->as_app()->function()->name() == smtlib::RE_COMP &&
        r->as_app()->num_params() == 1) {
        return r->as_app()->param(0);
    }
    Term* p[1] = {r};
    return th_.term(smtlib::RE_COMP, p);
}

Term* StringRewriter::mk_re_star_norm(Term* r) {
    if (is_re_none(r) || is_re_empty_str(r)) return mk_re_empty_str();
    if (is_re_all(r) || is_re_allchar(r)) return mk_re_all();
    if (r->is_application() && r->as_app()->function()->is_intern()) {
        auto* inner = r->as_app();
        std::string_view iname = inner->function()->name();
        if (iname == smtlib::RE_STAR && inner->num_params() == 1) return r;
        if ((iname == smtlib::RE_PLUS || iname == smtlib::RE_OPT) && inner->num_params() == 1) {
            return mk_re_star_norm(inner->param(0));
        }
    }
    Term* p[1] = {r};
    return th_.term(smtlib::RE_STAR, p);
}

Term* StringRewriter::mk_re_concat_norm(std::vector<Term*> parts) {
    std::vector<Term*> flat;
    flat.reserve(parts.size());
    std::function<void(Term*)> collect = [&](Term* x) {
        if (x->is_application() && x->as_app()->function()->is_intern() &&
            x->as_app()->function()->name() == smtlib::RE_CONCAT) {
            for (Term* sub : x->as_app()->parameters()) collect(sub);
        } else {
            flat.push_back(x);
        }
    };
    for (Term* p : parts) collect(p);

    std::vector<Term*> out;
    out.reserve(flat.size());
    for (Term* x : flat) {
        if (is_re_none(x)) return mk_re_none();
        if (is_re_empty_str(x)) continue;

        if (!out.empty()) {
            // Merge adjacent re.all
            if (is_re_all(out.back()) && is_re_all(x)) continue;
            // Commute re.all ++ re.allchar -> re.allchar ++ re.all so alternating
            // (.* . .* . .*) chains collapse to (. . .*).
            if (is_re_all(out.back()) && is_re_allchar(x)) {
                out.back() = x;
                out.push_back(mk_re_all());
                continue;
            }
            // Merge adjacent identical re.*(R)
            if (out.back() == x && x->is_application() && x->as_app()->function()->is_intern() &&
                x->as_app()->function()->name() == smtlib::RE_STAR) {
                continue;
            }
            // Merge adjacent str.to_re(a), str.to_re(b) -> str.to_re(a ++ b)
            auto is_to_re = [](Term* t) -> Term* {
                if (t->is_application() && t->as_app()->function()->is_intern() &&
                    canonical_op_name(t->as_app()->function()->name()) == smtlib::STR_TO_RE &&
                    t->as_app()->num_params() == 1) {
                    return t->as_app()->param(0);
                }
                return nullptr;
            };
            if (Term* s1 = is_to_re(out.back())) {
                if (Term* s2 = is_to_re(x)) {
                    Term* cat[2] = {s1, s2};
                    out.back() = mk_re_to_re(mk_concat_norm(cat));
                    continue;
                }
            }
        }
        out.push_back(x);
    }

    if (out.empty()) return mk_re_empty_str();
    if (out.size() == 1) return out[0];
    return th_.term(smtlib::RE_CONCAT, out);
}

Term* StringRewriter::mk_re_union_norm(std::vector<Term*> parts) {
    std::vector<Term*> flat;
    flat.reserve(parts.size());
    std::function<void(Term*)> collect = [&](Term* x) {
        if (x->is_application() && x->as_app()->function()->is_intern() &&
            x->as_app()->function()->name() == smtlib::RE_UNION) {
            for (Term* sub : x->as_app()->parameters()) collect(sub);
        } else {
            flat.push_back(x);
        }
    };
    for (Term* p : parts) collect(p);

    std::vector<Term*> out;
    out.reserve(flat.size());
    for (Term* x : flat) {
        if (is_re_all(x)) return mk_re_all();
        if (is_re_none(x)) continue;
        out.push_back(x);
    }
    if (out.empty()) return mk_re_none();

    std::sort(out.begin(), out.end(), [](const Term* a, const Term* b) {
        return a->id() < b->id();
    });
    out.erase(std::unique(out.begin(), out.end()), out.end());

    // Complementary pair check: R U comp(R) == re.all
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> present(out.begin(), out.end());
    for (Term* x : out) {
        if (x->is_application() && x->as_app()->function()->is_intern() &&
            x->as_app()->function()->name() == smtlib::RE_COMP &&
            x->as_app()->num_params() == 1) {
            if (present.count(x->as_app()->param(0))) return mk_re_all();
        }
    }

    if (out.size() == 1) return out[0];
    return th_.term(smtlib::RE_UNION, out);
}

Term* StringRewriter::mk_re_inter_norm(std::vector<Term*> parts) {
    std::vector<Term*> flat;
    flat.reserve(parts.size());
    std::function<void(Term*)> collect = [&](Term* x) {
        if (x->is_application() && x->as_app()->function()->is_intern() &&
            x->as_app()->function()->name() == smtlib::RE_INTER) {
            for (Term* sub : x->as_app()->parameters()) collect(sub);
        } else {
            flat.push_back(x);
        }
    };
    for (Term* p : parts) collect(p);

    std::vector<Term*> out;
    out.reserve(flat.size());
    for (Term* x : flat) {
        if (is_re_none(x)) return mk_re_none();
        if (is_re_all(x)) continue;
        out.push_back(x);
    }
    if (out.empty()) return mk_re_all();

    std::sort(out.begin(), out.end(), [](const Term* a, const Term* b) {
        return a->id() < b->id();
    });
    out.erase(std::unique(out.begin(), out.end()), out.end());

    // Complementary pair check: R & comp(R) == re.none
    // Distinct singleton constant check: to_re("a") & to_re("b") == re.none
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> present(out.begin(), out.end());
    Term* seen_const_to_re = nullptr;
    for (Term* x : out) {
        if (x->is_application() && x->as_app()->function()->is_intern()) {
            auto* xapp = x->as_app();
            std::string_view xop = canonical_op_name(xapp->function()->name());
            if (xop == smtlib::RE_COMP && xapp->num_params() == 1) {
                if (present.count(xapp->param(0))) return mk_re_none();
            } else if (xop == smtlib::STR_TO_RE && xapp->num_params() == 1 &&
                       is_string_const(xapp->param(0))) {
                if (seen_const_to_re && seen_const_to_re != xapp->param(0)) {
                    return mk_re_none();
                }
                seen_const_to_re = xapp->param(0);
            }
        }
    }

    if (out.size() == 1) return out[0];
    return th_.term(smtlib::RE_INTER, out);
}

Term* StringRewriter::mk_re_power_norm(Term* r, uint32_t n) {
    if (n == 0) return mk_re_empty_str();
    if (n == 1) return r;
    if (is_re_none(r)) return mk_re_none();
    if (is_re_empty_str(r)) return mk_re_empty_str();
    if (is_re_all(r)) return mk_re_all();

    // Fold constant string repetition up to 1024 code points
    if (r->is_application() && r->as_app()->function()->is_intern() &&
        canonical_op_name(r->as_app()->function()->name()) == smtlib::STR_TO_RE &&
        r->as_app()->num_params() == 1) {
        UString u;
        if (extract_string_const(r->as_app()->param(0), u) &&
            u.size() > 0 && static_cast<uint64_t>(u.size()) * n <= 1024u) {
            UString rep;
            rep.reserve(u.size() * n);
            for (uint32_t i = 0; i < n; ++i) rep.append(u);
            return mk_re_to_re(mk_string(rep));
        }
    }

    // Expand small constant powers
    constexpr uint32_t kMaxExpandPow = 16;
    if (n <= kMaxExpandPow) {
        std::vector<Term*> parts(n, r);
        return mk_re_concat_norm(std::move(parts));
    }

    std::string ns = std::to_string(n);
    std::string_view idx[1] = {ns};
    Term* p[1] = {r};
    return th_.term(smtlib::RE_POWER, idx, nullptr, p);
}

Term* StringRewriter::mk_re_loop_norm(Term* r, uint32_t lo, uint32_t hi) {
    if (lo > hi) return mk_re_none();
    if (lo == hi) return mk_re_power_norm(r, lo);
    if (is_re_none(r)) return (lo == 0) ? mk_re_empty_str() : mk_re_none();
    if (is_re_empty_str(r)) return mk_re_empty_str();
    if (is_re_all(r)) return mk_re_all();

    // Expand small loops as r^lo ++ (opt(r))^(hi - lo) — O(hi) AST size
    constexpr uint32_t kMaxExpandLoop = 16;
    if (hi <= kMaxExpandLoop) {
        std::vector<Term*> parts;
        parts.reserve(hi);
        for (uint32_t i = 0; i < lo; ++i) parts.push_back(r);
        Term* opt_r = mk_re_union_norm({mk_re_empty_str(), r});
        for (uint32_t i = lo; i < hi; ++i) parts.push_back(opt_r);
        return mk_re_concat_norm(std::move(parts));
    }

    std::string s_lo = std::to_string(lo);
    std::string s_hi = std::to_string(hi);
    std::string_view idx[2] = {s_lo, s_hi};
    Term* p[1] = {r};
    return th_.term(smtlib::RE_LOOP, idx, nullptr, p);
}

} // namespace helix::strings
