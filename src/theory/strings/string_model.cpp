#include "theory/strings/string_model.hpp"

#include "logic/smtlib_constants.hpp"

#include <algorithm>

namespace helix::strings {

StringModelBuilder::StringModelBuilder(StringState& state, CoreSolver& core)
    : state_(state), core_(core) {}

StringModelBuilder::TargetLength StringModelBuilder::get_target_length(
    CCTerm* rep,
    const std::unordered_map<CCTerm*, Term*>& class_vals) const {
    if (!rep) return {};
    rep = rep->rep();

    auto check_val = [](const BigInt& v, TargetLength& out) -> bool {
        if (v.is_negative()) return false;
        if (v > BigInt(static_cast<uint64_t>(kMaxMaterializedLen))) {
            out = {true, true, 0};
            return true;
        }
        out = {true, false, static_cast<size_t>(v.to_u64())};
        return true;
    };
    auto check_len_cc = [&](CCTerm* lt, TargetLength& out) -> bool {
        if (!lt) return false;
        if (auto it = class_vals.find(lt->rep()); it != class_vals.end() &&
            it->second && it->second->is_constant() && it->second->sort()->real_sort()->is_int_sort()) {
            if (check_val(it->second->as_const()->rational().numerator(), out)) return true;
        }
        BigInt v;
        if (state_.get_int_model_value(lt->flat_term(), v)) {
            if (check_val(v, out)) return true;
        }
        return false;
    };

    TargetLength res;
    // 1. Check EqcInfo length_term in class_vals / LinAr first (exact match with ModelBuilder Int model).
    const EqcInfo* info = state_.get_eqc_info(rep);
    if (info && info->length_term && check_len_cc(info->length_term, res)) {
        return res;
    }

    // 2. Scan registered str.len(m) terms in case rebuild_eqc_info wasn't run since last merge.
    for (CCAppTerm* lt : state_.len_terms()) {
        if (lt->num_args() == 1 && lt->arg(0)->rep() == rep && check_len_cc(lt, res)) {
            return res;
        }
    }

    // 3. Scan CC parents of rep for any str.len(m) not in state_.len_terms().
    for (CCAppTerm* p : rep->parents) {
        if (p && p->num_args() == 1 && !p->func()->is_uninterpreted() &&
            p->func()->name() == smtlib::STR_LEN && check_len_cc(p, res)) {
            return res;
        }
    }

    // 4. Fallback to StringState::get_len_model_value.
    BigInt lval;
    if (state_.get_len_model_value(rep, lval) && check_val(lval, res)) {
        return res;
    }
    return {};
}

std::optional<int64_t> StringModelBuilder::get_target_code(
    CCTerm* rep,
    const std::unordered_map<CCTerm*, Term*>& class_vals) const {
    if (!rep) return std::nullopt;
    rep = rep->rep();

    auto extract_int = [&](CCTerm* ct) -> std::optional<int64_t> {
        if (!ct) return std::nullopt;
        if (auto it = class_vals.find(ct->rep()); it != class_vals.end() &&
            it->second && it->second->is_constant() && it->second->sort()->real_sort()->is_int_sort()) {
            BigInt v = it->second->as_const()->rational().numerator();
            if (v >= BigInt(-1) && v <= BigInt(static_cast<int64_t>(kMaxCodePoint))) {
                return v.to_i64();
            }
        }
        BigInt v;
        if (state_.get_int_model_value(ct->flat_term(), v) &&
            v >= BigInt(-1) && v <= BigInt(static_cast<int64_t>(kMaxCodePoint))) {
            return v.to_i64();
        }
        return std::nullopt;
    };

    if (const EqcInfo* info = state_.get_eqc_info(rep); info && info->code_term) {
        if (auto v = extract_int(info->code_term)) return v;
    }
    for (CCAppTerm* ct : state_.code_terms()) {
        if (ct->num_args() == 1 && ct->arg(0)->rep() == rep) {
            if (auto v = extract_int(ct)) return v;
        }
    }
    return std::nullopt;
}

UString StringModelBuilder::synthesize_string(
    std::optional<size_t> exact_len,
    const std::unordered_set<UString, UStringHash>& forbidden,
    const std::unordered_set<UString, UStringHash>& soft_avoid,
    bool avoid_len_one) {
    auto make_len_k = [](size_t len, uint64_t idx) -> UString {
        if (len == 0) return UString{};
        std::vector<uint32_t> cps(len, static_cast<uint32_t>('a'));
        // Encode idx in base 26 over 'a'..'z' first, then full printable ASCII, then full Unicode.
        if (idx < 26ULL * 26ULL * 26ULL * 26ULL) {
            uint64_t rem = idx;
            for (size_t pos = len; pos-- > 0 && rem > 0;) {
                cps[pos] = static_cast<uint32_t>('a' + (rem % 26ULL));
                rem /= 26ULL;
            }
            if (rem == 0) return UString(std::move(cps));
        }
        uint64_t rem = idx;
        for (size_t pos = len; pos-- > 0 && rem > 0;) {
            cps[pos] = static_cast<uint32_t>(rem % kAlphabetSize);
            rem /= kAlphabetSize;
        }
        return UString(std::move(cps));
    };

    auto try_for_len = [&](size_t len, bool respect_soft) -> std::optional<UString> {
        if (len == 0) {
            UString emp;
            if (forbidden.count(emp)) return std::nullopt;
            if (respect_soft && soft_avoid.count(emp)) return std::nullopt;
            return emp;
        }
        const uint64_t max_tries = (len == 1)
            ? static_cast<uint64_t>(kAlphabetSize)
            : std::min<uint64_t>(forbidden.size() + soft_avoid.size() + 64ULL, 100000ULL);
        for (uint64_t i = 0; i < max_tries; ++i) {
            UString cand = make_len_k(len, i);
            if (forbidden.count(cand)) continue;
            if (respect_soft && soft_avoid.count(cand)) continue;
            return cand;
        }
        return std::nullopt;
    };

    if (exact_len.has_value()) {
        const size_t L = *exact_len;
        if (auto u = try_for_len(L, true)) return *u;
        if (auto u = try_for_len(L, false)) return *u;
        return make_len_k(L, 0);
    }

    // Unconstrained length: pick shortest string avoiding soft_avoid + forbidden, then forbidden only.
    for (int pass = 0; pass < 2; ++pass) {
        const bool respect_soft = (pass == 0);
        for (size_t L = 0; L <= 8; ++L) {
            if (avoid_len_one && L == 1) continue;
            if (auto u = try_for_len(L, respect_soft)) return *u;
        }
    }
    return UString{};
}

Term* StringModelBuilder::resolve_rep(CCTerm* rep,
                                      std::unordered_map<CCTerm*, Term*>& class_vals,
                                      std::unordered_set<CCTerm*>& visiting,
                                      std::unordered_set<UString, UStringHash>& used_strings) {
    if (!rep) return state_.mk_empty_string();
    rep = rep->rep();
    if (auto it = class_vals.find(rep); it != class_vals.end()) return it->second;

    // 1. Explicit or inferred constant in this EQC.
    if (Term* c = state_.get_const_eqc(rep)) {
        class_vals[rep] = c;
        used_strings.insert(from_utf8(c->as_const()->raw_string()));
        return c;
    }
    for (CCTerm* m : rep->members) {
        if (StringState::is_string_const(m->flat_term())) {
            Term* c = m->flat_term();
            class_vals[rep] = c;
            used_strings.insert(from_utf8(c->as_const()->raw_string()));
            return c;
        }
    }

    if (!visiting.insert(rep).second) {
        return state_.mk_empty_string();
    }

    // Check target length up front so huge-length EQCs (> kMaxMaterializedLen) are tracked
    // cleanly without attempting to allocate gigabytes of concrete string data.
    TargetLength tl = get_target_length(rep, class_vals);
    if (tl.unmaterializable) {
        unmaterialized_reps_.insert(rep);
        Term* val = state_.mk_empty_string();
        class_vals[rep] = val;
        visiting.erase(rep);
        return val;
    }

    // 2. Composite EQC with a non-trivial NormalForm: concatenate resolved component values.
    const NormalForm* nf = state_.get_normal_form(rep);
    if (nf) {
        bool is_self_leaf = (nf->components.size() == 1 &&
                             !StringState::is_string_const(nf->components[0]) &&
                             state_.are_equal(nf->components[0], rep->flat_term()));
        if (!is_self_leaf) {
            std::string utf8;
            size_t total_cps = 0;
            bool unmat = false;
            for (Term* comp : nf->components) {
                if (StringState::is_string_const(comp)) {
                    std::string_view sv = comp->as_const()->raw_string();
                    size_t clen = StringState::utf8_codepoint_len(sv);
                    if (total_cps + clen > kMaxMaterializedLen) {
                        unmat = true;
                    } else if (!unmat) {
                        total_cps += clen;
                        utf8.append(sv);
                    }
                } else if (CCTerm* cc = state_.cc().get_cc_term(comp)) {
                    Term* cv = resolve_rep(cc->rep(), class_vals, visiting, used_strings);
                    if (unmaterialized_reps_.count(cc->rep())) {
                        unmat = true;
                    } else if (!unmat && StringState::is_string_const(cv)) {
                        std::string_view sv = cv->as_const()->raw_string();
                        size_t clen = StringState::utf8_codepoint_len(sv);
                        if (total_cps + clen > kMaxMaterializedLen) {
                            unmat = true;
                        } else {
                            total_cps += clen;
                            utf8.append(sv);
                        }
                    }
                }
            }
            if (unmat) {
                unmaterialized_reps_.insert(rep);
                Term* val = state_.mk_empty_string();
                class_vals[rep] = val;
                visiting.erase(rep);
                return val;
            }
            Term* val = state_.mk_string_const_utf8(utf8);
            class_vals[rep] = val;
            used_strings.insert(from_utf8(utf8));
            visiting.erase(rep);
            return val;
        }
    }

    // 2b. Fallback if NormalForm wasn't computed (e.g. concat term directly in EQC).
    for (CCTerm* m : rep->members) {
        if (m->is_app() && !m->as_app()->func()->is_uninterpreted() &&
            m->as_app()->func()->name() == smtlib::STR_CONCAT) {
            CCAppTerm* app = m->as_app();
            bool self_ref = false;
            for (CCTerm* a : app->args()) {
                if (a->rep() == rep || visiting.count(a->rep())) { self_ref = true; break; }
            }
            if (!self_ref) {
                std::string utf8;
                size_t total_cps = 0;
                bool unmat = false;
                for (CCTerm* a : app->args()) {
                    Term* av = resolve_rep(a->rep(), class_vals, visiting, used_strings);
                    if (unmaterialized_reps_.count(a->rep())) {
                        unmat = true;
                    } else if (!unmat && StringState::is_string_const(av)) {
                        std::string_view sv = av->as_const()->raw_string();
                        size_t clen = StringState::utf8_codepoint_len(sv);
                        if (total_cps + clen > kMaxMaterializedLen) {
                            unmat = true;
                        } else {
                            total_cps += clen;
                            utf8.append(sv);
                        }
                    }
                }
                if (unmat) {
                    unmaterialized_reps_.insert(rep);
                    Term* val = state_.mk_empty_string();
                    class_vals[rep] = val;
                    visiting.erase(rep);
                    return val;
                }
                Term* val = state_.mk_string_const_utf8(utf8);
                class_vals[rep] = val;
                used_strings.insert(from_utf8(utf8));
                visiting.erase(rep);
                return val;
            }
        }
    }

    // 3. Leaf EQC: gather exact length, str.to_code value, forbidden disequal values, and regex memberships.
    std::optional<size_t> exact_len = tl.has_value ? std::optional<size_t>(tl.len) : std::nullopt;
    auto target_code = get_target_code(rep, class_vals);

    if (target_code.has_value() && *target_code >= 0 &&
        (!exact_len.has_value() || *exact_len == 1)) {
        UString u = UString::from_char(static_cast<uint32_t>(*target_code));
        Term* val = state_.mk_string_const_utf8(u.to_utf8());
        class_vals[rep] = val;
        used_strings.insert(std::move(u));
        visiting.erase(rep);
        return val;
    }

    std::unordered_set<UString, UStringHash> forbidden;
    for (const auto& d : state_.cc().diseq_stack()) {
        if (!d.a || !d.b || !d.a->sort()->real_sort()->is_string_sort()) continue;
        CCTerm* ra = d.a->rep();
        CCTerm* rb = d.b->rep();
        if (ra == rep && rb != rep) {
            if (auto it = class_vals.find(rb); it != class_vals.end() && StringState::is_string_const(it->second)) {
                forbidden.insert(from_utf8(it->second->as_const()->raw_string()));
            }
        } else if (rb == rep && ra != rep) {
            if (auto it = class_vals.find(ra); it != class_vals.end() && StringState::is_string_const(it->second)) {
                forbidden.insert(from_utf8(it->second->as_const()->raw_string()));
            }
        }
    }

    // Check active regex memberships via SymbolicDerive::find_witness callback when available.
    // Prefer a witness distinct from already-used strings (helps UF+Strings disambiguation),
    // falling back to avoiding only hard disequality `forbidden` values.
    const EqcInfo* info = state_.get_eqc_info(rep);
    if (regex_witness_fn_ && info && !info->memberships.empty()) {
        std::optional<UString> w;
        if (!used_strings.empty()) {
            std::unordered_set<UString, UStringHash> soft_forb = forbidden;
            soft_forb.insert(used_strings.begin(), used_strings.end());
            w = regex_witness_fn_(info->memberships, exact_len, soft_forb);
        }
        if (!w.has_value()) {
            w = regex_witness_fn_(info->memberships, exact_len, forbidden);
        }
        if (w.has_value()) {
            Term* val = state_.mk_string_const_utf8(w->to_utf8());
            class_vals[rep] = val;
            used_strings.insert(std::move(*w));
            visiting.erase(rep);
            return val;
        }
    }

    bool avoid_len_one = target_code.has_value() && *target_code == -1;
    UString chosen = synthesize_string(exact_len, forbidden, used_strings, avoid_len_one);
    Term* val = state_.mk_string_const_utf8(chosen.to_utf8());
    class_vals[rep] = val;
    used_strings.insert(std::move(chosen));
    visiting.erase(rep);
    return val;
}

void StringModelBuilder::build_model(std::unordered_map<CCTerm*, Term*>& class_vals) {
    unmaterialized_reps_.clear();

    // Ensure EQC info is populated if StringTheory had terms registered.
    if (state_.string_eqcs().empty() && !state_.string_terms().empty()) {
        state_.rebuild_eqc_info();
    }

    std::unordered_set<UString, UStringHash> used_strings;

    // 1. Seed all constant EQCs first so leaf synthesis knows all forbidden constant values!
    for (CCTerm* rep : state_.cc().representatives()) {
        if (!rep->sort()->real_sort()->is_string_sort()) continue;
        if (Term* c = state_.get_const_eqc(rep)) {
            class_vals[rep] = c;
            used_strings.insert(from_utf8(c->as_const()->raw_string()));
            continue;
        }
        for (CCTerm* m : rep->members) {
            if (StringState::is_string_const(m->flat_term())) {
                class_vals[rep] = m->flat_term();
                used_strings.insert(from_utf8(m->flat_term()->as_const()->raw_string()));
                break;
            }
        }
    }

    // 1b. Seed leaf EQCs pinned by str.to_code (e.g. from symbolic re.range) before
    //     synthesizing free/regex-only EQCs, so free witnesses avoid colliding with them.
    for (CCTerm* rep : state_.cc().representatives()) {
        if (!rep->sort()->real_sort()->is_string_sort() || class_vals.count(rep)) continue;
        TargetLength tl = get_target_length(rep, class_vals);
        if (tl.unmaterializable || (tl.has_value && tl.len != 1)) continue;
        auto tc = get_target_code(rep, class_vals);
        if (!tc.has_value() || *tc < 0) continue;
        UString u = UString::from_char(static_cast<uint32_t>(*tc));
        Term* val = state_.mk_string_const_utf8(u.to_utf8());
        class_vals[rep] = val;
        used_strings.insert(std::move(u));
    }

    // 2. Process EQCs in CoreSolver's bottom-up topological order (leaves before composites).
    std::unordered_set<CCTerm*> visiting;
    for (CCTerm* rep : core_.ordered_eqcs()) {
        if (!rep) continue;
        resolve_rep(rep->rep(), class_vals, visiting, used_strings);
    }

    // 3. Process any remaining String representatives in CClosure.
    for (CCTerm* rep : state_.cc().representatives()) {
        if (!rep->sort()->real_sort()->is_string_sort()) continue;
        resolve_rep(rep, class_vals, visiting, used_strings);
    }
}

} // namespace helix::strings
