#include "sat/lrat_proof.hpp"

#include <algorithm>
#include <cctype>
#include <charconv>
#include <cstdlib>
#include <unordered_map>
#include <unordered_set>

namespace helix {

namespace {

inline void skip_ws(std::string_view s, size_t& i) noexcept {
    while (i < s.size() && std::isspace(static_cast<unsigned char>(s[i]))) ++i;
}

inline bool read_u64(std::string_view s, size_t& i, uint64_t& out) noexcept {
    skip_ws(s, i);
    if (i >= s.size() || !std::isdigit(static_cast<unsigned char>(s[i]))) return false;
    size_t start = i;
    while (i < s.size() && std::isdigit(static_cast<unsigned char>(s[i]))) ++i;
    auto [ptr, ec] = std::from_chars(s.data() + start, s.data() + i, out);
    return ec == std::errc() && ptr == s.data() + i;
}

inline bool read_i64(std::string_view s, size_t& i, int64_t& out) noexcept {
    skip_ws(s, i);
    if (i >= s.size()) return false;
    size_t start = i;
    if (s[i] == '-') ++i;
    if (i >= s.size() || !std::isdigit(static_cast<unsigned char>(s[i]))) return false;
    while (i < s.size() && std::isdigit(static_cast<unsigned char>(s[i]))) ++i;
    auto [ptr, ec] = std::from_chars(s.data() + start, s.data() + i, out);
    return ec == std::errc() && ptr == s.data() + i;
}

} // namespace

bool parse_lrat_text(std::string_view text, std::vector<LratStep>& out_steps, std::string& out_error) {
    out_steps.clear();
    size_t pos = 0;
    size_t line_no = 0;
    while (pos < text.size()) {
        ++line_no;
        size_t eol = text.find('\n', pos);
        std::string_view line = (eol == std::string_view::npos)
            ? text.substr(pos) : text.substr(pos, eol - pos);
        pos = (eol == std::string_view::npos) ? text.size() : eol + 1;

        size_t i = 0;
        skip_ws(line, i);
        if (i >= line.size() || line[i] == 'c') continue;

        LratStep step;
        if (!read_u64(line, i, step.id)) {
            out_error = "LRAT parse error at line " + std::to_string(line_no) + ": expected clause id";
            return false;
        }
        skip_ws(line, i);
        if (i < line.size() && line[i] == 'd') {
            step.is_deletion = true;
            ++i;
            while (true) {
                int64_t cid = 0;
                if (!read_i64(line, i, cid)) {
                    out_error = "LRAT parse error at line " + std::to_string(line_no) + ": expected deletion id";
                    return false;
                }
                if (cid == 0) break;
                if (cid < 0) {
                    out_error = "LRAT parse error at line " + std::to_string(line_no) + ": negative deletion id";
                    return false;
                }
                step.antecedents.push_back(cid);
            }
            out_steps.push_back(std::move(step));
            continue;
        }

        // Literal list terminated by 0.
        while (true) {
            int64_t lit = 0;
            if (!read_i64(line, i, lit)) {
                out_error = "LRAT parse error at line " + std::to_string(line_no) + ": expected literal or 0";
                return false;
            }
            if (lit == 0) break;
            if (lit > INT32_MAX || lit < INT32_MIN + 1) {
                out_error = "LRAT parse error at line " + std::to_string(line_no) + ": literal out of int32 range";
                return false;
            }
            step.lits.push_back(static_cast<int32_t>(lit));
        }
        // Antecedent hint list terminated by 0.
        while (true) {
            int64_t ant = 0;
            if (!read_i64(line, i, ant)) {
                out_error = "LRAT parse error at line " + std::to_string(line_no) + ": expected antecedent id or 0";
                return false;
            }
            if (ant == 0) break;
            step.antecedents.push_back(ant);
        }
        out_steps.push_back(std::move(step));
    }
    return true;
}

namespace {

bool verify_lrat_impl(const std::vector<std::pair<uint64_t, std::vector<int32_t>>>& original_clauses,
                      const std::vector<LratStep>& steps,
                      std::span<const int32_t> assumptions,
                      std::string& out_error,
                      LratStats* out_stats) {
    if (out_stats) *out_stats = LratStats{};
    if (out_stats) out_stats->original_clauses = original_clauses.size();

    std::unordered_map<uint64_t, std::vector<int32_t>> active;
    active.reserve(original_clauses.size() * 2 + 16);
    std::unordered_set<int32_t> assump_set(assumptions.begin(), assumptions.end());

    bool concluded_empty = false;
    bool concluded_assumps = false;
    auto check_conclusion_clause = [&](const std::vector<int32_t>& cl) {
        if (cl.empty()) {
            concluded_empty = true;
            return;
        }
        if (!assump_set.empty()) {
            bool all_neg_assump = true;
            for (int32_t l : cl) {
                if (!assump_set.count(-l)) { all_neg_assump = false; break; }
            }
            if (all_neg_assump) concluded_assumps = true;
        }
    };

    for (const auto& [cid, cl] : original_clauses) {
        check_conclusion_clause(cl);
        active.emplace(cid, cl);
    }

    std::vector<int8_t> assign(16, 0);
    std::vector<int32_t> trail;
    trail.reserve(256);

    auto ensure_var = [&](int32_t v) {
        if (static_cast<size_t>(v) >= assign.size()) {
            assign.resize(std::max<size_t>(static_cast<size_t>(v) + 1, assign.size() * 2), 0);
        }
    };
    auto val_of = [&](int32_t lit) -> int8_t {
        int32_t v = lit > 0 ? lit : -lit;
        if (static_cast<size_t>(v) >= assign.size()) return 0;
        int8_t s = assign[static_cast<size_t>(v)];
        return lit > 0 ? s : static_cast<int8_t>(-s);
    };
    auto set_true = [&](int32_t lit) -> bool {
        int32_t v = lit > 0 ? lit : -lit;
        ensure_var(v);
        int8_t want = lit > 0 ? 1 : -1;
        int8_t cur = assign[static_cast<size_t>(v)];
        if (cur == want) return true;
        if (cur == -want) return false;
        assign[static_cast<size_t>(v)] = want;
        trail.push_back(v);
        return true;
    };
    auto rollback_to = [&](size_t mark) {
        while (trail.size() > mark) {
            assign[static_cast<size_t>(trail.back())] = 0;
            trail.pop_back();
        }
    };

    auto run_rup_hints = [&](const int64_t* hints, size_t count, bool& out_conflict,
                             std::string& err, uint64_t step_id) -> bool {
        out_conflict = false;
        for (size_t hi = 0; hi < count; ++hi) {
            if (hints[hi] <= 0) {
                err = "LRAT step " + std::to_string(step_id) + ": unexpected non-positive antecedent id";
                return false;
            }
            uint64_t aid = static_cast<uint64_t>(hints[hi]);
            auto it = active.find(aid);
            if (it == active.end()) {
                err = "LRAT step " + std::to_string(step_id) + ": missing/deleted antecedent clause " + std::to_string(aid);
                return false;
            }
            const auto& cl = it->second;
            int32_t unit_lit = 0;
            size_t unassigned = 0;
            bool sat = false;
            for (int32_t l : cl) {
                int8_t v = val_of(l);
                if (v == 1) { sat = true; break; }
                if (v == 0) {
                    ++unassigned;
                    unit_lit = l;
                    if (unassigned > 1) break;
                }
            }
            if (sat) continue;
            if (unassigned == 0) {
                out_conflict = true;
                return true;
            }
            if (unassigned == 1) {
                if (!set_true(unit_lit)) {
                    out_conflict = true;
                    return true;
                }
            } else {
                err = "LRAT step " + std::to_string(step_id) + ": antecedent " + std::to_string(aid) + " is not unit";
                return false;
            }
        }
        return true;
    };

    for (const auto& step : steps) {
        if (step.is_deletion) {
            if (out_stats) ++out_stats->deletion_steps;
            for (int64_t cid : step.antecedents) {
                active.erase(static_cast<uint64_t>(cid));
            }
            continue;
        }
        if (out_stats) ++out_stats->added_steps;
        if (step.id == 0 || active.count(step.id)) {
            out_error = "LRAT step has invalid or duplicate clause id " + std::to_string(step.id);
            return false;
        }

        // Check if step has any negative antecedent (RAT witness).
        size_t first_neg = step.antecedents.size();
        for (size_t i = 0; i < step.antecedents.size(); ++i) {
            if (step.antecedents[i] < 0) {
                first_neg = i;
                break;
            }
        }

        size_t mark0 = trail.size();
        bool taut = false;
        for (int32_t l : step.lits) {
            if (!set_true(-l)) {
                taut = true;
                break;
            }
        }

        bool valid_step = false;
        if (taut) {
            valid_step = true;
        } else if (first_neg == step.antecedents.size()) {
            // Pure RUP step.
            bool conflict = false;
            if (!run_rup_hints(step.antecedents.data(), step.antecedents.size(), conflict, out_error, step.id)) {
                rollback_to(mark0);
                return false;
            }
            if (!conflict) {
                rollback_to(mark0);
                out_error = "LRAT step " + std::to_string(step.id) + ": RUP check did not derive a conflict";
                return false;
            }
            valid_step = true;
        } else {
            // RAT step on pivot = step.lits[0].
            if (out_stats) ++out_stats->rat_steps;
            if (step.lits.empty()) {
                rollback_to(mark0);
                out_error = "LRAT step " + std::to_string(step.id) + ": empty clause cannot be RAT";
                return false;
            }
            int32_t pivot = step.lits[0];
            bool prefix_conflict = false;
            if (!run_rup_hints(step.antecedents.data(), first_neg, prefix_conflict, out_error, step.id)) {
                rollback_to(mark0);
                return false;
            }
            if (prefix_conflict) {
                valid_step = true;
            } else {
                // Collect witness blocks: (-rat_cid, [positive hints...]).
                std::unordered_map<uint64_t, std::pair<size_t, size_t>> blocks;
                size_t bi = first_neg;
                while (bi < step.antecedents.size()) {
                    if (step.antecedents[bi] >= 0) {
                        rollback_to(mark0);
                        out_error = "LRAT step " + std::to_string(step.id) + ": malformed RAT witness block";
                        return false;
                    }
                    uint64_t rcid = static_cast<uint64_t>(-step.antecedents[bi]);
                    size_t bstart = bi + 1;
                    size_t bend = bstart;
                    while (bend < step.antecedents.size() && step.antecedents[bend] > 0) ++bend;
                    blocks.emplace(rcid, std::make_pair(bstart, bend));
                    bi = bend;
                }
                // Check every active clause containing `-pivot`.
                for (const auto& [cid, cl] : active) {
                    bool has_neg_piv = false;
                    for (int32_t l : cl) {
                        if (l == -pivot) { has_neg_piv = true; break; }
                    }
                    if (!has_neg_piv) continue;
                    size_t mark_r = trail.size();
                    bool r_taut = false;
                    for (int32_t l : cl) {
                        if (l == -pivot) continue;
                        if (!set_true(-l)) { r_taut = true; break; }
                    }
                    if (r_taut) {
                        rollback_to(mark_r);
                        continue;
                    }
                    auto bit = blocks.find(cid);
                    if (bit == blocks.end()) {
                        rollback_to(mark0);
                        out_error = "LRAT step " + std::to_string(step.id) + ": missing RAT witness for clause " + std::to_string(cid);
                        return false;
                    }
                    bool r_conf = false;
                    if (!run_rup_hints(step.antecedents.data() + bit->second.first,
                                       bit->second.second - bit->second.first,
                                       r_conf, out_error, step.id)) {
                        rollback_to(mark0);
                        return false;
                    }
                    rollback_to(mark_r);
                    if (!r_conf) {
                        rollback_to(mark0);
                        out_error = "LRAT step " + std::to_string(step.id) + ": RAT check failed for clause " + std::to_string(cid);
                        return false;
                    }
                }
                valid_step = true;
            }
        }

        rollback_to(mark0);
        if (!valid_step) {
            out_error = "LRAT step " + std::to_string(step.id) + " failed verification";
            return false;
        }
        check_conclusion_clause(step.lits);
        active.emplace(step.id, step.lits);
    }

    // CaDiCaL 3.1.1's `conclude()` omits emitting an explicit failed-assumption clause when
    // the assumption set directly contradicts the active (original + LRAT-verified) clauses via BCP.
    if (!concluded_empty && !concluded_assumps && !assump_set.empty()) {
        size_t mark_a = trail.size();
        bool bcp_conflict = false;
        for (int32_t a : assumptions) {
            if (!set_true(a)) {
                bcp_conflict = true;
                break;
            }
        }
        bool changed = !bcp_conflict;
        while (!bcp_conflict && changed) {
            changed = false;
            for (const auto& [cid, cl] : active) {
                (void)cid;
                int32_t unit_lit = 0;
                size_t unassigned = 0;
                bool sat = false;
                for (int32_t l : cl) {
                    int8_t v = val_of(l);
                    if (v == 1) { sat = true; break; }
                    if (v == 0) {
                        ++unassigned;
                        unit_lit = l;
                        if (unassigned > 1) break;
                    }
                }
                if (sat) continue;
                if (unassigned == 0) {
                    bcp_conflict = true;
                    break;
                }
                if (unassigned == 1) {
                    if (!set_true(unit_lit)) {
                        bcp_conflict = true;
                        break;
                    }
                    changed = true;
                }
            }
        }
        rollback_to(mark_a);
        if (bcp_conflict) concluded_assumps = true;
    }

    if (out_stats) {
        out_stats->concluded_empty = concluded_empty;
        out_stats->concluded_assumptions = concluded_assumps;
    }
    if (!concluded_empty && !concluded_assumps) {
        out_error = "LRAT proof does not derive the empty clause or a negated assumption core";
        return false;
    }
    return true;
}

} // namespace

bool verify_lrat(const std::vector<std::vector<int32_t>>& original_clauses,
                 const std::vector<LratStep>& steps,
                 std::span<const int32_t> assumptions,
                 std::string& out_error,
                 LratStats* out_stats) {
    std::vector<std::pair<uint64_t, std::vector<int32_t>>> indexed;
    indexed.reserve(original_clauses.size());
    for (size_t i = 0; i < original_clauses.size(); ++i) {
        indexed.emplace_back(static_cast<uint64_t>(i + 1), original_clauses[i]);
    }
    return verify_lrat_impl(indexed, steps, assumptions, out_error, out_stats);
}

bool verify_lrat_text(const std::vector<std::vector<int32_t>>& original_clauses,
                      std::string_view lrat_text,
                      std::span<const int32_t> assumptions,
                      std::string& out_error,
                      LratStats* out_stats) {
    std::vector<LratStep> steps;
    if (!parse_lrat_text(lrat_text, steps, out_error)) return false;
    return verify_lrat(original_clauses, steps, assumptions, out_error, out_stats);
}

bool verify_lrat_indexed(const std::vector<std::pair<uint64_t, std::vector<int32_t>>>& original_clauses,
                         std::string_view lrat_text,
                         std::span<const int32_t> assumptions,
                         std::string& out_error,
                         LratStats* out_stats) {
    std::vector<LratStep> steps;
    if (!parse_lrat_text(lrat_text, steps, out_error)) return false;
    return verify_lrat_impl(original_clauses, steps, assumptions, out_error, out_stats);
}

} // namespace helix
