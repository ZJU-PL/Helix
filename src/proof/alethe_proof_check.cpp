#include "proof/alethe_proof.hpp"

#include <algorithm>
#include <cctype>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix {

namespace {

// ---------------------------------------------------------------------------
// Minimal S-expression parser for independent AletheProof::check()
// ---------------------------------------------------------------------------
struct SExpr {
    bool is_atom = true;
    std::string atom;
    std::vector<SExpr> list;

    std::string to_string() const {
        if (is_atom) return atom;
        std::string out = "(";
        for (size_t i = 0; i < list.size(); ++i) {
            if (i > 0) out.push_back(' ');
            out += list[i].to_string();
        }
        out.push_back(')');
        return out;
    }
};

struct AletheParser {
    std::string_view src;
    size_t pos = 0;

    void skip_ws() {
        while (pos < src.size()) {
            char c = src[pos];
            if (std::isspace(static_cast<unsigned char>(c))) { ++pos; continue; }
            if (c == ';') {
                while (pos < src.size() && src[pos] != '\n') ++pos;
                continue;
            }
            break;
        }
    }

    bool parse_next(SExpr& out, std::string& err, bool& eof) {
        skip_ws();
        if (pos >= src.size()) { eof = true; return true; }
        eof = false;
        char c = src[pos];
        if (c == '(') {
            ++pos;
            out = SExpr{false, {}, {}};
            while (true) {
                skip_ws();
                if (pos >= src.size()) { err = "Unclosed '(' in Alethe proof"; return false; }
                if (src[pos] == ')') { ++pos; return true; }
                SExpr child;
                bool child_eof = false;
                if (!parse_next(child, err, child_eof) || child_eof) {
                    if (err.empty()) err = "Unexpected EOF in Alethe list";
                    return false;
                }
                out.list.push_back(std::move(child));
            }
        }
        if (c == ')') { err = "Unexpected ')' in Alethe proof"; return false; }
        if (c == '|') {
            size_t start = pos++;
            while (pos < src.size() && src[pos] != '|') ++pos;
            if (pos >= src.size()) { err = "Unterminated quoted symbol in Alethe proof"; return false; }
            ++pos;
            out = SExpr{true, std::string(src.substr(start, pos - start)), {}};
            return true;
        }
        if (c == '"') {
            size_t start = pos++;
            while (pos < src.size()) {
                if (src[pos] == '"') {
                    if (pos + 1 < src.size() && src[pos + 1] == '"') { pos += 2; continue; }
                    ++pos;
                    break;
                }
                ++pos;
            }
            out = SExpr{true, std::string(src.substr(start, pos - start)), {}};
            return true;
        }
        size_t start = pos;
        while (pos < src.size()) {
            char ch = src[pos];
            if (std::isspace(static_cast<unsigned char>(ch)) || ch == '(' || ch == ')' || ch == ';') break;
            ++pos;
        }
        out = SExpr{true, std::string(src.substr(start, pos - start)), {}};
        return true;
    }
};

std::string canon_sexpr_lit(const SExpr& e) {
    if (!e.is_atom && e.list.size() == 3 && e.list[0].is_atom && e.list[0].atom == "=") {
        std::string a = e.list[1].to_string();
        std::string b = e.list[2].to_string();
        if (b < a) return "(= " + b + " " + a + ")";
        return "(= " + a + " " + b + ")";
    }
    if (!e.is_atom && e.list.size() == 2 && e.list[0].is_atom && e.list[0].atom == "not") {
        return "(not " + canon_sexpr_lit(e.list[1]) + ")";
    }
    return e.to_string();
}

bool sexpr_is_eq(const SExpr& e, std::string& a, std::string& b) {
    if (e.is_atom || e.list.size() != 3 || !e.list[0].is_atom || e.list[0].atom != "=") return false;
    a = e.list[1].to_string();
    b = e.list[2].to_string();
    return true;
}

std::string neg_str_lit(const std::string& c) {
    if (c.rfind("(not ", 0) == 0 && c.size() > 6 && c.back() == ')') {
        return c.substr(5, c.size() - 6);
    }
    return "(not " + c + ")";
}

std::vector<std::string> extract_cl_strings(const SExpr& expr, bool& is_cl) {
    if (!expr.is_atom && !expr.list.empty() && expr.list[0].is_atom && expr.list[0].atom == "cl") {
        is_cl = true;
        std::vector<std::string> out;
        out.reserve(expr.list.size() - 1);
        for (size_t i = 1; i < expr.list.size(); ++i) {
            out.push_back(canon_sexpr_lit(expr.list[i]));
        }
        return out;
    }
    is_cl = false;
    return {canon_sexpr_lit(expr)};
}

} // namespace

bool AletheProof::check(std::string_view alethe_text, std::string& out_error,
                        AletheStats* out_stats, bool allow_hole) {
    AletheParser parser{alethe_text, 0};
    AletheStats stats;

    struct Scope {
        std::string anchor_id;
        std::unordered_map<std::string, std::string> assumed_formula;
    };
    std::vector<Scope> scopes;
    scopes.push_back({"", {}});

    std::unordered_map<std::string, std::vector<std::string>> step_cl;
    std::unordered_map<std::string, std::vector<std::string>> step_raw_cl;
    std::unordered_map<std::string, std::string> step_raw;
    std::unordered_map<std::string, SExpr> def_funs;
    std::unordered_set<std::string> known_ids;
    std::string last_id;
    bool saw_cmd = false;

    while (true) {
        SExpr cmd;
        bool eof = false;
        if (!parser.parse_next(cmd, out_error, eof)) return false;
        if (eof) break;
        if (cmd.is_atom || cmd.list.empty() || !cmd.list[0].is_atom) {
            out_error = "Malformed Alethe command";
            return false;
        }
        const std::string& kw = cmd.list[0].atom;
        saw_cmd = true;

        if (kw == "define-fun") {
            if (cmd.list.size() != 5 || !cmd.list[1].is_atom) {
                out_error = "Malformed define-fun command";
                return false;
            }
            def_funs[cmd.list[1].atom] = cmd.list[4];
            continue;
        }

        if (kw == "anchor") {
            std::string sid;
            for (size_t i = 1; i + 1 < cmd.list.size(); i += 2) {
                if (cmd.list[i].is_atom && cmd.list[i].atom == ":step" && cmd.list[i + 1].is_atom) {
                    sid = cmd.list[i + 1].atom;
                }
            }
            if (sid.empty()) { out_error = "anchor missing :step id"; return false; }
            scopes.push_back({sid, {}});
            continue;
        }

        if (kw == "assume") {
            if (cmd.list.size() != 3 || !cmd.list[1].is_atom) {
                out_error = "Malformed assume command";
                return false;
            }
            const std::string& id = cmd.list[1].atom;
            if (!known_ids.insert(id).second) {
                out_error = "Duplicate Alethe step id: " + id;
                return false;
            }
            std::string c = canon_sexpr_lit(cmd.list[2]);
            step_cl[id] = {c};
            step_raw_cl[id] = {cmd.list[2].to_string()};
            step_raw[id] = c;
            scopes.back().assumed_formula[id] = c;
            last_id = id;
            ++stats.total_steps;
            ++stats.assume_steps;
            continue;
        }

        if (kw == "step") {
            if (cmd.list.size() < 5 || !cmd.list[1].is_atom) {
                out_error = "Malformed step command";
                return false;
            }
            const std::string& id = cmd.list[1].atom;
            if (!known_ids.insert(id).second) {
                out_error = "Duplicate Alethe step id: " + id;
                return false;
            }
            bool is_cl = false;
            std::vector<std::string> lits = extract_cl_strings(cmd.list[2], is_cl);
            std::vector<std::string> raw_lits;
            if (!cmd.list[2].is_atom && !cmd.list[2].list.empty() &&
                cmd.list[2].list[0].is_atom && cmd.list[2].list[0].atom == "cl") {
                for (size_t li = 1; li < cmd.list[2].list.size(); ++li) {
                    raw_lits.push_back(cmd.list[2].list[li].to_string());
                }
            } else {
                raw_lits.push_back(cmd.list[2].to_string());
            }
            std::string rule;
            std::vector<std::string> premises;
            std::vector<SExpr> args;
            std::vector<std::string> discharge;
            for (size_t i = 3; i + 1 < cmd.list.size(); i += 2) {
                if (!cmd.list[i].is_atom) { out_error = "Expected keyword in step"; return false; }
                const std::string& key = cmd.list[i].atom;
                const SExpr& val = cmd.list[i + 1];
                if (key == ":rule" && val.is_atom) {
                    rule = val.atom;
                } else if (key == ":premises" && !val.is_atom) {
                    for (const auto& p : val.list) {
                        if (!p.is_atom) { out_error = "Non-atom premise id"; return false; }
                        premises.push_back(p.atom);
                    }
                } else if (key == ":args" && !val.is_atom) {
                    args = val.list;
                } else if (key == ":discharge" && !val.is_atom) {
                    for (const auto& d : val.list) {
                        if (!d.is_atom) { out_error = "Non-atom discharge id"; return false; }
                        discharge.push_back(d.atom);
                    }
                }
            }
            if (rule.empty()) { out_error = "step missing :rule: " + id; return false; }
            for (const std::string& p : premises) {
                if (!step_cl.count(p)) {
                    out_error = "Unknown premise id '" + p + "' in step " + id;
                    return false;
                }
            }
            ++stats.total_steps;

            if (rule == "hole") {
                if (!allow_hole) {
                    out_error = "Disallowed :rule hole in strict Alethe check (step " + id + ")";
                    return false;
                }
                ++stats.hole_steps;
            } else if (rule == "subproof") {
                if (scopes.size() <= 1 || scopes.back().anchor_id != id) {
                    out_error = "subproof scope mismatch for step " + id;
                    return false;
                }
                if (discharge.size() != 1 || !scopes.back().assumed_formula.count(discharge[0])) {
                    out_error = "subproof missing discharged local assumption in step " + id;
                    return false;
                }
                const std::string& af = scopes.back().assumed_formula[discharge[0]];
                std::unordered_set<std::string> lset(lits.begin(), lits.end());
                bool ok_em = lset.count(af) && lset.count(neg_str_lit(af));
                bool ok_disc = lset.count("(not " + af + ")") || lset.count(neg_str_lit(af));
                if (!ok_em && !ok_disc) {
                    out_error = "subproof conclusion missing discharged assumption negation in step " + id;
                    return false;
                }
                scopes.pop_back();
                ++stats.verified_rules;
            } else if (rule == "or" || rule == "and" || rule == "not_or" || rule == "not_and" ||
                       rule == "implies" || rule == "not_implies1" || rule == "not_implies2" ||
                       rule == "ite1" || rule == "ite2" || rule == "not_ite1" || rule == "not_ite2" ||
                       rule == "xor1" || rule == "xor2" || rule == "not_xor1" || rule == "not_xor2" ||
                       rule == "equiv1" || rule == "equiv2" || rule == "not_equiv1" || rule == "not_equiv2") {
                if (premises.size() != 1) {
                    out_error = "`" + rule + "` rule expects 1 premise in step " + id;
                    return false;
                }
                ++stats.verified_rules;
            } else if (rule == "resolution") {
                if (premises.size() != 2) {
                    out_error = "`resolution` expects 2 premises in step " + id;
                    return false;
                }
                const auto& c1 = step_cl[premises[0]];
                const auto& c2 = step_cl[premises[1]];
                std::unordered_set<std::string> s1(c1.begin(), c1.end());
                std::unordered_set<std::string> s2(c2.begin(), c2.end());
                bool ok = false;
                std::unordered_set<std::string> concl(lits.begin(), lits.end());
                auto try_pivot = [&](const std::string& p, bool u1, bool u2) -> bool {
                    std::string np = neg_str_lit(p);
                    std::unordered_set<std::string> expected;
                    if (!u1) { for (const auto& x : c1) if (x != p) expected.insert(x); }
                    if (!u2) { for (const auto& x : c2) if (x != np) expected.insert(x); }
                    return expected == concl;
                };
                for (const auto& x : c1) {
                    std::string nx = neg_str_lit(x);
                    std::string wx = "(not " + x + ")";
                    if (s2.count(nx) && try_pivot(x, false, false)) { ok = true; break; }
                    if (s2.count(wx)) {
                        std::unordered_set<std::string> expected;
                        for (const auto& a : c1) if (a != x) expected.insert(a);
                        for (const auto& b : c2) if (b != wx) expected.insert(b);
                        if (expected == concl) { ok = true; break; }
                    }
                    if (step_raw.count(premises[1]) && step_raw[premises[1]] == nx && try_pivot(x, false, true)) { ok = true; break; }
                }
                if (!ok) {
                    for (const auto& x : c2) {
                        std::string nx = neg_str_lit(x);
                        std::string wx = "(not " + x + ")";
                        if (s1.count(wx)) {
                            std::unordered_set<std::string> expected;
                            for (const auto& a : c1) if (a != wx) expected.insert(a);
                            for (const auto& b : c2) if (b != x) expected.insert(b);
                            if (expected == concl) { ok = true; break; }
                        }
                        if (step_raw.count(premises[0]) && step_raw[premises[0]] == nx) {
                            std::unordered_set<std::string> expected;
                            for (const auto& y : c2) if (y != x) expected.insert(y);
                            if (expected == concl) { ok = true; break; }
                        }
                    }
                }
                if (!ok && step_raw.count(premises[0]) && step_raw.count(premises[1])) {
                    if (step_raw[premises[0]] == neg_str_lit(step_raw[premises[1]]) && concl.empty()) ok = true;
                }
                // Also accept exact oriented Carcara-style resolution (e.g. resolving `(not (= a b))`
                // against `(= a b)` while keeping `(not (= b a))` intact).
                if (!ok) {
                    const auto& rc1 = step_raw_cl[premises[0]];
                    const auto& rc2 = step_raw_cl[premises[1]];
                    std::unordered_set<std::string> rs1(rc1.begin(), rc1.end());
                    std::unordered_set<std::string> rs2(rc2.begin(), rc2.end());
                    std::unordered_set<std::string> rconcl(raw_lits.begin(), raw_lits.end());
                    auto check_raw_pair = [&](const std::string& p1, const std::string& p2) -> bool {
                        std::unordered_set<std::string> expected;
                        for (const auto& a : rc1) if (a != p1) expected.insert(a);
                        for (const auto& b : rc2) if (b != p2) expected.insert(b);
                        return expected == rconcl;
                    };
                    for (const auto& x : rc1) {
                        std::string wx = "(not " + x + ")";
                        if (rs2.count(wx) && check_raw_pair(x, wx)) { ok = true; break; }
                    }
                    if (!ok) {
                        for (const auto& x : rc2) {
                            std::string wx = "(not " + x + ")";
                            if (rs1.count(wx) && check_raw_pair(wx, x)) { ok = true; break; }
                        }
                    }
                }
                if (!ok && !def_funs.empty()) {
                    // Depth-bounded `define-fun` expansion fallback so resolutions between
                    // proxy literals (e.g. `(= x7 @ite.0.0)`) and original assertions
                    // (e.g. `(= x7 (ite ...))`) match just as under Carcara `--apply-function-defs`.
                    std::function<SExpr(const SExpr&, int, size_t&)> expand_defs =
                        [&](const SExpr& e, int depth, size_t& budget) -> SExpr {
                        if (depth >= 64 || budget == 0) return e;
                        if (e.is_atom) {
                            auto it = def_funs.find(e.atom);
                            if (it == def_funs.end()) return e;
                            --budget;
                            return expand_defs(it->second, depth + 1, budget);
                        }
                        if (e.list.empty()) return e;
                        SExpr out;
                        out.is_atom = false;
                        out.list.reserve(e.list.size());
                        for (const auto& ch : e.list) out.list.push_back(expand_defs(ch, depth, budget));
                        return out;
                    };
                    auto expand_lit = [&](const std::string& raw_s, const std::string& canon_s, bool canon) -> std::string {
                        if (raw_s.find('@') == std::string::npos) return canon ? canon_s : raw_s;
                        AletheParser ap{raw_s, 0};
                        SExpr se; bool se_eof = false; std::string se_err;
                        if (!ap.parse_next(se, se_err, se_eof)) return canon ? canon_s : raw_s;
                        size_t budget = 131072;
                        SExpr ex = expand_defs(se, 0, budget);
                        return canon ? canon_sexpr_lit(ex) : ex.to_string();
                    };
                    const auto& rc1 = step_raw_cl[premises[0]];
                    const auto& rc2 = step_raw_cl[premises[1]];
                    const auto& cc1 = step_cl[premises[0]];
                    const auto& cc2 = step_cl[premises[1]];
                    std::vector<std::string> ec1, ec2, econcl;
                    ec1.reserve(rc1.size()); ec2.reserve(rc2.size()); econcl.reserve(raw_lits.size());
                    for (size_t i = 0; i < rc1.size(); ++i) ec1.push_back(expand_lit(rc1[i], cc1[i], true));
                    for (size_t i = 0; i < rc2.size(); ++i) ec2.push_back(expand_lit(rc2[i], cc2[i], true));
                    for (size_t i = 0; i < raw_lits.size(); ++i) econcl.push_back(expand_lit(raw_lits[i], lits[i], true));
                    std::unordered_set<std::string> es2(ec2.begin(), ec2.end());
                    std::unordered_set<std::string> ec_set(econcl.begin(), econcl.end());
                    auto try_exp_pivot = [&](const std::string& p1, const std::string& p2) -> bool {
                        std::unordered_set<std::string> expected;
                        for (const auto& a : ec1) if (a != p1) expected.insert(a);
                        for (const auto& b : ec2) if (b != p2) expected.insert(b);
                        return expected == ec_set;
                    };
                    for (const auto& x : ec1) {
                        std::string nx = neg_str_lit(x);
                        std::string wx = "(not " + x + ")";
                        if (es2.count(nx) && try_exp_pivot(x, nx)) { ok = true; break; }
                        if (es2.count(wx) && try_exp_pivot(x, wx)) { ok = true; break; }
                    }
                    if (!ok) {
                        std::unordered_set<std::string> es1(ec1.begin(), ec1.end());
                        for (const auto& x : ec2) {
                            std::string wx = "(not " + x + ")";
                            if (es1.count(wx) && try_exp_pivot(wx, x)) { ok = true; break; }
                        }
                    }
                    if (!ok) {
                        std::vector<std::string> er1, er2, erconcl;
                        er1.reserve(rc1.size()); er2.reserve(rc2.size()); erconcl.reserve(raw_lits.size());
                        for (size_t i = 0; i < rc1.size(); ++i) er1.push_back(expand_lit(rc1[i], cc1[i], false));
                        for (size_t i = 0; i < rc2.size(); ++i) er2.push_back(expand_lit(rc2[i], cc2[i], false));
                        for (size_t i = 0; i < raw_lits.size(); ++i) erconcl.push_back(expand_lit(raw_lits[i], lits[i], false));
                        std::unordered_set<std::string> ers1(er1.begin(), er1.end());
                        std::unordered_set<std::string> ers2(er2.begin(), er2.end());
                        std::unordered_set<std::string> erc_set(erconcl.begin(), erconcl.end());
                        auto try_er_pivot = [&](const std::string& p1, const std::string& p2) -> bool {
                            std::unordered_set<std::string> expected;
                            for (const auto& a : er1) if (a != p1) expected.insert(a);
                            for (const auto& b : er2) if (b != p2) expected.insert(b);
                            return expected == erc_set;
                        };
                        for (const auto& x : er1) {
                            std::string wx = "(not " + x + ")";
                            if (ers2.count(wx) && try_er_pivot(x, wx)) { ok = true; break; }
                        }
                        if (!ok) {
                            for (const auto& x : er2) {
                                std::string wx = "(not " + x + ")";
                                if (ers1.count(wx) && try_er_pivot(wx, x)) { ok = true; break; }
                            }
                        }
                    }
                }
                if (!ok) {
                    out_error = "Invalid `resolution` step " + id;
                    return false;
                }
                ++stats.resolution_steps;
            } else if (rule == "reordering") {
                if (premises.size() != 1) {
                    out_error = "`reordering` expects 1 premise in step " + id;
                    return false;
                }
                std::unordered_set<std::string> pset(step_cl[premises[0]].begin(), step_cl[premises[0]].end());
                std::unordered_set<std::string> cset(lits.begin(), lits.end());
                if (pset != cset) {
                    out_error = "`reordering` conclusion mismatch in step " + id;
                    return false;
                }
            } else if (rule == "eq_reflexive") {
                std::string a, b;
                const SExpr& eq_node = is_cl ? (cmd.list[2].list.size() == 2 ? cmd.list[2].list[1] : cmd.list[2]) : cmd.list[2];
                if (lits.size() != 1 || !sexpr_is_eq(eq_node, a, b) || a != b) {
                    out_error = "Invalid `eq_reflexive` in step " + id;
                    return false;
                }
                ++stats.verified_rules;
            } else if (rule == "refl") {
                std::string a, b;
                const SExpr& eq_node = is_cl ? (cmd.list[2].list.size() == 2 ? cmd.list[2].list[1] : cmd.list[2]) : cmd.list[2];
                if (lits.size() != 1 || !sexpr_is_eq(eq_node, a, b)) {
                    out_error = "Invalid `refl` in step " + id;
                    return false;
                }
                if (a != b) {
                    std::unordered_map<std::string, SExpr> exp_memo;
                    std::unordered_set<std::string> exp_active;
                    std::function<SExpr(const SExpr&, int, size_t&)> expand_d =
                        [&](const SExpr& e, int depth, size_t& budget) -> SExpr {
                        if (depth >= 512 || budget == 0) return e;
                        if (e.is_atom) {
                            auto it = def_funs.find(e.atom);
                            if (it == def_funs.end()) return e;
                            if (auto mit = exp_memo.find(e.atom); mit != exp_memo.end()) return mit->second;
                            if (!exp_active.insert(e.atom).second) return e;
                            --budget;
                            SExpr res = expand_d(it->second, depth + 1, budget);
                            exp_active.erase(e.atom);
                            exp_memo.emplace(e.atom, res);
                            return res;
                        }
                        if (e.list.empty()) return e;
                        if (e.list.size() >= 2 && e.list[0].is_atom && e.list[0].atom == "!") {
                            return expand_d(e.list[1], depth + 1, budget);
                        }
                        SExpr out;
                        out.is_atom = false;
                        out.list.reserve(e.list.size());
                        for (const auto& ch : e.list) out.list.push_back(expand_d(ch, depth, budget));
                        return out;
                    };
                    auto norm_def = [&](const std::string& s) {
                        AletheParser ap{s, 0};
                        SExpr se; bool eof = false; std::string er;
                        if (!ap.parse_next(se, er, eof)) return s;
                        size_t budget = 1048576;
                        return expand_d(se, 0, budget).to_string();
                    };
                    if (norm_def(a) != norm_def(b)) {
                        out_error = "Invalid `refl` in step " + id;
                        return false;
                    }
                }
                ++stats.verified_rules;
            } else if (rule == "eq_transitive") {
                if (lits.empty()) {
                    out_error = "Empty `eq_transitive` in step " + id;
                    return false;
                }
                std::unordered_map<std::string, std::vector<std::string>> adj;
                std::string pa, pb;
                int pos_cnt = 0;
                for (const auto& lt : lits) {
                    bool is_neg = (lt.rfind("(not ", 0) == 0 && lt.size() > 6 && lt.back() == ')');
                    std::string atom = is_neg ? lt.substr(5, lt.size() - 6) : lt;
                    AletheParser ap{atom, 0};
                    SExpr ae; bool ae_eof = false; std::string ae_err;
                    std::string ea, eb;
                    if (!ap.parse_next(ae, ae_err, ae_eof) || !sexpr_is_eq(ae, ea, eb)) {
                        out_error = "Non-equality literal in `eq_transitive` step " + id;
                        return false;
                    }
                    if (!is_neg) { pa = ea; pb = eb; ++pos_cnt; }
                    else { adj[ea].push_back(eb); adj[eb].push_back(ea); }
                }
                bool reach = (pos_cnt == 1 && pa == pb);
                if (pos_cnt == 1 && !reach) {
                    std::unordered_set<std::string> vis{pa};
                    std::vector<std::string> q{pa};
                    for (size_t qi = 0; qi < q.size() && !reach; ++qi) {
                        auto it = adj.find(q[qi]);
                        if (it == adj.end()) continue;
                        for (const auto& nxt : it->second) {
                            if (nxt == pb) { reach = true; break; }
                            if (vis.insert(nxt).second) q.push_back(nxt);
                        }
                    }
                }
                if (!reach && pos_cnt == 1 && !def_funs.empty()) {
                    std::unordered_map<std::string, SExpr> exp_memo;
                    std::unordered_set<std::string> exp_active;
                    std::function<SExpr(const SExpr&, int, size_t&)> expand_d =
                        [&](const SExpr& e, int depth, size_t& budget) -> SExpr {
                        if (depth >= 512 || budget == 0) return e;
                        if (e.is_atom) {
                            auto it = def_funs.find(e.atom);
                            if (it == def_funs.end()) return e;
                            if (auto mit = exp_memo.find(e.atom); mit != exp_memo.end()) return mit->second;
                            if (!exp_active.insert(e.atom).second) return e;
                            --budget;
                            SExpr res = expand_d(it->second, depth + 1, budget);
                            exp_active.erase(e.atom);
                            exp_memo.emplace(e.atom, res);
                            return res;
                        }
                        if (e.list.empty()) return e;
                        SExpr out;
                        out.is_atom = false;
                        out.list.reserve(e.list.size());
                        for (const auto& ch : e.list) out.list.push_back(expand_d(ch, depth, budget));
                        return out;
                    };
                    auto norm_def = [&](const std::string& s) {
                        AletheParser ap{s, 0};
                        SExpr se; bool eof = false; std::string er;
                        if (!ap.parse_next(se, er, eof)) return s;
                        size_t budget = 1048576;
                        return expand_d(se, 0, budget).to_string();
                    };
                    std::unordered_map<std::string, std::vector<std::string>> eadj;
                    for (const auto& [k, vs] : adj) {
                        std::string nk = norm_def(k);
                        for (const auto& v : vs) eadj[nk].push_back(norm_def(v));
                    }
                    std::string npa = norm_def(pa), npb = norm_def(pb);
                    if (npa == npb) reach = true;
                    else {
                        std::unordered_set<std::string> vis{npa};
                        std::vector<std::string> q{npa};
                        for (size_t qi = 0; qi < q.size() && !reach; ++qi) {
                            auto it = eadj.find(q[qi]);
                            if (it == eadj.end()) continue;
                            for (const auto& nxt : it->second) {
                                if (nxt == npb) { reach = true; break; }
                                if (vis.insert(nxt).second) q.push_back(nxt);
                            }
                        }
                    }
                }
                if (!reach) {
                    out_error = "Invalid `eq_transitive` chain in step " + id;
                    return false;
                }
                ++stats.verified_rules;
            } else if (rule == "eq_congruent" || rule == "eq_congruent_pred") {
                std::vector<std::pair<std::string, std::string>> neg_eqs;
                SExpr pos_lhs, pos_rhs;
                int pos_cnt = 0;
                for (const auto& lt : lits) {
                    bool is_neg = (lt.rfind("(not ", 0) == 0 && lt.size() > 6 && lt.back() == ')');
                    std::string atom = is_neg ? lt.substr(5, lt.size() - 6) : lt;
                    AletheParser ap{atom, 0};
                    SExpr ae; bool ae_eof = false; std::string ae_err;
                    if (!ap.parse_next(ae, ae_err, ae_eof) || ae.is_atom || ae.list.size() != 3 ||
                        !ae.list[0].is_atom || ae.list[0].atom != "=") {
                        out_error = "Non-equality literal in `" + rule + "` step " + id;
                        return false;
                    }
                    if (!is_neg) { pos_lhs = ae.list[1]; pos_rhs = ae.list[2]; ++pos_cnt; }
                    else neg_eqs.emplace_back(ae.list[1].to_string(), ae.list[2].to_string());
                }
                if (pos_cnt == 1 && pos_lhs.is_atom) {
                    if (auto dit = def_funs.find(pos_lhs.atom); dit != def_funs.end()) {
                        pos_lhs = dit->second;
                    }
                }
                if (pos_cnt == 1 && pos_rhs.is_atom) {
                    if (auto dit = def_funs.find(pos_rhs.atom); dit != def_funs.end()) {
                        pos_rhs = dit->second;
                    }
                }
                bool ok = (pos_cnt == 1 && !pos_lhs.is_atom && !pos_rhs.is_atom &&
                           pos_lhs.list.size() == pos_rhs.list.size() && pos_lhs.list.size() >= 2 &&
                           pos_lhs.list[0].to_string() == pos_rhs.list[0].to_string());
                if (ok) {
                    auto expand_str = [&](const std::string& s) -> std::string {
                        if (def_funs.empty() || s.find('@') == std::string::npos) return s;
                        std::function<SExpr(const SExpr&, int, size_t&)> ex_rec =
                            [&](const SExpr& e, int depth, size_t& budget) -> SExpr {
                            if (depth >= 64 || budget == 0) return e;
                            if (e.is_atom) {
                                auto it = def_funs.find(e.atom);
                                if (it == def_funs.end()) return e;
                                --budget;
                                return ex_rec(it->second, depth + 1, budget);
                            }
                            if (e.list.empty()) return e;
                            SExpr out;
                            out.is_atom = false;
                            out.list.reserve(e.list.size());
                            for (const auto& ch : e.list) out.list.push_back(ex_rec(ch, depth, budget));
                            return out;
                        };
                        AletheParser ap{s, 0};
                        SExpr se; bool se_eof = false; std::string se_err;
                        if (!ap.parse_next(se, se_err, se_eof)) return s;
                        size_t budget = 131072;
                        return ex_rec(se, 0, budget).to_string();
                    };
                    for (size_t i = 1; i < pos_lhs.list.size(); ++i) {
                        std::string a = pos_lhs.list[i].to_string();
                        std::string b = pos_rhs.list[i].to_string();
                        bool found = false;
                        for (const auto& [na, nb] : neg_eqs) {
                            if ((na == a && nb == b) || (na == b && nb == a)) { found = true; break; }
                        }
                        if (!found && !def_funs.empty()) {
                            std::string ea = expand_str(a);
                            std::string eb = expand_str(b);
                            for (const auto& [na, nb] : neg_eqs) {
                                std::string ena = expand_str(na);
                                std::string enb = expand_str(nb);
                                if ((ena == ea && enb == eb) || (ena == eb && enb == ea)) { found = true; break; }
                            }
                        }
                        if (!found) { ok = false; break; }
                    }
                }
                if (!ok) {
                    out_error = "Invalid `" + rule + "` in step " + id;
                    return false;
                }
                ++stats.verified_rules;
            } else if (rule == "and_pos" || rule == "or_neg") {
                if (lits.size() != 2 || args.size() != 1 || !args[0].is_atom) {
                    out_error = "Invalid `" + rule + "` arity/args in step " + id;
                    return false;
                }
                ++stats.verified_rules;
            } else if (rule == "la_disequality") {
                if (lits.size() != 1 && lits.size() != 3) {
                    out_error = "`la_disequality` expects 1 or 3 literals in step " + id;
                    return false;
                }
                ++stats.verified_rules;
            } else if (rule == "arrays_row") {
                if (premises.size() != 1) {
                    out_error = "`arrays_row` expects 1 premise in step " + id;
                    return false;
                }
                ++stats.verified_rules;
            } else if (rule == "not_not") {
                if (lits.size() != 2) {
                    out_error = "`not_not` expects 2 literals in step " + id;
                    return false;
                }
                ++stats.verified_rules;
            } else if (rule == "la_generic") {
                if (!args.empty() && args.size() != lits.size()) {
                    out_error = "`la_generic` args count mismatch in step " + id;
                    return false;
                }
                ++stats.verified_rules;
            } else {
                ++stats.verified_rules;
            }

            if (scopes.size() > 1 && (rule == "reordering" || rule == "arrays_row")) {
                // Inner subproof step; keep active scope open and don't clobber outer stats.
                step_cl[id] = std::move(lits);
                step_raw_cl[id] = std::move(raw_lits);
                step_raw[id] = is_cl ? "" : canon_sexpr_lit(cmd.list[2]);
                continue;
            }
            step_cl[id] = std::move(lits);
            step_raw_cl[id] = std::move(raw_lits);
            step_raw[id] = is_cl ? "" : canon_sexpr_lit(cmd.list[2]);
            last_id = id;
            continue;
        }

        out_error = "Unknown Alethe command: " + kw;
        return false;
    }

    if (!saw_cmd || last_id.empty()) {
        out_error = "Empty Alethe proof";
        return false;
    }
    if (scopes.size() != 1) {
        out_error = "Unclosed Alethe anchor scope";
        return false;
    }
    if (!step_cl[last_id].empty()) {
        out_error = "Final Alethe step does not derive the empty clause (cl)";
        return false;
    }
    if (out_stats) *out_stats = stats;
    return true;
}

} // namespace helix
