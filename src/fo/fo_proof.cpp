#include "fo/fo_proof.hpp"

#include "logic/function_symbol.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term.hpp"

#include <algorithm>
#include <cctype>
#include <sstream>
#include <unordered_set>

namespace helix::fo {

namespace {

bool is_valid_tptp_lower_word(std::string_view s) noexcept {
    if (s.empty()) return false;
    unsigned char c0 = static_cast<unsigned char>(s[0]);
    if (!(c0 >= 'a' && c0 <= 'z')) return false;
    for (size_t i = 1; i < s.size(); ++i) {
        unsigned char c = static_cast<unsigned char>(s[i]);
        if (!((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
              (c >= '0' && c <= '9') || c == '_')) {
            return false;
        }
    }
    return true;
}

std::string quote_tptp_single(std::string_view s) {
    std::string out;
    out.reserve(s.size() + 2);
    out.push_back('\'');
    for (char ch : s) {
        if (ch == '\'' || ch == '\\') {
            out.push_back('\\');
            out.push_back(ch);
        } else if (ch == '\n' || ch == '\r' || ch == '\t') {
            out.push_back(' ');
        } else if (static_cast<unsigned char>(ch) >= 32 && static_cast<unsigned char>(ch) < 127) {
            out.push_back(ch);
        } else {
            out.push_back('_');
        }
    }
    out.push_back('\'');
    return out;
}

std::string format_tptp_sym(const FoTermArena& arena,
                            const FoTheoryContext* tctx,
                            FoSymId sid) {
    const FoSymInfo& si = arena.sym_info(sid);
    if (tctx) {
        if (sid < tctx->sym_to_helix_const.size() && tctx->sym_to_helix_const[sid]) {
            Term* ct = tctx->sym_to_helix_const[sid];
            if (ct->is_constant()) {
                const auto* c = ct->as_const();
                const auto ck = c->const_kind();
                if (ck == ConstantKind::Numeral || ck == ConstantKind::Decimal ||
                    ck == ConstantKind::RationalVal) {
                    const Rational& r = c->rational();
                    if (r.is_integral()) {
                        return r.numerator().to_string();
                    }
                    return r.numerator().to_string() + "/" + r.denominator().to_string();
                }
                if (ck == ConstantKind::BitVec) {
                    return quote_tptp_single("bv_" + c->as_bigint().to_string());
                }
            }
        }
        if (sid < tctx->sym_to_helix_fn.size() && tctx->sym_to_helix_fn[sid]) {
            FunctionSymbol* fn = tctx->sym_to_helix_fn[sid];
            if (fn->is_intern()) {
                const std::string_view nm = fn->name();
                if (nm == smtlib::PLUS) return "$sum";
                if (nm == smtlib::MINUS) return si.arg_sorts.size() == 1 ? "$uminus" : "$difference";
                if (nm == smtlib::MUL) return "$product";
                if (nm == smtlib::DIVIDE) return "$quotient";
                if (nm == smtlib::LT) return "$less";
                if (nm == smtlib::LEQ) return "$lesseq";
                if (nm == smtlib::GT) return "$greater";
                if (nm == smtlib::GEQ) return "$greatereq";
            }
        }
    }
    if (is_valid_tptp_lower_word(si.name)) {
        return si.name;
    }
    return quote_tptp_single(si.name);
}

std::string sanitize_rule_name(std::string_view raw) {
    std::string out;
    out.reserve(raw.size());
    for (char ch : raw) {
        unsigned char c = static_cast<unsigned char>(ch);
        if (c >= 'a' && c <= 'z') out.push_back(ch);
        else if (c >= 'A' && c <= 'Z') out.push_back(static_cast<char>(c - 'A' + 'a'));
        else if ((c >= '0' && c <= '9') || c == '_') out.push_back(ch);
        else out.push_back('_');
    }
    if (out.empty() || !(out[0] >= 'a' && out[0] <= 'z')) {
        out = "rule_" + out;
    }
    return out;
}

} // namespace

std::string FoProofRecorder::format_tptp_term(const FoTermArena& arena,
                                              const FoTheoryContext* tctx,
                                              FoTermId t) {
    if (t == kNullTerm) return "null_term";
    if (is_var(t)) {
        return "X" + std::to_string(var_index(t));
    }
    const FoSymId sid = arena.sym_of(t);
    const uint16_t ar = arena.arity_of(t);
    std::string head = format_tptp_sym(arena, tctx, sid);
    if (ar == 0) return head;

    std::ostringstream os;
    os << head << "(";
    auto args = arena.args(t);
    for (uint16_t i = 0; i < ar; ++i) {
        if (i > 0) os << ", ";
        os << format_tptp_term(arena, tctx, args[i]);
    }
    os << ")";
    return os.str();
}

std::string FoProofRecorder::format_tptp_lit(const FoTermArena& arena,
                                             const FoTheoryContext* tctx,
                                             const FoLit& lit) {
    if (!lit.is_eq) {
        std::string atom = format_tptp_term(arena, tctx, lit.lhs);
        return lit.positive ? atom : ("~" + atom);
    }
    std::string lhs = format_tptp_term(arena, tctx, lit.lhs);
    std::string rhs = format_tptp_term(arena, tctx, lit.rhs);
    return lhs + (lit.positive ? " = " : " != ") + rhs;
}

std::string FoProofRecorder::format_tptp_clause(const FoTermArena& arena,
                                                const FoTheoryContext* tctx,
                                                const std::vector<FoLit>& lits) {
    if (lits.empty()) return "$false";
    std::ostringstream os;
    for (size_t i = 0; i < lits.size(); ++i) {
        if (i > 0) os << " | ";
        os << format_tptp_lit(arena, tctx, lits[i]);
    }
    return os.str();
}

uint32_t FoProofRecorder::record_axiom(const std::vector<FoLit>& lits,
                                       uint32_t origin_assert_idx) {
    FoProofStep st;
    st.id = static_cast<uint32_t>(steps_.size()) + 1u;
    st.rule_name = "axiom";
    st.lits = lits;
    st.origin_assert_idx = origin_assert_idx;
    steps_.push_back(std::move(st));
    return static_cast<uint32_t>(steps_.size());
}

uint32_t FoProofRecorder::record_step(std::string rule_name,
                                      std::vector<uint32_t> parent_ids,
                                      const std::vector<FoLit>& lits,
                                      uint32_t origin_assert_idx) {
    const uint32_t new_id = static_cast<uint32_t>(steps_.size()) + 1u;
    parent_ids.erase(
        std::remove_if(parent_ids.begin(), parent_ids.end(),
                       [&](uint32_t p) { return p == kNoProofStep || p >= new_id; }),
        parent_ids.end());
    std::sort(parent_ids.begin(), parent_ids.end());
    parent_ids.erase(std::unique(parent_ids.begin(), parent_ids.end()), parent_ids.end());

    FoProofStep st;
    st.id = new_id;
    st.rule_name = sanitize_rule_name(rule_name);
    st.parent_ids = std::move(parent_ids);
    st.lits = lits;
    st.origin_assert_idx = origin_assert_idx;
    steps_.push_back(std::move(st));
    return new_id;
}

uint32_t FoProofRecorder::record_custom_step(std::string rule_name,
                                             std::vector<uint32_t> parent_ids,
                                             std::string tptp_text,
                                             uint32_t origin_assert_idx) {
    const uint32_t new_id = static_cast<uint32_t>(steps_.size()) + 1u;
    parent_ids.erase(
        std::remove_if(parent_ids.begin(), parent_ids.end(),
                       [&](uint32_t p) { return p == kNoProofStep || p >= new_id; }),
        parent_ids.end());
    std::sort(parent_ids.begin(), parent_ids.end());
    parent_ids.erase(std::unique(parent_ids.begin(), parent_ids.end()), parent_ids.end());

    FoProofStep st;
    st.id = new_id;
    st.rule_name = sanitize_rule_name(rule_name);
    st.parent_ids = std::move(parent_ids);
    st.tptp_clause_text = std::move(tptp_text);
    st.origin_assert_idx = origin_assert_idx;
    st.has_custom_text = true;
    steps_.push_back(std::move(st));
    return new_id;
}

FoProofTrace FoProofRecorder::finalize_reachable(const FoTermArena& arena,
                                                 const FoTheoryContext* tctx) const {
    FoProofTrace trace;
    if (refutation_id_ == kNoProofStep || refutation_id_ > steps_.size()) {
        return trace;
    }

    // Backward reachability traversal from `refutation_id_`
    std::unordered_set<uint32_t> visited;
    std::vector<uint32_t> stack{refutation_id_};
    std::vector<uint32_t> reachable;
    while (!stack.empty()) {
        uint32_t id = stack.back();
        stack.pop_back();
        if (id == kNoProofStep || id > steps_.size()) continue;
        if (!visited.insert(id).second) continue;
        reachable.push_back(id);
        const FoProofStep& st = steps_[id - 1];
        for (uint32_t pid : st.parent_ids) {
            if (pid != kNoProofStep && pid < id && !visited.count(pid)) {
                stack.push_back(pid);
            }
        }
    }

    // Because every inference satisfies `parent_id < child_id`, ascending ID order is
    // strictly topological (every parent ID is guaranteed defined strictly before use!).
    std::sort(reachable.begin(), reachable.end());

    trace.steps_.reserve(reachable.size());
    for (uint32_t id : reachable) {
        const FoProofStep& src = steps_[id - 1];
        FoProofStep dst;
        dst.id = src.id;
        dst.rule_name = src.rule_name;
        dst.parent_ids = src.parent_ids;
        dst.origin_assert_idx = src.origin_assert_idx;
        dst.has_custom_text = src.has_custom_text;
        if (src.has_custom_text) {
            dst.tptp_clause_text = src.tptp_clause_text;
        } else {
            dst.tptp_clause_text = format_tptp_clause(arena, tctx, src.lits);
        }
        trace.steps_.push_back(std::move(dst));
    }
    trace.refutation_id_ = refutation_id_;
    return trace;
}

std::string FoProofTrace::format_tstp(std::string_view problem_name) const {
    if (empty()) return {};
    const std::string prob_q = quote_tptp_single(problem_name.empty() ? "helix_problem" : problem_name);

    std::ostringstream os;
    os << "% Proof generated by Helix FoSolver\n";
    for (const FoProofStep& st : steps_) {
        const std::string formula = st.tptp_clause_text.empty() ? "$false" : st.tptp_clause_text;
        const bool is_false = (formula == "$false");
        const std::string formula_fmt = is_false ? "$false" : ("( " + formula + " )");

        if (st.parent_ids.empty() && st.rule_name == "axiom") {
            os << "cnf(c" << st.id << ", axiom, " << formula_fmt << ", ";
            if (st.origin_assert_idx != kNoOriginIdx) {
                os << "file(" << prob_q << ", a" << st.origin_assert_idx << ")";
            } else {
                os << "introduced(theory_axiom, [])";
            }
            os << ").\n";
        } else {
            os << "cnf(c" << st.id << ", plain, " << formula_fmt
               << ", inference(" << st.rule_name << ", [status(thm)], [";
            for (size_t i = 0; i < st.parent_ids.size(); ++i) {
                if (i > 0) os << ", ";
                os << "c" << st.parent_ids[i];
            }
            if (st.parent_ids.empty()) {
                if (st.origin_assert_idx != kNoOriginIdx) {
                    os << "file(" << prob_q << ", a" << st.origin_assert_idx << ")";
                } else {
                    os << "theory(equality)";
                }
            }
            os << "])).\n";
        }
    }
    return os.str();
}

} // namespace helix::fo
