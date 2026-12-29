#include "proof/resolute_rules.hpp"
#include "proof/resolute_rules_internal.hpp"
#include "convert/smt_affine_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "theory/cclosure/cclosure.hpp"
#include "theory/linar/linar_solve.hpp"

#include <unordered_map>
#include <unordered_set>

namespace helix {

using namespace resolute_detail;

namespace {

struct RuleMapping {
    ResoluteRule rule;
    std::string_view name;
};

constexpr RuleMapping kRuleTable[] = {
    {ResoluteRule::ASSUME, "assume"},
    {ResoluteRule::RES, "res"},
    {ResoluteRule::AXIOM, "axiom"},
    {ResoluteRule::ORACLE, ":oracle"},

    {ResoluteRule::FALSE_MINUS, ":false-"},
    {ResoluteRule::TRUE_PLUS, ":true+"},
    {ResoluteRule::NOT_PLUS, ":not+"},
    {ResoluteRule::NOT_MINUS, ":not-"},
    {ResoluteRule::OR_PLUS, ":or+"},
    {ResoluteRule::OR_MINUS, ":or-"},
    {ResoluteRule::AND_PLUS, ":and+"},
    {ResoluteRule::AND_MINUS, ":and-"},
    {ResoluteRule::IMP_PLUS, ":=>+"},
    {ResoluteRule::IMP_MINUS, ":=>-"},
    {ResoluteRule::IFF_PLUS1, ":=+1"},
    {ResoluteRule::IFF_PLUS2, ":=+2"},
    {ResoluteRule::IFF_MINUS1, ":=-1"},
    {ResoluteRule::IFF_MINUS2, ":=-2"},
    {ResoluteRule::XOR_PLUS, ":xor+"},
    {ResoluteRule::XOR_MINUS, ":xor-"},
    {ResoluteRule::FORALL_PLUS, ":forall+"},
    {ResoluteRule::FORALL_MINUS, ":forall-"},
    {ResoluteRule::EXISTS_PLUS, ":exists+"},
    {ResoluteRule::EXISTS_MINUS, ":exists-"},
    {ResoluteRule::EQ_PLUS, ":=+"},
    {ResoluteRule::EQ_MINUS, ":=-"},
    {ResoluteRule::DISTINCT_PLUS, ":distinct+"},
    {ResoluteRule::DISTINCT_MINUS, ":distinct-"},
    {ResoluteRule::ITE1, ":ite1"},
    {ResoluteRule::ITE2, ":ite2"},
    {ResoluteRule::REFL, ":refl"},
    {ResoluteRule::SYMM, ":symm"},
    {ResoluteRule::TRANS, ":trans"},
    {ResoluteRule::CONG, ":cong"},
    {ResoluteRule::EXPAND, ":expand"},
    {ResoluteRule::DEL_ANNOT, ":del!"},

    {ResoluteRule::TRICHOTOMY, ":trichotomy"},
    {ResoluteRule::TOTAL, ":total"},
    {ResoluteRule::TOTAL_INT, ":total-int"},
    {ResoluteRule::FARKAS, ":farkas"},
    {ResoluteRule::MULPOS, ":mulpos"},
    {ResoluteRule::TO_INT_HIGH, ":to_int-high"},
    {ResoluteRule::TO_INT_LOW, ":to_int-low"},
    {ResoluteRule::DIVIDE_DEF, ":/def"},
    {ResoluteRule::POLY_PLUS, ":poly+"},
    {ResoluteRule::POLY_MUL, ":poly*"},
    {ResoluteRule::TO_REAL_DEF, ":to_real-def"},
    {ResoluteRule::DIV_LOW, ":div-low"},
    {ResoluteRule::DIV_HIGH, ":div-high"},
    {ResoluteRule::MOD_DEF, ":mod-def"},
    {ResoluteRule::DIVISIBLE_LCM, ":divisible-lcm"},

    {ResoluteRule::SELECTSTORE1, ":selectstore1"},
    {ResoluteRule::SELECTSTORE2, ":selectstore2"},
    {ResoluteRule::EXTDIFF, ":extdiff"},
    {ResoluteRule::CONST, ":const"},
    {ResoluteRule::CONST_WEAKEQ, ":const-weakeq"},
    {ResoluteRule::READ_OVER_WEAKEQ, ":read-over-weakeq"},
    {ResoluteRule::READ_CONST_WEAKEQ, ":read-const-weakeq"},
    {ResoluteRule::WEAKEQ_EXT, ":weakeq-ext"},

    {ResoluteRule::DT_PROJECT, ":dt-project"},
    {ResoluteRule::DT_CONS, ":dt-cons"},
    {ResoluteRule::DT_TEST_PLUS, ":dt-test+"},
    {ResoluteRule::DT_TEST_MINUS, ":dt-test-"},
    {ResoluteRule::DT_EXHAUST, ":dt-exhaust"},
    {ResoluteRule::DT_ACYCLIC, ":dt-acyclic"},
    {ResoluteRule::DT_MATCH, ":dt-match"},

    {ResoluteRule::BVCONST, ":bvconst"},
    {ResoluteRule::BVLITERAL, ":bvliteral"},
    {ResoluteRule::INT2UBV2INT, ":int2ubv2int"},
    {ResoluteRule::INT2SBV2INT, ":int2sbv2int"},
    {ResoluteRule::UBV2INT2BV, ":ubv2int2bv"},
    {ResoluteRule::POW2CONST, ":pow2const"},
    {ResoluteRule::POW2ADD, ":pow2add"},
    {ResoluteRule::LOG2LOW, ":log2low"},
    {ResoluteRule::LOG2HIGH, ":log2high"},
    {ResoluteRule::BWANDFLAT, ":&flat"},
    {ResoluteRule::BWANDSHIFT, ":&shift"},
    {ResoluteRule::BWANDSPLIT, ":&split"},
    {ResoluteRule::BWANDBOUND, ":&bound"},
    {ResoluteRule::BWANDNONNEG, ":&nonneg"},
};

Term* clause_lits_to_term(Theory& th, const std::vector<Literal>& lits) {
    if (lits.empty()) return th.false_term();
    if (lits.size() == 1) return lits[0].get_smt_formula(th);
    std::vector<Term*> ts;
    ts.reserve(lits.size());
    for (Literal l : lits) ts.push_back(l.get_smt_formula(th));
    // Do NOT flatten nested (or ...) literals via mk_or, so Resolute (res (or p q) ...)
    // preserves clause literal boundaries (e.g. proof/or_neg.smt2)!
    return th.term(th.or_fun(), ts);
}

bool verify_axiom(Theory& th, ResoluteRule rule, const std::string& param,
                  const std::vector<Term*>& lits, std::string& out_error,
                  ResoluteStats* stats, bool allow_oracle,
                  const std::vector<std::pair<Term*, Term*>>* aux_defs) {
    if (rule == ResoluteRule::ORACLE) {
        if (!allow_oracle) {
            out_error = "Disallowed :oracle rule encountered in strict Resolute check";
            return false;
        }
        if (stats) ++stats->oracle_steps;
        return true;
    }

    auto ok = [&]() {
        if (stats) ++stats->verified_axioms;
        return true;
    };

    switch (rule) {
        case ResoluteRule::TRUE_PLUS:
            for (Term* l : lits) if (l == th.true_term()) return ok();
            out_error = ":true+ axiom missing `true`";
            return false;
        case ResoluteRule::FALSE_MINUS:
            for (Term* l : lits) {
                bool neg = false; Term* a = strip_neg(l, neg);
                if (neg && a == th.false_term()) return ok();
            }
            out_error = ":false- axiom missing `(not false)`";
            return false;
        case ResoluteRule::REFL:
            for (Term* l : lits) {
                bool neg = false; Term* atom = strip_neg(l, neg);
                Term *a = nullptr, *b = nullptr;
                if (!neg && is_eq_pair(atom, a, b) && a == b) return ok();
            }
            out_error = ":refl axiom missing reflexive equality (= t t)";
            return false;
        case ResoluteRule::SYMM:
            if (check_tautology_clause(th, lits) || check_local_cc(th, lits)) return ok();
            out_error = ":symm axiom failed equality symmetry check";
            return false;
        case ResoluteRule::TRANS:
        case ResoluteRule::CONG:
            if (check_tautology_clause(th, lits) || check_local_cc(th, lits)) return ok();
            out_error = std::string(resolute_rule_name(rule)) + " axiom failed congruence closure check";
            return false;
        case ResoluteRule::ITE1:
        case ResoluteRule::ITE2:
            if (verify_ite_proxy_clause(th, lits, aux_defs)) return ok();
            if (!verify_core_axiom(th, rule, lits, aux_defs, out_error)) return false;
            return ok();
        case ResoluteRule::NOT_PLUS:
        case ResoluteRule::NOT_MINUS:
        case ResoluteRule::OR_PLUS:
        case ResoluteRule::OR_MINUS:
        case ResoluteRule::AND_PLUS:
        case ResoluteRule::AND_MINUS:
        case ResoluteRule::IMP_PLUS:
        case ResoluteRule::IMP_MINUS:
        case ResoluteRule::IFF_PLUS1:
        case ResoluteRule::IFF_PLUS2:
        case ResoluteRule::IFF_MINUS1:
        case ResoluteRule::IFF_MINUS2:
        case ResoluteRule::XOR_PLUS:
        case ResoluteRule::XOR_MINUS:
        case ResoluteRule::EQ_PLUS:
        case ResoluteRule::EQ_MINUS:
        case ResoluteRule::DISTINCT_PLUS:
        case ResoluteRule::DISTINCT_MINUS:
        case ResoluteRule::EXPAND:
        case ResoluteRule::DEL_ANNOT:
        case ResoluteRule::FORALL_PLUS:
        case ResoluteRule::FORALL_MINUS:
        case ResoluteRule::EXISTS_PLUS:
        case ResoluteRule::EXISTS_MINUS:
            if (!verify_core_axiom(th, rule, lits, aux_defs, out_error)) return false;
            return ok();
        case ResoluteRule::FARKAS:
            if (!verify_farkas_clause(th, lits, param, out_error)) return false;
            return ok();
        case ResoluteRule::TRICHOTOMY:
        case ResoluteRule::TOTAL:
        case ResoluteRule::TOTAL_INT:
        case ResoluteRule::MULPOS:
        case ResoluteRule::TO_INT_HIGH:
        case ResoluteRule::TO_INT_LOW:
        case ResoluteRule::DIVIDE_DEF:
        case ResoluteRule::POLY_PLUS:
        case ResoluteRule::POLY_MUL:
        case ResoluteRule::TO_REAL_DEF:
        case ResoluteRule::DIV_LOW:
        case ResoluteRule::DIV_HIGH:
        case ResoluteRule::MOD_DEF:
        case ResoluteRule::DIVISIBLE_LCM:
            if (!verify_arith_axiom(rule, lits, out_error)) return false;
            return ok();
        case ResoluteRule::SELECTSTORE1:
        case ResoluteRule::SELECTSTORE2:
        case ResoluteRule::EXTDIFF:
        case ResoluteRule::CONST:
        case ResoluteRule::CONST_WEAKEQ:
        case ResoluteRule::READ_CONST_WEAKEQ:
        case ResoluteRule::READ_OVER_WEAKEQ:
        case ResoluteRule::WEAKEQ_EXT:
            if (!verify_array_axiom(rule, lits, out_error)) return false;
            return ok();
        case ResoluteRule::DT_PROJECT:
        case ResoluteRule::DT_CONS:
        case ResoluteRule::DT_TEST_PLUS:
        case ResoluteRule::DT_TEST_MINUS:
        case ResoluteRule::DT_EXHAUST:
        case ResoluteRule::DT_ACYCLIC:
        case ResoluteRule::DT_MATCH:
            if (!verify_dt_axiom(th, rule, lits, out_error)) return false;
            return ok();
        case ResoluteRule::BVCONST:
        case ResoluteRule::BVLITERAL:
        case ResoluteRule::INT2UBV2INT:
        case ResoluteRule::INT2SBV2INT:
        case ResoluteRule::UBV2INT2BV:
        case ResoluteRule::POW2CONST:
        case ResoluteRule::POW2ADD:
        case ResoluteRule::LOG2LOW:
        case ResoluteRule::LOG2HIGH:
        case ResoluteRule::BWANDFLAT:
        case ResoluteRule::BWANDSHIFT:
        case ResoluteRule::BWANDSPLIT:
        case ResoluteRule::BWANDBOUND:
        case ResoluteRule::BWANDNONNEG:
            if (!verify_bv_axiom(rule, lits, out_error)) return false;
            return ok();
        case ResoluteRule::ASSUME:
        case ResoluteRule::RES:
        case ResoluteRule::AXIOM:
        case ResoluteRule::ORACLE:
            out_error = "Invalid structural rule inside axiom";
            return false;
    }
    return ok();
}

ResoluteRule classify_tautology(const std::string& r) {
    if (r == "true+" || r == "true") return ResoluteRule::TRUE_PLUS;
    if (r == "false-" || r == "false") return ResoluteRule::FALSE_MINUS;
    if (r == "not+" || r == "excludedMiddle") return ResoluteRule::NOT_PLUS;
    if (r == "not-") return ResoluteRule::NOT_MINUS;
    if (r == "or+") return ResoluteRule::OR_PLUS;
    if (r == "or-") return ResoluteRule::OR_MINUS;
    if (r == "and+") return ResoluteRule::AND_PLUS;
    if (r == "and-") return ResoluteRule::AND_MINUS;
    if (r == "imp+" || r == "=>+") return ResoluteRule::IMP_PLUS;
    if (r == "imp-" || r == "=>-") return ResoluteRule::IMP_MINUS;
    if (r == "iff+1" || r == "=+1") return ResoluteRule::IFF_PLUS1;
    if (r == "iff+2" || r == "=+2") return ResoluteRule::IFF_PLUS2;
    if (r == "iff-1" || r == "=-1") return ResoluteRule::IFF_MINUS1;
    if (r == "iff-2" || r == "=-2") return ResoluteRule::IFF_MINUS2;
    if (r == "xor+") return ResoluteRule::XOR_PLUS;
    if (r == "xor-") return ResoluteRule::XOR_MINUS;
    if (r == "ite1") return ResoluteRule::ITE1;
    if (r == "ite2") return ResoluteRule::ITE2;
    if (r == "eq+" || r == "=+") return ResoluteRule::EQ_PLUS;
    if (r == "eq-" || r == "=-") return ResoluteRule::EQ_MINUS;
    if (r == "distinct+") return ResoluteRule::DISTINCT_PLUS;
    if (r == "distinct-") return ResoluteRule::DISTINCT_MINUS;
    if (r == "refl") return ResoluteRule::REFL;
    if (r == "symm") return ResoluteRule::SYMM;
    if (r == "trans") return ResoluteRule::TRANS;
    if (r == "cong") return ResoluteRule::CONG;
    if (r == "forall+") return ResoluteRule::FORALL_PLUS;
    if (r == "forall-") return ResoluteRule::FORALL_MINUS;
    if (r == "exists+") return ResoluteRule::EXISTS_PLUS;
    if (r == "exists-") return ResoluteRule::EXISTS_MINUS;
    if (r == "expand") return ResoluteRule::EXPAND;
    if (r == "del!") return ResoluteRule::DEL_ANNOT;
    if (r == "divisibleLCM") return ResoluteRule::DIVISIBLE_LCM;
    if (r == "bvRange") return ResoluteRule::INT2UBV2INT;
    return ResoluteRule::OR_PLUS;
}

ResoluteRule classify_la(const std::string& r, const LAAnnotation* la) {
    if (r == "trichotomy" || r == "Trichotomy") return ResoluteRule::TRICHOTOMY;
    if (r == "total") return ResoluteRule::TOTAL;
    if (r == "total-int") return ResoluteRule::TOTAL_INT;
    if (r == "mulpos") return ResoluteRule::MULPOS;
    if (r == "to_int-high") return ResoluteRule::TO_INT_HIGH;
    if (r == "to_int-low") return ResoluteRule::TO_INT_LOW;
    if (r == "/def") return ResoluteRule::DIVIDE_DEF;
    if (r == "poly+") return ResoluteRule::POLY_PLUS;
    if (r == "poly*") return ResoluteRule::POLY_MUL;
    if (r == "to_real-def") return ResoluteRule::TO_REAL_DEF;
    if (r == "div-low") return ResoluteRule::DIV_LOW;
    if (r == "div-high") return ResoluteRule::DIV_HIGH;
    if (r == "mod-def") return ResoluteRule::MOD_DEF;
    if (r == "Nonlinear") return ResoluteRule::ORACLE;
    if (la && !la->entries().empty()) return ResoluteRule::FARKAS;
    return ResoluteRule::FARKAS;
}

ResoluteRule classify_cc(Theory& th, const CCAnnotation* cc, const std::vector<Literal>& lits) {
    const std::string& r = cc->rule();
    if (cc->kind() == CCAnnotation::Kind::Array) {
        if (r == "selectOverStore") {
            for (Literal l : lits) {
                if (l.is_negated()) continue;
                Term *a = nullptr, *b = nullptr;
                if (!is_eq_pair(l.get_smt_formula(th), a, b)) continue;
                auto is_ss1 = [&](Term* sel, Term* val) {
                    Term *arr = nullptr, *idx = nullptr, *sb = nullptr, *si = nullptr, *sv = nullptr;
                    return is_select_term(sel, arr, idx) && is_store_term(arr, sb, si, sv) && sv == val;
                };
                if (lits.size() == 1 && (is_ss1(a, b) || is_ss1(b, a))) return ResoluteRule::SELECTSTORE1;
                bool has_neg_eq = false;
                for (Literal l2 : lits) {
                    if (l2.is_negated()) {
                        Term *x = nullptr, *y = nullptr;
                        if (is_eq_pair(l2.get_smt_formula(th), x, y)) { has_neg_eq = true; break; }
                    }
                }
                if (has_neg_eq && (is_ss1(a, b) || is_ss1(b, a))) return ResoluteRule::SELECTSTORE1;
                bool as = a->is_application() && a->as_app()->function()->name() == smtlib::SELECT;
                bool bs = b->is_application() && b->as_app()->function()->name() == smtlib::SELECT;
                if (as && bs) return ResoluteRule::SELECTSTORE2;
                if (as || bs) return ResoluteRule::SELECTSTORE1;
            }
            return ResoluteRule::SELECTSTORE1;
        }
        if (r == "constArray" || r == "constArrayEq") return ResoluteRule::CONST;
        if (r == "constStoreEq") return ResoluteRule::CONST_WEAKEQ;
        if (r == "readOverWeakEQ") return ResoluteRule::READ_OVER_WEAKEQ;
        if (r == "readConstWeakEQ") return ResoluteRule::READ_CONST_WEAKEQ;
        if (r == "weakeqExt") return ResoluteRule::WEAKEQ_EXT;
        if (r == "extDiff" || r == "extStore1") return ResoluteRule::EXTDIFF;
        return ResoluteRule::ORACLE;
    }
    if (cc->kind() == CCAnnotation::Kind::DataType) {
        if (r == "dtProject" || r == "dt-project") return ResoluteRule::DT_PROJECT;
        if (r == "dtInject" || r == "dt-cons" || r == "dtDistinct") return ResoluteRule::DT_CONS;
        if (r == "dtTester" || r == "dt-test+") {
            for (Literal l : lits) {
                Term* f = l.get_smt_formula(th);
                bool neg = false; Term* atom = strip_neg(f, neg);
                if (neg && atom && atom->is_application() && atom->as_app()->function()->is_tester()) {
                    return ResoluteRule::DT_TEST_MINUS;
                }
                Term *a = nullptr, *b = nullptr;
                if (!neg && is_eq_pair(atom, a, b)) {
                    auto is_t = [](Term* t) { return t && t->is_application() && t->as_app()->function()->is_tester(); };
                    if ((a == th.false_term() && is_t(b)) || (b == th.false_term() && is_t(a))) {
                        return ResoluteRule::DT_TEST_MINUS;
                    }
                }
            }
            return ResoluteRule::DT_TEST_PLUS;
        }
        if (r == "dt-test-") return ResoluteRule::DT_TEST_MINUS;
        if (r == "dtExhaust" || r == "dt-exhaust") return ResoluteRule::DT_EXHAUST;
        if (r == "dtAcyclic" || r == "dt-acyclic") return ResoluteRule::DT_ACYCLIC;
        if (r == "dtMatch" || r == "dt-match") return ResoluteRule::DT_MATCH;
        return ResoluteRule::DT_CONS;
    }
    if (r == "refl") return ResoluteRule::REFL;
    if (r == "symm") return ResoluteRule::SYMM;
    if (r == "trans") return ResoluteRule::TRANS;
    return ResoluteRule::CONG;
}

std::string build_farkas_coeff_string(Theory& th, const std::vector<Literal>& lits, const LAAnnotation* la) {
    if (!la || la->entries().empty() || lits.empty()) return {};
    std::unordered_map<Literal, Rational, LiteralHash> cmap;
    for (const auto& e : la->entries()) {
        Rational c = e.coeff;
        // Align LAEquality multiplier sign/scale with normalized SMT `(lhs - rhs)` orientation!
        if (e.lit.get_atom() && e.lit.get_atom()->kind() == AtomKind::LAEquality) {
            auto* eq = static_cast<LAEquality*>(e.lit.get_atom());
            if (!eq->smt_scale().is_zero()) {
                c = c.div(eq->smt_scale());
            } else {
                Term *lhs = nullptr, *rhs = nullptr;
                if (is_eq_pair(eq->smt_term(), lhs, rhs)) {
                    SMTAffineTerm smt_diff = SMTAffineTerm::from_term(lhs);
                    smt_diff.add(Rational::mone(), SMTAffineTerm::from_term(rhs));
                    if (eq->var() && !eq->var()->is_slack && eq->var()->term) {
                        auto it = smt_diff.summands().find_ptr(eq->var()->term);
                        if (!it || it->is_zero()) return {};
                        c = c.div(*it);
                    } else {
                        return {};
                    }
                    if (rhs->id() < lhs->id()) c = c.negate();
                }
            }
        }
        auto [it, ins] = cmap.emplace(e.lit.negate(), c);
        if (!ins) it->second = it->second.add(c);
    }
    std::string out;
    for (size_t i = 0; i < lits.size(); ++i) {
        auto it = cmap.find(lits[i]);
        if (it == cmap.end()) return {}; // incomplete mapping: omit explicit vector
        if (i > 0) out.push_back(',');
        out += it->second.to_string();
    }
    return out;
}

} // namespace

std::string_view resolute_rule_name(ResoluteRule rule) noexcept {
    for (const auto& m : kRuleTable) {
        if (m.rule == rule) return m.name;
    }
    return ":oracle";
}

bool parse_resolute_rule(std::string_view name, ResoluteRule& out_rule) noexcept {
    for (const auto& m : kRuleTable) {
        if (m.name == name) {
            out_rule = m.rule;
            return true;
        }
    }
    return false;
}

bool is_known_resolute_rule(std::string_view name) noexcept {
    ResoluteRule dummy;
    return parse_resolute_rule(name, dummy);
}

const std::vector<std::string_view>& all_resolute_rule_names() {
    static const std::vector<std::string_view> names = []() {
        std::vector<std::string_view> v;
        v.reserve(sizeof(kRuleTable) / sizeof(kRuleTable[0]));
        for (const auto& m : kRuleTable) v.push_back(m.name);
        return v;
    }();
    return names;
}

Term* build_resolute_leaf_term(Theory& th,
                               int leaf_kind,
                               const IAnnotation* annot,
                               const std::vector<Literal>& lits,
                               const std::vector<Literal>& orig_lits,
                               FunctionSymbol* assume_fn,
                               FunctionSymbol* axiom_fn,
                               FunctionSymbol* oracle_fn) {
    const auto& use_lits = orig_lits.empty() ? lits : orig_lits;
    Term* ct = clause_lits_to_term(th, use_lits);

    if (leaf_kind == LeafNode::ASSERTED || leaf_kind == LeafNode::ASSUMPTION) {
        return th.term(assume_fn, ct);
    }

    ResoluteRule rule = ResoluteRule::ORACLE;
    std::string param;

    if (leaf_kind == LeafNode::TAUTOLOGY) {
        std::string rn = annot ? annot->to_string() : "or+";
        if (rn == "EQ") {
            if (check_tautology_clause(th, extract_clause_lits(th, ct))) rule = ResoluteRule::NOT_PLUS;
            else rule = ResoluteRule::CONG;
        } else if (rn == "linarShare") {
            rule = ResoluteRule::ORACLE;
        } else {
            rule = classify_tautology(rn);
            if (rule == ResoluteRule::NOT_PLUS && rn != "not+" && rn != "excludedMiddle" &&
                !check_tautology_clause(th, extract_clause_lits(th, ct))) {
                rule = ResoluteRule::OR_PLUS;
            }
        }
    } else if (annot && annot->is_la()) {
        const auto* la = static_cast<const LAAnnotation*>(annot);
        rule = classify_la(la->rule(), la);
        if (rule == ResoluteRule::FARKAS) {
            param = build_farkas_coeff_string(th, use_lits, la);
        }
    } else if (annot && annot->is_cc()) {
        const auto* cc = static_cast<const CCAnnotation*>(annot);
        rule = classify_cc(th, cc, use_lits);
    } else if (annot) {
        std::string rn = annot->to_string();
        if (rn == "EQ") {
            if (check_tautology_clause(th, extract_clause_lits(th, ct))) rule = ResoluteRule::NOT_PLUS;
            else rule = ResoluteRule::CONG;
        } else if (rn == "true") {
            rule = ResoluteRule::TRUE_PLUS;
        } else if (rn == "excludedMiddle") {
            rule = ResoluteRule::NOT_PLUS;
        } else if (rn == "divisibleLCM") {
            rule = ResoluteRule::DIVISIBLE_LCM;
        } else if (!parse_resolute_rule(rn, rule) && !parse_resolute_rule(":" + rn, rule)) {
            rule = ResoluteRule::ORACLE;
        }
    }

    if (rule == ResoluteRule::ORACLE) {
        std::vector<Annotation> anns;
        Annotation a;
        a.key = th.intern_string(":oracle");
        if (annot) a.value = th.intern_string(annot->to_string());
        else a.value = std::monostate{};
        anns.push_back(a);
        return th.term(oracle_fn, th.annotated_term(anns, ct));
    }

    std::vector<Annotation> anns;
    Annotation a;
    a.key = th.intern_string(resolute_rule_name(rule));
    if (!param.empty()) a.value = th.intern_string(param);
    else a.value = std::monostate{};
    anns.push_back(a);
    return th.term(axiom_fn, th.annotated_term(anns, ct));
}

bool ResoluteChecker::check_conclusion(Theory& th,
                                       Term* proof_term,
                                       std::vector<Term*>& out_conclusion,
                                       std::string& out_error,
                                       ResoluteStats* out_stats,
                                       bool allow_oracle,
                                       const std::vector<std::pair<Term*, Term*>>* aux_defs,
                                       const std::vector<Term*>* asserted_terms) {
    out_conclusion.clear();
    if (!proof_term) {
        out_error = "Null Resolute proof term";
        return false;
    }
    if (out_stats) *out_stats = ResoluteStats{};

    std::unordered_set<Term*, TermPtrHash, TermPtrEq> allowed_assumes;
    if (asserted_terms) {
        for (Term* t : *asserted_terms) {
            if (!t) continue;
            allowed_assumes.insert(unwrap_annot(t));
            allowed_assumes.insert(norm_lit_term(th, t));
        }
    }

    auto is_reserved_meta_name = [](std::string_view name) {
        return name == "true" || name == "false" || name == "not" || name == "and" ||
               name == "or" || name == "xor" || name == "=>" || name == "=" ||
               name == "distinct" || name == "ite" || name == "+" || name == "-" ||
               name == "*" || name == "/" || name == "div" || name == "mod" ||
               name == "<" || name == "<=" || name == ">" || name == ">=" ||
               name == "select" || name == "store" || name == "to_real" || name == "to_int";
    };

    std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> memo;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> leaf_raw;
    std::unordered_map<Term*, bool, TermPtrHash, TermPtrEq> has_assume;
    std::unordered_set<std::string> meta_fun_defs;
    auto unwrap_meta = [&](Term* t, bool record_defs) -> Term* {
        // Unwrap annotations (including :define-fun / :refine-fun / :declare-fun)
        // and reject duplicate named defs or shadowing of built-in symbols on first visit.
        while (t && t->is_annotated()) {
            if (record_defs) {
                for (const auto& an : t->as_annot()->annotations()) {
                    if ((an.key == ":define-fun" || an.key == ":refine-fun") &&
                        std::holds_alternative<std::string_view>(an.value)) {
                        std::string fn_name(std::get<std::string_view>(an.value));
                        if (!fn_name.empty()) {
                            if (is_reserved_meta_name(fn_name)) {
                                out_error = std::string(an.key) + " attempts to shadow built-in symbol: " + fn_name;
                                return nullptr;
                            }
                            if (!meta_fun_defs.insert(fn_name).second) {
                                out_error = "Duplicate " + std::string(an.key) + " definition: " + fn_name;
                                return nullptr;
                            }
                        }
                    }
                }
            }
            t = t->as_annot()->subterm();
        }
        return t;
    };
    struct Frame { Term* node; bool post; };
    std::vector<Frame> st{{proof_term, false}};

    while (!st.empty()) {
        auto [node, post] = st.back();
        st.pop_back();
        if (!node || memo.count(node)) continue;
        Term* raw = unwrap_meta(node, !post);
        if (!raw) return false;
        if (!raw->is_application()) {
            out_error = "Malformed Resolute proof node (expected application)";
            return false;
        }
        auto* app = raw->as_app();
        std::string_view fn = app->function()->name();

        if (fn == "assume") {
            if (app->num_params() != 1) {
                out_error = "`assume` expects exactly 1 argument";
                return false;
            }
            if (asserted_terms) {
                Term* a_raw = unwrap_annot(app->param(0));
                Term* a_norm = norm_lit_term(th, app->param(0));
                if (!allowed_assumes.count(a_raw) && !allowed_assumes.count(a_norm)) {
                    out_error = "Resolute `assume` does not match any asserted formula";
                    return false;
                }
            }
            if (out_stats) { ++out_stats->total_nodes; ++out_stats->assume_steps; }
            has_assume[node] = true;
            leaf_raw[node] = norm_lit_term(th, app->param(0));
            memo[node] = extract_clause_lits(th, app->param(0));
            continue;
        }

        if (fn == "axiom" || fn == "oracle") {
            if (app->num_params() != 1) {
                out_error = "`" + std::string(fn) + "` expects exactly 1 argument";
                return false;
            }
            if (out_stats) ++out_stats->total_nodes;
            Term* arg = app->param(0);
            ResoluteRule rule = (fn == "oracle") ? ResoluteRule::ORACLE : ResoluteRule::AXIOM;
            std::string param;
            if (arg->is_annotated()) {
                for (const auto& an : arg->as_annot()->annotations()) {
                    if (parse_resolute_rule(an.key, rule)) {
                        if (std::holds_alternative<std::string_view>(an.value)) {
                            param = std::string(std::get<std::string_view>(an.value));
                        }
                        break;
                    }
                    out_error = "Unknown Resolute rule annotation: " + std::string(an.key);
                    return false;
                }
            } else if (fn == "axiom") {
                out_error = "`axiom` node missing Resolute rule annotation";
                return false;
            }
            leaf_raw[node] = norm_lit_term(th, arg);
            std::vector<Term*> lits = extract_clause_lits(th, arg);
            bool need_raw_lits = (rule == ResoluteRule::FORALL_PLUS || rule == ResoluteRule::FORALL_MINUS ||
                                  rule == ResoluteRule::EXISTS_PLUS || rule == ResoluteRule::EXISTS_MINUS);
            if (need_raw_lits) {
                std::vector<Term*> raw_lits = extract_raw_clause_lits(arg);
                if (!verify_axiom(th, rule, param, raw_lits, out_error, out_stats, allow_oracle, aux_defs)) {
                    return false;
                }
            } else if (!verify_axiom(th, rule, param, lits, out_error, out_stats, allow_oracle, aux_defs)) {
                return false;
            }
            has_assume[node] = false;
            memo[node] = std::move(lits);
            continue;
        }

        if (fn == "res") {
            if (app->num_params() != 3) {
                out_error = "`res` expects 3 arguments (pivot, p1, p2)";
                return false;
            }
            Term* p1 = app->param(1);
            Term* p2 = app->param(2);
            if (!post) {
                st.push_back({node, true});
                if (!memo.count(p1)) st.push_back({p1, false});
                if (!memo.count(p2)) st.push_back({p2, false});
                continue;
            }
            if (out_stats) { ++out_stats->total_nodes; ++out_stats->res_steps; }
            Term* piv = norm_lit_term(th, app->param(0));
            Term* npiv = negate_norm_lit(th, app->param(0));
            const auto& c1 = memo[p1];
            const auto& c2 = memo[p2];
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> s1(c1.begin(), c1.end());
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> s2(c2.begin(), c2.end());
            auto rl1_it = leaf_raw.find(p1);
            auto rl2_it = leaf_raw.find(p2);
            Term* rl1 = (rl1_it != leaf_raw.end()) ? rl1_it->second : nullptr;
            Term* rl2 = (rl2_it != leaf_raw.end()) ? rl2_it->second : nullptr;
            bool dir1 = s1.count(piv) && s2.count(npiv);
            bool dir2 = s1.count(npiv) && s2.count(piv);
            bool use_u1 = false, use_u2 = false;
            if (!dir1 && !dir2) {
                if ((s1.count(piv) || rl1 == piv) && (s2.count(npiv) || rl2 == npiv)) {
                    dir1 = true; use_u1 = !s1.count(piv); use_u2 = !s2.count(npiv);
                } else if ((s1.count(npiv) || rl1 == npiv) && (s2.count(piv) || rl2 == piv)) {
                    dir2 = true; use_u1 = !s1.count(npiv); use_u2 = !s2.count(piv);
                }
            }
            if (!dir1 && !dir2) {
                out_error = "Resolute `res` step pivot not complementary across premises";
                return false;
            }
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> out;
            Term* drop1 = dir1 ? piv : npiv;
            Term* drop2 = dir1 ? npiv : piv;
            if (!use_u1) {
                for (Term* l : c1) if (l != drop1) out.insert(l);
            }
            if (!use_u2) {
                for (Term* l : c2) if (l != drop2) out.insert(l);
            }
            has_assume[node] = has_assume[p1] || has_assume[p2];
            memo[node].assign(out.begin(), out.end());
            continue;
        }

        if (fn == "quant") {
            if (app->num_params() != 3) {
                out_error = "`quant` expects 3 arguments (orig_q, simp_q, body_eq_pf)";
                return false;
            }
            Term* orig_t = unwrap_annot(app->param(0));
            Term* simp_t = unwrap_annot(app->param(1));
            Term* sub_pf = app->param(2);
            if (!post) {
                st.push_back({node, true});
                if (!memo.count(sub_pf)) st.push_back({sub_pf, false});
                continue;
            }
            if (out_stats) ++out_stats->total_nodes;
            if (!orig_t || !simp_t || !orig_t->is_quantified() || !simp_t->is_quantified()) {
                out_error = "`quant` expects quantified formulas as first two arguments";
                return false;
            }
            if (has_assume[sub_pf]) {
                out_error = "`quant` body equivalence proof must not depend on `assume` steps";
                return false;
            }
            auto* oq = orig_t->as_quant();
            auto* sq = simp_t->as_quant();
            if (oq->quantifier() != sq->quantifier() ||
                oq->variables().size() != sq->variables().size()) {
                out_error = "`quant` binder mismatch";
                return false;
            }
            for (size_t i = 0; i < oq->variables().size(); ++i) {
                if (oq->variables()[i]->sort()->real_sort() != sq->variables()[i]->sort()->real_sort()) {
                    out_error = "`quant` variable sort mismatch";
                    return false;
                }
            }
            const auto& sc = memo[sub_pf];
            Term *lhs = nullptr, *rhs = nullptr;
            if (sc.size() != 1 || !is_eq_pair(sc[0], lhs, rhs)) {
                out_error = "`quant` premise must prove a unit equality";
                return false;
            }
            Term* o_body = oq->subformula();
            Term* s_body = sq->subformula();
            auto match_bodies = [&](Term* l, Term* r) -> bool {
                if (r != s_body) return false;
                if (l == o_body) {
                    for (size_t i = 0; i < oq->variables().size(); ++i) {
                        if (oq->variables()[i] != sq->variables()[i]) return false;
                    }
                    return true;
                }
                std::unordered_map<TermVariable*, Term*> rename;
                for (size_t i = 0; i < oq->variables().size(); ++i) {
                    if (oq->variables()[i] != sq->variables()[i]) rename[oq->variables()[i]] = sq->variables()[i];
                }
                return !rename.empty() && substitute_term(th, o_body, rename) == l;
            };
            if (!match_bodies(lhs, rhs) && !match_bodies(rhs, lhs)) {
                out_error = "`quant` premise equality does not match quantifier bodies";
                return false;
            }
            has_assume[node] = false;
            Term* eq_q = norm_lit_term(th, th.term(th.get_equals_fun(th.bool_sort()), oq, sq));
            leaf_raw[node] = eq_q;
            memo[node] = {eq_q};
            continue;
        }

        if (fn == "choose") {
            if (app->num_params() < 1) {
                out_error = "`choose` expects at least 1 argument";
                return false;
            }
            if (out_stats) ++out_stats->total_nodes;
            has_assume[node] = false;
            leaf_raw[node] = norm_lit_term(th, app->param(0));
            memo[node] = extract_clause_lits(th, app->param(0));
            continue;
        }

        out_error = "Unknown Resolute proof operator: " + std::string(fn);
        return false;
    }

    auto it = memo.find(proof_term);
    if (it == memo.end()) {
        out_error = "Resolute proof root was not evaluated";
        return false;
    }
    out_conclusion = it->second;
    return true;
}

bool ResoluteChecker::check(Theory& th,
                            Term* proof_term,
                            std::string& out_error,
                            ResoluteStats* out_stats,
                            bool allow_oracle,
                            const std::vector<std::pair<Term*, Term*>>* aux_defs,
                            const std::vector<Term*>* asserted_terms) {
    std::vector<Term*> conclusion;
    if (!check_conclusion(th, proof_term, conclusion, out_error, out_stats, allow_oracle, aux_defs, asserted_terms)) {
        return false;
    }
    if (!conclusion.empty()) {
        out_error = "Resolute proof root does not derive the empty clause (false)";
        return false;
    }
    return true;
}

} // namespace helix
