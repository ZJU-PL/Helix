#include "logic/logics.hpp"
#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/sort.hpp"
#include "logic/theory.hpp"
#include "option/option_map.hpp"
#include "smtlib2/helix_solver.hpp"
#include "smtlib2/portfolio_driver.hpp"
#include "smtlib2/smtlib2_parser.hpp"
#include "theory/strings/periodic_rewriter.hpp"
#include "theory/strings/sft_solver.hpp"
#include "theory/strings/string_reductions.hpp"
#include "theory/strings/string_rewriter.hpp"
#include "theory/strings/symbolic_derive.hpp"
#include "theory/strings/unicode_string.hpp"
#include "util/logger.hpp"

#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>

using namespace helix;
using namespace helix::strings;

namespace {
void chk(bool cond, const char* msg) {
    if (!cond) {
        std::cerr << "FAIL test_strings: " << msg << "\n";
        std::abort();
    }
}

void chk_s(bool cond, const std::string& msg) {
    if (!cond) {
        std::cerr << "FAIL test_strings: " << msg << "\n";
        std::abort();
    }
}

std::string trim(std::string s) {
    while (!s.empty() && (s.back() == '\n' || s.back() == '\r' || s.back() == ' ')) s.pop_back();
    size_t i = 0;
    while (i < s.size() && (s[i] == '\n' || s[i] == '\r' || s[i] == ' ')) ++i;
    return s.substr(i);
}

// Simulate the SMT-LIB lexer unquoting a quoted string literal ("..." with "" -> ").
std::string unquote_smtlib(std::string_view quoted) {
    chk_s(quoted.size() >= 2 && quoted.front() == '"' && quoted.back() == '"',
          "expected quoted string literal, got: " + std::string(quoted));
    std::string body;
    for (size_t i = 1; i + 1 < quoted.size(); ++i) {
        if (quoted[i] == '"' && i + 2 < quoted.size() && quoted[i + 1] == '"') {
            body.push_back('"');
            ++i;
        } else {
            body.push_back(quoted[i]);
        }
    }
    return body;
}

// =========================================================================
// Phase 0.1: Unicode UString, SMT-LIB 2.6 Escape Codec, Bijective UTF-8
// =========================================================================
void test_unicode_string_and_codec() {
    // 1. Constants & predicates
    chk(kMaxCodePoint == 0x2FFFFu, "kMaxCodePoint == 0x2FFFF");
    chk(kAlphabetSize == 196608u, "kAlphabetSize == 196608");
    chk(is_valid_codepoint(0u), "0 valid");
    chk(is_valid_codepoint(0x2FFFFu), "0x2FFFF valid");
    chk(!is_valid_codepoint(0x30000u), "0x30000 invalid");
    chk(is_ascii_digit('0') && is_ascii_digit('9') && !is_ascii_digit('/') && !is_ascii_digit(':'),
        "is_ascii_digit");

    // 2. SMT-LIB 2.6 \uXXXX and \u{h1..h5} decoding
    {
        chk(decode_smtlib_string("").empty(), "empty decode");
        chk(decode_smtlib_string("hello") == UString::from_ascii("hello"), "plain ASCII");

        // \uXXXX (exact 4 hex digits)
        UString s4 = decode_smtlib_string("\\u0000\\u0041\\u007f\\u00ff\\u03b1\\ud800\\udfff\\uffff");
        std::vector<uint32_t> exp4 = {0x0000, 0x0041, 0x007F, 0x00FF, 0x03B1, 0xD800, 0xDFFF, 0xFFFF};
        chk(s4.codepoints() == exp4, "\\uXXXX decoding incl. NUL & surrogates");

        // \u{h1..h5} (1..5 hex digits, up to 0x2FFFF, uppercase & lowercase, leading zeros)
        UString sbrace = decode_smtlib_string(
            "\\u{0}\\u{a}\\u{41}\\u{00042}\\u{7E}\\u{100}\\u{ffff}\\u{10000}\\u{1f600}\\u{2FFFF}");
        std::vector<uint32_t> expb = {
            0x0, 0xA, 0x41, 0x42, 0x7E, 0x100, 0xFFFF, 0x10000, 0x1F600, 0x2FFFF};
        chk(sbrace.codepoints() == expb, "\\u{h1..h5} decoding");

        // Invalid / malformed / out-of-range escapes MUST be preserved literally per SMT-LIB 2.6
        for (std::string_view lit : {
                 std::string_view("\\u{30000}"),
                 std::string_view("\\u{100000}"),
                 std::string_view("\\u{000041}"),  // 6 hex digits -> invalid
                 std::string_view("\\u{}"),
                 std::string_view("\\u{xyz}"),
                 std::string_view("\\u{41"),       // unclosed brace
                 std::string_view("\\u123"),       // only 3 hex digits
                 std::string_view("\\u123g"),      // non-hex 4th digit
                 std::string_view("\\n\\t\\r"),
                 std::string_view("\\"),
                 std::string_view("abc\\"),
             }) {
            UString dec = decode_smtlib_string(lit);
            chk_s(dec == UString::from_ascii(lit),
                  "invalid escape must stay literal: " + std::string(lit));
        }

        // Backslash before valid escape: "\\u0041" -> literal '\' followed by 'A'
        UString dbl = decode_smtlib_string("\\\\u0041");
        std::vector<uint32_t> exp_dbl = {'\\', 'A'};
        chk(dbl.codepoints() == exp_dbl, "\\\\u0041 -> literal backslash + A");
    }

    // 3. Round-trip encode_smtlib_string -> unquote -> decode_smtlib_string == identity
    {
        std::vector<UString> samples = {
            UString{},
            UString::from_ascii("hello world!"),
            UString::from_ascii("a\"b\"\"c"),
            UString::from_ascii("\\u0041\\u{42}\\n\\"),
            UString(std::vector<uint32_t>{0x0, 0x1, 0x1F, 0x20, 0x22, 0x5C, 0x7E, 0x7F, 0x80}),
            UString(std::vector<uint32_t>{0x7FF, 0x800, 0xD7FF, 0xD800, 0xDBFF, 0xDC00, 0xDFFF, 0xE000}),
            UString(std::vector<uint32_t>{0xFFFF, 0x10000, 0x1F600, 0x20000, 0x2FFFF}),
        };
        for (const UString& s : samples) {
            std::string enc = encode_smtlib_string(s);
            UString dec = decode_smtlib_string(unquote_smtlib(enc));
            chk_s(dec == s, "SMT-LIB roundtrip failed for encoded: " + enc);

            std::string u8 = to_utf8(s);
            UString from_u8 = from_utf8(u8);
            chk_s(from_u8 == s, "UTF-8 roundtrip failed for encoded: " + enc);
        }

        // Check exact encoding of quote and backslash
        chk(encode_smtlib_string(UString::from_ascii("a\"b")) == "\"a\"\"b\"",
            "quote doubled in SMT-LIB encoding");
        std::string enc_bs = encode_smtlib_string(UString::from_ascii("\\u0041"));
        chk(decode_smtlib_string(unquote_smtlib(enc_bs)) == UString::from_ascii("\\u0041"),
            "literal \\u0041 survives encode->decode without turning into A");
    }

    // 4. UString operations
    {
        UString a = UString::from_ascii("abracadabra");
        UString b = UString::from_ascii("abra");
        UString e;
        chk(a.size() == 11 && a.length() == 11 && !a.empty(), "size/length");
        chk(a.starts_with(b) && a.ends_with(b) && a.starts_with(e) && a.ends_with(e), "starts/ends_with");
        chk(a.contains(UString::from_ascii("cada")) && a.contains(e) && !a.contains(UString::from_ascii("xyz")),
            "contains");
        chk(a.find(b, 0) == std::optional<size_t>(0), "find 0");
        chk(a.find(b, 1) == std::optional<size_t>(7), "find 1");
        chk(a.find(b, 8) == std::nullopt, "find 8 none");
        chk(a.find(e, 5) == std::optional<size_t>(5), "find empty in bounds");
        chk(a.find(e, 11) == std::optional<size_t>(11), "find empty at end");
        chk(a.find(e, 12) == std::nullopt, "find empty out of bounds");
        chk(a.rfind(b) == std::optional<size_t>(7), "rfind");
        chk(a.substr(4, 3) == UString::from_ascii("cad"), "substr");
        chk(a.prefix(4) == b && a.suffix(4) == b, "prefix/suffix");
        chk(a.replace_first(b, UString::from_ascii("X")) == UString::from_ascii("Xcadabra"), "replace_first");
        chk(a.replace_first(e, UString::from_ascii("Z")) == UString::from_ascii("Zabracadabra"),
            "replace_first empty prepends");
        chk(a.replace_all(b, UString::from_ascii("X")) == UString::from_ascii("XcadX"), "replace_all");
        chk(a.replace_all(e, UString::from_ascii("Z")) == a, "replace_all empty is identity");
        chk(a.common_prefix_len(UString::from_ascii("abx")) == 2, "common_prefix_len");
        chk(a.common_suffix_len(UString::from_ascii("xbra")) == 3, "common_suffix_len");
        chk(b + UString::from_ascii("cad") + b == a, "concat");
        chk(UString::from_ascii("ab") < UString::from_ascii("abc"), "lex order");

        std::unordered_set<UString> set;
        set.insert(a);
        set.insert(b);
        chk(set.size() == 2 && set.count(a) == 1, "std::hash<UString>");
    }

    std::cout << "[PASS] test_unicode_string_and_codec\n";
}

// =========================================================================
// Phase 0.2: CharSet Interval Algebra & Minterm Partitioning
// =========================================================================
void test_charset_and_minterms() {
    CharSet emp = CharSet::empty_set();
    CharSet all = CharSet::full();

    chk(emp.empty() && !emp.is_full() && emp.size() == 0 && !emp.min_char().has_value() &&
            !emp.max_char().has_value(),
        "empty CharSet");
    chk(!all.empty() && all.is_full() && all.size() == kAlphabetSize, "full CharSet");
    chk(all.min_char() == std::optional<uint32_t>(0u), "full min");
    chk(all.max_char() == std::optional<uint32_t>(kMaxCodePoint), "full max");
    chk(all.nth_char(0) == std::optional<uint32_t>(0u), "full nth 0");
    chk(all.nth_char(kMaxCodePoint) == std::optional<uint32_t>(kMaxCodePoint), "full nth max");
    chk(!all.nth_char(kAlphabetSize).has_value(), "full nth OOB");
    chk(emp.complement() == all && all.complement() == emp, "complement of empty/full");

    // Range & normalization
    chk(CharSet::range('z', 'a').empty(), "inverted range is empty");
    CharSet az = CharSet::range('a', 'z');
    CharSet digits = CharSet::range('0', '9');
    CharSet hex_low = CharSet::range('a', 'f');
    chk(az.size() == 26 && az.contains('a') && az.contains('z') && !az.contains('A'), "a..z");
    chk(hex_low.is_subset_of(az) && !az.is_subset_of(hex_low), "subset");
    chk(az.intersects(hex_low) && !az.intersects(digits), "intersects");

    // Merging adjacent and overlapping intervals
    CharSet merged = CharSet::from_intervals({{10, 20}, {5, 9}, {15, 25}, {30, 30}, {31, 35}});
    chk(merged.intervals().size() == 2, "merged to 2 disjoint non-adjacent intervals");
    chk(merged.intervals()[0] == CharSet::Interval(5, 25), "merged[0] == [5,25]");
    chk(merged.intervals()[1] == CharSet::Interval(30, 35), "merged[1] == [30,35]");
    chk(merged.size() == 21 + 6, "merged size");
    chk(merged.nth_char(20) == std::optional<uint32_t>(25u), "nth_char end of interval 0");
    chk(merged.nth_char(21) == std::optional<uint32_t>(30u), "nth_char start of interval 1");

    // Boolean algebra & De Morgan
    CharSet u = az.unite(digits);
    chk(u.size() == 36, "unite disjoint");
    chk(u.intersect(az) == az && u.diff(az) == digits, "intersect/diff");
    chk(az.unite(hex_low) == az && az.intersect(hex_low) == hex_low, "overlapping unite/intersect");
    chk(u.complement().complement() == u, "double complement");
    chk(u.complement() == az.complement().intersect(digits.complement()), "De Morgan 1");
    chk(az.intersect(hex_low).complement() == az.complement().unite(hex_low.complement()), "De Morgan 2");

    // Boundary singletons
    CharSet zero = CharSet::singleton(0u);
    CharSet top = CharSet::singleton(kMaxCodePoint);
    chk(zero.is_singleton() && zero.complement().min_char() == std::optional<uint32_t>(1u), "zero complement");
    chk(top.is_singleton() && top.complement().max_char() == std::optional<uint32_t>(kMaxCodePoint - 1u),
        "top complement");

    // Minterm partitioning invariants
    auto verify_minterms = [](const std::vector<CharSet>& inputs, const char* label) {
        auto mts = CharSet::partition_minterms(inputs);
        chk_s(!mts.empty(), std::string("minterms non-empty: ") + label);
        CharSet acc = CharSet::empty_set();
        uint64_t total_sz = 0;
        for (size_t i = 0; i < mts.size(); ++i) {
            chk_s(!mts[i].empty(), std::string("minterm non-empty: ") + label);
            total_sz += mts[i].size();
            for (size_t j = i + 1; j < mts.size(); ++j) {
                chk_s(!mts[i].intersects(mts[j]), std::string("minterms disjoint: ") + label);
            }
            for (const CharSet& s : inputs) {
                bool sub = mts[i].is_subset_of(s);
                bool disj = !mts[i].intersects(s);
                chk_s(sub != disj, std::string("minterm respects input set: ") + label);
            }
            acc = acc.unite(mts[i]);
        }
        chk_s(acc.is_full() && total_sz == kAlphabetSize, std::string("minterms cover full alphabet: ") + label);
        return mts.size();
    };

    chk(verify_minterms({}, "empty inputs") == 1, "empty inputs -> 1 minterm (full)");
    chk(verify_minterms({emp, all}, "emp+all") == 1, "emp+all -> 1 minterm");
    chk(verify_minterms({az}, "single range") == 2, "single range -> 2 minterms");
    verify_minterms({az, CharSet::range('m', 'z'), digits.unite(hex_low), zero, top}, "complex overlapping");

    std::unordered_set<CharSet> cs_set;
    cs_set.insert(az);
    cs_set.insert(digits);
    chk(cs_set.size() == 2, "std::hash<CharSet>");

    std::cout << "[PASS] test_charset_and_minterms\n";
}

// =========================================================================
// Phase 0.3: SMT-LIB 2.6 Parsing, Printing, Strict Logic, Options
// =========================================================================
void test_phase0_smtlib_parsing_printing_and_logics() {
    // 1. Options default values and setters
    {
        struct NullLog : LogProxy {
            void log(int, const std::string&) override {}
        } log;
        OptionMap opts(log);
        chk(opts.strings_exp() == true, ":strings-exp default true");
        chk(opts.strings_parikh() == true, ":strings-parikh default true");
        chk(opts.strings_periodic() == true, ":strings-periodic default true");
        chk(opts.strings_len_abs() == true, ":strings-len-abs default true");
        chk(opts.strings_split_limit() == 5000, ":strings-split-limit default 5000");

        opts.set_from_string(":strings-periodic", "false");
        opts.set_from_string(":strings-len-abs", "false");
        opts.set_from_string(":strings-parikh", "false");
        opts.set_from_string(":strings-split-limit", "1234");
        chk(!opts.strings_periodic() && !opts.strings_len_abs() && !opts.strings_parikh(),
            "strings bool options toggled");
        chk(opts.strings_split_limit() == 1234, ":strings-split-limit updated");
    }

    // 2. Logic support flags
    for (const char* lg : {"QF_S", "QF_SLIA", "QF_SNIA", "QF_UFS", "QF_UFSLIA", "QF_AUFSLIA", "S", "SLIA", "ALL"}) {
        chk_s(Logics::value_of(lg).is_supported_by_helix(),
              std::string("logic should be supported: ") + lg);
    }

    // 3. Term literal decoding + print_term roundtrip via Theory
    {
        Theory th(Logics::value_of("QF_S"));
        chk(th.string_sort()->is_string_sort(), "string_sort()");
        chk(th.reglan_sort()->is_reglan_sort(), "reglan_sort()");

        ConstantTerm* t1 = th.string_lit_from_smtlib("\\u0041\\u{42}C");
        ConstantTerm* t2 = th.string_lit_from_smtlib("ABC");
        chk(t1 == t2, "\\u0041\\u{42}C and ABC hash-cons to the exact same ConstantTerm");

        ConstantTerm* t_uni = th.string_lit_from_smtlib("\\u0000\"\\u{5c}\\u{1f600}\\u{2ffff}");
        std::string printed = print_term::format_term(t_uni, false);
        UString reparsed = decode_smtlib_string(unquote_smtlib(printed));
        UString expected(std::vector<uint32_t>{0x0, '"', '\\', 0x1F600, 0x2FFFF});
        chk_s(reparsed == expected, "print_term roundtrip failed: printed=" + printed);
    }

    std::cout << "[PASS] test_phase0_smtlib_parsing_printing_and_logics\n";
}

bool contains_quantifier(const Term* t) {
    if (!t) return false;
    if (t->is_quantified()) return true;
    if (t->is_annotated()) return contains_quantifier(t->as_annot()->subterm());
    if (t->is_application()) {
        const auto* app = t->as_app();
        for (size_t i = 0; i < app->num_params(); ++i) {
            if (contains_quantifier(app->param(i))) return true;
        }
    } else if (t->is_let()) {
        const auto* lt = t->as_let();
        for (Term* v : lt->values()) {
            if (contains_quantifier(v)) return true;
        }
        return contains_quantifier(lt->subterm());
    }
    return false;
}

// =========================================================================
// Phase 1.1: Ground Constant Evaluation (SMT-LIB 2.6 Exact Boundary Semantics)
// =========================================================================
void test_phase1_ground_eval() {
    Theory th(Logics::value_of("QF_SLIA"));
    StringRewriter rw(th);

    auto S = [&](std::string_view smt) -> Term* { return th.string_lit_from_smtlib(smt); };
    auto I = [&](int64_t v) -> Term* { return rw.mk_int(v); };
    auto app1 = [&](std::string_view op, Term* a) -> Term* {
        Term* args[1] = {a};
        return th.term(op, args);
    };
    auto app2 = [&](std::string_view op, Term* a, Term* b) -> Term* {
        Term* args[2] = {a, b};
        return th.term(op, args);
    };
    auto app3 = [&](std::string_view op, Term* a, Term* b, Term* c) -> Term* {
        Term* args[3] = {a, b, c};
        return th.term(op, args);
    };
    auto expect_str = [&](Term* t, std::string_view exp_smt, const char* msg) {
        Term* r = rw.eval_ground(t);
        Term* e = S(exp_smt);
        chk_s(r != nullptr && r == e,
              std::string(msg) + ": got " + (r ? print_term::format_term(r, false) : "<null>") +
                  ", expected " + print_term::format_term(e, false));
    };
    auto expect_int = [&](Term* t, const BigInt& exp, const char* msg) {
        Term* r = rw.eval_ground(t);
        BigInt got;
        chk_s(r != nullptr && StringRewriter::extract_int_const(r, got) && got == exp,
              std::string(msg) + ": got " + (r ? print_term::format_term(r, false) : "<null>") +
                  ", expected " + exp.to_string());
    };
    auto expect_bool = [&](Term* t, bool exp, const char* msg) {
        Term* r = rw.eval_ground(t);
        Term* e = exp ? th.true_term() : th.false_term();
        chk_s(r == e, std::string(msg) + ": got " + (r ? print_term::format_term(r, false) : "<null>"));
    };

    // str.++ & str.len (including multi-byte Unicode codepoints)
    {
        Term* cat_args[3] = {S("ab"), S("\\u{1f600}"), S("\\u{2ffff}")};
        Term* cat = th.term(smtlib::STR_CONCAT, cat_args);
        expect_str(cat, "ab\\u{1f600}\\u{2ffff}", "str.++ unicode");
        expect_int(app1(smtlib::STR_LEN, S("")), BigInt(0), "len empty");
        expect_int(app1(smtlib::STR_LEN, S("ab\\u{1f600}\\u{0000}\\u{2ffff}")), BigInt(5),
                   "len unicode counts codepoints not bytes");
    }

    // str.< and str.<= (including chainable 3-arg and Unicode codepoint order)
    {
        expect_bool(app2(smtlib::STR_LT, S(""), S("a")), true, "\"\" < \"a\"");
        expect_bool(app2(smtlib::STR_LT, S("a"), S("a")), false, "\"a\" < \"a\"");
        expect_bool(app2(smtlib::STR_LEQ, S("a"), S("a")), true, "\"a\" <= \"a\"");
        expect_bool(app2(smtlib::STR_LT, S("B"), S("a")), true, "\"B\"(66) < \"a\"(97)");
        expect_bool(app2(smtlib::STR_LT, S("\\u{ffff}"), S("\\u{10000}")), true, "0xffff < 0x10000");
        expect_bool(app3(smtlib::STR_LT, S("a"), S("ab"), S("b")), true, "chainable str.< true");
        expect_bool(app3(smtlib::STR_LT, S("a"), S("b"), S("b")), false, "chainable str.< false");
        expect_bool(app3(smtlib::STR_LEQ, S("a"), S("a"), S("b")), true, "chainable str.<= true");
    }

    // str.at
    {
        expect_str(app2(smtlib::STR_AT, S("abc"), I(0)), "a", "at 0");
        expect_str(app2(smtlib::STR_AT, S("abc"), I(2)), "c", "at 2");
        expect_str(app2(smtlib::STR_AT, S("\\u{1f600}z"), I(0)), "\\u{1f600}", "at unicode 0");
        expect_str(app2(smtlib::STR_AT, S("abc"), I(-1)), "", "at -1 OOB");
        expect_str(app2(smtlib::STR_AT, S("abc"), I(3)), "", "at len OOB");
    }

    // str.substr
    {
        expect_str(app3(smtlib::STR_SUBSTR, S("abcdef"), I(2), I(3)), "cde", "substr normal");
        expect_str(app3(smtlib::STR_SUBSTR, S("abc"), I(1), I(99)), "bc", "substr clamped len");
        expect_str(app3(smtlib::STR_SUBSTR, S("abc"), I(-1), I(2)), "", "substr neg idx");
        expect_str(app3(smtlib::STR_SUBSTR, S("abc"), I(3), I(1)), "", "substr idx == len");
        expect_str(app3(smtlib::STR_SUBSTR, S("abc"), I(1), I(0)), "", "substr zero len");
        expect_str(app3(smtlib::STR_SUBSTR, S("abc"), I(1), I(-5)), "", "substr neg len");
    }

    // str.prefixof, str.suffixof, str.contains
    {
        expect_bool(app2(smtlib::STR_PREFIXOF, S(""), S("")), true, "prefix empty/empty");
        expect_bool(app2(smtlib::STR_PREFIXOF, S("ab"), S("abc")), true, "prefix true");
        expect_bool(app2(smtlib::STR_PREFIXOF, S("abcd"), S("abc")), false, "prefix longer");
        expect_bool(app2(smtlib::STR_SUFFIXOF, S("bc"), S("abc")), true, "suffix true");
        expect_bool(app2(smtlib::STR_SUFFIXOF, S("ab"), S("abc")), false, "suffix false");
        expect_bool(app2(smtlib::STR_CONTAINS, S("abc"), S("")), true, "contains empty");
        expect_bool(app2(smtlib::STR_CONTAINS, S("abc"), S("b")), true, "contains true");
        expect_bool(app2(smtlib::STR_CONTAINS, S("abc"), S("d")), false, "contains false");
    }

    // str.indexof (critical SMT-LIB 2.6 edge cases with empty needle & boundary i)
    {
        expect_int(app3(smtlib::STR_INDEXOF, S("ababa"), S("ba"), I(0)), BigInt(1), "indexof 0");
        expect_int(app3(smtlib::STR_INDEXOF, S("ababa"), S("ba"), I(2)), BigInt(3), "indexof 2");
        expect_int(app3(smtlib::STR_INDEXOF, S("ababa"), S("ba"), I(4)), BigInt(-1), "indexof not found");
        expect_int(app3(smtlib::STR_INDEXOF, S("abc"), S("a"), I(-1)), BigInt(-1), "indexof neg offset");
        expect_int(app3(smtlib::STR_INDEXOF, S("abc"), S(""), I(0)), BigInt(0), "indexof empty at 0");
        expect_int(app3(smtlib::STR_INDEXOF, S("abc"), S(""), I(3)), BigInt(3), "indexof empty at len");
        expect_int(app3(smtlib::STR_INDEXOF, S("abc"), S(""), I(4)), BigInt(-1), "indexof empty past len");
        expect_int(app3(smtlib::STR_INDEXOF, S("abc"), S(""), I(-1)), BigInt(-1), "indexof empty neg");
        expect_int(app3(smtlib::STR_INDEXOF, S(""), S(""), I(0)), BigInt(0), "indexof empty in empty at 0");
    }

    // str.replace vs str.replace_all (empty needle differs!)
    {
        expect_str(app3(smtlib::STR_REPLACE, S("ababa"), S("ba"), S("X")), "aXba", "replace first");
        expect_str(app3(smtlib::STR_REPLACE, S("abc"), S(""), S("Z")), "Zabc", "replace empty prepends");
        expect_str(app3(smtlib::STR_REPLACE_ALL, S("aaaa"), S("aa"), S("b")), "bb", "replace_all non-overlap 4");
        expect_str(app3(smtlib::STR_REPLACE_ALL, S("aaa"), S("aa"), S("b")), "ba", "replace_all non-overlap 3");
        expect_str(app3(smtlib::STR_REPLACE_ALL, S("abc"), S(""), S("Z")), "abc", "replace_all empty is identity");
    }

    // str.is_digit, str.to_code, str.from_code, str.to_int, str.from_int
    {
        expect_bool(app1(smtlib::STR_IS_DIGIT, S("0")), true, "is_digit 0");
        expect_bool(app1(smtlib::STR_IS_DIGIT, S("9")), true, "is_digit 9");
        expect_bool(app1(smtlib::STR_IS_DIGIT, S("")), false, "is_digit empty");
        expect_bool(app1(smtlib::STR_IS_DIGIT, S("12")), false, "is_digit 2 chars");
        expect_bool(app1(smtlib::STR_IS_DIGIT, S("a")), false, "is_digit a");
        expect_bool(app1(smtlib::STR_IS_DIGIT, S("\\u{0660}")), false, "is_digit non-ASCII digit false");

        expect_int(app1(smtlib::STR_TO_CODE, S("")), BigInt(-1), "to_code empty");
        expect_int(app1(smtlib::STR_TO_CODE, S("ab")), BigInt(-1), "to_code len 2");
        expect_int(app1(smtlib::STR_TO_CODE, S("\\u{0}")), BigInt(0), "to_code NUL");
        expect_int(app1(smtlib::STR_TO_CODE, S("A")), BigInt(65), "to_code A");
        expect_int(app1(smtlib::STR_TO_CODE, S("\\u{2ffff}")), BigInt(0x2FFFF), "to_code max");

        expect_str(app1(smtlib::STR_FROM_CODE, I(-1)), "", "from_code -1");
        expect_str(app1(smtlib::STR_FROM_CODE, I(0)), "\\u{0}", "from_code 0");
        expect_str(app1(smtlib::STR_FROM_CODE, I(65)), "A", "from_code 65");
        expect_str(app1(smtlib::STR_FROM_CODE, I(0x2FFFF)), "\\u{2ffff}", "from_code max");
        expect_str(app1(smtlib::STR_FROM_CODE, I(0x30000)), "", "from_code OOB");

        expect_int(app1(smtlib::STR_TO_INT, S("")), BigInt(-1), "to_int empty");
        expect_int(app1(smtlib::STR_TO_INT, S("-5")), BigInt(-1), "to_int negative");
        expect_int(app1(smtlib::STR_TO_INT, S("12x")), BigInt(-1), "to_int non-digit");
        expect_int(app1(smtlib::STR_TO_INT, S("0")), BigInt(0), "to_int 0");
        expect_int(app1(smtlib::STR_TO_INT, S("007")), BigInt(7), "to_int leading zeros");
        BigInt huge("123456789012345678901234567890");
        expect_int(app1(smtlib::STR_TO_INT, S("123456789012345678901234567890")), huge, "to_int BigInt");

        expect_str(app1(smtlib::STR_FROM_INT, I(-1)), "", "from_int -1");
        expect_str(app1(smtlib::STR_FROM_INT, I(0)), "0", "from_int 0");
        expect_str(app1(smtlib::STR_FROM_INT, I(42)), "42", "from_int 42");
        expect_str(app1(smtlib::STR_FROM_INT, rw.mk_int(huge)), "123456789012345678901234567890",
                   "from_int BigInt");
    }

    // Ground str.in_re + str.replace_re / str.replace_re_all (built-in ground matcher)
    {
        Term* re_dig = app2(smtlib::RE_RANGE, S("0"), S("9"));
        Term* re_dig_plus = app1(smtlib::RE_PLUS, re_dig);
        Term* re_a_star = app1(smtlib::RE_STAR, app1(smtlib::STR_TO_RE, S("a")));
        Term* re_b_opt = app1(smtlib::RE_OPT, app1(smtlib::STR_TO_RE, S("b")));
        Term* re_cat = app2(smtlib::RE_CONCAT, re_a_star, re_b_opt);
        expect_bool(app2(smtlib::STR_IN_RE, S("aaab"), re_cat), true, "in_re a*b? match");
        expect_bool(app2(smtlib::STR_IN_RE, S("aaabb"), re_cat), false, "in_re a*b? mismatch");

        Term* re_comp_a = app1(smtlib::RE_COMP, app1(smtlib::STR_TO_RE, S("a")));
        Term* re_inter = app2(smtlib::RE_INTER, re_comp_a, th.term(smtlib::RE_ALLCHAR, {}));
        expect_bool(app2(smtlib::STR_IN_RE, S("a"), re_inter), false, "in_re comp inter false");
        expect_bool(app2(smtlib::STR_IN_RE, S("b"), re_inter), true, "in_re comp inter true");
        expect_bool(app2(smtlib::STR_IN_RE, S("bb"), re_inter), false, "in_re comp inter len 2 false");

        std::string_view pow3_idx[1] = {"3"};
        Term* pow3_args[1] = {re_dig};
        Term* re_pow3 = th.term(smtlib::RE_POWER, pow3_idx, nullptr, pow3_args);
        expect_bool(app2(smtlib::STR_IN_RE, S("123"), re_pow3), true, "in_re re.^ 3 match");
        expect_bool(app2(smtlib::STR_IN_RE, S("12"), re_pow3), false, "in_re re.^ 3 mismatch");

        std::string_view loop23_idx[2] = {"2", "3"};
        Term* loop23_args[1] = {app1(smtlib::STR_TO_RE, S("ab"))};
        Term* re_loop = th.term(smtlib::RE_LOOP, loop23_idx, nullptr, loop23_args);
        expect_bool(app2(smtlib::STR_IN_RE, S("ab"), re_loop), false, "in_re loop 2..3 too short");
        expect_bool(app2(smtlib::STR_IN_RE, S("abab"), re_loop), true, "in_re loop 2..3 len 2");
        expect_bool(app2(smtlib::STR_IN_RE, S("ababab"), re_loop), true, "in_re loop 2..3 len 3");
        expect_bool(app2(smtlib::STR_IN_RE, S("abababab"), re_loop), false, "in_re loop 2..3 too long");

        // SMT-LIB 2.6 str.replace_re / str.replace_re_all: leftmost-SHORTEST non-empty match
        expect_str(app3(smtlib::STR_REPLACE_RE, S("a12b34"), re_dig_plus, S("X")), "aX2b34",
                   "replace_re leftmost-shortest");
        expect_str(app3(smtlib::STR_REPLACE_RE_ALL, S("a12b34"), re_dig_plus, S("X")), "aXXbXX",
                   "replace_re_all leftmost-shortest");
    }

    std::cout << "[PASS] test_phase1_ground_eval\n";
}

// =========================================================================
// Phase 1.2: Algebraic Rewrites, ACI Regex Normalization, Legacy Aliases, Hook
// =========================================================================
void test_phase1_algebraic_and_regex_rewrites() {
    Theory th(Logics::value_of("QF_SLIA"));
    StringRewriter rw(th);

    Sort* str_s = th.string_sort();
    Sort* int_s = th.int_sort();
    Term* x = th.term(th.declare_fun("x", {}, str_s));
    Term* y = th.term(th.declare_fun("y", {}, str_s));
    Term* z = th.term(th.declare_fun("z", {}, str_s));
    Term* n = th.term(th.declare_fun("n", {}, int_s));

    auto S = [&](std::string_view smt) -> Term* { return th.string_lit_from_smtlib(smt); };
    auto I = [&](int64_t v) -> Term* { return rw.mk_int(v); };
    auto app1 = [&](std::string_view op, Term* a) -> Term* {
        Term* args[1] = {a};
        return th.term(op, args);
    };
    auto app2 = [&](std::string_view op, Term* a, Term* b) -> Term* {
        Term* args[2] = {a, b};
        return th.term(op, args);
    };
    auto app3 = [&](std::string_view op, Term* a, Term* b, Term* c) -> Term* {
        Term* args[3] = {a, b, c};
        return th.term(op, args);
    };

    // 1. str.++ flatten, empty drop, adjacent constant merge
    {
        Term* inner_args[3] = {S("b"), x, S("")};
        Term* inner = th.term(smtlib::STR_CONCAT, inner_args);
        Term* outer_args[5] = {S(""), S("a"), inner, S("c"), S("d")};
        Term* outer = th.term(smtlib::STR_CONCAT, outer_args);
        Term* got = rw.rewrite(outer);
        Term* exp_args[3] = {S("ab"), x, S("cd")};
        Term* exp = th.term(smtlib::STR_CONCAT, exp_args);
        chk_s(got == exp, "str.++ flatten/merge: got " + print_term::format_term(got, false));
    }

    // 2. Equality rewrites: endpoint conflict, prefix/suffix strip, empty concat, x = x ++ y
    {
        chk(rw.rewrite(th.mk_eq(app2(smtlib::STR_CONCAT, S("ab"), x), app2(smtlib::STR_CONCAT, S("ac"), y))) ==
                th.false_term(),
            "prefix const conflict -> false");
        chk(rw.rewrite(th.mk_eq(app2(smtlib::STR_CONCAT, x, S("ab")), app2(smtlib::STR_CONCAT, y, S("cb")))) ==
                th.false_term(),
            "suffix const conflict -> false");

        // (= (str.++ x y) "") -> (and (= x "") (= y ""))
        Term* eq_emp = rw.rewrite(th.mk_eq(app2(smtlib::STR_CONCAT, x, y), S("")));
        chk_s(eq_emp->is_application() && eq_emp->as_app()->function()->name() == smtlib::AND,
              "(= (str.++ x y) \"\") rewrites to conjunction, got " + print_term::format_term(eq_emp, false));

        // (= x (str.++ x y)) -> (= y "")
        Term* eq_self = rw.rewrite(th.mk_eq(x, app2(smtlib::STR_CONCAT, x, y)));
        chk_s(eq_self == th.mk_eq(y, S("")) || eq_self == th.mk_eq(S(""), y),
              "(= x (str.++ x y)) -> (= y \"\"), got " + print_term::format_term(eq_self, false));
    }

    // 3. Extended function symbolic identities
    {
        chk(rw.rewrite(app2(smtlib::STR_CONTAINS, x, S(""))) == th.true_term(), "contains(x, \"\") -> true");
        chk(rw.rewrite(app2(smtlib::STR_CONTAINS, x, x)) == th.true_term(), "contains(x, x) -> true");
        Term* xyz_args[3] = {x, y, z};
        Term* xyz = th.term(smtlib::STR_CONCAT, xyz_args);
        chk(rw.rewrite(app2(smtlib::STR_CONTAINS, xyz, y)) == th.true_term(), "contains(x++y++z, y) -> true");
        chk(rw.rewrite(app2(smtlib::STR_PREFIXOF, x, app2(smtlib::STR_CONCAT, x, y))) == th.true_term(),
            "prefixof(x, x++y) -> true");
        chk(rw.rewrite(app2(smtlib::STR_SUFFIXOF, y, app2(smtlib::STR_CONCAT, x, y))) == th.true_term(),
            "suffixof(y, x++y) -> true");
        chk(rw.rewrite(app3(smtlib::STR_SUBSTR, x, I(0), app1(smtlib::STR_LEN, x))) == x,
            "substr(x, 0, len(x)) -> x");
        chk(rw.rewrite(app3(smtlib::STR_SUBSTR, x, I(-1), n)) == S(""), "substr(x, -1, n) -> \"\"");
        chk(rw.rewrite(app3(smtlib::STR_SUBSTR, x, n, I(0))) == S(""), "substr(x, n, 0) -> \"\"");
        chk(rw.rewrite(app3(smtlib::STR_REPLACE, x, y, y)) == x, "replace(x, y, y) -> x");
        chk(rw.rewrite(app3(smtlib::STR_REPLACE, x, S(""), y)) == app2(smtlib::STR_CONCAT, y, x),
            "replace(x, \"\", y) -> y++x");
        chk(rw.rewrite(app3(smtlib::STR_REPLACE_ALL, x, S(""), y)) == x, "replace_all(x, \"\", y) -> x");
        chk(rw.rewrite(app3(smtlib::STR_REPLACE_ALL, x, y, y)) == x, "replace_all(x, y, y) -> x");

        // (>= (str.indexof x y 0) 0) -> (str.contains x y)
        Term* idx_ge0 = rw.rewrite(app2(smtlib::GEQ, app3(smtlib::STR_INDEXOF, x, y, I(0)), I(0)));
        chk_s(idx_ge0 == app2(smtlib::STR_CONTAINS, x, y),
              "indexof(x,y,0) >= 0 -> contains(x,y), got " + print_term::format_term(idx_ge0, false));

        // str.in_re trivial regexes
        chk(rw.rewrite(app2(smtlib::STR_IN_RE, x, th.term(smtlib::RE_NONE, {}))) == th.false_term(),
            "in_re none -> false");
        chk(rw.rewrite(app2(smtlib::STR_IN_RE, x, th.term(smtlib::RE_ALL, {}))) == th.true_term(),
            "in_re all -> true");
        Term* in_to_re = rw.rewrite(app2(smtlib::STR_IN_RE, x, app1(smtlib::STR_TO_RE, y)));
        chk(in_to_re == th.mk_eq(x, y) || in_to_re == th.mk_eq(y, x), "in_re (str.to_re y) -> (= x y)");
        Term* in_allchar = rw.rewrite(app2(smtlib::STR_IN_RE, x, th.term(smtlib::RE_ALLCHAR, {})));
        chk(in_allchar == th.mk_eq(app1(smtlib::STR_LEN, x), I(1)) ||
                in_allchar == th.mk_eq(I(1), app1(smtlib::STR_LEN, x)),
            "in_re re.allchar -> (= (str.len x) 1)");
    }

    // 4. ACI Regex normalization
    {
        Term* re_none = th.term(smtlib::RE_NONE, {});
        Term* re_all = th.term(smtlib::RE_ALL, {});
        Term* re_allchar = th.term(smtlib::RE_ALLCHAR, {});
        Term* ra = app1(smtlib::STR_TO_RE, S("a"));
        Term* rb = app1(smtlib::STR_TO_RE, S("b"));

        chk(rw.rewrite_regex(app1(smtlib::RE_STAR, app1(smtlib::RE_STAR, ra))) ==
                rw.rewrite_regex(app1(smtlib::RE_STAR, ra)),
            "re.*(re.*(R)) -> re.*(R)");
        chk(rw.rewrite_regex(app1(smtlib::RE_STAR, re_none)) == app1(smtlib::STR_TO_RE, S("")),
            "re.*(re.none) -> str.to_re(\"\")");
        chk(rw.rewrite_regex(app1(smtlib::RE_STAR, re_allchar)) == re_all, "re.*(re.allchar) -> re.all");

        // Commutativity & idempotence of re.union & re.inter
        chk(rw.rewrite_regex(app2(smtlib::RE_UNION, ra, rb)) == rw.rewrite_regex(app2(smtlib::RE_UNION, rb, ra)),
            "re.union commutative");
        chk(rw.rewrite_regex(app2(smtlib::RE_UNION, ra, ra)) == ra, "re.union idempotent");
        chk(rw.rewrite_regex(app2(smtlib::RE_UNION, re_none, ra)) == ra, "re.union identity");
        chk(rw.rewrite_regex(app2(smtlib::RE_UNION, re_all, ra)) == re_all, "re.union absorbing");

        chk(rw.rewrite_regex(app2(smtlib::RE_INTER, ra, rb)) == rw.rewrite_regex(app2(smtlib::RE_INTER, rb, ra)),
            "re.inter commutative");
        chk(rw.rewrite_regex(app2(smtlib::RE_INTER, ra, ra)) == ra, "re.inter idempotent");
        chk(rw.rewrite_regex(app2(smtlib::RE_INTER, re_all, ra)) == ra, "re.inter identity");
        chk(rw.rewrite_regex(app2(smtlib::RE_INTER, re_none, ra)) == re_none, "re.inter absorbing");

        // re.range & re.comp & re.^ & re.loop
        chk(rw.rewrite_regex(app2(smtlib::RE_RANGE, S("z"), S("a"))) == re_none, "re.range z..a -> none");
        chk(rw.rewrite_regex(app2(smtlib::RE_RANGE, S("ab"), S("c"))) == re_none, "re.range non-char -> none");
        chk(rw.rewrite_regex(app2(smtlib::RE_RANGE, S("a"), S("a"))) == ra, "re.range a..a -> to_re(a)");
        chk(rw.rewrite_regex(app1(smtlib::RE_COMP, app1(smtlib::RE_COMP, ra))) == ra, "re.comp(re.comp(R)) -> R");
        chk(rw.rewrite_regex(app1(smtlib::RE_COMP, re_none)) == re_all, "re.comp(none) -> all");
        chk(rw.rewrite_regex(app1(smtlib::RE_COMP, re_all)) == re_none, "re.comp(all) -> none");
        std::string_view pow0_idx[1] = {"0"};
        Term* ra_args[1] = {ra};
        chk(rw.rewrite_regex(th.term(smtlib::RE_POWER, pow0_idx, nullptr, ra_args)) == app1(smtlib::STR_TO_RE, S("")),
            "re.^ 0 -> eps");
        std::string_view loop52_idx[2] = {"5", "2"};
        chk(rw.rewrite_regex(th.term(smtlib::RE_LOOP, loop52_idx, nullptr, ra_args)) == re_none, "re.loop 5 2 -> none");
    }

    // 5. Legacy alias normalization & custom RegexMatchFn callback hook
    {
        Term* leg_in = app2(smtlib::STR_IN_RE_LEGACY, x, app1(smtlib::STR_TO_RE_LEGACY, y));
        Term* norm_in = rw.normalize_legacy_alias(leg_in);
        chk(norm_in->is_application() && norm_in->as_app()->function()->name() == smtlib::STR_IN_RE,
            "str.in.re normalized to str.in_re");
        chk(rw.normalize_legacy_alias(th.term(smtlib::RE_NOSTR_LEGACY, {})) == th.term(smtlib::RE_NONE, {}),
            "re.nostr -> re.none");
        Term* leg_ti = rw.normalize_legacy_alias(app1(smtlib::STR_TO_INT_LEGACY, x));
        chk(leg_ti->is_application() && leg_ti->as_app()->function()->name() == smtlib::STR_TO_INT,
            "str.to.int -> str.to_int");
        Term* leg_fi = rw.normalize_legacy_alias(app1(smtlib::STR_FROM_INT_LEGACY, n));
        chk(leg_fi->is_application() && leg_fi->as_app()->function()->name() == smtlib::STR_FROM_INT,
            "int.to.str -> str.from_int");

        bool hook_called = false;
        rw.set_regex_matcher([&](const UString&, Term*) -> std::optional<bool> {
            hook_called = true;
            return true;
        });
        auto mres = rw.eval_in_re_ground(UString::from_ascii("abc"), th.term(smtlib::RE_NONE, {}));
        chk(hook_called && mres == std::optional<bool>(true), "custom RegexMatchFn hook invoked");
    }

    std::cout << "[PASS] test_phase1_algebraic_and_regex_rewrites\n";
}

// =========================================================================
// Phase 1.3: StringReductions — Coverage, Typing, QF-LIA, Skolem Caching
// =========================================================================
void test_phase1_reductions() {
    Theory th(Logics::value_of("QF_SLIA"));
    Sort* str_s = th.string_sort();
    Sort* int_s = th.int_sort();
    Term* x = th.term(th.declare_fun("x", {}, str_s));
    Term* y = th.term(th.declare_fun("y", {}, str_s));
    Term* z = th.term(th.declare_fun("z", {}, str_s));
    Term* i = th.term(th.declare_fun("i", {}, int_s));
    Term* n = th.term(th.declare_fun("n", {}, int_s));
    Term* re_r = th.term(smtlib::RE_STAR, std::array<Term*, 1>{th.term(smtlib::STR_TO_RE, std::array<Term*, 1>{th.string_lit_from_smtlib("a")})});

    auto app1 = [&](std::string_view op, Term* a) -> ApplicationTerm* {
        Term* args[1] = {a};
        return th.term(op, args)->as_app();
    };
    auto app2 = [&](std::string_view op, Term* a, Term* b) -> ApplicationTerm* {
        Term* args[2] = {a, b};
        return th.term(op, args)->as_app();
    };
    auto app3 = [&](std::string_view op, Term* a, Term* b, Term* c) -> ApplicationTerm* {
        Term* args[3] = {a, b, c};
        return th.term(op, args)->as_app();
    };

    // Non-reducible core ops
    chk(!StringReductions::is_reducible_op(smtlib::STR_CONCAT), "str.++ not reducible");
    chk(!StringReductions::is_reducible_op(smtlib::STR_LEN), "str.len not reducible");
    chk(!StringReductions::is_reducible_op(smtlib::STR_IN_RE), "str.in_re not reducible");

    // All 17 reducible ops
    std::vector<ApplicationTerm*> ext_apps = {
        app3(smtlib::STR_SUBSTR, x, i, n),
        app2(smtlib::STR_AT, x, i),
        app2(smtlib::STR_CONTAINS, x, y),
        app2(smtlib::STR_PREFIXOF, x, y),
        app2(smtlib::STR_SUFFIXOF, x, y),
        app3(smtlib::STR_INDEXOF, x, y, i),
        app3(smtlib::STR_REPLACE, x, y, z),
        app3(smtlib::STR_REPLACE_ALL, x, y, z),
        app3(smtlib::STR_REPLACE_RE, x, re_r, z),
        app3(smtlib::STR_REPLACE_RE_ALL, x, re_r, z),
        app2(smtlib::STR_LT, x, y),
        app2(smtlib::STR_LEQ, x, y),
        app1(smtlib::STR_TO_CODE, x),
        app1(smtlib::STR_FROM_CODE, n),
        app1(smtlib::STR_IS_DIGIT, x),
        app1(smtlib::STR_TO_INT, x),
        app1(smtlib::STR_FROM_INT, n),
    };

    StringReductions red(th);
    for (ApplicationTerm* app : ext_apps) {
        std::string op_name(app->function()->name());
        chk_s(StringReductions::is_reducible_op(op_name), "is_reducible_op true for " + op_name);
        ReductionResult r1 = red.reduce(app);
        chk_s(r1.reduced && r1.target == app && !r1.axioms.empty(),
              "reduction produced axioms for " + op_name);
        for (Term* ax : r1.axioms) {
            chk_s(ax != nullptr && ax->sort() == th.bool_sort(),
                  "axiom must be Bool for " + op_name);
            chk_s(!contains_quantifier(ax),
                  "axiom must be strictly quantifier-free for " + op_name);
        }
        // Determinism / Skolem cache hit on second call
        ReductionResult r2 = red.reduce(app);
        chk_s(r2.reduced && r2.axioms == r1.axioms,
              "repeated reduction must reuse cached skolems for " + op_name);
    }

    // Polarity-aware contains reduction
    {
        ApplicationTerm* c = app2(smtlib::STR_CONTAINS, x, y);
        ReductionResult rp = red.reduce_contains(c, true);
        ReductionResult rn = red.reduce_contains(c, false);
        chk(rp.reduced && !rp.axioms.empty(), "contains polarity=true");
        chk(rn.reduced && !rn.axioms.empty(), "contains polarity=false");
    }

    // Custom SkolemProviderFn hook
    {
        size_t skolem_calls = 0;
        StringReductions custom_red(th, [&](std::string_view tag, std::span<Term* const>, Sort* sort) -> Term* {
            std::string name = "@test_sk_" + std::string(tag) + "_" + std::to_string(skolem_calls++);
            return th.term(th.declare_fun(name, {}, sort));
        });
        ReductionResult r = custom_red.reduce_substr(app3(smtlib::STR_SUBSTR, x, i, n));
        chk(r.reduced && skolem_calls >= 2, "custom SkolemProviderFn invoked for substr");
    }

    std::cout << "[PASS] test_phase1_reductions\n";
}

// =========================================================================
// Phase 3: Ostrich PeriodicRewriter unit checks
// =========================================================================
void test_phase3_extf_and_periodic() {
    chk(PeriodicRewriter::compute_primitive_root(UString{}) == UString{}, "root of empty");
    chk(PeriodicRewriter::compute_primitive_root(UString::from_ascii("aaaa")) == UString::from_ascii("a"),
        "root of aaaa == a");
    chk(PeriodicRewriter::compute_primitive_root(UString::from_ascii("ababab")) == UString::from_ascii("ab"),
        "root of ababab == ab");
    chk(PeriodicRewriter::compute_primitive_root(UString::from_ascii("aba")) == UString::from_ascii("aba"),
        "root of aba == aba");
    chk(PeriodicRewriter::compute_primitive_root(UString::from_ascii("abcabc")) == UString::from_ascii("abc"),
        "root of abcabc == abc");

    std::cout << "[PASS] test_phase3_extf_and_periodic\n";
}

// =========================================================================
// Phase 4: Z3 SymbolicDerive unit tests
// =========================================================================
void test_phase4_regex_symbolic_derive_and_len_abs() {
    // Direct SymbolicDerive unit tests (Z3 2026 symbolic derivatives)
    {
        SymbolicDerive sd;
        ReId r_az = sd.mk_range('a', 'z');
        ReId r_az_star = sd.mk_star(r_az);
        ReId r_a = sd.mk_char('a');
        std::array<ReId, 3> has_a_parts = {sd.mk_all(), r_a, sd.mk_all()};
        ReId r_has_a = sd.mk_concat(has_a_parts);
        ReId r_no_a_az = sd.mk_inter(r_az_star, sd.mk_comp(r_has_a));

        chk(sd.matches(UString::from_ascii("xyz"), r_no_a_az), "xyz in [a-z]* & ~(.*a.*)");
        chk(!sd.matches(UString::from_ascii("xaz"), r_no_a_az), "xaz not in [a-z]* & ~(.*a.*)");
        chk(sd.is_empty(r_no_a_az) == std::optional<bool>(false), "non-empty");
        chk(sd.is_empty(sd.mk_inter(sd.mk_range('0', '9'), r_az)) == std::optional<bool>(true),
            "[0-9] & [a-z] is empty");
        chk(sd.check_inclusion(sd.mk_range('a', 'f'), r_az) == std::optional<bool>(true), "[a-f] <= [a-z]");
        chk(sd.check_inclusion(r_az, sd.mk_range('a', 'f')) == std::optional<bool>(false), "[a-z] !<= [a-f]");
        chk(sd.check_equiv(sd.mk_diff(r_az, r_a), sd.mk_range('b', 'z')) == std::optional<bool>(true),
            "[a-z] \\ {a} == [b-z]");

        // Unicode range & exact-length witness avoiding forbidden strings
        ReId r_uni = sd.mk_range(0x1F600u, 0x1F605u);
        auto w_uni = sd.find_witness(r_uni, 1);
        chk(w_uni.found() && w_uni.witness.size() == 1 && sd.matches(w_uni.witness, r_uni),
            "Unicode witness synthesis");

        ReId r_ab_star = sd.mk_star(sd.mk_union(sd.mk_char('a'), sd.mk_char('b')));
        std::unordered_set<UString> forb = {
            UString::from_ascii("aa"), UString::from_ascii("ab"), UString::from_ascii("ba")};
        auto w_ex = sd.find_witness(r_ab_star, 2, forb);
        chk(w_ex.found() && w_ex.witness == UString::from_ascii("bb"),
            "exact-length witness avoids 3 of 4 strings, leaves bb");
        forb.insert(UString::from_ascii("bb"));
        auto w_none = sd.find_witness(r_ab_star, 2, forb);
        chk(w_none.impossible(), "all 4 len-2 strings forbidden -> NoWitness");

        // Transitions cover full Unicode alphabet disjointly
        auto tr = sd.transitions(r_no_a_az);
        CharSet acc = CharSet::empty_set();
        for (const auto& t : tr) {
            chk(!acc.intersects(t.chars), "transitions pairwise disjoint");
            acc = acc.unite(t.chars);
        }
        chk(acc.is_full(), "transitions cover full [0, 0x2FFFF]");
    }

    std::cout << "[PASS] test_phase4_regex_symbolic_derive_and_len_abs\n";
}

// =========================================================================
// Phase 5: C++ PortfolioDriver & KMP UTF-8 helper unit tests
// =========================================================================
void test_phase5_combined_logics_and_models() {
    // C++ PortfolioDriver — dry-run, SAT+(get-model), UNSAT+(get-unsat-core),
    // parallel max_jobs=2, and incremental push/pop auto-detection
    {
        auto run_port = [](const std::string& smt, PortfolioConfig pcfg, int64_t timeout_ms = 5000) {
            NullLogger nlog;
            OptionMap opts(nlog, true);
            opts.set_from_string(smtlib::PRINT_SUCCESS, "false");
            opts.set_from_string(smtlib::TIMEOUT, std::to_string(timeout_ms));
            HelixSolver slv(opts);
            slv.set_option(smtlib::PRINT_SUCCESS, opts.get(smtlib::PRINT_SUCCESS));
            slv.set_option(smtlib::TIMEOUT, opts.get(smtlib::TIMEOUT));
            opts.started();
            std::ostringstream oss;
            PortfolioDriver drv(slv, opts, oss, pcfg);
            int rc = drv.run_script(smt, "<test>");
            chk_s(rc == 0, "#64j PortfolioDriver non-zero rc");
            return oss.str();
        };

        // 1. Dry-run prints 6 two-round geometric stages for QF_SLIA
        {
            PortfolioConfig cfg;
            cfg.dry_run = true;
            std::string dr = run_port("(set-logic QF_SLIA)\n(declare-fun x () String)\n(check-sat)\n", cfg);
            chk_s(dr.find("strings-default-fast") != std::string::npos &&
                  dr.find("strings-fmf-fast") != std::string::npos &&
                  dr.find("strings-sat-bmc-fast") != std::string::npos &&
                  dr.find("strings-fmf-deep") != std::string::npos &&
                  dr.find("strings-sat-bmc-deep") != std::string::npos &&
                  dr.find("strings-default-deep") != std::string::npos &&
                  dr.find("cap_ms=15000") != std::string::npos,
                  "#64j portfolio dry-run QF_SLIA 6-stage two-round schedule, got: " + dr);
        }

        // 2. SAT + trailing (get-model) forwarded cleanly from winning worker
        {
            PortfolioConfig cfg;
            cfg.max_jobs = 1;
            std::string out = run_port(
                "(set-option :produce-models true)\n"
                "(set-logic QF_SLIA)\n"
                "(declare-fun x () String)\n"
                "(assert (= (str.++ x \"ab\") (str.++ \"ab\" x)))\n"
                "(assert (= (str.len x) 4))\n"
                "(check-sat)\n"
                "(get-model)\n", cfg);
            chk_s(out.find("sat\n") == 0 && out.find("define-fun x") != std::string::npos &&
                  out.find("\"abab\"") != std::string::npos,
                  "#64j portfolio SAT + get-model, got: " + out);
        }

        // 3. UNSAT + trailing (get-unsat-core) forwarded cleanly from winning worker (max_jobs=2)
        {
            PortfolioConfig cfg;
            cfg.max_jobs = 2;
            std::string out = run_port(
                "(set-option :produce-unsat-cores true)\n"
                "(set-logic QF_S)\n"
                "(declare-fun x () String)\n"
                "(assert (! (= x \"abc\") :named a1))\n"
                "(assert (! (= x \"def\") :named a2))\n"
                "(check-sat)\n"
                "(get-unsat-core)\n", cfg);
            chk_s(out.find("unsat\n") == 0 && out.find("a1") != std::string::npos &&
                  out.find("a2") != std::string::npos,
                  "#64j portfolio parallel UNSAT + get-unsat-core, got: " + out);
        }

        // 4. Incremental push/pop auto-detected (runs single-process without forking)
        {
            PortfolioConfig cfg;
            cfg.max_jobs = 1;
            std::string out = run_port(
                "(set-logic QF_S)\n"
                "(declare-fun x () String)\n"
                "(push 1)\n"
                "(assert (= x \"a\"))\n"
                "(check-sat)\n"
                "(pop 1)\n"
                "(assert (and (= x \"a\") (= x \"b\")))\n"
                "(check-sat)\n", cfg);
            chk_s(trim(out) == "sat\nunsat", "#64j portfolio incremental auto-detect, got: " + out);
        }
    }

    // KMP byte-level UTF-8 search & zero-alloc utf8_codepoint_len
    {
        using namespace helix::strings;
        std::string hay(5000, 'a');
        hay.push_back('b');
        std::string pat(2500, 'a');
        pat.push_back('b');
        chk_s(find_utf8_kmp(hay, pat, 0) == 2500, "#64q find_utf8_kmp repetitive match");
        chk_s(find_utf8_kmp(hay, pat, 2501) == std::string_view::npos, "#64q find_utf8_kmp miss");
        std::string u8 = "a\xC3\xA9\xE4\xB8\xAD\xF0\x9F\x98\x80z";
        chk_s(StringState::utf8_codepoint_len(u8) == 5, "#64q utf8_codepoint_len multibyte");
        chk_s(find_utf8_kmp(u8, "\xE4\xB8\xAD", 0) == 3, "#64q find_utf8_kmp multibyte");
    }

    std::cout << "[PASS] test_phase5_combined_logics_and_models\n";
}
}  // namespace

void test_kmp_sft_and_preimage() {
    // 1. Exhaustive KmpSft::run() equivalence vs UString::replace_all / replace_first
    const std::vector<std::pair<std::string, std::string>> pats = {
        {"a", ""}, {"a", "b"}, {"a", "aa"}, {"a", "ab"},
        {"aa", ""}, {"aa", "b"}, {"aa", "aaa"},
        {"ab", ""}, {"ab", "cd"}, {"ab", "ba"},
        {"aba", ""}, {"aba", "x"}, {"aba", "aba"},
        {"abab", "z"}, {"aab", "xy"}, {"aabaab", "q"},
        {"abac", "k"},
    };
    const std::vector<uint32_t> alpha = {'a', 'b', 'c'};
    std::vector<UString> test_words;
    test_words.push_back(UString{});
    auto gen = [&](auto&& self, std::vector<uint32_t>& cur, size_t max_len) -> void {
        if (!cur.empty()) test_words.emplace_back(cur);
        if (cur.size() == max_len) return;
        for (uint32_t ch : alpha) {
            cur.push_back(ch);
            self(self, cur, max_len);
            cur.pop_back();
        }
    };
    {
        std::vector<uint32_t> cur;
        gen(gen, cur, 5); // 1 + 3 + 9 + 27 + 81 + 243 = 364 words
    }
    test_words.push_back(UString::from_ascii("aabaabaabaa"));
    test_words.push_back(UString::from_ascii("ababababab"));
    test_words.push_back(UString::from_ascii("aabaaabacaba"));

    for (const auto& [fs, ts] : pats) {
        UString from = UString::from_ascii(fs);
        UString to = UString::from_ascii(ts);
        for (bool rpa : {true, false}) {
            KmpSft sft(from, to, rpa);
            for (const UString& w : test_words) {
                UString got = sft.run(w);
                UString exp = rpa ? w.replace_all(from, to) : w.replace_first(from, to);
                chk_s(got == exp, "KmpSft::run mismatch for from=" + fs + " to=" + ts +
                                  " rpa=" + (rpa ? "1" : "0") + " input=" + to_utf8(w) +
                                  " got=" + to_utf8(got) + " exp=" + to_utf8(exp));
            }
        }
    }

    // Unicode surrogate-free BMP & astral codepoint test
    {
        UString from = from_utf8("\xC3\xA9\xE4\xB8\xAD");
        UString to = from_utf8("\xF0\x9F\x98\x80");
        UString in = from_utf8("x\xC3\xA9\xC3\xA9\xE4\xB8\xAD\xC3\xA9\xE4\xB8\xADy");
        KmpSft sft_all(from, to, true);
        chk(sft_all.run(in) == in.replace_all(from, to), "KmpSft Unicode replace_all");
        KmpSft sft_one(from, to, false);
        chk(sft_one.run(in) == in.replace_first(from, to), "KmpSft Unicode replace_first");
    }

    // 2. Exact pre-image emptiness and bidirectional regex equivalence checks
    {
        SymbolicDerive d;
        auto mk_contains = [&](const char* s) -> ReId {
            return d.mk_concat(d.mk_all(), d.mk_concat(d.mk_string(UString::from_ascii(s)), d.mk_all()));
        };
        // replace_all(x, "ab", "cd") can never contain "ab"
        {
            KmpSft sft(UString::from_ascii("ab"), UString::from_ascii("cd"), true);
            auto pre = sft.preimage(d, mk_contains("ab"));
            chk(pre.status == KmpSft::PreimageResult::Status::Empty,
                "replace_all(x, ab, cd) in Sigma*abSigma* must be empty");
        }
        // replace_all(x, "aa", "") can never contain "aa"
        {
            KmpSft sft(UString::from_ascii("aa"), UString::from_ascii(""), true);
            auto pre = sft.preimage(d, mk_contains("aa"));
            chk(pre.status == KmpSft::PreimageResult::Status::Empty,
                "replace_all(x, aa, '') in Sigma*aaSigma* must be empty");
        }
        // replace_all(x, "aa", "b") can produce "bbb" iff x has >= 6 'a's (and check extracted regex!)
        {
            KmpSft sft(UString::from_ascii("aa"), UString::from_ascii("b"), true);
            ReId target = d.mk_string(UString::from_ascii("bbb"));
            auto pre = sft.preimage(d, target);
            chk(pre.status == KmpSft::PreimageResult::Status::NonEmpty,
                "replace_all(x, aa, b) == bbb must be non-empty");
            chk(pre.regex != kInvalidRe, "preimage regex must be extracted for small target");
            for (const UString& w : test_words) {
                chk(d.matches(w, pre.regex) == d.matches(sft.run(w), target),
                    "preimage equivalence mismatch on replace_all(aa, b) == bbb");
            }
        }
        // replace(x, "ab", "cd"): output contains "ab" and does not contain "cd" is impossible
        {
            KmpSft sft(UString::from_ascii("ab"), UString::from_ascii("cd"), false);
            ReId target = d.mk_inter(mk_contains("ab"), d.mk_comp(mk_contains("cd")));
            auto pre = sft.preimage(d, target);
            chk(pre.status == KmpSft::PreimageResult::Status::Empty,
                "replace(x, ab, cd) containing ab without cd must be empty");
        }
        // Bidirectional equivalence for replace_all(x, "aba", "") with target "a"
        {
            KmpSft sft(UString::from_ascii("aba"), UString::from_ascii(""), true);
            ReId target = d.mk_string(UString::from_ascii("a"));
            auto pre = sft.preimage(d, target);
            chk(pre.status == KmpSft::PreimageResult::Status::NonEmpty && pre.regex != kInvalidRe,
                "replace_all(x, aba, '') == a must extract regex");
            for (const UString& w : test_words) {
                chk(d.matches(w, pre.regex) == d.matches(sft.run(w), target),
                    "preimage equivalence mismatch on replace_all(aba, '') == a");
            }
        }
        // Bidirectional equivalence for replace(x, "ab", "x") with target starting with "xb"
        {
            KmpSft sft(UString::from_ascii("ab"), UString::from_ascii("x"), false);
            ReId target = d.mk_concat(d.mk_string(UString::from_ascii("xb")), d.mk_all());
            auto pre = sft.preimage(d, target);
            chk(pre.status == KmpSft::PreimageResult::Status::NonEmpty && pre.regex != kInvalidRe,
                "replace(x, ab, x) in xb.* must extract regex");
            for (const UString& w : test_words) {
                chk(d.matches(w, pre.regex) == d.matches(sft.run(w), target),
                    "preimage equivalence mismatch on replace(ab, x) in xb.*");
            }
        }
        // Singleton preimage for replace_all(x, "ab", "c") == "xyz"
        {
            KmpSft sft(UString::from_ascii("ab"), UString::from_ascii("c"), true);
            ReId target = d.mk_string(UString::from_ascii("xyz"));
            auto pre = sft.preimage(d, target);
            chk(pre.status == KmpSft::PreimageResult::Status::NonEmpty && pre.regex != kInvalidRe,
                "replace_all(x, ab, c) == xyz must extract regex");
            auto sing = d.as_singleton_string(pre.regex);
            chk(sing.has_value() && *sing == UString::from_ascii("xyz"),
                "replace_all(x, ab, c) == xyz should reduce to singleton xyz");
        }
        // Phase 2-lite: 1-char-class SFT for replace_re_all and replace_re
        {
            CharSet ab_cs = CharSet::range('a', 'b');
            KmpSft sft_all(ab_cs, UString::from_ascii("X"), true);
            ReId has_a = mk_contains("a");
            auto pre_e = sft_all.preimage(d, has_a);
            chk(pre_e.status == KmpSft::PreimageResult::Status::Empty,
                "replace_re_all(x, [a-b], X) containing a must be empty");

            ReId target_xc = d.mk_string(UString::from_ascii("Xc"));
            auto pre_xc = sft_all.preimage(d, target_xc);
            chk(pre_xc.status == KmpSft::PreimageResult::Status::NonEmpty && pre_xc.regex != kInvalidRe,
                "replace_re_all(x, [a-b], X) == Xc must extract regex");
            for (const UString& w : test_words) {
                chk(d.matches(w, pre_xc.regex) == d.matches(sft_all.run(w), target_xc),
                    "preimage equivalence mismatch on replace_re_all([a-b], X) == Xc");
            }

            KmpSft sft_one(ab_cs, UString::from_ascii("#"), false);
            ReId target_has_ab_no_hash = d.mk_inter(mk_contains("a"), d.mk_comp(mk_contains("#")));
            auto pre_one_e = sft_one.preimage(d, target_has_ab_no_hash);
            chk(pre_one_e.status == KmpSft::PreimageResult::Status::Empty,
                "replace_re(x, [a-b], #) containing a without # must be empty");

            ReId target_hash_a = d.mk_string(UString::from_ascii("#a"));
            auto pre_one = sft_one.preimage(d, target_hash_a);
            chk(pre_one.status == KmpSft::PreimageResult::Status::NonEmpty && pre_one.regex != kInvalidRe,
                "replace_re(x, [a-b], #) == #a must extract regex");
            for (const UString& w : test_words) {
                chk(d.matches(w, pre_one.regex) == d.matches(sft_one.run(w), target_hash_a),
                    "preimage equivalence mismatch on replace_re([a-b], #) == #a");
            }

            // Identity SFT (empty CharSet)
            KmpSft sft_id(CharSet::empty_set(), UString::from_ascii("Z"), true);
            for (const UString& w : test_words) {
                chk(sft_id.run(w) == w, "identity SFT run mismatch");
            }
        }
    }

    std::cout << "[PASS] test_kmp_sft_and_preimage\n";
}

int run_strings_tests() {
    test_unicode_string_and_codec();
    test_charset_and_minterms();
    test_phase0_smtlib_parsing_printing_and_logics();
    test_phase1_ground_eval();
    test_phase1_algebraic_and_regex_rewrites();
    test_phase1_reductions();
    test_phase3_extf_and_periodic();
    test_phase4_regex_symbolic_derive_and_len_abs();
    test_phase5_combined_logics_and_models();
    test_kmp_sft_and_preimage();
    std::cout << "All strings tests passed!\n";
    return 0;
}
