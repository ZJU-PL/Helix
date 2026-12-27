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

// Strict runner: catches BOTH LOGLEVEL_FATAL and LOGLEVEL_ERROR (including model check failures!).
std::string run_smt(const std::string& script, bool model_check = true) {
    struct CaptureErrLog : LogProxy {
        std::string errs;
        void log(int level, const std::string& msg) override {
            if (level <= LogProxy::LOGLEVEL_ERROR) errs += msg + "\n";
        }
    } log;
    OptionMap opts(log);
    if (model_check) {
        opts.set(":produce-models", true);
        opts.set(":model-check-mode", true);
    }
    HelixSolver solver(opts);
    std::ostringstream out;
    SMTLIB2Parser parser(solver, opts, out);
    int rc = parser.parse_string(script);
    chk_s(rc == 0 && log.errs.empty() && out.str().find("(error") == std::string::npos,
          "run_smt error (rc=" + std::to_string(rc) + "): " + log.errs + " | out=" + out.str());
    return out.str();
}

bool smt_rejects(const std::string& script) {
    struct CaptureErrLog : LogProxy {
        std::string errs;
        void log(int level, const std::string& msg) override {
            if (level <= LogProxy::LOGLEVEL_ERROR) errs += msg + "\n";
        }
    } log;
    OptionMap opts(log);
    HelixSolver solver(opts);
    std::ostringstream out;
    SMTLIB2Parser parser(solver, opts, out);
    try {
        int rc = parser.parse_string(script);
        return rc != 0 || !log.errs.empty() || out.str().find("(error") != std::string::npos;
    } catch (const std::exception&) {
        return true;
    }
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

    // 3. Parse all SMT-LIB 2.6 String & RegLan operators + indexed re.^/re.loop + legacy aliases (no check-sat yet)
    {
        std::string parse_script =
            "(set-logic QF_SLIA)\n"
            "(declare-const x String)\n"
            "(declare-const y String)\n"
            "(declare-const z String)\n"
            "(declare-const n Int)\n"
            "(declare-const r RegLan)\n"
            "(assert (= x (str.++ \"abc\" \"\\u0041\\u{1f600}\\u{2ffff}\" y z)))\n"
            "(assert (= (+ (str.len x) 1) n))\n"
            "(assert (str.< x y z))\n"
            "(assert (str.<= x y z))\n"
            "(assert (= (str.at x 0) \"a\"))\n"
            "(assert (= (str.substr x 0 n) y))\n"
            "(assert (str.prefixof \"a\" x))\n"
            "(assert (str.suffixof \"b\" x))\n"
            "(assert (str.contains x y))\n"
            "(assert (= (str.indexof x y 0) 0))\n"
            "(assert (= (str.replace x \"a\" \"b\") y))\n"
            "(assert (= (str.replace_all x \"a\" \"b\") y))\n"
            "(assert (= (str.replace_re x (str.to_re \"a\") \"b\") y))\n"
            "(assert (= (str.replace_re_all x (str.to_re \"a\") \"b\") y))\n"
            "(assert (str.is_digit \"5\"))\n"
            "(assert (= (str.to_code \"A\") 65))\n"
            "(assert (= (str.from_code 65) \"A\"))\n"
            "(assert (= (str.to_int \"42\") 42))\n"
            "(assert (= (str.from_int 42) \"42\"))\n"
            "(assert (str.in_re x (re.union re.none re.all re.allchar (str.to_re \"hi\"))))\n"
            "(assert (str.in_re x (re.inter (re.++ (re.* (re.range \"a\" \"z\")) (re.+ (re.opt (re.comp (str.to_re \"0\")))))\n"
            "                               (re.diff ((_ re.^ 3) re.allchar) ((_ re.loop 1 4) (re.range \"a\" \"f\"))))))\n"
            "(assert (= r (re.++ (str.to.re \"legacy\") re.nostr)))\n"
            "(assert (str.in.re x r))\n"
            "(assert (= (str.to.int x) n))\n"
            "(assert (= (int.to.str n) y))\n";
        std::string out = run_smt(parse_script, false);
        chk_s(trim(out).empty(), "QF_SLIA full SMT-LIB 2.6 parse should succeed cleanly, got: " + out);
    }

    // 4. Echo must NOT decode \u0041 (lexer stays raw; only String term literals decode)
    {
        std::string out = run_smt(
            "(set-logic QF_S)\n"
            "(echo \"\\u0041\")\n",
            false);
        chk_s(trim(out) == "\"\\u0041\"", "echo must preserve raw \\u0041, got: " + out);
    }

    // 5. Term literal decoding + print_term roundtrip via Theory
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

    // 6. Strict logic checks: QF_S allows String/RegLan/str.len/Int numerals, rejects arithmetic ops;
    //    QF_LIA rejects String/RegLan.
    {
        // QF_S valid with str.len and integer literals
        std::string ok_qfs = run_smt(
            "(set-logic QF_S)\n"
            "(declare-const x String)\n"
            "(assert (= (str.at x 0) \"a\"))\n"
            "(assert (= (str.len x) 3))\n",
            false);
        chk(trim(ok_qfs).empty(), "QF_S allows str.at/str.len with Int numerals");

        // QF_S rejects arithmetic '+'
        chk(smt_rejects(
                "(set-logic QF_S)\n"
                "(declare-const x String)\n"
                "(assert (= (+ (str.len x) 1) 2))\n"),
            "QF_S rejects arithmetic '+'");

        // QF_LIA rejects String sort
        chk(smt_rejects(
                "(set-logic QF_LIA)\n"
                "(declare-const x String)\n"),
            "QF_LIA rejects String sort");

        // QF_LIA rejects RegLan sort
        chk(smt_rejects(
                "(set-logic QF_LIA)\n"
                "(declare-const r RegLan)\n"),
            "QF_LIA rejects RegLan sort");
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
// Phase 2: Core CDCL(T) Word Equations, Cycles, QF_SLIA Lengths,
//          Disequalities, Cardinality, Push/Pop, Assumptions, Proof Guard,
//          Parikh Refuter & --check-models
// =========================================================================
void test_phase2_core_word_eqs_and_slia() {
    // 1. Basic word equations & prefix/suffix unification (QF_S + --check-models)
    {
        std::string res = run_smt(
            "(set-logic QF_S)\n"
            "(declare-const x String)\n"
            "(declare-const y String)\n"
            "(assert (= (str.++ x \"ab\") \"cab\"))\n"
            "(assert (= (str.++ \"c\" y) (str.++ x \"def\")))\n"
            "(check-sat)\n");
        chk_s(trim(res) == "sat", "basic QF_S word equation SAT, got: " + res);
    }
    {
        std::string res = run_smt(
            "(set-logic QF_S)\n"
            "(declare-const x String)\n"
            "(declare-const y String)\n"
            "(assert (= (str.++ \"a\" x) (str.++ \"b\" y)))\n"
            "(check-sat)\n");
        chk_s(trim(res) == "unsat", "prefix mismatch UNSAT, got: " + res);
    }
    {
        // Multi-variable Nielsen splitting
        std::string res = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-const x String)\n"
            "(declare-const y String)\n"
            "(assert (= (str.++ x y) (str.++ y x)))\n"
            "(assert (= (str.len x) 2))\n"
            "(assert (= (str.len y) 3))\n"
            "(assert (distinct x \"aa\"))\n"
            "(check-sat)\n");
        chk_s(trim(res) == "sat", "commuting xy=yx with len 2,3 SAT, got: " + res);
    }
    {
        // a ++ b = c ++ d with len(a) = len(c) and a != c -> UNSAT
        std::string res = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-const a String)\n"
            "(declare-const b String)\n"
            "(declare-const c String)\n"
            "(declare-const d String)\n"
            "(assert (= (str.++ a b) (str.++ c d)))\n"
            "(assert (= (str.len a) (str.len c)))\n"
            "(assert (distinct a c))\n"
            "(check-sat)\n");
        chk_s(trim(res) == "unsat", "a++b = c++d & len(a)=len(c) & a!=c UNSAT, got: " + res);
    }

    // 2. S-Cycle detection
    {
        std::string res = run_smt(
            "(set-logic QF_S)\n"
            "(declare-const x String)\n"
            "(assert (= x (str.++ \"a\" x)))\n"
            "(check-sat)\n");
        chk_s(trim(res) == "unsat", "direct cycle x = \"a\"++x UNSAT, got: " + res);
    }
    {
        std::string res = run_smt(
            "(set-logic QF_S)\n"
            "(declare-const x String)\n"
            "(declare-const y String)\n"
            "(assert (= x (str.++ y \"a\")))\n"
            "(assert (= y (str.++ x \"b\")))\n"
            "(check-sat)\n");
        chk_s(trim(res) == "unsat", "mutual cycle x=y++\"a\", y=x++\"b\" UNSAT, got: " + res);
    }
    {
        std::string res = run_smt(
            "(set-logic QF_S)\n"
            "(declare-const x String)\n"
            "(declare-const y String)\n"
            "(assert (= x (str.++ y x)))\n"
            "(push 1)\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (distinct y \"\"))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk_s(res == "sat\nunsat\n", "cycle x=y++x forces y=\"\", got: " + res);
    }

    // 3. QF_SLIA lengths, non-negativity, empty equivalence, cardinality
    {
        std::string res = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-const x String)\n"
            "(declare-const y String)\n"
            "(push 1)\n"
            "(assert (< (str.len x) 0))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (= (str.len x) 0))\n"
            "(assert (distinct x \"\"))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (= (str.len x) 0))\n"
            "(assert (= (str.len y) 0))\n"
            "(assert (distinct x y))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (= (str.len (str.++ x y)) 5))\n"
            "(assert (= (str.len x) 2))\n"
            "(assert (= y \"abc\"))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk_s(res == "unsat\nunsat\nunsat\nsat\n", "QF_SLIA length invariants & cardinality, got: " + res);
    }

    // 4. Disequalities & distinct length-1 strings (verified by --check-models)
    {
        std::string res = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-const a String)\n"
            "(declare-const b String)\n"
            "(declare-const c String)\n"
            "(declare-const d String)\n"
            "(assert (= (str.len a) 1))\n"
            "(assert (= (str.len b) 1))\n"
            "(assert (= (str.len c) 1))\n"
            "(assert (= (str.len d) 1))\n"
            "(assert (distinct a b c d))\n"
            "(check-sat)\n");
        chk_s(trim(res) == "sat", "4 distinct len-1 strings SAT with model check, got: " + res);
    }

    // 5. Incremental push/pop and check-sat-assuming
    {
        std::string res = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-const x String)\n"
            "(declare-const p Bool)\n"
            "(declare-const q Bool)\n"
            "(assert (=> p (= x \"hello\")))\n"
            "(assert (=> q (= (str.len x) 3)))\n"
            "(check-sat-assuming (p q))\n"
            "(check-sat-assuming (p (not q)))\n"
            "(check-sat-assuming ((not p) q))\n");
        chk_s(res == "unsat\nsat\nsat\n", "check-sat-assuming UNSAT/SAT/SAT, got: " + res);
    }

    // 6. Proof & interpolant mode guard (must reject cleanly without crash)
    {
        chk(smt_rejects(
                "(set-option :produce-proofs true)\n"
                "(set-logic QF_S)\n"
                "(declare-const x String)\n"
                "(assert (= x \"a\"))\n"
                "(check-sat)\n"),
            "produce-proofs with QF_S must be rejected cleanly");
        chk(smt_rejects(
                "(set-option :produce-interpolants true)\n"
                "(set-logic QF_SLIA)\n"
                "(declare-const x String)\n"
                "(assert (= (str.len x) 1))\n"
                "(check-sat)\n"),
            "produce-interpolants with QF_SLIA must be rejected cleanly");
    }

    // 7. Parikh Refuter (unsat letter-count/parity contradictions + sound SAT non-refutation)
    {
        std::string res1 = run_smt(
            "(set-logic QF_S)\n"
            "(declare-const x String)\n"
            "(declare-const y String)\n"
            "(assert (= (str.++ x \"a\" y) (str.++ y \"b\" x)))\n"
            "(check-sat)\n");
        chk_s(trim(res1) == "unsat", "Parikh letter-count contradiction x++a++y = y++b++x UNSAT, got: " + res1);

        std::string res2 = run_smt(
            "(set-logic QF_S)\n"
            "(declare-const x String)\n"
            "(declare-const y String)\n"
            "(assert (= (str.++ x x \"a\") (str.++ y y)))\n"
            "(check-sat)\n");
        chk_s(trim(res2) == "unsat", "Parikh parity contradiction xx++a = yy UNSAT, got: " + res2);

        std::string res3 = run_smt(
            "(set-logic QF_S)\n"
            "(declare-const x String)\n"
            "(declare-const y String)\n"
            "(assert (= (str.++ x \"ab\" y) (str.++ y \"ba\" x)))\n"
            "(check-sat)\n");
        chk_s(trim(res3) == "sat", "SAT word equation x++ab++y = y++ba++x must not be falsely refuted, got: " + res3);
    }

    // 8. Empty assertion QF_S produces valid model
    {
        std::string res = run_smt(
            "(set-logic QF_S)\n"
            "(declare-const x String)\n"
            "(check-sat)\n"
            "(get-model)\n");
        chk_s(res.find("sat\n") == 0 && res.find("define-fun x") != std::string::npos,
              "empty assertion QF_S get-model, got: " + res);
    }

    std::cout << "[PASS] test_phase2_core_word_eqs_and_slia\n";
}

// =========================================================================
// Phase 3: Extended Functions (ExtfSolver) & Ostrich PeriodicRewriter
// =========================================================================
void test_phase3_extf_and_periodic() {
    // 1. PeriodicRewriter::compute_primitive_root unit checks
    {
        chk(PeriodicRewriter::compute_primitive_root(UString{}) == UString{}, "root of empty");
        chk(PeriodicRewriter::compute_primitive_root(UString::from_ascii("aaaa")) == UString::from_ascii("a"),
            "root of aaaa == a");
        chk(PeriodicRewriter::compute_primitive_root(UString::from_ascii("ababab")) == UString::from_ascii("ab"),
            "root of ababab == ab");
        chk(PeriodicRewriter::compute_primitive_root(UString::from_ascii("aba")) == UString::from_ascii("aba"),
            "root of aba == aba");
        chk(PeriodicRewriter::compute_primitive_root(UString::from_ascii("abcabc")) == UString::from_ascii("abc"),
            "root of abcabc == abc");
    }

    // 2. Ostrich PeriodicRewriter end-to-end tests
    {
        std::string res = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-const x String)\n"
            "(declare-const y String)\n"
            "(assert (str.in_re x (re.* (str.to_re \"ab\"))))\n"
            "(assert (str.in_re y (re.* (str.to_re \"ab\"))))\n"
            "(push 1)\n"
            "(assert (not (str.contains x y)))\n"
            "(assert (>= (str.len x) (str.len y)))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (not (str.prefixof x y)))\n"
            "(assert (<= (str.len x) (str.len y)))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (not (str.suffixof x y)))\n"
            "(assert (<= (str.len x) (str.len y)))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (distinct x y))\n"
            "(assert (= (str.len x) (str.len y)))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (not (str.contains x y)))\n"
            "(assert (< (str.len x) (str.len y)))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk_s(res == "unsat\nunsat\nunsat\nunsat\nsat\n", "PeriodicRewriter collapses, got: " + res);
    }
    {
        // Fine-Wilf root conflict: x in (ab)* /\ x in (ba)* /\ x != "" -> UNSAT
        std::string res = run_smt(
            "(set-logic QF_S)\n"
            "(declare-const x String)\n"
            "(assert (str.in_re x (re.* (str.to_re \"ab\"))))\n"
            "(assert (str.in_re x (re.* (str.to_re \"ba\"))))\n"
            "(assert (distinct x \"\"))\n"
            "(check-sat)\n");
        chk_s(trim(res) == "unsat", "Fine-Wilf root conflict UNSAT, got: " + res);
    }

    // 3. str.contains / str.prefixof / str.suffixof
    {
        std::string res = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-const x String)\n"
            "(push 1)\n"
            "(assert (str.contains x \"ab\"))\n"
            "(assert (str.contains x \"bc\"))\n"
            "(assert (= (str.len x) 3))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (str.contains x \"ab\"))\n"
            "(assert (str.contains x \"cd\"))\n"
            "(assert (= (str.len x) 3))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (str.prefixof \"ab\" x))\n"
            "(assert (str.suffixof \"bc\" x))\n"
            "(assert (= (str.len x) 3))\n"
            "(assert (distinct x \"abc\"))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk_s(res == "sat\nunsat\nunsat\n", "contains/prefixof/suffixof, got: " + res);
    }

    // 4. str.at / str.substr / str.indexof / str.replace / str.replace_all
    {
        std::string res = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-const x String)\n"
            "(assert (= (str.substr x 1 3) \"bcd\"))\n"
            "(assert (= (str.at x 0) \"a\"))\n"
            "(assert (= (str.len x) 4))\n"
            "(check-sat)\n"
            "(push 1)\n"
            "(assert (distinct x \"abcd\"))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk_s(res == "sat\nunsat\n", "substr + at reconstruction, got: " + res);
    }
    {
        std::string res = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-const x String)\n"
            "(assert (= (str.indexof x \"a\" 0) 2))\n"
            "(assert (= (str.len x) 3))\n"
            "(check-sat)\n"
            "(push 1)\n"
            "(assert (= (str.at x 1) \"a\"))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk_s(res == "sat\nunsat\n", "indexof leftmost semantics, got: " + res);
    }
    {
        std::string res = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-const x String)\n"
            "(assert (= (str.replace x \"a\" \"bb\") \"cbbd\"))\n"
            "(assert (str.contains x \"a\"))\n"
            "(check-sat)\n");
        chk_s(trim(res) == "sat", "str.replace SAT with model check, got: " + res);
    }
    {
        std::string res = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-const x String)\n"
            "(assert (= (str.replace_all x \"a\" \"b\") \"bbb\"))\n"
            "(assert (= (str.len x) 3))\n"
            "(assert (str.contains x \"a\"))\n"
            "(check-sat)\n");
        chk_s(trim(res) == "sat", "str.replace_all SAT with model check, got: " + res);
    }

    // 5. str.< / str.<= / str.is_digit / str.to_code / str.from_code / str.to_int / str.from_int
    {
        std::string res = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-const c String)\n"
            "(assert (str.< \"a\" c \"c\"))\n"
            "(assert (= (str.len c) 1))\n"
            "(check-sat)\n"
            "(push 1)\n"
            "(assert (distinct c \"b\"))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk_s(res == "sat\nunsat\n", "str.< between a and c, got: " + res);
    }
    {
        std::string res = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-const c String)\n"
            "(declare-const n Int)\n"
            "(assert (str.is_digit c))\n"
            "(assert (= (str.to_code c) 53))\n"
            "(assert (= (str.from_code n) \"A\"))\n"
            "(check-sat)\n"
            "(push 1)\n"
            "(assert (or (distinct c \"5\") (distinct n 65)))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk_s(res == "sat\nunsat\n", "is_digit + to_code + from_code, got: " + res);
    }
    {
        std::string res = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-const s String)\n"
            "(declare-const n Int)\n"
            "(assert (= (str.to_int s) 42))\n"
            "(assert (= (str.len s) 2))\n"
            "(assert (= (str.from_int n) \"123\"))\n"
            "(check-sat)\n"
            "(push 1)\n"
            "(assert (or (distinct s \"42\") (distinct n 123)))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk_s(res == "sat\nunsat\n", "to_int + from_int, got: " + res);
    }

    std::cout << "[PASS] test_phase3_extf_and_periodic\n";
}

// =========================================================================
// Phase 4: Z3 SymbolicDerive, Ostrich RegexLengthAbs, cvc5 RegExpSolver
// =========================================================================
void test_phase4_regex_symbolic_derive_and_len_abs() {
    // 1. Direct SymbolicDerive unit tests (Z3 2026 symbolic derivatives)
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

    // 2. End-to-end SMT-LIB regex ops (re.inter, re.comp, re.diff, re.range, Unicode, re.^, re.loop)
    {
        std::string res = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-const x String)\n"
            "(assert (str.in_re x (re.inter (re.* (re.range \"a\" \"z\"))\n"
            "                               (re.comp (re.++ re.all (str.to_re \"a\") re.all)))))\n"
            "(assert (= (str.len x) 3))\n"
            "(check-sat)\n");
        chk_s(trim(res) == "sat", "re.inter + re.comp + len SAT with model check, got: " + res);
    }
    {
        std::string res = run_smt(
            "(set-logic QF_S)\n"
            "(declare-const x String)\n"
            "(push 1)\n"
            "(assert (str.in_re x (re.range \"a\" \"f\")))\n"
            "(assert (not (str.in_re x (re.range \"a\" \"z\"))))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (str.in_re x (re.range \"0\" \"9\")))\n"
            "(assert (str.in_re x (re.range \"a\" \"z\")))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk_s(res == "unsat\nunsat\n", "regex inclusion & disjointness conflicts, got: " + res);
    }
    {
        std::string res = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-const x String)\n"
            "(assert (str.in_re x (re.range \"\\u{1f600}\" \"\\u{1f605}\")))\n"
            "(assert (= (str.to_code x) 128515))\n"
            "(check-sat)\n");
        chk_s(trim(res) == "sat", "Unicode re.range + str.to_code SAT with model check, got: " + res);
    }
    {
        std::string res = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-const x String)\n"
            "(assert (str.in_re x ((_ re.^ 3) (re.range \"0\" \"9\"))))\n"
            "(push 1)\n"
            "(assert (= (str.len x) 3))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (= (str.len x) 4))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk_s(res == "sat\nunsat\n", "(_ re.^ 3) with len 3 SAT / len 4 UNSAT, got: " + res);
    }

    // 3. Ostrich RegexLengthAbs (periodicity, min_len, max_len, narrow interval)
    {
        std::string res = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-const x String)\n"
            "(push 1)\n"
            "(assert (str.in_re x (re.* (str.to_re \"abc\"))))\n"
            "(assert (= (str.len x) 10))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (str.in_re x (re.* (str.to_re \"abc\"))))\n"
            "(assert (= (str.len x) 9))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (str.in_re x ((_ re.loop 1 3) (str.to_re \"ab\"))))\n"
            "(assert (= (str.len x) 8))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (str.in_re x (re.union (str.to_re \"a\") (str.to_re \"aaaaa\"))))\n"
            "(assert (>= (str.len x) 2))\n"
            "(assert (<= (str.len x) 4))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk_s(res == "unsat\nsat\nunsat\nunsat\n", "Ostrich RegexLengthAbs tests, got: " + res);
    }

    std::cout << "[PASS] test_phase4_regex_symbolic_derive_and_len_abs\n";
}

// =========================================================================
// Phase 5: Combined Logics (QF_UFSLIA, QF_AUFSLIA) & Feature Flag Sanity
// =========================================================================
void test_phase5_combined_logics_and_models() {
    // 1. QF_UFSLIA (UF + Strings + Regex + LIA + --check-models)
    {
        std::string res = run_smt(
            "(set-logic QF_UFSLIA)\n"
            "(declare-fun f (String) Int)\n"
            "(declare-const x String)\n"
            "(declare-const y String)\n"
            "(assert (= (f x) 1))\n"
            "(assert (= (f y) 2))\n"
            "(assert (str.in_re x (re.+ (re.range \"a\" \"z\"))))\n"
            "(assert (str.in_re y (re.+ (re.range \"a\" \"z\"))))\n"
            "(assert (= (str.len x) 1))\n"
            "(assert (= (str.len y) 1))\n"
            "(check-sat)\n"
            "(push 1)\n"
            "(assert (= x y))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk_s(res == "sat\nunsat\n", "QF_UFSLIA UF+Strings+Regex+LIA, got: " + res);
    }

    // 2. QF_AUFSLIA (Arrays over String keys/values + UF + LIA + --check-models)
    {
        std::string res = run_smt(
            "(set-logic QF_AUFSLIA)\n"
            "(declare-const a (Array String Int))\n"
            "(declare-const x String)\n"
            "(declare-const y String)\n"
            "(assert (= (str.++ x \"b\") \"ab\"))\n"
            "(assert (= y \"a\"))\n"
            "(push 1)\n"
            "(assert (= (select (store a x 42) y) 42))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (distinct (select (store a x 42) y) 42))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk_s(res == "sat\nunsat\n", "QF_AUFSLIA Arrays+Strings, got: " + res);
    }

    // 3. Regressions: compound NF negated regex (Norn/ChunkSplit), RegLan equality, feature-flag toggles
    {
        // Compound NF negated regex inclusion -> UNSAT (Norn/ChunkSplit regression)
        std::string res = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-const x String)\n"
            "(assert (str.in_re x (re.* (re.union (str.to_re \"a\") (str.to_re \"b\")))))\n"
            "(assert (not (str.in_re (str.++ x \"z\")\n"
            "              (re.* (re.union (str.to_re \"z\") (str.to_re \"a\") (str.to_re \"b\") (str.to_re \"c\"))))))\n"
            "(check-sat)\n");
        chk_s(trim(res) == "unsat", "Norn/ChunkSplit compound NF negated regex UNSAT, got: " + res);
    }
    {
        // Ground RegLan equalities & disequalities with --check-models
        std::string res = run_smt(
            "(set-logic QF_S)\n"
            "(push 1)\n"
            "(assert (= (re.inter (re.range \"a\" \"z\") (re.range \"0\" \"9\")) re.none))\n"
            "(check-sat)\n"
            "(pop 1)\n"
            "(push 1)\n"
            "(assert (= (re.range \"a\" \"z\") (re.range \"0\" \"9\")))\n"
            "(check-sat)\n"
            "(pop 1)\n");
        chk_s(res == "sat\nunsat\n", "RegLan equality SAT/UNSAT with model check, got: " + res);
    }
    {
        // Feature-flag toggles (:strings-periodic, :strings-len-abs, :strings-parikh off)
        std::string res = run_smt(
            "(set-option :strings-periodic false)\n"
            "(set-option :strings-len-abs false)\n"
            "(set-option :strings-parikh false)\n"
            "(set-logic QF_SLIA)\n"
            "(declare-const x String)\n"
            "(assert (str.in_re x (re.* (str.to_re \"ab\"))))\n"
            "(assert (= (str.len x) 4))\n"
            "(check-sat)\n");
        chk_s(trim(res) == "sat", "Strings solved cleanly with fusion flags disabled, got: " + res);
    }

    // 4. Regressions from cvc5 string regression suite (#51)
    {
        // #51.1: Comp(kReEps) inside re.comp(re.++ (re.* re.allchar) (re.range "a" "z"))
        std::string r1 = run_smt(
            "(set-logic QF_S)\n"
            "(assert (str.in_re \"a\" (re.comp (re.++ (re.* re.allchar) (re.range \"a\" \"z\")))))\n"
            "(check-sat)\n");
        chk_s(trim(r1) == "unsat", "#51.1 Comp(eps) in mk_inter UNSAT, got: " + r1);

        // #51.2: indexof with unconditional substr in condition (issue11890-eec-model)
        std::string r2 = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-fun x () String)\n"
            "(declare-fun y () String)\n"
            "(assert (= y (str.++ \"a\" x)))\n"
            "(assert (not (= (str.indexof y x 1) 1)))\n"
            "(check-sat)\n");
        chk_s(trim(r2) == "unsat", "#51.2 indexof branch-guard UNSAT, got: " + r2);

        // #51.3: RegLan equivalence congruence in UF and Datatypes
        std::string r3a = run_smt(
            "(set-logic ALL)\n"
            "(declare-fun f (RegLan) Int)\n"
            "(assert (not (= (f (re.++ (re.* (str.to_re \"A\")) (str.to_re \"A\")))\n"
            "                (f (re.+ (str.to_re \"A\"))))))\n"
            "(check-sat)\n");
        chk_s(trim(r3a) == "unsat", "#51.3a RegLan UF congruence UNSAT, got: " + r3a);

        std::string r3b = run_smt(
            "(set-logic ALL)\n"
            "(declare-datatype List ((cons (head RegLan) (tail List)) (nil)))\n"
            "(assert (not (= (cons (re.++ (re.* (str.to_re \"A\")) (str.to_re \"A\")) nil)\n"
            "                (cons (re.+ (str.to_re \"A\")) nil))))\n"
            "(check-sat)\n");
        chk_s(trim(r3b) == "unsat", "#51.3b RegLan DT congruence UNSAT, got: " + r3b);

        // #51.4: Huge unmaterializable string length (> 10^6) under --check-models
        std::string r4 = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-const x String)\n"
            "(assert (= (str.len x) 1000000000000))\n"
            "(check-sat)\n");
        chk_s(trim(r4) == "sat", "#51.4 huge string length SAT without false model error, got: " + r4);

        // #51.5: SMT-LIB 2.6 (_ char #xH) hex-indexed character literals
        std::string r5 = run_smt(
            "(set-logic QF_S)\n"
            "(assert (= (_ char #x0D4) \"\\u00d4\"))\n"
            "(assert (= (_ char #xAF) \"\\u{af}\"))\n"
            "(assert (= (_ char #x2FFFF) \"\\u{2ffff}\"))\n"
            "(check-sat)\n");
        chk_s(trim(r5) == "sat", "#51.5 (_ char #xH) SAT, got: " + r5);

        // #61: Incremental push/pop pending_len_intro_ & distinct model regressions (smtfuzz s101970, s102978)
        std::string r6a = run_smt(
            "(set-logic QF_S)\n"
            "(declare-fun v0 () Bool)(declare-fun v1 () Bool)(declare-fun v5 () Bool)\n"
            "(declare-fun str2 () String)(declare-fun str3 () String)(declare-fun str7 () String)\n"
            "(declare-fun str8 () String)(declare-fun str13 () String)(declare-fun str16 () String)(declare-fun str17 () String)\n"
            "(assert (distinct str7 str2 str13 str17 str8))\n"
            "(assert (or (=> v1 (str.prefixof str3 str16)) v5 v0 v0 v0))\n"
            "(push 1)(check-sat)(pop 1)\n"
            "(check-sat)(check-sat)\n"
            "(push 1)(pop 1)\n"
            "(check-sat)\n");
        chk_s(r6a == "sat\nsat\nsat\nsat\n", "#61a incremental push/pop distinct s101970, got: " + r6a);

        std::string r6b = run_smt(
            "(set-logic QF_S)\n"
            "(declare-fun v2 () Bool)\n"
            "(declare-fun str2 () String)(declare-fun str8 () String)(declare-fun str9 () String)\n"
            "(declare-fun str10 () String)(declare-fun str12 () String)(declare-fun str13 () String)\n"
            "(assert (=> v2 (str.in_re str12 (str.to_re str10))))\n"
            "(assert (distinct str8 (str.++ str9 str2)))\n"
            "(push 1)(check-sat)(pop 1)\n"
            "(assert (=> (str.in_re str13 (str.to_re str10)) (str.in_re str8 re.all)))\n"
            "(check-sat)\n");
        chk_s(r6b == "sat\nsat\n", "#61b incremental push/pop distinct s102978, got: " + r6b);

        // #62a: Soundness regression for emit_guarded_concl preserving all AND conjuncts on conflict
        //       (previously dropped trailing conjuncts permanently after lemma_seen_ recorded them).
        std::string r62a = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-fun x () String)\n"
            "(assert (not (= (let ((a (re.* re.allchar))) "
            "  (str.in_re x (re.++ re.allchar a (str.to_re \"AC\") a (str.to_re \"CA\") a)))\n"
            "  (let ((i (str.indexof x \"AC\" 1))) "
            "  (and (not (= i (- 1))) (not (= (str.indexof x \"CA\" (+ i 2)) (- 1))))))))\n"
            "(assert (<= (str.len x) 6))\n"
            "(check-sat)\n");
        chk_s(trim(r62a) == "unsat", "#62a emit_guarded_concl soundness UNSAT, got: " + r62a);

        // #62b: Deeply nested (- (- ... (str.len x) 1) ... 1) affine cancellation soundness (> 32 deep)
        {
            std::string expr = "(str.len x)";
            for (int k = 0; k < 40; ++k) expr = "(- " + expr + " 1)";
            std::string r62b = run_smt(
                "(set-logic QF_SLIA)\n"
                "(declare-fun x () String)\n"
                "(assert (= " + expr + " 0))\n"
                "(assert (= (str.len x) 40))\n"
                "(check-sat)\n");
            chk_s(trim(r62b) == "sat", "#62b deep nested minus SAT, got: " + r62b);
        }

        // #62c: Large bounded regex loop (ReDoS attack template) with --check-models structural match
        std::string r62c = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-fun x1 () RegLan)(declare-fun x2 () RegLan)(declare-fun x3 () RegLan)\n"
            "(declare-fun s1 () String)(declare-fun s2 () String)(declare-fun s3 () String)\n"
            "(assert (= x1 (re.++ (re.* re.allchar) (str.to_re \"Mobile\") (re.* re.allchar))))\n"
            "(assert (= x2 (re.++ (str.to_re \"Mozilla\") "
            "  (re.union (str.to_re \" \") (re.inter re.allchar (re.comp (str.to_re \" \")))) re.all)))\n"
            "(assert (= x3 (str.to_re \"!!\")))\n"
            "(assert (str.in_re s1 (re.++ x2 ((_ re.loop 5000 5000) x1) x3)))\n"
            "(assert (str.in_re s2 x3))\n"
            "(assert (= s3 (str.++ s1 s2)))\n"
            "(assert (<= 1 (str.len s2)))\n"
            "(check-sat)\n");
        chk_s(trim(r62c) == "sat", "#62c large re.loop 5000 SAT+model, got: " + r62c);

        // #62d: Subsequence-intersection non-emptiness & re.all/re.allchar commutation
        std::string r62d = run_smt(
            "(set-logic QF_S)\n"
            "(assert (= (re.inter "
            "  (re.++ re.all re.allchar re.all (str.to_re \"ab\") re.all (str.to_re \"cd\") re.all) "
            "  (re.++ re.all (str.to_re \"xy\") re.all re.allchar re.all (str.to_re \"z\"))) re.none))\n"
            "(check-sat)\n");
        chk_s(trim(r62d) == "unsat", "#62d subsequence intersection non-empty => UNSAT, got: " + r62d);

        // #62e: Commuted (+) canonicalization & indexof/substr split collapse
        std::string r62e = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-fun s () String)\n"
            "(assert (str.contains s \"@\"))\n"
            "(assert (= (str.substr s 0 (str.indexof s \"@\" 0)) \"alice\"))\n"
            "(assert (= (str.substr s (+ 1 (str.indexof s \"@\" 0)) "
            "           (- (str.len s) (+ (str.indexof s \"@\" 0) 1))) \"example.com\"))\n"
            "(assert (not (= s \"alice@example.com\")))\n"
            "(check-sat)\n");
        chk_s(trim(r62e) == "unsat", "#62e indexof/substr split collapse UNSAT, got: " + r62e);

        // #63a: Wave 5A — Star(C) \cap .+ == C+, (C+)^{lo,hi} == C^{lo,lo} ++ C*, ReDoS loop 5000
        std::string r63a = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-fun s () String)\n"
            "(assert (str.in_re s (re.++ (str.to_re \"/\") "
            "  ((_ re.loop 5000 5000) (re.inter (re.* (re.range \"a\" \"z\")) (re.++ re.allchar re.all))) "
            "  (str.to_re \"!\"))))\n"
            "(assert (= (str.len s) 5002))\n"
            "(check-sat)\n");
        chk_s(trim(r63a) == "sat", "#63a Wave 5A ReDoS loop 5000 SAT+model, got: " + r63a);

        // #63b: Wave 5B — str.at/substr/prefixof/contains rewrites & CharClass* -> to_code propagation
        std::string r63b = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-fun x () String)\n"
            "(assert (str.in_re x (re.+ (re.range \"0\" \"1\"))))\n"
            "(assert (>= (str.len x) 2))\n"
            "(assert (>= (ite (str.prefixof \"-\" (str.at x (- (str.len x) 2))) "
            "  (- (str.to_int (str.substr (str.at x (- (str.len x) 2)) 1 (- (str.len (str.at x (- (str.len x) 2))) 1)))) "
            "  (str.to_int (str.at x (- (str.len x) 2)))) 3))\n"
            "(check-sat)\n");
        chk_s(trim(r63b) == "unsat", "#63b Wave 5B binary-digit to_code bound UNSAT, got: " + r63b);

        // #63c: Wave 5B — str.contains(const, str.at(x, i)) -> regex + nested substr collapse
        std::string r63c = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-fun x () String)\n"
            "(assert (str.contains \"0123456789ABCDEFabcdef\" (str.at x 2)))\n"
            "(assert (= (str.at x 2) \"g\"))\n"
            "(check-sat)\n");
        chk_s(trim(r63c) == "unsat", "#63c Wave 5B hex contains(const, str.at) UNSAT, got: " + r63c);

        // #63d: Wave 5B — str.to_int(x) > 0 <=> [0-9]* [1-9] [0-9]* + ite comparison push
        std::string r63d = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-fun x () String)\n"
            "(assert (str.in_re x (re.+ (str.to_re \"0\"))))\n"
            "(assert (> (ite (str.prefixof \"-\" x) (- (str.to_int (str.substr x 1 (- (str.len x) 1)))) (str.to_int x)) 0))\n"
            "(check-sat)\n");
        chk_s(trim(r63d) == "unsat", "#63d Wave 5B to_int > 0 regex rewrite UNSAT, got: " + r63d);

        // #63e: Wave 5B — str.replace_re_all(x, re.allchar, "") -> ""
        std::string r63e = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-fun x () String)\n"
            "(assert (= (str.replace_re_all x (re.inter re.allchar (re.* re.allchar)) \"\") \"a\"))\n"
            "(check-sat)\n");
        chk_s(trim(r63e) == "unsat", "#63e Wave 5B replace_re_all(x, allchar, \"\") UNSAT, got: " + r63e);

        // #63f: Wave 5B — leftmost str.replace collapse after str.indexof (Python .lower())
        std::string r63f = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-fun x () String)\n"
            "(assert (str.contains x \"V\"))\n"
            "(assert (let ((i (+ (str.indexof x \"V\" 0) 1))) "
            "  (let ((y (str.++ (str.replace (str.substr x 0 i) \"V\" \"v\") (str.substr x i (- (str.len x) i))))) "
            "    (and (not (str.contains (str.substr x i (- (str.len x) i)) \"V\")) (str.contains y \"V\")))))\n"
            "(check-sat)\n");
        chk_s(trim(r63f) == "unsat", "#63f Wave 5B leftmost str.replace collapse UNSAT, got: " + r63f);

        // #63g: Wave 5B — staged replace_all base-case polarity & singular-concat safe witness leaf
        std::string r63g = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-fun x () String)(declare-fun y () String)(declare-fun z () String)\n"
            "(declare-fun p () String)(declare-fun q () String)\n"
            "(assert (= y (str.replace_all x \"\\\\r\" \"\")))\n"
            "(assert (= z (str.replace_all y \"\\\\n\" \"\")))\n"
            "(assert (= z (str.++ p z q)))\n"
            "(assert (str.in_re z (re.++ (str.to_re \"exec\") (re.+ (re.union (str.to_re \"s\") (str.to_re \"+\"))) (str.to_re \"p\"))))\n"
            "(assert (> (+ (str.len x) (str.len z)) 50))\n"
            "(check-sat)\n");
        chk_s(trim(r63g) == "sat", "#63g Wave 5B staged replace_all + safe leaf SAT+model, got: " + r63g);

        // #63h: Wave 5C — Parikh character-histogram refutation on balanced-var prefix (Kepler)
        std::string r63h = run_smt(
            "(set-logic QF_SLIA)\n"
            "(declare-fun x1 () String)(declare-fun x2 () String)(declare-fun x3 () String)(declare-fun x4 () String)\n"
            "(assert (= (str.++ x2 \"abbcd\" x3 x1) (str.++ x3 \"cbbaa\" x2 \"ab\" x4)))\n"
            "(check-sat)\n");
        chk_s(trim(r63h) == "unsat", "#63h Wave 5C Parikh histogram prefix refutation UNSAT, got: " + r63h);

        // #63i: Wave 5C — multi-component Star(CharClass) NF decomposition & linear-time large concat
        {
            std::string smt = "(set-logic QF_S)\n(declare-fun a () String)\n(assert (= a \"FFFFFFFFFF\"))\n(assert (str.contains (str.++ ";
            for (int k = 0; k < 400; ++k) smt += "a ";
            smt += "\"1\" a) (str.++ ";
            for (int k = 0; k < 50; ++k) smt += "a ";
            smt += "\"1\")))\n(check-sat)\n";
            std::string r63i = run_smt(smt);
            chk_s(trim(r63i) == "sat", "#63i Wave 5C large ground concat SAT, got: " + r63i);
        }

        // #64a: MorphismSolver — 1-char replace_all pre-image SAT (RNA-style 4-step chain)
        {
            std::string r64a = run_smt(
                "(set-logic QF_S)\n"
                "(declare-fun x0 () String)(declare-fun x1 () String)\n"
                "(declare-fun x2 () String)(declare-fun x3 () String)(declare-fun x4 () String)\n"
                "(assert (= x1 (str.replace_all x0 \"u\" \"A\")))\n"
                "(assert (= x2 (str.replace_all x1 \"a\" \"T\")))\n"
                "(assert (= x3 (str.replace_all x2 \"g\" \"C\")))\n"
                "(assert (= x4 (str.replace_all x3 \"c\" \"G\")))\n"
                "(assert (= x4 \"ACGTACGTACGTACGT\"))\n"
                "(assert (str.contains x0 \"ugca\"))\n"
                "(check-sat)\n");
            chk_s(trim(r64a) == "sat", "#64a MorphismSolver RNA pre-image SAT+model, got: " + r64a);
        }

        // #64b: MorphismSolver — 1-char replace_all pre-image UNSAT (impossible contains)
        {
            std::string r64b = run_smt(
                "(set-logic QF_S)\n"
                "(declare-fun x0 () String)(declare-fun x1 () String)\n"
                "(declare-fun x2 () String)(declare-fun x3 () String)(declare-fun x4 () String)\n"
                "(assert (= x1 (str.replace_all x0 \"u\" \"A\")))\n"
                "(assert (= x2 (str.replace_all x1 \"a\" \"T\")))\n"
                "(assert (= x3 (str.replace_all x2 \"g\" \"C\")))\n"
                "(assert (= x4 (str.replace_all x3 \"c\" \"G\")))\n"
                "(assert (= x4 \"ACGTACGTACGTACGT\"))\n"
                "(assert (str.contains x0 \"gggg\"))\n"
                "(check-sat)\n");
            chk_s(trim(r64b) == "unsat", "#64b MorphismSolver RNA pre-image UNSAT, got: " + r64b);
        }

        // #64c: MorphismSolver — equal-length chain & str.at char-map projection (transducer-plus)
        {
            std::string r64c = run_smt(
                "(set-logic QF_SLIA)\n"
                "(declare-fun s () String)(declare-fun t1 () String)(declare-fun t2 () String)\n"
                "(declare-fun i () Int)\n"
                "(assert (= t1 (str.replace_all s \"a\" \"A\")))\n"
                "(assert (= t2 (str.replace_all t1 \"b\" \"B\")))\n"
                "(assert (= (str.at s i) \"a\"))\n"
                "(assert (not (= (str.at t2 i) \"A\")))\n"
                "(check-sat)\n");
            chk_s(trim(r64c) == "unsat", "#64c MorphismSolver str.at char-map projection UNSAT, got: " + r64c);
        }

        // #64d: MorphismSolver — PCP homomorphism equality SAT & M-gram UNSAT
        {
            // Classic SAT PCP instance: 2->(1, 111), 3->(10111, 10), 4->(10, 0) => witness "3224"
            std::string r64d_sat = run_smt(
                "(set-logic QF_S)\n"
                "(declare-fun x () String)\n"
                "(declare-fun a1 () String)(declare-fun a2 () String)(declare-fun a3 () String)\n"
                "(declare-fun b1 () String)(declare-fun b2 () String)(declare-fun b3 () String)\n"
                "(assert (str.in_re x (re.+ (re.union (str.to_re \"2\") (str.to_re \"3\") (str.to_re \"4\")))))\n"
                "(assert (= a1 (str.replace_all x \"2\" \"1\")))\n"
                "(assert (= a2 (str.replace_all a1 \"3\" \"10111\")))\n"
                "(assert (= a3 (str.replace_all a2 \"4\" \"10\")))\n"
                "(assert (= b1 (str.replace_all x \"2\" \"111\")))\n"
                "(assert (= b2 (str.replace_all b1 \"3\" \"10\")))\n"
                "(assert (= b3 (str.replace_all b2 \"4\" \"0\")))\n"
                "(assert (= a3 b3))\n"
                "(check-sat)\n");
            chk_s(trim(r64d_sat) == "sat", "#64d MorphismSolver PCP SAT+model, got: " + r64d_sat);

            // Infinite-state PCP(3,4) UNSAT instance (from pcp-3-4-hard) refuted by M-gram abstraction:
            // 2->(1111, 111), 3->(0000, 110), 4->(00, 0000)
            std::string r64d_unsat = run_smt(
                "(set-logic QF_S)\n"
                "(declare-fun x () String)\n"
                "(declare-fun a1 () String)(declare-fun a2 () String)(declare-fun a3 () String)\n"
                "(declare-fun b1 () String)(declare-fun b2 () String)(declare-fun b3 () String)\n"
                "(assert (str.in_re x (re.+ (re.union (str.to_re \"2\") (str.to_re \"3\") (str.to_re \"4\")))))\n"
                "(assert (= a1 (str.replace_all x \"2\" \"1111\")))\n"
                "(assert (= a2 (str.replace_all a1 \"3\" \"0000\")))\n"
                "(assert (= a3 (str.replace_all a2 \"4\" \"00\")))\n"
                "(assert (= b1 (str.replace_all x \"2\" \"111\")))\n"
                "(assert (= b2 (str.replace_all b1 \"3\" \"110\")))\n"
                "(assert (= b3 (str.replace_all b2 \"4\" \"0000\")))\n"
                "(assert (= a3 b3))\n"
                "(check-sat)\n");
            chk_s(trim(r64d_unsat) == "unsat", "#64d MorphismSolver PCP(3,4) M-gram UNSAT, got: " + r64d_unsat);
        }

        // #64e: :strings-fmf Finite Model Finding SAT & UNSAT completeness
        {
            std::string r64e_sat = run_smt(
                "(set-option :strings-fmf true)\n"
                "(set-logic QF_SLIA)\n"
                "(declare-fun x () String)(declare-fun y () String)\n"
                "(assert (= (str.++ x \"ab\") (str.++ \"ab\" y)))\n"
                "(assert (str.contains x \"c\"))\n"
                "(assert (>= (str.len y) 3))\n"
                "(check-sat)\n");
            chk_s(trim(r64e_sat) == "sat", "#64e :strings-fmf SAT+model, got: " + r64e_sat);

            std::string r64e_unsat = run_smt(
                "(set-option :strings-fmf true)\n"
                "(set-logic QF_SLIA)\n"
                "(declare-fun x () String)\n"
                "(assert (= (str.++ \"a\" x) (str.++ x \"b\")))\n"
                "(check-sat)\n");
            chk_s(trim(r64e_unsat) == "unsat", "#64e :strings-fmf UNSAT completeness, got: " + r64e_unsat);
        }

        // #64f: CharClass* eager substring inheritance + C*++D++C* multi-component decomposition
        {
            std::string r64f_unsat = run_smt(
                "(set-logic QF_SLIA)\n"
                "(declare-fun x () String)\n"
                "(assert (str.in_re x (re.+ (re.range \"0\" \"9\"))))\n"
                "(assert (str.prefixof \"-\" (str.substr x 2 3)))\n"
                "(check-sat)\n");
            chk_s(trim(r64f_unsat) == "unsat", "#64f CharClass* eager substr prefixof conflict UNSAT, got: " + r64f_unsat);

            std::string r64f_sat = run_smt(
                "(set-logic QF_SLIA)\n"
                "(declare-fun x () String)(declare-fun y () String)\n"
                "(assert (>= (str.len x) 3))(assert (>= (str.len y) 3))\n"
                "(assert (str.in_re x (re.+ (re.range \"0\" \"9\"))))\n"
                "(assert (str.in_re x (re.++ (re.* (re.range \"0\" \"9\")) (re.range \"1\" \"9\") (re.* (re.range \"0\" \"9\")))))\n"
                "(assert (str.in_re y (re.+ (re.range \"0\" \"9\"))))\n"
                "(assert (>= (+ (str.to_int (str.at x (- (str.len x) 1))) (str.to_int (str.at y (- (str.len y) 1)))) 10))\n"
                "(assert (>= (+ (str.to_int (str.at x (- (str.len x) 2))) (str.to_int (str.at y (- (str.len y) 2)))) 10))\n"
                "(assert (>= (+ (str.to_int (str.at x (- (str.len x) 3))) (str.to_int (str.at y (- (str.len y) 3)))) 10))\n"
                "(check-sat)\n");
            chk_s(trim(r64f_sat) == "sat", "#64f C*++D++C* multi-component digit-sum SAT+model, got: " + r64f_sat);
        }

        // #64g: BoundedSatWeqSolver — quadratic Kepler word equation SAT
        {
            std::string r64g = run_smt(
                "(set-logic QF_SLIA)\n"
                "(declare-fun x1 () String)(declare-fun x2 () String)\n"
                "(declare-fun x3 () String)(declare-fun x4 () String)(declare-fun x5 () String)\n"
                "(assert (= (str.++ x1 \"cbba\" x4 \"ab\" x2) (str.++ x4 \"abbc\" x1 x3 x5)))\n"
                "(check-sat)\n");
            chk_s(trim(r64g) == "sat", "#64g BoundedSatWeqSolver Kepler quad SAT+model, got: " + r64g);
        }

        // #64h: BoundedSatWeqSolver — periodic single & joint pumping on large lower bounds
        {
            std::string r64h_1 = run_smt(
                "(set-option :strings-sat-bmc true)\n"
                "(set-logic QF_SLIA)\n"
                "(declare-fun x1 () String)(declare-fun x2 () String)(declare-fun x3 () String)\n"
                "(declare-fun x4 () String)(declare-fun x5 () String)(declare-fun x6 () String)\n"
                "(declare-fun x7 () String)\n"
                "(assert (= (str.++ x3 \"dcab\" x7 x2 \"fe\" x4 x6 x1) "
                "           (str.++ x7 \"abdc\" x3 x4 \"ef\" x2 x5 x6)))\n"
                "(assert (> (str.len x7) 16000))\n"
                "(check-sat)\n");
            chk_s(trim(r64h_1) == "sat", "#64h BoundedSatWeqSolver single-var pumping len>16000 SAT+model, got: " + r64h_1);

            std::string r64h_2 = run_smt(
                "(set-option :strings-sat-bmc true)\n"
                "(set-logic QF_SLIA)\n"
                "(declare-fun x1 () String)(declare-fun x2 () String)(declare-fun x3 () String)\n"
                "(assert (> (str.len x2) 5000))\n"
                "(assert (= (str.++ x2 \"ba\" x1 \"ba\" x3) (str.++ x1 \"ab\" x2 x3 \"ab\")))\n"
                "(check-sat)\n");
            chk_s(trim(r64h_2) == "sat", "#64h BoundedSatWeqSolver joint-var pumping len>5000 SAT+model, got: " + r64h_2);
        }

        // #64i: Incremental push/pop safety across MorphismSolver, :strings-fmf, and :strings-sat-bmc
        {
            std::string r64i = run_smt(
                "(set-option :strings-fmf true)\n"
                "(set-option :strings-sat-bmc true)\n"
                "(set-logic QF_SLIA)\n"
                "(declare-fun x () String)(declare-fun y () String)\n"
                "(push 1)\n"
                "(assert (= (str.replace_all x \"a\" \"b\") \"bb\"))\n"
                "(assert (str.contains x \"c\"))\n"
                "(check-sat)\n"
                "(pop 1)\n"
                "(push 1)\n"
                "(assert (= (str.++ x \"ab\" y) (str.++ y \"ba\" x)))\n"
                "(assert (>= (str.len x) 2))\n"
                "(check-sat)\n"
                "(pop 1)\n"
                "(assert (= (str.len x) 1))\n"
                "(check-sat)\n");
            chk_s(trim(r64i) == "unsat\nsat\nsat", "#64i incremental push/pop safety, got: " + r64i);
        }

        // #64j: C++ PortfolioDriver — dry-run, SAT+(get-model), UNSAT+(get-unsat-core),
        //       parallel max_jobs=2, and incremental push/pop auto-detection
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

        // #64k: RegExpSolver finite-language disjunction inside concat (webapp/str-rep pattern)
        {
            std::string r64k_sat = run_smt(
                "(set-logic QF_SLIA)\n"
                "(declare-fun a () String)\n"
                "(declare-fun x () String)\n"
                "(declare-fun b () String)\n"
                "(assert (str.in_re x (re.++ (re.union (str.to_re \"%27\") (str.to_re \"'\")) (str.to_re \"union\"))))\n"
                "(assert (= (str.++ a x b) \"prefix'union!suffix\"))\n"
                "(assert (= (str.len a) 6))\n"
                "(check-sat)\n");
            chk_s(trim(r64k_sat) == "sat", "#64k finite-language regex SAT+model, got: " + r64k_sat);

            std::string r64k_unsat = run_smt(
                "(set-logic QF_SLIA)\n"
                "(declare-fun a () String)\n"
                "(declare-fun x () String)\n"
                "(declare-fun b () String)\n"
                "(assert (str.in_re x (re.++ (re.union (str.to_re \"%27\") (str.to_re \"'\")) (str.to_re \"union\"))))\n"
                "(assert (= (str.++ a x b) \"no_match_here\"))\n"
                "(check-sat)\n");
            chk_s(trim(r64k_unsat) == "unsat", "#64k finite-language regex UNSAT, got: " + r64k_unsat);
        }

        // #64l: RegExpSolver mandatory literal prefix/suffix extraction inside concat
        {
            std::string r64l_sat = run_smt(
                "(set-logic QF_SLIA)\n"
                "(declare-fun p () String)\n"
                "(declare-fun x () String)\n"
                "(declare-fun q () String)\n"
                "(assert (str.in_re x (re.++ (str.to_re \"exec\") (re.+ (re.union (str.to_re \"s\") (str.to_re \"+\"))) (str.to_re \"p\"))))\n"
                "(assert (= (str.++ p x q) \"__exec+s+p__\"))\n"
                "(assert (= (str.len p) 2))\n"
                "(check-sat)\n");
            chk_s(trim(r64l_sat) == "sat", "#64l mandatory literal prefix/suffix SAT+model, got: " + r64l_sat);

            std::string r64l_unsat = run_smt(
                "(set-logic QF_SLIA)\n"
                "(declare-fun p () String)\n"
                "(declare-fun x () String)\n"
                "(declare-fun q () String)\n"
                "(assert (str.in_re x (re.++ (str.to_re \"exec\") (re.+ (re.union (str.to_re \"s\") (str.to_re \"+\"))) (str.to_re \"p\"))))\n"
                "(assert (= (str.++ p x q) \"__exec+s+q__\"))\n"
                "(check-sat)\n");
            chk_s(trim(r64l_unsat) == "unsat", "#64l mandatory literal prefix/suffix UNSAT, got: " + r64l_unsat);
        }

        // #64m: substr(s, i, 1) -> str.at(s, i) + eager str.to_int & str.substr LIA length bounds
        {
            std::string r64m_sat = run_smt(
                "(set-logic QF_SLIA)\n"
                "(declare-fun s () String)\n"
                "(assert (>= (str.to_int s) 1000))\n"
                "(assert (= (str.to_int (str.substr s 0 1)) 2))\n"
                "(assert (= (str.to_int (str.substr s 1 1)) 0))\n"
                "(assert (= (str.to_int (str.substr s 2 1)) 2))\n"
                "(assert (= (str.to_int (str.substr s 3 1)) 6))\n"
                "(assert (= (str.len s) 4))\n"
                "(check-sat)\n");
            chk_s(trim(r64m_sat) == "sat", "#64m substr1 + str.to_int LIA bounds SAT+model, got: " + r64m_sat);

            std::string r64m_unsat = run_smt(
                "(set-logic QF_SLIA)\n"
                "(declare-fun s () String)\n"
                "(assert (<= (str.len s) 2))\n"
                "(assert (>= (str.to_int s) 100))\n"
                "(check-sat)\n");
            chk_s(trim(r64m_unsat) == "unsat", "#64m str.to_int length upper bound UNSAT, got: " + r64m_unsat);
        }

        // #64n: 0-ary Bool equality Clausifier non-CC-pollution & UF congruence soundness
        {
            std::string r64n_uf = run_smt(
                "(set-logic QF_UFLIA)\n"
                "(declare-fun b () Bool)\n"
                "(declare-fun c () Bool)\n"
                "(declare-fun f (Bool) Int)\n"
                "(assert (= b (not c)))\n"
                "(assert (not (= (f b) (f (not c)))))\n"
                "(check-sat)\n");
            chk_s(trim(r64n_uf) == "unsat", "#64n 0-ary Bool UF congruence UNSAT, got: " + r64n_uf);

            std::string r64n_str = run_smt(
                "(set-logic QF_SLIA)\n"
                "(declare-fun b () Bool)\n"
                "(declare-fun c () Bool)\n"
                "(declare-fun x () String)\n"
                "(assert (= b (= x \"\")))\n"
                "(assert (= c (not b)))\n"
                "(assert c)\n"
                "(assert (= (str.len x) 3))\n"
                "(check-sat)\n");
            chk_s(trim(r64n_str) == "sat", "#64n 0-ary Bool string eq SAT+model, got: " + r64n_str);
        }

        // #64o: Multi-alias concat class & backtrackable 2WL asserting lemma soundness
        {
            std::string r64o = run_smt(
                "(set-logic QF_SLIA)\n"
                "(declare-fun x () String)\n"
                "(declare-fun y1 () String)\n"
                "(declare-fun y2 () String)\n"
                "(declare-fun z1 () String)\n"
                "(declare-fun z2 () String)\n"
                "(declare-fun b () Bool)\n"
                "(assert (= y1 (str.++ \"ab\" x \";\")))\n"
                "(assert (= y2 (str.++ \"ab\" x \";\")))\n"
                "(assert (= y1 (str.++ z1 \"cd\" z2)))\n"
                "(assert (or (and b (= z1 \"\") (= (str.len x) 2))\n"
                "            (and (not b) (= (str.len y2) 7) (not (= z1 \"\")))))\n"
                "(check-sat)\n");
            chk_s(trim(r64o) == "sat", "#64o multi-alias backtrackable 2WL SAT+model, got: " + r64o);
        }

        // #64p: Unary-projection word-equation solver (exponential doubling chain, woorpje-style)
        {
            std::string r64p = run_smt(
                "(set-logic QF_S)\n"
                "(declare-fun x0 () String)\n"
                "(declare-fun x1 () String)\n"
                "(declare-fun x2 () String)\n"
                "(declare-fun x3 () String)\n"
                "(declare-fun x4 () String)\n"
                "(declare-fun x5 () String)\n"
                "(assert (= (str.++ x0 \"b\" x1 \"b\" x2 \"b\" x3 \"b\" x4 \"b\" x5)\n"
                "           (str.++ \"a\" \"b\" x0 x0 \"b\" x1 x1 \"b\" x2 x2 \"b\" x3 x3 \"b\" x4 x4)))\n"
                "(check-sat)\n");
            chk_s(trim(r64p) == "sat", "#64p exponential-doubling unary projection SAT+model, got: " + r64p);

            std::string r64p_free = run_smt(
                "(set-option :strings-sat-bmc true)\n"
                "(set-logic QF_S)\n"
                "(declare-fun x0 () String)\n"
                "(declare-fun x1 () String)\n"
                "(declare-fun x2 () String)\n"
                "(declare-fun x3 () String)\n"
                "(declare-fun x4 () String)\n"
                "(declare-fun x5 () String)\n"
                "(assert (= (str.++ \"a\" x0 \"b\" x1 \"b\" x2 \"b\" x3 \"b\" x4 \"b\" x5)\n"
                "           (str.++ x0 \"a\" \"b\" x0 x0 \"b\" x1 x1 \"b\" x2 x2 \"b\" x3 x3 \"b\" x4 x4)))\n"
                "(assert (not (= x0 \"\")))\n"
                "(check-sat)\n");
            chk_s(trim(r64p_free) == "sat", "#64p free-var unary projection SAT+model, got: " + r64p_free);
        }

        // #64q: KMP byte-level UTF-8 search, zero-alloc utf8_codepoint_len, and signed linear substr folding
        {
            using namespace helix::strings;
            std::string hay(5000, 'a');
            hay.push_back('b');
            std::string pat(2500, 'a');
            pat.push_back('b');
            chk_s(find_utf8_kmp(hay, pat, 0) == 2500, "#64q find_utf8_kmp repetitive match");
            chk_s(find_utf8_kmp(hay, pat, 2501) == std::string_view::npos, "#64q find_utf8_kmp miss");
            // Multi-byte UTF-8: "中" (3 bytes), "😀" (4 bytes), "é" (2 bytes)
            std::string u8 = "a\xC3\xA9\xE4\xB8\xAD\xF0\x9F\x98\x80z";
            chk_s(StringState::utf8_codepoint_len(u8) == 5, "#64q utf8_codepoint_len multibyte");
            chk_s(find_utf8_kmp(u8, "\xE4\xB8\xAD", 0) == 3, "#64q find_utf8_kmp multibyte");

            std::string r64q = run_smt(
                "(set-logic QF_SLIA)\n"
                "(declare-fun s () String)\n"
                "(declare-fun a () String)\n"
                "(declare-fun b () String)\n"
                "(assert (= s (str.++ a \"/\" b)))\n"
                "(assert (= (str.len a) 5))\n"
                "(assert (= (str.substr s (+ (str.len a) 1) (- (str.len s) (+ (str.len a) 1))) \"tail\"))\n"
                "(assert (= (str.substr s 0 (- (str.len s) 0)) s))\n"
                "(check-sat)\n");
            chk_s(trim(r64q) == "sat", "#64q signed linear substr folding SAT+model, got: " + r64q);
        }

        // #64r: RegExpSolver character-avoidance tautology split & R_pos ∩ R_neg == ∅ subsumption (SAT + UNSAT)
        {
            std::string r64r_sat = run_smt(
                "(set-logic QF_SLIA)\n"
                "(declare-fun x () String)\n"
                "(declare-fun y () String)\n"
                "(assert (not (str.contains (str.++ x \"/\" y) \".sock\")))\n"
                "(assert (= (str.len x) 12))\n"
                "(assert (= (str.len y) 12))\n"
                "(assert (not (str.contains y \"a\")))\n"
                "(assert (not (str.contains y \"b\")))\n"
                "(check-sat)\n");
            chk_s(trim(r64r_sat) == "sat", "#64r multi-char ~contains char-avoidance SAT+model, got: " + r64r_sat);

            // Forced-character fallback: every char in ".sock" IS present somewhere, yet ".sock" is avoided!
            std::string r64r_fallback = run_smt(
                "(set-logic QF_SLIA)\n"
                "(declare-fun x () String)\n"
                "(declare-fun y () String)\n"
                "(assert (not (str.contains (str.++ x \"s.o\" y) \".sock\")))\n"
                "(assert (str.contains x \"c\"))\n"
                "(assert (str.contains y \"k\"))\n"
                "(assert (= (str.len x) 2))\n"
                "(assert (= (str.len y) 2))\n"
                "(check-sat)\n");
            chk_s(trim(r64r_fallback) == "sat", "#64r char-avoidance fallback SAT+model, got: " + r64r_fallback);

            std::string r64r_unsat = run_smt(
                "(set-logic QF_SLIA)\n"
                "(declare-fun x () String)\n"
                "(assert (not (str.contains (str.++ x \"ock\") \".sock\")))\n"
                "(assert (= x \"ab.s\"))\n"
                "(check-sat)\n");
            chk_s(trim(r64r_unsat) == "unsat", "#64r multi-char ~contains UNSAT, got: " + r64r_unsat);
        }

        // #64s: Early level-0 ground extf chain folding (indexof + substr + replace)
        {
            std::string r64s = run_smt(
                "(set-logic QF_SLIA)\n"
                "(declare-fun s0 () String)\n"
                "(declare-fun s1 () String)\n"
                "(declare-fun s2 () String)\n"
                "(declare-fun i0 () Int)\n"
                "(assert (= s0 \"aaaaaaaaabaaaaaaaab\"))\n"
                "(assert (= i0 (str.indexof s0 \"aaaaab\" 0)))\n"
                "(assert (= s1 (str.substr s0 i0 6)))\n"
                "(assert (= s2 (str.replace s0 s1 \"Z\")))\n"
                "(assert (= i0 4))\n"
                "(assert (= s2 \"aaaaZaaaaaaaab\"))\n"
                "(check-sat)\n");
            chk_s(trim(r64s) == "sat", "#64s ground extf chain fold SAT+model, got: " + r64s);
        }

        // #64t: CoreSolver forward & reverse constant-loop conflict and rotation reduction (A ++ X ++ c = B ++ X)
        {
            // Reverse loop UNSAT: "ab" ++ x ++ ";/" = y ++ "cd" ++ x (no rotation of ";/" ends with "d")
            std::string r64t_unsat = run_smt(
                "(set-logic QF_SLIA)\n"
                "(declare-fun x () String)\n"
                "(declare-fun y () String)\n"
                "(assert (= (str.++ \"ab\" x \";/\") (str.++ y \"cd\" x)))\n"
                "(check-sat)\n");
            chk_s(trim(r64t_unsat) == "unsat", "#64t reverse constant-loop UNSAT, got: " + r64t_unsat);

            // Reverse loop SAT with non-trivial rotation: "a" ++ x ++ ";/" = y ++ "/;" ++ x (x = "/;/")
            std::string r64t_sat = run_smt(
                "(set-logic QF_SLIA)\n"
                "(declare-fun x () String)\n"
                "(declare-fun y () String)\n"
                "(assert (= (str.++ \"a\" x \";/\") (str.++ y \"/;\" x)))\n"
                "(assert (= (str.len x) 3))\n"
                "(check-sat)\n");
            chk_s(trim(r64t_sat) == "sat", "#64t reverse constant-loop rotation SAT+model, got: " + r64t_sat);

            // Forward loop UNSAT: ";/" ++ x ++ "ab" = x ++ "cd" ++ y
            std::string r64t_fwd_unsat = run_smt(
                "(set-logic QF_SLIA)\n"
                "(declare-fun x () String)\n"
                "(declare-fun y () String)\n"
                "(assert (= (str.++ \";/\" x \"ab\") (str.++ x \"cd\" y)))\n"
                "(check-sat)\n");
            chk_s(trim(r64t_fwd_unsat) == "unsat", "#64t forward constant-loop UNSAT, got: " + r64t_fwd_unsat);
        }

        // #64u: Incremental check-sat-assuming soundness & re_ps_mid Skolem key isolation
        {
            // Exact minimal reproducer from QF_SLIA abduction incremental check-sat-assuming bug:
            // previously returned spurious `unsat` on final `(check-sat-assuming (a13))` due to
            // `re_ps_mid` Skolem key collision between `s in (.* "ba")` and `s in (.* "a")`.
            std::string r64u_repro = run_smt(
                "(set-option :produce-unsat-assumptions true)\n"
                "(set-logic QF_ALL)\n"
                "(declare-const s String)\n"
                "(assert (not (= (str.++ s \"a\") \"ba\")))\n"
                "(check-sat-assuming ())\n"
                "(declare-const a1 Bool) (assert (=> a1 (= s \"a\")))\n"
                "(declare-const a7 Bool) (assert (=> a7 (str.prefixof s \"ba\")))\n"
                "(declare-const a8 Bool) (assert (=> a8 (str.prefixof s \"a\")))\n"
                "(declare-const a10 Bool) (assert (=> a10 (str.prefixof \"a\" s)))\n"
                "(declare-const a13 Bool) (assert (=> a13 (str.suffixof \"ba\" s)))\n"
                "(declare-const a14 Bool) (assert (=> a14 (str.suffixof \"a\" s)))\n"
                "(check-sat-assuming (a7 a8 a13 a14))\n"
                "(check-sat-assuming (a10))\n"
                "(check-sat-assuming (a1))\n"
                "(check-sat-assuming (a13))\n");
            chk_s(trim(r64u_repro) == "sat\nunsat\nsat\nsat\nsat",
                  "#64u exact incremental check-sat-assuming reproducer, got: " + r64u_repro);

            // Non-incremental re_ps_mid Skolem collision checks (same mid_re, different prefix/suffix):
            // 1) Two suffixes ("ba" vs "a") sharing `[a-z]*`
            std::string r64u_suf = run_smt(
                "(set-logic QF_SLIA)\n"
                "(declare-const s String)\n"
                "(declare-const t String)\n"
                "(assert (= (str.++ s \"a\") (str.++ \"b\" t)))\n"
                "(assert (not (= s \"ba\")))\n"
                "(assert (str.in_re s (re.++ (re.* (re.range \"a\" \"z\")) (str.to_re \"ba\"))))\n"
                "(assert (str.in_re s (re.++ (re.* (re.range \"a\" \"z\")) (str.to_re \"a\"))))\n"
                "(check-sat)\n");
            chk_s(trim(r64u_suf) == "sat", "#64u non-incremental re_ps_mid dual-suffix SAT+model, got: " + r64u_suf);

            // 2) Prefix ("a" ++ [a-z]*) + Suffix ([a-z]* ++ "a") sharing `[a-z]*`:
            //    `s = "aba"` satisfies both (must NOT force `s = "a"*`!).
            std::string r64u_ps = run_smt(
                "(set-logic QF_SLIA)\n"
                "(declare-const s String)\n"
                "(declare-const t String)\n"
                "(assert (= (str.++ s \"c\") (str.++ \"a\" t)))\n"
                "(assert (str.contains s \"b\"))\n"
                "(assert (str.in_re s (re.++ (str.to_re \"a\") (re.* (re.range \"a\" \"z\")))))\n"
                "(assert (str.in_re s (re.++ (re.* (re.range \"a\" \"z\")) (str.to_re \"a\"))))\n"
                "(check-sat)\n");
            chk_s(trim(r64u_ps) == "sat", "#64u re_ps_mid prefix+suffix SAT+model, got: " + r64u_ps);

            // 3) Two prefixes ("a" vs "ab") sharing `[a-z]*`
            std::string r64u_pfx = run_smt(
                "(set-logic QF_SLIA)\n"
                "(declare-const s String)\n"
                "(declare-const t String)\n"
                "(assert (= (str.++ s \"c\") (str.++ \"a\" t)))\n"
                "(assert (not (= s \"ab\")))\n"
                "(assert (str.in_re s (re.++ (str.to_re \"a\") (re.* (re.range \"a\" \"z\")))))\n"
                "(assert (str.in_re s (re.++ (str.to_re \"ab\") (re.* (re.range \"a\" \"z\")))))\n"
                "(check-sat)\n");
            chk_s(trim(r64u_pfx) == "sat", "#64u re_ps_mid dual-prefix SAT+model, got: " + r64u_pfx);
        }

        // #64v: Incremental check-sat-assuming & push/pop soundness across extf/regex polarity flips
        {
            // Symbolic regex polarity flip: positive in query 1 must NOT mask negative in query 2!
            std::string r64v_sym_re = run_smt(
                "(set-option :produce-unsat-assumptions true)\n"
                "(set-logic QF_SLIA)\n"
                "(declare-const x String)\n"
                "(declare-const y String)\n"
                "(declare-const z String)\n"
                "(declare-const a1 Bool)\n"
                "(declare-const a2 Bool)\n"
                "(declare-const a3 Bool)\n"
                "(assert (not (= y \"\")))\n"
                "(assert (not (= z \"\")))\n"
                "(assert (=> a1 (str.in_re x (re.union (re.++ (str.to_re y) (str.to_re z)) (str.to_re \"qqq\")))))\n"
                "(assert (=> a2 (and (not (str.in_re x (re.union (re.++ (str.to_re y) (str.to_re z)) (str.to_re \"qqq\")))) (= x \"qqq\"))))\n"
                "(assert (=> a3 (and (not (str.in_re x (re.union (re.++ (str.to_re y) (str.to_re z)) (str.to_re \"qqq\")))) (= x \"zzz\") (= y \"a\") (= z \"b\"))))\n"
                "(check-sat-assuming (a1))\n"
                "(check-sat-assuming (a2))\n"
                "(check-sat-assuming (a3))\n");
            chk_s(trim(r64v_sym_re) == "sat\nunsat\nsat",
                  "#64v symbolic regex polarity flip across check-sat-assuming, got: " + r64v_sym_re);

            // Mixed prefixof / suffixof / contains / concat / len incremental check-sat-assuming + push/pop
            std::string r64v_mixed = run_smt(
                "(set-option :produce-unsat-assumptions true)\n"
                "(set-logic QF_SLIA)\n"
                "(declare-const s String)\n"
                "(declare-const t String)\n"
                "(declare-const p1 Bool)\n"
                "(declare-const p2 Bool)\n"
                "(declare-const p3 Bool)\n"
                "(declare-const p4 Bool)\n"
                "(declare-const p5 Bool)\n"
                "(assert (= p1 (str.prefixof \"ab\" s)))\n"
                "(assert (= p2 (str.prefixof \"a\" s)))\n"
                "(assert (= p3 (str.suffixof \"bc\" s)))\n"
                "(assert (= p4 (str.contains s \"abc\")))\n"
                "(assert (= p5 (= (str.len s) 2)))\n"
                "(assert (not (= (str.++ s \"x\") \"ax\")))\n"
                "(check-sat-assuming (p1 p3 p5))\n"
                "(check-sat-assuming (p4 p5))\n"
                "(check-sat-assuming (p1 p2 p3 p4))\n"
                "(check-sat-assuming ((not p2) p1))\n"
                "(check-sat-assuming ((not p4) p1 p3))\n"
                "(push 1)\n"
                "(assert (= t (str.replace_all s \"a\" \"z\")))\n"
                "(assert (str.contains s \"a\"))\n"
                "(assert (= (str.len s) 3))\n"
                "(check-sat-assuming (p1 p3))\n"
                "(pop 1)\n"
                "(push 1)\n"
                "(assert (= t (str.replace_all s \"a\" \"z\")))\n"
                "(assert (not (str.contains s \"a\")))\n"
                "(assert (= t \"bbc\"))\n"
                "(check-sat-assuming (p3))\n"
                "(pop 1)\n"
                "(check-sat-assuming (p3))\n");
            chk_s(trim(r64v_mixed) == "unsat\nunsat\nsat\nunsat\nsat\nsat\nsat\nsat",
                  "#64v mixed incremental check-sat-assuming + push/pop, got: " + r64v_mixed);

            // Incremental check-sat-assuming with indexof / substr / replace + get-unsat-assumptions
            std::string r64v_extf = run_smt(
                "(set-option :produce-unsat-assumptions true)\n"
                "(set-logic QF_SLIA)\n"
                "(declare-const s String)\n"
                "(declare-const b1 Bool)\n"
                "(declare-const b2 Bool)\n"
                "(declare-const b3 Bool)\n"
                "(assert (= b1 (= (str.indexof s \"ab\" 0) 1)))\n"
                "(assert (= b2 (= (str.substr s 1 2) \"cd\")))\n"
                "(assert (= b3 (= (str.replace s \"ab\" \"XY\") \"zXYw\")))\n"
                "(check-sat-assuming (b1 b2))\n"
                "(check-sat-assuming (b1 b3))\n"
                "(check-sat-assuming ((not b1) b2))\n"
                "(check-sat-assuming (b2 b3))\n");
            chk_s(trim(r64v_extf) == "unsat\nsat\nsat\nunsat",
                  "#64v incremental indexof/substr/replace check-sat-assuming, got: " + r64v_extf);

            // ExtfSolver branch_guards push/pop isolation: guarded recursive subterm created inside
            // push 1 (where guard was false) must NOT stay dead after pop 1 + push 1!
            std::string r64v_guards = run_smt(
                "(set-logic QF_SLIA)\n"
                "(declare-const s String)\n"
                "(push 1)\n"
                "(assert (not (str.contains s \"a\")))\n"
                "(assert (= (str.replace_all s \"a\" \"b\") \"ccc\"))\n"
                "(check-sat)\n"
                "(pop 1)\n"
                "(push 1)\n"
                "(assert (str.contains s \"a\"))\n"
                "(assert (= (str.replace_all s \"a\" \"b\") \"bbc\"))\n"
                "(assert (= s \"aac\"))\n"
                "(check-sat)\n"
                "(pop 1)\n"
                "(push 1)\n"
                "(assert (str.contains s \"a\"))\n"
                "(assert (= (str.replace_all s \"a\" \"b\") \"aac\"))\n"
                "(check-sat)\n"
                "(pop 1)\n");
            chk_s(trim(r64v_guards) == "sat\nsat\nunsat",
                  "#64v ExtfSolver branch_guards push/pop isolation, got: " + r64v_guards);
        }
    }

    std::cout << "[PASS] test_phase5_combined_logics_and_models\n";
}

}  // namespace

int run_strings_tests() {
    test_unicode_string_and_codec();
    test_charset_and_minterms();
    test_phase0_smtlib_parsing_printing_and_logics();
    test_phase1_ground_eval();
    test_phase1_algebraic_and_regex_rewrites();
    test_phase1_reductions();
    test_phase2_core_word_eqs_and_slia();
    test_phase3_extf_and_periodic();
    test_phase4_regex_symbolic_derive_and_len_abs();
    test_phase5_combined_logics_and_models();
    std::cout << "All strings tests passed!\n";
    return 0;
}
