#pragma once

#include <compare>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace helix::strings {

// SMT-LIB 2.6 Unicode alphabet: code points 0x00000 .. 0x2FFFF (196,608 characters).
inline constexpr uint32_t kMaxCodePoint = 0x2FFFFu;
inline constexpr uint32_t kAlphabetSize = kMaxCodePoint + 1u;

inline constexpr bool is_valid_codepoint(uint32_t cp) noexcept {
    return cp <= kMaxCodePoint;
}

inline constexpr bool is_ascii_digit(uint32_t cp) noexcept {
    return cp >= '0' && cp <= '9';
}

// SMT-LIB 2.6 Unicode string value: sequence of code points in [0, kMaxCodePoint].
class UString {
public:
    UString() = default;
    explicit UString(std::vector<uint32_t> cps);
    explicit UString(std::span<const uint32_t> cps);

    static UString from_char(uint32_t cp);
    static UString from_ascii(std::string_view s);
    static UString from_utf8(std::string_view utf8);
    static UString from_smtlib(std::string_view raw);

    size_t size() const noexcept { return cps_.size(); }
    size_t length() const noexcept { return cps_.size(); }
    bool empty() const noexcept { return cps_.empty(); }

    uint32_t operator[](size_t i) const noexcept { return cps_[i]; }
    uint32_t at(size_t i) const { return cps_.at(i); }
    uint32_t front() const noexcept { return cps_.front(); }
    uint32_t back() const noexcept { return cps_.back(); }
    const uint32_t* data() const noexcept { return cps_.data(); }

    const std::vector<uint32_t>& codepoints() const noexcept { return cps_; }
    std::vector<uint32_t>& codepoints_mut() noexcept { return cps_; }

    auto begin() const noexcept { return cps_.begin(); }
    auto end() const noexcept { return cps_.end(); }

    void reserve(size_t n) { cps_.reserve(n); }
    void push_back(uint32_t cp);
    void append(const UString& other);

    UString concat(const UString& other) const;
    UString operator+(const UString& other) const { return concat(other); }

    UString substr(size_t pos, size_t len) const;
    UString prefix(size_t len) const;
    UString suffix(size_t len) const;

    bool starts_with(const UString& p) const noexcept;
    bool ends_with(const UString& s) const noexcept;
    bool contains(const UString& sub) const noexcept;
    std::optional<size_t> find(const UString& sub, size_t start = 0) const noexcept;
    std::optional<size_t> rfind(const UString& sub) const noexcept;

    UString replace_first(const UString& from, const UString& to) const;
    UString replace_all(const UString& from, const UString& to) const;

    size_t common_prefix_len(const UString& other) const noexcept;
    size_t common_suffix_len(const UString& other) const noexcept;

    bool operator==(const UString& other) const noexcept = default;
    auto operator<=>(const UString& other) const noexcept = default;

    size_t hash() const noexcept;

    std::string to_utf8() const;
    std::string to_smtlib() const;

private:
    std::vector<uint32_t> cps_;
};

// Decode SMT-LIB 2.6 string literal body (after lexer has stripped outer quotes
// and unescaped "" -> "). Decodes \uXXXX (4 hex digits) and \u{h1..h5}
// (1..5 hex digits with value <= 0x2FFFF); all other sequences are preserved literally.
UString decode_smtlib_string(std::string_view raw);

// Encode UString as a quoted SMT-LIB 2.6 string literal ("...").
// Printable ASCII (0x20..0x7E) except '"' and '\' are emitted directly;
// '"' is doubled as ""; '\' and all other code points are emitted as \u{hex},
// ensuring parse(print(s)) == s for all code points in [0, 0x2FFFF].
std::string encode_smtlib_string(const UString& s);

// Encode UString as an unquoted SMT-LIB 2.6 body (without outer quotes or "" doubling).
std::string encode_smtlib_body(const UString& s);

// Canonical bijective UTF-8 encoding (including surrogates 0xD800..0xDFFF in 3-byte form)
// for zero-overhead storage in ConstantTerm::raw_string().
std::string to_utf8(const UString& s);
UString from_utf8(std::string_view utf8);

// Sorted, disjoint, non-adjacent closed intervals over [0, kMaxCodePoint].
class CharSet {
public:
    using Interval = std::pair<uint32_t, uint32_t>;

    CharSet() = default;

    static CharSet empty_set() noexcept { return CharSet{}; }
    static CharSet full();
    static CharSet singleton(uint32_t cp);
    static CharSet range(uint32_t lo, uint32_t hi);
    static CharSet from_intervals(std::vector<Interval> intervals);

    bool empty() const noexcept { return intervals_.empty(); }
    bool is_full() const noexcept {
        return intervals_.size() == 1 &&
               intervals_[0].first == 0u &&
               intervals_[0].second == kMaxCodePoint;
    }
    bool is_singleton() const noexcept {
        return intervals_.size() == 1 && intervals_[0].first == intervals_[0].second;
    }

    bool contains(uint32_t cp) const noexcept;
    std::optional<uint32_t> min_char() const noexcept;
    std::optional<uint32_t> max_char() const noexcept;
    std::optional<uint32_t> nth_char(uint64_t idx) const noexcept;
    uint64_t size() const noexcept;

    const std::vector<Interval>& intervals() const noexcept { return intervals_; }

    bool is_subset_of(const CharSet& other) const noexcept;
    bool intersects(const CharSet& other) const noexcept;

    CharSet complement() const;
    CharSet unite(const CharSet& other) const;
    CharSet intersect(const CharSet& other) const;
    CharSet diff(const CharSet& other) const;

    // Compute the minimal complete disjoint Boolean minterm partition of [0, kMaxCodePoint]
    // induced by `sets`. Every returned CharSet is non-empty, pairwise disjoint, their union
    // equals full(), and each minterm is either a subset of or disjoint from every s in `sets`.
    static std::vector<CharSet> partition_minterms(std::span<const CharSet> sets);

    bool operator==(const CharSet& other) const noexcept = default;
    auto operator<=>(const CharSet& other) const noexcept = default;

    size_t hash() const noexcept;

private:
    explicit CharSet(std::vector<Interval> normalized, int /*tag*/) noexcept
        : intervals_(std::move(normalized)) {}

    std::vector<Interval> intervals_;
};

// O(n + m) byte-level KMP substring search for raw UTF-8 strings (UTF-8 is self-synchronizing,
// so byte-level occurrence of valid UTF-8 is 100% equivalent to codepoint-level occurrence;
// avoids quadratic blowup in libc++ std::string_view::find on repetitive patterns like "jjj...BBB").
size_t find_utf8_kmp(std::string_view hay, std::string_view needle, size_t start = 0) noexcept;

struct UStringHash {
    size_t operator()(const UString& s) const noexcept { return s.hash(); }
};

struct CharSetHash {
    size_t operator()(const CharSet& cs) const noexcept { return cs.hash(); }
};

} // namespace helix::strings

namespace std {

template <>
struct hash<helix::strings::UString> {
    size_t operator()(const helix::strings::UString& s) const noexcept { return s.hash(); }
};

template <>
struct hash<helix::strings::CharSet> {
    size_t operator()(const helix::strings::CharSet& cs) const noexcept { return cs.hash(); }
};

} // namespace std
