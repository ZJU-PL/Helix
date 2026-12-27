#include "theory/strings/unicode_string.hpp"
#include "util/hash_utils.hpp"

#include <algorithm>
#include <cassert>
#include <unordered_map>

namespace helix::strings {

namespace {

int hex_digit_value(char c) noexcept {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return 10 + (c - 'a');
    if (c >= 'A' && c <= 'F') return 10 + (c - 'A');
    return -1;
}

void append_hex_lower(std::string& out, uint32_t cp) {
    static constexpr char kHex[] = "0123456789abcdef";
    char buf[8];
    int len = 0;
    do {
        buf[len++] = kHex[cp & 0xFu];
        cp >>= 4;
    } while (cp != 0);
    for (int i = len - 1; i >= 0; --i) {
        out.push_back(buf[i]);
    }
}

void append_utf8_codepoint(std::string& out, uint32_t cp) {
    if (cp <= 0x7Fu) {
        out.push_back(static_cast<char>(cp));
    } else if (cp <= 0x7FFu) {
        out.push_back(static_cast<char>(0xC0u | (cp >> 6)));
        out.push_back(static_cast<char>(0x80u | (cp & 0x3Fu)));
    } else if (cp <= 0xFFFFu) {
        out.push_back(static_cast<char>(0xE0u | (cp >> 12)));
        out.push_back(static_cast<char>(0x80u | ((cp >> 6) & 0x3Fu)));
        out.push_back(static_cast<char>(0x80u | (cp & 0x3Fu)));
    } else {
        out.push_back(static_cast<char>(0xF0u | (cp >> 18)));
        out.push_back(static_cast<char>(0x80u | ((cp >> 12) & 0x3Fu)));
        out.push_back(static_cast<char>(0x80u | ((cp >> 6) & 0x3Fu)));
        out.push_back(static_cast<char>(0x80u | (cp & 0x3Fu)));
    }
}

// Decode one UTF-8 code point at s[pos], advancing pos.
// Accepts 3-byte surrogates (0xD800..0xDFFF) so encoding is bijective on [0, kMaxCodePoint].
uint32_t decode_utf8_one(std::string_view s, size_t& pos) noexcept {
    const size_t n = s.size();
    const uint8_t b0 = static_cast<uint8_t>(s[pos]);
    if (b0 < 0x80u) {
        ++pos;
        return b0;
    }
    if ((b0 & 0xE0u) == 0xC0u && pos + 1 < n) {
        const uint8_t b1 = static_cast<uint8_t>(s[pos + 1]);
        if ((b1 & 0xC0u) == 0x80u) {
            uint32_t cp = (static_cast<uint32_t>(b0 & 0x1Fu) << 6) |
                          static_cast<uint32_t>(b1 & 0x3Fu);
            if (cp >= 0x80u) {
                pos += 2;
                return cp;
            }
        }
    } else if ((b0 & 0xF0u) == 0xE0u && pos + 2 < n) {
        const uint8_t b1 = static_cast<uint8_t>(s[pos + 1]);
        const uint8_t b2 = static_cast<uint8_t>(s[pos + 2]);
        if ((b1 & 0xC0u) == 0x80u && (b2 & 0xC0u) == 0x80u) {
            uint32_t cp = (static_cast<uint32_t>(b0 & 0x0Fu) << 12) |
                          (static_cast<uint32_t>(b1 & 0x3Fu) << 6) |
                          static_cast<uint32_t>(b2 & 0x3Fu);
            if (cp >= 0x800u) {
                pos += 3;
                return cp;
            }
        }
    } else if ((b0 & 0xF8u) == 0xF0u && pos + 3 < n) {
        const uint8_t b1 = static_cast<uint8_t>(s[pos + 1]);
        const uint8_t b2 = static_cast<uint8_t>(s[pos + 2]);
        const uint8_t b3 = static_cast<uint8_t>(s[pos + 3]);
        if ((b1 & 0xC0u) == 0x80u && (b2 & 0xC0u) == 0x80u && (b3 & 0xC0u) == 0x80u) {
            uint32_t cp = (static_cast<uint32_t>(b0 & 0x07u) << 18) |
                          (static_cast<uint32_t>(b1 & 0x3Fu) << 12) |
                          (static_cast<uint32_t>(b2 & 0x3Fu) << 6) |
                          static_cast<uint32_t>(b3 & 0x3Fu);
            if (cp >= 0x10000u && cp <= kMaxCodePoint) {
                pos += 4;
                return cp;
            }
        }
    }
    // Fallback for any malformed raw byte
    ++pos;
    return b0;
}

void push_merged_interval(std::vector<CharSet::Interval>& out, uint32_t lo, uint32_t hi) {
    if (lo > hi || lo > kMaxCodePoint) return;
    if (hi > kMaxCodePoint) hi = kMaxCodePoint;
    if (!out.empty() && out.back().second + 1u >= lo) {
        if (hi > out.back().second) out.back().second = hi;
    } else {
        out.emplace_back(lo, hi);
    }
}

struct VecU64Hash {
    size_t operator()(const std::vector<uint64_t>& v) const noexcept {
        uint64_t h = 0x9e3779b97f4a7c15ULL ^ static_cast<uint64_t>(v.size());
        for (uint64_t w : v) {
            h = hash_utils::splitmix64(h ^ w);
        }
        return static_cast<size_t>(h);
    }
};

} // namespace

// ============================================================================
// UString
// ============================================================================

UString::UString(std::vector<uint32_t> cps) : cps_(std::move(cps)) {
    for (uint32_t& cp : cps_) {
        if (cp > kMaxCodePoint) cp = kMaxCodePoint;
    }
}

UString::UString(std::span<const uint32_t> cps) : cps_(cps.begin(), cps.end()) {
    for (uint32_t& cp : cps_) {
        if (cp > kMaxCodePoint) cp = kMaxCodePoint;
    }
}

UString UString::from_char(uint32_t cp) {
    assert(cp <= kMaxCodePoint);
    UString s;
    if (cp <= kMaxCodePoint) {
        s.cps_.push_back(cp);
    }
    return s;
}

UString UString::from_ascii(std::string_view s) {
    UString res;
    res.cps_.reserve(s.size());
    for (char c : s) {
        res.cps_.push_back(static_cast<uint32_t>(static_cast<unsigned char>(c)));
    }
    return res;
}

UString UString::from_utf8(std::string_view utf8) {
    return helix::strings::from_utf8(utf8);
}

UString UString::from_smtlib(std::string_view raw) {
    return decode_smtlib_string(raw);
}

void UString::push_back(uint32_t cp) {
    assert(cp <= kMaxCodePoint);
    if (cp <= kMaxCodePoint) {
        cps_.push_back(cp);
    }
}

void UString::append(const UString& other) {
    cps_.insert(cps_.end(), other.cps_.begin(), other.cps_.end());
}

UString UString::concat(const UString& other) const {
    UString res;
    res.cps_.reserve(cps_.size() + other.cps_.size());
    res.cps_.insert(res.cps_.end(), cps_.begin(), cps_.end());
    res.cps_.insert(res.cps_.end(), other.cps_.begin(), other.cps_.end());
    return res;
}

UString UString::substr(size_t pos, size_t len) const {
    if (pos >= cps_.size() || len == 0) return UString{};
    size_t count = std::min(len, cps_.size() - pos);
    return UString(std::span<const uint32_t>(cps_.data() + pos, count));
}

UString UString::prefix(size_t len) const {
    return substr(0, len);
}

UString UString::suffix(size_t len) const {
    if (len >= cps_.size()) return *this;
    return substr(cps_.size() - len, len);
}

bool UString::starts_with(const UString& p) const noexcept {
    if (p.cps_.size() > cps_.size()) return false;
    return std::equal(p.cps_.begin(), p.cps_.end(), cps_.begin());
}

bool UString::ends_with(const UString& s) const noexcept {
    if (s.cps_.size() > cps_.size()) return false;
    return std::equal(s.cps_.begin(), s.cps_.end(),
                      cps_.begin() + static_cast<std::ptrdiff_t>(cps_.size() - s.cps_.size()));
}

bool UString::contains(const UString& sub) const noexcept {
    return find(sub, 0).has_value();
}

std::optional<size_t> UString::find(const UString& sub, size_t start) const noexcept {
    const size_t n = cps_.size();
    const size_t m = sub.cps_.size();
    if (start > n) return std::nullopt;
    if (m == 0) return start;
    if (m > n - start) return std::nullopt;
    if (m == 1) {
        const uint32_t c = sub.cps_[0];
        for (size_t i = start; i < n; ++i) {
            if (cps_[i] == c) return i;
        }
        return std::nullopt;
    }
    if (m < 8) {
        auto it = std::search(cps_.begin() + static_cast<std::ptrdiff_t>(start), cps_.end(),
                              sub.cps_.begin(), sub.cps_.end());
        if (it == cps_.end()) return std::nullopt;
        return static_cast<size_t>(it - cps_.begin());
    }
    // O(n + m) KMP substring search (avoids quadratic blowup on repetitive strings).
    std::vector<size_t> pi(m, 0);
    for (size_t i = 1, j = 0; i < m; ++i) {
        while (j > 0 && sub.cps_[i] != sub.cps_[j]) j = pi[j - 1];
        if (sub.cps_[i] == sub.cps_[j]) ++j;
        pi[i] = j;
    }
    for (size_t i = start, j = 0; i < n; ++i) {
        while (j > 0 && cps_[i] != sub.cps_[j]) j = pi[j - 1];
        if (cps_[i] == sub.cps_[j]) {
            ++j;
            if (j == m) return i + 1 - m;
        }
    }
    return std::nullopt;
}

size_t find_utf8_kmp(std::string_view hay, std::string_view needle, size_t start) noexcept {
    const size_t n = hay.size();
    const size_t m = needle.size();
    if (start > n) return std::string_view::npos;
    if (m == 0) return start;
    if (m > n - start) return std::string_view::npos;
    if (m == 1) return hay.find(needle[0], start);
    if (m < 8) return hay.find(needle, start);

    // O(n + m) KMP on raw bytes (valid UTF-8 is self-synchronizing).
    std::vector<uint32_t> pi(m, 0);
    const char* p = needle.data();
    for (size_t i = 1, j = 0; i < m; ++i) {
        while (j > 0 && p[i] != p[j]) j = pi[j - 1];
        if (p[i] == p[j]) ++j;
        pi[i] = static_cast<uint32_t>(j);
    }
    const char* h = hay.data();
    for (size_t i = start, j = 0; i < n; ++i) {
        while (j > 0 && h[i] != p[j]) j = pi[j - 1];
        if (h[i] == p[j]) {
            ++j;
            if (j == m) return i + 1 - m;
        }
    }
    return std::string_view::npos;
}

std::optional<size_t> UString::rfind(const UString& sub) const noexcept {
    const size_t n = cps_.size();
    const size_t m = sub.cps_.size();
    if (m == 0) return n;
    if (m > n) return std::nullopt;
    if (m == 1) {
        const uint32_t c = sub.cps_[0];
        for (size_t i = n; i-- > 0;) {
            if (cps_[i] == c) return i;
        }
        return std::nullopt;
    }
    if (m < 8) {
        auto it = std::find_end(cps_.begin(), cps_.end(), sub.cps_.begin(), sub.cps_.end());
        if (it == cps_.end()) return std::nullopt;
        return static_cast<size_t>(it - cps_.begin());
    }
    // O(n + m) reverse KMP search.
    std::vector<size_t> pi(m, 0);
    for (size_t i = 1, j = 0; i < m; ++i) {
        const uint32_t ci = sub.cps_[m - 1 - i];
        while (j > 0 && ci != sub.cps_[m - 1 - j]) j = pi[j - 1];
        if (ci == sub.cps_[m - 1 - j]) ++j;
        pi[i] = j;
    }
    for (size_t i = 0, j = 0; i < n; ++i) {
        const uint32_t ci = cps_[n - 1 - i];
        while (j > 0 && ci != sub.cps_[m - 1 - j]) j = pi[j - 1];
        if (ci == sub.cps_[m - 1 - j]) {
            ++j;
            if (j == m) return n - 1 - i;
        }
    }
    return std::nullopt;
}

UString UString::replace_first(const UString& from, const UString& to) const {
    if (from.empty()) {
        return to.concat(*this);
    }
    auto pos = find(from, 0);
    if (!pos) return *this;
    UString res;
    res.cps_.reserve(cps_.size() - from.size() + to.size());
    res.cps_.insert(res.cps_.end(), cps_.begin(), cps_.begin() + static_cast<std::ptrdiff_t>(*pos));
    res.cps_.insert(res.cps_.end(), to.cps_.begin(), to.cps_.end());
    res.cps_.insert(res.cps_.end(),
                    cps_.begin() + static_cast<std::ptrdiff_t>(*pos + from.size()),
                    cps_.end());
    return res;
}

UString UString::replace_all(const UString& from, const UString& to) const {
    // SMT-LIB 2.6: (str.replace_all s "" t) == s
    if (from.empty()) return *this;
    UString res;
    size_t cur = 0;
    while (cur <= cps_.size()) {
        auto pos = find(from, cur);
        if (!pos) {
            res.cps_.insert(res.cps_.end(),
                            cps_.begin() + static_cast<std::ptrdiff_t>(cur),
                            cps_.end());
            break;
        }
        res.cps_.insert(res.cps_.end(),
                        cps_.begin() + static_cast<std::ptrdiff_t>(cur),
                        cps_.begin() + static_cast<std::ptrdiff_t>(*pos));
        res.cps_.insert(res.cps_.end(), to.cps_.begin(), to.cps_.end());
        cur = *pos + from.size();
    }
    return res;
}

size_t UString::common_prefix_len(const UString& other) const noexcept {
    size_t lim = std::min(cps_.size(), other.cps_.size());
    size_t i = 0;
    while (i < lim && cps_[i] == other.cps_[i]) ++i;
    return i;
}

size_t UString::common_suffix_len(const UString& other) const noexcept {
    size_t lim = std::min(cps_.size(), other.cps_.size());
    size_t i = 0;
    while (i < lim && cps_[cps_.size() - 1 - i] == other.cps_[other.cps_.size() - 1 - i]) ++i;
    return i;
}

size_t UString::hash() const noexcept {
    uint32_t h = hash_utils::hash_jenkins_u32s(0x535452u, cps_.data(), cps_.size());
    return static_cast<size_t>(hash_utils::splitmix64((static_cast<uint64_t>(h) << 32) | cps_.size()));
}

std::string UString::to_utf8() const {
    return helix::strings::to_utf8(*this);
}

std::string UString::to_smtlib() const {
    return encode_smtlib_string(*this);
}

// ============================================================================
// SMT-LIB 2.6 & UTF-8 codecs
// ============================================================================

UString decode_smtlib_string(std::string_view raw) {
    UString out;
    out.reserve(raw.size());
    const size_t n = raw.size();
    size_t pos = 0;
    while (pos < n) {
        if (raw[pos] == '\\' && pos + 1 < n && raw[pos + 1] == 'u') {
            if (pos + 2 < n && raw[pos + 2] == '{') {
                // \u{h1..h5} with 1..5 hex digits and value <= kMaxCodePoint
                size_t p = pos + 3;
                uint32_t val = 0;
                size_t digits = 0;
                while (p < n && digits < 5) {
                    int d = hex_digit_value(raw[p]);
                    if (d < 0) break;
                    val = (val << 4) | static_cast<uint32_t>(d);
                    ++digits;
                    ++p;
                }
                if (digits >= 1 && p < n && raw[p] == '}' && val <= kMaxCodePoint) {
                    out.push_back(val);
                    pos = p + 1;
                    continue;
                }
            } else if (pos + 5 < n) {
                // \uXXXX with exactly 4 hex digits
                int d0 = hex_digit_value(raw[pos + 2]);
                int d1 = hex_digit_value(raw[pos + 3]);
                int d2 = hex_digit_value(raw[pos + 4]);
                int d3 = hex_digit_value(raw[pos + 5]);
                if (d0 >= 0 && d1 >= 0 && d2 >= 0 && d3 >= 0) {
                    uint32_t val = (static_cast<uint32_t>(d0) << 12) |
                                   (static_cast<uint32_t>(d1) << 8) |
                                   (static_cast<uint32_t>(d2) << 4) |
                                   static_cast<uint32_t>(d3);
                    out.push_back(val);
                    pos += 6;
                    continue;
                }
            }
            // Invalid escape sequence: preserve '\' literally and continue scanning at pos + 1
            out.push_back(static_cast<uint32_t>('\\'));
            ++pos;
            continue;
        }
        uint32_t cp = decode_utf8_one(raw, pos);
        out.push_back(cp);
    }
    return out;
}

std::string encode_smtlib_body(const UString& s) {
    std::string out;
    out.reserve(s.size());
    for (uint32_t cp : s) {
        if (cp >= 0x20u && cp <= 0x7Eu && cp != '\\') {
            out.push_back(static_cast<char>(cp));
        } else {
            out.append("\\u{");
            append_hex_lower(out, cp);
            out.push_back('}');
        }
    }
    return out;
}

std::string encode_smtlib_string(const UString& s) {
    std::string out;
    out.reserve(s.size() + 2);
    out.push_back('"');
    for (uint32_t cp : s) {
        if (cp == '"') {
            out.append("\"\"");
        } else if (cp >= 0x20u && cp <= 0x7Eu && cp != '\\') {
            out.push_back(static_cast<char>(cp));
        } else {
            out.append("\\u{");
            append_hex_lower(out, cp);
            out.push_back('}');
        }
    }
    out.push_back('"');
    return out;
}

std::string to_utf8(const UString& s) {
    std::string out;
    out.reserve(s.size());
    for (uint32_t cp : s) {
        append_utf8_codepoint(out, cp);
    }
    return out;
}

UString from_utf8(std::string_view utf8) {
    UString out;
    out.reserve(utf8.size());
    size_t pos = 0;
    while (pos < utf8.size()) {
        out.push_back(decode_utf8_one(utf8, pos));
    }
    return out;
}

// ============================================================================
// CharSet
// ============================================================================

CharSet CharSet::full() {
    return CharSet(std::vector<Interval>{{0u, kMaxCodePoint}}, 0);
}

CharSet CharSet::singleton(uint32_t cp) {
    if (cp > kMaxCodePoint) return empty_set();
    return CharSet(std::vector<Interval>{{cp, cp}}, 0);
}

CharSet CharSet::range(uint32_t lo, uint32_t hi) {
    if (lo > hi || lo > kMaxCodePoint) return empty_set();
    if (hi > kMaxCodePoint) hi = kMaxCodePoint;
    return CharSet(std::vector<Interval>{{lo, hi}}, 0);
}

CharSet CharSet::from_intervals(std::vector<Interval> intervals) {
    std::vector<Interval> valid;
    valid.reserve(intervals.size());
    for (const auto& [lo, hi] : intervals) {
        if (lo <= hi && lo <= kMaxCodePoint) {
            valid.emplace_back(lo, std::min(hi, kMaxCodePoint));
        }
    }
    if (valid.empty()) return empty_set();
    std::sort(valid.begin(), valid.end());
    std::vector<Interval> merged;
    merged.reserve(valid.size());
    for (const auto& [lo, hi] : valid) {
        push_merged_interval(merged, lo, hi);
    }
    return CharSet(std::move(merged), 0);
}

bool CharSet::contains(uint32_t cp) const noexcept {
    if (cp > kMaxCodePoint || intervals_.empty()) return false;
    auto it = std::upper_bound(
        intervals_.begin(), intervals_.end(), cp,
        [](uint32_t val, const Interval& iv) { return val < iv.first; });
    if (it == intervals_.begin()) return false;
    --it;
    return cp <= it->second;
}

std::optional<uint32_t> CharSet::min_char() const noexcept {
    if (intervals_.empty()) return std::nullopt;
    return intervals_.front().first;
}

std::optional<uint32_t> CharSet::max_char() const noexcept {
    if (intervals_.empty()) return std::nullopt;
    return intervals_.back().second;
}

std::optional<uint32_t> CharSet::nth_char(uint64_t idx) const noexcept {
    for (const auto& [lo, hi] : intervals_) {
        uint64_t len = static_cast<uint64_t>(hi - lo) + 1u;
        if (idx < len) {
            return static_cast<uint32_t>(lo + idx);
        }
        idx -= len;
    }
    return std::nullopt;
}

uint64_t CharSet::size() const noexcept {
    uint64_t total = 0;
    for (const auto& [lo, hi] : intervals_) {
        total += static_cast<uint64_t>(hi - lo) + 1u;
    }
    return total;
}

bool CharSet::is_subset_of(const CharSet& other) const noexcept {
    size_t j = 0;
    const size_t m = other.intervals_.size();
    for (const auto& [alo, ahi] : intervals_) {
        while (j < m && other.intervals_[j].second < alo) ++j;
        if (j >= m || other.intervals_[j].first > alo || other.intervals_[j].second < ahi) {
            return false;
        }
    }
    return true;
}

bool CharSet::intersects(const CharSet& other) const noexcept {
    size_t i = 0, j = 0;
    const size_t n = intervals_.size();
    const size_t m = other.intervals_.size();
    while (i < n && j < m) {
        uint32_t lo = std::max(intervals_[i].first, other.intervals_[j].first);
        uint32_t hi = std::min(intervals_[i].second, other.intervals_[j].second);
        if (lo <= hi) return true;
        if (intervals_[i].second < other.intervals_[j].second) ++i;
        else ++j;
    }
    return false;
}

CharSet CharSet::complement() const {
    if (intervals_.empty()) return full();
    std::vector<Interval> res;
    res.reserve(intervals_.size() + 1);
    uint32_t cur = 0;
    for (const auto& [lo, hi] : intervals_) {
        if (cur < lo) {
            res.emplace_back(cur, lo - 1u);
        }
        cur = hi + 1u;
    }
    if (cur <= kMaxCodePoint) {
        res.emplace_back(cur, kMaxCodePoint);
    }
    return CharSet(std::move(res), 0);
}

CharSet CharSet::unite(const CharSet& other) const {
    if (empty()) return other;
    if (other.empty()) return *this;
    if (is_full() || other.is_full()) return full();

    std::vector<Interval> res;
    res.reserve(intervals_.size() + other.intervals_.size());
    size_t i = 0, j = 0;
    const size_t n = intervals_.size();
    const size_t m = other.intervals_.size();
    while (i < n || j < m) {
        Interval next;
        if (j >= m || (i < n && intervals_[i].first <= other.intervals_[j].first)) {
            next = intervals_[i++];
        } else {
            next = other.intervals_[j++];
        }
        push_merged_interval(res, next.first, next.second);
    }
    return CharSet(std::move(res), 0);
}

CharSet CharSet::intersect(const CharSet& other) const {
    if (empty() || other.empty()) return empty_set();
    if (is_full()) return other;
    if (other.is_full()) return *this;

    std::vector<Interval> res;
    size_t i = 0, j = 0;
    const size_t n = intervals_.size();
    const size_t m = other.intervals_.size();
    while (i < n && j < m) {
        uint32_t lo = std::max(intervals_[i].first, other.intervals_[j].first);
        uint32_t hi = std::min(intervals_[i].second, other.intervals_[j].second);
        if (lo <= hi) {
            res.emplace_back(lo, hi);
        }
        if (intervals_[i].second < other.intervals_[j].second) ++i;
        else ++j;
    }
    return CharSet(std::move(res), 0);
}

CharSet CharSet::diff(const CharSet& other) const {
    if (empty() || other.empty()) return *this;
    if (other.is_full()) return empty_set();
    return intersect(other.complement());
}

std::vector<CharSet> CharSet::partition_minterms(std::span<const CharSet> sets) {
    if (sets.empty()) {
        return {full()};
    }

    struct Event {
        uint32_t pos;
        uint32_t set_idx;
        bool operator<(const Event& o) const noexcept { return pos < o.pos; }
    };

    std::vector<Event> events;
    for (uint32_t i = 0; i < sets.size(); ++i) {
        for (const auto& [lo, hi] : sets[i].intervals_) {
            events.push_back({lo, i});
            events.push_back({hi + 1u, i});
        }
    }
    if (events.empty()) {
        return {full()};
    }
    std::sort(events.begin(), events.end());

    std::vector<std::vector<Interval>> buckets;

    if (sets.size() <= 64) {
        std::unordered_map<uint64_t, size_t> sig_to_bucket;
        uint64_t mask = 0;
        auto emit = [&](uint32_t lo, uint32_t hi) {
            auto [it, inserted] = sig_to_bucket.emplace(mask, buckets.size());
            if (inserted) buckets.emplace_back();
            push_merged_interval(buckets[it->second], lo, hi);
        };

        uint32_t prev = 0;
        size_t e = 0;
        while (e < events.size()) {
            uint32_t pos = events[e].pos;
            if (pos > prev) {
                emit(prev, pos - 1u);
            }
            while (e < events.size() && events[e].pos == pos) {
                mask ^= (uint64_t{1} << events[e].set_idx);
                ++e;
            }
            prev = pos;
        }
        if (prev <= kMaxCodePoint) {
            emit(prev, kMaxCodePoint);
        }
    } else {
        const size_t nwords = (sets.size() + 63u) / 64u;
        std::vector<uint64_t> mask(nwords, 0);
        std::unordered_map<std::vector<uint64_t>, size_t, VecU64Hash> sig_to_bucket;
        auto emit = [&](uint32_t lo, uint32_t hi) {
            auto [it, inserted] = sig_to_bucket.emplace(mask, buckets.size());
            if (inserted) buckets.emplace_back();
            push_merged_interval(buckets[it->second], lo, hi);
        };

        uint32_t prev = 0;
        size_t e = 0;
        while (e < events.size()) {
            uint32_t pos = events[e].pos;
            if (pos > prev) {
                emit(prev, pos - 1u);
            }
            while (e < events.size() && events[e].pos == pos) {
                uint32_t idx = events[e].set_idx;
                mask[idx >> 6] ^= (uint64_t{1} << (idx & 63u));
                ++e;
            }
            prev = pos;
        }
        if (prev <= kMaxCodePoint) {
            emit(prev, kMaxCodePoint);
        }
    }

    std::vector<CharSet> result;
    result.reserve(buckets.size());
    for (auto& b : buckets) {
        if (!b.empty()) {
            result.push_back(CharSet(std::move(b), 0));
        }
    }
    return result;
}

size_t CharSet::hash() const noexcept {
    uint64_t h = 0x43534554ULL ^ static_cast<uint64_t>(intervals_.size());
    for (const auto& [lo, hi] : intervals_) {
        h = hash_utils::splitmix64(h ^ ((static_cast<uint64_t>(lo) << 32) | hi));
    }
    return static_cast<size_t>(h);
}

} // namespace helix::strings
