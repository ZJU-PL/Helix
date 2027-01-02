#pragma once

#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cctype>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <deque>
#include <filesystem>
#include <fstream>
#include <functional>
#include <initializer_list>
#include <iomanip>
#include <iostream>
#include <iterator>
#include <limits>
#include <mutex>
#include <optional>
#include <regex>
#include <shared_mutex>
#include <span>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <tuple>
#include <type_traits>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace lattix::souffle {

// ============================================================================
// Core Souffle 2.5 Domain Types (32-bit RamDomain by default)
// ============================================================================

using RamDomain = int32_t;
using RamSigned = int32_t;
using RamUnsigned = uint32_t;
using RamFloat = float;
using SymbolId = int32_t;
using RecordId = int32_t;

inline constexpr RecordId NIL_RECORD = 0;

template <typename To, typename From>
[[nodiscard]] inline To bit_cast_domain(From value) noexcept {
    static_assert(sizeof(To) == sizeof(From), "bit_cast_domain requires equal-sized 32-bit types");
    return std::bit_cast<To>(value);
}

template <typename T>
[[nodiscard]] inline RamDomain to_domain(T value) noexcept {
    using DecayT = std::decay_t<T>;
    if constexpr (std::is_same_v<DecayT, RamDomain>) {
        return value;
    } else if constexpr (std::is_same_v<DecayT, RamUnsigned>) {
        return std::bit_cast<RamDomain>(value);
    } else if constexpr (std::is_same_v<DecayT, RamFloat>) {
        return std::bit_cast<RamDomain>(value);
    } else if constexpr (std::is_integral_v<DecayT>) {
        return static_cast<RamDomain>(value);
    } else {
        return static_cast<RamDomain>(value);
    }
}

template <typename T>
[[nodiscard]] inline T from_domain(RamDomain d) noexcept {
    using DecayT = std::decay_t<T>;
    if constexpr (std::is_same_v<DecayT, RamDomain>) {
        return d;
    } else if constexpr (std::is_same_v<DecayT, RamUnsigned>) {
        return std::bit_cast<RamUnsigned>(d);
    } else if constexpr (std::is_same_v<DecayT, RamFloat>) {
        return std::bit_cast<RamFloat>(d);
    } else {
        return static_cast<DecayT>(d);
    }
}

// ============================================================================
// Transparent String Hashing & Tuple Hashing
// ============================================================================

struct TransparentStringHash {
    using is_transparent = void;

    [[nodiscard]] std::size_t operator()(std::string_view sv) const noexcept {
        return std::hash<std::string_view>{}(sv);
    }
    [[nodiscard]] std::size_t operator()(const std::string& s) const noexcept {
        return std::hash<std::string_view>{}(s);
    }
    [[nodiscard]] std::size_t operator()(const char* s) const noexcept {
        return std::hash<std::string_view>{}(s);
    }
};

struct TupleHash {
    template <typename T>
    static void hash_combine(std::size_t& seed, const T& v) noexcept {
        std::size_t h = std::hash<T>{}(v);
        seed ^= h + 0x9e3779b97f4a7c15ULL + (seed << 6) + (seed >> 2);
    }

    template <typename T>
    [[nodiscard]] std::size_t operator()(const T& v) const noexcept {
        return std::hash<T>{}(v);
    }

    template <typename... Ts>
    [[nodiscard]] std::size_t operator()(const std::tuple<Ts...>& t) const noexcept {
        std::size_t seed = 0;
        std::apply([&](const auto&... elems) { (hash_combine(seed, elems), ...); }, t);
        return seed;
    }

    template <typename A, typename B>
    [[nodiscard]] std::size_t operator()(const std::pair<A, B>& p) const noexcept {
        std::size_t seed = 0;
        hash_combine(seed, p.first);
        hash_combine(seed, p.second);
        return seed;
    }
};

// ============================================================================
// Numeric Parsing Utilities (Souffle 2.5 dec / 0x hex / 0b bin / float)
// ============================================================================

namespace detail {

[[nodiscard]] inline bool has_prefix(std::string_view s, std::string_view p) noexcept {
    return s.size() >= p.size() && s.substr(0, p.size()) == p;
}

[[nodiscard]] inline RamSigned parse_signed_impl(
        const std::string& str, std::size_t* pos = nullptr, int base = 0) {
    if (base == 0) {
        if (has_prefix(str, "-0b") || has_prefix(str, "0b")) {
            return parse_signed_impl(str, pos, 2);
        }
        if (has_prefix(str, "-0x") || has_prefix(str, "0x") ||
            has_prefix(str, "-0X") || has_prefix(str, "0X")) {
            return parse_signed_impl(str, pos, 16);
        }
        return parse_signed_impl(str, pos, 10);
    }

    std::string tmp;
    bool stripped_bin = false;
    if (base == 2) {
        if (has_prefix(str, "-0b")) {
            tmp = "-" + str.substr(3);
            stripped_bin = true;
        } else if (has_prefix(str, "0b")) {
            tmp = str.substr(2);
            stripped_bin = true;
        }
    }
    const std::string& src = stripped_bin ? tmp : str;
    std::size_t idx = 0;
    long long val = std::stoll(src, &idx, base);
    if (pos != nullptr) {
        *pos = stripped_bin ? (idx + 2) : idx;
    }
    return static_cast<RamSigned>(val);
}

[[nodiscard]] inline RamUnsigned parse_unsigned_impl(
        const std::string& str, std::size_t* pos = nullptr, int base = 0) {
    if (has_prefix(str, "-")) {
        throw std::invalid_argument("Unsigned number cannot be negative: " + str);
    }
    if (base == 0) {
        if (has_prefix(str, "0b")) {
            return parse_unsigned_impl(str, pos, 2);
        }
        if (has_prefix(str, "0x") || has_prefix(str, "0X")) {
            return parse_unsigned_impl(str, pos, 16);
        }
        return parse_unsigned_impl(str, pos, 10);
    }

    std::string tmp;
    bool stripped_bin = false;
    if (base == 2 && has_prefix(str, "0b")) {
        tmp = str.substr(2);
        stripped_bin = true;
    }
    const std::string& src = stripped_bin ? tmp : str;
    std::size_t idx = 0;
    unsigned long long val = std::stoull(src, &idx, base);
    if (pos != nullptr) {
        *pos = stripped_bin ? (idx + 2) : idx;
    }
    if (val > static_cast<unsigned long long>(std::numeric_limits<RamUnsigned>::max())) {
        throw std::out_of_range("Unsigned number out of 32-bit range: " + str);
    }
    return static_cast<RamUnsigned>(val);
}

[[nodiscard]] inline RamFloat parse_float_impl(const std::string& str, std::size_t* pos = nullptr) {
    return std::stof(str, pos);
}

} // namespace detail

// ============================================================================
// SymbolTable: Thread-Safe Interned std::string <-> int32_t
// ============================================================================

class SymbolTable {
public:
    SymbolTable() = default;

    SymbolTable(const SymbolTable& other) {
        std::shared_lock<std::shared_mutex> lock(other.mu_);
        id_to_str_ = other.id_to_str_;
        str_to_id_ = other.str_to_id_;
    }

    SymbolTable& operator=(const SymbolTable& other) {
        if (this == &other) {
            return *this;
        }
        std::scoped_lock lock(mu_, other.mu_);
        id_to_str_ = other.id_to_str_;
        str_to_id_ = other.str_to_id_;
        return *this;
    }

    SymbolTable(SymbolTable&& other) noexcept {
        std::unique_lock<std::shared_mutex> lock(other.mu_);
        id_to_str_ = std::move(other.id_to_str_);
        str_to_id_ = std::move(other.str_to_id_);
    }

    SymbolTable& operator=(SymbolTable&& other) noexcept {
        if (this == &other) {
            return *this;
        }
        std::scoped_lock lock(mu_, other.mu_);
        id_to_str_ = std::move(other.id_to_str_);
        str_to_id_ = std::move(other.str_to_id_);
        return *this;
    }

    [[nodiscard]] SymbolId intern(std::string_view sv) {
        {
            std::shared_lock<std::shared_mutex> rlock(mu_);
            auto it = str_to_id_.find(sv);
            if (it != str_to_id_.end()) {
                return it->second;
            }
        }
        std::unique_lock<std::shared_mutex> wlock(mu_);
        auto it = str_to_id_.find(sv);
        if (it != str_to_id_.end()) {
            return it->second;
        }
        const auto id = static_cast<SymbolId>(id_to_str_.size());
        id_to_str_.emplace_back(sv);
        str_to_id_.emplace(id_to_str_.back(), id);
        return id;
    }

    [[nodiscard]] SymbolId encode(std::string_view sv) { return intern(sv); }

    [[nodiscard]] std::optional<SymbolId> find(std::string_view sv) const {
        std::shared_lock<std::shared_mutex> rlock(mu_);
        auto it = str_to_id_.find(sv);
        if (it == str_to_id_.end()) {
            return std::nullopt;
        }
        return it->second;
    }

    // Safe reference stability: std::deque never invalidates references to existing elements on push_back.
    [[nodiscard]] const std::string& resolve(SymbolId id) const {
        static const std::string kEmpty;
        std::shared_lock<std::shared_mutex> rlock(mu_);
        if (id < 0 || static_cast<std::size_t>(id) >= id_to_str_.size()) {
            return kEmpty;
        }
        return id_to_str_[static_cast<std::size_t>(id)];
    }

    [[nodiscard]] const std::string& decode(SymbolId id) const { return resolve(id); }

    [[nodiscard]] static constexpr int32_t ord(SymbolId id) noexcept { return id; }

    [[nodiscard]] std::size_t size() const {
        std::shared_lock<std::shared_mutex> rlock(mu_);
        return id_to_str_.size();
    }

    void clear() {
        std::unique_lock<std::shared_mutex> wlock(mu_);
        id_to_str_.clear();
        str_to_id_.clear();
    }

    // Convenience conversions directly on SymbolTable
    [[nodiscard]] SymbolId to_string(RamSigned v) { return intern(std::to_string(v)); }
    [[nodiscard]] SymbolId to_string(RamUnsigned v) { return intern(std::to_string(v)); }
    [[nodiscard]] SymbolId to_string(RamFloat v) { return intern(std::to_string(v)); }

    [[nodiscard]] RamSigned to_number(SymbolId id) const {
        return detail::parse_signed_impl(resolve(id), nullptr, 0);
    }

    [[nodiscard]] RamUnsigned to_unsigned(SymbolId id) const {
        return detail::parse_unsigned_impl(resolve(id), nullptr, 0);
    }

    [[nodiscard]] RamFloat to_float(SymbolId id) const {
        return detail::parse_float_impl(resolve(id), nullptr);
    }

private:
    mutable std::shared_mutex mu_;
    std::deque<std::string> id_to_str_;
    std::unordered_map<std::string, SymbolId, TransparentStringHash, std::equal_to<>> str_to_id_;
};

// ============================================================================
// Runtime Type Schema Registry (for Record / ADT I/O Formatting & Parsing)
// ============================================================================

enum class TypeKind : uint8_t {
    Signed,
    Unsigned,
    Float,
    Symbol,
    Record,
    Adt,
};

struct AdtBranchDesc {
    std::string name;                // Branch name without leading '$'
    int32_t tag = 0;                 // Branch tag used in RecordTable::pack_adt
    std::vector<std::string> fields; // Field type names
};

struct TypeDesc {
    std::string name;
    TypeKind kind = TypeKind::Signed;
    std::vector<std::string> record_fields;  // Record field type names
    std::vector<AdtBranchDesc> adt_branches; // ADT branches
};

class TypeRegistry {
public:
    TypeRegistry() {
        register_primitive("number", TypeKind::Signed);
        register_primitive("unsigned", TypeKind::Unsigned);
        register_primitive("float", TypeKind::Float);
        register_primitive("symbol", TypeKind::Symbol);
    }

    void register_primitive(std::string name, TypeKind kind) {
        TypeDesc desc;
        desc.name = name;
        desc.kind = kind;
        types_[std::move(name)] = std::move(desc);
    }

    void register_alias(std::string name, const std::string& target) {
        if (const auto* base = find(target)) {
            TypeDesc copy = *base;
            copy.name = name;
            types_[std::move(name)] = std::move(copy);
        } else {
            register_primitive(std::move(name), TypeKind::Symbol);
        }
    }

    void register_record(std::string name, std::vector<std::string> field_types) {
        TypeDesc desc;
        desc.name = name;
        desc.kind = TypeKind::Record;
        desc.record_fields = std::move(field_types);
        types_[std::move(name)] = std::move(desc);
    }

    void register_adt(std::string name, std::vector<AdtBranchDesc> branches) {
        TypeDesc desc;
        desc.name = name;
        desc.kind = TypeKind::Adt;
        desc.adt_branches = std::move(branches);
        types_[std::move(name)] = std::move(desc);
    }

    [[nodiscard]] const TypeDesc* find(const std::string& name) const {
        auto it = types_.find(name);
        if (it == types_.end()) {
            return nullptr;
        }
        return &it->second;
    }

    [[nodiscard]] TypeKind kind_of(const std::string& name) const {
        if (const auto* d = find(name)) {
            return d->kind;
        }
        if (name == "number" || name == "i") return TypeKind::Signed;
        if (name == "unsigned" || name == "u") return TypeKind::Unsigned;
        if (name == "float" || name == "f") return TypeKind::Float;
        return TypeKind::Symbol;
    }

private:
    std::unordered_map<std::string, TypeDesc> types_;
};

// ============================================================================
// RecordTable: Thread-Safe Interned Records ([f0, f1, ...]) & ADTs
// ============================================================================

class RecordTable {
public:
    static constexpr int32_t RECORD_TAG = -1;

    struct Entry {
        int32_t tag = RECORD_TAG; // RECORD_TAG (-1) for record; >= 0 for ADT branch_tag
        std::vector<RamDomain> fields;

        bool operator==(const Entry& o) const = default;
    };

    struct EntryHash {
        [[nodiscard]] std::size_t operator()(const Entry& e) const noexcept {
            std::size_t seed = std::hash<int32_t>{}(e.tag);
            seed ^= std::hash<std::size_t>{}(e.fields.size()) + 0x9e3779b97f4a7c15ULL + (seed << 6) +
                    (seed >> 2);
            for (RamDomain v : e.fields) {
                TupleHash::hash_combine(seed, v);
            }
            return seed;
        }
    };

    RecordTable() {
        // Index 0 is permanently reserved for NIL_RECORD (0).
        entries_.push_back(Entry{RECORD_TAG, {}});
    }

    RecordTable(const RecordTable& other) {
        std::shared_lock<std::shared_mutex> lock(other.mu_);
        entries_ = other.entries_;
        entry_to_id_ = other.entry_to_id_;
    }

    RecordTable& operator=(const RecordTable& other) {
        if (this == &other) {
            return *this;
        }
        std::scoped_lock lock(mu_, other.mu_);
        entries_ = other.entries_;
        entry_to_id_ = other.entry_to_id_;
        return *this;
    }

    RecordTable(RecordTable&& other) noexcept {
        std::unique_lock<std::shared_mutex> lock(other.mu_);
        entries_ = std::move(other.entries_);
        entry_to_id_ = std::move(other.entry_to_id_);
        if (entries_.empty()) {
            entries_.push_back(Entry{RECORD_TAG, {}});
        }
    }

    RecordTable& operator=(RecordTable&& other) noexcept {
        if (this == &other) {
            return *this;
        }
        std::scoped_lock lock(mu_, other.mu_);
        entries_ = std::move(other.entries_);
        entry_to_id_ = std::move(other.entry_to_id_);
        if (entries_.empty()) {
            entries_.push_back(Entry{RECORD_TAG, {}});
        }
        return *this;
    }

    // ---- Record Packing / Unpacking ----

    [[nodiscard]] RecordId pack_record(std::span<const RamDomain> fields) {
        Entry key{RECORD_TAG, std::vector<RamDomain>(fields.begin(), fields.end())};
        return intern_entry(std::move(key));
    }

    [[nodiscard]] RecordId pack_record(std::initializer_list<RamDomain> fields) {
        return pack_record(std::span<const RamDomain>(fields.begin(), fields.size()));
    }

    [[nodiscard]] RecordId pack_record(const std::vector<RamDomain>& fields) {
        return pack_record(std::span<const RamDomain>(fields.data(), fields.size()));
    }

    [[nodiscard]] RecordId pack_record() {
        return pack_record(std::span<const RamDomain>{});
    }

    template <typename... Args>
        requires(sizeof...(Args) >= 1 && (std::is_arithmetic_v<std::decay_t<Args>> && ...))
    [[nodiscard]] RecordId pack_record_values(Args... args) {
        std::array<RamDomain, sizeof...(Args)> arr{to_domain(args)...};
        return pack_record(std::span<const RamDomain>(arr));
    }

    // Safe zero-copy view: deque elements and their immutable vectors never relocate after insertion.
    [[nodiscard]] std::span<const RamDomain> unpack_record(RecordId id) const {
        std::shared_lock<std::shared_mutex> rlock(mu_);
        if (id <= NIL_RECORD || static_cast<std::size_t>(id) >= entries_.size()) {
            return {};
        }
        const auto& f = entries_[static_cast<std::size_t>(id)].fields;
        return std::span<const RamDomain>(f.data(), f.size());
    }

    [[nodiscard]] RamDomain unpack_record_field(RecordId id, std::size_t index) const {
        auto sp = unpack_record(id);
        if (index >= sp.size()) {
            return 0;
        }
        return sp[index];
    }

    [[nodiscard]] bool is_nil(RecordId id) const noexcept { return id == NIL_RECORD; }

    // ---- ADT Packing / Unpacking ----

    [[nodiscard]] RecordId pack_adt(int32_t branch_tag, std::span<const RamDomain> fields) {
        Entry key{branch_tag, std::vector<RamDomain>(fields.begin(), fields.end())};
        return intern_entry(std::move(key));
    }

    [[nodiscard]] RecordId pack_adt(int32_t branch_tag, std::initializer_list<RamDomain> fields) {
        return pack_adt(branch_tag, std::span<const RamDomain>(fields.begin(), fields.size()));
    }

    [[nodiscard]] RecordId pack_adt(int32_t branch_tag, const std::vector<RamDomain>& fields) {
        return pack_adt(branch_tag, std::span<const RamDomain>(fields.data(), fields.size()));
    }

    [[nodiscard]] RecordId pack_adt(int32_t branch_tag) {
        return pack_adt(branch_tag, std::span<const RamDomain>{});
    }

    template <typename... Args>
        requires(sizeof...(Args) >= 1 && (std::is_arithmetic_v<std::decay_t<Args>> && ...))
    [[nodiscard]] RecordId pack_adt_values(int32_t branch_tag, Args... args) {
        std::array<RamDomain, sizeof...(Args)> arr{to_domain(args)...};
        return pack_adt(branch_tag, std::span<const RamDomain>(arr));
    }

    [[nodiscard]] int32_t adt_branch(RecordId id) const {
        std::shared_lock<std::shared_mutex> rlock(mu_);
        if (id <= NIL_RECORD || static_cast<std::size_t>(id) >= entries_.size()) {
            return -1;
        }
        return entries_[static_cast<std::size_t>(id)].tag;
    }

    [[nodiscard]] std::span<const RamDomain> unpack_adt(RecordId id) const {
        std::shared_lock<std::shared_mutex> rlock(mu_);
        if (id <= NIL_RECORD || static_cast<std::size_t>(id) >= entries_.size()) {
            return {};
        }
        const auto& f = entries_[static_cast<std::size_t>(id)].fields;
        return std::span<const RamDomain>(f.data(), f.size());
    }

    [[nodiscard]] RamDomain unpack_adt_field(RecordId id, std::size_t index) const {
        auto sp = unpack_adt(id);
        if (index >= sp.size()) {
            return 0;
        }
        return sp[index];
    }

    [[nodiscard]] std::size_t size() const {
        std::shared_lock<std::shared_mutex> rlock(mu_);
        return entries_.size() > 0 ? entries_.size() - 1 : 0;
    }

    void clear() {
        std::unique_lock<std::shared_mutex> wlock(mu_);
        entries_.clear();
        entry_to_id_.clear();
        entries_.push_back(Entry{RECORD_TAG, {}});
    }

    // ---- Recursive Formatting (Matching Souffle 2.5 WriteStream) ----

    static void format_symbol_value(
            std::ostream& os, const std::string& val, bool rfc4180, bool top_level_field) {
        if (!rfc4180) {
            os << val;
            return;
        }
        if (!top_level_field) {
            os << '"';
        }
        os << '"';
        for (char ch : val) {
            if (ch == '"') {
                os << '\\' << '"';
            }
            os << ch;
        }
        if (!top_level_field) {
            os << '"';
        }
        os << '"';
    }

    void format_value(std::ostream& os, RamDomain raw_val, const std::string& type_name,
            const SymbolTable& sym_tab, const TypeRegistry& types, bool rfc4180 = false,
            bool top_level_field = true) const {
        const TypeDesc* desc = types.find(type_name);
        const TypeKind kind = desc ? desc->kind : types.kind_of(type_name);

        switch (kind) {
            case TypeKind::Signed:
                os << raw_val;
                break;
            case TypeKind::Unsigned:
                os << from_domain<RamUnsigned>(raw_val);
                break;
            case TypeKind::Float: {
                auto prev_prec = os.precision();
                os << std::setprecision(std::numeric_limits<RamFloat>::max_digits10)
                   << from_domain<RamFloat>(raw_val) << std::setprecision(prev_prec);
                break;
            }
            case TypeKind::Symbol:
                format_symbol_value(os, sym_tab.resolve(raw_val), rfc4180, top_level_field);
                break;
            case TypeKind::Record:
                if (rfc4180 && top_level_field) os << '"';
                format_record_to(os, raw_val, desc, sym_tab, types, rfc4180);
                if (rfc4180 && top_level_field) os << '"';
                break;
            case TypeKind::Adt:
                if (rfc4180 && top_level_field) os << '"';
                format_adt_to(os, raw_val, desc, sym_tab, types, rfc4180);
                if (rfc4180 && top_level_field) os << '"';
                break;
        }
    }

    [[nodiscard]] std::string format_record(RecordId id, const std::string& type_name,
            const SymbolTable& sym_tab, const TypeRegistry& types) const {
        std::ostringstream os;
        format_record_to(os, id, types.find(type_name), sym_tab, types, false);
        return os.str();
    }

    [[nodiscard]] std::string format_adt(RecordId id, const std::string& type_name,
            const SymbolTable& sym_tab, const TypeRegistry& types) const {
        std::ostringstream os;
        format_adt_to(os, id, types.find(type_name), sym_tab, types, false);
        return os.str();
    }

    // ---- Recursive Parsing (Matching Souffle 2.5 ReadStream) ----

    [[nodiscard]] RamDomain parse_value(std::string_view text, const std::string& type_name,
            SymbolTable& sym_tab, const TypeRegistry& types) {
        const TypeDesc* desc = types.find(type_name);
        const TypeKind kind = desc ? desc->kind : types.kind_of(type_name);

        switch (kind) {
            case TypeKind::Symbol:
                return sym_tab.intern(text);
            case TypeKind::Signed: {
                std::string s(text);
                std::size_t read = 0;
                RamSigned val = detail::parse_signed_impl(s, &read, 0);
                if (read != s.size()) {
                    throw std::invalid_argument("Trailing chars in signed integer: " + s);
                }
                return val;
            }
            case TypeKind::Unsigned: {
                std::string s(text);
                std::size_t read = 0;
                RamUnsigned val = detail::parse_unsigned_impl(s, &read, 0);
                if (read != s.size()) {
                    throw std::invalid_argument("Trailing chars in unsigned integer: " + s);
                }
                return to_domain(val);
            }
            case TypeKind::Float: {
                std::string s(text);
                std::size_t read = 0;
                RamFloat val = detail::parse_float_impl(s, &read);
                if (read != s.size()) {
                    throw std::invalid_argument("Trailing chars in float: " + s);
                }
                return to_domain(val);
            }
            case TypeKind::Record: {
                std::size_t pos = 0;
                RecordId id = parse_record(text, pos, type_name, sym_tab, types);
                skip_ws(text, pos);
                if (pos != text.size()) {
                    throw std::invalid_argument("Trailing chars after record: " + std::string(text));
                }
                return id;
            }
            case TypeKind::Adt: {
                std::size_t pos = 0;
                RecordId id = parse_adt(text, pos, type_name, sym_tab, types);
                skip_ws(text, pos);
                if (pos != text.size()) {
                    throw std::invalid_argument("Trailing chars after ADT: " + std::string(text));
                }
                return id;
            }
        }
        return 0;
    }

    [[nodiscard]] RecordId parse_record(std::string_view src, std::size_t& pos,
            const std::string& type_name, SymbolTable& sym_tab, const TypeRegistry& types) {
        const TypeDesc* desc = types.find(type_name);
        if (!desc || desc->kind != TypeKind::Record) {
            throw std::invalid_argument("Unknown record type: " + type_name);
        }
        skip_ws(src, pos);
        if (pos + 3 <= src.size() && src.substr(pos, 3) == "nil" &&
            (pos + 3 == src.size() || !std::isalnum(static_cast<unsigned char>(src[pos + 3])))) {
            pos += 3;
            return NIL_RECORD;
        }
        expect_char(src, pos, '[');
        std::vector<RamDomain> vals;
        vals.reserve(desc->record_fields.size());
        for (std::size_t i = 0; i < desc->record_fields.size(); ++i) {
            if (i > 0) {
                expect_char(src, pos, ',');
            }
            vals.push_back(parse_nested_field(src, pos, desc->record_fields[i], ",]", sym_tab, types));
        }
        expect_char(src, pos, ']');
        return pack_record(vals);
    }

    [[nodiscard]] RecordId parse_adt(std::string_view src, std::size_t& pos,
            const std::string& type_name, SymbolTable& sym_tab, const TypeRegistry& types) {
        const TypeDesc* desc = types.find(type_name);
        if (!desc || desc->kind != TypeKind::Adt) {
            throw std::invalid_argument("Unknown ADT type: " + type_name);
        }
        expect_char(src, pos, '$');
        skip_ws(src, pos);
        const std::size_t start = pos;
        while (pos < src.size()) {
            unsigned char ch = static_cast<unsigned char>(src[pos]);
            if (std::isalnum(ch) || ch == '_' || ch == '?' || ch == '.') {
                ++pos;
            } else {
                break;
            }
        }
        std::string_view bname = src.substr(start, pos - start);
        const AdtBranchDesc* branch = nullptr;
        for (const auto& b : desc->adt_branches) {
            if (b.name == bname) {
                branch = &b;
                break;
            }
        }
        if (!branch) {
            throw std::invalid_argument("Unknown ADT branch: $" + std::string(bname));
        }
        if (branch->fields.empty()) {
            // Souffle writes 0-arg branches without '()', but also tolerate '()' if present.
            std::size_t save = pos;
            skip_ws(src, save);
            if (save < src.size() && src[save] == '(') {
                ++save;
                skip_ws(src, save);
                if (save < src.size() && src[save] == ')') {
                    pos = save + 1;
                }
            }
            return pack_adt(branch->tag);
        }
        expect_char(src, pos, '(');
        std::vector<RamDomain> vals;
        vals.reserve(branch->fields.size());
        for (std::size_t i = 0; i < branch->fields.size(); ++i) {
            if (i > 0) {
                expect_char(src, pos, ',');
            }
            vals.push_back(parse_nested_field(src, pos, branch->fields[i], ",)", sym_tab, types));
        }
        expect_char(src, pos, ')');
        return pack_adt(branch->tag, vals);
    }

private:
    [[nodiscard]] RecordId intern_entry(Entry&& key) {
        {
            std::shared_lock<std::shared_mutex> rlock(mu_);
            auto it = entry_to_id_.find(key);
            if (it != entry_to_id_.end()) {
                return it->second;
            }
        }
        std::unique_lock<std::shared_mutex> wlock(mu_);
        auto it = entry_to_id_.find(key);
        if (it != entry_to_id_.end()) {
            return it->second;
        }
        const auto id = static_cast<RecordId>(entries_.size());
        entries_.push_back(std::move(key));
        entry_to_id_.emplace(entries_.back(), id);
        return id;
    }

    void format_record_to(std::ostream& os, RecordId id, const TypeDesc* desc,
            const SymbolTable& sym_tab, const TypeRegistry& types, bool rfc4180) const {
        if (id == NIL_RECORD) {
            os << "nil";
            return;
        }
        auto fields = unpack_record(id);
        os << '[';
        for (std::size_t i = 0; i < fields.size(); ++i) {
            if (i > 0) {
                os << ", ";
            }
            if (desc && i < desc->record_fields.size()) {
                format_value(os, fields[i], desc->record_fields[i], sym_tab, types, rfc4180, false);
            } else {
                os << fields[i];
            }
        }
        os << ']';
    }

    void format_adt_to(std::ostream& os, RecordId id, const TypeDesc* desc,
            const SymbolTable& sym_tab, const TypeRegistry& types, bool rfc4180) const {
        int32_t tag = adt_branch(id);
        auto fields = unpack_adt(id);
        const AdtBranchDesc* branch = nullptr;
        if (desc) {
            for (const auto& b : desc->adt_branches) {
                if (b.tag == tag) {
                    branch = &b;
                    break;
                }
            }
        }
        os << '$';
        if (branch) {
            os << branch->name;
        } else {
            os << "Branch_" << tag;
        }
        if (!fields.empty()) {
            os << '(';
            for (std::size_t i = 0; i < fields.size(); ++i) {
                if (i > 0) {
                    os << ", ";
                }
                if (branch && i < branch->fields.size()) {
                    format_value(os, fields[i], branch->fields[i], sym_tab, types, rfc4180, false);
                } else {
                    os << fields[i];
                }
            }
            os << ')';
        }
    }

    static void skip_ws(std::string_view src, std::size_t& pos) noexcept {
        while (pos < src.size() && std::isspace(static_cast<unsigned char>(src[pos]))) {
            ++pos;
        }
    }

    static void expect_char(std::string_view src, std::size_t& pos, char expected) {
        skip_ws(src, pos);
        if (pos >= src.size() || src[pos] != expected) {
            throw std::invalid_argument(std::string("Expected '") + expected + "' while parsing record/ADT");
        }
        ++pos;
    }

    [[nodiscard]] RamDomain parse_nested_field(std::string_view src, std::size_t& pos,
            const std::string& field_type, std::string_view stop_chars, SymbolTable& sym_tab,
            const TypeRegistry& types) {
        skip_ws(src, pos);
        const TypeDesc* desc = types.find(field_type);
        const TypeKind kind = desc ? desc->kind : types.kind_of(field_type);

        switch (kind) {
            case TypeKind::Record:
                return parse_record(src, pos, field_type, sym_tab, types);
            case TypeKind::Adt:
                return parse_adt(src, pos, field_type, sym_tab, types);
            case TypeKind::Symbol: {
                if (pos < src.size() && src[pos] == '"') {
                    ++pos;
                    std::string out;
                    bool closed = false;
                    while (pos < src.size()) {
                        char c = src[pos++];
                        if (c == '\\' && pos < src.size()) {
                            out.push_back(src[pos++]);
                        } else if (c == '"') {
                            closed = true;
                            break;
                        } else {
                            out.push_back(c);
                        }
                    }
                    if (!closed) {
                        throw std::invalid_argument("Unterminated quoted symbol in record/ADT");
                    }
                    return sym_tab.intern(out);
                }
                std::size_t end = src.find_first_of(stop_chars, pos);
                if (end == std::string_view::npos) {
                    throw std::invalid_argument("Unexpected end of input while reading nested symbol");
                }
                std::string_view tok = src.substr(pos, end - pos);
                pos = end;
                return sym_tab.intern(tok);
            }
            case TypeKind::Signed: {
                std::string tail(src.substr(pos));
                std::size_t consumed = 0;
                RamSigned val = detail::parse_signed_impl(tail, &consumed, 0);
                pos += consumed;
                return val;
            }
            case TypeKind::Unsigned: {
                std::string tail(src.substr(pos));
                std::size_t consumed = 0;
                RamUnsigned val = detail::parse_unsigned_impl(tail, &consumed, 0);
                pos += consumed;
                return to_domain(val);
            }
            case TypeKind::Float: {
                std::string tail(src.substr(pos));
                std::size_t consumed = 0;
                RamFloat val = detail::parse_float_impl(tail, &consumed);
                pos += consumed;
                return to_domain(val);
            }
        }
        return 0;
    }

    mutable std::shared_mutex mu_;
    std::deque<Entry> entries_;
    std::unordered_map<Entry, RecordId, EntryHash> entry_to_id_;
};

// ============================================================================
// Souffle 2.5 Intrinsic Functors (namespace lattix::souffle::fn)
// ============================================================================

namespace fn {

inline constexpr uint32_t SHIFT_MASK = 31U;

// ---- Arithmetic (UBSan-safe two's complement for signed 32-bit) ----

template <typename T>
[[nodiscard]] inline constexpr T add(T a, T b) noexcept {
    if constexpr (std::is_same_v<T, int32_t>) {
        return static_cast<int32_t>(static_cast<uint32_t>(a) + static_cast<uint32_t>(b));
    } else {
        return static_cast<T>(a + b);
    }
}

template <typename T>
[[nodiscard]] inline constexpr T sub(T a, T b) noexcept {
    if constexpr (std::is_same_v<T, int32_t>) {
        return static_cast<int32_t>(static_cast<uint32_t>(a) - static_cast<uint32_t>(b));
    } else {
        return static_cast<T>(a - b);
    }
}

template <typename T>
[[nodiscard]] inline constexpr T mul(T a, T b) noexcept {
    if constexpr (std::is_same_v<T, int32_t>) {
        return static_cast<int32_t>(static_cast<uint32_t>(a) * static_cast<uint32_t>(b));
    } else {
        return static_cast<T>(a * b);
    }
}

template <typename T>
[[nodiscard]] inline constexpr T neg(T a) noexcept {
    if constexpr (std::is_same_v<T, int32_t>) {
        return static_cast<int32_t>(0U - static_cast<uint32_t>(a));
    } else {
        return -a;
    }
}

template <typename T>
[[nodiscard]] inline constexpr T div(T a, T b) noexcept {
    if constexpr (std::is_same_v<T, int32_t>) {
        if (b == 0) return 0;
        if (a == std::numeric_limits<int32_t>::min() && b == -1) {
            return std::numeric_limits<int32_t>::min();
        }
        return a / b;
    } else if constexpr (std::is_integral_v<T>) {
        if (b == 0) return 0;
        return static_cast<T>(a / b);
    } else {
        return a / b;
    }
}

template <typename T>
[[nodiscard]] inline constexpr T mod(T a, T b) noexcept {
    if constexpr (std::is_same_v<T, int32_t>) {
        if (b == 0) return 0;
        if (a == std::numeric_limits<int32_t>::min() && b == -1) {
            return 0;
        }
        return a % b;
    } else {
        if (b == 0) return 0;
        return static_cast<T>(a % b);
    }
}

[[nodiscard]] inline int32_t pow(int32_t a, int32_t b) noexcept {
    return static_cast<int32_t>(static_cast<int64_t>(std::pow(static_cast<double>(a), static_cast<double>(b))));
}

[[nodiscard]] inline uint32_t pow(uint32_t a, uint32_t b) noexcept {
    return static_cast<uint32_t>(static_cast<int64_t>(std::pow(static_cast<double>(a), static_cast<double>(b))));
}

[[nodiscard]] inline float pow(float a, float b) noexcept {
    return std::pow(a, b);
}

[[nodiscard]] inline double pow(double a, double b) noexcept {
    return std::pow(a, b);
}

// ---- Bitwise ----

template <typename T>
[[nodiscard]] inline constexpr T band(T a, T b) noexcept {
    return static_cast<T>(a & b);
}

template <typename T>
[[nodiscard]] inline constexpr T bor(T a, T b) noexcept {
    return static_cast<T>(a | b);
}

template <typename T>
[[nodiscard]] inline constexpr T bxor(T a, T b) noexcept {
    return static_cast<T>(a ^ b);
}

template <typename T>
[[nodiscard]] inline constexpr T bnot(T a) noexcept {
    return static_cast<T>(~a);
}

template <typename T>
[[nodiscard]] inline constexpr T bshl(T a, T b) noexcept {
    return static_cast<T>(static_cast<uint32_t>(a) << (static_cast<uint32_t>(b) & SHIFT_MASK));
}

template <typename T>
[[nodiscard]] inline constexpr T bshr(T a, T b) noexcept {
    const uint32_t shift = static_cast<uint32_t>(b) & SHIFT_MASK;
    if constexpr (std::is_signed_v<T>) {
        return static_cast<T>(a >> shift);
    } else {
        return static_cast<T>(static_cast<uint32_t>(a) >> shift);
    }
}

template <typename T>
[[nodiscard]] inline constexpr T bshru(T a, T b) noexcept {
    const uint32_t shift = static_cast<uint32_t>(b) & SHIFT_MASK;
    return static_cast<T>(static_cast<uint32_t>(a) >> shift);
}

// ---- Logical (returns 0 or 1 in the operand's integral domain) ----

template <typename T>
[[nodiscard]] inline constexpr T land(T a, T b) noexcept {
    return static_cast<T>((a != 0) && (b != 0));
}

template <typename T>
[[nodiscard]] inline constexpr T lor(T a, T b) noexcept {
    return static_cast<T>((a != 0) || (b != 0));
}

template <typename T>
[[nodiscard]] inline constexpr T lxor(T a, T b) noexcept {
    return static_cast<T>((a != 0) != (b != 0));
}

template <typename T>
[[nodiscard]] inline constexpr T lnot(T a) noexcept {
    return static_cast<T>(a == 0);
}

// ---- Variadic Min / Max (numeric & lexicographic symbol) ----

template <typename T>
[[nodiscard]] inline constexpr T smin(T a) noexcept {
    return a;
}

template <typename T, typename... Rest>
[[nodiscard]] inline constexpr T smin(T first, T second, Rest... rest) noexcept {
    return smin(first < second ? first : second, rest...);
}

template <typename T>
[[nodiscard]] inline constexpr T smax(T a) noexcept {
    return a;
}

template <typename T, typename... Rest>
[[nodiscard]] inline constexpr T smax(T first, T second, Rest... rest) noexcept {
    return smax(first > second ? first : second, rest...);
}

[[nodiscard]] inline SymbolId sym_min(const SymbolTable&, SymbolId a) noexcept {
    return a;
}

template <typename... Rest>
[[nodiscard]] inline SymbolId sym_min(
        const SymbolTable& st, SymbolId first, SymbolId second, Rest... rest) {
    SymbolId m = (st.resolve(first) < st.resolve(second)) ? first : second;
    return sym_min(st, m, rest...);
}

[[nodiscard]] inline SymbolId sym_max(const SymbolTable&, SymbolId a) noexcept {
    return a;
}

template <typename... Rest>
[[nodiscard]] inline SymbolId sym_max(
        const SymbolTable& st, SymbolId first, SymbolId second, Rest... rest) {
    SymbolId m = (st.resolve(first) > st.resolve(second)) ? first : second;
    return sym_max(st, m, rest...);
}

// Lexicographic symbol comparisons (<, <=, >, >=) matching Souffle 2.5
[[nodiscard]] inline bool sym_lt(const SymbolTable& st, SymbolId a, SymbolId b) {
    return st.resolve(a) < st.resolve(b);
}
[[nodiscard]] inline bool sym_le(const SymbolTable& st, SymbolId a, SymbolId b) {
    return st.resolve(a) <= st.resolve(b);
}
[[nodiscard]] inline bool sym_gt(const SymbolTable& st, SymbolId a, SymbolId b) {
    return st.resolve(a) > st.resolve(b);
}
[[nodiscard]] inline bool sym_ge(const SymbolTable& st, SymbolId a, SymbolId b) {
    return st.resolve(a) >= st.resolve(b);
}

// ---- Casts & Type Conversions ----

template <typename To, typename From>
[[nodiscard]] inline constexpr To as_cast(From value) noexcept {
    return static_cast<To>(value);
}

template <typename T>
[[nodiscard]] inline RamSigned ord(T value) noexcept {
    return to_domain(value);
}

[[nodiscard]] inline RamSigned to_number(RamSigned v) noexcept { return v; }
[[nodiscard]] inline RamSigned to_number(RamUnsigned v) noexcept { return static_cast<RamSigned>(v); }
[[nodiscard]] inline RamSigned to_number(RamFloat v) noexcept { return static_cast<RamSigned>(v); }
[[nodiscard]] inline RamSigned to_number(const SymbolTable& st, SymbolId id) {
    return st.to_number(id);
}

[[nodiscard]] inline RamUnsigned to_unsigned(RamSigned v) noexcept { return static_cast<RamUnsigned>(v); }
[[nodiscard]] inline RamUnsigned to_unsigned(RamUnsigned v) noexcept { return v; }
[[nodiscard]] inline RamUnsigned to_unsigned(RamFloat v) noexcept { return static_cast<RamUnsigned>(v); }
[[nodiscard]] inline RamUnsigned to_unsigned(const SymbolTable& st, SymbolId id) {
    return st.to_unsigned(id);
}

[[nodiscard]] inline RamFloat to_float(RamSigned v) noexcept { return static_cast<RamFloat>(v); }
[[nodiscard]] inline RamFloat to_float(RamUnsigned v) noexcept { return static_cast<RamFloat>(v); }
[[nodiscard]] inline RamFloat to_float(RamFloat v) noexcept { return v; }
[[nodiscard]] inline RamFloat to_float(const SymbolTable& st, SymbolId id) {
    return st.to_float(id);
}

[[nodiscard]] inline SymbolId to_string(SymbolTable& st, RamSigned v) {
    return st.intern(std::to_string(v));
}
[[nodiscard]] inline SymbolId to_string(SymbolTable& st, RamUnsigned v) {
    return st.intern(std::to_string(v));
}
[[nodiscard]] inline SymbolId to_string(SymbolTable& st, RamFloat v) {
    return st.intern(std::to_string(v));
}
[[nodiscard]] inline SymbolId to_string_i(SymbolTable& st, RamSigned v) {
    return st.intern(std::to_string(v));
}
[[nodiscard]] inline SymbolId to_string_u(SymbolTable& st, RamUnsigned v) {
    return st.intern(std::to_string(v));
}
[[nodiscard]] inline SymbolId to_string_f(SymbolTable& st, RamFloat v) {
    return st.intern(std::to_string(v));
}
[[nodiscard]] inline SymbolId to_string_s(const SymbolTable&, SymbolId id) noexcept {
    return id;
}

// ---- Auto-Increment Counter ----

class AutoIncCounter {
public:
    [[nodiscard]] int32_t next() noexcept {
        return counter_.fetch_add(1, std::memory_order_relaxed);
    }
    void reset(int32_t start = 0) noexcept {
        counter_.store(start, std::memory_order_relaxed);
    }

private:
    std::atomic<int32_t> counter_{0};
};

inline std::atomic<int32_t>& global_autoinc_counter() noexcept {
    static std::atomic<int32_t> counter{0};
    return counter;
}

[[nodiscard]] inline int32_t autoinc() noexcept {
    return global_autoinc_counter().fetch_add(1, std::memory_order_relaxed);
}

inline void reset_autoinc(int32_t start = 0) noexcept {
    global_autoinc_counter().store(start, std::memory_order_relaxed);
}

// ---- Lazy Range Generator: range(start, end [, step]) for int32_t / uint32_t / float ----

template <typename T>
class RangeView {
public:
    enum class Mode : uint8_t {
        Empty,
        Forward,
        Backward,
        SingleZeroStep,
    };

    class Iterator {
    public:
        using iterator_category = std::input_iterator_tag;
        using value_type = T;
        using difference_type = std::ptrdiff_t;
        using pointer = const T*;
        using reference = T;

        Iterator() noexcept = default;
        Iterator(T cur, T end, T step, Mode mode, bool done) noexcept
            : cur_(cur), end_(end), step_(step), mode_(mode), done_(done) {}

        [[nodiscard]] T operator*() const noexcept { return cur_; }

        Iterator& operator++() noexcept {
            if (done_) {
                return *this;
            }
            switch (mode_) {
                case Mode::Empty:
                    done_ = true;
                    break;
                case Mode::SingleZeroStep:
                    done_ = true;
                    break;
                case Mode::Forward: {
                    if constexpr (std::is_integral_v<T>) {
                        // Overflow-safe check before adding positive step
                        using U = std::make_unsigned_t<T>;
                        const U remaining = static_cast<U>(end_) - static_cast<U>(cur_);
                        const U ustep = static_cast<U>(step_);
                        if (ustep >= remaining) {
                            done_ = true;
                        } else {
                            cur_ = static_cast<T>(static_cast<U>(cur_) + ustep);
                        }
                    } else {
                        T next = cur_ + step_;
                        if (!(next < end_) || next == cur_) {
                            done_ = true;
                        } else {
                            cur_ = next;
                        }
                    }
                    break;
                }
                case Mode::Backward: {
                    if constexpr (std::is_unsigned_v<T>) {
                        // Only used for 2-arg backward unsigned range(from > to) with step = -1
                        const T dist = cur_ - end_;
                        if (dist <= static_cast<T>(1)) {
                            done_ = true;
                        } else {
                            --cur_;
                        }
                    } else if constexpr (std::is_integral_v<T> && std::is_signed_v<T>) {
                        // step_ < 0; compute positive magnitude safely even for INT_MIN
                        using U = std::make_unsigned_t<T>;
                        const U remaining = static_cast<U>(cur_) - static_cast<U>(end_);
                        const U mag = static_cast<U>(0) - static_cast<U>(step_);
                        if (mag >= remaining) {
                            done_ = true;
                        } else {
                            cur_ = static_cast<T>(static_cast<U>(cur_) - mag);
                        }
                    } else {
                        T next = cur_ + step_;
                        if (!(end_ < next) || next == cur_) {
                            done_ = true;
                        } else {
                            cur_ = next;
                        }
                    }
                    break;
                }
            }
            return *this;
        }

        Iterator operator++(int) noexcept {
            Iterator copy = *this;
            ++(*this);
            return copy;
        }

        [[nodiscard]] bool operator==(const Iterator& other) const noexcept {
            if (done_ && other.done_) {
                return true;
            }
            return done_ == other.done_ && cur_ == other.cur_;
        }

        [[nodiscard]] bool operator!=(const Iterator& other) const noexcept {
            return !(*this == other);
        }

    private:
        T cur_{};
        T end_{};
        T step_{};
        Mode mode_ = Mode::Empty;
        bool done_ = true;
    };

    RangeView(T start, T end) noexcept : start_(start), end_(end) {
        if (start == end) {
            mode_ = Mode::Empty;
            step_ = T(0);
        } else if (start < end) {
            mode_ = Mode::Forward;
            step_ = T(1);
        } else {
            mode_ = Mode::Backward;
            if constexpr (std::is_unsigned_v<T>) {
                step_ = T(1); // decrements by 1 in Backward unsigned mode
            } else {
                step_ = T(-1);
            }
        }
    }

    RangeView(T start, T end, T step) noexcept : start_(start), end_(end), step_(step) {
        if (step > T(0)) {
            mode_ = (start < end) ? Mode::Forward : Mode::Empty;
        } else if constexpr (std::is_signed_v<T> || std::is_floating_point_v<T>) {
            if (step < T(0)) {
                mode_ = (end < start) ? Mode::Backward : Mode::Empty;
            } else {
                mode_ = (start != end) ? Mode::SingleZeroStep : Mode::Empty;
            }
        } else {
            // unsigned step == 0
            mode_ = (start != end) ? Mode::SingleZeroStep : Mode::Empty;
        }
    }

    [[nodiscard]] Iterator begin() const noexcept {
        return Iterator(start_, end_, step_, mode_, mode_ == Mode::Empty);
    }

    [[nodiscard]] Iterator end() const noexcept {
        return Iterator();
    }

private:
    T start_{};
    T end_{};
    T step_{};
    Mode mode_ = Mode::Empty;
};

template <typename T>
[[nodiscard]] inline RangeView<T> range(T start, T end) noexcept {
    return RangeView<T>(start, end);
}

template <typename T>
[[nodiscard]] inline RangeView<T> range(T start, T end, T step) noexcept {
    return RangeView<T>(start, end, step);
}

// ---- String & Regex Functors ----

namespace detail_str {

inline void append_sym(std::string& out, const SymbolTable& st, SymbolId id) {
    out += st.resolve(id);
}

inline void append_sym(std::string& out, const SymbolTable&, std::string_view sv) {
    out += sv;
}

inline void append_sym(std::string& out, const SymbolTable&, const std::string& s) {
    out += s;
}

inline void append_sym(std::string& out, const SymbolTable&, const char* s) {
    if (s) out += s;
}

} // namespace detail_str

template <typename... Args>
[[nodiscard]] inline SymbolId cat(SymbolTable& st, Args&&... args) {
    std::string combined;
    (detail_str::append_sym(combined, st, std::forward<Args>(args)), ...);
    return st.intern(combined);
}

[[nodiscard]] inline int32_t strlen(const SymbolTable& st, SymbolId id) {
    return static_cast<int32_t>(st.resolve(id).size());
}

[[nodiscard]] inline SymbolId substr(SymbolTable& st, SymbolId id, int32_t idx, int32_t len) {
    const std::string& s = st.resolve(id);
    if (idx < 0 || len < 0 || static_cast<std::size_t>(idx) > s.size()) {
        return st.intern("");
    }
    return st.intern(std::string_view(s).substr(static_cast<std::size_t>(idx), static_cast<std::size_t>(len)));
}

[[nodiscard]] inline bool match(const SymbolTable& st, SymbolId pattern_id, SymbolId str_id) {
    const std::string& pat = st.resolve(pattern_id);
    const std::string& str = st.resolve(str_id);

    // Thread-local regex cache avoids lock contention in parallel Lattix evaluation.
    struct CacheEntry {
        bool valid = false;
        std::regex re;
    };
    thread_local std::unordered_map<std::string, CacheEntry> cache;

    auto it = cache.find(pat);
    if (it == cache.end()) {
        if (cache.size() >= 4096) {
            cache.clear();
        }
        CacheEntry entry;
        try {
            entry.re = std::regex(pat, std::regex::ECMAScript);
            entry.valid = true;
        } catch (const std::regex_error&) {
            entry.valid = false;
        }
        it = cache.emplace(pat, std::move(entry)).first;
    }
    if (!it->second.valid) {
        return false;
    }
    return std::regex_match(str, it->second.re);
}

[[nodiscard]] inline bool contains(const SymbolTable& st, SymbolId sub_id, SymbolId str_id) {
    const std::string& sub = st.resolve(sub_id);
    const std::string& str = st.resolve(str_id);
    return str.find(sub) != std::string::npos;
}

// ---- Math Functors ----

template <typename T>
[[nodiscard]] inline float sin(T x) noexcept { return std::sin(static_cast<float>(x)); }
template <typename T>
[[nodiscard]] inline float cos(T x) noexcept { return std::cos(static_cast<float>(x)); }
template <typename T>
[[nodiscard]] inline float tan(T x) noexcept { return std::tan(static_cast<float>(x)); }
template <typename T>
[[nodiscard]] inline float asin(T x) noexcept { return std::asin(static_cast<float>(x)); }
template <typename T>
[[nodiscard]] inline float acos(T x) noexcept { return std::acos(static_cast<float>(x)); }
template <typename T>
[[nodiscard]] inline float atan(T x) noexcept { return std::atan(static_cast<float>(x)); }
template <typename T>
[[nodiscard]] inline float sinh(T x) noexcept { return std::sinh(static_cast<float>(x)); }
template <typename T>
[[nodiscard]] inline float cosh(T x) noexcept { return std::cosh(static_cast<float>(x)); }
template <typename T>
[[nodiscard]] inline float tanh(T x) noexcept { return std::tanh(static_cast<float>(x)); }
template <typename T>
[[nodiscard]] inline float asinh(T x) noexcept { return std::asinh(static_cast<float>(x)); }
template <typename T>
[[nodiscard]] inline float acosh(T x) noexcept { return std::acosh(static_cast<float>(x)); }
template <typename T>
[[nodiscard]] inline float atanh(T x) noexcept { return std::atanh(static_cast<float>(x)); }
template <typename T>
[[nodiscard]] inline float log(T x) noexcept { return std::log(static_cast<float>(x)); }
template <typename T>
[[nodiscard]] inline float exp(T x) noexcept { return std::exp(static_cast<float>(x)); }

[[nodiscard]] inline int32_t abs(int32_t x) noexcept {
    if (x == std::numeric_limits<int32_t>::min()) return x;
    return x < 0 ? -x : x;
}
[[nodiscard]] inline uint32_t abs(uint32_t x) noexcept { return x; }
[[nodiscard]] inline float abs(float x) noexcept { return std::fabs(x); }
[[nodiscard]] inline double abs(double x) noexcept { return std::fabs(x); }

template <typename T>
[[nodiscard]] inline float floor(T x) noexcept { return std::floor(static_cast<float>(x)); }
template <typename T>
[[nodiscard]] inline float ceil(T x) noexcept { return std::ceil(static_cast<float>(x)); }
template <typename T>
[[nodiscard]] inline float round(T x) noexcept { return std::round(static_cast<float>(x)); }

} // namespace fn

// ============================================================================
// ChoiceDomainFilter<KeyTuple> & SubsumptionHelper<TupleT>
// ============================================================================

template <typename KeyTuple>
class ChoiceDomainFilter {
public:
    ChoiceDomainFilter() = default;

    ChoiceDomainFilter(const ChoiceDomainFilter& other) {
        std::shared_lock<std::shared_mutex> lock(other.mu_);
        claimed_ = other.claimed_;
    }

    ChoiceDomainFilter& operator=(const ChoiceDomainFilter& other) {
        if (this == &other) return *this;
        std::scoped_lock lock(mu_, other.mu_);
        claimed_ = other.claimed_;
        return *this;
    }

    ChoiceDomainFilter(ChoiceDomainFilter&& other) noexcept {
        std::unique_lock<std::shared_mutex> lock(other.mu_);
        claimed_ = std::move(other.claimed_);
    }

    ChoiceDomainFilter& operator=(ChoiceDomainFilter&& other) noexcept {
        if (this == &other) return *this;
        std::scoped_lock lock(mu_, other.mu_);
        claimed_ = std::move(other.claimed_);
        return *this;
    }

    // First-inserted key wins: returns true iff key has not been seen before.
    [[nodiscard]] bool try_claim(const KeyTuple& key) {
        {
            std::shared_lock<std::shared_mutex> rlock(mu_);
            if (claimed_.find(key) != claimed_.end()) {
                return false;
            }
        }
        std::unique_lock<std::shared_mutex> wlock(mu_);
        return claimed_.insert(key).second;
    }

    [[nodiscard]] bool contains(const KeyTuple& key) const {
        std::shared_lock<std::shared_mutex> rlock(mu_);
        return claimed_.find(key) != claimed_.end();
    }

    void clear() {
        std::unique_lock<std::shared_mutex> wlock(mu_);
        claimed_.clear();
    }

    [[nodiscard]] std::size_t size() const {
        std::shared_lock<std::shared_mutex> rlock(mu_);
        return claimed_.size();
    }

private:
    mutable std::shared_mutex mu_;
    std::unordered_set<KeyTuple, TupleHash> claimed_;
};

template <typename TupleT>
class SubsumptionHelper {
public:
    SubsumptionHelper() = default;

    SubsumptionHelper(const SubsumptionHelper& other) {
        std::lock_guard<std::mutex> lock(other.mu_);
        subsumed_ = other.subsumed_;
    }

    SubsumptionHelper& operator=(const SubsumptionHelper& other) {
        if (this == &other) return *this;
        std::scoped_lock lock(mu_, other.mu_);
        subsumed_ = other.subsumed_;
        return *this;
    }

    SubsumptionHelper(SubsumptionHelper&& other) noexcept {
        std::lock_guard<std::mutex> lock(other.mu_);
        subsumed_ = std::move(other.subsumed_);
    }

    SubsumptionHelper& operator=(SubsumptionHelper&& other) noexcept {
        if (this == &other) return *this;
        std::scoped_lock lock(mu_, other.mu_);
        subsumed_ = std::move(other.subsumed_);
        return *this;
    }

    void mark_subsumed(const TupleT& t) {
        std::lock_guard<std::mutex> lock(mu_);
        subsumed_.insert(t);
    }

    [[nodiscard]] bool is_subsumed(const TupleT& t) const {
        std::lock_guard<std::mutex> lock(mu_);
        return subsumed_.find(t) != subsumed_.end();
    }

    void clear() {
        std::lock_guard<std::mutex> lock(mu_);
        subsumed_.clear();
    }

    [[nodiscard]] std::size_t size() const {
        std::lock_guard<std::mutex> lock(mu_);
        return subsumed_.size();
    }

    // Prune marked-subsumed tuples from a std::vector<TupleT>.
    std::size_t prune_vector(std::vector<TupleT>& vec) const {
        std::lock_guard<std::mutex> lock(mu_);
        if (subsumed_.empty()) return 0;
        const std::size_t before = vec.size();
        vec.erase(std::remove_if(vec.begin(), vec.end(),
                          [this](const TupleT& t) { return subsumed_.find(t) != subsumed_.end(); }),
                vec.end());
        return before - vec.size();
    }

    // Prune marked-subsumed tuples from an associative container (set/unordered_set).
    template <typename AssocContainer>
    std::size_t prune_set(AssocContainer& c) const {
        std::lock_guard<std::mutex> lock(mu_);
        std::size_t removed = 0;
        for (const auto& t : subsumed_) {
            removed += c.erase(t);
        }
        return removed;
    }

private:
    mutable std::mutex mu_;
    std::unordered_set<TupleT, TupleHash> subsumed_;
};

// ============================================================================
// Souffle 2.5 I/O Engine (namespace lattix::souffle::io)
// ============================================================================

namespace io {

struct IoParams {
    std::string io = "file"; // "file", "stdin", "stdout"
    std::string filename;    // default: <rel>.facts (input) or <rel>.csv (output)
    std::string delimiter;   // empty => rfc4180 ? "," : "\t"
    bool headers = false;
    bool headers_explicit = false; // true if user explicitly set headers=...
    bool rfc4180 = false;
    std::vector<std::string> attribute_names;
    std::vector<std::string> column_types; // e.g. {"number", "symbol", ...}
    std::string fact_dir = ".";
    std::string output_dir = ".";
    std::string columns; // optional Souffle "0:2:1" column mapping
    bool no_warn = false;
};

[[nodiscard]] inline std::string effective_delimiter(const IoParams& p) {
    if (!p.delimiter.empty()) {
        return p.delimiter;
    }
    return p.rfc4180 ? "," : "\t";
}

[[nodiscard]] inline std::filesystem::path resolve_input_path(
        const std::string& rel_name, const IoParams& p) {
    std::filesystem::path fname = p.filename.empty() ? (rel_name + ".facts") : p.filename;
    if (fname.is_absolute()) {
        return fname;
    }
    return std::filesystem::path(p.fact_dir.empty() ? "." : p.fact_dir) / fname;
}

[[nodiscard]] inline std::filesystem::path resolve_output_path(
        const std::string& rel_name, const IoParams& p) {
    std::filesystem::path fname = p.filename.empty() ? (rel_name + ".csv") : p.filename;
    if (fname.is_absolute()) {
        return fname;
    }
    return std::filesystem::path(p.output_dir.empty() ? "." : p.output_dir) / fname;
}

namespace detail_io {

inline bool read_line_crlf(std::istream& is, std::string& line, bool& was_crlf) {
    if (!std::getline(is, line)) {
        return false;
    }
    was_crlf = !line.empty() && line.back() == '\r';
    if (was_crlf) {
        line.pop_back();
    }
    return true;
}

inline std::string read_next_csv_field(std::istream& is, std::string& line, std::size_t& start,
        bool& was_crlf, const std::string& delim, bool rfc4180, std::size_t& line_no) {
    if (rfc4180) {
        if (start < line.size() && line[start] == '"') {
            std::string elem;
            std::size_t pos = start + 1;
            std::size_t end = line.size();
            bool closed = false;
            while (!closed) {
                if (pos == end) {
                    bool next_crlf = false;
                    if (!read_line_crlf(is, line, next_crlf)) {
                        break;
                    }
                    ++line_no;
                    if (was_crlf) elem.push_back('\r');
                    elem.push_back('\n');
                    was_crlf = next_crlf;
                    pos = 0;
                    end = line.size();
                }
                if (pos == end) {
                    continue;
                }
                char c = line[pos++];
                if (c == '"' && pos < end && line[pos] == '"') {
                    elem.push_back('"');
                    ++pos;
                } else if (c == '"') {
                    closed = true;
                } else {
                    elem.push_back(c);
                }
            }
            if (!closed) {
                throw std::invalid_argument("Unbalanced RFC4180 quote on line " + std::to_string(line_no));
            }
            if (pos != line.size()) {
                if (line.compare(pos, delim.size(), delim) != 0) {
                    throw std::invalid_argument(
                            "Expected delimiter after quoted field on line " + std::to_string(line_no));
                }
            }
            start = pos + delim.size();
            return elem;
        }
        const std::size_t found = line.find(delim, start);
        const std::size_t end = (found == std::string::npos) ? line.size() : found;
        std::string elem = line.substr(start, end - start);
        start = end + delim.size();
        return elem;
    }

    // Non-RFC4180 delimiter scanning (respecting [...] nesting when delimiter contains ',')
    std::size_t end = start;
    if (delim.find(',') != std::string::npos) {
        int depth = 0;
        std::size_t next_delim = line.find(delim, start);
        while (end < std::min(next_delim, line.size()) || depth != 0) {
            if (end >= line.size()) {
                break;
            }
            if (line[end] == '[' || line[end] == '(') {
                ++depth;
            } else if (line[end] == ']' || line[end] == ')') {
                --depth;
            }
            if (depth < 0) {
                break;
            }
            ++end;
            if (end == next_delim && depth != 0) {
                next_delim = line.find(delim, end);
            }
        }
    } else {
        const std::size_t found = line.find(delim, start);
        end = (found == std::string::npos) ? line.size() : found;
    }

    if (start > line.size()) {
        throw std::invalid_argument("Missing column value on line " + std::to_string(line_no));
    }
    std::string elem = line.substr(start, end - start);
    start = end + delim.size();
    return elem;
}

inline std::unordered_map<std::size_t, std::size_t> parse_column_map(
        const std::string& columns_spec, std::size_t arity) {
    std::unordered_map<std::size_t, std::size_t> map;
    if (!columns_spec.empty()) {
        std::istringstream iss(columns_spec);
        std::string tok;
        std::size_t dst = 0;
        while (std::getline(iss, tok, ':')) {
            if (!tok.empty()) {
                map[static_cast<std::size_t>(std::stoul(tok))] = dst++;
            }
        }
    } else {
        for (std::size_t i = 0; i < arity; ++i) {
            map[i] = i;
        }
    }
    return map;
}

} // namespace detail_io

// Generic `.input` reader: invokes `insert_row(const std::vector<RamDomain>& row)` for each parsed tuple.
template <typename InsertFn>
inline void load_tsv_csv(const std::string& rel_name, const IoParams& params, SymbolTable& sym_tab,
        RecordTable& rec_tab, const TypeRegistry& types, InsertFn&& insert_row) {
    std::ifstream file_stream;
    std::istream* in = nullptr;

    if (params.io == "stdin") {
        in = &std::cin;
    } else {
        auto path = resolve_input_path(rel_name, params);
        file_stream.open(path, std::ios::in | std::ios::binary);
        if (!file_stream.is_open()) {
            if (!params.no_warn) {
                std::cerr << "Warning: cannot open fact file " << path.string() << "\n";
            }
            return;
        }
        in = &file_stream;
    }

    const std::string delim = effective_delimiter(params);
    const std::size_t arity = params.column_types.size();
    const auto col_map = detail_io::parse_column_map(params.columns, arity);

    std::string line;
    bool was_crlf = false;
    std::size_t line_no = 0;

    if (params.headers) {
        if (!detail_io::read_line_crlf(*in, line, was_crlf)) {
            return;
        }
        ++line_no;
    }

    std::vector<RamDomain> row(arity, 0);
    while (detail_io::read_line_crlf(*in, line, was_crlf)) {
        ++line_no;
        if (arity == 0) {
            // Nullary relation: non-empty line (e.g., "()") inserts the empty tuple
            if (!line.empty()) {
                insert_row(row);
            }
            continue;
        }
        std::size_t start = 0;
        std::size_t filled = 0;
        for (std::size_t col = 0; filled < arity; ++col) {
            std::string elem =
                    detail_io::read_next_csv_field(*in, line, start, was_crlf, delim, params.rfc4180, line_no);
            auto it = col_map.find(col);
            if (it == col_map.end()) {
                continue;
            }
            const std::size_t dst = it->second;
            row[dst] = rec_tab.parse_value(elem, params.column_types[dst], sym_tab, types);
            ++filled;
        }
        insert_row(row);
    }
}

// Formats a single raw row into a delimited string.
inline std::string format_row(const std::vector<RamDomain>& row, const IoParams& params,
        const SymbolTable& sym_tab, const RecordTable& rec_tab, const TypeRegistry& types) {
    if (row.empty()) {
        return "()";
    }
    const std::string delim = effective_delimiter(params);
    std::ostringstream os;
    for (std::size_t i = 0; i < row.size(); ++i) {
        if (i > 0) {
            os << delim;
        }
        const std::string& ty = (i < params.column_types.size()) ? params.column_types[i] : "number";
        rec_tab.format_value(os, row[i], ty, sym_tab, types, params.rfc4180, true);
    }
    return os.str();
}

// Generic `.output` writer with deterministic sorted lines matching Souffle 2.5.
inline void store_tsv_csv(const std::string& rel_name, const IoParams& params,
        const SymbolTable& sym_tab, const RecordTable& rec_tab, const TypeRegistry& types,
        const std::vector<std::vector<RamDomain>>& rows) {
    const std::string delim = effective_delimiter(params);
    const bool to_stdout = (params.io == "stdout") || (params.output_dir == "-");
    const bool emit_headers = params.headers_explicit ? params.headers : to_stdout;

    std::vector<std::string> lines;
    lines.reserve(rows.size());
    if (params.column_types.empty()) {
        if (!rows.empty()) {
            lines.emplace_back("()");
        }
    } else {
        for (const auto& r : rows) {
            lines.push_back(format_row(r, params, sym_tab, rec_tab, types));
        }
        std::sort(lines.begin(), lines.end());
    }

    auto write_header_line = [&](std::ostream& os) {
        for (std::size_t i = 0; i < params.attribute_names.size(); ++i) {
            if (i > 0) os << delim;
            os << params.attribute_names[i];
        }
    };

    if (to_stdout) {
        std::cout << "---------------\n" << rel_name;
        if (emit_headers) {
            std::cout << '\n';
            write_header_line(std::cout);
        }
        std::cout << "\n===============\n";
        for (const auto& l : lines) {
            std::cout << l << '\n';
        }
        std::cout << "===============\n";
        return;
    }

    auto path = resolve_output_path(rel_name, params);
    if (path.has_parent_path() && !path.parent_path().empty()) {
        std::error_code ec;
        std::filesystem::create_directories(path.parent_path(), ec);
    }
    std::ofstream out(path, std::ios::out | std::ios::binary | std::ios::trunc);
    if (!out.is_open()) {
        throw std::runtime_error("Cannot open output file for writing: " + path.string());
    }
    if (emit_headers) {
        write_header_line(out);
        out << '\n';
    }
    for (const auto& l : lines) {
        out << l << '\n';
    }
}

// Convenience helper for storing any iterable container of typed tuples via a row-projection lambda.
template <typename Iterable, typename RowEncoder>
inline void store_relation(const std::string& rel_name, const IoParams& params,
        const SymbolTable& sym_tab, const RecordTable& rec_tab, const TypeRegistry& types,
        const Iterable& relation, RowEncoder&& encode_row) {
    std::vector<std::vector<RamDomain>> rows;
    for (const auto& elem : relation) {
        rows.push_back(encode_row(elem));
    }
    store_tsv_csv(rel_name, params, sym_tab, rec_tab, types, rows);
}

// `.printsize` writer: exact Souffle format `<name>\t<count>\n`
inline void print_size(const std::string& rel_name, std::size_t count, std::ostream& os = std::cout) {
    os << rel_name << '\t' << count << '\n';
}

} // namespace io

} // namespace lattix::souffle
