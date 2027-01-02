#include "codegen.hpp"
#include "cpp_expr_scan.hpp"
#include "lexer.hpp"

#include <algorithm>
#include <charconv>
#include <limits>
#include <set>
#include <sstream>
#include <unordered_set>

namespace lattix::compiler {

namespace {

std::string escape_cpp_string(std::string_view s) {
    std::string out;
    out.reserve(s.size() + 8);
    for (char c : s) {
        switch (c) {
            case '\\': out += "\\\\"; break;
            case '"': out += "\\\""; break;
            case '\n': out += "\\n"; break;
            case '\r': out += "\\r"; break;
            case '\t': out += "\\t"; break;
            default: out.push_back(c); break;
        }
    }
    return out;
}

std::string indent_str(int level) {
    return std::string(static_cast<std::size_t>(level) * 4, ' ');
}

std::string tuple_type_str(const std::vector<std::string>& types) {
    std::ostringstream os;
    os << "std::tuple<";
    for (std::size_t i = 0; i < types.size(); ++i) {
        if (i > 0) os << ", ";
        os << types[i];
    }
    os << ">";
    return os.str();
}

std::string col_list_str(const std::vector<std::size_t>& cols) {
    std::ostringstream os;
    for (std::size_t i = 0; i < cols.size(); ++i) {
        if (i > 0) os << ", ";
        os << cols[i];
    }
    return os.str();
}

std::string mir_version_cpp_enum(MirRelVersion v) {
    switch (v) {
        case MirRelVersion::Total: return "lattix::byods::RelVersion::Total";
        case MirRelVersion::Delta: return "lattix::byods::RelVersion::Delta";
        case MirRelVersion::TotalDelta: return "lattix::byods::RelVersion::Combined";
        case MirRelVersion::New: return "lattix::byods::RelVersion::Delta";
    }
    return "lattix::byods::RelVersion::Total";
}

std::string normalize_ds_arg(const std::string& raw) {
    static const std::unordered_set<std::string> kKnownTags = {
        "standard_tc", "reflexive", "anti_reflexive",
        "with_reverse", "no_reverse", "with_reverse1", "with_reverse2",
        "with_trie_csr", "direct_dedup", "no_total_vec", "direct_total"
    };
    std::string s = trim_ws(raw);
    if (kKnownTags.contains(s)) {
        return "lattix::byods::" + s;
    }
    if (s.rfind("shards<", 0) == 0 || s.rfind("col_order<", 0) == 0 ||
        s.rfind("index_cols<", 0) == 0 || s.rfind("delta_only_index_cols<", 0) == 0 ||
        s.rfind("filtered_index_cols<", 0) == 0) {
        return "lattix::byods::" + s;
    }
    return s;
}

bool is_filterable_int_type(std::string_view raw) {
    std::string s = trim_ws(std::string(raw));
    static const std::unordered_set<std::string> kTypes = {
        "int", "int8_t", "uint8_t", "int16_t", "uint16_t",
        "int32_t", "uint32_t", "int64_t",
        "std::int8_t", "std::uint8_t", "std::int16_t", "std::uint16_t",
        "std::int32_t", "std::uint32_t", "std::int64_t",
        "unsigned", "unsigned int", "short", "unsigned short", "long"
    };
    return kTypes.contains(s);
}

std::optional<int64_t> try_parse_int64_literal(std::string_view raw) {
    std::string s = trim_ws(std::string(raw));
    while (s.size() >= 2 && s.front() == '(' && s.back() == ')') {
        s = trim_ws(s.substr(1, s.size() - 2));
    }
    if (s.empty()) return std::nullopt;
    // Strip integer literal suffixes (u, U, l, L)
    while (!s.empty() && (s.back() == 'u' || s.back() == 'U' || s.back() == 'l' || s.back() == 'L')) {
        s.pop_back();
    }
    if (s.empty()) return std::nullopt;
    std::size_t start = 0;
    if (s[0] == '-' || s[0] == '+') start = 1;
    if (start >= s.size()) return std::nullopt;
    // Reject hex/octal/binary/float/identifiers; accept decimal only (with leading 0 allowed as 0).
    for (std::size_t i = start; i < s.size(); ++i) {
        if (s[i] < '0' || s[i] > '9') return std::nullopt;
    }
    if (s.size() - start > 1 && s[start] == '0') {
        return std::nullopt; // avoid C++ octal ambiguity
    }
    int64_t val = 0;
    const char* first = s.data() + (s[0] == '+' ? 1 : 0);
    const char* last = s.data() + s.size();
    auto [ptr, ec] = std::from_chars(first, last, val);
    if (ec != std::errc() || ptr != last) return std::nullopt;
    return val;
}

std::string strip_constructor_ns(const std::string& name) {
    std::string s = name;
    auto lt = s.find('<');
    if (lt != std::string::npos) {
        s = s.substr(0, lt);
    }
    auto pos = s.rfind("::");
    if (pos != std::string::npos) {
        return s.substr(pos + 2);
    }
    return s;
}

// Emits the shared header-guarded `lattix::detail::LatticeRel` container used by
// `lattice` declarations. Exposes the exact same RelType/View contract as BYODS providers.
void emit_lattice_rel_runtime(std::ostringstream& os) {
    os << R"CPP(
#ifndef LATTIX_COMPILER_LATTICE_REL_DEFINED
#define LATTIX_COMPILER_LATTICE_REL_DEFINED
namespace lattix::detail {

template <typename Tuple, std::size_t... Is>
constexpr auto subtuple_extract(const Tuple& t, std::index_sequence<Is...>) {
    return std::tuple<std::tuple_element_t<Is, Tuple>...>(std::get<Is>(t)...);
}

template <typename KeyTuple, typename LatVal, std::size_t... Is>
constexpr auto combine_key_lat(const KeyTuple& k, const LatVal& v, std::index_sequence<Is...>) {
    return std::tuple<std::tuple_element_t<Is, KeyTuple>..., LatVal>(std::get<Is>(k)..., v);
}

template <typename Tuple, std::size_t... Cols>
constexpr auto project_cols(const Tuple& t) {
    return std::tuple<std::tuple_element_t<Cols, Tuple>...>(std::get<Cols>(t)...);
}

template <std::size_t Arity, std::size_t... KeyCols>
struct ComplementCols {
    static constexpr bool in_keys(std::size_t c) noexcept {
        return ((c == KeyCols) || ...);
    }
    static constexpr std::size_t count() noexcept {
        std::size_t n = 0;
        for (std::size_t c = 0; c < Arity; ++c) {
            if (!in_keys(c)) ++n;
        }
        return n;
    }
    static constexpr auto make_array() noexcept {
        std::array<std::size_t, count()> arr{};
        std::size_t idx = 0;
        for (std::size_t c = 0; c < Arity; ++c) {
            if (!in_keys(c)) arr[idx++] = c;
        }
        return arr;
    }
    static constexpr auto cols = make_array();

    template <typename Tuple, std::size_t... Is>
    static constexpr auto project_impl(const Tuple& t, std::index_sequence<Is...>) {
        return std::tuple<std::tuple_element_t<cols[Is], Tuple>...>(std::get<cols[Is]>(t)...);
    }

    template <typename Tuple>
    static constexpr auto project_val(const Tuple& t) {
        return project_impl(t, std::make_index_sequence<cols.size()>{});
    }
};

template <std::size_t... Cols>
struct IsLatKeyPrefix {
    template <std::size_t KeyArity>
    static constexpr bool matches() noexcept {
        if constexpr (sizeof...(Cols) != KeyArity) {
            return false;
        } else {
            constexpr std::array<std::size_t, sizeof...(Cols)> arr{Cols...};
            for (std::size_t i = 0; i < KeyArity; ++i) {
                if (arr[i] != i) return false;
            }
            return true;
        }
    }
};

template <typename Tuple, bool Parallel = false, bool InPlaceSerial = false, typename... IdxSpecs>
class LatticeRel {
public:
    static constexpr std::size_t kArity = std::tuple_size_v<Tuple>;
    static constexpr std::size_t kKeyArity = kArity - 1;
    static constexpr std::size_t kNumShards = 64;
    static constexpr unsigned kPartShift = (sizeof(std::size_t) >= 8 ? 57u : 25u) - 6u;
    using value_type = Tuple;
    using LatVal = std::tuple_element_t<kKeyArity, Tuple>;
    using KeyTuple = decltype(subtuple_extract(std::declval<const Tuple&>(), std::make_index_sequence<kKeyArity>{}));

    struct Entry {
        LatVal val;
        uint32_t epoch = 0;
    };

    using CurMapType = lattix::FlatHashMap<KeyTuple, Entry>;
    using NewMapType = lattix::FlatHashMap<KeyTuple, LatVal>;
    using DeltaEntry = std::pair<KeyTuple, LatVal>;

private:
    struct alignas(64) ParShard {
        CurMapType cur;
        std::vector<KeyTuple> dirty_keys;
        std::vector<DeltaEntry> delta_entries;
    };

    struct EmptyField {};

    template <typename Spec>
    struct SecondaryStore;

    template <std::size_t... Cols>
    struct SecondaryStore<lattix::byods::index_cols<Cols...>> {
        static constexpr bool kIncludesLatCol = ((Cols == kKeyArity) || ...);
        using SubKey = std::tuple<std::tuple_element_t<Cols, Tuple>...>;
        using DeltaRef = std::conditional_t<Parallel, std::pair<uint8_t, uint32_t>, uint32_t>;
        lattix::LatticeKeyIndex<SubKey, KeyTuple> cur_idx;
        lattix::ChunkedMultiMap<SubKey, DeltaRef> delta_idx;

        static SubKey extract_subkey(const Tuple& t) {
            return project_cols<Tuple, Cols...>(t);
        }

        void insert_cur(const Tuple& t, const KeyTuple& k) {
            cur_idx.index_insert(extract_subkey(t), k);
        }
        void clear_cur() { cur_idx.clear(); }
        void clear_delta() { delta_idx.clear(); }
    };

    static constexpr bool kAnySecondaryIncludesLatCol =
        (SecondaryStore<IdxSpecs>::kIncludesLatCol || ...);

    template <std::size_t... Cols>
    static constexpr bool has_secondary() noexcept {
        return (std::is_same_v<lattix::byods::index_cols<Cols...>, IdxSpecs> || ...);
    }

    [[nodiscard]] static constexpr std::size_t part_of_hash(std::size_t h) noexcept {
        return (h >> kPartShift) & (kNumShards - 1);
    }

    static Tuple make_full_tuple(const KeyTuple& k, const LatVal& v) {
        return combine_key_lat(k, v, std::make_index_sequence<kKeyArity>{});
    }

    static KeyTuple extract_key(const Tuple& t) {
        return subtuple_extract(t, std::make_index_sequence<kKeyArity>{});
    }

    [[nodiscard]] static bool is_dominated(const LatVal& incoming, const LatVal& existing) noexcept {
        const auto ord = lattix::LatticeTraits<LatVal>::partial_cmp(incoming, existing);
        return ord == std::partial_ordering::less || ord == std::partial_ordering::equivalent;
    }

    // Serial storage (empty when Parallel == true)
    [[no_unique_address]] std::conditional_t<!Parallel, CurMapType, EmptyField> cur_{};
    [[no_unique_address]] std::conditional_t<!Parallel && !InPlaceSerial, NewMapType, EmptyField> new_serial_{};
    [[no_unique_address]] std::conditional_t<!Parallel && InPlaceSerial, std::vector<KeyTuple>, EmptyField> next_dirty_keys_{};
    [[no_unique_address]] std::conditional_t<!Parallel, std::vector<DeltaEntry>, EmptyField> delta_entries_{};

    // Parallel 64-shard storage (empty when Parallel == false)
    [[no_unique_address]] std::conditional_t<Parallel, std::array<ParShard, kNumShards>, EmptyField> shards_{};
    [[no_unique_address]] std::conditional_t<Parallel, lattix::PartitionedDelta<DeltaEntry, kNumShards>, EmptyField> par_new_{};

    uint32_t cur_epoch_ = 1;
    uint32_t delta_epoch_ = 0;
    std::mutex concurrent_mu_;
    std::tuple<SecondaryStore<IdxSpecs>...> secondary_;

    uint32_t next_epoch() noexcept {
        if (cur_epoch_ == UINT32_MAX) {
            if constexpr (Parallel) {
                for (auto& sh : shards_) {
                    for (auto& [k, e] : sh.cur) {
                        (void)k;
                        e.epoch = 0;
                    }
                }
            } else {
                for (auto& [k, e] : cur_) {
                    (void)k;
                    e.epoch = 0;
                }
            }
            cur_epoch_ = 1;
            return cur_epoch_;
        }
        return ++cur_epoch_;
    }

    [[nodiscard]] const Entry* find_entry(const KeyTuple& k) const noexcept {
        if constexpr (Parallel) {
            const std::size_t h = lattix::TupleHash{}(k);
            return shards_[part_of_hash(h)].cur.get_ptr_with_hash(k, h);
        } else {
            return cur_.get_ptr(k);
        }
    }

    void insert_secondary_cur_entry(const KeyTuple& k, const LatVal& v) {
        if constexpr (sizeof...(IdxSpecs) > 0) {
            Tuple full = make_full_tuple(k, v);
            std::apply([&](auto&... stores) {
                (stores.insert_cur(full, k), ...);
            }, secondary_);
        } else {
            (void)k;
            (void)v;
        }
    }

    void clear_secondary_delta() {
        if constexpr (sizeof...(IdxSpecs) > 0) {
            std::apply([](auto&... stores) { (stores.clear_delta(), ...); }, secondary_);
        }
    }

    void rebuild_secondary_delta_serial() {
        if constexpr (!Parallel && sizeof...(IdxSpecs) > 0) {
            const std::size_t n = delta_entries_.size();
            std::apply([&](auto&... stores) {
                (stores.delta_idx.build_bulk(
                     n,
                     [&](std::size_t i) {
                         return stores.extract_subkey(
                             make_full_tuple(delta_entries_[i].first, delta_entries_[i].second));
                     },
                     [&](std::size_t i) -> uint32_t { return static_cast<uint32_t>(i); }),
                 ...);
            }, secondary_);
        }
    }

    void rebuild_secondary_delta_par() {
        if constexpr (Parallel && sizeof...(IdxSpecs) > 0) {
            std::vector<std::pair<uint8_t, uint32_t>> refs;
            std::size_t total_d = 0;
            for (const auto& sh : shards_) total_d += sh.delta_entries.size();
            refs.reserve(total_d);
            for (std::size_t p = 0; p < kNumShards; ++p) {
                const uint32_t sz = static_cast<uint32_t>(shards_[p].delta_entries.size());
                for (uint32_t i = 0; i < sz; ++i) {
                    refs.emplace_back(static_cast<uint8_t>(p), i);
                }
            }
            std::apply([&](auto&... stores) {
                (stores.delta_idx.build_bulk(
                     refs.size(),
                     [&](std::size_t idx) {
                         const auto [p, i] = refs[idx];
                         const auto& de = shards_[p].delta_entries[i];
                         return stores.extract_subkey(make_full_tuple(de.first, de.second));
                     },
                     [&](std::size_t idx) { return refs[idx]; }),
                 ...);
            }, secondary_);
        }
    }

    void rebuild_secondary_cur_par() {
        if constexpr (Parallel && sizeof...(IdxSpecs) > 0) {
            std::apply([&](auto&... stores) {
                (stores.clear_cur(), ...);
                for (const auto& sh : shards_) {
                    for (const auto& [k, e] : sh.cur) {
                        Tuple full = make_full_tuple(k, e.val);
                        (stores.insert_cur(full, k), ...);
                    }
                }
            }, secondary_);
        }
    }

public:
    LatticeRel() {
        if constexpr (Parallel) {
            par_new_.reset_workers(lattix::ThreadPool::global().num_threads());
        }
    }

    bool insert(const Tuple& t) {
        KeyTuple k = extract_key(t);
        const LatVal& incoming = std::get<kKeyArity>(t);
        if constexpr (Parallel) {
            const std::size_t h = lattix::TupleHash{}(k);
            const std::size_t part = part_of_hash(h);
            if (const Entry* ce = shards_[part].cur.get_ptr_with_hash(k, h)) {
                if (is_dominated(incoming, ce->val)) return false;
            }
            par_new_.push_to_part(0, part, DeltaEntry(std::move(k), incoming));
            return true;
        } else if constexpr (InPlaceSerial) {
            const std::size_t h = cur_.hash_key(k);
            auto [it, inserted] = cur_.try_emplace_with_hash(h, k, Entry{incoming, cur_epoch_});
            if (inserted) {
                next_dirty_keys_.push_back(std::move(k));
                insert_secondary_cur_entry(it->first, it->second.val);
                return true;
            }
            if (lattix::LatticeTraits<LatVal>::join_mut(it->second.val, incoming)) {
                if (it->second.epoch != cur_epoch_) {
                    it->second.epoch = cur_epoch_;
                    next_dirty_keys_.push_back(std::move(k));
                }
                if constexpr (kAnySecondaryIncludesLatCol) {
                    insert_secondary_cur_entry(it->first, it->second.val);
                }
                return true;
            }
            return false;
        } else {
            const std::size_t h = cur_.hash_key(k);
            if (const Entry* ce = cur_.get_ptr_with_hash(k, h)) {
                if (is_dominated(incoming, ce->val)) return false;
            }
            auto [it, ins] = new_serial_.try_emplace_with_hash(h, std::move(k), incoming);
            if (ins) return true;
            return lattix::LatticeTraits<LatVal>::join_mut(it->second, incoming);
        }
    }

    bool insert(Tuple&& t) {
        KeyTuple k = extract_key(t);
        LatVal&& incoming = std::move(std::get<kKeyArity>(t));
        if constexpr (Parallel) {
            const std::size_t h = lattix::TupleHash{}(k);
            const std::size_t part = part_of_hash(h);
            if (const Entry* ce = shards_[part].cur.get_ptr_with_hash(k, h)) {
                if (is_dominated(incoming, ce->val)) return false;
            }
            par_new_.push_to_part(0, part, DeltaEntry(std::move(k), std::move(incoming)));
            return true;
        } else if constexpr (InPlaceSerial) {
            const std::size_t h = cur_.hash_key(k);
            auto [it, inserted] = cur_.try_emplace_with_hash(h, k, Entry{std::move(incoming), cur_epoch_});
            if (inserted) {
                next_dirty_keys_.push_back(std::move(k));
                insert_secondary_cur_entry(it->first, it->second.val);
                return true;
            }
            if (lattix::LatticeTraits<LatVal>::join_mut(it->second.val, std::move(incoming))) {
                if (it->second.epoch != cur_epoch_) {
                    it->second.epoch = cur_epoch_;
                    next_dirty_keys_.push_back(std::move(k));
                }
                if constexpr (kAnySecondaryIncludesLatCol) {
                    insert_secondary_cur_entry(it->first, it->second.val);
                }
                return true;
            }
            return false;
        } else {
            const std::size_t h = cur_.hash_key(k);
            if (const Entry* ce = cur_.get_ptr_with_hash(k, h)) {
                if (is_dominated(incoming, ce->val)) return false;
            }
            auto [it, ins] = new_serial_.try_emplace_with_hash(h, std::move(k), std::move(incoming));
            if (ins) return true;
            return lattix::LatticeTraits<LatVal>::join_mut(it->second, std::move(incoming));
        }
    }

    bool push_back(const Tuple& t) { return insert(t); }
    bool push_back(Tuple&& t) { return insert(std::move(t)); }

    template <typename... Args>
    bool emplace(Args&&... args) {
        return insert(Tuple(std::forward<Args>(args)...));
    }

    bool insert_parallel(std::size_t worker_id, const Tuple& t) {
        if constexpr (Parallel) {
            const std::size_t wid = (worker_id == lattix::kSerialWorkerId) ? 0 : worker_id;
            KeyTuple k = extract_key(t);
            const LatVal& incoming = std::get<kKeyArity>(t);
            const std::size_t h = lattix::TupleHash{}(k);
            const std::size_t part = part_of_hash(h);
            if (const Entry* ce = shards_[part].cur.get_ptr_with_hash(k, h)) {
                if (is_dominated(incoming, ce->val)) return false;
            }
            par_new_.push_to_part(wid, part, DeltaEntry(std::move(k), incoming));
            return true;
        } else {
            (void)worker_id;
            return insert(t);
        }
    }

    bool insert_concurrent(const Tuple& t) {
        std::lock_guard<std::mutex> lk(concurrent_mu_);
        return insert(t);
    }

    void update_indices() {
        if constexpr (Parallel) {
            lattix::ThreadPool::global().parallel_for(0, kNumShards, [&](std::size_t p) {
                auto& sh = shards_[p];
                sh.delta_entries.clear();
                par_new_.drain_partition(p, [&](DeltaEntry& kv) {
                    const std::size_t h = sh.cur.hash_key(kv.first);
                    auto [it, ins] = sh.cur.try_emplace_with_hash(
                        h, std::move(kv.first), Entry{std::move(kv.second), 0});
                    if (!ins) {
                        (void)lattix::LatticeTraits<LatVal>::join_mut(it->second.val, std::move(kv.second));
                    }
                });
            }, 1);
            delta_epoch_ = 0;
            rebuild_secondary_cur_par();
            clear_secondary_delta();
        } else if constexpr (InPlaceSerial) {
            delta_entries_.clear();
            next_dirty_keys_.clear();
            delta_epoch_ = 0;
            (void)next_epoch();
            clear_secondary_delta();
        } else {
            delta_entries_.clear();
            for (auto& [k, v] : new_serial_) {
                const std::size_t h = cur_.hash_key(k);
                auto [it, ins] = cur_.try_emplace_with_hash(h, k, Entry{std::move(v), 0});
                if (ins) {
                    insert_secondary_cur_entry(it->first, it->second.val);
                } else if (lattix::LatticeTraits<LatVal>::join_mut(it->second.val, std::move(v))) {
                    if constexpr (kAnySecondaryIncludesLatCol) {
                        insert_secondary_cur_entry(it->first, it->second.val);
                    }
                }
            }
            new_serial_.clear();
            delta_epoch_ = 0;
            clear_secondary_delta();
        }
    }

    void prepare_scc() {
        update_indices();
        const uint32_t d_ep = next_epoch();
        delta_epoch_ = d_ep;
        if constexpr (Parallel) {
            lattix::ThreadPool::global().parallel_for(0, kNumShards, [&](std::size_t p) {
                auto& sh = shards_[p];
                sh.delta_entries.clear();
                sh.delta_entries.reserve(sh.cur.size());
                for (auto& [k, e] : sh.cur) {
                    e.epoch = d_ep;
                    sh.delta_entries.emplace_back(k, e.val);
                }
            }, 1);
            rebuild_secondary_delta_par();
        } else {
            delta_entries_.clear();
            delta_entries_.reserve(cur_.size());
            for (auto& [k, e] : cur_) {
                e.epoch = d_ep;
                delta_entries_.emplace_back(k, e.val);
            }
            if constexpr (InPlaceSerial) {
                (void)next_epoch();
            }
            rebuild_secondary_delta_serial();
        }
    }

    bool merge_delta() {
        if constexpr (Parallel) {
            const std::size_t pending_cnt = par_new_.total_size();
            if (pending_cnt == 0) {
                for (auto& sh : shards_) sh.delta_entries.clear();
                delta_epoch_ = 0;
                clear_secondary_delta();
                return false;
            }
            const uint32_t ep = next_epoch();
            delta_epoch_ = ep;
            std::atomic<bool> any_changed{false};
            auto merge_shard = [&](std::size_t p) {
                auto& sh = shards_[p];
                sh.delta_entries.clear();
                sh.dirty_keys.clear();
                par_new_.drain_partition(p, [&](DeltaEntry& kv) {
                    const std::size_t h = sh.cur.hash_key(kv.first);
                    auto [it, ins] = sh.cur.try_emplace_with_hash(
                        h, kv.first, Entry{std::move(kv.second), ep});
                    if (ins) {
                        sh.dirty_keys.push_back(it->first);
                    } else if (lattix::LatticeTraits<LatVal>::join_mut(it->second.val, std::move(kv.second))) {
                        if (it->second.epoch != ep) {
                            it->second.epoch = ep;
                            sh.dirty_keys.push_back(it->first);
                        }
                    }
                });
                if (!sh.dirty_keys.empty()) {
                    sh.delta_entries.reserve(sh.dirty_keys.size());
                    for (const auto& k : sh.dirty_keys) {
                        const Entry* e = sh.cur.get_ptr(k);
                        sh.delta_entries.emplace_back(k, e->val);
                    }
                    sh.dirty_keys.clear();
                    any_changed.store(true, std::memory_order_relaxed);
                }
            };
            if (pending_cnt < 512) {
                for (std::size_t p = 0; p < kNumShards; ++p) merge_shard(p);
            } else {
                lattix::ThreadPool::global().parallel_for(0, kNumShards, merge_shard, 1);
            }
            const bool changed = any_changed.load(std::memory_order_acquire);
            if constexpr (sizeof...(IdxSpecs) > 0) {
                if (changed) {
                    rebuild_secondary_cur_par();
                    rebuild_secondary_delta_par();
                } else {
                    clear_secondary_delta();
                }
            }
            if (!changed) delta_epoch_ = 0;
            return changed;
        } else if constexpr (InPlaceSerial) {
            delta_entries_.clear();
            if (next_dirty_keys_.empty()) {
                delta_epoch_ = 0;
                clear_secondary_delta();
                return false;
            }
            delta_epoch_ = cur_epoch_;
            delta_entries_.reserve(next_dirty_keys_.size());
            for (const auto& k : next_dirty_keys_) {
                const Entry* e = cur_.get_ptr(k);
                delta_entries_.emplace_back(k, e->val);
            }
            next_dirty_keys_.clear();
            (void)next_epoch();
            rebuild_secondary_delta_serial();
            return !delta_entries_.empty();
        } else {
            delta_entries_.clear();
            if (new_serial_.empty()) {
                delta_epoch_ = 0;
                clear_secondary_delta();
                return false;
            }
            const uint32_t ep = next_epoch();
            delta_epoch_ = ep;
            delta_entries_.reserve(new_serial_.size());
            for (auto& [k, v] : new_serial_) {
                const std::size_t h = cur_.hash_key(k);
                auto [it, ins] = cur_.try_emplace_with_hash(h, k, Entry{std::move(v), ep});
                if (ins) {
                    delta_entries_.emplace_back(it->first, it->second.val);
                    insert_secondary_cur_entry(it->first, it->second.val);
                } else if (lattix::LatticeTraits<LatVal>::join_mut(it->second.val, std::move(v))) {
                    it->second.epoch = ep;
                    delta_entries_.emplace_back(it->first, it->second.val);
                    if constexpr (kAnySecondaryIncludesLatCol) {
                        insert_secondary_cur_entry(it->first, it->second.val);
                    }
                }
            }
            new_serial_.clear();
            if (delta_entries_.empty()) {
                delta_epoch_ = 0;
                clear_secondary_delta();
                return false;
            }
            rebuild_secondary_delta_serial();
            return true;
        }
    }

    [[nodiscard]] std::size_t size() const noexcept {
        if constexpr (Parallel) {
            std::size_t n = 0;
            for (const auto& sh : shards_) n += sh.cur.size();
            return n;
        } else {
            return cur_.size();
        }
    }
    [[nodiscard]] std::size_t len() const noexcept { return size(); }
    [[nodiscard]] bool empty() const noexcept { return size() == 0; }

    [[nodiscard]] bool delta_empty() const noexcept {
        if constexpr (Parallel) {
            for (const auto& sh : shards_) {
                if (!sh.delta_entries.empty()) return false;
            }
            return true;
        } else {
            return delta_entries_.empty();
        }
    }

    void clear() noexcept {
        if constexpr (Parallel) {
            par_new_.clear();
            for (auto& sh : shards_) {
                sh.cur.clear();
                sh.dirty_keys.clear();
                sh.delta_entries.clear();
            }
        } else {
            cur_.clear();
            delta_entries_.clear();
            if constexpr (InPlaceSerial) {
                next_dirty_keys_.clear();
            } else {
                new_serial_.clear();
            }
        }
        cur_epoch_ = 1;
        delta_epoch_ = 0;
        if constexpr (sizeof...(IdxSpecs) > 0) {
            std::apply([](auto&... stores) {
                (stores.clear_cur(), ...);
                (stores.clear_delta(), ...);
            }, secondary_);
        }
    }

    [[nodiscard]] bool contains(const Tuple& t) const noexcept {
        KeyTuple k = extract_key(t);
        const Entry* e = find_entry(k);
        return e && (e->val == std::get<kKeyArity>(t));
    }

    [[nodiscard]] std::vector<Tuple> to_vec() const {
        std::vector<Tuple> out;
        out.reserve(size());
        if constexpr (Parallel) {
            for (const auto& sh : shards_) {
                for (const auto& [k, e] : sh.cur) {
                    out.push_back(make_full_tuple(k, e.val));
                }
            }
        } else {
            for (const auto& [k, e] : cur_) {
                out.push_back(make_full_tuple(k, e.val));
            }
        }
        return out;
    }

    template <lattix::byods::RelVersion Ver, std::size_t... Cols>
    class View {
    public:
        using tuple_type = Tuple;
        using KeySubTuple = std::tuple<std::tuple_element_t<Cols, Tuple>...>;
        using Comp = ComplementCols<kArity, Cols...>;

        explicit View(const LatticeRel* rel) noexcept : rel_(rel) {}

        [[nodiscard]] bool empty() const noexcept {
            if constexpr (Ver == lattix::byods::RelVersion::Delta) return rel_->delta_empty();
            else return rel_->empty();
        }

        [[nodiscard]] std::size_t len_estimate() const noexcept {
            if constexpr (Ver == lattix::byods::RelVersion::Delta) {
                if constexpr (Parallel) {
                    std::size_t n = 0;
                    for (const auto& sh : rel_->shards_) n += sh.delta_entries.size();
                    return n;
                } else {
                    return rel_->delta_entries_.size();
                }
            } else {
                return rel_->size();
            }
        }

        template <typename Fn>
        void for_each_tuple(Fn&& fn) const {
            if constexpr (Ver == lattix::byods::RelVersion::Delta) {
                if constexpr (Parallel) {
                    for (const auto& sh : rel_->shards_) {
                        for (const auto& [k, v] : sh.delta_entries) {
                            fn(make_full_tuple(k, v));
                        }
                    }
                } else {
                    for (const auto& [k, v] : rel_->delta_entries_) {
                        fn(make_full_tuple(k, v));
                    }
                }
            } else {
                if constexpr (Parallel) {
                    for (const auto& sh : rel_->shards_) {
                        for (const auto& [k, e] : sh.cur) {
                            fn(make_full_tuple(k, e.val));
                        }
                    }
                } else {
                    for (const auto& [k, e] : rel_->cur_) {
                        fn(make_full_tuple(k, e.val));
                    }
                }
            }
        }

        template <typename Fn>
        void parallel_for_each_tuple(Fn&& fn) const {
            if constexpr (Ver == lattix::byods::RelVersion::Delta) {
                if constexpr (Parallel) {
                    std::size_t total_d = 0;
                    for (const auto& sh : rel_->shards_) total_d += sh.delta_entries.size();
                    if (total_d == 0) return;
                    if (total_d < 128) {
                        for (const auto& sh : rel_->shards_) {
                            for (const auto& [k, v] : sh.delta_entries) {
                                fn(static_cast<std::size_t>(0), make_full_tuple(k, v));
                            }
                        }
                        return;
                    }
                    lattix::ThreadPool::global().parallel_for(
                        0, kNumShards,
                        [&](std::size_t wid, std::size_t p) {
                            for (const auto& [k, v] : rel_->shards_[p].delta_entries) {
                                fn(wid, make_full_tuple(k, v));
                            }
                        },
                        1);
                } else {
                    const auto& d = rel_->delta_entries_;
                    if (d.size() < 128) {
                        for (const auto& de : d) {
                            fn(static_cast<std::size_t>(0), make_full_tuple(de.first, de.second));
                        }
                        return;
                    }
                    lattix::ThreadPool::global().parallel_for(
                        0, d.size(),
                        [&](std::size_t wid, std::size_t idx) {
                            fn(wid, make_full_tuple(d[idx].first, d[idx].second));
                        },
                        64);
                }
            } else {
                if constexpr (Parallel) {
                    lattix::ThreadPool::global().parallel_for(
                        0, kNumShards,
                        [&](std::size_t wid, std::size_t p) {
                            for (const auto& [k, e] : rel_->shards_[p].cur) {
                                fn(wid, make_full_tuple(k, e.val));
                            }
                        },
                        1);
                } else {
                    std::vector<Tuple> vec = rel_->to_vec();
                    lattix::ThreadPool::global().parallel_for(
                        0, vec.size(),
                        [&](std::size_t wid, std::size_t idx) { fn(wid, vec[idx]); },
                        64);
                }
            }
        }

        template <typename Fn>
        void for_each_all(Fn&& fn) const {
            for_each_tuple([&](const Tuple& full) {
                fn(project_cols<Tuple, Cols...>(full), Comp::project_val(full));
            });
        }

        template <typename Fn>
        void for_each(const KeySubTuple& key, Fn&& fn) const {
            if constexpr (sizeof...(Cols) == 0) {
                (void)key;
                for_each_tuple([&](const Tuple& full) { fn(full); });
            } else if constexpr (IsLatKeyPrefix<Cols...>::template matches<kKeyArity>()) {
                const Entry* e = rel_->find_entry(key);
                if (!e) return;
                if constexpr (Ver == lattix::byods::RelVersion::Delta) {
                    if (e->epoch == rel_->delta_epoch_) {
                        fn(std::tuple<LatVal>(e->val));
                    }
                } else {
                    fn(std::tuple<LatVal>(e->val));
                }
            } else if constexpr (has_secondary<Cols...>()) {
                using StoreT = SecondaryStore<lattix::byods::index_cols<Cols...>>;
                const auto& store = std::get<StoreT>(rel_->secondary_);
                if constexpr (Ver == lattix::byods::RelVersion::Delta) {
                    store.delta_idx.for_each(key, [&](const auto& ref) {
                        if constexpr (Parallel) {
                            const auto& de = rel_->shards_[ref.first].delta_entries[ref.second];
                            fn(Comp::project_val(make_full_tuple(de.first, de.second)));
                        } else {
                            const auto& de = rel_->delta_entries_[ref];
                            fn(Comp::project_val(make_full_tuple(de.first, de.second)));
                        }
                    });
                } else {
                    for (const auto& lk : store.cur_idx.index_get(key)) {
                        if (const Entry* e = rel_->find_entry(lk)) {
                            Tuple full = make_full_tuple(lk, e->val);
                            if constexpr (StoreT::kIncludesLatCol) {
                                if (!(project_cols<Tuple, Cols...>(full) == key)) continue;
                            }
                            fn(Comp::project_val(full));
                        }
                    }
                }
            } else {
                for_each_tuple([&](const Tuple& full) {
                    if (project_cols<Tuple, Cols...>(full) == key) {
                        fn(Comp::project_val(full));
                    }
                });
            }
        }

        [[nodiscard]] bool contains(const KeySubTuple& key) const {
            bool found = false;
            for_each(key, [&](const auto&) { found = true; });
            return found;
        }

    private:
        const LatticeRel* rel_;
    };

    template <lattix::byods::RelVersion Ver, std::size_t... Cols>
    [[nodiscard]] View<Ver, Cols...> view() const noexcept {
        return View<Ver, Cols...>(this);
    }
};

} // namespace lattix::detail
#endif // LATTIX_COMPILER_LATTICE_REL_DEFINED
)CPP";
}

class CodeGenerator {
public:
    explicit CodeGenerator(const MirProgram& mir) : mir_(mir) {
        analyze_relation_access_patterns();
    }

    std::string generate() {
        std::ostringstream os;
        os << "#pragma once\n";
        os << "// Generated by lattixc (Lattix AOT C++20 Compiler)\n";
        os << "#include \"lattix/lattix.hpp\"\n";
        os << "#include <algorithm>\n";
        os << "#include <array>\n";
        os << "#include <atomic>\n";
        os << "#include <chrono>\n";
        os << "#include <cstddef>\n";
        os << "#include <cstdint>\n";
        os << "#include <functional>\n";
        os << "#include <mutex>\n";
        os << "#include <optional>\n";
        os << "#include <sstream>\n";
        os << "#include <string>\n";
        os << "#include <tuple>\n";
        os << "#include <type_traits>\n";
        os << "#include <utility>\n";
        os << "#include <vector>\n\n";

        // Emit top verbatim blocks before namespace/struct
        for (const auto& vb : mir_.top_verbatim) {
            emit_line_directive(os, vb.span);
            os << vb.code << "\n";
        }

        // Emit shared LatticeRel helper if any lattice is declared
        bool has_lattice = false;
        for (const auto& name : mir_.relation_order) {
            if (mir_.relations.at(name).is_lattice) {
                has_lattice = true;
                break;
            }
        }
        if (has_lattice) {
            emit_lattice_rel_runtime(os);
            os << "\n";
        }

        // Optional wrapper namespace (--namespace)
        if (!mir_.config.target_namespace.empty()) {
            os << "namespace " << mir_.config.target_namespace << " {\n\n";
        }

        emit_struct(os);

        if (!mir_.config.target_namespace.empty()) {
            os << "\n} // namespace " << mir_.config.target_namespace << "\n";
        }

        // Emit bottom verbatim blocks (e.g. main() for lattixc --run)
        for (const auto& vb : mir_.bottom_verbatim) {
            os << "\n";
            emit_line_directive(os, vb.span);
            os << vb.code << "\n";
        }

        return os.str();
    }

private:
    const MirProgram& mir_;
    int tmp_counter_ = 0;
    std::unordered_set<std::string> wcoj_rels_;
    std::unordered_set<std::string> loop_full_lookup_rels_;
    std::unordered_set<std::string> loop_total_full_scan_rels_;
    std::unordered_set<std::string> ever_looping_dynamic_rels_;
    std::unordered_set<std::string> non_inplace_lattices_;

    struct TotalIndexUsage {
        bool seen_total_read = false;
        std::vector<bool> all_const;
        std::vector<std::set<int64_t>> const_vals;
    };
    using RelIndexKey = std::pair<std::string, std::vector<std::size_t>>;
    std::map<RelIndexKey, TotalIndexUsage> total_index_usage_;

    void record_total_index_read(
        const std::string& rel,
        const std::vector<std::size_t>& key_cols,
        const std::vector<std::string>& args) {
        std::vector<std::size_t> sorted = key_cols;
        std::sort(sorted.begin(), sorted.end());
        auto& u = total_index_usage_[RelIndexKey{rel, sorted}];
        if (!u.seen_total_read) {
            u.seen_total_read = true;
            u.all_const.assign(sorted.size(), true);
            u.const_vals.resize(sorted.size());
        }
        for (std::size_t kp = 0; kp < sorted.size(); ++kp) {
            if (!u.all_const[kp]) continue;
            const std::size_t col = sorted[kp];
            if (col >= args.size()) {
                u.all_const[kp] = false;
                continue;
            }
            if (auto v = try_parse_int64_literal(args[col])) {
                u.const_vals[kp].insert(*v);
            } else {
                u.all_const[kp] = false;
            }
        }
    }

    void analyze_relation_access_patterns() {
        for (const auto& scc : mir_.sccs) {
            if (scc.is_looping) {
                for (const auto& [rname, _] : scc.dynamic_relations) {
                    ever_looping_dynamic_rels_.insert(rname);
                }
            }
            for (const auto& rule : scc.rules) {
                if (rule.wcoj_plan.has_value()) {
                    for (const auto& atom : rule.wcoj_plan->atoms) {
                        wcoj_rels_.insert(atom.rel);
                    }
                }
                for (const auto& bi : rule.body) {
                    if (const auto* bc = std::get_if<MirBodyClause>(&bi)) {
                        const auto& rinfo = mir_.relations.at(bc->rel);
                        if (bc->version != MirRelVersion::Delta &&
                            !bc->index.key_cols.empty() &&
                            bc->index.key_cols.size() < rinfo.arity()) {
                            record_total_index_read(bc->rel, bc->index.key_cols, bc->args);
                        }
                        if (bc->index.key_cols.empty() && bc->version != MirRelVersion::Delta) {
                            loop_total_full_scan_rels_.insert(bc->rel);
                        }
                        if (!scc.is_looping) continue;
                        if (!scc.dynamic_relations.contains(bc->rel)) continue;
                        if (bc->index.key_cols.size() == rinfo.arity()) {
                            loop_full_lookup_rels_.insert(bc->rel);
                        }
                        if (rinfo.is_lattice) {
                            if (bc->version != MirRelVersion::Delta) {
                                non_inplace_lattices_.insert(bc->rel);
                            } else if (bc->index.key_cols.size() + 1 == rinfo.arity()) {
                                bool is_lat_key = true;
                                for (std::size_t c = 0; c < bc->index.key_cols.size(); ++c) {
                                    if (bc->index.key_cols[c] != c) {
                                        is_lat_key = false;
                                        break;
                                    }
                                }
                                if (is_lat_key) {
                                    non_inplace_lattices_.insert(bc->rel);
                                }
                            }
                        }
                    } else if (const auto* agg = std::get_if<HirAggClause>(&bi)) {
                        const auto& rinfo = mir_.relations.at(agg->rel);
                        if (!agg->index.key_cols.empty() &&
                            agg->index.key_cols.size() < rinfo.arity()) {
                            record_total_index_read(agg->rel, agg->index.key_cols, agg->rel_args);
                        }
                    }
                }
            }
        }
    }

    std::string fresh(const std::string& prefix) {
        return prefix + std::to_string(tmp_counter_++);
    }

    void emit_line_directive(std::ostringstream& os, const SourceSpan& span) const {
        if (!mir_.config.emit_line_directives || span.file.empty() || span.file == "<input>") {
            return;
        }
        os << "#line " << span.line << " \"" << escape_cpp_string(span.file) << "\"\n";
    }

    std::string relation_cpp_type(const RelationInfo& rinfo) const {
        const std::string tup = tuple_type_str(rinfo.field_types);
        const std::string par = mir_.config.parallel ? "true" : "false";

        if (rinfo.is_lattice) {
            const bool inplace_serial =
                !mir_.config.parallel && !non_inplace_lattices_.contains(rinfo.name);
            std::ostringstream os;
            os << "lattix::detail::LatticeRel<" << tup << ", " << par << ", "
               << (inplace_serial ? "true" : "false");
            auto it = mir_.relation_indices.find(rinfo.name);
            if (it != mir_.relation_indices.end()) {
                for (const auto& idx : it->second) {
                    if (idx.key_cols.empty()) continue;
                    if (idx.key_cols.size() == rinfo.arity()) continue;
                    // Check if exact lattice key prefix 0..arity-2 (handled natively by LatticeRel)
                    bool is_lat_key = (idx.key_cols.size() + 1 == rinfo.arity());
                    if (is_lat_key) {
                        for (std::size_t c = 0; c < idx.key_cols.size(); ++c) {
                            if (idx.key_cols[c] != c) { is_lat_key = false; break; }
                        }
                    }
                    if (is_lat_key) continue;
                    os << ", lattix::byods::index_cols<" << col_list_str(idx.key_cols) << ">";
                }
            }
            os << ">";
            return os.str();
        }

        const DsSpec& ds = rinfo.ds.value();
        std::ostringstream os;
        os << "typename " << ds.provider << "<" << tup << ", " << par;

        if (ds.provider == "lattix::byods::btree_rel") {
            auto cit = mir_.covering_plans.find(rinfo.name);
            if (cit != mir_.covering_plans.end()) {
                for (const auto& perm : cit->second.physical_orders) {
                    os << ", lattix::byods::col_order<" << col_list_str(perm) << ">";
                }
            }
            if (wcoj_rels_.contains(rinfo.name)) {
                os << ", lattix::byods::with_trie_csr";
            }
            for (const auto& arg : ds.args) {
                os << ", " << normalize_ds_arg(arg);
            }
        } else if (ds.provider == "lattix::byods::default_ds") {
            std::vector<std::vector<std::size_t>> partial_indices;
            auto it = mir_.relation_indices.find(rinfo.name);
            if (it != mir_.relation_indices.end()) {
                for (const auto& idx : it->second) {
                    if (idx.key_cols.empty() || idx.key_cols.size() == rinfo.arity()) {
                        continue;
                    }
                    partial_indices.push_back(idx.key_cols);
                }
            }
            const bool is_one_shot_direct =
                !ever_looping_dynamic_rels_.contains(rinfo.name) &&
                partial_indices.empty() &&
                !loop_total_full_scan_rels_.contains(rinfo.name);
            if (is_one_shot_direct) {
                os << ", lattix::byods::direct_total";
            } else {
                if (!loop_full_lookup_rels_.contains(rinfo.name)) {
                    os << ", lattix::byods::direct_dedup";
                }
                if (!loop_total_full_scan_rels_.contains(rinfo.name)) {
                    os << ", lattix::byods::no_total_vec";
                }
            }
            for (const auto& kcols : partial_indices) {
                std::vector<std::size_t> sorted = kcols;
                std::sort(sorted.begin(), sorted.end());
                auto uit = total_index_usage_.find(RelIndexKey{rinfo.name, sorted});
                if (uit == total_index_usage_.end() || !uit->second.seen_total_read) {
                    os << ", lattix::byods::delta_only_index_cols<" << col_list_str(kcols) << ">";
                } else {
                    const auto& u = uit->second;
                    std::optional<std::size_t> filter_kp;
                    for (std::size_t kp = 0; kp < kcols.size(); ++kp) {
                        // Find position of kcols[kp] in sorted (they are identical since kcols is ascending)
                        if (kp < u.all_const.size() && u.all_const[kp] &&
                            !u.const_vals[kp].empty() && u.const_vals[kp].size() <= 8 &&
                            is_filterable_int_type(rinfo.field_types[kcols[kp]])) {
                            filter_kp = kp;
                            break;
                        }
                    }
                    if (filter_kp.has_value()) {
                        os << ", lattix::byods::filtered_index_cols<lattix::byods::index_cols<"
                           << col_list_str(kcols) << ">, " << *filter_kp;
                        for (int64_t v : u.const_vals[*filter_kp]) {
                            os << ", " << v << "LL";
                        }
                        os << ">";
                    } else {
                        os << ", lattix::byods::index_cols<" << col_list_str(kcols) << ">";
                    }
                }
            }
            for (const auto& arg : ds.args) {
                os << ", " << normalize_ds_arg(arg);
            }
        } else {
            for (const auto& arg : ds.args) {
                os << ", " << normalize_ds_arg(arg);
            }
        }

        os << ">::RelType";
        return os.str();
    }

    void emit_struct(std::ostringstream& os) {
        const auto& sd = mir_.struct_decl;
        if (!sd.template_params.empty()) {
            os << "template <";
            for (std::size_t i = 0; i < sd.template_params.size(); ++i) {
                if (i > 0) os << ", ";
                os << sd.template_params[i];
            }
            os << ">\n";
            if (!sd.requires_clause.empty()) {
                os << "requires " << sd.requires_clause << "\n";
            }
        }
        os << "struct " << sd.name << " {\n";

        // Public relation & lattice fields
        for (const auto& rname : mir_.relation_order) {
            const auto& rinfo = mir_.relations.at(rname);
            os << "    " << relation_cpp_type(rinfo) << " " << rinfo.name << ";\n";
        }
        os << "\n";
        os << "    lattix::RuntimeStats stats_;\n\n";

        // Constructor: apply `= init_expr` initializers if any
        os << "    " << sd.name << "() {\n";
        for (const auto& rname : mir_.relation_order) {
            const auto& rinfo = mir_.relations.at(rname);
            if (rinfo.init_expr.has_value()) {
                os << "        for (auto&& __init_elem : (" << *rinfo.init_expr << ")) {\n";
                os << "            this->" << rinfo.name << ".insert(__init_elem);\n";
                os << "        }\n";
            }
        }
        os << "    }\n\n";

        // update_indices()
        os << "    void update_indices() {\n";
        for (const auto& rname : mir_.relation_order) {
            os << "        this->" << rname << ".update_indices();\n";
        }
        os << "    }\n\n";

        // run()
        os << "    void run() {\n";
        os << "        (void)run_impl(lattix::Deadline::none());\n";
        os << "    }\n\n";

        // run_timeout(duration)
        os << "    template <typename Rep, typename Period>\n";
        os << "    bool run_timeout(std::chrono::duration<Rep, Period> timeout) {\n";
        os << "        return run_impl(lattix::Deadline::after(timeout));\n";
        os << "    }\n\n";

        // scc_times_summary()
        os << "    [[nodiscard]] std::string scc_times_summary() const {\n";
        os << "        return stats_.scc_times_summary();\n";
        os << "    }\n\n";

        // relation_sizes_summary()
        os << "    [[nodiscard]] std::string relation_sizes_summary() const {\n";
        os << "        return lattix::format_relation_sizes_summary({\n";
        for (const auto& rname : mir_.relation_order) {
            if (rname.rfind("__adorned_", 0) == 0) continue;
            os << "            lattix::RelationSizeEntry{\"" << rname << "\", this->" << rname << ".size()},\n";
        }
        os << "        });\n";
        os << "    }\n\n";

        // summary()
        os << "    [[nodiscard]] static const char* summary() noexcept {\n";
        os << "        return \"" << escape_cpp_string(emit_mir_text(mir_)) << "\";\n";
        os << "    }\n\n";

        // Private run_impl(Deadline)
        os << "private:\n";
        os << "    bool run_impl(const lattix::Deadline& __deadline) {\n";
        os << "        stats_.reset();\n";
        os << "        this->update_indices();\n";
        os << "        if (__deadline.expired()) return false;\n";

        for (const auto& scc : mir_.sccs) {
            emit_scc(os, scc);
        }

        os << "        return true;\n";
        os << "    }\n";
        os << "};\n";
    }

    void emit_scc(std::ostringstream& os, const MirScc& scc) {
        std::ostringstream label_os;
        bool first = true;
        for (const auto& [rname, _] : scc.dynamic_relations) {
            if (!first) label_os << ",";
            first = false;
            label_os << rname;
        }
        os << "        // --- SCC " << scc.id << " (" << label_os.str()
           << ", looping=" << (scc.is_looping ? "true" : "false") << ") ---\n";
        os << "        {\n";
        os << "            auto& __scc_timer = stats_.ensure_scc(" << scc.id << ", \""
           << escape_cpp_string(label_os.str()) << "\");\n";
        os << "            lattix::ScopedSccTimer __scc_scope(__scc_timer);\n";

        if (scc.is_looping) {
            for (const auto& [rname, _] : scc.dynamic_relations) {
                os << "            this->" << rname << ".prepare_scc();\n";
            }
            os << "            while (true) {\n";
            os << "                if (__deadline.expired()) return false;\n";
            os << "                ++__scc_timer.iterations;\n";
            emit_scc_rules(os, scc, /*indent=*/4);
            os << "                bool __changed = false;\n";
            for (const auto& [rname, _] : scc.dynamic_relations) {
                os << "                if (this->" << rname << ".merge_delta()) __changed = true;\n";
            }
            os << "                if (!__changed) break;\n";
            os << "            }\n";
        } else {
            os << "            if (__deadline.expired()) return false;\n";
            os << "            ++__scc_timer.iterations;\n";
            emit_scc_rules(os, scc, /*indent=*/3);
            for (const auto& [rname, _] : scc.dynamic_relations) {
                os << "            this->" << rname << ".update_indices();\n";
            }
        }
        os << "        }\n";
    }

    void emit_scc_rules(std::ostringstream& os, const MirScc& scc, int indent) {
        const std::string ind = indent_str(indent);

        // Count independent execution units (unfused rules + fusion groups).
        std::size_t num_units = scc.fusion_groups.size();
        for (const auto& r : scc.rules) {
            if (!r.is_fused_member) ++num_units;
        }

        const bool use_inter_rule_par =
            mir_.config.parallel && mir_.config.inter_rule_parallelism && num_units >= 2;

        if (use_inter_rule_par) {
            os << ind << "std::vector<std::function<void(std::size_t)>> __rule_tasks;\n";
            os << ind << "__rule_tasks.reserve(" << num_units << ");\n";
        }

        // 1. Emit fused prefix groups
        for (std::size_t g = 0; g < scc.fusion_groups.size(); ++g) {
            const auto& grp = scc.fusion_groups[g];
            if (use_inter_rule_par) {
                os << ind << "__rule_tasks.emplace_back([&](std::size_t __wid) {\n";
                emit_fusion_group(os, scc, grp, indent + 1, /*parallel_outer=*/false, /*has_wid=*/true);
                os << ind << "});\n";
            } else {
                emit_fusion_group(os, scc, grp, indent, /*parallel_outer=*/mir_.config.parallel, /*has_wid=*/false);
            }
        }

        // 2. Emit standalone (unfused) rules
        for (std::size_t r_idx = 0; r_idx < scc.rules.size(); ++r_idx) {
            const auto& rule = scc.rules[r_idx];
            if (rule.is_fused_member) continue;

            if (use_inter_rule_par) {
                os << ind << "__rule_tasks.emplace_back([&](std::size_t __wid) {\n";
                emit_single_rule_body(os, rule, r_idx, indent + 1, /*parallel_outer=*/false, /*has_wid=*/true);
                os << ind << "});\n";
            } else {
                os << ind << "{\n";
                if (mir_.config.measure_rule_times) {
                    os << ind << "    auto& __rt = __scc_timer.ensure_rule(" << r_idx << ", \""
                       << escape_cpp_string(mir_rule_summary(rule)) << "\");\n";
                    os << ind << "    lattix::ScopedRuleTimer __rscope(__rt);\n";
                }
                emit_single_rule_body(os, rule, r_idx, indent + 1, /*parallel_outer=*/mir_.config.parallel, /*has_wid=*/false);
                os << ind << "}\n";
            }
        }

        if (use_inter_rule_par) {
            os << ind << "lattix::ThreadPool::global().parallel_for(0, __rule_tasks.size(), [&](std::size_t __wid, std::size_t __ti) {\n";
            os << ind << "    __rule_tasks[__ti](__wid);\n";
            os << ind << "}, 1);\n";
        }
    }

    struct HoistedViewKey {
        std::string rel;
        MirRelVersion version;
        std::vector<std::size_t> key_cols;

        bool operator<(const HoistedViewKey& o) const {
            if (rel != o.rel) return rel < o.rel;
            if (version != o.version) return version < o.version;
            return key_cols < o.key_cols;
        }
    };
    using HoistedViewMap = std::map<HoistedViewKey, std::string>;

    struct ExistentialInfo {
        std::size_t suffix_start = 0;
        std::string head_nonempty_var;
    };

    HoistedViewMap emit_hoisted_clause_views(
        std::ostringstream& os,
        const std::vector<const MirBodyClause*>& clauses,
        const std::vector<const HirAggClause*>& neg_clauses,
        int indent) {
        HoistedViewMap hoisted;
        const std::string ind = indent_str(indent);
        for (const MirBodyClause* bc : clauses) {
            HoistedViewKey key{bc->rel, bc->version, bc->index.key_cols};
            if (hoisted.contains(key)) continue;
            const std::string vvar = fresh("__hview_");
            const std::string cols_str = col_list_str(bc->index.key_cols);
            os << ind << "const auto " << vvar << " = this->" << bc->rel
               << ".template view<" << mir_version_cpp_enum(bc->version)
               << (cols_str.empty() ? "" : ", " + cols_str) << ">();\n";
            hoisted.emplace(std::move(key), vvar);
        }
        for (const HirAggClause* agg : neg_clauses) {
            if (!agg->is_negation) continue;
            HoistedViewKey key{agg->rel, MirRelVersion::Total, agg->index.key_cols};
            if (hoisted.contains(key)) continue;
            const std::string vvar = fresh("__hview_");
            const std::string cols_str = col_list_str(agg->index.key_cols);
            os << ind << "const auto " << vvar << " = this->" << agg->rel
               << ".template view<lattix::byods::RelVersion::Total"
               << (cols_str.empty() ? "" : ", " + cols_str) << ">();\n";
            hoisted.emplace(std::move(key), vvar);
        }
        return hoisted;
    }

    static std::vector<std::pair<std::string, MirRelVersion>> collect_unique_clause_empties(
        const MirRule& rule,
        std::size_t start_idx) {
        std::vector<std::pair<std::string, MirRelVersion>> out;
        std::set<std::pair<std::string, MirRelVersion>> seen;
        for (std::size_t i = start_idx; i < rule.body.size(); ++i) {
            if (const auto* bc = std::get_if<MirBodyClause>(&rule.body[i])) {
                std::pair<std::string, MirRelVersion> k{bc->rel, bc->version};
                if (seen.insert(k).second) {
                    out.push_back(std::move(k));
                }
            }
        }
        return out;
    }

    void emit_fusion_group(
        std::ostringstream& os,
        const MirScc& scc,
        const PrefixFusionGroup& grp,
        int indent,
        bool parallel_outer,
        bool has_wid) {
        const std::string ind = indent_str(indent);
        const auto& bc0 = grp.shared_prefix;
        const auto& rinfo = mir_.relations.at(bc0.rel);
        const std::string ver_enum = mir_version_cpp_enum(bc0.version);
        const std::string cols_str = col_list_str(bc0.index.key_cols);
        const std::string view_var = fresh("__fview_");

        os << ind << "// Fused common-prefix loop across " << grp.rule_indices.size() << " rules\n";
        os << ind << "{\n";
        os << ind << "    const auto " << view_var << " = this->" << bc0.rel
           << ".template view<" << ver_enum << (cols_str.empty() ? "" : ", " + cols_str) << ">();\n";

        // Per-branch empty-relation guards so branches with empty Delta/Total clauses are skipped
        // in O(1), and the entire fused outer loop is skipped when every branch is dead!
        std::vector<std::string> branch_flags;
        branch_flags.reserve(grp.rule_indices.size());
        bool any_unconditional_branch = false;
        for (std::size_t r_idx : grp.rule_indices) {
            const auto& rule = scc.rules[r_idx];
            auto empties = collect_unique_clause_empties(rule, /*start_idx=*/1);
            // Skip repeating the shared prefix itself if identical (rel, version)
            empties.erase(
                std::remove_if(empties.begin(), empties.end(),
                               [&](const auto& kv) {
                                   return kv.first == bc0.rel && kv.second == bc0.version;
                               }),
                empties.end());
            if (empties.empty()) {
                branch_flags.emplace_back();
                any_unconditional_branch = true;
            } else {
                const std::string flag = fresh("__factive_");
                os << ind << "    const bool " << flag << " = !(";
                for (std::size_t i = 0; i < empties.size(); ++i) {
                    if (i > 0) os << " || ";
                    os << "this->" << empties[i].first << ".template view<"
                       << mir_version_cpp_enum(empties[i].second) << ">().empty()";
                }
                os << ");\n";
                branch_flags.push_back(flag);
            }
        }

        os << ind << "    if (!" << view_var << ".empty()";
        if (!any_unconditional_branch && !branch_flags.empty()) {
            os << " && (";
            for (std::size_t b = 0; b < branch_flags.size(); ++b) {
                if (b > 0) os << " || ";
                os << branch_flags[b];
            }
            os << ")";
        }
        os << ") {\n";

        // Hoist all inner clause & negation views across all branches out of the fused outer loop!
        std::vector<const MirBodyClause*> inner_clauses;
        std::vector<const HirAggClause*> inner_negs;
        bool has_inner_join = false;
        std::vector<std::optional<ExistentialInfo>> branch_ex_infos(grp.rule_indices.size());
        for (std::size_t bi = 0; bi < grp.rule_indices.size(); ++bi) {
            const std::size_t r_idx = grp.rule_indices[bi];
            const auto& rule = scc.rules[r_idx];
            for (std::size_t i = 1; i < rule.body.size(); ++i) {
                if (const auto* bc = std::get_if<MirBodyClause>(&rule.body[i])) {
                    inner_clauses.push_back(bc);
                    has_inner_join = true;
                } else if (const auto* agg = std::get_if<HirAggClause>(&rule.body[i])) {
                    if (agg->is_negation) inner_negs.push_back(agg);
                    has_inner_join = true;
                }
            }
            if (auto ex_start = find_existential_suffix_start(rule); ex_start && *ex_start >= 1) {
                ExistentialInfo ex{*ex_start, ""};
                const auto& hrinfo = mir_.relations.at(rule.heads[0].rel);
                if (!hrinfo.is_lattice && hrinfo.ds.has_value() &&
                    hrinfo.ds->provider == "lattix::byods::default_ds" &&
                    worth_head_precheck(rule, *ex_start)) {
                    const std::string hne = fresh("__hne_");
                    os << ind << "        const bool " << hne << " = !this->"
                       << rule.heads[0].rel << ".empty();\n";
                    ex.head_nonempty_var = hne;
                }
                branch_ex_infos[bi] = std::move(ex);
            }
        }
        HoistedViewMap hoisted = emit_hoisted_clause_views(os, inner_clauses, inner_negs, indent + 2);

        auto emit_branches = [&](int b_ind, const std::string& val_var, bool inner_has_wid) {
            const std::string bi_str = indent_str(b_ind);
            for (std::size_t bi = 0; bi < grp.rule_indices.size(); ++bi) {
                const std::size_t r_idx = grp.rule_indices[bi];
                const auto& rule = scc.rules[r_idx];
                const auto& rbc0 = std::get<MirBodyClause>(rule.body[0]);
                const bool guarded = !branch_flags[bi].empty();
                if (guarded) {
                    os << bi_str << "if (" << branch_flags[bi] << ") {\n";
                } else {
                    os << bi_str << "{\n";
                }
                // Bind value columns for this rule's variable names
                for (std::size_t vi = 0; vi < rbc0.index.val_cols.size(); ++vi) {
                    std::size_t col = rbc0.index.val_cols[vi];
                    if (auto id = expr_as_simple_ident(rbc0.args[col])) {
                        if (id->rfind("__wild_", 0) != 0) {
                            os << bi_str << "    [[maybe_unused]] decltype(auto) " << *id
                               << " = lattix::byods::detail::bind_col(std::get<" << vi << ">(" << val_var << "));\n";
                        }
                    }
                }
                const ExistentialInfo* ex_ptr =
                    branch_ex_infos[bi].has_value() ? &(*branch_ex_infos[bi]) : nullptr;
                emit_rule_items(os, rule, /*start_idx=*/1, b_ind + 1, inner_has_wid, &hoisted, ex_ptr);
                os << bi_str << "}\n";
            }
        };

        if (bc0.index.key_cols.empty()) {
            const std::string tup_var = fresh("__ftup_");
            if (parallel_outer) {
                os << ind << "        lattix::byods::parallel_for_view(" << view_var
                   << ", [&](std::size_t __wid, [[maybe_unused]] const auto& " << tup_var << ") {\n";
                emit_branches(indent + 3, tup_var, /*inner_has_wid=*/true);
                os << ind << "        });\n";
            } else {
                os << ind << "        " << view_var << ".for_each_tuple([&]([[maybe_unused]] const auto& " << tup_var << ") LATTIX_LAMBDA_INLINE {\n";
                emit_branches(indent + 3, tup_var, has_wid);
                os << ind << "        });\n";
            }
        } else {
            // Bound constant key expression(s)
            std::vector<std::string> key_types;
            std::ostringstream key_args;
            for (std::size_t i = 0; i < bc0.index.key_cols.size(); ++i) {
                std::size_t col = bc0.index.key_cols[i];
                key_types.push_back(rinfo.field_types[col]);
                if (i > 0) key_args << ", ";
                key_args << bc0.args[col];
            }
            const std::string key_var = fresh("__fkey_");
            const std::string val_var = fresh("__fval_");
            os << ind << "        const " << tuple_type_str(key_types) << " " << key_var
               << "(" << key_args.str() << ");\n";
            if (parallel_outer && !has_wid && !bc0.index.val_cols.empty()) {
                const std::size_t min_par = has_inner_join ? 64 : 512;
                os << ind << "        lattix::byods::parallel_for_view_key(" << view_var
                   << ", " << key_var << ", [&](std::size_t __wid, [[maybe_unused]] const auto& "
                   << val_var << ") {\n";
                emit_branches(indent + 3, val_var, /*inner_has_wid=*/true);
                os << ind << "        }, " << min_par << ");\n";
            } else {
                os << ind << "        " << view_var << ".for_each(" << key_var
                   << ", [&]([[maybe_unused]] const auto& " << val_var << ") LATTIX_LAMBDA_INLINE {\n";
                emit_branches(indent + 3, val_var, has_wid);
                os << ind << "        });\n";
            }
        }
        os << ind << "    }\n";
        os << ind << "}\n";
    }

    void emit_single_rule_body(
        std::ostringstream& os,
        const MirRule& rule,
        std::size_t /*r_idx*/,
        int indent,
        bool parallel_outer,
        bool has_wid) {
        if (rule.wcoj_plan.has_value()) {
            emit_wcoj_rule(os, rule, *rule.wcoj_plan, indent, parallel_outer, has_wid);
            return;
        }
        if (rule.body.empty()) {
            emit_heads(os, rule.heads, indent, has_wid);
            return;
        }

        // Fast-path deduplicated empty-relation short-circuit when >= 2 body clauses exist
        std::vector<const MirBodyClause*> clauses;
        for (const auto& bi : rule.body) {
            if (const auto* bc = std::get_if<MirBodyClause>(&bi)) {
                clauses.push_back(bc);
            }
        }
        const std::string ind = indent_str(indent);
        bool opened_empty_guard = false;
        if (clauses.size() >= 2) {
            auto empties = collect_unique_clause_empties(rule, /*start_idx=*/0);
            os << ind << "if (!(";
            for (std::size_t i = 0; i < empties.size(); ++i) {
                if (i > 0) os << " || ";
                os << "this->" << empties[i].first << ".template view<"
                   << mir_version_cpp_enum(empties[i].second) << ">().empty()";
            }
            os << ")) {\n";
            opened_empty_guard = true;
            ++indent;
        }

        // Hoist all inner clause & negation views (index >= 1) once per rule execution so hot probe loops
        // pin view handles & hash table pointers in registers instead of reconstructing them.
        std::vector<const MirBodyClause*> inner_clauses;
        std::vector<const HirAggClause*> inner_negs;
        bool has_inner_join = false;
        for (std::size_t i = 1; i < rule.body.size(); ++i) {
            if (const auto* bc = std::get_if<MirBodyClause>(&rule.body[i])) {
                inner_clauses.push_back(bc);
                has_inner_join = true;
            } else if (const auto* agg = std::get_if<HirAggClause>(&rule.body[i])) {
                if (agg->is_negation) inner_negs.push_back(agg);
                has_inner_join = true;
            }
        }
        HoistedViewMap hoisted = emit_hoisted_clause_views(os, inner_clauses, inner_negs, indent);

        std::optional<ExistentialInfo> ex_opt;
        if (auto ex_start = find_existential_suffix_start(rule); ex_start && *ex_start >= 1) {
            ExistentialInfo ex{*ex_start, ""};
            const auto& hrinfo = mir_.relations.at(rule.heads[0].rel);
            if (!hrinfo.is_lattice && hrinfo.ds.has_value() &&
                hrinfo.ds->provider == "lattix::byods::default_ds" &&
                worth_head_precheck(rule, *ex_start)) {
                const std::string hne = fresh("__hne_");
                os << indent_str(indent) << "const bool " << hne << " = !this->"
                   << rule.heads[0].rel << ".empty();\n";
                ex.head_nonempty_var = hne;
            }
            ex_opt = std::move(ex);
        }
        const ExistentialInfo* ex_ptr = ex_opt.has_value() ? &(*ex_opt) : nullptr;

        // If parallel_outer is requested and the first body item is an unindexed scan clause
        // OR a bound constant-key lookup with unbound value columns, parallelize its outer loop!
        if (parallel_outer && !has_wid) {
            if (const auto* bc0 = std::get_if<MirBodyClause>(&rule.body[0])) {
                if (bc0->index.key_cols.empty()) {
                    emit_parallel_outer_clause(os, rule, *bc0, indent, &hoisted, ex_ptr);
                    if (opened_empty_guard) {
                        os << ind << "}\n";
                    }
                    return;
                }
                if (!bc0->index.val_cols.empty()) {
                    const std::size_t min_par = has_inner_join ? 64 : 512;
                    emit_parallel_outer_key_clause(os, rule, *bc0, indent, &hoisted, min_par, ex_ptr);
                    if (opened_empty_guard) {
                        os << ind << "}\n";
                    }
                    return;
                }
            }
            if (const auto* gen0 = std::get_if<GeneratorClause>(&rule.body[0])) {
                emit_parallel_outer_generator(os, rule, *gen0, indent, &hoisted, ex_ptr);
                if (opened_empty_guard) {
                    os << ind << "}\n";
                }
                return;
            }
        }

        emit_rule_items(os, rule, /*start_idx=*/0, indent, has_wid, &hoisted, ex_ptr);

        if (opened_empty_guard) {
            os << ind << "}\n";
        }
    }

    void emit_parallel_outer_clause(
        std::ostringstream& os,
        const MirRule& rule,
        const MirBodyClause& bc0,
        int indent,
        const HoistedViewMap* hoisted,
        const ExistentialInfo* ex_info = nullptr) {
        const std::string ind = indent_str(indent);
        const std::string view_var = fresh("__pview_");
        const std::string tup_var = fresh("__ptup_");

        os << ind << "const auto " << view_var << " = this->" << bc0.rel
           << ".template view<" << mir_version_cpp_enum(bc0.version) << ">();\n";
        os << ind << "lattix::byods::parallel_for_view(" << view_var
           << ", [&](std::size_t __wid, [[maybe_unused]] const auto& " << tup_var << ") {\n";
        for (std::size_t col = 0; col < bc0.args.size(); ++col) {
            if (auto id = expr_as_simple_ident(bc0.args[col])) {
                if (id->rfind("__wild_", 0) != 0) {
                    os << ind << "    [[maybe_unused]] decltype(auto) " << *id
                       << " = lattix::byods::detail::bind_col(std::get<" << col << ">(" << tup_var << "));\n";
                }
            }
        }
        auto guards = find_semijoin_guards_after(rule, 0);
        emit_cond_clauses_chain(os, bc0.cond_clauses, 0, indent + 1, [&]() {
            emit_semijoin_guards_then(os, guards, 0, indent + 1, [&]() {
                emit_rule_items(os, rule, /*start_idx=*/1, indent + 1 + static_cast<int>(guards.size()), /*has_wid=*/true, hoisted, ex_info);
            });
        });
        os << ind << "});\n";
    }

    void emit_parallel_outer_key_clause(
        std::ostringstream& os,
        const MirRule& rule,
        const MirBodyClause& bc0,
        int indent,
        const HoistedViewMap* hoisted,
        std::size_t min_par_size,
        const ExistentialInfo* ex_info = nullptr) {
        const std::string ind = indent_str(indent);
        const auto& rinfo = mir_.relations.at(bc0.rel);
        const std::string cols_str = col_list_str(bc0.index.key_cols);
        const std::string view_var = fresh("__pkview_");
        const std::string key_var = fresh("__pkkey_");
        const std::string val_var = fresh("__pkval_");

        std::vector<std::string> key_types;
        std::ostringstream key_args;
        for (std::size_t i = 0; i < bc0.index.key_cols.size(); ++i) {
            std::size_t col = bc0.index.key_cols[i];
            key_types.push_back(rinfo.field_types[col]);
            if (i > 0) key_args << ", ";
            key_args << bc0.args[col];
        }

        os << ind << "const auto " << view_var << " = this->" << bc0.rel
           << ".template view<" << mir_version_cpp_enum(bc0.version)
           << (cols_str.empty() ? "" : ", " + cols_str) << ">();\n";
        os << ind << "const " << tuple_type_str(key_types) << " " << key_var
           << "(" << key_args.str() << ");\n";
        os << ind << "lattix::byods::parallel_for_view_key(" << view_var << ", " << key_var
           << ", [&](std::size_t __wid, [[maybe_unused]] const auto& " << val_var << ") {\n";
        for (std::size_t vi = 0; vi < bc0.index.val_cols.size(); ++vi) {
            std::size_t col = bc0.index.val_cols[vi];
            if (auto id = expr_as_simple_ident(bc0.args[col])) {
                if (id->rfind("__wild_", 0) != 0) {
                    os << ind << "    [[maybe_unused]] decltype(auto) " << *id
                       << " = lattix::byods::detail::bind_col(std::get<" << vi << ">(" << val_var << "));\n";
                }
            }
        }
        auto guards = find_semijoin_guards_after(rule, 0);
        emit_cond_clauses_chain(os, bc0.cond_clauses, 0, indent + 1, [&]() {
            emit_semijoin_guards_then(os, guards, 0, indent + 1, [&]() {
                emit_rule_items(os, rule, /*start_idx=*/1, indent + 1 + static_cast<int>(guards.size()), /*has_wid=*/true, hoisted, ex_info);
            });
        });
        os << ind << "}, " << min_par_size << ");\n";
    }

    void emit_parallel_outer_generator(
        std::ostringstream& os,
        const MirRule& rule,
        const GeneratorClause& gen0,
        int indent,
        const HoistedViewMap* hoisted,
        const ExistentialInfo* ex_info = nullptr) {
        const std::string ind = indent_str(indent);
        const std::string vec_var = fresh("__gvec_");
        const std::string item_var = fresh("__gitem_");

        os << ind << "auto __grange_" << tmp_counter_++ << " = (" << gen0.expr << ");\n";
        std::string rvar = "__grange_" + std::to_string(tmp_counter_ - 1);
        os << ind << "std::vector<std::remove_cvref_t<decltype(*std::ranges::begin(" << rvar << "))>> " << vec_var << ";\n";
        os << ind << "for (auto&& " << item_var << " : " << rvar << ") {\n";
        os << ind << "    " << vec_var << ".push_back(" << item_var << ");\n";
        os << ind << "}\n";
        os << ind << "lattix::ThreadPool::global().parallel_for(0, " << vec_var
           << ".size(), [&](std::size_t __wid, std::size_t __gidx) {\n";
        emit_pattern_match(os, gen0.pat, vec_var + "[__gidx]", indent + 1, [&]() {
            emit_rule_items(os, rule, /*start_idx=*/1, indent + 1, /*has_wid=*/true, hoisted, ex_info);
        });
        os << ind << "}, 64);\n";
    }

    void emit_wcoj_rule(
        std::ostringstream& os,
        const MirRule& rule,
        const WcojPlan& plan,
        int indent,
        bool parallel_outer,
        bool has_wid) {
        const std::string ind = indent_str(indent);
        os << ind << "// WCOJ Leapfrog Triejoin (" << plan.atoms.size() << " atoms, "
           << plan.levels.size() << " variable levels)\n";

        auto emit_cursor_decl = [&](int c_ind, const std::string& qual, const std::string& cname,
                                    const WcojLevel::CursorSpec& cs) {
            const std::string cind = indent_str(c_ind);
            const auto& atom = plan.atoms[cs.atom_idx];
            const auto& rinfo = mir_.relations.at(atom.rel);
            const std::string ver_enum = mir_version_cpp_enum(atom.version);

            std::ostringstream tcols;
            for (std::size_t bc : cs.bound_cols) {
                tcols << ", " << bc;
            }
            tcols << ", " << cs.next_col;

            if (cs.bound_cols.empty()) {
                os << cind << qual << "auto " << cname << " = this->" << atom.rel
                   << ".template trie_cursor<" << ver_enum << tcols.str() << ">();\n";
            } else {
                std::vector<std::string> btypes;
                std::ostringstream bargs;
                for (std::size_t i = 0; i < cs.bound_cols.size(); ++i) {
                    btypes.push_back(rinfo.field_types[cs.bound_cols[i]]);
                    if (i > 0) bargs << ", ";
                    bargs << cs.bound_vars[i];
                }
                os << cind << qual << "auto " << cname << " = this->" << atom.rel
                   << ".template trie_cursor<" << ver_enum << tcols.str() << ">("
                   << tuple_type_str(btypes) << "(" << bargs.str() << "));\n";
            }
        };

        // Analyze loop-invariant trie cursors to hoist out of inner WCOJ levels and deduplicate
        // identical lookups (e.g. e<0,1>(a) shared across levels 1, 2, 3 in 4-cliques).
        std::unordered_map<std::string, int> var_to_lvl;
        for (std::size_t li = 0; li < plan.levels.size(); ++li) {
            var_to_lvl[plan.levels[li].var_name] = static_cast<int>(li);
        }

        struct HoistKey {
            std::string rel;
            MirRelVersion version;
            std::vector<std::size_t> bound_cols;
            std::vector<std::string> bound_vars;
            std::size_t next_col;

            bool operator<(const HoistKey& o) const {
                if (rel != o.rel) return rel < o.rel;
                if (version != o.version) return version < o.version;
                if (bound_cols != o.bound_cols) return bound_cols < o.bound_cols;
                if (bound_vars != o.bound_vars) return bound_vars < o.bound_vars;
                return next_col < o.next_col;
            }
        };

        auto make_hoist_key = [&](const WcojLevel::CursorSpec& cs) -> HoistKey {
            const auto& atom = plan.atoms[cs.atom_idx];
            return HoistKey{atom.rel, atom.version, cs.bound_cols, cs.bound_vars, cs.next_col};
        };

        // Count how many levels use each HoistKey and its binding level `dep_lvl`.
        std::map<HoistKey, int> key_use_count;
        std::map<HoistKey, int> key_dep_lvl;
        std::map<HoistKey, WcojLevel::CursorSpec> key_spec;
        std::map<HoistKey, bool> key_used_deeper;

        for (std::size_t li = 0; li < plan.levels.size(); ++li) {
            for (const auto& cs : plan.levels[li].cursors) {
                int dep = -1;
                for (const auto& bv : cs.bound_vars) {
                    auto it = var_to_lvl.find(bv);
                    if (it != var_to_lvl.end()) {
                        dep = std::max(dep, it->second);
                    }
                }
                HoistKey hk = make_hoist_key(cs);
                ++key_use_count[hk];
                key_dep_lvl[hk] = dep;
                key_spec.try_emplace(hk, cs);
                if (dep < static_cast<int>(li) - 1) {
                    key_used_deeper[hk] = true;
                }
            }
        }

        // Hoist any cursor used at a deeper level OR shared across >= 2 levels.
        std::map<HoistKey, std::string> hoisted_names;
        std::map<int, std::vector<std::pair<std::string, WcojLevel::CursorSpec>>> hoist_at_lvl;
        for (const auto& [hk, cnt] : key_use_count) {
            if (cnt >= 2 || key_used_deeper[hk]) {
                std::string hname = fresh("__wh_");
                hoisted_names[hk] = hname;
                hoist_at_lvl[key_dep_lvl[hk]].emplace_back(hname, key_spec[hk]);
            }
        }

        // Emit level -1 hoisted cursors (0-bound root cursors shared/used in inner levels).
        if (auto hit = hoist_at_lvl.find(-1); hit != hoist_at_lvl.end()) {
            for (const auto& [hname, hspec] : hit->second) {
                emit_cursor_decl(indent, "const ", hname, hspec);
            }
        }

        auto emit_inner_residuals_and_heads = [&](int r_ind, bool cur_has_wid) {
            std::vector<CondClause> atom_ifs;
            for (const auto& atom : plan.atoms) {
                const auto& bc = std::get<MirBodyClause>(rule.body[atom.body_item_idx]);
                for (const auto& cc : bc.cond_clauses) {
                    atom_ifs.push_back(cc);
                }
            }
            emit_cond_clauses_chain(os, atom_ifs, 0, r_ind, [&]() {
                emit_residual_list(os, rule, plan.residual_body_indices, 0, r_ind, cur_has_wid);
            });
        };

        std::function<void(std::size_t, int, bool)> emit_level =
            [&](std::size_t lvl_idx, int l_ind, bool cur_has_wid) {
                if (lvl_idx >= plan.levels.size()) {
                    emit_inner_residuals_and_heads(l_ind, cur_has_wid);
                    return;
                }
                const auto& lvl = plan.levels[lvl_idx];
                const std::string lind = indent_str(l_ind);

                std::vector<std::string> cnames;
                cnames.reserve(lvl.cursors.size());
                for (std::size_t c = 0; c < lvl.cursors.size(); ++c) {
                    std::string cn = fresh("__wc_");
                    HoistKey hk = make_hoist_key(lvl.cursors[c]);
                    if (auto hit = hoisted_names.find(hk); hit != hoisted_names.end()) {
                        os << lind << "auto " << cn << " = " << hit->second << ";\n";
                    } else {
                        emit_cursor_decl(l_ind, "", cn, lvl.cursors[c]);
                    }
                    cnames.push_back(std::move(cn));
                }

                auto emit_hoisted_after_bind = [&](int inner_ind) {
                    if (auto hit = hoist_at_lvl.find(static_cast<int>(lvl_idx));
                        hit != hoist_at_lvl.end()) {
                        for (const auto& [hname, hspec] : hit->second) {
                            emit_cursor_decl(inner_ind, "const ", hname, hspec);
                        }
                    }
                };

                // Parallelize Level 0 when parallel_outer is enabled and >= 2 levels exist
                if (lvl_idx == 0 && parallel_outer && !cur_has_wid && plan.levels.size() >= 2) {
                    const std::string keys_var = fresh("__wkeys_");
                    os << lind << "std::vector<" << lvl.var_type << "> " << keys_var << ";\n";
                    os << lind << "lattix::leapfrog_intersect([&](const auto& __wk) {\n";
                    os << lind << "    " << keys_var << ".push_back(__wk);\n";
                    os << lind << "}";
                    for (const auto& cn : cnames) os << ", " << cn;
                    os << ");\n";
                    os << lind << "lattix::ThreadPool::global().parallel_for(0, " << keys_var
                       << ".size(), [&](std::size_t __wid, std::size_t __widx) {\n";
                    os << lind << "    [[maybe_unused]] const auto& " << lvl.var_name
                       << " = " << keys_var << "[__widx];\n";
                    emit_hoisted_after_bind(l_ind + 1);
                    emit_level(lvl_idx + 1, l_ind + 1, /*cur_has_wid=*/true);
                    os << lind << "}, 16);\n";
                    return;
                }

                os << lind << "lattix::leapfrog_intersect([&]([[maybe_unused]] const auto& "
                   << lvl.var_name << ") {\n";
                emit_hoisted_after_bind(l_ind + 1);
                emit_level(lvl_idx + 1, l_ind + 1, cur_has_wid);
                os << lind << "}";
                for (const auto& cn : cnames) {
                    os << ", " << cn;
                }
                os << ");\n";
            };

        emit_level(0, indent, has_wid);
    }

    void emit_residual_list(
        std::ostringstream& os,
        const MirRule& rule,
        const std::vector<std::size_t>& indices,
        std::size_t pos,
        int indent,
        bool has_wid) {
        if (pos >= indices.size()) {
            emit_heads(os, rule.heads, indent, has_wid);
            return;
        }
        emit_single_body_item(os, rule.body[indices[pos]], indent, [&]() {
            emit_residual_list(os, rule, indices, pos + 1, indent, has_wid);
        });
    }

    static bool is_binary_closure_provider(const RelationInfo& rinfo) {
        if (rinfo.is_lattice || !rinfo.ds.has_value() || rinfo.arity() != 2) {
            return false;
        }
        const std::string& p = rinfo.ds->provider;
        return p == "lattix::byods::eqrel" || p == "lattix::byods::ceqrel" ||
               p == "lattix::byods::trrel" || p == "lattix::byods::trrel_uf" ||
               p == "lattix::byods::trrel_roaring";
    }

    struct SemiJoinGuard {
        std::string rel;
        std::size_t col = 0;
        std::string var;
        std::string var_type;
    };

    // Collects O(1) semi-join early-pruning guards on later binary closure Delta clauses
    // (e.g. `store(x,f,y), load(p,q,f), vpt_delta(x,q)` -> check `vpt_delta<0>.contains(x)`
    // before scanning all 625 `load` tuples!).
    std::vector<SemiJoinGuard> find_semijoin_guards_after(
        const MirRule& rule,
        std::size_t cur_idx) const {
        std::vector<SemiJoinGuard> guards;
        if (cur_idx + 2 >= rule.body.size()) return guards;

        // Variables bound strictly BEFORE cur_idx vs newly bound AT cur_idx.
        std::unordered_set<std::string> prev_bound;
        std::unordered_set<std::string> cur_bound;
        auto add_item_vars = [](const MirBodyItem& bi, std::unordered_set<std::string>& dst) {
            if (const auto* bc = std::get_if<MirBodyClause>(&bi)) {
                for (const auto& a : bc->args) {
                    if (auto id = expr_as_simple_ident(a); id && id->rfind("__wild_", 0) != 0) {
                        dst.insert(*id);
                    }
                }
                for (const auto& cc : bc->cond_clauses) {
                    for (const auto& v : pattern_bound_vars(cc.pat)) dst.insert(v);
                }
            } else if (const auto* gen = std::get_if<GeneratorClause>(&bi)) {
                for (const auto& v : pattern_bound_vars(gen->pat)) dst.insert(v);
            } else if (const auto* cond = std::get_if<CondClause>(&bi)) {
                for (const auto& v : pattern_bound_vars(cond->pat)) dst.insert(v);
            } else if (const auto* agg = std::get_if<HirAggClause>(&bi)) {
                for (const auto& v : pattern_bound_vars(agg->pat)) dst.insert(v);
            }
        };
        for (std::size_t i = 0; i < cur_idx; ++i) add_item_vars(rule.body[i], prev_bound);
        cur_bound = prev_bound;
        add_item_vars(rule.body[cur_idx], cur_bound);

        for (std::size_t j = cur_idx + 2; j < rule.body.size(); ++j) {
            const auto* lbc = std::get_if<MirBodyClause>(&rule.body[j]);
            if (!lbc || lbc->version != MirRelVersion::Delta) continue;
            const auto& rinfo = mir_.relations.at(lbc->rel);
            if (!is_binary_closure_provider(rinfo)) continue;

            for (std::size_t col = 0; col < 2; ++col) {
                auto id = expr_as_simple_ident(lbc->args[col]);
                if (!id || id->rfind("__wild_", 0) == 0) continue;
                // Newly bound at cur_idx, and the OTHER column is not yet bound.
                auto other_id = expr_as_simple_ident(lbc->args[1 - col]);
                if (!prev_bound.contains(*id) && cur_bound.contains(*id) &&
                    (!other_id || !cur_bound.contains(*other_id))) {
                    guards.push_back(SemiJoinGuard{lbc->rel, col, *id, rinfo.field_types[col]});
                    break;
                }
            }
        }
        return guards;
    }

    void emit_semijoin_guards_then(
        std::ostringstream& os,
        const std::vector<SemiJoinGuard>& guards,
        std::size_t g_idx,
        int indent,
        const std::function<void()>& emit_inner) {
        if (g_idx >= guards.size()) {
            emit_inner();
            return;
        }
        const auto& g = guards[g_idx];
        const std::string ind = indent_str(indent);
        os << ind << "if (this->" << g.rel
           << ".template view<lattix::byods::RelVersion::Delta, " << g.col
           << ">().contains(std::tuple<" << g.var_type << ">(" << g.var << "))) {\n";
        emit_semijoin_guards_then(os, guards, g_idx + 1, indent + 1, emit_inner);
        os << ind << "}\n";
    }

    // Detects a pure existential semi-join suffix: single non-lattice head where all head
    // variables are grounded before at least one trailing looping clause/generator (and no
    // non-negation aggregator appears in the suffix).
    std::optional<std::size_t> find_existential_suffix_start(const MirRule& rule) const {
        if (rule.heads.size() != 1 || rule.body.size() < 2) return std::nullopt;
        const auto& head = rule.heads[0];
        if (mir_.relations.at(head.rel).is_lattice) return std::nullopt;

        std::unordered_set<std::string> head_vars;
        for (const auto& arg : head.args) {
            for (const auto& fv : extract_free_vars(arg)) {
                head_vars.insert(fv);
            }
        }

        auto add_bound = [](const MirBodyItem& bi, std::unordered_set<std::string>& g) {
            if (const auto* bc = std::get_if<MirBodyClause>(&bi)) {
                for (const auto& a : bc->args) {
                    if (auto id = expr_as_simple_ident(a); id && id->rfind("__wild_", 0) != 0) {
                        g.insert(*id);
                    }
                }
                for (const auto& cc : bc->cond_clauses) {
                    for (const auto& v : pattern_bound_vars(cc.pat)) g.insert(v);
                }
            } else if (const auto* gen = std::get_if<GeneratorClause>(&bi)) {
                for (const auto& v : pattern_bound_vars(gen->pat)) g.insert(v);
            } else if (const auto* cond = std::get_if<CondClause>(&bi)) {
                for (const auto& v : pattern_bound_vars(cond->pat)) g.insert(v);
            } else if (const auto* agg = std::get_if<HirAggClause>(&bi)) {
                for (const auto& v : pattern_bound_vars(agg->pat)) g.insert(v);
            }
        };

        std::unordered_set<std::string> grounded;
        std::optional<std::size_t> split;
        for (std::size_t i = 0; i + 1 < rule.body.size(); ++i) {
            add_bound(rule.body[i], grounded);
            bool all_ok = true;
            for (const auto& hv : head_vars) {
                if (!grounded.contains(hv)) {
                    all_ok = false;
                    break;
                }
            }
            if (all_ok) {
                split = i + 1;
                break;
            }
        }
        if (!split.has_value()) return std::nullopt;

        bool has_looping_suffix = false;
        for (std::size_t k = *split; k < rule.body.size(); ++k) {
            if (const auto* bc = std::get_if<MirBodyClause>(&rule.body[k])) {
                if (!bc->index.val_cols.empty()) {
                    has_looping_suffix = true;
                }
            } else if (std::holds_alternative<GeneratorClause>(rule.body[k])) {
                has_looping_suffix = true;
            } else if (const auto* agg = std::get_if<HirAggClause>(&rule.body[k])) {
                if (!agg->is_negation) return std::nullopt;
            }
        }
        if (!has_looping_suffix) return std::nullopt;
        return split;
    }

    // Pre-checking `this->H.contains(__htup)` before entering the existential suffix avoids
    // multi-row/negated witness scans for already-derived head tuples, while skipping the
    // pre-check when the suffix is just a single 2-arity static primary-key lookup (e.g.
    // `heap_type(h, hty)` followed by a point check) which is cheaper than probing a large head.
    bool worth_head_precheck(const MirRule& rule, std::size_t suffix_start) const {
        std::size_t loop_clauses = 0;
        for (std::size_t k = suffix_start; k < rule.body.size(); ++k) {
            if (const auto* bc = std::get_if<MirBodyClause>(&rule.body[k])) {
                if (!bc->index.val_cols.empty()) {
                    ++loop_clauses;
                    const auto& rinfo = mir_.relations.at(bc->rel);
                    if (rinfo.arity() >= 3 || bc->index.key_cols.empty() ||
                        bc->index.key_cols[0] != 0) {
                        return true;
                    }
                }
            } else if (std::holds_alternative<GeneratorClause>(rule.body[k])) {
                return true;
            } else if (const auto* agg = std::get_if<HirAggClause>(&rule.body[k])) {
                if (agg->is_negation) return true;
            }
        }
        return loop_clauses >= 2;
    }

    void emit_existential_items(
        std::ostringstream& os,
        const MirRule& rule,
        std::size_t idx,
        int indent,
        const HoistedViewMap* hoisted) {
        const std::string ind = indent_str(indent);
        if (idx >= rule.body.size()) {
            os << ind << "return true;\n";
            return;
        }
        const auto& bi = rule.body[idx];
        if (const auto* bc = std::get_if<MirBodyClause>(&bi)) {
            const auto& rinfo = mir_.relations.at(bc->rel);
            const std::string ver_enum = mir_version_cpp_enum(bc->version);
            const std::string cols_str = col_list_str(bc->index.key_cols);
            std::string view_var;
            if (hoisted) {
                HoistedViewKey hk{bc->rel, bc->version, bc->index.key_cols};
                if (auto it = hoisted->find(hk); it != hoisted->end()) {
                    view_var = it->second;
                }
            }
            if (view_var.empty()) {
                view_var = fresh("__view_");
                os << ind << "const auto " << view_var << " = this->" << bc->rel
                   << ".template view<" << ver_enum << (cols_str.empty() ? "" : ", " + cols_str) << ">();\n";
            }

            const bool direct_leaf = (idx + 1 >= rule.body.size()) && bc->cond_clauses.empty();
            if (bc->index.key_cols.empty()) {
                if (direct_leaf) {
                    os << ind << "if (!" << view_var << ".empty()) return true;\n";
                    return;
                }
                const std::string tup_var = fresh("__tup_");
                os << ind << "if (lattix::byods::for_each_tuple_until_view(" << view_var
                   << ", [&]([[maybe_unused]] const auto& " << tup_var << ") LATTIX_LAMBDA_INLINE -> bool {\n";
                for (std::size_t col = 0; col < bc->args.size(); ++col) {
                    if (auto id = expr_as_simple_ident(bc->args[col])) {
                        if (id->rfind("__wild_", 0) != 0) {
                            os << ind << "    [[maybe_unused]] decltype(auto) " << *id
                               << " = lattix::byods::detail::bind_col(std::get<" << col << ">(" << tup_var << "));\n";
                        }
                    }
                }
                emit_cond_clauses_chain(os, bc->cond_clauses, 0, indent + 1, [&]() {
                    emit_existential_items(os, rule, idx + 1, indent + 1, hoisted);
                });
                os << ind << "    return false;\n";
                os << ind << "})) return true;\n";
            } else {
                std::vector<std::string> key_types;
                std::ostringstream key_args;
                for (std::size_t i = 0; i < bc->index.key_cols.size(); ++i) {
                    std::size_t col = bc->index.key_cols[i];
                    key_types.push_back(rinfo.field_types[col]);
                    if (i > 0) key_args << ", ";
                    key_args << bc->args[col];
                }
                const std::string key_var = fresh("__key_");
                os << ind << "const " << tuple_type_str(key_types) << " " << key_var
                   << "(" << key_args.str() << ");\n";

                if (bc->index.val_cols.empty() || direct_leaf) {
                    os << ind << "if (" << view_var << ".contains(" << key_var << ")) {\n";
                    emit_cond_clauses_chain(os, bc->cond_clauses, 0, indent + 1, [&]() {
                        emit_existential_items(os, rule, idx + 1, indent + 1, hoisted);
                    });
                    os << ind << "}\n";
                } else {
                    const std::string val_var = fresh("__val_");
                    os << ind << "if (lattix::byods::for_each_until_view(" << view_var << ", " << key_var
                       << ", [&]([[maybe_unused]] const auto& " << val_var << ") LATTIX_LAMBDA_INLINE -> bool {\n";
                    for (std::size_t vi = 0; vi < bc->index.val_cols.size(); ++vi) {
                        std::size_t col = bc->index.val_cols[vi];
                        if (auto id = expr_as_simple_ident(bc->args[col])) {
                            if (id->rfind("__wild_", 0) != 0) {
                                os << ind << "    [[maybe_unused]] decltype(auto) " << *id
                                   << " = lattix::byods::detail::bind_col(std::get<" << vi << ">(" << val_var << "));\n";
                            }
                        }
                    }
                    emit_cond_clauses_chain(os, bc->cond_clauses, 0, indent + 1, [&]() {
                        emit_existential_items(os, rule, idx + 1, indent + 1, hoisted);
                    });
                    os << ind << "    return false;\n";
                    os << ind << "})) return true;\n";
                }
            }
        } else if (const auto* gen = std::get_if<GeneratorClause>(&bi)) {
            const std::string elem_var = fresh("__gen_");
            os << ind << "for (const auto& " << elem_var << " : (" << gen->expr << ")) {\n";
            emit_pattern_match(os, gen->pat, elem_var, indent + 1, [&]() {
                emit_existential_items(os, rule, idx + 1, indent + 1, hoisted);
            });
            os << ind << "}\n";
        } else if (const auto* cond = std::get_if<CondClause>(&bi)) {
            emit_cond_clause(os, *cond, indent, [&]() {
                emit_existential_items(os, rule, idx + 1, indent + 1, hoisted);
            });
        } else if (const auto* agg = std::get_if<HirAggClause>(&bi)) {
            emit_agg_clause(os, *agg, indent, [&]() {
                emit_existential_items(os, rule, idx + 1, indent + 1, hoisted);
            }, hoisted);
        }
    }

    void emit_rule_items(
        std::ostringstream& os,
        const MirRule& rule,
        std::size_t idx,
        int indent,
        bool has_wid,
        const HoistedViewMap* hoisted = nullptr,
        const ExistentialInfo* ex_info = nullptr) {
        if (idx >= rule.body.size()) {
            emit_heads(os, rule.heads, indent, has_wid);
            return;
        }
        if (ex_info && ex_info->suffix_start == idx) {
            const std::string ind = indent_str(indent);
            const auto& h = rule.heads[0];
            const auto& hrinfo = mir_.relations.at(h.rel);
            const std::string tup = tuple_type_str(hrinfo.field_types);
            const std::string htup_var = fresh("__htup_");
            std::ostringstream args;
            for (std::size_t i = 0; i < h.args.size(); ++i) {
                if (i > 0) args << ", ";
                args << "(" << h.args[i] << ")";
            }
            os << ind << "const " << tup << " " << htup_var << "(" << args.str() << ");\n";
            int cur_ind = indent;
            if (!ex_info->head_nonempty_var.empty()) {
                os << ind << "if (!(" << ex_info->head_nonempty_var << " && this->" << h.rel
                   << ".contains(" << htup_var << "))) {\n";
                ++cur_ind;
            }
            const std::string cind = indent_str(cur_ind);
            os << cind << "if ([&]() LATTIX_LAMBDA_INLINE -> bool {\n";
            emit_existential_items(os, rule, idx, cur_ind + 1, hoisted);
            os << cind << "    return false;\n";
            os << cind << "}()) {\n";
            const bool is_default_ds =
                !hrinfo.is_lattice && hrinfo.ds.has_value() &&
                hrinfo.ds->provider == "lattix::byods::default_ds";
            if (has_wid) {
                if (is_default_ds) {
                    os << cind << "    this->" << h.rel << ".insert_lockfree(__wid, " << htup_var << ");\n";
                } else {
                    os << cind << "    this->" << h.rel << ".insert_parallel(__wid, " << htup_var << ");\n";
                }
            } else {
                os << cind << "    this->" << h.rel << ".insert(" << htup_var << ");\n";
            }
            os << cind << "}\n";
            if (!ex_info->head_nonempty_var.empty()) {
                os << ind << "}\n";
            }
            return;
        }
        auto guards = find_semijoin_guards_after(rule, idx);
        emit_single_body_item(os, rule.body[idx], indent, [&]() {
            emit_semijoin_guards_then(os, guards, 0, indent + 1, [&]() {
                emit_rule_items(os, rule, idx + 1, indent + 1 + static_cast<int>(guards.size()) - 1, has_wid, hoisted, ex_info);
            });
        }, hoisted);
    }

    void emit_single_body_item(
        std::ostringstream& os,
        const MirBodyItem& bi,
        int indent,
        const std::function<void()>& emit_next,
        const HoistedViewMap* hoisted = nullptr) {
        const std::string ind = indent_str(indent);

        if (const auto* bc = std::get_if<MirBodyClause>(&bi)) {
            const auto& rinfo = mir_.relations.at(bc->rel);
            const std::string ver_enum = mir_version_cpp_enum(bc->version);
            const std::string cols_str = col_list_str(bc->index.key_cols);
            std::string view_var;
            if (hoisted) {
                HoistedViewKey hk{bc->rel, bc->version, bc->index.key_cols};
                if (auto it = hoisted->find(hk); it != hoisted->end()) {
                    view_var = it->second;
                }
            }
            if (view_var.empty()) {
                view_var = fresh("__view_");
                os << ind << "const auto " << view_var << " = this->" << bc->rel
                   << ".template view<" << ver_enum << (cols_str.empty() ? "" : ", " + cols_str) << ">();\n";
            }

            if (bc->index.key_cols.empty()) {
                const std::string tup_var = fresh("__tup_");
                os << ind << view_var << ".for_each_tuple([&]([[maybe_unused]] const auto& " << tup_var << ") LATTIX_LAMBDA_INLINE {\n";
                for (std::size_t col = 0; col < bc->args.size(); ++col) {
                    if (auto id = expr_as_simple_ident(bc->args[col])) {
                        if (id->rfind("__wild_", 0) != 0) {
                            os << ind << "    [[maybe_unused]] decltype(auto) " << *id
                               << " = lattix::byods::detail::bind_col(std::get<" << col << ">(" << tup_var << "));\n";
                        }
                    }
                }
                emit_cond_clauses_chain(os, bc->cond_clauses, 0, indent + 1, emit_next);
                os << ind << "});\n";
            } else {
                std::vector<std::string> key_types;
                std::ostringstream key_args;
                for (std::size_t i = 0; i < bc->index.key_cols.size(); ++i) {
                    std::size_t col = bc->index.key_cols[i];
                    key_types.push_back(rinfo.field_types[col]);
                    if (i > 0) key_args << ", ";
                    key_args << bc->args[col];
                }
                const std::string key_var = fresh("__key_");
                os << ind << "const " << tuple_type_str(key_types) << " " << key_var
                   << "(" << key_args.str() << ");\n";

                if (bc->index.val_cols.empty()) {
                    // Full-tuple membership check (point lookup!)
                    os << ind << "if (" << view_var << ".contains(" << key_var << ")) {\n";
                    emit_cond_clauses_chain(os, bc->cond_clauses, 0, indent + 1, emit_next);
                    os << ind << "}\n";
                } else {
                    const std::string val_var = fresh("__val_");
                    os << ind << view_var << ".for_each(" << key_var << ", [&]([[maybe_unused]] const auto& " << val_var << ") LATTIX_LAMBDA_INLINE {\n";
                    for (std::size_t vi = 0; vi < bc->index.val_cols.size(); ++vi) {
                        std::size_t col = bc->index.val_cols[vi];
                        if (auto id = expr_as_simple_ident(bc->args[col])) {
                            if (id->rfind("__wild_", 0) != 0) {
                                os << ind << "    [[maybe_unused]] decltype(auto) " << *id
                                   << " = lattix::byods::detail::bind_col(std::get<" << vi << ">(" << val_var << "));\n";
                            }
                        }
                    }
                    emit_cond_clauses_chain(os, bc->cond_clauses, 0, indent + 1, emit_next);
                    os << ind << "});\n";
                }
            }
        } else if (const auto* gen = std::get_if<GeneratorClause>(&bi)) {
            const std::string elem_var = fresh("__gen_");
            os << ind << "for (const auto& " << elem_var << " : (" << gen->expr << ")) {\n";
            emit_pattern_match(os, gen->pat, elem_var, indent + 1, emit_next);
            os << ind << "}\n";
        } else if (const auto* cond = std::get_if<CondClause>(&bi)) {
            emit_cond_clause(os, *cond, indent, emit_next);
        } else if (const auto* agg = std::get_if<HirAggClause>(&bi)) {
            emit_agg_clause(os, *agg, indent, emit_next, hoisted);
        }
    }

    void emit_agg_clause(
        std::ostringstream& os,
        const HirAggClause& agg,
        int indent,
        const std::function<void()>& emit_next,
        const HoistedViewMap* hoisted = nullptr) {
        const std::string ind = indent_str(indent);
        const auto& rinfo = mir_.relations.at(agg.rel);
        const std::string cols_str = col_list_str(agg.index.key_cols);
        std::string view_var;
        if (hoisted && agg.is_negation) {
            HoistedViewKey hk{agg.rel, MirRelVersion::Total, agg.index.key_cols};
            if (auto it = hoisted->find(hk); it != hoisted->end()) {
                view_var = it->second;
            }
        }
        if (view_var.empty()) {
            view_var = fresh("__aview_");
            os << ind << "const auto " << view_var << " = this->" << agg.rel
               << ".template view<lattix::byods::RelVersion::Total"
               << (cols_str.empty() ? "" : ", " + cols_str) << ">();\n";
        }

        // Fast zero-allocation path for stratified negation (`!rel(...)` / `not_agg()`)
        if (agg.is_negation) {
            if (agg.index.key_cols.empty()) {
                os << ind << "if (" << view_var << ".empty()) {\n";
                emit_next();
                os << ind << "}\n";
            } else {
                std::vector<std::string> key_types;
                std::ostringstream key_args;
                for (std::size_t i = 0; i < agg.index.key_cols.size(); ++i) {
                    std::size_t col = agg.index.key_cols[i];
                    key_types.push_back(rinfo.field_types[col]);
                    if (i > 0) key_args << ", ";
                    key_args << agg.rel_args[col];
                }
                const std::string key_var = fresh("__nkey_");
                os << ind << "const " << tuple_type_str(key_types) << " " << key_var
                   << "(" << key_args.str() << ");\n";
                os << ind << "if (!" << view_var << ".contains(" << key_var << ")) {\n";
                emit_next();
                os << ind << "}\n";
            }
            return;
        }

        // General aggregation: collect projected aggregated columns into a vector
        std::vector<std::string> agg_types;
        for (const auto& [col, _] : agg.agg_col_indices) {
            agg_types.push_back(rinfo.field_types[col]);
        }
        const std::string elem_type = tuple_type_str(agg_types);
        const std::string buf_var = fresh("__abuf_");
        os << ind << "std::vector<" << elem_type << "> " << buf_var << ";\n";

        // Map column index in rel -> position in val_cols (when using for_each)
        auto val_pos_of = [&](std::size_t col) -> std::size_t {
            for (std::size_t i = 0; i < agg.index.val_cols.size(); ++i) {
                if (agg.index.val_cols[i] == col) return i;
            }
            return 0;
        };

        if (agg.index.key_cols.empty()) {
            const std::string tup_var = fresh("__atup_");
            os << ind << view_var << ".for_each_tuple([&]([[maybe_unused]] const auto& " << tup_var << ") {\n";
            if (agg.agg_col_indices.empty()) {
                os << ind << "    " << buf_var << ".emplace_back();\n";
            } else {
                os << ind << "    " << buf_var << ".emplace_back(";
                for (std::size_t i = 0; i < agg.agg_col_indices.size(); ++i) {
                    if (i > 0) os << ", ";
                    os << "std::get<" << agg.agg_col_indices[i].first << ">(" << tup_var << ")";
                }
                os << ");\n";
            }
            os << ind << "});\n";
        } else {
            std::vector<std::string> key_types;
            std::ostringstream key_args;
            for (std::size_t i = 0; i < agg.index.key_cols.size(); ++i) {
                std::size_t col = agg.index.key_cols[i];
                key_types.push_back(rinfo.field_types[col]);
                if (i > 0) key_args << ", ";
                key_args << agg.rel_args[col];
            }
            const std::string key_var = fresh("__akey_");
            const std::string val_var = fresh("__aval_");
            os << ind << "const " << tuple_type_str(key_types) << " " << key_var
               << "(" << key_args.str() << ");\n";
            os << ind << view_var << ".for_each(" << key_var << ", [&]([[maybe_unused]] const auto& " << val_var << ") {\n";
            if (agg.agg_col_indices.empty()) {
                os << ind << "    (void)" << val_var << ";\n";
                os << ind << "    " << buf_var << ".emplace_back();\n";
            } else {
                os << ind << "    " << buf_var << ".emplace_back(";
                for (std::size_t i = 0; i < agg.agg_col_indices.size(); ++i) {
                    if (i > 0) os << ", ";
                    os << "std::get<" << val_pos_of(agg.agg_col_indices[i].first) << ">(" << val_var << ")";
                }
                os << ");\n";
            }
            os << ind << "});\n";
        }

        const std::string res_var = fresh("__ares_");
        os << ind << "for (const auto& " << res_var << " : lattix::agg::invoke_aggregator("
           << agg.aggregator_expr << ", " << buf_var << ")) {\n";
        emit_pattern_match(os, agg.pat, res_var, indent + 1, emit_next);
        os << ind << "}\n";
    }

    void emit_cond_clauses_chain(
        std::ostringstream& os,
        const std::vector<CondClause>& conds,
        std::size_t idx,
        int indent,
        const std::function<void()>& emit_next) {
        if (idx >= conds.size()) {
            emit_next();
            return;
        }
        emit_cond_clause(os, conds[idx], indent, [&]() {
            emit_cond_clauses_chain(os, conds, idx + 1, indent, emit_next);
        });
    }

    void emit_cond_clause(
        std::ostringstream& os,
        const CondClause& cond,
        int indent,
        const std::function<void()>& emit_next) {
        const std::string ind = indent_str(indent);
        switch (cond.kind) {
            case CondClause::Kind::If:
                os << ind << "if (" << cond.expr << ") {\n";
                emit_next();
                os << ind << "}\n";
                break;
            case CondClause::Kind::Let: {
                const std::string val_var = fresh("__let_");
                os << ind << "{\n";
                os << ind << "    const auto " << val_var << " = (" << cond.expr << ");\n";
                emit_pattern_match(os, cond.pat, val_var, indent + 1, emit_next);
                os << ind << "}\n";
                break;
            }
            case CondClause::Kind::IfLet: {
                const std::string val_var = fresh("__iflet_");
                os << ind << "{\n";
                os << ind << "    const auto& " << val_var << " = (" << cond.expr << ");\n";
                emit_pattern_match(os, cond.pat, val_var, indent + 1, emit_next);
                os << ind << "}\n";
                break;
            }
        }
    }

    void emit_pattern_match(
        std::ostringstream& os,
        const Pattern& pat,
        const std::string& expr,
        int indent,
        const std::function<void()>& emit_body) {
        const std::string ind = indent_str(indent);
        switch (pat.kind) {
            case PatternKind::Wildcard:
                emit_body();
                break;

            case PatternKind::Var:
                if (pat.name.empty() || pat.name == "_") {
                    emit_body();
                } else {
                    os << ind << "[[maybe_unused]] const auto& " << pat.name << " = " << expr << ";\n";
                    emit_body();
                }
                break;

            case PatternKind::Literal:
                os << ind << "if ((" << expr << ") == (" << pat.name << ")) {\n";
                emit_body();
                os << ind << "}\n";
                break;

            case PatternKind::Tuple: {
                if (pat.subpats.empty()) {
                    emit_body();
                    break;
                }
                const std::string tv = fresh("__tup_");
                os << ind << "const auto& " << tv << " = (" << expr << ");\n";
                std::function<void(std::size_t)> match_elem = [&](std::size_t i) {
                    if (i >= pat.subpats.size()) {
                        emit_body();
                        return;
                    }
                    emit_pattern_match(
                        os, pat.subpats[i], "std::get<" + std::to_string(i) + ">(" + tv + ")",
                        indent, [&]() { match_elem(i + 1); });
                };
                match_elem(0);
                break;
            }

            case PatternKind::Constructor: {
                const std::string short_name = strip_constructor_ns(pat.name);

                // Struct destructuring: Point { x, y: b }
                if (!pat.field_names.empty()) {
                    const std::string sv = fresh("__st_");
                    os << ind << "const auto& " << sv << " = (" << expr << ");\n";
                    std::function<void(std::size_t)> match_field = [&](std::size_t i) {
                        if (i >= pat.subpats.size()) {
                            emit_body();
                            return;
                        }
                        emit_pattern_match(
                            os, pat.subpats[i], sv + "." + pat.field_names[i],
                            indent, [&]() { match_field(i + 1); });
                    };
                    match_field(0);
                    break;
                }

                // Standard nullary tag matchers
                if (pat.subpats.empty()) {
                    if (short_name == "None" || short_name == "nullopt") {
                        os << ind << "if (lattix::match_none(" << expr << ")) {\n";
                    } else if (short_name == "Top") {
                        os << ind << "if (lattix::match_top(" << expr << ")) {\n";
                    } else if (short_name == "Bottom") {
                        os << ind << "if (lattix::match_bottom(" << expr << ")) {\n";
                    } else {
                        os << ind << "if ((" << expr << ") == (" << pat.name << ")) {\n";
                    }
                    emit_body();
                    os << ind << "}\n";
                    break;
                }

                // Unary / wrapper extractors
                const std::string ptr_var = fresh("__ext_");
                if (short_name == "Some") {
                    os << ind << "if (const auto* " << ptr_var << " = lattix::extract_some(" << expr << ")) {\n";
                } else if (short_name == "Dual") {
                    os << ind << "if (const auto* " << ptr_var << " = lattix::extract_dual(" << expr << ")) {\n";
                } else if (short_name == "OrdLattice") {
                    os << ind << "if (const auto* " << ptr_var << " = lattix::extract_ord_lattice(" << expr << ")) {\n";
                } else if (short_name == "Constant") {
                    os << ind << "if (const auto* " << ptr_var << " = lattix::extract_constant(" << expr << ")) {\n";
                } else {
                    os << ind << "if (const auto* " << ptr_var << " = lattix::extract_variant<"
                       << pat.name << ">(" << expr << ")) {\n";
                }
                if (pat.subpats.size() == 1) {
                    emit_pattern_match(os, pat.subpats[0], "(*" + ptr_var + ")", indent + 1, emit_body);
                } else {
                    std::function<void(std::size_t)> match_sub = [&](std::size_t i) {
                        if (i >= pat.subpats.size()) {
                            emit_body();
                            return;
                        }
                        emit_pattern_match(
                            os, pat.subpats[i], "std::get<" + std::to_string(i) + ">(*" + ptr_var + ")",
                            indent + 1, [&]() { match_sub(i + 1); });
                    };
                    match_sub(0);
                }
                os << ind << "}\n";
                break;
            }

            case PatternKind::Raw:
                emit_body();
                break;
        }
    }

    void emit_heads(
        std::ostringstream& os,
        const std::vector<HirHeadClause>& heads,
        int indent,
        bool has_wid) {
        const std::string ind = indent_str(indent);
        for (const auto& h : heads) {
            const auto& rinfo = mir_.relations.at(h.rel);
            const std::string tup = tuple_type_str(rinfo.field_types);
            std::ostringstream args;
            for (std::size_t i = 0; i < h.args.size(); ++i) {
                if (i > 0) args << ", ";
                args << "(" << h.args[i] << ")";
            }
            if (has_wid) {
                const bool is_default_ds =
                    !rinfo.is_lattice && rinfo.ds.has_value() &&
                    rinfo.ds->provider == "lattix::byods::default_ds";
                if (is_default_ds) {
                    os << ind << "this->" << h.rel << ".insert_lockfree(__wid, "
                       << tup << "(" << args.str() << "));\n";
                } else {
                    os << ind << "this->" << h.rel << ".insert_parallel(__wid, "
                       << tup << "(" << args.str() << "));\n";
                }
            } else {
                os << ind << "this->" << h.rel << ".insert("
                   << tup << "(" << args.str() << "));\n";
            }
        }
    }
};

} // namespace

std::string generate_cpp_header(const MirProgram& mir) {
    CodeGenerator gen(mir);
    return gen.generate();
}

} // namespace lattix::compiler
