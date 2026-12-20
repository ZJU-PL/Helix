#pragma once

#include "logic/rational.hpp"
#include "theory/cclosure/cc_term.hpp"

#include <cstdint>
#include <functional>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace smtinterpol {

class CClosure;

// Two-level lazy, undoable, offset-aware reverse-trigger network for CClosure.
//
// Combines:
//   - SMTInterpol's FindTriggerTrigger / MasterReverseTrigger / ReverseTriggerTrigger /
//     CompareTrigger / CongruenceTrigger / DTReverseTrigger design (Java theory/cclosure/*Trigger*.java),
//     supporting OffsettedCCTerm (base_rep, offset) parameter keys.
//   - Bitwuzla-style backtrackable deduplication & deferred callback flushing (zero re-entrancy
//     hazard and O(1) LIFO rollback aligned 1:1 with CClosure's merge undo stack).
//
// Overhead on quantifier-free formulas is zero: no FindTrigger/ReverseTrigger bucket is populated
// until a trigger or MasterReverseTrigger is lazily registered for a FunctionSymbol*.
class CCTriggerNetwork {
public:
    using AppCallback = std::function<void(CCAppTerm* app)>;
    using CompareCallback = std::function<void()>;
    using MasterId = uint32_t;

    struct Stats {
        uint64_t masters = 0;
        uint64_t find_triggers = 0;
        uint64_t rev_triggers = 0;
        uint64_t compare_triggers = 0;
        uint64_t congruence_triggers = 0;
        uint64_t activations = 0;
        uint64_t merge_bucket_steps = 0;
        uint64_t dedup_skips = 0;
        uint64_t undo_ops = 0;
    };

    explicit CCTriggerNetwork(CClosure& cc);

    bool has_triggers() const noexcept {
        return !find_triggers_.empty() || !rev_triggers_.empty() ||
               !compare_triggers_.empty() || !cong_triggers_.empty();
    }

    // Level-1: lazily install a callback notified whenever any CCAppTerm of `fn` exists or appears.
    uint32_t add_find_trigger(FunctionSymbol* fn, AppCallback cb);

    // MasterReverseTrigger::of(cc, fn, arg_pos) — unique per (fn, arg_pos) per CClosure engine.
    MasterId get_or_create_master(FunctionSymbol* fn, uint32_t arg_pos);

    // Level-2: install a ReverseTrigger watching `(fn, arg_pos, watched_term [+ extra_offset])`.
    // Fires immediately for already-matching apps and lazily on future CC merges (including offset matches).
    uint32_t add_reverse_trigger(FunctionSymbol* fn, uint32_t arg_pos, CCTerm* watched_term,
                                 const Rational& extra_offset, AppCallback cb);

    // Convenience alias for datatype constructor/selector/tester reverse triggers on `dt_term`.
    uint32_t add_dt_reverse_trigger(FunctionSymbol* fn, uint32_t arg_pos, CCTerm* dt_term,
                                      AppCallback cb);

    // CompareTrigger: fires once when `a` and `b` become CC-equal (re-armed on undo).
    uint32_t add_compare_trigger(CCTerm* a, CCTerm* b, CompareCallback cb);

    // CongruenceTrigger: fires when a live `CCAppTerm` of `fn` has all arguments CC-equal to `args`.
    uint32_t add_congruence_trigger(FunctionSymbol* fn, std::vector<CCTerm*> args, AppCallback cb);

    // Hooks driven by CClosure (aligned 1:1 with create_app_term / do_merge / backtrack / push / pop).
    void on_app_term(CCAppTerm* app);
    size_t undo_mark() const noexcept { return undo_ops_.size(); }
    void on_merge(CCTerm* old_rep, CCTerm* new_rep);
    void undo_to(size_t mark);
    void push();
    void pop();
    void clear();

    const Stats& stats() const noexcept { return stats_; }

private:
    struct RevKey {
        MasterId master_id = 0;
        uint32_t rep_id = 0;
        Rational offset;
        bool operator==(const RevKey& o) const noexcept {
            return master_id == o.master_id && rep_id == o.rep_id && offset == o.offset;
        }
    };
    struct RevKeyHash {
        size_t operator()(const RevKey& k) const noexcept {
            uint64_t h = (static_cast<uint64_t>(k.master_id) << 32) ^ k.rep_id;
            return hash_utils::splitmix64(h) ^ hash_utils::splitmix64(k.offset.hash_code());
        }
    };
    struct MasterKey {
        FunctionSymbol* func = nullptr;
        uint32_t arg_pos = 0;
        bool operator==(const MasterKey& o) const noexcept {
            return func == o.func && arg_pos == o.arg_pos;
        }
    };
    struct MasterKeyHash {
        size_t operator()(const MasterKey& k) const noexcept {
            size_t h = std::hash<const void*>{}(k.func);
            return h ^ (hash_utils::splitmix64(k.arg_pos) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2));
        }
    };
    struct BucketTag {
        MasterId master_id = 0;
        Rational offset;
    };
    struct FindBucket {
        std::vector<MasterId> masters;
        std::vector<uint32_t> triggers;
        std::vector<CCAppTerm*> apps;
    };
    struct RevBucket {
        std::vector<uint32_t> triggers;
        std::vector<CCAppTerm*> apps;
    };
    struct MasterEntry {
        FunctionSymbol* func = nullptr;
        uint32_t arg_pos = 0;
    };
    struct TriggerEntry {
        FunctionSymbol* func = nullptr;
        AppCallback cb;
    };
    struct RevTriggerEntry {
        MasterId master_id = 0;
        CCTerm* watched = nullptr;
        Rational extra_offset;
        AppCallback cb;
    };
    struct CompareEntry {
        CCTerm* a = nullptr;
        CCTerm* b = nullptr;
        CompareCallback cb;
        bool fired = false;
    };
    struct CongEntry {
        FunctionSymbol* func = nullptr;
        std::vector<CCTerm*> args;
        AppCallback cb;
    };
    struct UndoOp {
        enum Kind : uint8_t {
            UNJOIN_REV,
            UNJOIN_CMP,
            UNJOIN_CONG,
            UNFIRE_REV,
            UNFIRE_FIND,
            UNFIRE_CMP,
            UNFIRE_CONG,
            DROP_REP_REV_KEY,
        } kind = UNJOIN_REV;
        uint32_t id = 0;         // rep_id or trigger_id
        uint32_t old_trigs = 0;
        uint32_t old_apps = 0;
        uint64_t pair_key = 0;
        RevKey rev_key;
    };
    struct ScopeMark {
        size_t masters = 0;
        size_t find_triggers = 0;
        size_t rev_triggers = 0;
        size_t compare_triggers = 0;
        size_t cong_triggers = 0;
        size_t find_app_log = 0;
        size_t rev_app_log = 0;
        size_t find_trig_log = 0;
        size_t rev_trig_log = 0;
        size_t cmp_reg_log = 0;
        size_t cong_reg_log = 0;
        size_t master_log = 0;
        size_t rep_rev_key_log = 0;
    };

    FindBucket& ensure_find_bucket(FunctionSymbol* fn);
    void param_keys(CCTerm* arg, const Rational& extra_offset,
                    std::vector<std::pair<uint32_t, Rational>>& out) const;
    void install_app_on_master(MasterId mid, CCAppTerm* app,
                               std::vector<std::pair<uint32_t, CCAppTerm*>>& pending_rev);
    void fire_rev_pair(uint32_t trig_id, CCAppTerm* app,
                       std::vector<std::pair<uint32_t, CCAppTerm*>>& pending_rev);
    void fire_find_pair(uint32_t trig_id, CCAppTerm* app,
                        std::vector<std::pair<uint32_t, CCAppTerm*>>& pending_find);
    void fire_cong_pair(uint32_t cong_id, CCAppTerm* app,
                        std::vector<std::pair<uint32_t, CCAppTerm*>>& pending_cong);
    void flush_callbacks(const std::vector<std::pair<uint32_t, CCAppTerm*>>& pending_find,
                         const std::vector<std::pair<uint32_t, CCAppTerm*>>& pending_rev,
                         const std::vector<std::pair<uint32_t, CCAppTerm*>>& pending_cong,
                         const std::vector<uint32_t>& pending_cmp);
    static uint64_t make_pair_key(uint32_t trig_id, uint32_t app_id) noexcept {
        return (static_cast<uint64_t>(trig_id) << 32) | static_cast<uint64_t>(app_id);
    }

    CClosure& cc_;
    std::unordered_map<FunctionSymbol*, FindBucket> find_buckets_;
    std::unordered_map<MasterKey, MasterId, MasterKeyHash> master_map_;
    std::vector<MasterEntry> masters_;
    std::vector<TriggerEntry> find_triggers_;
    std::vector<RevTriggerEntry> rev_triggers_;
    std::unordered_map<RevKey, RevBucket, RevKeyHash> rev_buckets_;
    std::unordered_map<uint32_t, std::vector<BucketTag>> rep_rev_keys_;

    std::vector<CompareEntry> compare_triggers_;
    std::unordered_map<uint32_t, std::vector<uint32_t>> rep_compare_ids_;

    std::vector<CongEntry> cong_triggers_;
    std::unordered_map<uint32_t, std::vector<uint32_t>> rep_cong_ids_;

    // Scoped activation deduplication (cleared/unwound on undo_to & pop)
    std::unordered_set<uint64_t> fired_find_pairs_;
    std::unordered_set<uint64_t> fired_rev_pairs_;
    std::unordered_set<uint64_t> fired_cong_pairs_;

    // Exact LIFO undo trail for CC merges (within current assertion stack level)
    std::vector<UndoOp> undo_ops_;
    bool in_merge_ = false;

    // Assertion-stack push/pop logs (for clean O(delta) pop with zero dangling CCTerm pointers)
    std::vector<FunctionSymbol*> master_log_;
    std::vector<FunctionSymbol*> find_app_log_;
    std::vector<FunctionSymbol*> find_trig_log_;
    std::vector<RevKey> rev_app_log_;
    std::vector<RevKey> rev_trig_log_;
    std::vector<RevKey> rep_rev_key_log_;
    std::vector<uint32_t> cmp_reg_log_;
    std::vector<uint32_t> cong_reg_log_;
    std::vector<ScopeMark> scope_marks_;

    Stats stats_;
};

} // namespace smtinterpol
