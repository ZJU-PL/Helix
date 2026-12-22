#include "theory/cclosure/cc_triggers.hpp"
#include "theory/cclosure/cclosure.hpp"

#include <algorithm>
#include <cassert>

namespace helix {

CCTriggerNetwork::CCTriggerNetwork(CClosure& cc) : cc_(cc) {}

CCTriggerNetwork::FindBucket& CCTriggerNetwork::ensure_find_bucket(FunctionSymbol* fn) {
    auto [it, inserted] = find_buckets_.emplace(fn, FindBucket{});
    if (inserted) {
        // Lazily populate existing apps of `fn` once (zero cost for QF formulas).
        for (CCTerm* t : cc_.all_terms()) {
            if (!t || !t->is_app()) continue;
            CCAppTerm* app = t->as_app();
            if (app->func() == fn) {
                it->second.apps.push_back(app);
                find_app_log_.push_back(fn);
            }
        }
    }
    return it->second;
}

void CCTriggerNetwork::param_keys(CCTerm* arg, const Rational& extra_offset,
                                  std::vector<std::pair<uint32_t, Rational>>& out) const {
    out.clear();
    if (!arg) return;
    // Primary direct representative key (shifted only by caller's explicit extra_offset).
    uint32_t direct_rep = arg->rep()->id();
    out.emplace_back(direct_rep, extra_offset);
    // Offset-equality key (matching Java CCParameter / OffsettedCCTerm):
    // if `arg` is affine-equivalent to `base + off`, also register under `(base_rep, off + extra_offset)`.
    if (cc_.offset_equalities() && arg->affine_base && arg->affine_base != arg &&
        !arg->flat_term()->is_constant()) {
        uint32_t base_rep = arg->affine_base->rep()->id();
        Rational tot_off = arg->affine_offset.add(extra_offset);
        if (base_rep != direct_rep || tot_off != extra_offset) {
            out.emplace_back(base_rep, std::move(tot_off));
        }
    }
}

void CCTriggerNetwork::fire_find_pair(uint32_t trig_id, CCAppTerm* app,
                                      std::vector<std::pair<uint32_t, CCAppTerm*>>& pending_find) {
    uint64_t pk = make_pair_key(trig_id, app->id());
    if (!fired_find_pairs_.insert(pk).second) {
        ++stats_.dedup_skips;
        return;
    }
    if (in_merge_) undo_ops_.push_back({UndoOp::UNFIRE_FIND, 0, 0, 0, pk, {}});
    pending_find.emplace_back(trig_id, app);
}

void CCTriggerNetwork::fire_rev_pair(uint32_t trig_id, CCAppTerm* app,
                                     std::vector<std::pair<uint32_t, CCAppTerm*>>& pending_rev) {
    uint64_t pk = make_pair_key(trig_id, app->id());
    if (!fired_rev_pairs_.insert(pk).second) {
        ++stats_.dedup_skips;
        return;
    }
    if (in_merge_) undo_ops_.push_back({UndoOp::UNFIRE_REV, 0, 0, 0, pk, {}});
    pending_rev.emplace_back(trig_id, app);
}

void CCTriggerNetwork::fire_cong_pair(uint32_t cong_id, CCAppTerm* app,
                                      std::vector<std::pair<uint32_t, CCAppTerm*>>& pending_cong) {
    uint64_t pk = make_pair_key(cong_id, app->id());
    if (!fired_cong_pairs_.insert(pk).second) {
        ++stats_.dedup_skips;
        return;
    }
    if (in_merge_) undo_ops_.push_back({UndoOp::UNFIRE_CONG, 0, 0, 0, pk, {}});
    pending_cong.emplace_back(cong_id, app);
}

void CCTriggerNetwork::flush_callbacks(
    const std::vector<std::pair<uint32_t, CCAppTerm*>>& pending_find,
    const std::vector<std::pair<uint32_t, CCAppTerm*>>& pending_rev,
    const std::vector<std::pair<uint32_t, CCAppTerm*>>& pending_cong,
    const std::vector<uint32_t>& pending_cmp) {
    DPLLEngine& eng = cc_.engine();
    for (auto [tid, app] : pending_find) {
        if (eng.is_termination_requested()) return;
        if (tid < find_triggers_.size() && find_triggers_[tid].cb) {
            ++stats_.activations;
            find_triggers_[tid].cb(app);
        }
    }
    for (auto [tid, app] : pending_rev) {
        if (eng.is_termination_requested()) return;
        if (tid < rev_triggers_.size() && rev_triggers_[tid].cb) {
            ++stats_.activations;
            rev_triggers_[tid].cb(app);
        }
    }
    for (auto [cid, app] : pending_cong) {
        if (eng.is_termination_requested()) return;
        if (cid < cong_triggers_.size() && cong_triggers_[cid].cb) {
            ++stats_.activations;
            cong_triggers_[cid].cb(app);
        }
    }
    for (uint32_t cid : pending_cmp) {
        if (eng.is_termination_requested()) return;
        if (cid < compare_triggers_.size() && compare_triggers_[cid].cb) {
            ++stats_.activations;
            compare_triggers_[cid].cb();
        }
    }
}

void CCTriggerNetwork::install_app_on_master(
    MasterId mid, CCAppTerm* app,
    std::vector<std::pair<uint32_t, CCAppTerm*>>& pending_rev) {
    const MasterEntry& me = masters_[mid];
    if (!app || me.arg_pos >= app->num_args()) return;
    std::vector<std::pair<uint32_t, Rational>> keys;
    param_keys(app->arg(me.arg_pos), Rational::zero(), keys);
    for (const auto& [rep_id, off] : keys) {
        RevKey rk{mid, rep_id, off};
        auto [it, inserted] = rev_buckets_.emplace(rk, RevBucket{});
        if (inserted) {
            rep_rev_keys_[rep_id].push_back({mid, off});
            rep_rev_key_log_.push_back(rk);
        }
        it->second.apps.push_back(app);
        rev_app_log_.push_back(rk);
        for (uint32_t tid : it->second.triggers) {
            fire_rev_pair(tid, app, pending_rev);
        }
    }
}

uint32_t CCTriggerNetwork::add_find_trigger(FunctionSymbol* fn, AppCallback cb) {
    if (!fn) return UINT32_MAX;
    uint32_t tid = static_cast<uint32_t>(find_triggers_.size());
    find_triggers_.push_back({fn, std::move(cb)});
    ++stats_.find_triggers;

    FindBucket& fb = ensure_find_bucket(fn);
    fb.triggers.push_back(tid);
    find_trig_log_.push_back(fn);

    std::vector<std::pair<uint32_t, CCAppTerm*>> pending_find;
    for (CCAppTerm* app : fb.apps) {
        fire_find_pair(tid, app, pending_find);
    }
    flush_callbacks(pending_find, {}, {}, {});
    return tid;
}

CCTriggerNetwork::MasterId CCTriggerNetwork::get_or_create_master(FunctionSymbol* fn, uint32_t arg_pos) {
    MasterKey mk{fn, arg_pos};
    if (auto it = master_map_.find(mk); it != master_map_.end()) {
        return it->second;
    }
    MasterId mid = static_cast<MasterId>(masters_.size());
    masters_.push_back({fn, arg_pos});
    master_map_.emplace(mk, mid);
    master_log_.push_back(fn);
    ++stats_.masters;

    FindBucket& fb = ensure_find_bucket(fn);
    fb.masters.push_back(mid);

    std::vector<std::pair<uint32_t, CCAppTerm*>> pending_rev;
    for (CCAppTerm* app : fb.apps) {
        install_app_on_master(mid, app, pending_rev);
    }
    flush_callbacks({}, pending_rev, {}, {});
    return mid;
}

uint32_t CCTriggerNetwork::add_reverse_trigger(FunctionSymbol* fn, uint32_t arg_pos,
                                               CCTerm* watched_term,
                                               const Rational& extra_offset,
                                               AppCallback cb) {
    if (!fn || !watched_term) return UINT32_MAX;
    MasterId mid = get_or_create_master(fn, arg_pos);
    uint32_t tid = static_cast<uint32_t>(rev_triggers_.size());
    rev_triggers_.push_back({mid, watched_term, extra_offset, std::move(cb)});
    ++stats_.rev_triggers;

    std::vector<std::pair<uint32_t, Rational>> keys;
    param_keys(watched_term, extra_offset, keys);
    std::vector<std::pair<uint32_t, CCAppTerm*>> pending_rev;
    for (const auto& [rep_id, off] : keys) {
        RevKey rk{mid, rep_id, off};
        auto [it, inserted] = rev_buckets_.emplace(rk, RevBucket{});
        if (inserted) {
            rep_rev_keys_[rep_id].push_back({mid, off});
            rep_rev_key_log_.push_back(rk);
        }
        it->second.triggers.push_back(tid);
        rev_trig_log_.push_back(rk);
        for (CCAppTerm* app : it->second.apps) {
            fire_rev_pair(tid, app, pending_rev);
        }
    }
    flush_callbacks({}, pending_rev, {}, {});
    return tid;
}

uint32_t CCTriggerNetwork::add_dt_reverse_trigger(FunctionSymbol* fn, uint32_t arg_pos,
                                                  CCTerm* dt_term, AppCallback cb) {
    return add_reverse_trigger(fn, arg_pos, dt_term, Rational::zero(), std::move(cb));
}

uint32_t CCTriggerNetwork::add_compare_trigger(CCTerm* a, CCTerm* b, CompareCallback cb) {
    if (!a || !b) return UINT32_MAX;
    uint32_t cid = static_cast<uint32_t>(compare_triggers_.size());
    compare_triggers_.push_back({a, b, std::move(cb), false});
    ++stats_.compare_triggers;

    if (a->rep() == b->rep()) {
        compare_triggers_[cid].fired = true;
        if (in_merge_) undo_ops_.push_back({UndoOp::UNFIRE_CMP, cid, 0, 0, 0, {}});
        flush_callbacks({}, {}, {}, {cid});
        return cid;
    }
    uint32_t ra = a->rep()->id();
    uint32_t rb = b->rep()->id();
    rep_compare_ids_[ra].push_back(cid);
    cmp_reg_log_.push_back(ra);
    rep_compare_ids_[rb].push_back(cid);
    cmp_reg_log_.push_back(rb);
    return cid;
}

uint32_t CCTriggerNetwork::add_congruence_trigger(FunctionSymbol* fn, std::vector<CCTerm*> args,
                                                  AppCallback cb) {
    if (!fn) return UINT32_MAX;
    uint32_t cid = static_cast<uint32_t>(cong_triggers_.size());
    cong_triggers_.push_back({fn, std::move(args), std::move(cb)});
    ++stats_.congruence_triggers;

    FindBucket& fb = ensure_find_bucket(fn);
    std::vector<uint32_t> seen_reps;
    for (CCTerm* arg : cong_triggers_[cid].args) {
        if (!arg) continue;
        uint32_t rid = arg->rep()->id();
        if (std::find(seen_reps.begin(), seen_reps.end(), rid) == seen_reps.end()) {
            seen_reps.push_back(rid);
            rep_cong_ids_[rid].push_back(cid);
            cong_reg_log_.push_back(rid);
        }
    }
    std::vector<std::pair<uint32_t, CCAppTerm*>> pending_cong;
    const auto& cargs = cong_triggers_[cid].args;
    for (CCAppTerm* app : fb.apps) {
        if (app->num_args() != cargs.size()) continue;
        bool match = true;
        for (size_t i = 0; i < cargs.size(); ++i) {
            if (!cargs[i] || app->arg(i)->rep() != cargs[i]->rep()) {
                match = false;
                break;
            }
        }
        if (match) fire_cong_pair(cid, app, pending_cong);
    }
    flush_callbacks({}, {}, pending_cong, {});
    return cid;
}

void CCTriggerNetwork::on_app_term(CCAppTerm* app) {
    if (!app || !app->func()) return;
    auto fbit = find_buckets_.find(app->func());
    if (fbit == find_buckets_.end()) return; // Lazy: zero cost when no trigger watches `fn`.
    FindBucket& fb = fbit->second;
    fb.apps.push_back(app);
    find_app_log_.push_back(app->func());

    std::vector<std::pair<uint32_t, CCAppTerm*>> pending_find;
    std::vector<std::pair<uint32_t, CCAppTerm*>> pending_rev;
    std::vector<std::pair<uint32_t, CCAppTerm*>> pending_cong;
    for (uint32_t tid : fb.triggers) {
        fire_find_pair(tid, app, pending_find);
    }
    for (MasterId mid : fb.masters) {
        install_app_on_master(mid, app, pending_rev);
    }
    if (!cong_triggers_.empty()) {
        for (uint32_t cid = 0; cid < cong_triggers_.size(); ++cid) {
            const auto& ce = cong_triggers_[cid];
            if (ce.func != app->func() || ce.args.size() != app->num_args()) continue;
            bool match = true;
            for (size_t i = 0; i < ce.args.size(); ++i) {
                if (!ce.args[i] || app->arg(i)->rep() != ce.args[i]->rep()) {
                    match = false;
                    break;
                }
            }
            if (match) fire_cong_pair(cid, app, pending_cong);
        }
    }
    flush_callbacks(pending_find, pending_rev, pending_cong, {});
}

void CCTriggerNetwork::on_merge(CCTerm* old_rep, CCTerm* new_rep) {
    if (!old_rep || !new_rep || old_rep == new_rep || !has_triggers()) return;
    const uint32_t oid = old_rep->id();
    const uint32_t nid = new_rep->id();
    in_merge_ = true;

    std::vector<std::pair<uint32_t, CCAppTerm*>> pending_rev;
    std::vector<std::pair<uint32_t, CCAppTerm*>> pending_cong;
    std::vector<uint32_t> pending_cmp;

    // 1. ReverseTriggerTrigger merge: move active (master, offset) buckets from old_rep into new_rep.
    DPLLEngine& eng = cc_.engine();
    bool stop = eng.is_termination_requested();
    uint32_t pair_checks = 0;
    if (auto oit = rep_rev_keys_.find(oid); oit != rep_rev_keys_.end()) {
        // Copy tag list because inserting into rep_rev_keys_ could rehash the outer map.
        std::vector<BucketTag> tags = oit->second;
        for (const BucketTag& tag : tags) {
            ++stats_.merge_bucket_steps;
            RevKey ok{tag.master_id, oid, tag.offset};
            auto obit = rev_buckets_.find(ok);
            if (obit == rev_buckets_.end()) continue;
            // Snapshot old lists before touching rev_buckets_ (avoid rehash invalidation).
            const std::vector<uint32_t> old_trigs = obit->second.triggers;
            const std::vector<CCAppTerm*> old_apps = obit->second.apps;
            if (old_trigs.empty() && old_apps.empty()) continue;

            RevKey nk{tag.master_id, nid, tag.offset};
            auto [nbit, inserted] = rev_buckets_.emplace(nk, RevBucket{});
            if (inserted) {
                rep_rev_keys_[nid].push_back(tag);
                undo_ops_.push_back({UndoOp::DROP_REP_REV_KEY, nid, 0, 0, 0, nk});
            }
            RevBucket& dst = nbit->second;
            const uint32_t dst_old_trigs = static_cast<uint32_t>(dst.triggers.size());
            const uint32_t dst_old_apps = static_cast<uint32_t>(dst.apps.size());

            // Cross-activate old triggers x new apps, and new triggers x old apps
            if (!stop) {
                for (uint32_t tid : old_trigs) {
                    for (uint32_t ai = 0; ai < dst_old_apps; ++ai) {
                        if ((++pair_checks & 1023u) == 0 && eng.is_termination_requested()) {
                            stop = true;
                            break;
                        }
                        fire_rev_pair(tid, dst.apps[ai], pending_rev);
                    }
                    if (stop) break;
                }
            }
            if (!stop) {
                for (uint32_t ti = 0; ti < dst_old_trigs; ++ti) {
                    for (CCAppTerm* app : old_apps) {
                        if ((++pair_checks & 1023u) == 0 && eng.is_termination_requested()) {
                            stop = true;
                            break;
                        }
                        fire_rev_pair(dst.triggers[ti], app, pending_rev);
                    }
                    if (stop) break;
                }
            }

            // Append old bucket contents into dst (leave old bucket untouched for O(1) LIFO undo!).
            dst.triggers.insert(dst.triggers.end(), old_trigs.begin(), old_trigs.end());
            dst.apps.insert(dst.apps.end(), old_apps.begin(), old_apps.end());
            undo_ops_.push_back({UndoOp::UNJOIN_REV, 0, dst_old_trigs, dst_old_apps, 0, nk});
        }
    }

    // 2. CompareTrigger merge: move triggers on old_rep to new_rep and fire when endpoints collide.
    if (auto cit = rep_compare_ids_.find(oid); cit != rep_compare_ids_.end()) {
        std::vector<uint32_t> oids = cit->second;
        auto& dst = rep_compare_ids_[nid];
        uint32_t old_sz = static_cast<uint32_t>(dst.size());
        for (uint32_t cid : oids) {
            dst.push_back(cid);
            CompareEntry& ce = compare_triggers_[cid];
            if (!ce.fired && ce.a->rep() == ce.b->rep()) {
                ce.fired = true;
                undo_ops_.push_back({UndoOp::UNFIRE_CMP, cid, 0, 0, 0, {}});
                pending_cmp.push_back(cid);
            }
        }
        undo_ops_.push_back({UndoOp::UNJOIN_CMP, nid, old_sz, 0, 0, {}});
    }

    // 3. CongruenceTrigger merge: move triggers watching old_rep to new_rep and re-check live apps.
    if (auto git = rep_cong_ids_.find(oid); git != rep_cong_ids_.end()) {
        std::vector<uint32_t> oids = git->second;
        auto& dst = rep_cong_ids_[nid];
        uint32_t old_sz = static_cast<uint32_t>(dst.size());
        for (uint32_t cid : oids) {
            dst.push_back(cid);
            const CongEntry& ce = cong_triggers_[cid];
            auto fbit = find_buckets_.find(ce.func);
            if (fbit == find_buckets_.end()) continue;
            for (CCAppTerm* app : fbit->second.apps) {
                if (app->num_args() != ce.args.size()) continue;
                bool match = true;
                for (size_t i = 0; i < ce.args.size(); ++i) {
                    if (!ce.args[i] || app->arg(i)->rep() != ce.args[i]->rep()) {
                        match = false;
                        break;
                    }
                }
                if (match) fire_cong_pair(cid, app, pending_cong);
            }
        }
        undo_ops_.push_back({UndoOp::UNJOIN_CONG, nid, old_sz, 0, 0, {}});
    }

    in_merge_ = false;
    flush_callbacks({}, pending_rev, pending_cong, pending_cmp);
}

void CCTriggerNetwork::undo_to(size_t mark) {
    while (undo_ops_.size() > mark) {
        UndoOp op = std::move(undo_ops_.back());
        undo_ops_.pop_back();
        ++stats_.undo_ops;
        switch (op.kind) {
            case UndoOp::UNJOIN_REV: {
                if (auto it = rev_buckets_.find(op.rev_key); it != rev_buckets_.end()) {
                    it->second.triggers.resize(op.old_trigs);
                    it->second.apps.resize(op.old_apps);
                }
                break;
            }
            case UndoOp::DROP_REP_REV_KEY: {
                rev_buckets_.erase(op.rev_key);
                if (auto it = rep_rev_keys_.find(op.id); it != rep_rev_keys_.end()) {
                    if (!it->second.empty()) it->second.pop_back();
                    if (it->second.empty()) rep_rev_keys_.erase(it);
                }
                break;
            }
            case UndoOp::UNJOIN_CMP: {
                if (auto it = rep_compare_ids_.find(op.id); it != rep_compare_ids_.end()) {
                    it->second.resize(op.old_trigs);
                    if (it->second.empty()) rep_compare_ids_.erase(it);
                }
                break;
            }
            case UndoOp::UNJOIN_CONG: {
                if (auto it = rep_cong_ids_.find(op.id); it != rep_cong_ids_.end()) {
                    it->second.resize(op.old_trigs);
                    if (it->second.empty()) rep_cong_ids_.erase(it);
                }
                break;
            }
            case UndoOp::UNFIRE_REV:
                fired_rev_pairs_.erase(op.pair_key);
                break;
            case UndoOp::UNFIRE_FIND:
                fired_find_pairs_.erase(op.pair_key);
                break;
            case UndoOp::UNFIRE_CONG:
                fired_cong_pairs_.erase(op.pair_key);
                break;
            case UndoOp::UNFIRE_CMP:
                if (op.id < compare_triggers_.size()) compare_triggers_[op.id].fired = false;
                break;
        }
    }
}

void CCTriggerNetwork::push() {
    scope_marks_.push_back({
        masters_.size(),
        find_triggers_.size(),
        rev_triggers_.size(),
        compare_triggers_.size(),
        cong_triggers_.size(),
        find_app_log_.size(),
        rev_app_log_.size(),
        find_trig_log_.size(),
        rev_trig_log_.size(),
        cmp_reg_log_.size(),
        cong_reg_log_.size(),
        master_log_.size(),
        rep_rev_key_log_.size(),
    });
}

void CCTriggerNetwork::pop() {
    if (scope_marks_.empty()) {
        clear();
        return;
    }
    // CClosure::pop() calls backtrack_all() before popping trigger scopes, so undo_ops_ is empty.
    assert(undo_ops_.empty());
    ScopeMark m = scope_marks_.back();
    scope_marks_.pop_back();

    while (rev_app_log_.size() > m.rev_app_log) {
        RevKey rk = rev_app_log_.back();
        rev_app_log_.pop_back();
        if (auto it = rev_buckets_.find(rk); it != rev_buckets_.end()) {
            if (!it->second.apps.empty()) it->second.apps.pop_back();
        }
    }
    while (rev_trig_log_.size() > m.rev_trig_log) {
        RevKey rk = rev_trig_log_.back();
        rev_trig_log_.pop_back();
        if (auto it = rev_buckets_.find(rk); it != rev_buckets_.end()) {
            if (!it->second.triggers.empty()) it->second.triggers.pop_back();
        }
    }
    while (rep_rev_key_log_.size() > m.rep_rev_key_log) {
        RevKey rk = rep_rev_key_log_.back();
        rep_rev_key_log_.pop_back();
        rev_buckets_.erase(rk);
        if (auto rit = rep_rev_keys_.find(rk.rep_id); rit != rep_rev_keys_.end()) {
            if (!rit->second.empty()) rit->second.pop_back();
            if (rit->second.empty()) rep_rev_keys_.erase(rit);
        }
    }
    while (find_app_log_.size() > m.find_app_log) {
        FunctionSymbol* fn = find_app_log_.back();
        find_app_log_.pop_back();
        if (auto it = find_buckets_.find(fn); it != find_buckets_.end()) {
            if (!it->second.apps.empty()) it->second.apps.pop_back();
        }
    }
    while (find_trig_log_.size() > m.find_trig_log) {
        FunctionSymbol* fn = find_trig_log_.back();
        find_trig_log_.pop_back();
        if (auto it = find_buckets_.find(fn); it != find_buckets_.end()) {
            if (!it->second.triggers.empty()) it->second.triggers.pop_back();
        }
    }
    while (master_log_.size() > m.master_log) {
        FunctionSymbol* fn = master_log_.back();
        master_log_.pop_back();
        if (auto it = find_buckets_.find(fn); it != find_buckets_.end()) {
            if (!it->second.masters.empty()) it->second.masters.pop_back();
        }
    }
    while (masters_.size() > m.masters) {
        MasterEntry me = masters_.back();
        masters_.pop_back();
        master_map_.erase({me.func, me.arg_pos});
    }
    while (cmp_reg_log_.size() > m.cmp_reg_log) {
        uint32_t rid = cmp_reg_log_.back();
        cmp_reg_log_.pop_back();
        if (auto it = rep_compare_ids_.find(rid); it != rep_compare_ids_.end()) {
            if (!it->second.empty()) it->second.pop_back();
            if (it->second.empty()) rep_compare_ids_.erase(it);
        }
    }
    while (cong_reg_log_.size() > m.cong_reg_log) {
        uint32_t rid = cong_reg_log_.back();
        cong_reg_log_.pop_back();
        if (auto it = rep_cong_ids_.find(rid); it != rep_cong_ids_.end()) {
            if (!it->second.empty()) it->second.pop_back();
            if (it->second.empty()) rep_cong_ids_.erase(it);
        }
    }
    find_triggers_.resize(m.find_triggers);
    rev_triggers_.resize(m.rev_triggers);
    compare_triggers_.resize(m.compare_triggers);
    cong_triggers_.resize(m.cong_triggers);

    // Drop dedup entries referencing popped triggers (simple conservative clear when triggers shrank).
    if (!fired_find_pairs_.empty()) fired_find_pairs_.clear();
    if (!fired_rev_pairs_.empty()) fired_rev_pairs_.clear();
    if (!fired_cong_pairs_.empty()) fired_cong_pairs_.clear();
}

void CCTriggerNetwork::clear() {
    undo_ops_.clear();
    find_buckets_.clear();
    master_map_.clear();
    masters_.clear();
    find_triggers_.clear();
    rev_triggers_.clear();
    rev_buckets_.clear();
    rep_rev_keys_.clear();
    compare_triggers_.clear();
    rep_compare_ids_.clear();
    cong_triggers_.clear();
    rep_cong_ids_.clear();
    fired_find_pairs_.clear();
    fired_rev_pairs_.clear();
    fired_cong_pairs_.clear();
    master_log_.clear();
    find_app_log_.clear();
    find_trig_log_.clear();
    rev_app_log_.clear();
    rev_trig_log_.clear();
    rep_rev_key_log_.clear();
    cmp_reg_log_.clear();
    cong_reg_log_.clear();
    scope_marks_.clear();
}

} // namespace helix
