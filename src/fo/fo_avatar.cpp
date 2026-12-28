#include "fo/fo_avatar.hpp"

#include <algorithm>
#include <numeric>
#include <sstream>

namespace helix::fo {

namespace {

int fo_cadical_timeout_cb(void* state) {
    auto* th = static_cast<TimeoutHandler*>(state);
    return (th && th->is_termination_requested()) ? 1 : 0;
}

struct LitUF {
    std::vector<uint32_t> p;
    explicit LitUF(size_t n) : p(n) { std::iota(p.begin(), p.end(), 0u); }
    uint32_t find(uint32_t x) {
        while (p[x] != x) {
            p[x] = p[p[x]];
            x = p[x];
        }
        return x;
    }
    void unite(uint32_t a, uint32_t b) {
        a = find(a);
        b = find(b);
        if (a != b) p[b] = a;
    }
};

std::string canonical_lits_key(const std::vector<FoLit>& lits) {
    std::ostringstream os;
    for (const FoLit& l : lits) {
        os << (l.positive ? '+' : '-') << (l.is_eq ? 'E' : 'P')
           << l.lhs << ':' << l.rhs << ';';
    }
    return os.str();
}

} // namespace

void FoAvatar::set_timeout(TimeoutHandler* timeout) {
    if (timeout) {
        sat_.set_terminate(timeout, fo_cadical_timeout_cb);
    }
}

bool FoAvatar::is_comp_active(uint32_t comp_id) const noexcept {
    int32_t v = static_cast<int32_t>(comp_id >> 1);
    if (v <= 0 || static_cast<size_t>(v) >= var_val_.size()) return false;
    int8_t val = var_val_[v];
    if (val == 0) return false;
    return (comp_id & 1u) ? (val < 0) : (val > 0);
}

bool FoAvatar::all_active(const std::vector<uint32_t>& splits) const noexcept {
    for (uint32_t cid : splits) {
        if (!is_comp_active(cid)) return false;
    }
    return true;
}

uint32_t FoAvatar::intern_component(FoTermArena& arena, std::vector<FoLit> comp) {
    normalize_clause_lits(arena, comp);

    // Check if single ground literal -> share SAT variable between `A` and `¬A`!
    bool is_single_ground = false;
    bool is_neg_ground = false;
    std::string key;
    if (comp.size() == 1) {
        const FoLit& l = comp[0];
        bool g = arena.is_ground(l.lhs) && (!l.is_eq || arena.is_ground(l.rhs));
        if (g) {
            is_single_ground = true;
            is_neg_ground = !l.positive;
            FoLit pos_l = l;
            pos_l.positive = true;
            std::vector<FoLit> pos_vec{pos_l};
            key = "G:" + canonical_lits_key(pos_vec);
        }
    }
    if (!is_single_ground) {
        key = "C:" + canonical_lits_key(comp);
    }

    int32_t svar = 0;
    auto it = comp_key_to_var_.find(key);
    if (it != comp_key_to_var_.end()) {
        svar = it->second;
    } else {
        svar = sat_.new_var();
        comp_key_to_var_[key] = svar;
        if (static_cast<size_t>(svar) >= var_val_.size()) {
            var_val_.resize(static_cast<size_t>(svar) + 1, 0);
        }
        // Bias CaDiCaL toward negative ground literals and away from heavy non-ground components.
        if (is_single_ground) {
            sat_.set_phase(-svar);
            // If an unconditional unit ground fact for this exact atom was already derived,
            // assert it at SAT decision level 0 immediately!
            if (auto fit = unit_ground_facts_.find(key); fit != unit_ground_facts_.end()) {
                sat_.add(fit->second > 0 ? svar : -svar);
                sat_.add(0);
            }
        } else if (comp.size() >= 2) {
            sat_.set_phase(-svar);
        }
    }

    uint32_t cid = (static_cast<uint32_t>(svar) << 1) | (is_neg_ground ? 1u : 0u);
    if (comp_lits_.find(cid) == comp_lits_.end()) {
        comp_lits_[cid] = std::move(comp);
        known_comps_.push_back(cid);
    }
    return cid;
}

bool FoAvatar::sync_sat_model(SplitOutcome& out) {
    int res = sat_.solve();
    if (res == 20) {
        out.sat_unsat = true;
        return false;
    }
    if (res != 10) {
        // Interrupted / timeout
        return false;
    }

    const int32_t nvars = sat_.num_vars();
    if (static_cast<size_t>(nvars + 1) > var_val_.size()) {
        var_val_.resize(static_cast<size_t>(nvars + 1), 0);
    }

    for (uint32_t cid : known_comps_) {
        bool was_act = (active_comps_.count(cid) != 0);
        int32_t v = static_cast<int32_t>(cid >> 1);
        int8_t nv = (sat_.value(v) > 0) ? 1 : -1;
        bool now_act = (cid & 1u) ? (nv < 0) : (nv > 0);
        if (was_act && !now_act) {
            active_comps_.erase(cid);
            out.removed_comps.push_back(cid);
            out.model_changed = true;
        } else if (!was_act && now_act) {
            active_comps_.insert(cid);
            out.added_comps.push_back(cid);
            out.model_changed = true;
        }
    }
    for (int32_t v = 1; v <= nvars; ++v) {
        var_val_[v] = (sat_.value(v) > 0) ? 1 : -1;
    }
    model_initialized_ = true;
    return true;
}

FoAvatar::SplitOutcome FoAvatar::try_split(FoTermArena& arena,
                                           const std::vector<FoLit>& lits,
                                           const std::vector<uint32_t>& parent_splits) {
    SplitOutcome out;
    const size_t nl = lits.size();
    if (nl < 2) return out;

    // Partition literals into variable-disjoint connected components.
    LitUF uf(nl);
    std::unordered_map<FoTermId, uint32_t> var_owner;
    std::vector<FoTermId> tmp_vars;
    for (size_t i = 0; i < nl; ++i) {
        tmp_vars.clear();
        arena.collect_vars(lits[i].lhs, tmp_vars);
        if (lits[i].is_eq) arena.collect_vars(lits[i].rhs, tmp_vars);
        for (FoTermId v : tmp_vars) {
            auto it = var_owner.find(v);
            if (it == var_owner.end()) {
                var_owner[v] = static_cast<uint32_t>(i);
            } else {
                uf.unite(it->second, static_cast<uint32_t>(i));
            }
        }
    }

    // Group literals by UF root.
    std::unordered_map<uint32_t, std::vector<FoLit>> groups;
    for (size_t i = 0; i < nl; ++i) {
        groups[uf.find(static_cast<uint32_t>(i))].push_back(lits[i]);
    }
    if (groups.size() < 2) return out;

    out.did_split = true;
    ++num_splits_;

    // Intern each component and build SAT clause: `(∨_{a ∈ parent_splits} -sat_lit(a)) ∨ (∨_j sat_lit(cid_j))`.
    std::vector<uint32_t> cids;
    cids.reserve(groups.size());
    for (auto& [_, glits] : groups) {
        cids.push_back(intern_component(arena, std::move(glits)));
    }

    // Check if the SAT clause is already satisfied in the current SAT model (avoid unnecessary solve!).
    bool already_sat = model_initialized_;
    if (already_sat) {
        bool clause_true = false;
        for (uint32_t a : parent_splits) {
            if (!is_comp_active(a)) { clause_true = true; break; }
        }
        if (!clause_true) {
            for (uint32_t cid : cids) {
                if (is_comp_active(cid)) { clause_true = true; break; }
            }
        }
        already_sat = clause_true;
    }

    for (uint32_t a : parent_splits) {
        sat_.add(-comp_to_sat_lit(a));
    }
    for (uint32_t cid : cids) {
        sat_.add(comp_to_sat_lit(cid));
    }
    sat_.add(0);

    // Check if any newly interned component has unset var_val_ or clause isn't satisfied yet.
    bool any_unset = false;
    for (uint32_t cid : cids) {
        int32_t v = static_cast<int32_t>(cid >> 1);
        if (static_cast<size_t>(v) >= var_val_.size() || var_val_[v] == 0) {
            any_unset = true;
            break;
        }
    }

    if (!already_sat || any_unset) {
        sync_sat_model(out);
    } else {
        // Even when the SAT model didn't need to change, a newly interned opposite-polarity ground twin
        // (e.g. `¬P(a)` when `P(a)` was already false) may be active in the existing model and MUST be emitted!
        for (uint32_t cid : cids) {
            if (is_comp_active(cid) && active_comps_.insert(cid).second) {
                out.added_comps.push_back(cid);
                out.model_changed = true;
            }
        }
    }
    return out;
}

FoAvatar::SplitOutcome FoAvatar::propagate_unit_ground(FoTermArena& arena,
                                                       const FoLit& lit,
                                                       const std::vector<uint32_t>& parent_splits) {
    SplitOutcome out;
    if (!arena.is_ground(lit.lhs) || (lit.is_eq && !arena.is_ground(lit.rhs))) {
        return out;
    }
    FoLit pos_l = lit;
    pos_l.positive = true;
    orient_lit(arena, pos_l);
    std::vector<FoLit> pos_vec{pos_l};
    std::string key = "G:" + canonical_lits_key(pos_vec);
    if (parent_splits.empty()) {
        int8_t pol_sign = lit.positive ? 1 : -1;
        auto [fit, inserted] = unit_ground_facts_.emplace(key, pol_sign);
        if (!inserted && fit->second != pol_sign) {
            // Direct ground unit contradiction `A` and `¬A`!
            out.sat_unsat = true;
            return out;
        }
    }
    auto it = comp_key_to_var_.find(key);
    if (it == comp_key_to_var_.end()) return out;

    const int32_t svar = it->second;
    const uint32_t unit_cid = (static_cast<uint32_t>(svar) << 1) | (lit.positive ? 0u : 1u);
    if (std::binary_search(parent_splits.begin(), parent_splits.end(), unit_cid)) {
        return out; // Tautological `unit_cid => unit_cid`
    }

    bool already_sat = model_initialized_;
    if (already_sat) {
        bool clause_true = is_comp_active(unit_cid);
        if (!clause_true) {
            for (uint32_t a : parent_splits) {
                if (!is_comp_active(a)) { clause_true = true; break; }
            }
        }
        already_sat = clause_true;
    }

    for (uint32_t a : parent_splits) {
        sat_.add(-comp_to_sat_lit(a));
    }
    sat_.add(comp_to_sat_lit(unit_cid));
    sat_.add(0);

    if (!already_sat) {
        ++num_sat_conflicts_;
        sync_sat_model(out);
    }
    return out;
}

FoAvatar::SplitOutcome FoAvatar::handle_empty_clause(const std::vector<uint32_t>& splits) {
    SplitOutcome out;
    if (splits.empty()) {
        out.sat_unsat = true;
        return out;
    }
    ++num_sat_conflicts_;
    for (uint32_t a : splits) {
        sat_.add(-comp_to_sat_lit(a));
    }
    sat_.add(0);
    sync_sat_model(out);
    return out;
}

} // namespace helix::fo
