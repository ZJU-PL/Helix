#include "model/model.hpp"
#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "proof/model_prover.hpp"

#include <sstream>
#include <unordered_set>

namespace helix {

ModelBuilder::ModelBuilder(Theory& theory, DPLLEngine& engine, CClosure& cc,
                           LinArSolve& linar, Clausifier& clausifier, bool partial)
    : th_(theory), engine_(engine), cc_(cc), linar_(linar),
      clausifier_(clausifier), partial_(partial) {}

Term* ModelBuilder::get_default_value(Sort* sort) {
    Sort* rs = sort->real_sort();
    if (rs->is_bool_sort()) return th_.false_term();
    if (rs->is_int_sort()) return th_.numeral(0, rs);
    if (rs->is_real_sort()) return th_.constant(Rational::zero(), rs);
    if (rs->is_bitvec_sort()) return th_.bitvec_const(BigInt(0), rs->bitvec_width());
    if (rs->is_finite_field_sort()) return th_.ff_const(BigInt(0), rs->ff_order());
    if (rs->is_array_sort()) {
        Term* elem = get_default_value(rs->args()[1]);
        FunctionSymbol* cf = th_.get_const_array_fun(rs);
        return th_.term(cf, elem);
    }
    if (rs->is_datatype_sort()) {
        // Pick a non-recursive constructor if available
        const auto& ctors = rs->symbol()->dt_constructors();
        for (const auto& c : ctors) {
            if (c.selector_sorts.empty()) {
                FunctionSymbol* cf = th_.get_function_with_result(c.name, {}, rs, {});
                return th_.term(cf);
            }
        }
        if (!ctors.empty()) {
            const auto& c = ctors[0];
            std::vector<Term*> args;
            std::vector<Sort*> ss;
            for (Sort* s : c.selector_sorts) {
                Sort* ms = s->map_sort(rs->args())->real_sort();
                ss.push_back(ms);
                args.push_back(get_default_value(ms));
            }
            FunctionSymbol* cf = th_.get_function_with_result(c.name, {}, rs, ss);
            return th_.term(cf, args);
        }
    }
    // Uninterpreted sort: return @0
    FunctionSymbol* mv = th_.get_or_create_model_value("@0", rs);
    return th_.term(mv);
}

Term* ModelBuilder::build_dt_value(CCTerm* rep, std::unordered_set<CCTerm*>& visiting) {
    if (auto it = class_vals_.find(rep); it != class_vals_.end()) return it->second;
    if (!visiting.insert(rep).second) return get_default_value(rep->sort());
    for (CCTerm* m : rep->members) {
        if (m->is_app() && m->as_app()->func()->is_constructor()) {
            CCAppTerm* app = m->as_app();
            std::vector<Term*> args;
            args.reserve(app->num_args());
            for (CCTerm* a : app->args()) {
                CCTerm* ar = a->rep();
                Term* av = ar->sort()->is_datatype_sort()
                    ? build_dt_value(ar, visiting)
                    : get_class_value(ar);
                args.push_back(av);
            }
            Term* v = th_.term(app->func(), args);
            class_vals_[rep] = v;
            visiting.erase(rep);
            return v;
        }
    }
    visiting.erase(rep);
    Term* v = get_default_value(rep->sort());
    class_vals_[rep] = v;
    return v;
}

static size_t array_sort_depth(Sort* s) {
    if (!s) return 0;
    Sort* rs = s->real_sort();
    if (!rs->is_array_sort()) return 0;
    size_t kd = array_sort_depth(rs->args()[0]);
    size_t vd = array_sort_depth(rs->args()[1]);
    return 1 + (kd > vd ? kd : vd);
}

static void collect_store_indices(Term* arr, std::unordered_set<Term*>& out) {
    while (arr && arr->is_application()) {
        auto* aa = arr->as_app();
        if (aa->function()->name() != smtlib::STORE) break;
        out.insert(aa->param(1));
        arr = aa->param(0);
    }
}

Term* ModelBuilder::canonical_store(Term* base, Term* idx, Term* val) {
    Sort* rs = base->sort()->real_sort();
    std::vector<std::pair<Term*, Term*>> entries;
    entries.emplace_back(idx, val);
    Term* cur = base;
    while (cur->is_application() && cur->as_app()->function()->name() == smtlib::STORE) {
        auto* sa = cur->as_app();
        Term* si = sa->param(1);
        Term* sv = sa->param(2);
        bool seen = false;
        for (const auto& [k, _] : entries) {
            if (k == si) { seen = true; break; }
        }
        if (!seen) entries.emplace_back(si, sv);
        cur = sa->param(0);
    }
    Term* base_default = nullptr;
    if (cur->is_application() && cur->as_app()->function()->name() == smtlib::CONST_SYM) {
        base_default = cur->as_app()->param(0);
    }
    std::vector<std::pair<Term*, Term*>> filtered;
    for (auto& [k, v] : entries) {
        if (base_default && v == base_default) continue;
        filtered.emplace_back(k, v);
    }
    std::sort(filtered.begin(), filtered.end(), [](const auto& a, const auto& b) {
        return a.first->to_string() < b.first->to_string();
    });
    FunctionSymbol* store_f = th_.get_store_fun(rs);
    Term* res = cur;
    for (auto& [k, v] : filtered) {
        res = th_.term(store_f, res, k, v);
    }
    return res;
}

Term* ModelBuilder::pick_distinct_value(Sort* sort, Term* avoid) {
    Sort* rs = sort->real_sort();
    if (rs->is_bool_sort()) {
        return avoid == th_.true_term() ? th_.false_term() : th_.true_term();
    }
    if (rs->is_int_sort()) {
        Term* z = th_.numeral(0, rs);
        return avoid == z ? th_.numeral(1, rs) : z;
    }
    if (rs->is_real_sort()) {
        Term* z = th_.constant(Rational::zero(), rs);
        return avoid == z ? th_.constant(Rational::one(), rs) : z;
    }
    if (rs->is_bitvec_sort()) {
        uint32_t w = rs->bitvec_width();
        Term* z = th_.bitvec_const(BigInt(0), w);
        return avoid == z ? th_.bitvec_const(BigInt(1), w) : z;
    }
    if (rs->is_finite_field_sort()) {
        BigInt order = rs->ff_order();
        Term* z = th_.ff_const(BigInt(0), order);
        return avoid == z ? th_.ff_const(BigInt(1), order) : z;
    }
    if (rs->is_array_sort()) {
        std::unordered_set<Term*> forb;
        if (avoid) forb.insert(avoid);
        return pick_fresh_value(rs, forb);
    }
    if (rs->is_datatype_sort()) {
        const auto& ctors = rs->symbol()->dt_constructors();
        for (const auto& c : ctors) {
            std::vector<Term*> args;
            std::vector<Sort*> ss;
            for (Sort* s : c.selector_sorts) {
                Sort* ms = s->map_sort(rs->args())->real_sort();
                ss.push_back(ms);
                args.push_back(get_default_value(ms));
            }
            FunctionSymbol* cf = th_.get_function_with_result(c.name, {}, rs, ss);
            Term* cand = th_.term(cf, args);
            if (cand != avoid) return cand;
        }
        return nullptr;
    }
    Term* m0 = th_.term(th_.get_or_create_model_value("@0", rs));
    if (m0 != avoid) return m0;
    return th_.term(th_.get_or_create_model_value("@1", rs));
}

Term* ModelBuilder::pick_fresh_value(Sort* sort, const std::unordered_set<Term*>& forbidden) {
    Sort* rs = sort->real_sort();
    if (rs->is_bool_sort()) {
        if (!forbidden.count(th_.false_term())) return th_.false_term();
        if (!forbidden.count(th_.true_term())) return th_.true_term();
        return nullptr;
    }
    if (rs->is_int_sort() || rs->is_real_sort()) {
        auto& used = rs->is_int_sort() ? used_int_vals_ : used_real_vals_;
        int64_t& ctr = rs->is_int_sort() ? fresh_int_ctr_ : fresh_real_ctr_;
        for (int tries = 0; tries < 100000; ++tries) {
            Rational r = Rational::value_of(ctr++, 1);
            if (used.count(r)) continue;
            Term* cand = normalize_constant(th_, th_.constant(r, rs));
            if (forbidden.count(cand)) continue;
            used.insert(r);
            return cand;
        }
        return nullptr;
    }
    if (rs->is_bitvec_sort()) {
        uint32_t w = rs->bitvec_width();
        uint64_t limit = (w < 16) ? (1ULL << w) : 65536ULL;
        for (uint64_t i = 0; i < limit; ++i) {
            Term* cand = th_.bitvec_const(BigInt(std::to_string(i)), w);
            if (!forbidden.count(cand)) return cand;
        }
        return nullptr;
    }
    if (rs->is_finite_field_sort()) {
        BigInt order = rs->ff_order();
        uint64_t limit = 65536ULL;
        for (uint64_t i = 0; i < limit && BigInt(std::to_string(i)).compare(order) < 0; ++i) {
            Term* cand = th_.ff_const(BigInt(std::to_string(i)), order);
            if (!forbidden.count(cand)) return cand;
        }
        return nullptr;
    }
    if (rs->is_array_sort()) {
        auto& used = used_arr_vals_by_sort_[rs];
        Term* def_arr = get_default_value(rs);
        if (!forbidden.count(def_arr) && !used.count(def_arr)) {
            used.insert(def_arr);
            return def_arr;
        }
        Sort* ks = rs->args()[0]->real_sort();
        Sort* vs = rs->args()[1]->real_sort();
        Term* def_v = get_default_value(vs);
        std::unordered_set<Term*> k_forb;
        for (Term* f : forbidden) collect_store_indices(f, k_forb);
        for (Term* u : used) collect_store_indices(u, k_forb);
        for (int attempt = 0; attempt < 16; ++attempt) {
            Term* fk = pick_fresh_value(ks, k_forb);
            if (!fk) break;
            k_forb.insert(fk);
            Term* alt = pick_distinct_value(vs, def_v);
            if (!alt) break;
            Term* cand = canonical_store(def_arr, fk, alt);
            if (!forbidden.count(cand) && !used.count(cand)) {
                used.insert(cand);
                return cand;
            }
        }
        // Finite key/value fallback (e.g., Bool-indexed arrays): flip on a fresh key over existing entries.
        if (ks->is_bool_sort()) {
            Term* alt = pick_distinct_value(vs, def_v);
            if (alt) {
                for (Term* b0 : {th_.false_term(), th_.true_term()}) {
                    Term* c1 = canonical_store(def_arr, b0, alt);
                    if (!forbidden.count(c1) && !used.count(c1)) { used.insert(c1); return c1; }
                }
                Term* c2 = canonical_store(canonical_store(def_arr, th_.false_term(), alt), th_.true_term(), alt);
                if (!forbidden.count(c2) && !used.count(c2)) { used.insert(c2); return c2; }
            }
        }
        return nullptr;
    }
    if (rs->is_datatype_sort()) {
        const auto& ctors = rs->symbol()->dt_constructors();
        for (const auto& c : ctors) {
            std::vector<Term*> args;
            std::vector<Sort*> ss;
            for (Sort* s : c.selector_sorts) {
                Sort* ms = s->map_sort(rs->args())->real_sort();
                ss.push_back(ms);
                args.push_back(get_default_value(ms));
            }
            FunctionSymbol* cf = th_.get_function_with_result(c.name, {}, rs, ss);
            Term* cand = th_.term(cf, args);
            if (!forbidden.count(cand)) return cand;
        }
        return nullptr;
    }
    // Uninterpreted sort: prefer existing model values not in forbidden, then fresh @k
    for (const auto& [_, cv] : class_vals_) {
        if (cv->sort()->real_sort()->equals_sort(rs) && !forbidden.count(cv)) return cv;
    }
    for (int tries = 0; tries < 100000; ++tries) {
        std::string mv_name = "@" + std::to_string(fresh_val_ctr_++);
        Term* cand = th_.term(th_.get_or_create_model_value(mv_name, rs));
        if (!forbidden.count(cand)) return cand;
    }
    return nullptr;
}

void ModelBuilder::build_arrays_bottom_up() {
    std::unordered_map<Sort*, std::vector<CCTerm*>> reps_by_sort;
    std::vector<Sort*> arr_sorts;
    for (CCTerm* rep : cc_.representatives()) {
        Sort* rs = rep->sort()->real_sort();
        if (!rs->is_array_sort()) continue;
        auto& vec = reps_by_sort[rs];
        if (vec.empty()) arr_sorts.push_back(rs);
        vec.push_back(rep);
    }
    std::sort(arr_sorts.begin(), arr_sorts.end(), [](Sort* a, Sort* b) {
        size_t da = array_sort_depth(a), db = array_sort_depth(b);
        if (da != db) return da < db;
        return a->to_string() < b->to_string();
    });

    struct StoreAdj { CCTerm* to_rep; CCTerm* idx_rep; };
    for (Sort* rs : arr_sorts) {
        const auto& reps = reps_by_sort[rs];
        Sort* ks = rs->args()[0]->real_sort();
        Sort* vs = rs->args()[1]->real_sort();

        // Build store adjacency for this array sort once.
        std::unordered_map<CCTerm*, std::vector<StoreAdj>> store_adj;
        std::vector<CCAppTerm*> sort_selects;
        for (CCTerm* t : cc_.all_terms()) {
            if (!t->is_app()) continue;
            CCAppTerm* app = t->as_app();
            if (t->is_store_app && app->sort()->real_sort()->equals_sort(rs)) {
                CCTerm* sr = app->rep();
                CCTerm* br = app->arg(0)->rep();
                CCTerm* ir = app->arg(1)->rep();
                if (sr != br) {
                    store_adj[sr].push_back({br, ir});
                    store_adj[br].push_back({sr, ir});
                }
            } else if (t->is_select_app && app->arg(0)->sort()->real_sort()->equals_sort(rs)) {
                sort_selects.push_back(app);
            }
        }

        // Partition reps of sort rs into store-connected components.
        std::unordered_map<CCTerm*, int> comp_of;
        std::vector<std::vector<CCTerm*>> comps;
        std::vector<bool> comp_has_const;
        for (CCTerm* rep : reps) {
            if (comp_of.count(rep)) continue;
            int cid = static_cast<int>(comps.size());
            std::vector<CCTerm*> members{rep};
            comp_of[rep] = cid;
            bool has_c = false;
            for (size_t i = 0; i < members.size(); ++i) {
                CCTerm* cur = members[i];
                for (CCTerm* m : cur->members) {
                    if (m->is_const_array && m->is_app()) { has_c = true; break; }
                }
                auto ait = store_adj.find(cur);
                if (ait == store_adj.end()) continue;
                for (const StoreAdj& e : ait->second) {
                    if (!comp_of.count(e.to_rep)) {
                        comp_of[e.to_rep] = cid;
                        members.push_back(e.to_rep);
                    }
                }
            }
            comps.push_back(std::move(members));
            comp_has_const.push_back(has_c);
        }

        // Precompute direct overrides and store-edge indices per component.
        std::vector<std::unordered_set<Term*>> comp_indices(comps.size());
        std::unordered_map<CCTerm*, std::vector<std::pair<Term*, Term*>>> direct_overrides;
        std::unordered_map<CCTerm*, std::unordered_set<Term*>> direct_idx_set;
        for (CCAppTerm* sel : sort_selects) {
            CCTerm* ar = sel->arg(0)->rep();
            Term* iv = get_class_value(sel->arg(1)->rep());
            Term* vv = get_class_value(sel->rep());
            auto cit = comp_of.find(ar);
            if (cit != comp_of.end()) comp_indices[cit->second].insert(iv);
            direct_idx_set[ar].insert(iv);
            auto& ov = direct_overrides[ar];
            bool found = false;
            for (auto& [k, v] : ov) {
                if (k == iv) { v = vv; found = true; break; }
            }
            if (!found) ov.emplace_back(iv, vv);
        }
        for (size_t cid = 0; cid < comps.size(); ++cid) {
            for (CCTerm* r : comps[cid]) {
                auto ait = store_adj.find(r);
                if (ait == store_adj.end()) continue;
                for (const StoreAdj& e : ait->second) {
                    comp_indices[cid].insert(get_class_value(e.idx_rep));
                }
            }
        }

        // Build initial canonical array values for each rep of sort rs.
        for (CCTerm* rep : reps) {
            if (class_vals_.count(rep)) continue;
            Term* base = nullptr;
            for (CCTerm* m : rep->members) {
                if (m->is_const_array && m->is_app()) {
                    Term* elem = get_class_value(m->as_app()->arg(0)->rep());
                    base = th_.term(th_.get_const_array_fun(rs), elem);
                    break;
                }
            }
            if (!base) base = get_default_value(rs);
            std::vector<std::pair<Term*, Term*>> overrides = direct_overrides[rep];
            const auto& didxs = direct_idx_set[rep];
            auto record_prop = [&](Term* iv, Term* vv) {
                if (didxs.count(iv)) return;
                for (auto& [k, v] : overrides) {
                    if (k == iv) { v = vv; return; }
                }
                overrides.emplace_back(iv, vv);
            };
            if (!store_adj.empty()) {
                for (CCAppTerm* sel : sort_selects) {
                    CCTerm* start = sel->arg(0)->rep();
                    if (start == rep) continue;
                    Term* idx_val = get_class_value(sel->arg(1)->rep());
                    if (didxs.count(idx_val)) continue;
                    std::vector<CCTerm*> work{start};
                    std::unordered_set<CCTerm*> seen{start};
                    bool hit = false;
                    while (!work.empty() && !hit) {
                        CCTerm* cur = work.back(); work.pop_back();
                        auto ait = store_adj.find(cur);
                        if (ait == store_adj.end()) continue;
                        for (const StoreAdj& e : ait->second) {
                            if (get_class_value(e.idx_rep) == idx_val) continue;
                            if (e.to_rep == rep) {
                                record_prop(idx_val, get_class_value(sel->rep()));
                                hit = true;
                                break;
                            }
                            if (seen.insert(e.to_rep).second) work.push_back(e.to_rep);
                        }
                    }
                }
            }
            Term* base_default = nullptr;
            if (base->is_application() && base->as_app()->function()->name() == smtlib::CONST_SYM) {
                base_default = base->as_app()->param(0);
            }
            std::vector<std::pair<Term*, Term*>> filtered;
            for (auto& [iv, vv] : overrides) {
                if (base_default && vv == base_default) continue;
                filtered.emplace_back(iv, vv);
            }
            std::sort(filtered.begin(), filtered.end(), [](const auto& a, const auto& b) {
                return a.first->to_string() < b.first->to_string();
            });
            FunctionSymbol* store_f = th_.get_store_fun(rs);
            Term* cur = base;
            for (auto& [iv, vv] : filtered) {
                cur = th_.term(store_f, cur, iv, vv);
            }
            class_vals_[rep] = cur;
        }

        // Order components with const-array components first (never mutate const-array components).
        std::vector<size_t> comp_order;
        comp_order.reserve(comps.size());
        for (size_t cid = 0; cid < comps.size(); ++cid) {
            if (comp_has_const[cid]) comp_order.push_back(cid);
        }
        for (size_t cid = 0; cid < comps.size(); ++cid) {
            if (!comp_has_const[cid]) comp_order.push_back(cid);
        }

        std::unordered_set<Term*> global_k_vals;
        for (CCTerm* r : cc_.representatives()) {
            if (r->sort()->real_sort()->equals_sort(ks)) {
                if (auto it = class_vals_.find(r); it != class_vals_.end()) {
                    global_k_vals.insert(it->second);
                }
            }
        }
        auto& used_arr_vals = used_arr_vals_by_sort_[rs];
        std::unordered_set<Term*> used_ext_indices;
        for (size_t cid : comp_order) {
            if (!comp_has_const[cid]) {
                auto has_collision = [&]() {
                    for (CCTerm* r : comps[cid]) {
                        if (used_arr_vals.count(class_vals_[r])) return true;
                    }
                    return false;
                };
                for (int tries = 0; tries < 16 && has_collision(); ++tries) {
                    std::unordered_set<Term*> forb = used_ext_indices;
                    for (Term* ix : comp_indices[cid]) forb.insert(ix);
                    if (tries == 0) {
                        for (Term* gv : global_k_vals) forb.insert(gv);
                    }
                    Term* fk = pick_fresh_value(ks, forb);
                    if (!fk && tries == 0) {
                        forb = used_ext_indices;
                        for (Term* ix : comp_indices[cid]) forb.insert(ix);
                        fk = pick_fresh_value(ks, forb);
                    }
                    if (!fk) break;
                    // For non-const components, all reps share default_value(rs).
                    Term* def_v = get_default_value(vs);
                    Term* alt = pick_distinct_value(vs, def_v);
                    if (!alt) break;
                    used_ext_indices.insert(fk);
                    bool still_collides = false;
                    std::vector<std::pair<CCTerm*, Term*>> updated;
                    updated.reserve(comps[cid].size());
                    for (CCTerm* r : comps[cid]) {
                        Term* nv = canonical_store(class_vals_[r], fk, alt);
                        if (used_arr_vals.count(nv)) still_collides = true;
                        updated.emplace_back(r, nv);
                    }
                    if (!still_collides || tries >= 1) {
                        for (auto& [r, nv] : updated) class_vals_[r] = nv;
                        if (!still_collides) break;
                    }
                }
            }
            for (CCTerm* r : comps[cid]) {
                used_arr_vals.insert(class_vals_[r]);
            }
        }
    }
}

Term* ModelBuilder::build_array_value(CCTerm* rep) {
    if (auto it = class_vals_.find(rep); it != class_vals_.end()) return it->second;
    Sort* rs = rep->sort()->real_sort();
    Term* base = nullptr;
    // Check if class contains a const array
    for (CCTerm* m : rep->members) {
        if (m->is_const_array && m->is_app()) {
            Term* elem = get_class_value(m->as_app()->arg(0)->rep());
            base = th_.term(th_.get_const_array_fun(rs), elem);
            break;
        }
    }
    if (!base) base = get_default_value(rs);

    // Build bidirectional store adjacency on CC reps once for weak-index propagation
    // Store edge: (store_rep <-> base_rep) labeled with store index rep.
    struct StoreAdj { CCTerm* to_rep; CCTerm* idx_rep; };
    std::unordered_map<CCTerm*, std::vector<StoreAdj>> store_adj;
    for (CCTerm* t : cc_.all_terms()) {
        if (!t->is_store_app || !t->is_app()) continue;
        CCAppTerm* st = t->as_app();
        if (!st->sort()->real_sort()->equals_sort(rs)) continue;
        CCTerm* sr = st->rep();
        CCTerm* br = st->arg(0)->rep();
        CCTerm* ir = st->arg(1)->rep();
        if (sr != br) {
            store_adj[sr].push_back({br, ir});
            store_adj[br].push_back({sr, ir});
        }
    }

    // Gather all select(a, i) where a->rep() == rep OR propagates through bidirectional
    // store chains (store(b, k, v) <-> b) with val(k) != val(i) (weak-i equivalence class!).
    std::vector<std::pair<Term*, Term*>> overrides;
    std::unordered_set<Term*> direct_idxs;
    auto record_override = [&](Term* iv, Term* vv, bool is_direct) {
        if (!is_direct && direct_idxs.count(iv)) return;
        if (is_direct) direct_idxs.insert(iv);
        for (auto& [k, v] : overrides) {
            if (k == iv) { v = vv; return; }
        }
        overrides.emplace_back(iv, vv);
    };
    for (CCTerm* t : cc_.all_terms()) {
        if (!t->is_select_app || !t->is_app()) continue;
        CCAppTerm* sel = t->as_app();
        if (!sel->arg(0)->sort()->real_sort()->equals_sort(rs)) continue;
        if (sel->arg(0)->rep() == rep) {
            record_override(get_class_value(sel->arg(1)->rep()), get_class_value(sel->rep()), true);
        }
    }
    if (!store_adj.empty()) {
        for (CCTerm* t : cc_.all_terms()) {
            if (!t->is_select_app || !t->is_app()) continue;
            CCAppTerm* sel = t->as_app();
            if (!sel->arg(0)->sort()->real_sort()->equals_sort(rs)) continue;
            CCTerm* start = sel->arg(0)->rep();
            if (start == rep) continue;
            Term* idx_val = get_class_value(sel->arg(1)->rep());
            if (direct_idxs.count(idx_val)) continue;
            std::vector<CCTerm*> work{start};
            std::unordered_set<CCTerm*> seen{start};
            bool hit = false;
            while (!work.empty() && !hit) {
                CCTerm* cur = work.back(); work.pop_back();
                auto ait = store_adj.find(cur);
                if (ait == store_adj.end()) continue;
                for (const StoreAdj& e : ait->second) {
                    if (get_class_value(e.idx_rep) == idx_val) continue;
                    if (e.to_rep == rep) {
                        record_override(idx_val, get_class_value(sel->rep()), false);
                        hit = true;
                        break;
                    }
                    if (seen.insert(e.to_rep).second) work.push_back(e.to_rep);
                }
            }
        }
    }
    Term* base_default = nullptr;
    if (base->is_application() && base->as_app()->function()->name() == smtlib::CONST_SYM) {
        base_default = base->as_app()->param(0);
    }
    std::vector<std::pair<Term*, Term*>> filtered;
    for (auto& [iv, vv] : overrides) {
        if (base_default && vv == base_default) continue;
        filtered.emplace_back(iv, vv);
    }
    std::sort(filtered.begin(), filtered.end(), [](const auto& a, const auto& b) {
        return a.first->to_string() < b.first->to_string();
    });
    FunctionSymbol* store_f = th_.get_store_fun(rs);
    Term* cur = base;
    for (auto& [iv, vv] : filtered) {
        cur = th_.term(store_f, cur, iv, vv);
    }
    class_vals_[rep] = cur;
    return cur;
}

Term* ModelBuilder::get_class_value(CCTerm* rep) {
    rep = rep->rep();
    if (auto it = class_vals_.find(rep); it != class_vals_.end()) return it->second;

    if (rep == cc_.true_cc()->rep()) {
        class_vals_[rep] = th_.true_term();
        return th_.true_term();
    }
    if (rep == cc_.false_cc()->rep()) {
        class_vals_[rep] = th_.false_term();
        return th_.false_term();
    }

    Sort* rs = rep->sort()->real_sort();
    if (rs->is_bool_sort()) {
        class_vals_[rep] = th_.false_term();
        return th_.false_term();
    }
    if (rs->is_numeric_sort()) {
        // Check if any member is a constant (including unary minus / constant arithmetic) or has a LinAr variable
        auto& used = rs->is_int_sort() ? used_int_vals_ : used_real_vals_;
        for (CCTerm* m : rep->members) {
            if (m->flat_term()->is_constant()) {
                Rational r = m->flat_term()->as_const()->rational();
                used.insert(r);
                Term* v = normalize_constant(th_, th_.constant(r, rs));
                class_vals_[rep] = v;
                return v;
            }
            if (m->flat_term()->is_application()) {
                SMTAffineTerm aff = SMTAffineTerm::from_term(m->flat_term());
                if (aff.is_constant()) {
                    Rational r = aff.constant();
                    used.insert(r);
                    Term* v = normalize_constant(th_, th_.constant(r, rs));
                    class_vals_[rep] = v;
                    return v;
                }
            }
            if (m->shared_la) {
                LinVar* lv = reinterpret_cast<LinVar*>(m->shared_la);
                if (!lv->bounds.empty() || !lv->equalities.empty() || lv->is_basic ||
                    !lv->col_rows.empty() || lv->lower.is_finite() || lv->upper.is_finite() ||
                    nl_terms_.count(m->flat_term()) > 0) {
                    Rational r = linar_.get_var_value(lv);
                    used.insert(r);
                    Term* v = normalize_constant(th_, th_.constant(r, rs));
                    class_vals_[rep] = v;
                    return v;
                }
            } else if (linar_.has_var(m->flat_term())) {
                Rational r = linar_.get_model_value(m->flat_term());
                used.insert(r);
                Term* v = normalize_constant(th_, th_.constant(r, rs));
                class_vals_[rep] = v;
                return v;
            }
        }
        // Unconstrained numeric CC class: allocate a distinct unused integer value so CC disequalities hold!
        int64_t& ctr = rs->is_int_sort() ? fresh_int_ctr_ : fresh_real_ctr_;
        Rational r = Rational::value_of(ctr++, 1);
        while (used.count(r)) {
            r = Rational::value_of(ctr++, 1);
        }
        used.insert(r);
        Term* v = normalize_constant(th_, th_.constant(r, rs));
        class_vals_[rep] = v;
        return v;
    }
    if (rs->is_datatype_sort()) {
        std::unordered_set<CCTerm*> visiting;
        return build_dt_value(rep, visiting);
    }
    if (rs->is_array_sort()) {
        return build_array_value(rep);
    }
    // Uninterpreted sort: fresh distinct model value @k
    std::string mv_name = "@" + std::to_string(fresh_val_ctr_++);
    FunctionSymbol* mv = th_.get_or_create_model_value(mv_name, rs);
    Term* v = th_.term(mv);
    class_vals_[rep] = v;
    return v;
}

void ModelBuilder::build() {
    class_vals_.clear();
    fun_tables_.clear();
    fun_defaults_.clear();
    used_int_vals_.clear();
    used_real_vals_.clear();
    used_arr_vals_by_sort_.clear();
    nl_terms_.clear();
    linar_.collect_nl_terms(nl_terms_);
    // Reserve @0 for get_default_value() of uninterpreted sorts so distinct CC classes
    // never collide with default element values in arrays (e.g. store(B, i, x) collapsing to B).
    fresh_val_ctr_ = 1;
    fresh_int_ctr_ = 0;
    fresh_real_ctr_ = 0;

    // 1a. Seed constrained numeric classes first so they reserve their values in used_*_vals_
    std::unordered_map<FunctionSymbol*, Term*> forced_to_real_consts;
    auto sync_to_real_members = [&](CCTerm* rep, Term* val) {
        if (!rep || !val || !rep->sort()->real_sort()->is_real_sort() || !val->is_constant()) return;
        Rational r = val->as_const()->rational();
        if (!r.is_integral()) return;
        Term* iv = th_.numeral(r.numerator(), th_.int_sort());
        for (CCTerm* m : rep->members) {
            Term* ft = m->flat_term();
            if (!ft || !ft->is_application()) continue;
            auto* app = ft->as_app();
            if (app->function()->name() != smtlib::TO_REAL || app->num_params() != 1) continue;
            Term* arg = app->param(0);
            if (!arg->sort()->real_sort()->is_int_sort()) continue;
            if (CCTerm* ac = cc_.get_cc_term(arg)) {
                if (!class_vals_.count(ac->rep())) {
                    class_vals_[ac->rep()] = iv;
                    used_int_vals_.insert(r);
                }
            } else if (arg->is_application() && arg->as_app()->num_params() == 0 &&
                       arg->as_app()->function()->is_uninterpreted()) {
                forced_to_real_consts[arg->as_app()->function()] = iv;
                used_int_vals_.insert(r);
            }
        }
    };
    auto has_to_real_member = [](CCTerm* rep) -> bool {
        for (CCTerm* m : rep->members) {
            Term* ft = m->flat_term();
            if (ft && ft->is_application() &&
                ft->as_app()->function()->name() == smtlib::TO_REAL &&
                ft->as_app()->num_params() == 1) {
                return true;
            }
        }
        return false;
    };
    for (CCTerm* rep : cc_.representatives()) {
        Sort* rs = rep->sort()->real_sort();
        if (!rs->is_numeric_sort()) continue;
        for (CCTerm* m : rep->members) {
            if (m->flat_term()->is_constant() ||
                (m->flat_term()->is_application() && SMTAffineTerm::from_term(m->flat_term()).is_constant())) {
                Term* v = get_class_value(rep);
                sync_to_real_members(rep, v);
                break;
            }
            if (m->shared_la) {
                LinVar* lv = reinterpret_cast<LinVar*>(m->shared_la);
                if (!lv->bounds.empty() || !lv->equalities.empty() || lv->is_basic ||
                    !lv->col_rows.empty() || lv->lower.is_finite() || lv->upper.is_finite() ||
                    nl_terms_.count(m->flat_term()) > 0) {
                    Term* v = get_class_value(rep);
                    sync_to_real_members(rep, v);
                    break;
                }
            } else if (linar_.has_var(m->flat_term())) {
                Term* v = get_class_value(rep);
                sync_to_real_members(rep, v);
                break;
            }
        }
    }
    // 1a-bis. Seed unconstrained Real classes containing (to_real x) before fresh Int classes
    // so x and (to_real x) receive the exact same unused integral value (e.g. store A (to_real x) v).
    for (CCTerm* rep : cc_.representatives()) {
        Sort* rs = rep->sort()->real_sort();
        if (!rs->is_real_sort() || class_vals_.count(rep) || !has_to_real_member(rep)) continue;
        Rational r = Rational::value_of(fresh_real_ctr_++, 1);
        while (used_real_vals_.count(r) || used_int_vals_.count(r)) {
            r = Rational::value_of(fresh_real_ctr_++, 1);
        }
        used_real_vals_.insert(r);
        used_int_vals_.insert(r);
        Term* v = normalize_constant(th_, th_.constant(r, rs));
        class_vals_[rep] = v;
        sync_to_real_members(rep, v);
    }
    // 1b. Seed booleans, remaining unconstrained numeric classes, and uninterpreted equivalence classes
    for (CCTerm* rep : cc_.representatives()) {
        Sort* rs = rep->sort()->real_sort();
        if (rs->is_bool_sort() || rs->is_numeric_sort() || (!rs->is_array_sort() && !rs->is_datatype_sort())) {
            get_class_value(rep);
        }
    }
    // 2. Datatypes
    for (CCTerm* rep : cc_.representatives()) {
        if (rep->sort()->real_sort()->is_datatype_sort()) get_class_value(rep);
    }
    // 3. Arrays (bottom-up by nesting depth, disambiguating colliding non-const classes)
    build_arrays_bottom_up();

    // 4. Populate uninterpreted function tables from CCAppTerms
    for (CCTerm* t : cc_.all_terms()) {
        if (!t->is_app()) continue;
        CCAppTerm* app = t->as_app();
        FunctionSymbol* fn = app->func();
        if (!fn->is_uninterpreted() || fn->is_constructor() || fn->is_selector() || fn->is_model_value()) continue;
        std::vector<Term*> args;
        args.reserve(app->num_args());
        for (CCTerm* a : app->args()) args.push_back(get_class_value(a->rep()));
        Term* ret = get_class_value(app->rep());
        auto& tbl = fun_tables_[fn];
        bool exists = false;
        for (const auto& e : tbl) {
            if (e.args == args) { exists = true; break; }
        }
        if (!exists) tbl.push_back({std::move(args), ret});
    }

    // 5. Defaults for all declared uninterpreted symbols
    for (FunctionSymbol* fn : th_.all_declared_funs_order()) {
        if (!fn->is_uninterpreted() || fn->is_defined() || fn->is_constructor() || fn->is_selector()) continue;
        if (fn->num_params() == 0) {
            CCTerm* ct = cc_.get_cc_term(th_.term(fn));
            if (ct) {
                fun_defaults_[fn] = get_class_value(ct->rep());
            } else if (auto fit = forced_to_real_consts.find(fn); fit != forced_to_real_consts.end()) {
                fun_defaults_[fn] = fit->second;
            } else if (fn->return_sort()->is_numeric_sort()) {
                Term* ft = th_.term(fn);
                fun_defaults_[fn] = linar_.has_var(ft)
                    ? normalize_constant(th_, th_.constant(linar_.get_model_value(ft), fn->return_sort()))
                    : get_default_value(fn->return_sort());
            } else if (fn->return_sort()->is_bool_sort()) {
                Literal lit = clausifier_.find_literal(th_.term(fn));
                if (!lit.is_null() && engine_.is_true(lit)) fun_defaults_[fn] = th_.true_term();
                else fun_defaults_[fn] = th_.false_term();
            } else {
                fun_defaults_[fn] = get_default_value(fn->return_sort());
            }
        } else {
            auto it = fun_tables_.find(fn);
            if (it != fun_tables_.end() && !it->second.empty()) {
                fun_defaults_[fn] = it->second.back().ret;
            } else {
                fun_defaults_[fn] = get_default_value(fn->return_sort());
            }
        }
    }

    // 6. Recover constants eliminated by level-0 preprocessing (core_subst).
    elim_map_.clear();
    for (const auto& [var, rhs] : elim_defs_) {
        if (var && rhs) elim_map_[var] = rhs;
        if (var && var->is_application() && var->as_app()->num_params() == 0) {
            fun_defaults_[var->as_app()->function()] = evaluate(rhs);
        }
    }
}

Term* ModelBuilder::lookup_div_zero_value(ApplicationTerm* app, Sort* rs) {
    auto try_lookup = [&](Term* t) -> Term* {
        if (!t) return nullptr;
        Term* aux = clausifier_.find_arith_aux(t);
        Term* lookup = aux ? aux : t;
        if (linar_.has_var(lookup)) return th_.constant(linar_.get_model_value(lookup), rs);
        if (CCTerm* ct = cc_.get_cc_term(lookup)) return get_class_value(ct->rep());
        return nullptr;
    };
    if (Term* v = try_lookup(app)) return v;
    if (!elim_map_.empty()) {
        std::function<Term*(Term*, int)> apply_elim = [&](Term* t, int depth) -> Term* {
            if (!t || depth <= 0) return t;
            while (t->is_annotated()) t = t->as_annot()->subterm();
            if (auto it = elim_map_.find(t); it != elim_map_.end() && it->second != t) {
                return apply_elim(it->second, depth - 1);
            }
            if (!t->is_application()) return t;
            auto* a = t->as_app();
            std::vector<Term*> nps;
            nps.reserve(a->num_params());
            bool ch = false;
            for (Term* p : a->parameters()) {
                Term* np = apply_elim(p, depth - 1);
                if (np != p) ch = true;
                nps.push_back(np);
            }
            return ch ? th_.term(a->function(), nps) : t;
        };
        Term* rewritten = apply_elim(app, 16);
        if (rewritten != app) {
            if (Term* v = try_lookup(rewritten)) return v;
            if (rewritten->is_application() && rewritten->as_app()->num_params() == 2) {
                auto* ra = rewritten->as_app();
                Term* p0 = ra->param(0);
                Term* p1 = ra->param(1);
                Term* n0 = SMTAffineTerm::from_term(p0).to_term(th_, p0->sort());
                Term* n1 = SMTAffineTerm::from_term(p1).to_term(th_, p1->sort());
                if (n0 != p0 || n1 != p1) {
                    if (Term* v = try_lookup(th_.term(ra->function(), n0, n1))) return v;
                }
            }
        }
    }
    return rs->is_int_sort() ? th_.numeral(0, rs) : th_.constant(Rational::zero(), rs);
}

Term* ModelBuilder::eval_uf(FunctionSymbol* fn, const std::vector<Term*>& arg_vals) {
    if (fn->num_params() == 0) {
        if (auto it = fun_defaults_.find(fn); it != fun_defaults_.end()) return it->second;
        return get_default_value(fn->return_sort());
    }
    if (auto it = fun_tables_.find(fn); it != fun_tables_.end()) {
        for (const auto& e : it->second) {
            if (e.args == arg_vals) return e.ret;
        }
    }
    if (auto it = fun_defaults_.find(fn); it != fun_defaults_.end()) return it->second;
    return get_default_value(fn->return_sort());
}

Term* ModelBuilder::eval_app(ApplicationTerm* app) {
    FunctionSymbol* fn = app->function();
    std::string_view name = fn->name();
    auto ps = app->parameters();

    if (fn->is_defined()) {
        std::unordered_map<TermVariable*, Term*> sub;
        for (size_t i = 0; i < fn->definition_vars().size() && i < ps.size(); ++i) {
            sub[fn->definition_vars()[i]] = evaluate(ps[i]);
        }
        return evaluate(substitute_term(th_, fn->definition(), sub));
    }

    if (fn->is_model_value()) return app;

    if (name == smtlib::TRUE_SYM) return th_.true_term();
    if (name == smtlib::FALSE_SYM) return th_.false_term();
    if (name == smtlib::NOT) return evaluate(ps[0]) == th_.true_term() ? th_.false_term() : th_.true_term();
    if (name == smtlib::AND) {
        for (Term* p : ps) if (evaluate(p) == th_.false_term()) return th_.false_term();
        return th_.true_term();
    }
    if (name == smtlib::OR) {
        for (Term* p : ps) if (evaluate(p) == th_.true_term()) return th_.true_term();
        return th_.false_term();
    }
    if (name == smtlib::IMPLIES) {
        for (size_t i = 0; i + 1 < ps.size(); ++i) {
            if (evaluate(ps[i]) == th_.false_term()) return th_.true_term();
        }
        return evaluate(ps.back());
    }
    if (name == smtlib::XOR) {
        bool res = false;
        for (Term* p : ps) if (evaluate(p) == th_.true_term()) res = !res;
        return res ? th_.true_term() : th_.false_term();
    }
    if (name == smtlib::ITE) {
        return evaluate(ps[0]) == th_.true_term() ? evaluate(ps[1]) : evaluate(ps[2]);
    }
    if (name == smtlib::EQUALS) {
        Term* prev = evaluate(ps[0]);
        for (size_t i = 1; i < ps.size(); ++i) {
            Term* cur = evaluate(ps[i]);
            if (prev->is_constant() && cur->is_constant() &&
                prev->sort()->is_numeric_sort() && cur->sort()->is_numeric_sort()) {
                if (prev->as_const()->rational() != cur->as_const()->rational()) return th_.false_term();
            } else if (prev != cur) {
                return th_.false_term();
            }
            prev = cur;
        }
        return th_.true_term();
    }
    if (name == smtlib::DISTINCT) {
        std::vector<Term*> vals;
        for (Term* p : ps) vals.push_back(evaluate(p));
        for (size_t i = 0; i < vals.size(); ++i) {
            for (size_t j = i + 1; j < vals.size(); ++j) {
                if (vals[i]->is_constant() && vals[j]->is_constant() &&
                    vals[i]->sort()->is_numeric_sort() && vals[j]->sort()->is_numeric_sort()) {
                    if (vals[i]->as_const()->rational() == vals[j]->as_const()->rational()) return th_.false_term();
                } else if (vals[i] == vals[j]) {
                    return th_.false_term();
                }
            }
        }
        return th_.true_term();
    }

    // Arithmetic
    if (name == smtlib::PLUS) {
        Rational sum = Rational::zero();
        for (Term* p : ps) sum = sum.add(evaluate(p)->as_const()->rational());
        return th_.constant(sum, app->sort());
    }
    if (name == smtlib::MINUS) {
        if (ps.size() == 1) {
            return th_.constant(evaluate(ps[0])->as_const()->rational().negate(), app->sort());
        }
        Rational acc = evaluate(ps[0])->as_const()->rational();
        for (size_t i = 1; i < ps.size(); ++i) acc = acc.sub(evaluate(ps[i])->as_const()->rational());
        return th_.constant(acc, app->sort());
    }
    if (name == smtlib::MUL) {
        Rational prod = Rational::one();
        for (Term* p : ps) prod = prod.mul(evaluate(p)->as_const()->rational());
        return th_.constant(prod, app->sort());
    }
    if (name == smtlib::DIVIDE) {
        Rational acc = evaluate(ps[0])->as_const()->rational();
        for (size_t i = 1; i < ps.size(); ++i) {
            Rational d = evaluate(ps[i])->as_const()->rational();
            if (d.is_zero()) return lookup_div_zero_value(app, app->sort());
            acc = acc.div(d);
        }
        return th_.constant(acc, app->sort());
    }
    if (name == smtlib::DIV) {
        BigInt acc = evaluate(ps[0])->as_const()->rational().numerator();
        for (size_t i = 1; i < ps.size(); ++i) {
            BigInt d = evaluate(ps[i])->as_const()->rational().numerator();
            if (d.is_zero()) return lookup_div_zero_value(app, th_.int_sort());
            acc = BigInt::smt_div(acc, d);
        }
        return th_.numeral(acc, th_.int_sort());
    }
    if (name == smtlib::MOD) {
        BigInt a = evaluate(ps[0])->as_const()->rational().numerator();
        BigInt b = evaluate(ps[1])->as_const()->rational().numerator();
        if (b.is_zero()) return lookup_div_zero_value(app, th_.int_sort());
        return th_.numeral(BigInt::smt_mod(a, b), th_.int_sort());
    }
    if (name == smtlib::ABS) {
        return th_.constant(evaluate(ps[0])->as_const()->rational().abs(), app->sort());
    }
    if (name == smtlib::TO_REAL) {
        return th_.constant(evaluate(ps[0])->as_const()->rational(), th_.real_sort());
    }
    if (name == smtlib::TO_INT) {
        return th_.numeral(evaluate(ps[0])->as_const()->rational().floor().numerator(), th_.int_sort());
    }
    if (name == smtlib::IS_INT) {
        return evaluate(ps[0])->as_const()->rational().is_integral() ? th_.true_term() : th_.false_term();
    }
    if (name == smtlib::DIVISIBLE && !fn->indices().empty()) {
        BigInt k(fn->indices()[0]);
        BigInt a = evaluate(ps[0])->as_const()->rational().numerator();
        if (k.is_zero()) return a.is_zero() ? th_.true_term() : th_.false_term();
        return BigInt::smt_mod(a, k).is_zero() ? th_.true_term() : th_.false_term();
    }
    if (name == smtlib::LEQ || name == smtlib::LT || name == smtlib::GEQ || name == smtlib::GT) {
        for (size_t i = 0; i + 1 < ps.size(); ++i) {
            Rational a = evaluate(ps[i])->as_const()->rational();
            Rational b = evaluate(ps[i + 1])->as_const()->rational();
            int c = a.compare_to(b);
            bool ok = (name == smtlib::LEQ) ? (c <= 0) :
                      (name == smtlib::LT)  ? (c < 0)  :
                      (name == smtlib::GEQ) ? (c >= 0) : (c > 0);
            if (!ok) return th_.false_term();
        }
        return th_.true_term();
    }

    // Arrays
    if (name == smtlib::SELECT) {
        Term* arr = evaluate(ps[0]);
        Term* idx = evaluate(ps[1]);
        while (arr->is_application()) {
            auto* aa = arr->as_app();
            if (aa->function()->name() == smtlib::STORE) {
                if (evaluate(aa->param(1)) == idx) return evaluate(aa->param(2));
                arr = aa->param(0);
            } else if (aa->function()->name() == smtlib::CONST_SYM) {
                return evaluate(aa->param(0));
            } else {
                break;
            }
        }
        return get_default_value(app->sort());
    }
    if (name == smtlib::STORE) {
        Term* base = evaluate(ps[0]);
        Term* idx = evaluate(ps[1]);
        Term* val = evaluate(ps[2]);
        // Canonicalize store chain (outermost write wins, drop no-op writes to const base, sort keys)
        std::vector<std::pair<Term*, Term*>> entries;
        entries.emplace_back(idx, val);
        Term* cur = base;
        while (cur->is_application() && cur->as_app()->function()->name() == smtlib::STORE) {
            auto* sa = cur->as_app();
            Term* si = sa->param(1);
            Term* sv = sa->param(2);
            bool seen = false;
            for (const auto& [k, _] : entries) {
                if (k == si) { seen = true; break; }
            }
            if (!seen) entries.emplace_back(si, sv);
            cur = sa->param(0);
        }
        Term* base_default = nullptr;
        if (cur->is_application() && cur->as_app()->function()->name() == smtlib::CONST_SYM) {
            base_default = cur->as_app()->param(0);
        }
        std::vector<std::pair<Term*, Term*>> filtered;
        for (auto& [k, v] : entries) {
            if (base_default && v == base_default) continue;
            filtered.emplace_back(k, v);
        }
        std::sort(filtered.begin(), filtered.end(), [](const auto& a, const auto& b) {
            return a.first->to_string() < b.first->to_string();
        });
        Term* res = cur;
        for (auto& [k, v] : filtered) {
            res = th_.term(fn, res, k, v);
        }
        return res;
    }
    if (name == smtlib::CONST_SYM && app->sort()->is_array_sort()) {
        return th_.term(fn, evaluate(ps[0]));
    }

    // Datatypes
    if (fn->is_constructor()) {
        std::vector<Term*> av;
        for (Term* p : ps) av.push_back(evaluate(p));
        return th_.term(fn, av);
    }
    if (fn->is_selector()) {
        Term* dv = evaluate(ps[0]);
        if (dv->is_application() && dv->as_app()->function()->is_constructor()) {
            SortSymbol* dsym = dv->sort()->real_sort()->symbol();
            for (const auto& dc : dsym->dt_constructors()) {
                if (dc.name != dv->as_app()->function()->name()) continue;
                for (size_t k = 0; k < dc.selectors.size(); ++k) {
                    if (dc.selectors[k] == name) return dv->as_app()->param(k);
                }
            }
        }
        return get_default_value(app->sort());
    }
    if (fn->is_tester() && !fn->indices().empty()) {
        Term* dv = evaluate(ps[0]);
        if (dv->is_application() && dv->as_app()->function()->is_constructor()) {
            return dv->as_app()->function()->name() == fn->indices()[0]
                ? th_.true_term() : th_.false_term();
        }
        return th_.false_term();
    }

    // BitVec fallback via value lookup
    if (fn->is_uninterpreted()) {
        std::vector<Term*> av;
        av.reserve(ps.size());
        for (Term* p : ps) av.push_back(evaluate(p));
        return eval_uf(fn, av);
    }

    if (CCTerm* ct = cc_.get_cc_term(app)) {
        return get_class_value(ct->rep());
    }
    return get_default_value(app->sort());
}

Term* ModelBuilder::eval_checked(Term* term, bool& verifiable) {
    if (!term) return th_.false_term();
    if (term->is_annotated()) return eval_checked(term->as_annot()->subterm(), verifiable);
    if (term->is_let()) return eval_checked(formula_unlet(term), verifiable);
    if (term->is_quantified()) {
        auto* q = term->as_quant();
        Term* body = q->subformula();
        auto fvs = body->free_vars();
        std::unordered_set<TermVariable*> fvset(fvs.begin(), fvs.end());
        std::vector<TermVariable*> used;
        bool all_bool = true;
        for (TermVariable* v : q->variables()) {
            if (fvset.count(v)) {
                used.push_back(v);
                if (!v->sort()->real_sort()->is_bool_sort()) all_bool = false;
            }
        }
        if (used.empty()) {
            return eval_checked(body, verifiable);
        }
        if (all_bool && used.size() <= 4) {
            const bool is_ex = q->is_exists();
            const size_t n = used.size();
            const size_t total = 1u << n;
            bool any_unknown = false;
            for (size_t mask = 0; mask < total; ++mask) {
                std::unordered_map<TermVariable*, Term*> sub;
                for (size_t i = 0; i < n; ++i) {
                    sub[used[i]] = ((mask >> i) & 1u) ? th_.true_term() : th_.false_term();
                }
                bool ok = true;
                Term* v = eval_checked(substitute_term(th_, body, sub), ok);
                if (!ok) {
                    any_unknown = true;
                    continue;
                }
                if (is_ex && v == th_.true_term()) return th_.true_term();
                if (!is_ex && v == th_.false_term()) return th_.false_term();
            }
            if (any_unknown) {
                verifiable = false;
                return th_.false_term();
            }
            return is_ex ? th_.false_term() : th_.true_term();
        }
        verifiable = false;
        return th_.false_term();
    }
    if (term->is_application()) {
        auto* app = term->as_app();
        FunctionSymbol* fn = app->function();
        if (fn->is_defined()) {
            std::unordered_map<TermVariable*, Term*> sub;
            auto ps = app->parameters();
            bool args_ok = true;
            for (size_t i = 0; i < fn->definition_vars().size() && i < ps.size(); ++i) {
                bool ok = true;
                sub[fn->definition_vars()[i]] = eval_checked(ps[i], ok);
                if (!ok) args_ok = false;
            }
            if (!args_ok) { verifiable = false; return get_default_value(app->sort()); }
            return eval_checked(substitute_term(th_, fn->definition(), sub), verifiable);
        }
        std::string_view name = fn->name();
        auto ps = app->parameters();
        if (name == smtlib::NOT && ps.size() == 1) {
            bool ok = true;
            Term* v = eval_checked(ps[0], ok);
            if (!ok) { verifiable = false; return th_.false_term(); }
            return v == th_.true_term() ? th_.false_term() : th_.true_term();
        }
        if (name == smtlib::AND) {
            bool any_unk = false;
            for (Term* p : ps) {
                bool ok = true;
                Term* v = eval_checked(p, ok);
                if (!ok) any_unk = true;
                else if (v == th_.false_term()) return th_.false_term();
            }
            if (any_unk) { verifiable = false; return th_.false_term(); }
            return th_.true_term();
        }
        if (name == smtlib::OR) {
            bool any_unk = false;
            for (Term* p : ps) {
                bool ok = true;
                Term* v = eval_checked(p, ok);
                if (!ok) any_unk = true;
                else if (v == th_.true_term()) return th_.true_term();
            }
            if (any_unk) { verifiable = false; return th_.false_term(); }
            return th_.false_term();
        }
        if (name == smtlib::IMPLIES && ps.size() >= 1) {
            bool any_unk = false;
            for (size_t i = 0; i + 1 < ps.size(); ++i) {
                bool ok = true;
                Term* v = eval_checked(ps[i], ok);
                if (!ok) any_unk = true;
                else if (v == th_.false_term()) return th_.true_term();
            }
            bool ok = true;
            Term* last = eval_checked(ps.back(), ok);
            if (ok && last == th_.true_term()) return th_.true_term();
            if (any_unk || !ok) { verifiable = false; return th_.false_term(); }
            return th_.false_term();
        }
        if (name == smtlib::XOR) {
            bool res = false;
            for (Term* p : ps) {
                bool ok = true;
                Term* v = eval_checked(p, ok);
                if (!ok) { verifiable = false; return th_.false_term(); }
                if (v == th_.true_term()) res = !res;
            }
            return res ? th_.true_term() : th_.false_term();
        }
        if (name == smtlib::ITE && ps.size() == 3) {
            bool cok = true;
            Term* c = eval_checked(ps[0], cok);
            if (!cok) { verifiable = false; return get_default_value(app->sort()); }
            return eval_checked(c == th_.true_term() ? ps[1] : ps[2], verifiable);
        }
        if (name == smtlib::EQUALS && app->sort()->is_bool_sort()) {
            bool ok0 = true;
            Term* prev = eval_checked(ps[0], ok0);
            if (!ok0) { verifiable = false; return th_.false_term(); }
            for (size_t i = 1; i < ps.size(); ++i) {
                bool oki = true;
                Term* cur = eval_checked(ps[i], oki);
                if (!oki) { verifiable = false; return th_.false_term(); }
                if (prev->is_constant() && cur->is_constant() &&
                    prev->sort()->is_numeric_sort() && cur->sort()->is_numeric_sort()) {
                    if (prev->as_const()->rational() != cur->as_const()->rational()) return th_.false_term();
                } else if (prev != cur) {
                    return th_.false_term();
                }
                prev = cur;
            }
            return th_.true_term();
        }
        if (name == smtlib::DISTINCT && app->sort()->is_bool_sort()) {
            std::vector<Term*> vals;
            vals.reserve(ps.size());
            for (Term* p : ps) {
                bool ok = true;
                Term* v = eval_checked(p, ok);
                if (!ok) { verifiable = false; return th_.false_term(); }
                vals.push_back(v);
            }
            for (size_t i = 0; i < vals.size(); ++i) {
                for (size_t j = i + 1; j < vals.size(); ++j) {
                    if (vals[i]->is_constant() && vals[j]->is_constant() &&
                        vals[i]->sort()->is_numeric_sort() && vals[j]->sort()->is_numeric_sort()) {
                        if (vals[i]->as_const()->rational() == vals[j]->as_const()->rational()) return th_.false_term();
                    } else if (vals[i] == vals[j]) {
                        return th_.false_term();
                    }
                }
            }
            return th_.true_term();
        }
        for (Term* p : ps) {
            bool ok = true;
            eval_checked(p, ok);
            if (!ok) {
                verifiable = false;
                return get_default_value(app->sort());
            }
        }
        return evaluate(term);
    }
    return evaluate(term);
}

Term* ModelBuilder::evaluate(Term* term) {
    if (!term) return th_.false_term();
    if (term->is_annotated()) return evaluate(term->as_annot()->subterm());
    if (term->is_let()) return evaluate(formula_unlet(term));
    if (term->is_quantified()) {
        bool ok = true;
        Term* v = eval_checked(term, ok);
        if (ok) return normalize_constant(th_, v);
        return get_default_value(term->sort());
    }
    if (term->is_constant()) {
        return normalize_constant(th_, term);
    }
    if (term->is_application()) {
        return normalize_constant(th_, eval_app(term->as_app()));
    }
    if (CCTerm* ct = cc_.get_cc_term(term)) {
        return normalize_constant(th_, get_class_value(ct->rep()));
    }
    if (term->sort()->is_numeric_sort() && linar_.has_var(term)) {
        return normalize_constant(th_, th_.constant(linar_.get_model_value(term), term->sort()));
    }
    return get_default_value(term->sort());
}

std::string ModelBuilder::format_model() {
    std::ostringstream os;
    os << "(";
    bool first = true;
    for (FunctionSymbol* fn : th_.all_declared_funs_order()) {
        if (!fn->is_uninterpreted() || fn->is_defined() || fn->is_constructor() || fn->is_selector()) continue;
        if (!first) os << "\n ";
        first = false;
        os << "(define-fun " << print_term::quote_identifier(fn->name()) << " (";
        std::vector<std::string> pnames;
        for (uint32_t i = 0; i < fn->num_params(); ++i) {
            if (i > 0) os << " ";
            std::string pn = "x" + std::to_string(i);
            pnames.push_back(pn);
            os << "(" << pn << " " << fn->param_sorts()[i]->to_string() << ")";
        }
        os << ") " << fn->return_sort()->to_string() << "\n  ";
        Term* body = normalize_constant(th_, fun_defaults_.count(fn) ? fun_defaults_[fn] : get_default_value(fn->return_sort()));
        if (fn->num_params() > 0) {
            if (auto it = fun_tables_.find(fn); it != fun_tables_.end()) {
                for (auto rit = it->second.rbegin(); rit != it->second.rend(); ++rit) {
                    os << "(ite (and";
                    for (uint32_t i = 0; i < fn->num_params(); ++i) {
                        os << " (= " << pnames[i] << " " << print_term::format_term(normalize_constant(th_, rit->args[i]), false) << ")";
                    }
                    os << ") " << print_term::format_term(normalize_constant(th_, rit->ret), false) << " ";
                }
                os << print_term::format_term(body, false);
                for (size_t i = 0; i < it->second.size(); ++i) os << ")";
                os << ")";
                continue;
            }
        }
        os << print_term::format_term(body, false) << ")";
    }
    os << ")";
    return os.str();
}

bool ModelBuilder::check_assertions(const std::vector<Term*>& assertions, std::string& out_error) {
    for (Term* a : assertions) {
        bool verifiable = true;
        Term* v = eval_checked(a, verifiable);
        if (!verifiable) continue;
        if (v != th_.true_term()) {
            out_error = "Model check failed for assertion: " + print_term::format_term(a, true) +
                        " (evaluated to " + print_term::format_term(v, false) + ")";
            return false;
        }
    }
    return true;
}

Term* ModelBuilder::normalize_constant(Theory& th, Term* t) {
    if (!t) return t;
    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (t->is_constant()) {
        Sort* rs = t->sort()->real_sort();
        Rational r = t->as_const()->rational();
        if (rs->is_bitvec_sort()) {
            uint32_t w = rs->bitvec_width();
            BigInt mod = BigInt::pow2(w);
            BigInt m = BigInt::smt_mod(r.numerator(), mod);
            if (m.signum() < 0) m = m + mod;
            return th.bitvec_const(m, w);
        }
        if (rs->is_int_sort() && r.is_integral()) return th.numeral(r.numerator(), rs);
        if (rs->is_real_sort()) return th.constant(r, rs);
        return t;
    }
    if (t->is_application()) {
        auto* app = t->as_app();
        std::string_view name = app->function()->name();
        if (name == smtlib::MINUS && app->num_params() == 1 && app->param(0)->is_constant()) {
            Rational r = app->param(0)->as_const()->rational().negate();
            Sort* rs = t->sort()->real_sort();
            return (rs->is_int_sort() && r.is_integral()) ? th.numeral(r.numerator(), rs) : th.constant(r, rs);
        }
        if (name == smtlib::DIVIDE && app->num_params() == 2 &&
            app->param(0)->is_constant() && app->param(1)->is_constant()) {
            Rational d = app->param(1)->as_const()->rational();
            if (!d.is_zero()) {
                return th.constant(app->param(0)->as_const()->rational().div(d), t->sort()->real_sort());
            }
        }
        if (name == smtlib::TO_REAL && app->num_params() == 1 && app->param(0)->is_constant()) {
            return th.constant(app->param(0)->as_const()->rational(), th.real_sort());
        }
        if (name == smtlib::TO_INT && app->num_params() == 1 && app->param(0)->is_constant()) {
            return th.numeral(app->param(0)->as_const()->rational().floor().numerator(), th.int_sort());
        }
    }
    return t;
}

Term* ModelBuilder::build_model_proof(const std::vector<Term*>& assertions) {
    Term* conj = assertions.empty() ? th_.true_term() : (assertions.size() == 1 ? assertions[0] : th_.mk_and(assertions));
    auto res = ModelProver::simplify_with_proof(th_, conj);
    return res.eq_proof;
}

} // namespace helix
