#include "theory/cclosure/datatype_theory.hpp"
#include "logic/smtlib_constants.hpp"
#include "theory/linar/linar_solve.hpp"

#include <algorithm>
#include <map>

namespace helix {

namespace {

inline uint64_t pair_key(uint32_t a, uint32_t b) noexcept {
    return (static_cast<uint64_t>(a) << 32) | static_cast<uint64_t>(b);
}

inline uint64_t unordered_pair_key(uint32_t a, uint32_t b) noexcept {
    if (a > b) std::swap(a, b);
    return pair_key(a, b);
}

bool is_finite_sort_rec(Sort* s, std::unordered_set<Sort*>& visiting,
                        std::unordered_map<Sort*, bool>& memo) {
    Sort* rs = s->real_sort();
    if (rs->is_bool_sort() || rs->is_bitvec_sort() || rs->is_finite_field_sort()) {
        return true;
    }
    if (!rs->is_datatype_sort()) {
        return false;
    }
    if (auto it = memo.find(rs); it != memo.end()) {
        return it->second;
    }
    if (!visiting.insert(rs).second) {
        return false; // recursive/inductive datatype -> infinite
    }
    bool finite = true;
    const auto& dcs = rs->symbol()->dt_constructors();
    if (dcs.empty() || dcs.size() > 64) {
        finite = false;
    } else {
        for (const auto& dc : dcs) {
            if (dc.selector_sorts.size() > 16) {
                finite = false;
                break;
            }
            for (Sort* ss : dc.selector_sorts) {
                Sort* inst = ss->map_sort(rs->args())->real_sort();
                if (!is_finite_sort_rec(inst, visiting, memo)) {
                    finite = false;
                    break;
                }
            }
            if (!finite) break;
        }
    }
    visiting.erase(rs);
    memo[rs] = finite;
    return finite;
}

bool is_finite_dt_sort(Sort* s) {
    std::unordered_set<Sort*> visiting;
    std::unordered_map<Sort*, bool> memo;
    return is_finite_sort_rec(s, visiting, memo);
}

} // namespace

DataTypeTheory::DataTypeTheory(CClosure& cc)
    : cc_(cc), engine_(cc.engine()), th_(cc.smt_theory()) {
    cc_.set_datatype_theory(this);
}

void DataTypeTheory::register_dt_term(CCTerm* t) {
    if (!t->sort()->is_datatype_sort()) return;
    if (dt_registered_.insert(t->id()).second) {
        dt_terms_.push_back(t);
    }
}

void DataTypeTheory::register_constructor(CCAppTerm* app) {
    app->is_constructor_app = true;
    ctors_.push_back(app);
    register_dt_term(app);
}

void DataTypeTheory::register_selector(CCAppTerm* app) {
    sels_.push_back(app);
    register_dt_term(app->arg(0));
    if (app->sort()->is_datatype_sort()) register_dt_term(app);
}

void DataTypeTheory::register_tester(CCAppTerm* app, std::string_view ctor_name) {
    testers_.push_back({app, app->arg(0), ctor_name});
    register_dt_term(app->arg(0));
}

CCEquality* DataTypeTheory::get_or_create_eq(CCTerm* a, CCTerm* b) {
    if (a == b) return nullptr;
    return cc_.create_equality(a, b);
}

CCTerm* DataTypeTheory::get_or_create_tester_term(CCTerm* dt_term, std::string_view ctor_name) {
    Sort* ds = dt_term->sort()->real_sort();
    std::string_view idx[1] = {ctor_name};
    Sort* p1[1] = {ds};
    FunctionSymbol* tf = th_.get_function_with_result(smtlib::IS, idx, th_.bool_sort(), p1);
    Term* t = th_.term(tf, dt_term->flat_term());
    if (CCTerm* ex = cc_.get_cc_term(t)) return ex;
    CCAppTerm* app = cc_.create_app_term(t, tf, {dt_term});
    register_tester(app, ctor_name);
    return app;
}

Clause* DataTypeTheory::check_constructors() {
    // Injectivity & distinctness across constructors of the same sort in the same eq class
    size_t n = ctors_.size();
    for (size_t i = 0; i < n; ++i) {
        for (size_t j = i + 1; j < n; ++j) {
            CCAppTerm* c1 = ctors_[i];
            CCAppTerm* c2 = ctors_[j];
            if (!c1->sort()->equals_sort(c2->sort())) continue;
            if (c1->rep() != c2->rep()) continue;
            uint64_t key = unordered_pair_key(c1->id(), c2->id());
            if (c1->func() != c2->func()) {
                // Distinct constructors cannot be equal! Always report the conflict on the
                // current branch (never suppress across backtracks).
                std::vector<Literal> reasons;
                cc_.explain_eq(c1, c2, reasons);
                auto* ann = engine_.own_annotation<CCAnnotation>(
                    CCAnnotation::Kind::DataType, "dtDisjoint",
                    std::vector<Term*>{c1->flat_term(), c2->flat_term()});
                return cc_.make_conflict_from_reasons(reasons, ann);
            } else {
                // Same constructor: injectivity! c1(x) == c2(y) => x_k == y_k
                if (inj_seen_.count(key)) continue;
                bool any_diff = false;
                for (size_t k = 0; k < c1->num_args(); ++k) {
                    if (c1->arg(k)->rep() != c2->arg(k)->rep()) { any_diff = true; break; }
                }
                if (!any_diff) continue;
                inj_seen_.insert(key);
                for (size_t k = 0; k < c1->num_args(); ++k) {
                    CCEquality* ceq = get_or_create_eq(c1, c2);
                    CCEquality* aeq = get_or_create_eq(c1->arg(k), c2->arg(k));
                    if (!aeq) continue;
                    std::vector<Literal> lits;
                    if (ceq) lits.push_back(ceq->get_neg_lit());
                    lits.push_back(aeq->get_pos_lit());
                    auto* ann = engine_.own_annotation<CCAnnotation>(
                        CCAnnotation::Kind::DataType, "dtInject",
                        std::vector<Term*>{c1->flat_term(), c2->flat_term()});
                    engine_.add_formula_clause(std::move(lits), ann);
                }
            }
        }
    }
    return nullptr;
}

Clause* DataTypeTheory::check_selectors() {
    size_t n_sel = sels_.size();
    size_t n_ctor = ctors_.size();
    for (size_t si = 0; si < n_sel; ++si) {
        CCAppTerm* sel = sels_[si];
        CCTerm* arg = sel->arg(0);
        SortSymbol* dsym = arg->sort()->real_sort()->symbol();
        std::string_view sel_name = sel->func()->name();
        for (size_t ci = 0; ci < n_ctor; ++ci) {
            CCAppTerm* ctor = ctors_[ci];
            if (!ctor->sort()->equals_sort(arg->sort())) continue;
            if (ctor->rep() != arg->rep()) continue;
            uint64_t key = pair_key(sel->id(), ctor->id());
            if (sel_axiom_seen_.count(key)) continue;
            // Find matching selector index in ctor
            for (const auto& dc : dsym->dt_constructors()) {
                if (dc.name != ctor->func()->name()) continue;
                for (size_t k = 0; k < dc.selectors.size(); ++k) {
                    if (dc.selectors[k] == sel_name) {
                        if (sel->rep() != ctor->arg(k)->rep()) {
                            sel_axiom_seen_.insert(key);
                            std::vector<Literal> lits;
                            CCEquality* ceq = get_or_create_eq(arg, ctor);
                            if (ceq) lits.push_back(ceq->get_neg_lit());
                            CCEquality* seq = get_or_create_eq(sel, ctor->arg(k));
                            if (seq) lits.push_back(seq->get_pos_lit());
                            auto* ann = engine_.own_annotation<CCAnnotation>(
                                CCAnnotation::Kind::DataType, "dtProject",
                                std::vector<Term*>{sel->flat_term(), ctor->flat_term()});
                            engine_.add_formula_clause(std::move(lits), ann);
                        }
                        break;
                    }
                }
            }
        }
    }
    return nullptr;
}

Clause* DataTypeTheory::check_testers() {
    size_t n_test = testers_.size();
    size_t n_ctor = ctors_.size();
    for (size_t ti_idx = 0; ti_idx < n_test; ++ti_idx) {
        CCAppTerm* t_app = testers_[ti_idx].tester_app;
        CCTerm* t_arg = testers_[ti_idx].arg;
        std::string_view t_cname = testers_[ti_idx].ctor_name;
        for (size_t ci = 0; ci < n_ctor; ++ci) {
            CCAppTerm* ctor = ctors_[ci];
            if (!ctor->sort()->equals_sort(t_arg->sort())) continue;
            if (ctor->rep() != t_arg->rep()) continue;
            uint64_t key = pair_key(t_app->id(), ctor->id());
            if (test_axiom_seen_.count(key)) continue;
            bool match = (ctor->func()->name() == t_cname);
            CCTerm* target = match ? cc_.true_cc() : cc_.false_cc();
            if (t_app->rep() != target->rep()) {
                test_axiom_seen_.insert(key);
                std::vector<Literal> lits;
                CCEquality* ceq = get_or_create_eq(t_arg, ctor);
                if (ceq) lits.push_back(ceq->get_neg_lit());
                CCEquality* teq = get_or_create_eq(t_app, target);
                if (teq) lits.push_back(teq->get_pos_lit());
                auto* ann = engine_.own_annotation<CCAnnotation>(
                    CCAnnotation::Kind::DataType, "dtTester",
                    std::vector<Term*>{t_app->flat_term(), ctor->flat_term()});
                engine_.add_formula_clause(std::move(lits), ann);
            }
        }
    }
    return nullptr;
}

Clause* DataTypeTheory::check_exhaustiveness() {
    // Instantiate exhaustiveness & constructor reconstruction on:
    //  1) DT terms involved in a selector, tester, or match (non-recursive for infinite sorts), and
    //  2) all terms of finite (non-recursive) datatype sorts, plus their DT-sorted selector
    //     fields recursively (guaranteed to terminate because the sort graph is finite and acyclic).
    std::unordered_set<uint32_t> need_exhaust;
    for (CCAppTerm* sel : sels_) {
        if (sel->arg(0)->sort()->is_datatype_sort()) need_exhaust.insert(sel->arg(0)->id());
    }
    for (const auto& ti : testers_) {
        if (ti.arg->sort()->is_datatype_sort()) need_exhaust.insert(ti.arg->id());
    }
    for (size_t di = 0; di < dt_terms_.size(); ++di) {
        CCTerm* dt = dt_terms_[di];
        if (dt->is_constructor_app) continue;
        Sort* ds = dt->sort()->real_sort();
        const bool is_fin = is_finite_dt_sort(ds);
        if (!is_fin && !need_exhaust.count(dt->id())) continue;
        if (!exhaust_seen_.insert(dt->id()).second) continue;
        SortSymbol* dsym = ds->symbol();
        const auto& dcs = dsym->dt_constructors();
        if (dcs.empty()) continue;

        // Assert exhaustion: (is_c1 dt) | ... | (is_ck dt)
        // And for each constructor c: (is_c dt) => dt = c(sel_1(dt), ..., sel_n(dt))
        std::vector<Literal> ex_lits;
        for (const auto& dc : dcs) {
            CCTerm* t_app = get_or_create_tester_term(dt, dc.name);
            CCEquality* teq = get_or_create_eq(t_app, cc_.true_cc());
            if (teq) ex_lits.push_back(teq->get_pos_lit());

            // Build reconstruction term c(sel_1(dt), ..., sel_n(dt)) only when tester matches
            std::vector<CCTerm*> sel_cc_args;
            std::vector<Term*> sel_terms;
            std::vector<Sort*> sel_sorts;
            for (size_t k = 0; k < dc.selectors.size(); ++k) {
                Sort* ss = dc.selector_sorts[k]->map_sort(ds->args())->real_sort();
                sel_sorts.push_back(ss);
                Sort* p1[1] = {ds};
                FunctionSymbol* sf = th_.get_function_with_result(dc.selectors[k], {}, ss, p1);
                Term* st = th_.term(sf, dt->flat_term());
                CCTerm* scc = cc_.get_cc_term(st);
                if (!scc) {
                    CCAppTerm* sapp = cc_.create_app_term(st, sf, {dt});
                    sels_.push_back(sapp); // register selector without triggering recursive exhaust on infinite sorts
                    if (is_fin && ss->is_datatype_sort()) {
                        register_dt_term(sapp);
                    }
                    if (ss->is_numeric_sort() && cc_.linar()) {
                        cc_.linar()->add_shared_term(sapp, SMTAffineTerm(st));
                    }
                    if (ss->is_bool_sort()) {
                        CCEquality* eq_t = cc_.create_equality(sapp, cc_.true_cc());
                        CCEquality* eq_f = cc_.create_equality(sapp, cc_.false_cc());
                        if (eq_t && eq_f) {
                            engine_.add_formula_clause({eq_t->get_pos_lit(), eq_f->get_pos_lit()},
                                engine_.own_annotation<TautologyAnnotation>("excludedMiddle"));
                        }
                    }
                    if (ss->is_bitvec_sort()) {
                        uint32_t w = ss->bitvec_width();
                        if (w > 0 && w <= 4) {
                            std::vector<Literal> dom_lits;
                            const uint64_t nvals = 1ULL << w;
                            dom_lits.reserve(nvals);
                            for (uint64_t v = 0; v < nvals; ++v) {
                                Term* bt = th_.bitvec_const(BigInt(v), w);
                                CCTerm* bcc = cc_.get_cc_term(bt);
                                if (!bcc) bcc = cc_.create_base_term(bt);
                                CCEquality* eq_v = cc_.create_equality(sapp, bcc);
                                if (eq_v) dom_lits.push_back(eq_v->get_pos_lit());
                            }
                            if (!dom_lits.empty()) {
                                engine_.add_formula_clause(std::move(dom_lits),
                                    engine_.own_annotation<TautologyAnnotation>("bvFiniteDomain"));
                            }
                        }
                        if (w > 0 && cc_.linar()) {
                            Sort* p1_bv[1] = {ss};
                            if (FunctionSymbol* u2i = th_.get_function(smtlib::UBV_TO_INT, p1_bv)) {
                                Term* ut = th_.term(u2i, st);
                                if (!cc_.get_cc_term(ut)) {
                                    CCAppTerm* uapp = cc_.create_app_term(ut, u2i, {sapp});
                                    cc_.linar()->add_shared_term(uapp, SMTAffineTerm(ut));
                                    if (th_.int_sort()) {
                                        BigInt hi = BigInt::pow2(w) - BigInt(1);
                                        Sort* i2[2] = {th_.int_sort(), th_.int_sort()};
                                        FunctionSymbol* leq_f = th_.get_function(smtlib::LEQ, i2);
                                        SMTAffineTerm low_aff;
                                        low_aff.add(Rational::mone(), ut);
                                        Term* lb_t = th_.term(leq_f, th_.numeral(0, th_.int_sort()), ut);
                                        Literal lb = cc_.linar()->create_bound_lit(low_aff, false, true, lb_t);
                                        if (!lb.is_null()) {
                                            engine_.add_formula_clause({lb},
                                                engine_.own_annotation<TautologyAnnotation>("bvRange"));
                                        }
                                        SMTAffineTerm hi_aff(ut);
                                        hi_aff.add(Rational::value_of(hi, BigInt(1)).negate());
                                        Term* ub_t = th_.term(leq_f, ut, th_.numeral(hi, th_.int_sort()));
                                        Literal ub = cc_.linar()->create_bound_lit(hi_aff, false, true, ub_t);
                                        if (!ub.is_null()) {
                                            engine_.add_formula_clause({ub},
                                                engine_.own_annotation<TautologyAnnotation>("bvRange"));
                                        }
                                    }
                                }
                            }
                        }
                    }
                    scc = sapp;
                } else if (is_fin && ss->is_datatype_sort()) {
                    register_dt_term(scc);
                }
                sel_cc_args.push_back(scc);
                sel_terms.push_back(st);
            }
            FunctionSymbol* cf = th_.get_function_with_result(dc.name, {}, ds, sel_sorts);
            Term* ct = th_.term(cf, sel_terms);
            CCTerm* ccc = cc_.get_cc_term(ct);
            if (!ccc) {
                CCAppTerm* capp = cc_.create_app_term(ct, cf, sel_cc_args);
                register_constructor(capp);
                ccc = capp;
            }
            CCEquality* req = get_or_create_eq(dt, ccc);
            if (teq && req) {
                auto* ann = engine_.own_annotation<CCAnnotation>(
                    CCAnnotation::Kind::DataType, "dtMatch",
                    std::vector<Term*>{dt->flat_term()});
                engine_.add_formula_clause({teq->get_neg_lit(), req->get_pos_lit()}, ann);
            }
        }
        if (!ex_lits.empty()) {
            auto* ann = engine_.own_annotation<CCAnnotation>(
                CCAnnotation::Kind::DataType, "dtExhaust",
                std::vector<Term*>{dt->flat_term()});
            engine_.add_formula_clause(std::move(ex_lits), ann);
        }
    }
    return nullptr;
}

Clause* DataTypeTheory::check_acyclicity() {
    // Build directed dependency graph on DT equivalence class representatives:
    // If constructor c(a_1..a_k) is in class R, add edges R -> a_i.rep() via edge (c, a_i).
    // Any cycle in this graph is a datatype occurs-check conflict!
    std::map<uint32_t, std::vector<std::pair<CCAppTerm*, CCTerm*>>> adj;
    std::map<uint32_t, CCTerm*> rep_of_id;
    for (CCAppTerm* ctor : ctors_) {
        CCTerm* r = ctor->rep();
        rep_of_id[r->id()] = r;
        for (CCTerm* arg : ctor->args()) {
            if (arg->sort()->is_datatype_sort()) {
                adj[r->id()].push_back({ctor, arg});
            }
        }
    }

    // DFS cycle detection (deterministic order by CC representative id)
    std::unordered_map<uint32_t, int> color; // 0=unvis, 1=active, 2=done
    std::vector<std::pair<CCAppTerm*, CCTerm*>> stack_edges;
    std::vector<CCTerm*> stack_nodes;

    std::function<Clause*(CCTerm*)> dfs = [&](CCTerm* u) -> Clause* {
        color[u->id()] = 1;
        stack_nodes.push_back(u);
        auto it = adj.find(u->id());
        if (it != adj.end()) {
            for (auto& [ctor, arg] : it->second) {
                CCTerm* v = arg->rep();
                int c = color[v->id()];
                if (c == 1) {
                    // Found cycle starting at v! Collect equality reasons connecting the cycle
                    std::vector<Literal> reasons;
                    size_t start = 0;
                    for (size_t i = 0; i < stack_nodes.size(); ++i) {
                        if (stack_nodes[i] == v) { start = i; break; }
                    }
                    // Link closing edge ctor -> arg -> ...
                    for (size_t i = start; i < stack_edges.size(); ++i) {
                        CCAppTerm* ec = stack_edges[i].first;
                        CCTerm* ea = stack_edges[i].second;
                        cc_.explain_eq(stack_nodes[i], ec, reasons);
                        if (i + 1 < stack_nodes.size()) {
                            cc_.explain_eq(ea, stack_nodes[i + 1], reasons);
                        }
                    }
                    cc_.explain_eq(u, ctor, reasons);
                    cc_.explain_eq(arg, v, reasons);
                    auto* ann = engine_.own_annotation<CCAnnotation>(
                        CCAnnotation::Kind::DataType, "dtCycle",
                        std::vector<Term*>{ctor->flat_term()});
                    return cc_.make_conflict_from_reasons(reasons, ann);
                }
                if (c == 0) {
                    stack_edges.push_back({ctor, arg});
                    if (Clause* conflict = dfs(v)) return conflict;
                    stack_edges.pop_back();
                }
            }
        }
        stack_nodes.pop_back();
        color[u->id()] = 2;
        return nullptr;
    };

    for (auto& [rep_id, _] : adj) {
        if (color[rep_id] == 0) {
            if (Clause* conflict = dfs(rep_of_id[rep_id])) return conflict;
        }
    }
    return nullptr;
}

Clause* DataTypeTheory::check_bv_bridge() {
    // ubv_to_int / bv2nat / sbv_to_int are injective on each fixed BitVec sort (_ BitVec w):
    //   f(a) = f(b) => a = b.
    // Enforce this in CC whenever DatatypeTheory is active (BV lowered via bv_to_int).
    std::vector<CCAppTerm*> u_apps;
    std::vector<CCAppTerm*> s_apps;
    for (CCTerm* t : cc_.all_terms()) {
        if (!t || !t->is_app()) continue;
        CCAppTerm* app = t->as_app();
        if (app->num_args() != 1) continue;
        if (!app->arg(0)->sort()->real_sort()->is_bitvec_sort()) continue;
        std::string_view nm = app->func()->name();
        if (nm == smtlib::UBV_TO_INT || nm == smtlib::BV2NAT || nm == "bv2int") {
            u_apps.push_back(app);
        } else if (nm == smtlib::SBV_TO_INT) {
            s_apps.push_back(app);
        }
    }
    auto enforce_inj = [&](const std::vector<CCAppTerm*>& apps, const char* rule) -> Clause* {
        const size_t n = apps.size();
        for (size_t i = 0; i < n; ++i) {
            CCAppTerm* a1 = apps[i];
            CCTerm* x1 = a1->arg(0);
            for (size_t j = i + 1; j < n; ++j) {
                CCAppTerm* a2 = apps[j];
                CCTerm* x2 = a2->arg(0);
                if (!x1->sort()->equals_sort(x2->sort())) continue;
                if (a1->rep() != a2->rep()) continue;
                if (x1->rep() == x2->rep()) continue;
                uint64_t key = unordered_pair_key(a1->id(), a2->id());
                if (!bv_inj_seen_.insert(key).second) continue;
                std::vector<Literal> lits;
                CCEquality* feq = get_or_create_eq(a1, a2);
                if (feq) lits.push_back(feq->get_neg_lit());
                CCEquality* xeq = get_or_create_eq(x1, x2);
                if (xeq) lits.push_back(xeq->get_pos_lit());
                auto* ann = engine_.own_annotation<CCAnnotation>(
                    CCAnnotation::Kind::DataType, rule,
                    std::vector<Term*>{a1->flat_term(), a2->flat_term()});
                Clause* cls = engine_.add_formula_clause(std::move(lits), ann);
                if (cls && (cls->empty() || engine_.has_conflict())) return cls;
            }
        }
        return nullptr;
    };
    if (Clause* c = enforce_inj(u_apps, "ubv2intInj")) return c;
    if (Clause* c = enforce_inj(s_apps, "sbv2intInj")) return c;
    return nullptr;
}

Clause* DataTypeTheory::checkpoint() {
    if (ctors_.empty()) return nullptr;
    if (Clause* c = check_constructors()) return c;
    if (Clause* c = check_selectors()) return c;
    if (Clause* c = check_bv_bridge()) return c;
    if (Clause* c = check_testers()) return c;
    if (Clause* c = check_acyclicity()) return c;
    return cc_.drain_merges();
}

Clause* DataTypeTheory::final_check() {
    if (dt_terms_.empty()) return nullptr;
    if (Clause* c = check_constructors()) return c;
    if (Clause* c = check_selectors()) return c;
    if (Clause* c = check_bv_bridge()) return c;
    if (Clause* c = check_testers()) return c;
    if (Clause* c = check_exhaustiveness()) return c;
    if (Clause* c = check_acyclicity()) return c;
    return cc_.drain_merges();
}

void DataTypeTheory::backtrack_all() {}

void DataTypeTheory::push() {
    dt_marks_.push_back(dt_terms_.size());
    ctor_marks_.push_back(ctors_.size());
    sel_marks_.push_back(sels_.size());
    tester_marks_.push_back(testers_.size());
}

void DataTypeTheory::pop() {
    size_t dm = dt_marks_.back(); dt_marks_.pop_back();
    while (dt_terms_.size() > dm) {
        dt_registered_.erase(dt_terms_.back()->id());
        dt_terms_.pop_back();
    }
    ctors_.resize(ctor_marks_.back()); ctor_marks_.pop_back();
    sels_.resize(sel_marks_.back()); sel_marks_.pop_back();
    testers_.resize(tester_marks_.back()); tester_marks_.pop_back();
    sel_axiom_seen_.clear();
    test_axiom_seen_.clear();
    inj_seen_.clear();
    dist_seen_.clear();
    exhaust_seen_.clear();
    bv_inj_seen_.clear();
}

} // namespace helix
