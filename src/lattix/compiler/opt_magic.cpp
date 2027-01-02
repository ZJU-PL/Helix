#include "opt_magic.hpp"
#include "cpp_expr_scan.hpp"

#include <algorithm>
#include <queue>
#include <set>
#include <unordered_map>
#include <unordered_set>

namespace lattix::compiler {

namespace {

bool is_all_free(const std::string& bf) {
    return bf.find('b') == std::string::npos;
}

std::string magic_rel_name(const std::string& rel, const std::string& bf) {
    return "magic_" + rel + "_" + bf;
}

std::string adorned_rel_name(const std::string& rel, const std::string& bf) {
    if (is_all_free(bf)) {
        return rel;
    }
    return "__adorned_" + rel + "_" + bf;
}

bool all_free_vars_bound(const std::string& expr, const std::unordered_set<std::string>& bound) {
    if (is_wildcard_expr(expr)) {
        return false;
    }
    if (auto id = expr_as_simple_ident(expr)) {
        return bound.contains(*id);
    }
    auto fvs = extract_free_vars(expr);
    for (const auto& v : fvs) {
        if (!bound.contains(v)) {
            return false;
        }
    }
    return true;
}

std::vector<std::string> body_item_bound_vars(const HirBodyItem& bi) {
    std::vector<std::string> out;
    if (const auto* bc = std::get_if<HirBodyClause>(&bi)) {
        for (const auto& arg : bc->args) {
            if (auto id = expr_as_simple_ident(arg)) {
                out.push_back(*id);
            }
        }
        for (const auto& cc : bc->cond_clauses) {
            auto pv = pattern_bound_vars(cc.pat);
            out.insert(out.end(), pv.begin(), pv.end());
        }
    } else if (const auto* gen = std::get_if<GeneratorClause>(&bi)) {
        out = pattern_bound_vars(gen->pat);
    } else if (const auto* cond = std::get_if<CondClause>(&bi)) {
        out = pattern_bound_vars(cond->pat);
    } else if (const auto* agg = std::get_if<HirAggClause>(&bi)) {
        out = pattern_bound_vars(agg->pat);
    }
    return out;
}

} // namespace

bool apply_magic_sets(HirProgram& hir) {
    if (hir.queries.empty()) {
        return false;
    }

    // 1. Normalize multi-head rules into single-head rules so each head predicate can be adorned cleanly.
    std::vector<HirRule> single_head_rules;
    for (const auto& r : hir.rules) {
        for (const auto& h : r.heads) {
            HirRule sr;
            sr.heads.push_back(h);
            sr.body = r.body;
            sr.span = r.span;
            single_head_rules.push_back(std::move(sr));
        }
    }

    // 2. Classify IDB relations (those appearing in at least one rule head) and
    //    relations that MUST remain unadorned (lattices, explicit BYODS providers like eqrel/trrel,
    //    or relations referenced inside negation/aggregation).
    std::unordered_map<std::string, std::vector<std::size_t>> idb_rules;
    for (std::size_t i = 0; i < single_head_rules.size(); ++i) {
        idb_rules[single_head_rules[i].heads[0].rel].push_back(i);
    }

    std::unordered_set<std::string> unadorned_only;
    for (const auto& name : hir.relation_order) {
        const auto& info = hir.relations.at(name);
        if (info.is_lattice) {
            unadorned_only.insert(name);
        }
        // Explicit BYODS relations (other than default_ds / btree_rel) compute closure internally;
        // do not restrict them via magic sets.
        if (info.explicit_ds && info.ds.has_value() &&
            info.ds->provider != "lattix::byods::default_ds" &&
            info.ds->provider != "lattix::byods::btree_rel") {
            unadorned_only.insert(name);
        }
    }
    // Pure base-data / generator-populated relations (all defining rules have zero relation body
    // clauses, e.g. facts or `for x in iota(...)`) act as EDBs: materialize them once unadorned
    // rather than re-running generators per magic key.
    for (const auto& [rel, r_indices] : idb_rules) {
        bool has_any_rel_body = false;
        for (std::size_t idx : r_indices) {
            for (const auto& bi : single_head_rules[idx].body) {
                if (std::holds_alternative<HirBodyClause>(bi) ||
                    std::holds_alternative<HirAggClause>(bi)) {
                    has_any_rel_body = true;
                    break;
                }
            }
            if (has_any_rel_body) break;
        }
        if (!has_any_rel_body) {
            unadorned_only.insert(rel);
        }
    }
    for (const auto& r : single_head_rules) {
        for (const auto& bi : r.body) {
            if (const auto* agg = std::get_if<HirAggClause>(&bi)) {
                unadorned_only.insert(agg->rel);
            }
        }
    }

    auto is_adornable_idb = [&](const std::string& rel) -> bool {
        return idb_rules.contains(rel) && !unadorned_only.contains(rel);
    };

    // 3. Seed worklist from `hir.queries`.
    using AdornedPred = std::pair<std::string, std::string>; // (orig_rel, bf_string)
    std::set<AdornedPred> visited;
    std::queue<AdornedPred> worklist;
    std::vector<HirRule> new_rules;
    std::set<std::string> added_relations;

    auto ensure_magic_rel = [&](const std::string& rel, const std::string& bf) -> std::string {
        std::string mname = magic_rel_name(rel, bf);
        if (!hir.relations.contains(mname)) {
            const auto& orig = hir.relations.at(rel);
            RelationInfo minfo;
            minfo.name = mname;
            minfo.is_lattice = false;
            minfo.ds = hir.config.default_ds;
            minfo.span = orig.span;
            for (std::size_t c = 0; c < bf.size(); ++c) {
                if (bf[c] == 'b') {
                    minfo.field_types.push_back(orig.field_types[c]);
                }
            }
            hir.relation_order.push_back(mname);
            hir.relations[mname] = std::move(minfo);
            added_relations.insert(mname);
        }
        return mname;
    };

    auto ensure_adorned_rel = [&](const std::string& rel, const std::string& bf) -> std::string {
        std::string aname = adorned_rel_name(rel, bf);
        if (!hir.relations.contains(aname)) {
            const auto& orig = hir.relations.at(rel);
            RelationInfo ainfo = orig;
            ainfo.name = aname;
            ainfo.init_expr = std::nullopt;
            hir.relation_order.push_back(aname);
            hir.relations[aname] = std::move(ainfo);
            added_relations.insert(aname);
        }
        return aname;
    };

    auto enqueue = [&](const std::string& rel, const std::string& bf) {
        if (!idb_rules.contains(rel)) return;
        std::string effective_bf = is_adornable_idb(rel) ? bf : std::string(hir.relations.at(rel).arity(), 'f');
        AdornedPred key{rel, effective_bf};
        if (visited.insert(key).second) {
            if (!is_all_free(effective_bf)) {
                ensure_magic_rel(rel, effective_bf);
                ensure_adorned_rel(rel, effective_bf);
            }
            worklist.push(key);
        }
    };

    bool any_magic_bound = false;
    int fresh_counter = 0;

    for (const auto& q : hir.queries) {
        const auto& rinfo = hir.relations.at(q.rel);
        std::string bf(rinfo.arity(), 'f');
        std::vector<std::string> seed_args;
        std::vector<std::string> proj_args;
        if (!q.args.empty()) {
            for (std::size_t c = 0; c < q.args.size(); ++c) {
                if (!is_wildcard_expr(q.args[c]) && !expr_as_simple_ident(q.args[c]).has_value()) {
                    // Constant or ground expression (e.g. `0`, `42`, `kSource`)
                    bf[c] = 'b';
                    seed_args.push_back(q.args[c]);
                    proj_args.push_back(q.args[c]);
                } else {
                    bf[c] = 'f';
                    proj_args.push_back("__mqv_" + std::to_string(fresh_counter++));
                }
            }
        }
        enqueue(q.rel, bf);
        if (!is_all_free(bf) && is_adornable_idb(q.rel)) {
            any_magic_bound = true;
            std::string mname = ensure_magic_rel(q.rel, bf);
            std::string aname = ensure_adorned_rel(q.rel, bf);

            // Seed fact: magic_<rel>_<bf>(seed_args...);
            HirRule seed;
            seed.heads.push_back(HirHeadClause{mname, seed_args, q.span});
            seed.span = q.span;
            new_rules.push_back(std::move(seed));

            // Projection rule back into original query relation so callers reading `prog.<rel>`
            // get the exact query answers!
            HirRule proj;
            proj.heads.push_back(HirHeadClause{q.rel, proj_args, q.span});
            HirBodyClause pbc;
            pbc.rel = aname;
            pbc.args = proj_args;
            pbc.span = q.span;
            proj.body.push_back(std::move(pbc));
            proj.span = q.span;
            new_rules.push_back(std::move(proj));
        }
    }

    // 4. Top-down SIP (Sideways Information Passing) adornment & demand-rule synthesis.
    std::set<std::string> seen_demand_sigs;

    while (!worklist.empty()) {
        auto [rel, bf] = worklist.front();
        worklist.pop();

        const bool has_bound = !is_all_free(bf);
        const std::string target_head_rel = has_bound ? adorned_rel_name(rel, bf) : rel;
        const std::string guard_magic_rel = has_bound ? magic_rel_name(rel, bf) : "";

        for (std::size_t r_idx : idb_rules[rel]) {
            const HirRule& orig = single_head_rules[r_idx];
            const HirHeadClause& oh = orig.heads[0];

            HirRule adorned_rule;
            adorned_rule.span = orig.span;
            adorned_rule.heads.push_back(HirHeadClause{target_head_rel, oh.args, oh.span});

            std::unordered_set<std::string> bound_vars;
            std::vector<HirBodyItem> prefix_items;
            std::vector<CondClause> deferred_head_eqs;

            // Collect variables bound by non-clause body items (for/let/if let/agg/inline conds)
            // so a magic guard never binds the same name and gets shadowed!
            std::unordered_set<std::string> shadow_risk_vars;
            for (const auto& bi : orig.body) {
                if (const auto* gen = std::get_if<GeneratorClause>(&bi)) {
                    for (const auto& v : pattern_bound_vars(gen->pat)) shadow_risk_vars.insert(v);
                } else if (const auto* cond = std::get_if<CondClause>(&bi)) {
                    for (const auto& v : pattern_bound_vars(cond->pat)) shadow_risk_vars.insert(v);
                } else if (const auto* agg = std::get_if<HirAggClause>(&bi)) {
                    for (const auto& v : pattern_bound_vars(agg->pat)) shadow_risk_vars.insert(v);
                } else if (const auto* bc = std::get_if<HirBodyClause>(&bi)) {
                    for (const auto& cc : bc->cond_clauses) {
                        for (const auto& v : pattern_bound_vars(cc.pat)) shadow_risk_vars.insert(v);
                    }
                }
            }

            // If head has bound positions, prepend `magic_<rel>_<bf>(...)` guard!
            std::vector<std::string> guard_args;
            if (has_bound) {
                for (std::size_t c = 0; c < bf.size(); ++c) {
                    if (bf[c] != 'b') continue;
                    const std::string& harg = oh.args[c];
                    if (auto id = expr_as_simple_ident(harg);
                        id && !bound_vars.contains(*id) && !shadow_risk_vars.contains(*id)) {
                        guard_args.push_back(*id);
                        bound_vars.insert(*id);
                    } else {
                        std::string fv = "__mh_" + std::to_string(fresh_counter++);
                        guard_args.push_back(fv);
                        bound_vars.insert(fv);
                        deferred_head_eqs.push_back(CondClause{
                            CondClause::Kind::If,
                            Pattern{},
                            "(" + fv + ") == (" + harg + ")",
                            oh.span});
                    }
                }
                HirBodyClause guard;
                guard.rel = guard_magic_rel;
                guard.args = guard_args;
                guard.span = orig.span;
                adorned_rule.body.push_back(guard);
                prefix_items.push_back(guard);
            }

            // Sideways Information Passing (SIP): within contiguous runs of pure HirBodyClauses,
            // greedily pick clauses with bound arguments first so demand propagates tightly
            // (e.g. `ancestor(x,z) <-- parent(x,y), ancestor(y,z)` under `fb` picks `ancestor(y,z)`
            // first because `z` is bound, pruning to only ancestors of the query target!).
            std::vector<HirBodyItem> sip_body = orig.body;
            {
                std::unordered_set<std::string> sim_bound = bound_vars;
                std::size_t i = 0;
                while (i < sip_body.size()) {
                    if (!std::holds_alternative<HirBodyClause>(sip_body[i])) {
                        for (const auto& v : body_item_bound_vars(sip_body[i])) {
                            sim_bound.insert(v);
                        }
                        ++i;
                        continue;
                    }
                    std::size_t j = i;
                    while (j < sip_body.size() && std::holds_alternative<HirBodyClause>(sip_body[j])) {
                        ++j;
                    }
                    if (j - i >= 2) {
                        std::vector<HirBodyClause> seg;
                        for (std::size_t k = i; k < j; ++k) {
                            seg.push_back(std::get<HirBodyClause>(sip_body[k]));
                        }
                        std::vector<bool> used(seg.size(), false);
                        std::vector<HirBodyClause> ordered;
                        ordered.reserve(seg.size());
                        for (std::size_t step = 0; step < seg.size(); ++step) {
                            int best = -1;
                            int best_score = -1000000;
                            for (std::size_t c = 0; c < seg.size(); ++c) {
                                if (used[c]) continue;
                                // Verify non-simple expressions & cond_clauses are grounded
                                bool ok = true;
                                std::unordered_set<std::string> after = sim_bound;
                                int bound_cnt = 0;
                                for (const auto& arg : seg[c].args) {
                                    if (auto id = expr_as_simple_ident(arg)) {
                                        if (sim_bound.contains(*id)) ++bound_cnt;
                                        after.insert(*id);
                                    } else {
                                        if (!all_free_vars_bound(arg, sim_bound)) { ok = false; break; }
                                        ++bound_cnt;
                                    }
                                }
                                if (ok) {
                                    for (const auto& cc : seg[c].cond_clauses) {
                                        if (!all_free_vars_bound(cc.expr, after)) { ok = false; break; }
                                        for (const auto& v : pattern_bound_vars(cc.pat)) after.insert(v);
                                    }
                                }
                                if (!ok) continue;
                                int sc = bound_cnt * 100 + (is_adornable_idb(seg[c].rel) ? 0 : 10);
                                if (sc > best_score) {
                                    best_score = sc;
                                    best = static_cast<int>(c);
                                }
                            }
                            if (best == -1) {
                                for (std::size_t c = 0; c < seg.size(); ++c) {
                                    if (!used[c]) { best = static_cast<int>(c); break; }
                                }
                            }
                            std::size_t pick = static_cast<std::size_t>(best);
                            used[pick] = true;
                            for (const auto& v : body_item_bound_vars(seg[pick])) sim_bound.insert(v);
                            ordered.push_back(std::move(seg[pick]));
                        }
                        for (std::size_t k = 0; k < ordered.size(); ++k) {
                            sip_body[i + k] = std::move(ordered[k]);
                        }
                    } else {
                        for (const auto& v : body_item_bound_vars(sip_body[i])) {
                            sim_bound.insert(v);
                        }
                    }
                    i = j;
                }
            }

            // Walk SIP-ordered rule body left-to-right.
            for (const auto& bi : sip_body) {
                if (const auto* bc = std::get_if<HirBodyClause>(&bi)) {
                    if (is_adornable_idb(bc->rel)) {
                        std::string sub_bf(bc->args.size(), 'f');
                        std::vector<std::string> sub_bound_args;
                        for (std::size_t c = 0; c < bc->args.size(); ++c) {
                            if (all_free_vars_bound(bc->args[c], bound_vars)) {
                                sub_bf[c] = 'b';
                                sub_bound_args.push_back(bc->args[c]);
                            }
                        }

                        enqueue(bc->rel, sub_bf);

                        if (!is_all_free(sub_bf)) {
                            any_magic_bound = true;
                            std::string sub_magic = ensure_magic_rel(bc->rel, sub_bf);
                            std::string sub_adorned = ensure_adorned_rel(bc->rel, sub_bf);

                            // Skip trivial self-tautology demand rule: magic_p(x) <-- magic_p(x)
                            bool is_tautology = (prefix_items.size() == 1);
                            if (is_tautology) {
                                if (const auto* p0 = std::get_if<HirBodyClause>(&prefix_items[0])) {
                                    is_tautology = (p0->rel == sub_magic && p0->args == sub_bound_args);
                                } else {
                                    is_tautology = false;
                                }
                            }
                            if (!is_tautology) {
                                HirRule demand;
                                demand.heads.push_back(HirHeadClause{sub_magic, sub_bound_args, bc->span});
                                demand.body = prefix_items;
                                demand.span = bc->span;
                                new_rules.push_back(std::move(demand));
                            }

                            HirBodyClause new_bc = *bc;
                            new_bc.rel = sub_adorned;
                            adorned_rule.body.push_back(new_bc);
                            prefix_items.push_back(new_bc);
                        } else {
                            adorned_rule.body.push_back(*bc);
                            prefix_items.push_back(*bc);
                        }
                    } else {
                        // Unadornable IDB (e.g. lattice/BYODS/negated) or EDB: enqueue full unadorned if IDB
                        if (idb_rules.contains(bc->rel)) {
                            enqueue(bc->rel, std::string(bc->args.size(), 'f'));
                        }
                        adorned_rule.body.push_back(*bc);
                        prefix_items.push_back(*bc);
                    }
                } else if (const auto* agg = std::get_if<HirAggClause>(&bi)) {
                    if (idb_rules.contains(agg->rel)) {
                        enqueue(agg->rel, std::string(agg->rel_args.size(), 'f'));
                    }
                    adorned_rule.body.push_back(*agg);
                    prefix_items.push_back(*agg);
                } else {
                    adorned_rule.body.push_back(bi);
                    prefix_items.push_back(bi);
                }

                for (const auto& v : body_item_bound_vars(bi)) {
                    bound_vars.insert(v);
                }
            }

            for (auto& eq : deferred_head_eqs) {
                adorned_rule.body.push_back(std::move(eq));
            }
            new_rules.push_back(std::move(adorned_rule));
        }
    }

    // If no bound magic predicates were generated at all, keep original rules cleanly.
    if (!any_magic_bound && added_relations.empty()) {
        // Still prune unreachable rules if queries only reference a subset of relations.
        if (new_rules.size() < single_head_rules.size()) {
            hir.rules = std::move(new_rules);
            recompute_hir_indices(hir);
            return true;
        }
        return false;
    }

    hir.rules = std::move(new_rules);
    recompute_hir_indices(hir);
    return true;
}

} // namespace lattix::compiler
