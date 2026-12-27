#include "sygus/sygus_grammar_norm.hpp"

#include "logic/exceptions.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <numeric>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::sygus {

namespace {

// Resolves an OP_APP rule's FunctionSymbol* if not already populated.
void try_resolve_rule_op(Theory& th, const SygusGrammar& g, GrammarRule& rule) {
    if (rule.kind != GrammarRule::Kind::OP_APP || rule.op_sym != nullptr || rule.op_name.empty()) {
        return;
    }
    std::vector<Sort*> ps;
    ps.reserve(rule.arg_nts.size());
    for (NtId c : rule.arg_nts) {
        if (c >= g.num_nonterminals()) return;
        ps.push_back(g.nt(c).sort);
    }
    std::vector<std::string_view> idx_svs;
    idx_svs.reserve(rule.op_indices.size());
    for (const auto& ix : rule.op_indices) idx_svs.emplace_back(ix);
    try {
        rule.op_sym = th.get_function_with_result(rule.op_name, idx_svs, rule.op_return_sort, ps);
    } catch (const SMTLIBException&) {
        // Leave unresolved; instantiate_rule will attempt resolution via Theory::term.
    }
}

// If `body` is a single ApplicationTerm whose arguments are distinct template_slots
// (covering all slots, none used more than once, and not a define-fun), simplify back
// to an OP_APP so downstream symmetry breaking recognizes the operator directly.
bool try_simplify_template_to_op(GrammarRule& rule) {
    if (rule.kind != GrammarRule::Kind::TEMPLATE_TERM || !rule.payload ||
        !rule.payload->is_application()) {
        return false;
    }
    const auto* app = rule.payload->as_app();
    FunctionSymbol* fs = app->function();
    if (!fs || fs->is_defined()) return false;
    if (app->num_params() != rule.template_slots.size()) return false;

    std::unordered_map<TermVariable*, size_t> slot_to_pos;
    slot_to_pos.reserve(rule.template_slots.size() * 2 + 1);
    for (size_t i = 0; i < rule.template_slots.size(); ++i) {
        slot_to_pos[rule.template_slots[i]] = i;
    }

    std::vector<NtId> new_arg_nts;
    new_arg_nts.reserve(app->num_params());
    std::vector<bool> used(rule.template_slots.size(), false);
    for (Term* p : app->parameters()) {
        if (!p->is_variable()) return false;
        auto it = slot_to_pos.find(p->as_var());
        if (it == slot_to_pos.end() || used[it->second]) return false;
        used[it->second] = true;
        new_arg_nts.push_back(rule.arg_nts[it->second]);
    }

    uint32_t w = rule.weight;
    rule = GrammarRule::make_op(fs, std::move(new_arg_nts), w);
    return true;
}

// Compacts template_slots / arg_nts to drop slots that disappeared after define-fun expansion.
void compact_template_rule(GrammarRule& rule) {
    if (rule.kind != GrammarRule::Kind::TEMPLATE_TERM || !rule.payload) return;

    auto fvs = rule.payload->free_vars();
    std::unordered_set<TermVariable*> fv_set(fvs.begin(), fvs.end());

    std::vector<TermVariable*> kept_slots;
    std::vector<NtId> kept_nts;
    kept_slots.reserve(rule.template_slots.size());
    kept_nts.reserve(rule.arg_nts.size());
    for (size_t i = 0; i < rule.template_slots.size(); ++i) {
        if (fv_set.count(rule.template_slots[i])) {
            kept_slots.push_back(rule.template_slots[i]);
            kept_nts.push_back(rule.arg_nts[i]);
        }
    }
    rule.template_slots = std::move(kept_slots);
    rule.arg_nts = std::move(kept_nts);

    if (rule.arg_nts.empty()) {
        if (rule.payload->is_variable()) {
            rule.kind = GrammarRule::Kind::VAR;
        } else if (rule.payload->free_vars().empty()) {
            rule.kind = GrammarRule::Kind::CONSTANT;
        }
        return;
    }
    try_simplify_template_to_op(rule);
}

bool rules_structurally_equal(const GrammarRule& a, const GrammarRule& b) noexcept {
    if (a.kind != b.kind) return false;
    if (a.arg_nts != b.arg_nts) return false;
    switch (a.kind) {
        case GrammarRule::Kind::CONSTANT:
        case GrammarRule::Kind::VAR:
            return a.payload == b.payload;
        case GrammarRule::Kind::ANY_CONSTANT:
            return true;
        case GrammarRule::Kind::OP_APP:
            if (a.op_sym && b.op_sym) return a.op_sym == b.op_sym;
            return a.op_sym == b.op_sym && a.op_name == b.op_name &&
                   a.op_indices == b.op_indices && a.op_return_sort == b.op_return_sort;
        case GrammarRule::Kind::TEMPLATE_TERM:
            return a.payload == b.payload && a.template_slots == b.template_slots;
    }
    return false;
}

// Enumerates up to `max_perms` permutations of `arg_nts` that preserve each position's NtId.
// Calls `callback(perm)` where `perm[pos]` is the generic variable placed at position `pos`.
// Stops early if `callback` returns true.
bool for_each_nt_preserving_perm(
    const std::vector<NtId>& arg_nts,
    const std::vector<Term*>& base_gen_args,
    size_t max_perms,
    const std::function<bool(std::span<Term* const>)>& callback) {
    // Always test identity permutation first.
    if (callback(base_gen_args)) return true;
    if (arg_nts.size() <= 1 || max_perms <= 1) return false;

    // Group argument positions by NtId.
    std::vector<std::vector<size_t>> groups;
    std::unordered_map<NtId, size_t> nt_to_group;
    for (size_t i = 0; i < arg_nts.size(); ++i) {
        auto it = nt_to_group.find(arg_nts[i]);
        if (it == nt_to_group.end()) {
            nt_to_group[arg_nts[i]] = groups.size();
            groups.push_back({i});
        } else {
            groups[it->second].push_back(i);
        }
    }

    // Keep only groups with >= 2 occurrences (groups of size 1 have only identity permutation).
    std::vector<std::vector<size_t>> active_groups;
    for (auto& grp : groups) {
        if (grp.size() >= 2) active_groups.push_back(std::move(grp));
    }
    if (active_groups.empty()) return false;

    // Maintain a current permutation index array per active group.
    std::vector<std::vector<size_t>> group_perms(active_groups.size());
    for (size_t g = 0; g < active_groups.size(); ++g) {
        group_perms[g].resize(active_groups[g].size());
        std::iota(group_perms[g].begin(), group_perms[g].end(), 0);
    }

    std::vector<Term*> cur_args = base_gen_args;
    size_t tested = 1; // identity already tested

    while (tested < max_perms) {
        // Advance mixed-radix odometer over std::next_permutation for each active group.
        bool advanced = false;
        for (size_t g = active_groups.size(); g > 0; --g) {
            size_t gi = g - 1;
            if (std::next_permutation(group_perms[gi].begin(), group_perms[gi].end())) {
                advanced = true;
                break;
            }
            // Reset this group to identity and carry to previous group.
            std::iota(group_perms[gi].begin(), group_perms[gi].end(), 0);
        }
        if (!advanced) break;

        // Materialize permuted generic args.
        for (size_t gi = 0; gi < active_groups.size(); ++gi) {
            const auto& positions = active_groups[gi];
            const auto& perm = group_perms[gi];
            for (size_t k = 0; k < positions.size(); ++k) {
                cur_args[positions[k]] = base_gen_args[positions[perm[k]]];
            }
        }
        ++tested;
        if (callback(cur_args)) return true;
    }
    return false;
}

} // namespace

GrammarNormStats SygusGrammarNorm::normalize(Theory& th,
                                             SygusGrammar& grammar,
                                             const RewriteFn& rewriter,
                                             bool minimize) {
    GrammarNormStats stats;
    if (grammar.empty()) return stats;

    // Step 1: Prune initially unproductive / unreachable NTs before expansion
    // so unused slots from expanded define-funs can only come from productive NTs.
    const size_t initial_nts = grammar.num_nonterminals();
    grammar.prune_unproductive();
    if (!grammar.is_well_founded()) {
        stats.nts_pruned = initial_nts - grammar.num_nonterminals();
        return stats;
    }

    // Step 2: Resolve OP_APP symbols and expand define-fun definitions inside rules.
    for (auto& nt_desc : grammar.nonterminals) {
        for (auto& rule : nt_desc.rules) {
            if (rule.kind == GrammarRule::Kind::CONSTANT) {
                if (rule.payload) {
                    Term* t = strip_annotations(formula_unlet(rule.payload));
                    if (th.has_defined_funs()) {
                        t = expand_definitions(th, t);
                    }
                    if (t != rule.payload) {
                        rule.payload = t;
                        ++stats.rules_expanded;
                    }
                }
            } else if (rule.kind == GrammarRule::Kind::TEMPLATE_TERM) {
                if (rule.payload) {
                    Term* t = strip_annotations(formula_unlet(rule.payload));
                    if (th.has_defined_funs()) {
                        t = expand_definitions(th, t);
                    }
                    if (t != rule.payload) {
                        rule.payload = t;
                        ++stats.rules_expanded;
                    }
                    compact_template_rule(rule);
                }
            } else if (rule.kind == GrammarRule::Kind::OP_APP) {
                try_resolve_rule_op(th, grammar, rule);
                if (rule.op_sym && rule.op_sym->is_defined() && rule.op_sym->definition()) {
                    FunctionSymbol* fs = rule.op_sym;
                    auto dvars = fs->definition_vars();
                    if (dvars.size() == rule.arg_nts.size()) {
                        Term* def = strip_annotations(formula_unlet(fs->definition()));
                        def = expand_definitions(th, def);

                        std::vector<TermVariable*> slots;
                        slots.reserve(dvars.size());
                        std::unordered_map<TermVariable*, Term*> subst;
                        subst.reserve(dvars.size() * 2 + 1);
                        for (size_t i = 0; i < dvars.size(); ++i) {
                            TermVariable* slot =
                                th.create_fresh_term_variable("__sygus_slot", dvars[i]->sort());
                            slots.push_back(slot);
                            subst[dvars[i]] = slot;
                        }
                        Term* expanded = subst.empty() ? def : substitute_term(th, def, subst);

                        rule.kind = GrammarRule::Kind::TEMPLATE_TERM;
                        rule.payload = expanded;
                        rule.template_slots = std::move(slots);
                        rule.op_sym = nullptr;
                        rule.op_name.clear();
                        rule.op_indices.clear();
                        rule.op_return_sort = nullptr;
                        compact_template_rule(rule);
                        ++stats.rules_expanded;
                    }
                }
            }
        }
    }

    // Step 3: Prune again in case define-fun expansion dropped child NT references.
    grammar.prune_unproductive();

    // Step 4: Remove exact structural duplicate rules per NT (keeping minimum weight).
    for (auto& nt_desc : grammar.nonterminals) {
        std::vector<GrammarRule> deduped;
        deduped.reserve(nt_desc.rules.size());
        for (auto& rule : nt_desc.rules) {
            bool merged = false;
            for (auto& existing : deduped) {
                if (rules_structurally_equal(existing, rule)) {
                    existing.weight = std::min(existing.weight, rule.weight);
                    ++stats.rules_removed_duplicate;
                    merged = true;
                    break;
                }
            }
            if (!merged) deduped.push_back(std::move(rule));
        }
        nt_desc.rules = std::move(deduped);
    }

    // Step 5: Static redundancy elimination via generic-argument substitution,
    // argument-NT-preserving permutations, and the rewriter callback.
    if (minimize) {
        constexpr size_t kMaxPermsPerRule = 24;

        // Canonical generic variables cached per (NtId, occurrence_index).
        // Using fresh variables guarantees zero collision with formal_params or declare-var.
        std::vector<std::vector<TermVariable*>> gen_vars(grammar.num_nonterminals());
        auto get_gen_var = [&](NtId nt_id, size_t occ) -> TermVariable* {
            auto& vec = gen_vars[nt_id];
            while (vec.size() <= occ) {
                std::string prefix = "__sygus_gen_" + std::to_string(nt_id) + "_" +
                                     std::to_string(vec.size());
                vec.push_back(th.create_fresh_term_variable(prefix, grammar.nt(nt_id).sort));
            }
            return vec[occ];
        };

        for (NtId nt_id = 0; nt_id < grammar.num_nonterminals(); ++nt_id) {
            auto& rules = grammar.nonterminals[nt_id].rules;
            if (rules.empty()) continue;

            // Process rules in ascending (arity, weight, orig_idx) so simpler/cheaper rules
            // always dominate redundant higher-arity/higher-weight rules.
            std::vector<size_t> order(rules.size());
            std::iota(order.begin(), order.end(), 0);
            std::stable_sort(order.begin(), order.end(), [&](size_t a, size_t b) {
                if (rules[a].arg_nts.size() != rules[b].arg_nts.size()) {
                    return rules[a].arg_nts.size() < rules[b].arg_nts.size();
                }
                if (rules[a].weight != rules[b].weight) {
                    return rules[a].weight < rules[b].weight;
                }
                return a < b;
            });

            std::vector<bool> keep(rules.size(), false);
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_forms;
            seen_forms.reserve(rules.size() * 2 + 1);

            for (size_t ridx : order) {
                const auto& rule = rules[ridx];
                if (rule.kind == GrammarRule::Kind::ANY_CONSTANT) {
                    keep[ridx] = true;
                    continue;
                }

                // Build canonical generic arguments grouped by child NtId.
                std::unordered_map<NtId, size_t> nt_counts;
                std::vector<Term*> base_args;
                base_args.reserve(rule.arg_nts.size());
                for (NtId c : rule.arg_nts) {
                    size_t occ = nt_counts[c]++;
                    base_args.push_back(get_gen_var(c, occ));
                }

                // Collect self-generic variables for self-identity detection (nt -> nt).
                const size_t self_occ_count = nt_counts.count(nt_id) ? nt_counts[nt_id] : 0;
                auto is_self_identity = [&](Term* t) -> bool {
                    if (!t || !t->is_variable() || self_occ_count == 0) return false;
                    for (size_t j = 0; j < self_occ_count; ++j) {
                        if (t == gen_vars[nt_id][j]) return true;
                    }
                    return false;
                };

                Term* base_canon = nullptr;
                bool first_perm = true;
                bool redundant = for_each_nt_preserving_perm(
                    rule.arg_nts, base_args, kMaxPermsPerRule,
                    [&](std::span<Term* const> perm_args) -> bool {
                        Term* inst = SygusGrammar::instantiate_rule(th, rule, perm_args);
                        if (!inst) return false;
                        Term* rw = rewriter ? rewriter(inst) : inst;
                        if (!rw) rw = inst;
                        if (first_perm) {
                            base_canon = rw;
                            first_perm = false;
                        }
                        if (is_self_identity(rw)) return true;
                        if (seen_forms.count(rw) > 0) return true;
                        return false;
                    });

                if (redundant) {
                    ++stats.rules_removed_redundant;
                } else {
                    keep[ridx] = true;
                    if (base_canon) seen_forms.insert(base_canon);
                }
            }

            // Preserve original relative rule ordering for kept rules.
            std::vector<GrammarRule> kept_rules;
            kept_rules.reserve(rules.size());
            for (size_t i = 0; i < rules.size(); ++i) {
                if (keep[i]) kept_rules.push_back(std::move(rules[i]));
            }
            rules = std::move(kept_rules);
        }

        // Prune any NTs that became unreachable after eliminating redundant rules.
        grammar.prune_unproductive();
    }

    if (initial_nts > grammar.num_nonterminals()) {
        stats.nts_pruned = initial_nts - grammar.num_nonterminals();
    }
    return stats;
}

} // namespace helix::sygus
