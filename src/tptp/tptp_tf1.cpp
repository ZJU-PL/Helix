#include "tptp/tptp_tf1.hpp"

#include <algorithm>
#include <cstdint>
#include <memory>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::tptp::detail {

// ---- TF1 Polymorphism Monomorphization ----

bool is_builtin_tptp_sort(std::string_view s) noexcept {
    return s == "$i" || s == "$o" || s == "$int" || s == "$real" || s == "$rat";
}

uint32_t type_node_depth(const TptpTypeNode& n) noexcept {
    if (n.args.empty()) return 0;
    uint32_t best = 0;
    for (const auto& a : n.args) {
        best = std::max(best, type_node_depth(a));
    }
    return best + 1;
}

std::string canonical_type_key(const TptpTypeNode& n) {
    if (n.kind == TptpTypeNode::Kind::Var) {
        return "?" + n.name;
    }
    if (n.args.empty()) {
        return n.name;
    }
    std::string out = n.name;
    out.push_back('(');
    for (size_t i = 0; i < n.args.size(); ++i) {
        if (i > 0) out.push_back(',');
        out += canonical_type_key(n.args[i]);
    }
    out.push_back(')');
    return out;
}

std::string mangle_type_for_ident(const TptpTypeNode& n) {
    std::string base = sanitize_ident(n.name);
    if (!base.empty() && base[0] == '_' && !n.name.empty() && n.name[0] == '$') {
        base.erase(0, 1);
    }
    if (n.args.empty()) return base;
    std::string out = base;
    for (const auto& a : n.args) {
        out += "__";
        out += mangle_type_for_ident(a);
    }
    return out;
}


TptpTypeNode subst_type_node(const TptpTypeNode& n, const TypeSubst& sub) {
    if (n.kind == TptpTypeNode::Kind::Var) {
        if (auto it = sub.find(n.name); it != sub.end()) {
            return it->second;
        }
        return n;
    }
    TptpTypeNode out;
    out.kind = n.kind;
    out.name = n.name;
    out.line = n.line;
    out.args.reserve(n.args.size());
    for (const auto& a : n.args) {
        out.args.push_back(subst_type_node(a, sub));
    }
    return out;
}

bool match_type_node(const TptpTypeNode& pat,
                     const TptpTypeNode& ground,
                     TypeSubst& bind) {
    if (pat.kind == TptpTypeNode::Kind::Var) {
        auto it = bind.find(pat.name);
        if (it != bind.end()) {
            return it->second == ground;
        }
        bind.emplace(pat.name, ground);
        return true;
    }
    if (pat.kind != TptpTypeNode::Kind::Atomic || ground.kind != TptpTypeNode::Kind::Atomic) {
        return false;
    }
    if (pat.name != ground.name || pat.args.size() != ground.args.size()) {
        return false;
    }
    for (size_t i = 0; i < pat.args.size(); ++i) {
        if (!match_type_node(pat.args[i], ground.args[i], bind)) return false;
    }
    return true;
}

void collect_type_vars_in_node(const TptpTypeNode& n, std::unordered_set<std::string>& out) {
    if (n.kind == TptpTypeNode::Kind::Var) {
        out.insert(n.name);
        return;
    }
    for (const auto& a : n.args) collect_type_vars_in_node(a, out);
}

bool formula_has_tf1_syntax(const TptpFormula& f, bool& out_has_arrow);

bool term_has_tf1_syntax(const TptpTerm& t, bool& out_has_arrow) {
    bool found = false;
    if (t.kind == TptpTerm::Kind::Ite && t.ite_cond) {
        if (formula_has_tf1_syntax(*t.ite_cond, out_has_arrow)) found = true;
        if (out_has_arrow) return true;
    }
    for (const auto& b : t.let_bindings) {
        if (b.type.has_higher_order_type || b.type.ret_type.contains_arrow()) {
            out_has_arrow = true;
            return true;
        }
        if (!b.type.ret_type.name.empty() && !b.type.ret_type.is_simple_atomic()) found = true;
        if (b.term_def && term_has_tf1_syntax(*b.term_def, out_has_arrow)) found = true;
        if (out_has_arrow) return true;
        if (b.form_def && formula_has_tf1_syntax(*b.form_def, out_has_arrow)) found = true;
        if (out_has_arrow) return true;
    }
    for (const auto& a : t.args) {
        if (term_has_tf1_syntax(*a, out_has_arrow)) found = true;
        if (out_has_arrow) return true;
    }
    return found;
}

bool formula_has_tf1_syntax(const TptpFormula& f, bool& out_has_arrow) {
    bool found = false;
    for (const auto& bv : f.bound_vars) {
        if (bv.type_node.contains_arrow()) {
            out_has_arrow = true;
            return true;
        }
        if (bv.is_type_var ||
            (!bv.type_node.name.empty() && !bv.type_node.is_simple_atomic())) {
            found = true;
        }
    }
    for (const auto& b : f.let_bindings) {
        if (b.type.has_higher_order_type || b.type.ret_type.contains_arrow()) {
            out_has_arrow = true;
            return true;
        }
        if (!b.type.ret_type.name.empty() && !b.type.ret_type.is_simple_atomic()) found = true;
        if (b.term_def && term_has_tf1_syntax(*b.term_def, out_has_arrow)) found = true;
        if (out_has_arrow) return true;
        if (b.form_def && formula_has_tf1_syntax(*b.form_def, out_has_arrow)) found = true;
        if (out_has_arrow) return true;
    }
    for (const auto& a : f.term_args) {
        if (term_has_tf1_syntax(*a, out_has_arrow)) found = true;
        if (out_has_arrow) return true;
    }
    for (const auto& s : f.sub) {
        if (formula_has_tf1_syntax(*s, out_has_arrow)) found = true;
        if (out_has_arrow) return true;
    }
    return found;
}

bool problem_uses_tf1(const TptpProblem& problem) {
    bool uses = false;
    bool has_arrow = false;
    for (const auto& item : problem.items) {
        if (item.role == TptpRole::Type && item.type_decl) {
            const auto& ty = item.type_decl->type;
            if (ty.has_higher_order_type) {
                throw TptpGaveUpError("Higher-order / higher-rank TFF types are not supported");
            }
            if (ty.is_tType && ty.type_ctor_arity > 0) uses = true;
            if (!ty.type_params.empty()) uses = true;
            for (const auto& a : ty.arg_types) {
                if (a.contains_arrow()) {
                    throw TptpGaveUpError("Higher-order argument type is not supported");
                }
                if (!a.is_simple_atomic()) uses = true;
            }
            if (ty.ret_type.contains_arrow()) {
                throw TptpGaveUpError("Higher-order return type is not supported");
            }
            if (!ty.is_tType && !ty.ret_type.name.empty() && !ty.ret_type.is_simple_atomic()) {
                uses = true;
            }
        } else if (item.formula) {
            if (formula_has_tf1_syntax(*item.formula, has_arrow)) uses = true;
            if (has_arrow) {
                throw TptpGaveUpError("Higher-order type annotation in quantifier is not supported");
            }
        }
    }
    return uses;
}

bool formula_contains_type_quant(const TptpFormula& f);

bool term_contains_type_quant(const TptpTerm& t) {
    if (t.kind == TptpTerm::Kind::Ite && t.ite_cond && formula_contains_type_quant(*t.ite_cond)) {
        return true;
    }
    for (const auto& b : t.let_bindings) {
        if (b.term_def && term_contains_type_quant(*b.term_def)) return true;
        if (b.form_def && formula_contains_type_quant(*b.form_def)) return true;
    }
    for (const auto& a : t.args) {
        if (term_contains_type_quant(*a)) return true;
    }
    return false;
}

bool formula_contains_type_quant(const TptpFormula& f) {
    for (const auto& bv : f.bound_vars) {
        if (bv.is_type_var) return true;
    }
    for (const auto& b : f.let_bindings) {
        if (b.term_def && term_contains_type_quant(*b.term_def)) return true;
        if (b.form_def && formula_contains_type_quant(*b.form_def)) return true;
    }
    for (const auto& a : f.term_args) {
        if (term_contains_type_quant(*a)) return true;
    }
    for (const auto& s : f.sub) {
        if (formula_contains_type_quant(*s)) return true;
    }
    return false;
}

Tf1MonoResult Tf1Monomorphizer::run(const TptpProblem& problem) {
    // Pass 1: collect type constructors & symbol declarations.
    for (const auto& item : problem.items) {
        if (item.role != TptpRole::Type || !item.type_decl) continue;
        const auto& td = *item.type_decl;
        if (td.type.has_higher_order_type) {
            throw TptpGaveUpError("Higher-order / higher-rank TFF types are not supported");
        }
        if (td.type.is_tType) {
            if (is_builtin_tptp_sort(td.symbol_name) || td.symbol_name == "$tType") {
                throw TptpTranslationError("Cannot redeclare built-in sort '" + td.symbol_name + "'");
            }
            auto it = type_ctors_.find(td.symbol_name);
            if (it != type_ctors_.end()) {
                if (it->second != td.type.type_ctor_arity) {
                    throw TptpTranslationError("Conflicting type constructor arity for '" +
                                               td.symbol_name + "'");
                }
            } else {
                type_ctors_.emplace(td.symbol_name, td.type.type_ctor_arity);
                type_ctor_order_.push_back(td.symbol_name);
                if (!item.subrole.empty()) {
                    type_ctor_subroles_[td.symbol_name] = item.subrole;
                }
                used_mono_sort_names_.insert(td.symbol_name);
            }
        }
    }

    for (const auto& item : problem.items) {
        if (item.role != TptpRole::Type || !item.type_decl) continue;
        const auto& td = *item.type_decl;
        if (td.type.is_tType) continue;

        std::unordered_set<std::string> tparam_set;
        for (const auto& tp : td.type.type_params) {
            if (!tparam_set.insert(tp).second) {
                throw TptpTranslationError("Duplicate type parameter '" + tp + "' in declaration of '" +
                                           td.symbol_name + "'");
            }
        }
        for (const auto& a : td.type.arg_types) {
            validate_type_node(a, tparam_set, td.line);
        }
        validate_type_node(td.type.ret_type, tparam_set, td.line);

        auto it = sym_decls_.find(td.symbol_name);
        if (it != sym_decls_.end()) {
            if (it->second.type_params != td.type.type_params ||
                it->second.arg_types != td.type.arg_types ||
                it->second.ret_type != td.type.ret_type) {
                throw TptpTranslationError("Conflicting type declarations for symbol '" +
                                           td.symbol_name + "'");
            }
        } else {
            sym_decls_.emplace(td.symbol_name, td.type);
            sym_decl_order_.push_back(td.symbol_name);
            if (!item.subrole.empty()) {
                sym_decl_subroles_[td.symbol_name] = item.subrole;
            }
            used_mono_sym_names_.insert(td.symbol_name);
        }
    }

    // Pass 2: clone, validate, and pre-Skolemize existential $tType quantifiers
    // (including universal $tType conjectures, which are existential after negation).
    struct PreItem {
        TptpLang lang = TptpLang::TFF;
        std::string name;
        TptpRole role = TptpRole::Axiom;
        std::string subrole;
        uint32_t line = 0;
        std::unique_ptr<TptpFormula> formula;
    };

    std::vector<PreItem> pre_items;
    pre_items.reserve(problem.items.size());
    for (const auto& item : problem.items) {
        if (item.role == TptpRole::Type || !item.formula) continue;
        PreItem pi;
        pi.lang = item.lang;
        pi.name = item.name;
        pi.role = item.role;
        pi.subrole = item.subrole;
        pi.line = item.line;
        Polarity root_pol = (item.role == TptpRole::Conjecture) ? Polarity::Neg : Polarity::Pos;
        std::unordered_set<std::string> empty_tv;
        TypeSubst empty_sub;
        pi.formula = preprocess_and_skolemize(*item.formula, root_pol, 0, empty_tv, empty_sub);
        pre_items.push_back(std::move(pi));
    }

    // Pass 3: seed concrete ground types & demanded polymorphic symbol calls
    // from monomorphic declarations and monomorphic formulas (including Skolemized conjectures).
    for (const auto& ctor_name : type_ctor_order_) {
        if (type_ctors_[ctor_name] == 0) {
            TptpTypeNode n;
            n.kind = TptpTypeNode::Kind::Atomic;
            n.name = ctor_name;
            register_seed_ground_type(n);
        }
    }
    for (const auto& sk : skolem_sorts_) {
        TptpTypeNode n;
        n.kind = TptpTypeNode::Kind::Atomic;
        n.name = sk;
        register_seed_ground_type(n);
    }
    for (const auto& sname : sym_decl_order_) {
        const auto& decl = sym_decls_[sname];
        if (!decl.type_params.empty()) continue;
        for (const auto& a : decl.arg_types) register_seed_ground_type(a);
        register_seed_ground_type(decl.ret_type);
    }

    struct PolyFormulaEntry {
        size_t item_idx = 0;
        bool is_conjecture = false;
        std::vector<std::string> outer_tparams;
        const TptpFormula* body = nullptr; // pointer inside pre_items[item_idx].formula
        std::vector<TptpTypedVar> remaining_outer_val_vars;
        TptpFormula::Kind outer_quant_kind = TptpFormula::Kind::Forall;
        std::vector<PolyCallTemplate> full_templates;
        std::vector<PolyCallTemplate> partial_templates;
        std::unordered_set<std::string> inst_keys;
        std::vector<TypeSubst> accepted_insts;
    };

    std::vector<size_t> mono_item_indices;
    std::vector<PolyFormulaEntry> poly_entries;

    for (size_t idx = 0; idx < pre_items.size(); ++idx) {
        const PreItem& pi = pre_items[idx];
        if (!formula_contains_type_quant(*pi.formula)) {
            mono_item_indices.push_back(idx);
            TypeSubst empty_sub;
            scan_ground_formula(*pi.formula, empty_sub, /*is_seed=*/true, /*out_frontier=*/&frontier_syms_);
            continue;
        }

        poly_approximated_ = true;
        PolyFormulaEntry entry;
        entry.item_idx = idx;
        entry.is_conjecture = (pi.role == TptpRole::Conjecture);
        entry.outer_quant_kind = entry.is_conjecture ? TptpFormula::Kind::Exists
                                                     : TptpFormula::Kind::Forall;

        // Peel leading universal $tType quantifiers (or existential for Conjecture).
        const TptpFormula* cur = pi.formula.get();
        while (cur && cur->kind == entry.outer_quant_kind) {
            bool has_tv = false;
            for (const auto& bv : cur->bound_vars) {
                if (bv.is_type_var) {
                    has_tv = true;
                    break;
                }
            }
            if (!has_tv) break;
            bool has_val = false;
            for (const auto& bv : cur->bound_vars) {
                if (bv.is_type_var) {
                    if (std::find(entry.outer_tparams.begin(), entry.outer_tparams.end(), bv.name) ==
                        entry.outer_tparams.end()) {
                        entry.outer_tparams.push_back(bv.name);
                    }
                } else {
                    has_val = true;
                    entry.remaining_outer_val_vars.push_back(bv);
                }
            }
            cur = cur->sub[0].get();
            if (has_val) break; // Stop peeling once value vars are bound.
        }
        entry.body = cur;

        if (entry.outer_tparams.empty()) {
            // Only nested $tType quantifiers inside the formula; lower directly during Pass 5.
            mono_item_indices.push_back(idx);
            // Still collect any ground types/symbols outside the nested quantifier.
            TypeSubst empty_sub;
            scan_ground_formula(*pi.formula, empty_sub, /*is_seed=*/true, &frontier_syms_);
            continue;
        }

        std::unordered_set<std::string> tp_set(entry.outer_tparams.begin(), entry.outer_tparams.end());
        std::vector<PolyCallTemplate> all_tmpls;
        collect_poly_templates(*entry.body, tp_set, all_tmpls);
        // Deduplicate templates by canonical key.
        std::unordered_set<std::string> seen_tmpl;
        for (auto& tmpl : all_tmpls) {
            std::string tk = tmpl.sym;
            for (const auto& ta : tmpl.type_args) {
                tk.push_back('|');
                tk += canonical_type_key(ta);
            }
            if (!seen_tmpl.insert(tk).second) continue;
            if (tmpl.vars.size() == entry.outer_tparams.size()) {
                entry.full_templates.push_back(std::move(tmpl));
            } else if (!tmpl.vars.empty()) {
                entry.partial_templates.push_back(std::move(tmpl));
            }
        }
        poly_entries.push_back(std::move(entry));
    }

    // Always have at least one witness ground type ($i) if no concrete types appeared.
    if (ground_types_.empty()) {
        TptpTypeNode i_node;
        i_node.kind = TptpTypeNode::Kind::Atomic;
        i_node.name = "$i";
        register_seed_ground_type(i_node);
    }

    max_allowed_depth_ = std::clamp(std::max(kDefaultMaxDepth, max_seed_depth_),
                                    kDefaultMaxDepth, kHardMaxDepth);

    auto try_accept_inst = [&](PolyFormulaEntry& entry,
                               const TypeSubst& sub,
                               std::vector<MonoSymInstKey>& out_next_frontier) -> bool {
        if (total_inst_formulas_ >= kMaxInstFormulas ||
            entry.accepted_insts.size() >= kMaxInstPerFormula) {
            caps_hit_ = true;
            return false;
        }
        std::string ikey;
        for (const auto& tp : entry.outer_tparams) {
            auto it = sub.find(tp);
            if (it == sub.end()) return false;
            if (type_node_depth(it->second) > max_allowed_depth_) {
                caps_hit_ = true;
                return false;
            }
            ikey += canonical_type_key(it->second);
            ikey.push_back(';');
        }
        if (!entry.inst_keys.insert(ikey).second) {
            return false;
        }

        // Check that instantiating this formula won't create overly deep types or exceed caps.
        uint32_t max_d = 0;
        if (!check_inst_depths(*entry.body, sub, max_d) || max_d > max_allowed_depth_) {
            for (const auto& bv : entry.remaining_outer_val_vars) {
                if (!bv.type_node.name.empty()) {
                    TptpTypeNode st = subst_type_node(bv.type_node, sub);
                    max_d = std::max(max_d, type_node_depth(st));
                }
            }
            if (max_d > max_allowed_depth_) {
                caps_hit_ = true;
                return false;
            }
        }
        for (const auto& bv : entry.remaining_outer_val_vars) {
            if (!bv.type_node.name.empty()) {
                TptpTypeNode st = subst_type_node(bv.type_node, sub);
                if (type_node_depth(st) > max_allowed_depth_) {
                    caps_hit_ = true;
                    return false;
                }
            }
        }

        // Record newly produced ground types & demanded symbol calls.
        for (const auto& bv : entry.remaining_outer_val_vars) {
            if (!bv.type_node.name.empty()) {
                TptpTypeNode st = subst_type_node(bv.type_node, sub);
                if (!register_ground_type(st)) {
                    caps_hit_ = true;
                    return false;
                }
            }
        }
        if (!scan_ground_formula(*entry.body, sub, /*is_seed=*/false, &out_next_frontier)) {
            caps_hit_ = true;
            return false;
        }

        entry.accepted_insts.push_back(sub);
        ++total_inst_formulas_;
        return true;
    };

    auto run_demand_waves = [&](uint32_t max_rounds) {
        for (uint32_t round = 0; round < max_rounds && !frontier_syms_.empty(); ++round) {
            // Index frontier by symbol name for fast matching.
            std::unordered_map<std::string, std::vector<const std::vector<TptpTypeNode>*>> by_sym;
            for (const auto& key : frontier_syms_) {
                auto it = mono_sym_nodes_.find(key);
                if (it != mono_sym_nodes_.end()) {
                    by_sym[key.sym].push_back(&it->second);
                }
            }

            std::vector<MonoSymInstKey> next_frontier;
            for (auto& entry : poly_entries) {
                if (entry.accepted_insts.size() >= kMaxInstPerFormula ||
                    total_inst_formulas_ >= kMaxInstFormulas) {
                    continue;
                }

                // 1. Exact full-template matching.
                for (const auto& tmpl : entry.full_templates) {
                    auto sit = by_sym.find(tmpl.sym);
                    if (sit == by_sym.end()) continue;
                    for (const auto* gargs : sit->second) {
                        if (gargs->size() != tmpl.type_args.size()) continue;
                        TypeSubst bind;
                        bool ok = true;
                        for (size_t i = 0; i < tmpl.type_args.size(); ++i) {
                            if (!match_type_node(tmpl.type_args[i], (*gargs)[i], bind)) {
                                ok = false;
                                break;
                            }
                        }
                        if (ok) {
                            try_accept_inst(entry, bind, next_frontier);
                        }
                    }
                }

                // 2. Partial-template matching when an axiom has no full triggers
                // (e.g., 2 type vars appearing in separate polymorphic calls).
                if (entry.full_templates.empty() && !entry.partial_templates.empty() &&
                    entry.outer_tparams.size() <= 3) {
                    std::vector<TypeSubst> partials;
                    partials.reserve(24);
                    for (const auto& tmpl : entry.partial_templates) {
                        auto sit = by_sym.find(tmpl.sym);
                        if (sit == by_sym.end()) continue;
                        for (const auto* gargs : sit->second) {
                            if (gargs->size() != tmpl.type_args.size()) continue;
                            TypeSubst bind;
                            bool ok = true;
                            for (size_t i = 0; i < tmpl.type_args.size(); ++i) {
                                if (!match_type_node(tmpl.type_args[i], (*gargs)[i], bind)) {
                                    ok = false;
                                    break;
                                }
                            }
                            if (ok && partials.size() < 24) {
                                partials.push_back(std::move(bind));
                            }
                        }
                    }
                    // Combine compatible pairs of partials, or fill remaining 1 var from base types.
                    for (size_t i = 0; i < partials.size(); ++i) {
                        if (partials[i].size() == entry.outer_tparams.size()) {
                            try_accept_inst(entry, partials[i], next_frontier);
                            continue;
                        }
                        bool combined_any = false;
                        for (size_t j = i + 1; j < partials.size(); ++j) {
                            TypeSubst merged = partials[i];
                            bool compat = true;
                            for (const auto& [k, v] : partials[j]) {
                                auto mit = merged.find(k);
                                if (mit != merged.end() && mit->second != v) {
                                    compat = false;
                                    break;
                                }
                                merged[k] = v;
                            }
                            if (compat && merged.size() == entry.outer_tparams.size()) {
                                combined_any = true;
                                try_accept_inst(entry, merged, next_frontier);
                            }
                        }
                        if (!combined_any &&
                            partials[i].size() + 1 == entry.outer_tparams.size()) {
                            std::string missing;
                            for (const auto& tp : entry.outer_tparams) {
                                if (partials[i].find(tp) == partials[i].end()) {
                                    missing = tp;
                                    break;
                                }
                            }
                            size_t filled = 0;
                            for (const auto& gt : ground_types_) {
                                if (type_node_depth(gt) > 1) continue;
                                TypeSubst comp = partials[i];
                                comp[missing] = gt;
                                try_accept_inst(entry, comp, next_frontier);
                                if (++filled >= 8) break;
                            }
                        }
                    }
                }
            }
            frontier_syms_ = std::move(next_frontier);
        }
    };

    // Pass 4A: demand-driven BFS fixpoint.
    run_demand_waves(kMaxRounds);

    // Pass 4B: coverage for untriggered polymorphic axioms (e.g., pure equality axioms
    // `![A: $tType, X: A, Y: A]: X = Y` or axioms whose symbols had no monomorphic seed).
    std::vector<TptpTypeNode> base_types;
    for (const auto& gt : ground_types_) {
        if (type_node_depth(gt) <= 1) base_types.push_back(gt);
    }
    if (base_types.empty() && !ground_types_.empty()) {
        base_types.push_back(ground_types_[0]);
    }

    std::vector<MonoSymInstKey> phase3_frontier;
    for (auto& entry : poly_entries) {
        if (!entry.accepted_insts.empty()) continue;
        const size_t m = entry.outer_tparams.size();
        if (m == 0 || m > 3) continue;
        const size_t per_ax_limit = (m == 1) ? 16 : (m == 2 ? 16 : 8);
        std::vector<size_t> idx_tuple(m, 0);
        const size_t n_base = std::min<size_t>(base_types.size(), m == 1 ? 16 : (m == 2 ? 4 : 2));
        if (n_base == 0) continue;
        size_t generated = 0;
        while (generated < per_ax_limit) {
            TypeSubst sub;
            for (size_t k = 0; k < m; ++k) {
                sub[entry.outer_tparams[k]] = base_types[idx_tuple[k]];
            }
            try_accept_inst(entry, sub, phase3_frontier);
            ++generated;
            size_t pos = m;
            bool done = true;
            while (pos > 0) {
                --pos;
                if (++idx_tuple[pos] < n_base) {
                    done = false;
                    break;
                }
                idx_tuple[pos] = 0;
            }
            if (done) break;
        }
    }
    if (!phase3_frontier.empty()) {
        frontier_syms_ = std::move(phase3_frontier);
        run_demand_waves(2);
    }

    // Pass 5: emit strictly monomorphic TF0 TptpProblem.
    Tf1MonoResult res;
    res.mono_problem.source_name = problem.source_name;
    res.poly_approximated = poly_approximated_ || caps_hit_;

    // First collect all lowered formula items so any lazily-referenced ground sorts/symbols
    // are registered before we prepend all type declarations.
    std::vector<TptpAnnotatedFormula> lowered_formulas;
    lowered_formulas.reserve(mono_item_indices.size() + total_inst_formulas_);

    // 5A. Lower monomorphic (and nested-only) formula items.
    for (size_t idx : mono_item_indices) {
        const PreItem& pi = pre_items[idx];
        Polarity root_pol = (pi.role == TptpRole::Conjecture) ? Polarity::Neg : Polarity::Pos;
        TypeSubst empty_sub;
        TptpAnnotatedFormula item;
        item.lang = pi.lang;
        item.name = pi.name;
        item.role = pi.role;
        item.subrole = pi.subrole;
        item.line = pi.line;
        item.formula = lower_formula(*pi.formula, empty_sub, root_pol);
        lowered_formulas.push_back(std::move(item));
    }

    // 5B. Lower instantiated polymorphic formulas.
    uint64_t inst_uid = 0;
    for (const auto& entry : poly_entries) {
        const PreItem& pi = pre_items[entry.item_idx];
        if (entry.accepted_insts.empty()) continue;

        auto build_inst_formula = [&](const TypeSubst& sub, Polarity pol) -> std::unique_ptr<TptpFormula> {
            auto inner = lower_formula(*entry.body, sub, pol);
            if (entry.remaining_outer_val_vars.empty()) {
                return inner;
            }
            auto q = std::make_unique<TptpFormula>();
            q->kind = entry.outer_quant_kind;
            q->line = pi.line;
            q->bound_vars.reserve(entry.remaining_outer_val_vars.size());
            for (const auto& bv : entry.remaining_outer_val_vars) {
                TptpTypedVar lbv;
                lbv.name = bv.name;
                lbv.line = bv.line;
                if (bv.type_node.name.empty()) {
                    lbv.sort_name = "$i";
                } else {
                    TptpTypeNode gt = subst_type_node(bv.type_node, sub);
                    lbv.sort_name = ensure_mono_sort_name(gt);
                }
                q->bound_vars.push_back(std::move(lbv));
            }
            q->sub.push_back(std::move(inner));
            return q;
        };

        if (entry.is_conjecture) {
            // Neg polarity Exists $tType: combine instances with OR (single conjecture)
            // so ~(inst_1 | ... | inst_k) = ~inst_1 & ... & ~inst_k!
            std::unique_ptr<TptpFormula> combined;
            if (entry.accepted_insts.size() == 1) {
                combined = build_inst_formula(entry.accepted_insts[0], Polarity::Neg);
            } else {
                combined = std::make_unique<TptpFormula>();
                combined->kind = TptpFormula::Kind::Or;
                combined->line = pi.line;
                combined->sub.reserve(entry.accepted_insts.size());
                for (const auto& sub : entry.accepted_insts) {
                    combined->sub.push_back(build_inst_formula(sub, Polarity::Neg));
                }
            }
            TptpAnnotatedFormula item;
            item.lang = pi.lang;
            item.name = pi.name;
            item.role = TptpRole::Conjecture;
            item.subrole = pi.subrole;
            item.line = pi.line;
            item.formula = std::move(combined);
            lowered_formulas.push_back(std::move(item));
        } else {
            for (const auto& sub : entry.accepted_insts) {
                TptpAnnotatedFormula item;
                item.lang = pi.lang;
                item.name = pi.name + "_m" + std::to_string(inst_uid++);
                item.role = pi.role;
                item.subrole = pi.subrole;
                item.line = pi.line;
                item.formula = build_inst_formula(sub, Polarity::Pos);
                lowered_formulas.push_back(std::move(item));
            }
        }
    }

    // Also register all monomorphic symbol declarations from the input problem.
    for (const auto& sname : sym_decl_order_) {
        const auto& decl = sym_decls_[sname];
        if (!decl.type_params.empty()) continue;
        for (const auto& a : decl.arg_types) (void)ensure_mono_sort_name(a);
        (void)ensure_mono_sort_name(decl.ret_type);
    }

    // Prepend all monomorphic sort declarations.
    uint64_t decl_uid = 0;
    auto add_sort_decl = [&](const std::string& sname, const std::string& subrole) {
        TptpAnnotatedFormula item;
        item.lang = TptpLang::TFF;
        item.name = "tptp_msort_" + std::to_string(decl_uid++);
        item.role = TptpRole::Type;
        item.subrole = subrole;
        auto td = std::make_unique<TptpTypeDecl>();
        td->formula_name = item.name;
        td->symbol_name = sname;
        td->type.is_tType = true;
        td->type.ret_sort = "$tType";
        item.type_decl = std::move(td);
        res.mono_problem.items.push_back(std::move(item));
    };

    for (const auto& cname : type_ctor_order_) {
        if (type_ctors_[cname] == 0) {
            std::string sr = type_ctor_subroles_.count(cname) ? type_ctor_subroles_[cname] : "";
            add_sort_decl(cname, sr);
        }
    }
    for (const auto& sk : skolem_sorts_) {
        add_sort_decl(sk, "");
    }
    for (const auto& ms : emitted_compound_sorts_) {
        add_sort_decl(ms, "");
    }

    // Prepend monomorphic symbol declarations.
    auto add_fun_decl = [&](const std::string& sname,
                            const std::vector<std::string>& args,
                            const std::string& ret,
                            const std::string& subrole) {
        TptpAnnotatedFormula item;
        item.lang = TptpLang::TFF;
        item.name = "tptp_msym_" + std::to_string(decl_uid++);
        item.role = TptpRole::Type;
        item.subrole = subrole;
        auto td = std::make_unique<TptpTypeDecl>();
        td->formula_name = item.name;
        td->symbol_name = sname;
        td->type.is_tType = false;
        td->type.arg_sorts = args;
        td->type.ret_sort = ret;
        item.type_decl = std::move(td);
        res.mono_problem.items.push_back(std::move(item));
    };

    for (const auto& sname : sym_decl_order_) {
        const auto& decl = sym_decls_[sname];
        if (!decl.type_params.empty()) continue;
        std::vector<std::string> margs;
        margs.reserve(decl.arg_types.size());
        for (const auto& a : decl.arg_types) margs.push_back(ensure_mono_sort_name(a));
        std::string mret = ensure_mono_sort_name(decl.ret_type);
        std::string sr = sym_decl_subroles_.count(sname) ? sym_decl_subroles_[sname] : "";
        add_fun_decl(sname, margs, mret, sr);
    }
    for (const auto& ms_decl : emitted_mono_sym_decls_) {
        add_fun_decl(ms_decl.mono_name, ms_decl.arg_sorts, ms_decl.ret_sort, "");
    }

    // Append all lowered formulas.
    for (auto& lf : lowered_formulas) {
        res.mono_problem.items.push_back(std::move(lf));
    }

    res.poly_approximated = poly_approximated_ || caps_hit_;
    return res;
}

void Tf1Monomorphizer::validate_type_node(const TptpTypeNode& n,
                        const std::unordered_set<std::string>& allowed_tvars,
                        uint32_t line) const {
    if (n.kind == TptpTypeNode::Kind::Arrow) {
        throw TptpGaveUpError("Higher-order arrow type is not supported");
    }
    if (n.kind == TptpTypeNode::Kind::Var) {
        if (allowed_tvars.find(n.name) == allowed_tvars.end()) {
            throw TptpTranslationError("Unbound type variable '" + n.name + "' at line " +
                                       std::to_string(line));
        }
        return;
    }
    if (n.name == "$tType") {
        throw TptpTranslationError("Unexpected '$tType' in sort position at line " +
                                   std::to_string(line));
    }
    if (is_builtin_tptp_sort(n.name)) {
        if (!n.args.empty()) {
            throw TptpTranslationError("Built-in sort '" + n.name + "' takes 0 type arguments at line " +
                                       std::to_string(line));
        }
        return;
    }
    auto it = type_ctors_.find(n.name);
    if (it == type_ctors_.end()) {
        throw TptpTranslationError("Undeclared sort/type constructor '" + n.name + "' at line " +
                                   std::to_string(line));
    }
    if (n.args.size() != it->second) {
        throw TptpTranslationError("Type constructor '" + n.name + "' expects " +
                                   std::to_string(it->second) + " type argument(s), got " +
                                   std::to_string(n.args.size()) + " at line " + std::to_string(line));
    }
    for (const auto& a : n.args) {
        validate_type_node(a, allowed_tvars, line);
    }
}


TptpTypeNode Tf1Monomorphizer::term_to_type_node(const TptpTerm& t,
                               const std::unordered_set<std::string>& allowed_tvars) const {
    if (t.kind == TptpTerm::Kind::Var) {
        if (allowed_tvars.find(t.name) == allowed_tvars.end()) {
            throw TptpTranslationError("Unbound type variable '" + t.name + "' at line " +
                                       std::to_string(t.line));
        }
        TptpTypeNode n;
        n.kind = TptpTypeNode::Kind::Var;
        n.name = t.name;
        n.line = t.line;
        return n;
    }
    if (t.kind == TptpTerm::Kind::App) {
        TptpTypeNode n;
        n.kind = TptpTypeNode::Kind::Atomic;
        n.name = t.name;
        n.line = t.line;
        n.args.reserve(t.args.size());
        for (const auto& a : t.args) {
            n.args.push_back(term_to_type_node(*a, allowed_tvars));
        }
        validate_type_node(n, allowed_tvars, t.line);
        return n;
    }
    throw TptpTranslationError("Invalid type argument at line " + std::to_string(t.line));
}


std::string Tf1Monomorphizer::create_skolem_sort() {
    std::string cand;
    do {
        cand = "tptp_sk_t_" + std::to_string(skolem_counter_++);
    } while (!used_mono_sort_names_.insert(cand).second);
    type_ctors_[cand] = 0;
    skolem_sorts_.push_back(cand);
    return cand;
}


std::unique_ptr<TptpTerm> Tf1Monomorphizer::type_node_to_term(const TptpTypeNode& n) const {
    if (n.kind == TptpTypeNode::Kind::Var) {
        auto t = std::make_unique<TptpTerm>();
        t->kind = TptpTerm::Kind::Var;
        t->name = n.name;
        t->line = n.line;
        return t;
    }
    auto t = std::make_unique<TptpTerm>();
    t->kind = TptpTerm::Kind::App;
    t->name = n.name;
    t->is_defined = (!n.name.empty() && n.name[0] == '$');
    t->line = n.line;
    t->args.reserve(n.args.size());
    for (const auto& a : n.args) t->args.push_back(type_node_to_term(a));
    return t;
}


} // namespace helix::tptp::detail
