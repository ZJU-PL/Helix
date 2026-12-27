#include "sygus/sygus_grammar.hpp"

#include "logic/exceptions.hpp"
#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <sstream>
#include <unordered_set>

namespace helix::sygus {

namespace {

bool term_contains_op(const Term* root, std::string_view op_name) {
    if (!root) return false;
    std::unordered_set<const Term*> visited;
    std::vector<const Term*> st{root};
    while (!st.empty()) {
        const Term* t = st.back();
        st.pop_back();
        if (!t || !visited.insert(t).second) continue;
        switch (t->kind()) {
            case TermKind::Application: {
                const auto* app = t->as_app();
                if (app->function()->name() == op_name) return true;
                for (Term* p : app->parameters()) st.push_back(p);
                break;
            }
            case TermKind::Let:
                st.push_back(t->as_let()->subterm());
                for (Term* v : t->as_let()->values()) st.push_back(v);
                break;
            case TermKind::Quantified:
                st.push_back(t->as_quant()->subformula());
                break;
            case TermKind::Annotated:
                st.push_back(t->as_annot()->subterm());
                break;
            case TermKind::Lambda:
                st.push_back(t->as_lambda()->subterm());
                break;
            case TermKind::Match:
                st.push_back(t->as_match()->data_term());
                for (const auto& c : t->as_match()->cases()) st.push_back(c.body);
                break;
            default:
                break;
        }
    }
    return false;
}

bool is_bool_connective_name(std::string_view name) noexcept {
    return name == smtlib::AND || name == smtlib::OR || name == smtlib::NOT ||
           name == smtlib::IMPLIES || name == smtlib::XOR;
}

bool is_infinite_constant_sort(const Sort* s) noexcept {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    return rs->is_int_sort() || rs->is_real_sort() || rs->is_string_sort();
}

} // namespace

GrammarRule GrammarRule::make_constant(Term* c, uint32_t weight) {
    GrammarRule r;
    r.kind = Kind::CONSTANT;
    r.payload = c;
    r.weight = weight;
    return r;
}

GrammarRule GrammarRule::make_var(Term* v, uint32_t weight) {
    GrammarRule r;
    r.kind = Kind::VAR;
    r.payload = v;
    r.weight = weight;
    return r;
}

GrammarRule GrammarRule::make_any_constant(uint32_t weight) {
    GrammarRule r;
    r.kind = Kind::ANY_CONSTANT;
    r.weight = weight;
    return r;
}

GrammarRule GrammarRule::make_op(FunctionSymbol* sym, std::vector<NtId> arg_nts, uint32_t weight) {
    GrammarRule r;
    r.kind = Kind::OP_APP;
    r.op_sym = sym;
    if (sym) {
        r.op_name = std::string(sym->name());
        for (std::string_view idx : sym->indices()) {
            r.op_indices.emplace_back(idx);
        }
        if (sym->is_return_overload()) {
            r.op_return_sort = sym->return_sort();
        }
    }
    r.arg_nts = std::move(arg_nts);
    r.weight = weight;
    return r;
}

GrammarRule GrammarRule::make_op(std::string op_name, std::vector<NtId> arg_nts,
                                 std::vector<std::string> indices, Sort* return_sort,
                                 uint32_t weight) {
    GrammarRule r;
    r.kind = Kind::OP_APP;
    r.op_name = std::move(op_name);
    r.op_indices = std::move(indices);
    r.op_return_sort = return_sort;
    r.arg_nts = std::move(arg_nts);
    r.weight = weight;
    return r;
}

GrammarRule GrammarRule::make_template(Term* payload, std::vector<TermVariable*> slots,
                                       std::vector<NtId> arg_nts, uint32_t weight) {
    if (slots.size() != arg_nts.size()) {
        throw SMTLIBException("GrammarRule::make_template: slots/arg_nts size mismatch");
    }
    GrammarRule r;
    r.kind = Kind::TEMPLATE_TERM;
    r.payload = payload;
    r.template_slots = std::move(slots);
    r.arg_nts = std::move(arg_nts);
    r.weight = weight;
    return r;
}

GrammarRule GrammarRule::make_chain(Theory& th, Sort* sort, NtId target_nt, uint32_t weight) {
    TermVariable* slot = th.create_fresh_term_variable("__sygus_chain", sort->real_sort());
    return make_template(slot, {slot}, {target_nt}, weight);
}

NtId SygusGrammar::add_nonterminal(std::string name, Sort* sort) {
    if (!sort) {
        throw SMTLIBException("SygusGrammar::add_nonterminal: null sort");
    }
    NtId id = static_cast<NtId>(nonterminals.size());
    Nonterminal nt_desc;
    nt_desc.name = std::move(name);
    nt_desc.sort = sort->real_sort();
    nonterminals.push_back(std::move(nt_desc));
    return id;
}

void SygusGrammar::add_rule(NtId nt_id, GrammarRule rule) {
    if (nt_id >= nonterminals.size()) {
        throw SMTLIBException("SygusGrammar::add_rule: nonterminal ID out of range");
    }
    if (rule.kind == GrammarRule::Kind::TEMPLATE_TERM &&
        rule.template_slots.size() != rule.arg_nts.size()) {
        throw SMTLIBException("SygusGrammar::add_rule: TEMPLATE_TERM slots/arg_nts mismatch");
    }
    nonterminals[nt_id].rules.push_back(std::move(rule));
}

NtId SygusGrammar::find_nonterminal(std::string_view name) const noexcept {
    for (NtId i = 0; i < nonterminals.size(); ++i) {
        if (nonterminals[i].name == name) return i;
    }
    return kInvalidNt;
}

Sort* SygusGrammar::start_sort() const noexcept {
    if (start_nt >= nonterminals.size()) return nullptr;
    return nonterminals[start_nt].sort;
}

std::vector<bool> SygusGrammar::compute_productive_nts() const {
    const size_t n = nonterminals.size();
    std::vector<bool> productive(n, false);
    bool changed = true;
    while (changed) {
        changed = false;
        for (size_t i = 0; i < n; ++i) {
            if (productive[i]) continue;
            for (const auto& rule : nonterminals[i].rules) {
                bool rule_ok = true;
                for (NtId child : rule.arg_nts) {
                    if (child >= n || !productive[child]) {
                        rule_ok = false;
                        break;
                    }
                }
                if (rule_ok) {
                    productive[i] = true;
                    changed = true;
                    break;
                }
            }
        }
    }
    return productive;
}

std::vector<bool> SygusGrammar::compute_reachable_nts() const {
    const size_t n = nonterminals.size();
    std::vector<bool> reachable(n, false);
    if (start_nt >= n) return reachable;

    std::vector<NtId> worklist{start_nt};
    reachable[start_nt] = true;
    while (!worklist.empty()) {
        NtId cur = worklist.back();
        worklist.pop_back();
        for (const auto& rule : nonterminals[cur].rules) {
            for (NtId child : rule.arg_nts) {
                if (child < n && !reachable[child]) {
                    reachable[child] = true;
                    worklist.push_back(child);
                }
            }
        }
    }
    return reachable;
}

bool SygusGrammar::is_nt_well_founded(NtId nt_id) const {
    if (nt_id >= nonterminals.size()) return false;
    auto prod = compute_productive_nts();
    return prod[nt_id];
}

bool SygusGrammar::is_well_founded() const {
    return is_nt_well_founded(start_nt);
}

bool SygusGrammar::is_finite() const {
    const size_t n = nonterminals.size();
    if (start_nt >= n) return true;
    auto prod = compute_productive_nts();
    if (!prod[start_nt]) return true;

    // 3-color iterative DFS over productive rules reachable from start_nt.
    // 0 = unvisited, 1 = on stack, 2 = finished.
    std::vector<uint8_t> color(n, 0);
    struct Frame {
        NtId nt;
        size_t rule_idx;
        size_t arg_idx;
    };
    std::vector<Frame> stack;
    color[start_nt] = 1;
    stack.push_back({start_nt, 0, 0});

    while (!stack.empty()) {
        auto& f = stack.back();
        const auto& rules = nonterminals[f.nt].rules;
        bool pushed = false;
        while (f.rule_idx < rules.size()) {
            const auto& rule = rules[f.rule_idx];
            bool rule_prod = true;
            for (NtId c : rule.arg_nts) {
                if (c >= n || !prod[c]) {
                    rule_prod = false;
                    break;
                }
            }
            if (!rule_prod) {
                ++f.rule_idx;
                f.arg_idx = 0;
                continue;
            }
            if (rule.kind == GrammarRule::Kind::ANY_CONSTANT &&
                is_infinite_constant_sort(nonterminals[f.nt].sort)) {
                return false;
            }
            while (f.arg_idx < rule.arg_nts.size()) {
                NtId child = rule.arg_nts[f.arg_idx++];
                if (color[child] == 1) {
                    return false; // Productive cycle reachable from start_nt.
                }
                if (color[child] == 0) {
                    color[child] = 1;
                    stack.push_back({child, 0, 0});
                    pushed = true;
                    break;
                }
            }
            if (pushed) break;
            ++f.rule_idx;
            f.arg_idx = 0;
        }
        if (!pushed) {
            color[f.nt] = 2;
            stack.pop_back();
        }
    }
    return true;
}

bool SygusGrammar::prune_unproductive() {
    const size_t n = nonterminals.size();
    if (n == 0 || start_nt >= n) return false;

    bool changed = false;
    auto prod = compute_productive_nts();

    // Remove rules referencing any unproductive or out-of-bounds NT.
    for (size_t i = 0; i < n; ++i) {
        auto& rules = nonterminals[i].rules;
        size_t old_sz = rules.size();
        rules.erase(std::remove_if(rules.begin(), rules.end(),
                                   [&](const GrammarRule& r) {
                                       for (NtId c : r.arg_nts) {
                                           if (c >= n || !prod[c]) return true;
                                       }
                                       return false;
                                   }),
                    rules.end());
        if (rules.size() != old_sz) changed = true;
    }

    // If start_nt is itself unproductive, keep start_nt as an empty NT at index 0.
    if (!prod[start_nt]) {
        Nonterminal empty_start;
        empty_start.name = std::move(nonterminals[start_nt].name);
        empty_start.sort = nonterminals[start_nt].sort;
        if (n > 1 || !nonterminals[start_nt].rules.empty() || start_nt != 0) {
            changed = true;
        }
        nonterminals.clear();
        nonterminals.push_back(std::move(empty_start));
        start_nt = 0;
        return changed;
    }

    // Compute reachability over surviving productive rules.
    auto reach = compute_reachable_nts();

    std::vector<NtId> remap(n, kInvalidNt);
    std::vector<Nonterminal> kept;
    kept.reserve(n);
    for (size_t i = 0; i < n; ++i) {
        if (prod[i] && reach[i]) {
            remap[i] = static_cast<NtId>(kept.size());
            kept.push_back(std::move(nonterminals[i]));
        } else {
            changed = true;
        }
    }

    for (auto& nt_desc : kept) {
        for (auto& rule : nt_desc.rules) {
            for (NtId& c : rule.arg_nts) {
                c = remap[c];
            }
        }
    }

    start_nt = remap[start_nt];
    nonterminals = std::move(kept);
    return changed;
}

Term* SygusGrammar::instantiate_rule(Theory& th, const GrammarRule& rule,
                                     std::span<Term* const> children) {
    switch (rule.kind) {
        case GrammarRule::Kind::CONSTANT:
        case GrammarRule::Kind::VAR:
            return rule.payload;
        case GrammarRule::Kind::ANY_CONSTANT:
            return rule.payload;
        case GrammarRule::Kind::OP_APP: {
            if (rule.op_sym != nullptr) {
                FunctionSymbol* fs = rule.op_sym;
                const bool exact_arity = (children.size() == fs->num_params());
                const bool variadic_ok =
                    children.size() >= 2 &&
                    (fs->is_left_assoc() || fs->is_right_assoc() ||
                     fs->is_chainable() || fs->is_pairwise());
                if (exact_arity || variadic_ok) {
                    return th.term(fs, children);
                }
                Sort* ret = fs->is_return_overload() ? fs->return_sort() : rule.op_return_sort;
                return th.term(fs->name(), fs->indices(), ret, children);
            }
            std::vector<std::string_view> idx_svs;
            idx_svs.reserve(rule.op_indices.size());
            for (const auto& s : rule.op_indices) idx_svs.emplace_back(s);
            return th.term(rule.op_name, idx_svs, rule.op_return_sort, children);
        }
        case GrammarRule::Kind::TEMPLATE_TERM: {
            if (!rule.payload) return nullptr;
            if (rule.template_slots.empty()) return rule.payload;
            if (children.size() != rule.template_slots.size()) {
                throw SMTLIBException("SygusGrammar::instantiate_rule: child count mismatch for TEMPLATE_TERM");
            }
            // Fast path for chain production A -> B.
            if (rule.template_slots.size() == 1 && rule.payload == rule.template_slots[0]) {
                return children[0];
            }
            std::unordered_map<TermVariable*, Term*> subst;
            subst.reserve(rule.template_slots.size() * 2 + 1);
            for (size_t i = 0; i < rule.template_slots.size(); ++i) {
                subst[rule.template_slots[i]] = children[i];
            }
            return substitute_term(th, rule.payload, subst);
        }
    }
    return nullptr;
}

void SygusGrammar::generalize_from_symbols(Theory& th,
                                           const std::unordered_map<Term*, TermVariable*>& sym_to_param,
                                           std::span<TermVariable* const> ordered_new_params) {
    if (sym_to_param.empty()) return;

    // Also map 0-ary FunctionSymbol* -> TermVariable* for OP_APP rules with no args.
    std::unordered_map<FunctionSymbol*, TermVariable*> nullary_fun_to_param;
    for (const auto& [sym_t, tv] : sym_to_param) {
        if (sym_t && sym_t->is_application() && sym_t->as_app()->num_params() == 0) {
            nullary_fun_to_param[sym_t->as_app()->function()] = tv;
        }
    }

    auto rewrite_subterms = [&](Term* root,
                                const std::unordered_set<TermVariable*>& protected_slots) -> Term* {
        if (!root) return nullptr;
        return transform_term(th, root, [&](Term* t) -> Term* {
            if (t->is_variable() && protected_slots.count(t->as_var())) {
                return t;
            }
            auto it = sym_to_param.find(t);
            if (it != sym_to_param.end()) {
                return it->second;
            }
            return t;
        });
    };

    const std::unordered_set<TermVariable*> no_slots;
    for (auto& nt_desc : nonterminals) {
        for (auto& rule : nt_desc.rules) {
            switch (rule.kind) {
                case GrammarRule::Kind::CONSTANT:
                case GrammarRule::Kind::VAR: {
                    if (!rule.payload) break;
                    Term* rewritten = rewrite_subterms(rule.payload, no_slots);
                    if (rewritten != rule.payload) {
                        rule.payload = rewritten;
                        if (rewritten->is_variable()) {
                            rule.kind = GrammarRule::Kind::VAR;
                        } else {
                            rule.kind = GrammarRule::Kind::TEMPLATE_TERM;
                            rule.template_slots.clear();
                            rule.arg_nts.clear();
                        }
                    }
                    break;
                }
                case GrammarRule::Kind::OP_APP: {
                    if (!rule.arg_nts.empty()) break;
                    FunctionSymbol* fs = rule.op_sym;
                    if (!fs && !rule.op_name.empty() && rule.op_indices.empty()) {
                        fs = th.lookup_declared_fun(rule.op_name);
                    }
                    if (fs) {
                        auto it = nullary_fun_to_param.find(fs);
                        if (it != nullary_fun_to_param.end()) {
                            rule.kind = GrammarRule::Kind::VAR;
                            rule.payload = it->second;
                            rule.op_sym = nullptr;
                            rule.op_name.clear();
                            rule.op_indices.clear();
                            rule.op_return_sort = nullptr;
                        }
                    }
                    break;
                }
                case GrammarRule::Kind::TEMPLATE_TERM: {
                    if (!rule.payload) break;
                    std::unordered_set<TermVariable*> slots(rule.template_slots.begin(),
                                                            rule.template_slots.end());
                    rule.payload = rewrite_subterms(rule.payload, slots);
                    break;
                }
                case GrammarRule::Kind::ANY_CONSTANT:
                    break;
            }
        }
    }

    auto append_param = [&](TermVariable* tv) {
        if (!tv) return;
        if (std::find(formal_params.begin(), formal_params.end(), tv) == formal_params.end()) {
            formal_params.push_back(tv);
        }
    };
    if (!ordered_new_params.empty()) {
        for (TermVariable* tv : ordered_new_params) append_param(tv);
    } else {
        std::vector<TermVariable*> sorted_params;
        sorted_params.reserve(sym_to_param.size());
        for (const auto& [_, tv] : sym_to_param) sorted_params.push_back(tv);
        std::sort(sorted_params.begin(), sorted_params.end(),
                  [](const TermVariable* a, const TermVariable* b) {
                      return a->id() < b->id();
                  });
        for (TermVariable* tv : sorted_params) append_param(tv);
    }
}

std::vector<TermVariable*> SygusGrammar::generalize_from_symbols(Theory& th,
                                                                 std::span<Term* const> symbols) {
    std::unordered_map<Term*, TermVariable*> sym_to_param;
    std::vector<TermVariable*> new_params;
    new_params.reserve(symbols.size());

    std::unordered_set<std::string> used_names;
    for (TermVariable* fp : formal_params) {
        used_names.emplace(fp->name());
    }

    for (Term* sym : symbols) {
        if (!sym) continue;
        if (auto it = sym_to_param.find(sym); it != sym_to_param.end()) {
            new_params.push_back(it->second);
            continue;
        }
        TermVariable* tv = nullptr;
        if (sym->is_variable()) {
            tv = sym->as_var();
        } else {
            std::string base_name;
            if (sym->is_application() && sym->as_app()->num_params() == 0) {
                base_name = std::string(sym->as_app()->function()->name());
            } else {
                base_name = "__sygus_p";
            }
            if (!used_names.count(base_name)) {
                tv = th.create_term_variable(base_name, sym->sort()->real_sort());
            } else {
                tv = th.create_fresh_term_variable(base_name, sym->sort()->real_sort());
            }
        }
        used_names.emplace(tv->name());
        sym_to_param[sym] = tv;
        new_params.push_back(tv);
    }

    generalize_from_symbols(th, sym_to_param, new_params);
    return new_params;
}

std::vector<TermVariable*> SygusGrammar::generalize_from_symbols(
    Theory& th, std::span<FunctionSymbol* const> nullary_funs) {
    std::vector<Term*> sym_terms;
    sym_terms.reserve(nullary_funs.size());
    for (FunctionSymbol* fs : nullary_funs) {
        if (fs && fs->num_params() == 0) {
            sym_terms.push_back(th.term(fs));
        }
    }
    return generalize_from_symbols(th, sym_terms);
}

bool SygusGrammar::nt_has_op(NtId nt_id, std::string_view op_name) const {
    if (nt_id >= nonterminals.size()) return false;
    for (const auto& rule : nonterminals[nt_id].rules) {
        if (rule.kind == GrammarRule::Kind::OP_APP) {
            if (rule.effective_op_name() == op_name) return true;
        } else if (rule.kind == GrammarRule::Kind::TEMPLATE_TERM) {
            if (term_contains_op(rule.payload, op_name)) return true;
        }
    }
    return false;
}

bool SygusGrammar::has_op(std::string_view op_name) const {
    for (NtId i = 0; i < nonterminals.size(); ++i) {
        if (nt_has_op(i, op_name)) return true;
    }
    return false;
}

bool SygusGrammar::has_ite() const {
    return has_op(smtlib::ITE);
}

bool SygusGrammar::has_bool_connectives() const {
    for (const auto& nt_desc : nonterminals) {
        for (const auto& rule : nt_desc.rules) {
            if (rule.kind == GrammarRule::Kind::OP_APP) {
                if (is_bool_connective_name(rule.effective_op_name())) return true;
            } else if (rule.kind == GrammarRule::Kind::TEMPLATE_TERM && rule.payload) {
                if (term_contains_op(rule.payload, smtlib::AND) ||
                    term_contains_op(rule.payload, smtlib::OR) ||
                    term_contains_op(rule.payload, smtlib::NOT) ||
                    term_contains_op(rule.payload, smtlib::IMPLIES) ||
                    term_contains_op(rule.payload, smtlib::XOR)) {
                    return true;
                }
            }
        }
    }
    return false;
}

std::string SygusGrammar::to_string() const {
    std::ostringstream out;
    out << "(";
    for (size_t i = 0; i < nonterminals.size(); ++i) {
        if (i > 0) out << " ";
        out << "(" << print_term::quote_identifier(nonterminals[i].name) << " "
            << (nonterminals[i].sort ? nonterminals[i].sort->to_string() : "?") << ")";
    }
    out << ")\n(";
    for (size_t i = 0; i < nonterminals.size(); ++i) {
        if (i > 0) out << "\n ";
        const auto& nt_desc = nonterminals[i];
        out << "(" << print_term::quote_identifier(nt_desc.name) << " "
            << (nt_desc.sort ? nt_desc.sort->to_string() : "?") << " (";
        for (size_t r = 0; r < nt_desc.rules.size(); ++r) {
            if (r > 0) out << " ";
            const auto& rule = nt_desc.rules[r];
            switch (rule.kind) {
                case GrammarRule::Kind::CONSTANT:
                case GrammarRule::Kind::VAR:
                    out << (rule.payload ? rule.payload->to_string() : "<null>");
                    break;
                case GrammarRule::Kind::ANY_CONSTANT:
                    out << "(Constant "
                        << (nt_desc.sort ? nt_desc.sort->to_string() : "?") << ")";
                    break;
                case GrammarRule::Kind::OP_APP: {
                    std::string op_str;
                    if (rule.op_sym) {
                        op_str = rule.op_sym->indexed_name();
                        if (rule.op_sym->is_return_overload()) {
                            op_str = "(as " + op_str + " " +
                                     rule.op_sym->return_sort()->to_string() + ")";
                        }
                    } else {
                        op_str = print_term::quote_identifier(rule.op_name);
                        if (!rule.op_indices.empty()) {
                            std::string idx = "(_ " + op_str;
                            for (const auto& ix : rule.op_indices) {
                                idx += " " + ix;
                            }
                            idx += ")";
                            op_str = std::move(idx);
                        }
                        if (rule.op_return_sort) {
                            op_str = "(as " + op_str + " " +
                                     rule.op_return_sort->to_string() + ")";
                        }
                    }
                    if (rule.arg_nts.empty()) {
                        out << op_str;
                    } else {
                        out << "(" << op_str;
                        for (NtId c : rule.arg_nts) {
                            out << " ";
                            if (c < nonterminals.size()) {
                                out << print_term::quote_identifier(nonterminals[c].name);
                            } else {
                                out << "<invalid:" << c << ">";
                            }
                        }
                        out << ")";
                    }
                    break;
                }
                case GrammarRule::Kind::TEMPLATE_TERM: {
                    if (!rule.payload) {
                        out << "<null-template>";
                    } else if (rule.template_slots.size() == 1 &&
                               rule.payload == rule.template_slots[0] &&
                               rule.arg_nts[0] < nonterminals.size()) {
                        out << print_term::quote_identifier(nonterminals[rule.arg_nts[0]].name);
                    } else {
                        out << rule.payload->to_string();
                        if (!rule.template_slots.empty()) {
                            out << "[";
                            for (size_t k = 0; k < rule.template_slots.size(); ++k) {
                                if (k > 0) out << ",";
                                out << rule.template_slots[k]->name() << "<-";
                                if (k < rule.arg_nts.size() &&
                                    rule.arg_nts[k] < nonterminals.size()) {
                                    out << nonterminals[rule.arg_nts[k]].name;
                                } else {
                                    out << "?";
                                }
                            }
                            out << "]";
                        }
                    }
                    break;
                }
            }
        }
        out << "))";
    }
    out << ")";
    return out.str();
}

} // namespace helix::sygus
