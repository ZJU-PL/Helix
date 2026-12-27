#include "sygus/find_synth.hpp"

#include "logic/exceptions.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_translator.hpp"
#include "logic/term_utils.hpp"
#include "smtlib2/helix_solver.hpp"
#include "sygus/sygus_grammar_cons.hpp"
#include "sygus/sygus_grammar_norm.hpp"

#include <algorithm>
#include <map>
#include <numeric>
#include <set>
#include <unordered_set>

namespace helix::sygus {

namespace {

bool has_quantifier_subterm(const Term* root) {
    if (!root) return false;
    std::unordered_set<const Term*> visited;
    std::vector<const Term*> st{root};
    while (!st.empty()) {
        const Term* t = st.back();
        st.pop_back();
        if (!t || !visited.insert(t).second) continue;
        switch (t->kind()) {
            case TermKind::Quantified:
                return true;
            case TermKind::Application:
                for (Term* p : t->as_app()->parameters()) st.push_back(p);
                break;
            case TermKind::Let:
                st.push_back(t->as_let()->subterm());
                for (Term* v : t->as_let()->values()) st.push_back(v);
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

void collect_nullary_uninterp_terms(const Term* root,
                                    std::unordered_set<Term*>& seen,
                                    std::vector<Term*>& out) {
    if (!root) return;
    std::unordered_set<const Term*> visited;
    std::vector<const Term*> st{root};
    while (!st.empty()) {
        const Term* t = st.back();
        st.pop_back();
        if (!t || !visited.insert(t).second) continue;
        switch (t->kind()) {
            case TermKind::Application: {
                const auto* app = t->as_app();
                FunctionSymbol* fn = app->function();
                if (app->num_params() == 0 && fn->is_uninterpreted() &&
                    !fn->is_defined() && !fn->is_constructor() && !fn->is_model_value()) {
                    Term* mut_t = const_cast<Term*>(t);
                    if (seen.insert(mut_t).second) out.push_back(mut_t);
                }
                for (Term* p : app->parameters()) st.push_back(p);
                break;
            }
            case TermKind::Let:
                st.push_back(t->as_let()->subterm());
                for (Term* v : t->as_let()->values()) st.push_back(v);
                break;
            case TermKind::Annotated:
                st.push_back(t->as_annot()->subterm());
                break;
            case TermKind::Quantified:
                st.push_back(t->as_quant()->subformula());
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
}

void collect_free_syms_in_grammar(const SygusGrammar& g, std::vector<Term*>& out) {
    std::unordered_set<Term*> seen;
    for (const auto& nt : g.nonterminals) {
        for (const auto& rule : nt.rules) {
            if (rule.payload) {
                collect_nullary_uninterp_terms(rule.payload, seen, out);
            }
        }
    }
    std::sort(out.begin(), out.end(),
              [](const Term* a, const Term* b) { return a->id() < b->id(); });
}

void collect_subterms_dfs(Term* root,
                          std::unordered_set<Term*>& seen,
                          std::vector<Term*>& out) {
    if (!root || !seen.insert(root).second) return;
    if (root->is_application()) {
        for (Term* p : root->as_app()->parameters()) {
            collect_subterms_dfs(p, seen, out);
        }
    } else if (root->is_annotated()) {
        collect_subterms_dfs(root->as_annot()->subterm(), seen, out);
    } else if (root->is_let()) {
        for (Term* v : root->as_let()->values()) collect_subterms_dfs(v, seen, out);
        collect_subterms_dfs(root->as_let()->subterm(), seen, out);
    }
    out.push_back(root);
}

// Lightweight local e-graph for congruence-closure filtering of candidate rewrite pairs.
class LocalCongruenceClosure {
public:
    uint32_t add_term(Term* t) {
        if (auto it = term_to_id_.find(t); it != term_to_id_.end()) {
            return it->second;
        }
        uint32_t id = static_cast<uint32_t>(parent_.size());
        parent_.push_back(id);
        terms_.push_back(t);
        term_to_id_[t] = id;
        if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) {
                (void)add_term(p);
            }
        }
        return id;
    }

    uint32_t find(uint32_t x) {
        while (parent_[x] != x) {
            parent_[x] = parent_[parent_[x]];
            x = parent_[x];
        }
        return x;
    }

    bool merge(uint32_t a, uint32_t b) {
        a = find(a);
        b = find(b);
        if (a == b) return false;
        if (a > b) std::swap(a, b);
        parent_[b] = a;
        return true;
    }

    bool same_class(Term* a, Term* b) {
        auto ia = term_to_id_.find(a);
        auto ib = term_to_id_.find(b);
        if (ia == term_to_id_.end() || ib == term_to_id_.end()) return false;
        return find(ia->second) == find(ib->second);
    }

    void close_congruences() {
        bool changed = true;
        uint32_t guard = 0;
        while (changed && guard++ < 64) {
            changed = false;
            std::map<std::pair<FunctionSymbol*, std::vector<uint32_t>>, uint32_t> sig_table;
            const size_t n = terms_.size();
            for (size_t i = 0; i < n; ++i) {
                Term* t = terms_[i];
                if (!t->is_application()) continue;
                auto* app = t->as_app();
                if (app->num_params() == 0) continue;
                std::vector<uint32_t> arg_reps;
                arg_reps.reserve(app->num_params());
                for (Term* p : app->parameters()) {
                    arg_reps.push_back(find(term_to_id_[p]));
                }
                auto key = std::make_pair(app->function(), std::move(arg_reps));
                auto [it, inserted] = sig_table.emplace(std::move(key), static_cast<uint32_t>(i));
                if (!inserted) {
                    if (merge(it->second, static_cast<uint32_t>(i))) {
                        changed = true;
                    }
                }
            }
        }
    }

    const std::vector<Term*>& terms() const noexcept { return terms_; }

private:
    std::vector<uint32_t> parent_;
    std::vector<Term*> terms_;
    std::unordered_map<Term*, uint32_t> term_to_id_;
};

} // namespace

// =========================================================================
// FindSynthTarget helpers
// =========================================================================

bool parse_find_synth_target(std::string_view kw, FindSynthTarget& out) noexcept {
    if (kw == ":enum") { out = FindSynthTarget::ENUM; return true; }
    if (kw == ":rewrite") { out = FindSynthTarget::REWRITE; return true; }
    if (kw == ":rewrite_unsound") { out = FindSynthTarget::REWRITE_UNSOUND; return true; }
    if (kw == ":rewrite_input") { out = FindSynthTarget::REWRITE_INPUT; return true; }
    if (kw == ":query") { out = FindSynthTarget::QUERY; return true; }
    return false;
}

const char* find_synth_target_to_string(FindSynthTarget target) noexcept {
    switch (target) {
        case FindSynthTarget::ENUM:            return ":enum";
        case FindSynthTarget::REWRITE:         return ":rewrite";
        case FindSynthTarget::REWRITE_UNSOUND: return ":rewrite_unsound";
        case FindSynthTarget::REWRITE_INPUT:   return ":rewrite_input";
        case FindSynthTarget::QUERY:           return ":query";
    }
    return ":enum";
}

// =========================================================================
// CandidateRewriteFilter
// =========================================================================

CandidateRewriteFilter::CandidateRewriteFilter(Theory& th,
                                               std::span<TermVariable* const> formal_params)
    : th_(th), formal_params_(formal_params.begin(), formal_params.end()) {
    std::unordered_map<Sort*, uint32_t> next_rank;
    for (TermVariable* tv : formal_params_) {
        if (!tv) continue;
        Sort* rs = tv->sort()->real_sort();
        uint32_t r = next_rank[rs]++;
        param_sort_rank_[tv] = r;
    }
}

void CandidateRewriteFilter::clear() {
    accepted_.clear();
}

void CandidateRewriteFilter::add_accepted(Term* lhs, Term* rhs) {
    if (!lhs || !rhs || lhs == rhs) return;
    accepted_.emplace_back(lhs, rhs);
}

bool CandidateRewriteFilter::passes_var_order(Term* a, Term* b) const {
    if (param_sort_rank_.empty()) return true;

    std::unordered_map<Sort*, uint32_t> expected_next;
    std::unordered_set<TermVariable*> seen;

    auto walk = [&](auto&& self, Term* t) -> bool {
        if (!t) return true;
        switch (t->kind()) {
            case TermKind::Variable: {
                TermVariable* tv = t->as_var();
                auto it = param_sort_rank_.find(tv);
                if (it == param_sort_rank_.end()) return true;
                if (!seen.insert(tv).second) return true;
                Sort* rs = tv->sort()->real_sort();
                uint32_t& exp = expected_next[rs];
                if (it->second != exp) return false;
                ++exp;
                return true;
            }
            case TermKind::Application:
                for (Term* p : t->as_app()->parameters()) {
                    if (!self(self, p)) return false;
                }
                return true;
            case TermKind::Annotated:
                return self(self, t->as_annot()->subterm());
            case TermKind::Let:
                for (Term* v : t->as_let()->values()) {
                    if (!self(self, v)) return false;
                }
                return self(self, t->as_let()->subterm());
            default:
                return true;
        }
    };

    // Check canonical ascending order starting from `b` (smaller representative) then `a`,
    // or starting from `a` then `b`. Require `b` then `a` (the smaller representative
    // introduces variables in canonical order) so `(= (+ y x) (+ x y))` passes while
    // `(= (+ y 0) y)` and `(= (+ z x) (+ x z))` are rejected!
    if (walk(walk, b) && walk(walk, a)) return true;

    // Also allow the reverse orientation `(a, b)` when `a` itself starts with canonical order
    // and introduces variables that `b` omits (e.g., `(= (bvand x 0) 0)`).
    expected_next.clear();
    seen.clear();
    return walk(walk, a) && walk(walk, b);
}

bool CandidateRewriteFilter::match_pattern(Term* pat, Term* target,
                                           std::unordered_map<TermVariable*, Term*>& subst) const {
    if (!pat || !target) return false;
    while (pat->is_annotated()) pat = pat->as_annot()->subterm();
    while (target->is_annotated()) target = target->as_annot()->subterm();

    if (pat->is_variable()) {
        TermVariable* pv = pat->as_var();
        if (param_sort_rank_.count(pv) > 0) {
            if (!target->sort()->real_sort()->equals_sort(pv->sort()->real_sort())) {
                return false;
            }
            auto it = subst.find(pv);
            if (it != subst.end()) return it->second == target;
            subst.emplace(pv, target);
            return true;
        }
        return pat == target;
    }

    if (pat == target) return true;
    if (pat->kind() != target->kind()) return false;

    if (pat->is_application()) {
        const auto* pa = pat->as_app();
        const auto* ta = target->as_app();
        if (pa->function() != ta->function() || pa->num_params() != ta->num_params()) {
            return false;
        }
        for (size_t i = 0; i < pa->num_params(); ++i) {
            if (!match_pattern(pa->param(i), ta->param(i), subst)) return false;
        }
        return true;
    }
    return false;
}

bool CandidateRewriteFilter::is_syntactically_subsumed(Term* a, Term* b) const {
    for (const auto& [rlhs, rrhs] : accepted_) {
        // Check if (rlhs, rrhs) simultaneously matches (a, b) or (b, a) under one substitution.
        std::unordered_map<TermVariable*, Term*> subst;
        if (match_pattern(rlhs, a, subst) && match_pattern(rrhs, b, subst)) {
            return true;
        }
        subst.clear();
        if (match_pattern(rlhs, b, subst) && match_pattern(rrhs, a, subst)) {
            return true;
        }
    }
    return false;
}

bool CandidateRewriteFilter::is_congruent_under_accepted(Term* a, Term* b) const {
    if (accepted_.empty()) return false;

    LocalCongruenceClosure cc;
    uint32_t id_a = cc.add_term(a);
    uint32_t id_b = cc.add_term(b);
    if (cc.find(id_a) == cc.find(id_b)) return true;

    // Perform up to 2 rounds of pattern instantiation + congruence closure over the small
    // subterm universe of `(a, b)`. Cap total terms so instantiation stays tiny & O(1).
    constexpr size_t kMaxLocalTerms = 192;
    for (int round = 0; round < 2; ++round) {
        const size_t snap_n = cc.terms().size();
        bool merged_any = false;
        for (size_t ti = 0; ti < snap_n && cc.terms().size() < kMaxLocalTerms; ++ti) {
            Term* sub = cc.terms()[ti];
            for (const auto& [rlhs, rrhs] : accepted_) {
                if (cc.terms().size() >= kMaxLocalTerms) break;
                // Only instantiate rules whose RHS variables are a subset of LHS variables
                // (or vice versa) so no unbound pattern variables remain.
                auto try_dir = [&](Term* pat_from, Term* pat_to) {
                    std::unordered_map<TermVariable*, Term*> subst;
                    if (!match_pattern(pat_from, sub, subst)) return;
                    for (TermVariable* fv : pat_to->free_vars()) {
                        if (param_sort_rank_.count(fv) > 0 && subst.count(fv) == 0) {
                            return;
                        }
                    }
                    Term* inst = subst.empty() ? pat_to : substitute_term(th_, pat_to, subst);
                    if (!inst) return;
                    uint32_t id_sub = cc.add_term(sub);
                    uint32_t id_inst = cc.add_term(inst);
                    if (cc.merge(id_sub, id_inst)) merged_any = true;
                };
                try_dir(rlhs, rrhs);
                try_dir(rrhs, rlhs);
            }
        }
        cc.close_congruences();
        if (cc.find(id_a) == cc.find(id_b)) return true;
        if (!merged_any) break;
    }
    return cc.find(id_a) == cc.find(id_b);
}

CandidateRewriteFilter::RejectReason CandidateRewriteFilter::check(Term* lhs, Term* rhs) const {
    if (!passes_var_order(lhs, rhs)) return RejectReason::VAR_ORDER;
    if (is_syntactically_subsumed(lhs, rhs)) return RejectReason::SUBSUMPTION;
    if (is_congruent_under_accepted(lhs, rhs)) return RejectReason::CONGRUENCE;
    return RejectReason::ACCEPTED;
}

// =========================================================================
// FindSynthSolver
// =========================================================================

FindSynthSolver::FindSynthSolver(Theory& th, FindSynthOptions opts)
    : th_(th), opts_(std::move(opts)), rewriter_(th, opts_.rewriter_level) {}

FindSynthSolver::~FindSynthSolver() = default;

void FindSynthSolver::reset() {
    active_ = false;
    assertions_.clear();
    sessions_.clear();
    cur_session_idx_ = 0;
    stats_ = FindSynthStats{};
    rewriter_.set_level(opts_.rewriter_level);
    rewriter_.clear_cache();
}

bool FindSynthSolver::is_timed_out() const noexcept {
    return opts_.timeout && opts_.timeout->is_termination_requested();
}

Term* FindSynthSolver::restore_original_symbols(
    Term* t, const std::unordered_map<TermVariable*, Term*>& param_to_orig) {
    if (!t || param_to_orig.empty()) return t;
    return substitute_term(th_, t, param_to_orig);
}

SygusGrammar FindSynthSolver::prepare_grammar(
    const SygusGrammar* opt_grammar,
    std::span<Term* const> assertions,
    FindSynthTarget target,
    std::unordered_map<TermVariable*, Term*>& out_param_to_orig) {
    out_param_to_orig.clear();

    if (opt_grammar != nullptr) {
        SygusGrammar g = *opt_grammar;
        if (target == FindSynthTarget::QUERY &&
            (!g.start_sort() || !g.start_sort()->real_sort()->is_bool_sort())) {
            throw SMTLIBException("find-synth :query grammar must have Bool start sort");
        }
        // If grammar uses declared 0-ary SMT constants instead of formal params (standard
        // SMT-LIB `(find-synth ...)` usage), generalize them into formal params for sampling
        // and filtering, while preserving `out_param_to_orig` to restore original symbols.
        if (g.formal_params.empty()) {
            std::vector<Term*> free_syms;
            collect_free_syms_in_grammar(g, free_syms);
            if (!free_syms.empty()) {
                auto new_fps = g.generalize_from_symbols(th_, free_syms);
                for (size_t i = 0; i < free_syms.size() && i < new_fps.size(); ++i) {
                    out_param_to_orig[new_fps[i]] = free_syms[i];
                }
            }
        }
        return g;
    }

    // No explicit grammar supplied: synthesize a default grammar from declared 0-ary symbols
    // and assertion constants.
    if (!th_.has_logic()) {
        th_.set_logic(Logics::all_logic());
    }
    std::vector<Term*> orig_consts;
    std::unordered_set<Term*> seen_consts;
    for (FunctionSymbol* fs : th_.all_declared_funs_order()) {
        if (!fs || fs->num_params() != 0 || !fs->is_uninterpreted() ||
            fs->is_defined() || fs->is_constructor()) {
            continue;
        }
        if (th_.lookup_declared_fun(fs->name()) != fs) continue;
        Term* ct = th_.term(fs);
        if (seen_consts.insert(ct).second) orig_consts.push_back(ct);
    }

    std::vector<TermVariable*> fps;
    fps.reserve(orig_consts.size());
    for (Term* ct : orig_consts) {
        std::string nm(ct->as_app()->function()->name());
        TermVariable* fp = th_.create_fresh_term_variable("__fs_" + nm, ct->sort()->real_sort());
        fps.push_back(fp);
        out_param_to_orig[fp] = ct;
    }

    Sort* range_sort = th_.bool_sort();
    if (target != FindSynthTarget::QUERY && !fps.empty()) {
        range_sort = fps[0]->sort()->real_sort();
    } else if (target != FindSynthTarget::QUERY && th_.int_sort()) {
        range_sort = th_.int_sort();
        fps.push_back(th_.create_fresh_term_variable("__fs_x", range_sort));
        fps.push_back(th_.create_fresh_term_variable("__fs_y", range_sort));
    }

    GrammarConsOptions gopts;
    gopts.mode = GrammarConsMode::SIMPLE;
    gopts.use_disj = true;
    gopts.add_bv_special_consts = true;
    // Collect ground constants appearing in assertions as extra grammar seeds.
    std::unordered_set<Term*> seen_sub;
    std::vector<Term*> subterms;
    for (Term* a : assertions) collect_subterms_dfs(a, seen_sub, subterms);
    for (Term* s : subterms) {
        if (s->is_constant()) gopts.extra_terms.push_back(s);
    }
    return SygusGrammarCons::mk_default_grammar(th_, range_sort, fps, gopts);
}

std::vector<SygusGrammar> FindSynthSolver::abstract_input_grammars(
    std::span<Term* const> assertions) {
    std::unordered_set<Term*> seen_sub;
    std::vector<Term*> subterms;
    for (Term* a : assertions) {
        collect_subterms_dfs(a, seen_sub, subterms);
    }

    // Collect all sorts, constants per sort, and interpreted operators appearing in assertions.
    std::vector<Sort*> sort_order;
    std::unordered_set<Sort*> sort_set;
    std::unordered_map<Sort*, std::vector<Term*>> consts_by_sort;
    std::unordered_map<Sort*, std::unordered_set<Term*>> consts_seen;
    std::unordered_map<Sort*, std::vector<FunctionSymbol*>> ops_by_ret;
    std::unordered_map<Sort*, std::unordered_set<FunctionSymbol*>> ops_seen;
    std::unordered_map<Sort*, uint32_t> sym_count_by_sort;
    std::unordered_set<FunctionSymbol*> counted_nullary;

    auto record_sort = [&](Sort* s) {
        if (!s) return;
        Sort* rs = s->real_sort();
        if (sort_set.insert(rs).second) sort_order.push_back(rs);
    };

    for (Term* t : subterms) {
        if (!t) continue;
        Sort* rs = t->sort()->real_sort();
        record_sort(rs);

        if (t->is_constant()) {
            if (consts_seen[rs].insert(t).second) {
                consts_by_sort[rs].push_back(t);
            }
            continue;
        }
        if (t->is_application()) {
            auto* app = t->as_app();
            FunctionSymbol* fs = app->function();
            if (app->num_params() == 0) {
                if (fs->is_intern() && !fs->is_uninterpreted_internal() && !fs->is_model_value()) {
                    if (consts_seen[rs].insert(t).second) {
                        consts_by_sort[rs].push_back(t);
                    }
                } else if (fs->is_uninterpreted() && !fs->is_defined()) {
                    if (counted_nullary.insert(fs).second) {
                        ++sym_count_by_sort[rs];
                    }
                }
            } else if (!fs->is_uninterpreted() || fs->is_constructor() || fs->is_selector() || fs->is_tester()) {
                for (Sort* ps : fs->param_sorts()) record_sort(ps);
                if (ops_seen[rs].insert(fs).second) {
                    ops_by_ret[rs].push_back(fs);
                }
            }
        }
    }

    // Build one grammar per sort that has at least one operator in the input assertions.
    std::vector<SygusGrammar> result;
    const uint32_t max_vars = std::max<uint32_t>(1, opts_.max_input_vars_per_sort);

    for (Sort* root_sort : sort_order) {
        auto op_it = ops_by_ret.find(root_sort);
        if (op_it == ops_by_ret.end() || op_it->second.empty()) continue;

        // Gather all sorts reachable from `root_sort` through observed operators.
        std::vector<Sort*> work{root_sort};
        std::vector<Sort*> active_sorts{root_sort};
        std::unordered_set<Sort*> active_set{root_sort};
        while (!work.empty()) {
            Sort* s = work.back();
            work.pop_back();
            auto oit = ops_by_ret.find(s);
            if (oit == ops_by_ret.end()) continue;
            for (FunctionSymbol* fs : oit->second) {
                for (Sort* ps : fs->param_sorts()) {
                    Sort* prs = ps->real_sort();
                    if (active_set.insert(prs).second) {
                        active_sorts.push_back(prs);
                        work.push_back(prs);
                    }
                }
            }
        }

        SygusGrammar g;
        std::unordered_map<Sort*, NtId> sort_to_nt;
        for (Sort* s : active_sorts) {
            NtId nid = g.add_nonterminal("NT_" + std::to_string(sort_to_nt.size()), s);
            sort_to_nt[s] = nid;
        }
        g.start_nt = sort_to_nt[root_sort];

        // Create up to `max_input_vars_per_sort` formal variables per active sort.
        for (Sort* s : active_sorts) {
            NtId nid = sort_to_nt[s];
            uint32_t nvars = std::clamp<uint32_t>(sym_count_by_sort[s], 1u, max_vars);
            // Use at least 2 variables for the root sort so binary commutativity/identities can be found.
            if (s == root_sort && nvars < std::min<uint32_t>(2u, max_vars)) {
                nvars = std::min<uint32_t>(2u, max_vars);
            }
            for (uint32_t vi = 0; vi < nvars; ++vi) {
                std::string vname = "v_" + std::to_string(nid) + "_" + std::to_string(vi);
                TermVariable* tv = th_.create_fresh_term_variable(vname, s);
                g.formal_params.push_back(tv);
                g.add_rule(nid, GrammarRule::make_var(tv));
            }
            if (auto cit = consts_by_sort.find(s); cit != consts_by_sort.end()) {
                for (Term* ct : cit->second) {
                    g.add_rule(nid, GrammarRule::make_constant(ct));
                }
            }
            // Add observed operators returning `s`.
            if (auto oit = ops_by_ret.find(s); oit != ops_by_ret.end()) {
                for (FunctionSymbol* fs : oit->second) {
                    std::vector<NtId> arg_nts;
                    arg_nts.reserve(fs->num_params());
                    bool ok = true;
                    for (Sort* ps : fs->param_sorts()) {
                        auto sit = sort_to_nt.find(ps->real_sort());
                        if (sit == sort_to_nt.end()) { ok = false; break; }
                        arg_nts.push_back(sit->second);
                    }
                    if (ok) {
                        g.add_rule(nid, GrammarRule::make_op(fs, std::move(arg_nts)));
                    }
                }
            }
        }

        g.prune_unproductive();
        if (g.is_well_founded()) {
            result.push_back(std::move(g));
        }
    }

    return result;
}

std::unique_ptr<FindSynthSolver::SubSession> FindSynthSolver::build_sub_session(
    SygusGrammar grammar,
    std::unordered_map<TermVariable*, Term*> param_to_orig,
    FindSynthTarget mode_kind) {
    auto sub = std::make_unique<SubSession>();
    sub->grammar = std::move(grammar);
    sub->param_to_orig_sym = std::move(param_to_orig);

    // Expand define-funs and prune unproductive NTs. Keep all rules un-minimized in
    // :rewrite / :rewrite_unsound so equivalences between rules can be discovered.
    const bool minimize = (mode_kind == FindSynthTarget::ENUM || mode_kind == FindSynthTarget::QUERY);
    RewriteFn norm_rw;
    if (minimize && opts_.rewriter_level != RewriteLevel::NONE) {
        norm_rw = [this](Term* t) { return rewriter_.rewrite(t); };
    }
    SygusGrammarNorm::normalize(th_, sub->grammar, norm_rw, minimize);

    if (!sub->grammar.is_well_founded()) {
        sub->exhausted = true;
        return sub;
    }

    EnumOptions eopts;
    eopts.max_size = opts_.max_size;
    eopts.enum_any_const_holes = false; // Emit concrete terms for find-synth!
    eopts.any_const_per_size_budget = 6;

    if (mode_kind == FindSynthTarget::ENUM || mode_kind == FindSynthTarget::QUERY) {
        eopts.enable_symmetry_breaking = true;
        if (opts_.rewriter_level != RewriteLevel::NONE) {
            eopts.rewriter = [this](Term* t) { return rewriter_.rewrite(t); };
        }
    } else {
        // :rewrite and :rewrite_unsound disable symmetry breaking & rewriter dedup during
        // enumeration so all syntactic candidates reach the sampler / rewriter check.
        eopts.enable_symmetry_breaking = false;
    }

    sub->enumerator = std::make_unique<SygusEnumerator>(th_, sub->grammar, std::move(eopts));

    if (mode_kind != FindSynthTarget::ENUM) {
        SamplerOptions sopts;
        sopts.seed = opts_.seed;
        sopts.num_points = opts_.num_samples;
        sopts.default_on_unspecified_fp = false; // Strict partiality preservation!
        sub->sampler = std::make_unique<SygusSampler>(th_, sopts);
        sub->sampler->initialize(sub->grammar.formal_params, opts_.num_samples);
        sub->trie = std::make_unique<LazyTrie>();
    }

    if (mode_kind == FindSynthTarget::REWRITE) {
        sub->filter = std::make_unique<CandidateRewriteFilter>(th_, sub->grammar.formal_params);
    }

    return sub;
}

LBool FindSynthSolver::verify_equiv_smt(Term* t1, Term* t2,
                                        std::span<TermVariable* const> formal_params,
                                        SamplePoint* out_ce) {
    ++stats_.smt_checks;
    try {
        HelixSolver worker;
        worker.set_option(smtlib::PRINT_SUCCESS, false);
        worker.set_option(smtlib::PRODUCE_MODELS, true);
        worker.set_option(smtlib::STRICT_LOGIC_CHECK, false);
        if (opts_.verify_timeout_ms > 0) {
            worker.set_option(smtlib::TIMEOUT, opts_.verify_timeout_ms);
        }
        const bool has_q = has_quantifier_subterm(t1) || has_quantifier_subterm(t2);
        worker.set_logic(has_q ? "ALL" : "QF_ALL");

        TermTranslator tr(th_, worker.theory());
        tr.clone_declarations();

        std::vector<Term*> var_consts;
        var_consts.reserve(formal_params.size());
        for (size_t i = 0; i < formal_params.size(); ++i) {
            Sort* ws = tr.translate_sort(formal_params[i]->sort());
            std::string cname = "__fs_v_" + std::to_string(i);
            FunctionSymbol* cfs = worker.theory().declare_fun(cname, {}, ws);
            Term* ct = worker.theory().term(cfs);
            tr.bind_var(formal_params[i], ct);
            var_consts.push_back(ct);
        }

        Term* wt1 = tr.translate_term(t1);
        Term* wt2 = tr.translate_term(t2);
        Term* neq = worker.theory().mk_not(worker.theory().mk_eq(wt1, wt2));
        worker.assert_term(neq);

        LBool res = worker.check_sat();
        if (res == LBool::UNSAT) {
            ++stats_.smt_confirmed;
            return LBool::UNSAT;
        }
        if (res == LBool::SAT) {
            ++stats_.smt_refuted;
            if (out_ce && !var_consts.empty()) {
                out_ce->clear();
                out_ce->reserve(var_consts.size());
                auto vals = worker.get_value(var_consts);
                TermTranslator back(worker.theory(), th_);
                bool all_ok = (vals.size() == var_consts.size());
                for (size_t i = 0; i < vals.size() && all_ok; ++i) {
                    Term* v_src = vals[i].value ? back.translate_term(vals[i].value) : nullptr;
                    ConcreteValue cv = SygusEvaluator::from_term_static(v_src);
                    if (!cv.is_valid()) {
                        all_ok = false;
                        break;
                    }
                    out_ce->push_back(std::move(cv));
                }
                if (!all_ok) out_ce->clear();
            }
            return LBool::SAT;
        }
        ++stats_.smt_unknown;
        return LBool::UNKNOWN;
    } catch (...) {
        ++stats_.smt_unknown;
        return LBool::UNKNOWN;
    }
}

LBool FindSynthSolver::verify_query_smt(Term* q,
                                        std::span<TermVariable* const> formal_params,
                                        std::span<Term* const> assertions) {
    ++stats_.smt_checks;
    try {
        HelixSolver worker;
        worker.set_option(smtlib::PRINT_SUCCESS, false);
        worker.set_option(smtlib::PRODUCE_MODELS, false);
        worker.set_option(smtlib::STRICT_LOGIC_CHECK, false);
        if (opts_.verify_timeout_ms > 0) {
            worker.set_option(smtlib::TIMEOUT, opts_.verify_timeout_ms);
        }
        bool has_q = has_quantifier_subterm(q);
        for (Term* a : assertions) {
            if (has_q) break;
            has_q = has_quantifier_subterm(a);
        }
        worker.set_logic(has_q ? "ALL" : "QF_ALL");

        TermTranslator tr(th_, worker.theory());
        tr.clone_declarations();

        for (size_t i = 0; i < formal_params.size(); ++i) {
            Sort* ws = tr.translate_sort(formal_params[i]->sort());
            std::string cname = "__fs_q_" + std::to_string(i);
            FunctionSymbol* cfs = worker.theory().declare_fun(cname, {}, ws);
            tr.bind_var(formal_params[i], worker.theory().term(cfs));
        }

        for (Term* a : assertions) {
            worker.assert_term(tr.translate_term(a));
        }
        worker.assert_term(tr.translate_term(q));

        LBool res = worker.check_sat();
        if (res == LBool::SAT || res == LBool::UNSAT) ++stats_.smt_confirmed;
        else ++stats_.smt_unknown;
        return res;
    } catch (...) {
        ++stats_.smt_unknown;
        return LBool::UNKNOWN;
    }
}

Term* FindSynthSolver::find_synth(FindSynthTarget target,
                                  const SygusGrammar* opt_grammar,
                                  std::span<Term* const> assertions) {
    reset();
    active_ = true;
    target_ = target;
    assertions_.assign(assertions.begin(), assertions.end());

    if (target == FindSynthTarget::REWRITE_INPUT && opt_grammar == nullptr) {
        auto input_grammars = abstract_input_grammars(assertions);
        for (auto& g : input_grammars) {
            sessions_.push_back(build_sub_session(std::move(g), {}, FindSynthTarget::REWRITE));
        }
    } else {
        std::unordered_map<TermVariable*, Term*> param_to_orig;
        SygusGrammar g = prepare_grammar(opt_grammar, assertions, target, param_to_orig);
        FindSynthTarget effective_mode =
            (target == FindSynthTarget::REWRITE_INPUT) ? FindSynthTarget::REWRITE : target;
        sessions_.push_back(build_sub_session(std::move(g), std::move(param_to_orig), effective_mode));
    }

    return find_synth_next();
}

Term* FindSynthSolver::find_synth_next() {
    if (!active_) return nullptr;

    while (cur_session_idx_ < sessions_.size()) {
        SubSession& sub = *sessions_[cur_session_idx_];
        if (sub.exhausted) {
            ++cur_session_idx_;
            continue;
        }
        Term* res = nullptr;
        switch (target_) {
            case FindSynthTarget::ENUM:
                res = step_enum(sub);
                break;
            case FindSynthTarget::REWRITE:
            case FindSynthTarget::REWRITE_INPUT:
                res = step_rewrite(sub);
                break;
            case FindSynthTarget::REWRITE_UNSOUND:
                res = step_rewrite_unsound(sub);
                break;
            case FindSynthTarget::QUERY:
                res = step_query(sub);
                break;
        }
        if (res != nullptr) {
            ++stats_.results_emitted;
            return res;
        }
        if (is_timed_out()) return nullptr;
        sub.exhausted = true;
        ++cur_session_idx_;
    }
    return nullptr;
}

Term* FindSynthSolver::step_enum(SubSession& sub) {
    if (!sub.enumerator || sub.enumerator->is_exhausted() || is_timed_out()) {
        return nullptr;
    }
    Term* t = sub.enumerator->next();
    if (!t) return nullptr;
    ++stats_.candidates_enumerated;
    return restore_original_symbols(t, sub.param_to_orig_sym);
}

Term* FindSynthSolver::step_rewrite(SubSession& sub) {
    if (!sub.enumerator || !sub.sampler || !sub.trie) return nullptr;

    uint64_t step_budget = 0;
    while (!sub.enumerator->is_exhausted() && !is_timed_out()) {
        if (opts_.max_candidates > 0 && step_budget >= opts_.max_candidates) {
            return nullptr;
        }
        Term* cand = sub.enumerator->next();
        if (!cand) return nullptr;
        ++step_budget;
        ++stats_.candidates_enumerated;

        auto ir = sub.trie->add(cand, *sub.sampler);
        if (ir.had_partial) {
            ++stats_.partial_skipped;
            continue;
        }
        if (ir.is_new || !ir.representative || ir.representative == cand) {
            continue;
        }

        // Candidate equivalence collision: `cand` and `rep` agreed on all sample points!
        Term* rep = ir.representative;
        ++stats_.sampler_collisions;

        if (opts_.skip_already_rewritten && opts_.rewriter_level != RewriteLevel::NONE) {
            if (rewriter_.rewrite(cand) == rewriter_.rewrite(rep)) {
                continue;
            }
        }

        if (opts_.enable_rewrite_filter && sub.filter) {
            auto reason = sub.filter->check(cand, rep);
            if (reason == CandidateRewriteFilter::RejectReason::VAR_ORDER) {
                ++stats_.filtered_var_order;
                continue;
            }
            if (reason == CandidateRewriteFilter::RejectReason::SUBSUMPTION) {
                ++stats_.filtered_subsumption;
                continue;
            }
            if (reason == CandidateRewriteFilter::RejectReason::CONGRUENCE) {
                ++stats_.filtered_congruence;
                continue;
            }
        }

        if (opts_.verify_rewrites_smt) {
            SamplePoint ce;
            LBool vres = verify_equiv_smt(cand, rep, sub.grammar.formal_params, &ce);
            if (vres == LBool::SAT) {
                // Spurious collision refuted by SMT: append counterexample to sampler and
                // re-insert `cand` so LazyTrie splits the equivalence class immediately!
                if (!ce.empty() && ce.size() == sub.grammar.formal_params.size()) {
                    sub.sampler->add_point(std::move(ce));
                    (void)sub.trie->add(cand, *sub.sampler);
                }
                continue;
            }
            if (vres != LBool::UNSAT) {
                // Unknown / timeout: do not emit unverified rewrites.
                continue;
            }
        }

        if (sub.filter) {
            sub.filter->add_accepted(cand, rep);
        }
        Term* eq = th_.mk_eq(cand, rep);
        return restore_original_symbols(eq, sub.param_to_orig_sym);
    }
    return nullptr;
}

Term* FindSynthSolver::step_rewrite_unsound(SubSession& sub) {
    if (!sub.enumerator || !sub.sampler) return nullptr;

    const size_t npts = sub.sampler->num_points();
    uint64_t step_budget = 0;

    while (!sub.enumerator->is_exhausted() && !is_timed_out()) {
        if (opts_.max_candidates > 0 && step_budget >= opts_.max_candidates) {
            return nullptr;
        }
        Term* t = sub.enumerator->next();
        if (!t) return nullptr;
        ++step_budget;
        ++stats_.candidates_enumerated;

        Term* rw = opts_.custom_rewriter ? opts_.custom_rewriter(t) : rewriter_.rewrite(t);
        if (!rw || rw == t) continue;

        bool mismatch_found = false;
        for (size_t p = 0; p < npts; ++p) {
            ConcreteValue vt = sub.sampler->evaluate(t, p);
            ConcreteValue vr = sub.sampler->evaluate(rw, p);
            // Critical partiality guard: never flag a mismatch when either side hits an
            // unspecified/partial evaluation point (div 0, mod 0, / 0, fp.min(+0,-0), etc.).
            if (!vt.is_valid() || !vr.is_valid()) {
                ++stats_.partial_skipped;
                continue;
            }
            if (vt != vr) {
                mismatch_found = true;
                break;
            }
        }
        if (!mismatch_found) continue;

        if (opts_.verify_rewrites_smt) {
            // Confirm genuine unsoundness via isolated SMT solver: (not (= t rw)) MUST be SAT!
            LBool vres = verify_equiv_smt(t, rw, sub.grammar.formal_params, nullptr);
            if (vres != LBool::SAT) {
                continue;
            }
        }

        Term* eq = th_.mk_eq(t, rw);
        return restore_original_symbols(eq, sub.param_to_orig_sym);
    }
    return nullptr;
}

Term* FindSynthSolver::step_query(SubSession& sub) {
    if (!sub.enumerator || !sub.sampler || !sub.trie) return nullptr;

    const size_t npts = sub.sampler->num_points();
    uint64_t step_budget = 0;

    while (!sub.enumerator->is_exhausted() && !is_timed_out()) {
        if (opts_.max_candidates > 0 && step_budget >= opts_.max_candidates) {
            return nullptr;
        }
        Term* q = sub.enumerator->next();
        if (!q) return nullptr;
        ++step_budget;
        ++stats_.candidates_enumerated;

        if (!q->sort()->real_sort()->is_bool_sort()) continue;
        // Skip trivial syntactic constants `true` / `false`.
        if (q == th_.true_term() || q == th_.false_term()) continue;

        // Deduplicate semantically equivalent candidate queries via LazyTrie.
        auto ir = sub.trie->add(q, *sub.sampler);
        if (ir.had_partial) {
            ++stats_.partial_skipped;
            continue;
        }
        if (!ir.is_new) continue;

        size_t true_cnt = 0;
        size_t false_cnt = 0;
        for (size_t p = 0; p < npts; ++p) {
            ConcreteValue v = sub.sampler->evaluate(q, p);
            if (!v.is_bool()) continue;
            if (v.as_bool()) ++true_cnt;
            else ++false_cnt;
        }
        if (true_cnt == 0 && false_cnt == 0) continue;

        // Contingent formulas (true on some points, false on others) are guaranteed non-trivial.
        // For all-true or all-false formulas, verify via SMT to keep genuine UNSAT/SAT queries
        // and discard tautologies (unless SMT confirms an interesting status).
        Term* restored_q = restore_original_symbols(q, sub.param_to_orig_sym);
        if (opts_.verify_rewrites_smt) {
            std::vector<TermVariable*> remaining_params;
            for (TermVariable* fp : sub.grammar.formal_params) {
                if (sub.param_to_orig_sym.count(fp) == 0) {
                    remaining_params.push_back(fp);
                }
            }
            LBool qr = verify_query_smt(restored_q, remaining_params, assertions_);
            if (qr == LBool::UNKNOWN) continue;
            // If formula is all-true across all sample points and assertions are empty,
            // verify it is not a tautology before emitting.
            if (false_cnt == 0 && assertions_.empty()) {
                LBool valid_check = verify_equiv_smt(q, th_.true_term(), sub.grammar.formal_params, nullptr);
                if (valid_check == LBool::UNSAT) continue; // Skip tautologies
            }
        } else {
            if (true_cnt == 0 || false_cnt == 0) continue;
        }

        return restored_q;
    }
    return nullptr;
}

} // namespace helix::sygus
