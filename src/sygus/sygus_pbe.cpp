#include "sygus/sygus_pbe.hpp"

#include "logic/exceptions.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "sygus/sygus_grammar_norm.hpp"
#include "sygus/sygus_solver.hpp"

#include <algorithm>
#include <unordered_map>
#include <unordered_set>

namespace helix::sygus {

namespace {

bool is_canonical_exact_value(const ConcreteValue& v) noexcept {
    switch (v.kind()) {
        case ConcreteValue::Kind::Bool:
        case ConcreteValue::Kind::Int64:
        case ConcreteValue::Kind::BigIntVal:
        case ConcreteValue::Kind::Real:
        case ConcreteValue::Kind::FastBv:
        case ConcreteValue::Kind::BigBv:
        case ConcreteValue::Kind::String:
            return true;
        case ConcreteValue::Kind::Invalid:
        case ConcreteValue::Kind::TermFallback:
            return false;
    }
    return false;
}

bool is_pure_ground_theory_term(
    const Term* root,
    const std::unordered_set<const FunctionSymbol*>& synth_fns) {
    if (!root) return false;
    if (!root->free_vars().empty()) return false;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_variable() || t->is_quantified() || t->is_lambda() || t->is_match()) {
            return false;
        }
        if (t->is_application()) {
            const auto* app = t->as_app();
            const FunctionSymbol* fn = app->function();
            if (synth_fns.count(fn)) return false;
            if (fn->is_uninterpreted() && !fn->is_constructor() && !fn->is_defined()) {
                return false;
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        } else if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        }
    }
    return true;
}

void flatten_conjuncts(Term* t, std::vector<Term*>& out) {
    if (!t) return;
    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (t->is_application() && t->as_app()->function()->name() == smtlib::AND) {
        for (Term* p : t->as_app()->parameters()) {
            flatten_conjuncts(p, out);
        }
        return;
    }
    out.push_back(t);
}

bool has_string_io(const SynthFunDecl& sf) {
    if (sf.ret_sort && sf.ret_sort->is_string_sort()) return true;
    for (TermVariable* p : sf.params) {
        if (p && p->sort() && p->sort()->is_string_sort()) return true;
    }
    return false;
}

bool grammar_has_str_concat(const SygusGrammar& g) {
    for (NtId nid = 0; nid < static_cast<NtId>(g.num_nonterminals()); ++nid) {
        const auto& nt = g.nt(nid);
        if (!nt.sort || !nt.sort->is_string_sort()) continue;
        for (const auto& r : nt.rules) {
            if (r.kind == GrammarRule::Kind::OP_APP &&
                r.effective_op_name() == smtlib::STR_CONCAT &&
                r.arg_nts.size() == 2 && r.arg_nts[0] == nid && r.arg_nts[1] == nid) {
                return true;
            }
        }
    }
    return false;
}

// Prunes string literal rules that never appear as a substring of any example input or output
// (when a String nonterminal has many constants, e.g. all 50 US state codes or A-Z).
SygusGrammar prune_irrelevant_string_constants(const SygusGrammar& g,
                                               const std::vector<IoExample>& examples,
                                               size_t& removed_count) {
    removed_count = 0;
    std::vector<strings::UString> corpus;
    for (const auto& ex : examples) {
        for (const auto& iv : ex.inputs) {
            if (iv.is_string()) corpus.push_back(iv.as_string());
        }
        if (ex.output.is_string()) corpus.push_back(ex.output.as_string());
    }
    if (corpus.empty()) return g;

    SygusGrammar pruned = g;
    for (NtId nid = 0; nid < static_cast<NtId>(pruned.num_nonterminals()); ++nid) {
        auto& nt = pruned.nt(nid);
        if (!nt.sort || !nt.sort->is_string_sort()) continue;

        size_t str_const_count = 0;
        for (const auto& r : nt.rules) {
            if (r.kind == GrammarRule::Kind::CONSTANT && r.payload &&
                r.payload->is_constant() && r.payload->as_const()->is_string()) {
                ++str_const_count;
            }
        }
        if (str_const_count < 10) continue;

        SygusGrammar trial = pruned;
        auto& trules = trial.nt(nid).rules;
        size_t local_removed = 0;
        std::vector<GrammarRule> kept;
        kept.reserve(trules.size());
        for (auto& r : trules) {
            if (r.kind == GrammarRule::Kind::CONSTANT && r.payload &&
                r.payload->is_constant() && r.payload->as_const()->is_string()) {
                strings::UString lit = strings::UString::from_smtlib(r.payload->as_const()->raw_string());
                if (!lit.empty()) {
                    bool appears = false;
                    for (const auto& s : corpus) {
                        if (s.contains(lit)) { appears = true; break; }
                    }
                    if (!appears) {
                        ++local_removed;
                        continue;
                    }
                }
            }
            kept.push_back(std::move(r));
        }
        if (local_removed > 0 && !kept.empty()) {
            trules = std::move(kept);
            if (trial.is_well_founded()) {
                pruned = std::move(trial);
                removed_count += local_removed;
            }
        }
    }
    return pruned;
}

std::vector<size_t> select_initial_active_indices(const std::vector<IoExample>& examples,
                                                  size_t target_k) {
    const size_t n = examples.size();
    if (n <= target_k) {
        std::vector<size_t> all(n);
        for (size_t i = 0; i < n; ++i) all[i] = i;
        return all;
    }

    std::vector<size_t> chosen;
    chosen.reserve(target_k);
    std::vector<uint8_t> used(n, 0);
    auto add_idx = [&](size_t idx) {
        if (idx < n && !used[idx] && chosen.size() < target_k) {
            used[idx] = 1;
            chosen.push_back(idx);
        }
    };

    // Prioritize examples with distinct total input-string lengths and output lengths first,
    // then fill remaining slots evenly across the dataset.
    std::unordered_set<uint64_t> seen_shapes;
    for (size_t i = 0; i < n && chosen.size() < target_k / 2 + 2; ++i) {
        uint64_t shape = 0;
        for (const auto& iv : examples[i].inputs) {
            shape = shape * 131 + (iv.is_string() ? iv.as_string().size() : 1u);
        }
        shape = shape * 131 + (examples[i].output.is_string() ? examples[i].output.as_string().size() : 1u);
        if (seen_shapes.insert(shape).second) {
            add_idx(i);
        }
    }
    for (size_t s = 0; s < target_k && chosen.size() < target_k; ++s) {
        add_idx((s * n) / target_k);
    }
    for (size_t i = 0; i < n && chosen.size() < target_k; ++i) {
        add_idx(i);
    }
    return chosen;
}

} // namespace

// =========================================================================
// ExampleInfer
// =========================================================================

ExampleInferResult ExampleInfer::analyze(Theory& th, const SynthConjecture& conj) {
    ExampleInferResult res;
    const size_t n_funs = conj.synth_funs.size();
    res.per_fun_examples.resize(n_funs);

    if (n_funs == 0) {
        return res;
    }

    std::unordered_map<const FunctionSymbol*, size_t> fn_to_idx;
    std::unordered_set<const FunctionSymbol*> synth_fn_set;
    for (size_t i = 0; i < n_funs; ++i) {
        fn_to_idx[conj.synth_funs[i].fn] = i;
        synth_fn_set.insert(conj.synth_funs[i].fn);
    }

    // Per-function input -> (output, is_exact_canonical) map for dedup & contradiction detection.
    struct RecordedOut {
        ConcreteValue val;
        bool exact = false;
    };
    std::vector<std::unordered_map<SamplePoint, RecordedOut, EvalSignatureHash>> seen_io(n_funs);

    SygusEvaluator evaluator(th);

    std::vector<Term*> conjuncts;
    for (Term* c : conj.constraints) {
        flatten_conjuncts(c, conjuncts);
    }

    bool all_pure = conj.assumes.empty();
    size_t io_count = 0;

    auto try_extract_call = [&](Term* cand_call, Term* rhs_val) -> bool {
        while (cand_call && cand_call->is_annotated()) cand_call = cand_call->as_annot()->subterm();
        while (rhs_val && rhs_val->is_annotated()) rhs_val = rhs_val->as_annot()->subterm();
        if (!cand_call || !rhs_val || !cand_call->is_application()) return false;

        auto* app = cand_call->as_app();
        auto fit = fn_to_idx.find(app->function());
        if (fit == fn_to_idx.end()) return false;
        const size_t fi = fit->second;
        if (app->num_params() != conj.synth_funs[fi].params.size()) return false;

        // Every argument and the output must be pure ground theory expressions.
        if (!is_pure_ground_theory_term(rhs_val, synth_fn_set)) return false;
        SamplePoint inputs;
        inputs.reserve(app->num_params());
        bool all_inputs_exact = true;
        for (Term* arg : app->parameters()) {
            if (!is_pure_ground_theory_term(arg, synth_fn_set)) return false;
            ConcreteValue iv = evaluator.eval_ground(arg);
            if (!iv.is_valid()) return false;
            if (!is_canonical_exact_value(iv)) all_inputs_exact = false;
            inputs.push_back(std::move(iv));
        }

        ConcreteValue out_val = evaluator.eval_ground(rhs_val);
        if (!out_val.is_valid()) return false;
        const bool exact_io = all_inputs_exact && is_canonical_exact_value(out_val);

        auto& tbl = seen_io[fi];
        auto it = tbl.find(inputs);
        if (it != tbl.end()) {
            if (it->second.val != out_val) {
                // Only flag definitive contradiction when assumptions are empty AND both inputs
                // and outputs have exact canonical non-fallback representations!
                if (conj.assumes.empty() && exact_io && it->second.exact) {
                    res.has_contradiction = true;
                    res.contradiction_reason =
                        "Contradictory I/O examples for " + conj.synth_funs[fi].name +
                        ": expected both " + it->second.val.to_string() +
                        " and " + out_val.to_string();
                } else {
                    all_pure = false;
                }
            }
            ++io_count;
            return true;
        }

        tbl.emplace(inputs, RecordedOut{out_val, exact_io});
        res.per_fun_examples[fi].push_back(IoExample{std::move(inputs), std::move(out_val)});
        ++io_count;
        return true;
    };

    for (Term* c : conjuncts) {
        if (!c) continue;
        while (c->is_annotated()) c = c->as_annot()->subterm();

        if (c == th.true_term()) continue;
        if (c == th.false_term()) {
            if (conj.assumes.empty()) {
                res.has_contradiction = true;
                res.contradiction_reason = "Literal false constraint";
            }
            all_pure = false;
            continue;
        }

        bool matched = false;
        if (c->is_application()) {
            auto* app = c->as_app();
            std::string_view nm = app->function()->name();

            if (nm == smtlib::EQUALS && app->num_params() == 2) {
                matched = try_extract_call(app->param(0), app->param(1)) ||
                          try_extract_call(app->param(1), app->param(0));
            } else if (nm == smtlib::NOT && app->num_params() == 1) {
                matched = try_extract_call(app->param(0), th.false_term());
            } else if (fn_to_idx.count(app->function())) {
                matched = try_extract_call(c, th.true_term());
            }
        }
        if (!matched) {
            all_pure = false;
        }
    }

    res.is_pure_pbe = all_pure && (io_count > 0) && !res.has_contradiction;
    return res;
}

// =========================================================================
// SygusPbeSolver
// =========================================================================

SygusPbeSolver::SygusPbeSolver(Theory& th,
                               const SynthConjecture& conj,
                               UnifOptions opts,
                               const TimeoutHandler* timeout)
    : th_(th), conj_(conj), opts_(std::move(opts)), timeout_(timeout) {}

std::optional<SynthResult> SygusPbeSolver::solve() {
    infer_ = ExampleInfer::analyze(th_, conj_);

    // Immediate contradiction detected statically on pure ground I/O examples (with empty assumes).
    if (infer_.has_contradiction && conj_.assumes.empty()) {
        return SynthResult{SynthStatus::NO_SOLUTION, {}};
    }

    if (!infer_.is_pure_pbe) {
        return std::nullopt;
    }

    const size_t n_funs = conj_.synth_funs.size();
    SygusRewriter rw(th_, opts_.rewrite_level);
    RewriteFn rw_fn;
    if (opts_.rewrite_level != RewriteLevel::NONE) {
        rw_fn = [&rw](Term* t) { return rw.rewrite(t); };
    }

    std::vector<Term*> bodies;
    bodies.reserve(n_funs);

    SygusEvaluator eval_check(th_);

    auto run_unif_once = [&](const SynthFunDecl& sf_run,
                             const std::vector<IoExample>& exs,
                             const UnifOptions& run_opts) -> Term* {
        SygusUnifIo unif_io(th_, sf_run, exs, run_opts, timeout_);
        Term* res = unif_io.synthesize();

        const UnifStats& st = unif_io.stats();
        stats_.leaves_enumerated += st.leaves_enumerated;
        stats_.leaves_kept += st.leaves_kept;
        stats_.leaves_subsumed += st.leaves_subsumed;
        stats_.leaves_pruned_substr += st.leaves_pruned_substr;
        stats_.conds_enumerated += st.conds_enumerated;
        stats_.conds_kept += st.conds_kept;
        stats_.tree_attempts += st.tree_attempts;
        stats_.concat_attempts += st.concat_attempts;
        stats_.bv_attempts += st.bv_attempts;
        return res;
    };

    auto solve_with_active_examples = [&](const SynthFunDecl& sf_run,
                                          const std::vector<IoExample>& all_exs,
                                          const UnifOptions& run_opts) -> Term* {
        if (all_exs.size() <= 16 || !has_string_io(sf_run)) {
            return run_unif_once(sf_run, all_exs, run_opts);
        }

        std::vector<size_t> active_idx = select_initial_active_indices(all_exs, 8);
        std::vector<uint8_t> in_active(all_exs.size(), 0);
        for (size_t idx : active_idx) in_active[idx] = 1;

        for (uint32_t iter = 0; iter < 5; ++iter) {
            if (timeout_ && timeout_->is_termination_requested()) return nullptr;
            std::vector<IoExample> active_exs;
            active_exs.reserve(active_idx.size());
            for (size_t idx : active_idx) active_exs.push_back(all_exs[idx]);

            Term* cand = run_unif_once(sf_run, active_exs, run_opts);
            if (!cand) return nullptr;

            // Validate candidate against every example arena-free.
            std::vector<size_t> failing;
            for (size_t i = 0; i < all_exs.size(); ++i) {
                ConcreteValue v = eval_check.eval_point(cand, all_exs[i].inputs, sf_run.params);
                if (v != all_exs[i].output) {
                    failing.push_back(i);
                }
            }
            if (failing.empty()) {
                return cand;
            }
            if (active_idx.size() == all_exs.size()) {
                return nullptr;
            }

            // Add up to 4 failing counterexamples (or all remaining if already past half).
            if (iter == 3 || active_idx.size() + failing.size() >= all_exs.size() / 2) {
                for (size_t i = 0; i < all_exs.size(); ++i) {
                    if (!in_active[i]) {
                        in_active[i] = 1;
                        active_idx.push_back(i);
                    }
                }
            } else {
                size_t added = 0;
                for (size_t fi_bad : failing) {
                    if (!in_active[fi_bad]) {
                        in_active[fi_bad] = 1;
                        active_idx.push_back(fi_bad);
                        if (++added >= 4) break;
                    }
                }
                if (added == 0) return nullptr;
            }
        }
        return nullptr;
    };

    for (size_t fi = 0; fi < n_funs; ++fi) {
        if (timeout_ && timeout_->is_termination_requested()) {
            return std::nullopt;
        }

        SynthFunDecl sf_copy = conj_.synth_funs[fi];
        SygusGrammarNorm::normalize(th_, sf_copy.grammar, rw_fn, opts_.minimize_grammar);
        if (!sf_copy.grammar.is_well_founded()) {
            return SynthResult{SynthStatus::NO_SOLUTION, {}};
        }

        Term* body = nullptr;
        const auto& exs = infer_.per_fun_examples[fi];
        if (exs.empty()) {
            // Unconstrained synth-fun: pick the smallest concrete term from its grammar.
            EnumOptions eopts;
            eopts.enum_any_const_holes = false;
            SygusEnumerator en(th_, sf_copy.grammar, std::move(eopts));
            body = en.next();
        } else {
            // For String-involving grammars, run a fast reduced pass first (stripping inner
            // recursive str.++ and irrelevant string constants) before falling back to the
            // full grammar so inner str.++ (e.g. inside str.replace) remains complete.
            if (has_string_io(sf_copy)) {
                size_t removed_consts = 0;
                SygusGrammar fast_g =
                    prune_irrelevant_string_constants(sf_copy.grammar, exs, removed_consts);
                if (removed_consts >= 4 || grammar_has_str_concat(sf_copy.grammar)) {
                    SynthFunDecl fast_sf = sf_copy;
                    fast_sf.grammar = std::move(fast_g);
                    UnifOptions fast_opts = opts_;
                    fast_opts.strip_inner_concat = true;
                    fast_opts.time_budget_ms =
                        (opts_.time_budget_ms > 0)
                            ? std::min<int64_t>(opts_.time_budget_ms / 2, 1500)
                            : 1500;
                    fast_opts.max_leaves = std::min<uint64_t>(opts_.max_leaves, 49152);
                    body = solve_with_active_examples(fast_sf, exs, fast_opts);
                }
            }
            if (!body) {
                body = solve_with_active_examples(sf_copy, exs, opts_);
            }
        }

        if (!body) {
            return std::nullopt; // Fall back cleanly to CegisEngine
        }
        if (sf_copy.has_user_grammar &&
            !SygusSolver::term_matches_grammar(th_, sf_copy.grammar, body)) {
            return std::nullopt;
        }
        bodies.push_back(body);
    }

    // Verify full synthesized tuple with SynthVerifier (and independent strict verifier if enabled).
    SynthVerifier verifier(th_, conj_, timeout_, opts_.sat_solver);
    VerifyResult vr = verifier.verify(bodies, opts_.verify_timeout_ms);
    stats_.verify_calls += verifier.verify_calls();
    if (vr.status != LBool::UNSAT) {
        return std::nullopt; // Unexpected mismatch -> fall back cleanly to CegisEngine
    }

    if (opts_.check_synth_sol) {
        std::string err;
        if (!SynthVerifier::verify_solution_strict(
                th_, conj_, bodies, err, timeout_, opts_.sat_solver)) {
            throw SMTLIBException("check-synth-sol verification failed (SygusPbe): " + err);
        }
    }

    SynthResult res;
    res.status = SynthStatus::SOLUTION;
    res.solutions.reserve(n_funs);
    for (size_t fi = 0; fi < n_funs; ++fi) {
        const auto& sf = conj_.synth_funs[fi];
        res.solutions.push_back(SynthFunSolution{sf.name, sf.params, sf.ret_sort, bodies[fi]});
    }
    return res;
}

} // namespace helix::sygus
