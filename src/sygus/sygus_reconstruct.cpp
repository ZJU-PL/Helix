#include "sygus/sygus_reconstruct.hpp"

#include "convert/smt_affine_term.hpp"
#include "logic/exceptions.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_translator.hpp"
#include "logic/term_utils.hpp"
#include "smtlib2/helix_solver.hpp"
#include "sygus/sygus_grammar_norm.hpp"
#include "sygus/sygus_sampler.hpp"
#include "sygus/sygus_solver.hpp"

#include <algorithm>
#include <deque>
#include <memory>
#include <unordered_map>
#include <unordered_set>
#include <utility>

namespace helix::sygus {

namespace {

bool is_concrete_const_term_rc(const Term* t) {
    if (!t) return false;
    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (t->is_constant()) return true;
    if (t->is_application()) {
        const auto* app = t->as_app();
        FunctionSymbol* fn = app->function();
        std::string_view nm = fn->name();
        if (fn->is_intern() && app->num_params() == 0 &&
            (nm == smtlib::TRUE_SYM || nm == smtlib::FALSE_SYM || Theory::is_rm_const(t))) {
            return true;
        }
        if (fn->is_intern() && nm == smtlib::MINUS && app->num_params() == 1 &&
            app->param(0)->is_constant()) {
            return true;
        }
        if (fn->is_intern() && nm == smtlib::DIVIDE && app->num_params() == 2 &&
            is_concrete_const_term_rc(app->param(0)) &&
            is_concrete_const_term_rc(app->param(1))) {
            return true;
        }
    }
    return false;
}

bool is_commutative_op_rc(std::string_view op) noexcept {
    return op == smtlib::PLUS || op == smtlib::MUL || op == smtlib::EQUALS ||
           op == smtlib::AND || op == smtlib::OR || op == smtlib::XOR ||
           op == smtlib::BVADD || op == smtlib::BVMUL || op == smtlib::BVAND ||
           op == smtlib::BVOR || op == smtlib::BVXOR;
}

bool same_app_head(const ApplicationTerm* a, const ApplicationTerm* b) {
    if (a->function()->name() != b->function()->name()) return false;
    if (a->num_params() != b->num_params()) return false;
    const auto& ia = a->function()->indices();
    const auto& ib = b->function()->indices();
    if (ia.size() != ib.size()) return false;
    for (size_t i = 0; i < ia.size(); ++i) {
        if (ia[i] != ib[i]) return false;
    }
    return true;
}

// Structural pattern unification of `pattern` (containing linear shape holes in `hole_set`)
// against `target`. Handles commutative binary operators in both orders.
bool match_shape_pattern(
    const Term* pattern,
    Term* target,
    const std::unordered_set<const TermVariable*>& hole_set,
    std::unordered_map<const TermVariable*, Term*>& bindings) {
    if (!pattern || !target) return false;
    while (pattern->is_annotated()) pattern = pattern->as_annot()->subterm();
    while (target->is_annotated()) target = target->as_annot()->subterm();

    if (pattern->is_variable()) {
        const TermVariable* v = pattern->as_var();
        if (hole_set.count(v) > 0) {
            if (v->sort()->real_sort() != target->sort()->real_sort()) return false;
            auto it = bindings.find(v);
            if (it == bindings.end()) {
                bindings.emplace(v, target);
                return true;
            }
            return it->second == target;
        }
        return pattern == target;
    }

    if (pattern == target) return true;
    if (pattern->kind() != target->kind()) return false;

    if (pattern->is_application()) {
        const auto* pa = pattern->as_app();
        auto* ta = target->as_app();
        if (!same_app_head(pa, ta)) return false;

        // Try direct argument order first.
        {
            auto saved = bindings;
            bool ok = true;
            for (size_t i = 0; i < pa->num_params(); ++i) {
                if (!match_shape_pattern(pa->param(i), ta->param(i), hole_set, bindings)) {
                    ok = false;
                    break;
                }
            }
            if (ok) return true;
            bindings = std::move(saved);
        }

        // For binary commutative operators, also try swapped order.
        if (pa->num_params() == 2 && is_commutative_op_rc(pa->function()->name())) {
            auto saved = bindings;
            if (match_shape_pattern(pa->param(0), ta->param(1), hole_set, bindings) &&
                match_shape_pattern(pa->param(1), ta->param(0), hole_set, bindings)) {
                return true;
            }
            bindings = std::move(saved);
        }
        return false;
    }

    return false;
}

Term* mk_bin_op(Theory& th, std::string_view op, Term* a, Term* b) {
    Term* args[2] = {a, b};
    return th.term(op, args);
}

struct ObKey {
    NtId nt;
    Term* rw_expr;
    bool operator==(const ObKey& o) const noexcept { return nt == o.nt && rw_expr == o.rw_expr; }
};

struct ObKeyHash {
    size_t operator()(const ObKey& k) const noexcept {
        size_t h1 = std::hash<uint32_t>{}(k.nt);
        size_t h2 = TermPtrHash{}(k.rw_expr);
        return h1 ^ (h2 + 0x9e3779b97f4a7c15ULL + (h1 << 6) + (h1 >> 2));
    }
};

struct ShapeEntry {
    Term* raw_shape = nullptr;
    Term* rw_shape = nullptr;
    std::vector<TermVariable*> holes;
    std::vector<NtId> hole_nts;
    std::unordered_set<const TermVariable*> hole_set;
};

struct CandidateApp {
    Term* raw_shape = nullptr;
    std::vector<TermVariable*> holes;
    std::vector<uint32_t> child_obs;
};

struct RConsObligation {
    uint32_t id = 0;
    NtId target_nt = kInvalidNt;
    Term* target_expr = nullptr;
    Term* rewritten_target = nullptr;
    Term* solution = nullptr;
    bool algebraic_expanded = false;
    size_t applied_shapes = 0;
    EvalSignature sample_sig;
    bool has_sample_sig = false;

    std::vector<CandidateApp> candidates;
    std::vector<std::pair<uint32_t, size_t>> parents; // (parent_ob_id, candidate_idx)
};

} // namespace

// =========================================================================
// SygusReconstruct
// =========================================================================

SygusReconstruct::SygusReconstruct(Theory& th, ReconstructOptions opts)
    : th_(th),
      opts_(std::move(opts)),
      rewriter_(th, opts_.rewrite_level),
      evaluator_(th, /*default_on_unspecified_fp=*/false) {}

bool SygusReconstruct::is_timed_out() const noexcept {
    return opts_.timeout && opts_.timeout->is_termination_requested();
}

bool SygusReconstruct::check_terms_equivalent(Term* a,
                                              Term* b,
                                              std::span<TermVariable* const> formal_params) {
    if (!a || !b) return false;
    if (a == b) return true;
    if (stats_.smt_equiv_checks >= opts_.max_smt_equiv_checks && opts_.max_smt_equiv_checks > 0) {
        return false;
    }
    ++stats_.smt_equiv_checks;

    try {
        NullLogger log;
        OptionMap wopts(log, false);
        wopts.set(smtlib::PRINT_SUCCESS, false);
        wopts.set(smtlib::PRODUCE_MODELS, false);
        wopts.set(smtlib::STRICT_LOGIC_CHECK, false);
        if (!opts_.sat_solver.empty() && opts_.sat_solver != "auto") {
            wopts.set(":sat-solver", opts_.sat_solver);
        }

        HelixSolver worker(wopts);
        int64_t to_ms = opts_.verify_timeout_ms;
        if (opts_.timeout && opts_.timeout->has_timeout()) {
            int64_t rem = opts_.timeout->remaining_ms();
            to_ms = (to_ms > 0) ? std::min(to_ms, rem) : rem;
        }
        if (to_ms > 0) worker.set_option(smtlib::TIMEOUT, to_ms);
        auto has_q = [](const Term* root) {
            std::unordered_set<const Term*> vis;
            std::vector<const Term*> st{root};
            while (!st.empty()) {
                const Term* t = st.back();
                st.pop_back();
                if (!t || !vis.insert(t).second) continue;
                if (t->is_quantified()) return true;
                if (t->is_application()) {
                    for (Term* p : t->as_app()->parameters()) st.push_back(p);
                } else if (t->is_annotated()) {
                    st.push_back(t->as_annot()->subterm());
                } else if (t->is_let()) {
                    for (Term* v : t->as_let()->values()) st.push_back(v);
                    st.push_back(t->as_let()->subterm());
                }
            }
            return false;
        };
        worker.set_logic((has_q(a) || has_q(b)) ? "ALL" : "QF_ALL");

        TermTranslator tr(th_, worker.theory());
        tr.clone_declarations();
        for (size_t i = 0; i < formal_params.size(); ++i) {
            Sort* ws = tr.translate_sort(formal_params[i]->sort());
            FunctionSymbol* sk = worker.theory().declare_fun(
                "__rc_x_" + std::to_string(i), {}, ws);
            tr.bind_var(formal_params[i], worker.theory().term(sk));
        }

        Term* wa = tr.translate_term(a);
        Term* wb = tr.translate_term(b);
        worker.assert_term(worker.theory().mk_not(worker.theory().mk_eq(wa, wb)));
        return worker.check_sat() == LBool::UNSAT;
    } catch (...) {
        return false;
    }
}

std::optional<Term*> SygusReconstruct::reconstruct(const SygusGrammar& target_grammar,
                                                   Term* target_sol,
                                                   SynthVerifier* opt_verifier) {
    stats_ = ReconstructStats{};
    rewriter_.set_level(opts_.rewrite_level);
    rewriter_.clear_cache();

    if (!target_sol || target_grammar.empty()) return std::nullopt;
    if (is_timed_out()) return std::nullopt;

    // Fast path 0: target_sol (or its rewritten form) ALREADY conforms strictly to target_grammar!
    if (SygusSolver::term_matches_grammar(th_, target_grammar, target_sol)) {
        stats_.direct_hit = true;
        stats_.succeeded = true;
        return target_sol;
    }
    Term* rw_target_sol = (opts_.rewrite_level != RewriteLevel::NONE)
                              ? rewriter_.rewrite(target_sol)
                              : target_sol;
    if (rw_target_sol && rw_target_sol != target_sol &&
        SygusSolver::term_matches_grammar(th_, target_grammar, rw_target_sol)) {
        stats_.direct_hit = true;
        stats_.succeeded = true;
        return rw_target_sol;
    }

    // Normalize a working copy of target_grammar without altering rule payloads.
    SygusGrammar work_grammar = target_grammar;
    RewriteFn norm_rw;
    if (opts_.rewrite_level != RewriteLevel::NONE) {
        norm_rw = [this](Term* t) { return rewriter_.rewrite(t); };
    }
    SygusGrammarNorm::normalize(th_, work_grammar, norm_rw, opts_.minimize_grammar);
    if (!work_grammar.is_well_founded()) return std::nullopt;

    const size_t num_nts = work_grammar.num_nonterminals();
    const auto& formal_params = work_grammar.formal_params;

    // Generate deterministic concrete sample points for fast equivalence pre-filtering.
    SamplerOptions smpopts;
    smpopts.seed = 202501ULL;
    smpopts.num_points = 12;
    SygusSampler sampler(th_, smpopts);
    if (!formal_params.empty()) {
        sampler.initialize(formal_params, 12);
    }
    const SampleTable& samples = sampler.samples();

    auto compute_sig = [&](Term* t, EvalSignature& out) -> bool {
        out.clear();
        if (samples.empty() || !t) return false;
        out.reserve(samples.size());
        for (size_t i = 0; i < samples.size(); ++i) {
            ConcreteValue v = evaluator_.eval_point(t, samples, i);
            if (!v.is_valid()) {
                out.clear();
                return false;
            }
            out.push_back(std::move(v));
        }
        return true;
    };

    auto rw_term = [&](Term* t) -> Term* {
        if (!t) return nullptr;
        if (opts_.rewrite_level == RewriteLevel::NONE) return t;
        Term* r = rewriter_.rewrite(t);
        return r ? r : t;
    };

    // Per-NT enumerators (lazy initialization per active NT) + caches.
    struct NtState {
        std::unique_ptr<SygusEnumerator> shape_enum;
        std::unique_ptr<SygusEnumerator> conc_enum;
        std::vector<std::unordered_set<Term*, TermPtrHash, TermPtrEq>> conc_rw_seen;
        std::vector<ShapeEntry> shapes;
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> rw_to_raw;
        std::unordered_map<EvalSignature, std::vector<Term*>, EvalSignatureHash> sig_to_raws;
        uint32_t shapes_count = 0;
        uint32_t conc_count = 0;
        bool initialized = false;
    };
    std::vector<NtState> nt_states(num_nts);

    auto ensure_nt_init = [&](NtId nt) {
        if (nt >= num_nts || nt_states[nt].initialized) return;
        nt_states[nt].initialized = true;

        SygusGrammar g_nt = work_grammar;
        g_nt.start_nt = nt;

        // Shape enumerator: raw grammar syntax (no rewriter!), linear fresh shape holes.
        EnumOptions sopts;
        sopts.enum_shapes = true;
        sopts.enable_symmetry_breaking = false;
        sopts.max_size = opts_.max_shape_size;
        sopts.shape_hole_prefix = "__rcz";
        nt_states[nt].shape_enum = std::make_unique<SygusEnumerator>(th_, g_nt, std::move(sopts));

        // Concrete term enumerator: raw grammar syntax preserved, rewrite-equiv dedup via filter.
        EnumOptions copts;
        copts.enum_shapes = false;
        copts.enum_any_const_holes = false;
        copts.any_const_per_size_budget = 6;
        copts.enable_symmetry_breaking = true;
        copts.max_size = opts_.max_concrete_size;
        if (opts_.rewrite_level != RewriteLevel::NONE) {
            nt_states[nt].conc_rw_seen.assign(num_nts, {});
            auto* seen_ptr = &nt_states[nt].conc_rw_seen;
            copts.filter = [this, seen_ptr](NtId sub_nt, Term* cand) -> bool {
                if (sub_nt >= seen_ptr->size()) return true;
                Term* rw = rewriter_.rewrite(cand);
                Term* key = rw ? rw : cand;
                return (*seen_ptr)[sub_nt].insert(key).second;
            };
        }
        nt_states[nt].conc_enum = std::make_unique<SygusEnumerator>(th_, g_nt, std::move(copts));
    };

    // Obligation DAG storage.
    std::vector<RConsObligation> obs;
    std::unordered_map<ObKey, uint32_t, ObKeyHash> ob_index;
    std::deque<uint32_t> solved_queue;

    auto try_match_leaf_or_cache = [&](NtId nt, Term* expr, Term* rw_expr) -> Term* {
        if (nt >= num_nts) return nullptr;
        const auto& rules = work_grammar.nt(nt).rules;
        Sort* nt_sort = work_grammar.nt(nt).sort->real_sort();

        for (const auto& rule : rules) {
            if (rule.kind == GrammarRule::Kind::VAR || rule.kind == GrammarRule::Kind::CONSTANT) {
                if (rule.payload == expr || rw_term(rule.payload) == rw_expr) {
                    return rule.payload;
                }
            } else if (rule.kind == GrammarRule::Kind::ANY_CONSTANT) {
                if (expr->sort()->real_sort() == nt_sort && is_concrete_const_term_rc(expr)) {
                    return expr;
                }
                if (rw_expr && rw_expr->sort()->real_sort() == nt_sort &&
                    is_concrete_const_term_rc(rw_expr)) {
                    return rw_expr;
                }
            } else if (rule.kind == GrammarRule::Kind::TEMPLATE_TERM && rule.arg_nts.empty() &&
                       rule.payload) {
                if (rule.payload == expr || rw_term(rule.payload) == rw_expr) {
                    return rule.payload;
                }
            }
        }

        const auto& rw_map = nt_states[nt].rw_to_raw;
        if (auto it = rw_map.find(rw_expr); it != rw_map.end()) return it->second;
        if (expr != rw_expr) {
            if (auto it = rw_map.find(expr); it != rw_map.end()) return it->second;
        }
        return nullptr;
    };

    auto mark_solved = [&](uint32_t ob_id, Term* sol) {
        if (obs[ob_id].solution != nullptr || !sol) return;
        obs[ob_id].solution = sol;
        ++stats_.obligations_solved;
        solved_queue.push_back(ob_id);
    };

    auto propagate_solved = [&]() {
        while (!solved_queue.empty()) {
            uint32_t sid = solved_queue.front();
            solved_queue.pop_front();
            for (const auto& [parent_id, cand_idx] : obs[sid].parents) {
                if (obs[parent_id].solution != nullptr) continue;
                const CandidateApp& cand = obs[parent_id].candidates[cand_idx];
                bool all_ready = true;
                for (uint32_t cid : cand.child_obs) {
                    if (obs[cid].solution == nullptr) {
                        all_ready = false;
                        break;
                    }
                }
                if (!all_ready) continue;
                std::unordered_map<TermVariable*, Term*> subst;
                subst.reserve(cand.holes.size() * 2 + 1);
                for (size_t i = 0; i < cand.holes.size(); ++i) {
                    subst[cand.holes[i]] = obs[cand.child_obs[i]].solution;
                }
                Term* built = substitute_term(th_, cand.raw_shape, subst);
                mark_solved(parent_id, built);
            }
        }
    };

    auto get_or_create_ob = [&](NtId nt, Term* expr) -> uint32_t {
        if (nt >= num_nts || !expr) return UINT32_MAX;
        if (expr->sort()->real_sort() != work_grammar.nt(nt).sort->real_sort()) {
            return UINT32_MAX;
        }
        Term* rw_expr = rw_term(expr);
        ObKey key{nt, rw_expr};
        if (auto it = ob_index.find(key); it != ob_index.end()) {
            return it->second;
        }
        if (obs.size() >= opts_.max_obligations) return UINT32_MAX;

        uint32_t id = static_cast<uint32_t>(obs.size());
        RConsObligation ob;
        ob.id = id;
        ob.target_nt = nt;
        ob.target_expr = expr;
        ob.rewritten_target = rw_expr;
        ob.has_sample_sig = compute_sig(expr, ob.sample_sig);
        obs.push_back(std::move(ob));
        ob_index.emplace(key, id);
        ++stats_.obligations_created;

        if (Term* hit = try_match_leaf_or_cache(nt, expr, rw_expr)) {
            mark_solved(id, hit);
        }
        return id;
    };

    // Helper: attach a direct rule-based CandidateApp `(raw_shape, holes, sub_targets)` to `ob_id`.
    auto attach_decomposition = [&](uint32_t ob_id,
                                    Term* raw_shape,
                                    const std::vector<TermVariable*>& holes,
                                    const std::vector<NtId>& hole_nts,
                                    const std::vector<Term*>& sub_targets) {
        if (obs[ob_id].solution != nullptr) return;
        if (holes.size() != hole_nts.size() || holes.size() != sub_targets.size()) return;
        if (holes.empty()) return;

        // Avoid trivial self-loops where a child obligation equals the parent itself.
        for (size_t i = 0; i < holes.size(); ++i) {
            if (hole_nts[i] == obs[ob_id].target_nt &&
                rw_term(sub_targets[i]) == obs[ob_id].rewritten_target) {
                return;
            }
        }

        std::vector<uint32_t> child_ids;
        child_ids.reserve(holes.size());
        for (size_t i = 0; i < holes.size(); ++i) {
            uint32_t cid = get_or_create_ob(hole_nts[i], sub_targets[i]);
            if (cid == UINT32_MAX || cid == ob_id) return;
            child_ids.push_back(cid);
        }

        size_t cand_idx = obs[ob_id].candidates.size();
        obs[ob_id].candidates.push_back(CandidateApp{raw_shape, holes, child_ids});
        bool all_ready = true;
        for (uint32_t cid : child_ids) {
            obs[cid].parents.emplace_back(ob_id, cand_idx);
            if (obs[cid].solution == nullptr) all_ready = false;
        }
        if (all_ready) {
            std::unordered_map<TermVariable*, Term*> subst;
            for (size_t i = 0; i < holes.size(); ++i) subst[holes[i]] = obs[child_ids[i]].solution;
            mark_solved(ob_id, substitute_term(th_, raw_shape, subst));
            propagate_solved();
        }
    };

    // Helper: build a 1-step raw rule shape `(op hole_0 ... hole_{m-1})` for `rule`.
    auto make_rule_shape = [&](const GrammarRule& rule,
                               std::vector<TermVariable*>& out_holes) -> Term* {
        out_holes.clear();
        if (rule.arg_nts.empty()) return nullptr;
        std::vector<Term*> hole_terms;
        hole_terms.reserve(rule.arg_nts.size());
        for (size_t i = 0; i < rule.arg_nts.size(); ++i) {
            TermVariable* hv = th_.create_fresh_term_variable(
                "__rca_" + std::to_string(i), work_grammar.nt(rule.arg_nts[i]).sort);
            out_holes.push_back(hv);
            hole_terms.push_back(hv);
        }
        return SygusGrammar::instantiate_rule(th_, rule, hole_terms);
    };

    // Algebraic & structural decompositions tailored for common grammar restrictions:
    //   - swapped ITE: `ite(c, t, e) <-> ite((not c), e, t)`
    //   - flipped inequalities: `(<= a b) <-> (>= b a)`, `(< a b) <-> (> b a)`, BV comparisons
    //   - negated comparisons: `(not (<= a b)) <-> (> a b)`, `(not (< a b)) <-> (>= a b)`
    //   - Int strict->non-strict: `(< a b) <-> (<= (+ a 1) b)`, `(> a b) <-> (>= a (+ b 1))`
    //   - distinct <-> `(not (= a b))`
    //   - n-ary associative folds `(+ a b c)` / `(and a b c)` / `(or a b c)`
    //   - affine splits: `(- x)` -> `(- 0 x)`, `(* k x)` -> `(+ ...)`, `sum + c` -> `(+ ...)` / `(- ...)`
    auto expand_algebraic = [&](uint32_t ob_id) {
        if (obs[ob_id].algebraic_expanded || obs[ob_id].solution != nullptr) return;
        obs[ob_id].algebraic_expanded = true;

        NtId nt = obs[ob_id].target_nt;
        Term* target = obs[ob_id].target_expr;
        Term* rw_target = obs[ob_id].rewritten_target;
        Sort* nt_sort = work_grammar.nt(nt).sort->real_sort();
        const auto& rules = work_grammar.nt(nt).rules;

        auto try_op_targets = [&](std::string_view op_name, const std::vector<Term*>& args) {
            for (const auto& rule : rules) {
                if (rule.kind != GrammarRule::Kind::OP_APP) continue;
                if (rule.effective_op_name() != op_name) continue;
                if (rule.arg_nts.size() != args.size()) continue;
                std::vector<TermVariable*> holes;
                Term* shape = make_rule_shape(rule, holes);
                if (!shape) continue;
                attach_decomposition(ob_id, shape, holes, rule.arg_nts, args);
                if (obs[ob_id].solution != nullptr) return;
            }
        };

        auto expand_one_form = [&](Term* expr) {
            if (!expr || !expr->is_application() || obs[ob_id].solution != nullptr) return;
            auto* app = expr->as_app();
            std::string_view op = app->function()->name();
            auto ps = app->parameters();

            // Direct 1-step decomposition for exact operator match (handles n-ary fold too).
            if (ps.size() >= 1) {
                std::vector<Term*> args(ps.begin(), ps.end());
                try_op_targets(op, args);
                if (obs[ob_id].solution != nullptr) return;

                // Fold n-ary associative op (`n >= 3`) into binary `op(p0, op(p1..))`.
                if (ps.size() >= 3 &&
                    (op == smtlib::PLUS || op == smtlib::MUL || op == smtlib::AND ||
                     op == smtlib::OR)) {
                    std::vector<Term*> tail(ps.begin() + 1, ps.end());
                    Term* rest = (tail.size() == 1) ? tail[0] : th_.term(app->function(), tail);
                    try_op_targets(op, {ps[0], rest});
                    if (obs[ob_id].solution != nullptr) return;
                }
            }

            // ITE negation swap: `ite(c, t, e)` <-> `ite((not c), e, t)`.
            if (op == smtlib::ITE && ps.size() == 3) {
                Term* neg_c = rw_term(th_.mk_not(ps[0]));
                try_op_targets(smtlib::ITE, {neg_c, ps[2], ps[1]});
                if (obs[ob_id].solution != nullptr) return;
            }

            // Comparison flips and Int strict/non-strict conversions.
            if (ps.size() == 2) {
                Term* a = ps[0];
                Term* b = ps[1];
                if (op == smtlib::LEQ) {
                    try_op_targets(smtlib::GEQ, {b, a});
                    try_op_targets(smtlib::NOT, {mk_bin_op(th_, smtlib::GT, a, b)});
                    if (a->sort()->real_sort()->is_int_sort()) {
                        try_op_targets(smtlib::LT, {a, mk_bin_op(th_, smtlib::PLUS, b, th_.numeral("1"))});
                        try_op_targets(smtlib::GT, {mk_bin_op(th_, smtlib::PLUS, b, th_.numeral("1")), a});
                    }
                } else if (op == smtlib::GEQ) {
                    try_op_targets(smtlib::LEQ, {b, a});
                    try_op_targets(smtlib::NOT, {mk_bin_op(th_, smtlib::LT, a, b)});
                    if (a->sort()->real_sort()->is_int_sort()) {
                        try_op_targets(smtlib::GT, {mk_bin_op(th_, smtlib::PLUS, a, th_.numeral("1")), b});
                        try_op_targets(smtlib::LT, {b, mk_bin_op(th_, smtlib::PLUS, a, th_.numeral("1"))});
                    }
                } else if (op == smtlib::LT) {
                    try_op_targets(smtlib::GT, {b, a});
                    try_op_targets(smtlib::NOT, {mk_bin_op(th_, smtlib::GEQ, a, b)});
                    if (a->sort()->real_sort()->is_int_sort()) {
                        try_op_targets(smtlib::LEQ, {mk_bin_op(th_, smtlib::PLUS, a, th_.numeral("1")), b});
                        try_op_targets(smtlib::GEQ, {b, mk_bin_op(th_, smtlib::PLUS, a, th_.numeral("1"))});
                    }
                } else if (op == smtlib::GT) {
                    try_op_targets(smtlib::LT, {b, a});
                    try_op_targets(smtlib::NOT, {mk_bin_op(th_, smtlib::LEQ, a, b)});
                    if (a->sort()->real_sort()->is_int_sort()) {
                        try_op_targets(smtlib::GEQ, {a, mk_bin_op(th_, smtlib::PLUS, b, th_.numeral("1"))});
                        try_op_targets(smtlib::LEQ, {mk_bin_op(th_, smtlib::PLUS, b, th_.numeral("1")), a});
                    }
                } else if (op == smtlib::DISTINCT) {
                    try_op_targets(smtlib::NOT, {th_.mk_eq(a, b)});
                } else if (op == smtlib::BVULE) {
                    try_op_targets(smtlib::BVUGE, {b, a});
                } else if (op == smtlib::BVUGE) {
                    try_op_targets(smtlib::BVULE, {b, a});
                } else if (op == smtlib::BVULT) {
                    try_op_targets(smtlib::BVUGT, {b, a});
                } else if (op == smtlib::BVUGT) {
                    try_op_targets(smtlib::BVULT, {b, a});
                } else if (op == smtlib::BVSLE) {
                    try_op_targets(smtlib::BVSGE, {b, a});
                } else if (op == smtlib::BVSGE) {
                    try_op_targets(smtlib::BVSLE, {b, a});
                } else if (op == smtlib::BVSLT) {
                    try_op_targets(smtlib::BVSGT, {b, a});
                } else if (op == smtlib::BVSGT) {
                    try_op_targets(smtlib::BVSLT, {b, a});
                }
            }

            // Negated comparison / De Morgan flips.
            if (op == smtlib::NOT && ps.size() == 1 && ps[0]->is_application()) {
                auto* inner = ps[0]->as_app();
                std::string_view iop = inner->function()->name();
                auto ips = inner->parameters();
                if (ips.size() == 2) {
                    if (iop == smtlib::LEQ) {
                        try_op_targets(smtlib::GT, {ips[0], ips[1]});
                        try_op_targets(smtlib::LT, {ips[1], ips[0]});
                        if (ips[0]->sort()->real_sort()->is_int_sort()) {
                            try_op_targets(smtlib::GEQ, {ips[0], mk_bin_op(th_, smtlib::PLUS, ips[1], th_.numeral("1"))});
                        }
                    } else if (iop == smtlib::LT) {
                        try_op_targets(smtlib::GEQ, {ips[0], ips[1]});
                        try_op_targets(smtlib::LEQ, {ips[1], ips[0]});
                    } else if (iop == smtlib::GEQ) {
                        try_op_targets(smtlib::LT, {ips[0], ips[1]});
                        try_op_targets(smtlib::GT, {ips[1], ips[0]});
                    } else if (iop == smtlib::GT) {
                        try_op_targets(smtlib::LEQ, {ips[0], ips[1]});
                        try_op_targets(smtlib::GEQ, {ips[1], ips[0]});
                    } else if (iop == smtlib::EQUALS) {
                        try_op_targets(smtlib::DISTINCT, {ips[0], ips[1]});
                    } else if (iop == smtlib::AND) {
                        try_op_targets(smtlib::OR, {rw_term(th_.mk_not(ips[0])), rw_term(th_.mk_not(ips[1]))});
                    } else if (iop == smtlib::OR) {
                        try_op_targets(smtlib::AND, {rw_term(th_.mk_not(ips[0])), rw_term(th_.mk_not(ips[1]))});
                    }
                }
            }

            // Unary negation `(- t)` <-> binary `(- 0 t)`.
            if (op == smtlib::MINUS && ps.size() == 1 && nt_sort->is_numeric_sort()) {
                Term* zero = th_.constant(Rational::zero(), nt_sort);
                try_op_targets(smtlib::MINUS, {zero, ps[0]});
            }
        };

        expand_one_form(target);
        if (rw_target != target) expand_one_form(rw_target);
        if (obs[ob_id].solution != nullptr) return;

        // Affine arithmetic decomposition for Int/Real (e.g., `(* 2 x)` -> `(+ x x)`,
        // `(+ (* 2 x) 5)` -> `(+ (* 2 x) 5)`, `(- x)` -> `(- 0 x)`, `5` -> `(+ 2 3)`).
        if (nt_sort->is_numeric_sort()) {
            SMTAffineTerm aff = SMTAffineTerm::from_term(rw_target);
            Term* zero = th_.constant(Rational::zero(), nt_sort);

            // Split positive vs negative affine parts for binary subtraction `(- pos neg)`
            // or addition `(+ lhs rhs)`.
            if (aff.num_summands() >= 1) {
                SMTAffineTerm pos_part, neg_part;
                for (const auto& se : aff.summands()) {
                    if (se.value.signum() > 0) pos_part.add(se.value, se.key);
                    else neg_part.add(se.value.negate(), se.key);
                }
                if (aff.constant().signum() > 0) pos_part.add(aff.constant());
                else if (aff.constant().signum() < 0) neg_part.add(aff.constant().negate());

                if (!neg_part.is_zero()) {
                    Term* pt = pos_part.is_zero() ? zero : pos_part.to_term(th_, nt_sort);
                    Term* nt_term = neg_part.to_term(th_, nt_sort);
                    try_op_targets(smtlib::MINUS, {pt, nt_term});
                    if (obs[ob_id].solution != nullptr) return;
                }

                // If expression has a nonzero constant + summands, split off the constant.
                if (!aff.constant().is_zero()) {
                    SMTAffineTerm var_only;
                    for (const auto& se : aff.summands()) var_only.add(se.value, se.key);
                    Term* vt = var_only.to_term(th_, nt_sort);
                    Term* ct = th_.constant(aff.constant(), nt_sort);
                    try_op_targets(smtlib::PLUS, {vt, ct});
                    if (obs[ob_id].solution != nullptr) return;
                }

                // If single summand `k * v` with small integer `|k| >= 2`, binary doubling split.
                if (aff.constant().is_zero() && aff.num_summands() == 1) {
                    const auto& se = *aff.summands().begin();
                    if (se.value.is_integral()) {
                        BigInt k = se.value.numerator();
                        if (k >= BigInt(2) && k <= BigInt(16)) {
                            BigInt half = k / BigInt(2);
                            BigInt rem = k - half;
                            SMTAffineTerm a1(Rational::value_of(half), se.key);
                            SMTAffineTerm a2(Rational::value_of(rem), se.key);
                            try_op_targets(smtlib::PLUS,
                                           {a1.to_term(th_, nt_sort), a2.to_term(th_, nt_sort)});
                            if (obs[ob_id].solution != nullptr) return;
                        } else if (k == BigInt(-1)) {
                            try_op_targets(smtlib::MINUS, {zero, se.key});
                            if (obs[ob_id].solution != nullptr) return;
                        }
                    }
                }

                // If >= 2 summands with zero constant, split first summand from remaining sum.
                if (aff.constant().is_zero() && aff.num_summands() >= 2) {
                    auto it = aff.summands().begin();
                    SMTAffineTerm first(it->value, it->key);
                    ++it;
                    SMTAffineTerm rest;
                    for (; it != aff.summands().end(); ++it) rest.add(it->value, it->key);
                    try_op_targets(smtlib::PLUS,
                                   {first.to_term(th_, nt_sort), rest.to_term(th_, nt_sort)});
                    if (obs[ob_id].solution != nullptr) return;
                }
            } else if (aff.is_constant() && aff.constant().is_integral()) {
                BigInt c = aff.constant().numerator();
                if (c >= BigInt(2) && c <= BigInt(32)) {
                    BigInt half = c / BigInt(2);
                    BigInt rem = c - half;
                    try_op_targets(smtlib::PLUS,
                                   {th_.constant(Rational::value_of(half), nt_sort),
                                    th_.constant(Rational::value_of(rem), nt_sort)});
                } else if (c < BigInt(0) && c >= BigInt(-32)) {
                    try_op_targets(smtlib::MINUS,
                                   {zero, th_.constant(Rational::value_of(-c), nt_sort)});
                }
            }
        }
    };

    // Apply a single ShapeEntry to an open obligation `ob_id`.
    auto try_apply_shape = [&](uint32_t ob_id, const ShapeEntry& sh) {
        if (obs[ob_id].solution != nullptr || sh.holes.empty()) return;
        // Skip trivial single-hole shape `z_0` (just identity on NT).
        if (sh.raw_shape->is_variable()) return;

        auto try_match = [&](Term* pat, Term* tgt) -> bool {
            std::unordered_map<const TermVariable*, Term*> bindings;
            if (!match_shape_pattern(pat, tgt, sh.hole_set, bindings)) return false;
            if (bindings.size() != sh.holes.size()) return false;
            std::vector<Term*> sub_targets;
            sub_targets.reserve(sh.holes.size());
            for (TermVariable* hv : sh.holes) {
                auto it = bindings.find(hv);
                if (it == bindings.end() || !it->second) return false;
                sub_targets.push_back(it->second);
            }
            attach_decomposition(ob_id, sh.raw_shape, sh.holes, sh.hole_nts, sub_targets);
            return true;
        };

        if (!try_match(sh.raw_shape, obs[ob_id].target_expr)) {
            if (sh.rw_shape != sh.raw_shape ||
                obs[ob_id].rewritten_target != obs[ob_id].target_expr) {
                try_match(sh.rw_shape, obs[ob_id].rewritten_target);
            }
        }
    };

    // Create root obligation `(start_nt, target_sol)`.
    uint32_t root_ob = get_or_create_ob(work_grammar.start_nt, target_sol);
    if (root_ob == UINT32_MAX) return std::nullopt;
    propagate_solved();

    // Main interleaved reconstruction loop:
    //   - Algebraic/structural rule decomposition on new obligations
    //   - Bottom-up raw concrete term pool advancement per active NT (rewrite + sample + SMT match)
    //   - Linear shape enumeration (`enum_shapes = true`) per active NT + shape matching
    for (uint32_t round = 0;
         round < opts_.max_rounds && obs[root_ob].solution == nullptr && !is_timed_out();
         ++round) {
        bool any_progress = false;

        // 1. Expand algebraic/structural decompositions on open obligations.
        const size_t cur_obs_count = obs.size();
        for (size_t i = 0; i < cur_obs_count && obs[root_ob].solution == nullptr; ++i) {
            if (obs[i].solution == nullptr && !obs[i].algebraic_expanded) {
                expand_algebraic(static_cast<uint32_t>(i));
                any_progress = true;
            }
        }
        if (obs[root_ob].solution != nullptr) break;

        // Identify NTs that currently have open obligations.
        std::vector<bool> active_nt(num_nts, false);
        for (const auto& ob : obs) {
            if (ob.solution == nullptr) active_nt[ob.target_nt] = true;
        }

        // 2. Advance concrete raw term enumerators on active NTs.
        constexpr uint32_t kConcBatch = 16;
        for (NtId nt = 0; nt < num_nts && obs[root_ob].solution == nullptr && !is_timed_out(); ++nt) {
            if (!active_nt[nt]) continue;
            ensure_nt_init(nt);
            auto& st = nt_states[nt];
            if (!st.conc_enum || st.conc_enum->is_exhausted() ||
                st.conc_count >= opts_.max_concrete_per_nt) {
                continue;
            }

            for (uint32_t k = 0;
                 k < kConcBatch && st.conc_count < opts_.max_concrete_per_nt &&
                 !st.conc_enum->is_exhausted() && !is_timed_out();
                 ++k) {
                Term* raw_t = st.conc_enum->next();
                if (!raw_t) break;
                ++st.conc_count;
                ++stats_.concrete_terms_enumerated;
                any_progress = true;

                Term* rw_t = rw_term(raw_t);
                st.rw_to_raw.emplace(rw_t, raw_t);
                st.rw_to_raw.emplace(raw_t, raw_t);

                EvalSignature sig;
                bool has_sig = compute_sig(raw_t, sig);
                if (has_sig) st.sig_to_raws[sig].push_back(raw_t);

                // Match against all open obligations of this NT.
                for (size_t oi = 0; oi < obs.size(); ++oi) {
                    auto& ob = obs[oi];
                    if (ob.solution != nullptr || ob.target_nt != nt) continue;
                    if (ob.rewritten_target == rw_t || ob.target_expr == raw_t) {
                        mark_solved(static_cast<uint32_t>(oi), raw_t);
                        propagate_solved();
                        if (obs[root_ob].solution != nullptr) break;
                        continue;
                    }
                    if (has_sig && ob.has_sample_sig && sig == ob.sample_sig) {
                        if (check_terms_equivalent(raw_t, ob.target_expr, formal_params)) {
                            mark_solved(static_cast<uint32_t>(oi), raw_t);
                            propagate_solved();
                            if (obs[root_ob].solution != nullptr) break;
                        }
                    }
                }
                if (obs[root_ob].solution != nullptr) break;
            }
        }
        if (obs[root_ob].solution != nullptr) break;

        // 3. Advance linear shape enumerators (`enum_shapes = true`) on active NTs.
        constexpr uint32_t kShapeBatch = 8;
        for (NtId nt = 0; nt < num_nts && obs[root_ob].solution == nullptr && !is_timed_out(); ++nt) {
            if (!active_nt[nt]) continue;
            ensure_nt_init(nt);
            auto& st = nt_states[nt];
            if (st.shape_enum && !st.shape_enum->is_exhausted() &&
                st.shapes_count < opts_.max_shapes_per_nt) {
                for (uint32_t k = 0;
                     k < kShapeBatch && st.shapes_count < opts_.max_shapes_per_nt &&
                     !st.shape_enum->is_exhausted() && !is_timed_out();
                     ++k) {
                    Term* raw_sh = st.shape_enum->next();
                    if (!raw_sh) break;
                    ++st.shapes_count;
                    ++stats_.shapes_enumerated;
                    any_progress = true;
                    if (raw_sh->is_variable()) continue;

                    ShapeEntry entry;
                    entry.raw_shape = raw_sh;
                    entry.rw_shape = rw_term(raw_sh);
                    entry.holes = st.shape_enum->collect_shape_holes(raw_sh);
                    entry.hole_nts.reserve(entry.holes.size());
                    for (TermVariable* hv : entry.holes) {
                        entry.hole_nts.push_back(st.shape_enum->shape_hole_nt(hv));
                        entry.hole_set.insert(hv);
                    }
                    st.shapes.push_back(std::move(entry));
                }
            }

            // Apply newly enumerated shapes to open obligations of this NT.
            const size_t ob_n = obs.size();
            for (size_t oi = 0; oi < ob_n && obs[root_ob].solution == nullptr; ++oi) {
                if (obs[oi].solution != nullptr || obs[oi].target_nt != nt) continue;
                while (obs[oi].applied_shapes < st.shapes.size() &&
                       obs[oi].solution == nullptr) {
                    size_t si = obs[oi].applied_shapes++;
                    try_apply_shape(static_cast<uint32_t>(oi), st.shapes[si]);
                    any_progress = true;
                }
            }
        }

        if (!any_progress) break;
    }

    Term* rec = obs[root_ob].solution;
    if (!rec) return std::nullopt;

    // Final strict syntactic grammar membership check.
    if (!SygusSolver::term_matches_grammar(th_, target_grammar, rec)) {
        return std::nullopt;
    }

    // Final semantic verification: either `rec == target_sol` is valid, or `opt_verifier`
    // confirms `rec` directly satisfies the synthesis conjecture!
    bool verified = (rw_term(rec) == rw_term(target_sol)) ||
                    check_terms_equivalent(rec, target_sol, formal_params);
    if (!verified && opt_verifier != nullptr) {
        Term* one[1] = {rec};
        VerifyResult vr = opt_verifier->verify(one, opts_.verify_timeout_ms);
        verified = (vr.status == LBool::UNSAT);
    }
    if (!verified) return std::nullopt;

    stats_.succeeded = true;
    return rec;
}

} // namespace helix::sygus
