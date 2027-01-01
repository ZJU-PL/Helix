// Helix C API extensions: lambdas, sets, power, recursive functions, declaration parameters,
// tracing, light-weight quantifier elimination, parameter descriptors and solver extensions
// (consequences, cubes, DIMACS export, initial values, solve-for, model-converter import).

#include "api/api_context.hpp"
#include "convert/lambda_lift.hpp"
#include "logic/bigint.hpp"
#include "logic/rational.hpp"
#include "logic/term_utils.hpp"
#include "model/mbp/lra_qe.hpp"

#include <algorithm>
#include <climits>
#include <cmath>
#include <map>
#include <mutex>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace {

using namespace helix;
using namespace helix::api;

Term* strip_annot(Term* t) {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

bool is_uninterp_const(Term* t) {
    return t && t->is_application() && t->as_app()->num_params() == 0 &&
           t->as_app()->function()->is_uninterpreted();
}

// Replaces whole subterms according to `m` (keys are ground terms or variables). Bound variables
// of inner binders shadow equal keys.
Term* replace_terms(Theory& th, Term* t, const std::unordered_map<Term*, Term*>& m,
                    std::unordered_map<Term*, Term*>& memo) {
    if (auto it = m.find(t); it != m.end()) return it->second;
    if (auto it = memo.find(t); it != memo.end()) return it->second;
    Term* res = t;
    auto shadowed = [&](std::span<TermVariable* const> vars) {
        for (TermVariable* v : vars) {
            if (m.count(v)) return true;
        }
        return false;
    };
    switch (t->kind()) {
        case TermKind::Constant:
        case TermKind::Variable:
            break;
        case TermKind::Application: {
            auto* app = t->as_app();
            if (app->num_params() == 0) break;
            std::vector<Term*> args;
            args.reserve(app->num_params());
            bool ch = false;
            for (Term* p : app->parameters()) {
                Term* np = replace_terms(th, p, m, memo);
                ch |= (np != p);
                args.push_back(np);
            }
            if (ch) res = th.term(app->function(), args);
            break;
        }
        case TermKind::Let:
            res = replace_terms(th, formula_unlet(t), m, memo);
            break;
        case TermKind::Quantified: {
            auto* q = t->as_quant();
            if (shadowed(q->variables())) {
                std::unordered_map<Term*, Term*> inner = m;
                for (TermVariable* v : q->variables()) inner.erase(v);
                std::unordered_map<Term*, Term*> imemo;
                Term* nb = replace_terms(th, q->subformula(), inner, imemo);
                if (nb != q->subformula()) res = th.quantified_formula(q->quantifier(), q->variables(), nb);
            } else {
                Term* nb = replace_terms(th, q->subformula(), m, memo);
                if (nb != q->subformula()) res = th.quantified_formula(q->quantifier(), q->variables(), nb);
            }
            break;
        }
        case TermKind::Lambda: {
            auto* lm = t->as_lambda();
            std::unordered_map<Term*, Term*> inner = m;
            for (TermVariable* v : lm->variables()) inner.erase(v);
            std::unordered_map<Term*, Term*> imemo;
            Term* nb = replace_terms(th, lm->subterm(), inner, imemo);
            if (nb != lm->subterm()) res = th.lambda(lm->variables(), nb);
            break;
        }
        case TermKind::Annotated: {
            auto* at = t->as_annot();
            Term* ns = replace_terms(th, at->subterm(), m, memo);
            if (ns != at->subterm()) res = th.annotated_term(at->annotations(), ns);
            break;
        }
        case TermKind::Match: {
            auto* mt = t->as_match();
            bool ch = false;
            Term* nd = replace_terms(th, mt->data_term(), m, memo);
            ch |= (nd != mt->data_term());
            std::vector<MatchTerm::Case> cases(mt->cases().begin(), mt->cases().end());
            for (auto& c : cases) {
                std::unordered_map<Term*, Term*> inner = m;
                for (TermVariable* v : c.vars) inner.erase(v);
                std::unordered_map<Term*, Term*> imemo;
                Term* nb = replace_terms(th, c.body, inner, imemo);
                ch |= (nb != c.body);
                c.body = nb;
            }
            if (ch) res = th.match(nd, cases);
            break;
        }
    }
    memo[t] = res;
    return res;
}

Term* replace_terms(Theory& th, Term* t, const std::unordered_map<Term*, Term*>& m) {
    std::unordered_map<Term*, Term*> memo;
    return replace_terms(th, t, m, memo);
}

bool contains_term(Term* root, Term* needle) {
    std::unordered_set<Term*> seen;
    std::vector<Term*> st{root};
    while (!st.empty()) {
        Term* t = st.back();
        st.pop_back();
        if (!t || !seen.insert(t).second) continue;
        if (t == needle) return true;
        switch (t->kind()) {
            case TermKind::Application:
                for (Term* p : t->as_app()->parameters()) st.push_back(p);
                break;
            case TermKind::Let:
                for (Term* v : t->as_let()->values()) st.push_back(v);
                st.push_back(t->as_let()->subterm());
                break;
            case TermKind::Quantified: st.push_back(t->as_quant()->subformula()); break;
            case TermKind::Lambda: st.push_back(t->as_lambda()->subterm()); break;
            case TermKind::Annotated: st.push_back(t->as_annot()->subterm()); break;
            case TermKind::Match:
                st.push_back(t->as_match()->data_term());
                for (const auto& c : t->as_match()->cases()) st.push_back(c.body);
                break;
            default: break;
        }
    }
    return false;
}

void flatten_and(Term* t, std::vector<Term*>& out) {
    Term* s = strip_annot(t);
    if (s->is_application() && s->as_app()->function()->name() == smtlib::AND) {
        for (Term* p : s->as_app()->parameters()) flatten_and(p, out);
        return;
    }
    out.push_back(t);
}

bool is_set_sort(Sort* s) {
    Sort* rs = s->real_sort();
    return rs->is_array_sort() && rs->args()[1]->real_sort()->is_bool_sort();
}

Term* mk_select(Theory& th, Term* a, Term* i) {
    Term* args[2] = {a, i};
    return th.term(smtlib::SELECT, args);
}

Term* mk_and_n(Theory& th, std::vector<Term*> args) {
    if (args.empty()) return th.true_term();
    if (args.size() == 1) return args[0];
    return th.term(smtlib::AND, args);
}

Term* mk_or_n(Theory& th, std::vector<Term*> args) {
    if (args.empty()) return th.false_term();
    if (args.size() == 1) return args[0];
    return th.term(smtlib::OR, args);
}

// Collects n-ary set arguments and checks they share one (Array T Bool) sort.
bool collect_sets(Helix_context c, unsigned n, Helix_ast const args[], std::vector<Term*>& out) {
    auto* ctx = to_ctx(c);
    if (n == 0 || !args) {
        ctx->set_error(HELIX_INVALID_ARG, "set operation requires at least one argument");
        return false;
    }
    for (unsigned i = 0; i < n; ++i) {
        Term* t = get_term(c, args[i]);
        if (!t) return false;
        if (!is_set_sort(t->sort())) {
            ctx->set_error(HELIX_SORT_ERROR, "set operation argument must have sort (Array T Bool)");
            return false;
        }
        if (!out.empty() && !out[0]->sort()->real_sort()->equals_sort(t->sort()->real_sort())) {
            ctx->set_error(HELIX_SORT_ERROR, "set operation arguments must have the same sort");
            return false;
        }
        out.push_back(t);
    }
    return true;
}

Helix_ast wrap(context* ctx, Term* t) { return of_ast_ref(ctx->wrap_term(t)); }

std::mutex& trace_mutex() {
    static std::mutex m;
    return m;
}
std::set<std::string>& trace_tags() {
    static std::set<std::string> s;
    return s;
}

// ---------------------------------------------------------------------------
// Parameter descriptor tables
// ---------------------------------------------------------------------------

struct OptionDoc {
    const char* key;
    const char* doc;
};

const OptionDoc kSolverOptions[] = {
    {":timeout", "timeout in milliseconds for each check (0 means no timeout)"},
    {":reproducible-resource-limit", "deterministic resource limit for each check (0 means unlimited)"},
    {":random-seed", "random seed used by the SAT and theory engines"},
    {":verbosity", "verbosity level of diagnostic output"},
    {":produce-models", "enable model generation"},
    {":produce-proofs", "enable proof generation"},
    {":produce-unsat-cores", "enable unsat core extraction for tracked assertions"},
    {":produce-unsat-assumptions", "enable extraction of failed assumptions"},
    {":produce-interpolants", "enable Craig interpolant generation"},
    {":produce-assertions", "keep the asserted formulas (required for get-assertions)"},
    {":produce-assignments", "enable get-assignment for named Boolean terms"},
    {":models-partial", "allow partial models"},
    {":model-cores", "restrict get-model output to a model core (none, simple, non-implied)"},
    {":timeout-core-timeout", "per-subsolver timeout in milliseconds for get-timeout-core (default: 1000)"},
    {":print-cores-full", "print full assertion terms instead of :named labels in timeout cores"},
    {":model-check-mode", "validate every produced model against the assertions"},
    {":proof-check-mode", "check every produced proof"},
    {":proof-level", "proof granularity (none, clauses, full, lowlevel)"},
    {":proof-transformation", "proof transformation applied before output"},
    {":proof-format", "proof output format (resolute, alethe, lrat)"},
    {":interpolant-check-mode", "check every produced interpolant"},
    {":simplify-interpolants", "simplify produced interpolants"},
    {":unsat-core-check-mode", "check every produced unsat core"},
    {":core.minimize", "minimize unsat cores and unsat assumptions to a subset-minimal MUS"},
    {":unsat-assumptions-check-mode", "check every produced set of failed assumptions"},
    {":check-type", "completeness of the final check (full, propagation, quick)"},
    {":simplify-check-type", "check type used by the simplifier"},
    {":simplify-repeatedly", "repeat simplification until fixpoint"},
    {":epr", "enable the EPR decision procedure for quantifiers"},
    {":instantiation-method", "quantifier instantiation strategy"},
    {":unknown-term-dawgs", "use unknown-term DAWGs during instantiation"},
    {":propagate-unknown-terms", "propagate unknown terms during instantiation"},
    {":propagate-unknown-aux", "propagate unknown auxiliary terms during instantiation"},
    {":offset-equalities", "propagate offset equalities in linear arithmetic"},
    {":strict-logic-check", "reject terms outside the declared logic"},
    {":global-declarations", "keep declarations across pop"},
    {":interactive-mode", "SMT-LIB interactive mode"},
    {":print-success", "print success after each SMT-LIB command"},
    {":print-terms-cse", "print terms with common subexpression elimination"},
    {":continue-on-error", "continue after SMT-LIB command errors"},
    {":regular-output-channel", "regular output channel"},
    {":diagnostic-output-channel", "diagnostic output channel"},
    {":sat-solver", "SAT backend (auto, cadical, kissat, cms)"},
    {":sat-profile", "SAT backend tuning profile"},
    {":partial-restarts", "enable partial restarts in the CDCL(T) engine"},
    {":theory-aware-branching", "use theory-guided branch polarity (Simplex / DiffLogic)"},
    {":core-preproc", "enable core preprocessing (factoring, variable elimination)"},
    {":ite-flattening", "flatten nested if-then-else terms"},
    {":symmetry-breaking", "add symmetry-breaking clauses during preprocessing"},
    {":la-transitive-prop", "transitive bound propagation in linear arithmetic"},
    {":la-diophantine", "Diophantine equation solving for integer arithmetic"},
    {":diff-logic-fast", "fast path for difference logic"},
    {":quant-rl-order", "right-to-left quantifier instantiation order"},
    {":quant-enum-inst", "enumerative quantifier instantiation"},
    {":pp-elim-bvudiv", "eliminate bit-vector division during preprocessing"},
    {":ef-solver", "exists-forall solver mode"},
    {":ef-gen-mode", "exists-forall generalization mode"},
    {":sygus-add-const-grammar", "add constants from the conjecture to default SyGuS grammars"},
    {":sygus-min-grammar", "minimize SyGuS grammars by pruning statically redundant rules"},
    {":sygus-rewriter", "SyGuS term rewriting level (extended, basic, none)"},
    {":sygus-repair-const", "repair constant holes in SyGuS candidate solutions"},
    {":sygus-stream", "stream multiple SyGuS solutions"},
    {":sygus-max-size", "maximum candidate AST size for SyGuS enumeration (0 means unlimited)"},
    {":sygus-pbe", "enable programming-by-examples (PBE) acceleration in SyGuS"},
    {":sygus-unif", "enable unification and divide-and-conquer synthesis in SyGuS"},
    {":sygus-si", "enable single-invocation synthesis in SyGuS"},
    {":sygus-inv-chc", "enable CHC solver bridge for invariant synthesis"},
    {":sygus-grammar-use-disj", "include disjunctive operators (or, ite) in default SyGuS grammars"},
    {":sygus-filter-sol", "solution strength filter for abduction and multi-solution synthesis (none, strong, weak)"},
    {":sygus-enum", "SyGuS AST enumerator mode (auto, fast, smart)"},
    {":check-synth-sol", "independently verify every synthesized SyGuS solution"},
    {":produce-abducts", "enable abduction generation (get-abduct / get-abduct-next)"},
    {":check-abducts", "independently verify every produced abduct"},
    {":sygus-inst", "SyGuS-based quantifier instantiation setting (off, auto, on, only)"},
    {":sygus-inst-mode", "SyGuS quantifier instantiation scheduling mode (priority-inst, priority-eval, interleave)"},
    {":sygus-inst-scope", "SyGuS quantifier instantiation term collection scope (in, out, both)"},
    {":sygus-inst-term-sel", "SyGuS quantifier instantiation term selection mode (min, max, both)"},
    {":sygus-inference", "SyGuS-based function synthesis for quantified UF satisfiability (off, try, on)"},
};

const OptionDoc kSolverAliases[] = {
    {"model", "alias of produce_models"},
    {"proof", "alias of produce_proofs"},
    {"unsat_core", "alias of produce_unsat_cores"},
    {"unsat_assumptions", "alias of produce_unsat_assumptions"},
    {"interpolants", "alias of produce_interpolants"},
    {"rlimit", "alias of reproducible_resource_limit"},
    {"model_validate", "alias of model_check_mode"},
};

std::string key_to_param_name(std::string_view key) {
    std::string n(key);
    if (!n.empty() && n[0] == ':') n.erase(0, 1);
    std::replace(n.begin(), n.end(), '-', '_');
    return n;
}

std::string normalize_param_name(const std::string& raw) {
    std::string n = raw;
    if (!n.empty() && n[0] == ':') n.erase(0, 1);
    std::replace(n.begin(), n.end(), '-', '_');
    return n;
}

Helix_param_kind kind_of_option(const OptionMap& opts, std::string_view key) {
    OptionValue v = opts.get(key);
    if (std::holds_alternative<bool>(v)) return HELIX_PK_BOOL;
    if (std::holds_alternative<int64_t>(v)) return HELIX_PK_UINT;
    if (std::holds_alternative<double>(v)) return HELIX_PK_DOUBLE;
    return HELIX_PK_SYMBOL;
}

const param_descr_entry* find_descr(const param_descrs_ref& d, const std::string& name) {
    std::string n = normalize_param_name(name);
    for (const auto& e : d.entries) {
        if (e.name == n) return &e;
    }
    return nullptr;
}

const char* kind_name(Helix_param_kind k) {
    switch (k) {
        case HELIX_PK_UINT: return "unsigned int";
        case HELIX_PK_BOOL: return "bool";
        case HELIX_PK_DOUBLE: return "double";
        case HELIX_PK_SYMBOL: return "symbol";
        case HELIX_PK_STRING: return "string";
        case HELIX_PK_OTHER: return "other";
        case HELIX_PK_INVALID: return "invalid";
    }
    return "invalid";
}

// ---------------------------------------------------------------------------
// Linear forms (solve_for)
// ---------------------------------------------------------------------------

struct LinForm {
    std::map<Term*, Rational> coeffs; // ordered by pointer; deterministic within a run
    Rational cst;
};

void add_lin(LinForm& f, Term* t, const Rational& k) {
    auto& c = f.coeffs[t];
    c = c + k;
    if (c.is_zero()) f.coeffs.erase(t);
}

void linearize(Term* t, const Rational& scale, LinForm& out) {
    t = strip_annot(t);
    if (t->is_constant()) {
        const auto* ct = t->as_const();
        if (!ct->is_string() && !ct->is_finite_field() && t->sort()->is_numeric_sort()) {
            out.cst = out.cst + scale * ct->rational();
            return;
        }
    }
    if (t->is_application() && t->sort()->real_sort()->is_numeric_sort()) {
        auto* app = t->as_app();
        std::string_view n = app->function()->name();
        auto ps = app->parameters();
        if (n == smtlib::PLUS) {
            for (Term* p : ps) linearize(p, scale, out);
            return;
        }
        if (n == smtlib::MINUS) {
            if (ps.size() == 1) {
                linearize(ps[0], scale.negate(), out);
                return;
            }
            linearize(ps[0], scale, out);
            for (size_t i = 1; i < ps.size(); ++i) linearize(ps[i], scale.negate(), out);
            return;
        }
        if (n == smtlib::MUL) {
            Rational k = scale;
            Term* var = nullptr;
            bool linear = true;
            for (Term* p : ps) {
                Term* sp = strip_annot(p);
                if (sp->is_constant() && !sp->as_const()->is_string()) {
                    k = k * sp->as_const()->rational();
                } else if (!var) {
                    var = p;
                } else {
                    linear = false;
                }
            }
            if (linear) {
                if (!var) out.cst = out.cst + k;
                else linearize(var, k, out);
                return;
            }
        }
    }
    add_lin(out, t, scale);
}

Term* lin_to_term(Theory& th, Sort* s, const LinForm& f) {
    std::vector<Term*> parts;
    for (const auto& [atom, k] : f.coeffs) {
        if (k.is_one()) {
            parts.push_back(atom);
        } else if (k.is_mone()) {
            Term* a1[1] = {atom};
            parts.push_back(th.term(smtlib::MINUS, a1));
        } else {
            Term* a2[2] = {th.constant(k, s), atom};
            parts.push_back(th.term(smtlib::MUL, a2));
        }
    }
    if (!f.cst.is_zero() || parts.empty()) parts.push_back(th.constant(f.cst, s));
    if (parts.size() == 1) return parts[0];
    return th.term(smtlib::PLUS, parts);
}

// ---------------------------------------------------------------------------
// Tseitin DIMACS encoder
// ---------------------------------------------------------------------------

class DimacsEncoder {
public:
    DimacsEncoder(context* ctx) : ctx_(ctx), th_(ctx->theory()) {}

    void add_formula(Term* f) {
        std::vector<Term*> conj;
        flatten_and(f, conj);
        for (Term* c : conj) {
            Term* s = strip_annot(c);
            if (s == th_.true_term()) continue;
            if (s->is_application() && s->as_app()->function()->name() == smtlib::OR) {
                std::vector<int> cl;
                for (Term* p : s->as_app()->parameters()) cl.push_back(lit(p));
                clauses_.push_back(std::move(cl));
            } else {
                clauses_.push_back({lit(c)});
            }
        }
    }

    std::string render(bool include_names) const {
        std::ostringstream os;
        os << "p cnf " << num_vars_ << " " << clauses_.size() << "\n";
        for (const auto& cl : clauses_) {
            for (int l : cl) os << l << " ";
            os << "0\n";
        }
        if (include_names) {
            for (const auto& [v, name] : names_) os << "c " << v << " " << name << "\n";
        }
        return os.str();
    }

private:
    int fresh() { return ++num_vars_; }

    bool is_bool_op(Term* s, std::string_view& n) const {
        if (!s->is_application() || !s->sort()->is_bool_sort()) return false;
        auto* app = s->as_app();
        n = app->function()->name();
        if (n == smtlib::NOT || n == smtlib::AND || n == smtlib::OR || n == smtlib::IMPLIES ||
            n == smtlib::XOR) {
            return app->num_params() > 0;
        }
        if ((n == smtlib::EQUALS || n == smtlib::DISTINCT) && app->num_params() == 2 &&
            app->param(0)->sort()->is_bool_sort()) {
            return true;
        }
        if (n == smtlib::ITE && app->num_params() == 3) return true;
        return false;
    }

    int lit(Term* t) {
        Term* s = strip_annot(t);
        if (auto it = cache_.find(s); it != cache_.end()) return it->second;
        int res = 0;
        std::string_view n;
        if (s == th_.true_term() || s == th_.false_term()) {
            if (true_var_ == 0) {
                true_var_ = fresh();
                clauses_.push_back({true_var_});
            }
            res = (s == th_.true_term()) ? true_var_ : -true_var_;
        } else if (is_bool_op(s, n)) {
            auto ps = s->as_app()->parameters();
            if (n == smtlib::NOT) {
                res = -lit(ps[0]);
            } else {
                std::vector<int> ls;
                ls.reserve(ps.size());
                for (Term* p : ps) ls.push_back(lit(p));
                int g = fresh();
                if (n == smtlib::AND) {
                    std::vector<int> big{g};
                    for (int l : ls) { clauses_.push_back({-g, l}); big.push_back(-l); }
                    clauses_.push_back(std::move(big));
                } else if (n == smtlib::OR) {
                    std::vector<int> big{-g};
                    for (int l : ls) { clauses_.push_back({g, -l}); big.push_back(l); }
                    clauses_.push_back(std::move(big));
                } else if (n == smtlib::IMPLIES) {
                    // right-associative: a1 => (a2 => ... => an)  ==  !a1 | ... | !a(n-1) | an
                    std::vector<int> big{-g};
                    for (size_t i = 0; i < ls.size(); ++i) {
                        int l = (i + 1 == ls.size()) ? ls[i] : -ls[i];
                        clauses_.push_back({g, -l});
                        big.push_back(l);
                    }
                    clauses_.push_back(std::move(big));
                } else if (n == smtlib::XOR) {
                    int acc = ls[0];
                    for (size_t i = 1; i < ls.size(); ++i) {
                        int b = ls[i];
                        int x = (i + 1 == ls.size()) ? g : fresh();
                        clauses_.push_back({-x, acc, b});
                        clauses_.push_back({-x, -acc, -b});
                        clauses_.push_back({x, -acc, b});
                        clauses_.push_back({x, acc, -b});
                        acc = x;
                    }
                    if (ls.size() == 1) { clauses_.push_back({-g, acc}); clauses_.push_back({g, -acc}); }
                } else if (n == smtlib::EQUALS || n == smtlib::DISTINCT) {
                    int a = ls[0], b = ls[1];
                    int e = (n == smtlib::EQUALS) ? g : -g;
                    clauses_.push_back({-e, -a, b});
                    clauses_.push_back({-e, a, -b});
                    clauses_.push_back({e, a, b});
                    clauses_.push_back({e, -a, -b});
                } else { // ITE
                    int c = ls[0], a = ls[1], b = ls[2];
                    clauses_.push_back({-g, -c, a});
                    clauses_.push_back({-g, c, b});
                    clauses_.push_back({g, -c, -a});
                    clauses_.push_back({g, c, -b});
                }
                res = g;
            }
        } else {
            res = fresh();
            names_.emplace_back(res, ctx_->format_term(s));
        }
        cache_[s] = res;
        return res;
    }

    context* ctx_;
    Theory& th_;
    int num_vars_ = 0;
    int true_var_ = 0;
    std::unordered_map<Term*, int> cache_;
    std::vector<std::vector<int>> clauses_;
    std::vector<std::pair<int, std::string>> names_;
};

std::vector<Term*> solver_assertions_ctx(context* ctx, solver_ref* sr) {
    std::vector<Term*> out;
    if (sr->owns_solver) {
        translator tr(sr->solver->theory(), ctx->theory());
        for (Term* a : sr->solver->get_assertions()) out.push_back(tr.translate_term(a));
    } else {
        out = sr->solver->get_assertions();
    }
    return out;
}

void collect_bool_consts(Term* root, std::vector<Term*>& out, std::unordered_set<Term*>& seen_out) {
    std::unordered_set<Term*> seen;
    std::vector<Term*> st{root};
    while (!st.empty()) {
        Term* t = st.back();
        st.pop_back();
        if (!t || !seen.insert(t).second) continue;
        if (is_uninterp_const(t) && t->sort()->is_bool_sort()) {
            if (seen_out.insert(t).second) out.push_back(t);
            continue;
        }
        switch (t->kind()) {
            case TermKind::Application:
                for (Term* p : t->as_app()->parameters()) st.push_back(p);
                break;
            case TermKind::Annotated: st.push_back(t->as_annot()->subterm()); break;
            case TermKind::Let:
                for (Term* v : t->as_let()->values()) st.push_back(v);
                st.push_back(t->as_let()->subterm());
                break;
            default: break; // do not look below binders
        }
    }
}

} // namespace

// =========================================================================
// Cross-module helpers
// =========================================================================

namespace helix::api {

model_ref* copy_model(context* ctx, const model_ref& src) {
    auto* m = new model_ref(*ctx);
    *m->mutated = true;
    m->model_string = src.model_string;
    m->const_interps = src.const_interps;
    m->const_interp_map = src.const_interp_map;
    for (const auto& [f, fi] : src.func_interps) {
        auto* nfi = new func_interp_ref(*ctx);
        nfi->owner_mutated = m->mutated;
        nfi->fun = fi->fun;
        nfi->else_val = fi->else_val;
        for (func_entry_ref* e : fi->entries) {
            if (!e) continue;
            auto* ne = new func_entry_ref(*ctx);
            ne->args = e->args;
            ne->value = e->value;
            if (ctx->user_ref_count()) ne->inc_ref();
            nfi->entries.push_back(ne);
        }
        if (ctx->user_ref_count()) nfi->inc_ref();
        m->func_interps.emplace_back(f, nfi);
        m->func_interp_map.emplace(f, nfi);
    }
    m->sort_universes = src.sort_universes;
    m->sort_universe_map = src.sort_universe_map;
    m->div_zero_interps = src.div_zero_interps;
    m->fp_partial_interps = src.fp_partial_interps;
    m->specrel_models = src.specrel_models;
    return m;
}

void model_set_const(model_ref& m, FunctionSymbol* f, Term* v) {
    *m.mutated = true;
    if (auto it = m.const_interp_map.find(f); it != m.const_interp_map.end()) {
        it->second = v;
        for (auto& [cf, cv] : m.const_interps) {
            if (cf == f) cv = v;
        }
        return;
    }
    m.const_interps.emplace_back(f, v);
    m.const_interp_map.emplace(f, v);
}

void merge_model_into(context* ctx, model_ref& dst, const model_ref& src) {
    *dst.mutated = true;
    for (const auto& [f, v] : src.const_interps) {
        model_set_const(dst, f, v);
    }
    for (const auto& [f, fi] : src.func_interps) {
        if (!fi) continue;
        auto* nfi = new func_interp_ref(*ctx);
        nfi->owner_mutated = dst.mutated;
        nfi->fun = fi->fun;
        nfi->else_val = fi->else_val;
        for (func_entry_ref* e : fi->entries) {
            if (!e) continue;
            auto* ne = new func_entry_ref(*ctx);
            ne->args = e->args;
            ne->value = e->value;
            if (ctx->user_ref_count()) ne->inc_ref();
            nfi->entries.push_back(ne);
        }
        if (ctx->user_ref_count()) nfi->inc_ref();
        if (auto it = dst.func_interp_map.find(f); it != dst.func_interp_map.end()) {
            func_interp_ref* old = it->second;
            it->second = nfi;
            for (auto& [df, dfi] : dst.func_interps) {
                if (df == f) dfi = nfi;
            }
            if (old && ctx->user_ref_count()) old->dec_ref();
        } else {
            dst.func_interps.emplace_back(f, nfi);
            dst.func_interp_map.emplace(f, nfi);
        }
    }
    for (const auto& [s, univ] : src.sort_universes) {
        if (auto it = dst.sort_universe_map.find(s); it != dst.sort_universe_map.end()) {
            it->second = univ;
            for (auto& [ds, du] : dst.sort_universes) {
                if (ds == s) du = univ;
            }
        } else {
            dst.sort_universes.emplace_back(s, univ);
            dst.sort_universe_map.emplace(s, univ);
        }
    }
    for (const auto& e : src.fp_partial_interps) {
        dst.fp_partial_interps.push_back(e);
    }
}

void apply_model_converter(context* ctx, model_ref& m, const model_converter_defs& mc) {
    *m.mutated = true;
    Theory& th = ctx->theory();
    for (size_t i = mc.size(); i > 0; --i) {
        const auto& [f, def] = mc[i - 1];
        if (!f || !def || f->num_params() != 0) continue;
        bool ok = true;
        Term* v = eval_snapshot(th, m, def, true, ok);
        if (ok && v) model_set_const(m, f, v);
    }
}

model_ref* convert_model(context* ctx, const model_ref* base, const model_converter_defs& mc) {
    model_ref* m = base ? copy_model(ctx, *base) : new model_ref(*ctx);
    apply_model_converter(ctx, *m, mc);
    return m;
}

bool term_uses_rec_fun(const context* ctx, Term* root) {
    if (!ctx->has_rec_defs() || !root) return false;
    std::unordered_set<Term*> seen;
    std::vector<Term*> st{root};
    while (!st.empty()) {
        Term* t = st.back();
        st.pop_back();
        if (!t || !seen.insert(t).second) continue;
        switch (t->kind()) {
            case TermKind::Application:
                if (const rec_def* rd = ctx->find_rec(t->as_app()->function()); rd && rd->defined) return true;
                for (Term* p : t->as_app()->parameters()) st.push_back(p);
                break;
            case TermKind::Let:
                for (Term* v : t->as_let()->values()) st.push_back(v);
                st.push_back(t->as_let()->subterm());
                break;
            case TermKind::Quantified: st.push_back(t->as_quant()->subformula()); break;
            case TermKind::Lambda: st.push_back(t->as_lambda()->subterm()); break;
            case TermKind::Annotated: st.push_back(t->as_annot()->subterm()); break;
            case TermKind::Match:
                st.push_back(t->as_match()->data_term());
                for (const auto& c : t->as_match()->cases()) st.push_back(c.body);
                break;
            default: break;
        }
    }
    return false;
}

void ensure_rec_axioms(context* ctx, solver_ref* sr, Term* root) {
    if (!ctx->has_rec_defs() || !root) return;
    std::vector<Term*> work{root};
    std::unordered_set<Term*> seen;
    std::unordered_set<FunctionSymbol*> queued;
    Theory& th = ctx->theory();
    while (!work.empty()) {
        Term* t = work.back();
        work.pop_back();
        if (!t || !seen.insert(t).second) continue;
        switch (t->kind()) {
            case TermKind::Application: {
                FunctionSymbol* f = t->as_app()->function();
                const rec_def* rd = ctx->find_rec(f);
                if (rd && rd->defined && !queued.count(f)) {
                    queued.insert(f);
                    bool have = false;
                    for (const auto& [rf, lvl] : sr->rec_axioms) {
                        if (rf == f) { have = true; break; }
                    }
                    if (!have) {
                        if (!rd->vars.empty() && sr->solver->theory().has_logic() &&
                            !sr->solver->theory().logic().is_quantified()) {
                            throw SMTLIBException("recursive function definitions require a logic with quantifiers");
                        }
                        std::vector<Term*> args(rd->vars.begin(), rd->vars.end());
                        Term* lhs = args.empty() ? th.term(f) : th.term(f, args);
                        Term* eq = th.mk_eq(lhs, rd->body);
                        Term* ax = rd->vars.empty() ? eq : th.forall(rd->vars, eq);
                        sr->solver->assert_term(ctx_to_solver_term(ctx, sr, ax));
                        sr->rec_axioms.emplace_back(f, sr->solver->stack_level());
                        work.push_back(rd->body);
                    }
                }
                for (Term* p : t->as_app()->parameters()) work.push_back(p);
                break;
            }
            case TermKind::Let:
                for (Term* v : t->as_let()->values()) work.push_back(v);
                work.push_back(t->as_let()->subterm());
                break;
            case TermKind::Quantified: work.push_back(t->as_quant()->subformula()); break;
            case TermKind::Lambda: work.push_back(t->as_lambda()->subterm()); break;
            case TermKind::Annotated: work.push_back(t->as_annot()->subterm()); break;
            case TermKind::Match:
                work.push_back(t->as_match()->data_term());
                for (const auto& c : t->as_match()->cases()) work.push_back(c.body);
                break;
            default: break;
        }
    }
}

void drop_rec_axioms_above(solver_ref* sr, unsigned level) {
    sr->rec_axioms.erase(std::remove_if(sr->rec_axioms.begin(), sr->rec_axioms.end(),
                                        [&](const auto& p) { return p.second > level; }),
                         sr->rec_axioms.end());
}

std::string formulas_to_dimacs(context* ctx, const std::vector<Term*>& fmls, bool include_names) {
    DimacsEncoder enc(ctx);
    for (Term* f : fmls) enc.add_formula(f);
    return enc.render(include_names);
}

param_descrs_ref* mk_solver_param_descrs(context* ctx) {
    auto* d = new param_descrs_ref(*ctx);
    const OptionMap& opts = ctx->options();
    for (const auto& od : kSolverOptions) {
        if (!opts.has_option(od.key)) continue;
        d->entries.push_back({key_to_param_name(od.key), kind_of_option(opts, od.key), od.doc});
    }
    static const std::pair<const char*, const char*> alias_keys[] = {
        {"model", ":produce-models"}, {"proof", ":produce-proofs"},
        {"unsat_core", ":produce-unsat-cores"}, {"unsat_assumptions", ":produce-unsat-assumptions"},
        {"interpolants", ":produce-interpolants"}, {"rlimit", ":reproducible-resource-limit"},
        {"model_validate", ":model-check-mode"},
    };
    for (size_t i = 0; i < std::size(kSolverAliases); ++i) {
        d->entries.push_back({kSolverAliases[i].key, kind_of_option(opts, alias_keys[i].second),
                              kSolverAliases[i].doc});
    }
    return d;
}

param_descrs_ref* mk_simplify_param_descrs(context* ctx) {
    auto* d = new param_descrs_ref(*ctx);
    d->entries.push_back({"bv_rewriting", HELIX_PK_BOOL, "apply the bit-vector rewriter (default: true)"});
    d->entries.push_back({"bv_rewrite", HELIX_PK_BOOL, "alias of bv_rewriting"});
    d->entries.push_back({"flat", HELIX_PK_BOOL, "when false, skip the bit-vector rewriting pass (default: true)"});
    return d;
}

bool validate_params(context* ctx, const param_entries& entries, const param_descrs_ref& d) {
    for (const auto& [k, v] : entries) {
        const param_descr_entry* e = find_descr(d, k);
        if (!e) {
            ctx->set_error(HELIX_INVALID_ARG, "unknown parameter '" + k + "'");
            return false;
        }
        bool ok = false;
        switch (e->kind) {
            case HELIX_PK_BOOL: ok = std::holds_alternative<bool>(v); break;
            case HELIX_PK_UINT: ok = std::holds_alternative<uint32_t>(v); break;
            case HELIX_PK_DOUBLE: ok = std::holds_alternative<double>(v) || std::holds_alternative<uint32_t>(v); break;
            case HELIX_PK_SYMBOL:
            case HELIX_PK_STRING:
                ok = std::holds_alternative<symbol_ref*>(v) || std::holds_alternative<std::string>(v);
                break;
            default: ok = true; break;
        }
        if (!ok) {
            ctx->set_error(HELIX_INVALID_ARG, "parameter '" + k + "' expects a value of type " +
                                                  kind_name(e->kind));
            return false;
        }
    }
    return true;
}

} // namespace helix::api

extern "C" {

// =========================================================================
// Lambdas, as-array, sets, power
// =========================================================================

Helix_ast HELIX_API Helix_mk_lambda(Helix_context c, unsigned num_decls, Helix_sort const sorts[],
                                    Helix_symbol const decl_names[], Helix_ast body) {
    HELIX_RESET_ERR_RET(c, nullptr);
    auto* ctx = to_ctx(c);
    if (num_decls == 0 || !sorts || !decl_names) {
        ctx->set_error(HELIX_INVALID_ARG, "lambda requires at least one bound variable");
        return nullptr;
    }
    HELIX_API_TRY
        Term* b = get_term(c, body);
        if (!b) return nullptr;
        Theory& th = ctx->theory();
        std::vector<TermVariable*> vars;
        std::unordered_map<TermVariable*, Term*> sub;
        for (unsigned i = 0; i < num_decls; ++i) {
            if (!decl_names[i]) { ctx->set_error(HELIX_INVALID_ARG, "null lambda variable name"); return nullptr; }
            Sort* s = get_sort(c, sorts[i]);
            if (!s) return nullptr;
            TermVariable* tv = th.create_term_variable(ctx->symbol_name_str(to_sym(decl_names[i])), s);
            vars.push_back(tv);
            sub[ctx->mk_bound_var(num_decls - 1 - i, s)] = tv;
        }
        return wrap(ctx, th.lambda(vars, substitute_term(th, b, sub)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_lambda_const(Helix_context c, unsigned num_bound, Helix_app const bound[],
                                          Helix_ast body) {
    HELIX_RESET_ERR_RET(c, nullptr);
    auto* ctx = to_ctx(c);
    if (num_bound == 0 || !bound) {
        ctx->set_error(HELIX_INVALID_ARG, "lambda requires at least one bound variable");
        return nullptr;
    }
    HELIX_API_TRY
        Term* b = get_term(c, body);
        if (!b) return nullptr;
        Theory& th = ctx->theory();
        std::vector<TermVariable*> vars;
        std::unordered_map<Term*, Term*> m;
        for (unsigned i = 0; i < num_bound; ++i) {
            Term* bt = get_term(c, Helix_app_to_ast(c, bound[i]));
            if (!bt) return nullptr;
            std::string nm;
            if (bt->is_variable()) nm = std::string(bt->as_var()->name());
            else if (is_uninterp_const(bt)) nm = std::string(bt->as_app()->function()->name());
            else {
                ctx->set_error(HELIX_INVALID_ARG, "lambda bound variable must be an uninterpreted constant or variable");
                return nullptr;
            }
            if (m.count(bt)) { ctx->set_error(HELIX_INVALID_ARG, "duplicate lambda bound variable"); return nullptr; }
            TermVariable* tv = th.create_term_variable(nm, bt->sort());
            vars.push_back(tv);
            m[bt] = tv;
        }
        return wrap(ctx, th.lambda(vars, replace_terms(th, b, m)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_as_array(Helix_context c, Helix_func_decl f) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        FunctionSymbol* fn = get_fun(c, f);
        if (!fn) return nullptr;
        if (fn->num_params() == 0) {
            ctx->set_error(HELIX_INVALID_ARG, "as_array requires a function of arity at least 1");
            return nullptr;
        }
        Theory& th = ctx->theory();
        std::vector<TermVariable*> vars;
        std::vector<Term*> args;
        for (uint32_t i = 0; i < fn->num_params(); ++i) {
            TermVariable* tv = th.create_fresh_term_variable("x", fn->param_sorts()[i]);
            vars.push_back(tv);
            args.push_back(tv);
        }
        return wrap(ctx, th.lambda(vars, th.term(fn, args)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_sort HELIX_API Helix_mk_set_sort(Helix_context c, Helix_sort ty) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Sort* s = get_sort(c, ty);
        if (!s) return nullptr;
        Theory& th = to_ctx(c)->theory();
        return of_sort_ref(to_ctx(c)->wrap_sort(th.get_array_sort(s, th.bool_sort())));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_empty_set(Helix_context c, Helix_sort domain) {
    HELIX_RESET_ERR_RET(c, nullptr);
    return Helix_mk_const_array(c, domain, Helix_mk_false(c));
}

Helix_ast HELIX_API Helix_mk_full_set(Helix_context c, Helix_sort domain) {
    HELIX_RESET_ERR_RET(c, nullptr);
    return Helix_mk_const_array(c, domain, Helix_mk_true(c));
}

Helix_ast HELIX_API Helix_mk_set_add(Helix_context c, Helix_ast set, Helix_ast elem) {
    HELIX_RESET_ERR_RET(c, nullptr);
    Term* s = get_term(c, set);
    if (!s) return nullptr;
    if (!is_set_sort(s->sort())) { to_ctx(c)->set_error(HELIX_SORT_ERROR, "set_add expects a set"); return nullptr; }
    return Helix_mk_store(c, set, elem, Helix_mk_true(c));
}

Helix_ast HELIX_API Helix_mk_set_del(Helix_context c, Helix_ast set, Helix_ast elem) {
    HELIX_RESET_ERR_RET(c, nullptr);
    Term* s = get_term(c, set);
    if (!s) return nullptr;
    if (!is_set_sort(s->sort())) { to_ctx(c)->set_error(HELIX_SORT_ERROR, "set_del expects a set"); return nullptr; }
    return Helix_mk_store(c, set, elem, Helix_mk_false(c));
}

Helix_ast HELIX_API Helix_mk_set_member(Helix_context c, Helix_ast elem, Helix_ast set) {
    HELIX_RESET_ERR_RET(c, nullptr);
    Term* s = get_term(c, set);
    if (!s) return nullptr;
    if (!is_set_sort(s->sort())) { to_ctx(c)->set_error(HELIX_SORT_ERROR, "set_member expects a set"); return nullptr; }
    return Helix_mk_select(c, set, elem);
}

static Helix_ast mk_set_nary(Helix_context c, unsigned n, Helix_ast const args[], bool is_union) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        std::vector<Term*> sets;
        if (!collect_sets(c, n, args, sets)) return nullptr;
        if (sets.size() == 1) return wrap(ctx, sets[0]);
        Theory& th = ctx->theory();
        Sort* dom = sets[0]->sort()->real_sort()->args()[0];
        TermVariable* x = th.create_fresh_term_variable("x", dom);
        std::vector<Term*> sel;
        for (Term* s : sets) sel.push_back(mk_select(th, s, x));
        Term* bodyt = is_union ? mk_or_n(th, sel) : mk_and_n(th, sel);
        TermVariable* vs[1] = {x};
        return wrap(ctx, th.lambda(vs, bodyt));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_set_union(Helix_context c, unsigned num_args, Helix_ast const args[]) {
    return mk_set_nary(c, num_args, args, true);
}

Helix_ast HELIX_API Helix_mk_set_intersect(Helix_context c, unsigned num_args, Helix_ast const args[]) {
    return mk_set_nary(c, num_args, args, false);
}

Helix_ast HELIX_API Helix_mk_set_difference(Helix_context c, Helix_ast arg1, Helix_ast arg2) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Helix_ast as[2] = {arg1, arg2};
        std::vector<Term*> sets;
        if (!collect_sets(c, 2, as, sets)) return nullptr;
        Theory& th = ctx->theory();
        TermVariable* x = th.create_fresh_term_variable("x", sets[0]->sort()->real_sort()->args()[0]);
        Term* bodyt = mk_and_n(th, {mk_select(th, sets[0], x), th.mk_not(mk_select(th, sets[1], x))});
        TermVariable* vs[1] = {x};
        return wrap(ctx, th.lambda(vs, bodyt));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_set_complement(Helix_context c, Helix_ast arg) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        std::vector<Term*> sets;
        if (!collect_sets(c, 1, &arg, sets)) return nullptr;
        Theory& th = ctx->theory();
        TermVariable* x = th.create_fresh_term_variable("x", sets[0]->sort()->real_sort()->args()[0]);
        TermVariable* vs[1] = {x};
        return wrap(ctx, th.lambda(vs, th.mk_not(mk_select(th, sets[0], x))));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_set_subset(Helix_context c, Helix_ast arg1, Helix_ast arg2) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Helix_ast as[2] = {arg1, arg2};
        std::vector<Term*> sets;
        if (!collect_sets(c, 2, as, sets)) return nullptr;
        Theory& th = ctx->theory();
        TermVariable* x = th.create_fresh_term_variable("x", sets[0]->sort()->real_sort()->args()[0]);
        TermVariable* vs[1] = {x};
        return wrap(ctx, th.forall(vs, th.mk_implies(mk_select(th, sets[0], x), mk_select(th, sets[1], x))));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_power(Helix_context c, Helix_ast arg1, Helix_ast arg2) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Term* a = get_term(c, arg1);
        Term* b = get_term(c, arg2);
        if (!a || !b) return nullptr;
        Sort* as = a->sort()->real_sort();
        if (!as->is_numeric_sort() || !b->sort()->real_sort()->is_numeric_sort()) {
            ctx->set_error(HELIX_SORT_ERROR, "power expects arithmetic arguments");
            return nullptr;
        }
        Term* sb = strip_annot(b);
        if (!sb->is_constant() || !sb->as_const()->rational().is_integral()) {
            ctx->set_error(HELIX_INVALID_ARG, "power requires an integral numeral exponent");
            return nullptr;
        }
        Rational e = sb->as_const()->rational();
        Theory& th = ctx->theory();
        Term* sa = strip_annot(a);
        bool base_num = sa->is_constant() && !sa->as_const()->is_string();
        if (e.is_zero() || e.is_negative()) {
            if (!base_num || sa->as_const()->rational().is_zero()) {
                ctx->set_error(HELIX_INVALID_ARG, "power with a non-positive exponent requires a non-zero numeral base");
                return nullptr;
            }
            if (e.is_negative() && !as->is_real_sort()) {
                ctx->set_error(HELIX_INVALID_ARG, "negative exponent requires a Real base");
                return nullptr;
            }
            Rational base = sa->as_const()->rational();
            Rational r = Rational::value_of(1);
            BigInt n = e.abs().numerator();
            if (!n.fits_i64() || n.to_i64() > 4096) {
                ctx->set_error(HELIX_INVALID_ARG, "power exponent too large");
                return nullptr;
            }
            for (int64_t i = 0; i < n.to_i64(); ++i) r = r * base;
            if (e.is_negative()) r = r.inverse();
            return wrap(ctx, th.constant(r, as));
        }
        BigInt n = e.numerator();
        if (!n.fits_i64() || n.to_i64() > 4096) {
            ctx->set_error(HELIX_INVALID_ARG, "power exponent too large");
            return nullptr;
        }
        int64_t k = n.to_i64();
        if (k == 1) return wrap(ctx, a);
        std::vector<Term*> factors(static_cast<size_t>(k), a);
        return wrap(ctx, th.term(smtlib::MUL, factors));
    HELIX_API_CATCH(c, nullptr)
}

// =========================================================================
// Recursive functions
// =========================================================================

Helix_func_decl HELIX_API Helix_mk_rec_func_decl(Helix_context c, Helix_symbol s,
                                                 unsigned domain_size, Helix_sort const domain[],
                                                 Helix_sort range) {
    HELIX_RESET_ERR_RET(c, nullptr);
    Helix_func_decl f = Helix_mk_func_decl(c, s, domain_size, domain, range);
    if (!f) return nullptr;
    HELIX_API_TRY
        FunctionSymbol* fn = get_fun(c, f);
        if (!fn) return nullptr;
        if (!fn->is_uninterpreted() || fn->is_defined()) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "recursive function name clashes with an interpreted symbol");
            return nullptr;
        }
        to_ctx(c)->declare_rec(fn);
        return f;
    HELIX_API_CATCH(c, nullptr)
}

void HELIX_API Helix_add_rec_def(Helix_context c, Helix_func_decl f, unsigned n,
                                 Helix_ast args[], Helix_ast body) {
    HELIX_RESET_ERR(c);
    auto* ctx = to_ctx(c);
    if (n > 0 && !args) { ctx->set_error(HELIX_INVALID_ARG, "null rec-def arguments"); return; }
    HELIX_API_TRY
        FunctionSymbol* fn = get_fun(c, f);
        Term* b = get_term(c, body);
        if (!fn || !b) return;
        if (!ctx->find_rec(fn)) {
            ctx->set_error(HELIX_INVALID_ARG, "function was not declared with Helix_mk_rec_func_decl");
            return;
        }
        if (n != fn->num_params()) {
            ctx->set_error(HELIX_INVALID_ARG, "rec-def argument count does not match the function arity");
            return;
        }
        if (!b->sort()->real_sort()->equals_sort(fn->return_sort()->real_sort())) {
            ctx->set_error(HELIX_SORT_ERROR, "rec-def body sort does not match the function range");
            return;
        }
        Theory& th = ctx->theory();
        std::vector<TermVariable*> vars;
        std::unordered_map<Term*, Term*> m;
        for (unsigned i = 0; i < n; ++i) {
            Term* a = get_term(c, args[i]);
            if (!a) return;
            if (!is_uninterp_const(a) && !a->is_variable()) {
                ctx->set_error(HELIX_INVALID_ARG, "rec-def arguments must be uninterpreted constants");
                return;
            }
            if (!a->sort()->real_sort()->equals_sort(fn->param_sorts()[i]->real_sort())) {
                ctx->set_error(HELIX_SORT_ERROR, "rec-def argument sort does not match the function domain");
                return;
            }
            if (m.count(a)) { ctx->set_error(HELIX_INVALID_ARG, "duplicate rec-def argument"); return; }
            std::string nm = a->is_variable() ? std::string(a->as_var()->name())
                                              : std::string(a->as_app()->function()->name());
            TermVariable* tv = th.create_term_variable(nm, a->sort());
            vars.push_back(tv);
            m[a] = tv;
        }
        rec_def& rd = ctx->declare_rec(fn);
        rd.vars = std::move(vars);
        rd.body = replace_terms(th, b, m);
        rd.defined = true;
    HELIX_API_CATCH_VOID(c)
}

// =========================================================================
// Declaration parameters (non-integer kinds) & tracing
// =========================================================================

static bool check_param_kind(Helix_context c, Helix_func_decl d, unsigned idx, Helix_parameter_kind want) {
    FunctionSymbol* f = get_fun(c, d);
    if (!f) return false;
    if (idx >= f->indices().size()) {
        to_ctx(c)->set_error(HELIX_IOB, "declaration parameter index out of bounds");
        return false;
    }
    Helix_parameter_kind k = Helix_get_decl_parameter_kind(c, d, idx);
    if (Helix_get_error_code(c) != HELIX_OK) return false;
    if (k != want) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "declaration parameter has a different kind");
        return false;
    }
    return true;
}

double HELIX_API Helix_get_decl_double_parameter(Helix_context c, Helix_func_decl d, unsigned idx) {
    HELIX_RESET_ERR_RET(c, 0.0);
    if (!check_param_kind(c, d, idx, HELIX_PARAMETER_DOUBLE)) return 0.0;
    return std::strtod(std::string(get_fun(c, d)->indices()[idx]).c_str(), nullptr);
}

Helix_string HELIX_API Helix_get_decl_rational_parameter(Helix_context c, Helix_func_decl d, unsigned idx) {
    HELIX_RESET_ERR_RET(c, "");
    if (!check_param_kind(c, d, idx, HELIX_PARAMETER_RATIONAL)) return "";
    return to_ctx(c)->mk_external_string(std::string(get_fun(c, d)->indices()[idx]));
}

Helix_sort HELIX_API Helix_get_decl_sort_parameter(Helix_context c, Helix_func_decl d, unsigned idx) {
    HELIX_RESET_ERR_RET(c, nullptr);
    (void)check_param_kind(c, d, idx, HELIX_PARAMETER_SORT);
    return nullptr;
}

Helix_ast HELIX_API Helix_get_decl_ast_parameter(Helix_context c, Helix_func_decl d, unsigned idx) {
    HELIX_RESET_ERR_RET(c, nullptr);
    (void)check_param_kind(c, d, idx, HELIX_PARAMETER_AST);
    return nullptr;
}

Helix_func_decl HELIX_API Helix_get_decl_func_decl_parameter(Helix_context c, Helix_func_decl d, unsigned idx) {
    HELIX_RESET_ERR_RET(c, nullptr);
    (void)check_param_kind(c, d, idx, HELIX_PARAMETER_FUNC_DECL);
    return nullptr;
}

void HELIX_API Helix_enable_trace(Helix_string tag) {
    if (!tag) return;
    std::lock_guard<std::mutex> lk(trace_mutex());
    trace_tags().insert(tag);
}

void HELIX_API Helix_disable_trace(Helix_string tag) {
    if (!tag) return;
    std::lock_guard<std::mutex> lk(trace_mutex());
    trace_tags().erase(tag);
}

// =========================================================================
// Quantifier elimination helpers
// =========================================================================

Helix_ast HELIX_API Helix_qe_lite(Helix_context c, Helix_ast_vector vars, Helix_ast body) {
    HELIX_RESET_ERR_RET(c, nullptr);
    auto* ctx = to_ctx(c);
    if (!vars) { ctx->set_error(HELIX_INVALID_ARG, "null variable vector"); return nullptr; }
    HELIX_API_TRY
        Term* b = get_term(c, body);
        if (!b) return nullptr;
        if (!b->sort()->is_bool_sort()) { ctx->set_error(HELIX_SORT_ERROR, "qe_lite body must be Boolean"); return nullptr; }
        auto* vv = to_ast_vec(vars);
        std::vector<Term*> remaining;
        for (ast_ref* ar : vv->items) {
            if (!ar || ar->kind != ast_kind_tag::Term || !is_uninterp_const(ar->term)) {
                ctx->set_error(HELIX_INVALID_ARG, "qe_lite variables must be uninterpreted constants");
                return nullptr;
            }
            remaining.push_back(ar->term);
        }
        Theory& th = ctx->theory();
        std::vector<Term*> conj;
        flatten_and(b, conj);
        bool progress = true;
        while (progress) {
            progress = false;
            for (size_t ci = 0; ci < conj.size() && !progress; ++ci) {
                Term* s = strip_annot(conj[ci]);
                Term* var = nullptr;
                Term* def = nullptr;
                auto is_rem = [&](Term* t) {
                    return std::find(remaining.begin(), remaining.end(), t) != remaining.end();
                };
                if (is_rem(s) && s->sort()->is_bool_sort()) {
                    var = s; def = th.true_term();
                } else if (s->is_application() && s->as_app()->function()->name() == smtlib::NOT &&
                           is_rem(strip_annot(s->as_app()->param(0)))) {
                    var = strip_annot(s->as_app()->param(0)); def = th.false_term();
                } else if (s->is_application() && s->as_app()->function()->name() == smtlib::EQUALS &&
                           s->as_app()->num_params() == 2) {
                    Term* l = strip_annot(s->as_app()->param(0));
                    Term* r = strip_annot(s->as_app()->param(1));
                    if (is_rem(l) && !contains_term(r, l) && r->free_vars().empty()) { var = l; def = r; }
                    else if (is_rem(r) && !contains_term(l, r) && l->free_vars().empty()) { var = r; def = l; }
                }
                if (!var) continue;
                std::unordered_map<Term*, Term*> m{{var, def}};
                std::vector<Term*> next;
                for (size_t cj = 0; cj < conj.size(); ++cj) {
                    if (cj == ci) continue;
                    next.push_back(replace_terms(th, conj[cj], m));
                }
                conj = std::move(next);
                remaining.erase(std::find(remaining.begin(), remaining.end(), var));
                progress = true;
            }
        }
        // Run exact linear real arithmetic elimination (NNF + Gaussian + Fourier-Motzkin)
        // on any remaining Real variables.
        Term* cur = mk_and_n(th, conj);
        if (!remaining.empty()) {
            std::vector<Term*> next_rem;
            cur = mbp::eliminate_lra_exists_consts(th, cur, remaining, next_rem);
            remaining = std::move(next_rem);
        }
        // Update `vars` in place with the variables that could not be eliminated.
        std::vector<ast_ref*> keep;
        for (ast_ref* ar : vv->items) {
            if (std::find(remaining.begin(), remaining.end(), ar->term) != remaining.end()) keep.push_back(ar);
            else if (ctx->user_ref_count()) ar->dec_ref();
        }
        vv->items = std::move(keep);
        return wrap(ctx, cur);
    HELIX_API_CATCH(c, nullptr)
}

static Helix_ast qe_project_with_map(Helix_context c, Helix_model m, unsigned num_bounds,
                                     Helix_app const bound[], Helix_ast body, Helix_ast_map map) {
    HELIX_RESET_ERR_RET(c, nullptr);
    auto* ctx = to_ctx(c);
    if (!m || !map || (num_bounds > 0 && !bound)) {
        ctx->set_error(HELIX_INVALID_ARG, "invalid qe_model_project arguments");
        return nullptr;
    }
    Helix_ast res = Helix_qe_model_project(c, m, num_bounds, bound, body);
    if (!res) return nullptr;
    HELIX_API_TRY
        Term* b = get_term(c, body);
        if (!b) return nullptr;
        std::vector<Term*> conj;
        flatten_and(b, conj);
        Theory& th = ctx->theory();
        std::vector<Term*> bvars;
        for (unsigned i = 0; i < num_bounds; ++i) {
            Term* v = get_term(c, Helix_app_to_ast(c, bound[i]));
            if (!v) return nullptr;
            bvars.push_back(v);
        }
        auto mentions_bound = [&](Term* t) {
            for (Term* v : bvars) {
                if (contains_term(t, v)) return true;
            }
            return false;
        };
        for (Term* v : bvars) {
            Term* witness = nullptr;
            // Prefer a defining top-level equality v = t (t free of projected variables) that
            // holds in the model; otherwise fall back to the model value of v.
            for (Term* cj : conj) {
                Term* s = strip_annot(cj);
                if (!s->is_application() || s->as_app()->function()->name() != smtlib::EQUALS ||
                    s->as_app()->num_params() != 2) {
                    continue;
                }
                Term* l = strip_annot(s->as_app()->param(0));
                Term* r = strip_annot(s->as_app()->param(1));
                Term* cand = (l == v) ? r : (r == v ? l : nullptr);
                if (!cand || mentions_bound(cand)) continue;
                Helix_ast eqv = nullptr;
                Helix_ast eq = of_ast_ref(ctx->wrap_term(th.mk_eq(v, cand)));
                if (Helix_model_eval(c, m, eq, true, &eqv) && eqv &&
                    get_term(c, eqv) == th.true_term()) {
                    witness = cand;
                    break;
                }
            }
            if (!witness) {
                Helix_ast val = nullptr;
                if (!Helix_model_eval(c, m, of_ast_ref(ctx->wrap_term(v)), true, &val) || !val) return nullptr;
                witness = get_term(c, val);
            }
            Helix_ast_map_insert(c, map, of_ast_ref(ctx->wrap_term(v)), of_ast_ref(ctx->wrap_term(witness)));
            if (Helix_get_error_code(c) != HELIX_OK) return nullptr;
        }
        return res;
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_qe_model_project_skolem(Helix_context c, Helix_model m,
                                                  unsigned num_bounds, Helix_app const bound[],
                                                  Helix_ast body, Helix_ast_map map) {
    return qe_project_with_map(c, m, num_bounds, bound, body, map);
}

Helix_ast HELIX_API Helix_qe_model_project_with_witness(Helix_context c, Helix_model m,
                                                        unsigned num_bounds, Helix_app const bound[],
                                                        Helix_ast body, Helix_ast_map map) {
    return qe_project_with_map(c, m, num_bounds, bound, body, map);
}

// =========================================================================
// Parameter descriptors
// =========================================================================

void HELIX_API Helix_param_descrs_inc_ref(Helix_context, Helix_param_descrs p) {
    if (p) to_pd(p)->inc_ref();
}

void HELIX_API Helix_param_descrs_dec_ref(Helix_context, Helix_param_descrs p) {
    if (p) to_pd(p)->dec_ref();
}

Helix_param_kind HELIX_API Helix_param_descrs_get_kind(Helix_context c, Helix_param_descrs p, Helix_symbol n) {
    HELIX_RESET_ERR_RET(c, HELIX_PK_INVALID);
    if (!p || !n) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null param_descrs or symbol"); return HELIX_PK_INVALID; }
    const param_descr_entry* e = find_descr(*to_pd(p), to_ctx(c)->symbol_name_str(to_sym(n)));
    return e ? e->kind : HELIX_PK_INVALID;
}

unsigned HELIX_API Helix_param_descrs_size(Helix_context c, Helix_param_descrs p) {
    HELIX_RESET_ERR_RET(c, 0);
    return p ? static_cast<unsigned>(to_pd(p)->entries.size()) : 0;
}

Helix_symbol HELIX_API Helix_param_descrs_get_name(Helix_context c, Helix_param_descrs p, unsigned i) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!p || i >= to_pd(p)->entries.size()) {
        to_ctx(c)->set_error(HELIX_IOB, "param_descrs index out of bounds");
        return nullptr;
    }
    HELIX_API_TRY
        return of_sym(to_ctx(c)->mk_string_symbol(to_pd(p)->entries[i].name));
    HELIX_API_CATCH(c, nullptr)
}

Helix_string HELIX_API Helix_param_descrs_get_documentation(Helix_context c, Helix_param_descrs p, Helix_symbol s) {
    HELIX_RESET_ERR_RET(c, "");
    if (!p || !s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null param_descrs or symbol"); return ""; }
    HELIX_API_TRY
        const param_descr_entry* e = find_descr(*to_pd(p), to_ctx(c)->symbol_name_str(to_sym(s)));
        if (!e) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "unknown parameter"); return ""; }
        return to_ctx(c)->mk_external_string(e->doc);
    HELIX_API_CATCH(c, "")
}

Helix_string HELIX_API Helix_param_descrs_to_string(Helix_context c, Helix_param_descrs p) {
    HELIX_RESET_ERR_RET(c, "");
    if (!p) return "";
    HELIX_API_TRY
        std::ostringstream os;
        os << "(";
        bool first = true;
        for (const auto& e : to_pd(p)->entries) {
            if (!first) os << ", ";
            first = false;
            os << e.name;
        }
        os << ")";
        return to_ctx(c)->mk_external_string(os.str());
    HELIX_API_CATCH(c, "")
}

void HELIX_API Helix_params_validate(Helix_context c, Helix_params p, Helix_param_descrs d) {
    HELIX_RESET_ERR(c);
    if (!p || !d) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null params or param_descrs"); return; }
    HELIX_API_TRY
        (void)validate_params(to_ctx(c), to_params(p)->entries, *to_pd(d));
    HELIX_API_CATCH_VOID(c)
}

Helix_param_descrs HELIX_API Helix_solver_get_param_descrs(Helix_context c, Helix_solver s) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return nullptr; }
    HELIX_API_TRY
        return of_pd(mk_solver_param_descrs(to_ctx(c)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_param_descrs HELIX_API Helix_simplify_get_param_descrs(Helix_context c) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        return of_pd(mk_simplify_param_descrs(to_ctx(c)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_param_descrs HELIX_API Helix_get_global_param_descrs(Helix_context c) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        return of_pd(mk_solver_param_descrs(to_ctx(c)));
    HELIX_API_CATCH(c, nullptr)
}

// =========================================================================
// Solver extensions
// =========================================================================

Helix_solver HELIX_API Helix_mk_simple_solver(Helix_context c) {
    return Helix_mk_solver(c);
}

Helix_lbool HELIX_API Helix_solver_get_consequences(Helix_context c, Helix_solver s,
                                                    Helix_ast_vector assumptions,
                                                    Helix_ast_vector variables,
                                                    Helix_ast_vector consequences) {
    HELIX_RESET_ERR_RET(c, HELIX_L_UNDEF);
    auto* ctx = to_ctx(c);
    if (!s || !assumptions || !variables || !consequences) {
        ctx->set_error(HELIX_INVALID_ARG, "invalid get_consequences arguments");
        return HELIX_L_UNDEF;
    }
    HELIX_API_TRY
        auto* sr = to_solver(s);
        if (sr->is_pp()) {
            ctx->set_error(HELIX_INVALID_USAGE, "consequences are not supported by tactic solvers");
            return HELIX_L_UNDEF;
        }
        HelixSolver& hs = *sr->solver;
        std::vector<Term*> ctx_as;
        for (ast_ref* ar : to_ast_vec(assumptions)->items) {
            if (!ar || ar->kind != ast_kind_tag::Term || !ar->term->sort()->is_bool_sort()) {
                ctx->set_error(HELIX_INVALID_ARG, "assumptions must be Boolean terms");
                return HELIX_L_UNDEF;
            }
            ctx_as.push_back(ar->term);
        }
        std::vector<Term*> vars;
        for (ast_ref* ar : to_ast_vec(variables)->items) {
            if (!ar || ar->kind != ast_kind_tag::Term) {
                ctx->set_error(HELIX_INVALID_ARG, "variables must be terms");
                return HELIX_L_UNDEF;
            }
            vars.push_back(ar->term);
        }
        std::vector<Term*> as;
        as.reserve(ctx_as.size());
        for (Term* a : ctx_as) {
            ensure_rec_axioms(ctx, sr, a);
            as.push_back(ctx_to_solver_term(ctx, sr, a));
        }
        std::vector<Term*> svars;
        svars.reserve(vars.size());
        for (Term* v : vars) {
            ensure_rec_axioms(ctx, sr, v);
            svars.push_back(ctx_to_solver_term(ctx, sr, v));
        }
        ++sr->model_epoch;
        std::vector<Term*> solver_conseq;
        LBool r = hs.get_consequences(as, svars, solver_conseq);
        ++sr->model_epoch;
        if (r != LBool::SAT) return of_lbool(r);
        auto* cv = to_ast_vec(consequences);
        for (Term* t : solver_conseq) {
            Term* ct = solver_to_ctx_term(ctx, sr, t);
            ast_ref* ar = ctx->wrap_term(ct);
            if (ctx->user_ref_count()) ar->inc_ref();
            cv->items.push_back(ar);
        }
        return HELIX_L_TRUE;
    HELIX_API_CATCH(c, HELIX_L_UNDEF)
}

Helix_ast_vector HELIX_API Helix_solver_cube(Helix_context c, Helix_solver s, Helix_ast_vector vars,
                                             unsigned backtrack_level) {
    HELIX_RESET_ERR_RET(c, nullptr);
    auto* ctx = to_ctx(c);
    if (!s) { ctx->set_error(HELIX_INVALID_ARG, "null solver"); return nullptr; }
    HELIX_API_TRY
        auto* sr = to_solver(s);
        if (sr->is_pp()) {
            ctx->set_error(HELIX_INVALID_USAGE, "cubing is not supported by tactic solvers");
            return nullptr;
        }
        HelixSolver& hs = *sr->solver;
        Theory& th = ctx->theory();
        auto false_cube = [&]() {
            sr->cube_active = false;
            return of_ast_vec(wrap_term_vec(ctx, {th.false_term()}));
        };
        size_t sig_n = hs.get_assertions().size();
        unsigned sig_l = hs.stack_level();
        if (!sr->cube_active || sr->cube_sig_assertions != sig_n || sr->cube_sig_level != sig_l) {
            sr->cube_active = false;
            sr->cube_queue.clear();
            sr->cube_pos = 0;
            ++sr->model_epoch;

            std::vector<Term*> solver_vars;
            if (vars) {
                std::unordered_set<Term*> seen;
                for (ast_ref* ar : to_ast_vec(vars)->items) {
                    if (ar && ar->kind == ast_kind_tag::Term &&
                        ar->term->sort()->real_sort()->is_bool_sort() && seen.insert(ar->term).second) {
                        ensure_rec_axioms(ctx, sr, ar->term);
                        solver_vars.push_back(ctx_to_solver_term(ctx, sr, ar->term));
                    }
                }
            }

            // White-box lookahead cubing on Core DPLLEngine (Z3 smt_lookahead equivalent)
            std::vector<std::vector<Term*>> raw_cubes;
            std::vector<Term*> split_vars;
            auto wb = hs.generate_cubes(solver_vars, backtrack_level, raw_cubes, &split_vars);
            if (wb.has_value()) {
                if (!*wb || raw_cubes.empty()) return false_cube();
                sr->cube_queue.reserve(raw_cubes.size());
                for (const auto& rc : raw_cubes) {
                    std::vector<Term*> cc;
                    cc.reserve(rc.size());
                    for (Term* t : rc) cc.push_back(solver_to_ctx_term(ctx, sr, t));
                    sr->cube_queue.push_back(std::move(cc));
                }
                if (vars && to_ast_vec(vars)->items.empty() && !split_vars.empty()) {
                    auto* vr = to_ast_vec(vars);
                    for (Term* sv : split_vars) {
                        Term* csv = solver_to_ctx_term(ctx, sr, sv);
                        ast_ref* ar = ctx->wrap_term(csv);
                        if (ctx->user_ref_count()) ar->inc_ref();
                        vr->items.push_back(ar);
                    }
                }
                sr->cube_active = true;
                sr->cube_sig_assertions = sig_n;
                sr->cube_sig_level = sig_l;
            } else {
                // Fallback for non-Core backends (e.g. FastBV / FP)
                LBool r0 = hs.check_sat();
                if (r0 == LBool::UNSAT) return false_cube();
                std::vector<Term*> split;
                std::unordered_set<Term*> seen;
                if (vars) {
                    for (ast_ref* ar : to_ast_vec(vars)->items) {
                        if (ar && ar->kind == ast_kind_tag::Term && is_uninterp_const(ar->term) &&
                            ar->term->sort()->is_bool_sort() && seen.insert(ar->term).second) {
                            split.push_back(ar->term);
                        }
                    }
                }
                if (split.empty()) {
                    for (Term* a : solver_assertions_ctx(ctx, sr)) collect_bool_consts(a, split, seen);
                    std::stable_sort(split.begin(), split.end(), [](Term* x, Term* y) {
                        return x->as_app()->function()->name() < y->as_app()->function()->name();
                    });
                }
                unsigned depth_cap = (backtrack_level == UINT_MAX) ? 3u : std::min(backtrack_level, 3u);
                size_t d = std::min<size_t>(split.size(), depth_cap);
                if (d == 0) {
                    sr->cube_queue.push_back({});
                } else {
                    for (size_t mask = 0; mask < (size_t{1} << d); ++mask) {
                        std::vector<Term*> cube;
                        std::vector<Term*> scube;
                        for (size_t i = 0; i < d; ++i) {
                            Term* l = ((mask >> i) & 1u) ? th.mk_not(split[i]) : split[i];
                            cube.push_back(l);
                            scube.push_back(ctx_to_solver_term(ctx, sr, l));
                        }
                        if (hs.check_sat_assuming(scube) == LBool::UNSAT) continue;
                        sr->cube_queue.push_back(std::move(cube));
                    }
                    if (sr->cube_queue.empty()) return false_cube();
                }
                sr->cube_active = true;
                sr->cube_sig_assertions = sig_n;
                sr->cube_sig_level = sig_l;
            }
        }
        if (sr->cube_pos < sr->cube_queue.size()) {
            const auto& cube = sr->cube_queue[sr->cube_pos++];
            return of_ast_vec(wrap_term_vec(ctx, cube));
        }
        return false_cube();
    HELIX_API_CATCH(c, nullptr)
}

Helix_string HELIX_API Helix_solver_to_dimacs_string(Helix_context c, Helix_solver s, bool include_names) {
    HELIX_RESET_ERR_RET(c, "");
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return ""; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        return ctx->mk_external_string(formulas_to_dimacs(ctx, solver_assertions_ctx(ctx, to_solver(s)), include_names));
    HELIX_API_CATCH(c, "")
}

void HELIX_API Helix_solver_set_initial_value(Helix_context c, Helix_solver s, Helix_ast v, Helix_ast val) {
    HELIX_RESET_ERR(c);
    auto* ctx = to_ctx(c);
    if (!s) { ctx->set_error(HELIX_INVALID_ARG, "null solver"); return; }
    HELIX_API_TRY
        Term* tv = get_term(c, v);
        Term* tval = get_term(c, val);
        if (!tv || !tval) return;
        if (!tv->sort()->real_sort()->equals_sort(tval->sort()->real_sort())) {
            ctx->set_error(HELIX_SORT_ERROR, "initial value sort does not match variable sort");
            return;
        }
        Term* sval = strip_annot(tval);
        if (!sval->is_constant() && sval != ctx->theory().true_term() && sval != ctx->theory().false_term() &&
            !(sval->is_application() && sval->as_app()->function()->is_constructor())) {
            ctx->set_error(HELIX_INVALID_ARG, "initial value must be a value (numeral, Boolean or constructor term)");
            return;
        }
        auto* sr = to_solver(s);
        sr->solver->set_initial_value(ctx_to_solver_term(ctx, sr, tv), ctx_to_solver_term(ctx, sr, tval));
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_solver_prefer(Helix_context c, Helix_solver s, Helix_ast formula) {
    HELIX_RESET_ERR(c);
    auto* ctx = to_ctx(c);
    if (!s) { ctx->set_error(HELIX_INVALID_ARG, "null solver"); return; }
    HELIX_API_TRY
        Term* tf = get_term(c, formula);
        if (!tf) return;
        if (!tf->sort()->real_sort()->is_bool_sort()) {
            ctx->set_error(HELIX_SORT_ERROR, "prefer requires a Boolean formula");
            return;
        }
        auto* sr = to_solver(s);
        sr->solver->prefer(ctx_to_solver_term(ctx, sr, tf));
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_solver_reset_preferences(Helix_context c, Helix_solver s) {
    HELIX_RESET_ERR(c);
    auto* ctx = to_ctx(c);
    if (!s) { ctx->set_error(HELIX_INVALID_ARG, "null solver"); return; }
    HELIX_API_TRY
        auto* sr = to_solver(s);
        sr->solver->reset_preferences();
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_solver_solve_for(Helix_context c, Helix_solver s, Helix_ast_vector variables,
                                      Helix_ast_vector terms, Helix_ast_vector guards) {
    HELIX_RESET_ERR(c);
    auto* ctx = to_ctx(c);
    if (!s || !variables || !terms || !guards) {
        ctx->set_error(HELIX_INVALID_ARG, "invalid solve_for arguments");
        return;
    }
    HELIX_API_TRY
        auto* sr = to_solver(s);
        Theory& th = ctx->theory();
        struct Eq {
            LinForm f;
            Sort* sort;
            bool used = false;
        };
        std::vector<Eq> eqs;
        for (Term* a : solver_assertions_ctx(ctx, sr)) {
            std::vector<Term*> conj;
            flatten_and(a, conj);
            for (Term* cj : conj) {
                Term* sj = strip_annot(cj);
                if (!sj->is_application() || sj->as_app()->function()->name() != smtlib::EQUALS ||
                    sj->as_app()->num_params() != 2) {
                    continue;
                }
                Term* l = sj->as_app()->param(0);
                Term* r = sj->as_app()->param(1);
                Sort* so = l->sort()->real_sort();
                if (!so->is_numeric_sort()) continue;
                Eq e;
                e.sort = so;
                linearize(l, Rational::value_of(1), e.f);
                linearize(r, Rational::value_of(-1), e.f);
                if (!e.f.coeffs.empty()) eqs.push_back(std::move(e));
            }
        }
        std::vector<Term*> req;
        for (ast_ref* ar : to_ast_vec(variables)->items) {
            if (!ar || ar->kind != ast_kind_tag::Term) {
                ctx->set_error(HELIX_INVALID_ARG, "solve_for variables must be terms");
                return;
            }
            req.push_back(ar->term);
        }
        std::vector<std::pair<Term*, Term*>> sols;
        for (Term* v : req) {
            Eq* pick = nullptr;
            for (auto& e : eqs) {
                if (e.used) continue;
                auto it = e.f.coeffs.find(v);
                if (it == e.f.coeffs.end()) continue;
                if (e.sort->is_int_sort() && !(it->second.is_one() || it->second.is_mone())) continue;
                pick = &e;
                break;
            }
            if (!pick) continue;
            Rational a = pick->f.coeffs[v];
            // v = -(1/a) * (rest + cst)
            LinForm sol;
            Rational k = a.inverse().negate();
            for (const auto& [atom, cf] : pick->f.coeffs) {
                if (atom != v) add_lin(sol, atom, cf * k);
            }
            sol.cst = pick->f.cst * k;
            pick->used = true;
            // Eliminate v from the other unused equations.
            for (auto& e : eqs) {
                if (e.used) continue;
                auto it = e.f.coeffs.find(v);
                if (it == e.f.coeffs.end()) continue;
                Rational b = it->second;
                Rational factor = b.div(a).negate();
                if (e.sort->is_int_sort() && !factor.is_integral()) continue;
                for (const auto& [atom, cf] : pick->f.coeffs) add_lin(e.f, atom, cf * factor);
                e.f.cst = e.f.cst + pick->f.cst * factor;
            }
            sols.emplace_back(v, lin_to_term(th, pick->sort, sol));
        }
        // Back-substitute in reverse order so earlier solutions are also expressed purely
        // in terms of unsolved parameters (closed triangular form).
        for (size_t i = sols.size(); i > 0; --i) {
            std::unordered_map<Term*, Term*> sub{{sols[i - 1].first, sols[i - 1].second}};
            for (size_t j = 0; j + 1 < i; ++j) {
                sols[j].second = replace_terms(th, sols[j].second, sub);
            }
        }
        auto fill = [&](Helix_ast_vector vec, const std::vector<Term*>& items) {
            auto* vr = to_ast_vec(vec);
            if (ctx->user_ref_count()) {
                for (ast_ref* ar : vr->items) if (ar) ar->dec_ref();
            }
            vr->items.clear();
            for (Term* t : items) {
                ast_ref* ar = ctx->wrap_term(t);
                if (ctx->user_ref_count()) ar->inc_ref();
                vr->items.push_back(ar);
            }
        };
        std::vector<Term*> ov, ot, og;
        for (const auto& [v, t] : sols) {
            ov.push_back(v);
            ot.push_back(t);
            og.push_back(th.true_term());
        }
        fill(variables, ov);
        fill(terms, ot);
        fill(guards, og);
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_solver_import_model_converter(Helix_context c, Helix_solver src, Helix_solver dst) {
    HELIX_RESET_ERR(c);
    if (!src || !dst) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return; }
    auto* s = to_solver(src);
    auto* d = to_solver(dst);
    if (&s->ctx() != &d->ctx() || &s->ctx() != to_ctx(c)) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "solvers belong to different contexts");
        return;
    }
    // Helix solvers only change the vocabulary through tactic eliminations; import
    // them so that models of `dst` are extended with the eliminated constants of `src`.
    model_converter_defs mc = s->imported_mc;
    mc.insert(mc.end(), s->pp_mc.begin(), s->pp_mc.end());
    d->imported_mc = std::move(mc);
}

// =========================================================================
// Special Relations (Z3-compatible order & transitive-closure relations)
// =========================================================================

Helix_func_decl HELIX_API Helix_mk_linear_order(Helix_context c, Helix_sort a, unsigned id) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Sort* s = get_sort(c, a);
        if (!s) return nullptr;
        FunctionSymbol* f = ctx->theory().mk_special_relation(
            Theory::SpecialRelationKind::LinearOrder, s, id);
        return of_fun_ref(ctx->wrap_fun(f));
    HELIX_API_CATCH(c, nullptr)
}

Helix_func_decl HELIX_API Helix_mk_partial_order(Helix_context c, Helix_sort a, unsigned id) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Sort* s = get_sort(c, a);
        if (!s) return nullptr;
        FunctionSymbol* f = ctx->theory().mk_special_relation(
            Theory::SpecialRelationKind::PartialOrder, s, id);
        return of_fun_ref(ctx->wrap_fun(f));
    HELIX_API_CATCH(c, nullptr)
}

Helix_func_decl HELIX_API Helix_mk_piecewise_linear_order(Helix_context c, Helix_sort a, unsigned id) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Sort* s = get_sort(c, a);
        if (!s) return nullptr;
        FunctionSymbol* f = ctx->theory().mk_special_relation(
            Theory::SpecialRelationKind::PiecewiseLinearOrder, s, id);
        return of_fun_ref(ctx->wrap_fun(f));
    HELIX_API_CATCH(c, nullptr)
}

Helix_func_decl HELIX_API Helix_mk_tree_order(Helix_context c, Helix_sort a, unsigned id) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Sort* s = get_sort(c, a);
        if (!s) return nullptr;
        FunctionSymbol* f = ctx->theory().mk_special_relation(
            Theory::SpecialRelationKind::TreeOrder, s, id);
        return of_fun_ref(ctx->wrap_fun(f));
    HELIX_API_CATCH(c, nullptr)
}

Helix_func_decl HELIX_API Helix_mk_transitive_closure(Helix_context c, Helix_func_decl f) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        FunctionSymbol* base = get_fun(c, f);
        if (!base) return nullptr;
        if (base->num_params() != 2 ||
            !base->param_sorts()[0]->real_sort()->equals_sort(base->param_sorts()[1]->real_sort()) ||
            !base->return_sort()->real_sort()->is_bool_sort()) {
            ctx->set_error(HELIX_SORT_ERROR,
                           "transitive_closure expects a binary Boolean relation (S, S) -> Bool");
            return nullptr;
        }
        FunctionSymbol* tc = ctx->theory().mk_transitive_closure(base);
        return of_fun_ref(ctx->wrap_fun(tc));
    HELIX_API_CATCH(c, nullptr)
}

} // extern "C"
