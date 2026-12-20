#include "theory/ff/ff_solver.hpp"
#include "logic/exceptions.hpp"
#include "logic/smtlib_constants.hpp"
#include "sat/sat_solver_factory.hpp"

#include <algorithm>
#include <random>
#include <unordered_set>

namespace helix::ff {

namespace {

constexpr int kMaxInlineDepth = 256;
constexpr size_t kMaxEncodePolyTerms = 16384;
constexpr size_t kMaxSubstPolyTerms = 256;
constexpr size_t kMaxSubstReplTerms = 24;
constexpr size_t kMaxUniRoots = 64;
constexpr size_t kMaxSearchNodes = 16384;
constexpr int kMaxSearchDepth = 96;
constexpr uint64_t kMaxSmallFieldEnum = 257;

struct LimitExceeded {};
struct UnsupportedForm {};

int sat_terminate_cb(void* state) {
    auto* req = static_cast<TerminationRequest*>(state);
    return (req && req->is_termination_requested()) ? 1 : 0;
}

bool contains_sort_disallowed(const Sort* s, std::unordered_set<const Sort*>& seen, bool& saw_ff) {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    if (!seen.insert(rs).second) return false;
    if (rs->is_finite_field_sort()) {
        saw_ff = true;
        return false;
    }
    if (rs->is_bool_sort()) return false;
    if (rs->is_int_sort() || rs->is_real_sort() || rs->is_bitvec_sort() ||
        rs->is_array_sort() || rs->is_datatype_sort()) {
        return true;
    }
    // Uninterpreted / string / other sorts
    return true;
}

struct PrimeContext {
    BigInt prime;
    Sort* sort = nullptr;
    uint32_t next_var_id = 0;
    std::unordered_map<const Term*, uint32_t> term_to_var;
    std::unordered_map<std::string, int32_t> eq_atom_map;
    struct EqAtom {
        int32_t sat_var = 0;
        FfPoly poly;
    };
    std::vector<EqAtom> eq_atoms;
};

struct TaggedConstraint {
    FfPoly poly;
    ReasonSet reasons;
};

enum class AlgStatus : uint8_t {
    SAT,
    UNSAT,
    UNKNOWN,
};

struct AlgResult {
    AlgStatus status = AlgStatus::UNKNOWN;
    std::unordered_map<uint32_t, BigInt> env;
    ReasonSet conflict;
};

ReasonSet union_all_reasons(const std::vector<TaggedConstraint>& eqs,
                            const std::vector<TaggedConstraint>& diseqs,
                            size_t max_entries = 128) {
    ReasonSet r;
    for (const auto& c : eqs) r = ReasonSet::merge(r, c.reasons, max_entries);
    for (const auto& c : diseqs) r = ReasonSet::merge(r, c.reasons, max_entries);
    return r;
}

AlgResult solve_prime_rec(const BigInt& p,
                          uint32_t num_orig_vars,
                          std::vector<TaggedConstraint> eqs,
                          std::vector<TaggedConstraint> diseqs,
                          std::mt19937_64& rng,
                          size_t& nodes_left,
                          int depth,
                          bool tried_gb_grevlex,
                          bool tried_gb_lex,
                          TerminationRequest* term_req) {
    AlgResult out;
    if (term_req && term_req->is_termination_requested()) {
        out.status = AlgStatus::UNKNOWN;
        return out;
    }
    if (nodes_left == 0 || depth > kMaxSearchDepth) {
        out.status = AlgStatus::UNKNOWN;
        return out;
    }
    --nodes_left;

    // Back-substitution stack for eliminated variables: var -> replacement poly
    std::vector<std::pair<uint32_t, FfPoly>> subst_stack;
    auto apply_back_subst = [&](std::unordered_map<uint32_t, BigInt>& env) {
        for (size_t i = subst_stack.size(); i > 0; --i) {
            const auto& [var, repl] = subst_stack[i - 1];
            auto val = repl.eval(env, p);
            env[var] = val ? *val : BigInt::zero();
        }
    };

    auto substitute_var_everywhere = [&](uint32_t var, const FfPoly& repl,
                                         const ReasonSet& src_reasons,
                                         bool allow_poly_repl) -> bool {
        if (!allow_poly_repl && !repl.is_const()) return false;
        std::vector<TaggedConstraint> next_eqs;
        next_eqs.reserve(eqs.size());
        std::vector<TaggedConstraint> next_diseqs;
        next_diseqs.reserve(diseqs.size());
        for (const auto& e : eqs) {
            if (e.poly.max_deg_of(var) == 0) {
                next_eqs.push_back(e);
                continue;
            }
            auto np = e.poly.substitute_poly(var, repl, p, kMaxSubstPolyTerms);
            if (!np) return false;
            next_eqs.push_back(TaggedConstraint{std::move(*np), ReasonSet::merge(e.reasons, src_reasons)});
        }
        for (const auto& d : diseqs) {
            if (d.poly.max_deg_of(var) == 0) {
                next_diseqs.push_back(d);
                continue;
            }
            auto np = d.poly.substitute_poly(var, repl, p, kMaxSubstPolyTerms);
            if (!np) return false;
            next_diseqs.push_back(TaggedConstraint{std::move(*np), ReasonSet::merge(d.reasons, src_reasons)});
        }
        eqs = std::move(next_eqs);
        diseqs = std::move(next_diseqs);
        subst_stack.emplace_back(var, repl);
        return true;
    };

    // Fixed-point simplification loop: constant checks, linear elimination, univariate root finding.
    std::optional<uint32_t> best_uni_var;
    std::vector<BigInt> best_uni_roots;
    ReasonSet best_uni_reasons;
    bool uni_truncated = false;

    while (true) {
        if (term_req && term_req->is_termination_requested()) {
            out.status = AlgStatus::UNKNOWN;
            return out;
        }
        bool changed = false;

        // 1. Prune zeros / detect contradictions in eqs and diseqs.
        {
            std::vector<TaggedConstraint> clean_eqs;
            clean_eqs.reserve(eqs.size());
            std::unordered_map<std::string, size_t> seen_eq;
            for (auto& e : eqs) {
                if (e.poly.is_zero()) continue;
                if (e.poly.is_nonzero_const()) {
                    out.status = AlgStatus::UNSAT;
                    out.conflict = std::move(e.reasons);
                    return out;
                }
                e.poly.make_monic(p);
                std::string k = e.poly.canonical_key();
                if (seen_eq.find(k) == seen_eq.end()) {
                    seen_eq.emplace(std::move(k), clean_eqs.size());
                    clean_eqs.push_back(std::move(e));
                }
            }
            eqs = std::move(clean_eqs);
        }
        {
            std::vector<TaggedConstraint> clean_diseqs;
            clean_diseqs.reserve(diseqs.size());
            std::unordered_set<std::string> seen_d;
            for (auto& d : diseqs) {
                if (d.poly.is_zero()) {
                    out.status = AlgStatus::UNSAT;
                    out.conflict = std::move(d.reasons);
                    return out;
                }
                if (d.poly.is_nonzero_const()) continue;
                d.poly.make_monic(p);
                std::string k = d.poly.canonical_key();
                if (seen_d.insert(std::move(k)).second) {
                    clean_diseqs.push_back(std::move(d));
                }
            }
            diseqs = std::move(clean_diseqs);
        }

        // 2. Check for constant assignment c*x + d = 0 first, then small linear substitution.
        int best_lin_eq = -1;
        uint32_t best_lin_var = 0;
        FfPoly best_lin_repl;
        size_t best_lin_score = kMaxSubstReplTerms + 1;
        std::vector<uint32_t> vars;

        for (size_t i = 0; i < eqs.size(); ++i) {
            eqs[i].poly.collect_vars(vars);
            for (uint32_t v : vars) {
                BigInt coeff;
                FfPoly rest;
                if (eqs[i].poly.is_linear_in_var(v, coeff, rest, p)) {
                    size_t score = rest.num_terms();
                    if (score < best_lin_score) {
                        BigInt inv;
                        if (!ff_try_inv(coeff, p, inv)) continue;
                        FfPoly repl = rest.scale(ff_neg(inv, p), p);
                        best_lin_eq = static_cast<int>(i);
                        best_lin_var = v;
                        best_lin_repl = std::move(repl);
                        best_lin_score = score;
                        if (score == 0) break;
                    }
                }
            }
            if (best_lin_score == 0) break;
        }

        if (best_lin_eq >= 0) {
            ReasonSet r = eqs[static_cast<size_t>(best_lin_eq)].reasons;
            bool allow_poly = (best_lin_score <= kMaxSubstReplTerms);
            // Save snapshot in case poly substitution hits term cap
            auto saved_eqs = eqs;
            auto saved_diseqs = diseqs;
            size_t saved_subst = subst_stack.size();
            eqs.erase(eqs.begin() + best_lin_eq);
            if (substitute_var_everywhere(best_lin_var, best_lin_repl, r, allow_poly)) {
                tried_gb_grevlex = false;
                tried_gb_lex = false;
                changed = true;
            } else {
                eqs = std::move(saved_eqs);
                diseqs = std::move(saved_diseqs);
                subst_stack.resize(saved_subst);
            }
        }
        if (changed) continue;

        // 3. Scan univariate equations: find exact F_p roots (0 => UNSAT, 1 => propagate, >1 => branch candidate).
        best_uni_var.reset();
        best_uni_roots.clear();
        best_uni_reasons = ReasonSet{};
        uni_truncated = false;

        for (size_t i = 0; i < eqs.size(); ++i) {
            auto sv = eqs[i].poly.single_var();
            if (!sv) continue;
            uint32_t v = *sv;
            FfUniPoly uni = eqs[i].poly.to_univariate(v);
            bool truncated = false;
            std::vector<BigInt> roots = FfUniPoly::distinct_roots(uni, p, rng, kMaxUniRoots, truncated, term_req);
            if (truncated) {
                uni_truncated = true;
                continue;
            }
            if (roots.empty()) {
                out.status = AlgStatus::UNSAT;
                out.conflict = eqs[i].reasons;
                return out;
            }
            if (roots.size() == 1) {
                ReasonSet r = eqs[i].reasons;
                FfPoly repl = FfPoly::constant(roots[0], p, eqs[i].poly.order());
                eqs.erase(eqs.begin() + static_cast<ptrdiff_t>(i));
                substitute_var_everywhere(v, repl, r, false);
                tried_gb_grevlex = false;
                tried_gb_lex = false;
                changed = true;
                break;
            }
            if (!best_uni_var || roots.size() < best_uni_roots.size()) {
                best_uni_var = v;
                best_uni_roots = std::move(roots);
                best_uni_reasons = eqs[i].reasons;
            }
        }
        if (changed) continue;
        break;
    }

    // Base case 1: all equalities and disequalities satisfied!
    if (eqs.empty() && diseqs.empty()) {
        out.status = AlgStatus::SAT;
        apply_back_subst(out.env);
        return out;
    }

    // Base case 2: no equalities left, only disequalities q_j != 0.
    if (eqs.empty() && !diseqs.empty()) {
        // Compute total degree sum to check if a non-zero point is guaranteed by Schwarz-Zippel.
        uint64_t deg_sum = 0;
        std::vector<uint32_t> dvars;
        std::unordered_set<uint32_t> var_set;
        for (const auto& d : diseqs) {
            deg_sum += d.poly.total_deg();
            d.poly.collect_vars(dvars);
            for (uint32_t v : dvars) var_set.insert(v);
        }
        std::vector<uint32_t> all_dvars(var_set.begin(), var_set.end());
        std::sort(all_dvars.begin(), all_dvars.end());

        // Fast randomized witness search for fields large enough.
        if (p > BigInt(deg_sum)) {
            auto random_val = [&]() -> BigInt {
                if (p <= BigInt(std::numeric_limits<uint64_t>::max())) {
                    return BigInt(rng() % p.to_u64());
                }
                size_t nbits = mpz_sizeinbase(p.raw(), 2);
                size_t nlimbs = (nbits + 63) / 64;
                BigInt r = BigInt::zero();
                for (size_t i = 0; i < nlimbs; ++i) r = (r << 64) + BigInt(rng());
                return ff_norm(r, p);
            };
            for (int trial = 0; trial < 64; ++trial) {
                std::unordered_map<uint32_t, BigInt> cand;
                for (uint32_t v : all_dvars) {
                    cand[v] = (trial == 0) ? BigInt::zero() : (trial == 1 ? BigInt::one() : random_val());
                }
                bool ok = true;
                for (const auto& d : diseqs) {
                    auto ev = d.poly.eval(cand, p);
                    if (!ev || ev->is_zero()) { ok = false; break; }
                }
                if (ok) {
                    out.status = AlgStatus::SAT;
                    out.env = std::move(cand);
                    apply_back_subst(out.env);
                    return out;
                }
            }
        }

        // Exact small-field branching on the first variable of diseqs[0].
        if (!all_dvars.empty() && p <= BigInt(kMaxSmallFieldEnum)) {
            uint32_t bv = all_dvars[0];
            uint64_t pv = p.to_u64();
            ReasonSet combined_conflict;
            bool saw_unknown = false;
            for (uint64_t val = 0; val < pv; ++val) {
                auto sub_diseqs = diseqs;
                for (auto& d : sub_diseqs) d.poly = d.poly.substitute_const(bv, BigInt(val), p);
                AlgResult sub = solve_prime_rec(p, num_orig_vars, {}, std::move(sub_diseqs),
                                                rng, nodes_left, depth + 1, true, true, term_req);
                if (sub.status == AlgStatus::SAT) {
                    sub.env[bv] = BigInt(val);
                    apply_back_subst(sub.env);
                    return sub;
                }
                if (sub.status == AlgStatus::UNKNOWN) saw_unknown = true;
                else combined_conflict = ReasonSet::merge(combined_conflict, sub.conflict);
            }
            if (saw_unknown) {
                out.status = AlgStatus::UNKNOWN;
                return out;
            }
            out.status = AlgStatus::UNSAT;
            out.conflict = std::move(combined_conflict);
            return out;
        }
        out.status = AlgStatus::UNKNOWN;
        return out;
    }

    // Base case 3: zero-divisor split on a single-term monomial equation c * x_1^e_1 * ... * x_k^e_k = 0.
    // Over a field, a product equals 0 iff at least one factor equals 0 (exact even for 255-bit primes).
    {
        int mono_eq_idx = -1;
        std::vector<uint32_t> mono_vars;
        for (size_t i = 0; i < eqs.size(); ++i) {
            if (eqs[i].poly.num_terms() == 1 && !eqs[i].poly.lm().is_one()) {
                std::vector<uint32_t> mv;
                eqs[i].poly.collect_vars(mv);
                if (mono_eq_idx < 0 || mv.size() < mono_vars.size()) {
                    mono_eq_idx = static_cast<int>(i);
                    mono_vars = std::move(mv);
                }
            }
        }
        if (mono_eq_idx >= 0 && !mono_vars.empty()) {
            ReasonSet mr = eqs[static_cast<size_t>(mono_eq_idx)].reasons;
            ReasonSet combined_conflict = mr;
            bool saw_unknown = false;
            for (uint32_t mv : mono_vars) {
                auto sub_eqs = eqs;
                auto sub_diseqs = diseqs;
                sub_eqs.erase(sub_eqs.begin() + mono_eq_idx);
                sub_eqs.push_back(TaggedConstraint{FfPoly::variable(mv, p), mr});
                AlgResult sub = solve_prime_rec(p, num_orig_vars, std::move(sub_eqs), std::move(sub_diseqs),
                                                rng, nodes_left, depth + 1, false, false, term_req);
                if (sub.status == AlgStatus::SAT) {
                    sub.env[mv] = BigInt::zero();
                    apply_back_subst(sub.env);
                    return sub;
                }
                if (sub.status == AlgStatus::UNKNOWN) saw_unknown = true;
                else combined_conflict = ReasonSet::merge(combined_conflict, sub.conflict);
            }
            if (saw_unknown) {
                out.status = AlgStatus::UNKNOWN;
                return out;
            }
            out.status = AlgStatus::UNSAT;
            out.conflict = std::move(combined_conflict);
            return out;
        }
    }

    // Branch on the smallest univariate root set if available.
    if (best_uni_var && !best_uni_roots.empty()) {
        uint32_t bv = *best_uni_var;
        ReasonSet combined_conflict = best_uni_reasons;
        bool saw_unknown = false;
        for (const BigInt& root : best_uni_roots) {
            auto sub_eqs = eqs;
            auto sub_diseqs = diseqs;
            FfPoly assign_p = FfPoly::variable(bv, p).sub(FfPoly::constant(root, p), p);
            sub_eqs.push_back(TaggedConstraint{std::move(assign_p), best_uni_reasons});
            AlgResult sub = solve_prime_rec(p, num_orig_vars, std::move(sub_eqs), std::move(sub_diseqs),
                                            rng, nodes_left, depth + 1, false, false, term_req);
            if (sub.status == AlgStatus::SAT) {
                sub.env[bv] = root;
                apply_back_subst(sub.env);
                return sub;
            }
            if (sub.status == AlgStatus::UNKNOWN) saw_unknown = true;
            else combined_conflict = ReasonSet::merge(combined_conflict, sub.conflict);
        }
        if (saw_unknown) {
            out.status = AlgStatus::UNKNOWN;
            return out;
        }
        out.status = AlgStatus::UNSAT;
        out.conflict = std::move(combined_conflict);
        return out;
    }

    // Multivariate system with no univariate equation: run bounded Grobner basis (grevlex, then lex).
    auto run_gb_phase = [&](MonomialOrder order, const GbConfig& cfg) -> std::optional<AlgResult> {
        std::vector<TaggedPoly> gens;
        gens.reserve(eqs.size() + diseqs.size());
        for (const auto& e : eqs) {
            gens.push_back(TaggedPoly{e.poly, e.reasons, e.poly.total_deg()});
        }
        uint32_t next_wit = num_orig_vars;
        for (const auto& d : diseqs) {
            // Rabinowitsch encoding: w * q - 1 = 0
            uint32_t w = next_wit++;
            FfPoly wp = FfPoly::variable(w, p, order);
            auto prod = wp.mul(d.poly.reordered(order, p), p, cfg.max_terms);
            if (!prod) return std::nullopt;
            FfPoly rab = prod->sub(FfPoly::constant(BigInt::one(), p, order), p);
            gens.push_back(TaggedPoly{std::move(rab), d.reasons, 0});
        }
        GbResult gbr = compute_groebner_basis(gens, p, order, cfg, term_req);
        if (gbr.status == GbStatus::UNSAT) {
            AlgResult uns;
            uns.status = AlgStatus::UNSAT;
            uns.conflict = std::move(gbr.unsat_reasons);
            return uns;
        }
        if (gbr.status != GbStatus::OK) return std::nullopt;

        // Pull back polynomials containing only original variables (no Rabinowitsch witnesses).
        std::unordered_set<std::string> known;
        for (const auto& e : eqs) known.insert(e.poly.monic(p).canonical_key());

        bool added_new = false;
        std::vector<uint32_t> pvars;
        for (const auto& tp : gbr.basis) {
            tp.poly.collect_vars(pvars);
            bool has_wit = false;
            for (uint32_t v : pvars) {
                if (v >= num_orig_vars) { has_wit = true; break; }
            }
            if (has_wit) continue;
            FfPoly gp = tp.poly.reordered(MonomialOrder::Grevlex, p).monic(p);
            std::string k = gp.canonical_key();
            if (known.insert(std::move(k)).second) {
                eqs.push_back(TaggedConstraint{std::move(gp), tp.reasons});
                added_new = true;
            }
        }
        if (!added_new) return std::nullopt;
        return solve_prime_rec(p, num_orig_vars, std::move(eqs), std::move(diseqs),
                               rng, nodes_left, depth + 1,
                               tried_gb_grevlex || order == MonomialOrder::Grevlex,
                               tried_gb_lex || order == MonomialOrder::Lex,
                               term_req);
    };

    if (!tried_gb_grevlex) {
        tried_gb_grevlex = true;
        auto saved_eqs = eqs;
        auto saved_diseqs = diseqs;
        GbConfig cfg;
        cfg.max_basis = 192;
        cfg.max_iterations = 2500;
        cfg.max_terms = 1500;
        cfg.max_degree = 32;
        if (auto r = run_gb_phase(MonomialOrder::Grevlex, cfg)) {
            if (r->status == AlgStatus::SAT) apply_back_subst(r->env);
            return *r;
        }
        eqs = std::move(saved_eqs);
        diseqs = std::move(saved_diseqs);
    }

    if (!tried_gb_lex) {
        tried_gb_lex = true;
        auto saved_eqs = eqs;
        auto saved_diseqs = diseqs;
        GbConfig cfg;
        cfg.max_basis = 128;
        cfg.max_iterations = 1500;
        cfg.max_terms = 1000;
        cfg.max_degree = 24;
        if (auto r = run_gb_phase(MonomialOrder::Lex, cfg)) {
            if (r->status == AlgStatus::SAT) apply_back_subst(r->env);
            return *r;
        }
        eqs = std::move(saved_eqs);
        diseqs = std::move(saved_diseqs);
    }

    // Small-field case splitting fallback (complete over small primes including F_2).
    if (p <= BigInt(kMaxSmallFieldEnum)) {
        std::unordered_map<uint32_t, size_t> freq;
        std::vector<uint32_t> vars;
        for (const auto& e : eqs) {
            e.poly.collect_vars(vars);
            for (uint32_t v : vars) freq[v]++;
        }
        if (!freq.empty()) {
            uint32_t pick = freq.begin()->first;
            size_t best_f = freq.begin()->second;
            for (const auto& [v, f] : freq) {
                if (f > best_f || (f == best_f && v < pick)) {
                    pick = v;
                    best_f = f;
                }
            }
            uint64_t pv = p.to_u64();
            ReasonSet combined_conflict = union_all_reasons(eqs, diseqs);
            bool saw_unknown = false;
            for (uint64_t val = 0; val < pv; ++val) {
                auto sub_eqs = eqs;
                auto sub_diseqs = diseqs;
                for (auto& e : sub_eqs) e.poly = e.poly.substitute_const(pick, BigInt(val), p);
                for (auto& d : sub_diseqs) d.poly = d.poly.substitute_const(pick, BigInt(val), p);
                AlgResult sub = solve_prime_rec(p, num_orig_vars, std::move(sub_eqs), std::move(sub_diseqs),
                                                rng, nodes_left, depth + 1, false, false, term_req);
                if (sub.status == AlgStatus::SAT) {
                    sub.env[pick] = BigInt(val);
                    apply_back_subst(sub.env);
                    return sub;
                }
                if (sub.status == AlgStatus::UNKNOWN) saw_unknown = true;
                else combined_conflict = ReasonSet::merge(combined_conflict, sub.conflict);
            }
            if (saw_unknown) {
                out.status = AlgStatus::UNKNOWN;
                return out;
            }
            out.status = AlgStatus::UNSAT;
            out.conflict = std::move(combined_conflict);
            return out;
        }
    }

    (void)uni_truncated;
    out.status = AlgStatus::UNKNOWN;
    return out;
}

} // namespace

FfSolver::FfSolver(Theory& theory, LogProxy& logger, TerminationRequest* term_req)
    : theory_(theory), logger_(logger), term_req_(term_req) {}

FfSolver::~FfSolver() = default;

void FfSolver::reset() {
    bool_values_.clear();
    ff_values_.clear();
    model_ready_ = false;
}

bool FfSolver::can_handle(const Theory& theory,
                          std::span<Term* const> assertions,
                          std::span<Term* const> assumptions) {
    if (!theory.has_logic()) return false;
    const Logics& l = theory.logic();
    if (l.name() == "QF_FF") return true;
    if (l.name() != "ALL") return false;
    if (assertions.empty() && assumptions.empty()) return false;

    bool saw_ff = false;
    std::unordered_set<const Sort*> seen_sorts;
    std::unordered_set<const Term*> seen_terms;
    std::vector<const Term*> stk;
    for (Term* t : assertions) stk.push_back(t);
    for (Term* t : assumptions) stk.push_back(t);

    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !seen_terms.insert(t).second) continue;
        if (contains_sort_disallowed(t->sort(), seen_sorts, saw_ff)) return false;
        if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_quantified() || t->is_match() || t->is_lambda()) {
            return false;
        } else if (t->is_application()) {
            const auto* app = t->as_app();
            const FunctionSymbol* fn = app->function();
            if (contains_sort_disallowed(fn->return_sort(), seen_sorts, saw_ff)) return false;
            for (const Sort* ps : fn->param_sorts()) {
                if (contains_sort_disallowed(ps, seen_sorts, saw_ff)) return false;
            }
            if (fn->is_defined() && fn->definition()) {
                stk.push_back(fn->definition());
            } else if (!fn->is_intern() && fn->num_params() > 0) {
                // Uninterpreted function with arity >= 1 not supported in standalone QF_FF engine.
                return false;
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        }
    }
    return saw_ff;
}

FfResult FfSolver::solve(std::span<Term* const> assertions,
                         std::span<Term* const> assumptions,
                         std::string_view sat_solver_kind) {
    reset();

    auto sat = make_sat_solver(sat_solver_kind, theory_, logger_, term_req_);
    if (term_req_) sat->set_terminate(term_req_, sat_terminate_cb);

    int32_t true_lit = sat->new_var();
    sat->add_clause({true_lit});

    std::unordered_map<std::string, PrimeContext> contexts;
    std::unordered_map<const Term*, int32_t> bool_var_map;
    std::unordered_map<const Term*, int32_t> bool_cache;
    std::unordered_map<const Term*, std::pair<PrimeContext*, FfPoly>> ff_cache;

    auto get_ctx = [&](const Sort* s) -> PrimeContext& {
        const Sort* rs = s->real_sort();
        std::string key(rs->indices()[0]);
        auto it = contexts.find(key);
        if (it != contexts.end()) return it->second;
        PrimeContext ctx;
        ctx.prime = BigInt(key);
        ctx.sort = const_cast<Sort*>(rs);
        auto [ins, ok] = contexts.emplace(std::move(key), std::move(ctx));
        (void)ok;
        return ins->second;
    };

    auto encode_and = [&](const std::vector<int32_t>& lits) -> int32_t {
        if (lits.empty()) return true_lit;
        if (lits.size() == 1) return lits[0];
        int32_t v = sat->new_var();
        std::vector<int32_t> big;
        big.reserve(lits.size() + 1);
        big.push_back(v);
        for (int32_t l : lits) {
            if (l == -true_lit) return -true_lit;
            if (l == true_lit) continue;
            sat->add_clause({-v, l});
            big.push_back(-l);
        }
        sat->add_clause(big);
        return v;
    };

    auto encode_or = [&](const std::vector<int32_t>& lits) -> int32_t {
        if (lits.empty()) return -true_lit;
        if (lits.size() == 1) return lits[0];
        int32_t v = sat->new_var();
        std::vector<int32_t> big;
        big.reserve(lits.size() + 1);
        big.push_back(-v);
        for (int32_t l : lits) {
            if (l == true_lit) return true_lit;
            if (l == -true_lit) continue;
            sat->add_clause({v, -l});
            big.push_back(l);
        }
        sat->add_clause(big);
        return v;
    };

    auto encode_xor2 = [&](int32_t a, int32_t b) -> int32_t {
        int32_t v = sat->new_var();
        sat->add_clause({-v, -a, -b});
        sat->add_clause({-v, a, b});
        sat->add_clause({v, -a, b});
        sat->add_clause({v, a, -b});
        return v;
    };

    auto encode_iff2 = [&](int32_t a, int32_t b) -> int32_t {
        return -encode_xor2(a, b);
    };

    auto encode_ite_bool = [&](int32_t c, int32_t t, int32_t e) -> int32_t {
        if (c == true_lit) return t;
        if (c == -true_lit) return e;
        if (t == e) return t;
        int32_t v = sat->new_var();
        sat->add_clause({-c, -t, v});
        sat->add_clause({-c, t, -v});
        sat->add_clause({c, -e, v});
        sat->add_clause({c, e, -v});
        return v;
    };

    auto encode_ff_eq_poly = [&](PrimeContext& ctx, FfPoly diff) -> int32_t {
        if (diff.is_zero()) return true_lit;
        if (diff.is_nonzero_const()) return -true_lit;
        diff.make_monic(ctx.prime);
        std::string key = diff.canonical_key();
        auto it = ctx.eq_atom_map.find(key);
        if (it != ctx.eq_atom_map.end()) return it->second;
        int32_t sv = sat->new_var();
        ctx.eq_atom_map.emplace(std::move(key), sv);
        ctx.eq_atoms.push_back(PrimeContext::EqAtom{sv, std::move(diff)});
        return sv;
    };

    struct Val {
        bool is_bool = false;
        int32_t blit = 0;
        PrimeContext* ctx = nullptr;
        FfPoly poly;
    };

    // Clean encoding with ValEnv so nested lets and define-funs capture outer lexical bindings properly.
    using ValEnv = std::unordered_map<TermVariable*, Val>;
    auto encode_val = [&](auto&& self, Term* t, const ValEnv& env, int depth) -> Val {
        if (depth > kMaxInlineDepth) throw LimitExceeded{};
        if (term_req_ && term_req_->is_termination_requested()) throw LimitExceeded{};
        if (!t) throw UnsupportedForm{};

        bool is_b = t->sort()->is_bool_sort();
        if (env.empty()) {
            if (is_b) {
                auto it = bool_cache.find(t);
                if (it != bool_cache.end()) return Val{true, it->second, nullptr, {}};
            } else if (t->sort()->is_finite_field_sort()) {
                auto it = ff_cache.find(t);
                if (it != ff_cache.end()) return Val{false, 0, it->second.first, it->second.second};
            }
        }

        Val res;
        if (t->is_annotated()) {
            res = self(self, t->as_annot()->subterm(), env, depth + 1);
        } else if (t->is_variable()) {
            auto it = env.find(t->as_var());
            if (it == env.end()) throw UnsupportedForm{};
            return it->second;
        } else if (t->is_let()) {
            const auto* lt = t->as_let();
            ValEnv next_env = env;
            auto vars = lt->variables();
            auto vals = lt->values();
            std::vector<Val> evals;
            evals.reserve(vals.size());
            for (Term* v : vals) evals.push_back(self(self, v, env, depth + 1));
            for (size_t i = 0; i < vars.size(); ++i) next_env[vars[i]] = std::move(evals[i]);
            res = self(self, lt->subterm(), next_env, depth + 1);
        } else if (t->is_constant()) {
            const auto* c = t->as_const();
            if (c->is_finite_field()) {
                PrimeContext& ctx = get_ctx(c->sort());
                res = Val{false, 0, &ctx, FfPoly::constant(c->as_bigint(), ctx.prime)};
            } else {
                throw UnsupportedForm{};
            }
        } else if (t->is_application()) {
            const auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            std::string_view nm = fn->name();
            auto params = app->parameters();

            if (t == theory_.true_term()) {
                res = Val{true, true_lit, nullptr, {}};
            } else if (t == theory_.false_term()) {
                res = Val{true, -true_lit, nullptr, {}};
            } else if (fn->is_defined() && fn->definition()) {
                ValEnv fn_env;
                auto dvars = fn->definition_vars();
                if (dvars.size() != params.size()) throw UnsupportedForm{};
                for (size_t i = 0; i < dvars.size(); ++i) {
                    fn_env[dvars[i]] = self(self, params[i], env, depth + 1);
                }
                res = self(self, fn->definition(), fn_env, depth + 1);
            } else if (!fn->is_intern()) {
                if (fn->num_params() != 0) throw UnsupportedForm{};
                if (t->sort()->is_bool_sort()) {
                    auto it = bool_var_map.find(t);
                    int32_t sv = 0;
                    if (it != bool_var_map.end()) sv = it->second;
                    else {
                        sv = sat->new_var();
                        bool_var_map.emplace(t, sv);
                    }
                    res = Val{true, sv, nullptr, {}};
                } else if (t->sort()->is_finite_field_sort()) {
                    PrimeContext& ctx = get_ctx(t->sort());
                    auto it = ctx.term_to_var.find(t);
                    uint32_t vid = 0;
                    if (it != ctx.term_to_var.end()) vid = it->second;
                    else {
                        vid = ctx.next_var_id++;
                        ctx.term_to_var.emplace(t, vid);
                    }
                    res = Val{false, 0, &ctx, FfPoly::variable(vid, ctx.prime)};
                } else {
                    throw UnsupportedForm{};
                }
            } else if (nm == smtlib::NOT && params.size() == 1) {
                Val a = self(self, params[0], env, depth + 1);
                res = Val{true, -a.blit, nullptr, {}};
            } else if (nm == smtlib::AND) {
                std::vector<int32_t> lits;
                lits.reserve(params.size());
                for (Term* p : params) lits.push_back(self(self, p, env, depth + 1).blit);
                res = Val{true, encode_and(lits), nullptr, {}};
            } else if (nm == smtlib::OR) {
                std::vector<int32_t> lits;
                lits.reserve(params.size());
                for (Term* p : params) lits.push_back(self(self, p, env, depth + 1).blit);
                res = Val{true, encode_or(lits), nullptr, {}};
            } else if (nm == smtlib::IMPLIES && !params.empty()) {
                int32_t cur = self(self, params.back(), env, depth + 1).blit;
                for (size_t i = params.size() - 1; i > 0; --i) {
                    int32_t lhs = self(self, params[i - 1], env, depth + 1).blit;
                    cur = encode_or({-lhs, cur});
                }
                res = Val{true, cur, nullptr, {}};
            } else if (nm == smtlib::XOR && !params.empty()) {
                int32_t cur = self(self, params[0], env, depth + 1).blit;
                for (size_t i = 1; i < params.size(); ++i) {
                    cur = encode_xor2(cur, self(self, params[i], env, depth + 1).blit);
                }
                res = Val{true, cur, nullptr, {}};
            } else if (nm == smtlib::ITE && params.size() == 3) {
                Val c = self(self, params[0], env, depth + 1);
                Val tv = self(self, params[1], env, depth + 1);
                Val ev = self(self, params[2], env, depth + 1);
                if (tv.is_bool) {
                    res = Val{true, encode_ite_bool(c.blit, tv.blit, ev.blit), nullptr, {}};
                } else {
                    if (c.blit == true_lit) {
                        res = std::move(tv);
                    } else if (c.blit == -true_lit) {
                        res = std::move(ev);
                    } else if (tv.poly.canonical_key() == ev.poly.canonical_key()) {
                        res = std::move(tv);
                    } else {
                        PrimeContext& ctx = *tv.ctx;
                        uint32_t w = ctx.next_var_id++;
                        FfPoly wp = FfPoly::variable(w, ctx.prime);
                        int32_t eq_t = encode_ff_eq_poly(ctx, wp.sub(tv.poly, ctx.prime));
                        int32_t eq_e = encode_ff_eq_poly(ctx, wp.sub(ev.poly, ctx.prime));
                        sat->add_clause({-c.blit, eq_t});
                        sat->add_clause({c.blit, eq_e});
                        res = Val{false, 0, &ctx, std::move(wp)};
                    }
                }
            } else if (nm == smtlib::EQUALS && params.size() >= 2) {
                std::vector<int32_t> eqs_l;
                Val prev = self(self, params[0], env, depth + 1);
                for (size_t i = 1; i < params.size(); ++i) {
                    Val cur = self(self, params[i], env, depth + 1);
                    if (prev.is_bool) {
                        eqs_l.push_back(encode_iff2(prev.blit, cur.blit));
                    } else {
                        eqs_l.push_back(encode_ff_eq_poly(*prev.ctx, prev.poly.sub(cur.poly, prev.ctx->prime)));
                    }
                    prev = std::move(cur);
                }
                res = Val{true, encode_and(eqs_l), nullptr, {}};
            } else if (nm == smtlib::DISTINCT && params.size() >= 2) {
                std::vector<Val> vs;
                vs.reserve(params.size());
                for (Term* p : params) vs.push_back(self(self, p, env, depth + 1));
                std::vector<int32_t> neqs;
                for (size_t i = 0; i < vs.size(); ++i) {
                    for (size_t j = i + 1; j < vs.size(); ++j) {
                        if (vs[i].is_bool) {
                            neqs.push_back(encode_xor2(vs[i].blit, vs[j].blit));
                        } else {
                            int32_t eq = encode_ff_eq_poly(*vs[i].ctx, vs[i].poly.sub(vs[j].poly, vs[i].ctx->prime));
                            neqs.push_back(-eq);
                        }
                    }
                }
                res = Val{true, encode_and(neqs), nullptr, {}};
            } else if (nm == smtlib::FF_NEG && params.size() == 1) {
                Val a = self(self, params[0], env, depth + 1);
                res = Val{false, 0, a.ctx, a.poly.neg(a.ctx->prime)};
            } else if (nm == smtlib::FF_ADD && params.size() >= 2) {
                Val acc = self(self, params[0], env, depth + 1);
                for (size_t i = 1; i < params.size(); ++i) {
                    Val rhs = self(self, params[i], env, depth + 1);
                    acc.poly = acc.poly.add(rhs.poly, acc.ctx->prime);
                    if (acc.poly.num_terms() > kMaxEncodePolyTerms) throw LimitExceeded{};
                }
                res = std::move(acc);
            } else if (nm == smtlib::FF_SUB && params.size() >= 2) {
                Val acc = self(self, params[0], env, depth + 1);
                for (size_t i = 1; i < params.size(); ++i) {
                    Val rhs = self(self, params[i], env, depth + 1);
                    acc.poly = acc.poly.sub(rhs.poly, acc.ctx->prime);
                    if (acc.poly.num_terms() > kMaxEncodePolyTerms) throw LimitExceeded{};
                }
                res = std::move(acc);
            } else if (nm == smtlib::FF_MUL && params.size() >= 2) {
                Val acc = self(self, params[0], env, depth + 1);
                for (size_t i = 1; i < params.size(); ++i) {
                    Val rhs = self(self, params[i], env, depth + 1);
                    auto prod = acc.poly.mul(rhs.poly, acc.ctx->prime, kMaxEncodePolyTerms);
                    if (!prod) throw LimitExceeded{};
                    acc.poly = std::move(*prod);
                }
                res = std::move(acc);
            } else if (nm == smtlib::FF_BITSUM && !params.empty()) {
                Val first = self(self, params[0], env, depth + 1);
                PrimeContext& ctx = *first.ctx;
                FfPoly acc = first.poly;
                BigInt weight = BigInt::one();
                for (size_t i = 1; i < params.size(); ++i) {
                    weight = ff_add(weight, weight, ctx.prime);
                    Val bi = self(self, params[i], env, depth + 1);
                    acc = acc.add(bi.poly.scale(weight, ctx.prime), ctx.prime);
                    if (acc.num_terms() > kMaxEncodePolyTerms) throw LimitExceeded{};
                }
                res = Val{false, 0, &ctx, std::move(acc)};
            } else if (params.empty() && nm.size() >= 3 && nm.substr(0, 2) == "ff" &&
                       t->sort()->is_finite_field_sort()) {
                PrimeContext& ctx = get_ctx(t->sort());
                BigInt v(nm.substr(2));
                res = Val{false, 0, &ctx, FfPoly::constant(v, ctx.prime)};
            } else {
                throw UnsupportedForm{};
            }
        } else {
            throw UnsupportedForm{};
        }

        if (env.empty()) {
            if (res.is_bool) bool_cache.emplace(t, res.blit);
            else if (res.ctx) ff_cache.emplace(t, std::make_pair(res.ctx, res.poly));
        }
        return res;
    };

    try {
        ValEnv empty_env;
        for (Term* a : assertions) {
            Val v = encode_val(encode_val, a, empty_env, 0);
            if (!v.is_bool) return FfResult::UNSUPPORTED;
            sat->add_clause({v.blit});
        }
        for (Term* a : assumptions) {
            Val v = encode_val(encode_val, a, empty_env, 0);
            if (!v.is_bool) return FfResult::UNSUPPORTED;
            sat->add_clause({v.blit});
        }
    } catch (const UnsupportedForm&) {
        return FfResult::UNSUPPORTED;
    } catch (const LimitExceeded&) {
        return FfResult::UNKNOWN;
    }

    // DPLL(T) lazy abstraction loop over prime fields.
    std::mt19937_64 rng(0x5F3759DFu);
    size_t max_t_iters = 512;

    for (size_t titer = 0; titer < max_t_iters; ++titer) {
        if (term_req_ && term_req_->is_termination_requested()) return FfResult::UNKNOWN;
        int sres = sat->solve();
        if (sres == SatSolver::UNSAT) return FfResult::UNSAT;
        if (sres == SatSolver::UNKNOWN) return FfResult::UNKNOWN;

        std::unordered_map<std::string, std::unordered_map<uint32_t, BigInt>> prime_models;
        bool all_sat = true;

        for (auto& [pkey, ctx] : contexts) {
            std::vector<TaggedConstraint> eqs;
            std::vector<TaggedConstraint> diseqs;
            std::vector<int32_t> reason_lits;
            for (const auto& atom : ctx.eq_atoms) {
                int32_t val = sat->value(atom.sat_var);
                if (val == 0) continue;
                uint32_t rid = static_cast<uint32_t>(reason_lits.size());
                if (val > 0) {
                    reason_lits.push_back(atom.sat_var);
                    eqs.push_back(TaggedConstraint{atom.poly, ReasonSet{{rid}, false}});
                } else {
                    reason_lits.push_back(-atom.sat_var);
                    diseqs.push_back(TaggedConstraint{atom.poly, ReasonSet{{rid}, false}});
                }
            }
            if (eqs.empty() && diseqs.empty()) continue;

            size_t nodes_left = kMaxSearchNodes;
            AlgResult ar = solve_prime_rec(ctx.prime, ctx.next_var_id,
                                           std::move(eqs), std::move(diseqs),
                                           rng, nodes_left, 0, false, false, term_req_);
            if (ar.status == AlgStatus::UNKNOWN) return FfResult::UNKNOWN;
            if (ar.status == AlgStatus::UNSAT) {
                all_sat = false;
                std::vector<int32_t> clause;
                if (ar.conflict.all || ar.conflict.ids.empty()) {
                    clause.reserve(reason_lits.size());
                    for (int32_t l : reason_lits) clause.push_back(-l);
                } else {
                    clause.reserve(ar.conflict.ids.size());
                    for (uint32_t rid : ar.conflict.ids) {
                        if (rid < reason_lits.size()) clause.push_back(-reason_lits[rid]);
                    }
                }
                if (clause.empty()) return FfResult::UNSAT;
                sat->add_clause(clause);
                break;
            }
            prime_models.emplace(pkey, std::move(ar.env));
        }

        if (all_sat) {
            // Store Boolean & FiniteField model values.
            for (const auto& [term, sv] : bool_var_map) {
                bool_values_[term] = (sat->value(sv) > 0);
            }
            for (const auto& [pkey, ctx] : contexts) {
                auto mit = prime_models.find(pkey);
                for (const auto& [term, vid] : ctx.term_to_var) {
                    BigInt val = BigInt::zero();
                    if (mit != prime_models.end()) {
                        auto vit = mit->second.find(vid);
                        if (vit != mit->second.end()) val = vit->second;
                    }
                    ff_values_[term] = std::move(val);
                }
            }
            model_ready_ = true;

            // Internal soundness guard: verify every assertion and assumption evaluates to true.
            std::string err;
            if (!check_assertions(assertions, err) || !check_assertions(assumptions, err)) {
                reset();
                return FfResult::UNKNOWN;
            }
            return FfResult::SAT;
        }
    }

    return FfResult::UNKNOWN;
}

Term* FfSolver::eval_rec(Term* t, std::unordered_map<TermVariable*, Term*>& env, int depth) const {
    if (!t || depth > kMaxInlineDepth) return t;
    if (t->is_annotated()) return eval_rec(t->as_annot()->subterm(), env, depth + 1);
    if (t->is_variable()) {
        auto it = env.find(t->as_var());
        return (it != env.end()) ? it->second : t;
    }
    if (t->is_let()) {
        const auto* lt = t->as_let();
        auto vars = lt->variables();
        auto vals = lt->values();
        std::unordered_map<TermVariable*, Term*> next_env = env;
        std::vector<Term*> evals;
        evals.reserve(vals.size());
        for (Term* v : vals) evals.push_back(eval_rec(v, env, depth + 1));
        for (size_t i = 0; i < vars.size(); ++i) next_env[vars[i]] = evals[i];
        return eval_rec(lt->subterm(), next_env, depth + 1);
    }
    if (t->is_constant()) {
        const auto* c = t->as_const();
        if (c->is_finite_field()) {
            return theory_.ff_const(c->as_bigint(), c->sort()->ff_order());
        }
        return t;
    }
    if (t->is_application()) {
        if (t == theory_.true_term() || t == theory_.false_term()) return t;
        const auto* app = t->as_app();
        FunctionSymbol* fn = app->function();
        std::string_view nm = fn->name();
        auto params = app->parameters();

        if (fn->is_defined() && fn->definition()) {
            std::unordered_map<TermVariable*, Term*> fn_env;
            auto dvars = fn->definition_vars();
            for (size_t i = 0; i < dvars.size() && i < params.size(); ++i) {
                fn_env[dvars[i]] = eval_rec(params[i], env, depth + 1);
            }
            return eval_rec(fn->definition(), fn_env, depth + 1);
        }
        if (!fn->is_intern()) {
            if (t->sort()->is_bool_sort()) {
                auto it = bool_values_.find(t);
                return (it != bool_values_.end() && it->second) ? theory_.true_term() : theory_.false_term();
            }
            if (t->sort()->is_finite_field_sort()) {
                auto it = ff_values_.find(t);
                BigInt v = (it != ff_values_.end()) ? it->second : BigInt::zero();
                return theory_.ff_const(v, t->sort()->ff_order());
            }
            return t;
        }
        if (nm == smtlib::NOT && params.size() == 1) {
            return eval_rec(params[0], env, depth + 1) == theory_.true_term()
                       ? theory_.false_term()
                       : theory_.true_term();
        }
        if (nm == smtlib::AND) {
            for (Term* p : params) {
                if (eval_rec(p, env, depth + 1) != theory_.true_term()) return theory_.false_term();
            }
            return theory_.true_term();
        }
        if (nm == smtlib::OR) {
            for (Term* p : params) {
                if (eval_rec(p, env, depth + 1) == theory_.true_term()) return theory_.true_term();
            }
            return theory_.false_term();
        }
        if (nm == smtlib::IMPLIES && !params.empty()) {
            bool cur = (eval_rec(params.back(), env, depth + 1) == theory_.true_term());
            for (size_t i = params.size() - 1; i > 0; --i) {
                bool lhs = (eval_rec(params[i - 1], env, depth + 1) == theory_.true_term());
                cur = (!lhs) || cur;
            }
            return cur ? theory_.true_term() : theory_.false_term();
        }
        if (nm == smtlib::XOR && !params.empty()) {
            bool cur = (eval_rec(params[0], env, depth + 1) == theory_.true_term());
            for (size_t i = 1; i < params.size(); ++i) {
                cur = cur != (eval_rec(params[i], env, depth + 1) == theory_.true_term());
            }
            return cur ? theory_.true_term() : theory_.false_term();
        }
        if (nm == smtlib::ITE && params.size() == 3) {
            bool c = (eval_rec(params[0], env, depth + 1) == theory_.true_term());
            return eval_rec(c ? params[1] : params[2], env, depth + 1);
        }
        if (nm == smtlib::EQUALS && params.size() >= 2) {
            Term* first = eval_rec(params[0], env, depth + 1);
            for (size_t i = 1; i < params.size(); ++i) {
                if (eval_rec(params[i], env, depth + 1) != first) return theory_.false_term();
            }
            return theory_.true_term();
        }
        if (nm == smtlib::DISTINCT && params.size() >= 2) {
            std::vector<Term*> vals;
            vals.reserve(params.size());
            for (Term* p : params) vals.push_back(eval_rec(p, env, depth + 1));
            for (size_t i = 0; i < vals.size(); ++i) {
                for (size_t j = i + 1; j < vals.size(); ++j) {
                    if (vals[i] == vals[j]) return theory_.false_term();
                }
            }
            return theory_.true_term();
        }
        if (nm == smtlib::FF_NEG && params.size() == 1) {
            Term* a = eval_rec(params[0], env, depth + 1);
            BigInt p = t->sort()->ff_order();
            return theory_.ff_const(ff_neg(a->as_const()->as_bigint(), p), p);
        }
        if (nm == smtlib::FF_ADD && params.size() >= 2) {
            BigInt p = t->sort()->ff_order();
            BigInt acc = BigInt::zero();
            for (Term* param : params) {
                Term* v = eval_rec(param, env, depth + 1);
                acc = ff_add(acc, v->as_const()->as_bigint(), p);
            }
            return theory_.ff_const(acc, p);
        }
        if (nm == smtlib::FF_SUB && params.size() >= 2) {
            BigInt p = t->sort()->ff_order();
            Term* first = eval_rec(params[0], env, depth + 1);
            BigInt acc = first->as_const()->as_bigint();
            for (size_t i = 1; i < params.size(); ++i) {
                Term* v = eval_rec(params[i], env, depth + 1);
                acc = ff_sub(acc, v->as_const()->as_bigint(), p);
            }
            return theory_.ff_const(acc, p);
        }
        if (nm == smtlib::FF_MUL && params.size() >= 2) {
            BigInt p = t->sort()->ff_order();
            BigInt acc = BigInt::one();
            for (Term* param : params) {
                Term* v = eval_rec(param, env, depth + 1);
                acc = ff_mul(acc, v->as_const()->as_bigint(), p);
            }
            return theory_.ff_const(acc, p);
        }
        if (nm == smtlib::FF_BITSUM && !params.empty()) {
            BigInt p = t->sort()->ff_order();
            BigInt acc = BigInt::zero();
            BigInt weight = BigInt::one();
            for (size_t i = 0; i < params.size(); ++i) {
                Term* v = eval_rec(params[i], env, depth + 1);
                acc = ff_add(acc, ff_mul(v->as_const()->as_bigint(), weight, p), p);
                weight = ff_add(weight, weight, p);
            }
            return theory_.ff_const(acc, p);
        }
        if (params.empty() && nm.size() >= 3 && nm.substr(0, 2) == "ff" &&
            t->sort()->is_finite_field_sort()) {
            return theory_.ff_const(BigInt(nm.substr(2)), t->sort()->ff_order());
        }
    }
    return t;
}

Term* FfSolver::evaluate(Term* t) const {
    if (!model_ready_ || !t) return t;
    std::unordered_map<TermVariable*, Term*> env;
    return eval_rec(t, env, 0);
}

bool FfSolver::check_assertions(std::span<Term* const> assertions, std::string& out_error) const {
    for (Term* a : assertions) {
        Term* ev = evaluate(a);
        if (ev != theory_.true_term()) {
            out_error = "QF_FF model check failed on assertion: " + a->to_string();
            return false;
        }
    }
    return true;
}

std::string FfSolver::format_model() const {
    std::string out = "(\n";
    for (FunctionSymbol* fn : theory_.all_declared_funs_order()) {
        if (!fn->is_uninterpreted() || fn->is_defined() || fn->num_params() != 0) continue;
        Term* ft = theory_.term(fn);
        Term* val = evaluate(ft);
        if (val) {
            out += "  (define-fun ";
            out += fn->name();
            out += " () ";
            out += fn->return_sort()->to_string();
            out += " ";
            out += val->to_string();
            out += ")\n";
        }
    }
    out += ")";
    return out;
}

} // namespace helix::ff
