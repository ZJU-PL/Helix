#include "chc/chc_solver.hpp"

#include "chc/analysis/chc_karr.hpp"
#include "chc/chc_engine_contract.hpp"
#include "chc/engines/bit_ic3/chc_bit_ic3.hpp"
#include "chc/encoding/chc_bv_encoding.hpp"
#include "chc/encoding/chc_bv_signed.hpp"
#include "chc/engines/cegar/chc_cegar.hpp"
#include "chc/engines/ice/chc_ice.hpp"
#include "chc/chc_parser.hpp"
#include "chc/chc_preprocessor.hpp"
#include "chc/engines/quic3/chc_quant_array.hpp"
#include "chc/engines/spacer/chc_spacer.hpp"
#include "chc/engines/symabs/chc_symabs.hpp"
#include "chc/engines/symex/chc_symex.hpp"
#include "chc/engines/kind/chc_kind.hpp"
#include "chc/engines/tpa/chc_tpa.hpp"
#include "chc/chc_verifier.hpp"
#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <atomic>
#include <chrono>
#include <iomanip>
#include <sstream>

namespace helix::chc {

namespace {

// Top-level budget handler combining parent cancellation, global wall-clock timeout,
// and deterministic resource limit.
class ScopedBudgetTimeout final : public TimeoutHandler {
public:
    ScopedBudgetTimeout(const TimeoutHandler* parent, int64_t timeout_ms, int64_t rlimit)
        : parent_(parent), rlimit_(rlimit > 0 ? static_cast<uint64_t>(rlimit) : 0ULL) {
        int64_t eff_ms = timeout_ms;
        if (parent_ && parent_->has_timeout()) {
            int64_t rem = parent_->remaining_ms();
            eff_ms = (eff_ms > 0) ? std::min(eff_ms, rem) : rem;
        }
        if (eff_ms > 0) set_timeout_ms(eff_ms);
    }

    bool is_cancelled() const noexcept override {
        return TimeoutHandler::is_cancelled() || (parent_ && parent_->is_cancelled());
    }

    bool is_resource_out() const noexcept {
        if (rlimit_ > 0 && used_.load(std::memory_order_relaxed) >= rlimit_) return true;
        return parent_ && parent_->has_resource_limit() && parent_->remaining_resource() == 0;
    }

    bool is_termination_requested() const override {
        if (is_resource_out()) return true;
        return TimeoutHandler::is_termination_requested() ||
               (parent_ && parent_->is_termination_requested());
    }

    bool has_resource_limit() const noexcept override {
        return rlimit_ > 0 || (parent_ && parent_->has_resource_limit());
    }

    uint64_t remaining_resource() const noexcept override {
        uint64_t rem = UINT64_MAX;
        if (rlimit_ > 0) {
            uint64_t u = used_.load(std::memory_order_relaxed);
            rem = (u >= rlimit_) ? 0ULL : (rlimit_ - u);
        }
        if (parent_ && parent_->has_resource_limit()) {
            rem = std::min(rem, parent_->remaining_resource());
        }
        return (rem == UINT64_MAX) ? 0ULL : rem;
    }

    void charge_resource(uint64_t amount) const noexcept override {
        used_.fetch_add(amount, std::memory_order_relaxed);
        if (parent_) parent_->charge_resource(amount);
    }

    std::string termination_reason() const {
        if (is_cancelled()) return "cancelled";
        if (is_resource_out()) return "resource-out";
        return "timeout";
    }

private:
    const TimeoutHandler* parent_ = nullptr;
    uint64_t rlimit_ = 0;
    mutable std::atomic<uint64_t> used_{0};
};

// Per-stage deterministic resource-first slice budget, with an optional proportional
// wall-clock safety cap enabled ONLY when the parent carries a global timeout.
class ScopedSliceBudget final : public TimeoutHandler {
public:
    ScopedSliceBudget(const TimeoutHandler* parent, int64_t wall_cap_ms, uint64_t slice_rlimit)
        : parent_(parent), rlimit_(slice_rlimit) {
        if (parent_ && parent_->has_timeout()) {
            int64_t rem = parent_->remaining_ms();
            int64_t eff_ms = (wall_cap_ms > 0) ? std::min(wall_cap_ms, rem) : rem;
            if (eff_ms > 0) set_timeout_ms(eff_ms);
        }
    }

    bool is_cancelled() const noexcept override {
        return TimeoutHandler::is_cancelled() || (parent_ && parent_->is_cancelled());
    }

    bool is_slice_rlimit_out() const noexcept {
        return rlimit_ > 0 && used_.load(std::memory_order_relaxed) >= rlimit_;
    }

    bool is_wall_timed_out() const noexcept {
        return TimeoutHandler::is_termination_requested();
    }

    bool is_termination_requested() const override {
        if (is_slice_rlimit_out()) return true;
        return TimeoutHandler::is_termination_requested() ||
               (parent_ && parent_->is_termination_requested());
    }

    bool has_resource_limit() const noexcept override {
        return rlimit_ > 0 || (parent_ && parent_->has_resource_limit());
    }

    uint64_t remaining_resource() const noexcept override {
        uint64_t rem = UINT64_MAX;
        if (rlimit_ > 0) {
            uint64_t u = used_.load(std::memory_order_relaxed);
            rem = (u >= rlimit_) ? 0ULL : (rlimit_ - u);
        }
        if (parent_ && parent_->has_resource_limit()) {
            rem = std::min(rem, parent_->remaining_resource());
        }
        return (rem == UINT64_MAX) ? 0ULL : rem;
    }

    void charge_resource(uint64_t amount) const noexcept override {
        used_.fetch_add(amount, std::memory_order_relaxed);
        if (parent_) parent_->charge_resource(amount);
    }

    uint64_t resource_used() const noexcept {
        return used_.load(std::memory_order_relaxed);
    }

private:
    const TimeoutHandler* parent_ = nullptr;
    uint64_t rlimit_ = 0;
    mutable std::atomic<uint64_t> used_{0};
};

// Proportional wall-clock safety cap, active ONLY when a global timeout is set.
// Returns 0 when unbounded so portfolio slicing is 100% deterministic (rlimit + step limits).
int64_t compute_proportional_wall_cap_ms(const TimeoutHandler* parent, int pct_of_rem) {
    if (!parent || !parent->has_timeout()) return 0;
    int64_t rem = parent->remaining_ms();
    if (rem <= 20) return rem;
    return std::max<int64_t>(20, (rem * pct_of_rem) / 100);
}

void merge_term_hints(
    std::unordered_map<uint32_t, std::vector<Term*>>& dst,
    const std::unordered_map<uint32_t, std::vector<Term*>>& src,
    size_t max_per_rel,
    size_t max_dag_size,
    bool allow_false,
    Theory& th) {
    for (const auto& [rid, list] : src) {
        auto& out = dst[rid];
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen(out.begin(), out.end());
        for (Term* t : list) {
            if (out.size() >= max_per_rel) break;
            if (!t || t == th.true_term() || term_has_leaked_aux_symbol(t)) continue;
            if (!allow_false && t == th.false_term()) continue;
            if (max_dag_size > 0 && dag_size(t) > max_dag_size) continue;
            if (seen.insert(t).second) {
                out.push_back(t);
            }
        }
    }
}

void harvest_spacer_frames(
    const std::vector<std::vector<std::vector<Term*>>>& frames,
    std::unordered_map<uint32_t, std::vector<Term*>>& dst,
    Theory& th) {
    for (uint32_t r = 0; r < frames.size(); ++r) {
        const auto& rf = frames[r];
        // Pick the highest non-empty frame (strongest surviving inductive candidates)
        for (size_t lv = rf.size(); lv-- > 1;) {
            if (rf[lv].empty()) continue;
            auto& out = dst[r];
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen(out.begin(), out.end());
            for (Term* l : rf[lv]) {
                if (out.size() >= 16u) break;
                if (!l || l == th.true_term() || l == th.false_term() ||
                    term_has_leaked_aux_symbol(l) || dag_size(l) > 32) {
                    continue;
                }
                if (seen.insert(l).second) out.push_back(l);
            }
            break;
        }
    }
}

using Clock = std::chrono::steady_clock;

double elapsed_ms_since(Clock::time_point start) noexcept {
    return std::chrono::duration<double, std::milli>(Clock::now() - start).count();
}

int64_t remaining_ms_or_unbounded(const TimeoutHandler* t) noexcept {
    if (t && t->has_timeout()) {
        return std::max<int64_t>(0, t->remaining_ms());
    }
    return -1;
}

bool is_inapplicable_reason(std::string_view r) noexcept {
    if (r.empty()) return false;
    return r.find("unsupported") != std::string_view::npos ||
           r.find("not-supported") != std::string_view::npos ||
           r.find("not-applicable") != std::string_view::npos ||
           r.find("inapplicable") != std::string_view::npos ||
           r.find("nonlinear") != std::string_view::npos ||
           r.find("too-many-relations") != std::string_view::npos ||
           r.find("no-active-relations") != std::string_view::npos ||
           r.find("no-sat-backend") != std::string_view::npos ||
           r.find("not-linear") != std::string_view::npos;
}

std::string classify_stage_outcome(LBool status,
                                   std::string_view reason,
                                   bool wall_timed_out,
                                   bool rlimit_out = false,
                                   bool inapplicable = false) {
    if (status == LBool::SAT) return "sat";
    if (status == LBool::UNSAT) return "unsat";
    if (inapplicable) return "inapplicable";
    if (rlimit_out || reason == "resource-out") return "rlimit";
    if (wall_timed_out || reason == "timeout" || reason == "cancelled") {
        return "timeout";
    }
    if (is_inapplicable_reason(reason)) return "inapplicable";
    return "unknown";
}

std::string format_stage_trace_log(LBool status, const ChcStats& st) {
    std::ostringstream oss;
    oss << std::fixed << std::setprecision(1);
    oss << "chc: status=" << lbool_to_string(status)
        << " winning_engine=" << (st.winning_engine.empty() ? "none" : st.winning_engine)
        << " rounds=" << st.portfolio_rounds
        << " stages=" << st.portfolio_stages
        << " time_ms=" << (st.last_time_sec * 1000.0)
        << " trace=[";
    for (size_t i = 0; i < st.stage_trace.size(); ++i) {
        if (i > 0) oss << ", ";
        const auto& tr = st.stage_trace[i];
        oss << "r" << tr.round << ":" << tr.engine
            << "(rlimit=" << tr.slice_rlimit
            << ",used=" << tr.resource_used
            << ",cap=" << tr.slice_ms << "ms"
            << ",elapsed=" << tr.elapsed_ms << "ms)=" << tr.outcome;
    }
    oss << "]";
    return oss.str();
}

} // namespace

ChcRoundBudget compute_escalation_round_budget(uint32_t round,
                                               uint32_t max_rounds,
                                               int64_t remaining_ms,
                                               uint32_t engines_left) {
    ChcRoundBudget rb;
    const uint32_t r = std::max<uint32_t>(round, 2u);
    const uint32_t eff_max = std::max<uint32_t>(max_rounds, r);
    const uint32_t engs = std::max<uint32_t>(engines_left, 1u);
    rb.round = r;

    // Deterministic geometric resource budget per engine slice (3x per round, capped at 100M):
    //   r=2 -> 300k, r=3 -> 900k, r=4 -> 2.7M, r=5 -> 8.1M, r=6 -> 24.3M
    constexpr uint64_t kMaxSliceRlimit = 100000000ULL;
    uint64_t geo_rlimit = 300000ULL;
    for (uint32_t step = 2; step < r; ++step) {
        if (geo_rlimit >= kMaxSliceRlimit / 3ULL) {
            geo_rlimit = kMaxSliceRlimit;
            break;
        }
        geo_rlimit *= 3ULL;
    }
    rb.base_slice_rlimit = geo_rlimit;
    rb.symex_slice_rlimit = std::min<uint64_t>(std::max<uint64_t>(30000ULL, geo_rlimit / 3ULL),
                                               3000000ULL);

    // Optional proportional wall-clock safety cap:
    //   - remaining_ms < 0  => NO global timeout => 0ms (pure deterministic rlimit + step slicing)
    //   - remaining_ms >= 0 => scale-invariant geometric round weight (2^rounds_left - 1),
    //                          divided evenly across remaining engines in the round.
    if (remaining_ms <= 0) {
        rb.base_slice_ms = 0;
        rb.symex_slice_ms = 0;
    } else {
        const uint32_t rounds_left = eff_max - r + 1u;
        const uint32_t w_exp = std::min<uint32_t>(rounds_left, 20u);
        const int64_t weight_sum = (int64_t{1} << w_exp) - 1;
        const int64_t round_share =
            (rounds_left <= 1u) ? remaining_ms : std::max<int64_t>(1, remaining_ms / weight_sum);
        const int64_t fair_share = round_share / static_cast<int64_t>(engs);
        const int64_t floor_ms = std::min<int64_t>(50, remaining_ms);
        if (rounds_left <= 1u && engs == 1u) {
            rb.base_slice_ms = remaining_ms;
        } else {
            rb.base_slice_ms = std::clamp(fair_share, floor_ms, remaining_ms);
        }
        rb.symex_slice_ms = std::min(
            rb.base_slice_ms,
            std::max<int64_t>(std::min<int64_t>(rb.base_slice_ms, 50), rb.base_slice_ms / 3));
    }

    const uint32_t shift = std::min<uint32_t>(r - 2u, 6u);
    static constexpr uint32_t kSpacerLvl[]  = {96u, 160u, 256u, 384u, 512u, 768u, 1024u};
    static constexpr uint32_t kSpacerPobs[] = {8000u, 24000u, 72000u, 200000u, 500000u, 1000000u, 2000000u};
    rb.spacer_max_level = kSpacerLvl[shift];
    rb.spacer_max_pobs  = kSpacerPobs[shift];

    rb.kind_max_k = 64u << shift;

    static constexpr uint32_t kTpaLvl[] = {24u, 32u, 40u, 48u, 64u, 80u, 96u};
    rb.tpa_max_level       = kTpaLvl[shift];
    rb.tpa_max_refinements = 512u << shift;

    rb.cegar_max_iterations = 128u << shift;

    static constexpr uint32_t kBitPobs[] = {30000u, 80000u, 200000u, 500000u, 1000000u, 2000000u, 4000000u};
    rb.bit_ic3_max_level = 256u << shift;
    rb.bit_ic3_max_pobs  = kBitPobs[shift];

    static constexpr uint32_t kQuic3Lvl[]  = {64u, 96u, 160u, 256u, 384u, 512u, 768u};
    static constexpr uint32_t kQuic3Pobs[] = {6000u, 18000u, 50000u, 120000u, 300000u, 600000u, 1200000u};
    rb.quic3_max_level = kQuic3Lvl[shift];
    rb.quic3_max_pobs  = kQuic3Pobs[shift];

    static constexpr uint32_t kIceIters[]   = {120u, 240u, 480u, 960u, 1920u, 3840u, 7680u};
    static constexpr uint32_t kIceSamples[] = {2048u, 4096u, 8192u, 16384u, 32768u, 65536u, 65536u};
    rb.ice_max_iterations = kIceIters[shift];
    rb.ice_max_samples    = kIceSamples[shift];

    static constexpr uint32_t kSymStates[] = {1024u, 2560u, 6144u, 16384u, 32768u, 65536u, 131072u};
    rb.symex_max_depth  = 48u << shift;
    rb.symex_max_states = kSymStates[shift];

    return rb;
}

ChcParams ChcParams::from_option_map(const OptionMap& opts) {
    ChcParams p;
    p.engine = opts.chc_engine();
    p.preprocess = opts.chc_preprocess();
    p.template_interp = opts.chc_template_interp();
    p.accel = opts.chc_accel();
    p.bv_encoding = opts.chc_bv_encoding();
    p.verify_solution = opts.chc_verify_solution();
    p.produce_proofs = opts.produce_proofs() || opts.effective_proof_mode() != ProofMode::NONE;
    p.max_iterations = static_cast<uint32_t>(opts.chc_max_iterations());
    p.symex_max_depth = static_cast<uint32_t>(opts.chc_symex_max_depth());
    p.symex_timeout_ms = opts.chc_symex_timeout_ms();
    p.array_split = opts.chc_array_split();
    p.adt_expand = opts.chc_adt_expand();
    p.use_global_guidance = opts.chc_global_guidance();
    p.enable_bit_ic3 = opts.chc_bit_ic3();
    p.enable_quic3 = opts.chc_quic3();
    p.enable_tpa = opts.chc_tpa();
    p.enable_kind = opts.chc_kind();
    p.enable_ice = opts.chc_ice();
    p.enable_ice_sfa = opts.chc_ice_sfa();
    p.enable_ice_sfa_joint = opts.chc_ice_sfa_joint();
    p.enable_str_exact_teacher = opts.chc_str_exact_teacher();
    p.ice_sfa_max_states_per_rel = static_cast<uint32_t>(opts.chc_ice_sfa_max_states_per_rel());
    p.ice_sfa_max_total_states = static_cast<uint32_t>(opts.chc_ice_sfa_max_total_states());
    p.ice_sfa_max_minterms = static_cast<uint32_t>(opts.chc_ice_sfa_max_minterms());
    p.enable_symabs = opts.chc_symabs();
    p.symabs_domain = opts.chc_symabs_domain();
    p.symabs_lbe = opts.chc_symabs_lbe();
    p.symabs_widening_delay = static_cast<uint32_t>(opts.chc_symabs_widening_delay());
    p.symabs_narrowing_iters = static_cast<uint32_t>(opts.chc_symabs_narrowing_iters());
    p.symabs_max_oct_cluster = static_cast<uint32_t>(opts.chc_symabs_max_oct_cluster());
    p.symabs_partition_bits = static_cast<uint32_t>(opts.chc_symabs_partition_bits());
    p.share_hints = opts.chc_share_hints();
    p.portfolio_max_rounds = static_cast<uint32_t>(opts.chc_portfolio_max_rounds());
    p.timeout_ms = opts.timeout_ms();
    p.resource_limit = opts.resource_limit();
    p.sat_solver = opts.sat_solver();
    p.logger = &opts.logger();
    return p;
}

ChcSolver::ChcSolver(Theory& th) : th_(th) {}

ChcSolveResult ChcSolver::solve_core_non_bv(
    const ChcProblem& prob,
    const std::unordered_map<uint32_t, std::vector<Term*>>& seed_preds,
    const std::unordered_map<uint32_t, std::vector<Term*>>& spacer_covers,
    const TimeoutHandler* timeout,
    const CoreNonBvOptions& opts) {
    ChcSolveResult out;
    std::vector<ChcStageTrace>& trace = opts.trace_sink ? *opts.trace_sink : out.stats.stage_trace;
    ChcProblemFeatures profile = analyze_problem_features(prob);
    const bool bv_native = (params_.bv_encoding == "native");
    if (opts.prefer_cegar) {
        profile.spacer_first = false;
    }

    auto terminated = [&]() -> bool {
        return timeout && timeout->is_termination_requested();
    };
    auto set_term_reason = [&]() {
        if (!timeout) return;
        if (timeout->is_cancelled()) out.reason_unknown = "cancelled";
        else if (auto* bt = dynamic_cast<const ScopedBudgetTimeout*>(timeout); bt && bt->is_resource_out()) {
            out.reason_unknown = "resource-out";
        } else {
            out.reason_unknown = "timeout";
        }
    };

    // Shared Karr affine pre-analysis (computed at most once across all engines in this call!)
    std::vector<RelAffineInvariant> karr_invs;
    bool karr_computed = false;
    std::unordered_map<uint32_t, std::vector<Term*>> local_cegar_preds = seed_preds;
    std::unordered_map<uint32_t, std::vector<Term*>> local_spacer_lemmas = spacer_covers;
    std::unordered_map<uint32_t, std::vector<Term*>> cegar_spacer_hints;
    auto& shared_cegar_preds = opts.shared_cegar_inout ? *opts.shared_cegar_inout : local_cegar_preds;
    auto& shared_spacer_lemmas = opts.shared_spacer_inout ? *opts.shared_spacer_inout : local_spacer_lemmas;

    auto ensure_karr_analyzed = [&]() {
        if (karr_computed || terminated() || !params_.share_hints) return;
        const auto explicit_eid = parse_engine_id(params_.engine);
        const bool engine_uses_karr_hints =
            !explicit_eid.has_value() ||
            engine_contract(*explicit_eid).consumes_hints != ChcHintCaps::None;
        if (engine_uses_karr_hints && !profile.has_any_quantifiers() &&
            (profile.has_ints || profile.has_reals) && !profile.has_bv &&
            profile.num_rels <= 256) {
            // Only apply a proportional wall-clock safety cap when a global timeout is set;
            // otherwise Karr runs deterministically under its built-in step bound.
            const int64_t karr_cap_ms = compute_proportional_wall_cap_ms(timeout, 10);
            ScopedSliceBudget karr_budget(timeout, karr_cap_ms, 0);
            karr_invs = KarrAffineAnalyzer::analyze(prob, &karr_budget);
            karr_computed = true;
            auto karr_exported = KarrAffineAnalyzer::export_invariants(
                prob, karr_invs, /*include_unreachable_false=*/true);
            const size_t max_karr = (prob.rels.size() > 48) ? 8u : 24u;
            merge_term_hints(shared_spacer_lemmas, karr_exported, max_karr + 16u, 64u,
                             /*allow_false=*/true, th_);
        }
    };
    if (!profile.linear_modulo_helpers && !profile.pure_lra_lin) {
        ensure_karr_analyzed();
    }

    auto wall_cap_ms = [&](int pct_of_rem) -> int64_t {
        return compute_proportional_wall_cap_ms(timeout, pct_of_rem);
    };

    bool kind_inapplicable = false;
    bool tpa_inapplicable = false;
    bool bit_ic3_inapplicable = false;
    bool ice_inapplicable = false;
    bool symabs_inapplicable = false;

    // Persistent, resumable engine sessions across Round 1 and Rounds 2..N
    std::unique_ptr<ChcSpacerSession> spacer_sess;
    std::unique_ptr<ChcKindSession> kind_sess;
    std::unique_ptr<ChcTpaSession> tpa_sess;
    std::unique_ptr<ChcIceSession> ice_sess;
    std::unique_ptr<ChcSymAbsSession> symabs_sess;
    uint32_t spacer_prev_lemmas = 0;
    uint32_t tpa_prev_refs = 0;
    uint32_t ice_prev_iters = 0;
    uint32_t symabs_prev_iters = 0;
    uint32_t symabs_prev_alpha = 0;

    auto run_symex = [&](uint32_t depth, uint32_t max_states, int64_t cap_ms,
                         uint64_t slice_rlimit, bool dfs, uint32_t round) -> bool {
        if (terminated()) return false;
        const auto t_start = Clock::now();
        ScopedSliceBudget slice(timeout, cap_ms, slice_rlimit);
        SymexConfig sc;
        sc.max_depth = depth;
        sc.max_states = max_states;
        sc.max_states_per_rel = (max_states == 0u) ? 0u : std::max<uint32_t>(128u, max_states / 2u);
        sc.timeout_ms = 0; // Governed by ScopedSliceBudget (rlimit + optional global wall cap)
        sc.use_dfs = dfs;
        sc.use_loop_acceleration = params_.accel;
        sc.sat_solver = params_.sat_solver;
        SymexResult sr = ChcSymex::solve(prob, sc, &slice);
        out.stats.symex_states += sr.states_explored;
        out.stats.accel_clauses = std::max<uint64_t>(out.stats.accel_clauses, sr.accel_clauses_added);
        const bool wall_tmo = slice.is_wall_timed_out() || terminated();
        const bool rlim_out = slice.is_slice_rlimit_out();
        trace.push_back(ChcStageTrace{
            "symex", round, cap_ms, slice_rlimit, slice.resource_used(), elapsed_ms_since(t_start),
            classify_stage_outcome(sr.status, "", wall_tmo, rlim_out)});
        if (sr.status == LBool::UNSAT) {
            out.status = LBool::UNSAT;
            out.cex = std::move(sr.cex);
            out.stats.winning_engine = "symex";
            return true;
        }
        if (sr.status == LBool::SAT) {
            out.status = LBool::SAT;
            out.solution = std::move(sr.solution);
            out.stats.winning_engine = "symex";
            return true;
        }
        return false;
    };

    auto run_cegar = [&](bool use_tmpl, uint32_t max_iters, int64_t cap_ms,
                         uint64_t slice_rlimit, uint32_t round,
                         uint32_t max_abs_states = 4096u) -> bool {
        if (terminated()) return false;
        const auto t_start = Clock::now();
        ScopedSliceBudget slice(timeout, cap_ms, slice_rlimit);
        CegarConfig cc;
        cc.use_template_interp = use_tmpl;
        cc.use_interval_mining = true;
        cc.use_loop_acceleration = params_.accel;
        cc.max_iterations = max_iters;
        cc.max_abstract_states = max_abs_states;
        cc.sat_solver = params_.sat_solver;
        cc.initial_preds = params_.share_hints ? shared_cegar_preds : seed_preds;
        cc.precomputed_karr = (params_.share_hints && karr_computed) ? &karr_invs : nullptr;
        CegarResult cr = ChcCegar::solve(prob, cc, &slice);
        out.stats.cegar_refinements += cr.refinements;
        out.stats.cegar_preds = std::max<uint64_t>(out.stats.cegar_preds, cr.total_preds);
        out.stats.accel_clauses = std::max<uint64_t>(out.stats.accel_clauses, cr.accel_clauses_added);
        const bool wall_tmo = slice.is_wall_timed_out() || terminated();
        const bool rlim_out = slice.is_slice_rlimit_out();
        trace.push_back(ChcStageTrace{
            "cegar", round, cap_ms, slice_rlimit, slice.resource_used(), elapsed_ms_since(t_start),
            classify_stage_outcome(cr.status, cr.reason_unknown, wall_tmo, rlim_out)});
        if (cr.status == LBool::SAT) {
            out.status = LBool::SAT;
            out.solution = std::move(cr.solution);
            out.stats.winning_engine = "cegar";
            return true;
        }
        if (cr.status == LBool::UNSAT) {
            out.status = LBool::UNSAT;
            out.cex = std::move(cr.cex);
            out.stats.winning_engine = "cegar";
            return true;
        }
        // Keep CEGAR predicate hints separate from clean Karr/cover Spacer lemmas; live Spacer
        // sessions only accept hints proven globally 1-inductive (INF_LEVEL).
        if (params_.share_hints && !cr.discovered_preds.empty()) {
            if (can_share_hints(ChcEngineId::Cegar, ChcEngineId::Spacer, profile)) {
                merge_term_hints(cegar_spacer_hints, cr.discovered_preds, 8u, 14u,
                                 /*allow_false=*/false, th_);
            }
            if (can_share_hints(ChcEngineId::Cegar, ChcEngineId::Ice, profile)) {
                merge_term_hints(shared_cegar_preds, cr.discovered_preds, 24u, 24u,
                                 /*allow_false=*/false, th_);
            }
        }
        if (!cr.reason_unknown.empty()) out.reason_unknown = cr.reason_unknown;
        return false;
    };

    auto run_spacer = [&](uint32_t max_lvl, uint32_t max_pobs, int64_t cap_ms,
                          uint64_t slice_rlimit, uint32_t round) -> bool {
        if (terminated()) return false;
        const auto t_start = Clock::now();
        ScopedSliceBudget slice(timeout, cap_ms, slice_rlimit);
        if (!spacer_sess) {
            SpacerConfig sc;
            sc.max_level = max_lvl;
            sc.max_pobs = max_pobs;
            sc.use_mbp = true;
            sc.use_interp_gen = true;
            sc.use_global_guidance = params_.use_global_guidance;
            sc.use_karr_invariants = !(params_.share_hints && karr_computed);
            sc.sat_solver = params_.sat_solver;
            sc.initial_lemmas = params_.share_hints ? shared_spacer_lemmas : spacer_covers;
            spacer_sess = std::make_unique<ChcSpacerSession>(prob, sc);
        } else if (params_.share_hints && !shared_spacer_lemmas.empty()) {
            // Only inject proven globally 1-inductive (INF_LEVEL) hints into a live session.
            spacer_sess->add_hints(shared_spacer_lemmas, &slice, /*inductive_only=*/true);
        }
        // Only try compact CEGAR hints on Round 2, strictly filtered to globally 1-inductive lemmas.
        if (params_.share_hints && round == 2u && !cegar_spacer_hints.empty() &&
            can_share_hints(ChcEngineId::Cegar, ChcEngineId::Spacer, profile)) {
            std::unordered_map<uint32_t, std::vector<Term*>> compact_hints;
            merge_term_hints(compact_hints, cegar_spacer_hints, 8u, 14u,
                             /*allow_false=*/false, th_);
            spacer_sess->add_hints(compact_hints, &slice, /*inductive_only=*/true);
        }
        SpacerResult sr = spacer_sess->run(max_lvl, max_pobs, &slice);
        if (sr.lemmas_learned > spacer_prev_lemmas) {
            out.stats.spacer_lemmas += (sr.lemmas_learned - spacer_prev_lemmas);
            spacer_prev_lemmas = sr.lemmas_learned;
        }
        out.stats.spacer_max_level = std::max<uint64_t>(out.stats.spacer_max_level, sr.max_level_reached);
        if (!sr.frames.empty()) {
            if (params_.share_hints &&
                can_share_hints(ChcEngineId::Spacer, ChcEngineId::Cegar, profile)) {
                harvest_spacer_frames(sr.frames, shared_cegar_preds, th_);
            }
            out.spacer_frames = std::move(sr.frames);
        }
        const bool wall_tmo = slice.is_wall_timed_out() || terminated();
        const bool rlim_out = slice.is_slice_rlimit_out();
        trace.push_back(ChcStageTrace{
            "spacer", round, cap_ms, slice_rlimit, slice.resource_used(), elapsed_ms_since(t_start),
            classify_stage_outcome(sr.status, sr.reason_unknown, wall_tmo, rlim_out)});
        if (sr.status == LBool::SAT) {
            out.status = LBool::SAT;
            out.solution = std::move(sr.solution);
            out.stats.winning_engine = "spacer";
            return true;
        }
        if (sr.status == LBool::UNSAT) {
            out.status = LBool::UNSAT;
            out.cex = std::move(sr.cex);
            out.stats.winning_engine = "spacer";
            return true;
        }
        if (!sr.reason_unknown.empty()) out.reason_unknown = sr.reason_unknown;
        return false;
    };

    auto run_kind = [&](uint32_t max_k, int64_t cap_ms, uint64_t slice_rlimit, uint32_t round) -> bool {
        if (terminated()) return false;
        const auto t_start = Clock::now();
        if (ChcApplicability app = check_engine_contract(ChcEngineId::Kind, profile, bv_native);
            !app.applicable) {
            kind_inapplicable = true;
            trace.push_back(ChcStageTrace{
                "kind", round, cap_ms, slice_rlimit, 0, elapsed_ms_since(t_start), "inapplicable"});
            if (out.reason_unknown.empty()) out.reason_unknown = std::move(app.reason);
            return false;
        }
        ScopedSliceBudget slice(timeout, cap_ms, slice_rlimit);
        if (!kind_sess) {
            KindConfig kc;
            kc.max_k = max_k;
            kc.use_karr_invariants = true;
            kc.use_interval_bounds = true;
            kc.use_inductive_strengthening = true;
            kc.use_cti_strengthening = true;
            kc.use_mbp_synthesis = true;
            kc.inline_chains = true;
            kc.verify_solution = params_.verify_solution;
            kc.sat_solver = params_.sat_solver;
            kind_sess = std::make_unique<ChcKindSession>(prob, kc);
        }
        KindResult kr = kind_sess->run(max_k, &slice);
        out.stats.kind_k_reached = std::max<uint64_t>(out.stats.kind_k_reached, kr.k_reached);
        const bool wall_tmo = slice.is_wall_timed_out() || terminated();
        const bool rlim_out = slice.is_slice_rlimit_out();
        std::string outcome = classify_stage_outcome(kr.status, kr.reason_unknown, wall_tmo, rlim_out);
        if (outcome == "inapplicable") kind_inapplicable = true;
        trace.push_back(ChcStageTrace{
            "kind", round, cap_ms, slice_rlimit, slice.resource_used(),
            elapsed_ms_since(t_start), std::move(outcome)});
        if (kr.status == LBool::SAT) {
            out.status = LBool::SAT;
            out.solution = std::move(kr.solution);
            out.stats.winning_engine = "kind";
            return true;
        }
        if (kr.status == LBool::UNSAT) {
            out.status = LBool::UNSAT;
            out.cex = std::move(kr.cex);
            out.stats.winning_engine = "kind";
            return true;
        }
        if (!kr.reason_unknown.empty()) out.reason_unknown = kr.reason_unknown;
        return false;
    };

    auto run_tpa = [&](uint32_t max_lvl, uint32_t max_refs, int64_t cap_ms,
                       uint64_t slice_rlimit, uint32_t round) -> bool {
        if (terminated()) return false;
        const auto t_start = Clock::now();
        if (ChcApplicability app = check_engine_contract(ChcEngineId::Tpa, profile, bv_native);
            !app.applicable) {
            tpa_inapplicable = true;
            trace.push_back(ChcStageTrace{
                "tpa", round, cap_ms, slice_rlimit, 0, elapsed_ms_since(t_start), "inapplicable"});
            if (out.reason_unknown.empty()) out.reason_unknown = std::move(app.reason);
            return false;
        }
        ScopedSliceBudget slice(timeout, cap_ms, slice_rlimit);
        if (!tpa_sess) {
            TpaConfig tc;
            tc.max_level = max_lvl;
            tc.max_refinements = max_refs;
            tc.inline_chains = true;
            tc.use_karr_invariants = true;
            tc.use_mbp = true;
            tc.verify_solution = params_.verify_solution;
            tc.sat_solver = params_.sat_solver;
            tpa_sess = std::make_unique<ChcTpaSession>(prob, tc);
        }
        TpaResult tr = tpa_sess->run(max_lvl, max_refs, &slice);
        if (tr.refinements > tpa_prev_refs) {
            out.stats.tpa_refinements += (tr.refinements - tpa_prev_refs);
            tpa_prev_refs = tr.refinements;
        }
        const bool wall_tmo = slice.is_wall_timed_out() || terminated();
        const bool rlim_out = slice.is_slice_rlimit_out();
        std::string outcome = classify_stage_outcome(tr.status, tr.reason_unknown, wall_tmo, rlim_out);
        if (outcome == "inapplicable") tpa_inapplicable = true;
        trace.push_back(ChcStageTrace{
            "tpa", round, cap_ms, slice_rlimit, slice.resource_used(),
            elapsed_ms_since(t_start), std::move(outcome)});
        if (tr.status == LBool::SAT) {
            out.status = LBool::SAT;
            out.solution = std::move(tr.solution);
            out.stats.winning_engine = "tpa";
            return true;
        }
        if (tr.status == LBool::UNSAT) {
            out.status = LBool::UNSAT;
            out.cex = std::move(tr.cex);
            out.stats.winning_engine = "tpa";
            return true;
        }
        if (!tr.reason_unknown.empty()) out.reason_unknown = tr.reason_unknown;
        return false;
    };

    auto run_bit_ic3 = [&](uint32_t max_lvl, uint32_t max_pobs, int64_t cap_ms,
                           uint64_t slice_rlimit, uint32_t round) -> bool {
        if (terminated()) return false;
        const auto t_start = Clock::now();
        BitIc3Config bc;
        bc.max_level = max_lvl;
        bc.max_pobs = max_pobs;
        bc.verify_result = params_.verify_solution;
        bc.sat_solver = params_.sat_solver;
        std::string inapp;
        if (!ChcBitIc3::is_applicable(prob, bc, &inapp)) {
            bit_ic3_inapplicable = true;
            trace.push_back(ChcStageTrace{
                "bit-ic3", round, cap_ms, slice_rlimit, 0, elapsed_ms_since(t_start), "inapplicable"});
            return false;
        }
        ScopedSliceBudget slice(timeout, cap_ms, slice_rlimit);
        BitIc3Result br = ChcBitIc3::solve(prob, bc, &slice);
        out.stats.bit_ic3_lemmas += br.lemmas_learned;
        const bool wall_tmo = slice.is_wall_timed_out() || terminated();
        const bool rlim_out = slice.is_slice_rlimit_out();
        std::string outcome = classify_stage_outcome(br.status, br.reason_unknown, wall_tmo, rlim_out);
        if (outcome == "inapplicable") bit_ic3_inapplicable = true;
        trace.push_back(ChcStageTrace{
            "bit-ic3", round, cap_ms, slice_rlimit, slice.resource_used(),
            elapsed_ms_since(t_start), std::move(outcome)});
        if (br.status == LBool::SAT) {
            out.status = LBool::SAT;
            out.solution = std::move(br.solution);
            out.stats.winning_engine = "bit-ic3";
            return true;
        }
        if (br.status == LBool::UNSAT) {
            out.status = LBool::UNSAT;
            out.cex = std::move(br.cex);
            out.stats.winning_engine = "bit-ic3";
            return true;
        }
        if (!br.reason_unknown.empty()) out.reason_unknown = br.reason_unknown;
        return false;
    };

    auto run_ice = [&](uint32_t max_iters, uint32_t max_samples, int64_t cap_ms,
                       uint64_t slice_rlimit, uint32_t round) -> bool {
        if (terminated()) return false;
        const auto t_start = Clock::now();
        std::string inapp;
        if (ChcApplicability app = check_engine_contract(ChcEngineId::Ice, profile, bv_native);
            !app.applicable) {
            ice_inapplicable = true;
            trace.push_back(ChcStageTrace{
                "ice", round, cap_ms, slice_rlimit, 0, elapsed_ms_since(t_start), "inapplicable"});
            if (out.reason_unknown.empty()) out.reason_unknown = std::move(app.reason);
            return false;
        }
        if (!ChcIce::is_applicable(prob, &inapp)) {
            ice_inapplicable = true;
            trace.push_back(ChcStageTrace{
                "ice", round, cap_ms, slice_rlimit, 0, elapsed_ms_since(t_start), "inapplicable"});
            if (out.reason_unknown.empty() && !inapp.empty()) out.reason_unknown = inapp;
            return false;
        }
        ScopedSliceBudget slice(timeout, cap_ms, slice_rlimit);
        if (!ice_sess) {
            IceConfig ic;
            ic.max_iterations = max_iters;
            ic.max_samples = max_samples;
            ic.use_karr_invariants = !(params_.share_hints && karr_computed);
            ic.precomputed_karr = (params_.share_hints && karr_computed) ? &karr_invs : nullptr;
            ic.verify_solution = params_.verify_solution;
            ic.enable_sfa_learning = params_.enable_ice_sfa;
            ic.enable_sfa_joint = params_.enable_ice_sfa_joint;
            ic.enable_str_exact_teacher = params_.enable_str_exact_teacher;
            ic.sfa_max_states_per_rel = params_.ice_sfa_max_states_per_rel;
            ic.sfa_max_total_states = params_.ice_sfa_max_total_states;
            ic.sfa_max_minterms = params_.ice_sfa_max_minterms;
            ic.sat_solver = params_.sat_solver;
            ic.initial_quals =
                (params_.share_hints && can_share_hints(ChcEngineId::Cegar, ChcEngineId::Ice, profile))
                    ? shared_cegar_preds
                    : seed_preds;
            if (params_.share_hints && can_share_hints(ChcEngineId::Spacer, ChcEngineId::Ice, profile)) {
                merge_term_hints(ic.initial_quals, shared_spacer_lemmas, 24u, 32u,
                                 /*allow_false=*/false, th_);
            }
            ice_sess = std::make_unique<ChcIceSession>(prob, ic);
        } else if (params_.share_hints) {
            if (can_share_hints(ChcEngineId::Cegar, ChcEngineId::Ice, profile)) {
                ice_sess->add_qualifiers(shared_cegar_preds);
            }
            if (can_share_hints(ChcEngineId::Spacer, ChcEngineId::Ice, profile)) {
                ice_sess->add_qualifiers(shared_spacer_lemmas);
            }
        }
        IceResult ir = ice_sess->run(max_iters, max_samples, &slice);
        if (ir.iterations > ice_prev_iters) {
            out.stats.ice_iterations += (ir.iterations - ice_prev_iters);
            ice_prev_iters = ir.iterations;
        }
        out.stats.ice_samples = std::max<uint64_t>(out.stats.ice_samples,
                                                   static_cast<uint64_t>(ir.pos_samples) + ir.neg_samples);
        const bool wall_tmo = slice.is_wall_timed_out() || terminated();
        const bool rlim_out = slice.is_slice_rlimit_out();
        std::string outcome = classify_stage_outcome(ir.status, ir.reason_unknown, wall_tmo, rlim_out);
        if (outcome == "inapplicable") ice_inapplicable = true;
        trace.push_back(ChcStageTrace{
            "ice", round, cap_ms, slice_rlimit, slice.resource_used(),
            elapsed_ms_since(t_start), std::move(outcome)});
        if (ir.status == LBool::SAT) {
            out.status = LBool::SAT;
            out.solution = std::move(ir.solution);
            out.stats.winning_engine = "ice";
            return true;
        }
        if (ir.status == LBool::UNSAT) {
            out.status = LBool::UNSAT;
            out.cex = std::move(ir.cex);
            out.stats.winning_engine = "ice";
            return true;
        }
        if (params_.share_hints && !ir.discovered_quals.empty() &&
            can_share_hints(ChcEngineId::Ice, ChcEngineId::Cegar, profile)) {
            merge_term_hints(shared_cegar_preds, ir.discovered_quals, 16u, 24u,
                             /*allow_false=*/false, th_);
        }
        if (!ir.reason_unknown.empty()) out.reason_unknown = ir.reason_unknown;
        return false;
    };

    auto run_symabs = [&](uint32_t max_iters, int64_t cap_ms, uint64_t slice_rlimit,
                          uint32_t round, bool escalate_before_run, bool single_engine_auto) -> bool {
        if (terminated()) return false;
        const auto t_start = Clock::now();
        std::string inapp;
        if (ChcApplicability app = check_engine_contract(ChcEngineId::SymAbs, profile, bv_native);
            !app.applicable) {
            symabs_inapplicable = true;
            trace.push_back(ChcStageTrace{
                "symabs", round, cap_ms, slice_rlimit, 0, elapsed_ms_since(t_start), "inapplicable"});
            if (out.reason_unknown.empty()) out.reason_unknown = std::move(app.reason);
            return false;
        }
        if (!ChcSymAbs::is_applicable(prob, &inapp)) {
            symabs_inapplicable = true;
            trace.push_back(ChcStageTrace{
                "symabs", round, cap_ms, slice_rlimit, 0, elapsed_ms_since(t_start), "inapplicable"});
            if (out.reason_unknown.empty() && !inapp.empty()) out.reason_unknown = inapp;
            return false;
        }
        ScopedSliceBudget slice(timeout, cap_ms, slice_rlimit);
        SymAbsConfig sc;
        sc.domain = parse_symabs_domain(params_.symabs_domain);
        sc.enable_lbe = params_.symabs_lbe;
        sc.widening_delay = params_.symabs_widening_delay;
        sc.narrowing_iters = params_.symabs_narrowing_iters;
        sc.max_oct_cluster = params_.symabs_max_oct_cluster;
        sc.max_partition_bits = params_.symabs_partition_bits;
        sc.max_iterations = max_iters;
        sc.verify_solution = params_.verify_solution;
        sc.sat_solver = params_.sat_solver;
        sc.precomputed_karr = (params_.share_hints && karr_computed) ? &karr_invs : nullptr;

        SymAbsResult sr;
        if (single_engine_auto) {
            sr = ChcSymAbs::solve(prob, sc, &slice);
            out.stats.symabs_iterations += sr.iterations;
            out.stats.symabs_alpha_calls += sr.alpha_calls;
        } else {
            if (!symabs_sess) {
                symabs_sess = std::make_unique<ChcSymAbsSession>(prob, sc);
            } else if (escalate_before_run) {
                if (!symabs_sess->escalate_domain()) {
                    symabs_inapplicable = true;
                    return false;
                }
            }
            sr = symabs_sess->run(max_iters, &slice);
            if (sr.iterations > symabs_prev_iters) {
                out.stats.symabs_iterations += (sr.iterations - symabs_prev_iters);
                symabs_prev_iters = sr.iterations;
            }
            if (sr.alpha_calls > symabs_prev_alpha) {
                out.stats.symabs_alpha_calls += (sr.alpha_calls - symabs_prev_alpha);
                symabs_prev_alpha = sr.alpha_calls;
            }
        }
        const bool wall_tmo = slice.is_wall_timed_out() || terminated();
        const bool rlim_out = slice.is_slice_rlimit_out();
        std::string outcome = classify_stage_outcome(sr.status, sr.reason_unknown, wall_tmo, rlim_out);
        if (outcome == "inapplicable") symabs_inapplicable = true;
        trace.push_back(ChcStageTrace{
            "symabs", round, cap_ms, slice_rlimit, slice.resource_used(),
            elapsed_ms_since(t_start), std::move(outcome)});
        if (sr.status == LBool::SAT) {
            out.status = LBool::SAT;
            out.solution = std::move(sr.solution);
            out.stats.winning_engine = "symabs";
            return true;
        }
        if (sr.status == LBool::UNSAT) {
            out.status = LBool::UNSAT;
            out.cex = std::move(sr.cex);
            out.stats.winning_engine = "symabs";
            return true;
        }
        if (params_.share_hints && !sr.inductive_invariants.empty()) {
            size_t exported_cnt = 0;
            for (const auto& [rid, vec] : sr.inductive_invariants) exported_cnt += vec.size();
            out.stats.symabs_invariants_exported += exported_cnt;
            if (can_share_hints(ChcEngineId::SymAbs, ChcEngineId::Spacer, profile)) {
                merge_term_hints(shared_spacer_lemmas, sr.inductive_invariants, 24u, 32u,
                                 /*allow_false=*/true, th_);
            }
            if (can_share_hints(ChcEngineId::SymAbs, ChcEngineId::Cegar, profile)) {
                merge_term_hints(shared_cegar_preds, sr.inductive_invariants, 24u, 32u,
                                 /*allow_false=*/false, th_);
            }
        }
        if (!sr.reason_unknown.empty()) out.reason_unknown = sr.reason_unknown;
        return false;
    };

    // Single-engine explicit modes (strictly single-engine: never switch engines,
    // and uncap internal step/POB/sample limits unless explicitly bounded by user params)
    if (params_.engine == "symex") {
        const uint32_t d =
            params_.symex_max_depth > 0 ? params_.symex_max_depth : params_.max_iterations;
        if (!run_symex(d, /*max_states=*/0u, 0, 0, false, 1u)) {
            out.status = LBool::UNKNOWN;
            if (terminated()) set_term_reason();
            else if (out.reason_unknown.empty()) out.reason_unknown = "symex-depth-limit";
        }
        return out;
    }

    if (params_.engine == "cegar") {
        if (!run_cegar(params_.template_interp, params_.max_iterations, 0, 0, 1u,
                       /*max_abs_states=*/0u)) {
            out.status = LBool::UNKNOWN;
            if (terminated()) set_term_reason();
        }
        return out;
    }

    if (params_.engine == "spacer") {
        const uint32_t ml = params_.max_iterations > 0 ? params_.max_iterations : 1000000u;
        if (!run_spacer(ml, /*max_pobs=*/0u, 0, 0, 1u)) {
            out.status = LBool::UNKNOWN;
            if (terminated()) set_term_reason();
        }
        return out;
    }

    if (params_.engine == "kind") {
        const uint32_t mk = params_.max_iterations > 0 ? params_.max_iterations : 1000000u;
        if (!run_kind(mk, 0, 0, 1u)) {
            out.status = LBool::UNKNOWN;
            if (terminated()) set_term_reason();
        }
        return out;
    }

    if (params_.engine == "tpa") {
        const uint32_t ml = params_.max_iterations > 0 ? params_.max_iterations : 60u;
        if (!run_tpa(ml, /*max_refs=*/0u, 0, 0, 1u)) {
            out.status = LBool::UNKNOWN;
            if (terminated()) set_term_reason();
        }
        return out;
    }

    if (params_.engine == "ice") {
        if (!run_ice(params_.max_iterations, /*max_samples=*/0u, 0, 0, 1u)) {
            out.status = LBool::UNKNOWN;
            if (terminated()) set_term_reason();
        }
        return out;
    }

    if (params_.engine == "symabs") {
        if (!run_symabs(params_.max_iterations, 0, 0, 1u, false, /*single_engine_auto=*/true)) {
            out.status = LBool::UNKNOWN;
            if (terminated()) set_term_reason();
        }
        return out;
    }

    // Single escalated round at fixed scale r >= 2 (invoked from BV-Int escalation loop)
    if (opts.fixed_round_scale >= 2u) {
        const uint32_t r = opts.fixed_round_scale;
        const uint32_t max_r = std::max<uint32_t>(r, params_.portfolio_max_rounds);
        const bool use_tmpl = (r == 2u || r % 2u == 1u) ? params_.template_interp : false;
        const bool large_nl_arith_esc = !opts.prefer_cegar &&
                                        (prob.has_ints() || prob.has_reals()) &&
                                        !prob.has_bv() && !prob.has_arrays() && !prob.has_datatypes() &&
                                        (profile.num_clauses >= 20 || profile.max_arity >= 8);
        // Alternate Spacer/CEGAR leadership across escalation rounds (r=2 Spacer-first, r=3 CEGAR-first, ...)
        const bool spacer_lead =
            !opts.prefer_cegar && (r % 2u == 0u) &&
            (profile.spacer_first || profile.pure_lia_lin || large_nl_arith_esc);
        const bool try_lin_ts = !opts.prefer_cegar && (profile.pure_lia_lin || profile.linear_modulo_helpers);
        const uint32_t n_slots = try_lin_ts ? 3u : 2u;

        auto inner_wall_cap = [&](uint32_t slots_left, int64_t rb_base) -> int64_t {
            const int64_t rem = remaining_ms_or_unbounded(timeout);
            if (rem < 0) return 0; // Unbounded: deterministic rlimit/step budget only
            if (slots_left <= 1u) return rem;
            return std::max<int64_t>(rb_base, (rem * 65) / 100);
        };
        auto run_esc_spacer = [&](uint32_t slots_left) -> bool {
            const int64_t rem = remaining_ms_or_unbounded(timeout);
            const ChcRoundBudget rb = compute_escalation_round_budget(r, max_r, rem, slots_left);
            const uint32_t sp_lvls = params_.max_iterations > 0 ? params_.max_iterations : rb.spacer_max_level;
            return run_spacer(sp_lvls, rb.spacer_max_pobs,
                              inner_wall_cap(slots_left, rb.base_slice_ms),
                              rb.base_slice_rlimit, r);
        };
        auto run_esc_cegar = [&](uint32_t slots_left) -> bool {
            const int64_t rem = remaining_ms_or_unbounded(timeout);
            const ChcRoundBudget rb = compute_escalation_round_budget(r, max_r, rem, slots_left);
            const uint32_t c_iters = params_.max_iterations > 0 ? params_.max_iterations : rb.cegar_max_iterations;
            return run_cegar(use_tmpl, c_iters,
                             inner_wall_cap(slots_left, rb.base_slice_ms),
                             rb.base_slice_rlimit, r);
        };

        if (spacer_lead) {
            if (run_esc_spacer(n_slots)) return out;
            if (terminated()) { out.status = LBool::UNKNOWN; set_term_reason(); return out; }
            if (try_lin_ts && params_.enable_tpa && !tpa_inapplicable) {
                const int64_t rem = remaining_ms_or_unbounded(timeout);
                const ChcRoundBudget rb = compute_escalation_round_budget(r, max_r, rem, 2u);
                if (run_tpa(rb.tpa_max_level, rb.tpa_max_refinements, rb.base_slice_ms,
                            rb.base_slice_rlimit, r)) {
                    return out;
                }
                if (terminated()) { out.status = LBool::UNKNOWN; set_term_reason(); return out; }
            }
            if (run_esc_cegar(1u)) return out;
        } else {
            if (run_esc_cegar(n_slots)) return out;
            if (terminated()) { out.status = LBool::UNKNOWN; set_term_reason(); return out; }
            if (run_esc_spacer(try_lin_ts ? 2u : 1u)) return out;
            if (terminated()) { out.status = LBool::UNKNOWN; set_term_reason(); return out; }
            if (try_lin_ts && params_.enable_kind && !kind_inapplicable) {
                const int64_t rem = remaining_ms_or_unbounded(timeout);
                const ChcRoundBudget rb = compute_escalation_round_budget(r, max_r, rem, 1u);
                if (run_kind(rb.kind_max_k, rb.base_slice_ms, rb.base_slice_rlimit, r)) return out;
            }
        }
        out.status = LBool::UNKNOWN;
        if (terminated()) set_term_reason();
        else if (out.reason_unknown.empty()) out.reason_unknown = "incomplete";
        return out;
    }

    // S3 Adaptive Cooperative Portfolio ("auto" / "portfolio"):
    const bool portfolio = (params_.engine == "portfolio");
    const uint32_t eff_max_rounds =
        (opts.fixed_round_scale == 1u) ? 1u : std::max<uint32_t>(1u, params_.portfolio_max_rounds);
    const bool can_escalate = (params_.max_iterations == 0 && eff_max_rounds > 1u);
    const uint32_t r1_cegar_iters =
        params_.max_iterations > 0 ? params_.max_iterations : (can_escalate ? 64u : 0u);

    // Round 1, Stage 1: Fast shallow BFS Symex (deterministic state/rlimit budget + optional wall cap)
    if (params_.symex_timeout_ms > 0 && !terminated()) {
        const bool fast_ts_mode = profile.pure_lra_lin || profile.linear_modulo_helpers;
        const int symex_pct = fast_ts_mode ? 4 : (profile.spacer_first ? 6 : 9);
        const uint64_t symex_rlim = fast_ts_mode ? 15000ULL : (profile.spacer_first ? 30000ULL : 50000ULL);
        const uint32_t base_sym_d = params_.symex_max_depth > 0 ? params_.symex_max_depth : 16u;
        const uint32_t quick_depth = fast_ts_mode
                                         ? std::min<uint32_t>(base_sym_d, 6u)
                                         : std::min<uint32_t>(base_sym_d, 10u);
        const uint32_t quick_states = (profile.spacer_first || fast_ts_mode) ? 256u : 512u;
        if (run_symex(quick_depth, quick_states, wall_cap_ms(symex_pct), symex_rlim, false, 1u)) {
            return out;
        }
    }
    if (terminated()) {
        out.status = LBool::UNKNOWN;
        set_term_reason();
        return out;
    }

    // Round 1, Stage 1b: Optional fast Symbolic Abstraction probe (opt-in via :chc.symabs=true).
    // Runs tight-budget Interval analysis first and feeds proven VerifiedInductive invariants
    // directly into Spacer (INF_LEVEL), CEGAR, and ICE.
    if (params_.enable_symabs && !symabs_inapplicable && !terminated() &&
        !profile.pure_bool && (profile.has_ints || profile.has_reals) && profile.max_arity <= 24u) {
        if (run_symabs(/*max_iters=*/64u, wall_cap_ms(8), 60000ULL, 1u, false, false)) {
            return out;
        }
        if (terminated()) {
            out.status = LBool::UNKNOWN;
            set_term_reason();
            return out;
        }
    }

    enum class ProfileBranch : uint8_t {
        Strings,
        LinearModuloHelpers,
        PureLraLin,
        SpacerFirst,
        General,
    };
    ProfileBranch branch = ProfileBranch::General;

    // Round 1: Feature-routed fast probes driven primarily by deterministic (step, rlimit) budgets,
    // with proportional wall-clock safety caps active ONLY when a global timeout is set.
    if (profile.has_strings && !profile.has_bv && !profile.has_arrays && !profile.has_datatypes) {
        branch = ProfileBranch::Strings;
        if (run_symex(12u, 256u, wall_cap_ms(12), 60000ULL, false, 1u)) return out;
        if (terminated()) { out.status = LBool::UNKNOWN; set_term_reason(); return out; }
        if (params_.enable_ice) {
            const uint32_t ice_iters = params_.max_iterations > 0 ? params_.max_iterations : 120u;
            const uint32_t ice_samples = can_escalate ? 2048u : 0u;
            const uint64_t ice_rlim = can_escalate ? 350000ULL : 0ULL;
            if (run_ice(ice_iters, ice_samples, wall_cap_ms(can_escalate ? 75 : 100), ice_rlim, 1u)) {
                return out;
            }
            if (terminated()) { out.status = LBool::UNKNOWN; set_term_reason(); return out; }
        }
    } else if (profile.linear_modulo_helpers && !profile.pure_bool && !opts.prefer_cegar) {
        branch = ProfileBranch::LinearModuloHelpers;
        if (params_.enable_kind) {
            if (run_kind(32u, wall_cap_ms(30), 150000ULL, 1u)) return out;
            if (terminated()) { out.status = LBool::UNKNOWN; set_term_reason(); return out; }
        }
        if (params_.enable_tpa) {
            if (run_tpa(18u, 320u, wall_cap_ms(25), 150000ULL, 1u)) return out;
            if (terminated()) { out.status = LBool::UNKNOWN; set_term_reason(); return out; }
        }
        ensure_karr_analyzed();
        {
            uint32_t sp_lvls = params_.max_iterations > 0 ? params_.max_iterations : 64u;
            if (run_spacer(sp_lvls, 2500u, wall_cap_ms(30), 150000ULL, 1u)) return out;
            if (terminated()) { out.status = LBool::UNKNOWN; set_term_reason(); return out; }
        }
        {
            const uint64_t cegar_rlim = can_escalate ? 200000ULL : 0ULL;
            if (run_cegar(params_.template_interp, r1_cegar_iters,
                          wall_cap_ms(can_escalate ? 35 : 100), cegar_rlim, 1u)) {
                return out;
            }
            if (terminated()) { out.status = LBool::UNKNOWN; set_term_reason(); return out; }
        }
    } else if (profile.pure_lra_lin && !opts.prefer_cegar) {
        branch = ProfileBranch::PureLraLin;
        if (params_.enable_kind) {
            if (run_kind(32u, wall_cap_ms(30), 150000ULL, 1u)) return out;
            if (terminated()) { out.status = LBool::UNKNOWN; set_term_reason(); return out; }
        }
        if (params_.enable_tpa) {
            if (run_tpa(18u, 320u, wall_cap_ms(25), 150000ULL, 1u)) return out;
            if (terminated()) { out.status = LBool::UNKNOWN; set_term_reason(); return out; }
        }
        ensure_karr_analyzed();
        {
            const bool complex_lra = (profile.max_arity >= 10 || profile.num_rels >= 3);
            uint32_t sp_lvls = params_.max_iterations > 0 ? params_.max_iterations : 64u;
            if (run_spacer(sp_lvls, complex_lra ? 6000u : 3000u,
                           wall_cap_ms(complex_lra ? 35 : 28),
                           complex_lra ? 250000ULL : 150000ULL, 1u)) {
                return out;
            }
            if (terminated()) { out.status = LBool::UNKNOWN; set_term_reason(); return out; }
        }
        {
            const uint64_t cegar_rlim = can_escalate ? 200000ULL : 0ULL;
            if (run_cegar(params_.template_interp, r1_cegar_iters,
                          wall_cap_ms(can_escalate ? 35 : 100), cegar_rlim, 1u)) {
                return out;
            }
            if (terminated()) { out.status = LBool::UNKNOWN; set_term_reason(); return out; }
        }
    } else if (profile.spacer_first) {
        branch = ProfileBranch::SpacerFirst;
        if (profile.pure_bool && params_.enable_bit_ic3) {
            if (run_bit_ic3(128u, 15000u, wall_cap_ms(20), 120000ULL, 1u)) return out;
            if (terminated()) {
                out.status = LBool::UNKNOWN;
                set_term_reason();
                return out;
            }
        }

        const bool big_or_bool = profile.large_lia_lin || profile.pure_bool;
        uint32_t sp_lvls = params_.max_iterations > 0 ? params_.max_iterations : 64u;
        if (run_spacer(sp_lvls, 3000u, wall_cap_ms(big_or_bool ? 25 : 22),
                       big_or_bool ? 200000ULL : 150000ULL, 1u)) {
            return out;
        }
        if (terminated()) {
            out.status = LBool::UNKNOWN;
            set_term_reason();
            return out;
        }

        if (params_.enable_kind) {
            if (run_kind(24u, wall_cap_ms(16), 100000ULL, 1u)) return out;
            if (terminated()) {
                out.status = LBool::UNKNOWN;
                set_term_reason();
                return out;
            }
        }

        if (!profile.pure_bool && params_.enable_tpa) {
            if (run_tpa(18u, 320u, wall_cap_ms(18), 100000ULL, 1u)) return out;
            if (terminated()) {
                out.status = LBool::UNKNOWN;
                set_term_reason();
                return out;
            }
        }

        const uint64_t cegar_rlim = can_escalate ? 200000ULL : 0ULL;
        if (run_cegar(params_.template_interp, r1_cegar_iters,
                      wall_cap_ms(can_escalate ? 35 : 100), cegar_rlim, 1u)) {
            return out;
        }
        if (terminated()) {
            out.status = LBool::UNKNOWN;
            set_term_reason();
            return out;
        }
    } else {
        branch = ProfileBranch::General;
        if (!opts.prefer_cegar && profile.pure_lia_lin && params_.enable_kind) {
            if (run_kind(16u, wall_cap_ms(12), 80000ULL, 1u)) return out;
            if (terminated()) {
                out.status = LBool::UNKNOWN;
                set_term_reason();
                return out;
            }
        }
        if (!opts.prefer_cegar && profile.pure_lia_lin && params_.enable_tpa) {
            if (run_tpa(16u, 256u, wall_cap_ms(14), 80000ULL, 1u)) return out;
            if (terminated()) {
                out.status = LBool::UNKNOWN;
                set_term_reason();
                return out;
            }
        }

        const bool large_nl_arith = !opts.prefer_cegar &&
                                    (prob.has_ints() || prob.has_reals()) &&
                                    !prob.has_bv() && !prob.has_arrays() && !prob.has_datatypes() &&
                                    (profile.num_clauses >= 20 || profile.max_arity >= 8);
        const bool adt_spacer_first = !opts.prefer_cegar && prob.has_datatypes() && !prob.has_bv();
        const bool spacer_lead_general = large_nl_arith || adt_spacer_first;
        if (spacer_lead_general) {
            uint32_t sp_lvls = params_.max_iterations > 0 ? params_.max_iterations : 64u;
            uint32_t sp_pobs = (profile.num_rels >= 12 || profile.max_arity >= 12) ? 8000u : 4000u;
            const uint64_t sp_rlim = can_escalate ? 250000ULL : 0ULL;
            if (run_spacer(sp_lvls, sp_pobs, wall_cap_ms(can_escalate ? 35 : 65), sp_rlim, 1u)) {
                return out;
            }
            if (terminated()) {
                out.status = LBool::UNKNOWN;
                set_term_reason();
                return out;
            }
        }

        const uint64_t cegar_rlim = can_escalate ? (opts.prefer_cegar ? 250000ULL : 180000ULL) : 0ULL;
        const int cegar_pct = opts.prefer_cegar ? 50 : (spacer_lead_general ? 35 : (portfolio ? 28 : 30));
        if (run_cegar(params_.template_interp, r1_cegar_iters,
                      wall_cap_ms(can_escalate ? cegar_pct : 100), cegar_rlim, 1u)) {
            return out;
        }
        if (terminated()) {
            out.status = LBool::UNKNOWN;
            set_term_reason();
            return out;
        }

        if (!spacer_lead_general) {
            uint32_t sp_lvls = params_.max_iterations > 0 ? params_.max_iterations : 64u;
            const uint64_t sp_rlim = can_escalate ? 200000ULL : 0ULL;
            if (run_spacer(sp_lvls, 2500u, wall_cap_ms(can_escalate ? 35 : 100), sp_rlim, 1u)) {
                return out;
            }
            if (terminated()) {
                out.status = LBool::UNKNOWN;
                set_term_reason();
                return out;
            }
        }

        // Round 1 ICE-DT slice on problems where data-driven decision-tree learning is orthogonal
        // to interpolation/PDR: non-linear CHCs, div/mod/nonlinear arithmetic, and ADT specs.
        const bool ice_r1_target = !opts.prefer_cegar && params_.enable_ice && !ice_inapplicable &&
                                   (!profile.is_linear || profile.has_div_mod ||
                                    profile.has_nonlinear_arith || profile.has_datatypes);
        if (ice_r1_target) {
            uint32_t ice_iters = params_.max_iterations > 0 ? params_.max_iterations : 80u;
            const uint64_t ice_rlim = can_escalate ? 120000ULL : 0ULL;
            if (run_ice(ice_iters, 2048u, wall_cap_ms(can_escalate ? 22 : 100), ice_rlim, 1u)) {
                return out;
            }
            if (terminated()) {
                out.status = LBool::UNKNOWN;
                set_term_reason();
                return out;
            }
        }
    }

    // Rounds 2 .. eff_max_rounds: Geometric Escalation Loop!
    // Scales deterministic resource budgets (300k -> 900k -> 2.7M -> 8.1M -> 24.3M) and
    // per-engine search limits, with proportional wall-clock caps ONLY when globally bounded.
    if (can_escalate && !terminated()) {
        enum class EscEngine : uint8_t {
            BitIc3,
            Kind,
            Tpa,
            Spacer,
            Cegar,
            Ice,
            SymAbs,
            ExtraHook,
            Symex,
        };
        const bool general_spacer_lead =
            !opts.prefer_cegar &&
            ((prob.has_datatypes() && !prob.has_bv()) ||
             ((prob.has_ints() || prob.has_reals()) &&
              !prob.has_bv() && !prob.has_arrays() && !prob.has_datatypes() &&
              (profile.num_clauses >= 20 || profile.max_arity >= 8)));
        for (uint32_t r = 2u; r <= eff_max_rounds && !terminated(); ++r) {
            const int64_t round_rem = remaining_ms_or_unbounded(timeout);
            if (round_rem >= 0 && round_rem <= 25) break;

            std::vector<EscEngine> plan;
            if (branch == ProfileBranch::Strings) {
                if (params_.enable_ice && !ice_inapplicable) plan.push_back(EscEngine::Ice);
                plan.push_back(EscEngine::Symex);
            } else if (branch == ProfileBranch::LinearModuloHelpers) {
                if (params_.enable_symabs && !symabs_inapplicable && r <= 3u) plan.push_back(EscEngine::SymAbs);
                if (params_.enable_kind && !kind_inapplicable) plan.push_back(EscEngine::Kind);
                if (params_.enable_tpa && !tpa_inapplicable) plan.push_back(EscEngine::Tpa);
                plan.push_back(EscEngine::Spacer);
                plan.push_back(EscEngine::Cegar);
                if (opts.extra_round_hook) plan.push_back(EscEngine::ExtraHook);
                plan.push_back(EscEngine::Symex);
            } else if (branch == ProfileBranch::PureLraLin) {
                if (params_.enable_symabs && !symabs_inapplicable && r <= 3u) plan.push_back(EscEngine::SymAbs);
                plan.push_back(EscEngine::Spacer);
                if (profile.max_arity < 16u) {
                    if (params_.enable_tpa && !tpa_inapplicable) plan.push_back(EscEngine::Tpa);
                    if (params_.enable_kind && !kind_inapplicable) plan.push_back(EscEngine::Kind);
                }
                plan.push_back(EscEngine::Cegar);
                if (params_.enable_ice && !ice_inapplicable && profile.max_arity < 16u) {
                    plan.push_back(EscEngine::Ice);
                }
                if (opts.extra_round_hook) plan.push_back(EscEngine::ExtraHook);
                plan.push_back(EscEngine::Symex);
            } else if (branch == ProfileBranch::SpacerFirst) {
                if (params_.enable_symabs && !symabs_inapplicable && !profile.pure_bool && r <= 3u) {
                    plan.push_back(EscEngine::SymAbs);
                }
                plan.push_back(EscEngine::Spacer);
                if (profile.pure_bool && params_.enable_bit_ic3 && !bit_ic3_inapplicable) {
                    plan.push_back(EscEngine::BitIc3);
                } else if (!profile.pure_bool && params_.enable_tpa && !tpa_inapplicable) {
                    plan.push_back(EscEngine::Tpa);
                }
                plan.push_back(EscEngine::Cegar);
                if (params_.enable_kind && !kind_inapplicable) {
                    plan.push_back(EscEngine::Kind);
                }
                if (params_.enable_ice && !ice_inapplicable && !profile.pure_bool && profile.max_arity < 16u) {
                    plan.push_back(EscEngine::Ice);
                }
                if (opts.extra_round_hook) plan.push_back(EscEngine::ExtraHook);
                plan.push_back(EscEngine::Symex);
            } else {
                if (params_.enable_symabs && !symabs_inapplicable && !profile.pure_bool && r <= 3u) {
                    plan.push_back(EscEngine::SymAbs);
                }
                if (general_spacer_lead) {
                    plan.push_back(EscEngine::Spacer);
                    plan.push_back(EscEngine::Cegar);
                } else {
                    plan.push_back(EscEngine::Cegar);
                    plan.push_back(EscEngine::Spacer);
                }
                if (params_.enable_ice && !ice_inapplicable) {
                    plan.push_back(EscEngine::Ice);
                }
                if (opts.extra_round_hook) plan.push_back(EscEngine::ExtraHook);
                if (!opts.prefer_cegar && profile.pure_lia_lin && params_.enable_kind && !kind_inapplicable) {
                    plan.push_back(EscEngine::Kind);
                }
                if (!opts.prefer_cegar && profile.pure_lia_lin && params_.enable_tpa && !tpa_inapplicable) {
                    plan.push_back(EscEngine::Tpa);
                }
                plan.push_back(EscEngine::Symex);
            }

            for (size_t idx = 0; idx < plan.size() && !terminated(); ++idx) {
                const int64_t rem = remaining_ms_or_unbounded(timeout);
                if (rem >= 0 && rem <= 25) break;

                uint32_t main_left = 0;
                for (size_t j = idx; j < plan.size(); ++j) {
                    if (plan[j] != EscEngine::Symex) ++main_left;
                }
                const ChcRoundBudget rb = compute_escalation_round_budget(
                    r, eff_max_rounds, rem, std::max<uint32_t>(1u, main_left));

                switch (plan[idx]) {
                    case EscEngine::BitIc3:
                        if (run_bit_ic3(rb.bit_ic3_max_level, rb.bit_ic3_max_pobs,
                                        rb.base_slice_ms, rb.base_slice_rlimit, r)) {
                            return out;
                        }
                        break;
                    case EscEngine::Kind:
                        if (run_kind(rb.kind_max_k, rb.base_slice_ms, rb.base_slice_rlimit, r)) {
                            return out;
                        }
                        break;
                    case EscEngine::Tpa:
                        if (run_tpa(rb.tpa_max_level, rb.tpa_max_refinements,
                                    rb.base_slice_ms, rb.base_slice_rlimit, r)) {
                            return out;
                        }
                        break;
                    case EscEngine::Spacer:
                        if (run_spacer(rb.spacer_max_level, rb.spacer_max_pobs,
                                       rb.base_slice_ms, rb.base_slice_rlimit, r)) {
                            return out;
                        }
                        break;
                    case EscEngine::Cegar: {
                        // Even rounds run plain tree-interp CEGAR; odd rounds re-enable template interp.
                        const bool use_tmpl = (r % 2u == 1u) ? params_.template_interp : false;
                        if (run_cegar(use_tmpl, rb.cegar_max_iterations,
                                      rb.base_slice_ms, rb.base_slice_rlimit, r)) {
                            return out;
                        }
                        break;
                    }
                    case EscEngine::Ice:
                        if (run_ice(rb.ice_max_iterations, rb.ice_max_samples,
                                    rb.base_slice_ms, rb.base_slice_rlimit, r)) {
                            return out;
                        }
                        break;
                    case EscEngine::SymAbs:
                        if (run_symabs(128u * r, rb.base_slice_ms, rb.base_slice_rlimit / 2ULL,
                                       r, /*escalate_before_run=*/true, false)) {
                            return out;
                        }
                        break;
                    case EscEngine::ExtraHook:
                        if (opts.extra_round_hook && opts.extra_round_hook(r, rb)) {
                            return out;
                        }
                        break;
                    case EscEngine::Symex: {
                        const bool is_last_overall = (r >= eff_max_rounds && idx + 1 == plan.size());
                        const int64_t sym_ms = (rem >= 0 && is_last_overall) ? rem : rb.symex_slice_ms;
                        const bool use_dfs = (r % 2u == 0u);
                        if (run_symex(rb.symex_max_depth, rb.symex_max_states, sym_ms,
                                      rb.symex_slice_rlimit, use_dfs, r)) {
                            return out;
                        }
                        break;
                    }
                }
            }
        }
    }

    out.status = LBool::UNKNOWN;
    if (terminated()) set_term_reason();
    else if (out.reason_unknown.empty()) out.reason_unknown = "incomplete";
    return out;
}

ChcSolveResult ChcSolver::solve_problem(const ChcProblem& prob,
                                        const TimeoutHandler* external_timeout) {
    auto t0 = Clock::now();
    ++stats_.solve_calls;

    ScopedBudgetTimeout budget(external_timeout, params_.timeout_ms, params_.resource_limit);
    const TimeoutHandler* eff_timeout = &budget;
    const uint32_t eff_max_rounds = std::max<uint32_t>(1u, params_.portfolio_max_rounds);

    ChcSolveResult res;
    auto finish = [&](ChcSolveResult r) -> ChcSolveResult {
        auto t1 = Clock::now();
        if (r.status == LBool::UNKNOWN) {
            r.stats.winning_engine.clear();
        }
        uint64_t max_round_seen = 0;
        for (const auto& st : r.stats.stage_trace) {
            max_round_seen = std::max<uint64_t>(max_round_seen, st.round);
        }
        r.stats.portfolio_rounds = max_round_seen;
        r.stats.portfolio_stages = r.stats.stage_trace.size();
        r.stats.solve_calls = stats_.solve_calls;
        r.stats.last_time_sec = std::chrono::duration<double>(t1 - t0).count();

        stats_.cegar_refinements += r.stats.cegar_refinements;
        stats_.cegar_preds = std::max(stats_.cegar_preds, r.stats.cegar_preds);
        stats_.symex_states += r.stats.symex_states;
        stats_.spacer_lemmas += r.stats.spacer_lemmas;
        stats_.spacer_max_level = std::max(stats_.spacer_max_level, r.stats.spacer_max_level);
        stats_.accel_clauses = std::max(stats_.accel_clauses, r.stats.accel_clauses);
        stats_.kind_k_reached = std::max(stats_.kind_k_reached, r.stats.kind_k_reached);
        stats_.tpa_refinements += r.stats.tpa_refinements;
        stats_.bit_ic3_lemmas += r.stats.bit_ic3_lemmas;
        stats_.quic3_quant_lemmas += r.stats.quic3_quant_lemmas;
        stats_.ice_iterations += r.stats.ice_iterations;
        stats_.ice_samples = std::max(stats_.ice_samples, r.stats.ice_samples);
        stats_.symabs_iterations += r.stats.symabs_iterations;
        stats_.symabs_alpha_calls += r.stats.symabs_alpha_calls;
        stats_.symabs_invariants_exported += r.stats.symabs_invariants_exported;
        stats_.portfolio_rounds = std::max(stats_.portfolio_rounds, r.stats.portfolio_rounds);
        stats_.portfolio_stages += r.stats.portfolio_stages;
        stats_.last_time_sec = r.stats.last_time_sec;
        stats_.winning_engine = r.stats.winning_engine;
        stats_.stage_trace = r.stats.stage_trace;
        last_stats_ = r.stats;

        if (params_.logger && params_.logger->is_debug_enabled()) {
            params_.logger->debug(format_stage_trace_log(r.status, r.stats));
        }

        last_problem_ = std::make_unique<ChcProblem>(prob);
        last_status_ = r.status;
        last_solution_ = r.solution;
        last_cex_ = r.cex;
        last_frames_ = r.spacer_frames;
        last_reason_unknown_ = r.reason_unknown;
        return r;
    };

    const ChcProblemFeatures orig_pf = analyze_problem_features(prob);
    const bool bv_native = (params_.bv_encoding == "native");
    const auto explicit_eid = parse_engine_id(params_.engine);

    // Pure non-relational quantified background axioms (e.g. `(forall x. f(x) >= 0)`) must
    // fall back to Core SMT rather than being treated as 0-body refutation queries.
    if (orig_pf.has_quantified_bg_axioms) {
        res.status = LBool::UNKNOWN;
        res.reason_unknown = "quantified-constraint";
        return finish(std::move(res));
    }

    // For relational clauses with remaining uneliminated quantifiers, enforce the
    // engine capability contract upfront for explicit single-engine modes.
    if (orig_pf.has_rel_clause_quantifiers && explicit_eid.has_value() &&
        !budget.is_termination_requested()) {
        if (ChcApplicability app = check_engine_contract(*explicit_eid, orig_pf, bv_native);
            !app.applicable) {
            res.stats.stage_trace.push_back(ChcStageTrace{
                std::string(engine_id_name(*explicit_eid)), 1u, 0, 0, 0, 0.0, "inapplicable"});
            res.status = LBool::UNKNOWN;
            res.reason_unknown = std::move(app.reason);
            return finish(std::move(res));
        }
    }

    if (!prob.has_queries()) {
        const auto t_pp = Clock::now();
        ChcSolution sol;
        for (const RelSym& r : prob.rels) {
            sol.set(r.id, r.fn, r.canonical_params, th_.true_term());
        }
        std::string verr;
        if (!params_.verify_solution ||
            ChcVerifier::verify_solution(prob, sol, verr, eff_timeout, params_.sat_solver)) {
            res.stats.stage_trace.push_back(ChcStageTrace{"preprocess", 0u, 0, 0, 0, elapsed_ms_since(t_pp), "sat"});
            res.stats.winning_engine = "preprocess";
            res.status = LBool::SAT;
            res.solution = std::move(sol);
            return finish(std::move(res));
        }
        res.stats.stage_trace.push_back(ChcStageTrace{"preprocess", 0u, 0, 0, 0, elapsed_ms_since(t_pp), "unknown"});
        res.status = LBool::UNKNOWN;
        res.reason_unknown = "verification-failed: " + verr;
        return finish(std::move(res));
    }

    // 1. Preprocessing with exact BackTranslatorStack
    const ChcProblem* work_prob = &prob;
    PreprocResult pp_res;
    std::unordered_map<uint32_t, std::vector<Term*>> seed_preds;

    auto collect_mapped_covers = [&](const ChcProblem& target_prob)
        -> std::unordered_map<uint32_t, std::vector<Term*>> {
        std::unordered_map<uint32_t, std::vector<Term*>> mapped;
        if (fp_covers_.empty()) return mapped;
        for (const CoverEntry& ce : fp_covers_) {
            if (!ce.pred || !ce.property) continue;
            auto rid = target_prob.find_rel(ce.pred);
            if (!rid) continue;
            const auto& cparams = target_prob.rels[*rid].canonical_params;
            if (cparams.size() != ce.pred->num_params()) continue; // signature altered by preproc
            bool sorts_match = true;
            for (size_t i = 0; i < cparams.size(); ++i) {
                if (!cparams[i]->sort()->real_sort()->equals_sort(ce.pred->param_sorts()[i]->real_sort())) {
                    sorts_match = false;
                    break;
                }
            }
            if (!sorts_match) continue;

            Term* prop = ce.property;
            std::unordered_set<TermVariable*> allowed(cparams.begin(), cparams.end());
            if (!ce.formal_vars.empty()) {
                std::unordered_map<TermVariable*, Term*> subst;
                for (size_t i = 0; i < ce.formal_vars.size() && i < cparams.size(); ++i) {
                    if (ce.formal_vars[i]) subst[ce.formal_vars[i]] = cparams[i];
                }
                prop = simplify_chc_term(th_, substitute_term(th_, prop, subst));
            } else {
                std::vector<TermVariable*> fvs;
                collect_free_vars_ordered(prop, fvs);
                if (fvs.size() == cparams.size()) {
                    std::unordered_map<TermVariable*, Term*> subst;
                    bool ok = true;
                    for (size_t i = 0; i < fvs.size(); ++i) {
                        if (!fvs[i]->sort()->real_sort()->equals_sort(cparams[i]->sort()->real_sort())) {
                            ok = false;
                            break;
                        }
                        subst[fvs[i]] = cparams[i];
                    }
                    if (!ok) continue;
                    prop = simplify_chc_term(th_, substitute_term(th_, prop, subst));
                }
            }
            bool pure = !term_has_leaked_aux_symbol(prop);
            for (TermVariable* fv : prop->free_vars()) {
                if (!allowed.count(fv)) { pure = false; break; }
            }
            if (pure) mapped[*rid].push_back(prop);
        }
        return mapped;
    };

    auto inject_user_covers = [&](const ChcProblem& target_prob,
                                  std::unordered_map<uint32_t, std::vector<Term*>>& out_spacer_covers) {
        out_spacer_covers = collect_mapped_covers(target_prob);
        for (const auto& [rid, props] : out_spacer_covers) {
            auto& dst = seed_preds[rid];
            dst.insert(dst.end(), props.begin(), props.end());
        }
    };

    const bool main_pp_array_split =
        params_.array_split &&
        (!explicit_eid.has_value() ||
         engine_contract(*explicit_eid).preproc_mode != ChcPreprocMode::ArrayPreserving);
    if (params_.preprocess && can_run_preprocessor(orig_pf)) {
        const auto t_pp = Clock::now();
        PreprocConfig pcfg;
        pcfg.enable_array_split = main_pp_array_split;
        pcfg.enable_unique_ctor_expand = params_.adt_expand;
        pcfg.enable_size_extend = params_.adt_expand;
        pcfg.sat_solver = params_.sat_solver;
        pp_res = ChcPreprocessor::run(prob, pcfg, eff_timeout);
        if (pp_res.solved_trivially_sat) {
            std::string verr;
            if (!params_.verify_solution ||
                ChcVerifier::verify_solution(prob, pp_res.trivial_solution, verr, eff_timeout, params_.sat_solver)) {
                res.stats.stage_trace.push_back(ChcStageTrace{"preprocess", 0u, 0, 0, 0, elapsed_ms_since(t_pp), "sat"});
                res.stats.winning_engine = "preprocess";
                res.status = LBool::SAT;
                res.solution = std::move(pp_res.trivial_solution);
                return finish(std::move(res));
            }
        }
        if (pp_res.solved_trivially_unsat) {
            std::string verr;
            ChcCounterexample orig_cex = std::move(pp_res.trivial_cex);
            if (!(params_.verify_solution || params_.produce_proofs) ||
                ChcVerifier::verify_counterexample(prob, orig_cex, verr, eff_timeout,
                                                   params_.sat_solver, &orig_cex)) {
                res.stats.stage_trace.push_back(ChcStageTrace{"preprocess", 0u, 0, 0, 0, elapsed_ms_since(t_pp), "unsat"});
                res.stats.winning_engine = "preprocess";
                res.status = LBool::UNSAT;
                res.cex = std::move(orig_cex);
                return finish(std::move(res));
            }
        }
        res.stats.stage_trace.push_back(ChcStageTrace{
            "preprocess", 0u, 0, 0, 0, elapsed_ms_since(t_pp),
            budget.is_resource_out()
                ? "rlimit"
                : (budget.is_termination_requested() ? "timeout" : "unknown")});
        if (pp_res.problem) {
            work_prob = pp_res.problem.get();
            seed_preds = std::move(pp_res.seed_preds);
        }
    }

    auto verify_and_return_sat = [&](ChcSolution inner_sol, ChcSolveResult& out_r) -> bool {
        ChcSolution orig_sol = params_.preprocess
                                   ? pp_res.back_translators.translate_solution(th_, std::move(inner_sol))
                                   : std::move(inner_sol);
        if (params_.verify_solution) {
            std::string verr;
            if (!ChcVerifier::verify_solution(prob, orig_sol, verr, eff_timeout, params_.sat_solver)) {
                out_r.reason_unknown = "verification-failed: " + verr;
                return false;
            }
        }
        out_r.status = LBool::SAT;
        out_r.solution = std::move(orig_sol);
        return true;
    };

    auto verify_and_return_unsat = [&](ChcCounterexample inner_cex, ChcSolveResult& out_r) -> bool {
        ChcCounterexample orig_cex = params_.preprocess
                                         ? pp_res.back_translators.translate_cex(th_, std::move(inner_cex))
                                         : std::move(inner_cex);
        if (params_.verify_solution || params_.produce_proofs) {
            std::string verr;
            if (!ChcVerifier::verify_counterexample(prob, orig_cex, verr, eff_timeout,
                                                    params_.sat_solver, &orig_cex)) {
                out_r.reason_unknown = "cex-verification-failed: " + verr;
                return false;
            }
        } else if (params_.preprocess || prob.has_bv()) {
            // Without verification re-evaluation, clear potentially stale preprocessed instances
            for (CexNode& cn : orig_cex.nodes) cn.head_instance.reset();
        }
        out_r.status = LBool::UNSAT;
        out_r.cex = std::move(orig_cex);
        return true;
    };

    auto back_translate_frames = [&](const ChcProblem& wp,
                                     const std::vector<std::vector<std::vector<Term*>>>& wframes)
        -> std::vector<std::vector<std::vector<Term*>>> {
        if (wframes.empty()) return {};
        if (!params_.preprocess || pp_res.back_translators.empty()) return wframes;
        size_t max_lvls = 0;
        for (const auto& rf : wframes) max_lvls = std::max(max_lvls, rf.size());
        std::vector<std::vector<std::vector<Term*>>> out_frames(prob.rels.size());
        for (auto& rf : out_frames) rf.resize(max_lvls);
        for (size_t lvl = 1; lvl < max_lvls; ++lvl) {
            ChcSolution lvl_sol;
            for (size_t r = 0; r < wp.rels.size(); ++r) {
                Term* body = th_.true_term();
                if (r < wframes.size() && lvl < wframes[r].size() && !wframes[r][lvl].empty()) {
                    body = simplify_chc_term(th_, mk_conj(th_, wframes[r][lvl]));
                }
                lvl_sol.set(wp.rels[r].id, wp.rels[r].fn, wp.rels[r].canonical_params, body);
            }
            ChcSolution orig_lvl = pp_res.back_translators.translate_solution(th_, std::move(lvl_sol));
            for (const RelSym& r : prob.rels) {
                const RelInvariant* inv = orig_lvl.find(r.id);
                if (!inv) inv = orig_lvl.find_by_fn(r.fn);
                if (!inv || !inv->body || inv->body == th_.true_term()) continue;
                Term* aligned = inv->body;
                if (inv->params != r.canonical_params) {
                    std::unordered_map<TermVariable*, Term*> ren;
                    for (size_t k = 0; k < inv->params.size() && k < r.canonical_params.size(); ++k) {
                        ren[inv->params[k]] = r.canonical_params[k];
                    }
                    aligned = simplify_chc_term(th_, substitute_term(th_, aligned, ren));
                }
                if (!term_has_leaked_aux_symbol(aligned)) {
                    std::vector<Term*> parts;
                    flatten_conjunction(aligned, parts);
                    for (Term* pt : parts) {
                        if (pt && pt != th_.true_term()) out_frames[r.id][lvl].push_back(pt);
                    }
                }
            }
        }
        return out_frames;
    };

    auto verify_orig_sat = [&](ChcSolution orig_sol, ChcSolveResult& out_r) -> bool {
        if (params_.verify_solution) {
            std::string verr;
            if (!ChcVerifier::verify_solution(prob, orig_sol, verr, eff_timeout, params_.sat_solver)) {
                out_r.reason_unknown = "verification-failed: " + verr;
                return false;
            }
        }
        out_r.status = LBool::SAT;
        out_r.solution = std::move(orig_sol);
        return true;
    };

    auto verify_orig_unsat = [&](ChcCounterexample orig_cex, ChcSolveResult& out_r) -> bool {
        if (params_.verify_solution || params_.produce_proofs) {
            std::string verr;
            if (!ChcVerifier::verify_counterexample(prob, orig_cex, verr, eff_timeout,
                                                    params_.sat_solver, &orig_cex)) {
                out_r.reason_unknown = "cex-verification-failed: " + verr;
                return false;
            }
        }
        out_r.status = LBool::UNSAT;
        out_r.cex = std::move(orig_cex);
        return true;
    };

    // Array-preserving lightweight preprocessing for Quic3: disables array cell splitting
    // while retaining reachability, equality/constant propagation, slicing, and harmless inlining.
    bool quic3_pp_ready = false;
    PreprocResult quic3_pp_res;
    const ChcProblem* quic3_prob = &prob;
    const BackTranslatorStack* quic3_bts = nullptr;

    auto ensure_quic3_preprocessed = [&]() -> bool {
        if (quic3_pp_ready) return false;
        quic3_pp_ready = true;
        if (!params_.preprocess || !can_run_preprocessor(orig_pf) || !prob.has_arrays()) return false;
        if (!main_pp_array_split && work_prob != &prob) {
            quic3_prob = work_prob;
            quic3_bts = &pp_res.back_translators;
            return false;
        }
        const auto t_qpp = Clock::now();
        PreprocConfig qcfg;
        qcfg.enable_array_split = false;
        qcfg.enable_unique_ctor_expand = params_.adt_expand;
        qcfg.enable_size_extend = params_.adt_expand;
        qcfg.sat_solver = params_.sat_solver;
        quic3_pp_res = ChcPreprocessor::run(prob, qcfg, eff_timeout);
        if (quic3_pp_res.solved_trivially_sat) {
            std::string verr;
            if (!params_.verify_solution ||
                ChcVerifier::verify_solution(prob, quic3_pp_res.trivial_solution, verr,
                                             eff_timeout, params_.sat_solver)) {
                res.stats.stage_trace.push_back(
                    ChcStageTrace{"quic3-preprocess", 0u, 0, 0, 0, elapsed_ms_since(t_qpp), "sat"});
                res.stats.winning_engine = "preprocess";
                res.status = LBool::SAT;
                res.solution = std::move(quic3_pp_res.trivial_solution);
                return true;
            }
        }
        if (quic3_pp_res.solved_trivially_unsat) {
            std::string verr;
            ChcCounterexample orig_cex = std::move(quic3_pp_res.trivial_cex);
            if (!(params_.verify_solution || params_.produce_proofs) ||
                ChcVerifier::verify_counterexample(prob, orig_cex, verr, eff_timeout,
                                                   params_.sat_solver, &orig_cex)) {
                res.stats.stage_trace.push_back(
                    ChcStageTrace{"quic3-preprocess", 0u, 0, 0, 0, elapsed_ms_since(t_qpp), "unsat"});
                res.stats.winning_engine = "preprocess";
                res.status = LBool::UNSAT;
                res.cex = std::move(orig_cex);
                return true;
            }
        }
        if (quic3_pp_res.problem) {
            quic3_prob = quic3_pp_res.problem.get();
            quic3_bts = &quic3_pp_res.back_translators;
        }
        return false;
    };

    auto run_quic3_on = [&](const ChcProblem& target_prob,
                            const BackTranslatorStack* bts,
                            uint32_t max_lvl,
                            uint32_t max_pobs,
                            int64_t cap_ms,
                            uint64_t slice_rlimit,
                            uint32_t round) -> bool {
        if (budget.is_termination_requested()) return false;
        const auto t_start = Clock::now();
        ScopedSliceBudget slice(eff_timeout, cap_ms, slice_rlimit);
        QuantArrayConfig qc;
        qc.max_level = max_lvl;
        qc.max_pobs = max_pobs;
        qc.use_quant_gen = true;
        qc.use_two_var_quant = true;
        qc.use_range_widening = true;
        qc.use_incremental_solvers = true;
        qc.verify_final = false; // Verified once below on original `prob` via verify_orig_sat/unsat
        qc.sat_solver = params_.sat_solver;
        QuantArrayResult qr = ChcQuantArray::solve(target_prob, qc, &slice);
        res.stats.quic3_quant_lemmas += qr.quant_lemmas_learned;
        const bool wall_tmo = slice.is_wall_timed_out() || budget.is_termination_requested();
        const bool rlim_out = slice.is_slice_rlimit_out();
        if (qr.status == LBool::SAT) {
            ChcSolution orig_sol =
                bts ? bts->translate_solution(th_, std::move(qr.solution)) : std::move(qr.solution);
            if (verify_orig_sat(std::move(orig_sol), res)) {
                res.stats.stage_trace.push_back(ChcStageTrace{
                    "quic3", round, cap_ms, slice_rlimit, slice.resource_used(), elapsed_ms_since(t_start), "sat"});
                res.stats.winning_engine = "quic3";
                return true;
            }
        }
        if (qr.status == LBool::UNSAT) {
            ChcCounterexample orig_cex =
                bts ? bts->translate_cex(th_, std::move(qr.cex)) : std::move(qr.cex);
            if (verify_orig_unsat(std::move(orig_cex), res)) {
                res.stats.stage_trace.push_back(ChcStageTrace{
                    "quic3", round, cap_ms, slice_rlimit, slice.resource_used(), elapsed_ms_since(t_start), "unsat"});
                res.stats.winning_engine = "quic3";
                return true;
            }
        }
        res.stats.stage_trace.push_back(ChcStageTrace{
            "quic3", round, cap_ms, slice_rlimit, slice.resource_used(), elapsed_ms_since(t_start),
            classify_stage_outcome(LBool::UNKNOWN, qr.reason_unknown, wall_tmo, rlim_out)});
        if (!qr.reason_unknown.empty()) res.reason_unknown = qr.reason_unknown;
        return false;
    };

    auto run_quic3_orig = [&](uint32_t max_lvl, uint32_t max_pobs, int64_t cap_ms,
                              uint64_t slice_rlimit, uint32_t round) -> bool {
        if (ensure_quic3_preprocessed()) return true;
        return run_quic3_on(*quic3_prob, quic3_bts, max_lvl, max_pobs, cap_ms, slice_rlimit, round);
    };

    auto run_bit_ic3_on = [&](const ChcProblem& target_prob,
                              bool needs_back_trans,
                              uint32_t max_lvl,
                              uint32_t max_pobs,
                              int64_t cap_ms,
                              uint64_t slice_rlimit,
                              uint32_t round) -> bool {
        if (budget.is_termination_requested()) return false;
        const auto t_start = Clock::now();
        BitIc3Config bc;
        bc.max_level = max_lvl;
        bc.max_pobs = max_pobs;
        bc.verify_result = params_.verify_solution;
        bc.sat_solver = params_.sat_solver;
        std::string inapp_reason;
        if (!ChcBitIc3::is_applicable(target_prob, bc, &inapp_reason)) {
            res.stats.stage_trace.push_back(ChcStageTrace{
                "bit-ic3", round, cap_ms, slice_rlimit, 0, elapsed_ms_since(t_start), "inapplicable"});
            if (res.reason_unknown.empty() && !inapp_reason.empty()) {
                res.reason_unknown = inapp_reason;
            }
            return false;
        }
        ScopedSliceBudget slice(eff_timeout, cap_ms, slice_rlimit);
        BitIc3Result br = ChcBitIc3::solve(target_prob, bc, &slice);
        res.stats.bit_ic3_lemmas += br.lemmas_learned;
        const bool wall_tmo = slice.is_wall_timed_out() || budget.is_termination_requested();
        const bool rlim_out = slice.is_slice_rlimit_out();
        if (br.status == LBool::SAT) {
            if (needs_back_trans ? verify_and_return_sat(std::move(br.solution), res)
                                 : verify_orig_sat(std::move(br.solution), res)) {
                res.stats.stage_trace.push_back(ChcStageTrace{
                    "bit-ic3", round, cap_ms, slice_rlimit, slice.resource_used(), elapsed_ms_since(t_start), "sat"});
                res.stats.winning_engine = "bit-ic3";
                return true;
            }
        }
        if (br.status == LBool::UNSAT) {
            if (needs_back_trans ? verify_and_return_unsat(std::move(br.cex), res)
                                 : verify_orig_unsat(std::move(br.cex), res)) {
                res.stats.stage_trace.push_back(ChcStageTrace{
                    "bit-ic3", round, cap_ms, slice_rlimit, slice.resource_used(), elapsed_ms_since(t_start), "unsat"});
                res.stats.winning_engine = "bit-ic3";
                return true;
            }
        }
        res.stats.stage_trace.push_back(ChcStageTrace{
            "bit-ic3", round, cap_ms, slice_rlimit, slice.resource_used(), elapsed_ms_since(t_start),
            classify_stage_outcome(LBool::UNKNOWN, br.reason_unknown, wall_tmo, rlim_out)});
        if (!br.reason_unknown.empty()) res.reason_unknown = br.reason_unknown;
        return false;
    };

    // Quantified relational-clause portfolio ("auto" / "portfolio"):
    // dispatch ONLY to engines whose ChcEngineContract supports quantified constraints
    // (`symex` + `quic3`), skipping incompatible QF-only engines and preprocessing.
    if (orig_pf.has_rel_clause_quantifiers && !explicit_eid.has_value()) {
        auto run_quant_symex = [&](uint32_t depth, uint32_t max_states, int64_t cap_ms,
                                   uint64_t slice_rlimit, uint32_t round) -> bool {
            if (budget.is_termination_requested()) return false;
            const auto t_start = Clock::now();
            ScopedSliceBudget slice(eff_timeout, cap_ms, slice_rlimit);
            SymexConfig sc;
            sc.max_depth = depth;
            sc.max_states = max_states;
            sc.max_states_per_rel = (max_states == 0u) ? 0u : std::max<uint32_t>(128u, max_states / 2u);
            sc.timeout_ms = 0;
            sc.use_loop_acceleration = false;
            sc.sat_solver = params_.sat_solver;
            SymexResult sr = ChcSymex::solve(prob, sc, &slice);
            res.stats.symex_states += sr.states_explored;
            const bool wall_tmo = slice.is_wall_timed_out() || budget.is_termination_requested();
            const bool rlim_out = slice.is_slice_rlimit_out();
            if (sr.status == LBool::UNSAT && verify_orig_unsat(std::move(sr.cex), res)) {
                res.stats.stage_trace.push_back(ChcStageTrace{
                    "symex", round, cap_ms, slice_rlimit, slice.resource_used(), elapsed_ms_since(t_start), "unsat"});
                res.stats.winning_engine = "symex";
                return true;
            }
            if (sr.status == LBool::SAT && verify_orig_sat(std::move(sr.solution), res)) {
                res.stats.stage_trace.push_back(ChcStageTrace{
                    "symex", round, cap_ms, slice_rlimit, slice.resource_used(), elapsed_ms_since(t_start), "sat"});
                res.stats.winning_engine = "symex";
                return true;
            }
            res.stats.stage_trace.push_back(ChcStageTrace{
                "symex", round, cap_ms, slice_rlimit, slice.resource_used(), elapsed_ms_since(t_start),
                classify_stage_outcome(LBool::UNKNOWN, "", wall_tmo, rlim_out)});
            return false;
        };

        const bool symex_ok = check_engine_contract(ChcEngineId::Symex, orig_pf, bv_native).applicable;
        const bool quic3_ok = params_.enable_quic3 &&
                              check_engine_contract(ChcEngineId::Quic3, orig_pf, bv_native).applicable;
        const uint32_t eff_max_rounds = std::max<uint32_t>(1u, params_.portfolio_max_rounds);

        // Round 1: quick SymEx CEX probe + Quic3 quantified PDR
        if (symex_ok && !budget.is_termination_requested()) {
            const uint32_t d = params_.symex_max_depth > 0 ? std::min<uint32_t>(params_.symex_max_depth, 10u) : 10u;
            if (run_quant_symex(d, 256u, compute_proportional_wall_cap_ms(eff_timeout, 12), 40000ULL, 1u)) {
                return finish(std::move(res));
            }
        }
        if (quic3_ok && !budget.is_termination_requested()) {
            const uint32_t q_lvls = params_.max_iterations > 0 ? params_.max_iterations : 40u;
            if (run_quic3_on(prob, nullptr, q_lvls, 2500u,
                             compute_proportional_wall_cap_ms(eff_timeout, 40), 150000ULL, 1u)) {
                return finish(std::move(res));
            }
        }

        // Escalation Rounds 2..eff_max_rounds
        if (params_.max_iterations == 0 && eff_max_rounds > 1u && !budget.is_termination_requested()) {
            for (uint32_t r = 2u; r <= eff_max_rounds && !budget.is_termination_requested(); ++r) {
                const uint32_t slots = (quic3_ok ? 1u : 0u) + (symex_ok ? 1u : 0u);
                if (slots == 0u) break;
                const int64_t rem = remaining_ms_or_unbounded(eff_timeout);
                const ChcRoundBudget rb = compute_escalation_round_budget(r, eff_max_rounds, rem, slots);
                if (quic3_ok && run_quic3_on(prob, nullptr, rb.quic3_max_level, rb.quic3_max_pobs,
                                             rb.base_slice_ms, rb.base_slice_rlimit, r)) {
                    return finish(std::move(res));
                }
                if (symex_ok && !budget.is_termination_requested() &&
                    run_quant_symex(rb.symex_max_depth, rb.symex_max_states,
                                    rb.symex_slice_ms, rb.symex_slice_rlimit, r)) {
                    return finish(std::move(res));
                }
            }
        }

        res.status = LBool::UNKNOWN;
        if (budget.is_termination_requested()) res.reason_unknown = budget.termination_reason();
        else res.reason_unknown = "quantified-constraint";
        return finish(std::move(res));
    }

    // Explicit engine dispatch for engines that bypass BV-to-Int / array-splitting transforms
    if (params_.engine == "bit-ic3") {
        const uint32_t ml = params_.max_iterations > 0 ? params_.max_iterations : 1000000u;
        if (run_bit_ic3_on(*work_prob, /*needs_back_trans=*/(work_prob != &prob), ml,
                           /*max_pobs=*/0u, 0, 0, 1u)) {
            return finish(std::move(res));
        }
        if (work_prob != &prob && !budget.is_termination_requested() &&
            !ChcBitIc3::is_applicable(*work_prob) && ChcBitIc3::is_applicable(prob)) {
            if (run_bit_ic3_on(prob, /*needs_back_trans=*/false, ml, /*max_pobs=*/0u, 0, 0, 1u)) {
                return finish(std::move(res));
            }
        }
        res.status = LBool::UNKNOWN;
        if (budget.is_termination_requested()) res.reason_unknown = budget.termination_reason();
        else if (res.reason_unknown.empty()) res.reason_unknown = "bit-ic3-incomplete";
        return finish(std::move(res));
    }

    if (params_.engine == "quic3") {
        const uint32_t ml = params_.max_iterations > 0 ? params_.max_iterations : 1000000u;
        if (run_quic3_orig(ml, /*max_pobs=*/0u, 0, 0, 1u)) {
            return finish(std::move(res));
        }
        if (quic3_prob != &prob && !budget.is_termination_requested() &&
            (res.reason_unknown.find("verification-failed") != std::string::npos ||
             res.reason_unknown.find("cex-verification-failed") != std::string::npos)) {
            if (run_quic3_on(prob, nullptr, ml, /*max_pobs=*/0u, 0, 0, 1u)) {
                return finish(std::move(res));
            }
        }
        res.status = LBool::UNKNOWN;
        if (budget.is_termination_requested()) res.reason_unknown = budget.termination_reason();
        else if (res.reason_unknown.empty()) res.reason_unknown = "quic3-incomplete";
        return finish(std::move(res));
    }

    // 2. BV CHC path: native Bit-IC3 + guarded BV k-induction + native-BV Symex + word-level BV-to-Int!
    if (work_prob->has_bv() && params_.bv_encoding != "native") {
        if (params_.engine == "kind") {
            const auto t_start = Clock::now();
            ScopedSliceBudget slice(eff_timeout, 0, 0);
            KindConfig kc;
            kc.max_k = params_.max_iterations > 0 ? params_.max_iterations : 1000000u;
            kc.verify_solution = params_.verify_solution;
            kc.sat_solver = params_.sat_solver;
            KindResult kr = ChcKind::solve(*work_prob, kc, &slice);
            res.stats.kind_k_reached = std::max<uint64_t>(res.stats.kind_k_reached, kr.k_reached);
            if (kr.status == LBool::SAT && verify_and_return_sat(std::move(kr.solution), res)) {
                res.stats.stage_trace.push_back(ChcStageTrace{
                    "kind", 1u, 0, 0, slice.resource_used(), elapsed_ms_since(t_start), "sat"});
                res.stats.winning_engine = "kind";
                return finish(std::move(res));
            }
            if (kr.status == LBool::UNSAT && verify_and_return_unsat(std::move(kr.cex), res)) {
                res.stats.stage_trace.push_back(ChcStageTrace{
                    "kind", 1u, 0, 0, slice.resource_used(), elapsed_ms_since(t_start), "unsat"});
                res.stats.winning_engine = "kind";
                return finish(std::move(res));
            }
            res.stats.stage_trace.push_back(ChcStageTrace{
                "kind", 1u, 0, 0, slice.resource_used(), elapsed_ms_since(t_start),
                classify_stage_outcome(LBool::UNKNOWN, kr.reason_unknown,
                                       budget.is_termination_requested(), budget.is_resource_out())});
            res.status = LBool::UNKNOWN;
            if (budget.is_termination_requested()) res.reason_unknown = budget.termination_reason();
            else res.reason_unknown = kr.reason_unknown.empty() ? "kind-incomplete" : kr.reason_unknown;
            return finish(std::move(res));
        }

        if (params_.engine == "tpa") {
            const auto t_start = Clock::now();
            if (!budget.is_termination_requested()) {
                ChcProblemFeatures work_pf = analyze_problem_features(*work_prob);
                if (ChcApplicability app = check_engine_contract(ChcEngineId::Tpa, work_pf, bv_native);
                    !app.applicable) {
                    res.stats.stage_trace.push_back(ChcStageTrace{
                        "tpa", 1u, 0, 0, 0, elapsed_ms_since(t_start), "inapplicable"});
                    res.status = LBool::UNKNOWN;
                    res.reason_unknown = std::move(app.reason);
                    return finish(std::move(res));
                }
            }
            ScopedSliceBudget slice(eff_timeout, 0, 0);
            TpaConfig tc;
            tc.max_level = params_.max_iterations > 0 ? params_.max_iterations : 60u;
            tc.max_refinements = 0u;
            tc.verify_solution = params_.verify_solution;
            tc.sat_solver = params_.sat_solver;
            TpaResult tr = ChcTpa::solve(*work_prob, tc, &slice);
            res.stats.tpa_refinements += tr.refinements;
            if (tr.status == LBool::SAT && verify_and_return_sat(std::move(tr.solution), res)) {
                res.stats.stage_trace.push_back(ChcStageTrace{
                    "tpa", 1u, 0, 0, slice.resource_used(), elapsed_ms_since(t_start), "sat"});
                res.stats.winning_engine = "tpa";
                return finish(std::move(res));
            }
            if (tr.status == LBool::UNSAT && verify_and_return_unsat(std::move(tr.cex), res)) {
                res.stats.stage_trace.push_back(ChcStageTrace{
                    "tpa", 1u, 0, 0, slice.resource_used(), elapsed_ms_since(t_start), "unsat"});
                res.stats.winning_engine = "tpa";
                return finish(std::move(res));
            }
            res.stats.stage_trace.push_back(ChcStageTrace{
                "tpa", 1u, 0, 0, slice.resource_used(), elapsed_ms_since(t_start),
                classify_stage_outcome(LBool::UNKNOWN, tr.reason_unknown,
                                       budget.is_termination_requested(), budget.is_resource_out())});
            res.status = LBool::UNKNOWN;
            if (budget.is_termination_requested()) res.reason_unknown = budget.termination_reason();
            else res.reason_unknown = tr.reason_unknown.empty() ? "tpa-incomplete" : tr.reason_unknown;
            return finish(std::move(res));
        }

        const bool auto_or_port = (params_.engine == "auto" || params_.engine == "portfolio");
        const bool bv_can_escalate = auto_or_port && params_.max_iterations == 0 && eff_max_rounds > 1u;
        const bool bit_ic3_work_ok = auto_or_port && params_.enable_bit_ic3 &&
                                     ChcBitIc3::is_applicable(*work_prob);
        const bool bit_ic3_orig_ok = auto_or_port && params_.enable_bit_ic3 &&
                                     !bit_ic3_work_ok && (work_prob != &prob) &&
                                     ChcBitIc3::is_applicable(prob);
        const bool bit_ic3_ok = bit_ic3_work_ok || bit_ic3_orig_ok;
        const ChcProblem& bit_ic3_prob = bit_ic3_work_ok ? *work_prob : prob;
        const bool bit_ic3_needs_bt = bit_ic3_work_ok && (work_prob != &prob);
        ChcProblemFeatures bv_pf = auto_or_port ? analyze_problem_features(*work_prob) : ChcProblemFeatures{};
        BvSignedProfile bv_signed_pf = ChcBvSigned::analyze_profile(*work_prob);
        const bool wide_signed_word_first =
            bv_signed_pf.signed_dominant &&
            (bv_signed_pf.no_overflow_eligible || bv_signed_pf.max_rel_bv_bits > 64u) &&
            bv_signed_pf.max_bv_width >= 16u;
        const bool bv_kind_ok = auto_or_port && params_.enable_kind &&
                                check_engine_contract(ChcEngineId::Kind, bv_pf, true).applicable &&
                                bv_pf.is_linear && !bv_pf.has_bg_funs &&
                                !bv_pf.has_nonlinear_bv_or_let && bv_pf.total_dag_nodes <= 1500;
        bool bv_kind_inapplicable = false;
        std::unique_ptr<ChcKindSession> bv_kind_sess;

        auto run_bv_kind = [&](uint32_t max_k, int64_t cap_ms, uint64_t slice_rlimit, uint32_t round) -> bool {
            if (budget.is_termination_requested()) return false;
            const auto t_start = Clock::now();
            ScopedSliceBudget bk_slice(eff_timeout, cap_ms, slice_rlimit);
            if (!bv_kind_sess) {
                KindConfig kc;
                kc.max_k = max_k;
                kc.verify_solution = params_.verify_solution;
                kc.sat_solver = params_.sat_solver;
                bv_kind_sess = std::make_unique<ChcKindSession>(*work_prob, kc);
            }
            KindResult kr = bv_kind_sess->run(max_k, &bk_slice);
            res.stats.kind_k_reached = std::max<uint64_t>(res.stats.kind_k_reached, kr.k_reached);
            const bool wall_tmo = bk_slice.is_wall_timed_out() || budget.is_termination_requested();
            const bool rlim_out = bk_slice.is_slice_rlimit_out();
            if (kr.status == LBool::SAT && verify_and_return_sat(std::move(kr.solution), res)) {
                res.stats.stage_trace.push_back(ChcStageTrace{
                    "kind", round, cap_ms, slice_rlimit, bk_slice.resource_used(), elapsed_ms_since(t_start), "sat"});
                res.stats.winning_engine = "kind";
                return true;
            }
            if (kr.status == LBool::UNSAT && verify_and_return_unsat(std::move(kr.cex), res)) {
                res.stats.stage_trace.push_back(ChcStageTrace{
                    "kind", round, cap_ms, slice_rlimit, bk_slice.resource_used(), elapsed_ms_since(t_start), "unsat"});
                res.stats.winning_engine = "kind";
                return true;
            }
            std::string outcome = classify_stage_outcome(LBool::UNKNOWN, kr.reason_unknown, wall_tmo, rlim_out);
            if (outcome == "inapplicable") bv_kind_inapplicable = true;
            res.stats.stage_trace.push_back(ChcStageTrace{
                "kind", round, cap_ms, slice_rlimit, bk_slice.resource_used(),
                elapsed_ms_since(t_start), std::move(outcome)});
            return false;
        };

        auto run_bv_symex = [&](uint32_t depth, uint32_t max_states, int64_t cap_ms,
                                uint64_t slice_rlimit, bool dfs, uint32_t round) -> bool {
            if (budget.is_termination_requested()) return false;
            const auto t_start = Clock::now();
            ScopedSliceBudget sym_slice(eff_timeout, cap_ms, slice_rlimit);
            SymexConfig sc;
            sc.max_depth = depth;
            sc.max_states = max_states;
            sc.max_states_per_rel = (max_states == 0u) ? 0u : std::max<uint32_t>(128u, max_states / 2u);
            sc.timeout_ms = 0;
            sc.use_dfs = dfs;
            sc.sat_solver = params_.sat_solver;
            SymexResult sr = ChcSymex::solve(*work_prob, sc, &sym_slice);
            res.stats.symex_states += sr.states_explored;
            const bool wall_tmo = sym_slice.is_wall_timed_out() || budget.is_termination_requested();
            const bool rlim_out = sym_slice.is_slice_rlimit_out();
            if (sr.status == LBool::UNSAT && verify_and_return_unsat(std::move(sr.cex), res)) {
                res.stats.stage_trace.push_back(ChcStageTrace{
                    "symex", round, cap_ms, slice_rlimit, sym_slice.resource_used(), elapsed_ms_since(t_start), "unsat"});
                res.stats.winning_engine = "symex";
                return true;
            }
            if (sr.status == LBool::SAT && verify_and_return_sat(std::move(sr.solution), res)) {
                res.stats.stage_trace.push_back(ChcStageTrace{
                    "symex", round, cap_ms, slice_rlimit, sym_slice.resource_used(), elapsed_ms_since(t_start), "sat"});
                res.stats.winning_engine = "symex";
                return true;
            }
            res.stats.stage_trace.push_back(ChcStageTrace{
                "symex", round, cap_ms, slice_rlimit, sym_slice.resource_used(), elapsed_ms_since(t_start),
                classify_stage_outcome(LBool::UNKNOWN, "", wall_tmo, rlim_out)});
            return false;
        };

        BvSignedSession bv_signed_session;
        auto run_bv_int = [&](int64_t bv_int_cap_ms, uint64_t bv_int_rlimit,
                              uint32_t round, uint32_t inner_round_scale) -> bool {
            if (budget.is_termination_requested()) return false;
            const auto t_start = Clock::now();
            ScopedSliceBudget bv_int_slice(eff_timeout, bv_int_cap_ms, bv_int_rlimit);

            auto run_int_core = [&](const ChcProblem& int_prob,
                                    bool prefer_cegar,
                                    const TimeoutHandler* cb_tmo,
                                    std::unordered_map<uint32_t, std::vector<Term*>>& sh_cegar,
                                    std::unordered_map<uint32_t, std::vector<Term*>>& sh_spacer)
                -> std::tuple<LBool, ChcSolution, ChcCounterexample> {
                CoreNonBvOptions inner_opts;
                inner_opts.prefer_cegar = prefer_cegar;
                inner_opts.fixed_round_scale = inner_round_scale;
                inner_opts.shared_cegar_inout = &sh_cegar;
                inner_opts.shared_spacer_inout = &sh_spacer;
                ChcSolveResult ir = solve_core_non_bv(int_prob, {}, {}, cb_tmo, inner_opts);
                res.stats.cegar_refinements += ir.stats.cegar_refinements;
                res.stats.cegar_preds = std::max(res.stats.cegar_preds, ir.stats.cegar_preds);
                res.stats.symex_states += ir.stats.symex_states;
                res.stats.spacer_lemmas += ir.stats.spacer_lemmas;
                res.stats.spacer_max_level = std::max(res.stats.spacer_max_level, ir.stats.spacer_max_level);
                res.stats.accel_clauses = std::max(res.stats.accel_clauses, ir.stats.accel_clauses);
                res.stats.ice_iterations += ir.stats.ice_iterations;
                res.stats.ice_samples = std::max(res.stats.ice_samples, ir.stats.ice_samples);
                res.stats.symabs_iterations += ir.stats.symabs_iterations;
                res.stats.symabs_alpha_calls += ir.stats.symabs_alpha_calls;
                res.stats.symabs_invariants_exported += ir.stats.symabs_invariants_exported;
                if (ir.status == LBool::UNKNOWN && !ir.reason_unknown.empty()) {
                    res.reason_unknown = ir.reason_unknown;
                }
                return {ir.status, std::move(ir.solution), std::move(ir.cex)};
            };

            LBool bstatus = LBool::UNKNOWN;
            ChcSolution bsol;
            ChcCounterexample bcex;
            if (bv_signed_pf.signed_dominant) {
                std::tie(bstatus, bsol, bcex) = ChcBvSigned::solve_with_refinement(
                    *work_prob, bv_signed_pf, run_int_core, params_.preprocess,
                    &bv_int_slice, params_.sat_solver, 24u, &bv_signed_session);
            } else {
                std::unordered_map<uint32_t, std::vector<Term*>> tmp_c, tmp_s;
                auto int_solver_cb = [&](const ChcProblem& int_prob) {
                    return run_int_core(int_prob, /*prefer_cegar=*/true, &bv_int_slice, tmp_c, tmp_s);
                };
                std::tie(bstatus, bsol, bcex) = ChcBvEncoding::solve_with_refinement(
                    *work_prob, int_solver_cb, &bv_int_slice, params_.sat_solver);
            }
            const bool wall_tmo = bv_int_slice.is_wall_timed_out() || budget.is_termination_requested();
            const bool rlim_out = bv_int_slice.is_slice_rlimit_out();
            const std::string win_name = auto_or_port ? std::string("bv-int") : params_.engine;
            if (bstatus == LBool::SAT && verify_and_return_sat(std::move(bsol), res)) {
                res.stats.stage_trace.push_back(ChcStageTrace{
                    "bv-int", round, bv_int_cap_ms, bv_int_rlimit, bv_int_slice.resource_used(),
                    elapsed_ms_since(t_start), "sat"});
                res.stats.winning_engine = win_name;
                return true;
            }
            if (bstatus == LBool::UNSAT && verify_and_return_unsat(std::move(bcex), res)) {
                res.stats.stage_trace.push_back(ChcStageTrace{
                    "bv-int", round, bv_int_cap_ms, bv_int_rlimit, bv_int_slice.resource_used(),
                    elapsed_ms_since(t_start), "unsat"});
                res.stats.winning_engine = win_name;
                return true;
            }
            res.stats.stage_trace.push_back(ChcStageTrace{
                "bv-int", round, bv_int_cap_ms, bv_int_rlimit, bv_int_slice.resource_used(),
                elapsed_ms_since(t_start),
                classify_stage_outcome(LBool::UNKNOWN, res.reason_unknown, wall_tmo, rlim_out)});
            return false;
        };

        // Explicit single-engine symex on BV (strictly single-engine)
        if (params_.engine == "symex") {
            const uint32_t d =
                params_.symex_max_depth > 0 ? params_.symex_max_depth : params_.max_iterations;
            if (run_bv_symex(d, /*max_states=*/0u, 0, 0, false, 1u)) {
                return finish(std::move(res));
            }
            res.status = LBool::UNKNOWN;
            res.reason_unknown = budget.is_termination_requested()
                                     ? budget.termination_reason()
                                     : "symex-depth-limit";
            return finish(std::move(res));
        }

        // Explicit single-engine cegar, spacer, ice, or symabs on BV (strictly single-engine via BV-to-Int)
        if (params_.engine == "cegar" || params_.engine == "spacer" ||
            params_.engine == "ice" || params_.engine == "symabs") {
            if (run_bv_int(0, 0, 1u, 0u)) {
                return finish(std::move(res));
            }
            res.status = LBool::UNKNOWN;
            if (budget.is_termination_requested()) res.reason_unknown = budget.termination_reason();
            else if (res.reason_unknown.empty()) res.reason_unknown = "bv-chc-incomplete";
            return finish(std::move(res));
        }

        // Round 1 (auto/portfolio BV fast probes driven by deterministic rlimit + optional wall cap):
        if (bit_ic3_ok && !budget.is_termination_requested()) {
            const int64_t bic_cap = compute_proportional_wall_cap_ms(eff_timeout, bv_pf.is_linear ? 25 : 32);
            const uint64_t bic_rlim = bv_pf.is_linear ? 120000ULL : 180000ULL;
            if (run_bit_ic3_on(bit_ic3_prob, bit_ic3_needs_bt, 128u, 15000u, bic_cap, bic_rlim, 1u)) {
                return finish(std::move(res));
            }
            if (budget.is_termination_requested()) {
                res.status = LBool::UNKNOWN;
                res.reason_unknown = budget.termination_reason();
                return finish(std::move(res));
            }
        }

        if (bv_kind_ok && !budget.is_termination_requested()) {
            const int64_t bk_cap = compute_proportional_wall_cap_ms(eff_timeout, 12);
            if (run_bv_kind(16u, bk_cap, 80000ULL, 1u)) {
                return finish(std::move(res));
            }
            if (budget.is_termination_requested()) {
                res.status = LBool::UNKNOWN;
                res.reason_unknown = budget.termination_reason();
                return finish(std::move(res));
            }
        }

        if (!budget.is_termination_requested()) {
            uint32_t d = bit_ic3_ok
                             ? std::min<uint32_t>(std::max<uint32_t>(params_.symex_max_depth, 16u), 20u)
                             : std::max<uint32_t>(params_.symex_max_depth, 20u);
            uint32_t st = bit_ic3_ok ? 256u : 512u;
            const int64_t sym_cap = compute_proportional_wall_cap_ms(eff_timeout, bit_ic3_ok ? 10 : 18);
            const uint64_t sym_rlim = bit_ic3_ok ? 30000ULL : 60000ULL;
            if (run_bv_symex(d, st, sym_cap, sym_rlim, false, 1u)) {
                return finish(std::move(res));
            }
            if (budget.is_termination_requested()) {
                res.status = LBool::UNKNOWN;
                res.reason_unknown = budget.termination_reason();
                return finish(std::move(res));
            }
        }

        {
            const int bv_int_pct =
                wide_signed_word_first ? 55 : (bit_ic3_ok ? (bv_pf.is_linear ? 45 : 35) : 55);
            const int64_t bv_int_cap =
                bv_can_escalate ? compute_proportional_wall_cap_ms(eff_timeout, bv_int_pct) : 0;
            const uint64_t bv_int_rlim =
                bv_can_escalate ? (wide_signed_word_first ? 450000ULL : 300000ULL) : 0ULL;
            const uint32_t inner_scale = bv_can_escalate ? 1u : 0u;
            if (run_bv_int(bv_int_cap, bv_int_rlim, 1u, inner_scale)) {
                return finish(std::move(res));
            }
            if (budget.is_termination_requested()) {
                res.status = LBool::UNKNOWN;
                res.reason_unknown = budget.termination_reason();
                return finish(std::move(res));
            }
        }

        // BV Rounds 2 .. eff_max_rounds: Geometric Escalation across Bit-IC3, BV k-induction,
        // BV-to-Int, and native-BV Symex!
        if (bv_can_escalate && !budget.is_termination_requested()) {
            enum class BvEscEngine : uint8_t { BitIc3, Kind, BvInt, Symex };
            for (uint32_t r = 2u; r <= eff_max_rounds && !budget.is_termination_requested(); ++r) {
                const int64_t round_rem = remaining_ms_or_unbounded(eff_timeout);
                if (round_rem >= 0 && round_rem <= 25) break;

                std::vector<BvEscEngine> plan;
                if (wide_signed_word_first) {
                    plan.push_back(BvEscEngine::BvInt);
                    if (bit_ic3_ok && bv_signed_pf.max_rel_bv_bits <= 64u) {
                        plan.push_back(BvEscEngine::BitIc3);
                    }
                    if (bv_kind_ok && !bv_kind_inapplicable && bv_signed_pf.max_rel_bv_bits <= 64u) {
                        plan.push_back(BvEscEngine::Kind);
                    }
                    plan.push_back(BvEscEngine::Symex);
                } else if (bv_pf.has_nonlinear_bv_op) {
                    plan.push_back(BvEscEngine::Symex);
                    plan.push_back(BvEscEngine::BvInt);
                    if (bit_ic3_ok) plan.push_back(BvEscEngine::BitIc3);
                } else {
                    if (bit_ic3_ok) plan.push_back(BvEscEngine::BitIc3);
                    if (bv_kind_ok && !bv_kind_inapplicable) plan.push_back(BvEscEngine::Kind);
                    plan.push_back(BvEscEngine::BvInt);
                    plan.push_back(BvEscEngine::Symex);
                }

                for (size_t idx = 0; idx < plan.size() && !budget.is_termination_requested(); ++idx) {
                    const int64_t rem = remaining_ms_or_unbounded(eff_timeout);
                    if (rem >= 0 && rem <= 25) break;

                    uint32_t main_left = 0;
                    for (size_t j = idx; j < plan.size(); ++j) {
                        if (plan[j] != BvEscEngine::Symex || bv_pf.has_nonlinear_bv_op) ++main_left;
                    }
                    const ChcRoundBudget rb = compute_escalation_round_budget(
                        r, eff_max_rounds, rem, std::max<uint32_t>(1u, main_left));

                    switch (plan[idx]) {
                        case BvEscEngine::BitIc3:
                            if (run_bit_ic3_on(bit_ic3_prob, bit_ic3_needs_bt,
                                               rb.bit_ic3_max_level, rb.bit_ic3_max_pobs,
                                               rb.base_slice_ms, rb.base_slice_rlimit, r)) {
                                return finish(std::move(res));
                            }
                            break;
                        case BvEscEngine::Kind:
                            if (run_bv_kind(rb.kind_max_k, rb.base_slice_ms, rb.base_slice_rlimit, r)) {
                                return finish(std::move(res));
                            }
                            break;
                        case BvEscEngine::BvInt:
                            if (run_bv_int(rb.base_slice_ms, rb.base_slice_rlimit, r, r)) {
                                return finish(std::move(res));
                            }
                            break;
                        case BvEscEngine::Symex: {
                            const bool is_last_overall = (r >= eff_max_rounds && idx + 1 == plan.size());
                            int64_t sym_ms = bv_pf.has_nonlinear_bv_op
                                                 ? std::min(rb.base_slice_ms,
                                                            std::max<int64_t>(rb.symex_slice_ms, rb.base_slice_ms / 2))
                                                 : rb.symex_slice_ms;
                            if (rem >= 0 && is_last_overall) sym_ms = rem;
                            const uint64_t sym_rlim = bv_pf.has_nonlinear_bv_op
                                                          ? std::max(rb.symex_slice_rlimit, rb.base_slice_rlimit / 2)
                                                          : rb.symex_slice_rlimit;
                            const bool use_dfs = (r % 2u == 0u);
                            if (run_bv_symex(rb.symex_max_depth, rb.symex_max_states, sym_ms,
                                             sym_rlim, use_dfs, r)) {
                                return finish(std::move(res));
                            }
                            break;
                        }
                    }
                }
            }
        }
        res.status = LBool::UNKNOWN;
        if (budget.is_termination_requested()) res.reason_unknown = budget.termination_reason();
        else if (res.reason_unknown.empty()) res.reason_unknown = "bv-chc-incomplete";
        return finish(std::move(res));
    }

    // 2b. Quantified array invariant slice (Quic3 v2: 2-var/2D + incremental + nonlinear tree CEX)
    //     running on array-preserving lightweight-preprocessed problem when available.
    bool try_quic3_slice =
        (params_.engine == "auto" || params_.engine == "portfolio") &&
        params_.enable_quic3 && prob.has_arrays() && !prob.has_bv();
    if (try_quic3_slice && !budget.is_termination_requested()) {
        if (ensure_quic3_preprocessed()) {
            return finish(std::move(res));
        }
        if (!quic3_prob->has_arrays()) {
            try_quic3_slice = false;
        }
    }
    if (try_quic3_slice && !budget.is_termination_requested()) {
        const bool lin_arr = quic3_prob->is_linear() && quic3_prob->rels.size() <= 64;
        const bool nonlin_arr = !quic3_prob->is_linear() && quic3_prob->rels.size() <= 64;
        const int64_t q_cap = compute_proportional_wall_cap_ms(
            eff_timeout, lin_arr ? 30 : (nonlin_arr ? 22 : 12));
        const uint64_t q_rlim = lin_arr ? 150000ULL : (nonlin_arr ? 100000ULL : 60000ULL);
        uint32_t q_lvls = lin_arr ? 40u : 32u;
        uint32_t q_pobs = lin_arr ? 2500u : (nonlin_arr ? 1500u : 800u);
        if (run_quic3_on(*quic3_prob, quic3_bts, q_lvls, q_pobs, q_cap, q_rlim, 1u)) {
            return finish(std::move(res));
        }
        if (budget.is_termination_requested()) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = budget.termination_reason();
            return finish(std::move(res));
        }
    }

    // 3. Non-BV (or native BV) CHC solving (with Quic3 interleaved in escalation rounds r >= 2!)
    std::unordered_map<uint32_t, std::vector<Term*>> spacer_covers;
    inject_user_covers(*work_prob, spacer_covers);

    bool quic3_solved_orig = false;
    CoreNonBvOptions core_opts;
    core_opts.trace_sink = &res.stats.stage_trace;
    if (try_quic3_slice && params_.max_iterations == 0 && eff_max_rounds > 1u) {
        core_opts.extra_round_hook = [&](uint32_t round, const ChcRoundBudget& rb) -> bool {
            if (run_quic3_orig(rb.quic3_max_level, rb.quic3_max_pobs,
                               rb.base_slice_ms, rb.base_slice_rlimit, round)) {
                quic3_solved_orig = true;
                return true;
            }
            return false;
        };
    }

    ChcSolveResult core_r = solve_core_non_bv(*work_prob, seed_preds, spacer_covers, eff_timeout, core_opts);
    res.stats.cegar_refinements += core_r.stats.cegar_refinements;
    res.stats.cegar_preds = std::max(res.stats.cegar_preds, core_r.stats.cegar_preds);
    res.stats.symex_states += core_r.stats.symex_states;
    res.stats.spacer_lemmas += core_r.stats.spacer_lemmas;
    res.stats.spacer_max_level = std::max(res.stats.spacer_max_level, core_r.stats.spacer_max_level);
    res.stats.accel_clauses = std::max(res.stats.accel_clauses, core_r.stats.accel_clauses);
    res.stats.kind_k_reached = std::max(res.stats.kind_k_reached, core_r.stats.kind_k_reached);
    res.stats.tpa_refinements += core_r.stats.tpa_refinements;
    res.stats.bit_ic3_lemmas += core_r.stats.bit_ic3_lemmas;
    res.stats.ice_iterations += core_r.stats.ice_iterations;
    res.stats.ice_samples = std::max(res.stats.ice_samples, core_r.stats.ice_samples);
    res.stats.symabs_iterations += core_r.stats.symabs_iterations;
    res.stats.symabs_alpha_calls += core_r.stats.symabs_alpha_calls;
    res.stats.symabs_invariants_exported += core_r.stats.symabs_invariants_exported;
    if (quic3_solved_orig) {
        return finish(std::move(res));
    }
    res.spacer_frames = back_translate_frames(*work_prob, core_r.spacer_frames);
    if (core_r.status == LBool::SAT) {
        if (verify_and_return_sat(std::move(core_r.solution), res)) {
            res.stats.winning_engine = core_r.stats.winning_engine;
            return finish(std::move(res));
        }
        // If verification failed on preprocessed solution, retry once without preprocessing!
        if (params_.preprocess && (!eff_timeout || !eff_timeout->is_termination_requested())) {
            auto raw_covers = collect_mapped_covers(prob);
            CoreNonBvOptions raw_opts;
            raw_opts.trace_sink = &res.stats.stage_trace;
            ChcSolveResult raw_r = solve_core_non_bv(prob, raw_covers, raw_covers, eff_timeout, raw_opts);
            res.spacer_frames = std::move(raw_r.spacer_frames);
            if (raw_r.status == LBool::SAT) {
                std::string verr;
                if (!params_.verify_solution ||
                    ChcVerifier::verify_solution(prob, raw_r.solution, verr, eff_timeout, params_.sat_solver)) {
                    res.status = LBool::SAT;
                    res.solution = std::move(raw_r.solution);
                    res.stats.winning_engine = raw_r.stats.winning_engine;
                    return finish(std::move(res));
                }
            } else if (raw_r.status == LBool::UNSAT) {
                std::string verr;
                if (!(params_.verify_solution || params_.produce_proofs) ||
                    ChcVerifier::verify_counterexample(prob, raw_r.cex, verr, eff_timeout,
                                                       params_.sat_solver, &raw_r.cex)) {
                    res.status = LBool::UNSAT;
                    res.cex = std::move(raw_r.cex);
                    res.stats.winning_engine = raw_r.stats.winning_engine;
                    return finish(std::move(res));
                }
            }
        }
        res.status = LBool::UNKNOWN;
        return finish(std::move(res));
    }
    if (core_r.status == LBool::UNSAT) {
        if (verify_and_return_unsat(std::move(core_r.cex), res)) {
            res.stats.winning_engine = core_r.stats.winning_engine;
            return finish(std::move(res));
        }
        // If CEX verification failed on preprocessed problem, retry once without preprocessing!
        if (params_.preprocess && (!eff_timeout || !eff_timeout->is_termination_requested())) {
            auto raw_covers = collect_mapped_covers(prob);
            CoreNonBvOptions raw_opts;
            raw_opts.trace_sink = &res.stats.stage_trace;
            ChcSolveResult raw_r = solve_core_non_bv(prob, raw_covers, raw_covers, eff_timeout, raw_opts);
            res.spacer_frames = std::move(raw_r.spacer_frames);
            if (raw_r.status == LBool::SAT) {
                std::string verr;
                if (!params_.verify_solution ||
                    ChcVerifier::verify_solution(prob, raw_r.solution, verr, eff_timeout, params_.sat_solver)) {
                    res.status = LBool::SAT;
                    res.solution = std::move(raw_r.solution);
                    res.stats.winning_engine = raw_r.stats.winning_engine;
                    return finish(std::move(res));
                }
            } else if (raw_r.status == LBool::UNSAT) {
                std::string verr;
                if (!(params_.verify_solution || params_.produce_proofs) ||
                    ChcVerifier::verify_counterexample(prob, raw_r.cex, verr, eff_timeout,
                                                       params_.sat_solver, &raw_r.cex)) {
                    res.status = LBool::UNSAT;
                    res.cex = std::move(raw_r.cex);
                    res.stats.winning_engine = raw_r.stats.winning_engine;
                    return finish(std::move(res));
                }
            }
        }
        res.status = LBool::UNKNOWN;
        return finish(std::move(res));
    }

    res.status = LBool::UNKNOWN;
    if (budget.is_termination_requested()) {
        res.reason_unknown = budget.termination_reason();
    } else {
        res.reason_unknown = core_r.reason_unknown.empty() ? "incomplete" : core_r.reason_unknown;
    }
    return finish(std::move(res));
}

ChcSolveResult ChcSolver::solve_assertions(std::span<Term* const> assertions,
                                           const TimeoutHandler* timeout) {
    ChcParseResult pr = ChcParser::parse_assertions(th_, assertions);
    if (!pr.ok || !pr.problem) {
        ChcSolveResult res;
        res.status = LBool::UNKNOWN;
        res.reason_unknown = pr.error.empty() ? "parse-error" : pr.error;
        last_problem_.reset();
        last_status_ = LBool::UNKNOWN;
        last_reason_unknown_ = res.reason_unknown;
        return res;
    }
    last_was_fp_query_ = false;
    return solve_problem(*pr.problem, timeout);
}

std::string ChcSolver::format_last_model() const {
    if (last_status_ != LBool::SAT || !last_problem_) return "(\n)";
    return last_solution_.format_model(th_, *last_problem_);
}

bool ChcSolver::has_last_proof() const noexcept {
    return last_status_ == LBool::UNSAT && last_problem_ && last_cex_.valid &&
           !last_cex_.nodes.empty();
}

Term* ChcSolver::get_last_proof() const {
    if (!has_last_proof()) return nullptr;
    return last_cex_.to_proof_term(th_, *last_problem_);
}

std::string ChcSolver::format_last_proof(bool use_cse) const {
    if (!has_last_proof()) return "(unsat)";
    return last_cex_.format_proof(th_, *last_problem_, use_cse);
}

// =========================================================================
// Incremental Fixedpoint / CHC Context API
// =========================================================================

void ChcSolver::push() {
    scope_marks_.push_back(ScopeMark{
        reg_rels_order_.size(),
        fp_rules_.size(),
        fp_axioms_.size(),
        fp_covers_.size(),
    });
}

void ChcSolver::pop(uint32_t levels) {
    for (uint32_t i = 0; i < levels && !scope_marks_.empty(); ++i) {
        ScopeMark m = scope_marks_.back();
        scope_marks_.pop_back();
        while (reg_rels_order_.size() > m.rels_size) {
            reg_rels_.erase(reg_rels_order_.back());
            reg_rels_order_.pop_back();
        }
        fp_rules_.resize(m.rules_size);
        fp_axioms_.resize(m.axioms_size);
        fp_covers_.resize(m.covers_size);
    }
    last_status_ = LBool::UNKNOWN;
    last_fp_result_ = LBool::UNKNOWN;
}

void ChcSolver::reset() {
    reg_rels_order_.clear();
    reg_rels_.clear();
    fp_rules_.clear();
    fp_axioms_.clear();
    fp_covers_.clear();
    scope_marks_.clear();
    last_problem_.reset();
    last_status_ = LBool::UNKNOWN;
    last_fp_result_ = LBool::UNKNOWN;
    last_reason_unknown_.clear();
    last_solution_ = {};
    last_cex_ = {};
    last_frames_.clear();
    last_stats_ = {};
}

void ChcSolver::register_relation(FunctionSymbol* fn) {
    if (!fn) return;
    if (reg_rels_.insert(fn).second) {
        reg_rels_order_.push_back(fn);
    }
}

void ChcSolver::add_rule(Term* rule, std::string_view name) {
    if (!rule) return;
    fp_rules_.push_back(RuleEntry{rule, std::string(name)});
}

void ChcSolver::update_rule(Term* rule, std::string_view name) {
    if (!rule) return;
    if (!name.empty()) {
        for (auto& re : fp_rules_) {
            if (re.name == name) {
                re.term = rule;
                return;
            }
        }
    }
    add_rule(rule, name);
}

void ChcSolver::add_fact(FunctionSymbol* rel, std::span<Term* const> args) {
    if (!rel) return;
    register_relation(rel);
    Term* fact = th_.term(rel, args);
    add_rule(fact, "");
}

void ChcSolver::assert_axiom(Term* axiom) {
    if (!axiom) return;
    fp_axioms_.push_back(axiom);
}

LBool ChcSolver::query(Term* query_expr, const TimeoutHandler* timeout) {
    last_was_fp_query_ = true;
    std::vector<Term*> all_assertions;
    all_assertions.reserve(fp_rules_.size() + fp_axioms_.size() + 1);
    for (const auto& re : fp_rules_) all_assertions.push_back(re.term);
    for (Term* ax : fp_axioms_) all_assertions.push_back(ax);

    // Fixedpoint query(q): asks if `q` is derivable!
    // Encode as CHC query clause: forall free_vars(q). (=> q false).
    if (query_expr) {
        std::vector<TermVariable*> fvs;
        collect_free_vars_ordered(query_expr, fvs);
        Term* q_clause = th_.mk_implies(query_expr, th_.false_term());
        if (!fvs.empty()) q_clause = th_.forall(fvs, q_clause);
        all_assertions.push_back(q_clause);
    }

    ChcParseResult pr = ChcParser::parse_assertions(th_, all_assertions, reg_rels_);
    if (!pr.ok || !pr.problem) {
        last_status_ = LBool::UNKNOWN;
        last_fp_result_ = LBool::UNKNOWN;
        last_reason_unknown_ = pr.error.empty() ? "parse-error" : pr.error;
        return LBool::UNKNOWN;
    }

    ChcSolveResult r = solve_problem(*pr.problem, timeout);
    // Polarity translation:
    //   CHC SAT   (invariants exist, query NOT derivable) => Fixedpoint UNSAT
    //   CHC UNSAT (counterexample exists, query IS derivable) => Fixedpoint SAT
    if (r.status == LBool::SAT) {
        last_fp_result_ = LBool::UNSAT;
    } else if (r.status == LBool::UNSAT) {
        last_fp_result_ = LBool::SAT;
    } else {
        last_fp_result_ = LBool::UNKNOWN;
    }
    return last_fp_result_;
}

LBool ChcSolver::query_relations(std::span<FunctionSymbol* const> rels,
                                 const TimeoutHandler* timeout) {
    std::vector<Term*> q_disj;
    for (FunctionSymbol* fn : rels) {
        if (!fn) continue;
        register_relation(fn);
        std::vector<Term*> args;
        args.reserve(fn->num_params());
        for (uint32_t i = 0; i < fn->num_params(); ++i) {
            args.push_back(th_.create_fresh_term_variable("q_" + std::to_string(i), fn->param_sorts()[i]));
        }
        q_disj.push_back(th_.term(fn, args));
    }
    if (q_disj.empty()) {
        last_was_fp_query_ = true;
        last_fp_result_ = LBool::UNSAT;
        last_status_ = LBool::SAT;
        return LBool::UNSAT;
    }
    return query(mk_disj(th_, q_disj), timeout);
}

Term* ChcSolver::get_answer() const {
    if (last_status_ == LBool::SAT && last_problem_) {
        // Safe: return conjunction of all relation invariants (or true if none)
        std::vector<Term*> invs;
        for (const RelSym& r : last_problem_->rels) {
            if (!r.fn || r.fn->is_intern()) continue;
            const RelInvariant* inv = last_solution_.find(r.id);
            if (!inv) inv = last_solution_.find_by_fn(r.fn);
            if (!inv || !inv->body) continue;
            std::vector<Term*> pterms(inv->params.begin(), inv->params.end());
            Term* app = th_.term(r.fn, pterms);
            Term* eq = th_.mk_eq(app, inv->body);
            invs.push_back(inv->params.empty() ? eq : static_cast<Term*>(th_.forall(inv->params, eq)));
        }
        return invs.empty() ? static_cast<Term*>(th_.true_term()) : mk_conj(th_, invs);
    }
    if (last_status_ == LBool::UNSAT && last_problem_) {
        return last_cex_.to_answer_term(th_, *last_problem_);
    }
    return th_.true_term();
}

uint32_t ChcSolver::get_num_levels(FunctionSymbol* pred) const {
    if (!pred || !last_problem_) return 0;
    auto rid = last_problem_->find_rel(pred);
    if (!rid || *rid >= last_frames_.size()) {
        return (last_status_ == LBool::SAT) ? 1u : 0u;
    }
    return static_cast<uint32_t>(last_frames_[*rid].size());
}

Term* ChcSolver::get_cover_delta(int level, FunctionSymbol* pred) const {
    if (!pred) return th_.true_term();
    if (level < 0) {
        // Infinity / inductive invariant level
        const RelInvariant* inv = last_solution_.find_by_fn(pred);
        if (!inv && last_problem_) {
            if (auto rid = last_problem_->find_rel(pred)) {
                inv = last_solution_.find(*rid);
            }
        }
        if (inv && inv->body) return inv->body;
        return th_.true_term();
    }
    if (last_problem_) {
        if (auto rid = last_problem_->find_rel(pred)) {
            if (*rid < last_frames_.size() && static_cast<size_t>(level) < last_frames_[*rid].size()) {
                const auto& lemmas = last_frames_[*rid][static_cast<size_t>(level)];
                if (lemmas.empty()) return th_.true_term();
                return mk_conj(th_, lemmas);
            }
        }
    }
    return th_.true_term();
}

void ChcSolver::add_cover(int level, FunctionSymbol* pred, Term* property,
                          std::vector<TermVariable*> formal_vars) {
    if (!pred || !property) return;
    register_relation(pred);
    fp_covers_.push_back(CoverEntry{pred, level, property, std::move(formal_vars)});
}

std::vector<Term*> ChcSolver::get_rules() const {
    std::vector<Term*> out;
    out.reserve(fp_rules_.size());
    for (const auto& re : fp_rules_) out.push_back(re.term);
    return out;
}

std::vector<Term*> ChcSolver::get_assertions() const {
    return fp_axioms_;
}

std::string ChcSolver::to_string(std::span<Term* const> queries) const {
    std::ostringstream os;
    os << "(set-logic HORN)\n";
    for (FunctionSymbol* fn : reg_rels_order_) {
        os << "(declare-fun " << print_term::quote_identifier(fn->name()) << " (";
        for (uint32_t i = 0; i < fn->num_params(); ++i) {
            if (i > 0) os << " ";
            os << fn->param_sorts()[i]->to_string();
        }
        os << ") " << fn->return_sort()->to_string() << ")\n";
    }
    for (const auto& re : fp_rules_) {
        os << "(assert " << print_term::format_term(re.term, false) << ")\n";
    }
    for (Term* ax : fp_axioms_) {
        os << "(assert " << print_term::format_term(ax, false) << ")\n";
    }
    for (Term* q : queries) {
        std::vector<TermVariable*> fvs;
        collect_free_vars_ordered(q, fvs);
        Term* qc = th_.mk_implies(q, th_.false_term());
        if (!fvs.empty()) qc = th_.forall(fvs, qc);
        os << "(assert " << print_term::format_term(qc, false) << ")\n";
    }
    os << "(check-sat)\n";
    return os.str();
}

} // namespace helix::chc
