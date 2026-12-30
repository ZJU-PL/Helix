#include "opt/bv_box_parallel.hpp"
#include "logic/bigint.hpp"
#include "logic/pb_utils.hpp"
#include "logic/print_term.hpp"
#include "logic/rational.hpp"
#include "logic/smtlib_constants.hpp"
#include "sat/cadical_solver.hpp"
#include "theory/bv/bv_theory.hpp"
#include "util/logger.hpp"
#include "util/timeout.hpp"

#include <algorithm>
#include <atomic>
#include <chrono>
#include <condition_variable>
#include <cstdint>
#include <deque>
#include <memory>
#include <mutex>
#include <sstream>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::opt {

namespace {

class SilentLogger final : public LogProxy {
public:
    SilentLogger() { level_ = LOGLEVEL_OFF; }
    void log(int, const std::string&) override {}
};

bool is_bool_or_bv_sort(const Sort* s) noexcept {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    return rs->is_bool_sort() || (rs->is_bitvec_sort() && rs->bitvec_width() > 0);
}

bool is_supported_qfbv_internal_op(std::string_view nm) noexcept {
    if (nm == smtlib::TRUE_SYM || nm == smtlib::FALSE_SYM || nm == smtlib::NOT ||
        nm == smtlib::AND || nm == smtlib::OR || nm == smtlib::IMPLIES ||
        nm == smtlib::XOR || nm == smtlib::ITE || nm == smtlib::EQUALS ||
        nm == smtlib::DISTINCT) {
        return true;
    }
    if (pb::is_pb_op(nm)) return true;
    return nm == smtlib::BVNOT || nm == smtlib::BVNEG ||
           nm == smtlib::BVAND || nm == smtlib::BVOR || nm == smtlib::BVXOR ||
           nm == smtlib::BVNAND || nm == smtlib::BVNOR || nm == smtlib::BVXNOR ||
           nm == smtlib::BVCOMP ||
           nm == smtlib::BVADD || nm == smtlib::BVSUB || nm == smtlib::BVMUL ||
           nm == smtlib::BVUDIV || nm == smtlib::BVUREM ||
           nm == smtlib::BVSDIV || nm == smtlib::BVSREM || nm == smtlib::BVSMOD ||
           nm == smtlib::BVSHL || nm == smtlib::BVLSHR || nm == smtlib::BVASHR ||
           nm == smtlib::CONCAT || nm == smtlib::EXTRACT ||
           nm == smtlib::ZERO_EXTEND || nm == smtlib::SIGN_EXTEND ||
           nm == smtlib::REPEAT || nm == smtlib::ROTATE_LEFT || nm == smtlib::ROTATE_RIGHT ||
           nm == smtlib::BVULT || nm == smtlib::BVULE || nm == smtlib::BVUGT || nm == smtlib::BVUGE ||
           nm == smtlib::BVSLT || nm == smtlib::BVSLE || nm == smtlib::BVSGT || nm == smtlib::BVSGE ||
           nm == smtlib::BVNEGO || nm == smtlib::BVUADDO || nm == smtlib::BVSADDO ||
           nm == smtlib::BVUSUBO || nm == smtlib::BVSSUBO ||
           nm == smtlib::BVUMULO || nm == smtlib::BVSMULO || nm == smtlib::BVSDIVO;
}

using AssignVec = std::vector<int8_t>;
using AssignPtr = std::shared_ptr<const AssignVec>;

inline bool eval_lit(const AssignVec& assign, int32_t lit) noexcept {
    if (lit == 0) return false;
    const size_t v = static_cast<size_t>(lit > 0 ? lit : -lit);
    if (v >= assign.size()) return false;
    const int8_t val = assign[v];
    return lit > 0 ? (val > 0) : (val < 0);
}

inline bool satisfies_all(const AssignVec& assign, const std::vector<int32_t>& lits) noexcept {
    for (int32_t l : lits) {
        if (!eval_lit(assign, l)) return false;
    }
    return true;
}

AssignPtr snapshot_assign(const SatSolver& sat, int32_t num_vars) {
    auto a = std::make_shared<AssignVec>(static_cast<size_t>(num_vars) + 1, -1);
    for (int32_t v = 1; v <= num_vars; ++v) {
        (*a)[static_cast<size_t>(v)] = (sat.value(v) > 0) ? 1 : -1;
    }
    return a;
}

BigInt eval_bv_bits(const AssignVec& assign, const std::vector<int32_t>& lits) {
    BigInt val(0);
    for (size_t b = 0; b < lits.size(); ++b) {
        if (eval_lit(assign, lits[b])) {
            mpz_setbit(val.raw(), static_cast<mp_bitcnt_t>(b));
        }
    }
    return val;
}

struct WorkerTerminateState {
    const std::atomic<bool>* stop = nullptr;
    bool has_deadline = false;
    std::chrono::steady_clock::time_point deadline{};
};

int worker_terminate_cb(void* state) {
    auto* st = static_cast<WorkerTerminateState*>(state);
    if (!st) return 0;
    if (st->stop && st->stop->load(std::memory_order_relaxed)) return 1;
    if (st->has_deadline && std::chrono::steady_clock::now() >= st->deadline) return 1;
    return 0;
}

std::unique_ptr<CadicalSolver> build_worker_solver(
    const bv::PureBvCnfExport& cnf,
    const std::string& sat_profile,
    WorkerTerminateState& term_state) {
    auto sat = std::make_unique<CadicalSolver>();
    if (!sat_profile.empty() && sat_profile != "default") {
        sat->set_profile(sat_profile);
    }
    sat->set_terminate(&term_state, worker_terminate_cb);
    for (int32_t v = 0; v < cnf.num_vars; ++v) {
        (void)sat->new_var();
    }
    size_t tick = 0;
    for (int32_t lit : cnf.cnf_stream) {
        if ((++tick & 65535u) == 0 && worker_terminate_cb(&term_state) != 0) {
            return nullptr;
        }
        sat->add(lit);
    }
    return sat;
}

OptModelSnapshot build_model_snapshot(
    Theory& th,
    const AssignVec& assign,
    const std::unordered_map<FunctionSymbol*, int32_t>& bool_lit_map,
    const std::unordered_map<FunctionSymbol*, const std::vector<int32_t>*>& bv_lits_map) {
    OptModelSnapshot snap;
    snap.available = true;
    std::ostringstream os;
    os << "(\n";
    for (FunctionSymbol* f : th.all_declared_funs_order()) {
        if (!f || f->num_params() != 0 || !f->is_uninterpreted() || f->is_defined() ||
            f->is_intern() || f->is_constructor() || f->is_selector() || f->is_tester()) {
            continue;
        }
        if (!f->name().empty() && f->name().rfind("@opt_", 0) == 0) continue;
        Sort* rs = f->return_sort()->real_sort();
        Term* val = nullptr;
        if (rs->is_bool_sort()) {
            auto it = bool_lit_map.find(f);
            bool b = (it != bool_lit_map.end()) ? eval_lit(assign, it->second) : false;
            val = b ? th.true_term() : th.false_term();
        } else if (rs->is_bitvec_sort()) {
            auto it = bv_lits_map.find(f);
            BigInt v = (it != bv_lits_map.end()) ? eval_bv_bits(assign, *it->second) : BigInt::zero();
            val = th.bitvec_const(v, rs->bitvec_width());
        } else if (rs->is_int_sort()) {
            val = th.numeral(BigInt::zero(), th.int_sort());
        } else if (rs->is_real_sort()) {
            val = th.constant(Rational::zero(), th.real_sort());
        } else {
            continue;
        }
        snap.const_interps.emplace_back(f, val);
        os << "  (define-fun " << print_term::quote_identifier(f->name()) << " () "
           << f->return_sort()->to_string() << " "
           << print_term::format_term(val, false) << ")\n";
    }
    os << ")";
    snap.model_string = os.str();
    return snap;
}

} // namespace

bool is_pure_qfbv_box_problem(std::span<Term* const> assertions,
                              std::span<const BoxObjectiveSpec> specs) {
    if (specs.empty()) return false;
    for (const auto& sp : specs) {
        if (!sp.term || !sp.term->sort() || !sp.term->sort()->real_sort()->is_bitvec_sort() ||
            sp.term->sort()->real_sort()->bitvec_width() == 0) {
            return false;
        }
    }

    std::unordered_set<const Term*> vis;
    std::vector<const Term*> st;
    st.reserve(assertions.size() + specs.size() + 32);
    for (Term* a : assertions) {
        if (a) st.push_back(a);
    }
    for (const auto& sp : specs) {
        if (sp.term) st.push_back(sp.term);
    }

    while (!st.empty()) {
        const Term* cur = st.back();
        st.pop_back();
        if (!cur || !vis.insert(cur).second) continue;

        switch (cur->kind()) {
            case TermKind::Quantified:
            case TermKind::Lambda:
            case TermKind::Match:
                return false;
            case TermKind::Annotated:
                st.push_back(cur->as_annot()->subterm());
                break;
            case TermKind::Variable:
                if (!is_bool_or_bv_sort(cur->sort())) return false;
                break;
            case TermKind::Constant:
                if (!is_bool_or_bv_sort(cur->sort())) return false;
                if (cur->sort()->real_sort()->is_bitvec_sort() && !cur->as_const()->is_bitvec()) {
                    return false;
                }
                break;
            case TermKind::Let: {
                if (!is_bool_or_bv_sort(cur->sort())) return false;
                const auto* lt = cur->as_let();
                for (const TermVariable* v : lt->variables()) {
                    if (!v || !is_bool_or_bv_sort(v->sort())) return false;
                }
                st.push_back(lt->subterm());
                for (const Term* val : lt->values()) st.push_back(val);
                break;
            }
            case TermKind::Application: {
                if (!is_bool_or_bv_sort(cur->sort())) return false;
                const auto* app = cur->as_app();
                const FunctionSymbol* fn = app->function();
                if (!fn) return false;
                if (fn->is_constructor() || fn->is_selector() || fn->is_tester()) return false;
                if (fn->is_defined()) {
                    const Term* def = fn->definition();
                    if (!def) return false;
                    st.push_back(def);
                    for (const Term* p : app->parameters()) st.push_back(p);
                } else if (fn->is_uninterpreted()) {
                    if (app->num_params() != 0) return false;
                } else if (fn->is_intern()) {
                    if (!is_supported_qfbv_internal_op(fn->name())) return false;
                    for (const Term* p : app->parameters()) st.push_back(p);
                } else {
                    return false;
                }
                break;
            }
        }
    }
    return true;
}

SymbaBoxResult optimize_box_bv_parallel(Theory& th,
                                        std::span<Term* const> assertions,
                                        const std::vector<BoxObjectiveSpec>& specs,
                                        const BvBoxParallelConfig& cfg,
                                        bool& out_fallback,
                                        uint64_t* out_sat_calls) {
    out_fallback = false;
    SymbaBoxResult res;
    res.results.resize(specs.size());

    if (!is_pure_qfbv_box_problem(assertions, specs)) {
        out_fallback = true;
        return res;
    }

    const bool has_deadline = (cfg.timeout_ms > 0);
    const auto deadline = has_deadline
        ? (std::chrono::steady_clock::now() + std::chrono::milliseconds(cfg.timeout_ms))
        : std::chrono::steady_clock::time_point{};

    TimeoutHandler export_timeout;
    if (has_deadline) {
        export_timeout.set_timeout_ms(cfg.timeout_ms);
    }

    // 1) One-shot pure QF_BV bit-blasting into a read-only IPASIR CNF stream.
    std::vector<Term*> obj_terms;
    obj_terms.reserve(specs.size());
    for (const auto& sp : specs) obj_terms.push_back(sp.term);

    SilentLogger logger;
    bv::BvTheory exporter(th, logger, has_deadline ? &export_timeout : nullptr);
    bv::PureBvCnfExport cnf;
    if (!exporter.export_pure_bv_cnf(assertions, obj_terms, cnf)) {
        out_fallback = true;
        return res;
    }

    if (cnf.trivially_unsat) {
        res.overall = LBool::UNSAT;
        for (auto& r : res.results) r.status = LBool::UNSAT;
        return res;
    }
    if (cnf.timed_out) {
        res.overall = LBool::UNKNOWN;
        res.reason_unknown = "timeout";
        for (size_t i = 0; i < specs.size(); ++i) {
            uint32_t w = specs[i].term->sort()->real_sort()->bitvec_width();
            res.results[i].status = LBool::UNKNOWN;
            res.results[i].lower = OptValue::from_rational(Rational::zero());
            res.results[i].upper = OptValue::from_rational(Rational::value_of(BigInt::pow2(w) - BigInt(1)));
            res.results[i].reason_unknown = "timeout";
        }
        return res;
    }

    std::atomic<bool> stop{false};
    WorkerTerminateState main_term_state{&stop, has_deadline, deadline};

    // 2) Build Worker 0 and perform the initial feasibility check.
    auto sat0 = build_worker_solver(cnf, cfg.sat_profile, main_term_state);
    if (!sat0) {
        res.overall = LBool::UNKNOWN;
        res.reason_unknown = "timeout";
        for (size_t i = 0; i < specs.size(); ++i) {
            uint32_t w = specs[i].term->sort()->real_sort()->bitvec_width();
            res.results[i].status = LBool::UNKNOWN;
            res.results[i].lower = OptValue::from_rational(Rational::zero());
            res.results[i].upper = OptValue::from_rational(Rational::value_of(BigInt::pow2(w) - BigInt(1)));
            res.results[i].reason_unknown = "timeout";
        }
        return res;
    }

    std::atomic<uint64_t> total_sat_calls{1};
    int init_r = sat0->solve();
    if (init_r == SatSolver::UNSAT) {
        res.overall = LBool::UNSAT;
        for (auto& r : res.results) r.status = LBool::UNSAT;
        if (out_sat_calls) *out_sat_calls = total_sat_calls.load(std::memory_order_relaxed);
        return res;
    }
    if (init_r != SatSolver::SAT) {
        res.overall = LBool::UNKNOWN;
        res.reason_unknown = (has_deadline && std::chrono::steady_clock::now() >= deadline)
                                 ? "timeout"
                                 : "unknown";
        for (size_t i = 0; i < specs.size(); ++i) {
            uint32_t w = specs[i].term->sort()->real_sort()->bitvec_width();
            res.results[i].status = LBool::UNKNOWN;
            res.results[i].lower = OptValue::from_rational(Rational::zero());
            res.results[i].upper = OptValue::from_rational(Rational::value_of(BigInt::pow2(w) - BigInt(1)));
            res.results[i].reason_unknown = res.reason_unknown;
        }
        if (out_sat_calls) *out_sat_calls = total_sat_calls.load(std::memory_order_relaxed);
        return res;
    }

    AssignPtr init_assign = snapshot_assign(*sat0, cnf.num_vars);
    sat0->release_model();

    // 3) Initialize per-objective states and greedily commit leading bits already satisfied
    // by the initial witness model (zero SAT calls).
    struct ObjState {
        std::vector<int32_t> prefix; // Decided MSB-to-LSB literals.
        AssignPtr best_assign;       // Always satisfies phi /\ prefix.
        bool timed_out = false;
    };
    const size_t n_obj = specs.size();
    std::vector<ObjState> obj_states(n_obj);
    std::deque<size_t> ready_q;
    for (size_t i = 0; i < n_obj; ++i) {
        const auto& lits = cnf.obj_lits[i];
        const uint32_t width = static_cast<uint32_t>(lits.size());
        const bool is_max = specs[i].is_max;
        obj_states[i].prefix.reserve(width);
        obj_states[i].best_assign = init_assign;

        while (obj_states[i].prefix.size() < width) {
            const uint32_t bit = width - 1 - static_cast<uint32_t>(obj_states[i].prefix.size());
            const int32_t target_lit = is_max ? lits[bit] : -lits[bit];
            if (eval_lit(*init_assign, target_lit)) {
                obj_states[i].prefix.push_back(target_lit);
            } else {
                break;
            }
        }
        if (obj_states[i].prefix.size() < width) {
            ready_q.push_back(i);
        }
    }

    // 4) Run bit-level divide-and-conquer across worker pool (reusing sat0 on worker 0).
    if (!ready_q.empty()) {
        uint32_t req_threads = cfg.threads;
        if (req_threads == 0) {
            req_threads = std::max<uint32_t>(1u, std::thread::hardware_concurrency());
        }
        const size_t eff_threads = std::min<size_t>(req_threads, ready_q.size());
        const uint32_t chunk_bits = std::max<uint32_t>(1u, cfg.chunk_bits);

        std::mutex mtx;
        std::condition_variable cv;
        size_t in_flight = 0;
        std::atomic<bool> saw_unknown{false};
        std::atomic<bool> saw_timeout{false};

        auto is_timed_out = [&]() noexcept -> bool {
            return has_deadline && std::chrono::steady_clock::now() >= deadline;
        };

        auto worker_loop = [&](size_t worker_id, std::unique_ptr<CadicalSolver> sat_in) {
            WorkerTerminateState local_term{&stop, has_deadline, deadline};
            std::unique_ptr<CadicalSolver> sat = std::move(sat_in);
            if (!sat) {
                sat = build_worker_solver(cnf, cfg.sat_profile, local_term);
                if (!sat) {
                    if (is_timed_out()) saw_timeout.store(true, std::memory_order_relaxed);
                    else saw_unknown.store(true, std::memory_order_relaxed);
                    stop.store(true, std::memory_order_relaxed);
                    cv.notify_all();
                    return;
                }
            } else {
                sat->set_terminate(&local_term, worker_terminate_cb);
            }

            AssignPtr local_model = (worker_id == 0) ? init_assign : nullptr;
            uint64_t local_sat_calls = 0;

            while (!stop.load(std::memory_order_relaxed)) {
                size_t obj_idx = 0;
                std::vector<int32_t> prefix;
                AssignPtr best_assign;
                {
                    std::unique_lock<std::mutex> lk(mtx);
                    cv.wait(lk, [&]() {
                        return stop.load(std::memory_order_relaxed) || !ready_q.empty() || in_flight == 0;
                    });
                    if (stop.load(std::memory_order_relaxed) || ready_q.empty()) {
                        break;
                    }
                    obj_idx = ready_q.front();
                    ready_q.pop_front();
                    ++in_flight;
                    prefix = std::move(obj_states[obj_idx].prefix);
                    best_assign = obj_states[obj_idx].best_assign;
                }

                const auto& lits = cnf.obj_lits[obj_idx];
                const uint32_t width = static_cast<uint32_t>(lits.size());
                const bool is_max = specs[obj_idx].is_max;
                uint32_t sat_steps_done = 0;
                bool obj_failed = false;

                while (prefix.size() < width) {
                    if (stop.load(std::memory_order_relaxed) || is_timed_out()) {
                        if (is_timed_out()) saw_timeout.store(true, std::memory_order_relaxed);
                        else saw_unknown.store(true, std::memory_order_relaxed);
                        stop.store(true, std::memory_order_relaxed);
                        obj_failed = true;
                        break;
                    }
                    const uint32_t bit = width - 1 - static_cast<uint32_t>(prefix.size());
                    const int32_t target_lit = is_max ? lits[bit] : -lits[bit];

                    // Zero-cost model hit against the objective's current witness (satisfies prefix).
                    if (eval_lit(*best_assign, target_lit)) {
                        prefix.push_back(target_lit);
                        continue;
                    }
                    // Zero-cost model hit against the worker's latest local model.
                    if (local_model && local_model != best_assign &&
                        eval_lit(*local_model, target_lit) &&
                        satisfies_all(*local_model, prefix)) {
                        prefix.push_back(target_lit);
                        best_assign = local_model;
                        continue;
                    }
                    if (sat_steps_done >= chunk_bits) {
                        break;
                    }

                    // Incremental SAT call under assumptions (prefix /\ target_lit).
                    for (int32_t pl : prefix) sat->assume(pl);
                    sat->assume(target_lit);
                    ++local_sat_calls;
                    int sr = sat->solve();
                    if (sr == SatSolver::SAT) {
                        local_model = snapshot_assign(*sat, cnf.num_vars);
                        sat->release_model();
                        prefix.push_back(target_lit);
                        best_assign = local_model;
                        ++sat_steps_done;
                    } else if (sr == SatSolver::UNSAT) {
                        prefix.push_back(-target_lit);
                        ++sat_steps_done;
                    } else {
                        if (is_timed_out()) saw_timeout.store(true, std::memory_order_relaxed);
                        else saw_unknown.store(true, std::memory_order_relaxed);
                        stop.store(true, std::memory_order_relaxed);
                        obj_failed = true;
                        break;
                    }
                }

                {
                    std::lock_guard<std::mutex> lk(mtx);
                    obj_states[obj_idx].prefix = std::move(prefix);
                    obj_states[obj_idx].best_assign = std::move(best_assign);
                    if (obj_failed) {
                        obj_states[obj_idx].timed_out = true;
                    } else if (obj_states[obj_idx].prefix.size() < width &&
                               !stop.load(std::memory_order_relaxed)) {
                        ready_q.push_back(obj_idx);
                    }
                    --in_flight;
                }
                cv.notify_all();
            }

            if (local_sat_calls > 0) {
                total_sat_calls.fetch_add(local_sat_calls, std::memory_order_relaxed);
            }
        };

        if (eff_threads == 1) {
            worker_loop(0, std::move(sat0));
        } else {
            std::vector<std::thread> threads;
            threads.reserve(eff_threads - 1);
            for (size_t tid = 1; tid < eff_threads; ++tid) {
                threads.emplace_back([&, tid]() { worker_loop(tid, nullptr); });
            }
            worker_loop(0, std::move(sat0));
            for (auto& t : threads) {
                if (t.joinable()) t.join();
            }
        }

        if (saw_timeout.load(std::memory_order_relaxed) || saw_unknown.load(std::memory_order_relaxed)) {
            res.overall = LBool::UNKNOWN;
            res.reason_unknown = saw_timeout.load(std::memory_order_relaxed) ? "timeout" : "unknown";
        }
    }

    // 5) Reconstruct exact bounds and per-objective witness models on the main thread.
    std::unordered_map<FunctionSymbol*, int32_t> bool_lit_map;
    bool_lit_map.reserve(cnf.bool_consts.size() * 2 + 1);
    for (const auto& [f, lit] : cnf.bool_consts) bool_lit_map.emplace(f, lit);

    std::unordered_map<FunctionSymbol*, const std::vector<int32_t>*> bv_lits_map;
    bv_lits_map.reserve(cnf.bv_consts.size() * 2 + 1);
    for (const auto& [f, lits] : cnf.bv_consts) bv_lits_map.emplace(f, &lits);

    std::unordered_map<const AssignVec*, OptModelSnapshot> model_cache;
    model_cache.reserve(n_obj * 2 + 1);

    auto get_snapshot = [&](const AssignPtr& ap) -> const OptModelSnapshot& {
        auto it = model_cache.find(ap.get());
        if (it != model_cache.end()) return it->second;
        auto [ins_it, _] = model_cache.emplace(
            ap.get(), build_model_snapshot(th, *ap, bool_lit_map, bv_lits_map));
        return ins_it->second;
    };

    bool any_incomplete = false;
    for (size_t i = 0; i < n_obj; ++i) {
        const auto& lits = cnf.obj_lits[i];
        const uint32_t width = static_cast<uint32_t>(lits.size());
        const bool is_max = specs[i].is_max;
        const auto& st = obj_states[i];
        const size_t decided = st.prefix.size();

        BigInt witness_val = eval_bv_bits(*st.best_assign, lits);
        auto& r = res.results[i];
        r.model = get_snapshot(st.best_assign);

        if (decided == width) {
            r.status = LBool::SAT;
            OptValue exact = OptValue::from_rational(Rational::value_of(witness_val));
            r.lower = exact;
            r.upper = exact;
        } else {
            any_incomplete = true;
            BigInt prefix_val(0);
            for (size_t step = 0; step < decided; ++step) {
                const uint32_t bit = width - 1 - static_cast<uint32_t>(step);
                const bool bit_is_one = (st.prefix[step] == lits[bit]);
                if (bit_is_one) {
                    mpz_setbit(prefix_val.raw(), static_cast<mp_bitcnt_t>(bit));
                }
            }
            const uint32_t rem = width - static_cast<uint32_t>(decided);
            BigInt max_tail = BigInt::pow2(rem) - BigInt(1);
            if (is_max) {
                r.lower = OptValue::from_rational(Rational::value_of(witness_val));
                r.upper = OptValue::from_rational(Rational::value_of(prefix_val + max_tail));
            } else {
                r.lower = OptValue::from_rational(Rational::value_of(prefix_val));
                r.upper = OptValue::from_rational(Rational::value_of(witness_val));
            }
            r.status = LBool::UNKNOWN;
            r.reason_unknown = res.reason_unknown.empty() ? "timeout" : res.reason_unknown;
        }
    }

    if (any_incomplete) {
        res.overall = LBool::UNKNOWN;
        if (res.reason_unknown.empty()) res.reason_unknown = "timeout";
    } else {
        res.overall = LBool::SAT;
    }

    if (!res.results.empty() && res.results[0].model.available) {
        res.have_model = true;
        res.const_model = res.results[0].model.const_interps;
        res.model_string = res.results[0].model.model_string;
    }

    if (out_sat_calls) *out_sat_calls = total_sat_calls.load(std::memory_order_relaxed);
    return res;
}

} // namespace helix::opt
