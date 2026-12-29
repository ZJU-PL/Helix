#include "smtlib2/portfolio_driver.hpp"

#include "logic/logics.hpp"
#include "logic/smtlib_constants.hpp"
#include "smtlib2/side_engine_hooks.hpp"
#include "smtlib2/smtlib2_parser.hpp"
#include "util/signal_handler.hpp"

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <sstream>
#include <unordered_set>

#if defined(__unix__) || defined(__APPLE__)
#define HELIX_HAS_POSIX_FORK 1
#include <cerrno>
#include <csignal>
#include <fcntl.h>
#include <poll.h>
#include <sys/wait.h>
#include <unistd.h>
#endif

namespace helix {

namespace {

constexpr uint64_t kDefaultPortfolioTimeoutMs = 1200000ULL; // 1200s (SMT-COMP)

template <typename... T>
bool is_one_of(std::string_view v, T... list) {
    return ((v == list) || ...);
}

enum class ScriptKind : uint8_t {
    SingleCheckSat = 0,
    Incremental = 1,
    SygusOrAbduct = 2,
};

// Fast single-pass scan (ignoring SMT-LIB line comments, string literals, and
// quoted symbols) to detect incremental commands (`push`, `pop`, `reset`,
// `reset-assertions`, >1 `check-sat`) or SyGuS / abduction commands
// (`synth-fun`, `synth-inv`, `check-synth`, `check-synth-next`,
// `inv-constraint`, `get-abduct`, `get-abduct-next`, `find-synth`,
// `find-synth-next`) that must run single-process without forking workers.
ScriptKind classify_script(std::string_view content) {
    size_t check_count = 0;
    const size_t n = content.size();
    bool in_str = false;
    bool in_quote = false;
    for (size_t i = 0; i < n; ++i) {
        char c = content[i];
        if (in_str) {
            if (c == '"') {
                if (i + 1 < n && content[i + 1] == '"') { ++i; continue; }
                in_str = false;
            }
            continue;
        }
        if (in_quote) {
            if (c == '|') in_quote = false;
            continue;
        }
        if (c == ';') {
            while (i < n && content[i] != '\n') ++i;
            continue;
        }
        if (c == '"') { in_str = true; continue; }
        if (c == '|') { in_quote = true; continue; }
        if (c == '(') {
            size_t j = i + 1;
            while (j < n && (content[j] == ' ' || content[j] == '\t' ||
                             content[j] == '\r' || content[j] == '\n')) {
                ++j;
            }
            size_t k = j;
            while (k < n && content[k] != ' ' && content[k] != '\t' &&
                   content[k] != '\r' && content[k] != '\n' &&
                   content[k] != ')' && content[k] != '(' && content[k] != ';') {
                ++k;
            }
            std::string_view cmd = content.substr(j, k - j);
            if (is_one_of(cmd, "synth-fun", "synth-inv", "check-synth", "check-synth-next",
                          "inv-constraint", "get-abduct", "get-abduct-next",
                          "find-synth", "find-synth-next")) {
                return ScriptKind::SygusOrAbduct;
            }
            if (cmd == "push" || cmd == "pop" || cmd == "reset" || cmd == "reset-assertions" ||
                cmd == "check-sat-assuming") {
                return ScriptKind::Incremental;
            }
            if (cmd == "check-sat") {
                if (++check_count > 1) return ScriptKind::Incremental;
            }
        }
    }
    return ScriptKind::SingleCheckSat;
}

bool script_has_channel_redirect(std::string_view content) noexcept {
    return content.find(":regular-output-channel") != std::string_view::npos ||
           content.find(":diagnostic-output-channel") != std::string_view::npos;
}

PortfolioFeatures extract_portfolio_features(HelixSolver& solver,
                                             const OptionMap& options,
                                             std::string_view content,
                                             uint64_t total_timeout_ms,
                                             std::string& out_logic) {
    const bool has_logic = solver.theory().has_logic();
    const Logics lg = has_logic ? solver.theory().logic() : Logics::all_logic();
    out_logic = has_logic ? lg.name() : "ALL";

    PortfolioFeatures feat;
    const auto& assertions = solver.asserted_terms();
    bool saw_quant = false;
    bool saw_dt = false;
    bool saw_int = false;
    bool saw_arith = false;
    bool saw_bv = false;
    bool saw_array = false;
    bool saw_string = false;
    bool saw_fp = false;
    bool saw_patterns = false;

    auto scan_sort = [&](auto&& self, const Sort* s) -> void {
        if (!s) return;
        const Sort* rs = s->real_sort();
        if (rs->is_datatype_sort()) saw_dt = true;
        if (rs->is_int_sort()) { saw_int = true; saw_arith = true; }
        if (rs->is_real_sort()) saw_arith = true;
        if (rs->is_bitvec_sort()) saw_bv = true;
        if (rs->is_array_sort()) saw_array = true;
        if (rs->is_string_sort() || rs->is_reglan_sort()) saw_string = true;
        if (rs->is_fp_sort() || rs->is_rm_sort()) saw_fp = true;
        for (const Sort* arg : rs->args()) self(self, arg);
    };

    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk(assertions.begin(), assertions.end());
    size_t visited = 0;
    constexpr size_t kMaxFeatureWalk = 200000;
    while (!stk.empty() && visited < kMaxFeatureWalk) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        ++visited;
        scan_sort(scan_sort, t->sort());
        if (t->is_quantified()) {
            saw_quant = true;
            for (TermVariable* tv : t->as_quant()->variables()) {
                scan_sort(scan_sort, tv->sort());
            }
            stk.push_back(t->as_quant()->subformula());
        } else if (t->is_annotated()) {
            for (const auto& ann : t->as_annot()->annotations()) {
                if (ann.key == ":pattern") saw_patterns = true;
            }
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_application()) {
            const auto* app = t->as_app();
            const FunctionSymbol* fn = app->function();
            if (fn->is_constructor() || fn->is_selector() || fn->is_tester()) {
                saw_dt = true;
            }
            if (fn->is_defined() && fn->definition()) {
                stk.push_back(fn->definition());
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        } else if (t->is_lambda()) {
            for (TermVariable* tv : t->as_lambda()->variables()) {
                scan_sort(scan_sort, tv->sort());
            }
            stk.push_back(t->as_lambda()->subterm());
        } else if (t->is_match()) {
            saw_dt = true;
            stk.push_back(t->as_match()->data_term());
            for (const auto& mc : t->as_match()->cases()) stk.push_back(mc.body);
        }
    }

    const bool is_all_or_horn = (out_logic == "ALL" || out_logic == "HORN");
    feat.has_rec_funs = !solver.rec_fun_defs().empty();
    feat.has_quantifiers = saw_quant || feat.has_rec_funs ||
                           (assertions.empty() && has_logic && !is_all_or_horn &&
                            lg.is_quantified());
    feat.has_strings = (has_logic && !is_all_or_horn && lg.is_string()) || saw_string;
    feat.has_datatypes = (has_logic && !is_all_or_horn && lg.is_datatype()) || saw_dt;
    feat.has_integers = (has_logic && !is_all_or_horn && lg.is_has_integers()) || saw_int;
    feat.has_arithmetic = (has_logic && !is_all_or_horn && lg.is_arithmetic()) || saw_arith;
    feat.has_bitvectors = (has_logic && !is_all_or_horn && lg.is_bit_vector()) || saw_bv;
    feat.has_arrays = (has_logic && !is_all_or_horn && lg.is_array()) || saw_array;
    feat.has_fp = (has_logic && !is_all_or_horn && lg.is_floating_point()) || saw_fp;
    feat.has_patterns = saw_patterns;
    feat.large_input = (assertions.size() >= 100) || (content.size() >= 25000);
    feat.total_timeout_ms = total_timeout_ms;
    feat.produce_proofs = options.produce_proofs() ||
                          options.proof_check_mode() ||
                          options.produce_interpolants() ||
                          options.effective_proof_mode() != ProofMode::NONE;
    feat.produce_unsat_cores = options.produce_unsat_cores();
    feat.produce_models = options.produce_models() || options.model_check_mode();
    feat.has_user_propagator = solver.has_user_propagator();
    feat.has_objectives = solver.has_objectives();
    feat.explicit_side_engine = (options.induct_mode() != SideEngineMode::OFF ||
                                 options.fmb_mode() != SideEngineMode::OFF ||
                                 options.fo_sup_mode() != SideEngineMode::OFF);
    feat.fo_supports_unsat_cores = HelixSolver::fo_supports_unsat_cores();
    feat.induct_supports_unsat_cores = HelixSolver::induct_supports_unsat_cores();
    return feat;
}

#ifdef HELIX_HAS_POSIX_FORK
struct PipePair {
    int rfd = -1;
    int wfd = -1;

    PipePair() = default;
    PipePair(const PipePair&) = delete;
    PipePair& operator=(const PipePair&) = delete;
    PipePair(PipePair&& o) noexcept : rfd(o.rfd), wfd(o.wfd) { o.rfd = -1; o.wfd = -1; }
    PipePair& operator=(PipePair&& o) noexcept {
        if (this != &o) {
            close_all();
            rfd = o.rfd;
            wfd = o.wfd;
            o.rfd = -1;
            o.wfd = -1;
        }
        return *this;
    }
    ~PipePair() { close_all(); }

    bool open() {
        int fds[2] = {-1, -1};
        if (::pipe(fds) != 0) return false;
        rfd = fds[0];
        wfd = fds[1];
        return true;
    }
    void set_read_nonblock() {
        if (rfd >= 0) {
            int fl = ::fcntl(rfd, F_GETFL, 0);
            if (fl >= 0) ::fcntl(rfd, F_SETFL, fl | O_NONBLOCK);
        }
    }
    void close_read() {
        if (rfd >= 0) { ::close(rfd); rfd = -1; }
    }
    void close_write() {
        if (wfd >= 0) { ::close(wfd); wfd = -1; }
    }
    void close_all() {
        close_read();
        close_write();
    }
    // Drain all currently available bytes without blocking. Returns false on EOF.
    bool drain_into(std::string& dst) {
        if (rfd < 0) return false;
        char buf[8192];
        while (true) {
            ssize_t n = ::read(rfd, buf, sizeof(buf));
            if (n > 0) {
                dst.append(buf, static_cast<size_t>(n));
            } else if (n == 0) {
                close_read();
                return false;
            } else {
                if (errno == EINTR) continue;
                if (errno == EAGAIN || errno == EWOULDBLOCK) return true;
                close_read();
                return false;
            }
        }
    }
};
#endif

} // namespace

std::string PortfolioStage::describe() const {
    std::ostringstream os;
    if (!label.empty()) os << "[" << label << "] ";
    os << "timeout_frac=" << timeout_fraction;
    if (max_timeout_ms > 0) os << " cap_ms=" << max_timeout_ms;
    for (const auto& [k, v] : options) {
        os << " " << k << "=" << v;
    }
    return os.str();
}

PortfolioDriver::PortfolioDriver(HelixSolver& solver,
                                 OptionMap& options,
                                 std::ostream& out,
                                 PortfolioConfig cfg)
    : solver_(solver), options_(options), out_(out), cfg_(cfg) {
    register_all_side_engines();
    if (cfg_.max_jobs == 0) cfg_.max_jobs = 1;
}

PortfolioStrategy PortfolioDriver::get_strategy(bool incremental,
                                                std::string_view logic,
                                                bool has_strings) {
    register_all_side_engines();
    PortfolioFeatures f;
    f.has_strings = has_strings;
    f.fo_supports_unsat_cores = HelixSolver::fo_supports_unsat_cores();
    f.induct_supports_unsat_cores = HelixSolver::induct_supports_unsat_cores();
    if (!logic.empty() && logic != "ALL" && logic != "HORN") {
        try {
            Logics lg = Logics::value_of(logic);
            f.has_quantifiers = lg.is_quantified();
            f.has_datatypes = lg.is_datatype();
            f.has_integers = lg.is_has_integers();
            f.has_arithmetic = lg.is_arithmetic();
            f.has_bitvectors = lg.is_bit_vector();
            f.has_arrays = lg.is_array();
            f.has_fp = lg.is_floating_point();
            f.has_strings = f.has_strings || lg.is_string();
        } catch (...) {
            f.has_quantifiers = !logic.starts_with("QF_");
        }
    }
    return get_strategy(incremental, logic, f);
}

PortfolioStrategy PortfolioDriver::get_strategy(bool incremental,
                                                std::string_view logic,
                                                const PortfolioFeatures& f) {
    PortfolioStrategy s;
    if (incremental || f.explicit_side_engine || f.has_objectives) {
        // Incremental track, OMT objectives, or explicit user side-engine flag:
        // single in-process configuration (never fork / never override user choice).
        s.add(0.0, incremental ? "incremental-default" : "default");
        return s;
    }

    // String logics (QF_S, QF_SLIA, QF_SNIA, or ALL containing strings without quantifiers):
    // Two-round geometric schedule (fast probe round ~3.3% @ 1200s + deep-dive round ~96.7%):
    //   Round 1 (fast probe, capped so 1200s never starves later engines):
    //     Stage 0: default-fast  min(10%, 15s) — solves ~95%+ in ms-seconds
    //     Stage 1: fmf-fast      min(10%, 15s) — fast finite-model SATs (pyex/py-conbyte/slent)
    //     Stage 2: sat-bmc-fast  min(10%, 10s) — fast CaDiCaL word-equation SATs (transducer/Kepler)
    //   Round 2 (deep dive):
    //     Stage 3: fmf-deep      min(32%, 300s) — full cvc5-grade FMF budget for hard multi-var SATs
    //     Stage 4: sat-bmc-deep  min(12%, 120s) — deep CaDiCaL BMC word equations
    //     Stage 5: default-deep  remaining (~740s @ 1200s), expanded split limit for hard UNSAT/models
    if (is_one_of(logic, "QF_S", "QF_SLIA", "QF_SNIA") ||
        (logic == "ALL" && f.has_strings && !f.has_quantifiers)) {
        s.add(0.10, "strings-default-fast", 15000ULL)
            .set(smtlib::STRINGS_FMF, "false")
            .set(smtlib::STRINGS_SAT_BMC, "false");
        s.add(0.10, "strings-fmf-fast", 15000ULL)
            .set(smtlib::STRINGS_FMF, "true")
            .set(smtlib::STRINGS_SAT_BMC, "false");
        s.add(0.10, "strings-sat-bmc-fast", 10000ULL)
            .set(smtlib::STRINGS_FMF, "false")
            .set(smtlib::STRINGS_SAT_BMC, "true");
        s.add(0.32, "strings-fmf-deep", 300000ULL)
            .set(smtlib::STRINGS_FMF, "true")
            .set(smtlib::STRINGS_SAT_BMC, "false");
        s.add(0.12, "strings-sat-bmc-deep", 120000ULL)
            .set(smtlib::STRINGS_FMF, "false")
            .set(smtlib::STRINGS_SAT_BMC, "true");
        s.add(0.0, "strings-default-deep")
            .set(smtlib::STRINGS_FMF, "false")
            .set(smtlib::STRINGS_SAT_BMC, "false")
            .set(smtlib::STRINGS_SPLIT_LIMIT, "100000");
        return s;
    }

    // Nonlinear arithmetic (MCSAT + BV under-approx + diversified search)
    if (is_one_of(logic, "QF_NIA", "QF_NRA", "QF_NIRA")) {
        s.add(0.40, "nl-default");
        s.add(0.30, "nl-tab-seed7")
            .set(":theory-aware-branching", "true")
            .set(smtlib::RANDOM_SEED, "7");
        s.add(0.0, "nl-nodioph")
            .set(":la-diophantine", "false")
            .set(smtlib::RANDOM_SEED, "19");
        return s;
    }

    // Linear integer arithmetic
    if (logic == "QF_LIA") {
        s.add(0.50, "lia-default");
        s.add(0.0, "lia-tab-seed11")
            .set(":theory-aware-branching", "true")
            .set(smtlib::RANDOM_SEED, "11");
        return s;
    }

    // Quantified logics (non-HORN; also ALL when quantifiers/define-fun-rec are present).
    const bool is_quant_logic =
        (logic != "HORN" && !logic.empty() && !logic.starts_with("QF_") &&
         ((logic != "ALL" && f.has_quantifiers) ||
          (logic == "ALL" && (f.has_quantifiers || f.has_rec_funs))));
    if (is_quant_logic) {
        // Respect :produce-proofs / :produce-interpolants / :proof-check-mode:
        // skip standalone FMB / Induct / FO Superposition and stay on proof-producing CDCL(T).
        const bool side_ok = !f.produce_proofs;
        const bool fmb_ok = side_ok && !f.has_user_propagator;
        const bool fo_ok = side_ok && (!f.produce_unsat_cores || f.fo_supports_unsat_cores);
        const bool induct_ok = side_ok && (!f.produce_unsat_cores || f.induct_supports_unsat_cores);
        const bool two_round = (f.total_timeout_ms > 10000ULL);

        if (!side_ok || f.has_fp || (!fmb_ok && !fo_ok && !induct_ok)) {
            s.add(0.40, "quant-default");
            s.add(0.30, "quant-tab-seed13")
                .set(":theory-aware-branching", "true")
                .set(smtlib::RANDOM_SEED, "13");
            s.add(0.0, "quant-prop-unknown")
                .set(smtlib::PROPAGATE_UNKNOWN_TERMS, "true");
            return s;
        }

        // 1. Quantified Datatypes: UFDT / UFDTLIA / AUFDT* / DT
        if (f.has_datatypes || is_one_of(logic, "UFDT", "UFDTLIA", "UFDTLIRA", "UFDTNIA",
                                         "UFDTNIRA", "AUFDTLIA", "AUFDTLIRA", "AUFDTNIRA", "DT")) {
            const bool is_vc_dt = (f.large_input || f.has_patterns);
            if (f.has_arithmetic && is_vc_dt) {
                // Large / verification-condition UFDTLIA (e.g. Boogie/Dafny/Why3 with :pattern
                // triggers or large assertion counts): prioritize CDCL(T) (E-matching + CEGQI)
                // and FO Superposition with SInE in top slots (4 stages => all race full budget
                // at --portfolio-jobs 4, without wasting a slot on FMB).
                if (!two_round) {
                    s.add(0.38, "ufdtlia-default");
                    if (fo_ok) {
                        s.add(0.32, "ufdtlia-fo-sine")
                            .set(smtlib::FO_SUP_MODE, "only")
                            .set(smtlib::FO_SINE, "true");
                        s.add(induct_ok ? 0.18 : 0.0, "ufdtlia-fo-sup")
                            .set(smtlib::FO_SUP_MODE, "only")
                            .set(smtlib::FO_SINE, "false");
                    }
                    if (induct_ok) {
                        s.add(0.0, "ufdtlia-induct").set(smtlib::INDUCT_MODE, "only");
                    } else if (!fo_ok) {
                        s.add(0.0, "ufdtlia-default-deep")
                            .set(":theory-aware-branching", "true")
                            .set(smtlib::PROPAGATE_UNKNOWN_TERMS, "true");
                    }
                } else {
                    // Round 1 (fast probe)
                    s.add(0.15, "ufdtlia-default-fast", 25000ULL);
                    if (fo_ok) {
                        s.add(0.15, "ufdtlia-fo-sine-fast", 25000ULL)
                            .set(smtlib::FO_SUP_MODE, "only")
                            .set(smtlib::FO_SINE, "true");
                        s.add(0.10, "ufdtlia-fo-sup-fast", 20000ULL)
                            .set(smtlib::FO_SUP_MODE, "only")
                            .set(smtlib::FO_SINE, "false");
                    }
                    if (induct_ok) {
                        s.add(0.10, "ufdtlia-induct-fast", 20000ULL)
                            .set(smtlib::INDUCT_MODE, "only");
                    }
                    // Round 2 (deep dive)
                    if (fo_ok) {
                        s.add(0.28, "ufdtlia-fo-sine-deep", 300000ULL)
                            .set(smtlib::FO_SUP_MODE, "only")
                            .set(smtlib::FO_SINE, "true");
                        s.add(0.22, "ufdtlia-fo-sup-deep", 240000ULL)
                            .set(smtlib::FO_SUP_MODE, "only")
                            .set(smtlib::FO_SINE, "false");
                    }
                    if (induct_ok) {
                        s.add(0.18, "ufdtlia-induct-deep", 180000ULL)
                            .set(smtlib::INDUCT_MODE, "only");
                    }
                    s.add(0.0, "ufdtlia-default-deep")
                        .set(":theory-aware-branching", "true")
                        .set(smtlib::PROPAGATE_UNKNOWN_TERMS, "true");
                }
                return s;
            }
            if (!f.has_arithmetic && is_vc_dt) {
                // Large / verification-condition pure UFDT with :pattern triggers or large
                // assertion counts: prioritize CDCL(T) and FO SInE (4 stages => full budget at p4).
                if (!two_round) {
                    s.add(0.42, "ufdt-vc-default");
                    if (fo_ok) {
                        s.add(0.26, "ufdt-vc-fo-sine")
                            .set(smtlib::FO_SUP_MODE, "only")
                            .set(smtlib::FO_SINE, "true");
                        s.add(induct_ok ? 0.20 : 0.0, "ufdt-vc-fo-sup")
                            .set(smtlib::FO_SUP_MODE, "only")
                            .set(smtlib::FO_SINE, "false");
                    }
                    if (induct_ok) {
                        s.add(0.0, "ufdt-vc-induct").set(smtlib::INDUCT_MODE, "only");
                    } else if (!fo_ok) {
                        s.add(0.0, "ufdt-vc-default-deep")
                            .set(":theory-aware-branching", "true")
                            .set(smtlib::PROPAGATE_UNKNOWN_TERMS, "true");
                    }
                } else {
                    s.add(0.15, "ufdt-vc-default-fast", 25000ULL);
                    if (fo_ok) {
                        s.add(0.15, "ufdt-vc-fo-sine-fast", 25000ULL)
                            .set(smtlib::FO_SUP_MODE, "only")
                            .set(smtlib::FO_SINE, "true");
                        s.add(0.10, "ufdt-vc-fo-sup-fast", 20000ULL)
                            .set(smtlib::FO_SUP_MODE, "only")
                            .set(smtlib::FO_SINE, "false");
                    }
                    if (induct_ok) {
                        s.add(0.10, "ufdt-vc-induct-fast", 20000ULL)
                            .set(smtlib::INDUCT_MODE, "only");
                    }
                    if (fo_ok) {
                        s.add(0.25, "ufdt-vc-fo-sine-deep", 300000ULL)
                            .set(smtlib::FO_SUP_MODE, "only")
                            .set(smtlib::FO_SINE, "true");
                        s.add(0.22, "ufdt-vc-fo-sup-deep", 240000ULL)
                            .set(smtlib::FO_SUP_MODE, "only")
                            .set(smtlib::FO_SINE, "false");
                    }
                    if (induct_ok) {
                        s.add(0.20, "ufdt-vc-induct-deep", 240000ULL)
                            .set(smtlib::INDUCT_MODE, "only");
                    }
                    s.add(0.0, "ufdt-vc-default-deep")
                        .set(":theory-aware-branching", "true")
                        .set(smtlib::PROPAGATE_UNKNOWN_TERMS, "true");
                }
                return s;
            }
            // Small inductive / enum-DT UFDT and UFDTLIA: keep induction & FMB slices strong.
            if (!two_round) {
                s.add(0.10, "ufdt-default");
                if (fmb_ok) {
                    s.add(0.14, "ufdt-fmb").set(smtlib::FMB_MODE, "only");
                }
                if (fo_ok && f.large_input) {
                    s.add(0.16, "ufdt-fo-sine")
                        .set(smtlib::FO_SUP_MODE, "only")
                        .set(smtlib::FO_SINE, "true");
                }
                if (fo_ok) {
                    s.add(induct_ok ? 0.22 : 0.0, "ufdt-fo-sup")
                        .set(smtlib::FO_SUP_MODE, "only")
                        .set(smtlib::FO_SINE, "false");
                }
                if (induct_ok) {
                    s.add(0.0, "ufdt-induct").set(smtlib::INDUCT_MODE, "only");
                } else if (!fo_ok) {
                    s.add(0.0, "ufdt-default-deep")
                        .set(":theory-aware-branching", "true")
                        .set(smtlib::PROPAGATE_UNKNOWN_TERMS, "true");
                }
            } else {
                // Round 1 (fast probe)
                s.add(0.08, "ufdt-default-fast", 15000ULL);
                if (fmb_ok) {
                    s.add(0.08, "ufdt-fmb-fast", 15000ULL).set(smtlib::FMB_MODE, "only");
                }
                if (induct_ok) {
                    s.add(0.15, "ufdt-induct-fast", 30000ULL).set(smtlib::INDUCT_MODE, "only");
                }
                if (fo_ok && f.large_input) {
                    s.add(0.08, "ufdt-fo-sine-fast", 15000ULL)
                        .set(smtlib::FO_SUP_MODE, "only")
                        .set(smtlib::FO_SINE, "true");
                }
                if (fo_ok) {
                    s.add(0.12, "ufdt-fo-sup-fast", 30000ULL)
                        .set(smtlib::FO_SUP_MODE, "only")
                        .set(smtlib::FO_SINE, "false");
                }
                // Round 2 (deep dive)
                if (induct_ok) {
                    s.add(0.30, "ufdt-induct-deep", 360000ULL).set(smtlib::INDUCT_MODE, "only");
                }
                if (fo_ok) {
                    s.add(0.25, "ufdt-fo-sup-deep", 300000ULL)
                        .set(smtlib::FO_SUP_MODE, "only")
                        .set(smtlib::FO_SINE, "false");
                }
                if (fmb_ok) {
                    s.add(0.12, "ufdt-fmb-deep", 120000ULL).set(smtlib::FMB_MODE, "only");
                }
                s.add(0.0, "ufdt-default-deep")
                    .set(":theory-aware-branching", "true")
                    .set(smtlib::PROPAGATE_UNKNOWN_TERMS, "true");
            }
            return s;
        }

        // 2. Pure Quantified UF (no DT / Arith / BV / Arrays):
        //    Helix CDCL(T) + FMB (SAT) + FO Superposition (UNSAT) + FO SInE on large inputs.
        if (logic == "UF" ||
            (!f.has_arithmetic && !f.has_bitvectors && !f.has_arrays && !f.has_strings)) {
            if (!two_round) {
                if (f.large_input) {
                    s.add(0.12, "uf-default");
                    if (fmb_ok) {
                        s.add(0.28, "uf-fmb").set(smtlib::FMB_MODE, "only");
                    }
                    if (fo_ok) {
                        s.add(0.18, "uf-fo-sine")
                            .set(smtlib::FO_SUP_MODE, "only")
                            .set(smtlib::FO_SINE, "true");
                        s.add(0.0, "uf-fo-sup")
                            .set(smtlib::FO_SUP_MODE, "only")
                            .set(smtlib::FO_SINE, "false");
                    } else {
                        s.add(0.0, "uf-default-deep")
                            .set(":theory-aware-branching", "true")
                            .set(smtlib::PROPAGATE_UNKNOWN_TERMS, "true");
                    }
                } else {
                    s.add(0.16, "uf-default");
                    if (fmb_ok) {
                        s.add(fo_ok ? 0.34 : 0.44, "uf-fmb").set(smtlib::FMB_MODE, "only");
                    }
                    if (fo_ok) {
                        s.add(0.0, "uf-fo-sup")
                            .set(smtlib::FO_SUP_MODE, "only")
                            .set(smtlib::FO_SINE, "false");
                    } else {
                        s.add(0.0, "uf-default-deep")
                            .set(":theory-aware-branching", "true")
                            .set(smtlib::PROPAGATE_UNKNOWN_TERMS, "true");
                    }
                }
            } else {
                // Round 1 (fast probe)
                s.add(0.08, "uf-default-fast", 15000ULL);
                if (fmb_ok) {
                    s.add(0.10, "uf-fmb-fast", 20000ULL).set(smtlib::FMB_MODE, "only");
                }
                if (fo_ok && f.large_input) {
                    s.add(0.08, "uf-fo-sine-fast", 15000ULL)
                        .set(smtlib::FO_SUP_MODE, "only")
                        .set(smtlib::FO_SINE, "true");
                }
                if (fo_ok) {
                    s.add(0.12, "uf-fo-sup-fast", 30000ULL)
                        .set(smtlib::FO_SUP_MODE, "only")
                        .set(smtlib::FO_SINE, "false");
                }
                // Round 2 (deep dive)
                if (fmb_ok) {
                    s.add(0.28, "uf-fmb-deep", 300000ULL).set(smtlib::FMB_MODE, "only");
                }
                if (fo_ok) {
                    s.add(0.26, "uf-fo-sup-deep", 360000ULL)
                        .set(smtlib::FO_SUP_MODE, "only")
                        .set(smtlib::FO_SINE, "false");
                    if (f.large_input) {
                        s.add(0.12, "uf-fo-sine-deep", 180000ULL)
                            .set(smtlib::FO_SUP_MODE, "only")
                            .set(smtlib::FO_SINE, "true");
                    }
                }
                s.add(0.0, "uf-default-deep")
                    .set(":theory-aware-branching", "true")
                    .set(smtlib::PROPAGATE_UNKNOWN_TERMS, "true");
            }
            return s;
        }

        // 3. Quantified BitVectors: UFBV / AUFBV / BV / ABV
        //    Helix default (BvQuantSolver + CDCL(T)) + FMB (small-width UFBV) + FO Superposition (AVATAR).
        if (f.has_bitvectors || is_one_of(logic, "UFBV", "AUFBV", "BV", "ABV")) {
            if (!two_round) {
                s.add(0.50, "ufbv-default");
                if (fmb_ok) {
                    s.add(0.16, "ufbv-fmb").set(smtlib::FMB_MODE, "only");
                }
                if (fo_ok && f.large_input) {
                    s.add(0.10, "ufbv-fo-sine")
                        .set(smtlib::FO_SUP_MODE, "only")
                        .set(smtlib::FO_SINE, "true");
                }
                if (fo_ok) {
                    s.add(0.16, "ufbv-fo-sup")
                        .set(smtlib::FO_SUP_MODE, "only")
                        .set(smtlib::FO_SINE, "false");
                }
                s.add(0.0, "ufbv-tab-seed13")
                    .set(":theory-aware-branching", "true")
                    .set(smtlib::RANDOM_SEED, "13");
            } else {
                // Round 1 (fast probe)
                s.add(0.18, "ufbv-default-fast", 30000ULL);
                if (fmb_ok) {
                    s.add(0.12, "ufbv-fmb-fast", 20000ULL).set(smtlib::FMB_MODE, "only");
                }
                if (fo_ok && f.large_input) {
                    s.add(0.08, "ufbv-fo-sine-fast", 15000ULL)
                        .set(smtlib::FO_SUP_MODE, "only")
                        .set(smtlib::FO_SINE, "true");
                }
                if (fo_ok) {
                    s.add(0.12, "ufbv-fo-sup-fast", 30000ULL)
                        .set(smtlib::FO_SUP_MODE, "only")
                        .set(smtlib::FO_SINE, "false");
                }
                // Round 2 (deep dive)
                if (fmb_ok) {
                    s.add(0.20, "ufbv-fmb-deep", 240000ULL).set(smtlib::FMB_MODE, "only");
                }
                if (fo_ok) {
                    s.add(0.22, "ufbv-fo-sup-deep", 240000ULL)
                        .set(smtlib::FO_SUP_MODE, "only")
                        .set(smtlib::FO_SINE, "false");
                }
                s.add(0.20, "ufbv-tab-deep", 240000ULL)
                    .set(":theory-aware-branching", "true")
                    .set(smtlib::RANDOM_SEED, "13");
                s.add(0.0, "ufbv-prop-unknown")
                    .set(smtlib::PROPAGATE_UNKNOWN_TERMS, "true");
            }
            return s;
        }

        // 4. Quantified Arithmetic + UF/Arrays: UFLIA / AUFLIA / LIA / UFLRA / AUFLIRA / UFNIA / ...
        //    Helix default CDCL(T) + Induct (Int) + FO Superposition (AVATAR-modulo-Helix).
        if (f.has_arithmetic || f.has_arrays) {
            const bool use_induct = induct_ok && f.has_integers;
            if (!two_round) {
                s.add(0.45, "quant-arith-default");
                if (use_induct) {
                    s.add(0.16, "quant-arith-induct").set(smtlib::INDUCT_MODE, "only");
                }
                if (fo_ok && f.large_input) {
                    s.add(0.12, "quant-arith-fo-sine")
                        .set(smtlib::FO_SUP_MODE, "only")
                        .set(smtlib::FO_SINE, "true");
                }
                if (fo_ok) {
                    s.add(0.18, "quant-arith-fo-sup")
                        .set(smtlib::FO_SUP_MODE, "only")
                        .set(smtlib::FO_SINE, "false");
                }
                s.add(0.0, "quant-arith-tab-seed13")
                    .set(":theory-aware-branching", "true")
                    .set(smtlib::RANDOM_SEED, "13");
            } else {
                // Round 1 (fast probe)
                s.add(0.15, "quant-arith-default-fast", 25000ULL);
                if (use_induct) {
                    s.add(0.12, "quant-arith-induct-fast", 25000ULL)
                        .set(smtlib::INDUCT_MODE, "only");
                }
                if (fo_ok && f.large_input) {
                    s.add(0.08, "quant-arith-fo-sine-fast", 15000ULL)
                        .set(smtlib::FO_SUP_MODE, "only")
                        .set(smtlib::FO_SINE, "true");
                }
                if (fo_ok) {
                    s.add(0.12, "quant-arith-fo-sup-fast", 30000ULL)
                        .set(smtlib::FO_SUP_MODE, "only")
                        .set(smtlib::FO_SINE, "false");
                }
                // Round 2 (deep dive)
                if (use_induct) {
                    s.add(0.20, "quant-arith-induct-deep", 240000ULL)
                        .set(smtlib::INDUCT_MODE, "only");
                }
                if (fo_ok) {
                    s.add(0.22, "quant-arith-fo-sup-deep", 240000ULL)
                        .set(smtlib::FO_SUP_MODE, "only")
                        .set(smtlib::FO_SINE, "false");
                }
                s.add(0.20, "quant-arith-tab-deep", 240000ULL)
                    .set(":theory-aware-branching", "true")
                    .set(smtlib::RANDOM_SEED, "13");
                s.add(0.0, "quant-arith-prop-unknown")
                    .set(smtlib::PROPAGATE_UNKNOWN_TERMS, "true");
            }
            return s;
        }

        // Generic quantified fallback
        s.add(0.40, "quant-default");
        s.add(0.30, "quant-tab-seed13")
            .set(":theory-aware-branching", "true")
            .set(smtlib::RANDOM_SEED, "13");
        s.add(0.0, "quant-prop-unknown")
            .set(smtlib::PROPAGATE_UNKNOWN_TERMS, "true");
        return s;
    }

    // Fast single-engine logics (QF_BV, QF_FP, QF_BVFP, QF_ABV, QF_IDL, QF_LRA, HORN, etc.):
    // Single stage => runs directly in-process with zero fork overhead.
    s.add(0.0, "default");
    return s;
}

bool PortfolioDriver::script_looks_incremental(std::string_view content) {
    return classify_script(content) != ScriptKind::SingleCheckSat;
}

uint64_t PortfolioDriver::resolve_total_timeout_ms_from(const OptionMap& opts) {
    if (opts.timeout_ms() > 0) {
        return static_cast<uint64_t>(opts.timeout_ms());
    }
    if (const char* env = std::getenv("STAREXEC_WALLCLOCK_LIMIT")) {
        try {
            long long secs = std::stoll(env);
            if (secs > 5) return static_cast<uint64_t>(secs - 2) * 1000ULL;
            if (secs > 0) return static_cast<uint64_t>(secs) * 1000ULL;
        } catch (...) {
        }
    }
    return kDefaultPortfolioTimeoutMs;
}

uint64_t PortfolioDriver::resolve_total_timeout_ms() const {
    return resolve_total_timeout_ms_from(options_);
}

int PortfolioDriver::run_script(const std::string& content, const std::string& filename) {
    using Clock = std::chrono::steady_clock;
    last_used_fast_probe_ = false;
    last_used_fork_pool_ = false;

    const ScriptKind kind = cfg_.incremental ? ScriptKind::Incremental : classify_script(content);
    const bool single_process = (kind != ScriptKind::SingleCheckSat);
    const auto global_start = Clock::now();
    const uint64_t init_total_ms = resolve_total_timeout_ms();

    // Lightweight zero-fork fast in-process probe (Item F):
    // When max_jobs > 1 on a clean single-query script <= 256KB with >= 300ms budget,
    // probe stage 0 in an isolated temporary HelixSolver for 60-100ms BEFORE spawning N
    // COW child processes. If SAT/UNSAT, emit output + trailing commands with ZERO fork
    // overhead; if UNKNOWN, discard the temporary solver completely (ZERO state pollution
    // in parent `solver_` / `options_` / `out_`) and fall through to the COW fork pool.
    constexpr size_t kMaxFastProbeBytes = 262144ULL;
    const bool can_fast_probe =
        cfg_.max_jobs > 1 &&
        !cfg_.dry_run &&
        !single_process &&
        init_total_ms >= 300ULL &&
        content.size() <= kMaxFastProbeBytes &&
        !solver_.theory().has_logic() &&
        solver_.asserted_terms().empty() &&
        !solver_.has_user_propagator() &&
        !solver_.has_objectives() &&
        solver_.stack_level() == 0 &&
        !script_has_channel_redirect(content) &&
        SignalHandler::received_signal() == 0;

    if (can_fast_probe) {
        OptionMap probe_opts(options_);
        HelixSolver probe_solver(probe_opts);
        probe_solver.attach_signal_flags(SignalHandler::cancel_flag(), SignalHandler::timeout_flag());
        std::ostringstream probe_out;
        bool probe_aborted = false;

        SMTLIB2Parser probe_parser(probe_solver, probe_opts, probe_out);
        probe_parser.set_portfolio_hook(
            [&](const std::function<void()>& continue_trailing) -> bool {
                const uint64_t probe_total_ms = resolve_total_timeout_ms_from(probe_opts);
                std::string logic;
                PortfolioFeatures feat = extract_portfolio_features(
                    probe_solver, probe_opts, content, probe_total_ms, logic);
                PortfolioStrategy strat = get_strategy(/*incremental=*/false, logic, feat);
                if (strat.stages.empty()) return false;

                // Single-stage strategy: finish directly in-process (1 parse, 0 forks).
                if (strat.stages.size() == 1) {
                    for (const auto& [k, v] : strat.stages[0].options) {
                        probe_opts.set_from_string(k, v);
                        probe_solver.set_option(k, probe_opts.get(k));
                    }
                    last_used_fast_probe_ = true;
                    return false;
                }

                if (probe_total_ms < 300ULL) {
                    probe_aborted = true;
                    return true;
                }

                uint64_t probe_ms = std::clamp<uint64_t>(probe_total_ms / 30ULL, 60ULL, 80ULL);
                if (strat.stages[0].max_timeout_ms > 0) {
                    probe_ms = std::min(probe_ms, strat.stages[0].max_timeout_ms);
                }
                const uint64_t elapsed_ms = static_cast<uint64_t>(
                    std::chrono::duration_cast<std::chrono::milliseconds>(
                        Clock::now() - global_start).count());
                if (elapsed_ms + 120ULL >= probe_total_ms) {
                    probe_aborted = true;
                    return true;
                }
                probe_ms = std::min<uint64_t>(probe_ms, (probe_total_ms - elapsed_ms) / 3);
                if (probe_ms < 30ULL) {
                    probe_aborted = true;
                    return true;
                }

                const int64_t saved_to_ms = probe_opts.timeout_ms();
                for (const auto& [k, v] : strat.stages[0].options) {
                    probe_opts.set_from_string(k, v);
                    probe_solver.set_option(k, probe_opts.get(k));
                }
                probe_opts.set_from_string(smtlib::TIMEOUT, std::to_string(probe_ms));
                probe_solver.set_option(smtlib::TIMEOUT, probe_opts.get(smtlib::TIMEOUT));

                LBool res = probe_solver.check_sat();
                if (res == LBool::SAT || res == LBool::UNSAT) {
                    // Restore generous timeout before running (get-model) / (get-unsat-core) / trailing commands.
                    if (saved_to_ms <= 0) {
                        probe_opts.set_from_string(smtlib::TIMEOUT, "0");
                    } else {
                        const uint64_t now_elapsed = static_cast<uint64_t>(
                            std::chrono::duration_cast<std::chrono::milliseconds>(
                                Clock::now() - global_start).count());
                        const uint64_t rem_ms = (probe_total_ms > now_elapsed)
                                                    ? std::max<uint64_t>(100ULL, probe_total_ms - now_elapsed)
                                                    : 100ULL;
                        probe_opts.set_from_string(smtlib::TIMEOUT, std::to_string(rem_ms));
                    }
                    probe_solver.set_option(smtlib::TIMEOUT, probe_opts.get(smtlib::TIMEOUT));

                    probe_out << lbool_to_string(res) << "\n";
                    if (continue_trailing) {
                        continue_trailing();
                    }
                    if (cfg_.print_stats) {
                        std::cerr << probe_solver.statistics_report();
                        std::cerr.flush();
                    }
                    last_used_fast_probe_ = true;
                    return true;
                }

                probe_aborted = true;
                return true;
            });

        int probe_rc = probe_parser.parse_string(content, filename);
        if (!probe_aborted) {
            std::string captured = probe_out.str();
            if (!captured.empty()) {
                out_.write(captured.data(), static_cast<std::streamsize>(captured.size()));
                out_.flush();
            }
            return probe_rc;
        }
        if (SignalHandler::received_signal() != 0) {
            return 0;
        }
        // Probe returned UNKNOWN: temporary solver & buffer are destroyed here with
        // ZERO mutation to `solver_`, `options_`, or `out_`. Fall through cleanly.
    }

    SMTLIB2Parser parser(solver_, options_, out_);
    if (!single_process) {
        parser.set_portfolio_hook(
            [&](const std::function<void()>& continue_trailing) -> bool {
                const uint64_t cur_total_ms = resolve_total_timeout_ms();
                std::string logic;
                PortfolioFeatures feat = extract_portfolio_features(
                    solver_, options_, content, cur_total_ms, logic);

                PortfolioStrategy strat = get_strategy(/*incremental=*/false, logic, feat);
                if (strat.stages.empty()) return false;

                if (cfg_.dry_run) {
                    out_ << "; portfolio logic=" << logic
                         << " total_timeout_ms=" << feat.total_timeout_ms
                         << " max_jobs=" << cfg_.max_jobs
                         << " quant=" << (feat.has_quantifiers ? "true" : "false")
                         << " large=" << (feat.large_input ? "true" : "false")
                         << " pat=" << (feat.has_patterns ? "true" : "false") << "\n";
                    for (size_t idx = 0; idx < strat.stages.size(); ++idx) {
                        out_ << "; stage " << idx << ": " << strat.stages[idx].describe() << "\n";
                    }
                    out_.flush();
                    return true;
                }

                // Single-stage strategy: apply options in-process with zero fork overhead!
                if (strat.stages.size() == 1) {
                    for (const auto& [k, v] : strat.stages[0].options) {
                        options_.set_from_string(k, v);
                        solver_.set_option(k, options_.get(k));
                    }
                    return false;
                }

                const uint64_t elapsed_ms = static_cast<uint64_t>(
                    std::chrono::duration_cast<std::chrono::milliseconds>(
                        Clock::now() - global_start).count());
                const uint64_t rem_budget_ms = (cur_total_ms > elapsed_ms)
                                                   ? (cur_total_ms - elapsed_ms)
                                                   : 1ULL;
                return run_pool(strat, continue_trailing, rem_budget_ms);
            });
    } else if (cfg_.dry_run) {
        if (kind == ScriptKind::SygusOrAbduct) {
            out_ << "; portfolio mode=sygus (single-process, no fork)\n";
        } else {
            out_ << "; portfolio mode=incremental (single-process, no fork)\n";
        }
        out_.flush();
        return 0;
    }

    return parser.parse_string(content, filename);
}

bool PortfolioDriver::run_pool(const PortfolioStrategy& strategy,
                               const std::function<void()>& continue_trailing,
                               uint64_t remaining_budget_ms) {
#ifndef HELIX_HAS_POSIX_FORK
    (void)strategy;
    (void)continue_trailing;
    (void)remaining_budget_ms;
    return false;
#else
    using Clock = std::chrono::steady_clock;

    last_used_fork_pool_ = true;
    const uint64_t total_ms = std::max<uint64_t>(1ULL, remaining_budget_ms);
    const auto global_start = Clock::now();
    const auto global_deadline =
        global_start + std::chrono::milliseconds(total_ms);

    enum class JobState : uint8_t { Pending, Running, Done };
    struct Job {
        PortfolioStage stage;
        JobState state = JobState::Pending;
        pid_t pid = -1;
        PipePair out_pipe;
        PipePair err_pipe;
        std::string out_buf;
        std::string err_buf;
        Clock::time_point hard_deadline;
    };

    std::vector<Job> jobs;
    jobs.reserve(strategy.stages.size());
    for (const auto& st : strategy.stages) {
        Job j;
        j.stage = st;
        jobs.push_back(std::move(j));
    }

    size_t next_job = 0;
    size_t running = 0;

    auto kill_all_running = [&]() {
        for (auto& j : jobs) {
            if (j.state == JobState::Running && j.pid > 0) {
                ::kill(j.pid, SIGKILL);
                int wst = 0;
                while (::waitpid(j.pid, &wst, 0) < 0 && errno == EINTR) {}
                j.pid = -1;
                j.out_pipe.close_all();
                j.err_pipe.close_all();
                j.state = JobState::Done;
                if (running > 0) --running;
            }
        }
    };

    auto start_next = [&]() -> bool {
        if (next_job >= jobs.size()) return false;
        const auto now = Clock::now();
        if (now >= global_deadline) return false;
        const uint64_t rem_ms = static_cast<uint64_t>(
            std::chrono::duration_cast<std::chrono::milliseconds>(global_deadline - now).count());
        if (rem_ms == 0) return false;

        Job& job = jobs[next_job];
        uint64_t stage_ms = rem_ms;
        if (cfg_.max_jobs >= jobs.size()) {
            // Every stage runs concurrently on its own slot: let each engine race
            // for the full remaining global budget until the first winner finishes.
            stage_ms = rem_ms;
        } else if (job.stage.timeout_fraction > 0.0) {
            uint64_t frac_ms = static_cast<uint64_t>(
                std::llround(static_cast<double>(total_ms) * job.stage.timeout_fraction));
            if (job.stage.max_timeout_ms > 0) {
                frac_ms = std::min(frac_ms, job.stage.max_timeout_ms);
            }
            if (cfg_.max_jobs > 1) {
                const uint64_t scaled = frac_ms * static_cast<uint64_t>(cfg_.max_jobs);
                frac_ms = (job.stage.max_timeout_ms > 0)
                              ? std::min(scaled, job.stage.max_timeout_ms)
                              : scaled;
            }
            stage_ms = std::min(rem_ms, std::max<uint64_t>(100ULL, frac_ms));
        } else if (job.stage.max_timeout_ms > 0) {
            stage_ms = std::min(rem_ms, std::max<uint64_t>(100ULL, job.stage.max_timeout_ms));
        }

        if (!job.out_pipe.open()) return false;
        if (!job.err_pipe.open()) {
            job.out_pipe.close_all();
            return false;
        }

        // Flush stdio/iostreams before fork so buffered bytes are never duplicated.
        out_.flush();
        std::cout.flush();
        std::cerr.flush();
        size_t pre_fork_oss_len = 0;
        if (auto* oss = dynamic_cast<std::ostringstream*>(&out_)) {
            pre_fork_oss_len = oss->str().size();
        }

        pid_t pid = ::fork();
        if (pid < 0) {
            job.out_pipe.close_all();
            job.err_pipe.close_all();
            return false;
        }
        if (pid == 0) {
            // Child process: redirect stdout/stderr to pipes, apply stage options,
            // execute check_sat() + trailing commands, and exit via _exit().
            int rc = 1;
            try {
                if (::dup2(job.out_pipe.wfd, STDOUT_FILENO) < 0) ::_exit(1);
                if (::dup2(job.err_pipe.wfd, STDERR_FILENO) < 0) ::_exit(1);
                job.out_pipe.close_all();
                job.err_pipe.close_all();
                // Close any inherited sibling pipe fds.
                for (size_t k = 0; k < next_job; ++k) {
                    jobs[k].out_pipe.close_all();
                    jobs[k].err_pipe.close_all();
                }

                for (const auto& [k, v] : job.stage.options) {
                    options_.set_from_string(k, v);
                    solver_.set_option(k, options_.get(k));
                }
                // Apply per-stage soft timeout so solver stops cleanly if needed.
                options_.set_from_string(smtlib::TIMEOUT, std::to_string(stage_ms));
                solver_.set_option(smtlib::TIMEOUT, options_.get(smtlib::TIMEOUT));

                LBool res = solver_.check_sat();
                if (res == LBool::SAT || res == LBool::UNSAT) {
                    out_ << lbool_to_string(res) << "\n";
                    out_.flush();
                    rc = 0;
                    // Run trailing commands ((get-model), (get-unsat-core), (exit), etc.)
                    // in the winning child so Model Validation & Unsat Core tracks work seamlessly!
                    if (continue_trailing) {
                        continue_trailing();
                    }
                    if (cfg_.print_stats) {
                        std::cerr << solver_.statistics_report();
                        std::cerr.flush();
                    }
                    out_.flush();
                    // If caller supplied an in-memory ostringstream (e.g. unit tests),
                    // forward newly appended bytes through the stdout pipe.
                    if (auto* oss = dynamic_cast<std::ostringstream*>(&out_)) {
                        std::string s = oss->str();
                        if (s.size() > pre_fork_oss_len) {
                            const char* p = s.data() + pre_fork_oss_len;
                            size_t rem = s.size() - pre_fork_oss_len;
                            while (rem > 0) {
                                ssize_t w = ::write(STDOUT_FILENO, p, rem);
                                if (w <= 0) break;
                                p += w;
                                rem -= static_cast<size_t>(w);
                            }
                        }
                    }
                    std::cout.flush();
                    std::cerr.flush();
                }
            } catch (...) {
                rc = 1;
            }
            ::_exit(rc);
        }

        // Parent process
        job.pid = pid;
        job.out_pipe.close_write();
        job.err_pipe.close_write();
        job.out_pipe.set_read_nonblock();
        job.err_pipe.set_read_nonblock();
        // Allow a brief grace window beyond soft stage_ms for trailing (get-model) printing,
        // strictly clamped by global_deadline.
        const uint64_t grace_ms = (total_ms <= 5000ULL) ? 100ULL : 200ULL;
        const auto grace_deadline = now + std::chrono::milliseconds(stage_ms + grace_ms);
        job.hard_deadline = std::min(global_deadline, grace_deadline);
        job.state = JobState::Running;
        ++next_job;
        ++running;
        return true;
    };

    while (next_job < jobs.size() || running > 0) {
        if (SignalHandler::received_signal() != 0) {
            kill_all_running();
            return true;
        }
        while (next_job < jobs.size() && running < cfg_.max_jobs) {
            if (!start_next()) break;
        }
        if (running == 0) break;

        // Non-blocking poll on all open read pipes (10ms tick) to prevent 64KB pipe deadlock
        // and react immediately when a worker finishes.
        std::vector<struct pollfd> pfds;
        pfds.reserve(running * 2);
        for (const auto& j : jobs) {
            if (j.state != JobState::Running) continue;
            if (j.out_pipe.rfd >= 0) pfds.push_back(pollfd{j.out_pipe.rfd, POLLIN, 0});
            if (j.err_pipe.rfd >= 0) pfds.push_back(pollfd{j.err_pipe.rfd, POLLIN, 0});
        }
        if (!pfds.empty()) {
            (void)::poll(pfds.data(), static_cast<nfds_t>(pfds.size()), 10);
        } else {
            ::usleep(5000);
        }

        const auto now = Clock::now();
        for (auto& j : jobs) {
            if (j.state != JobState::Running) continue;
            j.out_pipe.drain_into(j.out_buf);
            j.err_pipe.drain_into(j.err_buf);

            int wst = 0;
            pid_t r = ::waitpid(j.pid, &wst, WNOHANG);
            if (r == j.pid) {
                j.out_pipe.drain_into(j.out_buf);
                j.err_pipe.drain_into(j.err_buf);
                j.out_pipe.close_all();
                j.err_pipe.close_all();
                j.pid = -1;
                j.state = JobState::Done;
                --running;

                if (WIFEXITED(wst) && WEXITSTATUS(wst) == 0) {
                    kill_all_running();
                    if (!j.err_buf.empty()) {
                        std::cerr.write(j.err_buf.data(), static_cast<std::streamsize>(j.err_buf.size()));
                        std::cerr.flush();
                    }
                    if (!j.out_buf.empty()) {
                        out_.write(j.out_buf.data(), static_cast<std::streamsize>(j.out_buf.size()));
                        out_.flush();
                    }
                    return true;
                }
            } else if (now >= j.hard_deadline || now >= global_deadline) {
                ::kill(j.pid, SIGKILL);
                while (::waitpid(j.pid, &wst, 0) < 0 && errno == EINTR) {}
                j.pid = -1;
                j.out_pipe.close_all();
                j.err_pipe.close_all();
                j.state = JobState::Done;
                --running;
            }
        }
        if (now >= global_deadline) {
            kill_all_running();
            break;
        }
    }

    if (SignalHandler::received_signal() == 0) {
        out_ << "unknown\n";
        out_.flush();
    }
    return true;
#endif
}

} // namespace helix
