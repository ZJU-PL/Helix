#pragma once

#include <csignal>

namespace helix {

// Async-signal-safe interruption handler inspired by veriT's veriT-signal module.
// Captures SIGINT, SIGTERM, SIGALRM, and SIGXCPU:
//   - First signal sets atomic cancel/timeout flags so the solver terminates gracefully
//     at its next checkpoint (emitting `unknown` with `:reason-unknown canceled|timeout`).
//   - Second signal exits immediately via _exit() with a canonical exit code so a blocked
//     routine can never hang the process.
// Intentionally does NOT intercept SIGSEGV/SIGABRT/SIGFPE/SIGILL so ASAN and crash dumps
// stay intact.
class SignalHandler {
public:
    static constexpr int EXIT_SIGALRM = 14;  // matches veriT VERIT_SIGALRM
    static constexpr int EXIT_SIGXCPU = 24;  // matches veriT VERIT_SIGXCPU
    static constexpr int EXIT_SIGINT  = 130; // 128 + SIGINT
    static constexpr int EXIT_SIGTERM = 143; // 128 + SIGTERM

    static void install() noexcept;
    static void restore() noexcept;
    static void reset_flags() noexcept;

    // Pointers suitable for attaching to TimeoutHandler (async-signal-safe).
    static const volatile std::sig_atomic_t* cancel_flag() noexcept;
    static const volatile std::sig_atomic_t* timeout_flag() noexcept;

    static int received_signal() noexcept;
    static bool cancel_requested() noexcept;
    static bool timeout_requested() noexcept;
    static int canonical_exit_code(int signum) noexcept;
};

// Scoped RAII guard installing SignalHandler on entry and restoring prior handlers on exit.
class SignalGuard {
public:
    SignalGuard() noexcept { SignalHandler::install(); }
    ~SignalGuard() noexcept { SignalHandler::restore(); }
    SignalGuard(const SignalGuard&) = delete;
    SignalGuard& operator=(const SignalGuard&) = delete;
};

} // namespace helix
