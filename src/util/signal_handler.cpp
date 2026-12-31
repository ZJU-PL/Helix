#include "util/signal_handler.hpp"

#include <cstring>

#if defined(__unix__) || defined(__APPLE__)
#include <unistd.h>
#define HELIX_HAS_POSIX_SIGNALS 1
#else
#define HELIX_HAS_POSIX_SIGNALS 0
#endif

#if defined(_WIN32)
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>
#define HELIX_HAS_WIN32_SIGNALS 1
#else
#define HELIX_HAS_WIN32_SIGNALS 0
#endif

namespace helix {

namespace {

volatile std::sig_atomic_t g_cancel_flag = 0;
volatile std::sig_atomic_t g_timeout_flag = 0;
volatile std::sig_atomic_t g_signal_received = 0;
volatile std::sig_atomic_t g_signal_count = 0;

#if HELIX_HAS_POSIX_SIGNALS
bool g_installed = false;
struct sigaction g_prev_int{};
struct sigaction g_prev_term{};
struct sigaction g_prev_alrm{};
struct sigaction g_prev_xcpu{};

void write_stderr_literal(const char* msg, size_t len) noexcept {
    ssize_t rc = ::write(STDERR_FILENO, msg, len);
    (void)rc;
}

void helix_signal_trampoline(int signum) noexcept {
    int code = SignalHandler::canonical_exit_code(signum);
    if (g_signal_count > 0) {
        ::_exit(code);
    }
    g_signal_count = 1;
    g_signal_received = signum;
    switch (signum) {
        case SIGALRM: {
            g_timeout_flag = 1;
            static constexpr char kMsg[] = "Time limit exceeded\n";
            write_stderr_literal(kMsg, sizeof(kMsg) - 1);
            break;
        }
        case SIGXCPU: {
            g_timeout_flag = 1;
            static constexpr char kMsg[] = "CPU time limit exceeded\n";
            write_stderr_literal(kMsg, sizeof(kMsg) - 1);
            break;
        }
        case SIGINT:
        case SIGTERM:
        default:
            g_cancel_flag = 1;
            break;
    }
}
#elif HELIX_HAS_WIN32_SIGNALS
bool g_win_installed = false;

BOOL WINAPI helix_console_ctrl_handler(DWORD ctrl_type) noexcept {
    switch (ctrl_type) {
        case CTRL_C_EVENT:
        case CTRL_BREAK_EVENT:
        case CTRL_CLOSE_EVENT:
        case CTRL_LOGOFF_EVENT:
        case CTRL_SHUTDOWN_EVENT: {
            if (g_signal_count > 0) {
                return FALSE;
            }
            g_signal_count = 1;
            g_signal_received = SIGINT;
            g_cancel_flag = 1;
            return TRUE;
        }
        default:
            return FALSE;
    }
}
#endif

} // namespace

int SignalHandler::canonical_exit_code(int signum) noexcept {
#if HELIX_HAS_POSIX_SIGNALS
    switch (signum) {
        case SIGALRM: return EXIT_SIGALRM;
        case SIGXCPU: return EXIT_SIGXCPU;
        case SIGINT:  return EXIT_SIGINT;
        case SIGTERM: return EXIT_SIGTERM;
        default:      return 128 + signum;
    }
#elif HELIX_HAS_WIN32_SIGNALS
    switch (signum) {
        case SIGINT:  return EXIT_SIGINT;
        case SIGTERM: return EXIT_SIGTERM;
        default:      return signum ? (128 + signum) : 0;
    }
#else
    return signum ? (128 + signum) : 0;
#endif
}

void SignalHandler::install() noexcept {
#if HELIX_HAS_POSIX_SIGNALS
    if (g_installed) return;
    reset_flags();
    struct sigaction sa{};
    sa.sa_handler = helix_signal_trampoline;
    sigemptyset(&sa.sa_mask);
    sigaddset(&sa.sa_mask, SIGINT);
    sigaddset(&sa.sa_mask, SIGTERM);
    sigaddset(&sa.sa_mask, SIGALRM);
    sigaddset(&sa.sa_mask, SIGXCPU);
    sa.sa_flags = 0;
    ::sigaction(SIGINT, &sa, &g_prev_int);
    ::sigaction(SIGTERM, &sa, &g_prev_term);
    ::sigaction(SIGALRM, &sa, &g_prev_alrm);
    ::sigaction(SIGXCPU, &sa, &g_prev_xcpu);
    g_installed = true;
#elif HELIX_HAS_WIN32_SIGNALS
    if (g_win_installed) return;
    reset_flags();
    if (SetConsoleCtrlHandler(helix_console_ctrl_handler, TRUE)) {
        g_win_installed = true;
    }
#endif
}

void SignalHandler::restore() noexcept {
#if HELIX_HAS_POSIX_SIGNALS
    if (!g_installed) return;
    ::sigaction(SIGINT, &g_prev_int, nullptr);
    ::sigaction(SIGTERM, &g_prev_term, nullptr);
    ::sigaction(SIGALRM, &g_prev_alrm, nullptr);
    ::sigaction(SIGXCPU, &g_prev_xcpu, nullptr);
    g_installed = false;
#elif HELIX_HAS_WIN32_SIGNALS
    if (!g_win_installed) return;
    SetConsoleCtrlHandler(helix_console_ctrl_handler, FALSE);
    g_win_installed = false;
#endif
}

void SignalHandler::reset_flags() noexcept {
    g_cancel_flag = 0;
    g_timeout_flag = 0;
    g_signal_received = 0;
    g_signal_count = 0;
}

const volatile std::sig_atomic_t* SignalHandler::cancel_flag() noexcept {
    return &g_cancel_flag;
}

const volatile std::sig_atomic_t* SignalHandler::timeout_flag() noexcept {
    return &g_timeout_flag;
}

int SignalHandler::received_signal() noexcept {
    return static_cast<int>(g_signal_received);
}

bool SignalHandler::cancel_requested() noexcept {
    return g_cancel_flag != 0;
}

bool SignalHandler::timeout_requested() noexcept {
    return g_timeout_flag != 0;
}

} // namespace helix
