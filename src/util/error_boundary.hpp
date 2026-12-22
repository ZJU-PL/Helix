#pragma once

#include "logic/exceptions.hpp"

#include <exception>
#include <new>
#include <string>
#include <type_traits>
#include <utility>

namespace helix {

// Canonical status codes for non-throwing C / embedding API boundaries.
enum class BoundaryStatus : int {
    OK = 0,
    INVALID_ARGUMENT = 1,
    SOLVER_ERROR = 2,
    OUT_OF_MEMORY = 3,
    INTERNAL_ERROR = 4,
};

// Executes `fn` inside a uniform exception boundary, translating all C++ exceptions
// into a BoundaryStatus and storing a human-readable diagnostic in `out_error`.
template <typename Fn>
BoundaryStatus run_exception_boundary(std::string& out_error, Fn&& fn) noexcept {
    try {
        out_error.clear();
        std::forward<Fn>(fn)();
        return BoundaryStatus::OK;
    } catch (const SMTLIBException& e) {
        out_error = e.what();
        return BoundaryStatus::SOLVER_ERROR;
    } catch (const std::invalid_argument& e) {
        out_error = e.what();
        return BoundaryStatus::INVALID_ARGUMENT;
    } catch (const std::bad_alloc&) {
        out_error = "out of memory";
        return BoundaryStatus::OUT_OF_MEMORY;
    } catch (const std::exception& e) {
        out_error = e.what();
        return BoundaryStatus::INTERNAL_ERROR;
    } catch (...) {
        out_error = "unknown internal error";
        return BoundaryStatus::INTERNAL_ERROR;
    }
}

} // namespace helix
