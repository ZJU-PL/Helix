#pragma once

#include <cstddef>
#include <memory>
#include <type_traits>
#include <utility>

namespace helix::mcsat {

template <typename Sig>
class FunctionRef;

// Lightweight, zero-allocation non-owning callable reference (C++20).
// Intended strictly for synchronous callback parameters (do not store beyond the call).
template <typename R, typename... Args>
class FunctionRef<R(Args...)> {
public:
    constexpr FunctionRef() noexcept = default;
    constexpr FunctionRef(std::nullptr_t) noexcept {}

    template <typename F,
              typename Raw = std::remove_reference_t<F>,
              std::enable_if_t<!std::is_same_v<std::decay_t<F>, FunctionRef> &&
                                   std::is_invocable_r_v<R, Raw&, Args...>,
                               int> = 0>
    FunctionRef(F&& f) noexcept
        : obj_(const_cast<void*>(static_cast<const void*>(std::addressof(f)))),
          fn_([](void* p, Args... args) -> R {
              if constexpr (std::is_void_v<R>) {
                  (*static_cast<Raw*>(p))(std::forward<Args>(args)...);
              } else {
                  return (*static_cast<Raw*>(p))(std::forward<Args>(args)...);
              }
          }) {}

    constexpr explicit operator bool() const noexcept { return fn_ != nullptr; }

    R operator()(Args... args) const {
        return fn_(obj_, std::forward<Args>(args)...);
    }

private:
    void* obj_ = nullptr;
    R (*fn_)(void*, Args...) = nullptr;
};

} // namespace helix::mcsat
