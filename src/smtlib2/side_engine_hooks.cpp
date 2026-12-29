#include "smtlib2/side_engine_hooks.hpp"

namespace helix {

SideEngineHooks& side_engine_hooks() noexcept {
    static SideEngineHooks hooks;
    return hooks;
}

} // namespace helix
