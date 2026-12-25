#pragma once

#include "mcsat/plugin.hpp"

#include <unordered_set>

namespace helix::mcsat {

// ITE plugin for non-Boolean (arithmetic) ITE terms `t = ite(c, p_then, p_else)`.
// Emits definition lemmas: (c => t = p_then), (~c => t = p_else), (t = p_then \/ t = p_else).
class ItePlugin final : public Plugin {
public:
    const char* name() const noexcept override { return "ite"; }
    void construct(PluginContext* ctx) override { ctx_ = ctx; }

    void new_term_notify(TermId pos_term, TrailToken& prop) override;

private:
    PluginContext* ctx_ = nullptr;
};

} // namespace helix::mcsat
