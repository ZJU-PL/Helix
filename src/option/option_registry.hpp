#pragma once

#include <ostream>
#include <span>
#include <string>
#include <string_view>
#include <vector>

namespace helix {

class OptionMap;

enum class OptionKind : uint8_t {
    Bool,
    Int,
    Enum,
    String,
};

struct OptionModuleInfo {
    std::string_view name;
    std::string_view description;
};

struct OptionDescriptor {
    std::string_view module;        // Empty for global options; otherwise e.g. "opt", "chc", "sat"
    std::string_view param_name;    // Normalized name within module (snake_case), e.g. "bv_box_threads"
    std::string_view canonical_key; // Exact SMT-LIB2 key used internally by OptionMap (starts with ':')
    OptionKind kind = OptionKind::Bool;
    std::string_view default_value;
    std::string_view description;
    std::vector<std::string_view> aliases; // Additional accepted names (without leading ':')

    // Returns "param_name" for global options or "module.param_name" for module options.
    std::string qualified_name() const;
};

// Centralized Z3-style module/global parameter catalog and normalizer.
// Parameter lookup is case-insensitive, treats '-' and '_' as equivalent, ignores an optional
// leading ':', and accepts both structured `module.param` names and legacy flat SMT-LIB2 keys.
class OptionRegistry {
public:
    static std::span<const OptionModuleInfo> modules();
    static std::span<const OptionDescriptor> descriptors();

    static const OptionModuleInfo* find_module(std::string_view name);

    // Resolves any accepted global/module/legacy parameter name (with or without leading ':')
    // to its Descriptor, or nullptr if unknown.
    static const OptionDescriptor* find(std::string_view name);

    // Resolves any accepted parameter name to its canonical OptionMap key (e.g. ":sat-solver"),
    // or empty string_view if unknown.
    static std::string_view resolve_key(std::string_view name);

    // Produces a Z3-style diagnostic message explaining why `raw_name` is unknown
    // (listing valid modules or legal parameters in the referenced module).
    static std::string format_unknown_error(std::string_view raw_name);

    // Display helpers backing Z3-style CLI introspection (-p, -pd, -pm, -pmmd, -pp).
    static void display_all(std::ostream& out, const OptionMap& opts, bool include_descr);
    static void display_modules(std::ostream& out);
    static bool display_module(std::ostream& out, std::string_view module_name,
                               const OptionMap& opts, bool markdown = false);
    static bool display_parameter(std::ostream& out, std::string_view name, const OptionMap& opts);

    static std::string_view kind_to_string(OptionKind kind) noexcept;
};

} // namespace helix
