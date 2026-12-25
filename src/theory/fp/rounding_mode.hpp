#pragma once

#include <cstdint>
#include <ostream>
#include <string_view>

namespace helix::fp {

inline constexpr uint32_t RM_BV_SIZE = 3;

// IEEE-754 / SMT-LIB 2.6 rounding modes.
// Numeric values (0..4) match Bitwuzla's 3-bit BV encoding.
enum class RoundingMode : uint8_t {
    RNA = 0, // roundNearestTiesToAway
    RNE = 1, // roundNearestTiesToEven
    RTN = 2, // roundTowardNegative
    RTP = 3, // roundTowardPositive
    RTZ = 4, // roundTowardZero
    NUM_RM = 5,
};

inline constexpr std::string_view rm_short_name(RoundingMode rm) noexcept {
    switch (rm) {
        case RoundingMode::RNA: return "RNA";
        case RoundingMode::RNE: return "RNE";
        case RoundingMode::RTN: return "RTN";
        case RoundingMode::RTP: return "RTP";
        case RoundingMode::RTZ: return "RTZ";
        default: return "RNE";
    }
}

inline constexpr std::string_view rm_long_name(RoundingMode rm) noexcept {
    switch (rm) {
        case RoundingMode::RNA: return "roundNearestTiesToAway";
        case RoundingMode::RNE: return "roundNearestTiesToEven";
        case RoundingMode::RTN: return "roundTowardNegative";
        case RoundingMode::RTP: return "roundTowardPositive";
        case RoundingMode::RTZ: return "roundTowardZero";
        default: return "roundNearestTiesToEven";
    }
}

inline bool parse_rm_name(std::string_view name, RoundingMode& out) noexcept {
    if (name == "RNE" || name == "roundNearestTiesToEven") {
        out = RoundingMode::RNE;
        return true;
    }
    if (name == "RNA" || name == "roundNearestTiesToAway") {
        out = RoundingMode::RNA;
        return true;
    }
    if (name == "RTP" || name == "roundTowardPositive") {
        out = RoundingMode::RTP;
        return true;
    }
    if (name == "RTN" || name == "roundTowardNegative") {
        out = RoundingMode::RTN;
        return true;
    }
    if (name == "RTZ" || name == "roundTowardZero") {
        out = RoundingMode::RTZ;
        return true;
    }
    return false;
}

inline std::ostream& operator<<(std::ostream& out, RoundingMode rm) {
    return out << rm_short_name(rm);
}

} // namespace helix::fp
