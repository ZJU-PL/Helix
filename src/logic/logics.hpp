#pragma once

#include <cstdint>
#include <string>
#include <string_view>

namespace helix {

class Logics {
public:
    enum Feature : uint32_t {
        QU = (1u << 0),
        UF = (1u << 1),
        AX = (1u << 2),
        BV = (1u << 3),
        DL = (1u << 4),
        LA = (1u << 5),
        NA = (1u << 6),
        IA = (1u << 7),
        RA = (1u << 8),
        FP = (1u << 9),
        DT = (1u << 10),
        S  = (1u << 11),
        FF = (1u << 12),
    };

    Logics() = default;
    Logics(std::string name, uint32_t features) : name_(std::move(name)), features_(features) {}

    static Logics value_of(std::string_view logic);

    const std::string& name() const noexcept { return name_; }
    uint32_t features() const noexcept { return features_; }

    bool is_quantified() const noexcept { return (features_ & QU) != 0; }
    bool is_uf() const noexcept { return (features_ & UF) != 0; }
    bool is_array() const noexcept { return (features_ & AX) != 0; }
    bool is_bit_vector() const noexcept { return (features_ & BV) != 0; }
    bool is_difference_logic() const noexcept { return (features_ & DL) != 0; }
    bool is_linear_arithmetic() const noexcept { return (features_ & (LA | DL | NA)) != 0; }
    bool is_nonlinear_arithmetic() const noexcept { return (features_ & NA) != 0; }
    bool is_has_integers() const noexcept { return (features_ & IA) != 0; }
    bool is_has_reals() const noexcept { return (features_ & RA) != 0; }
    bool is_floating_point() const noexcept { return (features_ & FP) != 0; }
    bool is_datatype() const noexcept { return (features_ & DT) != 0; }
    bool is_string() const noexcept { return (features_ & S) != 0; }
    bool is_finite_field() const noexcept { return (features_ & FF) != 0; }
    bool is_arithmetic() const noexcept { return (features_ & (IA | RA)) != 0; }
    bool is_ira() const noexcept { return (features_ & (IA | RA)) == (IA | RA); }

    bool is_supported_by_helix() const noexcept;

    bool operator==(const Logics& o) const noexcept { return name_ == o.name_; }
    bool operator!=(const Logics& o) const noexcept { return name_ != o.name_; }

    static Logics core_logic();
    static Logics all_logic();
    static Logics horn_logic();

private:
    std::string name_;
    uint32_t features_ = 0;
};

} // namespace helix
