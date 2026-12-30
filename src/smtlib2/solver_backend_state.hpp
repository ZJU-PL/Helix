#pragma once

#include "logic/script.hpp"

#include <cstdint>
#include <string>
#include <utility>
#include <vector>

namespace helix {

class FunctionSymbol;

enum class ActiveModelBackend : uint8_t {
    None = 0,
    Core,
    FastBv,
    DiffLogic,
    Ef,
    Qsat,
    Mcsat,
    NiaBv,
    BvQuant,
    Opt,
    Chc,
    Fmb,
    SygusInf,
    FoSatNoModel,
};

enum class ActiveUnsatCoreBackend : uint8_t {
    None = 0,
    Core,
    FastBv,
    BvQuant,
    Opt,
    Induct,
    Fo,
};

enum class ActiveUnsatAssumpBackend : uint8_t {
    None = 0,
    Core,
    DiffLogic,
    Mcsat,
    FastBv,
    BvQuant,
    Opt,
};

enum class ActiveProofBackend : uint8_t {
    None = 0,
    Core,
    FastBvLrat,
    FoTstp,
    InductTstp,
    Chc,
};

struct SygusInfModelEntry {
    FunctionSymbol* fn = nullptr;
    SynthFunSolution solution;
};

struct SolverBackendState {
    ActiveModelBackend model = ActiveModelBackend::None;
    ActiveUnsatCoreBackend unsat_core = ActiveUnsatCoreBackend::None;
    ActiveUnsatAssumpBackend unsat_assump = ActiveUnsatAssumpBackend::None;
    ActiveProofBackend proof = ActiveProofBackend::None;

    bool last_was_chc_query = false;
    std::vector<std::string> side_engine_unsat_core_names;
    std::vector<SygusInfModelEntry> sygus_inf_model;

    void clear_model() noexcept {
        model = ActiveModelBackend::None;
        sygus_inf_model.clear();
    }

    void clear_sygus_inf_model() noexcept {
        if (model == ActiveModelBackend::SygusInf) {
            model = ActiveModelBackend::None;
        }
        sygus_inf_model.clear();
    }

    void clear_unsat_core() noexcept {
        unsat_core = ActiveUnsatCoreBackend::None;
        side_engine_unsat_core_names.clear();
    }

    void clear_unsat_assump() noexcept {
        unsat_assump = ActiveUnsatAssumpBackend::None;
    }

    void clear_proof() noexcept {
        proof = ActiveProofBackend::None;
    }

    void clear_all_active() noexcept {
        clear_model();
        clear_unsat_core();
        clear_unsat_assump();
        clear_proof();
        last_was_chc_query = false;
    }

    void set_model(ActiveModelBackend b) noexcept {
        if (b != ActiveModelBackend::SygusInf) {
            sygus_inf_model.clear();
        }
        model = b;
    }

    void set_sygus_inf_model(std::vector<SygusInfModelEntry> entries) noexcept {
        sygus_inf_model = std::move(entries);
        model = ActiveModelBackend::SygusInf;
    }

    void set_unsat_core(ActiveUnsatCoreBackend b) noexcept {
        if (b != ActiveUnsatCoreBackend::Induct && b != ActiveUnsatCoreBackend::Fo) {
            side_engine_unsat_core_names.clear();
        }
        unsat_core = b;
    }

    void set_side_engine_unsat_core(ActiveUnsatCoreBackend b,
                                    std::vector<std::string> names) noexcept {
        side_engine_unsat_core_names = std::move(names);
        unsat_core = b;
    }

    void set_unsat_assump(ActiveUnsatAssumpBackend b) noexcept {
        unsat_assump = b;
    }

    void set_proof(ActiveProofBackend b) noexcept {
        proof = b;
    }

    [[nodiscard]] bool is_model(ActiveModelBackend b) const noexcept {
        return model == b;
    }

    [[nodiscard]] bool is_unsat_core(ActiveUnsatCoreBackend b) const noexcept {
        return unsat_core == b;
    }

    [[nodiscard]] bool is_unsat_assump(ActiveUnsatAssumpBackend b) const noexcept {
        return unsat_assump == b;
    }

    [[nodiscard]] bool is_proof(ActiveProofBackend b) const noexcept {
        return proof == b;
    }

    [[nodiscard]] bool has_side_model() const noexcept {
        return model != ActiveModelBackend::None &&
               model != ActiveModelBackend::Core &&
               model != ActiveModelBackend::FoSatNoModel;
    }

    [[nodiscard]] bool is_bv_model() const noexcept {
        return model == ActiveModelBackend::FastBv ||
               model == ActiveModelBackend::BvQuant;
    }

    [[nodiscard]] bool has_side_engine_unsat_core() const noexcept {
        return unsat_core == ActiveUnsatCoreBackend::Induct ||
               unsat_core == ActiveUnsatCoreBackend::Fo;
    }
};

} // namespace helix
