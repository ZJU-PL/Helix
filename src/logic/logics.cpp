#include "logic/logics.hpp"
#include "logic/exceptions.hpp"

namespace helix {

Logics Logics::core_logic() {
    return Logics("CORE", 0);
}

Logics Logics::all_logic() {
    return Logics("ALL", QU | NA | IA | RA | BV | UF | AX | FP | DT | S | FF);
}

Logics Logics::horn_logic() {
    return Logics("HORN", QU | NA | IA | RA | BV | UF | AX | FP | DT | S | FF);
}

Logics Logics::value_of(std::string_view logic) {
    if (logic == "CORE") return core_logic();
    if (logic == "SAT") return Logics("SAT", QU);
    if (logic == "QF_SAT") return Logics("QF_SAT", 0);
    if (logic == "ALL") return all_logic();
    if (logic == "QF_ALL") {
        return Logics("QF_ALL", NA | IA | RA | BV | UF | AX | FP | DT | S | FF);
    }
    if (logic == "HORN") return horn_logic();

    std::string_view s = logic;
    uint32_t f = 0;
    if (s.starts_with("QF_")) {
        s.remove_prefix(3);
    } else {
        f |= QU;
    }

    if (s == "AX") {
        f |= AX;
        return Logics(std::string(logic), f);
    }
    if (s == "FF" || s == "FFA") {
        f |= FF;
        return Logics(std::string(logic), f);
    }

    if (s.starts_with("A")) {
        f |= AX;
        s.remove_prefix(1);
    }
    if (s.starts_with("UF")) {
        f |= UF;
        s.remove_prefix(2);
    }
    if (s.starts_with("BV")) {
        f |= BV;
        s.remove_prefix(2);
    }
    if (s.starts_with("FP")) {
        f |= FP;
        s.remove_prefix(2);
    }
    if (s.starts_with("DT")) {
        f |= DT;
        s.remove_prefix(2);
    }
    if (s.starts_with("S")) {
        f |= S;
        s.remove_prefix(1);
    }
    if (s.starts_with("FF")) {
        f |= FF;
        s.remove_prefix(2);
    }

    if (!s.empty()) {
        if (s == "LIA")      f |= LA | IA;
        else if (s == "LRA") f |= LA | RA;
        else if (s == "LIRA") f |= LA | IA | RA;
        else if (s == "NIA") f |= NA | IA;
        else if (s == "NRA") f |= NA | RA;
        else if (s == "NIRA") f |= NA | IA | RA;
        else if (s == "IDL") f |= DL | IA;
        else if (s == "RDL") f |= DL | RA;
        else throw SMTLIBException("Unsupported logic: " + std::string(logic));
    }

    if (f == 0 && logic != "QF_") {
        throw SMTLIBException("Unsupported logic: " + std::string(logic));
    }
    return Logics(std::string(logic), f);
}

bool Logics::is_supported_by_helix() const noexcept {
    // Helix supports QF_ and quantified combinations of UF, AX, DT, BV, FP, S, FF, LA/DL/IA/RA (and NIA/NRA/HORN/ALL).
    return true;
}

} // namespace helix
