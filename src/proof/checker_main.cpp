#include "logic/term.hpp"
#include "option/option_map.hpp"
#include "proof/alethe_proof.hpp"
#include "proof/proof_engine.hpp"
#include "sat/lrat_proof.hpp"
#include "smtlib2/helix_solver.hpp"
#include "smtlib2/smtlib2_parser.hpp"
#include "util/logger.hpp"

#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>

namespace {

// Lightweight structural checker for legacy SMTInterpol proof trees (`@res`, `@lemma`, `@asserted`).
bool check_legacy_proof_tree(helix::Term* root, size_t& out_nodes, size_t& out_res,
                             size_t& out_lemmas, size_t& out_asserted, std::string& out_error) {
    out_nodes = out_res = out_lemmas = out_asserted = 0;
    if (!root) {
        out_error = "null legacy proof root";
        return false;
    }
    std::unordered_set<helix::Term*, helix::TermPtrHash, helix::TermPtrEq> vis;
    std::vector<helix::Term*> st{root};
    while (!st.empty()) {
        helix::Term* n = st.back(); st.pop_back();
        while (n && n->is_annotated()) n = n->as_annot()->subterm();
        if (!n || !vis.insert(n).second) continue;
        ++out_nodes;
        if (!n->is_application()) continue;
        auto* app = n->as_app();
        std::string_view fn = app->function()->name();
        if (fn == "@res") {
            if (app->num_params() != 3) {
                out_error = "@res node must have 3 arguments (pivot, p1, p2)";
                return false;
            }
            ++out_res;
            st.push_back(app->param(1));
            st.push_back(app->param(2));
        } else if (fn == "@lemma") {
            ++out_lemmas;
        } else if (fn == "@asserted") {
            ++out_asserted;
        }
    }
    if (out_nodes == 0) {
        out_error = "empty legacy proof tree";
        return false;
    }
    return true;
}

} // namespace

int main(int argc, char** argv) {
    bool resolute_mode = false;
    bool alethe_mode = false;
    bool legacy_mode = false;
    bool lrat_mode = false;
    bool strict_no_oracle = false;
    const char* input_path = nullptr;
    for (int i = 1; i < argc; ++i) {
        std::string arg(argv[i]);
        if (arg == "--resolute") resolute_mode = true;
        else if (arg == "--alethe") alethe_mode = true;
        else if (arg == "--legacy") legacy_mode = true;
        else if (arg == "--lrat") lrat_mode = true;
        else if (arg == "--no-oracle") strict_no_oracle = true;
        else input_path = argv[i];
    }
    if (!input_path) {
        std::cerr << "USAGE: helix_proofcheck [--resolute] [--alethe] [--legacy] [--lrat] [--no-oracle] <input.smt2>\n";
        return 1;
    }
    helix::DefaultLogger logger;
    helix::OptionMap options(logger, true);
    options.set(":print-success", false);
    options.set(":produce-proofs", true);
    options.set(":proof-check-mode", true);
    if (resolute_mode || alethe_mode) {
        options.set(":proof-level", std::string("FULL"));
    }
    if (alethe_mode) {
        options.set(":proof-format", std::string("alethe"));
    }
    if (lrat_mode) {
        options.set(":proof-format", std::string("lrat"));
    }
    helix::HelixSolver solver(options);
    helix::SMTLIB2Parser parser(solver, options, std::cout);
    int rc = parser.parse_file(input_path);
    if (rc == 0 && lrat_mode) {
        if (!solver.bv_theory() || !solver.bv_theory()->lrat_mode()) {
            std::cerr << "(error \"LRAT proof unavailable for this query (requires QF_BV + CaDiCaL)\")\n";
            return 2;
        }
        std::string err;
        helix::LratStats lstats;
        if (!helix::verify_lrat_indexed(solver.bv_theory()->traced_original_clauses(),
                                        solver.bv_theory()->last_lrat_proof(),
                                        solver.bv_theory()->last_sat_assumptions(),
                                        err, &lstats)) {
            std::cerr << "(error \"LRAT check failed: " << err << "\")\n";
            return 2;
        }
        std::cout << "; lrat-ok orig=" << lstats.original_clauses
                  << " added=" << lstats.added_steps
                  << " del=" << lstats.deletion_steps
                  << " rat=" << lstats.rat_steps
                  << " empty=" << (lstats.concluded_empty ? 1 : 0)
                  << " assump=" << (lstats.concluded_assumptions ? 1 : 0) << "\n";
        return 0;
    }
    if (rc == 0 && (resolute_mode || alethe_mode || legacy_mode)) {
        helix::Term* pf = nullptr;
        try {
            pf = solver.get_proof();
        } catch (const helix::SMTLIBException&) {
            pf = nullptr;
        }
        if (pf && alethe_mode) {
            std::string err;
            helix::AletheStats astats;
            helix::AletheExportContext actx = solver.alethe_export_context();
            std::string alethe_txt = helix::AletheProof::export_from_resolute(
                solver.theory(), pf, &astats, &actx);
            if (!helix::AletheProof::check(alethe_txt, err, &astats, !strict_no_oracle)) {
                std::cerr << "(error \"Alethe check failed: " << err << "\")\n";
                return 2;
            }
            std::cout << "; alethe-ok steps=" << astats.total_steps
                      << " assume=" << astats.assume_steps
                      << " res=" << astats.resolution_steps
                      << " rules=" << astats.verified_rules
                      << " hole=" << astats.hole_steps << "\n";
        } else if (pf && resolute_mode) {
            std::string err;
            helix::ResoluteStats stats;
            const auto actx = solver.alethe_export_context();
            const auto& log = solver.theory().logic();
            std::vector<helix::Term*> allowed = actx.assertions;
            allowed.insert(allowed.end(), actx.assumptions.begin(), actx.assumptions.end());
            const bool check_prov = !(log.is_bit_vector() && log.name() != "ALL");
            const std::vector<helix::Term*>* prov_ptr = check_prov ? &allowed : nullptr;
            if (prov_ptr && log.name() == "ALL") {
                std::unordered_set<helix::Term*, helix::TermPtrHash, helix::TermPtrEq> vis;
                for (helix::Term* t : allowed) {
                    std::vector<helix::Term*> st{t};
                    while (!st.empty()) {
                        helix::Term* x = st.back(); st.pop_back();
                        if (!x || !vis.insert(x).second) continue;
                        if (x->sort()->real_sort()->is_bitvec_sort()) { prov_ptr = nullptr; break; }
                        if (x->is_application()) for (helix::Term* p : x->as_app()->parameters()) st.push_back(p);
                        else if (x->is_quantified()) st.push_back(x->as_quant()->subformula());
                        else if (x->is_let()) { st.push_back(x->as_let()->subterm()); for (helix::Term* v : x->as_let()->values()) st.push_back(v); }
                        else if (x->is_annotated()) st.push_back(x->as_annot()->subterm());
                    }
                    if (!prov_ptr) break;
                }
            }
            if (!helix::ProofEngine::check_resolute_proof(
                    solver.theory(), pf, err, &stats, !strict_no_oracle, &actx.aux_defs, prov_ptr)) {
                std::cerr << "(error \"Resolute check failed: " << err << "\")\n";
                return 2;
            }
            std::cout << "; resolute-ok nodes=" << stats.total_nodes
                      << " assume=" << stats.assume_steps
                      << " res=" << stats.res_steps
                      << " axioms=" << stats.verified_axioms
                      << " oracle=" << stats.oracle_steps << "\n";
        } else if (pf && legacy_mode) {
            std::string err;
            size_t nodes = 0, res = 0, lemmas = 0, asserted = 0;
            if (!check_legacy_proof_tree(pf, nodes, res, lemmas, asserted, err)) {
                std::cerr << "(error \"Legacy proof check failed: " << err << "\")\n";
                return 2;
            }
            std::cout << "; legacy-ok nodes=" << nodes
                      << " res=" << res
                      << " lemmas=" << lemmas
                      << " asserted=" << asserted << "\n";
        }
    }
    return rc;
}
