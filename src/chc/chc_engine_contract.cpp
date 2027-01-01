#include "chc/chc_engine_contract.hpp"

#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <array>
#include <unordered_set>
#include <vector>

namespace helix::chc {

namespace {

constexpr std::array<ChcEngineContract, static_cast<size_t>(ChcEngineId::Count)> kContracts = {{
    // Spacer (PDR/IC3 + MBP + Farkas/IUC + Global Guidance)
    ChcEngineContract{
        .id = ChcEngineId::Spacer,
        .name = "spacer",
        .supports_lia = true,
        .supports_lra = true,
        .supports_bv_native = true,
        .supports_bv_via_int = true,
        .supports_arrays = true,
        .supports_datatypes = true,
        .supports_bg_funs = true,
        .supports_uninterp_sort = true,
        .supports_nonlinear_clauses = true,
        .supports_acyclic_helper_ts = true,
        .supports_quantified_constraints = false,
        .preproc_mode = ChcPreprocMode::Full,
        .bypasses_bv_to_int = false,
        .produces_hints = ChcHintCaps::FrameLemmas,
        .consumes_hints = ChcHintCaps::VerifiedInductive,
        .supports_resumable_session = true,
        .outputs_quantified_invariants = false,
        .requires_external_verification = true,
    },
    // CEGAR (Predicate Abstraction + Tree/Template Interpolation)
    ChcEngineContract{
        .id = ChcEngineId::Cegar,
        .name = "cegar",
        .supports_lia = true,
        .supports_lra = true,
        .supports_bv_native = true,
        .supports_bv_via_int = true,
        .supports_arrays = true,
        .supports_datatypes = true,
        .supports_bg_funs = true,
        .supports_uninterp_sort = true,
        .supports_nonlinear_clauses = true,
        .supports_acyclic_helper_ts = true,
        .supports_quantified_constraints = false,
        .preproc_mode = ChcPreprocMode::Full,
        .bypasses_bv_to_int = false,
        .produces_hints = ChcHintCaps::QfPreds,
        .consumes_hints = ChcHintCaps::QfPreds,
        .supports_resumable_session = false,
        .outputs_quantified_invariants = false,
        .requires_external_verification = true,
    },
    // k-Induction (PD-KIND + LinearTS over LIA/LRA/BV/Bool)
    ChcEngineContract{
        .id = ChcEngineId::Kind,
        .name = "kind",
        .supports_lia = true,
        .supports_lra = true,
        .supports_bv_native = true,
        .supports_bv_via_int = false,
        .supports_arrays = false,
        .supports_datatypes = false,
        .supports_bg_funs = true,
        .supports_uninterp_sort = false,
        .supports_nonlinear_clauses = false,
        .supports_acyclic_helper_ts = true,
        .supports_quantified_constraints = false,
        .preproc_mode = ChcPreprocMode::Full,
        .bypasses_bv_to_int = true,
        .produces_hints = ChcHintCaps::None,
        .consumes_hints = ChcHintCaps::None,
        .supports_resumable_session = true,
        .outputs_quantified_invariants = false,
        .requires_external_verification = true,
    },
    // Split-TPA (Binary Transition Power Abstraction over LIA/LRA/Bool)
    ChcEngineContract{
        .id = ChcEngineId::Tpa,
        .name = "tpa",
        .supports_lia = true,
        .supports_lra = true,
        .supports_bv_native = false,
        .supports_bv_via_int = false,
        .supports_arrays = false,
        .supports_datatypes = false,
        .supports_bg_funs = true,
        .supports_uninterp_sort = false,
        .supports_nonlinear_clauses = false,
        .supports_acyclic_helper_ts = true,
        .supports_quantified_constraints = false,
        .preproc_mode = ChcPreprocMode::Full,
        .bypasses_bv_to_int = true,
        .produces_hints = ChcHintCaps::None,
        .consumes_hints = ChcHintCaps::None,
        .supports_resumable_session = true,
        .outputs_quantified_invariants = false,
        .requires_external_verification = true,
    },
    // Bit-IC3 (Native Bit-Level AIG/CaDiCaL IC3/PDR over pure BV/Bool)
    ChcEngineContract{
        .id = ChcEngineId::BitIc3,
        .name = "bit-ic3",
        .supports_lia = false,
        .supports_lra = false,
        .supports_bv_native = true,
        .supports_bv_via_int = false,
        .supports_arrays = false,
        .supports_datatypes = false,
        .supports_bg_funs = false,
        .supports_uninterp_sort = false,
        .supports_nonlinear_clauses = true,
        .supports_acyclic_helper_ts = true,
        .supports_quantified_constraints = false,
        .preproc_mode = ChcPreprocMode::Full,
        .bypasses_bv_to_int = true,
        .produces_hints = ChcHintCaps::None,
        .consumes_hints = ChcHintCaps::None,
        .supports_resumable_session = false,
        .outputs_quantified_invariants = false,
        .requires_external_verification = true,
    },
    // Quic3 (Quantified Array PDR/IC3 — supports quantified array invariants & forall clause constraints)
    ChcEngineContract{
        .id = ChcEngineId::Quic3,
        .name = "quic3",
        .supports_lia = true,
        .supports_lra = true,
        .supports_bv_native = true,
        .supports_bv_via_int = false,
        .supports_arrays = true,
        .supports_datatypes = true,
        .supports_bg_funs = true,
        .supports_uninterp_sort = true,
        .supports_nonlinear_clauses = true,
        .supports_acyclic_helper_ts = true,
        .supports_quantified_constraints = true,
        .preproc_mode = ChcPreprocMode::ArrayPreserving,
        .bypasses_bv_to_int = true,
        .produces_hints = ChcHintCaps::None,
        .consumes_hints = ChcHintCaps::None,
        .supports_resumable_session = false,
        .outputs_quantified_invariants = true,
        .requires_external_verification = true,
    },
    // ICE-DT (HoIce-style Implication CounterExample Decision-Tree Learning)
    ChcEngineContract{
        .id = ChcEngineId::Ice,
        .name = "ice",
        .supports_lia = true,
        .supports_lra = true,
        .supports_strings = true,
        .supports_bv_native = false,
        .supports_bv_via_int = true,
        .supports_arrays = false,
        .supports_datatypes = true,
        .supports_bg_funs = false, // except `_size` handled via has_non_size_bg_funs
        .supports_uninterp_sort = false,
        .supports_nonlinear_clauses = true,
        .supports_acyclic_helper_ts = true,
        .supports_quantified_constraints = false,
        .preproc_mode = ChcPreprocMode::Full,
        .bypasses_bv_to_int = false,
        .produces_hints = ChcHintCaps::QfPreds,
        .consumes_hints = ChcHintCaps::QfPreds,
        .supports_resumable_session = true,
        .outputs_quantified_invariants = false,
        .requires_external_verification = true,
    },
    // SymEx (Forward Symbolic Execution / BMC — full SMT worker handles quantified clause constraints)
    ChcEngineContract{
        .id = ChcEngineId::Symex,
        .name = "symex",
        .supports_lia = true,
        .supports_lra = true,
        .supports_strings = true,
        .supports_bv_native = true,
        .supports_bv_via_int = false,
        .supports_arrays = true,
        .supports_datatypes = true,
        .supports_bg_funs = true,
        .supports_uninterp_sort = true,
        .supports_nonlinear_clauses = true,
        .supports_acyclic_helper_ts = true,
        .supports_quantified_constraints = true,
        .preproc_mode = ChcPreprocMode::Full,
        .bypasses_bv_to_int = true,
        .produces_hints = ChcHintCaps::None,
        .consumes_hints = ChcHintCaps::None,
        .supports_resumable_session = false,
        .outputs_quantified_invariants = false,
        .requires_external_verification = true,
    },
    // SymAbs (Symbolic Abstraction-based Abstract Interpretation via OMT/Symba + WTO)
    ChcEngineContract{
        .id = ChcEngineId::SymAbs,
        .name = "symabs",
        .supports_lia = true,
        .supports_lra = true,
        .supports_bv_native = false,
        .supports_bv_via_int = true,
        .supports_arrays = true,
        .supports_datatypes = true,
        .supports_bg_funs = true,
        .supports_uninterp_sort = true,
        .supports_nonlinear_clauses = true,
        .supports_acyclic_helper_ts = true,
        .supports_quantified_constraints = false,
        .preproc_mode = ChcPreprocMode::Full,
        .bypasses_bv_to_int = false,
        .produces_hints = ChcHintCaps::VerifiedInductive | ChcHintCaps::QfPreds,
        .consumes_hints = ChcHintCaps::None,
        .supports_resumable_session = true,
        .outputs_quantified_invariants = false,
        .requires_external_verification = true,
    },
}};

bool constraint_is_top_forall_only(Term* constraint) {
    if (!constraint || !term_contains_quantifier(constraint)) return true;
    std::vector<Term*> conjs;
    flatten_conjunction(constraint, conjs);
    for (Term* cj : conjs) {
        Term* s = strip_annotations(cj);
        if (!term_contains_quantifier(s)) continue;
        if (!s->is_quantified() || !s->as_quant()->is_forall()) return false;
        if (term_contains_quantifier(s->as_quant()->subformula())) return false;
    }
    return true;
}

} // namespace

std::optional<ChcEngineId> parse_engine_id(std::string_view name) noexcept {
    if (name == "spacer") return ChcEngineId::Spacer;
    if (name == "cegar") return ChcEngineId::Cegar;
    if (name == "kind") return ChcEngineId::Kind;
    if (name == "tpa") return ChcEngineId::Tpa;
    if (name == "bit-ic3" || name == "bit_ic3") return ChcEngineId::BitIc3;
    if (name == "quic3") return ChcEngineId::Quic3;
    if (name == "ice") return ChcEngineId::Ice;
    if (name == "symex") return ChcEngineId::Symex;
    if (name == "symabs") return ChcEngineId::SymAbs;
    return std::nullopt;
}

std::string_view engine_id_name(ChcEngineId id) noexcept {
    return engine_contract(id).name;
}

const ChcEngineContract& engine_contract(ChcEngineId id) noexcept {
    const size_t idx = static_cast<size_t>(id);
    return kContracts[idx < kContracts.size() ? idx : 0u];
}

std::span<const ChcEngineContract> all_engine_contracts() noexcept {
    return kContracts;
}

ChcProblemFeatures analyze_problem_features(const ChcProblem& prob) {
    ChcProblemFeatures pf;
    pf.is_linear = prob.is_linear();
    pf.has_bv = prob.has_bv();
    pf.has_arrays = prob.has_arrays();
    pf.has_datatypes = prob.has_datatypes();
    pf.has_reals = prob.has_reals();
    pf.has_ints = prob.has_ints();
    pf.has_strings = prob.has_strings();
    pf.has_bg_funs = !prob.bg_funs.empty();
    for (FunctionSymbol* bf : prob.bg_funs) {
        if (bf && !bf->is_defined() && bf->name() != "_size") {
            pf.has_non_size_bg_funs = true;
            break;
        }
    }
    pf.num_rels = static_cast<uint32_t>(prob.rels.size());
    pf.num_clauses = static_cast<uint32_t>(prob.clauses.size());

    for (const RelSym& r : prob.rels) {
        uint32_t ar = r.arity();
        pf.max_arity = std::max(pf.max_arity, ar);
        pf.total_arity += ar;
        for (Sort* s : r.arg_sorts) {
            Sort* rs = s ? s->real_sort() : nullptr;
            if (!rs) continue;
            if (!rs->is_bool_sort() && !rs->is_int_sort() && !rs->is_real_sort() &&
                !rs->is_string_sort() && !rs->is_reglan_sort() &&
                !rs->is_bitvec_sort() && !rs->is_array_sort() && !rs->symbol()->is_datatype()) {
                pf.has_uninterp_sort = true;
            }
        }
    }

    // Scan clause terms once for div/mod, nonlinear arithmetic/BV, let, and quantifiers
    std::unordered_set<const Term*> visited;
    auto is_const_num = [](const Term* t) -> bool {
        if (!t) return false;
        if (t->is_constant()) return true;
        if (t->is_application() && t->as_app()->function()->name() == smtlib::MINUS &&
            t->as_app()->num_params() == 1 && t->as_app()->param(0)->is_constant()) {
            return true;
        }
        return false;
    };
    auto scan_term = [&](const Term* root) {
        if (!root) return;
        std::vector<const Term*> stk{root};
        while (!stk.empty()) {
            const Term* cur = stk.back();
            stk.pop_back();
            if (!cur || !visited.insert(cur).second) continue;
            if (pf.total_dag_nodes < 8192) ++pf.total_dag_nodes;
            if (cur->is_let()) {
                pf.has_nonlinear_bv_or_let = true;
                for (Term* v : cur->as_let()->values()) stk.push_back(v);
                stk.push_back(cur->as_let()->subterm());
            } else if (cur->is_quantified()) {
                stk.push_back(cur->as_quant()->subformula());
            } else if (cur->is_application()) {
                auto* app = cur->as_app();
                std::string_view fn = app->function()->name();
                auto ps = app->parameters();
                if (fn == smtlib::DIV || fn == smtlib::MOD || fn == "rem" ||
                    fn == smtlib::ABS || fn == smtlib::TO_INT) {
                    pf.has_div_mod = true;
                    if (ps.size() == 2 && !is_const_num(ps[1])) {
                        pf.has_nonlinear_arith = true;
                    }
                } else if (fn == smtlib::MUL) {
                    uint32_t non_const = 0;
                    for (Term* p : ps) {
                        if (!is_const_num(p)) ++non_const;
                    }
                    if (non_const >= 2) pf.has_nonlinear_arith = true;
                } else if (fn == smtlib::DIVIDE && ps.size() == 2 && !is_const_num(ps[1])) {
                    pf.has_nonlinear_arith = true;
                } else if (fn == smtlib::BVMUL) {
                    uint32_t non_const = 0;
                    for (Term* p : ps) {
                        if (!is_const_num(p)) ++non_const;
                    }
                    if (non_const >= 2) {
                        pf.has_nonlinear_bv_op = true;
                        pf.has_nonlinear_bv_or_let = true;
                    }
                } else if (fn == smtlib::BVUDIV || fn == smtlib::BVUREM ||
                           fn == smtlib::BVSDIV || fn == smtlib::BVSREM || fn == smtlib::BVSMOD) {
                    if (ps.size() != 2 || !is_const_num(ps[1])) {
                        pf.has_nonlinear_bv_op = true;
                        pf.has_nonlinear_bv_or_let = true;
                    }
                }
                for (Term* p : ps) stk.push_back(p);
            } else if (cur->is_annotated()) {
                stk.push_back(cur->as_annot()->subterm());
            }
        }
    };

    for (const HornClause& c : prob.clauses) {
        if (c.constraint && term_contains_quantifier(c.constraint)) {
            if (!c.head.has_value() && c.body.empty()) {
                pf.has_quantified_bg_axioms = true;
            } else {
                pf.has_rel_clause_quantifiers = true;
                if (!constraint_is_top_forall_only(c.constraint)) {
                    pf.rel_quantifiers_top_forall_only = false;
                }
            }
        }
        scan_term(c.constraint);
        if (c.head.has_value()) {
            for (Term* a : c.head->args) scan_term(a);
        }
        for (const RelApp& b : c.body) {
            for (Term* a : b.args) scan_term(a);
        }
    }

    const bool pure_theory_clean =
        !pf.has_bv && !pf.has_arrays && !pf.has_datatypes && !pf.has_strings &&
        !pf.has_bg_funs && !pf.has_uninterp_sort && !pf.has_any_quantifiers();
    pf.pure_bool = pure_theory_clean && !pf.has_ints && !pf.has_reals;
    pf.pure_lia_lin = pure_theory_clean && pf.is_linear && pf.has_ints &&
                      !pf.has_reals && !pf.has_nonlinear_arith;
    pf.pure_lra_lin = pure_theory_clean && pf.is_linear && pf.has_reals &&
                      !pf.has_nonlinear_arith;

    // Tarjan SCC check: detect nonlinear CHCs whose nonlinearity is confined to acyclic
    // non-recursive helper predicates (LinearTS eligible for Kind / TPA).
    if (!pf.is_linear && !pf.has_arrays && !pf.has_datatypes && !pf.has_any_quantifiers() &&
        pf.num_rels > 0 && pf.num_rels <= 512) {
        const uint32_t R = pf.num_rels;
        std::vector<std::vector<uint32_t>> adj(R);
        std::vector<bool> self_loop(R, false);
        for (const HornClause& c : prob.clauses) {
            if (!c.head.has_value()) continue;
            uint32_t h = c.head->rel_id;
            for (const RelApp& b : c.body) {
                if (b.rel_id == h) self_loop[h] = true;
                else adj[b.rel_id].push_back(h);
            }
        }
        std::vector<int> idx(R, -1), low(R, 0), scc_id(R, -1);
        std::vector<bool> on_stk(R, false);
        std::vector<uint32_t> stk;
        std::vector<uint32_t> scc_size;
        int cur_idx = 0;
        auto dfs = [&](auto&& self, uint32_t u) -> void {
            idx[u] = low[u] = cur_idx++;
            stk.push_back(u);
            on_stk[u] = true;
            for (uint32_t v : adj[u]) {
                if (idx[v] < 0) {
                    self(self, v);
                    low[u] = std::min(low[u], low[v]);
                } else if (on_stk[v]) {
                    low[u] = std::min(low[u], idx[v]);
                }
            }
            if (low[u] == idx[u]) {
                int sid = static_cast<int>(scc_size.size());
                uint32_t sz = 0;
                while (true) {
                    uint32_t w = stk.back();
                    stk.pop_back();
                    on_stk[w] = false;
                    scc_id[w] = sid;
                    ++sz;
                    if (w == u) break;
                }
                scc_size.push_back(sz);
            }
        };
        for (uint32_t r = 0; r < R; ++r) {
            if (idx[r] < 0) dfs(dfs, r);
        }
        std::vector<bool> is_cyclic(R, false);
        bool any_cyclic = false;
        for (uint32_t r = 0; r < R; ++r) {
            if (self_loop[r] || (scc_id[r] >= 0 && scc_size[static_cast<size_t>(scc_id[r])] > 1)) {
                is_cyclic[r] = true;
                any_cyclic = true;
            }
        }
        bool ok_lin_helpers = any_cyclic;
        if (ok_lin_helpers) {
            for (const HornClause& c : prob.clauses) {
                uint32_t cyc_body = 0;
                for (const RelApp& b : c.body) {
                    if (is_cyclic[b.rel_id]) ++cyc_body;
                }
                if (cyc_body > 1) {
                    ok_lin_helpers = false;
                    break;
                }
            }
        }
        pf.has_acyclic_helpers_only = ok_lin_helpers;
        if (ok_lin_helpers && pure_theory_clean && !pf.has_nonlinear_arith) {
            pf.linear_modulo_helpers = true;
        }
    }

    pf.large_lia_lin = pf.pure_lia_lin && !pf.has_div_mod &&
                       (pf.max_arity >= 5 || pf.num_clauses >= 10 || pf.num_rels >= 4);
    pf.spacer_first = pf.pure_bool || (pf.pure_lia_lin && !pf.has_div_mod);
    return pf;
}

ChcApplicability check_engine_contract(ChcEngineId id,
                                       const ChcProblemFeatures& pf,
                                       bool bv_encoding_native) {
    const ChcEngineContract& c = engine_contract(id);
    if (pf.has_quantified_bg_axioms) {
        return {false, "quantified-bg-axiom"};
    }
    if (pf.has_rel_clause_quantifiers && !c.supports_quantified_constraints) {
        return {false, "quantified-constraint-not-supported"};
    }
    if (pf.has_arrays && !c.supports_arrays) {
        return {false, "arrays-not-supported"};
    }
    if (pf.has_datatypes && !c.supports_datatypes) {
        return {false, "datatypes-not-supported"};
    }
    if (pf.has_strings && !c.supports_strings) {
        return {false, "strings-not-supported"};
    }
    if (pf.has_strings && (pf.has_bv || pf.has_arrays || pf.has_datatypes)) {
        return {false, "strings-mixed-theory-not-supported"};
    }
    if (pf.has_ints && !c.supports_lia) {
        return {false, "lia-not-supported"};
    }
    if (pf.has_reals && !c.supports_lra) {
        return {false, "lra-not-supported"};
    }
    if (pf.has_bv) {
        if (bv_encoding_native ? !c.supports_bv_native
                               : !(c.supports_bv_native || c.supports_bv_via_int)) {
            return {false, "bv-not-supported"};
        }
    }
    if (!c.supports_bg_funs) {
        const bool bad_bg = (id == ChcEngineId::Ice) ? pf.has_non_size_bg_funs : pf.has_bg_funs;
        if (bad_bg) {
            return {false, "uninterpreted-bg-fun-not-supported"};
        }
    }
    if (pf.has_uninterp_sort && !c.supports_uninterp_sort) {
        return {false, "uninterpreted-sort-not-supported"};
    }
    if (!pf.is_linear && !c.supports_nonlinear_clauses) {
        if (!(c.supports_acyclic_helper_ts && pf.has_acyclic_helpers_only)) {
            return {false, "nonlinear-clauses-not-supported"};
        }
    }
    return {true, {}};
}

bool can_share_hints(ChcEngineId producer,
                     ChcEngineId consumer,
                     const ChcProblemFeatures& pf) noexcept {
    if (pf.has_any_quantifiers() || pf.has_strings) return false;
    const ChcEngineContract& p = engine_contract(producer);
    const ChcEngineContract& c = engine_contract(consumer);
    if (p.produces_hints == ChcHintCaps::None || c.consumes_hints == ChcHintCaps::None) {
        return false;
    }
    // Proven globally 1-inductive QF invariants -> Spacer (e.g. SymAbs -> Spacer)
    if (has_hint_cap(p.produces_hints, ChcHintCaps::VerifiedInductive) &&
        has_hint_cap(c.consumes_hints, ChcHintCaps::VerifiedInductive)) {
        return true;
    }
    // CEGAR -> Spacer: strictly compact QF arithmetic/Bool predicates promoted only if
    // globally 1-inductive (INF_LEVEL) inside Spacer.
    if (producer == ChcEngineId::Cegar && consumer == ChcEngineId::Spacer) {
        return has_hint_cap(p.produces_hints, ChcHintCaps::QfPreds) &&
               has_hint_cap(c.consumes_hints, ChcHintCaps::VerifiedInductive) &&
               !pf.has_datatypes && !pf.has_arrays && !pf.has_bv;
    }
    // Spacer -> CEGAR / ICE: QF frame lemmas harvested as candidate predicates/qualifiers
    if (has_hint_cap(p.produces_hints, ChcHintCaps::FrameLemmas) &&
        has_hint_cap(c.consumes_hints, ChcHintCaps::QfPreds)) {
        return true;
    }
    // QF predicate / qualifier exchange (e.g. CEGAR <-> ICE)
    if (has_hint_cap(p.produces_hints, ChcHintCaps::QfPreds) &&
        has_hint_cap(c.consumes_hints, ChcHintCaps::QfPreds)) {
        return true;
    }
    return false;
}

bool can_run_preprocessor(const ChcProblemFeatures& pf) noexcept {
    return !pf.has_any_quantifiers() && !pf.has_strings;
}

} // namespace helix::chc
