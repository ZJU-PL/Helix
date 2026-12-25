#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "theory/bv/bv_inverter.hpp"
#include "theory/bv/bv_rewriter.hpp"
#include "theory/bv/bv_theory.hpp"
#include "util/logger.hpp"
#include "util/timeout.hpp"

#include <memory>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::bv {

// Bitwuzla-inspired quantified BV/UFBV/ABV/AUFBV solver using:
//   - Quantifier preprocessing: BvRewriter on bodies, negation pushdown, connected-component
//     miniscoping (and/or/ite), generalized DER + bijective inverse elimination (Bitwuzla quant.cpp),
//     functional Skolemization for positive nested existentials, and alpha-normalization
//   - Proxy abstraction for maximal forall/exists formulas
//   - Lazy Skolemization for top-level negated foralls (exists)
//   - Small-BV finite-domain complete expansion (product <= 16)
//   - Persistent parent BvTheory + child BvTheory MBQI over exact UF ite-tables,
//     concrete Array models, and distinct U domain tokens (plus bounded recursive nested MBQI)
//   - Symbolic ground-term matching preferring non-constant user terms
//   - Full Bitwuzla BvInverter (Tables 3-7 + underdet + quant_ic_bounds + acyclic inv_deps)
//   - Native :produce-unsat-cores & :produce-unsat-assumptions support
class BvQuantSolver {
public:
    BvQuantSolver(Theory& th, LogProxy& logger, TerminationRequest* term_req = nullptr);
    ~BvQuantSolver();

    static bool can_handle(const Theory& th,
                           std::span<Term* const> assertions,
                           std::span<Term* const> assumptions);

    BvResult solve(std::span<Term* const> assertions,
                   std::span<const size_t> assertion_marks,
                   std::span<const std::string> assertion_names,
                   std::span<Term* const> assumptions,
                   std::string_view backend,
                   bool track_cores,
                   bool track_assumptions);

    BvResult solve(std::span<Term* const> assertions,
                   std::span<Term* const> assumptions,
                   std::string_view backend);

    void reset();

    const std::vector<std::string>& unsat_core_names() const noexcept { return unsat_core_names_; }
    const std::vector<Term*>& unsat_assumptions() const noexcept { return unsat_assumptions_; }

    Term* evaluate(Term* term);
    bool check_assertions(std::span<Term* const> assertions, std::string& out_error);
    std::string format_model(std::span<Term* const> assertions);
    BvTheory* parent_bv() const noexcept { return parent_.get(); }

    // Exposed for unit testing quantifier preprocessing (DER, miniscoping, functional Skolemization).
    Term* preprocess_for_test(Term* root);

private:
    struct QuantInfo {
        Term* proxy = nullptr;
        std::vector<TermVariable*> vars;
        Term* body = nullptr; // preprocessed body of (forall vars body)
        bool skolemized = false;
        bool fully_expanded = false;
        bool has_nested_quant = false;
        bool has_opaque_bound_var = false;
    };

    Term* push_negations(Term* root);
    Term* eliminate_der_and_inverses(const std::vector<TermVariable*>& vars,
                                     Term* body,
                                     std::vector<TermVariable*>& out_vars);
    Term* miniscope_forall(const std::vector<TermVariable*>& vars, Term* body);
    Term* preprocess_quant(Term* root, bool allow_func_skolem);
    Term* alpha_canon_forall(const std::vector<TermVariable*>& vars, Term* body);
    Term* normalize_and_abstract(Term* t, bool allow_func_skolem = true);
    void collect_ground_terms(Term* root, bool skip_quant_subtrees);
    void ensure_boundary_terms(uint32_t width);
    struct ModelUfEntry {
        std::vector<std::pair<std::vector<Term*>, Term*>> uniq;
        Term* mode_val = nullptr;
        int proj_idx = -1;
        bool proj_has_delta = false;
        BigInt proj_delta{0};
    };
    using ModelUfCache = std::unordered_map<FunctionSymbol*, ModelUfEntry>;

    ModelUfCache build_model_uf_cache(BvTheory& parent_bv);
    Term* replace_model_terms(Term* root, BvTheory& parent_bv,
                              const ModelUfCache& uf_cache,
                              std::unordered_set<Term*, TermPtrHash, TermPtrEq>& u_tokens,
                              bool& ok);
    bool try_finite_expand(size_t qi_idx);
    Term* project_ic_bounds(Term* pred, TermVariable* var, BvInverter& inv,
                            const std::unordered_map<TermVariable*, Term*>& var_vals);
    bool emit_skolem_const_lemmas(size_t qi_idx,
                                  const QuantInfo& qi,
                                  const std::unordered_map<TermVariable*, Term*>& sym_vals);
    bool emit_joint_pattern_lemmas(size_t qi_idx,
                                   const QuantInfo& qi,
                                   const std::unordered_map<TermVariable*, Term*>& sym_vals,
                                   struct GroundPatternIndex& pat_idx);
    bool emit_inverter_lemmas(size_t qi_idx, Term* body,
                              const std::vector<TermVariable*>& vars,
                              const std::unordered_map<TermVariable*, Term*>& ce_vals,
                              const std::unordered_map<TermVariable*, Term*>& sym_vals);
    bool emit_inst_lemma(size_t qi_idx,
                         const std::unordered_map<TermVariable*, Term*>& sm,
                         const std::vector<Term*>& extra_conds = {});
    Term* get_or_create_fp_ieee_bv(Term* fp_term);
    void drain_fp_bv_axioms();

    Theory& th_;
    LogProxy& logger_;
    TerminationRequest* term_req_;
    BvRewriter rewriter_;
    std::unique_ptr<BvTheory> parent_;

    std::vector<QuantInfo> quants_;
    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> quant_to_idx_;
    std::vector<Term*> lemmas_;
    std::vector<Term*> source_lemmas_; // initial assertions + Skolem lemmas (no inst feedback)
    std::vector<std::string> lemma_names_;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> emitted_lemmas_;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> user_consts_;
    std::vector<Term*> skolem_consts_;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> skolem_set_;
    std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> skolem_def_syms_;
    std::vector<std::string> unsat_core_names_;
    std::vector<Term*> unsat_assumptions_;

    // Ground terms partitioned by sort for symbolic value matching
    std::unordered_map<Sort*, std::vector<Term*>> ground_terms_;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> ground_seen_;
    std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq> sel_count_;
    std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq> ic_inst_count_;
    std::unordered_set<uint32_t> boundary_widths_done_;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> inv_tried_quants_;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> bvnot_tried_quants_;
    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> skolem_tried_count_;
    std::unordered_map<Term*, std::pair<uint32_t, size_t>, TermPtrHash, TermPtrEq> pat_tried_;
    std::unordered_map<Sort*, std::vector<TermVariable*>> alpha_var_pool_;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> lam_aliases_;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> fp_ieee_bv_map_;
    std::vector<Term*> pending_fp_bv_axioms_;
    uint32_t fresh_ctr_ = 0;
    uint32_t depth_ = 0;
};

} // namespace helix::bv
