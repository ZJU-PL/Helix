#pragma once

#include "convert/smt_affine_term.hpp"
#include "logic/rational.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "proof/alethe_proof.hpp"
#include "proof/resolute_rules.hpp"

#include <cstddef>
#include <cstdint>
#include <functional>
#include <optional>
#include <sstream>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::alethe_detail {

// ---------------------------------------------------------------------------
// Shared term, literal, arithmetic/Farkas, and axiom-mapping helpers
// (defined in alethe_proof_core.cpp)
// ---------------------------------------------------------------------------
Term* unwrap_annot(Term* t);
Term* strip_neg(Term* t, bool& is_neg);
Term* norm_lit(Theory& th, Term* t);
Term* neg_norm_lit(Theory& th, Term* t);
std::vector<Term*> extract_raw_clause_lits(Theory& th, Term* ct);
std::vector<Term*> extract_clause_lits(Theory& th, Term* ct);
bool is_eq_pair(Term* t, Term*& a, Term*& b);
Term* raw_eq(Theory& th, Term* a, Term* b);
bool is_app_named(Term* t, std::string_view name);
std::string fmt_alethe_rational(const Rational& r);
std::vector<Rational> parse_coeff_list(std::string_view s);
bool negated_arith_lit_to_affine_ex(Term* lit_term, SMTAffineTerm& out_aff,
                                    bool& out_strict, bool& out_is_eq,
                                    bool allow_int_tighten);
bool negated_arith_lit_to_affine(Term* lit_term, SMTAffineTerm& out_aff,
                                 bool& out_strict, bool& out_is_eq);
bool is_const_false_num_eq(Term* c);
bool is_exact_farkas_ex(const std::vector<Term*>& lits, const std::vector<Rational>& coeffs,
                        bool allow_int_tighten);
uint64_t canon_ineq_hash(Theory& th, Term* lit, bool allow_int_tighten, bool& ok);
std::vector<int> rref_rational(std::vector<std::vector<Rational>>& mat, size_t num_solve_cols);
bool solve_farkas_coeffs_mode(const std::vector<Term*>& lits,
                              bool allow_int_tighten,
                              std::vector<Rational>& out_coeffs);
bool is_unit_int_eq_infeasible(const std::vector<Term*>& lits);
std::optional<Term*> find_complementary_pair(Theory& th, const std::vector<Term*>& lits);
bool match_exact_trans(const std::vector<Term*>& lits);
bool is_exact_select_store_same(Term* l);

struct AletheMapping {
    std::string rule;
    std::string args;
    bool is_hole = false;
    std::string comment;
};

std::string fmt_la_generic_args(const std::vector<Term*>& lits, const std::vector<Rational>& cs);
AletheMapping map_axiom_to_alethe(Theory& th, ResoluteRule rule, const std::string& param,
                                  const std::vector<Term*>& lits);

// ---------------------------------------------------------------------------
// Resolute-to-Alethe exporter state & methods split across:
//   - alethe_proof_core.cpp    (formatting, leaf analysis, basic emitters)
//   - alethe_proof_bridges.cpp (Carcara core/bool/LA bridge emitters)
//   - alethe_proof_deriv.cpp   (lazy assertion derivation linker & internal axioms)
//   - alethe_proof.cpp         (DAG export loop & header assembly)
// ---------------------------------------------------------------------------
struct AletheExporter {
    struct DerivNode {
        std::vector<Term*> raw_lits;
        bool is_cl = false;
        int parent = -1;
        const char* rule = nullptr;
        int arg_idx = -1;
        bool is_not_not = false;
        int strip_const_kind = 0; // 1 = resolve out `false`, 2 = resolve out `(not true)`
        bool is_distinct2_eq = false;
        std::string emitted_id;
    };

    struct VecIdHash {
        size_t operator()(const std::vector<uint64_t>& v) const noexcept {
            size_t h = v.size();
            for (uint64_t x : v) h ^= std::hash<uint64_t>{}(x) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            return h;
        }
    };

    Theory& th;
    Term* resolute_proof = nullptr;
    AletheStats* out_stats = nullptr;
    const AletheExportContext* ctx = nullptr;

    AletheStats stats;
    std::unordered_map<const Term*, std::string> fmt_cache;
    std::unordered_map<const Term*, std::string> sh_proxy_name;
    std::ostringstream sh_def_buf;
    size_t next_sh = 0;

    std::unordered_set<Term*, TermPtrHash, TermPtrEq> unit_or_leaves;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> split_or_leaves;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> leaf_raw_map;
    std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> split_lits_map;

    std::ostringstream assume_buf;
    std::ostringstream step_buf;
    std::unordered_map<Term*, std::string, TermPtrHash, TermPtrEq> assume_id_of_formula;
    std::unordered_map<Term*, std::string, TermPtrHash, TermPtrEq> split_id;
    std::unordered_map<Term*, std::string, TermPtrHash, TermPtrEq> unit_id;
    std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> emitted_lits;
    std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> emitted_raw_lits;
    size_t next_a = 0;
    size_t next_t = 0;

    std::unordered_set<std::string> used_assume_ids;
    std::string cached_true_id;
    std::string cached_false_id;
    std::unordered_map<std::string, std::string> bool_proxy_cache;
    std::unordered_map<uint64_t, std::string> eq_symm_cache;

    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> proxy_to_orig;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> orig_to_proxy_term;
    std::unordered_map<Term*, std::string, TermPtrHash, TermPtrEq> orig_to_proxy_name;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> lift_memo;

    std::vector<DerivNode> deriv_nodes;
    std::unordered_map<Term*, int, TermPtrHash, TermPtrEq> deriv_by_unit;
    std::unordered_map<std::vector<uint64_t>, int, VecIdHash> deriv_by_norm;
    std::unordered_map<std::vector<uint64_t>, int, VecIdHash> deriv_by_lifted;
    std::unordered_map<std::vector<uint64_t>, int, VecIdHash> deriv_by_stripped;
    std::unordered_map<size_t, std::vector<int>> deriv_by_len;
    std::unordered_map<uint64_t, std::vector<int>> deriv_by_member;
    std::unordered_map<std::vector<uint64_t>, int, VecIdHash> deriv_by_canon;

    AletheExporter(Theory& th_in, Term* proof_in, AletheStats* out_stats_in,
                   const AletheExportContext* ctx_in)
        : th(th_in), resolute_proof(proof_in), out_stats(out_stats_in), ctx(ctx_in) {}

    // Core formatting & primitive emission (alethe_proof_core.cpp)
    bool is_giant_tree(const Term* root);
    std::string fmt_term_dag(const Term* root);
    const std::string& fmt_term(const Term* t);
    std::string fmt_clause(const std::vector<Term*>& lits);
    void analyze_leaf_usage();
    bool is_safe_named_id(const std::string& s) const;
    std::string emit_assume(Term* formula);
    std::string emit_subproof_em(const std::vector<Term*>& lits, Term* pos_lit);
    bool match_bool_proxy(Term* lit, Term* target, bool want_neg, bool& need_bridge);
    std::string get_true_id();
    std::string get_false_id();
    std::string emit_clause_to_unit_or(const std::string& cl_id,
                                       const std::vector<Term*>& cl_lits,
                                       Term* unit_or_term);
    std::string emit_bool_proxy_bridge(Term* proxy_lit, Term* plain_target, bool want_neg);
    std::string try_emit_la_equiv_bridge(Term* target_lit, Term* base_lit,
                                         bool allow_int_tighten = false);
    std::string emit_eq_symm_bridge(Term* bl, Term* tl);
    void init_proxy_maps();
    Term* lift_proxies(Term* x, Term* root);

    // Core/bool/LA bridge emitters (alethe_proof_bridges.cpp)
    std::string try_emit_general_core_bridge(const std::string& rule_name,
                                             const std::string& rule_args,
                                             const std::vector<Term*>& base_lits,
                                             const std::vector<Term*>& target_lits);
    bool unwrap_proxy_target(Term* lit, Term*& out_atom, bool& out_neg);
    std::string try_emit_bridged_core(ResoluteRule rule, const std::vector<Term*>& lits);
    std::string try_emit_bool_em(const std::vector<Term*>& lits);
    std::string try_emit_la_diseq_bridge(const std::vector<Term*>& lits);

    // Lazy assertion-to-clause linker & internal axioms (alethe_proof_deriv.cpp)
    uint64_t strip_bool_proxy_key(Term* lit);
    std::vector<uint64_t> make_norm_key(const std::vector<Term*>& ls);
    std::vector<uint64_t> make_lifted_key(const std::vector<Term*>& ls);
    std::vector<uint64_t> make_stripped_key(const std::vector<Term*>& ls);
    std::vector<uint64_t> make_canon_key(const std::vector<Term*>& ls, bool lift);
    void build_deriv_table();
    std::string materialize_deriv(int idx);
    bool try_bridge_derived_clause(int didx, const std::vector<Term*>& target_lits,
                                   std::string& out_id, std::vector<Term*>& out_raw_lits);
    std::string try_emit_internal_axiom(const std::vector<Term*>& raw_lits);

    // Main export entry point (alethe_proof.cpp)
    std::string run();
};

} // namespace helix::alethe_detail
