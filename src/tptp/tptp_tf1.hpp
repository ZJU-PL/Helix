#pragma once

#include "tptp/tptp_internal.hpp"
#include "tptp/tptp_parser.hpp"

#include <cstdint>
#include <memory>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::tptp::detail {

using TypeSubst = std::unordered_map<std::string, TptpTypeNode>;

enum class Polarity : uint8_t { Pos = 0, Neg, Bipolar };

inline Polarity flip_polarity(Polarity p) noexcept {
    if (p == Polarity::Pos) return Polarity::Neg;
    if (p == Polarity::Neg) return Polarity::Pos;
    return Polarity::Bipolar;
}

bool is_builtin_tptp_sort(std::string_view s) noexcept;
uint32_t type_node_depth(const TptpTypeNode& n) noexcept;
std::string canonical_type_key(const TptpTypeNode& n);
std::string mangle_type_for_ident(const TptpTypeNode& n);
TptpTypeNode subst_type_node(const TptpTypeNode& n, const TypeSubst& sub);
bool match_type_node(const TptpTypeNode& pat,
                     const TptpTypeNode& ground,
                     TypeSubst& out_sub);
void collect_type_vars_in_node(const TptpTypeNode& n, std::unordered_set<std::string>& out);
bool problem_uses_tf1(const TptpProblem& problem);
bool formula_contains_type_quant(const TptpFormula& f);

struct PolyCallTemplate {
    std::string sym;
    std::vector<TptpTypeNode> type_args;
    std::unordered_set<std::string> vars;
};

struct MonoSymInstKey {
    std::string sym;
    std::vector<std::string> arg_keys;

    bool operator==(const MonoSymInstKey& o) const noexcept {
        return sym == o.sym && arg_keys == o.arg_keys;
    }
};

struct MonoSymInstKeyHash {
    size_t operator()(const MonoSymInstKey& k) const noexcept {
        size_t h = std::hash<std::string>{}(k.sym);
        for (const auto& a : k.arg_keys) {
            h ^= std::hash<std::string>{}(a) + 0x9e3779b9u + (h << 6) + (h >> 2);
        }
        return h;
    }
};

struct Tf1MonoResult {
    TptpProblem mono_problem;
    bool poly_approximated = false;
};

class Tf1Monomorphizer {
public:
    static constexpr uint32_t kDefaultMaxDepth = 4;
    static constexpr uint32_t kHardMaxDepth = 6;
    static constexpr size_t kMaxGroundSorts = 64;
    static constexpr size_t kMaxMonoSyms = 256;
    static constexpr size_t kMaxInstFormulas = 512;
    static constexpr size_t kMaxInstPerFormula = 48;
    static constexpr uint32_t kMaxRounds = 4;

    Tf1MonoResult run(const TptpProblem& problem);

private:
    struct EmittedMonoSym {
        std::string mono_name;
        std::vector<std::string> arg_sorts;
        std::string ret_sort;
    };

    void validate_type_node(const TptpTypeNode& n,
                            const std::unordered_set<std::string>& allowed_tvars,
                            uint32_t line) const;

    TptpTypeNode term_to_type_node(const TptpTerm& t,
                                   const std::unordered_set<std::string>& allowed_tvars) const;

    std::string create_skolem_sort();
    std::unique_ptr<TptpTerm> type_node_to_term(const TptpTypeNode& n) const;

    std::unique_ptr<TptpTerm> preprocess_term(const TptpTerm& t,
                                              uint32_t outer_val_univ,
                                              const std::unordered_set<std::string>& bound_tvars,
                                              const TypeSubst& sk_sub);

    std::unique_ptr<TptpFormula> preprocess_and_skolemize(
        const TptpFormula& f,
        Polarity pol,
        uint32_t outer_val_univ,
        const std::unordered_set<std::string>& bound_tvars,
        const TypeSubst& sk_sub);

    bool register_ground_type_impl(const TptpTypeNode& n, bool is_seed);
    void register_seed_ground_type(const TptpTypeNode& n) { (void)register_ground_type_impl(n, true); }
    bool register_ground_type(const TptpTypeNode& n) { return register_ground_type_impl(n, false); }

    bool register_demanded_sym(const std::string& sym,
                               const std::vector<TptpTypeNode>& gargs,
                               bool is_seed,
                               std::vector<MonoSymInstKey>* out_frontier);

    TptpTypeNode term_to_type_node_unchecked(const TptpTerm& t) const;

    void collect_poly_templates_term(const TptpTerm& t,
                                     const std::unordered_set<std::string>& outer_tparams,
                                     std::vector<PolyCallTemplate>& out) const;

    void collect_poly_templates(const TptpFormula& f,
                                const std::unordered_set<std::string>& outer_tparams,
                                std::vector<PolyCallTemplate>& out) const;

    bool check_inst_depths_term(const TptpTerm& t, const TypeSubst& sub, uint32_t& max_d) const;
    bool check_inst_depths(const TptpFormula& f, const TypeSubst& sub, uint32_t& max_d) const;

    bool scan_ground_term(const TptpTerm& t,
                          const TypeSubst& sub,
                          bool is_seed,
                          std::vector<MonoSymInstKey>* out_frontier);

    bool scan_ground_formula(const TptpFormula& f,
                             const TypeSubst& sub,
                             bool is_seed,
                             std::vector<MonoSymInstKey>* out_frontier);

    std::string ensure_mono_sort_name(const TptpTypeNode& n);
    std::string ensure_mono_sym_name(const std::string& sym,
                                     const std::vector<TptpTypeNode>& gargs);

    std::unique_ptr<TptpTerm> lower_term(const TptpTerm& t, const TypeSubst& sub);
    std::unique_ptr<TptpFormula> lower_formula(const TptpFormula& f,
                                               const TypeSubst& sub,
                                               Polarity pol);

    std::unordered_map<std::string, uint32_t> type_ctors_;
    std::vector<std::string> type_ctor_order_;
    std::unordered_map<std::string, std::string> type_ctor_subroles_;
    std::unordered_map<std::string, TptpTypeExpr> sym_decls_;
    std::vector<std::string> sym_decl_order_;
    std::unordered_map<std::string, std::string> sym_decl_subroles_;
    std::vector<std::string> skolem_sorts_;
    uint64_t skolem_counter_ = 0;

    std::vector<TptpTypeNode> ground_types_;
    std::unordered_set<std::string> ground_type_set_;
    uint32_t max_seed_depth_ = 0;
    uint32_t max_allowed_depth_ = kDefaultMaxDepth;

    std::unordered_map<MonoSymInstKey, std::vector<TptpTypeNode>, MonoSymInstKeyHash> mono_sym_nodes_;
    std::vector<MonoSymInstKey> frontier_syms_;

    std::unordered_set<std::string> used_mono_sort_names_;
    std::unordered_set<std::string> used_mono_sym_names_;
    std::unordered_map<std::string, std::string> compound_sort_names_;
    std::vector<std::string> emitted_compound_sorts_;
    std::unordered_map<MonoSymInstKey, std::string, MonoSymInstKeyHash> mono_sym_names_;
    std::vector<EmittedMonoSym> emitted_mono_sym_decls_;

    size_t total_inst_formulas_ = 0;
    bool poly_approximated_ = false;
    bool caps_hit_ = false;
};

} // namespace helix::tptp::detail
