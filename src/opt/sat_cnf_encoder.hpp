#pragma once

#include "logic/rational.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "opt/maxsmt.hpp"
#include "opt/sat_maxsat.hpp"
#include "sat/sat_solver.hpp"

#include <chrono>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::opt::sat_detail {

bool is_pure_prop_term(const Term* root);

struct DeadlineState {
    bool has_deadline = false;
    std::chrono::steady_clock::time_point deadline;
    bool timed_out = false;

    explicit DeadlineState(int64_t timeout_ms) {
        if (timeout_ms > 0) {
            has_deadline = true;
            deadline = std::chrono::steady_clock::now() + std::chrono::milliseconds(timeout_ms);
        }
    }

    bool expired() {
        if (!has_deadline) return false;
        if (timed_out) return true;
        if (std::chrono::steady_clock::now() >= deadline) {
            timed_out = true;
            return true;
        }
        return false;
    }

    static int terminate_cb(void* st) {
        return static_cast<DeadlineState*>(st)->expired() ? 1 : 0;
    }
};

// Lazy balanced binary-tree Totalizer directly over SAT literals (`int32_t`).
struct SatTotalizer {
    struct Node {
        std::unique_ptr<Node> left;
        std::unique_ptr<Node> right;
        std::vector<int32_t> outputs; // outputs[j] = "at least j+1 inputs are TRUE"
        size_t num_inputs = 0;
        size_t emitted_bound = 0;
        std::unordered_set<uint64_t> emitted_pairs;
    };

    SatSolver& sat;
    std::unique_ptr<Node> root;

    SatTotalizer(SatSolver& s, const std::vector<int32_t>& inputs);
    size_t size() const noexcept { return root ? root->num_inputs : 0; }
    int32_t output(size_t idx);
    void ensure_bound(size_t bound);

private:
    std::unique_ptr<Node> build(const std::vector<int32_t>& inputs, size_t lo, size_t hi);
    void increase_node(Node* n, size_t bound);
};

// Tseitin CNF + native PB-to-SAT encoder over `SatSolver`.
class SatCnfEncoder {
public:
    SatCnfEncoder(Theory& th, SatSolver& sat, bool record_clauses);

    int32_t true_lit() const noexcept { return true_lit_; }
    int32_t false_lit() const noexcept { return false_lit_; }

    void emit_clause(std::initializer_list<int32_t> lits);
    void emit_clause_vec(const std::vector<int32_t>& lits);

    int32_t var_for_fun(FunctionSymbol* fn);
    int32_t lookup_var(FunctionSymbol* fn) const;

    int32_t mk_and(int32_t a, int32_t b);
    int32_t mk_or(int32_t a, int32_t b);
    int32_t mk_xor(int32_t a, int32_t b);
    int32_t mk_maj(int32_t a, int32_t b, int32_t c);
    int32_t mk_ite(int32_t c, int32_t t, int32_t e);
    int32_t mk_and_vec(const std::vector<int32_t>& lits);
    int32_t mk_or_vec(const std::vector<int32_t>& lits);

    int32_t encode_pb_le_bidir(const std::vector<int32_t>& lits,
                               const std::vector<BigInt>& weights,
                               const BigInt& rhs,
                               const BigInt& total_weight);
    void assert_pb_le_top(const std::vector<int32_t>& lits,
                          const std::vector<BigInt>& weights,
                          const BigInt& rhs,
                          const BigInt& total_weight,
                          bool unit_weights);

    int32_t encode(Term* t);
    void assert_formula(Term* t);

    const std::vector<std::vector<int32_t>>& hard_clauses() const noexcept { return hard_clauses_; }
    const std::vector<std::pair<int32_t, int32_t>>& binary_clauses() const noexcept { return binary_clauses_; }
    const std::vector<std::vector<int32_t>>& syntactic_mutexes() const noexcept { return syntactic_mutexes_; }

    OptModelSnapshot extract_model(const std::vector<int8_t>& assign) const;
    std::vector<int8_t> snapshot_sat_assign() const;

private:
    Theory& th_;
    SatSolver& sat_;
    bool record_clauses_ = false;
    int32_t true_lit_ = 1;
    int32_t false_lit_ = -1;
    std::unordered_map<Term*, int32_t, TermPtrHash, TermPtrEq> cache_;
    std::unordered_map<FunctionSymbol*, int32_t> fun_to_var_;
    std::vector<std::pair<FunctionSymbol*, int32_t>> var_funs_;
    std::vector<std::vector<int32_t>> hard_clauses_;
    std::vector<std::pair<int32_t, int32_t>> binary_clauses_;
    std::vector<std::vector<int32_t>> syntactic_mutexes_;
};

struct SatActiveSoft {
    int32_t lit = 0; // must be TRUE to avoid penalty
    Rational weight;
    SatTotalizer* tot = nullptr;
    size_t out_idx = 0;
};

template <typename Vec>
bool sat_max_weight_below(const Vec& active, bool has_cap, const Rational& cap, Rational& out) {
    bool found = false;
    for (const auto& a : active) {
        if (has_cap && !(a.weight < cap)) continue;
        if (!found || a.weight > out) {
            out = a.weight;
            found = true;
        }
    }
    return found;
}

template <typename Vec>
Rational sat_min_weight(const Vec& active) {
    Rational m = active[0].weight;
    for (size_t i = 1; i < active.size(); ++i) {
        if (active[i].weight < m) m = active[i].weight;
    }
    return m;
}

void preprocess_sat_mutexes(SatSolver& sat,
                            SatCnfEncoder& enc,
                            std::vector<SatActiveSoft>& active,
                            Rational& core_lower,
                            DeadlineState& dl);

bool run_sat_sls(int32_t num_vars,
                 const std::vector<std::vector<int32_t>>& hard_clauses,
                 const std::vector<std::pair<int32_t, Rational>>& orig_softs,
                 int64_t seed,
                 DeadlineState& dl,
                 std::vector<int8_t>& out_assign,
                 Rational& out_cost);

} // namespace helix::opt::sat_detail
