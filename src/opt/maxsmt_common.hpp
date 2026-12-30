#pragma once

#include "logic/bigint.hpp"
#include "logic/rational.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "opt/maxsmt.hpp"
#include "smtlib2/helix_solver.hpp"

#include <cstdint>
#include <memory>
#include <string>
#include <string_view>
#include <unordered_set>
#include <vector>

namespace helix::opt::maxsmt_detail {

inline std::string opt_reason_to_string(ReasonUnknown r) {
    switch (r) {
        case ReasonUnknown::NONE: return "";
        case ReasonUnknown::MEMOUT: return "memout";
        case ReasonUnknown::TIMEOUT: return "timeout";
        case ReasonUnknown::INCOMPLETE: return "incomplete";
        case ReasonUnknown::CANCELLED: return "cancelled";
        case ReasonUnknown::CRASHED: return "crashed";
        case ReasonUnknown::RESOURCE_OUT: return "resource out";
    }
    return "unknown";
}

struct ScopedPop {
    HelixSolver& s;
    bool active = true;
    explicit ScopedPop(HelixSolver& solver, bool do_push = true) : s(solver), active(do_push) {
        if (active) s.push(1);
    }
    ~ScopedPop() {
        if (active) s.pop(1);
    }
};

struct BvCostSum {
    BigInt scale_lcm = BigInt::one();
    BigInt total_weight = BigInt::zero();
    uint32_t bw = 1;
    std::vector<Term*> pos_formulas;
    Term* sum_bv = nullptr;

    BvCostSum(Theory& th, const std::vector<SoftConstraint>& softs);
    Term* mk_bound(Theory& th, const Rational& bound, bool strict) const;
};

struct Totalizer {
    struct Node {
        std::unique_ptr<Node> left;
        std::unique_ptr<Node> right;
        std::vector<Term*> outputs;
        size_t num_inputs = 0;
        size_t emitted_bound = 0;
        std::unordered_set<uint64_t> emitted_pairs;
    };

    HelixSolver& solver;
    Theory& th;
    uint64_t& aux_ctr;
    std::unique_ptr<Node> root;

    Totalizer(HelixSolver& s, const std::vector<Term*>& inputs, uint64_t& ctr);
    size_t size() const noexcept { return root ? root->num_inputs : 0; }
    Term* output(size_t idx);
    void ensure_bound(size_t bound);

private:
    std::unique_ptr<Node> build(const std::vector<Term*>& inputs, size_t lo, size_t hi);
    void increase_node(Node* n, size_t bound);
};

template <typename ActiveVec>
bool max_weight_below(const ActiveVec& active, bool has_cap, const Rational& cap, Rational& out) {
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

template <typename ActiveVec>
Rational min_weight_of(const ActiveVec& active) {
    Rational m = active[0].weight;
    for (size_t i = 1; i < active.size(); ++i) {
        if (active[i].weight < m) m = active[i].weight;
    }
    return m;
}

Term* build_pb_cost_bound(Theory& th,
                          const std::vector<SoftConstraint>& softs,
                          const Rational& bound,
                          bool strict);
Term* mk_fresh_bool(Theory& th, std::string_view prefix, uint64_t& ctr);
bool contains_unverifiable_term(Term* root);
Rational eval_penalty(HelixSolver& s,
                      const std::vector<SoftConstraint>& softs,
                      const std::vector<Term*>* orig_sels = nullptr);
Term* build_cost_term(Theory& th, const std::vector<SoftConstraint>& softs);
void assert_cost_le(HelixSolver& s, Term* cost_term, const Rational& bound);
void assert_cost_lt(HelixSolver& s, Term* cost_term, const Rational& bound);
std::vector<SoftConstraint> merge_softs(Theory& th,
                                        const std::vector<SoftConstraint>& softs,
                                        bool elim_01,
                                        Rational& out_base_cost);
void preprocess_smt_mutexes(HelixSolver& s,
                            std::vector<SoftConstraint>& softs,
                            Rational& out_base_cost);
void assert_soft_cost_le(HelixSolver& s,
                         const std::vector<SoftConstraint>& softs,
                         const Rational& bound,
                         bool use_bv_cost,
                         bool use_pb_cost);
bool fire_on_model(HelixSolver& s,
                   const MaxSmtConfig& cfg,
                   const MaxSmtResult& res,
                   bool& out_extra_added,
                   std::vector<Term*>* out_new_hard = nullptr,
                   bool assert_into_solver = true);
void persist_extra_hard(HelixSolver& s, const std::vector<Term*>& persisted);

} // namespace helix::opt::maxsmt_detail
