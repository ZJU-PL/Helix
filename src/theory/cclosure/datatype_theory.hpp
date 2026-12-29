#pragma once

#include "dpll/dpll_engine.hpp"
#include "dpll/i_theory.hpp"
#include "theory/cclosure/cclosure.hpp"

#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix {

// Algebraic Datatype theory (built on CClosure):
// injectivity, constructor distinctness, selector axioms, testers, exhaustiveness, and acyclicity.
class DataTypeTheory : public ITheory {
public:
    explicit DataTypeTheory(CClosure& cc);

    void register_dt_term(CCTerm* t);
    void register_constructor(CCAppTerm* app);
    void register_selector(CCAppTerm* app);
    void register_tester(CCAppTerm* app, std::string_view ctor_name);

    // ITheory interface
    Clause* set_literal(Literal) override { return nullptr; }
    void backtrack_literal(Literal) override {}
    Clause* checkpoint() override;
    Clause* final_check() override;
    Literal get_propagated_literal() override { return Literal(); }
    Clause* get_unit_clause(Literal) override { return nullptr; }
    Literal get_suggestion() override { return Literal(); }
    void push() override;
    void pop() override;
    void backtrack_all() override;
    std::string name() const override { return "DataTypeTheory"; }

private:
    struct TesterInfo {
        CCAppTerm* tester_app;
        CCTerm* arg;
        std::string_view ctor_name;
    };

    Clause* check_constructors();
    Clause* check_selectors();
    Clause* check_testers();
    Clause* check_exhaustiveness();
    Clause* check_acyclicity();
    Clause* check_bv_bridge();
    CCEquality* get_or_create_eq(CCTerm* a, CCTerm* b);
    CCTerm* get_or_create_tester_term(CCTerm* dt_term, std::string_view ctor_name);

    CClosure& cc_;
    DPLLEngine& engine_;
    Theory& th_;

    std::vector<CCTerm*> dt_terms_;
    std::vector<CCAppTerm*> ctors_;
    std::vector<CCAppTerm*> sels_;
    std::vector<TesterInfo> testers_;

    std::unordered_set<uint32_t> dt_registered_;
    std::unordered_set<uint64_t> sel_axiom_seen_;
    std::unordered_set<uint64_t> test_axiom_seen_;
    std::unordered_set<uint64_t> inj_seen_;
    std::unordered_set<uint64_t> dist_seen_;
    std::unordered_set<uint32_t> exhaust_seen_;
    std::unordered_set<uint64_t> bv_inj_seen_;

    std::vector<size_t> dt_marks_;
    std::vector<size_t> ctor_marks_;
    std::vector<size_t> sel_marks_;
    std::vector<size_t> tester_marks_;
};

} // namespace helix
