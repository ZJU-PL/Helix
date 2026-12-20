#pragma once

#include "dpll/dpll_engine.hpp"
#include "dpll/i_theory.hpp"
#include "theory/cclosure/cclosure.hpp"
#include "theory/cclosure/fun_stratification.hpp"

#include <map>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix {

// Quantifier-free Array theory with extensionality and const-arrays (built on CClosure).
class ArrayTheory : public ITheory {
public:
    explicit ArrayTheory(CClosure& cc);

    void register_select(CCAppTerm* select_app);
    void register_store(CCAppTerm* store_app);
    void register_const(CCAppTerm* const_app);
    void register_diff(CCAppTerm* diff_app);
    void register_array_term(CCTerm* arr);
    void set_bv_array_info(Term* lifted_arr, uint32_t idx_bw, uint32_t elem_bw) {
        if (lifted_arr) bv_arr_info_[lifted_arr] = {idx_bw, elem_bw};
    }

    // ITheory interface
    Clause* set_literal(Literal) override { return nullptr; }
    void backtrack_literal(Literal) override { last_fc_epoch_ = UINT64_MAX; }
    Clause* checkpoint() override;
    Clause* final_check() override;
    Literal get_propagated_literal() override { return Literal(); }
    Clause* get_unit_clause(Literal) override { return nullptr; }
    Literal get_suggestion() override { return Literal(); }
    void push() override;
    void pop() override;
    void backtrack_all() override;
    std::string name() const override { return "ArrayTheory"; }

private:
    Clause* check_read_over_write(bool eager_branch2 = true);
    Clause* check_read_over_const();
    Clause* check_extensionality();
    struct SelectBucket {
        uint64_t gen = 0;
        std::vector<CCAppTerm*> sels;
    };
    const std::unordered_map<uint32_t, SelectBucket>& get_selects_by_rep();
    std::vector<CCAppTerm*> empty_sels_;
    const std::vector<CCAppTerm*>* find_selects_for_rep(CCTerm* rep);
    CCEquality* get_or_create_eq(CCTerm* a, CCTerm* b);
    CCTerm* get_or_create_select(CCTerm* arr, CCTerm* idx);
    CCTerm* get_or_create_diff(CCTerm* a, CCTerm* b);

    CClosure& cc_;
    DPLLEngine& engine_;
    Theory& th_;

    std::vector<CCAppTerm*> selects_;
    std::vector<CCAppTerm*> stores_;
    std::vector<CCAppTerm*> consts_;
    std::vector<CCAppTerm*> diffs_;
    std::vector<CCTerm*> arrays_;
    std::unordered_set<uint64_t> row_seen_;       // (select_id, store_id)
    std::unordered_set<uint64_t> roc_seen_;       // (select_id, const_id)
    std::unordered_set<uint64_t> ext_seen_;       // (arr1_id, arr2_id)
    std::unordered_set<uint32_t> arr_registered_;
    std::unordered_map<Term*, std::pair<uint32_t, uint32_t>, TermPtrHash, TermPtrEq> bv_arr_info_;

    std::unordered_map<uint32_t, SelectBucket> selects_by_rep_;
    uint64_t sbr_gen_ = 0;
    uint64_t last_sbr_epoch_ = UINT64_MAX;
    size_t last_sbr_selects_ = 0;

    std::vector<size_t> select_marks_;
    std::vector<size_t> store_marks_;
    std::vector<size_t> const_marks_;
    std::vector<size_t> diff_marks_;
    std::vector<size_t> array_marks_;
    SortLevelTable sort_levels_;
    std::unordered_set<uint64_t> pigeonhole_seen_;

    uint64_t last_cp_epoch_ = UINT64_MAX;
    size_t last_cp_selects_ = 0;
    size_t last_cp_stores_ = 0;
    size_t last_cp_consts_ = 0;
    uint64_t last_fc_epoch_ = UINT64_MAX;
    size_t last_fc_selects_ = 0;
    size_t last_fc_stores_ = 0;
    size_t last_fc_consts_ = 0;
    size_t last_fc_arrays_ = 0;
    size_t last_fc_diseqs_ = 0;
};

} // namespace helix
