#include "theory/strings/string_state.hpp"

#include "logic/smtlib_constants.hpp"
#include "theory/strings/unicode_string.hpp"

#include <algorithm>
#include <cassert>

namespace helix::strings {

// ============================================================================
// NormalForm
// ============================================================================

void NormalForm::init(CCTerm* base_term, Term* empty_str) {
    base = base_term;
    components.clear();
    is_rev = false;
    exp.clear();
    exp_dep.clear();
    if (base_term && base_term->flat_term() && base_term->flat_term() != empty_str &&
        !StringState::is_empty_string_const(base_term->flat_term())) {
        components.push_back(base_term->flat_term());
    }
}

void NormalForm::reverse() {
    std::reverse(components.begin(), components.end());
    is_rev = !is_rev;
}

void NormalForm::split_constant(size_t index, Term* c1, Term* c2) {
    assert(index < components.size());
    const size_t old_len = components.size();
    components[index] = c1;
    components.insert(components.begin() + static_cast<ptrdiff_t>(index + 1), c2);

    // Update dependency indices conservatively for the newly inserted component.
    for (auto& [lit, dep] : exp_dep) {
        if (!is_rev) {
            if (dep.first > index) ++dep.first;
            // In unreversed coordinates, original index = (old_len - 1) - dep.second.
            // If it was strictly before `index`, its distance from the right end increased by 1.
            if (dep.second >= old_len - index) ++dep.second;
        } else {
            if (dep.second > index) ++dep.second;
            if (dep.first >= old_len - index) ++dep.first;
        }
    }
}

void NormalForm::add_exp(Literal lit, uint32_t fwd_idx, uint32_t bwd_idx) {
    if (lit.is_null()) return;
    auto it = exp_dep.find(lit);
    if (it == exp_dep.end()) {
        exp.push_back(lit);
        exp_dep.emplace(lit, std::make_pair(fwd_idx, bwd_idx));
    } else {
        it->second.first = std::min(it->second.first, fwd_idx);
        it->second.second = std::min(it->second.second, bwd_idx);
    }
}

void NormalForm::add_exp_all(const std::vector<Literal>& lits, uint32_t fwd_idx, uint32_t bwd_idx) {
    for (Literal l : lits) {
        add_exp(l, fwd_idx, bwd_idx);
    }
}

void NormalForm::get_explanation(int index, std::vector<Literal>& out) const {
    if (index < 0) {
        for (Literal l : exp) {
            if (!l.is_null()) out.push_back(l);
        }
        return;
    }
    const uint32_t uidx = static_cast<uint32_t>(index);
    for (Literal l : exp) {
        if (l.is_null()) continue;
        auto it = exp_dep.find(l);
        if (it == exp_dep.end()) {
            out.push_back(l);
            continue;
        }
        const uint32_t dep_idx = is_rev ? it->second.second : it->second.first;
        if (dep_idx <= uidx) {
            out.push_back(l);
        }
    }
}

// ============================================================================
// StringState
// ============================================================================

StringState::StringState(DPLLEngine& engine, CClosure& cc, LinArSolve& linar, Clausifier& clausifier)
    : engine_(engine), th_(engine.smt_theory()), cc_(cc), linar_(linar), clausifier_(clausifier) {}

void StringState::push() {
    string_term_marks_.push_back(string_terms_.size());
    const_string_term_marks_.push_back(const_string_terms_.size());
    reglan_term_marks_.push_back(reglan_terms_.size());
    concat_term_marks_.push_back(concat_terms_.size());
    len_term_marks_.push_back(len_terms_.size());
    code_term_marks_.push_back(code_terms_.size());
    extf_term_marks_.push_back(extf_terms_.size());
    reg_cc_marks_.push_back(registered_cc_order_.size());
    len_intro_marks_.push_back(len_intro_order_.size());
    pred_reg_marks_.push_back(atom_to_pred_order_.size());
    reduced_global_marks_.push_back(reduced_global_order_.size());
    lemma_seen_marks_.push_back(lemma_seen_order_.size());
    skolem_cache_marks_.push_back(skolem_cache_order_.size());
    skolem_parent_marks_.push_back(skolem_parent_order_.size());
}

void StringState::pop() {
    backtrack_all();
    reset_check_state();

    if (!string_term_marks_.empty()) {
        string_terms_.resize(string_term_marks_.back());
        string_term_marks_.pop_back();
    }
    if (!const_string_term_marks_.empty()) {
        const_string_terms_.resize(const_string_term_marks_.back());
        const_string_term_marks_.pop_back();
    }
    if (!reglan_term_marks_.empty()) {
        reglan_terms_.resize(reglan_term_marks_.back());
        reglan_term_marks_.pop_back();
    }
    if (!concat_term_marks_.empty()) {
        concat_terms_.resize(concat_term_marks_.back());
        concat_term_marks_.pop_back();
    }
    if (!len_term_marks_.empty()) {
        len_terms_.resize(len_term_marks_.back());
        len_term_marks_.pop_back();
    }
    if (!code_term_marks_.empty()) {
        code_terms_.resize(code_term_marks_.back());
        code_term_marks_.pop_back();
    }
    if (!extf_term_marks_.empty()) {
        extf_terms_.resize(extf_term_marks_.back());
        extf_term_marks_.pop_back();
    }
    if (!reg_cc_marks_.empty()) {
        size_t m = reg_cc_marks_.back();
        reg_cc_marks_.pop_back();
        while (registered_cc_order_.size() > m) {
            registered_cc_ids_.erase(registered_cc_order_.back());
            registered_cc_order_.pop_back();
        }
    }
    if (!len_intro_marks_.empty()) {
        size_t m = len_intro_marks_.back();
        len_intro_marks_.pop_back();
        while (len_intro_order_.size() > m) {
            len_intro_seen_.erase(len_intro_order_.back());
            len_intro_order_.pop_back();
        }
    }
    // Rebuild pending_len_intro_ cleanly from surviving string_terms_ whose length axioms
    // were either never flushed or flushed inside the popped scope (never resize a drained queue!).
    pending_len_intro_.clear();
    for (CCTerm* ct : string_terms_) {
        if (ct && ct->flat_term() && !is_string_const(ct->flat_term()) &&
            !is_len_intro_done(ct->flat_term())) {
            pending_len_intro_.push_back(ct);
        }
    }
    if (!pred_reg_marks_.empty()) {
        size_t m = pred_reg_marks_.back();
        pred_reg_marks_.pop_back();
        while (atom_to_pred_order_.size() > m) {
            atom_to_pred_.erase(atom_to_pred_order_.back());
            atom_to_pred_order_.pop_back();
        }
    }
    if (!reduced_global_marks_.empty()) {
        size_t m = reduced_global_marks_.back();
        reduced_global_marks_.pop_back();
        while (reduced_global_order_.size() > m) {
            reduced_global_.erase(reduced_global_order_.back());
            reduced_global_order_.pop_back();
        }
    }
    if (!lemma_seen_marks_.empty()) {
        size_t m = lemma_seen_marks_.back();
        lemma_seen_marks_.pop_back();
        while (lemma_seen_order_.size() > m) {
            lemma_seen_.erase(lemma_seen_order_.back());
            lemma_seen_order_.pop_back();
        }
    }
    if (!skolem_cache_marks_.empty()) {
        size_t m = skolem_cache_marks_.back();
        skolem_cache_marks_.pop_back();
        while (skolem_cache_order_.size() > m) {
            skolem_cache_.erase(skolem_cache_order_.back());
            skolem_cache_order_.pop_back();
        }
    }
    if (!skolem_parent_marks_.empty()) {
        size_t m = skolem_parent_marks_.back();
        skolem_parent_marks_.pop_back();
        while (skolem_parent_order_.size() > m) {
            skolem_parent_.erase(skolem_parent_order_.back());
            skolem_parent_order_.pop_back();
        }
    }
}

void StringState::backtrack_all() {
    active_preds_.clear();
    lit_pred_marks_.clear();
    active_memberships_.clear();
    lit_mem_marks_.clear();
    reduced_sat_.clear();
    reduced_sat_order_.clear();
    lit_reduced_sat_marks_.clear();
    suggested_terms_.clear();
    pending_conflict_ = nullptr;
    sent_lemma_ = false;
}

void StringState::on_set_literal(Literal lit) {
    lit_pred_marks_.push_back(active_preds_.size());
    lit_mem_marks_.push_back(active_memberships_.size());
    lit_reduced_sat_marks_.push_back(reduced_sat_order_.size());

    if (lit.is_null()) return;
    auto it = atom_to_pred_.find(lit.get_atom());
    if (it == atom_to_pred_.end()) return;

    const RegisteredPred& rp = it->second;
    const bool polarity = (lit == rp.pos_lit);
    active_preds_.push_back(ActivePred{lit, polarity, rp.cc_app, rp.term});

    if (rp.is_in_re && rp.term && rp.term->num_params() == 2) {
        CCTerm* str_cc = nullptr;
        if (rp.cc_app && rp.cc_app->num_args() >= 1) {
            str_cc = rp.cc_app->arg(0);
        } else {
            str_cc = cc_.get_cc_term(rp.term->param(0));
        }
        active_memberships_.push_back(ActiveMembership{
            lit, polarity, str_cc, rp.term->param(1), rp.cc_app, rp.term
        });
    }
}

void StringState::on_backtrack_literal(Literal /*lit*/) {
    if (!lit_pred_marks_.empty()) {
        active_preds_.resize(lit_pred_marks_.back());
        lit_pred_marks_.pop_back();
    }
    if (!lit_mem_marks_.empty()) {
        active_memberships_.resize(lit_mem_marks_.back());
        lit_mem_marks_.pop_back();
    }
    if (!lit_reduced_sat_marks_.empty()) {
        size_t m = lit_reduced_sat_marks_.back();
        lit_reduced_sat_marks_.pop_back();
        while (reduced_sat_order_.size() > m) {
            reduced_sat_.erase(reduced_sat_order_.back());
            reduced_sat_order_.pop_back();
        }
    }
    pending_conflict_ = nullptr;
}

void StringState::reset_check_state() {
    string_eqcs_.clear();
    eqc_info_.clear();
    normal_forms_.clear();
    simplified_this_check_.clear();
    hard_equations_.clear();
    pending_conflict_ = nullptr;
    sent_lemma_ = false;
}

void StringState::reset_check_sat_counters() {
    splits_used_ = 0;
    incomplete_ = false;
    suggested_terms_.clear();
    pending_conflict_ = nullptr;
    sent_lemma_ = false;
}

void StringState::suggest_decision_term(Term* bool_term) {
    if (!bool_term) return;
    if (suggested_terms_.size() >= 64) return;
    if (!suggested_terms_.empty() && suggested_terms_.back() == bool_term) return;
    suggested_terms_.push_back(bool_term);
}

Literal StringState::pop_suggestion() {
    while (!suggested_terms_.empty()) {
        Term* t = suggested_terms_.back();
        suggested_terms_.pop_back();
        if (!t) continue;
        Literal lit = clausifier_.find_literal(t);
        if (!lit.is_null() && engine_.is_undecided(lit)) {
            return lit;
        }
    }
    return Literal{};
}

void StringState::register_term(Term* t, CCTerm* cc_term) {
    if (!t || !cc_term) return;
    if (!registered_cc_ids_.insert(cc_term->id()).second) return;
    registered_cc_order_.push_back(cc_term->id());

    Sort* rs = t->sort()->real_sort();
    if (rs->is_string_sort()) {
        engine_.set_has_strings();
        string_terms_.push_back(cc_term);
        if (is_string_const(t)) {
            const_string_terms_.push_back(cc_term);
        } else if (!is_len_intro_done(t)) {
            pending_len_intro_.push_back(cc_term);
        }
    } else if (rs->is_reglan_sort()) {
        reglan_terms_.push_back(cc_term);
    }

    if (cc_term->is_app()) {
        CCAppTerm* app = cc_term->as_app();
        FunctionSymbol* fn = app->func();
        if (fn && !fn->is_uninterpreted()) {
            std::string_view nm = fn->name();
            if (nm == smtlib::STR_CONCAT) {
                concat_terms_.push_back(app);
            } else if (nm == smtlib::STR_LEN) {
                len_terms_.push_back(app);
            } else if (nm == smtlib::STR_TO_CODE) {
                code_terms_.push_back(app);
                extf_terms_.push_back(app);
            } else if (is_string_extf_name(nm)) {
                extf_terms_.push_back(app);
            }
        }
    }
}

void StringState::register_predicate(Literal pos_lit, CCAppTerm* cc_app, ApplicationTerm* term) {
    if (pos_lit.is_null() || !term) return;
    DPLLAtom* atom = pos_lit.get_atom();
    if (atom_to_pred_.find(atom) != atom_to_pred_.end()) return;

    std::string_view nm = term->function()->name();
    bool is_re = (nm == smtlib::STR_IN_RE || nm == smtlib::STR_IN_RE_LEGACY);
    atom_to_pred_.emplace(atom, RegisteredPred{pos_lit, cc_app, term, is_re});
    atom_to_pred_order_.push_back(atom);
}

bool StringState::is_len_intro_done(Term* t) const {
    return len_intro_seen_.find(t) != len_intro_seen_.end();
}

void StringState::mark_len_intro_done(Term* t) {
    if (t && len_intro_seen_.insert(t).second) {
        len_intro_order_.push_back(t);
    }
}

void StringState::rebuild_eqc_info() {
    string_eqcs_.clear();
    eqc_info_.clear();

    // 1. Discover all String equivalence classes from registered string terms & CC representatives.
    std::unordered_set<CCTerm*> seen_reps;
    auto add_rep = [&](CCTerm* t) {
        if (!t) return;
        CCTerm* r = t->rep();
        if (!r->sort()->real_sort()->is_string_sort()) return;
        if (seen_reps.insert(r).second) {
            string_eqcs_.push_back(r);
            EqcInfo& info = eqc_info_[r];
            info.rep = r;
            for (CCTerm* m : r->members) {
                if (is_string_const(m->flat_term())) {
                    if (!info.const_term) {
                        info.const_term = m;
                        info.inferred_const = m->flat_term();
                        info.inferred_const_base = m;
                    }
                }
                if (m->is_app()) {
                    CCAppTerm* app = m->as_app();
                    if (!app->func()->is_uninterpreted() &&
                        app->func()->name() == smtlib::STR_CONCAT) {
                        info.concat_terms.push_back(app);
                    }
                }
            }
        }
    };

    for (CCTerm* t : string_terms_) add_rep(t);
    for (CCTerm* r : cc_.representatives()) {
        if (r->sort()->real_sort()->is_string_sort()) add_rep(r);
    }

    // 2. Attach length terms (str.len m) to m->rep().
    for (CCAppTerm* lt : len_terms_) {
        if (lt->num_args() != 1) continue;
        CCTerm* arg = lt->arg(0);
        add_rep(arg);
        EqcInfo& info = eqc_info_[arg->rep()];
        if (!info.length_term) {
            info.length_term = lt;
            info.length_arg = arg;
        }
    }

    // 3. Attach code terms (str.to_code m) to m->rep().
    for (CCAppTerm* ct : code_terms_) {
        if (ct->num_args() != 1) continue;
        CCTerm* arg = ct->arg(0);
        add_rep(arg);
        EqcInfo& info = eqc_info_[arg->rep()];
        if (!info.code_term) {
            info.code_term = ct;
            info.code_arg = arg;
        }
    }

    // 4. Attach active regex memberships to str_term->rep().
    for (const ActiveMembership& am : active_memberships_) {
        if (!am.str_term) continue;
        add_rep(am.str_term);
        eqc_info_[am.str_term->rep()].memberships.push_back(am);
    }
}

EqcInfo* StringState::get_eqc_info(CCTerm* term_or_rep) {
    if (!term_or_rep) return nullptr;
    auto it = eqc_info_.find(term_or_rep->rep());
    return it == eqc_info_.end() ? nullptr : &it->second;
}

const EqcInfo* StringState::get_eqc_info(CCTerm* term_or_rep) const {
    if (!term_or_rep) return nullptr;
    auto it = eqc_info_.find(term_or_rep->rep());
    return it == eqc_info_.end() ? nullptr : &it->second;
}

CCTerm* StringState::rep_of(Term* t) const {
    if (!t) return nullptr;
    CCTerm* ct = cc_.get_cc_term(t);
    return ct ? ct->rep() : nullptr;
}

Term* StringState::get_const_eqc(CCTerm* t) const {
    if (!t) return nullptr;
    if (is_string_const(t->flat_term())) return t->flat_term();
    const EqcInfo* info = get_eqc_info(t);
    return info ? info->inferred_const : nullptr;
}

Term* StringState::explain_const_eqc(CCTerm* t, std::vector<Literal>& out_exp) const {
    if (!t) return nullptr;
    if (is_string_const(t->flat_term())) return t->flat_term();
    const EqcInfo* info = get_eqc_info(t);
    if (!info || !info->inferred_const) return nullptr;
    if (info->inferred_const_base && info->inferred_const_base != t) {
        explain_eq(t, info->inferred_const_base, out_exp);
    }
    for (Literal l : info->inferred_const_exp) {
        if (!l.is_null()) out_exp.push_back(l);
    }
    return info->inferred_const;
}

bool StringState::is_equal_empty(CCTerm* t) const {
    Term* c = get_const_eqc(t);
    return c && is_empty_string_const(c);
}

bool StringState::explain_empty(CCTerm* t, std::vector<Literal>& out_exp) const {
    if (!t) return false;
    if (is_empty_string_const(t->flat_term())) return true;
    const EqcInfo* info = get_eqc_info(t);
    if (!info || !info->inferred_const || !is_empty_string_const(info->inferred_const)) {
        return false;
    }
    if (info->inferred_const_base && info->inferred_const_base != t) {
        explain_eq(t, info->inferred_const_base, out_exp);
    }
    for (Literal l : info->inferred_const_exp) {
        if (!l.is_null()) out_exp.push_back(l);
    }
    return true;
}

void StringState::set_normal_form(CCTerm* rep, NormalForm nf) {
    if (!rep) return;
    normal_forms_[rep->rep()] = std::move(nf);
}

bool StringState::has_normal_form(CCTerm* term_or_rep) const {
    if (!term_or_rep) return false;
    return normal_forms_.find(term_or_rep->rep()) != normal_forms_.end();
}

const NormalForm* StringState::get_normal_form(CCTerm* term_or_rep) const {
    if (!term_or_rep) return nullptr;
    auto it = normal_forms_.find(term_or_rep->rep());
    return it == normal_forms_.end() ? nullptr : &it->second;
}

NormalForm* StringState::get_normal_form_mut(CCTerm* term_or_rep) {
    if (!term_or_rep) return nullptr;
    auto it = normal_forms_.find(term_or_rep->rep());
    return it == normal_forms_.end() ? nullptr : &it->second;
}

Term* StringState::get_normal_string(CCTerm* t, std::vector<Literal>& out_exp) {
    if (!t) return mk_empty_string();
    const NormalForm* nf = get_normal_form(t);
    if (!nf) return t->flat_term();
    if (nf->base && nf->base != t) {
        explain_eq(t, nf->base, out_exp);
    }
    for (Literal l : nf->exp) {
        if (!l.is_null()) out_exp.push_back(l);
    }
    if (nf->components.empty()) return mk_empty_string();
    return mk_concat(nf->components);
}

bool StringState::are_equal(CCTerm* a, CCTerm* b) const noexcept {
    if (!a || !b) return false;
    return a->rep() == b->rep();
}

bool StringState::are_equal(Term* a, Term* b) const {
    if (a == b) return true;
    if (!a || !b) return false;
    CCTerm* ca = cc_.get_cc_term(a);
    CCTerm* cb = cc_.get_cc_term(b);
    return ca && cb && ca->rep() == cb->rep();
}

bool StringState::are_disequal(CCTerm* a, CCTerm* b) const {
    if (!a || !b) return false;
    return cc_.are_disequal(a, b);
}

bool StringState::are_disequal(Term* a, Term* b) const {
    if (!a || !b || a == b) return false;
    if (is_string_const(a) && is_string_const(b)) {
        return a->as_const()->raw_string() != b->as_const()->raw_string();
    }
    CCTerm* ca = cc_.get_cc_term(a);
    CCTerm* cb = cc_.get_cc_term(b);
    return ca && cb && cc_.are_disequal(ca, cb);
}

void StringState::explain_eq(CCTerm* a, CCTerm* b, std::vector<Literal>& out) const {
    if (!a || !b || a == b) return;
    assert(a->rep() == b->rep());
    cc_.explain_eq(a, b, out);
}

bool StringState::explain_eq(Term* a, Term* b, std::vector<Literal>& out) const {
    if (a == b) return true;
    if (!a || !b) return false;
    CCTerm* ca = cc_.get_cc_term(a);
    CCTerm* cb = cc_.get_cc_term(b);
    if (!ca || !cb || ca->rep() != cb->rep()) return false;
    cc_.explain_eq(ca, cb, out);
    return true;
}

bool StringState::explain_diseq(CCTerm* a, CCTerm* b, std::vector<Literal>& out) const {
    if (!a || !b) return false;
    return cc_.explain_diseq(a, b, out);
}

bool StringState::explain_diseq(Term* a, Term* b, std::vector<Literal>& out) const {
    if (!a || !b || a == b) return false;
    if (is_string_const(a) && is_string_const(b)) {
        return a->as_const()->raw_string() != b->as_const()->raw_string();
    }
    CCTerm* ca = cc_.get_cc_term(a);
    CCTerm* cb = cc_.get_cc_term(b);
    if (!ca || !cb) return false;
    return cc_.explain_diseq(ca, cb, out);
}

std::vector<CClosure::DiseqEntry> StringState::active_string_diseqs() const {
    std::vector<CClosure::DiseqEntry> out;
    for (const auto& d : cc_.diseq_stack()) {
        if (d.a && d.b && d.a->sort()->real_sort()->is_string_sort()) {
            out.push_back(d);
        }
    }
    return out;
}

LenBounds StringState::get_len_bounds(CCTerm* str_term) const {
    LenBounds res;
    res.has_lb = true;
    res.lb = BigInt(0);
    if (!str_term) return res;

    // 1. If EQC is known equal to a constant, its length is exact.
    std::vector<Literal> cexp;
    if (Term* c = explain_const_eqc(str_term, cexp)) {
        BigInt clen(static_cast<int64_t>(utf8_codepoint_len(c->as_const()->raw_string())));
        res.has_lb = true;
        res.lb = clen;
        res.lb_reasons = cexp;
        res.has_ub = true;
        res.ub = clen;
        res.ub_reasons = std::move(cexp);
        if (const EqcInfo* info = get_eqc_info(str_term)) {
            res.len_term = info->length_term;
            res.len_arg = info->length_arg;
        }
        return res;
    }

    const EqcInfo* info = get_eqc_info(str_term);
    if (!info || !info->length_term) return res;

    res.len_term = info->length_term;
    res.len_arg = info->length_arg;

    std::vector<Literal> base_exp;
    if (info->length_arg && info->length_arg != str_term) {
        explain_eq(str_term, info->length_arg, base_exp);
    }

    CCTerm* lrep = info->length_term->rep();
    for (CCTerm* m : lrep->members) {
        Term* ft = m->flat_term();
        if (!ft) continue;

        // Constant integer in the length EQC
        if (ft->is_constant() && ft->sort()->real_sort()->is_int_sort()) {
            BigInt k = ft->as_const()->rational().numerator();
            std::vector<Literal> exp = base_exp;
            if (m != info->length_term) explain_eq(info->length_term, m, exp);
            if (!res.has_lb || k > res.lb) {
                res.has_lb = true;
                res.lb = k;
                res.lb_reasons = exp;
            }
            if (!res.has_ub || k < res.ub) {
                res.has_ub = true;
                res.ub = k;
                res.ub_reasons = std::move(exp);
            }
            continue;
        }

        // LinArSolve variable bounds with exact true Literal reasons
        LinVar* lv = linar_.find_base_var(ft);
        if (!lv) continue;

        if (lv->lower.is_finite() && !lv->lower_reason.is_null() && engine_.is_true(lv->lower_reason)) {
            const Rational& r = lv->lower.real();
            BigInt lb_val;
            if (lv->lower.eps() > 0) {
                lb_val = r.is_integral() ? (r.numerator() + BigInt(1)) : r.ceil().numerator();
            } else {
                lb_val = r.is_integral() ? r.numerator() : r.ceil().numerator();
            }
            if (!res.has_lb || lb_val > res.lb) {
                res.has_lb = true;
                res.lb = lb_val;
                res.lb_reasons = base_exp;
                if (m != info->length_term) explain_eq(info->length_term, m, res.lb_reasons);
                res.lb_reasons.push_back(lv->lower_reason);
            }
        }
        if (lv->upper.is_finite() && !lv->upper_reason.is_null() && engine_.is_true(lv->upper_reason)) {
            const Rational& r = lv->upper.real();
            BigInt ub_val;
            if (lv->upper.eps() < 0) {
                ub_val = r.is_integral() ? (r.numerator() - BigInt(1)) : r.floor().numerator();
            } else {
                ub_val = r.is_integral() ? r.numerator() : r.floor().numerator();
            }
            if (!res.has_ub || ub_val < res.ub) {
                res.has_ub = true;
                res.ub = ub_val;
                res.ub_reasons = base_exp;
                if (m != info->length_term) explain_eq(info->length_term, m, res.ub_reasons);
                res.ub_reasons.push_back(lv->upper_reason);
            }
        }
    }
    return res;
}

bool StringState::get_int_model_value(Term* int_term, BigInt& out) const {
    if (!int_term) return false;
    if (int_term->is_constant() && int_term->sort()->real_sort()->is_int_sort()) {
        out = int_term->as_const()->rational().numerator();
        return true;
    }
    if (linar_.has_var(int_term)) {
        Rational r = linar_.get_model_value(int_term);
        if (r.is_integral()) {
            out = r.numerator();
            return true;
        }
    }
    if (CCTerm* ct = cc_.get_cc_term(int_term)) {
        for (CCTerm* m : ct->rep()->members) {
            Term* ft = m->flat_term();
            if (!ft) continue;
            if (ft->is_constant() && ft->sort()->real_sort()->is_int_sort()) {
                out = ft->as_const()->rational().numerator();
                return true;
            }
            if (linar_.has_var(ft)) {
                Rational r = linar_.get_model_value(ft);
                if (r.is_integral()) {
                    out = r.numerator();
                    return true;
                }
            }
        }
    }
    return false;
}

bool StringState::get_len_model_value(CCTerm* str_term, BigInt& out) const {
    if (!str_term) return false;
    if (Term* c = get_const_eqc(str_term)) {
        out = BigInt(static_cast<int64_t>(utf8_codepoint_len(c->as_const()->raw_string())));
        return true;
    }
    const EqcInfo* info = get_eqc_info(str_term);
    if (info && info->length_term) {
        if (get_int_model_value(info->length_term->flat_term(), out)) {
            if (out.is_negative()) return false;
            return true;
        }
    }
    return false;
}

CCTerm* StringState::get_len_term(CCTerm* str_term) const {
    const EqcInfo* info = get_eqc_info(str_term);
    return info ? info->length_term : nullptr;
}

bool StringState::are_len_equal(CCTerm* a, CCTerm* b, std::vector<Literal>* out_exp) const {
    if (!a || !b) return false;
    if (are_equal(a, b)) {
        if (out_exp) explain_eq(a, b, *out_exp);
        return true;
    }
    std::vector<Literal> ca_exp, cb_exp;
    Term* ca = explain_const_eqc(a, ca_exp);
    Term* cb = explain_const_eqc(b, cb_exp);
    if (ca && cb) {
        if (utf8_codepoint_len(ca->as_const()->raw_string()) ==
            utf8_codepoint_len(cb->as_const()->raw_string())) {
            if (out_exp) {
                out_exp->insert(out_exp->end(), ca_exp.begin(), ca_exp.end());
                out_exp->insert(out_exp->end(), cb_exp.begin(), cb_exp.end());
            }
            return true;
        }
        return false;
    }

    const EqcInfo* ia = get_eqc_info(a);
    const EqcInfo* ib = get_eqc_info(b);
    if (ia && ib && ia->length_term && ib->length_term &&
        cc_.are_equal(ia->length_term, ib->length_term)) {
        if (out_exp) {
            if (ia->length_arg && ia->length_arg != a) explain_eq(a, ia->length_arg, *out_exp);
            if (ib->length_arg && ib->length_arg != b) explain_eq(b, ib->length_arg, *out_exp);
            explain_eq(ia->length_term, ib->length_term, *out_exp);
        }
        return true;
    }

    LenBounds ba = get_len_bounds(a);
    LenBounds bb = get_len_bounds(b);
    if (ba.has_lb && ba.has_ub && ba.lb == ba.ub &&
        bb.has_lb && bb.has_ub && bb.lb == bb.ub &&
        ba.lb == bb.lb) {
        if (out_exp) {
            out_exp->insert(out_exp->end(), ba.lb_reasons.begin(), ba.lb_reasons.end());
            out_exp->insert(out_exp->end(), ba.ub_reasons.begin(), ba.ub_reasons.end());
            out_exp->insert(out_exp->end(), bb.lb_reasons.begin(), bb.lb_reasons.end());
            out_exp->insert(out_exp->end(), bb.ub_reasons.begin(), bb.ub_reasons.end());
        }
        return true;
    }
    return false;
}

bool StringState::are_len_disequal(CCTerm* a, CCTerm* b, std::vector<Literal>* out_exp) const {
    if (!a || !b || are_equal(a, b)) return false;

    LenBounds ba = get_len_bounds(a);
    LenBounds bb = get_len_bounds(b);
    if (ba.has_ub && bb.has_lb && ba.ub < bb.lb) {
        if (out_exp) {
            out_exp->insert(out_exp->end(), ba.ub_reasons.begin(), ba.ub_reasons.end());
            out_exp->insert(out_exp->end(), bb.lb_reasons.begin(), bb.lb_reasons.end());
        }
        return true;
    }
    if (bb.has_ub && ba.has_lb && bb.ub < ba.lb) {
        if (out_exp) {
            out_exp->insert(out_exp->end(), bb.ub_reasons.begin(), bb.ub_reasons.end());
            out_exp->insert(out_exp->end(), ba.lb_reasons.begin(), ba.lb_reasons.end());
        }
        return true;
    }

    const EqcInfo* ia = get_eqc_info(a);
    const EqcInfo* ib = get_eqc_info(b);
    if (ia && ib && ia->length_term && ib->length_term &&
        cc_.are_disequal(ia->length_term, ib->length_term)) {
        if (out_exp) {
            if (ia->length_arg && ia->length_arg != a) explain_eq(a, ia->length_arg, *out_exp);
            if (ib->length_arg && ib->length_arg != b) explain_eq(b, ib->length_arg, *out_exp);
            explain_diseq(ia->length_term, ib->length_term, *out_exp);
        }
        return true;
    }

    // Check CC disequality between one side's length term and the other side's constant length.
    auto check_var_vs_const_deq = [&](CCTerm* v, const EqcInfo* iv, CCTerm* c) -> bool {
        if (!iv || !iv->length_term) return false;
        std::vector<Literal> cexp;
        Term* cc_str = explain_const_eqc(c, cexp);
        if (!cc_str) return false;
        int64_t clen = static_cast<int64_t>(utf8_codepoint_len(cc_str->as_const()->raw_string()));
        Term* clen_t = th_.numeral(clen, int_sort());
        CCTerm* clen_cc = cc_.get_cc_term(clen_t);
        if (!clen_cc || !cc_.are_disequal(iv->length_term, clen_cc)) return false;
        if (out_exp) {
            if (iv->length_arg && iv->length_arg != v) explain_eq(v, iv->length_arg, *out_exp);
            out_exp->insert(out_exp->end(), cexp.begin(), cexp.end());
            explain_diseq(iv->length_term, clen_cc, *out_exp);
        }
        return true;
    };
    if (check_var_vs_const_deq(a, ia, b)) return true;
    if (check_var_vs_const_deq(b, ib, a)) return true;
    return false;
}

Clause* StringState::emit_conflict(const std::vector<Literal>& true_reasons) {
    std::vector<Literal> filtered;
    filtered.reserve(true_reasons.size());
    Literal tlit = clausifier_.find_literal(th_.true_term());
    for (Literal r : true_reasons) {
        if (r.is_null() || r == tlit) continue;
        assert(engine_.is_true(r));
        filtered.push_back(r);
    }
    Clause* c = cc_.make_conflict_from_reasons(
        filtered, engine_.own_annotation<TautologyAnnotation>("stringConflict"));
    pending_conflict_ = c;
    return c;
}

void StringState::emit_guarded_concl(const std::vector<Literal>& neg_exp, Term* concl) {
    if (!concl) return;
    while (concl->is_annotated()) concl = concl->as_annot()->subterm();
    if (concl == th_.true_term()) return;

    const auto* ann = engine_.own_annotation<TautologyAnnotation>("stringLemma");
    Literal tlit = clausifier_.find_literal(th_.true_term());
    Literal flit = clausifier_.find_literal(th_.false_term());

    if (concl == th_.false_term()) {
        engine_.add_formula_clause(neg_exp, ann);
        return;
    }

    if (concl->is_application() && !concl->as_app()->function()->is_uninterpreted()) {
        auto* app = concl->as_app();
        std::string_view nm = app->function()->name();
        if (nm == smtlib::AND) {
            for (Term* sub : app->parameters()) {
                emit_guarded_concl(neg_exp, sub);
                if (engine_.is_unsat()) return;
            }
            return;
        }
        if (nm == smtlib::OR || nm == smtlib::IMPLIES) {
            std::vector<Term*> disjuncts;
            std::vector<Term*> stk{concl};
            while (!stk.empty()) {
                Term* cur = stk.back();
                stk.pop_back();
                while (cur && cur->is_annotated()) cur = cur->as_annot()->subterm();
                if (!cur) continue;
                if (cur->is_application() && !cur->as_app()->function()->is_uninterpreted()) {
                    auto* ca = cur->as_app();
                    std::string_view cnm = ca->function()->name();
                    if (cnm == smtlib::OR) {
                        for (size_t i = ca->num_params(); i-- > 0;) stk.push_back(ca->param(i));
                        continue;
                    }
                    if (cnm == smtlib::IMPLIES && ca->num_params() >= 2) {
                        stk.push_back(ca->param(ca->num_params() - 1));
                        for (size_t i = ca->num_params() - 1; i-- > 0;) {
                            stk.push_back(th_.mk_not(ca->param(i)));
                        }
                        continue;
                    }
                }
                disjuncts.push_back(cur);
            }
            std::vector<Literal> cl = neg_exp;
            cl.reserve(neg_exp.size() + disjuncts.size());
            for (Term* d : disjuncts) {
                Literal dl = clausifier_.to_literal(d, nullptr);
                if (dl.is_null() || dl == tlit) return; // tautology
                if (dl == flit) continue;
                cl.push_back(dl);
            }
            engine_.add_formula_clause(std::move(cl), ann);
            return;
        }
    }

    Literal clit = clausifier_.to_literal(concl, nullptr);
    if (clit.is_null() || clit == tlit) return;
    std::vector<Literal> cl = neg_exp;
    if (clit != flit) cl.push_back(clit);
    engine_.add_formula_clause(std::move(cl), ann);
}

bool StringState::emit_lemma(const std::vector<Literal>& exp, Term* concl, bool is_split) {
    if (!concl) return false;
    while (concl->is_annotated()) concl = concl->as_annot()->subterm();
    if (concl == th_.true_term()) return false;

    Literal tlit = clausifier_.find_literal(th_.true_term());

    std::vector<Literal> clean_exp;
    clean_exp.reserve(exp.size());
    std::vector<uintptr_t> key_exp;
    key_exp.reserve(exp.size());
    for (Literal l : exp) {
        if (l.is_null() || l == tlit) continue;
        assert(engine_.is_true(l));
        clean_exp.push_back(l);
        key_exp.push_back(l.raw());
    }
    std::sort(key_exp.begin(), key_exp.end());
    key_exp.erase(std::unique(key_exp.begin(), key_exp.end()), key_exp.end());

    LemmaKey key{concl, std::move(key_exp)};
    if (lemma_seen_.find(key) != lemma_seen_.end()) {
        return false;
    }

    if (is_split && config_.split_limit >= 0 && splits_used_ >= config_.split_limit) {
        incomplete_ = true;
        return false;
    }

    lemma_seen_.insert(key);
    lemma_seen_order_.push_back(std::move(key));

    const size_t atoms_before = engine_.all_atoms().size();
    const size_t trail_before = engine_.trail().size();
    const bool conflict_before = engine_.has_conflict() || engine_.is_unsat();

    // Suspend user-level StringRewriter during internal theory lemma clausification
    // so axioms like `(>= (str.len x) 0)` and `(= (<= (str.len x) 0) (= x ""))`
    // are never rewritten away to `true` before reaching LinArSolve!
    struct SkipRewriteGuard {
        Clausifier& c;
        bool prev;
        explicit SkipRewriteGuard(Clausifier& cl) : c(cl), prev(cl.skip_string_rewrite()) {
            c.set_skip_string_rewrite(true);
        }
        ~SkipRewriteGuard() { c.set_skip_string_rewrite(prev); }
    } skip_guard(clausifier_);

    if (clean_exp.empty()) {
        clausifier_.add_formula(concl, nullptr);
    } else {
        std::vector<Literal> neg_exp;
        neg_exp.reserve(clean_exp.size());
        std::unordered_set<Literal, LiteralHash> seen;
        for (Literal l : clean_exp) {
            Literal nl = l.negate();
            if (seen.insert(nl).second) neg_exp.push_back(nl);
        }
        emit_guarded_concl(neg_exp, concl);
    }

    const bool progress =
        (engine_.all_atoms().size() != atoms_before) ||
        (engine_.trail().size() != trail_before) ||
        (!conflict_before && (engine_.has_conflict() || engine_.is_unsat()));

    if (progress) {
        if (is_split) ++splits_used_;
        sent_lemma_ = true;
    }
    return progress;
}

Term* StringState::get_or_create_skolem(std::string_view tag,
                                        std::span<Term* const> key_args,
                                        Sort* sort) {
    SkolemKey key;
    key.tag = std::string(tag);
    key.args.assign(key_args.begin(), key_args.end());
    key.sort = sort ? sort->real_sort() : nullptr;

    if (auto it = skolem_cache_.find(key); it != skolem_cache_.end()) {
        return it->second;
    }
    std::string prefix = "@str_sk_" + key.tag + "." + std::to_string(skolem_counter_++);
    FunctionSymbol* fn = th_.get_or_create_fresh_aux_fun(prefix, {}, key.sort);
    Term* sk = th_.term(fn);
    skolem_cache_.emplace(key, sk);
    skolem_cache_order_.push_back(std::move(key));
    return sk;
}

Term* StringState::make_fresh_skolem(std::string_view prefix, Sort* sort) {
    std::string name = "@str_sk_" + std::string(prefix) + "." + std::to_string(skolem_counter_++);
    FunctionSymbol* fn = th_.get_or_create_fresh_aux_fun(name, {}, sort->real_sort());
    return th_.term(fn);
}

void StringState::register_skolem_parent(Term* sk, CCTerm* parent_rep) {
    if (!sk || !parent_rep || !parent_rep->flat_term()) return;
    if (skolem_parent_.find(sk) == skolem_parent_.end()) {
        skolem_parent_[sk] = parent_rep->flat_term();
        skolem_parent_order_.push_back(sk);
    }
}

bool StringState::is_skolem_ancestor(CCTerm* anc, CCTerm* desc) const {
    if (!anc || !desc) return false;
    CCTerm* anc_rep = anc->rep();
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> visited;
    std::vector<Term*> stack;
    for (CCTerm* m : desc->rep()->members) {
        if (m->flat_term()) stack.push_back(m->flat_term());
    }
    while (!stack.empty()) {
        Term* cur = stack.back();
        stack.pop_back();
        if (!cur || !visited.insert(cur).second) continue;
        auto it = skolem_parent_.find(cur);
        if (it == skolem_parent_.end()) continue;
        Term* p = it->second;
        if (CCTerm* pct = cc_.get_cc_term(p)) {
            if (pct->rep() == anc_rep) return true;
            for (CCTerm* pm : pct->rep()->members) {
                if (pm->flat_term() && !visited.count(pm->flat_term())) {
                    stack.push_back(pm->flat_term());
                }
            }
        } else {
            stack.push_back(p);
        }
    }
    return false;
}

uint32_t StringState::skolem_depth(CCTerm* t) const {
    if (!t) return 0;
    uint32_t best = 0;
    for (CCTerm* m : t->rep()->members) {
        Term* cur = m->flat_term();
        uint32_t d = 0;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
        while (cur && seen.insert(cur).second) {
            auto it = skolem_parent_.find(cur);
            if (it == skolem_parent_.end()) break;
            ++d;
            cur = it->second;
        }
        if (d > best) best = d;
    }
    return best;
}

Term* StringState::pred_red_key(const ActivePred& ap) {
    if (!ap.term) return nullptr;
    std::string_view nm = ap.term->function()->name();
    const bool is_in_re = (nm == smtlib::STR_IN_RE || nm == smtlib::STR_IN_RE_LEGACY);
    const bool is_const_fix =
        (nm == smtlib::STR_PREFIXOF || nm == smtlib::STR_SUFFIXOF) &&
        ap.term->num_params() == 2 &&
        is_string_const(ap.term->param(0));
    if (is_in_re || nm == smtlib::STR_CONTAINS || is_const_fix) {
        return ap.polarity ? static_cast<Term*>(ap.term) : th_.mk_not(ap.term);
    }
    return ap.term;
}

Term* StringState::mem_red_key(const ActiveMembership& m) {
    if (!m.term) return nullptr;
    return m.polarity ? static_cast<Term*>(m.term) : th_.mk_not(m.term);
}

bool StringState::is_reduced_global(Term* t) const {
    return t && reduced_global_.find(t) != reduced_global_.end();
}

void StringState::mark_reduced_global(Term* t) {
    if (t && reduced_global_.insert(t).second) {
        reduced_global_order_.push_back(t);
    }
}

bool StringState::is_reduced_sat(Term* t) const {
    return t && reduced_sat_.find(t) != reduced_sat_.end();
}

void StringState::mark_reduced_sat(Term* t) {
    if (t && reduced_sat_.insert(t).second) {
        reduced_sat_order_.push_back(t);
    }
}

bool StringState::is_simplified_this_check(Term* t) const {
    return t && simplified_this_check_.find(t) != simplified_this_check_.end();
}

void StringState::mark_simplified_this_check(Term* t) {
    if (t) simplified_this_check_.insert(t);
}

void StringState::record_hard_equation(WordEquation eq) {
    hard_equations_.push_back(std::move(eq));
}

// ============================================================================
// SMT-LIB Term Construction Helpers
// ============================================================================

Sort* StringState::string_sort() const { return th_.get_string_sort(); }
Sort* StringState::reglan_sort() const { return th_.get_reglan_sort(); }
Sort* StringState::int_sort() const {
    if (th_.int_sort()) return th_.int_sort();
    return th_.get_sort(smtlib::INT);
}

Term* StringState::mk_empty_string() { return th_.string_lit(""); }
Term* StringState::mk_string_const_utf8(std::string_view utf8) { return th_.string_lit(utf8); }
Term* StringState::mk_int(int64_t v) { return th_.numeral(v, int_sort()); }
Term* StringState::mk_int(const BigInt& v) { return th_.numeral(v, int_sort()); }

FunctionSymbol* StringState::get_or_declare_int_op(std::string_view name, size_t arity, Sort* ret_sort) {
    Sort* is = int_sort();
    std::vector<Sort*> ps(arity, is);
    if (FunctionSymbol* fn = th_.get_function(name, ps)) return fn;
    uint32_t flags = FunctionSymbol::INTERNAL;
    if (name == smtlib::PLUS || name == smtlib::MINUS || name == smtlib::MUL) {
        flags |= FunctionSymbol::LEFTASSOC;
    } else if (name == smtlib::LEQ || name == smtlib::LT || name == smtlib::GEQ || name == smtlib::GT) {
        flags |= FunctionSymbol::CHAINABLE;
    }
    return th_.declare_internal_function(name, ps, ret_sort, flags);
}

Term* StringState::mk_len(Term* s) {
    if (is_string_const(s)) {
        return mk_int(static_cast<int64_t>(utf8_codepoint_len(s->as_const()->raw_string())));
    }
    Sort* p1[1] = {string_sort()};
    FunctionSymbol* fn = th_.get_function(smtlib::STR_LEN, p1);
    return th_.term(fn, s);
}

Term* StringState::mk_concat(std::span<Term* const> parts) {
    if (parts.empty()) return mk_empty_string();
    if (parts.size() == 1) return parts[0] ? parts[0] : mk_empty_string();
    std::vector<Term*> non_empty;
    non_empty.reserve(parts.size());
    Term* single_pending = nullptr;
    std::string pending_const;
    bool has_merged_pending = false;
    auto flush_pending = [&]() {
        if (has_merged_pending) {
            non_empty.push_back(th_.string_lit(pending_const));
            pending_const.clear();
            has_merged_pending = false;
            single_pending = nullptr;
        } else if (single_pending) {
            non_empty.push_back(single_pending);
            single_pending = nullptr;
        }
    };
    for (Term* p : parts) {
        if (!p || is_empty_string_const(p)) continue;
        if (is_string_const(p)) {
            if (!single_pending && !has_merged_pending) {
                single_pending = p;
            } else {
                if (!has_merged_pending) {
                    pending_const.assign(single_pending->as_const()->raw_string());
                    has_merged_pending = true;
                    single_pending = nullptr;
                }
                pending_const.append(p->as_const()->raw_string());
            }
        } else {
            flush_pending();
            non_empty.push_back(p);
        }
    }
    flush_pending();
    if (non_empty.empty()) return mk_empty_string();
    if (non_empty.size() == 1) return non_empty[0];
    Sort* s2[2] = {string_sort(), string_sort()};
    FunctionSymbol* fn = th_.get_function(smtlib::STR_CONCAT, s2);
    return th_.term(fn, non_empty);
}

Term* StringState::mk_concat(Term* a, Term* b) {
    Term* arr[2] = {a, b};
    return mk_concat(arr);
}

Term* StringState::mk_to_code(Term* s) {
    Sort* p1[1] = {string_sort()};
    FunctionSymbol* fn = th_.get_function(smtlib::STR_TO_CODE, p1);
    return th_.term(fn, s);
}

Term* StringState::mk_in_re(Term* s, Term* r) {
    Sort* p2[2] = {string_sort(), reglan_sort()};
    FunctionSymbol* fn = th_.get_function(smtlib::STR_IN_RE, p2);
    return th_.term(fn, s, r);
}

Term* StringState::mk_contains(Term* s, Term* t) {
    Sort* p2[2] = {string_sort(), string_sort()};
    FunctionSymbol* fn = th_.get_function(smtlib::STR_CONTAINS, p2);
    return th_.term(fn, s, t);
}

Term* StringState::mk_prefixof(Term* p, Term* s) {
    Sort* p2[2] = {string_sort(), string_sort()};
    FunctionSymbol* fn = th_.get_function(smtlib::STR_PREFIXOF, p2);
    return th_.term(fn, p, s);
}

Term* StringState::mk_suffixof(Term* p, Term* s) {
    Sort* p2[2] = {string_sort(), string_sort()};
    FunctionSymbol* fn = th_.get_function(smtlib::STR_SUFFIXOF, p2);
    return th_.term(fn, p, s);
}

Term* StringState::mk_int_add(std::span<Term* const> args) {
    if (args.empty()) return mk_int(0);
    if (args.size() == 1) return args[0];
    FunctionSymbol* fn = get_or_declare_int_op(smtlib::PLUS, 2, int_sort());
    return th_.term(fn, args);
}

Term* StringState::mk_int_add(Term* a, Term* b) {
    Term* arr[2] = {a, b};
    return mk_int_add(arr);
}

Term* StringState::mk_int_sub(Term* a, Term* b) {
    FunctionSymbol* fn = get_or_declare_int_op(smtlib::MINUS, 2, int_sort());
    return th_.term(fn, a, b);
}

Term* StringState::mk_int_mul(Term* a, Term* b) {
    FunctionSymbol* fn = get_or_declare_int_op(smtlib::MUL, 2, int_sort());
    return th_.term(fn, a, b);
}

Term* StringState::mk_int_le(Term* a, Term* b) {
    FunctionSymbol* fn = get_or_declare_int_op(smtlib::LEQ, 2, th_.bool_sort());
    return th_.term(fn, a, b);
}

Term* StringState::mk_int_lt(Term* a, Term* b) {
    FunctionSymbol* fn = get_or_declare_int_op(smtlib::LT, 2, th_.bool_sort());
    return th_.term(fn, a, b);
}

Term* StringState::mk_int_ge(Term* a, Term* b) {
    FunctionSymbol* fn = get_or_declare_int_op(smtlib::GEQ, 2, th_.bool_sort());
    return th_.term(fn, a, b);
}

Term* StringState::mk_int_gt(Term* a, Term* b) {
    FunctionSymbol* fn = get_or_declare_int_op(smtlib::GT, 2, th_.bool_sort());
    return th_.term(fn, a, b);
}

bool StringState::is_string_const(const Term* t) noexcept {
    return t && t->is_constant() && t->as_const()->is_string();
}

bool StringState::is_empty_string_const(const Term* t) noexcept {
    return is_string_const(t) && t->as_const()->raw_string().empty();
}

size_t StringState::utf8_codepoint_len(std::string_view utf8) noexcept {
    // Fast zero-allocation UTF-8 codepoint count matching decode_utf8_one() identically.
    const size_t n = utf8.size();
    const auto* data = reinterpret_cast<const uint8_t*>(utf8.data());
    size_t i = 0;
    // Fast ASCII prefix scan (auto-vectorized on arm64/x86_64).
    uint8_t hi_bits = 0;
    for (; i < n; ++i) hi_bits |= data[i];
    if ((hi_bits & 0x80u) == 0u) return n;

    size_t count = 0;
    size_t pos = 0;
    while (pos < n) {
        const uint8_t b0 = data[pos];
        if (b0 < 0x80u) {
            ++pos;
        } else if ((b0 & 0xE0u) == 0xC0u && pos + 1 < n && (data[pos + 1] & 0xC0u) == 0x80u &&
                   ((static_cast<uint32_t>(b0 & 0x1Fu) << 6) | (data[pos + 1] & 0x3Fu)) >= 0x80u) {
            pos += 2;
        } else if ((b0 & 0xF0u) == 0xE0u && pos + 2 < n &&
                   (data[pos + 1] & 0xC0u) == 0x80u && (data[pos + 2] & 0xC0u) == 0x80u &&
                   ((static_cast<uint32_t>(b0 & 0x0Fu) << 12) |
                    (static_cast<uint32_t>(data[pos + 1] & 0x3Fu) << 6) |
                    (data[pos + 2] & 0x3Fu)) >= 0x800u) {
            pos += 3;
        } else if ((b0 & 0xF8u) == 0xF0u && pos + 3 < n &&
                   (data[pos + 1] & 0xC0u) == 0x80u && (data[pos + 2] & 0xC0u) == 0x80u &&
                   (data[pos + 3] & 0xC0u) == 0x80u) {
            uint32_t cp = (static_cast<uint32_t>(b0 & 0x07u) << 18) |
                          (static_cast<uint32_t>(data[pos + 1] & 0x3Fu) << 12) |
                          (static_cast<uint32_t>(data[pos + 2] & 0x3Fu) << 6) |
                          (data[pos + 3] & 0x3Fu);
            if (cp >= 0x10000u && cp <= kMaxCodePoint) pos += 4;
            else ++pos;
        } else {
            ++pos;
        }
        ++count;
    }
    return count;
}

bool StringState::is_string_predicate_name(std::string_view nm) noexcept {
    return nm == smtlib::STR_IN_RE || nm == smtlib::STR_IN_RE_LEGACY ||
           nm == smtlib::STR_CONTAINS || nm == smtlib::STR_PREFIXOF ||
           nm == smtlib::STR_SUFFIXOF || nm == smtlib::STR_LT ||
           nm == smtlib::STR_LEQ || nm == smtlib::STR_IS_DIGIT;
}

bool StringState::is_string_extf_name(std::string_view nm) noexcept {
    return nm == smtlib::STR_AT || nm == smtlib::STR_SUBSTR ||
           nm == smtlib::STR_INDEXOF || nm == smtlib::STR_REPLACE ||
           nm == smtlib::STR_REPLACE_ALL || nm == smtlib::STR_REPLACE_RE ||
           nm == smtlib::STR_REPLACE_RE_ALL || nm == smtlib::STR_TO_CODE ||
           nm == smtlib::STR_FROM_CODE || nm == smtlib::STR_TO_INT ||
           nm == smtlib::STR_TO_INT_LEGACY || nm == smtlib::STR_FROM_INT ||
           nm == smtlib::STR_FROM_INT_LEGACY;
}

bool StringState::is_string_or_regex_op_name(std::string_view nm) noexcept {
    return nm == smtlib::STR_CONCAT || nm == smtlib::STR_LEN ||
           nm == smtlib::STR_TO_RE || nm == smtlib::STR_TO_RE_LEGACY ||
           is_string_predicate_name(nm) || is_string_extf_name(nm) ||
           nm == smtlib::RE_NONE || nm == smtlib::RE_NOSTR_LEGACY ||
           nm == smtlib::RE_ALL || nm == smtlib::RE_ALLCHAR ||
           nm == smtlib::RE_CONCAT || nm == smtlib::RE_UNION ||
           nm == smtlib::RE_INTER || nm == smtlib::RE_DIFF ||
           nm == smtlib::RE_STAR || nm == smtlib::RE_PLUS ||
           nm == smtlib::RE_OPT || nm == smtlib::RE_COMP ||
           nm == smtlib::RE_RANGE || nm == smtlib::RE_POWER ||
           nm == smtlib::RE_LOOP;
}

} // namespace helix::strings
