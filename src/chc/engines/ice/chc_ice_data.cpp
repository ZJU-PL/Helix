#include "chc/engines/ice/chc_ice_internal.hpp"

#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "theory/strings/unicode_string.hpp"

#include <algorithm>
#include <cmath>
#include <deque>
#include <queue>
#include <unordered_set>

namespace helix::chc::ice_detail {

// =========================================================================
// Ground Value Canonicalization
// =========================================================================

bool extract_ground_rational(const Term* t, Rational& out) {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    if (!t) return false;
    if (t->is_constant()) {
        const auto* c = t->as_const();
        if (c->is_numeral() || c->is_decimal() || c->const_kind() == ConstantKind::RationalVal) {
            out = c->rational();
            return out.is_rational();
        }
        return false;
    }
    if (!t->is_application()) return false;
    const auto* app = t->as_app();
    std::string_view fn = app->function()->name();
    auto ps = app->parameters();
    if (fn == smtlib::MINUS && ps.size() == 1) {
        Rational a;
        if (!extract_ground_rational(ps[0], a)) return false;
        out = -a;
        return true;
    }
    if (fn == smtlib::MINUS && ps.size() >= 2) {
        Rational acc;
        if (!extract_ground_rational(ps[0], acc)) return false;
        for (size_t i = 1; i < ps.size(); ++i) {
            Rational v;
            if (!extract_ground_rational(ps[i], v)) return false;
            acc = acc - v;
        }
        out = acc;
        return true;
    }
    if (fn == smtlib::PLUS && !ps.empty()) {
        Rational acc = Rational::zero();
        for (Term* p : ps) {
            Rational v;
            if (!extract_ground_rational(p, v)) return false;
            acc = acc + v;
        }
        out = acc;
        return true;
    }
    if (fn == smtlib::MUL && !ps.empty()) {
        Rational acc = Rational::one();
        for (Term* p : ps) {
            Rational v;
            if (!extract_ground_rational(p, v)) return false;
            acc = acc * v;
        }
        out = acc;
        return true;
    }
    if (fn == smtlib::DIVIDE && ps.size() == 2) {
        Rational a, b;
        if (!extract_ground_rational(ps[0], a) || !extract_ground_rational(ps[1], b) || b.is_zero()) {
            return false;
        }
        out = a / b;
        return true;
    }
    if (fn == smtlib::TO_REAL && ps.size() == 1) {
        return extract_ground_rational(ps[0], out);
    }
    if (fn == smtlib::TO_INT && ps.size() == 1) {
        Rational a;
        if (!extract_ground_rational(ps[0], a)) return false;
        out = a.floor();
        return true;
    }
    if (fn == smtlib::ABS && ps.size() == 1) {
        Rational a;
        if (!extract_ground_rational(ps[0], a)) return false;
        out = a.abs();
        return true;
    }
    if (fn == smtlib::DIV && ps.size() == 2) {
        Rational a, b;
        if (!extract_ground_rational(ps[0], a) || !extract_ground_rational(ps[1], b) ||
            !a.is_integral() || !b.is_integral() || b.is_zero()) {
            return false;
        }
        out = Rational::value_of(BigInt::smt_div(a.numerator(), b.numerator()));
        return true;
    }
    if (fn == smtlib::MOD && ps.size() == 2) {
        Rational a, b;
        if (!extract_ground_rational(ps[0], a) || !extract_ground_rational(ps[1], b) ||
            !a.is_integral() || !b.is_integral() || b.is_zero()) {
            return false;
        }
        out = Rational::value_of(BigInt::smt_mod(a.numerator(), b.numerator()));
        return true;
    }
    return false;
}

Term* mk_numeric_const(Theory& th, const Rational& r, Sort* sort) {
    Sort* rs = sort ? sort->real_sort() : th.int_sort();
    if (rs->is_int_sort()) {
        if (!r.is_integral()) return nullptr;
        if (!r.is_negative()) {
            return th.numeral(r.numerator(), rs);
        }
        return th.constant(r, rs);
    }
    if (rs->is_real_sort()) {
        return th.constant(r, rs);
    }
    return nullptr;
}

Term* canonicalize_ground_val(Theory& th, Term* raw, Sort* expected_sort) {
    if (!raw || !expected_sort) return nullptr;
    raw = strip_annotations(raw);
    if (!raw || !raw->free_vars().empty() || term_has_leaked_aux_symbol(raw)) {
        return nullptr;
    }
    Sort* rs = expected_sort->real_sort();
    if (!raw->sort()->real_sort()->equals_sort(rs)) {
        return nullptr;
    }
    if (rs->is_bool_sort()) {
        Term* s = simplify_chc_term(th, raw);
        if (s == th.true_term() || s == th.false_term()) return s;
        return nullptr;
    }
    if (rs->is_int_sort()) {
        Rational r;
        if (!extract_ground_rational(raw, r) || !r.is_integral()) return nullptr;
        return mk_numeric_const(th, r, rs);
    }
    if (rs->is_real_sort()) {
        Rational r;
        if (!extract_ground_rational(raw, r)) return nullptr;
        return mk_numeric_const(th, r, rs);
    }
    if (rs->is_string_sort()) {
        if (!raw->is_constant() || !raw->as_const()->is_string()) return nullptr;
        const auto u = strings::from_utf8(raw->as_const()->raw_string());
        return th.string_lit(strings::to_utf8(u));
    }
    if (rs->is_datatype_sort()) {
        if (!raw->is_application()) return nullptr;
        auto* app = raw->as_app();
        FunctionSymbol* fn = app->function();
        if (!fn->is_constructor()) return nullptr;
        auto ps = app->parameters();
        auto p_sorts = fn->param_sorts();
        if (ps.size() != p_sorts.size()) return nullptr;
        std::vector<Term*> cargs;
        cargs.reserve(ps.size());
        for (size_t i = 0; i < ps.size(); ++i) {
            Term* ca = canonicalize_ground_val(th, ps[i], p_sorts[i]);
            if (!ca) return nullptr;
            cargs.push_back(ca);
        }
        return th.term(fn, cargs);
    }
    return nullptr;
}

// =========================================================================
// IceData Implementation
// =========================================================================

IceData::IceData(uint32_t num_rels)
    : pos_by_rel_(num_rels),
      neg_by_rel_(num_rels),
      unc_by_rel_(num_rels) {}

SampleId IceData::intern_sample(uint32_t rel_id, std::vector<Term*> vals) {
    SampleKey key{rel_id, std::move(vals)};
    if (auto it = sample_intern_.find(key); it != sample_intern_.end()) {
        return it->second;
    }
    SampleId id = static_cast<SampleId>(samples_.size());
    samples_.push_back(IceSample{id, rel_id, key.vals});
    classes_.push_back(SampleClass::Unclassified);
    sample_to_cstrs_.emplace_back();
    in_unc_list_.push_back(0);
    sample_intern_.emplace(std::move(key), id);
    return id;
}

bool IceData::stage_class(SampleId sid, SampleClass cls) {
    if (sid >= classes_.size() || cls == SampleClass::Unclassified) return true;
    if (classes_[sid] == cls) return true;
    if (classes_[sid] != SampleClass::Unclassified) {
        unsat_ = true;
        return false;
    }
    staged_.emplace_back(sid, cls);
    return true;
}

void IceData::tautologize_cstr(uint32_t cid) {
    if (cid >= constraints_.size() || constraints_[cid].tautology) return;
    constraints_[cid].tautology = true;
    constraints_[cid].lhs.clear();
    constraints_[cid].rhs = INVALID_SAMPLE;
}

bool IceData::add_ground_rule(uint32_t clause_id,
                              const std::vector<SampleId>& body_samples,
                              SampleId head_sample,
                              std::vector<SampleId>* out_new_cstr_samples) {
    // Always record concrete rule for CEX proof reconstruction (avoid exact duplicate of last few).
    bool dup_rule = false;
    const size_t check_tail = std::min<size_t>(ground_rules_.size(), 16u);
    for (size_t i = ground_rules_.size(); i-- > ground_rules_.size() - check_tail;) {
        const auto& gr = ground_rules_[i];
        if (gr.clause_id == clause_id && gr.head_sample == head_sample &&
            gr.body_samples == body_samples) {
            dup_rule = true;
            break;
        }
    }
    if (!dup_rule) {
        ground_rules_.push_back(GroundRule{clause_id, body_samples, head_sample});
    }

    if (unsat_) return false;

    // Simplify against currently known classifications
    SampleId eff_rhs = head_sample;
    if (eff_rhs != INVALID_SAMPLE) {
        if (classes_[eff_rhs] == SampleClass::Positive) return false; // Tautology
        if (classes_[eff_rhs] == SampleClass::Negative) eff_rhs = INVALID_SAMPLE;
    }

    std::vector<SampleId> lhs;
    lhs.reserve(body_samples.size());
    for (SampleId bs : body_samples) {
        if (classes_[bs] == SampleClass::Negative) return false; // Tautology
        if (classes_[bs] == SampleClass::Positive) continue;
        if (bs == eff_rhs) return false; // Tautology (A /\ ... => A)
        if (std::find(lhs.begin(), lhs.end(), bs) == lhs.end()) {
            lhs.push_back(bs);
        }
    }

    if (lhs.empty()) {
        if (eff_rhs == INVALID_SAMPLE) {
            unsat_ = true;
            return true;
        }
        bool was_uncl = (classes_[eff_rhs] == SampleClass::Unclassified);
        stage_class(eff_rhs, SampleClass::Positive);
        return was_uncl;
    }

    if (lhs.size() == 1 && eff_rhs == INVALID_SAMPLE) {
        bool was_uncl = (classes_[lhs[0]] == SampleClass::Unclassified);
        stage_class(lhs[0], SampleClass::Negative);
        return was_uncl;
    }

    std::sort(lhs.begin(), lhs.end());

    // Subsumption check against existing active constraints mentioning `eff_rhs` (or `lhs[0]`)
    SampleId anchor = (eff_rhs != INVALID_SAMPLE) ? eff_rhs : lhs[0];
    for (uint32_t existing_cid : sample_to_cstrs_[anchor]) {
        const IceConstraint& ec = constraints_[existing_cid];
        if (ec.tautology || ec.rhs != eff_rhs) continue;
        // If ec.lhs is a subset of lhs, new constraint is subsumed (useless)
        if (ec.lhs.size() <= lhs.size() &&
            std::includes(lhs.begin(), lhs.end(), ec.lhs.begin(), ec.lhs.end())) {
            return false;
        }
        // If lhs is a strict subset of ec.lhs, existing constraint is subsumed -> drop it
        if (lhs.size() < ec.lhs.size() &&
            std::includes(ec.lhs.begin(), ec.lhs.end(), lhs.begin(), lhs.end())) {
            tautologize_cstr(existing_cid);
        }
    }

    uint32_t cid = static_cast<uint32_t>(constraints_.size());
    constraints_.push_back(IceConstraint{lhs, eff_rhs, false});
    ++constraints_added_;

    auto track_unc = [&](SampleId sid) {
        sample_to_cstrs_[sid].push_back(cid);
        if (!in_unc_list_[sid] && classes_[sid] == SampleClass::Unclassified) {
            in_unc_list_[sid] = 1;
            unc_by_rel_[samples_[sid].rel_id].push_back(sid);
        }
        if (out_new_cstr_samples && classes_[sid] == SampleClass::Unclassified) {
            out_new_cstr_samples->push_back(sid);
        }
    };

    for (SampleId s : lhs) track_unc(s);
    if (eff_rhs != INVALID_SAMPLE) track_unc(eff_rhs);

    return true;
}

bool IceData::propagate(std::vector<SampleId>* out_modded_samples) {
    if (unsat_) return false;
    while (!staged_.empty()) {
        auto [sid, cls] = staged_.back();
        staged_.pop_back();

        if (classes_[sid] == cls) continue;
        if (classes_[sid] != SampleClass::Unclassified) {
            unsat_ = true;
            staged_.clear();
            return false;
        }

        classes_[sid] = cls;
        uint32_t rid = samples_[sid].rel_id;
        if (cls == SampleClass::Positive) {
            pos_by_rel_[rid].push_back(sid);
            ++total_pos_;
        } else {
            neg_by_rel_[rid].push_back(sid);
            ++total_neg_;
        }

        // Copy indices because propagation may tautologize constraints
        std::vector<uint32_t> cids = sample_to_cstrs_[sid];
        sample_to_cstrs_[sid].clear();

        for (uint32_t cid : cids) {
            IceConstraint& c = constraints_[cid];
            if (c.tautology) continue;

            if (cls == SampleClass::Positive) {
                if (c.rhs == sid) {
                    tautologize_cstr(cid);
                    continue;
                }
                auto it = std::find(c.lhs.begin(), c.lhs.end(), sid);
                if (it != c.lhs.end()) {
                    c.lhs.erase(it);
                }
                if (c.lhs.empty()) {
                    SampleId rhs = c.rhs;
                    tautologize_cstr(cid);
                    if (rhs == INVALID_SAMPLE) {
                        unsat_ = true;
                        staged_.clear();
                        return false;
                    }
                    if (!stage_class(rhs, SampleClass::Positive)) {
                        staged_.clear();
                        return false;
                    }
                } else if (c.lhs.size() == 1 && c.rhs == INVALID_SAMPLE) {
                    SampleId sole = c.lhs[0];
                    tautologize_cstr(cid);
                    if (!stage_class(sole, SampleClass::Negative)) {
                        staged_.clear();
                        return false;
                    }
                } else if (out_modded_samples) {
                    for (SampleId s : c.lhs) {
                        if (classes_[s] == SampleClass::Unclassified) {
                            out_modded_samples->push_back(s);
                        }
                    }
                    if (c.rhs != INVALID_SAMPLE && classes_[c.rhs] == SampleClass::Unclassified) {
                        out_modded_samples->push_back(c.rhs);
                    }
                }
            } else {
                // cls == SampleClass::Negative
                if (std::find(c.lhs.begin(), c.lhs.end(), sid) != c.lhs.end()) {
                    tautologize_cstr(cid);
                    continue;
                }
                if (c.rhs == sid) {
                    c.rhs = INVALID_SAMPLE;
                    if (c.lhs.empty()) {
                        tautologize_cstr(cid);
                        unsat_ = true;
                        staged_.clear();
                        return false;
                    }
                    if (c.lhs.size() == 1) {
                        SampleId sole = c.lhs[0];
                        tautologize_cstr(cid);
                        if (!stage_class(sole, SampleClass::Negative)) {
                            staged_.clear();
                            return false;
                        }
                    } else if (out_modded_samples) {
                        for (SampleId s : c.lhs) {
                            if (classes_[s] == SampleClass::Unclassified) {
                                out_modded_samples->push_back(s);
                            }
                        }
                    }
                }
            }
        }
    }

    rebuild_unc_lists();
    return !unsat_;
}

void IceData::rebuild_unc_lists() {
    for (auto& vec : unc_by_rel_) {
        size_t w = 0;
        for (size_t r = 0; r < vec.size(); ++r) {
            SampleId sid = vec[r];
            if (classes_[sid] != SampleClass::Unclassified) {
                in_unc_list_[sid] = 0;
                continue;
            }
            // Prune tautology constraint references lazily
            auto& clist = sample_to_cstrs_[sid];
            size_t cw = 0;
            for (uint32_t cid : clist) {
                if (!constraints_[cid].tautology) clist[cw++] = cid;
            }
            clist.resize(cw);
            if (clist.empty()) {
                in_unc_list_[sid] = 0;
                continue;
            }
            vec[w++] = sid;
        }
        vec.resize(w);
    }
}

bool IceData::can_force(std::span<const SampleId> sids, bool positive) const {
    if (unsat_) return false;
    if (sids.empty()) return true;

    if (!positive) {
        // Because Positive samples are already forward-closed under all active Horn
        // constraints (and Positive ∩ Negative == ∅), the minimal Horn model
        // M(x) = (classes_[x] == Positive) sets every Unclassified sample to false.
        // Thus forcing any subset of non-Positive samples negative is consistent iff
        // none of them is already Positive.
        for (SampleId s : sids) {
            if (s < classes_.size() && classes_[s] == SampleClass::Positive) {
                return false;
            }
        }
        return true;
    }

    // Exact linear-time Horn-SAT check (Dowling-Gallier forward unit propagation):
    // Since all already-Positive atoms have been stripped from active constraint LHSs,
    // we only track newly tentatively-forced Positive atoms starting from `sids`.
    std::vector<uint8_t> temp_pos(samples_.size(), 0);
    std::vector<SampleId> queue;
    queue.reserve(sids.size() + 16);

    for (SampleId s : sids) {
        if (s >= classes_.size()) continue;
        if (classes_[s] == SampleClass::Negative) return false;
        if (classes_[s] == SampleClass::Unclassified && !temp_pos[s]) {
            temp_pos[s] = 1;
            queue.push_back(s);
        }
    }

    std::unordered_map<uint32_t, uint32_t> rem_lhs;
    size_t head = 0;
    while (head < queue.size()) {
        SampleId cur = queue[head++];
        for (uint32_t cid : sample_to_cstrs_[cur]) {
            const IceConstraint& c = constraints_[cid];
            if (c.tautology) continue;
            if (c.rhs == cur) continue; // Satisfied by cur being true
            // Check cur is actually in c.lhs
            if (std::find(c.lhs.begin(), c.lhs.end(), cur) == c.lhs.end()) continue;

            auto it = rem_lhs.find(cid);
            uint32_t rem = (it == rem_lhs.end()) ? static_cast<uint32_t>(c.lhs.size()) : it->second;
            if (rem == 0) continue;
            --rem;
            rem_lhs[cid] = rem;
            if (rem == 0) {
                if (c.rhs == INVALID_SAMPLE || classes_[c.rhs] == SampleClass::Negative) {
                    return false;
                }
                if (classes_[c.rhs] == SampleClass::Unclassified && !temp_pos[c.rhs]) {
                    temp_pos[c.rhs] = 1;
                    queue.push_back(c.rhs);
                }
            }
        }
    }
    return true;
}

bool IceData::commit_force(std::span<const SampleId> sids, bool positive) {
    if (unsat_) return false;
    SampleClass cls = positive ? SampleClass::Positive : SampleClass::Negative;
    for (SampleId s : sids) {
        if (s < classes_.size() && classes_[s] == SampleClass::Unclassified) {
            if (!stage_class(s, cls)) return false;
        }
    }
    return propagate();
}

bool IceData::try_force_all_pred(uint32_t rel_id, bool positive) {
    if (rel_id >= unc_by_rel_.size()) return false;
    std::vector<SampleId> unc = unc_by_rel_[rel_id];
    if (!can_force(unc, positive)) return false;
    return commit_force(unc, positive);
}

double IceData::sample_degree(SampleId sid) const noexcept {
    if (sid >= sample_to_cstrs_.size()) return 0.0;
    double sum_imp_rhs = 0.0;
    double sum_imp_lhs = 0.0;
    double sum_neg = 0.0;
    for (uint32_t cid : sample_to_cstrs_[sid]) {
        const IceConstraint& c = constraints_[cid];
        if (c.tautology || c.lhs.empty()) continue;
        const double lhs_len = static_cast<double>(c.lhs.size());
        if (c.rhs == INVALID_SAMPLE) {
            sum_neg += 1.0 / lhs_len;
        } else if (c.rhs == sid) {
            sum_imp_rhs += 1.0 / (1.0 + lhs_len);
        } else {
            sum_imp_lhs += 1.0 / (1.0 + lhs_len);
        }
    }
    return sum_imp_rhs - sum_imp_lhs - sum_neg;
}

bool IceData::build_counterexample(const ChcProblem& prob, ChcCounterexample& out_cex) const {
    out_cex = ChcCounterexample{};
    if (ground_rules_.empty()) return false;

    const size_t n_samples = samples_.size();
    const size_t n_rules = ground_rules_.size();

    std::vector<uint32_t> rem_unproven(n_rules, 0);
    std::vector<std::vector<uint32_t>> body_adj(n_samples);
    std::vector<uint32_t> proven_rule(n_samples, UINT32_MAX);
    std::queue<SampleId> bfs;

    uint32_t winning_query_rule = UINT32_MAX;

    for (uint32_t r = 0; r < n_rules; ++r) {
        const GroundRule& gr = ground_rules_[r];
        if (gr.clause_id >= prob.clauses.size()) continue;
        if (gr.body_samples.size() != prob.clauses[gr.clause_id].body.size()) continue;

        std::vector<SampleId> uniq = gr.body_samples;
        std::sort(uniq.begin(), uniq.end());
        uniq.erase(std::unique(uniq.begin(), uniq.end()), uniq.end());

        rem_unproven[r] = static_cast<uint32_t>(uniq.size());
        for (SampleId bs : uniq) {
            if (bs < n_samples) body_adj[bs].push_back(r);
        }
        if (uniq.empty()) {
            if (gr.head_sample == INVALID_SAMPLE) {
                winning_query_rule = r;
                break;
            }
            if (gr.head_sample < n_samples && proven_rule[gr.head_sample] == UINT32_MAX) {
                proven_rule[gr.head_sample] = r;
                bfs.push(gr.head_sample);
            }
        }
    }

    while (winning_query_rule == UINT32_MAX && !bfs.empty()) {
        SampleId cur = bfs.front();
        bfs.pop();
        for (uint32_t r : body_adj[cur]) {
            if (rem_unproven[r] == 0) continue;
            --rem_unproven[r];
            if (rem_unproven[r] == 0) {
                const GroundRule& gr = ground_rules_[r];
                if (gr.head_sample == INVALID_SAMPLE) {
                    winning_query_rule = r;
                    break;
                }
                if (gr.head_sample < n_samples && proven_rule[gr.head_sample] == UINT32_MAX) {
                    proven_rule[gr.head_sample] = r;
                    bfs.push(gr.head_sample);
                }
            }
        }
    }

    if (winning_query_rule == UINT32_MAX) return false;

    // Reconstruct acyclic DAG bottom-up with sample memoization
    std::unordered_map<SampleId, uint32_t> sample_to_node;
    std::function<uint32_t(SampleId)> emit_sample = [&](SampleId sid) -> uint32_t {
        if (auto it = sample_to_node.find(sid); it != sample_to_node.end()) {
            return it->second;
        }
        uint32_t ridx = proven_rule[sid];
        const GroundRule& gr = ground_rules_[ridx];
        std::vector<uint32_t> children;
        children.reserve(gr.body_samples.size());
        for (SampleId bs : gr.body_samples) {
            children.push_back(emit_sample(bs));
        }
        uint32_t nid = static_cast<uint32_t>(out_cex.nodes.size());
        CexNode node;
        node.id = nid;
        node.clause_id = gr.clause_id;
        node.children = std::move(children);
        node.head_instance = RelApp{samples_[sid].rel_id, samples_[sid].vals};
        out_cex.nodes.push_back(std::move(node));
        sample_to_node.emplace(sid, nid);
        return nid;
    };

    const GroundRule& root_gr = ground_rules_[winning_query_rule];
    std::vector<uint32_t> root_children;
    root_children.reserve(root_gr.body_samples.size());
    for (SampleId bs : root_gr.body_samples) {
        if (proven_rule[bs] == UINT32_MAX) return false;
        root_children.push_back(emit_sample(bs));
    }
    uint32_t root_id = static_cast<uint32_t>(out_cex.nodes.size());
    CexNode root_node;
    root_node.id = root_id;
    root_node.clause_id = root_gr.clause_id;
    root_node.children = std::move(root_children);
    out_cex.nodes.push_back(std::move(root_node));
    out_cex.root = root_id;
    out_cex.valid = true;
    return true;
}

// =========================================================================
// IceCData & HoIce Data Metrics
// =========================================================================

void IceCData::reclassify(const IceData& data) {
    size_t w = 0;
    for (size_t r = 0; r < unc.size(); ++r) {
        SampleId sid = unc[r];
        SampleClass c = data.classification(sid);
        if (c == SampleClass::Positive) {
            pos.push_back(sid);
        } else if (c == SampleClass::Negative) {
            neg.push_back(sid);
        } else {
            unc[w++] = sid;
        }
    }
    unc.resize(w);
}

int cmp_data_metrics(size_t cla1, size_t unc1, size_t cla2, size_t unc2) noexcept {
    if (unc1 == 0 && unc2 > 0) return 1;
    if (unc1 > 0 && unc2 == 0) return -1;
    if (unc1 == 0 && unc2 == 0) {
        if (cla1 > cla2) return 1;
        if (cla1 < cla2) return -1;
        return 0;
    }
    if (cla1 == 0 && cla2 > 0) return -1;
    if (cla1 > 0 && cla2 == 0) return 1;
    if (cla1 == 0 && cla2 == 0) {
        if (unc1 > unc2) return 1;
        if (unc1 < unc2) return -1;
        return 0;
    }
    const int64_t diff1 = static_cast<int64_t>(cla1) - static_cast<int64_t>(unc1);
    const int64_t diff2 = static_cast<int64_t>(cla2) - static_cast<int64_t>(unc2);
    if (diff1 > diff2) return 1;
    if (diff1 < diff2) return -1;
    return 0;
}

IceCData project_cdata(const IceData& data, uint32_t rel_id) {
    IceCData out;
    out.rel_id = rel_id;
    out.pos = data.pos_of(rel_id);
    out.neg = data.neg_of(rel_id);
    out.unc = data.unc_of(rel_id);
    return out;
}

} // namespace helix::chc::ice_detail
