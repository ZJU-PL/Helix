#include "convert/clausifier.hpp"
#include "convert/clausifier_internal.hpp"
#include "convert/core_preproc.hpp"
#include "logic/exceptions.hpp"
#include "logic/pb_utils.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "proof/proof_tracker.hpp"
#include "proof/resolute_rules.hpp"
#include "theory/quant/quantifier_theory.hpp"

#include <algorithm>
#include <functional>

namespace helix {

namespace {

bool term_has_bv_local(Term* root) {
    if (!root) return false;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (BvToIntUtils::sort_has_bv(t->sort())) return true;
        if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_quantified()) {
            for (TermVariable* tv : t->as_quant()->variables()) {
                if (BvToIntUtils::sort_has_bv(tv->sort())) return true;
            }
            stk.push_back(t->as_quant()->subformula());
        } else if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) stk.push_back(p);
        } else if (t->is_match()) {
            stk.push_back(t->as_match()->data_term());
            for (const auto& c : t->as_match()->cases()) stk.push_back(c.body);
        }
    }
    return false;
}

} // namespace

Clausifier::Clausifier(DPLLEngine& engine, CClosure& cc, ArrayTheory& arr,
                       DataTypeTheory& dt, LinArSolve& linar)
    : engine_(engine), th_(engine.smt_theory()), cc_(cc), arr_(arr),
      dt_(dt), linar_(linar), bv2int_(engine.smt_theory()) {
    true_atom_ = engine_.create_bool_var(th_.true_term());
    true_lit_ = true_atom_->get_pos_lit();
    false_lit_ = true_atom_->get_neg_lit();
    engine_.add_formula_clause({true_lit_}, engine_.own_annotation<TautologyAnnotation>("true"));
}

Literal Clausifier::make_bool_const(bool val) {
    return val ? true_lit_ : false_lit_;
}

Literal Clausifier::find_literal(Term* t) const {
    if (t == th_.true_term()) return true_lit_;
    if (t == th_.false_term()) return false_lit_;
    auto it = lit_cache_.find(t);
    return it == lit_cache_.end() ? Literal() : it->second;
}

Literal Clausifier::get_or_create_proxy(Term* f) {
    if (auto it = lit_cache_.find(f); it != lit_cache_.end()) return it->second;
    BooleanVarAtom* v = engine_.create_bool_var(f);
    Literal lit = v->get_pos_lit();
    lit_cache_[f] = lit;
    lit_cache_order_.push_back(f);
    return lit;
}

void Clausifier::define_proxy(Literal p, Term* f, bool need_pos, bool need_neg,
                              const SourceAnnotation* source) {
    uint8_t& flags = def_flags_[f];
    bool do_pos = need_pos && ((flags & 1u) == 0);
    bool do_neg = need_neg && ((flags & 2u) == 0);
    if (!do_pos && !do_neg) return;
    def_flags_undo_.emplace_back(f, flags);
    if (do_pos) flags |= 1u;
    if (do_neg) flags |= 2u;

    auto* app = f->as_app();
    if (app->function()->is_uninterpreted() && !app->function()->is_tester()) {
        return;
    }
    std::string_view name = app->function()->name();
    auto ps = app->parameters();

    const bool want_pf = engine_.is_proof_generation_enabled();
    if (name == smtlib::AND) {
        std::vector<Literal> sub_lits;
        for (Term* sub : ps) sub_lits.push_back(get_literal(sub, do_pos, do_neg, source));
        if (do_pos) {
            for (size_t i = 0; i < sub_lits.size(); ++i) {
                if (want_pf) {
                    Term* r2[2] = {mk_raw_not(f), ps[i]};
                    add_taut_clause({p.negate(), sub_lits[i]}, source, f, "and-",
                                    mk_res_axiom(ResoluteRule::AND_MINUS, {r2[0], r2[1]}), r2);
                } else {
                    add_taut_clause({p.negate(), sub_lits[i]}, source, f, "and-");
                }
            }
        }
        if (do_neg) {
            std::vector<Literal> cl{p};
            std::vector<Term*> raw;
            if (want_pf) { raw.reserve(ps.size() + 1); raw.push_back(f); }
            for (size_t i = 0; i < sub_lits.size(); ++i) {
                cl.push_back(sub_lits[i].negate());
                if (want_pf) raw.push_back(mk_raw_not(ps[i]));
            }
            Term* ax = want_pf ? mk_res_axiom(ResoluteRule::AND_PLUS, raw) : nullptr;
            add_taut_clause(std::move(cl), source, f, "and+", ax, raw);
        }
    } else if (name == smtlib::OR) {
        std::vector<Literal> sub_lits;
        for (Term* sub : ps) sub_lits.push_back(get_literal(sub, do_pos, do_neg, source));
        if (do_pos) {
            std::vector<Literal> cl{p.negate()};
            std::vector<Term*> raw;
            if (want_pf) { raw.reserve(ps.size() + 1); raw.push_back(mk_raw_not(f)); }
            for (size_t i = 0; i < sub_lits.size(); ++i) {
                cl.push_back(sub_lits[i]);
                if (want_pf) raw.push_back(ps[i]);
            }
            Term* ax = want_pf ? mk_res_axiom(ResoluteRule::OR_MINUS, raw) : nullptr;
            add_taut_clause(std::move(cl), source, f, "or-", ax, raw);
        }
        if (do_neg) {
            for (size_t i = 0; i < sub_lits.size(); ++i) {
                if (want_pf) {
                    Term* r2[2] = {f, mk_raw_not(ps[i])};
                    add_taut_clause({p, sub_lits[i].negate()}, source, f, "or+",
                                    mk_res_axiom(ResoluteRule::OR_PLUS, {r2[0], r2[1]}), r2);
                } else {
                    add_taut_clause({p, sub_lits[i].negate()}, source, f, "or+");
                }
            }
        }
    } else if (name == smtlib::IMPLIES && ps.size() >= 2) {
        // Right-associative: (=> a1 a2 ... an) = (or (not a1) ... (not a_{n-1}) an)
        std::vector<Literal> sub_lits;
        std::vector<Term*> raw_subs;
        if (want_pf) raw_subs.reserve(ps.size());
        for (size_t i = 0; i + 1 < ps.size(); ++i) {
            sub_lits.push_back(get_literal(ps[i], do_neg, do_pos, source).negate());
            if (want_pf) raw_subs.push_back(mk_raw_not(ps[i]));
        }
        sub_lits.push_back(get_literal(ps.back(), do_pos, do_neg, source));
        if (want_pf) raw_subs.push_back(ps.back());
        if (do_pos) {
            std::vector<Literal> cl{p.negate()};
            std::vector<Term*> raw;
            if (want_pf) { raw.reserve(raw_subs.size() + 1); raw.push_back(mk_raw_not(f)); }
            for (size_t i = 0; i < sub_lits.size(); ++i) {
                cl.push_back(sub_lits[i]);
                if (want_pf) raw.push_back(raw_subs[i]);
            }
            Term* ax = want_pf ? mk_res_axiom(ResoluteRule::IMP_MINUS, raw) : nullptr;
            add_taut_clause(std::move(cl), source, f, "=>-", ax, raw);
        }
        if (do_neg) {
            for (size_t i = 0; i < sub_lits.size(); ++i) {
                if (want_pf) {
                    Term* opp = (i + 1 < ps.size()) ? ps[i] : mk_raw_not(ps.back());
                    Term* r2[2] = {f, opp};
                    add_taut_clause({p, sub_lits[i].negate()}, source, f, "=>+",
                                    mk_res_axiom(ResoluteRule::IMP_PLUS, {r2[0], r2[1]}), r2);
                } else {
                    add_taut_clause({p, sub_lits[i].negate()}, source, f, "=>+");
                }
            }
        }
    } else if (name == smtlib::XOR && !ps.empty()) {
        Literal acc = get_literal(ps[0], true, true, source);
        Term* acc_term = ps[0];
        for (size_t i = 1; i < ps.size(); ++i) {
            Literal b = get_literal(ps[i], true, true, source);
            bool is_last = (i + 1 == ps.size());
            Term* next_term = is_last ? f : th_.mk_xor(acc_term, ps[i]);
            Literal cur = is_last ? p : get_or_create_proxy(next_term);
            bool emit_pos = is_last ? do_pos : true;
            bool emit_neg = is_last ? do_neg : true;
            if (!is_last) {
                uint8_t& cf = def_flags_[next_term];
                emit_pos = (cf & 1u) == 0;
                emit_neg = (cf & 2u) == 0;
                if (emit_pos || emit_neg) {
                    def_flags_undo_.emplace_back(next_term, cf);
                    cf |= 3u;
                }
            }
            if (emit_pos) {
                if (want_pf) {
                    Term* nc = mk_raw_not(next_term);
                    Term* na = mk_raw_not(acc_term);
                    Term* nb = mk_raw_not(ps[i]);
                    Term* r1[3] = {nc, na, nb};
                    Term* r2[3] = {nc, acc_term, ps[i]};
                    add_taut_clause({cur.negate(), acc.negate(), b.negate()}, source, f, "xor-",
                                    mk_res_axiom(ResoluteRule::XOR_MINUS, {r1[0], r1[1], r1[2]}), r1);
                    add_taut_clause({cur.negate(), acc, b}, source, f, "xor-",
                                    mk_res_axiom(ResoluteRule::XOR_MINUS, {r2[0], r2[1], r2[2]}), r2);
                } else {
                    add_taut_clause({cur.negate(), acc.negate(), b.negate()}, source, f, "xor-");
                    add_taut_clause({cur.negate(), acc, b}, source, f, "xor-");
                }
            }
            if (emit_neg) {
                if (want_pf) {
                    Term* na = mk_raw_not(acc_term);
                    Term* nb = mk_raw_not(ps[i]);
                    Term* r1[3] = {next_term, na, ps[i]};
                    Term* r2[3] = {next_term, acc_term, nb};
                    add_taut_clause({cur, acc.negate(), b}, source, f, "xor+",
                                    mk_res_axiom(ResoluteRule::XOR_PLUS, {r1[0], r1[1], r1[2]}), r1);
                    add_taut_clause({cur, acc, b.negate()}, source, f, "xor+",
                                    mk_res_axiom(ResoluteRule::XOR_PLUS, {r2[0], r2[1], r2[2]}), r2);
                } else {
                    add_taut_clause({cur, acc.negate(), b}, source, f, "xor+");
                    add_taut_clause({cur, acc, b.negate()}, source, f, "xor+");
                }
            }
            acc = cur;
            acc_term = next_term;
        }
    } else if (name == smtlib::ITE && ps.size() == 3) {
        Literal c = get_literal(ps[0], true, true, source);
        Literal t = get_literal(ps[1], do_pos, do_neg, source);
        Literal e = get_literal(ps[2], do_pos, do_neg, source);
        if (do_pos) {
            if (want_pf) {
                Term* nf = mk_raw_not(f);
                Term* nc = mk_raw_not(ps[0]);
                Term* r1[3] = {nf, nc, ps[1]};
                Term* r2[3] = {nf, ps[0], ps[2]};
                add_taut_clause({p.negate(), c.negate(), t}, source, f, "ite1",
                                mk_res_axiom(ResoluteRule::ITE1, {r1[0], r1[1], r1[2]}), r1);
                add_taut_clause({p.negate(), c, e}, source, f, "ite2",
                                mk_res_axiom(ResoluteRule::ITE2, {r2[0], r2[1], r2[2]}), r2);
            } else {
                add_taut_clause({p.negate(), c.negate(), t}, source, f, "ite1");
                add_taut_clause({p.negate(), c, e}, source, f, "ite2");
            }
        }
        if (do_neg) {
            if (want_pf) {
                Term* nc = mk_raw_not(ps[0]);
                Term* nt = mk_raw_not(ps[1]);
                Term* ne = mk_raw_not(ps[2]);
                Term* r1[3] = {f, nc, nt};
                Term* r2[3] = {f, ps[0], ne};
                add_taut_clause({p, c.negate(), t.negate()}, source, f, "ite1",
                                mk_res_axiom(ResoluteRule::ITE1, {r1[0], r1[1], r1[2]}), r1);
                add_taut_clause({p, c, e.negate()}, source, f, "ite2",
                                mk_res_axiom(ResoluteRule::ITE2, {r2[0], r2[1], r2[2]}), r2);
            } else {
                add_taut_clause({p, c.negate(), t.negate()}, source, f, "ite1");
                add_taut_clause({p, c, e.negate()}, source, f, "ite2");
            }
        }
    } else if (name == smtlib::EQUALS && ps.size() >= 2) {
        std::vector<Literal> eq_lits;
        for (size_t i = 0; i + 1 < ps.size(); ++i) {
            eq_lits.push_back(encode_eq(ps[i], ps[i + 1], source));
        }
        if (do_pos) {
            for (size_t i = 0; i < eq_lits.size(); ++i) {
                if (want_pf) {
                    Term* eq_i = mk_raw_eq(ps[i], ps[i + 1]);
                    Term* r2[2] = {mk_raw_not(f), eq_i};
                    add_taut_clause({p.negate(), eq_lits[i]}, source, f, "=-",
                                    mk_res_axiom(ResoluteRule::EQ_MINUS, {r2[0], r2[1]}), r2);
                } else {
                    add_taut_clause({p.negate(), eq_lits[i]}, source, f, "=-");
                }
            }
        }
        if (do_neg) {
            std::vector<Literal> cl{p};
            std::vector<Term*> raw;
            if (want_pf) { raw.reserve(eq_lits.size() + 1); raw.push_back(f); }
            for (size_t i = 0; i < eq_lits.size(); ++i) {
                cl.push_back(eq_lits[i].negate());
                if (want_pf) raw.push_back(mk_raw_not(mk_raw_eq(ps[i], ps[i + 1])));
            }
            Term* ax = want_pf ? mk_res_axiom(ResoluteRule::EQ_PLUS, raw) : nullptr;
            add_taut_clause(std::move(cl), source, f, "=+", ax, raw);
        }
    } else if (name == smtlib::DISTINCT && ps.size() >= 2) {
        std::vector<Literal> neq_lits;
        std::vector<Term*> eq_terms;
        for (size_t i = 0; i < ps.size(); ++i) {
            for (size_t j = i + 1; j < ps.size(); ++j) {
                neq_lits.push_back(encode_eq(ps[i], ps[j], source).negate());
                if (want_pf) eq_terms.push_back(mk_raw_eq(ps[i], ps[j]));
            }
        }
        if (do_pos) {
            for (size_t k = 0; k < neq_lits.size(); ++k) {
                if (want_pf) {
                    Term* r2[2] = {mk_raw_not(f), mk_raw_not(eq_terms[k])};
                    add_taut_clause({p.negate(), neq_lits[k]}, source, f, "distinct-",
                                    mk_res_axiom(ResoluteRule::DISTINCT_MINUS, {r2[0], r2[1]}), r2);
                } else {
                    add_taut_clause({p.negate(), neq_lits[k]}, source, f, "distinct-");
                }
            }
        }
        if (do_neg) {
            std::vector<Literal> cl{p};
            std::vector<Term*> raw;
            if (want_pf) { raw.reserve(neq_lits.size() + 1); raw.push_back(f); }
            for (size_t k = 0; k < neq_lits.size(); ++k) {
                cl.push_back(neq_lits[k].negate());
                if (want_pf) raw.push_back(eq_terms[k]);
            }
            Term* ax = want_pf ? mk_res_axiom(ResoluteRule::DISTINCT_PLUS, raw) : nullptr;
            add_taut_clause(std::move(cl), source, f, "distinct+", ax, raw);
        }
    } else if ((name == smtlib::LEQ || name == smtlib::LT || name == smtlib::GEQ || name == smtlib::GT) && ps.size() > 2) {
        std::vector<Literal> cmp_lits;
        std::vector<Term*> cmp_terms;
        if (want_pf) cmp_terms.reserve(ps.size() - 1);
        for (size_t i = 0; i + 1 < ps.size(); ++i) {
            cmp_lits.push_back(encode_ineq(name, ps[i], ps[i + 1], source));
            if (want_pf) cmp_terms.push_back(th_.term(app->function(), ps[i], ps[i + 1]));
        }
        Term* conj = want_pf ? th_.term(th_.and_fun(), cmp_terms) : nullptr;
        Term* exp_pf = want_pf ? mk_res_axiom(ResoluteRule::EXPAND, {mk_raw_eq(f, conj)}) : nullptr;
        if (do_pos) {
            for (size_t i = 0; i < cmp_lits.size(); ++i) {
                if (want_pf) {
                    Term* eq_fc = mk_raw_eq(f, conj);
                    Term* iff_ax = mk_res_axiom(ResoluteRule::IFF_MINUS1,
                                                {mk_raw_not(eq_fc), mk_raw_not(f), conj});
                    Term* f_imp_c = mk_res_step(eq_fc, exp_pf, iff_ax);
                    Term* and_ax = mk_res_axiom(ResoluteRule::AND_MINUS,
                                                {mk_raw_not(conj), cmp_terms[i]});
                    Term* pf_i = mk_res_step(conj, f_imp_c, and_ax);
                    Term* r2[2] = {mk_raw_not(f), cmp_terms[i]};
                    add_taut_clause({p.negate(), cmp_lits[i]}, source, f, "and-", pf_i, r2);
                } else {
                    add_clause({p.negate(), cmp_lits[i]}, source, f);
                }
            }
        }
        if (do_neg) {
            std::vector<Literal> cl{p};
            std::vector<Term*> raw;
            if (want_pf) { raw.reserve(cmp_lits.size() + 1); raw.push_back(f); }
            for (size_t i = 0; i < cmp_lits.size(); ++i) {
                cl.push_back(cmp_lits[i].negate());
                if (want_pf) raw.push_back(mk_raw_not(cmp_terms[i]));
            }
            if (want_pf) {
                Term* eq_fc = mk_raw_eq(f, conj);
                Term* iff_ax = mk_res_axiom(ResoluteRule::IFF_MINUS2,
                                            {mk_raw_not(eq_fc), f, mk_raw_not(conj)});
                Term* c_imp_f = mk_res_step(eq_fc, exp_pf, iff_ax);
                std::vector<Term*> ax_lits{conj};
                for (size_t i = 1; i < raw.size(); ++i) ax_lits.push_back(raw[i]);
                Term* and_ax = mk_res_axiom(ResoluteRule::AND_PLUS, ax_lits);
                Term* pf_neg = mk_res_step(conj, and_ax, c_imp_f);
                add_taut_clause(std::move(cl), source, f, "and+", pf_neg, raw);
            } else {
                add_clause(std::move(cl), source, f);
            }
        }
    }
}

Literal Clausifier::get_literal(Term* f, bool need_pos, bool need_neg, const SourceAnnotation* source) {
    if (f == th_.true_term()) return true_lit_;
    if (f == th_.false_term()) return false_lit_;

    if (f->is_quantified()) {
        auto* q = f->as_quant();
        // Drop vacuous quantifiers (no bound variable appears free in body; SMT-LIB sorts are nonempty)
        auto fvs = q->subformula()->free_vars();
        std::vector<TermVariable*> used;
        for (TermVariable* bv : q->variables()) {
            for (TermVariable* fv : fvs) {
                if (bv == fv) { used.push_back(bv); break; }
            }
        }
        if (used.empty()) {
            if (!engine_.is_proof_generation_enabled()) {
                return get_literal(q->subformula(), need_pos, need_neg, source);
            }
            Literal p = get_or_create_proxy(f);
            if (lit_cache_.find(f) == lit_cache_.end()) {
                lit_cache_[f] = p;
                lit_cache_order_.push_back(f);
            }
            uint8_t& flags = def_flags_[f];
            bool do_pos = need_pos && !(flags & 1u);
            bool do_neg = need_neg && !(flags & 2u);
            if (do_pos || do_neg) {
                def_flags_undo_.emplace_back(f, flags);
                if (do_pos) flags |= 1u;
                if (do_neg) flags |= 2u;
                Term* body = q->subformula();
                Literal sub_lit = get_literal(body, do_pos, do_neg, source);
                ProofTracker pt(th_, true);
                if (do_pos) {
                    ResoluteRule r = q->is_forall() ? ResoluteRule::FORALL_MINUS : ResoluteRule::EXISTS_MINUS;
                    Term* r2[2] = {mk_raw_not(f), body};
                    add_clause({p.negate(), sub_lit}, source, f, pt.axiom(r, r2), r2);
                }
                if (do_neg) {
                    ResoluteRule r = q->is_forall() ? ResoluteRule::FORALL_PLUS : ResoluteRule::EXISTS_PLUS;
                    Term* r2[2] = {f, mk_raw_not(body)};
                    add_clause({p, sub_lit.negate()}, source, f, pt.axiom(r, r2), r2);
                }
            }
            return p;
        }
        saw_incomplete_ = true; // mark unless quantifier theory solves completely
        if (th_.logic().is_bit_vector() && term_has_bv_local(f)) saw_nonquant_incomplete_ = true;
        Literal p = get_or_create_proxy(f);
        if (lit_cache_.find(f) == lit_cache_.end()) {
            lit_cache_[f] = p;
            lit_cache_order_.push_back(f);
        }
        uint8_t& flags = def_flags_[f];
        bool do_pos = need_pos && !(flags & 1u);
        bool do_neg = need_neg && !(flags & 2u);
        if (do_pos || do_neg) {
            def_flags_undo_.emplace_back(f, flags);
            if (do_pos) flags |= 1u;
            if (do_neg) flags |= 2u;
        }
        if (quant_) {
            std::vector<std::vector<Term*>> pats;
            if (pattern_map_) {
                if (auto pit = pattern_map_->find(f); pit != pattern_map_->end()) pats = pit->second;
            }
            if (do_pos && q->is_forall()) {
                quant_->register_quantified(p, q, true, pats, source);
            } else if (do_pos && q->is_exists()) {
                Term* sk = skolemize(q, true, source);
                if (engine_.is_proof_generation_enabled()) {
                    ProofTracker pt(th_, true);
                    Term* r2[2] = {mk_raw_not(f), sk};
                    Term* sk_pf = pt.axiom(ResoluteRule::EXISTS_MINUS, std::span<Term* const>(r2, 2));
                    add_clause({p.negate(), get_literal(sk, true, false, source)}, source, f, sk_pf, r2);
                } else {
                    add_clause({p.negate(), get_literal(sk, true, false, source)}, source, f);
                }
            }
            if (do_neg && q->is_exists()) {
                quant_->register_quantified(p.negate(), q, false, pats, source);
            } else if (do_neg && q->is_forall()) {
                Term* sk = skolemize(q, false, source);
                if (engine_.is_proof_generation_enabled()) {
                    ProofTracker pt(th_, true);
                    Term* r2[2] = {f, sk};
                    Term* sk_pf = pt.axiom(ResoluteRule::FORALL_PLUS, std::span<Term* const>(r2, 2));
                    add_clause({p, get_literal(sk, true, false, source)}, source, f, sk_pf, r2);
                } else {
                    add_clause({p, get_literal(sk, true, false, source)}, source, f);
                }
            }
        }
        return p;
    }

    if (!f->is_application()) {
        return encode_predicate_app(f, source);
    }

    auto* app = f->as_app();
    if (app->function()->is_uninterpreted() && !app->function()->is_tester()) {
        if (auto it = lit_cache_.find(f); it != lit_cache_.end()) return it->second;
        Literal lit = encode_predicate_app(f, source);
        lit_cache_[f] = lit;
        lit_cache_order_.push_back(f);
        return lit;
    }
    std::string_view name = app->function()->name();
    auto ps = app->parameters();

    if (name == smtlib::NOT && ps.size() == 1) {
        bool neg_flip = true;
        Term* inner = ps[0];
        while (inner->is_application() && inner->as_app()->function()->name() == smtlib::NOT &&
               inner->as_app()->num_params() == 1) {
            neg_flip = !neg_flip;
            inner = inner->as_app()->param(0);
        }
        Literal inner_lit = neg_flip
            ? get_literal(inner, need_neg, need_pos, source).negate()
            : get_literal(inner, need_pos, need_neg, source);
        return inner_lit;
    }
    static thread_local uint32_t g_get_lit_depth = 0;
    struct GetLitDepthGuard {
        uint32_t& d;
        uint32_t saved;
        explicit GetLitDepthGuard(uint32_t& x) : d(x), saved(x) { ++d; }
        ~GetLitDepthGuard() { d = saved; }
    };
    auto is_bool_connective = [](Term* t) -> bool {
        if (!t || !t->is_application()) return false;
        auto* a = t->as_app();
        std::string_view n = a->function()->name();
        auto ap = a->parameters();
        if (n == smtlib::NOT && ap.size() == 1) return true;
        if (n == smtlib::AND || n == smtlib::OR) return !ap.empty();
        if (n == smtlib::IMPLIES && ap.size() >= 2) return true;
        if (n == smtlib::XOR && ap.size() == 2) return true;
        if (n == smtlib::ITE && ap.size() == 3) return true;
        if (n == smtlib::EQUALS && ap.size() == 2 && ap[0]->sort()->is_bool_sort()) {
            auto is_cc_b = [](Term* u) noexcept {
                return u->is_application() && u->as_app()->num_params() > 0 &&
                       (u->as_app()->function()->name() == smtlib::SELECT ||
                        u->as_app()->function()->is_uninterpreted());
            };
            return !is_cc_b(ap[0]) && !is_cc_b(ap[1]);
        }
        return false;
    };
    if (g_get_lit_depth >= 64 && is_bool_connective(f)) {
        // Iteratively pre-encode deep Boolean DAGs bottom-up so recursive
        // try_encode_cached_gate/define_proxy hits lit_cache_ in O(1) depth.
        std::vector<Term*> post;
        std::unordered_set<Term*> vis;
        std::vector<std::pair<Term*, bool>> st;
        st.emplace_back(f, false);
        while (!st.empty()) {
            auto [cur, exit] = st.back();
            st.pop_back();
            if (!cur) continue;
            if (exit) {
                post.push_back(cur);
                continue;
            }
            if (!vis.insert(cur).second) continue;
            auto df_it = def_flags_.find(cur);
            if (lit_cache_.count(cur) && df_it != def_flags_.end() && (df_it->second & 3u) == 3u) {
                continue;
            }
            if (!is_bool_connective(cur)) continue;
            st.emplace_back(cur, true);
            for (Term* sub : cur->as_app()->parameters()) {
                if (!vis.count(sub)) st.emplace_back(sub, false);
            }
        }
        uint32_t saved_depth = g_get_lit_depth;
        g_get_lit_depth = 0;
        for (Term* node : post) {
            (void)get_literal(node, true, true, source);
        }
        g_get_lit_depth = saved_depth;
    }
    GetLitDepthGuard depth_guard(g_get_lit_depth);
    if (!engine_.is_proof_generation_enabled() && !engine_.is_unsat_core_enabled()) {
        Literal cached_gate;
        if (try_encode_cached_gate(f, need_pos, need_neg, source, cached_gate)) {
            return cached_gate;
        }
    }
    if (name == smtlib::AND || name == smtlib::OR || name == smtlib::IMPLIES ||
        name == smtlib::XOR || name == smtlib::ITE ||
        (name == smtlib::EQUALS && ps.size() > 2) ||
        (name == smtlib::DISTINCT && ps.size() >= 2) ||
        ((name == smtlib::LEQ || name == smtlib::LT || name == smtlib::GEQ || name == smtlib::GT) && ps.size() > 2)) {
        Literal p = get_or_create_proxy(f);
        define_proxy(p, f, need_pos, need_neg, source);
        return p;
    }
    if (name == smtlib::EQUALS && ps.size() == 2) {
        if (ps[0]->sort()->is_bool_sort()) {
            Literal p = get_or_create_proxy(f);
            define_proxy(p, f, need_pos, need_neg, source);
            return p;
        }
        Literal lit = encode_eq(ps[0], ps[1], source);
        lit_cache_[f] = lit;
        lit_cache_order_.push_back(f);
        return lit;
    }
    if ((name == smtlib::LEQ || name == smtlib::LT || name == smtlib::GEQ || name == smtlib::GT) && ps.size() == 2) {
        Literal lit = encode_ineq(name, ps[0], ps[1], source);
        lit_cache_[f] = lit;
        lit_cache_order_.push_back(f);
        return lit;
    }
    if (name == smtlib::IS_INT && ps.size() == 1) {
        Term* arg = lift_term_ites_and_aux(ps[0], source);
        SMTAffineTerm ra = SMTAffineTerm::from_term(arg);
        if (ra.is_constant()) {
            return make_bool_const(ra.constant().is_integral());
        }
        if (ra.is_integral()) {
            bool all_int_vars = true;
            for (const auto& e : ra.summands()) {
                if (!e.key->sort()->is_int_sort()) { all_int_vars = false; break; }
            }
            if (all_int_vars) return true_lit_;
        }
        Term* ti = th_.term(th_.get_to_int_fun(), arg);
        Term* eq = th_.mk_eq(arg, th_.promote_to_real(ti));
        return get_literal(eq, need_pos, need_neg, source);
    }
    if (name == smtlib::DIVISIBLE && ps.size() == 1 && !app->function()->indices().empty()) {
        Literal lit = encode_divisible(std::string(app->function()->indices()[0]), ps[0], source);
        lit_cache_[f] = lit;
        lit_cache_order_.push_back(f);
        return lit;
    }
    if (pb::is_pb_op(name)) {
        if (auto it = lit_cache_.find(f); it != lit_cache_.end()) return it->second;
        Literal lit = encode_pb(f, source);
        lit_cache_[f] = lit;
        lit_cache_order_.push_back(f);
        uint8_t& flags = def_flags_[f];
        if ((flags & 3u) != 3u) {
            def_flags_undo_.emplace_back(f, flags);
            flags = 3u;
        }
        return lit;
    }
    if (name == smtlib::IS && app->function()->is_tester()) {
        Literal lit = encode_is_tester(f, source);
        lit_cache_[f] = lit;
        lit_cache_order_.push_back(f);
        return lit;
    }
    // Expand chained SMT-LIB 2.6 string comparisons `(str.< a b c)` -> `(and (str.< a b) (str.< b c))`
    if ((name == smtlib::STR_LT || name == smtlib::STR_LEQ) && ps.size() > 2) {
        std::vector<Term*> pairs;
        pairs.reserve(ps.size() - 1);
        for (size_t i = 0; i + 1 < ps.size(); ++i) {
            pairs.push_back(th_.term(app->function(), ps[i], ps[i + 1]));
        }
        return get_literal(th_.mk_and(pairs), need_pos, need_neg, source);
    }
    // Uninterpreted boolean predicate / constant / array-of-bool select
    if (auto it = lit_cache_.find(f); it != lit_cache_.end()) return it->second;
    Literal lit = encode_predicate_app(f, source);
    lit_cache_[f] = lit;
    lit_cache_order_.push_back(f);
    return lit;
}

void Clausifier::assert_pos(Term* f, const SourceAnnotation* source, Term* pf) {
    assert_worklist(f, true, source, pf);
}

void Clausifier::assert_neg(Term* f, const SourceAnnotation* source, Term* pf) {
    assert_worklist(f, false, source, pf);
}

void Clausifier::assert_worklist(Term* root, bool root_pos, const SourceAnnotation* source, Term* root_pf) {
    struct WorkItem {
        Term* f;
        Term* pf;
        bool pos;
    };
    std::vector<WorkItem> stack;
    stack.push_back({root, root_pf, root_pos});

    while (!stack.empty()) {
        const WorkItem cur = stack.back();
        stack.pop_back();
        Term* f = cur.f;
        Term* pf = cur.pf;

        if (cur.pos) {
            if (f == th_.true_term()) continue;
            if (f == th_.false_term()) {
                Term* raw1[1] = {f};
                add_clause({}, source, f, pf, raw1);
                continue;
            }
            if (f->is_quantified()) {
                auto* q = f->as_quant();
                auto fvs = q->subformula()->free_vars();
                bool any_used = false;
                for (TermVariable* bv : q->variables()) {
                    for (TermVariable* fv : fvs) {
                        if (bv == fv) { any_used = true; break; }
                    }
                    if (any_used) break;
                }
                if (!any_used) {
                    Term* sub_pf = nullptr;
                    if (pf) {
                        ProofTracker pt(th_, true);
                        ResoluteRule r = q->is_forall() ? ResoluteRule::FORALL_MINUS : ResoluteRule::EXISTS_MINUS;
                        sub_pf = pt.resolve(f, pf, pt.axiom(r, std::array<Term*, 2>{mk_raw_not(f), q->subformula()}));
                    }
                    stack.push_back({q->subformula(), sub_pf, true});
                    continue;
                }
                if (q->is_exists()) {
                    Term* sk = skolemize(q, true, source);
                    Term* sk_pf = nullptr;
                    if (pf) {
                        ProofTracker pt(th_, true);
                        sk_pf = pt.resolve(f, pf, pt.axiom(ResoluteRule::EXISTS_MINUS,
                                                           std::array<Term*, 2>{mk_raw_not(f), sk}));
                    }
                    stack.push_back({sk, sk_pf, true});
                    continue;
                }
                saw_incomplete_ = true;
                if (th_.logic().is_bit_vector() && term_has_bv_local(f)) saw_nonquant_incomplete_ = true;
                if (quant_) {
                    std::vector<std::vector<Term*>> pats;
                    if (pattern_map_) {
                        if (auto pit = pattern_map_->find(f); pit != pattern_map_->end()) pats = pit->second;
                    }
                    quant_->register_quantified(true_lit_, q, true, pats, source, pf);
                }
                continue;
            }
            if (f->is_application() && !f->as_app()->function()->is_uninterpreted()) {
                auto* app = f->as_app();
                std::string_view name = app->function()->name();
                auto ps = app->parameters();
                if (name == smtlib::NOT && ps.size() == 1) {
                    stack.push_back({ps[0], pf, false});
                    continue;
                }
                if (name == smtlib::AND) {
                    for (size_t i = ps.size(); i-- > 0;) {
                        Term* sub = ps[i];
                        Term* sub_pf = pf ? mk_res_step(f, pf, mk_res_axiom(ResoluteRule::AND_MINUS, {mk_raw_not(f), sub})) : nullptr;
                        stack.push_back({sub, sub_pf, true});
                    }
                    continue;
                }
                if (name == smtlib::OR) {
                    if (!engine_.is_proof_generation_enabled()) {
                        Term* factored = factor_common_conjuncts(th_, f);
                        if (factored != f) {
                            stack.push_back({factored, nullptr, true});
                            continue;
                        }
                    }
                    std::vector<Literal> cl;
                    cl.reserve(ps.size());
                    std::vector<Term*> raw_lits;
                    if (pf) raw_lits.reserve(ps.size());
                    for (Term* sub : ps) {
                        cl.push_back(get_literal(sub, true, false, source));
                        if (pf) raw_lits.push_back(sub);
                    }
                    Term* cl_pf = nullptr;
                    if (pf && !raw_lits.empty()) {
                        std::vector<Term*> ax{mk_raw_not(f)};
                        ax.insert(ax.end(), raw_lits.begin(), raw_lits.end());
                        cl_pf = mk_res_step(f, pf, mk_res_axiom(ResoluteRule::OR_MINUS, ax));
                    }
                    add_clause(std::move(cl), source, f, cl_pf, raw_lits);
                    continue;
                }
                if (name == smtlib::IMPLIES) {
                    std::vector<Literal> cl;
                    cl.reserve(ps.size());
                    std::vector<Term*> raw_lits;
                    if (pf) raw_lits.reserve(ps.size());
                    for (size_t i = 0; i + 1 < ps.size(); ++i) {
                        cl.push_back(get_literal(ps[i], false, true, source).negate());
                        if (pf) raw_lits.push_back(mk_raw_not(ps[i]));
                    }
                    cl.push_back(get_literal(ps.back(), true, false, source));
                    Term* cl_pf = nullptr;
                    if (pf) {
                        raw_lits.push_back(ps.back());
                        std::vector<Term*> ax{mk_raw_not(f)};
                        ax.insert(ax.end(), raw_lits.begin(), raw_lits.end());
                        cl_pf = mk_res_step(f, pf, mk_res_axiom(ResoluteRule::IMP_MINUS, ax));
                    }
                    add_clause(std::move(cl), source, f, cl_pf, raw_lits);
                    continue;
                }
                if (name == smtlib::EQUALS && ps.size() >= 2 && ps[0]->sort()->is_bool_sort()) {
                    for (size_t i = 0; i + 1 < ps.size(); ++i) {
                        Literal la = get_literal(ps[i], true, true, source);
                        Literal lb = get_literal(ps[i + 1], true, true, source);
                        if (pf) {
                            Term* n0 = mk_raw_not(ps[i]);
                            Term* n1 = mk_raw_not(ps[i + 1]);
                            Term* r1[2] = {n0, ps[i + 1]};
                            Term* r2[2] = {ps[i], n1};
                            Term* pf1 = mk_res_step(f, pf, mk_res_axiom(ResoluteRule::IFF_MINUS1, {mk_raw_not(f), n0, ps[i + 1]}));
                            Term* pf2 = mk_res_step(f, pf, mk_res_axiom(ResoluteRule::IFF_MINUS2, {mk_raw_not(f), ps[i], n1}));
                            add_clause({la.negate(), lb}, source, f, pf1, r1);
                            add_clause({la, lb.negate()}, source, f, pf2, r2);
                        } else {
                            add_clause({la.negate(), lb}, source, f);
                            add_clause({la, lb.negate()}, source, f);
                        }
                        bool a_cc = ps[i]->is_application() && ps[i]->as_app()->num_params() > 0 && (ps[i]->as_app()->function()->name() == smtlib::SELECT || ps[i]->as_app()->function()->is_uninterpreted());
                        bool b_cc = ps[i + 1]->is_application() && ps[i + 1]->as_app()->num_params() > 0 && (ps[i + 1]->as_app()->function()->name() == smtlib::SELECT || ps[i + 1]->as_app()->function()->is_uninterpreted());
                        if (a_cc || b_cc) {
                            CCTerm* ca = create_cc_term(ps[i], source);
                            CCTerm* cb = create_cc_term(ps[i + 1], source);
                            CCEquality* ceq = cc_.create_equality(ca, cb, th_.mk_eq(ca->flat_term(), cb->flat_term()));
                            if (ceq) {
                                Term* raw_eq = mk_raw_eq(ps[i], ps[i + 1]);
                                Term* eq_pf = pf ? mk_res_step(f, pf, mk_res_axiom(ResoluteRule::EQ_MINUS, {mk_raw_not(f), raw_eq})) : nullptr;
                                Term* r1[1] = {raw_eq};
                                add_clause({ceq->get_pos_lit()}, source, f, eq_pf, eq_pf ? std::span<Term* const>(r1, 1) : std::span<Term* const>{});
                            }
                        }
                    }
                    continue;
                }
                if (name == smtlib::EQUALS && ps.size() > 2) {
                    for (size_t i = 0; i + 1 < ps.size(); ++i) {
                        Term* raw_eq = mk_raw_eq(ps[i], ps[i + 1]);
                        Term* eq_pf = pf ? mk_res_step(f, pf, mk_res_axiom(ResoluteRule::EQ_MINUS, {mk_raw_not(f), raw_eq})) : nullptr;
                        Term* r1[1] = {raw_eq};
                        add_clause({encode_eq(ps[i], ps[i + 1], source)}, source, f, eq_pf,
                                   eq_pf ? std::span<Term* const>(r1, 1) : std::span<Term* const>{});
                    }
                    continue;
                }
                if (name == smtlib::DISTINCT && ps.size() >= 2) {
                    // O(k) first-class DistinctGroup fast path for large top-level (distinct ...)
                    // over uninterpreted sorts (avoids O(k^2) pairwise equality atoms & clauses).
                    if (!pf && !engine_.is_proof_generation_enabled() &&
                        !engine_.is_unsat_core_enabled() &&
                        (!source || source->name().empty()) && ps.size() >= 8) {
                        Sort* rs = ps[0]->sort()->real_sort();
                        const bool is_uninterpreted = rs && !rs->is_internal() &&
                            !rs->is_datatype_sort() && !rs->is_numeric_sort() &&
                            !rs->is_bool_sort() && !rs->is_array_sort() &&
                            !rs->is_bitvec_sort() && !rs->is_fp_sort() && !rs->is_rm_sort() &&
                            !rs->is_finite_field_sort() && !rs->is_string_sort() &&
                            !rs->is_reglan_sort() && rs->symbol()->cardinality() < 0;
                        if (is_uninterpreted) {
                            bool has_up = false;
                            for (ITheory* th : engine_.theories()) {
                                if (th->name() == "UserPropagator") {
                                    has_up = true;
                                    break;
                                }
                            }
                            if (!has_up) {
                                std::vector<CCTerm*> members;
                                members.reserve(ps.size());
                                for (Term* p : ps) {
                                    Term* lifted = lift_term_ites_and_aux(p, source);
                                    members.push_back(create_cc_term(lifted, source));
                                }
                                if (Clause* conflict = cc_.add_distinct_group(std::move(members))) {
                                    std::vector<Literal> clits(conflict->literals().begin(),
                                                               conflict->literals().end());
                                    add_clause(std::move(clits), source, f);
                                }
                                continue;
                            }
                        }
                    }
                    for (size_t i = 0; i < ps.size(); ++i) {
                        for (size_t j = i + 1; j < ps.size(); ++j) {
                            if (pf) {
                                Term* neq = mk_raw_not(mk_raw_eq(ps[i], ps[j]));
                                Term* r1[1] = {neq};
                                Term* pf_ij = mk_res_step(f, pf, mk_res_axiom(ResoluteRule::DISTINCT_MINUS, {mk_raw_not(f), neq}));
                                add_clause({encode_eq(ps[i], ps[j], source).negate()}, source, f, pf_ij, r1);
                            } else {
                                add_clause({encode_eq(ps[i], ps[j], source).negate()}, source, f);
                            }
                        }
                    }
                    continue;
                }
                if ((name == smtlib::LEQ || name == smtlib::LT || name == smtlib::GEQ || name == smtlib::GT) && ps.size() > 2) {
                    std::vector<Term*> cmp_terms;
                    if (pf) {
                        cmp_terms.reserve(ps.size() - 1);
                        for (size_t i = 0; i + 1 < ps.size(); ++i) cmp_terms.push_back(th_.term(app->function(), ps[i], ps[i + 1]));
                    }
                    Term* conj = pf ? th_.term(th_.and_fun(), cmp_terms) : nullptr;
                    Term* conj_pf = nullptr;
                    if (pf) {
                        Term* eq_fc = mk_raw_eq(f, conj);
                        Term* exp_pf = mk_res_axiom(ResoluteRule::EXPAND, {eq_fc});
                        Term* iff_ax = mk_res_axiom(ResoluteRule::IFF_MINUS1, {mk_raw_not(eq_fc), mk_raw_not(f), conj});
                        conj_pf = mk_res_step(f, pf, mk_res_step(eq_fc, exp_pf, iff_ax));
                    }
                    for (size_t i = 0; i + 1 < ps.size(); ++i) {
                        if (pf) {
                            Term* and_ax = mk_res_axiom(ResoluteRule::AND_MINUS, {mk_raw_not(conj), cmp_terms[i]});
                            Term* pf_i = mk_res_step(conj, conj_pf, and_ax);
                            Term* r1[1] = {cmp_terms[i]};
                            add_clause({encode_ineq(name, ps[i], ps[i + 1], source)}, source, f, pf_i, r1);
                        } else {
                            add_clause({encode_ineq(name, ps[i], ps[i + 1], source)}, source, f);
                        }
                    }
                    continue;
                }
                if (name == smtlib::ITE && ps.size() == 3) {
                    Literal c = get_literal(ps[0], true, true, source);
                    Literal t = get_literal(ps[1], true, false, source);
                    Literal e = get_literal(ps[2], true, false, source);
                    if (pf) {
                        Term* nc = mk_raw_not(ps[0]);
                        Term* r1[2] = {nc, ps[1]};
                        Term* r2[2] = {ps[0], ps[2]};
                        Term* pf1 = mk_res_step(f, pf, mk_res_axiom(ResoluteRule::ITE1, {mk_raw_not(f), nc, ps[1]}));
                        Term* pf2 = mk_res_step(f, pf, mk_res_axiom(ResoluteRule::ITE2, {mk_raw_not(f), ps[0], ps[2]}));
                        add_clause({c.negate(), t}, source, f, pf1, r1);
                        add_clause({c, e}, source, f, pf2, r2);
                    } else {
                        add_clause({c.negate(), t}, source, f);
                        add_clause({c, e}, source, f);
                    }
                    continue;
                }
                if (name == smtlib::XOR && ps.size() == 2) {
                    Literal la = get_literal(ps[0], true, true, source);
                    Literal lb = get_literal(ps[1], true, true, source);
                    if (pf) {
                        Term* n0 = mk_raw_not(ps[0]);
                        Term* n1 = mk_raw_not(ps[1]);
                        Term* r1[2] = {n0, n1};
                        Term* r2[2] = {ps[0], ps[1]};
                        Term* pf1 = mk_res_step(f, pf, mk_res_axiom(ResoluteRule::XOR_MINUS, {mk_raw_not(f), n0, n1}));
                        Term* pf2 = mk_res_step(f, pf, mk_res_axiom(ResoluteRule::XOR_MINUS, {mk_raw_not(f), ps[0], ps[1]}));
                        add_clause({la.negate(), lb.negate()}, source, f, pf1, r1);
                        add_clause({la, lb}, source, f, pf2, r2);
                    } else {
                        add_clause({la.negate(), lb.negate()}, source, f);
                        add_clause({la, lb}, source, f);
                    }
                    continue;
                }
            }
            Literal lit = get_literal(f, true, false, source);
            Term* raw1[1] = {f};
            add_clause({lit}, source, f, pf, raw1);
            continue;
        }

        if (f == th_.false_term()) continue;
        if (f == th_.true_term()) {
            Term* raw1[1] = {mk_raw_not(f)};
            add_clause({}, source, f, pf, raw1);
            continue;
        }
        if (f->is_quantified()) {
            auto* q = f->as_quant();
            auto fvs = q->subformula()->free_vars();
            bool any_used = false;
            for (TermVariable* bv : q->variables()) {
                for (TermVariable* fv : fvs) {
                    if (bv == fv) { any_used = true; break; }
                }
                if (any_used) break;
            }
            if (!any_used) {
                Term* sub_pf = nullptr;
                if (pf) {
                    ProofTracker pt(th_, true);
                    ResoluteRule r = q->is_exists() ? ResoluteRule::EXISTS_PLUS : ResoluteRule::FORALL_PLUS;
                    sub_pf = pt.resolve(f, pf, pt.axiom(r, std::array<Term*, 2>{f, mk_raw_not(q->subformula())}));
                }
                stack.push_back({q->subformula(), sub_pf, false});
                continue;
            }
            if (q->is_forall()) {
                Term* sk = skolemize(q, false, source);
                Term* sk_pf = nullptr;
                if (pf) {
                    ProofTracker pt(th_, true);
                    sk_pf = pt.resolve(f, pf, pt.axiom(ResoluteRule::FORALL_PLUS,
                                                       std::array<Term*, 2>{f, sk}));
                }
                stack.push_back({sk, sk_pf, true});
                continue;
            }
            saw_incomplete_ = true;
            if (th_.logic().is_bit_vector() && term_has_bv_local(f)) saw_nonquant_incomplete_ = true;
            if (quant_) {
                std::vector<std::vector<Term*>> pats;
                if (pattern_map_) {
                    if (auto pit = pattern_map_->find(f); pit != pattern_map_->end()) pats = pit->second;
                }
                quant_->register_quantified(true_lit_, q, false, pats, source, pf);
            }
            continue;
        }
        if (f->is_application() && !f->as_app()->function()->is_uninterpreted()) {
            auto* app = f->as_app();
            std::string_view name = app->function()->name();
            auto ps = app->parameters();
            if (name == smtlib::NOT && ps.size() == 1) {
                Term* inner_pf = nullptr;
                if (pf) {
                    Term* outer = mk_raw_not(f);
                    inner_pf = mk_res_step(outer, pf, mk_res_axiom(ResoluteRule::NOT_MINUS, {mk_raw_not(outer), ps[0]}));
                }
                stack.push_back({ps[0], inner_pf, true});
                continue;
            }
            if (name == smtlib::OR) {
                for (size_t i = ps.size(); i-- > 0;) {
                    Term* sub = ps[i];
                    Term* sub_pf = pf ? mk_res_step(f, pf, mk_res_axiom(ResoluteRule::OR_PLUS, {f, mk_raw_not(sub)})) : nullptr;
                    stack.push_back({sub, sub_pf, false});
                }
                continue;
            }
            if (name == smtlib::AND) {
                std::vector<Literal> cl;
                cl.reserve(ps.size());
                std::vector<Term*> raw_lits;
                if (pf) raw_lits.reserve(ps.size());
                for (Term* sub : ps) {
                    cl.push_back(get_literal(sub, false, true, source).negate());
                    if (pf) raw_lits.push_back(mk_raw_not(sub));
                }
                Term* cl_pf = nullptr;
                if (pf && !raw_lits.empty()) {
                    std::vector<Term*> ax{f};
                    ax.insert(ax.end(), raw_lits.begin(), raw_lits.end());
                    cl_pf = mk_res_step(f, pf, mk_res_axiom(ResoluteRule::AND_PLUS, ax));
                }
                add_clause(std::move(cl), source, f, cl_pf, raw_lits);
                continue;
            }
            if (name == smtlib::IMPLIES) {
                if (!ps.empty()) {
                    Term* last_pf = pf
                        ? mk_res_step(f, pf, mk_res_axiom(ResoluteRule::IMP_PLUS, {f, mk_raw_not(ps.back())}))
                        : nullptr;
                    stack.push_back({ps.back(), last_pf, false});
                    for (size_t i = ps.size() - 1; i-- > 0;) {
                        Term* sub_pf = pf
                            ? mk_res_step(f, pf, mk_res_axiom(ResoluteRule::IMP_PLUS, {f, ps[i]}))
                            : nullptr;
                        stack.push_back({ps[i], sub_pf, true});
                    }
                }
                continue;
            }
            if (name == smtlib::EQUALS && ps.size() == 2 && ps[0]->sort()->is_bool_sort()) {
                Literal la = get_literal(ps[0], true, true, source);
                Literal lb = get_literal(ps[1], true, true, source);
                if (pf) {
                    Term* n0 = mk_raw_not(ps[0]);
                    Term* n1 = mk_raw_not(ps[1]);
                    Term* r1[2] = {n0, n1};
                    Term* r2[2] = {ps[0], ps[1]};
                    Term* pf1 = mk_res_step(f, pf, mk_res_axiom(ResoluteRule::IFF_PLUS1, {f, n0, n1}));
                    Term* pf2 = mk_res_step(f, pf, mk_res_axiom(ResoluteRule::IFF_PLUS2, {f, ps[0], ps[1]}));
                    add_clause({la.negate(), lb.negate()}, source, f, pf1, r1);
                    add_clause({la, lb}, source, f, pf2, r2);
                } else {
                    add_clause({la.negate(), lb.negate()}, source, f);
                    add_clause({la, lb}, source, f);
                }
                bool a_cc = ps[0]->is_application() && (ps[0]->as_app()->function()->name() == smtlib::SELECT || ps[0]->as_app()->function()->is_uninterpreted());
                bool b_cc = ps[1]->is_application() && (ps[1]->as_app()->function()->name() == smtlib::SELECT || ps[1]->as_app()->function()->is_uninterpreted());
                if (a_cc || b_cc) {
                    CCTerm* ca = create_cc_term(ps[0], source);
                    CCTerm* cb = create_cc_term(ps[1], source);
                    CCEquality* ceq = cc_.create_equality(ca, cb, th_.mk_eq(ca->flat_term(), cb->flat_term()));
                    if (ceq) {
                        Term* r1[1] = {mk_raw_not(f)};
                        add_clause({ceq->get_neg_lit()}, source, f, pf, pf ? std::span<Term* const>(r1, 1) : std::span<Term* const>{});
                    }
                }
                continue;
            }
            if (name == smtlib::ITE && ps.size() == 3) {
                Literal c = get_literal(ps[0], true, true, source);
                Literal t = get_literal(ps[1], false, true, source);
                Literal e = get_literal(ps[2], false, true, source);
                if (pf) {
                    Term* nc = mk_raw_not(ps[0]);
                    Term* nt = mk_raw_not(ps[1]);
                    Term* ne = mk_raw_not(ps[2]);
                    Term* r1[2] = {nc, nt};
                    Term* r2[2] = {ps[0], ne};
                    Term* pf1 = mk_res_step(f, pf, mk_res_axiom(ResoluteRule::ITE1, {f, nc, nt}));
                    Term* pf2 = mk_res_step(f, pf, mk_res_axiom(ResoluteRule::ITE2, {f, ps[0], ne}));
                    add_clause({c.negate(), t.negate()}, source, f, pf1, r1);
                    add_clause({c, e.negate()}, source, f, pf2, r2);
                } else {
                    add_clause({c.negate(), t.negate()}, source, f);
                    add_clause({c, e.negate()}, source, f);
                }
                continue;
            }
        }
        Literal lit = get_literal(f, false, true, source);
        Term* raw1[1] = {mk_raw_not(f)};
        add_clause({lit.negate()}, source, f, pf, raw1);
    }
}

void Clausifier::add_formula(Term* formula, const SourceAnnotation* source) {
    Term* raw = (source && source->orig_formula()) ? source->orig_formula() : formula;
    Term* p = nullptr;
    Term* root_pf = nullptr;
    const bool track_raw = engine_.is_proof_generation_enabled() &&
                           (!th_.logic().is_bit_vector() || !term_contains_bv_sort(raw));
    if (track_raw) {
        ProofTracker pt(th_, true);
        Term* raw_top = raw;
        while (raw_top && raw_top->is_annotated()) raw_top = raw_top->as_annot()->subterm();
        Term* cur = raw_top;
        Term* eq_pf = nullptr;
        for (int round = 0; round < 4; ++round) {
            Term* start = cur;
            auto [tu, pfu] = pt.unlet_with_proof(cur);
            if (pfu && cur != tu) {
                eq_pf = eq_pf ? pt.transitivity(raw_top, cur, tu, eq_pf, pfu) : pfu;
                cur = tu;
            }
            auto [te, pfe] = pt.expand_defs_with_proof(cur);
            if (pfe && cur != te) {
                eq_pf = eq_pf ? pt.transitivity(raw_top, cur, te, eq_pf, pfe) : pfe;
                cur = te;
            }
            if (cur == start) break;
        }
        auto [t3, pf3] = pt.strip_annotations_with_proof(cur);
        if (pf3 && cur != t3) {
            eq_pf = eq_pf ? pt.transitivity(raw_top, cur, t3, eq_pf, pf3) : pf3;
            cur = t3;
        }
        if (term_contains_datatype(cur)) {
            auto [tm, pfm] = pt.lower_match_with_proof(cur);
            if (pfm && cur != tm) {
                eq_pf = eq_pf ? pt.transitivity(raw_top, cur, tm, eq_pf, pfm) : pfm;
                cur = tm;
                t3 = tm;
            }
        }
        p = preprocess(t3);
        if (p == t3) {
            Term* a_pf = pt.asserted(raw);
            root_pf = (eq_pf && raw_top != p) ? pt.modus_ponens(a_pf, raw_top, p, eq_pf) : a_pf;
        } else if (p == th_.false_term()) {
            Term* a_pf = pt.asserted(raw);
            Term* t3_pf = (eq_pf && raw_top != t3) ? pt.modus_ponens(a_pf, raw_top, t3, eq_pf) : a_pf;
            Term* empty_raw[1] = {t3};
            if (Term* br = try_bridge_clause_proof(t3_pf, empty_raw, {})) {
                root_pf = br;
            } else {
                root_pf = mk_res_assume(p);
            }
        } else {
            root_pf = mk_res_assume(p);
        }
    } else {
        p = preprocess(formula);
        root_pf = engine_.is_proof_generation_enabled() ? mk_res_assume(p) : nullptr;
    }
    // Assert any BV-to-Int range axioms produced during lowering
    if (th_.logic().is_bit_vector()) {
        if (bv2int_.saw_incomplete()) { saw_incomplete_ = true; saw_nonquant_incomplete_ = true; }
        for (const auto& meta : bv2int_.bv_array_meta()) {
            arr_.set_bv_array_info(meta.lifted_arr, meta.idx_bw, meta.elem_bw);
        }
        auto axioms = bv2int_.range_axioms();
        bv2int_.clear_axioms();
        for (Term* ax : axioms) {
            assert_pos(ax, source);
        }
    }
    assert_pending_lambda_axioms(source);
    assert_pos(p, source, root_pf);
}

void Clausifier::assert_pending_lambda_axioms(const SourceAnnotation* source) {
    while (!lambda_axioms_.empty()) {
        auto pending = std::move(lambda_axioms_);
        lambda_axioms_.clear();
        for (Term* ax : pending) {
            Term* pax = preprocess(ax);
            if (th_.logic().is_bit_vector()) {
                if (bv2int_.saw_incomplete()) { saw_incomplete_ = true; saw_nonquant_incomplete_ = true; }
                for (const auto& meta : bv2int_.bv_array_meta()) {
                    arr_.set_bv_array_info(meta.lifted_arr, meta.idx_bw, meta.elem_bw);
                }
                auto axioms = bv2int_.range_axioms();
                bv2int_.clear_axioms();
                for (Term* bax : axioms) assert_pos(bax, source);
            }
            assert_pos(pax, source);
        }
    }
}

void Clausifier::add_derived_formula(Term* formula, const SourceAnnotation* source,
                                     ResoluteRule rule, std::string_view param) {
    Term* p = preprocess(formula);
    if (th_.logic().is_bit_vector()) {
        if (bv2int_.saw_incomplete()) { saw_incomplete_ = true; saw_nonquant_incomplete_ = true; }
        for (const auto& meta : bv2int_.bv_array_meta()) {
            arr_.set_bv_array_info(meta.lifted_arr, meta.idx_bw, meta.elem_bw);
        }
        auto axioms = bv2int_.range_axioms();
        bv2int_.clear_axioms();
        for (Term* ax : axioms) assert_pos(ax, source);
    }
    assert_pending_lambda_axioms(source);
    Term* pf = nullptr;
    if (engine_.is_proof_generation_enabled()) {
        ProofTracker pt(th_, true);
        pf = pt.axiom(rule, std::span<Term* const>(&p, 1), param);
    }
    assert_pos(p, source, pf);
}

void Clausifier::add_quant_inst(Literal guard_lit, QuantifiedFormula* q, bool positive,
                                Term* raw_pos_inst, const SourceAnnotation* source,
                                Term* guard_pf) {
    const bool use_native = engine_.is_proof_generation_enabled() && q && raw_pos_inst &&
                            (!th_.logic().is_bit_vector() ||
                             (!term_contains_bv_sort(q) && !term_contains_bv_sort(raw_pos_inst))) &&
                            (guard_lit != true_lit_ || guard_pf != nullptr);
    if (!use_native) {
        Term* inst = positive ? raw_pos_inst : th_.mk_not(raw_pos_inst);
        Term* guarded = th_.mk_implies(guard_lit.get_smt_formula(th_), inst);
        add_derived_formula(guarded, source, ResoluteRule::ORACLE, "quantInst");
        return;
    }
    ProofTracker pt(th_, true);
    if (guard_lit == true_lit_ && guard_pf) {
        if (positive) {
            Term* ax = pt.axiom(ResoluteRule::FORALL_MINUS, std::array<Term*, 2>{mk_raw_not(q), raw_pos_inst});
            Term* inst_pf = pt.resolve(q, guard_pf, ax);
            assert_pos(raw_pos_inst, source, inst_pf);
        } else {
            Term* ax = pt.axiom(ResoluteRule::EXISTS_PLUS, std::array<Term*, 2>{q, mk_raw_not(raw_pos_inst)});
            Term* inst_pf = pt.resolve(q, guard_pf, ax);
            assert_neg(raw_pos_inst, source, inst_pf);
        }
        return;
    }
    if (positive) {
        Term* r2[2] = {mk_raw_not(q), raw_pos_inst};
        Term* ax = pt.axiom(ResoluteRule::FORALL_MINUS, r2);
        add_clause({guard_lit.negate(), get_literal(raw_pos_inst, true, false, source)}, source, q, ax, r2);
    } else {
        Term* r2[2] = {q, mk_raw_not(raw_pos_inst)};
        Term* ax = pt.axiom(ResoluteRule::EXISTS_PLUS, r2);
        add_clause({guard_lit.negate(), get_literal(raw_pos_inst, false, true, source).negate()}, source, q, ax, r2);
    }
}

Literal Clausifier::to_literal(Term* formula, const SourceAnnotation* source) {
    Term* p = preprocess(formula);
    if (th_.logic().is_bit_vector()) {
        if (bv2int_.saw_incomplete()) { saw_incomplete_ = true; saw_nonquant_incomplete_ = true; }
        for (const auto& meta : bv2int_.bv_array_meta()) {
            arr_.set_bv_array_info(meta.lifted_arr, meta.idx_bw, meta.elem_bw);
        }
        auto axioms = bv2int_.range_axioms();
        bv2int_.clear_axioms();
        for (Term* ax : axioms) assert_pos(ax, source);
    }
    assert_pending_lambda_axioms(source);
    return get_literal(p, true, true, source);
}

Literal Clausifier::lookup_or_emit_gate(Term* orig, GateOp op, std::vector<Literal> norm_lits,
                                        bool flip, bool need_pos, bool need_neg,
                                        const SourceAnnotation* source) {
    GateKey key;
    key.op = op;
    key.lits.reserve(norm_lits.size());
    for (Literal l : norm_lits) key.lits.push_back(l.raw());

    bool eff_pos = flip ? need_neg : need_pos;
    bool eff_neg = flip ? need_pos : need_neg;

    auto it = gate_cache_.find(key);
    if (it != gate_cache_.end()) {
        ++gate_cache_hits_;
        Literal p = it->second.lit;
        uint8_t old_f = it->second.flags;
        bool do_pos = eff_pos && ((old_f & 1u) == 0);
        bool do_neg = eff_neg && ((old_f & 2u) == 0);
        if (do_pos || do_neg) {
            gate_cache_undo_.emplace_back(key, old_f);
            if (do_pos) it->second.flags |= 1u;
            if (do_neg) it->second.flags |= 2u;
            if (op == GateOp::AND) {
                if (do_pos) {
                    for (Literal sl : norm_lits) add_clause({p.negate(), sl}, source, orig);
                }
                if (do_neg) {
                    std::vector<Literal> cl{p};
                    for (Literal sl : norm_lits) cl.push_back(sl.negate());
                    add_clause(std::move(cl), source, orig);
                }
            } else if (op == GateOp::XOR2) {
                Literal a = norm_lits[0];
                Literal b = norm_lits[1];
                if (do_pos) {
                    add_clause({p.negate(), a.negate(), b.negate()}, source, orig);
                    add_clause({p.negate(), a, b}, source, orig);
                }
                if (do_neg) {
                    add_clause({p, a.negate(), b}, source, orig);
                    add_clause({p, a, b.negate()}, source, orig);
                }
            } else { // GateOp::ITE
                Literal c = norm_lits[0];
                Literal t = norm_lits[1];
                Literal e = norm_lits[2];
                if (do_pos) {
                    add_clause({p.negate(), c.negate(), t}, source, orig);
                    add_clause({p.negate(), c, e}, source, orig);
                }
                if (do_neg) {
                    add_clause({p, c.negate(), t.negate()}, source, orig);
                    add_clause({p, c, e.negate()}, source, orig);
                }
            }
        }
        Literal res = flip ? p.negate() : p;
        if (lit_cache_.find(orig) == lit_cache_.end()) {
            lit_cache_[orig] = res;
            lit_cache_order_.push_back(orig);
        }
        return res;
    }

    BooleanVarAtom* v = engine_.create_bool_var(orig);
    Literal p = v->get_pos_lit();
    uint8_t new_f = static_cast<uint8_t>((eff_pos ? 1u : 0u) | (eff_neg ? 2u : 0u));
    gate_cache_.emplace(key, GateEntry{p, new_f});
    gate_cache_undo_.emplace_back(std::move(key), static_cast<uint8_t>(0xFFu));

    if (op == GateOp::AND) {
        if (eff_pos) {
            for (Literal sl : norm_lits) add_clause({p.negate(), sl}, source, orig);
        }
        if (eff_neg) {
            std::vector<Literal> cl{p};
            for (Literal sl : norm_lits) cl.push_back(sl.negate());
            add_clause(std::move(cl), source, orig);
        }
    } else if (op == GateOp::XOR2) {
        Literal a = norm_lits[0];
        Literal b = norm_lits[1];
        if (eff_pos) {
            add_clause({p.negate(), a.negate(), b.negate()}, source, orig);
            add_clause({p.negate(), a, b}, source, orig);
        }
        if (eff_neg) {
            add_clause({p, a.negate(), b}, source, orig);
            add_clause({p, a, b.negate()}, source, orig);
        }
    } else { // GateOp::ITE
        Literal c = norm_lits[0];
        Literal t = norm_lits[1];
        Literal e = norm_lits[2];
        if (eff_pos) {
            add_clause({p.negate(), c.negate(), t}, source, orig);
            add_clause({p.negate(), c, e}, source, orig);
        }
        if (eff_neg) {
            add_clause({p, c.negate(), t.negate()}, source, orig);
            add_clause({p, c, e.negate()}, source, orig);
        }
    }

    Literal res = flip ? p.negate() : p;
    if (lit_cache_.find(orig) == lit_cache_.end()) {
        lit_cache_[orig] = res;
        lit_cache_order_.push_back(orig);
    }
    return res;
}

bool Clausifier::try_encode_cached_gate(Term* f, bool need_pos, bool need_neg,
                                        const SourceAnnotation* source, Literal& out_lit) {
    if (!f->is_application()) return false;
    uint8_t req = static_cast<uint8_t>((need_pos ? 1u : 0u) | (need_neg ? 2u : 0u));
    if (auto lit_it = lit_cache_.find(f); lit_it != lit_cache_.end()) {
        auto df_it = def_flags_.find(f);
        if (df_it != def_flags_.end() && (df_it->second & req) == req) {
            out_lit = lit_it->second;
            return true;
        }
        // Keep the already-cached literal for `f` instead of letting lookup_or_emit_gate
        // mint a second literal under a different gate key when polarities are upgraded.
        return false;
    }
    auto record_gate_lit = [&](Literal res) {
        if (lit_cache_.find(f) == lit_cache_.end()) {
            lit_cache_[f] = res;
            lit_cache_order_.push_back(f);
        }
        uint8_t& flags = def_flags_[f];
        if ((flags & req) != req) {
            def_flags_undo_.emplace_back(f, flags);
            flags |= req;
        }
    };
    auto* app = f->as_app();
    if (app->function()->is_uninterpreted() && !app->function()->is_tester()) {
        return false;
    }
    std::string_view name = app->function()->name();
    auto ps = app->parameters();

    auto is_cc_bool = [](Term* t) noexcept {
        return t->is_application() && t->as_app()->num_params() > 0 &&
               (t->as_app()->function()->name() == smtlib::SELECT ||
                t->as_app()->function()->is_uninterpreted());
    };

    auto lit_det_key = [](Literal l) noexcept -> uint64_t {
        DPLLAtom* a = l.get_atom();
        return a ? ((a->seq_id() << 1) | (l.is_negated() ? 1ULL : 0ULL))
                 : (l.is_negated() ? 1ULL : 0ULL);
    };

    auto canon_and = [&](std::vector<Literal> lits, bool flip) -> Literal {
        std::sort(lits.begin(), lits.end(), [&](Literal x, Literal y) {
            return lit_det_key(x) < lit_det_key(y);
        });
        std::vector<Literal> uniq;
        uniq.reserve(lits.size());
        for (Literal l : lits) {
            if (l == false_lit_) return flip ? true_lit_ : false_lit_;
            if (l == true_lit_) continue;
            if (!uniq.empty() && uniq.back() == l) continue;
            if (!uniq.empty() && uniq.back() == l.negate()) return flip ? true_lit_ : false_lit_;
            uniq.push_back(l);
        }
        if (uniq.empty()) return flip ? false_lit_ : true_lit_;
        if (uniq.size() == 1) return flip ? uniq[0].negate() : uniq[0];
        return lookup_or_emit_gate(f, GateOp::AND, std::move(uniq), flip, need_pos, need_neg, source);
    };

    auto canon_xor2 = [&](Literal a, Literal b, bool flip) -> Literal {
        bool neg_flip = false;
        if (a.is_negated()) { a = a.negate(); neg_flip = !neg_flip; }
        if (b.is_negated()) { b = b.negate(); neg_flip = !neg_flip; }
        bool eff_flip = flip ^ neg_flip;
        if (a == b) return eff_flip ? true_lit_ : false_lit_;
        if (a == true_lit_) return eff_flip ? b : b.negate();
        if (b == true_lit_) return eff_flip ? a : a.negate();
        if (a == false_lit_) return eff_flip ? b.negate() : b;
        if (b == false_lit_) return eff_flip ? a.negate() : a;
        if (lit_det_key(b) < lit_det_key(a)) std::swap(a, b);
        return lookup_or_emit_gate(f, GateOp::XOR2, {a, b}, eff_flip, need_pos, need_neg, source);
    };

    if (name == smtlib::AND && !ps.empty()) {
        std::vector<Literal> lits;
        lits.reserve(ps.size());
        for (Term* sub : ps) lits.push_back(get_literal(sub, need_pos, need_neg, source));
        out_lit = canon_and(std::move(lits), false);
        record_gate_lit(out_lit);
        return true;
    }
    if (name == smtlib::OR && !ps.empty()) {
        std::vector<Literal> lits;
        lits.reserve(ps.size());
        for (Term* sub : ps) lits.push_back(get_literal(sub, need_pos, need_neg, source).negate());
        out_lit = canon_and(std::move(lits), true);
        record_gate_lit(out_lit);
        return true;
    }
    if (name == smtlib::IMPLIES && ps.size() >= 2) {
        std::vector<Literal> lits;
        lits.reserve(ps.size());
        for (size_t i = 0; i + 1 < ps.size(); ++i) {
            lits.push_back(get_literal(ps[i], need_neg, need_pos, source));
        }
        lits.push_back(get_literal(ps.back(), need_pos, need_neg, source).negate());
        out_lit = canon_and(std::move(lits), true);
        record_gate_lit(out_lit);
        return true;
    }
    if (name == smtlib::XOR && ps.size() == 2) {
        Literal a = get_literal(ps[0], true, true, source);
        Literal b = get_literal(ps[1], true, true, source);
        out_lit = canon_xor2(a, b, false);
        record_gate_lit(out_lit);
        return true;
    }
    if (name == smtlib::EQUALS && ps.size() == 2 && ps[0]->sort()->is_bool_sort() &&
        !is_cc_bool(ps[0]) && !is_cc_bool(ps[1])) {
        Literal a = get_literal(ps[0], true, true, source);
        Literal b = get_literal(ps[1], true, true, source);
        out_lit = canon_xor2(a, b, true);
        record_gate_lit(out_lit);
        return true;
    }
    if (name == smtlib::ITE && ps.size() == 3) {
        Literal c = get_literal(ps[0], true, true, source);
        Literal t = get_literal(ps[1], need_pos, need_neg, source);
        Literal e = get_literal(ps[2], need_pos, need_neg, source);
        if (c == true_lit_) out_lit = t;
        else if (c == false_lit_) out_lit = e;
        else if (t == e) out_lit = t;
        else if (t == true_lit_) out_lit = canon_and({c.negate(), e.negate()}, true);
        else if (e == false_lit_) out_lit = canon_and({c, t}, false);
        else if (t == false_lit_) out_lit = canon_and({c.negate(), e}, false);
        else if (e == true_lit_) out_lit = canon_and({c, t.negate()}, true);
        else if (t == e.negate()) out_lit = canon_xor2(c, e, false);
        else if (c == t) out_lit = canon_and({c.negate(), e.negate()}, true);
        else if (c == t.negate()) out_lit = canon_and({c.negate(), e}, false);
        else if (c == e) out_lit = canon_and({c, t}, false);
        else if (c == e.negate()) out_lit = canon_and({c, t.negate()}, true);
        else {
            bool flip = false;
            if (c.is_negated()) { c = c.negate(); std::swap(t, e); }
            if (t.is_negated()) { t = t.negate(); e = e.negate(); flip = true; }
            out_lit = lookup_or_emit_gate(f, GateOp::ITE, {c, t, e}, flip, need_pos, need_neg, source);
        }
        record_gate_lit(out_lit);
        return true;
    }
    return false;
}

} // namespace helix
