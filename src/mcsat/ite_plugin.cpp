#include "mcsat/ite_plugin.hpp"

namespace helix::mcsat {

void ItePlugin::new_term_notify(TermId pos_term, TrailToken& prop) {
    auto& terms = ctx_->terms();
    const TermKind k = terms.kind(pos_term);
    if (k == TermKind::ARITH_ITE) {
        const TermNode& n = terms.node(pos_term);
        const TermId c = n.children[0];
        const RationalPoly t_poly = RationalPoly::from_var(pos_term);
        const TermId eq_then = terms.mk_rpoly_eq(t_poly, n.ite_then);
        const TermId eq_else = terms.mk_rpoly_eq(t_poly, n.ite_else);

        const TermId imp1 = terms.mk_implies(c, eq_then);
        const TermId imp2 = terms.mk_implies(negate_term(c), eq_else);
        const TermId disj = terms.mk_or(eq_then, eq_else);

        prop.definition_lemma(imp1, pos_term);
        prop.definition_lemma(imp2, pos_term);
        prop.definition_lemma(disj, pos_term);
    } else if (k == TermKind::TERM_ITE) {
        const TermNode& n = terms.node(pos_term);
        const TermId c = n.children[0];
        const TermId eq_then = terms.mk_term_eq(pos_term, n.children[1]);
        const TermId eq_else = terms.mk_term_eq(pos_term, n.children[2]);

        const TermId imp1 = terms.mk_implies(c, eq_then);
        const TermId imp2 = terms.mk_implies(negate_term(c), eq_else);
        const TermId disj = terms.mk_or(eq_then, eq_else);

        prop.definition_lemma(imp1, pos_term);
        prop.definition_lemma(imp2, pos_term);
        prop.definition_lemma(disj, pos_term);
    }
}

} // namespace helix::mcsat
