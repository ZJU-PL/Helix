#include "tptp/tptp_tf1.hpp"

#include <algorithm>
#include <cstdint>
#include <memory>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::tptp::detail {

std::unique_ptr<TptpTerm> Tf1Monomorphizer::preprocess_term(const TptpTerm& t,
                                          uint32_t outer_val_univ,
                                          const std::unordered_set<std::string>& bound_tvars,
                                          const TypeSubst& sk_sub) {
    auto out = std::make_unique<TptpTerm>();
    out->kind = t.kind;
    out->name = t.name;
    out->is_defined = t.is_defined;
    out->line = t.line;

    if (t.kind == TptpTerm::Kind::Ite) {
        if (t.ite_cond) {
            out->ite_cond = preprocess_and_skolemize(
                *t.ite_cond, Polarity::Bipolar, outer_val_univ, bound_tvars, sk_sub);
        }
        for (const auto& a : t.args) {
            out->args.push_back(preprocess_term(*a, outer_val_univ, bound_tvars, sk_sub));
        }
        return out;
    }

    if (t.kind == TptpTerm::Kind::Let) {
        out->let_bindings.reserve(t.let_bindings.size());
        for (const auto& b : t.let_bindings) {
            TptpLetBinding nb;
            nb.name = b.name;
            nb.params = b.params;
            nb.type = b.type;
            nb.line = b.line;
            if (!nb.type.ret_type.name.empty()) {
                validate_type_node(nb.type.ret_type, bound_tvars, nb.line);
                nb.type.ret_type = subst_type_node(nb.type.ret_type, sk_sub);
            }
            if (b.term_def) {
                nb.term_def = preprocess_term(*b.term_def, outer_val_univ, bound_tvars, sk_sub);
            }
            if (b.form_def) {
                nb.form_def = preprocess_and_skolemize(
                    *b.form_def, Polarity::Bipolar, outer_val_univ, bound_tvars, sk_sub);
            }
            out->let_bindings.push_back(std::move(nb));
        }
        for (const auto& a : t.args) {
            out->args.push_back(preprocess_term(*a, outer_val_univ, bound_tvars, sk_sub));
        }
        return out;
    }

    if (t.kind == TptpTerm::Kind::App && !t.is_defined) {
        auto it = sym_decls_.find(t.name);
        if (it != sym_decls_.end() && !it->second.type_params.empty()) {
            const size_t n_tp = it->second.type_params.size();
            const size_t n_val = it->second.arg_types.size();
            if (t.args.size() != n_tp + n_val) {
                throw TptpTranslationError("Arity mismatch for polymorphic symbol '" + t.name +
                                           "' at line " + std::to_string(t.line) + ": expected " +
                                           std::to_string(n_tp) + " type arg(s) + " +
                                           std::to_string(n_val) + " value arg(s), got " +
                                           std::to_string(t.args.size()));
            }
            out->args.reserve(t.args.size());
            for (size_t i = 0; i < n_tp; ++i) {
                TptpTypeNode tn = term_to_type_node(*t.args[i], bound_tvars);
                tn = subst_type_node(tn, sk_sub);
                out->args.push_back(type_node_to_term(tn));
            }
            for (size_t i = n_tp; i < t.args.size(); ++i) {
                out->args.push_back(preprocess_term(*t.args[i], outer_val_univ, bound_tvars, sk_sub));
            }
            return out;
        }
    }

    out->args.reserve(t.args.size());
    for (const auto& a : t.args) {
        out->args.push_back(preprocess_term(*a, outer_val_univ, bound_tvars, sk_sub));
    }
    return out;
}


std::unique_ptr<TptpFormula> Tf1Monomorphizer::preprocess_and_skolemize(
    const TptpFormula& f,
    Polarity pol,
    uint32_t outer_val_univ,
    const std::unordered_set<std::string>& bound_tvars,
    const TypeSubst& sk_sub) {
    auto out = std::make_unique<TptpFormula>();
    out->kind = f.kind;
    out->pred_name = f.pred_name;
    out->is_defined_pred = f.is_defined_pred;
    out->line = f.line;

    switch (f.kind) {
        case TptpFormula::Kind::True:
        case TptpFormula::Kind::False:
        case TptpFormula::Kind::BoolVar:
            return out;
        case TptpFormula::Kind::Pred: {
            if (!f.is_defined_pred) {
                auto it = sym_decls_.find(f.pred_name);
                if (it != sym_decls_.end() && !it->second.type_params.empty()) {
                    const size_t n_tp = it->second.type_params.size();
                    const size_t n_val = it->second.arg_types.size();
                    if (f.term_args.size() != n_tp + n_val) {
                        throw TptpTranslationError("Arity mismatch for polymorphic predicate '" +
                                                   f.pred_name + "' at line " + std::to_string(f.line));
                    }
                    if (!it->second.ret_type.is_simple_atomic() || it->second.ret_type.name != "$o") {
                        throw TptpTranslationError("Non-boolean symbol '" + f.pred_name +
                                                   "' used in predicate position at line " +
                                                   std::to_string(f.line));
                    }
                    out->term_args.reserve(f.term_args.size());
                    for (size_t i = 0; i < n_tp; ++i) {
                        TptpTypeNode tn = term_to_type_node(*f.term_args[i], bound_tvars);
                        tn = subst_type_node(tn, sk_sub);
                        out->term_args.push_back(type_node_to_term(tn));
                    }
                    for (size_t i = n_tp; i < f.term_args.size(); ++i) {
                        out->term_args.push_back(
                            preprocess_term(*f.term_args[i], outer_val_univ, bound_tvars, sk_sub));
                    }
                    return out;
                }
            }
            for (const auto& a : f.term_args) {
                out->term_args.push_back(preprocess_term(*a, outer_val_univ, bound_tvars, sk_sub));
            }
            return out;
        }
        case TptpFormula::Kind::Eq:
        case TptpFormula::Kind::Neq:
            for (const auto& a : f.term_args) {
                out->term_args.push_back(preprocess_term(*a, outer_val_univ, bound_tvars, sk_sub));
            }
            return out;
        case TptpFormula::Kind::Not:
            out->sub.push_back(
                preprocess_and_skolemize(*f.sub[0], flip_polarity(pol), outer_val_univ, bound_tvars, sk_sub));
            return out;
        case TptpFormula::Kind::And:
        case TptpFormula::Kind::Or:
            for (const auto& s : f.sub) {
                out->sub.push_back(
                    preprocess_and_skolemize(*s, pol, outer_val_univ, bound_tvars, sk_sub));
            }
            return out;
        case TptpFormula::Kind::Implies:
            out->sub.push_back(
                preprocess_and_skolemize(*f.sub[0], flip_polarity(pol), outer_val_univ, bound_tvars, sk_sub));
            out->sub.push_back(
                preprocess_and_skolemize(*f.sub[1], pol, outer_val_univ, bound_tvars, sk_sub));
            return out;
        case TptpFormula::Kind::ReverseImplies:
            out->sub.push_back(
                preprocess_and_skolemize(*f.sub[0], pol, outer_val_univ, bound_tvars, sk_sub));
            out->sub.push_back(
                preprocess_and_skolemize(*f.sub[1], flip_polarity(pol), outer_val_univ, bound_tvars, sk_sub));
            return out;
        case TptpFormula::Kind::Nand:
        case TptpFormula::Kind::Nor:
            out->sub.push_back(
                preprocess_and_skolemize(*f.sub[0], flip_polarity(pol), outer_val_univ, bound_tvars, sk_sub));
            out->sub.push_back(
                preprocess_and_skolemize(*f.sub[1], flip_polarity(pol), outer_val_univ, bound_tvars, sk_sub));
            return out;
        case TptpFormula::Kind::Iff:
        case TptpFormula::Kind::Xor:
            out->sub.push_back(
                preprocess_and_skolemize(*f.sub[0], Polarity::Bipolar, outer_val_univ, bound_tvars, sk_sub));
            out->sub.push_back(
                preprocess_and_skolemize(*f.sub[1], Polarity::Bipolar, outer_val_univ, bound_tvars, sk_sub));
            return out;
        case TptpFormula::Kind::Ite:
            out->sub.push_back(
                preprocess_and_skolemize(*f.sub[0], Polarity::Bipolar, outer_val_univ, bound_tvars, sk_sub));
            out->sub.push_back(
                preprocess_and_skolemize(*f.sub[1], pol, outer_val_univ, bound_tvars, sk_sub));
            out->sub.push_back(
                preprocess_and_skolemize(*f.sub[2], pol, outer_val_univ, bound_tvars, sk_sub));
            return out;
        case TptpFormula::Kind::Let:
            out->let_bindings.reserve(f.let_bindings.size());
            for (const auto& b : f.let_bindings) {
                TptpLetBinding nb;
                nb.name = b.name;
                nb.params = b.params;
                nb.type = b.type;
                nb.line = b.line;
                if (!nb.type.ret_type.name.empty()) {
                    validate_type_node(nb.type.ret_type, bound_tvars, nb.line);
                    nb.type.ret_type = subst_type_node(nb.type.ret_type, sk_sub);
                }
                if (b.term_def) {
                    nb.term_def = preprocess_term(*b.term_def, outer_val_univ, bound_tvars, sk_sub);
                }
                if (b.form_def) {
                    nb.form_def = preprocess_and_skolemize(
                        *b.form_def, Polarity::Bipolar, outer_val_univ, bound_tvars, sk_sub);
                }
                out->let_bindings.push_back(std::move(nb));
            }
            for (const auto& s : f.sub) {
                out->sub.push_back(
                    preprocess_and_skolemize(*s, pol, outer_val_univ, bound_tvars, sk_sub));
            }
            return out;
        case TptpFormula::Kind::Forall:
        case TptpFormula::Kind::Exists: {
            bool has_tv = false;
            for (const auto& bv : f.bound_vars) {
                if (bv.is_type_var) {
                    has_tv = true;
                    break;
                }
            }

            const bool is_univ_pol =
                (pol == Polarity::Pos && f.kind == TptpFormula::Kind::Forall) ||
                (pol == Polarity::Neg && f.kind == TptpFormula::Kind::Exists);
            const bool is_exist_pol =
                (pol == Polarity::Pos && f.kind == TptpFormula::Kind::Exists) ||
                (pol == Polarity::Neg && f.kind == TptpFormula::Kind::Forall);

            if (has_tv && pol == Polarity::Bipolar) {
                throw TptpGaveUpError("Polymorphic $tType quantifier in bipolar context is not supported");
            }
            if (has_tv && is_exist_pol && outer_val_univ > 0) {
                throw TptpGaveUpError("Existential $tType quantifier under universal quantifier is not supported");
            }

            auto next_bound = bound_tvars;
            TypeSubst next_sk = sk_sub;
            std::vector<TptpTypedVar> kept_vars;
            kept_vars.reserve(f.bound_vars.size());

            for (const auto& bv : f.bound_vars) {
                if (bv.is_type_var) {
                    poly_approximated_ = true;
                    if (is_exist_pol) {
                        // Sound Skolemization to a fresh ground witness sort.
                        std::string sk_name = create_skolem_sort();
                        TptpTypeNode sk_node;
                        sk_node.kind = TptpTypeNode::Kind::Atomic;
                        sk_node.name = sk_name;
                        sk_node.line = bv.line;
                        next_sk[bv.name] = std::move(sk_node);
                        next_bound.insert(bv.name);
                    } else {
                        // Universal $tType binder: keep for monomorphization.
                        next_sk.erase(bv.name);
                        next_bound.insert(bv.name);
                        kept_vars.push_back(bv);
                    }
                } else {
                    TptpTypedVar nbv = bv;
                    if (!nbv.type_node.name.empty()) {
                        validate_type_node(nbv.type_node, next_bound, nbv.line);
                        nbv.type_node = subst_type_node(nbv.type_node, next_sk);
                        if (nbv.type_node.is_simple_atomic()) {
                            nbv.sort_name = nbv.type_node.name;
                        } else {
                            nbv.sort_name.clear();
                        }
                    }
                    kept_vars.push_back(std::move(nbv));
                }
            }

            // Track ANY enclosing universal quantifier (value OR $tType) so inner
            // existential $tType is never unsoundly 0-ary Skolemized across universal $tType.
            const uint32_t next_univ = outer_val_univ + (is_univ_pol ? 1u : 0u);
            auto body = preprocess_and_skolemize(*f.sub[0], pol, next_univ, next_bound, next_sk);
            if (kept_vars.empty()) {
                return body;
            }
            out->bound_vars = std::move(kept_vars);
            out->sub.push_back(std::move(body));
            return out;
        }
    }
    return out;
}


bool Tf1Monomorphizer::register_ground_type_impl(const TptpTypeNode& n, bool is_seed) {
    if (n.contains_var() || n.kind != TptpTypeNode::Kind::Atomic) return true;
    if (n.name == "$o" || n.name == "$tType") return true;
    if (is_seed) {
        max_seed_depth_ = std::max(max_seed_depth_, type_node_depth(n));
    }
    for (const auto& a : n.args) {
        if (!register_ground_type_impl(a, is_seed)) return false;
    }
    std::string key = canonical_type_key(n);
    if (ground_type_set_.count(key)) return true;
    if (!is_seed && ground_types_.size() >= kMaxGroundSorts) {
        caps_hit_ = true;
        return false;
    }
    ground_type_set_.insert(std::move(key));
    ground_types_.push_back(n);
    return true;
}


bool Tf1Monomorphizer::register_demanded_sym(const std::string& sym,
                           const std::vector<TptpTypeNode>& gargs,
                           bool is_seed,
                           std::vector<MonoSymInstKey>* out_frontier) {
    MonoSymInstKey key;
    key.sym = sym;
    key.arg_keys.reserve(gargs.size());
    for (const auto& g : gargs) {
        if (g.contains_var()) return true;
        if (!register_ground_type_impl(g, is_seed)) return false;
        key.arg_keys.push_back(canonical_type_key(g));
    }
    if (mono_sym_nodes_.count(key)) return true;
    if (!is_seed && mono_sym_nodes_.size() >= kMaxMonoSyms) {
        caps_hit_ = true;
        return false;
    }
    // Also register ground parameter/return types of this monomorphized symbol.
    if (auto dit = sym_decls_.find(sym); dit != sym_decls_.end()) {
        const auto& decl = dit->second;
        TypeSubst ssub;
        for (size_t i = 0; i < decl.type_params.size() && i < gargs.size(); ++i) {
            ssub[decl.type_params[i]] = gargs[i];
        }
        for (const auto& a : decl.arg_types) {
            TptpTypeNode sa = subst_type_node(a, ssub);
            if (!register_ground_type_impl(sa, is_seed)) return false;
        }
        TptpTypeNode sr = subst_type_node(decl.ret_type, ssub);
        if (!register_ground_type_impl(sr, is_seed)) return false;
    }
    mono_sym_nodes_.emplace(key, gargs);
    if (out_frontier) out_frontier->push_back(std::move(key));
    return true;
}


TptpTypeNode Tf1Monomorphizer::term_to_type_node_unchecked(const TptpTerm& t) const {
    TptpTypeNode n;
    n.line = t.line;
    if (t.kind == TptpTerm::Kind::Var) {
        n.kind = TptpTypeNode::Kind::Var;
        n.name = t.name;
        return n;
    }
    n.kind = TptpTypeNode::Kind::Atomic;
    n.name = t.name;
    n.args.reserve(t.args.size());
    for (const auto& a : t.args) n.args.push_back(term_to_type_node_unchecked(*a));
    return n;
}


void Tf1Monomorphizer::collect_poly_templates_term(const TptpTerm& t,
                                 const std::unordered_set<std::string>& outer_tparams,
                                 std::vector<PolyCallTemplate>& out) const {
    if (t.kind == TptpTerm::Kind::Ite && t.ite_cond) {
        collect_poly_templates(*t.ite_cond, outer_tparams, out);
    }
    for (const auto& b : t.let_bindings) {
        if (b.term_def) collect_poly_templates_term(*b.term_def, outer_tparams, out);
        if (b.form_def) collect_poly_templates(*b.form_def, outer_tparams, out);
    }
    size_t val_start = 0;
    if (t.kind == TptpTerm::Kind::App && !t.is_defined) {
        auto it = sym_decls_.find(t.name);
        if (it != sym_decls_.end() && !it->second.type_params.empty()) {
            const size_t n_tp = it->second.type_params.size();
            val_start = n_tp;
            PolyCallTemplate tmpl;
            tmpl.sym = t.name;
            bool only_outer = true;
            for (size_t i = 0; i < n_tp && i < t.args.size(); ++i) {
                TptpTypeNode tn = term_to_type_node_unchecked(*t.args[i]);
                std::unordered_set<std::string> vs;
                collect_type_vars_in_node(tn, vs);
                for (const auto& v : vs) {
                    if (!outer_tparams.count(v)) only_outer = false;
                    else tmpl.vars.insert(v);
                }
                tmpl.type_args.push_back(std::move(tn));
            }
            if (only_outer && !tmpl.vars.empty()) {
                out.push_back(std::move(tmpl));
            }
        }
    }
    for (size_t i = val_start; i < t.args.size(); ++i) {
        collect_poly_templates_term(*t.args[i], outer_tparams, out);
    }
}


void Tf1Monomorphizer::collect_poly_templates(const TptpFormula& f,
                            const std::unordered_set<std::string>& outer_tparams,
                            std::vector<PolyCallTemplate>& out) const {
    if (f.kind == TptpFormula::Kind::Pred && !f.is_defined_pred) {
        auto it = sym_decls_.find(f.pred_name);
        if (it != sym_decls_.end() && !it->second.type_params.empty()) {
            const size_t n_tp = it->second.type_params.size();
            PolyCallTemplate tmpl;
            tmpl.sym = f.pred_name;
            bool only_outer = true;
            for (size_t i = 0; i < n_tp && i < f.term_args.size(); ++i) {
                TptpTypeNode tn = term_to_type_node_unchecked(*f.term_args[i]);
                std::unordered_set<std::string> vs;
                collect_type_vars_in_node(tn, vs);
                for (const auto& v : vs) {
                    if (!outer_tparams.count(v)) only_outer = false;
                    else tmpl.vars.insert(v);
                }
                tmpl.type_args.push_back(std::move(tn));
            }
            if (only_outer && !tmpl.vars.empty()) {
                out.push_back(std::move(tmpl));
            }
            for (size_t i = n_tp; i < f.term_args.size(); ++i) {
                collect_poly_templates_term(*f.term_args[i], outer_tparams, out);
            }
            return;
        }
    }
    for (const auto& b : f.let_bindings) {
        if (b.term_def) collect_poly_templates_term(*b.term_def, outer_tparams, out);
        if (b.form_def) collect_poly_templates(*b.form_def, outer_tparams, out);
    }
    for (const auto& a : f.term_args) {
        collect_poly_templates_term(*a, outer_tparams, out);
    }
    // Respect shadowing of nested $tType binders.
    if (f.kind == TptpFormula::Kind::Forall || f.kind == TptpFormula::Kind::Exists) {
        bool shadows = false;
        for (const auto& bv : f.bound_vars) {
            if (bv.is_type_var && outer_tparams.count(bv.name)) {
                shadows = true;
                break;
            }
        }
        if (shadows) {
            auto inner = outer_tparams;
            for (const auto& bv : f.bound_vars) {
                if (bv.is_type_var) inner.erase(bv.name);
            }
            for (const auto& s : f.sub) collect_poly_templates(*s, inner, out);
            return;
        }
    }
    for (const auto& s : f.sub) {
        collect_poly_templates(*s, outer_tparams, out);
    }
}


bool Tf1Monomorphizer::check_inst_depths_term(const TptpTerm& t, const TypeSubst& sub, uint32_t& max_d) const {
    if (t.kind == TptpTerm::Kind::Ite && t.ite_cond) {
        if (!check_inst_depths(*t.ite_cond, sub, max_d)) return false;
    }
    for (const auto& b : t.let_bindings) {
        if (!b.type.ret_type.name.empty()) {
            TptpTypeNode tn = subst_type_node(b.type.ret_type, sub);
            max_d = std::max(max_d, type_node_depth(tn));
            if (max_d > max_allowed_depth_) return false;
        }
        if (b.term_def && !check_inst_depths_term(*b.term_def, sub, max_d)) return false;
        if (b.form_def && !check_inst_depths(*b.form_def, sub, max_d)) return false;
    }
    size_t val_start = 0;
    if (t.kind == TptpTerm::Kind::App && !t.is_defined) {
        auto it = sym_decls_.find(t.name);
        if (it != sym_decls_.end() && !it->second.type_params.empty()) {
            const size_t n_tp = it->second.type_params.size();
            val_start = n_tp;
            for (size_t i = 0; i < n_tp && i < t.args.size(); ++i) {
                TptpTypeNode tn = subst_type_node(term_to_type_node_unchecked(*t.args[i]), sub);
                max_d = std::max(max_d, type_node_depth(tn));
                if (max_d > max_allowed_depth_) return false;
            }
        }
    }
    for (size_t i = val_start; i < t.args.size(); ++i) {
        if (!check_inst_depths_term(*t.args[i], sub, max_d)) return false;
    }
    return true;
}


bool Tf1Monomorphizer::check_inst_depths(const TptpFormula& f, const TypeSubst& sub, uint32_t& max_d) const {
    for (const auto& bv : f.bound_vars) {
        if (!bv.is_type_var && !bv.type_node.name.empty()) {
            TptpTypeNode tn = subst_type_node(bv.type_node, sub);
            max_d = std::max(max_d, type_node_depth(tn));
            if (max_d > max_allowed_depth_) return false;
        }
    }
    for (const auto& b : f.let_bindings) {
        if (!b.type.ret_type.name.empty()) {
            TptpTypeNode tn = subst_type_node(b.type.ret_type, sub);
            max_d = std::max(max_d, type_node_depth(tn));
            if (max_d > max_allowed_depth_) return false;
        }
        if (b.term_def && !check_inst_depths_term(*b.term_def, sub, max_d)) return false;
        if (b.form_def && !check_inst_depths(*b.form_def, sub, max_d)) return false;
    }
    size_t val_start = 0;
    if (f.kind == TptpFormula::Kind::Pred && !f.is_defined_pred) {
        auto it = sym_decls_.find(f.pred_name);
        if (it != sym_decls_.end() && !it->second.type_params.empty()) {
            const size_t n_tp = it->second.type_params.size();
            val_start = n_tp;
            for (size_t i = 0; i < n_tp && i < f.term_args.size(); ++i) {
                TptpTypeNode tn = subst_type_node(term_to_type_node_unchecked(*f.term_args[i]), sub);
                max_d = std::max(max_d, type_node_depth(tn));
                if (max_d > max_allowed_depth_) return false;
            }
        }
    }
    for (size_t i = val_start; i < f.term_args.size(); ++i) {
        if (!check_inst_depths_term(*f.term_args[i], sub, max_d)) return false;
    }
    for (const auto& s : f.sub) {
        if (!check_inst_depths(*s, sub, max_d)) return false;
    }
    return true;
}


bool Tf1Monomorphizer::scan_ground_term(const TptpTerm& t,
                      const TypeSubst& sub,
                      bool is_seed,
                      std::vector<MonoSymInstKey>* out_frontier) {
    if (t.kind == TptpTerm::Kind::Ite && t.ite_cond) {
        if (!scan_ground_formula(*t.ite_cond, sub, is_seed, out_frontier)) return false;
    }
    for (const auto& b : t.let_bindings) {
        if (!b.type.ret_type.name.empty()) {
            TptpTypeNode tn = subst_type_node(b.type.ret_type, sub);
            if (!tn.contains_var() && !register_ground_type_impl(tn, is_seed)) return false;
        }
        if (b.term_def && !scan_ground_term(*b.term_def, sub, is_seed, out_frontier)) return false;
        if (b.form_def && !scan_ground_formula(*b.form_def, sub, is_seed, out_frontier)) return false;
    }
    size_t val_start = 0;
    if (t.kind == TptpTerm::Kind::App && !t.is_defined) {
        auto it = sym_decls_.find(t.name);
        if (it != sym_decls_.end() && !it->second.type_params.empty()) {
            const size_t n_tp = it->second.type_params.size();
            val_start = n_tp;
            std::vector<TptpTypeNode> gargs;
            gargs.reserve(n_tp);
            bool all_ground = true;
            for (size_t i = 0; i < n_tp && i < t.args.size(); ++i) {
                TptpTypeNode tn = subst_type_node(term_to_type_node_unchecked(*t.args[i]), sub);
                if (tn.contains_var()) all_ground = false;
                gargs.push_back(std::move(tn));
            }
            if (all_ground) {
                if (!register_demanded_sym(t.name, gargs, is_seed, out_frontier)) return false;
            }
        }
    }
    for (size_t i = val_start; i < t.args.size(); ++i) {
        if (!scan_ground_term(*t.args[i], sub, is_seed, out_frontier)) return false;
    }
    return true;
}


bool Tf1Monomorphizer::scan_ground_formula(const TptpFormula& f,
                         const TypeSubst& sub,
                         bool is_seed,
                         std::vector<MonoSymInstKey>* out_frontier) {
    if (f.kind == TptpFormula::Kind::Forall || f.kind == TptpFormula::Kind::Exists) {
        TypeSubst inner_sub = sub;
        for (const auto& bv : f.bound_vars) {
            if (bv.is_type_var) {
                inner_sub.erase(bv.name);
            } else if (!bv.type_node.name.empty()) {
                TptpTypeNode tn = subst_type_node(bv.type_node, inner_sub);
                if (!tn.contains_var() && !register_ground_type_impl(tn, is_seed)) return false;
            }
        }
        for (const auto& s : f.sub) {
            if (!scan_ground_formula(*s, inner_sub, is_seed, out_frontier)) return false;
        }
        return true;
    }
    for (const auto& b : f.let_bindings) {
        if (!b.type.ret_type.name.empty()) {
            TptpTypeNode tn = subst_type_node(b.type.ret_type, sub);
            if (!tn.contains_var() && !register_ground_type_impl(tn, is_seed)) return false;
        }
        if (b.term_def && !scan_ground_term(*b.term_def, sub, is_seed, out_frontier)) return false;
        if (b.form_def && !scan_ground_formula(*b.form_def, sub, is_seed, out_frontier)) return false;
    }
    size_t val_start = 0;
    if (f.kind == TptpFormula::Kind::Pred && !f.is_defined_pred) {
        auto it = sym_decls_.find(f.pred_name);
        if (it != sym_decls_.end() && !it->second.type_params.empty()) {
            const size_t n_tp = it->second.type_params.size();
            val_start = n_tp;
            std::vector<TptpTypeNode> gargs;
            gargs.reserve(n_tp);
            bool all_ground = true;
            for (size_t i = 0; i < n_tp && i < f.term_args.size(); ++i) {
                TptpTypeNode tn = subst_type_node(term_to_type_node_unchecked(*f.term_args[i]), sub);
                if (tn.contains_var()) all_ground = false;
                gargs.push_back(std::move(tn));
            }
            if (all_ground) {
                if (!register_demanded_sym(f.pred_name, gargs, is_seed, out_frontier)) return false;
            }
        }
    }
    for (size_t i = val_start; i < f.term_args.size(); ++i) {
        if (!scan_ground_term(*f.term_args[i], sub, is_seed, out_frontier)) return false;
    }
    for (const auto& s : f.sub) {
        if (!scan_ground_formula(*s, sub, is_seed, out_frontier)) return false;
    }
    return true;
}


std::string Tf1Monomorphizer::ensure_mono_sort_name(const TptpTypeNode& n) {
    if (n.args.empty()) {
        return n.name.empty() ? std::string("$i") : n.name;
    }
    std::string key = canonical_type_key(n);
    if (auto it = compound_sort_names_.find(key); it != compound_sort_names_.end()) {
        return it->second;
    }
    std::string base = "tptp_poly_" + mangle_type_for_ident(n);
    std::string cand = base;
    uint32_t idx = 0;
    while (!used_mono_sort_names_.insert(cand).second) {
        cand = base + "_" + std::to_string(++idx);
    }
    compound_sort_names_.emplace(std::move(key), cand);
    emitted_compound_sorts_.push_back(cand);
    return cand;
}


std::string Tf1Monomorphizer::ensure_mono_sym_name(const std::string& sym,
                                 const std::vector<TptpTypeNode>& gargs) {
    MonoSymInstKey key;
    key.sym = sym;
    key.arg_keys.reserve(gargs.size());
    for (const auto& g : gargs) key.arg_keys.push_back(canonical_type_key(g));
    if (auto it = mono_sym_names_.find(key); it != mono_sym_names_.end()) {
        return it->second;
    }
    std::string base = "tptp_poly_" + sanitize_ident(sym);
    for (const auto& g : gargs) {
        base += "__";
        base += mangle_type_for_ident(g);
    }
    std::string cand = base;
    uint32_t idx = 0;
    while (!used_mono_sym_names_.insert(cand).second) {
        cand = base + "_" + std::to_string(++idx);
    }
    mono_sym_names_.emplace(std::move(key), cand);

    const auto& decl = sym_decls_.at(sym);
    TypeSubst ssub;
    for (size_t i = 0; i < decl.type_params.size(); ++i) {
        ssub[decl.type_params[i]] = gargs[i];
    }
    EmittedMonoSym em;
    em.mono_name = cand;
    em.arg_sorts.reserve(decl.arg_types.size());
    for (const auto& a : decl.arg_types) {
        em.arg_sorts.push_back(ensure_mono_sort_name(subst_type_node(a, ssub)));
    }
    em.ret_sort = ensure_mono_sort_name(subst_type_node(decl.ret_type, ssub));
    emitted_mono_sym_decls_.push_back(std::move(em));
    return cand;
}


std::unique_ptr<TptpTerm> Tf1Monomorphizer::lower_term(const TptpTerm& t, const TypeSubst& sub) {
    auto out = std::make_unique<TptpTerm>();
    out->kind = t.kind;
    out->name = t.name;
    out->is_defined = t.is_defined;
    out->line = t.line;

    if (t.kind == TptpTerm::Kind::Ite) {
        if (t.ite_cond) out->ite_cond = lower_formula(*t.ite_cond, sub, Polarity::Bipolar);
        for (const auto& a : t.args) out->args.push_back(lower_term(*a, sub));
        return out;
    }
    if (t.kind == TptpTerm::Kind::Let) {
        out->let_bindings.reserve(t.let_bindings.size());
        for (const auto& b : t.let_bindings) {
            TptpLetBinding nb;
            nb.name = b.name;
            nb.params = b.params;
            nb.type = b.type;
            nb.line = b.line;
            if (!b.type.ret_type.name.empty()) {
                nb.type.ret_sort = ensure_mono_sort_name(subst_type_node(b.type.ret_type, sub));
            } else {
                nb.type.ret_sort = b.type.ret_sort;
            }
            if (b.term_def) nb.term_def = lower_term(*b.term_def, sub);
            if (b.form_def) nb.form_def = lower_formula(*b.form_def, sub, Polarity::Bipolar);
            out->let_bindings.push_back(std::move(nb));
        }
        for (const auto& a : t.args) out->args.push_back(lower_term(*a, sub));
        return out;
    }
    if (t.kind == TptpTerm::Kind::App && !t.is_defined) {
        auto it = sym_decls_.find(t.name);
        if (it != sym_decls_.end() && !it->second.type_params.empty()) {
            const size_t n_tp = it->second.type_params.size();
            std::vector<TptpTypeNode> gargs;
            gargs.reserve(n_tp);
            for (size_t i = 0; i < n_tp; ++i) {
                gargs.push_back(subst_type_node(term_to_type_node_unchecked(*t.args[i]), sub));
            }
            out->name = ensure_mono_sym_name(t.name, gargs);
            out->args.reserve(t.args.size() - n_tp);
            for (size_t i = n_tp; i < t.args.size(); ++i) {
                out->args.push_back(lower_term(*t.args[i], sub));
            }
            return out;
        }
    }
    out->args.reserve(t.args.size());
    for (const auto& a : t.args) out->args.push_back(lower_term(*a, sub));
    return out;
}


std::unique_ptr<TptpFormula> Tf1Monomorphizer::lower_formula(const TptpFormula& f,
                                           const TypeSubst& sub,
                                           Polarity pol) {
    auto out = std::make_unique<TptpFormula>();
    out->kind = f.kind;
    out->pred_name = f.pred_name;
    out->is_defined_pred = f.is_defined_pred;
    out->line = f.line;

    switch (f.kind) {
        case TptpFormula::Kind::True:
        case TptpFormula::Kind::False:
        case TptpFormula::Kind::BoolVar:
            return out;
        case TptpFormula::Kind::Pred: {
            if (!f.is_defined_pred) {
                auto it = sym_decls_.find(f.pred_name);
                if (it != sym_decls_.end() && !it->second.type_params.empty()) {
                    const size_t n_tp = it->second.type_params.size();
                    std::vector<TptpTypeNode> gargs;
                    gargs.reserve(n_tp);
                    for (size_t i = 0; i < n_tp; ++i) {
                        gargs.push_back(
                            subst_type_node(term_to_type_node_unchecked(*f.term_args[i]), sub));
                    }
                    out->pred_name = ensure_mono_sym_name(f.pred_name, gargs);
                    out->term_args.reserve(f.term_args.size() - n_tp);
                    for (size_t i = n_tp; i < f.term_args.size(); ++i) {
                        out->term_args.push_back(lower_term(*f.term_args[i], sub));
                    }
                    return out;
                }
            }
            for (const auto& a : f.term_args) out->term_args.push_back(lower_term(*a, sub));
            return out;
        }
        case TptpFormula::Kind::Eq:
        case TptpFormula::Kind::Neq:
            for (const auto& a : f.term_args) out->term_args.push_back(lower_term(*a, sub));
            return out;
        case TptpFormula::Kind::Not:
            out->sub.push_back(lower_formula(*f.sub[0], sub, flip_polarity(pol)));
            return out;
        case TptpFormula::Kind::And:
        case TptpFormula::Kind::Or:
            for (const auto& s : f.sub) out->sub.push_back(lower_formula(*s, sub, pol));
            return out;
        case TptpFormula::Kind::Implies:
            out->sub.push_back(lower_formula(*f.sub[0], sub, flip_polarity(pol)));
            out->sub.push_back(lower_formula(*f.sub[1], sub, pol));
            return out;
        case TptpFormula::Kind::ReverseImplies:
            out->sub.push_back(lower_formula(*f.sub[0], sub, pol));
            out->sub.push_back(lower_formula(*f.sub[1], sub, flip_polarity(pol)));
            return out;
        case TptpFormula::Kind::Nand:
        case TptpFormula::Kind::Nor:
            out->sub.push_back(lower_formula(*f.sub[0], sub, flip_polarity(pol)));
            out->sub.push_back(lower_formula(*f.sub[1], sub, flip_polarity(pol)));
            return out;
        case TptpFormula::Kind::Iff:
        case TptpFormula::Kind::Xor:
            out->sub.push_back(lower_formula(*f.sub[0], sub, Polarity::Bipolar));
            out->sub.push_back(lower_formula(*f.sub[1], sub, Polarity::Bipolar));
            return out;
        case TptpFormula::Kind::Ite:
            out->sub.push_back(lower_formula(*f.sub[0], sub, Polarity::Bipolar));
            out->sub.push_back(lower_formula(*f.sub[1], sub, pol));
            out->sub.push_back(lower_formula(*f.sub[2], sub, pol));
            return out;
        case TptpFormula::Kind::Let:
            out->let_bindings.reserve(f.let_bindings.size());
            for (const auto& b : f.let_bindings) {
                TptpLetBinding nb;
                nb.name = b.name;
                nb.params = b.params;
                nb.type = b.type;
                nb.line = b.line;
                if (!b.type.ret_type.name.empty()) {
                    nb.type.ret_sort = ensure_mono_sort_name(subst_type_node(b.type.ret_type, sub));
                } else {
                    nb.type.ret_sort = b.type.ret_sort;
                }
                if (b.term_def) nb.term_def = lower_term(*b.term_def, sub);
                if (b.form_def) nb.form_def = lower_formula(*b.form_def, sub, Polarity::Bipolar);
                out->let_bindings.push_back(std::move(nb));
            }
            for (const auto& s : f.sub) out->sub.push_back(lower_formula(*s, sub, pol));
            return out;
        case TptpFormula::Kind::Forall:
        case TptpFormula::Kind::Exists: {
            std::vector<std::string> nested_tvs;
            std::vector<TptpTypedVar> val_vars;
            for (const auto& bv : f.bound_vars) {
                if (bv.is_type_var) nested_tvs.push_back(bv.name);
                else val_vars.push_back(bv);
            }
            if (nested_tvs.empty()) {
                out->bound_vars.reserve(val_vars.size());
                for (const auto& bv : val_vars) {
                    TptpTypedVar lbv;
                    lbv.name = bv.name;
                    lbv.line = bv.line;
                    if (bv.type_node.name.empty()) {
                        lbv.sort_name = "$i";
                    } else {
                        lbv.sort_name = ensure_mono_sort_name(subst_type_node(bv.type_node, sub));
                    }
                    out->bound_vars.push_back(std::move(lbv));
                }
                out->sub.push_back(lower_formula(*f.sub[0], sub, pol));
                return out;
            }

            // Nested universal $tType quantifier (Pos Forall or Neg Exists).
            const bool combine_and = (pol == Polarity::Pos);
            const size_t m = nested_tvs.size();
            if (m > 3) {
                throw TptpGaveUpError("Deep nested polymorphic type quantifier exceeds bound");
            }
            std::vector<TptpTypeNode> cands;
            for (const auto& gt : ground_types_) {
                if (type_node_depth(gt) <= 1) cands.push_back(gt);
                if (cands.size() >= (m == 1 ? 8u : 3u)) break;
            }
            if (cands.empty()) {
                TptpTypeNode i_node;
                i_node.kind = TptpTypeNode::Kind::Atomic;
                i_node.name = "$i";
                cands.push_back(std::move(i_node));
            }

            std::vector<std::unique_ptr<TptpFormula>> parts;
            std::vector<size_t> tup(m, 0);
            while (parts.size() < 16) {
                TypeSubst inner = sub;
                for (size_t k = 0; k < m; ++k) inner[nested_tvs[k]] = cands[tup[k]];
                auto sub_f = lower_formula(*f.sub[0], inner, pol);
                if (!val_vars.empty()) {
                    auto q = std::make_unique<TptpFormula>();
                    q->kind = f.kind;
                    q->line = f.line;
                    for (const auto& bv : val_vars) {
                        TptpTypedVar lbv;
                        lbv.name = bv.name;
                        lbv.line = bv.line;
                        lbv.sort_name = bv.type_node.name.empty()
                                            ? std::string("$i")
                                            : ensure_mono_sort_name(subst_type_node(bv.type_node, inner));
                        q->bound_vars.push_back(std::move(lbv));
                    }
                    q->sub.push_back(std::move(sub_f));
                    parts.push_back(std::move(q));
                } else {
                    parts.push_back(std::move(sub_f));
                }
                size_t pos = m;
                bool done = true;
                while (pos > 0) {
                    --pos;
                    if (++tup[pos] < cands.size()) {
                        done = false;
                        break;
                    }
                    tup[pos] = 0;
                }
                if (done) break;
            }
            if (parts.size() == 1) return std::move(parts[0]);
            auto comb = std::make_unique<TptpFormula>();
            comb->kind = combine_and ? TptpFormula::Kind::And : TptpFormula::Kind::Or;
            comb->line = f.line;
            comb->sub = std::move(parts);
            return comb;
        }
    }
    return out;
}


} // namespace helix::tptp::detail
