#include "mcsat/na_plugin.hpp"

#include <poly/integer.h>
#include <poly/monomial.h>
#include <poly/polynomial_hash_set.h>
#include <poly/polynomial_vector.h>
#include <poly/upolynomial.h>
#include <poly/variable_list.h>

#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <unordered_set>

namespace helix::mcsat {

// === PolyConstraint RAII ===

NaPlugin::PolyConstraint::~PolyConstraint() {
    if (poly) {
        lp_polynomial_delete(poly);
        poly = nullptr;
    }
}

NaPlugin::PolyConstraint::PolyConstraint(PolyConstraint&& o) noexcept
    : poly(o.poly), sgn(o.sgn), root_var(o.root_var), root_index(o.root_index), is_root(o.is_root) {
    o.poly = nullptr;
}

NaPlugin::PolyConstraint& NaPlugin::PolyConstraint::operator=(PolyConstraint&& o) noexcept {
    if (this != &o) {
        if (poly) lp_polynomial_delete(poly);
        poly = o.poly;
        sgn = o.sgn;
        root_var = o.root_var;
        root_index = o.root_index;
        is_root = o.is_root;
        o.poly = nullptr;
    }
    return *this;
}

// === ProjectionMap for single-cell CAD explanation ===

namespace {

struct TraverseCtx {
    const std::unordered_map<lp_variable_t, TermId>* lp_to_term = nullptr;
    CanonicalPoly* out = nullptr;
};

void lp_traverse_to_canonical(const lp_polynomial_context_t*, lp_monomial_t* m, void* data) {
    auto* tctx = static_cast<TraverseCtx*>(data);
    Monomial mono;
    mono.coeff = lp_integer_to_bigint(m->a);
    if (mono.coeff.is_zero()) return;
    mono.vars.reserve(m->n);
    for (size_t i = 0; i < m->n; ++i) {
        auto it = tctx->lp_to_term->find(m->p[i].x);
        assert(it != tctx->lp_to_term->end());
        mono.vars.emplace_back(it->second, static_cast<uint32_t>(m->p[i].d));
    }
    std::sort(mono.vars.begin(), mono.vars.end(), [](const auto& a, const auto& b) {
        return a.first < b.first;
    });
    tctx->out->terms.push_back(std::move(mono));
}

int lp_poly_qsort_cmp(const void* a, const void* b) {
    const lp_polynomial_t* p1 = *static_cast<const lp_polynomial_t* const*>(a);
    const lp_polynomial_t* p2 = *static_cast<const lp_polynomial_t* const*>(b);
    return lp_polynomial_cmp(p1, p2);
}

class ProjectionMap {
public:
    ProjectionMap(McsatTermTable& terms,
                  const lp_polynomial_context_t* lp_ctx,
                  const lp_variable_order_t* lp_var_order,
                  const lp_assignment_t* lp_assignment,
                  const std::unordered_map<lp_variable_t, TermId>& lp_to_term,
                  bool use_mgcd,
                  bool use_nlsat,
                  bool use_root_constraints)
        : terms_(terms),
          lp_ctx_(lp_ctx),
          lp_var_order_(lp_var_order),
          lp_assignment_(lp_assignment),
          lp_to_term_(lp_to_term),
          use_mgcd_(use_mgcd),
          use_nlsat_(use_nlsat),
          use_root_constraints_(use_root_constraints) {
        lp_polynomial_hash_set_construct(&all_polys_);
        lp_variable_list_construct(&all_vars_);
        lp_variable_list_construct(&unprojected_vars_);
    }

    ~ProjectionMap() {
        for (auto* s : sets_) {
            lp_polynomial_hash_set_destruct(s);
            delete s;
        }
        lp_polynomial_hash_set_destruct(&all_polys_);
        lp_variable_list_destruct(&all_vars_);
        lp_variable_list_destruct(&unprojected_vars_);
        for (lp_polynomial_t* p : psc_buf_) {
            lp_polynomial_delete(p);
        }
    }

    ProjectionMap(const ProjectionMap&) = delete;
    ProjectionMap& operator=(const ProjectionMap&) = delete;

    void add(const lp_polynomial_t* p) {
        if (!p || lp_polynomial_is_constant(p) || lp_polynomial_hash_set_contains(&all_polys_, p)) {
            return;
        }

        const lp_variable_t x = lp_polynomial_top_variable(p);
        lp_polynomial_t* p_r = lp_polynomial_new(lp_ctx_);
        reduce(x, p, p_r);

        if (lp_polynomial_is_constant(p_r) || lp_polynomial_hash_set_contains(&all_polys_, p_r)) {
            lp_polynomial_delete(p_r);
            return;
        }
        if (lp_polynomial_top_variable(p_r) != x) {
            lp_polynomial_delete(p_r);
            return;
        }

        lp_polynomial_t** factors = nullptr;
        size_t* mults = nullptr;
        size_t nfactors = 0;
        lp_polynomial_factor_square_free(p_r, &factors, &mults, &nfactors);

        lp_polynomial_t* zero_factor = nullptr;
        if (lp_assignment_get_value(lp_assignment_, x)->type != LP_VALUE_NONE) {
            for (size_t i = 0; i < nfactors; ++i) {
                if (lp_polynomial_sgn(factors[i], lp_assignment_) == 0) {
                    if (!zero_factor || lp_polynomial_cmp(factors[i], zero_factor) < 0) {
                        zero_factor = factors[i];
                    }
                }
            }
        }

        if (zero_factor != nullptr) {
            assert(!lp_polynomial_is_constant(zero_factor));
            assert(lp_polynomial_top_variable(zero_factor) == x);
            add_if_absent(zero_factor);
        }

        for (size_t i = 0; i < nfactors; ++i) {
            if (zero_factor == nullptr && !lp_polynomial_is_constant(factors[i])) {
                assert(lp_polynomial_top_variable(factors[i]) == x);
                add_if_absent(factors[i]);
            }
            lp_polynomial_delete(factors[i]);
        }

        lp_polynomial_hash_set_insert(&all_polys_, p);
        lp_polynomial_hash_set_insert(&all_polys_, p_r);

        std::free(factors);
        std::free(mults);
        lp_polynomial_delete(p_r);
    }

    void project(std::vector<TermId>& out) {
        lp_polynomial_t* p_r = lp_polynomial_new(lp_ctx_);
        lp_polynomial_t* q_r = lp_polynomial_new(lp_ctx_);
        lp_polynomial_t* p_r_d = lp_polynomial_new(lp_ctx_);
        lp_polynomial_t* cell_a_r = lp_polynomial_new(lp_ctx_);
        lp_polynomial_t* cell_b_r = lp_polynomial_new(lp_ctx_);

        lp_variable_list_order(&all_vars_, lp_var_order_);
        lp_variable_list_order(&unprojected_vars_, lp_var_order_);

        while (true) {
            lp_variable_t x = pop_top_unprojected_var();
            if (x == lp_variable_null) break;

            lp_polynomial_hash_set_t* x_set = get_set_of(x);
            lp_polynomial_hash_set_close(x_set);

            const bool is_top = (lp_assignment_get_value(lp_assignment_, x)->type == LP_VALUE_NONE);
            const lp_polynomial_t* cell_a_p = nullptr;
            const lp_polynomial_t* cell_b_p = nullptr;

            if (!is_top) {
                construct_cell(x, x_set, out, cell_a_p, cell_b_p);
                if (cell_a_p != nullptr) reduce(x, cell_a_p, cell_a_r);
                if (cell_b_p != nullptr) reduce(x, cell_b_p, cell_b_r);
            }

            const size_t x_sz = x_set->size;
            for (size_t i = 0; i < x_sz; ++i) {
                const lp_polynomial_t* p = x_set->data[i];
                assert(lp_polynomial_top_variable(p) == x);

                reduce(x, p, p_r);
                const size_t p_r_deg =
                    (lp_polynomial_top_variable(p_r) == x) ? lp_polynomial_degree(p_r) : 0;
                const bool p_r_univ = lp_polynomial_is_univariate(p_r) != 0;

                if (p_r_deg > 1 && !p_r_univ) {
                    lp_polynomial_derivative(p_r_d, p_r);
                    lp_polynomial_pp(p_r_d, p_r_d);
                    add_pair_projection(x, p_r, p_r_d);
                }

                if (p_r_deg > 0) {
                    if (!use_nlsat_ && !is_top) {
                        // Single-cell projection: project against cell boundary polynomials only.
                        if (cell_a_p != nullptr && p != cell_a_p) {
                            const size_t a_deg = (lp_polynomial_top_variable(cell_a_r) == x)
                                                     ? lp_polynomial_degree(cell_a_r)
                                                     : 0;
                            if (a_deg > 0 && (!p_r_univ || !lp_polynomial_is_univariate(cell_a_r))) {
                                add_pair_projection(x, p_r, cell_a_r);
                            }
                        }
                        if (cell_b_p != nullptr && p != cell_b_p) {
                            const size_t b_deg = (lp_polynomial_top_variable(cell_b_r) == x)
                                                     ? lp_polynomial_degree(cell_b_r)
                                                     : 0;
                            if (b_deg > 0 && (!p_r_univ || !lp_polynomial_is_univariate(cell_b_r))) {
                                add_pair_projection(x, p_r, cell_b_r);
                            }
                        }
                    } else {
                        // Top conflict level (or full NLSAT mode): project all pairs.
                        for (size_t j = i + 1; j < x_sz; ++j) {
                            const lp_polynomial_t* q = x_set->data[j];
                            lp_polynomial_reductum_m(q_r, q, lp_assignment_);
                            const size_t q_r_deg = (lp_polynomial_top_variable(q_r) == x)
                                                       ? lp_polynomial_degree(q_r)
                                                       : 0;
                            if (q_r_deg == 0) continue;
                            if (p_r_univ && lp_polynomial_is_univariate(q_r)) continue;
                            add_pair_projection(x, p_r, q_r);
                        }
                    }
                }
            }
        }

        lp_polynomial_delete(p_r);
        lp_polynomial_delete(q_r);
        lp_polynomial_delete(p_r_d);
        lp_polynomial_delete(cell_a_r);
        lp_polynomial_delete(cell_b_r);
    }

private:
    lp_polynomial_hash_set_t* get_set_of(lp_variable_t var) {
        auto it = var_to_set_idx_.find(var);
        if (it != var_to_set_idx_.end()) {
            return sets_[it->second];
        }
        const size_t idx = sets_.size();
        auto* s = new lp_polynomial_hash_set_t;
        lp_polynomial_hash_set_construct(s);
        sets_.push_back(s);
        var_to_set_idx_.emplace(var, idx);
        if (!lp_variable_list_contains(&all_vars_, var)) {
            lp_variable_list_push(&all_vars_, var);
        }
        if (!lp_variable_list_contains(&unprojected_vars_, var)) {
            lp_variable_list_push(&unprojected_vars_, var);
        }
        return s;
    }

    void add_if_absent(const lp_polynomial_t* p) {
        if (!lp_polynomial_hash_set_contains(&all_polys_, p)) {
            lp_variable_t x = lp_polynomial_top_variable(p);
            lp_polynomial_hash_set_t* x_set = get_set_of(x);
            lp_polynomial_hash_set_insert(x_set, p);
            lp_polynomial_hash_set_insert(&all_polys_, p);
        }
    }

    lp_variable_t pop_top_unprojected_var() {
        if (lp_variable_list_size(&unprojected_vars_) == 0) return lp_variable_null;
        lp_variable_list_order(&unprojected_vars_, lp_var_order_);
        lp_variable_t top = lp_variable_list_top(&unprojected_vars_);
        lp_variable_list_pop(&unprojected_vars_);
        return top;
    }

    void reduce(lp_variable_t x, const lp_polynomial_t* p, lp_polynomial_t* p_r) {
        lp_polynomial_t* coeff = lp_polynomial_new(lp_ctx_);
        const size_t p_deg = lp_polynomial_degree(p);
        lp_polynomial_reductum_m(p_r, p, lp_assignment_);
        const size_t p_r_deg =
            (lp_polynomial_top_variable(p_r) == x) ? lp_polynomial_degree(p_r) : 0;

        for (size_t d = p_r_deg; d <= p_deg; ++d) {
            lp_polynomial_get_coefficient(coeff, p, d);
            add(coeff);
        }
        lp_polynomial_pp(p_r, p_r);
        lp_polynomial_delete(coeff);
    }

    void ensure_psc_buf(size_t need) {
        while (psc_buf_.size() < need) {
            psc_buf_.push_back(lp_polynomial_new(lp_ctx_));
        }
    }

    void add_pair_projection(lp_variable_t x, const lp_polynomial_t* p, const lp_polynomial_t* q) {
        assert(lp_polynomial_top_variable(p) == x);
        assert(lp_polynomial_top_variable(q) == x);
        (void)x;

        if (use_mgcd_) {
            lp_polynomial_vector_t* assumptions = lp_polynomial_mgcd(p, q, lp_assignment_);
            const size_t n = lp_polynomial_vector_size(assumptions);
            for (size_t i = 0; i < n; ++i) {
                lp_polynomial_t* a = lp_polynomial_vector_at(assumptions, i);
                add(a);
                lp_polynomial_delete(a);
            }
            lp_polynomial_vector_delete(assumptions);
            return;
        }

        const size_t p_deg = lp_polynomial_degree(p);
        const size_t q_deg = lp_polynomial_degree(q);
        const size_t psc_size = std::min(p_deg, q_deg) + 1;
        ensure_psc_buf(psc_size);

        lp_polynomial_psc(psc_buf_.data(), p, q);
        for (size_t i = 0; i < psc_size; ++i) {
            add(psc_buf_[i]);
            if (lp_polynomial_sgn(psc_buf_[i], lp_assignment_) != 0) {
                break;
            }
        }
    }

    CanonicalPoly to_canonical(const lp_polynomial_t* p) const {
        CanonicalPoly cp;
        TraverseCtx tctx{&lp_to_term_, &cp};
        lp_polynomial_traverse(p, lp_traverse_to_canonical, &tctx);
        cp.canonicalize();
        return cp;
    }

    void gcd_simplify_zero(lp_variable_t x, lp_polynomial_t** polys, size_t& size) {
        lp_polynomial_t* g = lp_polynomial_new(lp_ctx_);
        size_t to_keep = 0;
        for (size_t i = 0; i < size; ++i) {
            const lp_polynomial_t* p = polys[i];
            if (lp_polynomial_sgn(p, lp_assignment_) == 0) {
                size_t j = 0;
                for (; j < to_keep; ++j) {
                    const lp_polynomial_t* q = polys[j];
                    if (lp_polynomial_sgn(q, lp_assignment_) == 0) {
                        lp_polynomial_gcd(g, p, q);
                        if (!lp_polynomial_is_constant(g) &&
                            lp_polynomial_top_variable(g) == x &&
                            lp_polynomial_sgn(g, lp_assignment_) == 0) {
                            lp_polynomial_swap(polys[j], g);
                            break;
                        }
                    }
                }
                if (j >= to_keep) {
                    polys[to_keep++] = polys[i];
                } else {
                    lp_polynomial_delete(polys[i]);
                }
            } else {
                polys[to_keep++] = polys[i];
            }
        }
        for (size_t k = to_keep; k < size; ++k) {
            polys[k] = nullptr;
        }
        size = to_keep;
        lp_polynomial_delete(g);
    }

    void describe_cell_part(lp_variable_t x, size_t root_idx, const lp_polynomial_t* p,
                            SignCond rel, std::vector<TermId>& out) {
        assert(lp_polynomial_top_variable(p) == x);
        const size_t deg = lp_polynomial_degree(p);

        if (deg == 1 && lp_polynomial_lc_is_constant(p)) {
            CanonicalPoly cp = to_canonical(p);
            if (lp_polynomial_lc_sgn(p) < 0) {
                cp.negate_inplace();
            }
            TermId atom = kNullTerm;
            switch (rel) {
                case SignCond::LT: atom = terms_.mk_poly_lt0(std::move(cp)); break;
                case SignCond::LE: atom = terms_.mk_poly_le0(std::move(cp)); break;
                case SignCond::EQ: atom = terms_.mk_poly_eq0(std::move(cp)); break;
                case SignCond::NE: atom = terms_.mk_poly_ne0(std::move(cp)); break;
                case SignCond::GE: atom = terms_.mk_poly_ge0(std::move(cp)); break;
                case SignCond::GT: atom = terms_.mk_poly_gt0(std::move(cp)); break;
            }
            if (atom != kTrueTerm && atom != kFalseTerm) {
                out.push_back(atom);
            }
            return;
        }

        if (use_root_constraints_) {
            auto it = lp_to_term_.find(x);
            assert(it != lp_to_term_.end());
            CanonicalPoly cp = to_canonical(p);
            TermId atom = terms_.mk_root_atom(it->second, static_cast<uint32_t>(root_idx),
                                              std::move(cp), rel);
            out.push_back(atom);
        } else {
            // Thom encoding: sign conditions of p and all its derivatives wrt x.
            lp_polynomial_t* cur = lp_polynomial_new_copy(p);
            lp_polynomial_t* cur_d = lp_polynomial_new(lp_ctx_);
            while (!lp_polynomial_is_constant(cur)) {
                const int sgn = lp_polynomial_sgn(cur, lp_assignment_);
                CanonicalPoly cp = to_canonical(cur);
                TermId lit = (sgn < 0) ? terms_.mk_poly_lt0(std::move(cp))
                           : (sgn > 0) ? terms_.mk_poly_gt0(std::move(cp))
                                       : terms_.mk_poly_eq0(std::move(cp));
                if (lit != kTrueTerm && lit != kFalseTerm) {
                    out.push_back(lit);
                }
                if (lp_polynomial_top_variable(cur) != x) break;
                lp_polynomial_derivative(cur_d, cur);
                lp_polynomial_swap(cur_d, cur);
            }
            lp_polynomial_delete(cur);
            lp_polynomial_delete(cur_d);
        }
    }

    void construct_cell(lp_variable_t x, lp_polynomial_hash_set_t* x_set,
                        std::vector<TermId>& out,
                        const lp_polynomial_t*& cell_a_p,
                        const lp_polynomial_t*& cell_b_p) {
        gcd_simplify_zero(x, x_set->data, x_set->size);
        if (x_set->size > 1) {
            std::qsort(x_set->data, x_set->size, sizeof(lp_polynomial_t*), lp_poly_qsort_cmp);
        }

        lp_interval_t x_cell;
        lp_interval_construct_full(&x_cell);

        cell_a_p = nullptr;
        cell_b_p = nullptr;
        size_t a_root_idx = 0;
        size_t b_root_idx = 0;

        const lp_value_t* x_v = lp_assignment_get_value(lp_assignment_, x);
        bool done = false;

        for (size_t i = 0; !done && i < x_set->size; ++i) {
            const lp_polynomial_t* p = x_set->data[i];
            const size_t deg = lp_polynomial_degree(p);
            assert(deg > 0);

            std::vector<lp_value_t> roots(deg);
            size_t nroots = 0;
            lp_polynomial_roots_isolate(p, lp_assignment_, roots.data(), &nroots);

            if (nroots > 0) {
                int lb = 0;
                int ub = static_cast<int>(nroots) - 1;
                int mid = 0;
                int cmp = 0;
                while (true) {
                    mid = (lb + ub) / 2;
                    cmp = lp_value_cmp(&roots[static_cast<size_t>(mid)], x_v);
                    if (cmp == 0) {
                        break;
                    } else if (cmp < 0) {
                        lb = mid + 1;
                        if (lb > ub) break;
                    } else {
                        ub = mid - 1;
                        if (lb > ub) {
                            --mid;
                            break;
                        }
                    }
                }

                if (cmp == 0) {
                    lp_interval_collapse_to(&x_cell, x_v);
                    cell_a_p = p;
                    cell_b_p = nullptr;
                    a_root_idx = static_cast<size_t>(mid);
                    done = true;
                } else {
                    if (mid < 0) {
                        if (lp_interval_contains(&x_cell, &roots[0])) {
                            lp_interval_set_b(&x_cell, &roots[0], 1);
                            cell_b_p = p;
                            b_root_idx = 0;
                        }
                    } else if (static_cast<size_t>(mid + 1) == nroots) {
                        if (lp_interval_contains(&x_cell, &roots[static_cast<size_t>(mid)])) {
                            lp_interval_set_a(&x_cell, &roots[static_cast<size_t>(mid)], 1);
                            cell_a_p = p;
                            a_root_idx = static_cast<size_t>(mid);
                        }
                    } else {
                        const size_t m_idx = static_cast<size_t>(mid);
                        if (lp_interval_contains(&x_cell, &roots[m_idx])) {
                            lp_interval_set_a(&x_cell, &roots[m_idx], 1);
                            cell_a_p = p;
                            a_root_idx = m_idx;
                        }
                        if (lp_interval_contains(&x_cell, &roots[m_idx + 1])) {
                            lp_interval_set_b(&x_cell, &roots[m_idx + 1], 1);
                            cell_b_p = p;
                            b_root_idx = m_idx + 1;
                        }
                    }
                }
            }

            for (size_t r = 0; r < nroots; ++r) {
                lp_value_destruct(&roots[r]);
            }
        }

        if (lp_interval_is_point(&x_cell)) {
            describe_cell_part(x, a_root_idx, cell_a_p, SignCond::EQ, out);
        } else {
            const lp_value_t* lb = lp_interval_get_lower_bound(&x_cell);
            const lp_value_t* ub = lp_interval_get_upper_bound(&x_cell);
            if (lb->type != LP_VALUE_MINUS_INFINITY) {
                describe_cell_part(x, a_root_idx, cell_a_p, SignCond::GT, out);
            }
            if (ub->type != LP_VALUE_PLUS_INFINITY) {
                describe_cell_part(x, b_root_idx, cell_b_p, SignCond::LT, out);
            }
        }

        lp_interval_destruct(&x_cell);
    }

    McsatTermTable& terms_;
    const lp_polynomial_context_t* lp_ctx_;
    const lp_variable_order_t* lp_var_order_;
    const lp_assignment_t* lp_assignment_;
    const std::unordered_map<lp_variable_t, TermId>& lp_to_term_;
    bool use_mgcd_;
    bool use_nlsat_;
    bool use_root_constraints_;

    lp_polynomial_hash_set_t all_polys_{};
    std::vector<lp_polynomial_hash_set_t*> sets_;
    std::unordered_map<lp_variable_t, size_t> var_to_set_idx_;
    lp_variable_list_t all_vars_{};
    lp_variable_list_t unprojected_vars_{};
    std::vector<lp_polynomial_t*> psc_buf_;
};

} // namespace

// === NaPlugin implementation ===

NaPlugin::NaPlugin() {
    lp_value_construct_none(&conflict_assumption_value_);
}

NaPlugin::~NaPlugin() {
    clear_caches();
    speculated_bounds_.clear();
    feasible_set_db_.clear();
    constraints_.clear();
    lp_value_destruct(&conflict_assumption_value_);

    if (lp_interval_assignment_) lp_interval_assignment_delete(lp_interval_assignment_);
    if (lp_assignment_) lp_assignment_delete(lp_assignment_);
    if (lp_ctx_) lp_polynomial_context_detach(lp_ctx_);
    if (lp_var_order_) lp_variable_order_detach(lp_var_order_);
    if (lp_var_db_) lp_variable_db_detach(lp_var_db_);
}

void NaPlugin::clear_caches() {
    eval_cache_.clear();
    for (int neg = 0; neg < 2; ++neg) {
        for (auto& [_, entry] : fs_cache_[neg]) {
            if (entry.set) lp_feasibility_set_delete(entry.set);
        }
        fs_cache_[neg].clear();
    }
}

void NaPlugin::construct(PluginContext* ctx) {
    ctx_ = ctx;
    lp_var_db_ = lp_variable_db_new();
    lp_var_order_ = lp_variable_order_new();
    lp_ctx_ = lp_polynomial_context_new(lp_Z, lp_var_db_, lp_var_order_);
    lp_assignment_ = lp_assignment_new(lp_var_db_);
    lp_interval_assignment_ = lp_interval_assignment_new(lp_var_db_);
    lp_var_order_size_ = 0;
}

const lp_feasibility_set_t* NaPlugin::get_feasible_set_for_term(TermId pos_term) const noexcept {
    if (!ctx_ || pos_term == kNullTerm) return nullptr;
    const VariableId v = ctx_->var_db().find_var(unsigned_term(pos_term));
    if (v == kNullVar) return nullptr;
    return feasible_set_db_.get(v);
}

bool NaPlugin::has_processed_assignment(VariableId x) const noexcept {
    const Trail& trail = ctx_->trail();
    return trail.has_value(x) && trail.get_index(x) < trail_i_;
}

lp_variable_t NaPlugin::get_or_add_lp_var(TermId pos_term) {
    pos_term = unsigned_term(pos_term);
    auto it = term_to_lp_var_.find(pos_term);
    if (it != term_to_lp_var_.end()) return it->second;
    std::string nm = ctx_->terms().to_string(pos_term);
    lp_variable_t lp_v = lp_variable_db_new_variable(lp_var_db_, nm.c_str());
    term_to_lp_var_.emplace(pos_term, lp_v);
    lp_var_to_term_.emplace(lp_v, pos_term);
    return lp_v;
}

lp_variable_t NaPlugin::find_lp_var(TermId pos_term) const noexcept {
    auto it = term_to_lp_var_.find(unsigned_term(pos_term));
    return it == term_to_lp_var_.end() ? lp_variable_null : it->second;
}

TermId NaPlugin::lp_var_to_term(lp_variable_t v) const noexcept {
    auto it = lp_var_to_term_.find(v);
    return it == lp_var_to_term_.end() ? kNullTerm : it->second;
}

lp_polynomial_t* NaPlugin::canonical_poly_to_lp(const CanonicalPoly& p) {
    lp_polynomial_t* lp_p = lp_polynomial_new(lp_ctx_);
    lp_monomial_t m;
    lp_monomial_construct(lp_ctx_, &m);
    for (const auto& mono : p.terms) {
        lp_monomial_clear(lp_ctx_, &m);
        lp_monomial_set_coefficient(lp_ctx_, &m, mono.coeff.raw());
        for (const auto& [v_term, exp] : mono.vars) {
            lp_variable_t lp_v = get_or_add_lp_var(v_term);
            lp_monomial_push(&m, lp_v, exp);
        }
        lp_polynomial_add_monomial(lp_p, &m);
    }
    lp_monomial_destruct(&m);
    return lp_p;
}

CanonicalPoly NaPlugin::lp_to_canonical_poly(const lp_polynomial_t* p) const {
    CanonicalPoly cp;
    TraverseCtx tctx{&lp_var_to_term_, &cp};
    lp_polynomial_traverse(p, lp_traverse_to_canonical, &tctx);
    cp.canonicalize();
    return cp;
}

bool NaPlugin::poly_constraint_is_valid(const PolyConstraint& c) const noexcept {
    if (!c.is_root) return true;
    return c.root_var == lp_polynomial_top_variable(c.poly);
}

bool NaPlugin::poly_constraint_is_unit(const PolyConstraint& c) const {
    lp_variable_t top = lp_polynomial_top_variable(c.poly);
    if (lp_assignment_get_value(lp_assignment_, top)->type != LP_VALUE_NONE) {
        return false;
    }
    lp_variable_list_t vars;
    lp_variable_list_construct(&vars);
    lp_polynomial_get_variables(c.poly, &vars);
    bool unit = true;
    for (size_t i = 0; i < vars.list_size; ++i) {
        lp_variable_t v = vars.list[i];
        if (v != top && lp_assignment_get_value(lp_assignment_, v)->type == LP_VALUE_NONE) {
            unit = false;
            break;
        }
    }
    lp_variable_list_destruct(&vars);
    return unit;
}

bool NaPlugin::poly_constraint_evaluate(const PolyConstraint& c, bool& out_val) const {
    if (c.is_root) {
        if (c.root_var != lp_polynomial_top_variable(c.poly)) return false;
        out_val = lp_polynomial_root_constraint_evaluate(c.poly, c.root_index, c.sgn, lp_assignment_) != 0;
        return true;
    }
    out_val = lp_polynomial_constraint_evaluate(c.poly, c.sgn, lp_assignment_) != 0;
    return true;
}

lp_feasibility_set_t* NaPlugin::poly_constraint_feasible_set(const PolyConstraint& c, bool negated) const {
    if (c.is_root) {
        if (c.root_var != lp_polynomial_top_variable(c.poly)) {
            return lp_feasibility_set_new_full();
        }
        return lp_polynomial_root_constraint_get_feasible_set(
            c.poly, c.root_index, c.sgn, negated ? 1 : 0, lp_assignment_);
    }

    // LibPoly's lp_polynomial_constraint_get_feasible_set samples midpoints between
    // roots and unconditionally clears lp_assignment_[top] to NULL afterwards.
    // Callers must only invoke it when top is unassigned; guard defensively as well.
    lp_variable_t top = lp_variable_null;
    bool had_top_val = false;
    lp_value_t saved_top_val;
    if (!lp_polynomial_is_constant(c.poly)) {
        top = lp_polynomial_top_variable(c.poly);
        const lp_value_t* cur = lp_assignment_get_value(lp_assignment_, top);
        assert(cur->type == LP_VALUE_NONE &&
               "lp_polynomial_constraint_get_feasible_set requires top variable to be unassigned");
        if (cur->type != LP_VALUE_NONE) {
            lp_value_construct_copy(&saved_top_val, cur);
            lp_assignment_set_value(lp_assignment_, top, nullptr);
            had_top_val = true;
        }
    }

    lp_feasibility_set_t* fs = lp_polynomial_constraint_get_feasible_set(
        c.poly, c.sgn, negated ? 1 : 0, lp_assignment_);

    if (had_top_val) {
        lp_assignment_set_value(lp_assignment_, top, &saved_top_val);
        lp_value_destruct(&saved_top_val);
    }
    return fs;
}

void NaPlugin::collect_constraint_vars(TermId t, std::vector<VariableId>& out_vars,
                                       std::vector<uint32_t>* out_degs) const {
    const TermId pos = unsigned_term(t);
    const TermNode& n = ctx_->terms().node(pos);
    std::vector<std::pair<TermId, uint32_t>> var_degs;

    if (n.kind == TermKind::POLY_EQ0 || n.kind == TermKind::POLY_GE0 || n.kind == TermKind::ROOT_ATOM) {
        n.poly.collect_vars_with_max_deg(var_degs);
        if (n.kind == TermKind::ROOT_ATOM) {
            bool found = false;
            for (const auto& [vt, _] : var_degs) {
                if (vt == n.root_var) { found = true; break; }
            }
            if (!found) var_degs.emplace_back(n.root_var, 1u);
        }
    } else if (ctx_->terms().is_arith(pos)) {
        var_degs.emplace_back(pos, 1u);
    }

    auto& vdb = const_cast<VariableDB&>(ctx_->var_db());
    for (const auto& [vt, deg] : var_degs) {
        VariableId vid = vdb.get_or_create_var(vt);
        out_vars.push_back(vid);
        if (out_degs) out_degs->push_back(deg);
    }
}

void NaPlugin::add_poly_constraint(VariableId cstr_var) {
    if (constraints_.find(cstr_var) != constraints_.end()) return;

    const TermId pos = ctx_->var_db().get_term(cstr_var);
    const TermNode& n = ctx_->terms().node(pos);

    PolyConstraint c;
    if (n.kind == TermKind::POLY_EQ0) {
        c.poly = canonical_poly_to_lp(n.poly);
        c.sgn = LP_SGN_EQ_0;
        c.is_root = false;
    } else if (n.kind == TermKind::POLY_GE0) {
        c.poly = canonical_poly_to_lp(n.poly);
        c.sgn = LP_SGN_GE_0;
        c.is_root = false;
    } else if (n.kind == TermKind::ROOT_ATOM) {
        c.poly = canonical_poly_to_lp(n.poly);
        c.sgn = to_lp_sign_cond(n.root_rel);
        c.root_var = get_or_add_lp_var(n.root_var);
        c.root_index = n.root_index;
        c.is_root = true;
    } else {
        return;
    }

    lp_polynomial_set_external(c.poly);
    constraints_.emplace(cstr_var, std::move(c));
    all_constraint_vars_.push_back(cstr_var);
}

lp_feasibility_set_t* NaPlugin::get_feasible_set(VariableId cstr_var, VariableId top_var, bool negated) {
    const auto it = constraints_.find(cstr_var);
    assert(it != constraints_.end());
    const PolyConstraint& c = it->second;

    if (!wlm_.has_constraint(cstr_var)) {
        return poly_constraint_feasible_set(c, negated);
    }

    const auto& vlist = wlm_.get_list(wlm_.get_list_ref(cstr_var)).vars;
    const Trail& trail = ctx_->trail();
    uint32_t ts = 0;
    for (VariableId v : vlist) {
        if (has_processed_assignment(v)) {
            assert(v != top_var);
            const uint32_t vts = trail.get_value_timestamp(v);
            if (vts > ts) ts = vts;
        } else {
            assert(v == top_var);
        }
    }

    auto& cache = fs_cache_[negated ? 1 : 0];
    auto cit = cache.find(cstr_var);
    if (cit != cache.end() && cit->second.set != nullptr &&
        cit->second.top_var == top_var && cit->second.timestamp == ts) {
        return lp_feasibility_set_new_copy(cit->second.set);
    }

    lp_feasibility_set_t* fs = poly_constraint_feasible_set(c, negated);
    if (cit != cache.end()) {
        if (cit->second.set) lp_feasibility_set_delete(cit->second.set);
        cit->second.top_var = top_var;
        cit->second.timestamp = ts;
        cit->second.set = fs;
    } else {
        cache.emplace(cstr_var, FeasibleCacheEntry{top_var, ts, fs});
    }
    return lp_feasibility_set_new_copy(fs);
}

bool NaPlugin::evaluate_constraint_cached(VariableId cstr_var, bool& out_val, uint32_t& out_level) {
    const auto it = constraints_.find(cstr_var);
    if (it == constraints_.end()) return false;
    const PolyConstraint& c = it->second;
    if (!poly_constraint_is_valid(c)) return false;

    const auto& vlist = wlm_.get_list(wlm_.get_list_ref(cstr_var)).vars;
    const Trail& trail = ctx_->trail();
    uint32_t ts = 0;
    out_level = trail.decision_level_base();
    for (VariableId v : vlist) {
        if (!has_processed_assignment(v)) return false;
        const uint32_t vts = trail.get_value_timestamp(v);
        if (vts > ts) ts = vts;
        const uint32_t vl = trail.get_level(v);
        if (vl > out_level) out_level = vl;
    }

    auto cit = eval_cache_.find(cstr_var);
    if (cit != eval_cache_.end() && cit->second.timestamp == ts) {
        out_val = cit->second.value;
        return true;
    }

    bool val = false;
    if (!poly_constraint_evaluate(c, val)) return false;
    eval_cache_[cstr_var] = EvalCacheEntry{ts, val};
    out_val = val;
    return true;
}

void NaPlugin::process_fully_assigned_constraint(VariableId cstr_var, TrailToken& prop) {
    assert(!ctx_->trail().has_value(cstr_var));
    bool val = false;
    uint32_t lvl = 0;
    if (evaluate_constraint_cached(cstr_var, val, lvl)) {
        ++stat_propagations_;
        prop.add_at_level(cstr_var, McsatValue::from_bool(val), lvl);
    }
}

void NaPlugin::new_term_notify(TermId pos_term, TrailToken& prop) {
    const TermKind k = ctx_->terms().kind(pos_term);

    if (k == TermKind::ARITH_CONST) {
        const VariableId v = ctx_->var_db().get_or_create_var(pos_term);
        if (std::find(arith_const_vars_.begin(), arith_const_vars_.end(), v) == arith_const_vars_.end()) {
            arith_const_vars_.push_back(v);
        }
        if (!ctx_->trail().has_value(v)) {
            McsatValue mv = McsatValue::from_rational(ctx_->terms().node(pos_term).const_val);
            prop.add_at_level(v, mv, ctx_->trail().decision_level_base());
        }
        return;
    }

    if (k == TermKind::ARITH_VAR || k == TermKind::ARITH_ITE ||
        ((k == TermKind::UF_APP || k == TermKind::SELECT) && ctx_->terms().is_arith(pos_term))) {
        const VariableId t_var = ctx_->var_db().get_or_create_var(pos_term);
        get_or_add_lp_var(pos_term);

        if (ctx_->options().na_bound) {
            if (global_bound_term_ == kNullTerm) {
                global_bound_term_ = ctx_->terms().mk_arith_var("__mcsat_B", /*is_int=*/true);
            }
            if (pos_term == global_bound_term_) {
                ctx_->request_top_decision(t_var);
                const RationalPoly bp = RationalPoly::from_var(global_bound_term_);
                const int32_t min_b = std::max<int32_t>(0, ctx_->options().na_bound_min);
                TermId min_lem = ctx_->terms().mk_rpoly_ge(
                    bp, RationalPoly::from_bigint(BigInt(min_b)));
                prop.definition_lemma(min_lem, global_bound_term_);
                if (ctx_->options().na_bound_max >= 0) {
                    TermId max_lem = ctx_->terms().mk_rpoly_le(
                        bp, RationalPoly::from_bigint(BigInt(ctx_->options().na_bound_max)));
                    prop.definition_lemma(max_lem, global_bound_term_);
                }
            } else {
                // Ensure global_bound_term_ is registered so it gets top-decision & bounds.
                ctx_->var_db().get_or_create_var(global_bound_term_);
                const RationalPoly bp = RationalPoly::from_var(global_bound_term_);
                const RationalPoly tp = RationalPoly::from_var(pos_term);
                // -B <= t <= B  <=>  B - t >= 0  and  B + t >= 0
                TermId ub = ctx_->terms().mk_rpoly_ge(bp, tp);
                TermId lb = ctx_->terms().mk_rpoly_ge(
                    RationalPoly::add(bp, tp), RationalPoly::zero());
                prop.definition_lemma(ub, pos_term);
                prop.definition_lemma(lb, pos_term);
            }
        }
        return;
    }

    if (k != TermKind::POLY_EQ0 && k != TermKind::POLY_GE0 && k != TermKind::ROOT_ATOM) {
        return;
    }

    const VariableId cstr_var = ctx_->var_db().get_or_create_var(pos_term);
    if (wlm_.has_constraint(cstr_var)) return;

    std::vector<VariableId> vars;
    std::vector<uint32_t> degs;
    collect_constraint_vars(pos_term, vars, &degs);
    assert(!vars.empty());

    for (size_t i = 0; i < vars.size(); ++i) {
        get_or_add_lp_var(ctx_->var_db().get_term(vars[i]));
        ctx_->bump_variable(vars[i], degs[i]);
    }

    // Sort: unprocessed first, then processed in decreasing trail index.
    const Trail& trail = ctx_->trail();
    std::sort(vars.begin(), vars.end(), [&](VariableId a, VariableId b) {
        const bool ah = has_processed_assignment(a);
        const bool bh = has_processed_assignment(b);
        if (!ah && !bh) return a < b;
        if (!ah) return true;
        if (!bh) return false;
        const uint32_t ai = trail.get_index(a);
        const uint32_t bi = trail.get_index(b);
        if (ai != bi) return ai > bi;
        return a < b;
    });

    const VariableId top_var = vars[0];
    ConstraintUnitState status = ConstraintUnitState::UNKNOWN;
    if (has_processed_assignment(top_var)) {
        status = ConstraintUnitState::FULLY_ASSIGNED;
    } else if (vars.size() == 1 || has_processed_assignment(vars[1])) {
        status = ConstraintUnitState::UNIT;
    }

    const uint32_t list_ref = wlm_.new_list(cstr_var, std::move(vars));
    const auto& stored = wlm_.get_list(list_ref).vars;
    wlm_.add_watch(stored[0], list_ref);
    if (stored.size() > 1) {
        wlm_.add_watch(stored[1], list_ref);
    }

    unit_info_.set(cstr_var, status == ConstraintUnitState::UNIT ? top_var : kNullVar, status);
    add_poly_constraint(cstr_var);

    if (status == ConstraintUnitState::FULLY_ASSIGNED && !trail.has_value(cstr_var)) {
        process_fully_assigned_constraint(cstr_var, prop);
    }
}

void NaPlugin::note_int_conflict(VariableId x) {
    if (conflict_var_int_ == kNullVar) {
        conflict_var_int_ = x;
    }
}

void NaPlugin::report_real_conflict(TrailToken& prop, VariableId x) {
    conflict_var_ = x;
    prop.conflict();
    ++stat_conflicts_;
}

void NaPlugin::report_int_conflict(TrailToken& prop, VariableId x) {
    conflict_var_int_ = x;
    prop.conflict();
    ++stat_int_conflicts_;
}

void NaPlugin::report_eval_conflict(TrailToken& prop, VariableId cstr_var) {
    conflict_eval_var_ = cstr_var;
    prop.conflict();
    ++stat_conflicts_;
}

void NaPlugin::report_assumption_conflict(TrailToken& prop, VariableId x, const lp_value_t& val) {
    conflict_var_assumption_ = x;
    lp_value_assign(&conflict_assumption_value_, &val);
    prop.conflict();
    ++stat_conflicts_;
}

void NaPlugin::infer_bounds_from_constraint(VariableId cstr_var, TrailToken& prop) {
    const Trail& trail = ctx_->trail();
    if (!trail.is_at_base_level()) return;

    auto it = constraints_.find(cstr_var);
    if (it == constraints_.end() || it->second.is_root) return;
    const PolyConstraint& c = it->second;
    const bool negated = !trail.get_bool_value(cstr_var);

    lp_interval_assignment_reset(lp_interval_assignment_);
    const int res = lp_polynomial_constraint_infer_bounds(
        c.poly, c.sgn, negated ? 1 : 0, lp_interval_assignment_);
    if (res == 0) return;
    if (res == -1) {
        report_real_conflict(prop, kNullVar);
        return;
    }

    lp_variable_list_t vars;
    lp_variable_list_construct(&vars);
    lp_polynomial_get_variables(c.poly, &vars);

    for (size_t i = 0; i < vars.list_size && trail.is_consistent(); ++i) {
        const lp_variable_t x_lp = vars.list[i];
        const lp_interval_t* iv = lp_interval_assignment_get_interval(lp_interval_assignment_, x_lp);
        if (!iv || lp_interval_is_full(iv)) continue;

        // Only record non-unit inferred bounds if LibPoly can explain them later.
        lp_polynomial_t* test_exp =
            lp_polynomial_constraint_explain_infer_bounds(c.poly, c.sgn, negated ? 1 : 0, x_lp);
        if (!test_exp) continue;
        lp_polynomial_delete(test_exp);

        const TermId x_term = lp_var_to_term(x_lp);
        const VariableId x = ctx_->var_db().find_var(x_term);
        if (x == kNullVar || has_processed_assignment(x) || trail.has_value(x)) continue;

        lp_feasibility_set_t* fs = lp_feasibility_set_new_from_interval(iv);
        bool ok = feasible_set_db_.update(x, fs, {cstr_var});
        if (!ok) {
            report_real_conflict(prop, x);
        } else if (ctx_->var_db().is_int(x) &&
                   !feasibility_set_contains_int(feasible_set_db_.get(x))) {
            note_int_conflict(x);
        }
    }

    lp_variable_list_destruct(&vars);
}

void NaPlugin::process_unit_constraint(VariableId cstr_var, TrailToken& prop) {
    const Trail& trail = ctx_->trail();
    if (!trail.has_value(cstr_var)) return;

    auto it = constraints_.find(cstr_var);
    if (it == constraints_.end() || !poly_constraint_is_valid(it->second)) return;

    const VariableId x = unit_info_.get_unit_var(cstr_var);
    assert(x != kNullVar);

    const bool negated = !trail.get_bool_value(cstr_var);
    lp_feasibility_set_t* cstr_fs = get_feasible_set(cstr_var, x, negated);

    const bool still_feasible = feasible_set_db_.update(x, cstr_fs, {cstr_var});
    if (!still_feasible) {
        report_real_conflict(prop, x);
        return;
    }

    const lp_feasibility_set_t* cur_fs = feasible_set_db_.get(x);
    const bool x_is_int = ctx_->var_db().is_int(x);
    if (x_is_int && !feasibility_set_contains_int(cur_fs)) {
        note_int_conflict(x);
        return;
    }

    if (trail.has_value(x)) return;

    lp_value_t x_val;
    lp_value_construct_none(&x_val);
    if (x_is_int) {
        feasibility_set_pick_int_value(cur_fs, &x_val);
    } else {
        lp_feasibility_set_pick_value(cur_fs, &x_val);
    }

    if (lp_value_is_rational(&x_val)) {
        const bool is_point = lp_feasibility_set_is_point(cur_fs) ||
                              (x_is_int && feasibility_set_is_point_int(cur_fs));
        if (is_point) {
            McsatValue mv = McsatValue::from_lp(x_val);
            if (trail.is_at_base_level()) {
                ++stat_propagations_;
                prop.add_at_level(x, mv, trail.decision_level_base());
            } else {
                ctx_->hint_next_decision(x);
            }
        } else if (!lp_feasibility_set_is_full(cur_fs)) {
            lp_interval_t iv;
            lp_interval_construct_full(&iv);
            feasible_set_db_.approximate_value(x, &iv);
            if (lp_interval_size_approx(&iv) <= 1 && lp_value_is_integer(&x_val)) {
                ctx_->hint_next_decision(x);
            }
            lp_interval_destruct(&iv);
        }
    } else if (!x_is_int && lp_feasibility_set_is_point(cur_fs) &&
               x_val.type == LP_VALUE_ALGEBRAIC &&
               lp_upolynomial_degree(x_val.value.a.f) <= 2) {
        // Degree-2 algebraic singleton (e.g. sqrt(c)): no branching choice, decide promptly.
        ctx_->hint_next_decision(x);
    }

    lp_value_destruct(&x_val);
}

void NaPlugin::process_variable_assignment(VariableId var, TrailToken& prop) {
    const Trail& trail = ctx_->trail();
    assert(trail.is_consistent());

    const TermId t = ctx_->var_db().get_term(var);
    if (ctx_->terms().kind(t) == TermKind::ARITH_CONST) return;

    processed_variables_.push_back(var);

    const lp_variable_t lp_v = get_or_add_lp_var(t);

    const McsatValue& val = trail.get_value(var);
    assert(val.is_lp());
    lp_assignment_set_value(lp_assignment_, lp_v, &val.lp_value());
    lp_variable_order_push(lp_var_order_, lp_v);
    ++lp_var_order_size_;

    size_t i = 0, out = 0;
    while (i < wlm_.watch_list(var).size()) {
        const uint32_t list_ref = wlm_.watch_list(var)[i++];
        auto& vl = wlm_.get_list(list_ref);
        auto& vars = vl.vars;
        const VariableId cstr_var = vl.constraint;

        if (vars[0] == var && vars.size() > 1) {
            std::swap(vars[0], vars[1]);
        }

        bool found_watch = false;
        if (vars.size() > 1) {
            for (size_t k = 2; k < vars.size(); ++k) {
                if (!has_processed_assignment(vars[k])) {
                    std::swap(vars[1], vars[k]);
                    wlm_.add_watch(vars[1], list_ref);
                    found_watch = true;
                    break;
                }
            }
        }

        if (found_watch) {
            continue; // Removed from var's watch list
        }

        wlm_.watch_list(var)[out++] = list_ref;
        if (!has_processed_assignment(vars[0])) {
            unit_info_.set(cstr_var, vars[0], ConstraintUnitState::UNIT);
            if (trail.is_consistent() && trail.has_value(cstr_var)) {
                process_unit_constraint(cstr_var, prop);
            }
        } else {
            unit_info_.set(cstr_var, kNullVar, ConstraintUnitState::FULLY_ASSIGNED);
            if (trail.is_consistent()) {
                if (!trail.has_value(cstr_var)) {
                    process_fully_assigned_constraint(cstr_var, prop);
                } else {
                    // Safeguard: verify already-assigned constraint agrees with evaluation.
                    bool eval_v = false;
                    uint32_t eval_lvl = 0;
                    if (evaluate_constraint_cached(cstr_var, eval_v, eval_lvl) &&
                        eval_v != trail.get_bool_value(cstr_var)) {
                        report_eval_conflict(prop, cstr_var);
                    }
                }
            }
        }
    }
    wlm_.watch_list(var).resize(out);
}

void NaPlugin::propagate(TrailToken& prop) {
    const Trail& trail = ctx_->trail();
    const VariableDB& vdb = ctx_->var_db();

    // Ensure all registered ARITH_CONST terms remain bound on the trail (e.g. after user pop()).
    if (!arith_const_vars_.empty()) {
        for (VariableId cv : arith_const_vars_) {
            if (!trail.is_consistent()) return;
            if (!trail.has_value(cv)) {
                const TermId ct = vdb.get_term(cv);
                McsatValue mv = McsatValue::from_rational(ctx_->terms().node(ct).const_val);
                prop.add_at_level(cv, mv, trail.decision_level_base());
            }
        }
    }

    while (trail.is_consistent() && trail_i_ < trail.size()) {
        const VariableId var = trail.at(trail_i_++);
        if (vdb.is_arith(var)) {
            process_variable_assignment(var, prop);
        } else if (unit_info_.has(var)) {
            const ConstraintUnitState st = unit_info_.get_state(var);
            if (st == ConstraintUnitState::UNIT) {
                process_unit_constraint(var, prop);
            } else if (st == ConstraintUnitState::UNKNOWN) {
                infer_bounds_from_constraint(var, prop);
            } else if (st == ConstraintUnitState::FULLY_ASSIGNED) {
                bool eval_v = false;
                uint32_t eval_lvl = 0;
                if (evaluate_constraint_cached(var, eval_v, eval_lvl) &&
                    eval_v != trail.get_bool_value(var)) {
                    report_eval_conflict(prop, var);
                }
            }
        }
    }

    if (trail.is_consistent() && conflict_var_int_ != kNullVar) {
        if (has_processed_assignment(conflict_var_int_)) {
            conflict_var_int_ = kNullVar;
        } else {
            report_int_conflict(prop, conflict_var_int_);
        }
    }
}

void NaPlugin::learn(TrailToken& prop) {
    const Trail& trail = ctx_->trail();
    if (!trail.is_at_base_level()) return;

    auto emit_base_lemma = [&](TermId lem) {
        if (!trail.is_consistent()) return;
        if (lem == kTrueTerm) return;
        if (lem == kFalseTerm) {
            report_real_conflict(prop, kNullVar);
            return;
        }
        const VariableId lv = ctx_->var_db().find_var(unsigned_term(lem));
        if (lv != kNullVar && trail.has_value(lv)) {
            if (trail.get_bool_value(lv) != is_pos_term(lem)) {
                report_real_conflict(prop, kNullVar);
            }
            return;
        }
        prop.lemma(lem);
    };

    lp_interval_t poly_val;
    lp_interval_construct_full(&poly_val);
    lp_interval_t var_iv;
    lp_interval_construct_full(&var_iv);

    // Pass 0: Base-level disjunctive univariate bounds.
    // For any asserted (or l_1 ... l_k) where every disjunct is a univariate constraint
    // on the same arithmetic variable x, infer outer rational bounds [lo, hi] for x.
    for (VariableId v : trail.elements()) {
        if (!trail.is_consistent()) break;
        if (!ctx_->var_db().is_bool(v) || !trail.get_bool_value(v)) continue;
        const TermId pos_t = ctx_->var_db().get_term(v);
        if (ctx_->terms().kind(pos_t) != TermKind::OR) continue;
        const auto& ch = ctx_->terms().node(pos_t).children;
        if (ch.size() < 2 || ch.size() > 16) continue;

        VariableId common_x = kNullVar;
        bool all_same_uni = true;
        lp_feasibility_set_t* union_fs = nullptr;

        for (TermId lit : ch) {
            const VariableId cv = ctx_->var_db().find_var(unsigned_term(lit));
            if (cv == kNullVar || !wlm_.has_constraint(cv)) { all_same_uni = false; break; }
            auto cit = constraints_.find(cv);
            if (cit == constraints_.end() || cit->second.is_root) { all_same_uni = false; break; }
            const auto& vars = wlm_.get_list(wlm_.get_list_ref(cv)).vars;
            if (vars.size() != 1) { all_same_uni = false; break; }
            if (common_x == kNullVar) {
                common_x = vars[0];
                if (has_processed_assignment(common_x) || trail.has_value(common_x)) {
                    all_same_uni = false;
                    break;
                }
            } else if (common_x != vars[0]) { all_same_uni = false; break; }

            lp_feasibility_set_t* lfs = poly_constraint_feasible_set(cit->second, is_neg_term(lit));
            if (!union_fs) {
                union_fs = lfs;
            } else {
                lp_feasibility_set_add(union_fs, lfs);
                lp_feasibility_set_delete(lfs);
            }
        }

        if (all_same_uni && common_x != kNullVar && union_fs != nullptr) {
            if (lp_feasibility_set_is_empty(union_fs)) {
                report_real_conflict(prop, kNullVar);
            } else {
                lp_feasibility_set_to_interval(union_fs, &var_iv);
                const TermId x_term = ctx_->var_db().get_term(common_x);
                const RationalPoly xp = RationalPoly::from_var(x_term);
                if (var_iv.is_point && lp_value_is_rational(&var_iv.a)) {
                    lp_rational_t q;
                    lp_rational_construct(&q);
                    lp_value_get_rational(&var_iv.a, &q);
                    Rational rv = lp_rational_to_rational(q);
                    lp_rational_destruct(&q);
                    emit_base_lemma(ctx_->terms().mk_rpoly_eq(xp, RationalPoly::from_rational(rv)));
                } else {
                    if (var_iv.a.type != LP_VALUE_MINUS_INFINITY && lp_value_is_rational(&var_iv.a)) {
                        lp_rational_t q;
                        lp_rational_construct(&q);
                        lp_value_get_rational(&var_iv.a, &q);
                        Rational lo = lp_rational_to_rational(q);
                        lp_rational_destruct(&q);
                        TermId bnd = var_iv.a_open
                                         ? ctx_->terms().mk_rpoly_gt(xp, RationalPoly::from_rational(lo))
                                         : ctx_->terms().mk_rpoly_ge(xp, RationalPoly::from_rational(lo));
                        emit_base_lemma(bnd);
                    }
                    if (var_iv.b.type != LP_VALUE_PLUS_INFINITY && lp_value_is_rational(&var_iv.b)) {
                        lp_rational_t q;
                        lp_rational_construct(&q);
                        lp_value_get_rational(&var_iv.b, &q);
                        Rational hi = lp_rational_to_rational(q);
                        lp_rational_destruct(&q);
                        TermId bnd = var_iv.b_open
                                         ? ctx_->terms().mk_rpoly_lt(xp, RationalPoly::from_rational(hi))
                                         : ctx_->terms().mk_rpoly_le(xp, RationalPoly::from_rational(hi));
                        emit_base_lemma(bnd);
                    }
                }
            }
        }
        if (union_fs) lp_feasibility_set_delete(union_fs);
    }

    // Pass 1: Non-negative polynomial sum bound tightening at base level.
    // If sum_m (c_m * prod v^e) <= C (or = C) and every non-constant monomial is provably >= 0
    // under current base-level bounds, infer C >= 0 and c_m * x <= C for each linear term c_m * x.
    auto var_is_nonneg = [&](TermId v_term) -> bool {
        const VariableId vid = ctx_->var_db().find_var(v_term);
        if (vid == kNullVar) return false;
        if (trail.has_value(vid) && trail.get_value(vid).is_lp()) {
            return lp_value_sgn(&trail.get_value(vid).lp_value()) >= 0;
        }
        if (feasible_set_db_.get(vid) == nullptr) return false;
        feasible_set_db_.approximate_value(vid, &var_iv);
        if (var_iv.is_point) return lp_value_sgn(&var_iv.a) >= 0;
        return var_iv.a.type != LP_VALUE_MINUS_INFINITY && lp_value_sgn(&var_iv.a) >= 0;
    };

    auto check_nonneg_sum = [&](const CanonicalPoly& p, bool strict) {
        // Case A: p <= 0 (or p < 0 if strict): all non-constant terms >= 0, constant term = -C.
        //   => C >= 0 (or > 0) and for every linear term c_m * x, c_m * x <= C (or < C).
        // Case B: p <= 0 has EXACTLY ONE linear term with negative coeff (-a*x, a > 0), and all
        //   other non-constant terms are >= 0, constant term = C_0:
        //   => a*x >= sum(non-neg terms) + C_0 >= C_0 (or > C_0 if strict).
        BigInt const_c = BigInt::zero();
        size_t neg_linear_idx = p.terms.size();
        size_t bad_count = 0;

        for (size_t i = 0; i < p.terms.size(); ++i) {
            const auto& m = p.terms[i];
            if (m.vars.empty()) {
                const_c = m.coeff;
                continue;
            }
            bool term_nonneg = !m.coeff.is_negative();
            if (term_nonneg) {
                for (const auto& [vt, exp] : m.vars) {
                    if ((exp & 1u) != 0 && !var_is_nonneg(vt)) {
                        term_nonneg = false;
                        break;
                    }
                }
            }
            if (!term_nonneg) {
                if (m.coeff.is_negative() && m.vars.size() == 1 && m.vars[0].second == 1) {
                    neg_linear_idx = i;
                }
                ++bad_count;
                if (bad_count > 1) return;
            }
        }

        if (bad_count == 0) {
            // sum(nonneg) + const_c <= 0  <=>  sum(nonneg) <= -const_c
            BigInt C = -const_c;
            if (C.is_negative() || (strict && C.is_zero())) {
                report_real_conflict(prop, kNullVar);
                return;
            }
            for (const auto& m : p.terms) {
                if (m.vars.size() == 1 && m.vars[0].second == 1) {
                    const TermId vt = m.vars[0].first;
                    RationalPoly lhs = RationalPoly::mul(
                        RationalPoly::from_bigint(m.coeff), RationalPoly::from_var(vt));
                    RationalPoly rhs = RationalPoly::from_bigint(C);
                    TermId bnd = strict ? ctx_->terms().mk_rpoly_lt(lhs, rhs)
                                        : ctx_->terms().mk_rpoly_le(lhs, rhs);
                    emit_base_lemma(bnd);
                }
            }
        } else if (bad_count == 1 && neg_linear_idx < p.terms.size()) {
            // -a*x + sum(nonneg) + const_c <= 0  =>  a*x >= const_c (or > const_c)
            // Only emit when const_c >= 0 so we infer non-negativity (x >= 0 or stronger) without
            // spamming useless negative lower bounds.
            if (!const_c.is_negative()) {
                const auto& m = p.terms[neg_linear_idx];
                const BigInt a = -m.coeff;
                const TermId vt = m.vars[0].first;
                if (!var_is_nonneg(vt) || !const_c.is_zero() || strict) {
                    RationalPoly lhs = RationalPoly::mul(
                        RationalPoly::from_bigint(a), RationalPoly::from_var(vt));
                    RationalPoly rhs = RationalPoly::from_bigint(const_c);
                    TermId bnd = strict ? ctx_->terms().mk_rpoly_gt(lhs, rhs)
                                        : ctx_->terms().mk_rpoly_ge(lhs, rhs);
                    emit_base_lemma(bnd);
                }
            }
        }
    };

    for (VariableId cstr_var : all_constraint_vars_) {
        if (!trail.is_consistent()) break;
        if (!trail.has_value(cstr_var)) continue;
        const TermId pos_t = ctx_->var_db().get_term(cstr_var);
        const TermKind tk = ctx_->terms().kind(pos_t);
        const bool val = trail.get_bool_value(cstr_var);
        if (tk == TermKind::POLY_EQ0 && val) {
            const CanonicalPoly p = ctx_->terms().node(pos_t).poly;
            check_nonneg_sum(p, false);
            CanonicalPoly neg_p = p;
            neg_p.negate_inplace();
            check_nonneg_sum(neg_p, false);
        } else if (tk == TermKind::POLY_GE0) {
            const CanonicalPoly p = ctx_->terms().node(pos_t).poly;
            if (val) {
                // p >= 0  <=>  -p <= 0
                CanonicalPoly neg_p = p;
                neg_p.negate_inplace();
                check_nonneg_sum(neg_p, false);
            } else {
                // !(p >= 0) <=> p < 0
                check_nonneg_sum(p, true);
            }
        }
    }

    // Pass 2: Standard LibPoly interval evaluation of polynomial constraints at base level.
    for (VariableId cstr_var : all_constraint_vars_) {
        if (!trail.is_consistent()) break;
        const bool has_val = trail.has_value(cstr_var);
        if (has_val && trail.get_source_id(cstr_var) == ctx_->plugin_id()) {
            continue;
        }
        auto it = constraints_.find(cstr_var);
        if (it == constraints_.end() || it->second.is_root) continue;
        if (!wlm_.has_constraint(cstr_var)) continue;

        lp_interval_assignment_reset(lp_interval_assignment_);
        const auto& vars = wlm_.get_list(wlm_.get_list_ref(cstr_var)).vars;
        bool any_bounded = false;
        for (VariableId x : vars) {
            if (feasible_set_db_.get(x) != nullptr) any_bounded = true;
            feasible_set_db_.approximate_value(x, &var_iv);
            lp_variable_t x_lp = find_lp_var(ctx_->var_db().get_term(x));
            if (x_lp != lp_variable_null) {
                lp_interval_assignment_set_interval(lp_interval_assignment_, x_lp, &var_iv);
            }
        }
        if (!any_bounded) continue;

        lp_polynomial_interval_value(it->second.poly, lp_interval_assignment_, &poly_val);
        const lp_sign_condition_t pos_sgn = it->second.sgn;
        const lp_sign_condition_t neg_sgn = lp_sign_condition_negate(pos_sgn);

        int implied = -1;
        if (interval_entails_sign_cond(pos_sgn, &poly_val)) {
            implied = 1;
        } else if (interval_entails_sign_cond(neg_sgn, &poly_val)) {
            implied = 0;
        }
        if (implied < 0) continue;

        if (has_val) {
            if (trail.get_bool_value(cstr_var) != (implied == 1)) {
                report_real_conflict(prop, kNullVar);
                break;
            }
        } else {
            ++stat_propagations_;
            prop.add(cstr_var, McsatValue::from_bool(implied == 1));
        }
    }

    // Prioritize integer variables with tiny base-level domains (e.g. {0, 1}) so branching
    // collapses bilinear products to linear before guessing unbounded integer variables.
    if (trail.is_consistent()) {
        for (const auto& [term_id, lp_v] : term_to_lp_var_) {
            (void)lp_v;
            const VariableId x = ctx_->var_db().find_var(term_id);
            if (x == kNullVar || trail.has_value(x) || !ctx_->var_db().is_int(x)) continue;
            if (feasible_set_db_.get(x) == nullptr) continue;
            feasible_set_db_.approximate_value(x, &var_iv);
            if (!var_iv.is_point &&
                var_iv.a.type != LP_VALUE_MINUS_INFINITY &&
                var_iv.b.type != LP_VALUE_PLUS_INFINITY &&
                lp_interval_size_approx(&var_iv) <= 1) {
                ctx_->bump_variable(x, 50);
            }
        }
    }

    // Base-level interval branch-and-bound for bounded multi-variable boxes.
    // Soundly proves UNSAT when a finite base-level box can be partitioned into
    // sub-boxes each refuted by an active base-level polynomial constraint.
    if (trail.is_consistent()) {
        struct ActiveCstr {
            const lp_polynomial_t* poly;
            lp_sign_condition_t active_sgn;
        };
        std::vector<ActiveCstr> active_cstrs;
        std::vector<VariableId> box_vars;
        std::unordered_set<VariableId> box_var_set;

        for (VariableId cstr_var : all_constraint_vars_) {
            if (!trail.has_value(cstr_var)) continue;
            auto it = constraints_.find(cstr_var);
            if (it == constraints_.end() || it->second.is_root) continue;
            if (!wlm_.has_constraint(cstr_var)) continue;
            const auto& vars = wlm_.get_list(wlm_.get_list_ref(cstr_var)).vars;
            if (vars.size() < 2) continue;
            const bool val = trail.get_bool_value(cstr_var);
            const lp_sign_condition_t sgn =
                val ? it->second.sgn : lp_sign_condition_negate(it->second.sgn);
            active_cstrs.push_back(ActiveCstr{it->second.poly, sgn});
            for (VariableId v : vars) {
                if (box_var_set.insert(v).second) {
                    box_vars.push_back(v);
                }
            }
        }

        if (!active_cstrs.empty() && !box_vars.empty() && box_vars.size() <= 6) {
            struct RatIv {
                Rational lo;
                Rational hi;
                bool lo_open = false;
                bool hi_open = false;
            };
            std::vector<lp_variable_t> lp_vars;
            lp_vars.reserve(box_vars.size());
            std::vector<RatIv> init_box;
            init_box.reserve(box_vars.size());
            bool all_bounded = true;

            for (VariableId x : box_vars) {
                lp_variable_t x_lp = find_lp_var(ctx_->var_db().get_term(x));
                if (x_lp == lp_variable_null) { all_bounded = false; break; }
                lp_vars.push_back(x_lp);

                if (trail.has_value(x) && trail.get_value(x).is_rational()) {
                    Rational rv = trail.get_value(x).to_rational();
                    init_box.push_back(RatIv{rv, rv, false, false});
                    continue;
                }
                if (feasible_set_db_.get(x) == nullptr) { all_bounded = false; break; }
                feasible_set_db_.approximate_value(x, &var_iv);
                if (var_iv.is_point) {
                    if (lp_value_is_rational(&var_iv.a)) {
                        lp_rational_t q;
                        lp_rational_construct(&q);
                        lp_value_get_rational(&var_iv.a, &q);
                        Rational rv = lp_rational_to_rational(q);
                        lp_rational_destruct(&q);
                        init_box.push_back(RatIv{rv, rv, false, false});
                    } else {
                        lp_integer_t z_lo, z_hi;
                        lp_integer_construct(&z_lo);
                        lp_integer_construct(&z_hi);
                        lp_value_floor(&var_iv.a, &z_lo);
                        lp_value_ceiling(&var_iv.a, &z_hi);
                        init_box.push_back(RatIv{
                            Rational::value_of(lp_integer_to_bigint(z_lo)),
                            Rational::value_of(lp_integer_to_bigint(z_hi)),
                            false, false});
                        lp_integer_destruct(&z_hi);
                        lp_integer_destruct(&z_lo);
                    }
                    continue;
                }
                if (var_iv.a.type == LP_VALUE_MINUS_INFINITY ||
                    var_iv.b.type == LP_VALUE_PLUS_INFINITY) {
                    all_bounded = false;
                    break;
                }
                Rational lo_r, hi_r;
                bool lo_op = var_iv.a_open != 0;
                bool hi_op = var_iv.b_open != 0;
                if (lp_value_is_rational(&var_iv.a)) {
                    lp_rational_t q;
                    lp_rational_construct(&q);
                    lp_value_get_rational(&var_iv.a, &q);
                    lo_r = lp_rational_to_rational(q);
                    lp_rational_destruct(&q);
                } else {
                    lp_integer_t z_lo;
                    lp_integer_construct(&z_lo);
                    lp_value_floor(&var_iv.a, &z_lo);
                    lo_r = Rational::value_of(lp_integer_to_bigint(z_lo));
                    lo_op = false;
                    lp_integer_destruct(&z_lo);
                }
                if (lp_value_is_rational(&var_iv.b)) {
                    lp_rational_t q;
                    lp_rational_construct(&q);
                    lp_value_get_rational(&var_iv.b, &q);
                    hi_r = lp_rational_to_rational(q);
                    lp_rational_destruct(&q);
                } else {
                    lp_integer_t z_hi;
                    lp_integer_construct(&z_hi);
                    lp_value_ceiling(&var_iv.b, &z_hi);
                    hi_r = Rational::value_of(lp_integer_to_bigint(z_hi));
                    hi_op = false;
                    lp_integer_destruct(&z_hi);
                }
                init_box.push_back(RatIv{std::move(lo_r), std::move(hi_r), lo_op, hi_op});
            }

            if (all_bounded) {
                static constexpr size_t kMaxBoxes = 512;
                std::vector<std::vector<RatIv>> stack;
                stack.push_back(std::move(init_box));
                size_t processed = 0;
                bool aborted = false;

                lp_value_t la, lb;
                lp_value_construct_none(&la);
                lp_value_construct_none(&lb);
                lp_rational_t qa, qb;
                lp_rational_construct(&qa);
                lp_rational_construct(&qb);

                while (!stack.empty()) {
                    if (++processed > kMaxBoxes) {
                        aborted = true;
                        break;
                    }
                    std::vector<RatIv> box = std::move(stack.back());
                    stack.pop_back();

                    lp_interval_assignment_reset(lp_interval_assignment_);
                    for (size_t i = 0; i < box.size(); ++i) {
                        rational_to_lp_rational(box[i].lo, qa);
                        lp_value_assign_raw(&la, LP_VALUE_RATIONAL, &qa);
                        if (box[i].lo == box[i].hi) {
                            lp_interval_t pt;
                            lp_interval_construct_point(&pt, &la);
                            lp_interval_assignment_set_interval(lp_interval_assignment_, lp_vars[i], &pt);
                            lp_interval_destruct(&pt);
                        } else {
                            rational_to_lp_rational(box[i].hi, qb);
                            lp_value_assign_raw(&lb, LP_VALUE_RATIONAL, &qb);
                            lp_interval_t iv;
                            lp_interval_construct(&iv, &la, box[i].lo_open ? 1 : 0,
                                                  &lb, box[i].hi_open ? 1 : 0);
                            lp_interval_assignment_set_interval(lp_interval_assignment_, lp_vars[i], &iv);
                            lp_interval_destruct(&iv);
                        }
                    }

                    bool refuted = false;
                    for (const auto& ac : active_cstrs) {
                        lp_polynomial_interval_value(ac.poly, lp_interval_assignment_, &poly_val);
                        if (interval_entails_sign_cond(lp_sign_condition_negate(ac.active_sgn), &poly_val)) {
                            refuted = true;
                            break;
                        }
                    }
                    if (refuted) continue;

                    // Quick midpoint feasibility check: if the box midpoint satisfies all
                    // active constraints (and respects integrality), abort early.
                    bool mid_integrality_ok = true;
                    lp_interval_assignment_reset(lp_interval_assignment_);
                    for (size_t i = 0; i < box.size(); ++i) {
                        Rational mid = (box[i].lo + box[i].hi) * Rational::value_of(1, 2);
                        if (ctx_->var_db().is_int(box_vars[i]) && !mid.is_integral()) {
                            mid_integrality_ok = false;
                            break;
                        }
                        rational_to_lp_rational(mid, qa);
                        lp_value_assign_raw(&la, LP_VALUE_RATIONAL, &qa);
                        lp_interval_t pt;
                        lp_interval_construct_point(&pt, &la);
                        lp_interval_assignment_set_interval(lp_interval_assignment_, lp_vars[i], &pt);
                        lp_interval_destruct(&pt);
                    }
                    bool mid_satisfies_all = mid_integrality_ok;
                    if (mid_integrality_ok) {
                        for (const auto& ac : active_cstrs) {
                            lp_polynomial_interval_value(ac.poly, lp_interval_assignment_, &poly_val);
                            if (!interval_entails_sign_cond(ac.active_sgn, &poly_val)) {
                                mid_satisfies_all = false;
                                break;
                            }
                        }
                    }
                    if (mid_satisfies_all) {
                        aborted = true;
                        break;
                    }

                    // Pick widest dimension to bisect.
                    size_t best_dim = box.size();
                    Rational best_width = Rational::zero();
                    for (size_t i = 0; i < box.size(); ++i) {
                        Rational w = box[i].hi - box[i].lo;
                        if (w > best_width) {
                            best_width = std::move(w);
                            best_dim = i;
                        }
                    }
                    if (best_dim == box.size()) {
                        aborted = true;
                        break;
                    }

                    Rational mid = (box[best_dim].lo + box[best_dim].hi) * Rational::value_of(1, 2);
                    std::vector<RatIv> right = box;
                    box[best_dim].hi = mid;
                    box[best_dim].hi_open = false;
                    right[best_dim].lo = std::move(mid);
                    right[best_dim].lo_open = false;
                    stack.push_back(std::move(right));
                    stack.push_back(std::move(box));
                }

                lp_rational_destruct(&qb);
                lp_rational_destruct(&qa);
                lp_value_destruct(&lb);
                lp_value_destruct(&la);

                if (!aborted && stack.empty()) {
                    report_real_conflict(prop, kNullVar);
                }
            }
        }
    }

    lp_interval_destruct(&var_iv);
    lp_interval_destruct(&poly_val);
}

void NaPlugin::decide(VariableId x, TrailToken& decide_token, bool must) {
    assert(ctx_->var_db().is_arith(x));
    const bool x_is_int = ctx_->var_db().is_int(x);
    const lp_feasibility_set_t* fs = feasible_set_db_.get(x);
    const bool is_global_bound =
        (global_bound_term_ != kNullTerm && ctx_->var_db().get_term(x) == global_bound_term_);

    // After restarts on non-point integer variables, occasionally diversify away from
    // cached / boundary integer values to avoid infinite monotone enumeration on
    // unbounded Diophantine SAT problems (e.g. x > 0, y > 0, z > 0, z^2 = x^2 + y^2).
    // Never diversify the global search bound __mcsat_B, and respect fresh L2O hints
    // until a restart occurs.
    const bool diversify_int =
        x_is_int && !is_global_bound && restarts_since_l2o_ > 0 && (next_rng() % 2 == 0) &&
        (fs == nullptr || !feasibility_set_is_point_int(fs));

    // Check cached hints first.
    const McsatValue* chosen_cached = nullptr;
    if (!diversify_int) {
        const McsatValue* candidates[2] = {nullptr, nullptr};
        const uint32_t ncands = ctx_->trail().get_cached_candidates(x, candidates);
        for (uint32_t i = 0; i < ncands; ++i) {
            if (!candidates[i]->is_lp()) continue;
            const lp_value_t& cv = candidates[i]->lp_value();
            if (x_is_int && !lp_value_is_integer(&cv)) continue;
            if (fs == nullptr || lp_feasibility_set_contains(fs, &cv)) {
                chosen_cached = candidates[i];
                break;
            }
        }
    }

    if (chosen_cached != nullptr) {
        const lp_value_t& cv = chosen_cached->lp_value();
        if (!must && !lp_value_is_rational(&cv) &&
            cv.type == LP_VALUE_ALGEBRAIC && lp_upolynomial_degree(cv.value.a.f) > 2) {
            return;
        }
        decide_token.add(x, *chosen_cached);
        return;
    }

    lp_value_t picked;
    lp_value_construct_zero(&picked);
    if (fs != nullptr) {
        if (x_is_int) {
            feasibility_set_pick_int_value(fs, &picked);
        } else {
            lp_feasibility_set_pick_value(fs, &picked);
        }
    }

    if (diversify_int && lp_value_is_integer(&picked)) {
        const uint64_t max_step = std::min<uint64_t>(8, 1 + restarts_);
        const int64_t step = static_cast<int64_t>(1 + (next_rng() % max_step));
        const bool pos_first = (next_rng() & 1) != 0;
        const int64_t deltas[2] = {pos_first ? step : -step, pos_first ? -step : step};
        lp_integer_t base_z, off_z, cand_z;
        lp_integer_construct(&base_z);
        lp_integer_construct(&off_z);
        lp_integer_construct(&cand_z);
        lp_value_floor(&picked, &base_z);
        lp_value_t cand;
        lp_value_construct_none(&cand);
        for (int64_t d : deltas) {
            lp_integer_assign_int(lp_Z, &off_z, d);
            lp_integer_add(lp_Z, &cand_z, &base_z, &off_z);
            lp_value_assign_raw(&cand, LP_VALUE_INTEGER, &cand_z);
            if (fs == nullptr || lp_feasibility_set_contains(fs, &cand)) {
                lp_value_swap(&picked, &cand);
                break;
            }
        }
        lp_value_destruct(&cand);
        lp_integer_destruct(&cand_z);
        lp_integer_destruct(&off_z);
        lp_integer_destruct(&base_z);
    }

    bool should_decide = true;
    if (!must && !lp_value_is_rational(&picked) &&
        picked.type == LP_VALUE_ALGEBRAIC && lp_upolynomial_degree(picked.value.a.f) > 2) {
        should_decide = false;
    }

    if (should_decide) {
        assert(!x_is_int || lp_value_is_integer(&picked));
        decide_token.add(x, McsatValue::from_lp(picked));
    }
    lp_value_destruct(&picked);
}

void NaPlugin::decide_assignment(VariableId x, const McsatValue& value, TrailToken& decide_token) {
    assert(value.is_lp());
    const lp_feasibility_set_t* fs = feasible_set_db_.get(x);
    decide_token.add(x, value);
    if (fs != nullptr && !lp_feasibility_set_contains(fs, &value.lp_value())) {
        report_assumption_conflict(decide_token, x, value.lp_value());
    }
}

NaFeasibleSetDB::Priority NaPlugin::reason_priority(const std::vector<int32_t>& reasons) const {
    NaFeasibleSetDB::Priority pr{};
    const Trail& trail = ctx_->trail();
    for (int32_t r : reasons) {
        if (r < 0) {
            const size_t spec_idx = static_cast<size_t>(-(r + 1));
            assert(spec_idx < speculated_bounds_.size());
            const uint32_t deg = static_cast<uint32_t>(
                lp_polynomial_degree(speculated_bounds_[spec_idx].poly));
            if (deg > pr.max_degree) pr.max_degree = deg;
        } else {
            const VariableId v = static_cast<VariableId>(r);
            if (trail.has_value(v)) {
                const uint32_t lv = trail.get_level(v);
                if (lv > pr.max_level) pr.max_level = lv;
            }
            auto it = constraints_.find(v);
            if (it != constraints_.end()) {
                if (it->second.is_root) pr.is_root = true;
                const uint32_t deg = static_cast<uint32_t>(lp_polynomial_degree(it->second.poly));
                if (deg > pr.max_degree) pr.max_degree = deg;
            }
        }
    }
    return pr;
}

void NaPlugin::explain_conflict_core(VariableId conflict_var,
                                     const std::vector<int32_t>& core,
                                     const std::vector<int32_t>& lemma_reasons,
                                     std::vector<TermId>& out_conflict) {
    ProjectionMap proj(ctx_->terms(), lp_ctx_, lp_var_order_, lp_assignment_,
                       lp_var_to_term_, ctx_->options().na_mgcd, ctx_->options().na_nlsat, true);

    const Trail& trail = ctx_->trail();

    for (int32_t r : core) {
        if (r < 0) {
            const size_t spec_idx = static_cast<size_t>(-(r + 1));
            proj.add(speculated_bounds_[spec_idx].poly);
        } else {
            const VariableId c_var = static_cast<VariableId>(r);
            const PolyConstraint& c = constraints_.at(c_var);
            bool used_inference = false;
            if (!poly_constraint_is_unit(c) && !c.is_root && conflict_var != kNullVar) {
                const bool negated = !trail.get_bool_value(c_var);
                const lp_variable_t x_lp = find_lp_var(ctx_->var_db().get_term(conflict_var));
                lp_polynomial_t* inf_p =
                    lp_polynomial_constraint_explain_infer_bounds(c.poly, c.sgn, negated ? 1 : 0, x_lp);
                if (inf_p != nullptr) {
                    used_inference = true;
                    proj.add(inf_p);
                    lp_polynomial_delete(inf_p);
                }
            }
            if (!used_inference) {
                proj.add(c.poly);
            }
        }
    }

    for (int32_t r : lemma_reasons) {
        if (r >= 0) {
            proj.add(constraints_.at(static_cast<VariableId>(r)).poly);
        }
    }

    proj.project(out_conflict);

    for (int32_t r : core) {
        if (r < 0) continue; // Speculated split bounds are resolved away!
        const VariableId c_var = static_cast<VariableId>(r);
        TermId lit = ctx_->var_db().get_term(c_var);
        if (!trail.get_bool_value(c_var)) {
            lit = negate_term(lit);
        }
        out_conflict.push_back(lit);
    }
}

void NaPlugin::explain_real_conflict(VariableId x, std::vector<TermId>& out_conflict) {
    std::vector<int32_t> core;
    std::vector<int32_t> lemma_reasons;
    feasible_set_db_.get_conflict_reasons(
        x, nullptr,
        [this](const std::vector<int32_t>& rs) { return reason_priority(rs); },
        core, lemma_reasons);
    explain_conflict_core(x, core, lemma_reasons, out_conflict);
}

void NaPlugin::explain_int_conflict(VariableId x, std::vector<TermId>& out_conflict) {
    const TermId x_term = ctx_->var_db().get_term(x);
    const lp_variable_t x_lp = find_lp_var(x_term);
    assert(x_lp != lp_variable_null);
    assert(lp_assignment_get_value(lp_assignment_, x_lp)->type == LP_VALUE_NONE);
    (void)x_lp;

    lp_value_t v;
    lp_value_construct_none(&v);
    lp_integer_t k_floor, k_ceil;
    lp_integer_construct(&k_floor);
    lp_integer_construct(&k_ceil);

    feasible_set_db_.push();
    const size_t saved_spec_size = speculated_bounds_.size();

    auto make_bound_poly = [&](bool is_upper, const BigInt& bound) -> lp_polynomial_t* {
        // Upper bound x <= bound: bound - x >= 0
        // Lower bound x >= bound: x - bound >= 0
        CanonicalPoly cp = CanonicalPoly::from_var(x_term);
        CanonicalPoly bc = CanonicalPoly::from_const(bound);
        CanonicalPoly diff = is_upper ? CanonicalPoly::sub(bc, cp) : CanonicalPoly::sub(cp, bc);
        lp_polynomial_t* p = canonical_poly_to_lp(diff);
        lp_polynomial_set_external(p);
        return p;
    };

    auto check_trail_contradiction = [&](bool is_upper, const BigInt& bound,
                                         std::vector<TermId>& out) -> bool {
        CanonicalPoly cp = CanonicalPoly::from_var(x_term);
        CanonicalPoly bc = CanonicalPoly::from_const(bound);
        TermId c_term = is_upper ? ctx_->terms().mk_poly_ge0(CanonicalPoly::sub(bc, cp))
                                 : ctx_->terms().mk_poly_ge0(CanonicalPoly::sub(cp, bc));
        const VariableId cv = ctx_->var_db().find_var(unsigned_term(c_term));
        if (cv != kNullVar && ctx_->trail().has_value(cv)) {
            bool cv_val = ctx_->trail().get_bool_value(cv);
            if (is_neg_term(c_term)) cv_val = !cv_val;
            if (!cv_val) {
                // Constraint is already FALSE on the trail; its negation is TRUE on the trail!
                out.push_back(negate_term(c_term));
                return true;
            }
        }
        return false;
    };

    while (true) {
        const lp_feasibility_set_t* cur_fs = feasible_set_db_.get(x);
        assert(cur_fs != nullptr && !lp_feasibility_set_is_empty(cur_fs));
        lp_feasibility_set_pick_first_value(cur_fs, &v);
        normalize_lp_value(v);
        assert(!lp_value_is_integer(&v));

        lp_value_floor(&v, &k_floor);
        lp_value_ceiling(&v, &k_ceil);
        BigInt fl = lp_integer_to_bigint(k_floor);
        BigInt cl = lp_integer_to_bigint(k_ceil);

        // Left branch: x <= floor(v) (guaranteed infeasible with leftmost interval!)
        if (!check_trail_contradiction(true, fl, out_conflict)) {
            feasible_set_db_.push();
            lp_polynomial_t* p_le = make_bound_poly(true, fl);
            lp_feasibility_set_t* fs_le =
                lp_polynomial_constraint_get_feasible_set(p_le, LP_SGN_GE_0, 0, lp_assignment_);
            const int32_t spec_id = -static_cast<int32_t>(speculated_bounds_.size()) - 1;
            SpeculatedBound sb;
            sb.poly = p_le;
            sb.sgn = LP_SGN_GE_0;
            speculated_bounds_.push_back(std::move(sb));

            const bool still_feas = feasible_set_db_.update(x, fs_le, {spec_id});
            assert(!still_feas);
            (void)still_feas;
            explain_real_conflict(x, out_conflict);
            feasible_set_db_.pop();
        }

        // Right branch: x >= ceil(v) (accumulated into feasible_set_db_)
        if (check_trail_contradiction(false, cl, out_conflict)) {
            break;
        }
        lp_polynomial_t* p_ge = make_bound_poly(false, cl);
        lp_feasibility_set_t* fs_ge =
            lp_polynomial_constraint_get_feasible_set(p_ge, LP_SGN_GE_0, 0, lp_assignment_);
        const int32_t spec_id = -static_cast<int32_t>(speculated_bounds_.size()) - 1;
        SpeculatedBound sb;
        sb.poly = p_ge;
        sb.sgn = LP_SGN_GE_0;
        speculated_bounds_.push_back(std::move(sb));

        const bool still_feas = feasible_set_db_.update(x, fs_ge, {spec_id});
        if (!still_feas) {
            explain_real_conflict(x, out_conflict);
            break;
        }
    }

    feasible_set_db_.pop();
    speculated_bounds_.resize(saved_spec_size);

    lp_integer_destruct(&k_floor);
    lp_integer_destruct(&k_ceil);
    lp_value_destruct(&v);

    // Deduplicate conflict literals.
    std::sort(out_conflict.begin(), out_conflict.end());
    out_conflict.erase(std::unique(out_conflict.begin(), out_conflict.end()), out_conflict.end());
}

void NaPlugin::explain_assumption_conflict(VariableId x, std::vector<TermId>& out_conflict) {
    std::vector<int32_t> core;
    std::vector<int32_t> lemma_reasons;
    feasible_set_db_.get_conflict_reasons(
        x, &conflict_assumption_value_,
        [this](const std::vector<int32_t>& rs) { return reason_priority(rs); },
        core, lemma_reasons);

    const Trail& trail = ctx_->trail();
    const lp_variable_t x_lp = find_lp_var(ctx_->var_db().get_term(x));

    if (!lemma_reasons.empty()) {
        lp_assignment_set_value(lp_assignment_, x_lp, &conflict_assumption_value_);
        lp_variable_order_push(lp_var_order_, x_lp);
        for (int32_t r : lemma_reasons) {
            if (r < 0) continue;
            const VariableId cv = static_cast<VariableId>(r);
            bool val = false;
            bool ok = poly_constraint_evaluate(constraints_.at(cv), val);
            (void)ok;
            assert(ok);
            TermId t = ctx_->var_db().get_term(cv);
            out_conflict.push_back(val ? t : negate_term(t));
        }
        lp_variable_order_pop(lp_var_order_);
        lp_assignment_set_value(lp_assignment_, x_lp, nullptr);
        return;
    }

    if (core.empty()) return;
    const VariableId cv = static_cast<VariableId>(core[0]);
    const PolyConstraint& c = constraints_.at(cv);
    const bool c_val = trail.get_bool_value(cv);
    const TermId c_term = ctx_->var_db().get_term(cv);
    out_conflict.push_back(c_val ? c_term : negate_term(c_term));

    // Check if constraint evaluates with x assigned.
    const auto& vlist = wlm_.get_list(wlm_.get_list_ref(cv)).vars;
    bool all_assigned = true;
    for (VariableId v : vlist) {
        if (!trail.has_value(v)) { all_assigned = false; break; }
    }
    if (all_assigned) {
        out_conflict.push_back(c_val ? negate_term(c_term) : c_term);
    } else {
        lp_polynomial_t* p_reason = lp_polynomial_constraint_explain_infer_bounds(
            c.poly, c.sgn, c_val ? 0 : 1, x_lp);
        assert(p_reason != nullptr);
        lp_assignment_set_value(lp_assignment_, x_lp, &conflict_assumption_value_);
        const int sgn = lp_polynomial_sgn(p_reason, lp_assignment_);
        lp_assignment_set_value(lp_assignment_, x_lp, nullptr);
        CanonicalPoly cp = lp_to_canonical_poly(p_reason);
        lp_polynomial_delete(p_reason);
        TermId lit = (sgn == 0) ? ctx_->terms().mk_poly_eq0(std::move(cp))
                   : (sgn > 0)  ? ctx_->terms().mk_poly_gt0(std::move(cp))
                                : ctx_->terms().mk_poly_lt0(std::move(cp));
        out_conflict.push_back(lit);
    }
}

void NaPlugin::get_conflict(std::vector<TermId>& out_conflict) {
    if (conflict_eval_var_ != kNullVar) {
        const TermId t = ctx_->var_db().get_term(conflict_eval_var_);
        const bool v = ctx_->trail().get_bool_value(conflict_eval_var_);
        const TermId lit = v ? t : negate_term(t);
        out_conflict.push_back(lit);
        out_conflict.push_back(negate_term(lit));
        return;
    }
    if (conflict_var_ != kNullVar) {
        explain_real_conflict(conflict_var_, out_conflict);
    } else if (conflict_var_int_ != kNullVar) {
        explain_int_conflict(conflict_var_int_, out_conflict);
    } else if (conflict_var_assumption_ != kNullVar) {
        explain_assumption_conflict(conflict_var_assumption_, out_conflict);
    }
}

TermId NaPlugin::explain_propagation(VariableId var, std::vector<TermId>& out_reasons) {
    const TermId atom = ctx_->var_db().get_term(var);
    const McsatValue& val = ctx_->trail().get_value(var);

    if (val.is_bool()) {
        if (val.bool_value()) {
            out_reasons.push_back(atom);
            return kTrueTerm;
        } else {
            out_reasons.push_back(negate_term(atom));
            return kFalseTerm;
        }
    }

    // Base-level arithmetic constant propagation: true => var = constant.
    assert(ctx_->trail().get_level(var) <= ctx_->trail().decision_level_base());
    assert(val.is_rational());
    return ctx_->terms().mk_arith_const(val.to_rational(), ctx_->var_db().is_int(var));
}

bool NaPlugin::explain_evaluation(TermId t, const McsatValue& expected,
                                  std::vector<VariableId>& out_vars) const {
    if (!expected.is_bool() || t == kNullTerm) return false;
    const TermId pos = unsigned_term(t);
    const bool neg = is_neg_term(t);
    const TermNode& n = ctx_->terms().node(pos);
    const TermKind k = n.kind;
    if (k != TermKind::POLY_EQ0 && k != TermKind::POLY_GE0 && k != TermKind::ROOT_ATOM) {
        return false;
    }

    std::vector<TermId> term_vars;
    n.poly.collect_vars(term_vars);
    if (k == TermKind::ROOT_ATOM) {
        if (std::find(term_vars.begin(), term_vars.end(), n.root_var) == term_vars.end()) {
            term_vars.push_back(n.root_var);
        }
    }

    const Trail& trail = ctx_->trail();
    const VariableDB& vdb = ctx_->var_db();
    std::vector<VariableId> vars;
    vars.reserve(term_vars.size());
    for (TermId vt : term_vars) {
        const VariableId vid = vdb.find_var(vt);
        if (vid == kNullVar || !trail.has_value(vid) || !trail.get_value(vid).is_lp()) {
            return false;
        }
        vars.push_back(vid);
    }

    // Check whether all variables are mapped in LibPoly and whether lp_assignment_ matches trail.
    bool all_lp_mapped = true;
    bool assignment_matches = true;
    for (size_t i = 0; i < term_vars.size(); ++i) {
        const lp_variable_t lpv = find_lp_var(term_vars[i]);
        if (lpv == lp_variable_null) {
            all_lp_mapped = false;
            assignment_matches = false;
            break;
        }
        const lp_value_t* av = lp_assignment_get_value(lp_assignment_, lpv);
        if (!av || av->type == LP_VALUE_NONE ||
            lp_value_cmp(av, &trail.get_value(vars[i]).lp_value()) != 0) {
            assignment_matches = false;
        }
    }

    bool actual = false;
    bool evaluated = false;

    // Fast path 1: registered constraint with matching lp_assignment_.
    if (assignment_matches) {
        const VariableId cstr_var = vdb.find_var(pos);
        if (cstr_var != kNullVar) {
            auto cit = constraints_.find(cstr_var);
            if (cit != constraints_.end()) {
                evaluated = poly_constraint_evaluate(cit->second, actual);
            }
        }
    }

    // Fast path 2: native LibPoly constraint evaluation via temporary polynomial.
    if (!evaluated && all_lp_mapped) {
        lp_assignment_t* tmp_assign = nullptr;
        const lp_assignment_t* eval_assign = lp_assignment_;
        if (!assignment_matches) {
            tmp_assign = lp_assignment_new(lp_var_db_);
            for (size_t i = 0; i < term_vars.size(); ++i) {
                lp_assignment_set_value(tmp_assign, find_lp_var(term_vars[i]),
                                        &trail.get_value(vars[i]).lp_value());
            }
            eval_assign = tmp_assign;
        }

        lp_polynomial_t* tmp_poly = lp_polynomial_new(lp_ctx_);
        lp_monomial_t mono;
        lp_monomial_construct(lp_ctx_, &mono);
        for (const auto& m : n.poly.terms) {
            lp_monomial_clear(lp_ctx_, &mono);
            lp_monomial_set_coefficient(lp_ctx_, &mono, m.coeff.raw());
            for (const auto& [vt, exp] : m.vars) {
                lp_monomial_push(&mono, find_lp_var(vt), exp);
            }
            lp_polynomial_add_monomial(tmp_poly, &mono);
        }
        lp_monomial_destruct(&mono);

        if (k == TermKind::POLY_EQ0) {
            actual = lp_polynomial_constraint_evaluate(tmp_poly, LP_SGN_EQ_0, eval_assign) != 0;
            evaluated = true;
        } else if (k == TermKind::POLY_GE0) {
            actual = lp_polynomial_constraint_evaluate(tmp_poly, LP_SGN_GE_0, eval_assign) != 0;
            evaluated = true;
        } else {
            const lp_variable_t root_lp = find_lp_var(n.root_var);
            if (root_lp != lp_variable_null && lp_polynomial_top_variable(tmp_poly) == root_lp) {
                actual = lp_polynomial_root_constraint_evaluate(
                             tmp_poly, n.root_index, to_lp_sign_cond(n.root_rel), eval_assign) != 0;
                evaluated = true;
            }
        }

        lp_polynomial_delete(tmp_poly);
        if (tmp_assign) lp_assignment_delete(tmp_assign);
    }

    // Fallback path 3: direct lp_value_t evaluation for unregistered variables (POLY_EQ0 / POLY_GE0),
    // and local-order LibPoly evaluation for ROOT_ATOMs whose root_var is not top or unmapped.
    if (!evaluated && (k == TermKind::POLY_EQ0 || k == TermKind::POLY_GE0)) {
        lp_value_t sum, mv, pw, tmp;
        lp_value_construct_zero(&sum);
        lp_value_construct_none(&mv);
        lp_value_construct_none(&pw);
        lp_value_construct_none(&tmp);

        for (const auto& m : n.poly.terms) {
            lp_value_assign_raw(&mv, LP_VALUE_INTEGER, m.coeff.raw());
            for (const auto& [vt, e] : m.vars) {
                const VariableId vid = vdb.find_var(vt);
                const lp_value_t& vv = trail.get_value(vid).lp_value();
                lp_value_pow(&pw, &vv, e);
                normalize_lp_value(pw);
                lp_value_mul(&tmp, &mv, &pw);
                normalize_lp_value(tmp);
                lp_value_swap(&mv, &tmp);
            }
            lp_value_add(&tmp, &sum, &mv);
            normalize_lp_value(tmp);
            lp_value_swap(&sum, &tmp);
        }
        const int sgn = lp_value_sgn(&sum);
        lp_value_destruct(&tmp);
        lp_value_destruct(&pw);
        lp_value_destruct(&mv);
        lp_value_destruct(&sum);

        actual = (k == TermKind::POLY_EQ0) ? (sgn == 0) : (sgn >= 0);
        evaluated = true;
    } else if (!evaluated && k == TermKind::ROOT_ATOM) {
        lp_variable_db_t* lvdb = lp_variable_db_new();
        lp_variable_order_t* lorder = lp_variable_order_new();
        lp_polynomial_context_t* lctx = lp_polynomial_context_new(lp_Z, lvdb, lorder);
        lp_assignment_t* lassign = lp_assignment_new(lvdb);
        lp_assignment_t* lower_assign = lp_assignment_new(lvdb);

        std::unordered_map<TermId, lp_variable_t> lmap;
        lmap.reserve(term_vars.size());
        lp_variable_t local_root = lp_variable_null;
        size_t root_i = term_vars.size();
        for (size_t i = 0; i < term_vars.size(); ++i) {
            if (term_vars[i] == n.root_var) {
                root_i = i;
                continue;
            }
            std::string nm = "v" + std::to_string(i);
            lp_variable_t lv = lp_variable_db_new_variable(lvdb, nm.c_str());
            lmap.emplace(term_vars[i], lv);
            lp_variable_order_push(lorder, lv);
            const lp_value_t& val = trail.get_value(vars[i]).lp_value();
            lp_assignment_set_value(lassign, lv, &val);
            lp_assignment_set_value(lower_assign, lv, &val);
        }
        if (root_i < term_vars.size()) {
            local_root = lp_variable_db_new_variable(lvdb, "r");
            lmap.emplace(n.root_var, local_root);
            lp_variable_order_push(lorder, local_root);
            lp_assignment_set_value(lassign, local_root, &trail.get_value(vars[root_i]).lp_value());
        }

        lp_polynomial_t* lpoly = lp_polynomial_new(lctx);
        lp_monomial_t mono;
        lp_monomial_construct(lctx, &mono);
        for (const auto& m : n.poly.terms) {
            lp_monomial_clear(lctx, &mono);
            lp_monomial_set_coefficient(lctx, &mono, m.coeff.raw());
            for (const auto& [vt, exp] : m.vars) {
                lp_monomial_push(&mono, lmap.at(vt), exp);
            }
            lp_polynomial_add_monomial(lpoly, &mono);
        }
        lp_monomial_destruct(&mono);

        if (local_root != lp_variable_null && lp_polynomial_top_variable(lpoly) == local_root) {
            lp_polynomial_t* red = lp_polynomial_new(lctx);
            lp_polynomial_reductum_m(red, lpoly, lower_assign);
            if (!lp_polynomial_is_constant(red) && lp_polynomial_top_variable(red) == local_root) {
                actual = lp_polynomial_root_constraint_evaluate(
                             red, n.root_index, to_lp_sign_cond(n.root_rel), lassign) != 0;
                evaluated = true;
            } else if (lp_polynomial_sgn(red, lower_assign) != 0) {
                // Evaluated polynomial in root_var is a non-zero constant -> 0 real roots.
                actual = false;
                evaluated = true;
            }
            lp_polynomial_delete(red);
        }

        lp_polynomial_delete(lpoly);
        lp_assignment_delete(lower_assign);
        lp_assignment_delete(lassign);
        lp_polynomial_context_detach(lctx);
        lp_variable_order_detach(lorder);
        lp_variable_db_detach(lvdb);
    }

    if (!evaluated || (neg ? !actual : actual) != expected.bool_value()) {
        return false;
    }
    out_vars.insert(out_vars.end(), vars.begin(), vars.end());
    return true;
}

bool NaPlugin::simplify_conflict_literal(TermId lit, std::vector<TermId>& out_lits) {
    const TermId pos = unsigned_term(lit);
    if (ctx_->terms().kind(pos) != TermKind::ROOT_ATOM) return false;

    const TermNode& n = ctx_->terms().node(pos);
    lp_polynomial_t* p = canonical_poly_to_lp(n.poly);

    ProjectionMap proj(ctx_->terms(), lp_ctx_, lp_var_order_, lp_assignment_,
                       lp_var_to_term_, ctx_->options().na_mgcd, ctx_->options().na_nlsat, false);
    proj.add(p);
    lp_polynomial_delete(p);
    proj.project(out_lits);
    return true;
}

bool NaPlugin::eliminate_var_in_root_atom(TermId true_lit, TermId pos_var, TermId subst,
                                          std::vector<TermId>& out_true_lits) {
    const TermId pos = unsigned_term(true_lit);
    if (ctx_->terms().kind(pos) != TermKind::ROOT_ATOM) return false;

    pos_var = unsigned_term(pos_var);
    const TermNode& n = ctx_->terms().node(pos);
    const Trail& trail = ctx_->trail();
    const VariableDB& vdb = ctx_->var_db();

    // Collect all arithmetic variables in `n.poly`, `n.root_var`, `pos_var`, and `subst`.
    std::vector<TermId> all_terms;
    n.poly.collect_vars(all_terms);
    all_terms.push_back(unsigned_term(n.root_var));
    all_terms.push_back(pos_var);
    const bool subst_is_const = (ctx_->terms().kind(subst) == TermKind::ARITH_CONST);
    if (!subst_is_const) {
        all_terms.push_back(unsigned_term(subst));
    }
    std::sort(all_terms.begin(), all_terms.end());
    all_terms.erase(std::unique(all_terms.begin(), all_terms.end()), all_terms.end());

    // Build a temporary variable order with all other vars sorted by trail index and `pos_var` on top.
    std::vector<TermId> lower_terms;
    lower_terms.reserve(all_terms.size());
    for (TermId t : all_terms) {
        if (t != pos_var) lower_terms.push_back(t);
    }
    std::sort(lower_terms.begin(), lower_terms.end(), [&](TermId a, TermId b) {
        const VariableId va = vdb.find_var(a);
        const VariableId vb = vdb.find_var(b);
        const uint32_t ia = (va != kNullVar && trail.has_value(va)) ? trail.get_index(va) : 0u;
        const uint32_t ib = (vb != kNullVar && trail.has_value(vb)) ? trail.get_index(vb) : 0u;
        if (ia != ib) return ia < ib;
        return a < b;
    });

    lp_variable_order_t* tmp_order = lp_variable_order_new();
    lp_assignment_t* tmp_assign = lp_assignment_new(lp_var_db_);

    for (TermId t : lower_terms) {
        const lp_variable_t lpv = get_or_add_lp_var(t);
        lp_variable_order_push(tmp_order, lpv);
        const VariableId vt = vdb.find_var(t);
        if (vt != kNullVar && trail.has_value(vt) && trail.get_value(vt).is_lp()) {
            lp_assignment_set_value(tmp_assign, lpv, &trail.get_value(vt).lp_value());
        } else if (ctx_->terms().kind(t) == TermKind::ARITH_CONST) {
            McsatValue mv = McsatValue::from_rational(ctx_->terms().node(t).const_val);
            lp_assignment_set_value(tmp_assign, lpv, &mv.lp_value());
        }
    }
    const lp_variable_t top_lpv = get_or_add_lp_var(pos_var);
    lp_variable_order_push(tmp_order, top_lpv);
    // Intentionally leave `top_lpv` unassigned in `tmp_assign` so ProjectionMap treats it as top.

    lp_polynomial_context_t* tmp_ctx =
        lp_polynomial_context_new(lp_Z, lp_var_db_, tmp_order);

    auto build_tmp_poly = [&](const CanonicalPoly& cp) -> lp_polynomial_t* {
        lp_polynomial_t* res = lp_polynomial_new(tmp_ctx);
        lp_monomial_t m;
        lp_monomial_construct(tmp_ctx, &m);
        for (const auto& term : cp.terms) {
            lp_integer_t c;
            bigint_to_lp_integer(term.coeff, c);
            lp_monomial_clear(tmp_ctx, &m);
            lp_monomial_set_coefficient(tmp_ctx, &m, &c);
            lp_integer_destruct(&c);
            for (const auto& [vt, exp] : term.vars) {
                lp_monomial_push(&m, get_or_add_lp_var(vt), exp);
            }
            lp_polynomial_add_monomial(res, &m);
        }
        lp_monomial_destruct(&m);
        return res;
    };

    CanonicalPoly eq_cp;
    if (subst_is_const) {
        const Rational& r = ctx_->terms().node(subst).const_val;
        eq_cp.terms.push_back(Monomial{r.denominator(), {{pos_var, 1u}}});
        if (!r.numerator().is_zero()) {
            eq_cp.terms.push_back(Monomial{-r.numerator(), {}});
        }
    } else {
        eq_cp.terms.push_back(Monomial{BigInt(1), {{pos_var, 1u}}});
        eq_cp.terms.push_back(Monomial{BigInt(-1), {{unsigned_term(subst), 1u}}});
    }
    eq_cp.canonicalize();

    lp_polynomial_t* p_lp = build_tmp_poly(n.poly);
    lp_polynomial_t* eq_lp = build_tmp_poly(eq_cp);

    ProjectionMap proj(ctx_->terms(), tmp_ctx, tmp_order, tmp_assign,
                       lp_var_to_term_, ctx_->options().na_mgcd, ctx_->options().na_nlsat, false);
    proj.add(p_lp);
    proj.add(eq_lp);
    proj.project(out_true_lits);

    lp_polynomial_delete(p_lp);
    lp_polynomial_delete(eq_lp);
    lp_polynomial_context_detach(tmp_ctx);
    lp_assignment_delete(tmp_assign);
    lp_variable_order_detach(tmp_order);
    return true;
}

void NaPlugin::new_lemma_notify(const std::vector<TermId>& lemma, TrailToken& prop) {
    const Trail& trail = ctx_->trail();
    if (!trail.is_at_base_level() || lemma.empty()) return;

    // Check if every literal in the lemma is UNIT in the SAME arithmetic variable x.
    VariableId unit_var = kNullVar;
    std::vector<int32_t> lemma_reasons;
    lemma_reasons.reserve(lemma.size());

    for (TermId lit : lemma) {
        const TermId pos = unsigned_term(lit);
        const VariableId cv = ctx_->var_db().find_var(pos);
        if (cv == kNullVar) return;
        if (!unit_info_.has(cv) || unit_info_.get_state(cv) != ConstraintUnitState::UNIT) {
            return;
        }
        const auto cit = constraints_.find(cv);
        if (cit == constraints_.end() || !poly_constraint_is_valid(cit->second)) {
            return;
        }
        const VariableId uv = unit_info_.get_unit_var(cv);
        if (unit_var == kNullVar) unit_var = uv;
        else if (unit_var != uv) return;
        lemma_reasons.push_back(cv);
    }

    if (unit_var == kNullVar) return;

    lp_feasibility_set_t* union_fs = lp_feasibility_set_new_empty();
    for (TermId lit : lemma) {
        const TermId pos = unsigned_term(lit);
        const VariableId cv = ctx_->var_db().find_var(pos);
        const bool neg = is_neg_term(lit);
        lp_feasibility_set_t* lit_fs = get_feasible_set(cv, unit_var, neg);
        lp_feasibility_set_add(union_fs, lit_fs);
        lp_feasibility_set_delete(lit_fs);
    }

    if (lp_feasibility_set_is_full(union_fs)) {
        lp_feasibility_set_delete(union_fs);
        return;
    }

    const bool ok = feasible_set_db_.update(unit_var, union_fs, std::move(lemma_reasons));
    if (!ok) {
        report_real_conflict(prop, unit_var);
    } else if (ctx_->var_db().is_int(unit_var) &&
               !feasibility_set_contains_int(feasible_set_db_.get(unit_var))) {
        report_int_conflict(prop, unit_var);
    }
}

void NaPlugin::push() {
    scopes_.push_back(ScopeEntry{trail_i_, processed_variables_.size(), lp_var_order_size_});
    feasible_set_db_.push();
}

void NaPlugin::pop() {
    assert(!scopes_.empty());
    const ScopeEntry s = scopes_.back();
    scopes_.pop_back();

    trail_i_ = s.trail_i;

    while (processed_variables_.size() > s.processed_vars_size) {
        const VariableId x = processed_variables_.back();
        processed_variables_.pop_back();
        auto& wlist = wlm_.watch_list(x);
        for (uint32_t list_ref : wlist) {
            const VariableId cstr_var = wlm_.get_list(list_ref).constraint;
            unit_info_.demote(cstr_var, x);
        }
    }

    lp_var_order_size_ = s.lp_var_order_size;
    while (lp_variable_order_size(lp_var_order_) > lp_var_order_size_) {
        const lp_variable_t v = lp_variable_order_top(lp_var_order_);
        lp_variable_order_pop(lp_var_order_);
        lp_assignment_set_value(lp_assignment_, v, nullptr);
    }

    feasible_set_db_.pop();

    conflict_var_ = kNullVar;
    conflict_var_int_ = kNullVar;
    conflict_eval_var_ = kNullVar;
    conflict_var_assumption_ = kNullVar;
    lp_value_assign_raw(&conflict_assumption_value_, LP_VALUE_NONE, nullptr);
}

void NaPlugin::event_notify(PluginEvent ev) {
    if (ev == PluginEvent::SOLVER_RESTART) {
        ++restarts_;
        ++restarts_since_l2o_;
    }
}

} // namespace helix::mcsat
