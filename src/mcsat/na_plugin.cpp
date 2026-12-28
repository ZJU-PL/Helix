#include "mcsat/na_plugin.hpp"
#include "theory/nl/nl_icp.hpp"

#include <poly/upolynomial.h>

#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <memory>
#include <unordered_map>
#include <unordered_set>

namespace helix::mcsat {

// === ProjectionMap for single-cell CAD explanation ===

namespace {

struct TraverseCtx {
    const std::vector<TermId>* lp_to_term = nullptr;
    CanonicalPoly* out = nullptr;
};

void lp_traverse_to_canonical(const lp_polynomial_context_t*, lp_monomial_t* m, void* data) {
    auto* tctx = static_cast<TraverseCtx*>(data);
    Monomial mono;
    mono.coeff = lp_integer_to_bigint(m->a);
    if (mono.coeff.is_zero()) return;
    mono.vars.reserve(m->n);
    for (size_t i = 0; i < m->n; ++i) {
        const lp_variable_t lpv = m->p[i].x;
        assert(lpv < tctx->lp_to_term->size() && (*tctx->lp_to_term)[lpv] != kNullTerm);
        mono.vars.emplace_back((*tctx->lp_to_term)[lpv], static_cast<uint32_t>(m->p[i].d));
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
    static constexpr size_t kMaxProjPolys = 256;
    static constexpr size_t kMaxProjFactorDeg = 12;
    static constexpr size_t kMaxProjPscDeg = 10;
    static constexpr size_t kMaxProjPscDegProd = 36;

    ProjectionMap(McsatTermTable& terms,
                  const lp_polynomial_context_t* lp_ctx,
                  const lp_variable_order_t* lp_var_order,
                  const lp_assignment_t* lp_assignment,
                  const std::vector<TermId>& lp_to_term,
                  bool use_mgcd,
                  bool use_nlsat,
                  bool use_root_constraints,
                  const PluginContext* plugin_ctx = nullptr)
        : terms_(terms),
          lp_ctx_(lp_ctx),
          lp_var_order_(lp_var_order),
          lp_assignment_(lp_assignment),
          lp_to_term_(lp_to_term),
          use_mgcd_(use_mgcd),
          use_nlsat_(use_nlsat),
          use_root_constraints_(use_root_constraints),
          plugin_ctx_(plugin_ctx) {}

    ~ProjectionMap() = default;

    ProjectionMap(const ProjectionMap&) = delete;
    ProjectionMap& operator=(const ProjectionMap&) = delete;

    bool aborted() const noexcept { return aborted_; }

    bool check_abort() noexcept {
        if (aborted_) return true;
        if (plugin_ctx_ && plugin_ctx_->is_termination_requested()) {
            aborted_ = true;
            return true;
        }
        if (all_polys_.ptr()->size > kMaxProjPolys) {
            aborted_ = true;
            return true;
        }
        return false;
    }

    void add(const lp_polynomial_t* p) {
        if (check_abort()) return;
        if (!p || lp_polynomial_is_constant(p) || lp_polynomial_hash_set_contains(all_polys_.ptr(), p)) {
            return;
        }

        const lp_variable_t x = lp_polynomial_top_variable(p);
        LpPolyPtr p_r(lp_polynomial_new(lp_ctx_));
        reduce(x, p, p_r.get());
        if (aborted_) return;

        if (lp_polynomial_is_constant(p_r.get()) ||
            lp_polynomial_hash_set_contains(all_polys_.ptr(), p_r.get())) {
            return;
        }
        if (lp_polynomial_top_variable(p_r.get()) != x) {
            return;
        }
        // Guard against multivariate square-free factorization blowup inside LibPoly.
        if (!lp_polynomial_is_univariate(p_r.get()) && is_poly_too_complex(p_r.get())) {
            aborted_ = true;
            return;
        }

        lp_polynomial_t** factors = nullptr;
        size_t* mults = nullptr;
        size_t nfactors = 0;
        lp_polynomial_factor_square_free(p_r.get(), &factors, &mults, &nfactors);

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

        lp_polynomial_hash_set_insert(all_polys_.ptr(), p);
        lp_polynomial_hash_set_insert(all_polys_.ptr(), p_r.get());

        std::free(factors);
        std::free(mults);
    }

    bool project(std::vector<TermId>& out) {
        if (check_abort()) return false;
        LpPolyPtr p_r(lp_polynomial_new(lp_ctx_));
        LpPolyPtr q_r(lp_polynomial_new(lp_ctx_));
        LpPolyPtr p_r_d(lp_polynomial_new(lp_ctx_));
        LpPolyPtr cell_a_r(lp_polynomial_new(lp_ctx_));
        LpPolyPtr cell_b_r(lp_polynomial_new(lp_ctx_));

        lp_variable_list_order(all_vars_.ptr(), lp_var_order_);
        lp_variable_list_order(unprojected_vars_.ptr(), lp_var_order_);

        while (!check_abort()) {
            lp_variable_t x = pop_top_unprojected_var();
            if (x == lp_variable_null) break;

            lp_polynomial_hash_set_t* x_set = get_set_of(x);
            lp_polynomial_hash_set_close(x_set);

            const bool is_top = (lp_assignment_get_value(lp_assignment_, x)->type == LP_VALUE_NONE);
            const lp_polynomial_t* cell_a_p = nullptr;
            const lp_polynomial_t* cell_b_p = nullptr;

            if (!is_top) {
                construct_cell(x, x_set, out, cell_a_p, cell_b_p);
                if (aborted_) return false;
                if (cell_a_p != nullptr) reduce(x, cell_a_p, cell_a_r.get());
                if (cell_b_p != nullptr) reduce(x, cell_b_p, cell_b_r.get());
                if (aborted_) return false;
            }

            const size_t x_sz = x_set->size;
            for (size_t i = 0; i < x_sz && !check_abort(); ++i) {
                const lp_polynomial_t* p = x_set->data[i];
                assert(lp_polynomial_top_variable(p) == x);

                reduce(x, p, p_r.get());
                if (aborted_) return false;
                const size_t p_r_deg =
                    (lp_polynomial_top_variable(p_r.get()) == x) ? lp_polynomial_degree(p_r.get()) : 0;
                const bool p_r_univ = lp_polynomial_is_univariate(p_r.get()) != 0;

                if (p_r_deg > 1 && !p_r_univ) {
                    lp_polynomial_derivative(p_r_d.get(), p_r.get());
                    lp_polynomial_pp(p_r_d.get(), p_r_d.get());
                    add_pair_projection(x, p_r.get(), p_r_d.get());
                    if (aborted_) return false;
                }

                if (p_r_deg > 0) {
                    if (!use_nlsat_ && !is_top) {
                        // Single-cell projection: project against cell boundary polynomials only.
                        if (cell_a_p != nullptr && p != cell_a_p) {
                            const size_t a_deg = (lp_polynomial_top_variable(cell_a_r.get()) == x)
                                                     ? lp_polynomial_degree(cell_a_r.get())
                                                     : 0;
                            if (a_deg > 0 && (!p_r_univ || !lp_polynomial_is_univariate(cell_a_r.get()))) {
                                add_pair_projection(x, p_r.get(), cell_a_r.get());
                                if (aborted_) return false;
                            }
                        }
                        if (cell_b_p != nullptr && p != cell_b_p) {
                            const size_t b_deg = (lp_polynomial_top_variable(cell_b_r.get()) == x)
                                                     ? lp_polynomial_degree(cell_b_r.get())
                                                     : 0;
                            if (b_deg > 0 && (!p_r_univ || !lp_polynomial_is_univariate(cell_b_r.get()))) {
                                add_pair_projection(x, p_r.get(), cell_b_r.get());
                                if (aborted_) return false;
                            }
                        }
                    } else {
                        // Top conflict level (or full NLSAT mode): project all pairs.
                        for (size_t j = i + 1; j < x_sz && !check_abort(); ++j) {
                            const lp_polynomial_t* q = x_set->data[j];
                            lp_polynomial_reductum_m(q_r.get(), q, lp_assignment_);
                            const size_t q_r_deg = (lp_polynomial_top_variable(q_r.get()) == x)
                                                       ? lp_polynomial_degree(q_r.get())
                                                       : 0;
                            if (q_r_deg == 0) continue;
                            if (p_r_univ && lp_polynomial_is_univariate(q_r.get())) continue;
                            add_pair_projection(x, p_r.get(), q_r.get());
                            if (aborted_) return false;
                        }
                    }
                }
            }
        }
        return !aborted_;
    }

private:
    lp_polynomial_hash_set_t* get_set_of(lp_variable_t var) {
        if (var < var_to_set_idx_.size() && var_to_set_idx_[var] != kNoSet) {
            return sets_[var_to_set_idx_[var]]->ptr();
        }
        const size_t idx = sets_.size();
        sets_.push_back(std::make_unique<LpPolyHashSet>());
        lp_polynomial_hash_set_t* s = sets_.back()->ptr();
        if (var >= var_to_set_idx_.size()) {
            var_to_set_idx_.resize(var + 1, kNoSet);
        }
        var_to_set_idx_[var] = idx;
        if (!lp_variable_list_contains(all_vars_.ptr(), var)) {
            lp_variable_list_push(all_vars_.ptr(), var);
        }
        if (!lp_variable_list_contains(unprojected_vars_.ptr(), var)) {
            lp_variable_list_push(unprojected_vars_.ptr(), var);
        }
        return s;
    }

    void add_if_absent(const lp_polynomial_t* p) {
        if (!lp_polynomial_hash_set_contains(all_polys_.ptr(), p)) {
            lp_variable_t x = lp_polynomial_top_variable(p);
            lp_polynomial_hash_set_t* x_set = get_set_of(x);
            lp_polynomial_hash_set_insert(x_set, p);
            lp_polynomial_hash_set_insert(all_polys_.ptr(), p);
        }
    }

    lp_variable_t pop_top_unprojected_var() {
        if (lp_variable_list_size(unprojected_vars_.ptr()) == 0) return lp_variable_null;
        lp_variable_list_order(unprojected_vars_.ptr(), lp_var_order_);
        lp_variable_t top = lp_variable_list_top(unprojected_vars_.ptr());
        lp_variable_list_pop(unprojected_vars_.ptr());
        return top;
    }

    static bool is_poly_too_complex(const lp_polynomial_t* p) {
        if (lp_polynomial_degree(p) > kMaxProjFactorDeg) return true;
        struct ComplexityCtx {
            size_t terms = 0;
            size_t max_tdeg = 0;
            size_t max_bits = 0;
            bool exceeded = false;
        } cctx;
        auto cb = [](const lp_polynomial_context_t*, lp_monomial_t* m, void* data) {
            auto* c = static_cast<ComplexityCtx*>(data);
            if (c->exceeded) return;
            if (++c->terms > 128) { c->exceeded = true; return; }
            size_t td = 0;
            for (size_t i = 0; i < m->n; ++i) td += m->p[i].d;
            if (td > c->max_tdeg) c->max_tdeg = td;
            if (td > 14) { c->exceeded = true; return; }
            const size_t bits = mpz_sizeinbase(&m->a, 2);
            if (bits > c->max_bits) c->max_bits = bits;
            if (bits > 256) { c->exceeded = true; return; }
        };
        lp_polynomial_traverse(p, cb, &cctx);
        return cctx.exceeded;
    }

    void reduce(lp_variable_t x, const lp_polynomial_t* p, lp_polynomial_t* p_r) {
        if (check_abort()) return;
        LpPolyPtr coeff(lp_polynomial_new(lp_ctx_));
        const size_t p_deg = lp_polynomial_degree(p);
        lp_polynomial_reductum_m(p_r, p, lp_assignment_);
        const size_t p_r_deg =
            (lp_polynomial_top_variable(p_r) == x) ? lp_polynomial_degree(p_r) : 0;

        for (size_t d = p_r_deg; d <= p_deg && !aborted_; ++d) {
            lp_polynomial_get_coefficient(coeff.get(), p, d);
            add(coeff.get());
        }
        if (aborted_) return;
        lp_polynomial_pp(p_r, p_r);
    }

    void ensure_psc_buf(size_t need) {
        while (psc_buf_.size() < need) {
            psc_buf_.emplace_back(lp_polynomial_new(lp_ctx_));
            psc_raw_.push_back(psc_buf_.back().get());
        }
    }

    void add_pair_projection(lp_variable_t x, const lp_polynomial_t* p, const lp_polynomial_t* q) {
        if (check_abort()) return;
        assert(lp_polynomial_top_variable(p) == x);
        assert(lp_polynomial_top_variable(q) == x);
        (void)x;

        const size_t p_deg = lp_polynomial_degree(p);
        const size_t q_deg = lp_polynomial_degree(q);
        const bool both_multivar =
            !lp_polynomial_is_univariate(p) && !lp_polynomial_is_univariate(q);
        if (both_multivar &&
            (p_deg > kMaxProjPscDeg || q_deg > kMaxProjPscDeg ||
             p_deg * q_deg > kMaxProjPscDegProd)) {
            aborted_ = true;
            return;
        }

        if (use_mgcd_) {
            LpPolyVecPtr assumptions(lp_polynomial_mgcd(p, q, lp_assignment_));
            const size_t n = lp_polynomial_vector_size(assumptions.get());
            for (size_t i = 0; i < n && !aborted_; ++i) {
                LpPolyPtr a(lp_polynomial_vector_at(assumptions.get(), i));
                add(a.get());
            }
            return;
        }

        const size_t psc_size = std::min(p_deg, q_deg) + 1;
        ensure_psc_buf(psc_size);

        lp_polynomial_psc(psc_raw_.data(), p, q);
        for (size_t i = 0; i < psc_size && !aborted_; ++i) {
            add(psc_raw_[i]);
            if (aborted_) return;
            if (lp_polynomial_sgn(psc_raw_[i], lp_assignment_) != 0) {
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
            assert(x < lp_to_term_.size() && lp_to_term_[x] != kNullTerm);
            CanonicalPoly cp = to_canonical(p);
            TermId atom = terms_.mk_root_atom(lp_to_term_[x], static_cast<uint32_t>(root_idx),
                                              std::move(cp), rel);
            out.push_back(atom);
        } else {
            // Thom encoding: sign conditions of p and all its derivatives wrt x.
            LpPolyPtr cur(lp_polynomial_new_copy(p));
            LpPolyPtr cur_d(lp_polynomial_new(lp_ctx_));
            while (!lp_polynomial_is_constant(cur.get())) {
                const int sgn = lp_polynomial_sgn(cur.get(), lp_assignment_);
                CanonicalPoly cp = to_canonical(cur.get());
                TermId lit = (sgn < 0) ? terms_.mk_poly_lt0(std::move(cp))
                           : (sgn > 0) ? terms_.mk_poly_gt0(std::move(cp))
                                       : terms_.mk_poly_eq0(std::move(cp));
                if (lit != kTrueTerm && lit != kFalseTerm) {
                    out.push_back(lit);
                }
                if (lp_polynomial_top_variable(cur.get()) != x) break;
                lp_polynomial_derivative(cur_d.get(), cur.get());
                lp_polynomial_swap(cur_d.get(), cur.get());
            }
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

    static constexpr size_t kNoSet = static_cast<size_t>(-1);

    McsatTermTable& terms_;
    const lp_polynomial_context_t* lp_ctx_;
    const lp_variable_order_t* lp_var_order_;
    const lp_assignment_t* lp_assignment_;
    const std::vector<TermId>& lp_to_term_;
    bool use_mgcd_;
    bool use_nlsat_;
    bool use_root_constraints_;
    const PluginContext* plugin_ctx_ = nullptr;
    bool aborted_ = false;

    LpPolyHashSet all_polys_;
    std::vector<std::unique_ptr<LpPolyHashSet>> sets_;
    std::vector<size_t> var_to_set_idx_;
    LpVarList all_vars_;
    LpVarList unprojected_vars_;
    std::vector<LpPolyPtr> psc_buf_;
    std::vector<lp_polynomial_t*> psc_raw_;
};

} // namespace

// === NaPlugin implementation ===

void NaPlugin::clear_caches() {
    eval_cache_.clear();
    fs_cache_[0].clear();
    fs_cache_[1].clear();
}

void NaPlugin::construct(PluginContext* ctx) {
    ctx_ = ctx;
    lp_var_db_.reset(lp_variable_db_new());
    lp_var_order_.reset(lp_variable_order_new());
    lp_ctx_.reset(lp_polynomial_context_new(lp_Z, lp_var_db_.get(), lp_var_order_.get()));
    lp_assignment_.reset(lp_assignment_new(lp_var_db_.get()));
    lp_interval_assignment_.reset(lp_interval_assignment_new(lp_var_db_.get()));
    lp_var_order_size_ = 0;
    brown_order_initialized_ = false;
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
    const size_t tidx = term_index(pos_term);
    if (tidx < term_to_lp_var_.size() && term_to_lp_var_[tidx] != lp_variable_null) {
        return term_to_lp_var_[tidx];
    }
    std::string nm = ctx_->terms().to_string(pos_term);
    lp_variable_t lp_v = lp_variable_db_new_variable(lp_var_db_.get(), nm.c_str());
    if (tidx >= term_to_lp_var_.size()) {
        term_to_lp_var_.resize(tidx + 1, lp_variable_null);
    }
    term_to_lp_var_[tidx] = lp_v;
    if (lp_v >= lp_var_to_term_.size()) {
        lp_var_to_term_.resize(lp_v + 1, kNullTerm);
    }
    lp_var_to_term_[lp_v] = pos_term;
    return lp_v;
}

lp_variable_t NaPlugin::find_lp_var(TermId pos_term) const noexcept {
    if (pos_term == kNullTerm) return lp_variable_null;
    const size_t tidx = term_index(unsigned_term(pos_term));
    return (tidx < term_to_lp_var_.size()) ? term_to_lp_var_[tidx] : lp_variable_null;
}

TermId NaPlugin::lp_var_to_term(lp_variable_t v) const noexcept {
    return (v < lp_var_to_term_.size()) ? lp_var_to_term_[v] : kNullTerm;
}

LpPolyPtr NaPlugin::canonical_poly_to_lp(const CanonicalPoly& p) {
    LpPolyPtr lp_p(lp_polynomial_new(lp_ctx_.get()));
    LpMonomial m(lp_ctx_.get());
    for (const auto& mono : p.terms) {
        lp_monomial_clear(lp_ctx_.get(), m.ptr());
        lp_monomial_set_coefficient(lp_ctx_.get(), m.ptr(), mono.coeff.raw());
        for (const auto& [v_term, exp] : mono.vars) {
            lp_variable_t lp_v = get_or_add_lp_var(v_term);
            lp_monomial_push(m.ptr(), lp_v, exp);
        }
        lp_polynomial_add_monomial(lp_p.get(), m.ptr());
    }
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
    return c.root_var == lp_polynomial_top_variable(c.poly.get());
}

bool NaPlugin::poly_constraint_is_unit(const PolyConstraint& c) const {
    lp_variable_t top = lp_polynomial_top_variable(c.poly.get());
    if (lp_assignment_get_value(lp_assignment_.get(), top)->type != LP_VALUE_NONE) {
        return false;
    }
    LpVarList vars;
    lp_polynomial_get_variables(c.poly.get(), vars.ptr());
    bool unit = true;
    for (size_t i = 0; i < vars.ref().list_size; ++i) {
        lp_variable_t v = vars.ref().list[i];
        if (v != top && lp_assignment_get_value(lp_assignment_.get(), v)->type == LP_VALUE_NONE) {
            unit = false;
            break;
        }
    }
    return unit;
}

bool NaPlugin::poly_constraint_evaluate(const PolyConstraint& c, bool& out_val) const {
    if (c.is_root) {
        if (c.root_var != lp_polynomial_top_variable(c.poly.get())) return false;
        out_val = lp_polynomial_root_constraint_evaluate(
                      c.poly.get(), c.root_index, c.sgn, lp_assignment_.get()) != 0;
        return true;
    }
    out_val = lp_polynomial_constraint_evaluate(c.poly.get(), c.sgn, lp_assignment_.get()) != 0;
    return true;
}

LpFeasibleSetPtr NaPlugin::poly_constraint_feasible_set(const PolyConstraint& c, bool negated) const {
    if (c.is_root) {
        if (c.root_var != lp_polynomial_top_variable(c.poly.get())) {
            return LpFeasibleSetPtr(lp_feasibility_set_new_full());
        }
        return LpFeasibleSetPtr(lp_polynomial_root_constraint_get_feasible_set(
            c.poly.get(), c.root_index, c.sgn, negated ? 1 : 0, lp_assignment_.get()));
    }

    // LibPoly's lp_polynomial_constraint_get_feasible_set samples midpoints between
    // roots and unconditionally clears lp_assignment_[top] to NULL afterwards.
    // Callers must only invoke it when top is unassigned; guard defensively as well.
    lp_variable_t top = lp_variable_null;
    bool had_top_val = false;
    LpValue saved_top_val;
    if (!lp_polynomial_is_constant(c.poly.get())) {
        top = lp_polynomial_top_variable(c.poly.get());
        const lp_value_t* cur = lp_assignment_get_value(lp_assignment_.get(), top);
        assert(cur->type == LP_VALUE_NONE &&
               "lp_polynomial_constraint_get_feasible_set requires top variable to be unassigned");
        if (cur->type != LP_VALUE_NONE) {
            lp_value_assign(saved_top_val.ptr(), cur);
            lp_assignment_set_value(lp_assignment_.get(), top, nullptr);
            had_top_val = true;
        }
    }

    LpFeasibleSetPtr fs(lp_polynomial_constraint_get_feasible_set(
        c.poly.get(), c.sgn, negated ? 1 : 0, lp_assignment_.get()));

    if (had_top_val) {
        lp_assignment_set_value(lp_assignment_.get(), top, saved_top_val.ptr());
    }
    return fs;
}

void NaPlugin::collect_constraint_vars(TermId t, std::vector<VariableId>& out_vars,
                                       std::vector<uint32_t>* out_degs) {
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

    VariableDB& vdb = ctx_->var_db();
    for (const auto& [vt, deg] : var_degs) {
        VariableId vid = vdb.get_or_create_var(vt);
        out_vars.push_back(vid);
        if (out_degs) out_degs->push_back(deg);
    }
}

void NaPlugin::add_poly_constraint(VariableId cstr_var) {
    if (find_constraint(cstr_var) != nullptr) return;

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

    lp_polynomial_set_external(c.poly.get());
    const size_t idx = static_cast<size_t>(cstr_var);
    if (idx >= constraints_.size()) {
        constraints_.resize(idx + 1);
    }
    constraints_[idx] = std::move(c);
    all_constraint_vars_.push_back(cstr_var);
}

LpFeasibleSetPtr NaPlugin::get_feasible_set(VariableId cstr_var, VariableId top_var, bool negated) {
    const PolyConstraint* cp = find_constraint(cstr_var);
    assert(cp != nullptr);
    const PolyConstraint& c = *cp;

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
    const size_t idx = static_cast<size_t>(cstr_var);
    if (idx < cache.size() && cache[idx].set != nullptr &&
        cache[idx].top_var == top_var && cache[idx].timestamp == ts) {
        return LpFeasibleSetPtr(lp_feasibility_set_new_copy(cache[idx].set.get()));
    }

    LpFeasibleSetPtr fs = poly_constraint_feasible_set(c, negated);
    if (idx >= cache.size()) {
        cache.resize(idx + 1);
    }
    LpFeasibleSetPtr copy(lp_feasibility_set_new_copy(fs.get()));
    cache[idx] = FeasibleCacheEntry{top_var, ts, std::move(fs)};
    return copy;
}

bool NaPlugin::evaluate_constraint_cached(VariableId cstr_var, bool& out_val, uint32_t& out_level) {
    const PolyConstraint* cp = find_constraint(cstr_var);
    if (cp == nullptr) return false;
    const PolyConstraint& c = *cp;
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

    const size_t idx = static_cast<size_t>(cstr_var);
    if (idx < eval_cache_.size() && eval_cache_[idx].valid && eval_cache_[idx].timestamp == ts) {
        out_val = eval_cache_[idx].value;
        return true;
    }

    bool val = false;
    if (!poly_constraint_evaluate(c, val)) return false;
    if (idx >= eval_cache_.size()) {
        eval_cache_.resize(idx + 1);
    }
    eval_cache_[idx] = EvalCacheEntry{ts, true, val};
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
    lp_value_assign(conflict_assumption_value_.ptr(), &val);
    prop.conflict();
    ++stat_conflicts_;
}

void NaPlugin::infer_bounds_from_constraint(VariableId cstr_var, TrailToken& prop) {
    const Trail& trail = ctx_->trail();
    if (!trail.is_at_base_level()) return;

    const PolyConstraint* cp = find_constraint(cstr_var);
    if (cp == nullptr || cp->is_root) return;
    const PolyConstraint& c = *cp;
    const bool negated = !trail.get_bool_value(cstr_var);

    lp_interval_assignment_reset(lp_interval_assignment_.get());
    const int res = lp_polynomial_constraint_infer_bounds(
        c.poly.get(), c.sgn, negated ? 1 : 0, lp_interval_assignment_.get());
    if (res == 0) return;
    if (res == -1) {
        report_real_conflict(prop, kNullVar);
        return;
    }

    LpVarList vars;
    lp_polynomial_get_variables(c.poly.get(), vars.ptr());

    for (size_t i = 0; i < vars.ref().list_size && trail.is_consistent(); ++i) {
        const lp_variable_t x_lp = vars.ref().list[i];
        const lp_interval_t* iv =
            lp_interval_assignment_get_interval(lp_interval_assignment_.get(), x_lp);
        if (!iv || lp_interval_is_full(iv)) continue;

        // Only record non-unit inferred bounds if LibPoly can explain them later.
        LpPolyPtr test_exp(lp_polynomial_constraint_explain_infer_bounds(
            c.poly.get(), c.sgn, negated ? 1 : 0, x_lp));
        if (!test_exp) continue;

        const TermId x_term = lp_var_to_term(x_lp);
        const VariableId x = ctx_->var_db().find_var(x_term);
        if (x == kNullVar || has_processed_assignment(x) || trail.has_value(x)) continue;

        LpFeasibleSetPtr fs(lp_feasibility_set_new_from_interval(iv));
        bool ok = feasible_set_db_.update(x, std::move(fs), {cstr_var});
        if (!ok) {
            report_real_conflict(prop, x);
        } else if (ctx_->var_db().is_int(x) &&
                   !feasibility_set_contains_int(feasible_set_db_.get(x))) {
            note_int_conflict(x);
        }
    }
}

void NaPlugin::process_unit_constraint(VariableId cstr_var, TrailToken& prop) {
    const Trail& trail = ctx_->trail();
    if (!trail.has_value(cstr_var)) return;

    const PolyConstraint* cp = find_constraint(cstr_var);
    if (cp == nullptr || !poly_constraint_is_valid(*cp)) return;

    const VariableId x = unit_info_.get_unit_var(cstr_var);
    assert(x != kNullVar);

    const bool negated = !trail.get_bool_value(cstr_var);
    LpFeasibleSetPtr cstr_fs = get_feasible_set(cstr_var, x, negated);

    const bool still_feasible = feasible_set_db_.update(x, std::move(cstr_fs), {cstr_var});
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
    lp_assignment_set_value(lp_assignment_.get(), lp_v, &val.lp_value());
    lp_variable_order_push(lp_var_order_.get(), lp_v);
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
        LpFeasibleSetPtr union_fs;

        for (TermId lit : ch) {
            const VariableId cv = ctx_->var_db().find_var(unsigned_term(lit));
            if (cv == kNullVar || !wlm_.has_constraint(cv)) { all_same_uni = false; break; }
            const PolyConstraint* cp = find_constraint(cv);
            if (cp == nullptr || cp->is_root) { all_same_uni = false; break; }
            const auto& vars = wlm_.get_list(wlm_.get_list_ref(cv)).vars;
            if (vars.size() != 1) { all_same_uni = false; break; }
            if (common_x == kNullVar) {
                common_x = vars[0];
                if (has_processed_assignment(common_x) || trail.has_value(common_x)) {
                    all_same_uni = false;
                    break;
                }
            } else if (common_x != vars[0]) { all_same_uni = false; break; }

            LpFeasibleSetPtr lfs = poly_constraint_feasible_set(*cp, is_neg_term(lit));
            if (!union_fs) {
                union_fs = std::move(lfs);
            } else {
                lp_feasibility_set_add(union_fs.get(), lfs.get());
            }
        }

        if (all_same_uni && common_x != kNullVar && union_fs != nullptr) {
            if (lp_feasibility_set_is_empty(union_fs.get())) {
                report_real_conflict(prop, kNullVar);
            } else {
                lp_feasibility_set_to_interval(union_fs.get(), &var_iv);
                const TermId x_term = ctx_->var_db().get_term(common_x);
                const RationalPoly xp = RationalPoly::from_var(x_term);
                if (var_iv.is_point) {
                    if (lp_value_is_rational(&var_iv.a)) {
                        LpRational q;
                        lp_value_get_rational(&var_iv.a, q.ptr());
                        Rational rv = lp_rational_to_rational(q.ref());
                        emit_base_lemma(ctx_->terms().mk_rpoly_eq(xp, RationalPoly::from_rational(rv)));
                    }
                } else {
                    if (var_iv.a.type != LP_VALUE_MINUS_INFINITY && lp_value_is_rational(&var_iv.a)) {
                        LpRational q;
                        lp_value_get_rational(&var_iv.a, q.ptr());
                        Rational lo = lp_rational_to_rational(q.ref());
                        TermId bnd = var_iv.a_open
                                         ? ctx_->terms().mk_rpoly_gt(xp, RationalPoly::from_rational(lo))
                                         : ctx_->terms().mk_rpoly_ge(xp, RationalPoly::from_rational(lo));
                        emit_base_lemma(bnd);
                    }
                    if (var_iv.b.type != LP_VALUE_PLUS_INFINITY && lp_value_is_rational(&var_iv.b)) {
                        LpRational q;
                        lp_value_get_rational(&var_iv.b, q.ptr());
                        Rational hi = lp_rational_to_rational(q.ref());
                        TermId bnd = var_iv.b_open
                                         ? ctx_->terms().mk_rpoly_lt(xp, RationalPoly::from_rational(hi))
                                         : ctx_->terms().mk_rpoly_le(xp, RationalPoly::from_rational(hi));
                        emit_base_lemma(bnd);
                    }
                }
            }
        }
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

    // Pass 1.5: Multi-round LibPoly Candidate ICP at base level (linear/quadratic isolation + sign check).
    // Only run when at least one active base-level constraint is genuinely nonlinear (total degree >= 2);
    // on purely linear systems, native FM and unit propagation avoid adding redundant bound lemmas.
    bool has_nonlinear_base = false;
    if (trail.is_consistent() && !all_constraint_vars_.empty() && all_constraint_vars_.size() <= 128) {
        const VariableDB& vdb_chk = ctx_->var_db();
        for (VariableId cstr_var : all_constraint_vars_) {
            if (!trail.has_value(cstr_var)) continue;
            const TermNode& n = ctx_->terms().node(vdb_chk.get_term(cstr_var));
            if (n.kind != TermKind::POLY_EQ0 && n.kind != TermKind::POLY_GE0) continue;
            for (const auto& m : n.poly.terms) {
                uint32_t td = 0;
                for (const auto& [_, e] : m.vars) td += e;
                if (td >= 2) { has_nonlinear_base = true; break; }
            }
            if (has_nonlinear_base) break;
        }
    }
    if (has_nonlinear_base) {
        nl_icp::IcpConfig icp_cfg;
        icp_cfg.max_rounds = 8;
        icp_cfg.max_contractions = 128;
        icp_cfg.max_endpoint_bits = 48;
        nl_icp::CandidateIcp icp(icp_cfg);

        std::unordered_map<VariableId, uint32_t> var_to_icp;
        std::vector<VariableId> icp_to_var;
        const VariableDB& vdb = ctx_->var_db();

        auto get_icp_var = [&](VariableId vid) -> uint32_t {
            if (auto it = var_to_icp.find(vid); it != var_to_icp.end()) return it->second;
            const uint32_t iv = icp.add_var(vdb.is_int(vid));
            var_to_icp.emplace(vid, iv);
            icp_to_var.push_back(vid);

            // Seed from current base-level trail value or feasible set interval.
            if (trail.has_value(vid) && trail.get_value(vid).is_rational()) {
                const Rational rv = trail.get_value(vid).to_rational();
                icp.set_initial_lower(iv, rv, false, -1);
                icp.set_initial_upper(iv, rv, false, -1);
            } else if (feasible_set_db_.get(vid) != nullptr) {
                feasible_set_db_.approximate_value(vid, &var_iv);
                if (var_iv.is_point) {
                    if (lp_value_is_rational(&var_iv.a)) {
                        LpRational q;
                        lp_value_get_rational(&var_iv.a, q.ptr());
                        const Rational rv = lp_rational_to_rational(q.ref());
                        icp.set_initial_lower(iv, rv, false, -1);
                        icp.set_initial_upper(iv, rv, false, -1);
                    }
                } else {
                    if (var_iv.a.type != LP_VALUE_MINUS_INFINITY && lp_value_is_rational(&var_iv.a)) {
                        LpRational q;
                        lp_value_get_rational(&var_iv.a, q.ptr());
                        icp.set_initial_lower(iv, lp_rational_to_rational(q.ref()), var_iv.a_open != 0, -1);
                    }
                    if (var_iv.b.type != LP_VALUE_PLUS_INFINITY && lp_value_is_rational(&var_iv.b)) {
                        LpRational q;
                        lp_value_get_rational(&var_iv.b, q.ptr());
                        icp.set_initial_upper(iv, lp_rational_to_rational(q.ref()), var_iv.b_open != 0, -1);
                    }
                }
            }
            return iv;
        };

        bool icp_conflict = false;
        for (VariableId cstr_var : all_constraint_vars_) {
            if (icp_conflict || !trail.has_value(cstr_var)) continue;
            const TermId pos_t = vdb.get_term(cstr_var);
            const TermNode& n = ctx_->terms().node(pos_t);
            const bool val = trail.get_bool_value(cstr_var);
            nl_icp::IcpRel rel = nl_icp::IcpRel::EQ;
            if (n.kind == TermKind::POLY_EQ0) {
                if (!val) continue; // disequality not useful for ICP
                rel = nl_icp::IcpRel::EQ;
            } else if (n.kind == TermKind::POLY_GE0) {
                rel = val ? nl_icp::IcpRel::GE : nl_icp::IcpRel::LT;
            } else {
                continue;
            }
            if (n.poly.terms.size() > 64) continue;

            nl_icp::IcpPoly ip;
            ip.terms.reserve(n.poly.terms.size());
            bool ok = true;
            for (const auto& m : n.poly.terms) {
                nl_icp::IcpMono im;
                im.coeff = m.coeff;
                im.vars.reserve(m.vars.size());
                for (const auto& [vt, e] : m.vars) {
                    const VariableId vid = vdb.find_var(vt);
                    if (vid == kNullVar) { ok = false; break; }
                    im.vars.emplace_back(get_icp_var(vid), e);
                }
                if (!ok) break;
                ip.terms.push_back(std::move(im));
            }
            if (!ok) continue;
            if (!icp.add_constraint(ip, rel, static_cast<int32_t>(cstr_var))) {
                icp_conflict = true;
                break;
            }
        }

        if (icp_conflict || (icp.propagate() && icp.has_conflict())) {
            stat_icp_contractions_ += std::max<uint32_t>(1u, icp.num_contractions());
            report_real_conflict(prop, kNullVar);
        } else if (icp.num_contractions() > 0) {
            stat_icp_contractions_ += icp.num_contractions();
            for (uint32_t iv = 0; iv < icp.num_vars() && trail.is_consistent(); ++iv) {
                const VariableId vid = icp_to_var[iv];
                if (trail.has_value(vid)) continue;
                const TermId vt = vdb.get_term(vid);
                if (ctx_->terms().kind(vt) == TermKind::ARITH_CONST) continue;
                const auto& bnd = icp.interval(iv);
                const RationalPoly xp = RationalPoly::from_var(vt);
                if (bnd.is_point() && (icp.lo_improved(iv) || icp.hi_improved(iv))) {
                    emit_base_lemma(ctx_->terms().mk_rpoly_eq(xp, RationalPoly::from_rational(bnd.lo)));
                } else {
                    if (icp.lo_improved(iv) && bnd.has_lo) {
                        TermId lem = bnd.lo_open
                                         ? ctx_->terms().mk_rpoly_gt(xp, RationalPoly::from_rational(bnd.lo))
                                         : ctx_->terms().mk_rpoly_ge(xp, RationalPoly::from_rational(bnd.lo));
                        emit_base_lemma(lem);
                    }
                    if (icp.hi_improved(iv) && bnd.has_hi) {
                        TermId lem = bnd.hi_open
                                         ? ctx_->terms().mk_rpoly_lt(xp, RationalPoly::from_rational(bnd.hi))
                                         : ctx_->terms().mk_rpoly_le(xp, RationalPoly::from_rational(bnd.hi));
                        emit_base_lemma(lem);
                    }
                }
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
        const PolyConstraint* cp = find_constraint(cstr_var);
        if (cp == nullptr || cp->is_root) continue;
        if (!wlm_.has_constraint(cstr_var)) continue;

        lp_interval_assignment_reset(lp_interval_assignment_.get());
        const auto& vars = wlm_.get_list(wlm_.get_list_ref(cstr_var)).vars;
        bool any_bounded = false;
        for (VariableId x : vars) {
            if (feasible_set_db_.get(x) != nullptr) any_bounded = true;
            feasible_set_db_.approximate_value(x, &var_iv);
            lp_variable_t x_lp = find_lp_var(ctx_->var_db().get_term(x));
            if (x_lp != lp_variable_null) {
                lp_interval_assignment_set_interval(lp_interval_assignment_.get(), x_lp, &var_iv);
            }
        }
        if (!any_bounded) continue;

        lp_polynomial_interval_value(cp->poly.get(), lp_interval_assignment_.get(), &poly_val);
        const lp_sign_condition_t pos_sgn = cp->sgn;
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
        for (TermId term_id : lp_var_to_term_) {
            if (term_id == kNullTerm) continue;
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
            const PolyConstraint* cp = find_constraint(cstr_var);
            if (cp == nullptr || cp->is_root) continue;
            if (!wlm_.has_constraint(cstr_var)) continue;
            const auto& vars = wlm_.get_list(wlm_.get_list_ref(cstr_var)).vars;
            if (vars.size() < 2) continue;
            const bool val = trail.get_bool_value(cstr_var);
            const lp_sign_condition_t sgn =
                val ? cp->sgn : lp_sign_condition_negate(cp->sgn);
            active_cstrs.push_back(ActiveCstr{cp->poly.get(), sgn});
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

                    lp_interval_assignment_reset(lp_interval_assignment_.get());
                    for (size_t i = 0; i < box.size(); ++i) {
                        rational_to_lp_rational(box[i].lo, qa);
                        lp_value_assign_raw(&la, LP_VALUE_RATIONAL, &qa);
                        if (box[i].lo == box[i].hi) {
                            LpInterval pt(&la);
                            lp_interval_assignment_set_interval(
                                lp_interval_assignment_.get(), lp_vars[i], pt.ptr());
                        } else {
                            rational_to_lp_rational(box[i].hi, qb);
                            lp_value_assign_raw(&lb, LP_VALUE_RATIONAL, &qb);
                            LpInterval iv(&la, box[i].lo_open ? 1 : 0, &lb, box[i].hi_open ? 1 : 0);
                            lp_interval_assignment_set_interval(
                                lp_interval_assignment_.get(), lp_vars[i], iv.ptr());
                        }
                    }

                    bool refuted = false;
                    for (const auto& ac : active_cstrs) {
                        lp_polynomial_interval_value(ac.poly, lp_interval_assignment_.get(), &poly_val);
                        if (interval_entails_sign_cond(lp_sign_condition_negate(ac.active_sgn), &poly_val)) {
                            refuted = true;
                            break;
                        }
                    }
                    if (refuted) continue;

                    // Quick midpoint feasibility check: if the box midpoint satisfies all
                    // active constraints (and respects integrality), abort early.
                    bool mid_integrality_ok = true;
                    lp_interval_assignment_reset(lp_interval_assignment_.get());
                    for (size_t i = 0; i < box.size(); ++i) {
                        Rational mid = (box[i].lo + box[i].hi) * Rational::value_of(1, 2);
                        if (ctx_->var_db().is_int(box_vars[i]) && !mid.is_integral()) {
                            mid_integrality_ok = false;
                            break;
                        }
                        rational_to_lp_rational(mid, qa);
                        lp_value_assign_raw(&la, LP_VALUE_RATIONAL, &qa);
                        LpInterval pt(&la);
                        lp_interval_assignment_set_interval(
                            lp_interval_assignment_.get(), lp_vars[i], pt.ptr());
                    }
                    bool mid_satisfies_all = mid_integrality_ok;
                    if (mid_integrality_ok) {
                        for (const auto& ac : active_cstrs) {
                            lp_polynomial_interval_value(ac.poly, lp_interval_assignment_.get(), &poly_val);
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
                lp_polynomial_degree(speculated_bounds_[spec_idx].poly.get()));
            if (deg > pr.max_degree) pr.max_degree = deg;
        } else {
            const VariableId v = static_cast<VariableId>(r);
            if (trail.has_value(v)) {
                const uint32_t lv = trail.get_level(v);
                if (lv > pr.max_level) pr.max_level = lv;
            }
            const PolyConstraint* cp = find_constraint(v);
            if (cp != nullptr) {
                if (cp->is_root) pr.is_root = true;
                const uint32_t deg = static_cast<uint32_t>(lp_polynomial_degree(cp->poly.get()));
                if (deg > pr.max_degree) pr.max_degree = deg;
            }
        }
    }
    return pr;
}

bool NaPlugin::try_explain_fm(VariableId conflict_var,
                              int32_t r0,
                              int32_t r1,
                              std::vector<TermId>& out_conflict) {
    if (conflict_var == kNullVar) return false;
    const lp_variable_t x_lp = find_lp_var(ctx_->var_db().get_term(conflict_var));
    if (x_lp == lp_variable_null) return false;
    if (lp_assignment_get_value(lp_assignment_.get(), x_lp)->type != LP_VALUE_NONE) {
        return false;
    }

    const Trail& trail = ctx_->trail();
    auto extract = [&](int32_t r, lp_polynomial_t*& out_p, lp_sign_condition_t& out_sgn) -> bool {
        if (r < 0) {
            const size_t spec_idx = static_cast<size_t>(-(r + 1));
            if (spec_idx >= speculated_bounds_.size()) return false;
            out_p = speculated_bounds_[spec_idx].poly.get();
            out_sgn = speculated_bounds_[spec_idx].sgn;
        } else {
            const VariableId c_var = static_cast<VariableId>(r);
            const PolyConstraint* c = find_constraint(c_var);
            if (c == nullptr || c->is_root) return false;
            lp_polynomial_ensure_order(c->poly.get());
            if (!poly_constraint_is_unit(*c)) return false;
            out_p = c->poly.get();
            const bool negated = !trail.get_bool_value(c_var);
            out_sgn = negated ? lp_sign_condition_negate(c->sgn) : c->sgn;
        }
        if (out_p == nullptr || lp_polynomial_is_constant(out_p)) return false;
        lp_polynomial_ensure_order(out_p);
        return lp_polynomial_top_variable(out_p) == x_lp;
    };

    lp_polynomial_t* p0 = nullptr;
    lp_polynomial_t* p1 = nullptr;
    lp_sign_condition_t s0 = LP_SGN_EQ_0;
    lp_sign_condition_t s1 = LP_SGN_EQ_0;
    if (!extract(r0, p0, s0) || !extract(r1, p1, s1)) return false;

    // Decompose each polynomial as p = sum_{k>=2} c_k x^k + a*x + b where every c_k vanishes in M
    // and a(M) != 0. Any non-constant c_k is recorded as an equality assumption (c_k == 0).
    std::vector<LpPolyPtr> zero_assumps;
    auto decompose_linear = [&](const lp_polynomial_t* p,
                                LpPolyPtr& out_a,
                                LpPolyPtr& out_b) -> bool {
        const size_t deg = lp_polynomial_degree(p);
        if (deg < 1) return false;
        for (size_t k = deg; k >= 2; --k) {
            LpPolyPtr ck(lp_polynomial_new(lp_ctx_.get()));
            lp_polynomial_get_coefficient(ck.get(), p, k);
            if (lp_polynomial_is_zero(ck.get())) continue;
            if (lp_polynomial_sgn(ck.get(), lp_assignment_.get()) != 0) {
                return false; // True degree in M is >= 2; fall back to CAD projection.
            }
            if (!lp_polynomial_is_constant(ck.get())) {
                zero_assumps.push_back(std::move(ck));
            }
        }
        out_a.reset(lp_polynomial_new(lp_ctx_.get()));
        out_b.reset(lp_polynomial_new(lp_ctx_.get()));
        lp_polynomial_get_coefficient(out_a.get(), p, 1);
        lp_polynomial_get_coefficient(out_b.get(), p, 0);
        if (lp_polynomial_is_zero(out_a.get())) return false;
        return lp_polynomial_sgn(out_a.get(), lp_assignment_.get()) != 0;
    };

    LpPolyPtr a0, b0, a1, b1;
    if (!decompose_linear(p0, a0, b0) || !decompose_linear(p1, a1, b1)) {
        return false;
    }

    auto flip_sgn = [](lp_sign_condition_t s) noexcept -> lp_sign_condition_t {
        switch (s) {
            case LP_SGN_LT_0: return LP_SGN_GT_0;
            case LP_SGN_LE_0: return LP_SGN_GE_0;
            case LP_SGN_GT_0: return LP_SGN_LT_0;
            case LP_SGN_GE_0: return LP_SGN_LE_0;
            default: return s;
        }
    };
    auto neg_poly = [&](LpPolyPtr& poly) {
        LpPolyPtr tmp(lp_polynomial_new(lp_ctx_.get()));
        lp_polynomial_neg(tmp.get(), poly.get());
        poly = std::move(tmp);
    };

    // Normalize both constraints so a0(M) > 0 and a1(M) > 0.
    if (lp_polynomial_sgn(a0.get(), lp_assignment_.get()) < 0) {
        neg_poly(a0);
        neg_poly(b0);
        s0 = flip_sgn(s0);
    }
    if (lp_polynomial_sgn(a1.get(), lp_assignment_.get()) < 0) {
        neg_poly(a1);
        neg_poly(b1);
        s1 = flip_sgn(s1);
    }

    auto is_lower = [](lp_sign_condition_t s) noexcept {
        return s == LP_SGN_GT_0 || s == LP_SGN_GE_0 || s == LP_SGN_EQ_0;
    };
    auto is_upper = [](lp_sign_condition_t s) noexcept {
        return s == LP_SGN_LT_0 || s == LP_SGN_LE_0 || s == LP_SGN_EQ_0;
    };

    const lp_polynomial_t* A0 = a0.get();
    const lp_polynomial_t* B0 = b0.get();
    const lp_polynomial_t* A1 = a1.get();
    const lp_polynomial_t* B1 = b1.get();
    lp_sign_condition_t S0 = s0;
    lp_sign_condition_t S1 = s1;

    bool need_a0_gt0 = false;
    bool need_a1_gt0 = false;
    bool need_a0_ne0 = false;
    lp_sign_condition_t R_sgn = LP_SGN_EQ_0;

    if (S0 == LP_SGN_EQ_0 && S1 == LP_SGN_EQ_0) {
        R_sgn = LP_SGN_EQ_0;
    } else if (S0 == LP_SGN_EQ_0 && S1 == LP_SGN_NE_0) {
        need_a0_ne0 = true;
        R_sgn = LP_SGN_NE_0;
    } else if (S0 == LP_SGN_NE_0 && S1 == LP_SGN_EQ_0) {
        std::swap(A0, A1);
        std::swap(B0, B1);
        std::swap(S0, S1);
        need_a0_ne0 = true;
        R_sgn = LP_SGN_NE_0;
    } else if (is_lower(S0) && is_upper(S1)) {
        const bool strict = (S0 == LP_SGN_GT_0 || S1 == LP_SGN_LT_0);
        R_sgn = strict ? LP_SGN_GT_0 : LP_SGN_GE_0;
        need_a0_gt0 = (S1 != LP_SGN_EQ_0);
        need_a1_gt0 = (S0 != LP_SGN_EQ_0);
    } else if (is_upper(S0) && is_lower(S1)) {
        std::swap(A0, A1);
        std::swap(B0, B1);
        std::swap(S0, S1);
        const bool strict = (S0 == LP_SGN_GT_0 || S1 == LP_SGN_LT_0);
        R_sgn = strict ? LP_SGN_GT_0 : LP_SGN_GE_0;
        need_a0_gt0 = (S1 != LP_SGN_EQ_0);
        need_a1_gt0 = (S0 != LP_SGN_EQ_0);
    } else {
        return false;
    }

    // Resolvent R = A1 * B0 - A0 * B1 (free of x_lp).
    LpPolyPtr t1(lp_polynomial_new(lp_ctx_.get()));
    LpPolyPtr t2(lp_polynomial_new(lp_ctx_.get()));
    LpPolyPtr R(lp_polynomial_new(lp_ctx_.get()));
    lp_polynomial_mul(t1.get(), A1, B0);
    lp_polynomial_mul(t2.get(), A0, B1);
    lp_polynomial_sub(R.get(), t1.get(), t2.get());

    // Soundness guard: implied resolvent `(R R_sgn 0)` must evaluate to FALSE under M.
    const int r_sgn = lp_polynomial_sgn(R.get(), lp_assignment_.get());
    const bool r_holds = (R_sgn == LP_SGN_EQ_0) ? (r_sgn == 0)
                       : (R_sgn == LP_SGN_NE_0) ? (r_sgn != 0)
                       : (R_sgn == LP_SGN_GT_0) ? (r_sgn > 0)
                       : (R_sgn == LP_SGN_GE_0) ? (r_sgn >= 0)
                       : (R_sgn == LP_SGN_LT_0) ? (r_sgn < 0)
                                                : (r_sgn <= 0);
    if (r_holds) return false;

    McsatTermTable& terms = ctx_->terms();

    for (const auto& ck : zero_assumps) {
        TermId lit = terms.mk_poly_eq0(lp_to_canonical_poly(ck.get()));
        if (lit != kTrueTerm && lit != kNullTerm) {
            out_conflict.push_back(lit);
        }
    }
    if (need_a0_ne0 && !lp_polynomial_is_constant(A0)) {
        TermId lit = negate_term(terms.mk_poly_eq0(lp_to_canonical_poly(A0)));
        if (lit != kTrueTerm && lit != kNullTerm) out_conflict.push_back(lit);
    }
    if (need_a0_gt0 && !lp_polynomial_is_constant(A0)) {
        TermId lit = terms.mk_poly_gt0(lp_to_canonical_poly(A0));
        if (lit != kTrueTerm && lit != kNullTerm) out_conflict.push_back(lit);
    }
    if (need_a1_gt0 && !lp_polynomial_is_constant(A1)) {
        TermId lit = terms.mk_poly_gt0(lp_to_canonical_poly(A1));
        if (lit != kTrueTerm && lit != kNullTerm) out_conflict.push_back(lit);
    }

    if (!lp_polynomial_is_constant(R.get())) {
        CanonicalPoly rcp = lp_to_canonical_poly(R.get());
        TermId neg_r = kNullTerm;
        switch (R_sgn) {
            case LP_SGN_EQ_0: neg_r = negate_term(terms.mk_poly_eq0(std::move(rcp))); break;
            case LP_SGN_NE_0: neg_r = terms.mk_poly_eq0(std::move(rcp)); break;
            case LP_SGN_GT_0: neg_r = terms.mk_poly_le0(std::move(rcp)); break;
            case LP_SGN_GE_0: neg_r = terms.mk_poly_lt0(std::move(rcp)); break;
            case LP_SGN_LT_0: neg_r = terms.mk_poly_ge0(std::move(rcp)); break;
            case LP_SGN_LE_0: neg_r = terms.mk_poly_gt0(std::move(rcp)); break;
        }
        if (neg_r != kTrueTerm && neg_r != kNullTerm) {
            out_conflict.push_back(neg_r);
        }
    }

    for (int32_t r : {r0, r1}) {
        if (r < 0) continue;
        const VariableId c_var = static_cast<VariableId>(r);
        TermId lit = ctx_->var_db().get_term(c_var);
        if (!trail.get_bool_value(c_var)) {
            lit = negate_term(lit);
        }
        out_conflict.push_back(lit);
    }

    ++stat_fm_resolutions_;
    return true;
}

bool NaPlugin::explain_conflict_core(VariableId conflict_var,
                                     const std::vector<int32_t>& core,
                                     const std::vector<int32_t>& lemma_reasons,
                                     std::vector<TermId>& out_conflict) {
    // Fast path: 2-constraint Fourier-Motzkin resolution avoids full CAD/PSC projection & root atoms.
    if (core.size() == 2 && lemma_reasons.empty() &&
        try_explain_fm(conflict_var, core[0], core[1], out_conflict)) {
        return true;
    }

    ProjectionMap proj(ctx_->terms(), lp_ctx_.get(), lp_var_order_.get(), lp_assignment_.get(),
                       lp_var_to_term_, ctx_->options().na_mgcd, ctx_->options().na_nlsat, true,
                       ctx_);

    const Trail& trail = ctx_->trail();

    for (int32_t r : core) {
        if (proj.aborted()) return false;
        if (r < 0) {
            const size_t spec_idx = static_cast<size_t>(-(r + 1));
            proj.add(speculated_bounds_[spec_idx].poly.get());
        } else {
            const VariableId c_var = static_cast<VariableId>(r);
            const PolyConstraint& c = *find_constraint(c_var);
            bool used_inference = false;
            if (!poly_constraint_is_unit(c) && !c.is_root && conflict_var != kNullVar) {
                const bool negated = !trail.get_bool_value(c_var);
                const lp_variable_t x_lp = find_lp_var(ctx_->var_db().get_term(conflict_var));
                LpPolyPtr inf_p(lp_polynomial_constraint_explain_infer_bounds(
                    c.poly.get(), c.sgn, negated ? 1 : 0, x_lp));
                if (inf_p != nullptr) {
                    used_inference = true;
                    proj.add(inf_p.get());
                }
            }
            if (!used_inference) {
                proj.add(c.poly.get());
            }
        }
    }

    for (int32_t r : lemma_reasons) {
        if (proj.aborted()) return false;
        if (r >= 0) {
            proj.add(find_constraint(static_cast<VariableId>(r))->poly.get());
        }
    }

    if (!proj.project(out_conflict)) {
        out_conflict.clear();
        return false;
    }

    for (int32_t r : core) {
        if (r < 0) continue; // Speculated split bounds are resolved away!
        const VariableId c_var = static_cast<VariableId>(r);
        TermId lit = ctx_->var_db().get_term(c_var);
        if (!trail.get_bool_value(c_var)) {
            lit = negate_term(lit);
        }
        out_conflict.push_back(lit);
    }
    return true;
}

bool NaPlugin::explain_real_conflict(VariableId x, std::vector<TermId>& out_conflict) {
    std::vector<int32_t> core;
    std::vector<int32_t> lemma_reasons;
    feasible_set_db_.get_conflict_reasons(
        x, nullptr,
        [this](const std::vector<int32_t>& rs) { return reason_priority(rs); },
        core, lemma_reasons);
    return explain_conflict_core(x, core, lemma_reasons, out_conflict);
}

void NaPlugin::explain_int_conflict(VariableId x, std::vector<TermId>& out_conflict) {
    const TermId x_term = ctx_->var_db().get_term(x);
    const lp_variable_t x_lp = find_lp_var(x_term);
    assert(x_lp != lp_variable_null);
    assert(lp_assignment_get_value(lp_assignment_.get(), x_lp)->type == LP_VALUE_NONE);
    (void)x_lp;

    LpValue v;
    LpInteger k_floor;
    LpInteger k_ceil;

    feasible_set_db_.push();
    const size_t saved_spec_size = speculated_bounds_.size();

    auto make_bound_poly = [&](bool is_upper, const BigInt& bound) -> LpPolyPtr {
        // Upper bound x <= bound: bound - x >= 0
        // Lower bound x >= bound: x - bound >= 0
        CanonicalPoly cp = CanonicalPoly::from_var(x_term);
        CanonicalPoly bc = CanonicalPoly::from_const(bound);
        CanonicalPoly diff = is_upper ? CanonicalPoly::sub(bc, cp) : CanonicalPoly::sub(cp, bc);
        LpPolyPtr p = canonical_poly_to_lp(diff);
        lp_polynomial_set_external(p.get());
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
        lp_feasibility_set_pick_first_value(cur_fs, v.ptr());
        normalize_lp_value(v.ref());
        assert(!lp_value_is_integer(v.ptr()));

        lp_value_floor(v.ptr(), k_floor.ptr());
        lp_value_ceiling(v.ptr(), k_ceil.ptr());
        BigInt fl = lp_integer_to_bigint(k_floor.ref());
        BigInt cl = lp_integer_to_bigint(k_ceil.ref());

        // Left branch: x <= floor(v) (guaranteed infeasible with leftmost interval!)
        if (!check_trail_contradiction(true, fl, out_conflict)) {
            feasible_set_db_.push();
            LpPolyPtr p_le = make_bound_poly(true, fl);
            LpFeasibleSetPtr fs_le(lp_polynomial_constraint_get_feasible_set(
                p_le.get(), LP_SGN_GE_0, 0, lp_assignment_.get()));
            const int32_t spec_id = -static_cast<int32_t>(speculated_bounds_.size()) - 1;
            speculated_bounds_.push_back(SpeculatedBound{std::move(p_le), LP_SGN_GE_0});

            const bool still_feas = feasible_set_db_.update(x, std::move(fs_le), {spec_id});
            assert(!still_feas);
            (void)still_feas;
            const bool ok = explain_real_conflict(x, out_conflict);
            feasible_set_db_.pop();
            if (!ok) {
                feasible_set_db_.pop();
                speculated_bounds_.resize(saved_spec_size);
                out_conflict.clear();
                return;
            }
        }

        // Right branch: x >= ceil(v) (accumulated into feasible_set_db_)
        if (check_trail_contradiction(false, cl, out_conflict)) {
            break;
        }
        LpPolyPtr p_ge = make_bound_poly(false, cl);
        LpFeasibleSetPtr fs_ge(lp_polynomial_constraint_get_feasible_set(
            p_ge.get(), LP_SGN_GE_0, 0, lp_assignment_.get()));
        const int32_t spec_id = -static_cast<int32_t>(speculated_bounds_.size()) - 1;
        speculated_bounds_.push_back(SpeculatedBound{std::move(p_ge), LP_SGN_GE_0});

        const bool still_feas = feasible_set_db_.update(x, std::move(fs_ge), {spec_id});
        if (!still_feas) {
            if (!explain_real_conflict(x, out_conflict)) {
                feasible_set_db_.pop();
                speculated_bounds_.resize(saved_spec_size);
                out_conflict.clear();
                return;
            }
            break;
        }
    }

    feasible_set_db_.pop();
    speculated_bounds_.resize(saved_spec_size);

    // Deduplicate conflict literals.
    std::sort(out_conflict.begin(), out_conflict.end());
    out_conflict.erase(std::unique(out_conflict.begin(), out_conflict.end()), out_conflict.end());
}

void NaPlugin::explain_assumption_conflict(VariableId x, std::vector<TermId>& out_conflict) {
    std::vector<int32_t> core;
    std::vector<int32_t> lemma_reasons;
    feasible_set_db_.get_conflict_reasons(
        x, conflict_assumption_value_.ptr(),
        [this](const std::vector<int32_t>& rs) { return reason_priority(rs); },
        core, lemma_reasons);

    const Trail& trail = ctx_->trail();
    const lp_variable_t x_lp = find_lp_var(ctx_->var_db().get_term(x));

    if (!lemma_reasons.empty()) {
        lp_assignment_set_value(lp_assignment_.get(), x_lp, conflict_assumption_value_.ptr());
        lp_variable_order_push(lp_var_order_.get(), x_lp);
        for (int32_t r : lemma_reasons) {
            if (r < 0) continue;
            const VariableId cv = static_cast<VariableId>(r);
            bool val = false;
            bool ok = poly_constraint_evaluate(*find_constraint(cv), val);
            (void)ok;
            assert(ok);
            TermId t = ctx_->var_db().get_term(cv);
            out_conflict.push_back(val ? t : negate_term(t));
        }
        lp_variable_order_pop(lp_var_order_.get());
        lp_assignment_set_value(lp_assignment_.get(), x_lp, nullptr);
        return;
    }

    if (core.empty()) return;
    const VariableId cv = static_cast<VariableId>(core[0]);
    const PolyConstraint& c = *find_constraint(cv);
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
        LpPolyPtr p_reason(lp_polynomial_constraint_explain_infer_bounds(
            c.poly.get(), c.sgn, c_val ? 0 : 1, x_lp));
        assert(p_reason != nullptr);
        lp_assignment_set_value(lp_assignment_.get(), x_lp, conflict_assumption_value_.ptr());
        const int sgn = lp_polynomial_sgn(p_reason.get(), lp_assignment_.get());
        lp_assignment_set_value(lp_assignment_.get(), x_lp, nullptr);
        CanonicalPoly cp = lp_to_canonical_poly(p_reason.get());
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
        if (!explain_real_conflict(conflict_var_, out_conflict)) {
            out_conflict.clear();
        }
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
        const lp_value_t* av = lp_assignment_get_value(lp_assignment_.get(), lpv);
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
            const PolyConstraint* cp = find_constraint(cstr_var);
            if (cp != nullptr) {
                evaluated = poly_constraint_evaluate(*cp, actual);
            }
        }
    }

    // Fast path 2: native LibPoly constraint evaluation via temporary polynomial.
    if (!evaluated && all_lp_mapped) {
        LpAssignPtr tmp_assign;
        const lp_assignment_t* eval_assign = lp_assignment_.get();
        if (!assignment_matches) {
            tmp_assign.reset(lp_assignment_new(lp_var_db_.get()));
            for (size_t i = 0; i < term_vars.size(); ++i) {
                lp_assignment_set_value(tmp_assign.get(), find_lp_var(term_vars[i]),
                                        &trail.get_value(vars[i]).lp_value());
            }
            eval_assign = tmp_assign.get();
        }

        LpPolyPtr tmp_poly(lp_polynomial_new(lp_ctx_.get()));
        {
            LpMonomial mono(lp_ctx_.get());
            for (const auto& m : n.poly.terms) {
                lp_monomial_clear(lp_ctx_.get(), mono.ptr());
                lp_monomial_set_coefficient(lp_ctx_.get(), mono.ptr(), m.coeff.raw());
                for (const auto& [vt, exp] : m.vars) {
                    lp_monomial_push(mono.ptr(), find_lp_var(vt), exp);
                }
                lp_polynomial_add_monomial(tmp_poly.get(), mono.ptr());
            }
        }

        if (k == TermKind::POLY_EQ0) {
            actual = lp_polynomial_constraint_evaluate(tmp_poly.get(), LP_SGN_EQ_0, eval_assign) != 0;
            evaluated = true;
        } else if (k == TermKind::POLY_GE0) {
            actual = lp_polynomial_constraint_evaluate(tmp_poly.get(), LP_SGN_GE_0, eval_assign) != 0;
            evaluated = true;
        } else {
            const lp_variable_t root_lp = find_lp_var(n.root_var);
            if (root_lp != lp_variable_null && lp_polynomial_top_variable(tmp_poly.get()) == root_lp) {
                actual = lp_polynomial_root_constraint_evaluate(
                             tmp_poly.get(), n.root_index, to_lp_sign_cond(n.root_rel), eval_assign) != 0;
                evaluated = true;
            }
        }
    }

    // Fallback path 3: direct lp_value_t evaluation for unregistered variables (POLY_EQ0 / POLY_GE0),
    // and local-order LibPoly evaluation for ROOT_ATOMs whose root_var is not top or unmapped.
    if (!evaluated && (k == TermKind::POLY_EQ0 || k == TermKind::POLY_GE0)) {
        LpValue sum = LpValue::zero();
        LpValue mv, pw, tmp;

        for (const auto& m : n.poly.terms) {
            lp_value_assign_raw(mv.ptr(), LP_VALUE_INTEGER, m.coeff.raw());
            for (const auto& [vt, e] : m.vars) {
                const VariableId vid = vdb.find_var(vt);
                const lp_value_t& vv = trail.get_value(vid).lp_value();
                lp_value_pow(pw.ptr(), &vv, e);
                normalize_lp_value(pw.ref());
                lp_value_mul(tmp.ptr(), mv.ptr(), pw.ptr());
                normalize_lp_value(tmp.ref());
                lp_value_swap(mv.ptr(), tmp.ptr());
            }
            lp_value_add(tmp.ptr(), sum.ptr(), mv.ptr());
            normalize_lp_value(tmp.ref());
            lp_value_swap(sum.ptr(), tmp.ptr());
        }
        const int sgn = lp_value_sgn(sum.ptr());
        actual = (k == TermKind::POLY_EQ0) ? (sgn == 0) : (sgn >= 0);
        evaluated = true;
    } else if (!evaluated && k == TermKind::ROOT_ATOM) {
        LpVarDbPtr lvdb(lp_variable_db_new());
        LpVarOrderPtr lorder(lp_variable_order_new());
        LpPolyCtxPtr lctx(lp_polynomial_context_new(lp_Z, lvdb.get(), lorder.get()));
        LpAssignPtr lassign(lp_assignment_new(lvdb.get()));
        LpAssignPtr lower_assign(lp_assignment_new(lvdb.get()));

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
            lp_variable_t lv = lp_variable_db_new_variable(lvdb.get(), nm.c_str());
            lmap.emplace(term_vars[i], lv);
            lp_variable_order_push(lorder.get(), lv);
            const lp_value_t& val = trail.get_value(vars[i]).lp_value();
            lp_assignment_set_value(lassign.get(), lv, &val);
            lp_assignment_set_value(lower_assign.get(), lv, &val);
        }
        if (root_i < term_vars.size()) {
            local_root = lp_variable_db_new_variable(lvdb.get(), "r");
            lmap.emplace(n.root_var, local_root);
            lp_variable_order_push(lorder.get(), local_root);
            lp_assignment_set_value(lassign.get(), local_root, &trail.get_value(vars[root_i]).lp_value());
        }

        LpPolyPtr lpoly(lp_polynomial_new(lctx.get()));
        {
            LpMonomial mono(lctx.get());
            for (const auto& m : n.poly.terms) {
                lp_monomial_clear(lctx.get(), mono.ptr());
                lp_monomial_set_coefficient(lctx.get(), mono.ptr(), m.coeff.raw());
                for (const auto& [vt, exp] : m.vars) {
                    lp_monomial_push(mono.ptr(), lmap.at(vt), exp);
                }
                lp_polynomial_add_monomial(lpoly.get(), mono.ptr());
            }
        }

        if (local_root != lp_variable_null && lp_polynomial_top_variable(lpoly.get()) == local_root) {
            LpPolyPtr red(lp_polynomial_new(lctx.get()));
            lp_polynomial_reductum_m(red.get(), lpoly.get(), lower_assign.get());
            if (!lp_polynomial_is_constant(red.get()) &&
                lp_polynomial_top_variable(red.get()) == local_root) {
                actual = lp_polynomial_root_constraint_evaluate(
                             red.get(), n.root_index, to_lp_sign_cond(n.root_rel), lassign.get()) != 0;
                evaluated = true;
            } else if (lp_polynomial_sgn(red.get(), lower_assign.get()) != 0) {
                // Evaluated polynomial in root_var is a non-zero constant -> 0 real roots.
                actual = false;
                evaluated = true;
            }
        }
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
    LpPolyPtr p = canonical_poly_to_lp(n.poly);

    ProjectionMap proj(ctx_->terms(), lp_ctx_.get(), lp_var_order_.get(), lp_assignment_.get(),
                       lp_var_to_term_, ctx_->options().na_mgcd, ctx_->options().na_nlsat, false);
    proj.add(p.get());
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

    LpVarOrderPtr tmp_order(lp_variable_order_new());
    LpAssignPtr tmp_assign(lp_assignment_new(lp_var_db_.get()));

    for (TermId t : lower_terms) {
        const lp_variable_t lpv = get_or_add_lp_var(t);
        lp_variable_order_push(tmp_order.get(), lpv);
        const VariableId vt = vdb.find_var(t);
        if (vt != kNullVar && trail.has_value(vt) && trail.get_value(vt).is_lp()) {
            lp_assignment_set_value(tmp_assign.get(), lpv, &trail.get_value(vt).lp_value());
        } else if (ctx_->terms().kind(t) == TermKind::ARITH_CONST) {
            McsatValue mv = McsatValue::from_rational(ctx_->terms().node(t).const_val);
            lp_assignment_set_value(tmp_assign.get(), lpv, &mv.lp_value());
        }
    }
    const lp_variable_t top_lpv = get_or_add_lp_var(pos_var);
    lp_variable_order_push(tmp_order.get(), top_lpv);
    // Intentionally leave `top_lpv` unassigned in `tmp_assign` so ProjectionMap treats it as top.

    LpPolyCtxPtr tmp_ctx(lp_polynomial_context_new(lp_Z, lp_var_db_.get(), tmp_order.get()));

    auto build_tmp_poly = [&](const CanonicalPoly& cp) -> LpPolyPtr {
        LpPolyPtr res(lp_polynomial_new(tmp_ctx.get()));
        LpMonomial m(tmp_ctx.get());
        for (const auto& term : cp.terms) {
            lp_monomial_clear(tmp_ctx.get(), m.ptr());
            lp_monomial_set_coefficient(tmp_ctx.get(), m.ptr(), term.coeff.raw());
            for (const auto& [vt, exp] : term.vars) {
                lp_monomial_push(m.ptr(), get_or_add_lp_var(vt), exp);
            }
            lp_polynomial_add_monomial(res.get(), m.ptr());
        }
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

    LpPolyPtr p_lp = build_tmp_poly(n.poly);
    LpPolyPtr eq_lp = build_tmp_poly(eq_cp);

    ProjectionMap proj(ctx_->terms(), tmp_ctx.get(), tmp_order.get(), tmp_assign.get(),
                       lp_var_to_term_, ctx_->options().na_mgcd, ctx_->options().na_nlsat, false);
    proj.add(p_lp.get());
    proj.add(eq_lp.get());
    proj.project(out_true_lits);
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
        const PolyConstraint* cp = find_constraint(cv);
        if (cp == nullptr || !poly_constraint_is_valid(*cp)) {
            return;
        }
        const VariableId uv = unit_info_.get_unit_var(cv);
        if (unit_var == kNullVar) unit_var = uv;
        else if (unit_var != uv) return;
        lemma_reasons.push_back(cv);
    }

    if (unit_var == kNullVar) return;

    LpFeasibleSetPtr union_fs(lp_feasibility_set_new_empty());
    for (TermId lit : lemma) {
        const TermId pos = unsigned_term(lit);
        const VariableId cv = ctx_->var_db().find_var(pos);
        const bool neg = is_neg_term(lit);
        LpFeasibleSetPtr lit_fs = get_feasible_set(cv, unit_var, neg);
        lp_feasibility_set_add(union_fs.get(), lit_fs.get());
    }

    if (lp_feasibility_set_is_full(union_fs.get())) {
        return;
    }

    const bool ok = feasible_set_db_.update(unit_var, std::move(union_fs), std::move(lemma_reasons));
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
    while (lp_variable_order_size(lp_var_order_.get()) > lp_var_order_size_) {
        const lp_variable_t v = lp_variable_order_top(lp_var_order_.get());
        lp_variable_order_pop(lp_var_order_.get());
        lp_assignment_set_value(lp_assignment_.get(), v, nullptr);
    }

    feasible_set_db_.pop();

    conflict_var_ = kNullVar;
    conflict_var_int_ = kNullVar;
    conflict_eval_var_ = kNullVar;
    conflict_var_assumption_ = kNullVar;
    lp_value_assign_raw(conflict_assumption_value_.ptr(), LP_VALUE_NONE, nullptr);
}

void NaPlugin::initialize_brown_var_order() {
    if (brown_order_initialized_ || all_constraint_vars_.size() < 2) return;
    brown_order_initialized_ = true;

    struct BrownInfo {
        VariableId var = kNullVar;
        uint32_t max_deg = 0;
        uint32_t max_terms_tdeg = 0;
        uint32_t max_lc_deg = 0;
        uint32_t num_terms = 0;
        uint32_t num_polys = 0;
        double cur_activity = 0.0;
    };

    const McsatTermTable& terms = ctx_->terms();
    const VariableDB& vdb = ctx_->var_db();
    const Trail& trail = ctx_->trail();

    std::unordered_map<VariableId, BrownInfo> stats;
    stats.reserve(lp_var_to_term_.size() * 2 + 1);

    uint32_t max_var_deg = 0;
    for (VariableId cv : all_constraint_vars_) {
        if (find_constraint(cv) == nullptr) continue;
        const TermId pos_t = vdb.get_term(cv);
        const TermNode& n = terms.node(pos_t);
        if (n.kind != TermKind::POLY_EQ0 && n.kind != TermKind::POLY_GE0) continue;

        std::unordered_map<VariableId, uint32_t> poly_max_deg;
        for (const auto& mono : n.poly.terms) {
            uint32_t m_tdeg = 0;
            for (const auto& [vt, e] : mono.vars) m_tdeg += e;
            for (const auto& [vt, e] : mono.vars) {
                if (vt == global_bound_term_ || terms.kind(vt) == TermKind::ARITH_CONST) continue;
                const VariableId vid = vdb.find_var(vt);
                if (vid == kNullVar || trail.has_value(vid)) continue;
                auto& bi = stats[vid];
                bi.var = vid;
                if (e > bi.max_deg) bi.max_deg = e;
                if (e > max_var_deg) max_var_deg = e;
                if (m_tdeg > bi.max_terms_tdeg) bi.max_terms_tdeg = m_tdeg;
                const uint32_t lc_deg = m_tdeg - e;
                if (lc_deg > bi.max_lc_deg) bi.max_lc_deg = lc_deg;
                ++bi.num_terms;
                auto& pmd = poly_max_deg[vid];
                if (e > pmd) pmd = e;
            }
        }
        for (const auto& [vid, _] : poly_max_deg) {
            ++stats[vid].num_polys;
        }
    }

    // Brown/triangular CAD ordering is only beneficial when at least one variable has
    // individual degree >= 2 (putting high-degree variables at lower CAD levels and linear
    // variables at the top for FM). On purely linear or multilinear (max_deg == 1) systems,
    // preserve the natural VSIDS/registration activity order.
    if (stats.size() < 2 || max_var_deg < 2) return;

    std::vector<BrownInfo> ordered;
    ordered.reserve(stats.size());
    double max_existing = 2.0;
    for (auto& [_, bi] : stats) {
        bi.cur_activity = ctx_->variable_activity(bi.var);
        if (bi.cur_activity > max_existing) max_existing = bi.cur_activity;
        ordered.push_back(bi);
    }

    // Brown / Triangular CAD ordering: higher-degree variables are decided earlier (lower CAD
    // levels), keeping linear/low-degree variables at the top where FM and low-degree projection
    // are cheapest.
    std::sort(ordered.begin(), ordered.end(), [](const BrownInfo& a, const BrownInfo& b) {
        if (a.max_deg != b.max_deg) return a.max_deg > b.max_deg;
        if (a.max_terms_tdeg != b.max_terms_tdeg) return a.max_terms_tdeg > b.max_terms_tdeg;
        if (a.max_lc_deg != b.max_lc_deg) return a.max_lc_deg > b.max_lc_deg;
        if (a.num_terms != b.num_terms) return a.num_terms > b.num_terms;
        if (a.num_polys != b.num_polys) return a.num_polys > b.num_polys;
        return a.var < b.var;
    });

    const double hi = std::min(max_existing, 32.0);
    const double lo = 1.0;
    const size_t n = ordered.size();
    for (size_t i = 0; i < n; ++i) {
        const double frac = (n > 1) ? static_cast<double>(n - 1 - i) / static_cast<double>(n - 1) : 1.0;
        ctx_->set_variable_activity(ordered[i].var, lo + (hi - lo) * frac);
    }
}

void NaPlugin::event_notify(PluginEvent ev) {
    if (ev == PluginEvent::SOLVER_START) {
        initialize_brown_var_order();
    } else if (ev == PluginEvent::SOLVER_RESTART) {
        ++restarts_;
        ++restarts_since_l2o_;
    }
}

void NaPlugin::gc_mark(GcInfo& gc) {
    feasible_set_db_.for_each_active_reason([&](VariableId x, int32_t r) {
        gc.mark(x);
        if (r >= 0) gc.mark(static_cast<VariableId>(r));
    });
    for (VariableId cv : arith_const_vars_) {
        gc.mark(cv);
    }
    if (global_bound_term_ != kNullTerm) {
        gc.mark_term_vars(global_bound_term_, ctx_->terms(), ctx_->var_db());
    }
}

void NaPlugin::gc_sweep(const GcInfo& gc) {
    bool any_removed = false;
    for (uint32_t vi = 0; vi < gc.num_vars(); ++vi) {
        const VariableId v = static_cast<VariableId>(vi);
        if (gc.is_marked(v)) continue;
        if (vi < constraints_.size() && constraints_[vi].poly != nullptr) {
            constraints_[vi].poly.reset();
            constraints_[vi].is_root = false;
            constraints_[vi].root_var = lp_variable_null;
            constraints_[vi].root_index = 0;
            any_removed = true;
        }
        if (wlm_.has_constraint(v)) {
            wlm_.remove_constraint(v);
            any_removed = true;
        }
        unit_info_.erase(v);
        if (vi < eval_cache_.size()) eval_cache_[vi] = EvalCacheEntry{};
        if (vi < fs_cache_[0].size()) fs_cache_[0][vi] = FeasibleCacheEntry{};
        if (vi < fs_cache_[1].size()) fs_cache_[1][vi] = FeasibleCacheEntry{};
    }
    if (any_removed) {
        size_t keep = 0;
        for (VariableId cv : all_constraint_vars_) {
            if (gc.is_marked(cv)) all_constraint_vars_[keep++] = cv;
        }
        all_constraint_vars_.resize(keep);
        wlm_.scrub_deleted_watches();
    }
}

} // namespace helix::mcsat
