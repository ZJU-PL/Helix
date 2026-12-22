#include "theory/difflogic/diff_logic_theory.hpp"
#include "convert/smt_affine_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <limits>
#include <memory>

namespace helix::dl {

namespace {

struct DlAtom : public DPLLAtom {
    uint32_t src = 0; // encodes (src - dst <= cost)
    uint32_t dst = 0;
    Rational cost_r;
    int32_t cost_eps = 0;
    bool is_int = true;
    Term* smt_term = nullptr;

    DlAtom(uint32_t s, uint32_t d, Rational cr, int32_t ce, bool ii, uint32_t lvl, Term* t)
        : DPLLAtom(AtomKind::BoundConstraint, lvl, static_cast<int32_t>((s * 1315423911u) ^ (d * 2654435761u))),
          src(s), dst(d), cost_r(std::move(cr)), cost_eps(ce), is_int(ii), smt_term(t) {}

    Term* get_smt_formula(Theory&) override { return smt_term; }
};

// Checked integer Floyd-Warshall matrix theory (edge src->dst of weight w means v[src] - v[dst] <= w).
class IdlFWTheory : public ITheory {
public:
    explicit IdlFWTheory(DPLLEngine& eng, uint32_t dim)
        : engine_(eng), dim_(dim), mat_(static_cast<size_t>(dim) * dim) {
        // Edge 0 is reserved sentinel for diagonal (0-length self path).
        edges_.push_back({0, 0, Literal()});
        for (uint32_t i = 0; i < dim_; ++i) {
            mat_[static_cast<size_t>(i) * dim_ + i] = {0, 0};
        }
    }

    bool overflowed() const noexcept { return overflow_; }

    Clause* set_literal(Literal lit) override {
        literal_marks_.push_back({edges_.size(), undo_.size()});
        if (overflow_) return nullptr;
        DPLLAtom* base = lit.get_atom();
        if (base->kind() != AtomKind::BoundConstraint) return nullptr;
        auto* a = static_cast<DlAtom*>(base);
        // pos lit: src - dst <= cost; neg lit: dst - src <= -cost - 1
        uint32_t u = lit.is_positive() ? a->src : a->dst;
        uint32_t v = lit.is_positive() ? a->dst : a->src;
        int64_t w = 0;
        if (!a->cost_r.is_small() || !a->cost_r.is_integral()) { overflow_ = true; return nullptr; }
        int64_t cr = a->cost_r.small_num();
        if (lit.is_positive()) {
            w = cr;
        } else {
            if (cr == std::numeric_limits<int64_t>::min()) { overflow_ = true; return nullptr; }
            w = -cr - 1;
        }
        return add_edge(u, v, w, lit);
    }

    void backtrack_literal(Literal) override {
        if (literal_marks_.empty()) return;
        auto [em, um] = literal_marks_.back();
        literal_marks_.pop_back();
        while (undo_.size() > um) {
            auto& u = undo_.back();
            mat_[u.idx] = u.old_cell;
            undo_.pop_back();
        }
        edges_.resize(em);
    }

    Clause* checkpoint() override { return nullptr; }
    Clause* final_check() override { return nullptr; }
    Literal get_propagated_literal() override { return Literal(); }
    Clause* get_unit_clause(Literal) override { return nullptr; }
    Literal get_suggestion() override { return Literal(); }
    void backtrack_all() override {
        while (!undo_.empty()) {
            mat_[undo_.back().idx] = undo_.back().old_cell;
            undo_.pop_back();
        }
        edges_.resize(1);
        literal_marks_.clear();
    }
    void push() override {}
    void pop() override {}
    std::string name() const override { return "IdlFW"; }

    // Exact potential function: pot(v) = min_u M[v, u].dist (using M[v,v]=0).
    // Satisfies pot(a) - pot(b) <= w for every active edge (a -> b, w).
    bool extract_potentials(std::vector<int64_t>& out) const {
        if (overflow_) return false;
        out.assign(dim_, 0);
        for (uint32_t v = 0; v < dim_; ++v) {
            int64_t best = 0;
            const size_t row = static_cast<size_t>(v) * dim_;
            for (uint32_t u = 0; u < dim_; ++u) {
                if (mat_[row + u].id >= 0 && mat_[row + u].dist < best) {
                    best = mat_[row + u].dist;
                }
            }
            out[v] = best;
        }
        return true;
    }

private:
    struct Cell {
        int32_t id = -1;
        int64_t dist = 0;
    };
    struct Edge {
        uint32_t src = 0;
        uint32_t dst = 0;
        Literal lit;
    };
    struct Undo {
        size_t idx = 0;
        Cell old_cell;
    };

    void collect_path(uint32_t x, uint32_t y, std::vector<Literal>& out,
                      std::vector<uint8_t>& seen_edge) const {
        int32_t eid = mat_[static_cast<size_t>(x) * dim_ + y].id;
        if (eid <= 0) return;
        const Edge& e = edges_[static_cast<size_t>(eid)];
        collect_path(x, e.src, out, seen_edge);
        if (!seen_edge[static_cast<size_t>(eid)]) {
            seen_edge[static_cast<size_t>(eid)] = 1;
            if (!e.lit.is_null()) out.push_back(e.lit.negate());
        }
        collect_path(e.dst, y, out, seen_edge);
    }

    Clause* add_edge(uint32_t u, uint32_t v, int64_t w, Literal lit) {
        if (u == v) {
            if (w < 0) return engine_.make_theory_clause({lit.negate()});
            return nullptr;
        }
        const Cell& rev = mat_[static_cast<size_t>(v) * dim_ + u];
        if (rev.id >= 0) {
            int64_t cycle = 0;
            if (__builtin_add_overflow(rev.dist, w, &cycle)) {
                overflow_ = true;
                return nullptr;
            }
            if (cycle < 0) {
                std::vector<Literal> lits{lit.negate()};
                std::vector<uint8_t> seen(edges_.size(), 0);
                collect_path(v, u, lits, seen);
                return engine_.make_theory_clause(std::move(lits));
            }
        }
        const Cell& cur_uv = mat_[static_cast<size_t>(u) * dim_ + v];
        if (cur_uv.id >= 0 && cur_uv.dist <= w) return nullptr;

        int32_t eid = static_cast<int32_t>(edges_.size());
        edges_.push_back({u, v, lit});

        // Pre-collect affected rows/cols where a strictly shorter path passes through (u -> v).
        const size_t v_row = static_cast<size_t>(v) * dim_;
        std::vector<uint32_t> x_list, y_list;
        x_list.reserve(dim_);
        y_list.reserve(dim_);
        for (uint32_t x = 0; x < dim_; ++x) {
            const Cell& c = mat_[static_cast<size_t>(x) * dim_ + u];
            if (c.id < 0) continue;
            int64_t d1 = 0;
            if (__builtin_add_overflow(c.dist, w, &d1)) { overflow_ = true; return nullptr; }
            const Cell& xv = mat_[static_cast<size_t>(x) * dim_ + v];
            if (xv.id < 0 || d1 < xv.dist) x_list.push_back(x);
        }
        for (uint32_t y = 0; y < dim_; ++y) {
            const Cell& c = mat_[v_row + y];
            if (c.id < 0) continue;
            int64_t d2 = 0;
            if (__builtin_add_overflow(w, c.dist, &d2)) { overflow_ = true; return nullptr; }
            const Cell& uy = mat_[static_cast<size_t>(u) * dim_ + y];
            if (uy.id < 0 || d2 < uy.dist) y_list.push_back(y);
        }
        // Snapshot cells strictly before mutating to preserve the exact path invariant!
        for (uint32_t x : x_list) {
            int64_t d_xu = mat_[static_cast<size_t>(x) * dim_ + u].dist;
            for (uint32_t y : y_list) {
                int64_t d_vy = mat_[v_row + y].dist;
                int64_t tmp = 0, cand = 0;
                if (__builtin_add_overflow(d_xu, w, &tmp) ||
                    __builtin_add_overflow(tmp, d_vy, &cand)) {
                    overflow_ = true;
                    return nullptr;
                }
                size_t idx = static_cast<size_t>(x) * dim_ + y;
                if (mat_[idx].id < 0 || cand < mat_[idx].dist) {
                    undo_.push_back({idx, mat_[idx]});
                    mat_[idx] = {eid, cand};
                }
            }
        }
        return nullptr;
    }

    DPLLEngine& engine_;
    uint32_t dim_;
    bool overflow_ = false;
    std::vector<Cell> mat_;
    std::vector<Edge> edges_;
    std::vector<Undo> undo_;
    std::vector<std::pair<size_t, size_t>> literal_marks_;
};

// Exact Real Difference Logic Floyd-Warshall theory using InfinitesimalNumber.
class RdlFWTheory : public ITheory {
public:
    explicit RdlFWTheory(DPLLEngine& eng, uint32_t dim)
        : engine_(eng), dim_(dim), mat_(static_cast<size_t>(dim) * dim) {
        edges_.push_back({0, 0, Literal()});
        for (uint32_t i = 0; i < dim_; ++i) {
            mat_[static_cast<size_t>(i) * dim_ + i] = {0, InfinitesimalNumber(Rational::zero(), 0)};
        }
    }

    Clause* set_literal(Literal lit) override {
        literal_marks_.push_back({edges_.size(), undo_.size()});
        DPLLAtom* base = lit.get_atom();
        if (base->kind() != AtomKind::BoundConstraint) return nullptr;
        auto* a = static_cast<DlAtom*>(base);
        uint32_t u = lit.is_positive() ? a->src : a->dst;
        uint32_t v = lit.is_positive() ? a->dst : a->src;
        InfinitesimalNumber w = lit.is_positive()
            ? InfinitesimalNumber(a->cost_r, a->cost_eps)
            : InfinitesimalNumber(a->cost_r.negate(), -(a->cost_eps) - 1);
        return add_edge(u, v, w, lit);
    }

    void backtrack_literal(Literal) override {
        if (literal_marks_.empty()) return;
        auto [em, um] = literal_marks_.back();
        literal_marks_.pop_back();
        while (undo_.size() > um) {
            mat_[undo_.back().idx] = undo_.back().old_cell;
            undo_.pop_back();
        }
        edges_.resize(em);
    }

    Clause* checkpoint() override { return nullptr; }
    Clause* final_check() override { return nullptr; }
    Literal get_propagated_literal() override { return Literal(); }
    Clause* get_unit_clause(Literal) override { return nullptr; }
    Literal get_suggestion() override { return Literal(); }
    void backtrack_all() override {
        while (!undo_.empty()) {
            mat_[undo_.back().idx] = undo_.back().old_cell;
            undo_.pop_back();
        }
        edges_.resize(1);
        literal_marks_.clear();
    }
    void push() override {}
    void pop() override {}
    std::string name() const override { return "RdlFW"; }

    // Choose a strictly positive finite delta small enough that every negative eps
    // gap stays valid: for any edge u->v with (r, e) where e < 0 and pot_r(u) - pot_r(v) == r,
    // pick delta smaller than half the minimum positive slack across all active constraints.
    void extract_potentials(std::vector<Rational>& out) const {
        std::vector<InfinitesimalNumber> pot(dim_, InfinitesimalNumber(Rational::zero(), 0));
        for (uint32_t v = 0; v < dim_; ++v) {
            InfinitesimalNumber best(Rational::zero(), 0);
            const size_t row = static_cast<size_t>(v) * dim_;
            for (uint32_t u = 0; u < dim_; ++u) {
                if (mat_[row + u].id >= 0 && mat_[row + u].dist < best) {
                    best = mat_[row + u].dist;
                }
            }
            pot[v] = best;
        }
        Rational delta = Rational::value_of(1, 2);
        for (uint32_t u = 0; u < dim_; ++u) {
            for (uint32_t v = 0; v < dim_; ++v) {
                const Cell& c = mat_[static_cast<size_t>(u) * dim_ + v];
                if (c.id < 0) continue;
                Rational diff_r = c.dist.real().sub(pot[u].real().sub(pot[v].real()));
                int64_t diff_e = static_cast<int64_t>(c.dist.eps()) - (static_cast<int64_t>(pot[u].eps()) - pot[v].eps());
                if (diff_r.signum() > 0 && diff_e < 0) {
                    Rational cand = diff_r.div(Rational::value_of(-diff_e + 1, 1));
                    if (cand < delta) delta = cand;
                }
            }
        }
        out.assign(dim_, Rational::zero());
        for (uint32_t v = 0; v < dim_; ++v) {
            out[v] = pot[v].real().add(delta.mul(Rational::value_of(pot[v].eps(), 1)));
        }
    }

private:
    struct Cell {
        int32_t id = -1;
        InfinitesimalNumber dist;
    };
    struct Edge {
        uint32_t src = 0;
        uint32_t dst = 0;
        Literal lit;
    };
    struct Undo {
        size_t idx = 0;
        Cell old_cell;
    };

    static InfinitesimalNumber add_inf(const InfinitesimalNumber& a, const InfinitesimalNumber& b) {
        int64_t e = static_cast<int64_t>(a.eps()) + static_cast<int64_t>(b.eps());
        return InfinitesimalNumber(a.real().add(b.real()), static_cast<int32_t>(std::clamp<int64_t>(e, -1000000000LL, 1000000000LL)));
    }

    void collect_path(uint32_t x, uint32_t y, std::vector<Literal>& out,
                      std::vector<uint8_t>& seen_edge) const {
        int32_t eid = mat_[static_cast<size_t>(x) * dim_ + y].id;
        if (eid <= 0) return;
        const Edge& e = edges_[static_cast<size_t>(eid)];
        collect_path(x, e.src, out, seen_edge);
        if (!seen_edge[static_cast<size_t>(eid)]) {
            seen_edge[static_cast<size_t>(eid)] = 1;
            if (!e.lit.is_null()) out.push_back(e.lit.negate());
        }
        collect_path(e.dst, y, out, seen_edge);
    }

    Clause* add_edge(uint32_t u, uint32_t v, const InfinitesimalNumber& w, Literal lit) {
        InfinitesimalNumber zero(Rational::zero(), 0);
        if (u == v) {
            if (w < zero) return engine_.make_theory_clause({lit.negate()});
            return nullptr;
        }
        const Cell& rev = mat_[static_cast<size_t>(v) * dim_ + u];
        if (rev.id >= 0 && add_inf(rev.dist, w) < zero) {
            std::vector<Literal> lits{lit.negate()};
            std::vector<uint8_t> seen(edges_.size(), 0);
            collect_path(v, u, lits, seen);
            return engine_.make_theory_clause(std::move(lits));
        }
        const Cell& cur_uv = mat_[static_cast<size_t>(u) * dim_ + v];
        if (cur_uv.id >= 0 && cur_uv.dist <= w) return nullptr;

        int32_t eid = static_cast<int32_t>(edges_.size());
        edges_.push_back({u, v, lit});

        const size_t v_row = static_cast<size_t>(v) * dim_;
        std::vector<uint32_t> x_list, y_list;
        for (uint32_t x = 0; x < dim_; ++x) {
            const Cell& c = mat_[static_cast<size_t>(x) * dim_ + u];
            if (c.id < 0) continue;
            const Cell& xv = mat_[static_cast<size_t>(x) * dim_ + v];
            if (xv.id < 0 || add_inf(c.dist, w) < xv.dist) x_list.push_back(x);
        }
        for (uint32_t y = 0; y < dim_; ++y) {
            const Cell& c = mat_[v_row + y];
            if (c.id < 0) continue;
            const Cell& uy = mat_[static_cast<size_t>(u) * dim_ + y];
            if (uy.id < 0 || add_inf(w, c.dist) < uy.dist) y_list.push_back(y);
        }
        for (uint32_t x : x_list) {
            InfinitesimalNumber d_xu = mat_[static_cast<size_t>(x) * dim_ + u].dist;
            for (uint32_t y : y_list) {
                InfinitesimalNumber cand = add_inf(add_inf(d_xu, w), mat_[v_row + y].dist);
                size_t idx = static_cast<size_t>(x) * dim_ + y;
                if (mat_[idx].id < 0 || cand < mat_[idx].dist) {
                    undo_.push_back({idx, mat_[idx]});
                    mat_[idx] = {eid, cand};
                }
            }
        }
        return nullptr;
    }

    DPLLEngine& engine_;
    uint32_t dim_;
    std::vector<Cell> mat_;
    std::vector<Edge> edges_;
    std::vector<Undo> undo_;
    std::vector<std::pair<size_t, size_t>> literal_marks_;
};

struct DlEdgeSpec {
    uint32_t src;
    uint32_t dst;
    Rational cost;
    int32_t eps;
};

bool parse_dl_atom(Term* lhs, Term* rhs, std::string_view op, bool is_int,
                   std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq>& var_ids,
                   std::vector<Term*>& id_to_var,
                   std::vector<DlEdgeSpec>& out_conj,
                   bool& out_taut, bool& out_unsat) {
    out_conj.clear();
    out_taut = false;
    out_unsat = false;
    SMTAffineTerm diff = SMTAffineTerm::from_term(lhs);
    diff.add(Rational::mone(), SMTAffineTerm::from_term(rhs));

    if (diff.num_summands() == 0) {
        int s = diff.constant().signum();
        bool sat = false;
        if (op == smtlib::LEQ) sat = (s <= 0);
        else if (op == smtlib::LT) sat = (s < 0);
        else if (op == smtlib::GEQ) sat = (s >= 0);
        else if (op == smtlib::GT) sat = (s > 0);
        else if (op == smtlib::EQUALS) sat = (s == 0);
        else return false;
        out_taut = sat;
        out_unsat = !sat;
        return true;
    }

    // Must be x - y + c (or x + c, or -y + c).
    Term* pos_v = nullptr;
    Term* neg_v = nullptr;
    if (diff.num_summands() > 2) return false;
    for (const auto& se : diff.summands()) {
        if (se.value.is_one() && !pos_v) pos_v = se.key;
        else if (se.value == Rational::mone() && !neg_v) neg_v = se.key;
        else return false;
    }
    if (is_int && !diff.constant().is_integral()) {
        return false; // let LinAr handle mixed/non-integral constants cleanly
    }

    auto get_vid = [&](Term* t) -> uint32_t {
        if (!t) return 0; // vertex 0 is constant zero!
        auto [it, ins] = var_ids.emplace(t, static_cast<uint32_t>(id_to_var.size()));
        if (ins) id_to_var.push_back(t);
        return it->second;
    };
    uint32_t u = get_vid(pos_v);
    uint32_t v = get_vid(neg_v);
    // diff = u - v + c
    Rational k = diff.constant().negate(); // u - v <= k

    auto mk_le = [&](uint32_t a, uint32_t b, const Rational& bound, bool strict) -> DlEdgeSpec {
        if (is_int) {
            return {a, b, strict ? bound.sub(Rational::one()) : bound, 0};
        }
        return {a, b, bound, strict ? -1 : 0};
    };

    if (op == smtlib::LEQ) {
        out_conj.push_back(mk_le(u, v, k, false));
    } else if (op == smtlib::LT) {
        out_conj.push_back(mk_le(u, v, k, true));
    } else if (op == smtlib::GEQ) {
        out_conj.push_back(mk_le(v, u, k.negate(), false));
    } else if (op == smtlib::GT) {
        out_conj.push_back(mk_le(v, u, k.negate(), true));
    } else if (op == smtlib::EQUALS) {
        out_conj.push_back(mk_le(u, v, k, false));
        out_conj.push_back(mk_le(v, u, k.negate(), false));
    } else {
        return false;
    }
    return true;
}

} // namespace

DiffLogicSolver::DiffLogicSolver(Theory& th, LogProxy& logger, TerminationRequest* term_req)
    : th_(th), logger_(logger), term_req_(term_req) {}

DiffLogicSolver::~DiffLogicSolver() = default;

bool DiffLogicSolver::can_handle(const Theory& th) {
    if (!th.has_logic()) return false;
    const std::string& name = th.logic().name();
    return name == "QF_IDL" || name == "QF_RDL";
}

void DiffLogicSolver::reset() {
    model_vals_.clear();
    bool_vals_.clear();
}

bool DiffLogicSolver::has_value(Term* t) const {
    return model_vals_.find(t) != model_vals_.end() || bool_vals_.find(t) != bool_vals_.end();
}

Term* DiffLogicSolver::evaluate(Term* t) {
    if (!t) return th_.false_term();
    if (t == th_.true_term() || t == th_.false_term()) return t;
    if (t->is_annotated()) return evaluate(t->as_annot()->subterm());
    if (t->is_let()) return evaluate(formula_unlet(t));
    if (t->is_constant()) return t;
    if (auto it = model_vals_.find(t); it != model_vals_.end()) {
        return th_.constant(it->second, t->sort());
    }
    if (auto bt = bool_vals_.find(t); bt != bool_vals_.end()) {
        return bt->second ? th_.true_term() : th_.false_term();
    }
    if (t->is_application()) {
        auto* app = t->as_app();
        FunctionSymbol* fn = app->function();
        if (fn->is_defined()) {
            return evaluate(expand_definitions(th_, t));
        }
        if (fn->is_uninterpreted()) {
            if (t->sort()->is_bool_sort()) return th_.false_term();
            return th_.constant(Rational::zero(), t->sort());
        }
        std::string_view nm = fn->name();
        auto ps = app->parameters();
        if (t->sort()->is_numeric_sort()) {
            SMTAffineTerm aff = SMTAffineTerm::from_term(t);
            Rational acc = aff.constant();
            for (const auto& se : aff.summands()) {
                if (se.key == t) return th_.constant(Rational::zero(), t->sort());
                Term* v = evaluate(se.key);
                if (!v || !v->is_constant()) return th_.constant(Rational::zero(), t->sort());
                acc = acc.add(se.value.mul(v->as_const()->rational()));
            }
            return th_.constant(acc, t->sort());
        }
        if (nm == smtlib::NOT && ps.size() == 1) {
            return evaluate(ps[0]) == th_.true_term() ? th_.false_term() : th_.true_term();
        }
        if (nm == smtlib::AND) {
            for (Term* p : ps) if (evaluate(p) == th_.false_term()) return th_.false_term();
            return th_.true_term();
        }
        if (nm == smtlib::OR) {
            for (Term* p : ps) if (evaluate(p) == th_.true_term()) return th_.true_term();
            return th_.false_term();
        }
        if (nm == smtlib::IMPLIES && ps.size() >= 2) {
            for (size_t i = 0; i + 1 < ps.size(); ++i) {
                if (evaluate(ps[i]) == th_.false_term()) return th_.true_term();
            }
            return evaluate(ps.back());
        }
        if (nm == smtlib::XOR) {
            bool r = false;
            for (Term* p : ps) if (evaluate(p) == th_.true_term()) r = !r;
            return r ? th_.true_term() : th_.false_term();
        }
        if (nm == smtlib::ITE && ps.size() == 3) {
            return evaluate(ps[0]) == th_.true_term() ? evaluate(ps[1]) : evaluate(ps[2]);
        }
        if (nm == smtlib::EQUALS && ps.size() >= 2) {
            Term* v0 = evaluate(ps[0]);
            for (size_t i = 1; i < ps.size(); ++i) {
                Term* vi = evaluate(ps[i]);
                if (v0->is_constant() && vi->is_constant() &&
                    v0->sort()->is_numeric_sort() && vi->sort()->is_numeric_sort()) {
                    if (v0->as_const()->rational() != vi->as_const()->rational()) return th_.false_term();
                } else if (v0 != vi) {
                    return th_.false_term();
                }
            }
            return th_.true_term();
        }
        if (nm == smtlib::DISTINCT && ps.size() >= 2) {
            std::vector<Term*> vals;
            vals.reserve(ps.size());
            for (Term* p : ps) vals.push_back(evaluate(p));
            for (size_t i = 0; i < vals.size(); ++i) {
                for (size_t j = i + 1; j < vals.size(); ++j) {
                    if (vals[i]->is_constant() && vals[j]->is_constant() &&
                        vals[i]->sort()->is_numeric_sort() && vals[j]->sort()->is_numeric_sort()) {
                        if (vals[i]->as_const()->rational() == vals[j]->as_const()->rational()) return th_.false_term();
                    } else if (vals[i] == vals[j]) {
                        return th_.false_term();
                    }
                }
            }
            return th_.true_term();
        }
        if ((nm == smtlib::LEQ || nm == smtlib::LT || nm == smtlib::GEQ || nm == smtlib::GT) && ps.size() >= 2) {
            for (size_t i = 0; i + 1 < ps.size(); ++i) {
                Term* va = evaluate(ps[i]);
                Term* vb = evaluate(ps[i + 1]);
                Rational ra = va->as_const()->rational();
                Rational rb = vb->as_const()->rational();
                bool ok = (nm == smtlib::LEQ) ? (ra <= rb)
                        : (nm == smtlib::LT)  ? (ra < rb)
                        : (nm == smtlib::GEQ) ? (ra >= rb)
                                              : (ra > rb);
                if (!ok) return th_.false_term();
            }
            return th_.true_term();
        }
    }
    return t->sort()->is_bool_sort() ? static_cast<Term*>(th_.false_term()) : static_cast<Term*>(th_.constant(Rational::zero(), t->sort()));
}

bool DiffLogicSolver::check_assertions(std::span<Term* const> assertions, std::string& out_error) {
    for (size_t i = 0; i < assertions.size(); ++i) {
        if (evaluate(assertions[i]) != th_.true_term()) {
            out_error = "DiffLogic model check failed on assertion " + std::to_string(i);
            return false;
        }
    }
    return true;
}

DlResult DiffLogicSolver::solve(std::span<Term* const> assertions, bool is_int) {
    model_vals_.clear();
    bool_vals_.clear();
    is_int_ = is_int;
    if (assertions.empty()) return DlResult::SAT;

    // 1. Pre-scan & validate every assertion fits pure difference logic (no quant/match/UF/ITE-term).
    std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq> var_ids;
    std::vector<Term*> id_to_var{nullptr}; // vertex 0 = constant 0

    struct AtomKey {
        uint32_t src, dst;
        Rational cost;
        int32_t eps;
        bool operator==(const AtomKey& o) const noexcept {
            return src == o.src && dst == o.dst && eps == o.eps && cost == o.cost;
        }
    };
    struct AtomKeyHash {
        size_t operator()(const AtomKey& k) const noexcept {
            return (static_cast<size_t>(k.src) * 0x9e3779b1ULL) ^
                   (static_cast<size_t>(k.dst) * 0x85ebca6bULL) ^
                   k.cost.hash_code() ^ static_cast<size_t>(k.eps * 17);
        }
    };

    // Expand definitions & unlet first
    std::vector<Term*> work;
    work.reserve(assertions.size());
    for (Term* raw : assertions) {
        Term* t = expand_definitions(th_, formula_unlet(strip_annotations(raw)));
        if (!t) return DlResult::UNSUPPORTED;
        work.push_back(t);
    }

    // Collect numeric variables & ensure pure DL structure
    bool ok = true;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
    auto check_term = [&](auto&& self, Term* t) -> void {
        if (!ok || !t || !vis.insert(t).second) return;
        if (t->is_quantified() || t->is_match() || t->is_let()) { ok = false; return; }
        if (t->is_constant() || t->is_variable()) return;
        if (t->is_annotated()) { self(self, t->as_annot()->subterm()); return; }
        if (t->is_application()) {
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            std::string_view nm = fn->name();
            if (t->sort()->is_bool_sort()) {
                if (nm == smtlib::TRUE_SYM || nm == smtlib::FALSE_SYM ||
                    nm == smtlib::NOT || nm == smtlib::AND || nm == smtlib::OR ||
                    nm == smtlib::IMPLIES || nm == smtlib::XOR || nm == smtlib::ITE ||
                    (fn->is_uninterpreted() && app->num_params() == 0)) {
                    for (Term* p : app->parameters()) self(self, p);
                    return;
                }
                if ((nm == smtlib::LEQ || nm == smtlib::LT || nm == smtlib::GEQ ||
                     nm == smtlib::GT || nm == smtlib::EQUALS || nm == smtlib::DISTINCT) &&
                    app->num_params() >= 2) {
                    if (app->param(0)->sort()->is_bool_sort()) {
                        for (Term* p : app->parameters()) self(self, p);
                        return;
                    }
                    if (!app->param(0)->sort()->is_numeric_sort()) { ok = false; return; }
                    for (size_t i = 0; i + 1 < app->num_params(); ++i) {
                        std::vector<DlEdgeSpec> sp;
                        bool ta = false, un = false;
                        std::string_view cmp = (nm == smtlib::DISTINCT) ? smtlib::EQUALS : nm;
                        if (!parse_dl_atom(app->param(i), app->param(i + 1), cmp, is_int, var_ids, id_to_var, sp, ta, un)) {
                            ok = false;
                            return;
                        }
                    }
                    if (nm == smtlib::DISTINCT) {
                        for (size_t i = 0; i < app->num_params(); ++i) {
                            for (size_t j = i + 1; j < app->num_params(); ++j) {
                                std::vector<DlEdgeSpec> sp;
                                bool ta = false, un = false;
                                if (!parse_dl_atom(app->param(i), app->param(j), smtlib::EQUALS, is_int, var_ids, id_to_var, sp, ta, un)) {
                                    ok = false;
                                    return;
                                }
                            }
                        }
                    }
                    return;
                }
                ok = false;
                return;
            }
            // Non-bool terms must be numeric constants or 0-arg uninterpreted numeric vars
            if (!t->sort()->is_numeric_sort()) { ok = false; return; }
            if (fn->is_uninterpreted() && app->num_params() == 0) return;
            if (nm == smtlib::PLUS || nm == smtlib::MINUS || nm == smtlib::MUL) {
                return; // validated via parse_dl_atom on enclosing predicate
            }
            ok = false;
        }
    };
    for (Term* t : work) check_term(check_term, t);
    if (!ok || id_to_var.size() > kMaxDim) return DlResult::UNSUPPORTED;

    // 2. Build fresh DPLLEngine + Floyd-Warshall theory.
    DPLLEngine eng(th_, logger_, term_req_);
    const uint32_t dim = static_cast<uint32_t>(id_to_var.size());
    std::unique_ptr<IdlFWTheory> idl_th;
    std::unique_ptr<RdlFWTheory> rdl_th;
    if (is_int) {
        idl_th = std::make_unique<IdlFWTheory>(eng, dim);
        eng.add_theory(idl_th.get());
    } else {
        rdl_th = std::make_unique<RdlFWTheory>(eng, dim);
        eng.add_theory(rdl_th.get());
    }

    BooleanVarAtom* true_atom = eng.create_bool_var(th_.true_term());
    Literal true_lit = true_atom->get_pos_lit();
    Literal false_lit = true_atom->get_neg_lit();
    eng.add_formula_clause({true_lit});

    std::vector<std::unique_ptr<DlAtom>> owned_atoms;
    std::unordered_map<AtomKey, Literal, AtomKeyHash> atom_cache;
    std::unordered_map<Term*, Literal, TermPtrHash, TermPtrEq> lit_cache;

    auto mk_edge_lit = [&](const DlEdgeSpec& sp) -> Literal {
        AtomKey key{sp.src, sp.dst, sp.cost, sp.eps};
        if (auto it = atom_cache.find(key); it != atom_cache.end()) return it->second;
        auto atom = std::make_unique<DlAtom>(sp.src, sp.dst, sp.cost, sp.eps, is_int, 0, nullptr);
        DlAtom* raw = atom.get();
        owned_atoms.push_back(std::move(atom));
        eng.add_atom(raw);
        Literal l = raw->get_pos_lit();
        atom_cache[key] = l;
        return l;
    };

    auto encode = [&](auto&& self, Term* t) -> Literal {
        if (!t) return Literal();
        if (t == th_.true_term()) return true_lit;
        if (t == th_.false_term()) return false_lit;
        if (t->is_annotated()) return self(self, t->as_annot()->subterm());
        if (auto it = lit_cache.find(t); it != lit_cache.end()) return it->second;
        if (t->is_application()) {
            auto* app = t->as_app();
            std::string_view nm = app->function()->name();
            auto ps = app->parameters();
            if (nm == smtlib::NOT && ps.size() == 1) {
                Literal sub = self(self, ps[0]);
                return sub.is_null() ? Literal() : sub.negate();
            }
            if (app->function()->is_uninterpreted() && ps.empty()) {
                Literal l = eng.create_bool_var(t)->get_pos_lit();
                lit_cache[t] = l;
                return l;
            }
            if (nm == smtlib::AND) {
                if (ps.empty()) return true_lit;
                std::vector<Literal> cls;
                cls.reserve(ps.size());
                for (Term* c : ps) {
                    Literal cl = self(self, c);
                    if (cl.is_null()) return Literal();
                    cls.push_back(cl);
                }
                Literal p = eng.create_bool_var(t)->get_pos_lit();
                lit_cache[t] = p;
                std::vector<Literal> big{p};
                for (Literal cl : cls) {
                    eng.add_formula_clause({p.negate(), cl});
                    big.push_back(cl.negate());
                }
                eng.add_formula_clause(std::move(big));
                return p;
            }
            if (nm == smtlib::OR) {
                if (ps.empty()) return false_lit;
                std::vector<Literal> cls;
                cls.reserve(ps.size());
                for (Term* c : ps) {
                    Literal cl = self(self, c);
                    if (cl.is_null()) return Literal();
                    cls.push_back(cl);
                }
                Literal p = eng.create_bool_var(t)->get_pos_lit();
                lit_cache[t] = p;
                std::vector<Literal> big{p.negate()};
                for (Literal cl : cls) {
                    eng.add_formula_clause({p, cl.negate()});
                    big.push_back(cl);
                }
                eng.add_formula_clause(std::move(big));
                return p;
            }
            if (nm == smtlib::IMPLIES && ps.size() >= 2) {
                std::vector<Literal> lits;
                lits.reserve(ps.size());
                for (size_t i = 0; i + 1 < ps.size(); ++i) {
                    Literal al = self(self, ps[i]);
                    if (al.is_null()) return Literal();
                    lits.push_back(al.negate());
                }
                Literal cl = self(self, ps.back());
                if (cl.is_null()) return Literal();
                lits.push_back(cl);
                Literal p = eng.create_bool_var(t)->get_pos_lit();
                lit_cache[t] = p;
                std::vector<Literal> big{p.negate()};
                for (Literal l : lits) {
                    eng.add_formula_clause({p, l.negate()});
                    big.push_back(l);
                }
                eng.add_formula_clause(std::move(big));
                return p;
            }
            if (nm == smtlib::ITE && ps.size() == 3) {
                Literal c = self(self, ps[0]);
                Literal tl = self(self, ps[1]);
                Literal el = self(self, ps[2]);
                if (c.is_null() || tl.is_null() || el.is_null()) return Literal();
                Literal p = eng.create_bool_var(t)->get_pos_lit();
                lit_cache[t] = p;
                eng.add_formula_clause({p.negate(), c.negate(), tl});
                eng.add_formula_clause({p.negate(), c, el});
                eng.add_formula_clause({p, c.negate(), tl.negate()});
                eng.add_formula_clause({p, c, el.negate()});
                return p;
            }
            if (nm == smtlib::XOR && ps.size() >= 2) {
                std::vector<Literal> lits;
                lits.reserve(ps.size());
                for (Term* c : ps) {
                    Literal l = self(self, c);
                    if (l.is_null()) return Literal();
                    lits.push_back(l);
                }
                Literal acc = lits[0];
                for (size_t i = 1; i < lits.size(); ++i) {
                    Literal b = lits[i];
                    Literal p = eng.create_bool_var(nullptr)->get_pos_lit();
                    eng.add_formula_clause({p.negate(), acc.negate(), b.negate()});
                    eng.add_formula_clause({p.negate(), acc, b});
                    eng.add_formula_clause({p, acc.negate(), b});
                    eng.add_formula_clause({p, acc, b.negate()});
                    acc = p;
                }
                lit_cache[t] = acc;
                return acc;
            }
            if (nm == smtlib::EQUALS && ps.size() >= 2 && ps[0]->sort()->is_bool_sort()) {
                std::vector<Literal> lits;
                lits.reserve(ps.size());
                for (Term* c : ps) {
                    Literal l = self(self, c);
                    if (l.is_null()) return Literal();
                    lits.push_back(l);
                }
                Literal p = eng.create_bool_var(t)->get_pos_lit();
                lit_cache[t] = p;
                std::vector<Literal> big{p};
                for (size_t i = 0; i + 1 < lits.size(); ++i) {
                    Literal a = lits[i];
                    Literal b = lits[i + 1];
                    Literal e = (lits.size() == 2) ? p : eng.create_bool_var(nullptr)->get_pos_lit();
                    eng.add_formula_clause({e.negate(), a.negate(), b});
                    eng.add_formula_clause({e.negate(), a, b.negate()});
                    eng.add_formula_clause({e, a.negate(), b.negate()});
                    eng.add_formula_clause({e, a, b});
                    if (lits.size() > 2) {
                        eng.add_formula_clause({p.negate(), e});
                        big.push_back(e.negate());
                    }
                }
                if (lits.size() > 2) eng.add_formula_clause(std::move(big));
                return p;
            }
            if (nm == smtlib::DISTINCT && ps.size() >= 2 && ps[0]->sort()->is_bool_sort()) {
                if (ps.size() >= 3) {
                    // Pigeonhole over Bool {false, true}
                    return false_lit;
                }
                Literal a = self(self, ps[0]);
                Literal b = self(self, ps[1]);
                if (a.is_null() || b.is_null()) return Literal();
                Literal p = eng.create_bool_var(t)->get_pos_lit();
                lit_cache[t] = p;
                eng.add_formula_clause({p.negate(), a.negate(), b.negate()});
                eng.add_formula_clause({p.negate(), a, b});
                eng.add_formula_clause({p, a.negate(), b});
                eng.add_formula_clause({p, a, b.negate()});
                return p;
            }
            if ((nm == smtlib::LEQ || nm == smtlib::LT || nm == smtlib::GEQ ||
                 nm == smtlib::GT || nm == smtlib::EQUALS) && ps.size() >= 2 &&
                ps[0]->sort()->is_numeric_sort()) {
                std::vector<Literal> conj;
                for (size_t i = 0; i + 1 < ps.size(); ++i) {
                    std::vector<DlEdgeSpec> sp;
                    bool ta = false, un = false;
                    if (!parse_dl_atom(ps[i], ps[i + 1], nm, is_int, var_ids, id_to_var, sp, ta, un)) {
                        return Literal();
                    }
                    if (un) return false_lit;
                    if (ta) continue;
                    for (const auto& es : sp) conj.push_back(mk_edge_lit(es));
                }
                if (conj.empty()) return true_lit;
                if (conj.size() == 1) {
                    lit_cache[t] = conj[0];
                    return conj[0];
                }
                Literal p = eng.create_bool_var(t)->get_pos_lit();
                lit_cache[t] = p;
                std::vector<Literal> big{p};
                for (Literal l : conj) {
                    eng.add_formula_clause({p.negate(), l});
                    big.push_back(l.negate());
                }
                eng.add_formula_clause(std::move(big));
                return p;
            }
            if (nm == smtlib::DISTINCT && ps.size() >= 2 && ps[0]->sort()->is_numeric_sort()) {
                std::vector<std::vector<DlEdgeSpec>> pairs;
                bool always_false = false;
                for (size_t i = 0; i < ps.size(); ++i) {
                    for (size_t j = i + 1; j < ps.size(); ++j) {
                        std::vector<DlEdgeSpec> sp;
                        bool ta = false, un = false;
                        if (!parse_dl_atom(ps[i], ps[j], smtlib::EQUALS, is_int, var_ids, id_to_var, sp, ta, un)) {
                            return Literal();
                        }
                        if (ta) {
                            always_false = true;
                            break;
                        }
                        if (un) continue;
                        if (sp.size() != 2) return Literal();
                        pairs.push_back(std::move(sp));
                    }
                    if (always_false) break;
                }
                if (always_false) return false_lit;
                if (pairs.empty()) return true_lit;
                Literal p = eng.create_bool_var(t)->get_pos_lit();
                lit_cache[t] = p;
                std::vector<Literal> big{p};
                for (const auto& sp : pairs) {
                    Literal l0 = mk_edge_lit(sp[0]);
                    Literal l1 = mk_edge_lit(sp[1]);
                    Literal d = eng.create_bool_var(nullptr)->get_pos_lit();
                    eng.add_formula_clause({d.negate(), l0.negate(), l1.negate()});
                    eng.add_formula_clause({d, l0});
                    eng.add_formula_clause({d, l1});
                    eng.add_formula_clause({p.negate(), d});
                    big.push_back(d.negate());
                }
                eng.add_formula_clause(std::move(big));
                return p;
            }
        }
        return Literal();
    };

    // Assert top-level formulas
    auto assert_top = [&](auto&& self, Term* t) -> bool {
        if (t == th_.true_term()) return true;
        if (t == th_.false_term()) { eng.add_formula_clause({}); return true; }
        if (t->is_application()) {
            auto* app = t->as_app();
            std::string_view nm = app->function()->name();
            if (nm == smtlib::AND) {
                for (Term* c : app->parameters()) if (!self(self, c)) return false;
                return true;
            }
            if (nm == smtlib::OR) {
                std::vector<Literal> cl;
                for (Term* c : app->parameters()) {
                    Literal l = encode(encode, c);
                    if (l.is_null()) return false;
                    cl.push_back(l);
                }
                eng.add_formula_clause(std::move(cl));
                return true;
            }
        }
        Literal l = encode(encode, t);
        if (l.is_null()) return false;
        eng.add_formula_clause({l});
        return true;
    };

    for (Term* t : work) {
        if (!assert_top(assert_top, t)) return DlResult::UNSUPPORTED;
    }

    bool sat = eng.solve();
    if (idl_th && idl_th->overflowed()) {
        return DlResult::UNSUPPORTED;
    }
    if (!sat) {
        return DlResult::UNSAT;
    }
    if (eng.get_completeness() != DPLLEngine::COMPLETE) {
        return DlResult::UNKNOWN;
    }

    if (is_int) {
        std::vector<int64_t> pot;
        if (!idl_th->extract_potentials(pot)) return DlResult::UNSUPPORTED;
        const int64_t shift = pot[0];
        for (uint32_t v = 1; v < dim; ++v) {
            int64_t shifted = 0;
            if (__builtin_sub_overflow(pot[v], shift, &shifted)) {
                return DlResult::UNSUPPORTED;
            }
            model_vals_[id_to_var[v]] = Rational::value_of(shifted, 1);
        }
    } else {
        std::vector<Rational> pot;
        rdl_th->extract_potentials(pot);
        const Rational shift = pot[0];
        for (uint32_t v = 1; v < dim; ++v) {
            model_vals_[id_to_var[v]] = pot[v].sub(shift);
        }
    }
    for (const auto& [term, lit] : lit_cache) {
        if (term && term->is_application() && term->as_app()->num_params() == 0 &&
            term->as_app()->function()->is_uninterpreted() && term->sort()->is_bool_sort()) {
            bool_vals_[term] = eng.is_true(lit);
        }
    }
    return DlResult::SAT;
}

} // namespace helix::dl
