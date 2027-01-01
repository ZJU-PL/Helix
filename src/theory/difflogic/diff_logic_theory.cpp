#include "theory/difflogic/diff_logic_theory.hpp"
#include "convert/smt_affine_term.hpp"
#include "dpll/dpll_atom.hpp"
#include "dpll/dpll_engine.hpp"
#include "dpll/i_theory.hpp"
#include "logic/pb_utils.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <functional>
#include <limits>
#include <unordered_set>

namespace helix::dl {

namespace {

struct RdlConst {
    Rational r;
    int64_t eps = 0;

    RdlConst() : r(Rational::zero()), eps(0) {}
    RdlConst(Rational rr, int64_t ee) : r(std::move(rr)), eps(ee) {}

    bool operator<(const RdlConst& o) const {
        int c = r.compare_to(o.r);
        return (c != 0) ? (c < 0) : (eps < o.eps);
    }
    bool operator<=(const RdlConst& o) const {
        int c = r.compare_to(o.r);
        return (c != 0) ? (c < 0) : (eps <= o.eps);
    }
    bool is_neg() const {
        int s = r.signum();
        return (s != 0) ? (s < 0) : (eps < 0);
    }
};

struct DlAtom : public DPLLAtom {
    uint32_t src = 0; // encodes (src - dst <= cost)
    uint32_t dst = 0;
    Rational cost_r;
    int64_t cost_eps = 0;
    int64_t idl_pos = 0;
    int64_t idl_neg = 0;
    bool idl_valid = false;
    bool idl_neg_valid = false;
    int32_t fw_idx = -1;
    bool is_int = true;
    Term* smt_term = nullptr;

    DlAtom(uint32_t s, uint32_t d, Rational cr, int64_t ce, bool ii, uint32_t lvl, Term* t)
        : DPLLAtom(AtomKind::BoundConstraint, lvl, static_cast<int32_t>((s * 1315423911u) ^ (d * 2654435761u))),
          src(s), dst(d), cost_r(std::move(cr)), cost_eps(ce), is_int(ii), smt_term(t) {
        if (is_int && cost_r.is_small() && cost_r.is_integral()) {
            idl_pos = cost_r.small_num();
            idl_valid = true;
            if (idl_pos != std::numeric_limits<int64_t>::min()) {
                idl_neg = -idl_pos - 1;
                idl_neg_valid = true;
            }
        }
    }

    Term* get_smt_formula(Theory&) override { return smt_term; }
};

// Checked 64-bit integer incremental Floyd-Warshall theory with:
//   - Scoped axiom edges (never undone by search backtracking)
//   - Undo-suppression per decision level (search) / assertion scope (axioms)
//   - Doubly-linked free-atom list + eager theory propagation + lazy path explanations
//   - Dynamic matrix resizing up to DiffLogicSolver::kMaxIdlDim
//   - Reusable hot-path scratch buffers (zero heap allocations per edge/conflict)
class IdlFWTheory : public ITheory {
public:
    explicit IdlFWTheory(DPLLEngine& eng, uint32_t init_dim)
        : engine_(eng) {
        // Edge 0 is reserved sentinel for diagonal (0-length self path).
        edges_.push_back({0, 0, Literal(), -1, 0, true});
        ensure_dim(std::max<uint32_t>(1, init_dim));
    }

    bool overflowed() const noexcept { return overflow_; }
    void set_overflow() noexcept { trigger_overflow(); }
    bool unsat_before_search() const noexcept { return unsat_before_search_; }
    uint32_t dim() const noexcept { return dim_; }

    void ensure_dim(uint32_t new_dim) {
        if (new_dim <= dim_) return;
        const uint32_t old_dim = dim_;
        if (new_dim > cap_) {
            uint32_t new_cap = (cap_ == 0) ? std::max<uint32_t>(16, new_dim) : cap_;
            while (new_cap < new_dim) {
                new_cap = std::min<uint32_t>(DiffLogicSolver::kMaxIdlDim, new_cap * 2);
            }
            if (new_cap < new_dim) { trigger_overflow(); return; }
            std::vector<Cell> nm(static_cast<size_t>(new_cap) * new_cap);
            for (uint32_t x = 0; x < old_dim; ++x) {
                const Cell* src_row = mat_.data() + static_cast<size_t>(x) * cap_;
                Cell* dst_row = nm.data() + static_cast<size_t>(x) * new_cap;
                std::copy(src_row, src_row + old_dim, dst_row);
            }
            mat_ = std::move(nm);
            cap_ = new_cap;
        }
        for (uint32_t i = old_dim; i < new_dim; ++i) {
            mat_[cell_idx(i, i)] = {0, 0};
        }
        dim_ = new_dim;
        if (y_buf_.capacity() < dim_) y_buf_.reserve(dim_);
    }

    void shrink_dim(uint32_t new_dim) noexcept {
        if (new_dim < dim_) dim_ = std::max<uint32_t>(1, new_dim);
    }

    void register_atom(DlAtom* a) {
        const int32_t idx = static_cast<int32_t>(atoms_.size());
        a->fw_idx = idx;
        atoms_.push_back(a);
        assigned_.push_back(0);
        queued_stamp_.push_back(0);
        free_prev_.push_back(-1);
        free_next_.push_back(free_head_);
        if (free_head_ >= 0) free_prev_[static_cast<size_t>(free_head_)] = idx;
        free_head_ = idx;
    }

    // Returns false if the axiom edge creates a negative cycle (sets unsat_before_search_)
    // or overflows (sets overflow_).
    bool add_axiom_edge(uint32_t u, uint32_t v, int64_t w) {
        if (overflow_ || unsat_before_search_) return false;
        if (u == v) {
            if (w < 0) { unsat_before_search_ = true; return false; }
            return true;
        }
        const Cell& rev = mat_[cell_idx(v, u)];
        if (rev.id >= 0) {
            int64_t cycle = 0;
            if (__builtin_add_overflow(rev.dist, w, &cycle)) { trigger_overflow(); return false; }
            if (cycle < 0) { unsat_before_search_ = true; return false; }
        }
        const Cell& cur_uv = mat_[cell_idx(u, v)];
        if (cur_uv.id >= 0 && cur_uv.dist <= w) return true;
        if (!relax_edge(u, v, w, Literal(), 0, cur_sl_, true)) {
            return false;
        }
        return true;
    }

    Clause* set_literal(Literal lit) override {
        DPLLAtom* base = lit.get_atom();
        if (base->kind() != AtomKind::BoundConstraint) {
            literal_marks_.push_back({edges_.size(), undo_.size(), -1});
            return nullptr;
        }
        auto* a = static_cast<DlAtom*>(base);
        const int32_t ai = a->fw_idx;
        const bool was_free = (ai >= 0 && !assigned_[static_cast<size_t>(ai)]);
        if (was_free) remove_free(ai);
        literal_marks_.push_back({edges_.size(), undo_.size(), was_free ? ai : -1});
        if (overflow_ || unsat_before_search_) return nullptr;

        if (!a->idl_valid) { trigger_overflow(); return nullptr; }
        uint32_t u = lit.is_positive() ? a->src : a->dst;
        uint32_t v = lit.is_positive() ? a->dst : a->src;
        int64_t w = 0;
        if (lit.is_positive()) {
            w = a->idl_pos;
        } else {
            if (!a->idl_neg_valid) { trigger_overflow(); return nullptr; }
            w = a->idl_neg;
        }
        if (u == v) {
            if (w < 0) return engine_.make_theory_clause({lit.negate()});
            return nullptr;
        }
        const Cell& rev = mat_[cell_idx(v, u)];
        if (rev.id >= 0) {
            int64_t cycle = 0;
            if (__builtin_add_overflow(rev.dist, w, &cycle)) { trigger_overflow(); return nullptr; }
            if (cycle < 0) {
                expl_buf_.clear();
                expl_buf_.push_back(lit.negate());
                collect_path(v, u, expl_buf_);
                return engine_.make_theory_clause(expl_buf_);
            }
        }
        const Cell& cur_uv = mat_[cell_idx(u, v)];
        if (cur_uv.id >= 0 && cur_uv.dist <= w) return nullptr;

        const int32_t cur_dl = std::max(0, engine_.get_decide_level());
        if (!relax_edge(u, v, w, lit, cur_dl, cur_sl_, false)) {
            return nullptr;
        }
        scan_propagations();
        return nullptr;
    }

    void backtrack_literal(Literal) override {
        prop_queue_.clear();
        prop_head_ = 0;
        last_prop_lit_ = Literal();
        if (literal_marks_.empty()) return;
        auto [em, um, ai] = literal_marks_.back();
        literal_marks_.pop_back();
        while (undo_.size() > um) {
            const Undo& u = undo_.back();
            mat_[cell_idx(u.x, u.y)] = u.old_cell;
            undo_.pop_back();
        }
        if (edges_.size() > em) edges_.resize(em);
        if (ai >= 0) add_free(ai);
    }

    void backtrack_all() override {
        prop_queue_.clear();
        prop_head_ = 0;
        last_prop_lit_ = Literal();
        while (!undo_.empty()) {
            const Undo& u = undo_.back();
            mat_[cell_idx(u.x, u.y)] = u.old_cell;
            undo_.pop_back();
        }
        for (const auto& lm : literal_marks_) {
            if (lm.freed_atom >= 0) add_free(lm.freed_atom);
        }
        literal_marks_.clear();
        if (edges_.size() > axiom_edge_top_) edges_.resize(axiom_edge_top_);
    }

    void push() override {
        scope_marks_.push_back({axiom_edge_top_, axiom_undo_.size(), atoms_.size(), unsat_before_search_});
        ++cur_sl_;
    }

    void pop() override {
        prop_queue_.clear();
        prop_head_ = 0;
        last_prop_lit_ = Literal();
        if (scope_marks_.empty()) return;
        ScopeMark mk = scope_marks_.back();
        scope_marks_.pop_back();
        --cur_sl_;
        while (axiom_undo_.size() > mk.axiom_undo_mark) {
            const Undo& u = axiom_undo_.back();
            mat_[cell_idx(u.x, u.y)] = u.old_cell;
            axiom_undo_.pop_back();
        }
        axiom_edge_top_ = mk.axiom_edge_mark;
        if (edges_.size() > axiom_edge_top_) edges_.resize(axiom_edge_top_);
        unsat_before_search_ = mk.unsat_mark;
        if (atoms_.size() > mk.atom_mark) {
            atoms_.resize(mk.atom_mark);
            assigned_.resize(mk.atom_mark);
            queued_stamp_.resize(mk.atom_mark);
            rebuild_free_list();
        }
    }

    Literal get_propagated_literal() override {
        if (overflow_) return Literal();
        while (prop_head_ < prop_queue_.size()) {
            PropItem item = prop_queue_[prop_head_++];
            if (item.atom_idx < 0 || static_cast<size_t>(item.atom_idx) >= atoms_.size()) continue;
            DlAtom* a = atoms_[static_cast<size_t>(item.atom_idx)];
            Literal lit = item.positive ? a->get_pos_lit() : a->get_neg_lit();
            if (engine_.is_true(lit)) continue;
            last_prop_lit_ = lit;
            last_prop_src_ = item.positive ? a->src : a->dst;
            last_prop_dst_ = item.positive ? a->dst : a->src;
            last_prop_bound_ = item.positive ? a->idl_pos : a->idl_neg;
            return lit;
        }
        prop_queue_.clear();
        prop_head_ = 0;
        last_prop_lit_ = Literal();
        return Literal();
    }

    Clause* get_unit_clause(Literal lit) override {
        if (overflow_ || lit != last_prop_lit_) return nullptr;
        const Cell& c = mat_[cell_idx(last_prop_src_, last_prop_dst_)];
        if (c.id < 0 || c.dist > last_prop_bound_) return nullptr;
        expl_buf_.clear();
        expl_buf_.push_back(lit);
        collect_path(last_prop_src_, last_prop_dst_, expl_buf_);
        return engine_.make_theory_clause(expl_buf_);
    }

    Clause* start_check() override {
        scan_propagations();
        return nullptr;
    }
    Clause* checkpoint() override { return nullptr; }
    Clause* final_check() override { return nullptr; }
    Literal get_suggestion() override { return Literal(); }
    Literal select_polarity(Literal lit) override {
        if (overflow_ || unsat_before_search_) return lit;
        DPLLAtom* base = lit.get_atom();
        if (base->kind() != AtomKind::BoundConstraint) return lit;
        auto* a = static_cast<DlAtom*>(base);
        if (!a->idl_valid) return lit;
        const Cell& cx = mat_[cell_idx(0, a->src)];
        const Cell& cy = mat_[cell_idx(0, a->dst)];
        if (cx.id >= 0 && cy.id >= 0) {
            int64_t diff = 0;
            if (!__builtin_sub_overflow(cy.dist, cx.dist, &diff)) {
                return (diff <= a->idl_pos) ? a->get_pos_lit() : a->get_neg_lit();
            }
        }
        return lit;
    }
    std::string name() const override { return "IdlFW"; }

    // Exact potential function: pot(v) = min_u M[v, u].dist (using M[v,v]=0).
    bool extract_potentials(std::vector<int64_t>& out) const {
        if (overflow_) return false;
        out.assign(dim_, 0);
        for (uint32_t v = 0; v < dim_; ++v) {
            int64_t best = 0;
            const Cell* row = mat_.data() + static_cast<size_t>(v) * cap_;
            for (uint32_t u = 0; u < dim_; ++u) {
                if (row[u].id >= 0 && row[u].dist < best) best = row[u].dist;
            }
            out[v] = best;
        }
        return true;
    }

    void trigger_scan_propagations() { scan_propagations(); }

    // Check if vertex u is pinned to exact constant `val` (M[u,0] == val && M[0,u] == -val)
    // and collect the positive trail literals along u -> 0 and 0 -> u justifying it.
    bool explain_eq_const(uint32_t u, int64_t val, std::vector<Literal>& out_reasons) {
        if (overflow_ || unsat_before_search_ || u == 0 || u >= dim_) return false;
        if (val == std::numeric_limits<int64_t>::min()) return false;
        const Cell& ub = mat_[cell_idx(u, 0)];
        const Cell& lb = mat_[cell_idx(0, u)];
        if (ub.id < 0 || lb.id < 0) return false;
        if (ub.dist != val || lb.dist != -val) return false;
        uint32_t stamp = next_seen_stamp();
        collect_path_rec(u, 0, out_reasons, stamp, /*negate_lits=*/false);
        collect_path_rec(0, u, out_reasons, stamp, /*negate_lits=*/false);
        return true;
    }

    // In a consistent SAT FW closure, the exact Fourier-Motzkin projection onto x_u is
    // [-M[0,u], M[u,0]], so x_u has a valid model value != val iff that interval != {val}.
    bool can_differ_from_const(uint32_t u, int64_t val) const noexcept {
        if (overflow_ || unsat_before_search_ || u == 0 || u >= dim_) return false;
        if (val == std::numeric_limits<int64_t>::min()) return false;
        const Cell& ub = mat_[cell_idx(u, 0)];
        const Cell& lb = mat_[cell_idx(0, u)];
        return !(ub.id >= 0 && lb.id >= 0 && ub.dist == val && lb.dist == -val);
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
        int32_t dl = 0;
        uint32_t sl = 0;
        bool is_axiom = false;
    };
    struct Undo {
        uint16_t x = 0;
        uint16_t y = 0;
        Cell old_cell;
    };
    struct LitMark {
        size_t edge_mark = 0;
        size_t undo_mark = 0;
        int32_t freed_atom = -1;
    };
    struct ScopeMark {
        size_t axiom_edge_mark = 1;
        size_t axiom_undo_mark = 0;
        size_t atom_mark = 0;
        bool unsat_mark = false;
    };
    struct PropItem {
        int32_t atom_idx = -1;
        bool positive = true;
    };

    size_t cell_idx(uint32_t x, uint32_t y) const noexcept {
        return static_cast<size_t>(x) * cap_ + y;
    }

    void trigger_overflow() noexcept {
        overflow_ = true;
        engine_.stop();
    }

    void remove_free(int32_t idx) noexcept {
        assigned_[static_cast<size_t>(idx)] = 1;
        int32_t p = free_prev_[static_cast<size_t>(idx)];
        int32_t n = free_next_[static_cast<size_t>(idx)];
        if (p >= 0) free_next_[static_cast<size_t>(p)] = n;
        else free_head_ = n;
        if (n >= 0) free_prev_[static_cast<size_t>(n)] = p;
        free_prev_[static_cast<size_t>(idx)] = -1;
        free_next_[static_cast<size_t>(idx)] = -1;
    }

    void add_free(int32_t idx) noexcept {
        if (!assigned_[static_cast<size_t>(idx)]) return;
        assigned_[static_cast<size_t>(idx)] = 0;
        free_prev_[static_cast<size_t>(idx)] = -1;
        free_next_[static_cast<size_t>(idx)] = free_head_;
        if (free_head_ >= 0) free_prev_[static_cast<size_t>(free_head_)] = idx;
        free_head_ = idx;
    }

    void rebuild_free_list() {
        free_head_ = -1;
        free_prev_.assign(atoms_.size(), -1);
        free_next_.assign(atoms_.size(), -1);
        for (int32_t i = static_cast<int32_t>(atoms_.size()) - 1; i >= 0; --i) {
            if (!assigned_[static_cast<size_t>(i)]) {
                free_next_[static_cast<size_t>(i)] = free_head_;
                if (free_head_ >= 0) free_prev_[static_cast<size_t>(free_head_)] = i;
                free_head_ = i;
            }
        }
    }

    uint32_t next_seen_stamp() {
        if (++seen_stamp_ == 0) {
            std::fill(seen_edge_.begin(), seen_edge_.end(), 0);
            seen_stamp_ = 1;
        }
        if (seen_edge_.size() < edges_.size()) seen_edge_.resize(edges_.size(), 0);
        return seen_stamp_;
    }

    void collect_path_rec(uint32_t x, uint32_t y, std::vector<Literal>& out, uint32_t stamp,
                          bool negate_lits = true) const {
        int32_t eid = mat_[cell_idx(x, y)].id;
        if (eid <= 0) return;
        const Edge& e = edges_[static_cast<size_t>(eid)];
        collect_path_rec(x, e.src, out, stamp, negate_lits);
        if (seen_edge_[static_cast<size_t>(eid)] != stamp) {
            seen_edge_[static_cast<size_t>(eid)] = stamp;
            if (!e.lit.is_null()) out.push_back(negate_lits ? e.lit.negate() : e.lit);
        }
        collect_path_rec(e.dst, y, out, stamp, negate_lits);
    }

    void collect_path(uint32_t x, uint32_t y, std::vector<Literal>& out) {
        uint32_t stamp = next_seen_stamp();
        collect_path_rec(x, y, out, stamp);
    }

    bool relax_edge(uint32_t u, uint32_t v, int64_t w, Literal lit, int32_t dl, uint32_t sl, bool is_axiom) {
        const int32_t eid = static_cast<int32_t>(edges_.size());
        edges_.push_back({u, v, lit, dl, sl, is_axiom});
        if (is_axiom) axiom_edge_top_ = edges_.size();

        // Buffer only target-side vertices y where w + dist(v, y) < dist(u, y).
        y_buf_.clear();
        const Cell* v_row = mat_.data() + static_cast<size_t>(v) * cap_;
        const Cell* u_row = mat_.data() + static_cast<size_t>(u) * cap_;
        for (uint32_t y = 0; y < dim_; ++y) {
            if (v_row[y].id < 0) continue;
            int64_t d2 = 0;
            if (__builtin_add_overflow(w, v_row[y].dist, &d2)) { trigger_overflow(); return false; }
            if (u_row[y].id < 0 || d2 < u_row[y].dist) y_buf_.push_back(y);
        }

        auto& target_undo = is_axiom ? axiom_undo_ : undo_;
        for (uint32_t x = 0; x < dim_; ++x) {
            Cell* x_row = mat_.data() + static_cast<size_t>(x) * cap_;
            if (x_row[u].id < 0) continue;
            int64_t d1 = 0;
            if (__builtin_add_overflow(x_row[u].dist, w, &d1)) { trigger_overflow(); return false; }
            if (x_row[v].id >= 0 && d1 >= x_row[v].dist) continue;
            for (uint32_t y : y_buf_) {
                if (x == y) continue;
                int64_t cand = 0;
                if (__builtin_add_overflow(d1, v_row[y].dist, &cand)) { trigger_overflow(); return false; }
                Cell& cell = x_row[y];
                if (cell.id < 0 || cand < cell.dist) {
                    // Sole theory in DiffLogicSolver::Impl::eng, and set_literal returns conflicts
                    // before relax_edge, so all edits at (dl, sl) backtrack together atomically.
                    const bool skip_undo = (cell.id >= 0) &&
                        (is_axiom
                             ? (edges_[static_cast<size_t>(cell.id)].is_axiom &&
                                edges_[static_cast<size_t>(cell.id)].sl == sl)
                             : (!edges_[static_cast<size_t>(cell.id)].is_axiom &&
                                edges_[static_cast<size_t>(cell.id)].dl == dl &&
                                edges_[static_cast<size_t>(cell.id)].sl == sl));
                    if (!skip_undo) {
                        target_undo.push_back({static_cast<uint16_t>(x), static_cast<uint16_t>(y), cell});
                    }
                    cell = {eid, cand};
                }
            }
        }
        return true;
    }

    void scan_propagations() {
        if (free_head_ < 0 || overflow_ || unsat_before_search_) return;
        if (prop_head_ >= prop_queue_.size()) {
            prop_queue_.clear();
            prop_head_ = 0;
        }
        if (++q_stamp_ == 0) {
            std::fill(queued_stamp_.begin(), queued_stamp_.end(), 0);
            q_stamp_ = 1;
        }
        for (int32_t ai = free_head_; ai >= 0; ai = free_next_[static_cast<size_t>(ai)]) {
            if (queued_stamp_[static_cast<size_t>(ai)] == q_stamp_) continue;
            const DlAtom* a = atoms_[static_cast<size_t>(ai)];
            if (!a->idl_valid) continue;
            const Cell& pos = mat_[cell_idx(a->src, a->dst)];
            if (pos.id >= 0 && pos.dist <= a->idl_pos) {
                queued_stamp_[static_cast<size_t>(ai)] = q_stamp_;
                prop_queue_.push_back({ai, true});
                continue;
            }
            if (a->idl_neg_valid) {
                const Cell& neg = mat_[cell_idx(a->dst, a->src)];
                if (neg.id >= 0 && neg.dist <= a->idl_neg) {
                    queued_stamp_[static_cast<size_t>(ai)] = q_stamp_;
                    prop_queue_.push_back({ai, false});
                }
            }
        }
    }

    DPLLEngine& engine_;
    uint32_t dim_ = 0;
    uint32_t cap_ = 0;
    uint32_t cur_sl_ = 0;
    size_t axiom_edge_top_ = 1;
    bool overflow_ = false;
    bool unsat_before_search_ = false;
    std::vector<Cell> mat_;
    std::vector<Edge> edges_;
    std::vector<Undo> undo_;
    std::vector<Undo> axiom_undo_;
    std::vector<LitMark> literal_marks_;
    std::vector<ScopeMark> scope_marks_;

    // Free-atom list + eager propagation state
    std::vector<DlAtom*> atoms_;
    std::vector<uint8_t> assigned_;
    std::vector<int32_t> free_prev_;
    std::vector<int32_t> free_next_;
    int32_t free_head_ = -1;
    std::vector<uint32_t> queued_stamp_;
    uint32_t q_stamp_ = 1;
    std::vector<PropItem> prop_queue_;
    size_t prop_head_ = 0;
    Literal last_prop_lit_;
    uint32_t last_prop_src_ = 0;
    uint32_t last_prop_dst_ = 0;
    int64_t last_prop_bound_ = 0;

    // Reusable scratch buffers
    std::vector<uint32_t> y_buf_;
    std::vector<Literal> expl_buf_;
    mutable std::vector<uint32_t> seen_edge_;
    uint32_t seen_stamp_ = 1;
};

// Exact Real Difference Logic incremental Floyd-Warshall theory using Rational + checked int64_t eps:
//   - Overflow on eps cleanly triggers fallback to LinArSolve (never clamps!)
//   - O(E) epsilon concretization scanning only active edges
//   - Scoped axiom edges, undo-suppression, free-atom theory propagation, reusable scratch buffers
class RdlFWTheory : public ITheory {
public:
    explicit RdlFWTheory(DPLLEngine& eng, uint32_t init_dim)
        : engine_(eng) {
        edges_.push_back({0, 0, RdlConst(), Literal(), -1, 0, true});
        ensure_dim(std::max<uint32_t>(1, init_dim));
    }

    bool overflowed() const noexcept { return overflow_; }
    void set_overflow() noexcept { trigger_overflow(); }
    bool unsat_before_search() const noexcept { return unsat_before_search_; }
    uint32_t dim() const noexcept { return dim_; }

    void ensure_dim(uint32_t new_dim) {
        if (new_dim <= dim_) return;
        const uint32_t old_dim = dim_;
        if (new_dim > cap_) {
            uint32_t new_cap = (cap_ == 0) ? std::max<uint32_t>(16, new_dim) : cap_;
            while (new_cap < new_dim) {
                new_cap = std::min<uint32_t>(DiffLogicSolver::kMaxRdlDim, new_cap * 2);
            }
            if (new_cap < new_dim) { trigger_overflow(); return; }
            std::vector<Cell> nm(static_cast<size_t>(new_cap) * new_cap);
            for (uint32_t x = 0; x < old_dim; ++x) {
                const Cell* src_row = mat_.data() + static_cast<size_t>(x) * cap_;
                Cell* dst_row = nm.data() + static_cast<size_t>(x) * new_cap;
                for (uint32_t y = 0; y < old_dim; ++y) dst_row[y] = src_row[y];
            }
            mat_ = std::move(nm);
            cap_ = new_cap;
        }
        for (uint32_t i = old_dim; i < new_dim; ++i) {
            mat_[cell_idx(i, i)] = {0, RdlConst(Rational::zero(), 0)};
        }
        dim_ = new_dim;
        if (y_buf_.capacity() < dim_) y_buf_.reserve(dim_);
    }

    void shrink_dim(uint32_t new_dim) noexcept {
        if (new_dim < dim_) dim_ = std::max<uint32_t>(1, new_dim);
    }

    void register_atom(DlAtom* a) {
        const int32_t idx = static_cast<int32_t>(atoms_.size());
        a->fw_idx = idx;
        atoms_.push_back(a);
        assigned_.push_back(0);
        queued_stamp_.push_back(0);
        free_prev_.push_back(-1);
        free_next_.push_back(free_head_);
        if (free_head_ >= 0) free_prev_[static_cast<size_t>(free_head_)] = idx;
        free_head_ = idx;
    }

    bool add_axiom_edge(uint32_t u, uint32_t v, const RdlConst& w) {
        if (overflow_ || unsat_before_search_) return false;
        if (u == v) {
            if (w.is_neg()) { unsat_before_search_ = true; return false; }
            return true;
        }
        const Cell& rev = mat_[cell_idx(v, u)];
        if (rev.id >= 0) {
            RdlConst cycle;
            if (!add_rc(rev.dist, w, cycle)) { trigger_overflow(); return false; }
            if (cycle.is_neg()) { unsat_before_search_ = true; return false; }
        }
        const Cell& cur_uv = mat_[cell_idx(u, v)];
        if (cur_uv.id >= 0 && cur_uv.dist <= w) return true;
        return relax_edge(u, v, w, Literal(), 0, cur_sl_, true);
    }

    Clause* set_literal(Literal lit) override {
        DPLLAtom* base = lit.get_atom();
        if (base->kind() != AtomKind::BoundConstraint) {
            literal_marks_.push_back({edges_.size(), undo_.size(), -1});
            return nullptr;
        }
        auto* a = static_cast<DlAtom*>(base);
        const int32_t ai = a->fw_idx;
        const bool was_free = (ai >= 0 && !assigned_[static_cast<size_t>(ai)]);
        if (was_free) remove_free(ai);
        literal_marks_.push_back({edges_.size(), undo_.size(), was_free ? ai : -1});
        if (overflow_ || unsat_before_search_) return nullptr;

        uint32_t u = lit.is_positive() ? a->src : a->dst;
        uint32_t v = lit.is_positive() ? a->dst : a->src;
        RdlConst w;
        if (lit.is_positive()) {
            w = RdlConst(a->cost_r, a->cost_eps);
        } else {
            if (!neg_rc(a->cost_r, a->cost_eps, w)) { trigger_overflow(); return nullptr; }
        }
        if (u == v) {
            if (w.is_neg()) return engine_.make_theory_clause({lit.negate()});
            return nullptr;
        }
        const Cell& rev = mat_[cell_idx(v, u)];
        if (rev.id >= 0) {
            RdlConst cycle;
            if (!add_rc(rev.dist, w, cycle)) { trigger_overflow(); return nullptr; }
            if (cycle.is_neg()) {
                expl_buf_.clear();
                expl_buf_.push_back(lit.negate());
                collect_path(v, u, expl_buf_);
                return engine_.make_theory_clause(expl_buf_);
            }
        }
        const Cell& cur_uv = mat_[cell_idx(u, v)];
        if (cur_uv.id >= 0 && cur_uv.dist <= w) return nullptr;

        const int32_t cur_dl = std::max(0, engine_.get_decide_level());
        if (!relax_edge(u, v, w, lit, cur_dl, cur_sl_, false)) {
            return nullptr;
        }
        scan_propagations();
        return nullptr;
    }

    void backtrack_literal(Literal) override {
        prop_queue_.clear();
        prop_head_ = 0;
        last_prop_lit_ = Literal();
        if (literal_marks_.empty()) return;
        auto [em, um, ai] = literal_marks_.back();
        literal_marks_.pop_back();
        while (undo_.size() > um) {
            const Undo& u = undo_.back();
            mat_[cell_idx(u.x, u.y)] = u.old_cell;
            undo_.pop_back();
        }
        if (edges_.size() > em) edges_.resize(em);
        if (ai >= 0) add_free(ai);
    }

    void backtrack_all() override {
        prop_queue_.clear();
        prop_head_ = 0;
        last_prop_lit_ = Literal();
        while (!undo_.empty()) {
            const Undo& u = undo_.back();
            mat_[cell_idx(u.x, u.y)] = u.old_cell;
            undo_.pop_back();
        }
        for (const auto& lm : literal_marks_) {
            if (lm.freed_atom >= 0) add_free(lm.freed_atom);
        }
        literal_marks_.clear();
        if (edges_.size() > axiom_edge_top_) edges_.resize(axiom_edge_top_);
    }

    void push() override {
        scope_marks_.push_back({axiom_edge_top_, axiom_undo_.size(), atoms_.size(), unsat_before_search_});
        ++cur_sl_;
    }

    void pop() override {
        prop_queue_.clear();
        prop_head_ = 0;
        last_prop_lit_ = Literal();
        if (scope_marks_.empty()) return;
        ScopeMark mk = scope_marks_.back();
        scope_marks_.pop_back();
        --cur_sl_;
        while (axiom_undo_.size() > mk.axiom_undo_mark) {
            const Undo& u = axiom_undo_.back();
            mat_[cell_idx(u.x, u.y)] = u.old_cell;
            axiom_undo_.pop_back();
        }
        axiom_edge_top_ = mk.axiom_edge_mark;
        if (edges_.size() > axiom_edge_top_) edges_.resize(axiom_edge_top_);
        unsat_before_search_ = mk.unsat_mark;
        if (atoms_.size() > mk.atom_mark) {
            atoms_.resize(mk.atom_mark);
            assigned_.resize(mk.atom_mark);
            queued_stamp_.resize(mk.atom_mark);
            rebuild_free_list();
        }
    }

    Literal get_propagated_literal() override {
        if (overflow_) return Literal();
        while (prop_head_ < prop_queue_.size()) {
            PropItem item = prop_queue_[prop_head_++];
            if (item.atom_idx < 0 || static_cast<size_t>(item.atom_idx) >= atoms_.size()) continue;
            DlAtom* a = atoms_[static_cast<size_t>(item.atom_idx)];
            Literal lit = item.positive ? a->get_pos_lit() : a->get_neg_lit();
            if (engine_.is_true(lit)) continue;
            RdlConst bound;
            if (item.positive) {
                bound = RdlConst(a->cost_r, a->cost_eps);
            } else if (!neg_rc(a->cost_r, a->cost_eps, bound)) {
                trigger_overflow();
                return Literal();
            }
            last_prop_lit_ = lit;
            last_prop_src_ = item.positive ? a->src : a->dst;
            last_prop_dst_ = item.positive ? a->dst : a->src;
            last_prop_bound_ = std::move(bound);
            return lit;
        }
        prop_queue_.clear();
        prop_head_ = 0;
        last_prop_lit_ = Literal();
        return Literal();
    }

    Clause* get_unit_clause(Literal lit) override {
        if (overflow_ || lit != last_prop_lit_) return nullptr;
        const Cell& c = mat_[cell_idx(last_prop_src_, last_prop_dst_)];
        if (c.id < 0 || !(c.dist <= last_prop_bound_)) return nullptr;
        expl_buf_.clear();
        expl_buf_.push_back(lit);
        collect_path(last_prop_src_, last_prop_dst_, expl_buf_);
        return engine_.make_theory_clause(expl_buf_);
    }

    Clause* start_check() override {
        scan_propagations();
        return nullptr;
    }
    Clause* checkpoint() override { return nullptr; }
    Clause* final_check() override { return nullptr; }
    Literal get_suggestion() override { return Literal(); }
    Literal select_polarity(Literal lit) override {
        if (overflow_ || unsat_before_search_) return lit;
        DPLLAtom* base = lit.get_atom();
        if (base->kind() != AtomKind::BoundConstraint) return lit;
        auto* a = static_cast<DlAtom*>(base);
        const Cell& cx = mat_[cell_idx(0, a->src)];
        const Cell& cy = mat_[cell_idx(0, a->dst)];
        if (cx.id >= 0 && cy.id >= 0) {
            int64_t de = 0;
            if (!__builtin_sub_overflow(cy.dist.eps, cx.dist.eps, &de)) {
                RdlConst diff(cy.dist.r.sub(cx.dist.r), de);
                RdlConst bound(a->cost_r, a->cost_eps);
                return (diff <= bound) ? a->get_pos_lit() : a->get_neg_lit();
            }
        }
        return lit;
    }
    std::string name() const override { return "RdlFW"; }

    // Symbolic potentials + O(E) exact epsilon concretization over active edges only
    // (mirrors Yices2's rdl_compute_epsilon / rdl_adjust_epsilon without V^2 scanning).
    bool extract_potentials(std::vector<Rational>& out) const {
        if (overflow_) return false;
        std::vector<RdlConst> pot(dim_, RdlConst(Rational::zero(), 0));
        for (uint32_t v = 0; v < dim_; ++v) {
            RdlConst best(Rational::zero(), 0);
            const Cell* row = mat_.data() + static_cast<size_t>(v) * cap_;
            for (uint32_t u = 0; u < dim_; ++u) {
                if (row[u].id >= 0 && row[u].dist < best) best = row[u].dist;
            }
            pot[v] = std::move(best);
        }
        Rational delta = Rational::one();
        for (size_t i = 1; i < edges_.size(); ++i) {
            const Edge& e = edges_[i];
            const RdlConst& px = pot[e.src];
            const RdlConst& py = pot[e.dst];
            // b = (px.eps - py.eps) - e.cost.eps, computed in __int128 to prevent overflow.
            __int128 b = static_cast<__int128>(px.eps) - static_cast<__int128>(py.eps) -
                         static_cast<__int128>(e.cost.eps);
            if (b > 0) {
                Rational slack = e.cost.r.sub(px.r.sub(py.r));
                if (slack.signum() <= 0) return false;
                // Convert positive __int128 b to BigInt safely.
                uint64_t lo = static_cast<uint64_t>(b);
                uint64_t hi = static_cast<uint64_t>(b >> 64);
                BigInt bb = (hi == 0) ? BigInt(lo) : ((BigInt(hi) << 64) + BigInt(lo));
                Rational cand = slack.div(Rational::value_of(bb));
                if (cand < delta) delta = cand;
            }
        }
        out.assign(dim_, Rational::zero());
        for (uint32_t v = 0; v < dim_; ++v) {
            out[v] = pot[v].r.add(delta.mul(Rational::value_of(BigInt(pot[v].eps))));
        }
        return true;
    }

    void trigger_scan_propagations() { scan_propagations(); }

    // Check if vertex u is pinned to exact constant `val` (M[u,0] == (val,0) && M[0,u] == (-val,0))
    // and collect the positive trail literals along u -> 0 and 0 -> u justifying it.
    bool explain_eq_const(uint32_t u, const Rational& val, std::vector<Literal>& out_reasons) {
        if (overflow_ || unsat_before_search_ || u == 0 || u >= dim_) return false;
        const Cell& ub = mat_[cell_idx(u, 0)];
        const Cell& lb = mat_[cell_idx(0, u)];
        if (ub.id < 0 || lb.id < 0) return false;
        if (ub.dist.eps != 0 || lb.dist.eps != 0) return false;
        if (ub.dist.r != val || lb.dist.r != val.negate()) return false;
        uint32_t stamp = next_seen_stamp();
        collect_path_rec(u, 0, out_reasons, stamp, /*negate_lits=*/false);
        collect_path_rec(0, u, out_reasons, stamp, /*negate_lits=*/false);
        return true;
    }

    // In a consistent SAT FW closure, the exact projection onto x_u is [-M[0,u], M[u,0]]
    // (open/closed per eps), so x_u has a valid rational model value != val iff it != {val}.
    bool can_differ_from_const(uint32_t u, const Rational& val) const {
        if (overflow_ || unsat_before_search_ || u == 0 || u >= dim_) return false;
        const Cell& ub = mat_[cell_idx(u, 0)];
        const Cell& lb = mat_[cell_idx(0, u)];
        return !(ub.id >= 0 && lb.id >= 0 &&
                 ub.dist.eps == 0 && lb.dist.eps == 0 &&
                 ub.dist.r == val && lb.dist.r == val.negate());
    }

private:
    struct Cell {
        int32_t id = -1;
        RdlConst dist;
    };
    struct Edge {
        uint32_t src = 0;
        uint32_t dst = 0;
        RdlConst cost;
        Literal lit;
        int32_t dl = 0;
        uint32_t sl = 0;
        bool is_axiom = false;
    };
    struct Undo {
        uint16_t x = 0;
        uint16_t y = 0;
        Cell old_cell;
    };
    struct LitMark {
        size_t edge_mark = 0;
        size_t undo_mark = 0;
        int32_t freed_atom = -1;
    };
    struct ScopeMark {
        size_t axiom_edge_mark = 1;
        size_t axiom_undo_mark = 0;
        size_t atom_mark = 0;
        bool unsat_mark = false;
    };
    struct PropItem {
        int32_t atom_idx = -1;
        bool positive = true;
    };

    static bool add_rc(const RdlConst& a, const RdlConst& b, RdlConst& out) {
        int64_t e = 0;
        if (__builtin_add_overflow(a.eps, b.eps, &e)) return false;
        out.r = a.r.add(b.r);
        out.eps = e;
        return true;
    }

    static bool neg_rc(const Rational& r, int64_t eps, RdlConst& out) {
        if (eps == std::numeric_limits<int64_t>::min()) return false;
        int64_t ne = -eps;
        if (__builtin_sub_overflow(ne, int64_t{1}, &ne)) return false;
        out.r = r.negate();
        out.eps = ne;
        return true;
    }

    size_t cell_idx(uint32_t x, uint32_t y) const noexcept {
        return static_cast<size_t>(x) * cap_ + y;
    }

    void trigger_overflow() noexcept {
        overflow_ = true;
        engine_.stop();
    }

    void remove_free(int32_t idx) noexcept {
        assigned_[static_cast<size_t>(idx)] = 1;
        int32_t p = free_prev_[static_cast<size_t>(idx)];
        int32_t n = free_next_[static_cast<size_t>(idx)];
        if (p >= 0) free_next_[static_cast<size_t>(p)] = n;
        else free_head_ = n;
        if (n >= 0) free_prev_[static_cast<size_t>(n)] = p;
        free_prev_[static_cast<size_t>(idx)] = -1;
        free_next_[static_cast<size_t>(idx)] = -1;
    }

    void add_free(int32_t idx) noexcept {
        if (!assigned_[static_cast<size_t>(idx)]) return;
        assigned_[static_cast<size_t>(idx)] = 0;
        free_prev_[static_cast<size_t>(idx)] = -1;
        free_next_[static_cast<size_t>(idx)] = free_head_;
        if (free_head_ >= 0) free_prev_[static_cast<size_t>(free_head_)] = idx;
        free_head_ = idx;
    }

    void rebuild_free_list() {
        free_head_ = -1;
        free_prev_.assign(atoms_.size(), -1);
        free_next_.assign(atoms_.size(), -1);
        for (int32_t i = static_cast<int32_t>(atoms_.size()) - 1; i >= 0; --i) {
            if (!assigned_[static_cast<size_t>(i)]) {
                free_next_[static_cast<size_t>(i)] = free_head_;
                if (free_head_ >= 0) free_prev_[static_cast<size_t>(free_head_)] = i;
                free_head_ = i;
            }
        }
    }

    uint32_t next_seen_stamp() {
        if (++seen_stamp_ == 0) {
            std::fill(seen_edge_.begin(), seen_edge_.end(), 0);
            seen_stamp_ = 1;
        }
        if (seen_edge_.size() < edges_.size()) seen_edge_.resize(edges_.size(), 0);
        return seen_stamp_;
    }

    void collect_path_rec(uint32_t x, uint32_t y, std::vector<Literal>& out, uint32_t stamp,
                          bool negate_lits = true) const {
        int32_t eid = mat_[cell_idx(x, y)].id;
        if (eid <= 0) return;
        const Edge& e = edges_[static_cast<size_t>(eid)];
        collect_path_rec(x, e.src, out, stamp, negate_lits);
        if (seen_edge_[static_cast<size_t>(eid)] != stamp) {
            seen_edge_[static_cast<size_t>(eid)] = stamp;
            if (!e.lit.is_null()) out.push_back(negate_lits ? e.lit.negate() : e.lit);
        }
        collect_path_rec(e.dst, y, out, stamp, negate_lits);
    }

    void collect_path(uint32_t x, uint32_t y, std::vector<Literal>& out) {
        uint32_t stamp = next_seen_stamp();
        collect_path_rec(x, y, out, stamp);
    }

    bool relax_edge(uint32_t u, uint32_t v, const RdlConst& w, Literal lit, int32_t dl, uint32_t sl, bool is_axiom) {
        const int32_t eid = static_cast<int32_t>(edges_.size());
        edges_.push_back({u, v, w, lit, dl, sl, is_axiom});
        if (is_axiom) axiom_edge_top_ = edges_.size();

        y_buf_.clear();
        const Cell* v_row = mat_.data() + static_cast<size_t>(v) * cap_;
        const Cell* u_row = mat_.data() + static_cast<size_t>(u) * cap_;
        RdlConst d2;
        for (uint32_t y = 0; y < dim_; ++y) {
            if (v_row[y].id < 0) continue;
            if (!add_rc(w, v_row[y].dist, d2)) { trigger_overflow(); return false; }
            if (u_row[y].id < 0 || d2 < u_row[y].dist) y_buf_.push_back(y);
        }

        auto& target_undo = is_axiom ? axiom_undo_ : undo_;
        RdlConst d1, cand;
        for (uint32_t x = 0; x < dim_; ++x) {
            Cell* x_row = mat_.data() + static_cast<size_t>(x) * cap_;
            if (x_row[u].id < 0) continue;
            if (!add_rc(x_row[u].dist, w, d1)) { trigger_overflow(); return false; }
            if (x_row[v].id >= 0 && !(d1 < x_row[v].dist)) continue;
            for (uint32_t y : y_buf_) {
                if (x == y) continue;
                if (!add_rc(d1, v_row[y].dist, cand)) { trigger_overflow(); return false; }
                Cell& cell = x_row[y];
                if (cell.id < 0 || cand < cell.dist) {
                    // Sole theory in DiffLogicSolver::Impl::eng, and set_literal returns conflicts
                    // before relax_edge, so all edits at (dl, sl) backtrack together atomically.
                    const bool skip_undo = (cell.id >= 0) &&
                        (is_axiom
                             ? (edges_[static_cast<size_t>(cell.id)].is_axiom &&
                                edges_[static_cast<size_t>(cell.id)].sl == sl)
                             : (!edges_[static_cast<size_t>(cell.id)].is_axiom &&
                                edges_[static_cast<size_t>(cell.id)].dl == dl &&
                                edges_[static_cast<size_t>(cell.id)].sl == sl));
                    if (!skip_undo) {
                        target_undo.push_back({static_cast<uint16_t>(x), static_cast<uint16_t>(y), cell});
                    }
                    cell = {eid, cand};
                }
            }
        }
        return true;
    }

    void scan_propagations() {
        if (free_head_ < 0 || overflow_ || unsat_before_search_) return;
        if (prop_head_ >= prop_queue_.size()) {
            prop_queue_.clear();
            prop_head_ = 0;
        }
        if (++q_stamp_ == 0) {
            std::fill(queued_stamp_.begin(), queued_stamp_.end(), 0);
            q_stamp_ = 1;
        }
        RdlConst pos_b, neg_b;
        for (int32_t ai = free_head_; ai >= 0; ai = free_next_[static_cast<size_t>(ai)]) {
            if (queued_stamp_[static_cast<size_t>(ai)] == q_stamp_) continue;
            const DlAtom* a = atoms_[static_cast<size_t>(ai)];
            const Cell& pos = mat_[cell_idx(a->src, a->dst)];
            if (pos.id >= 0) {
                pos_b.r = a->cost_r;
                pos_b.eps = a->cost_eps;
                if (pos.dist <= pos_b) {
                    queued_stamp_[static_cast<size_t>(ai)] = q_stamp_;
                    prop_queue_.push_back({ai, true});
                    continue;
                }
            }
            const Cell& neg = mat_[cell_idx(a->dst, a->src)];
            if (neg.id >= 0) {
                if (!neg_rc(a->cost_r, a->cost_eps, neg_b)) { trigger_overflow(); return; }
                if (neg.dist <= neg_b) {
                    queued_stamp_[static_cast<size_t>(ai)] = q_stamp_;
                    prop_queue_.push_back({ai, false});
                }
            }
        }
    }

    DPLLEngine& engine_;
    uint32_t dim_ = 0;
    uint32_t cap_ = 0;
    uint32_t cur_sl_ = 0;
    size_t axiom_edge_top_ = 1;
    bool overflow_ = false;
    bool unsat_before_search_ = false;
    std::vector<Cell> mat_;
    std::vector<Edge> edges_;
    std::vector<Undo> undo_;
    std::vector<Undo> axiom_undo_;
    std::vector<LitMark> literal_marks_;
    std::vector<ScopeMark> scope_marks_;

    std::vector<DlAtom*> atoms_;
    std::vector<uint8_t> assigned_;
    std::vector<int32_t> free_prev_;
    std::vector<int32_t> free_next_;
    int32_t free_head_ = -1;
    std::vector<uint32_t> queued_stamp_;
    uint32_t q_stamp_ = 1;
    std::vector<PropItem> prop_queue_;
    size_t prop_head_ = 0;
    Literal last_prop_lit_;
    uint32_t last_prop_src_ = 0;
    uint32_t last_prop_dst_ = 0;
    RdlConst last_prop_bound_;

    std::vector<uint32_t> y_buf_;
    std::vector<Literal> expl_buf_;
    mutable std::vector<uint32_t> seen_edge_;
    uint32_t seen_stamp_ = 1;
};

struct DlEdgeSpec {
    uint32_t src;
    uint32_t dst;
    Rational cost;
    int64_t eps;
};

struct AtomKey {
    uint32_t src = 0;
    uint32_t dst = 0;
    Rational cost;
    int64_t eps = 0;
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

    Term* pos_v = nullptr;
    Term* neg_v = nullptr;
    if (diff.num_summands() > 2) return false;
    auto is_dl_var = [](Term* t) -> bool {
        return t && t->is_application() && t->as_app()->num_params() == 0 &&
               t->as_app()->function()->is_uninterpreted();
    };
    for (const auto& se : diff.summands()) {
        if (!is_dl_var(se.key)) return false;
        if (se.value.is_one() && !pos_v) pos_v = se.key;
        else if (se.value == Rational::mone() && !neg_v) neg_v = se.key;
        else return false;
    }
    if (is_int && !diff.constant().is_integral()) return false;

    auto get_vid = [&](Term* t) -> uint32_t {
        if (!t) return 0; // vertex 0 is constant zero
        auto [it, ins] = var_ids.emplace(t, static_cast<uint32_t>(id_to_var.size()));
        if (ins) id_to_var.push_back(t);
        return it->second;
    };
    uint32_t u = get_vid(pos_v);
    uint32_t v = get_vid(neg_v);
    Rational k = diff.constant().negate(); // u - v <= k

    auto mk_le = [&](uint32_t a, uint32_t b, const Rational& bound, bool strict) -> DlEdgeSpec {
        if (is_int) {
            return {a, b, strict ? bound.sub(Rational::one()) : bound, 0};
        }
        return {a, b, bound, strict ? -1 : 0};
    };

    if (op == smtlib::LEQ) out_conj.push_back(mk_le(u, v, k, false));
    else if (op == smtlib::LT) out_conj.push_back(mk_le(u, v, k, true));
    else if (op == smtlib::GEQ) out_conj.push_back(mk_le(v, u, k.negate(), false));
    else if (op == smtlib::GT) out_conj.push_back(mk_le(v, u, k.negate(), true));
    else if (op == smtlib::EQUALS) {
        out_conj.push_back(mk_le(u, v, k, false));
        out_conj.push_back(mk_le(v, u, k.negate(), false));
    } else {
        return false;
    }
    return true;
}

} // namespace

struct DiffLogicSolver::Impl {
    Theory& th;
    LogProxy& logger;
    TerminationRequest* term_req;
    bool is_int = true;

    std::unique_ptr<DPLLEngine> eng;
    std::unique_ptr<IdlFWTheory> idl_th;
    std::unique_ptr<RdlFWTheory> rdl_th;
    Literal true_lit;
    Literal false_lit;

    std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq> var_ids;
    std::vector<Term*> id_to_var{nullptr}; // vertex 0 = constant zero
    std::vector<std::unique_ptr<DlAtom>> owned_atoms;
    std::unordered_map<AtomKey, Literal, AtomKeyHash> atom_cache;
    std::vector<AtomKey> atom_cache_order;
    std::unordered_map<Term*, Literal, TermPtrHash, TermPtrEq> lit_cache;
    std::vector<Term*> lit_cache_order;

    // Incremental scope state (lockstep with push()/pop()).
    std::vector<Term*> synced_assertions;
    std::vector<size_t> synced_marks;
    std::vector<size_t> var_marks;
    std::vector<size_t> owned_atom_marks;
    std::vector<size_t> atom_cache_marks;
    std::vector<size_t> lit_cache_marks;
    size_t profile_atoms = 0;
    size_t profile_eqs = 0;
    std::vector<size_t> profile_atom_marks;
    std::vector<size_t> profile_eq_marks;
    std::unordered_map<Literal, Term*, LiteralHash> assump_lit_to_term;
    std::vector<uint32_t> assump_orig_indices;

    Impl(Theory& t, LogProxy& l, TerminationRequest* tr, bool ii)
        : th(t), logger(l), term_req(tr), is_int(ii) {
        eng = std::make_unique<DPLLEngine>(th, logger, term_req);
        if (is_int) {
            idl_th = std::make_unique<IdlFWTheory>(*eng, 1);
            eng->add_theory(idl_th.get());
        } else {
            rdl_th = std::make_unique<RdlFWTheory>(*eng, 1);
            eng->add_theory(rdl_th.get());
        }
        BooleanVarAtom* ta = eng->create_bool_var(th.true_term());
        true_lit = ta->get_pos_lit();
        false_lit = ta->get_neg_lit();
        eng->add_formula_clause({true_lit});
    }

    uint32_t max_dim() const noexcept {
        return is_int ? DiffLogicSolver::kMaxIdlDim : DiffLogicSolver::kMaxRdlDim;
    }

    bool overflowed() const noexcept {
        return is_int ? idl_th->overflowed() : rdl_th->overflowed();
    }

    bool unsat_before_search() const noexcept {
        return is_int ? idl_th->unsat_before_search() : rdl_th->unsat_before_search();
    }

    void ensure_matrix_dim() {
        uint32_t need = static_cast<uint32_t>(id_to_var.size());
        if (is_int) idl_th->ensure_dim(need);
        else rdl_th->ensure_dim(need);
    }

    void push() {
        eng->backtrack_all();
        synced_marks.push_back(synced_assertions.size());
        var_marks.push_back(id_to_var.size());
        owned_atom_marks.push_back(owned_atoms.size());
        atom_cache_marks.push_back(atom_cache_order.size());
        lit_cache_marks.push_back(lit_cache_order.size());
        profile_atom_marks.push_back(profile_atoms);
        profile_eq_marks.push_back(profile_eqs);
        eng->push();
    }

    void pop() {
        if (synced_marks.empty()) return;
        eng->pop(1);
        profile_eqs = profile_eq_marks.back(); profile_eq_marks.pop_back();
        profile_atoms = profile_atom_marks.back(); profile_atom_marks.pop_back();
        size_t lm = lit_cache_marks.back(); lit_cache_marks.pop_back();
        while (lit_cache_order.size() > lm) {
            lit_cache.erase(lit_cache_order.back());
            lit_cache_order.pop_back();
        }
        size_t am = atom_cache_marks.back(); atom_cache_marks.pop_back();
        while (atom_cache_order.size() > am) {
            atom_cache.erase(atom_cache_order.back());
            atom_cache_order.pop_back();
        }
        size_t om = owned_atom_marks.back(); owned_atom_marks.pop_back();
        owned_atoms.resize(om);
        size_t vm = var_marks.back(); var_marks.pop_back();
        while (id_to_var.size() > vm) {
            var_ids.erase(id_to_var.back());
            id_to_var.pop_back();
        }
        if (is_int) idl_th->shrink_dim(static_cast<uint32_t>(id_to_var.size()));
        else rdl_th->shrink_dim(static_cast<uint32_t>(id_to_var.size()));
        size_t sm = synced_marks.back(); synced_marks.pop_back();
        synced_assertions.resize(sm);
        assump_lit_to_term.clear();
        assump_orig_indices.clear();
    }

    void cache_lit(Term* t, Literal l) {
        if (lit_cache.emplace(t, l).second) lit_cache_order.push_back(t);
    }

    Literal mk_edge_lit(const DlEdgeSpec& sp) {
        AtomKey key{sp.src, sp.dst, sp.cost, sp.eps};
        if (auto it = atom_cache.find(key); it != atom_cache.end()) return it->second;
        auto atom = std::make_unique<DlAtom>(sp.src, sp.dst, sp.cost, sp.eps, is_int, eng->stack_level(), nullptr);
        DlAtom* raw = atom.get();
        owned_atoms.push_back(std::move(atom));
        eng->add_atom(raw);
        if (is_int) idl_th->register_atom(raw);
        else rdl_th->register_atom(raw);
        Literal l = raw->get_pos_lit();
        atom_cache.emplace(key, l);
        atom_cache_order.push_back(std::move(key));
        return l;
    }

    bool add_axiom_edge(const DlEdgeSpec& sp) {
        if (is_int) {
            if (!sp.cost.is_small() || !sp.cost.is_integral()) {
                idl_th->set_overflow();
                return false;
            }
            idl_th->add_axiom_edge(sp.src, sp.dst, sp.cost.small_num());
            return !idl_th->overflowed();
        }
        rdl_th->add_axiom_edge(sp.src, sp.dst, RdlConst(sp.cost, sp.eps));
        return !rdl_th->overflowed();
    }

    struct ProfileStats {
        size_t num_atoms = 0;
        size_t num_eqs = 0;
    };

    bool validate_term(Term* root, std::unordered_set<Term*, TermPtrHash, TermPtrEq>& vis, ProfileStats& stats) {
        bool ok = true;
        auto rec = [&](auto&& self, Term* t) -> void {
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
                        pb::is_pb_op(nm) ||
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
                        auto check_pair = [&](Term* a, Term* b, std::string_view cmp, bool is_eq) -> bool {
                            std::vector<DlEdgeSpec> sp;
                            bool ta = false, un = false;
                            if (!parse_dl_atom(a, b, cmp, is_int, var_ids, id_to_var, sp, ta, un)) {
                                return false;
                            }
                            if (is_int) {
                                for (const auto& es : sp) {
                                    if (!es.cost.is_small() || !es.cost.is_integral()) return false;
                                }
                            }
                            if (!ta && !un) {
                                ++stats.num_atoms;
                                if (is_eq) ++stats.num_eqs;
                            }
                            return true;
                        };
                        if (nm == smtlib::DISTINCT) {
                            for (size_t i = 0; i < app->num_params(); ++i) {
                                for (size_t j = i + 1; j < app->num_params(); ++j) {
                                    if (!check_pair(app->param(i), app->param(j), smtlib::EQUALS, true)) {
                                        ok = false;
                                        return;
                                    }
                                }
                            }
                        } else {
                            const bool is_eq = (nm == smtlib::EQUALS);
                            for (size_t i = 0; i + 1 < app->num_params(); ++i) {
                                if (!check_pair(app->param(i), app->param(i + 1), nm, is_eq)) {
                                    ok = false;
                                    return;
                                }
                            }
                        }
                        return;
                    }
                    ok = false;
                    return;
                }
                if (!t->sort()->is_numeric_sort()) { ok = false; return; }
                if (fn->is_uninterpreted() && app->num_params() == 0) return;
                if (nm == smtlib::PLUS || nm == smtlib::MINUS || nm == smtlib::MUL) return;
                ok = false;
            }
        };
        rec(rec, root);
        return ok && id_to_var.size() <= max_dim();
    }

    Literal emit_and(Literal a, Literal b) {
        if (a == false_lit || b == false_lit) return false_lit;
        if (a == true_lit) return b;
        if (b == true_lit) return a;
        if (a == b) return a;
        if (a == b.negate()) return false_lit;
        Literal p = eng->create_bool_var(nullptr)->get_pos_lit();
        eng->add_formula_clause({p.negate(), a});
        eng->add_formula_clause({p.negate(), b});
        eng->add_formula_clause({p, a.negate(), b.negate()});
        return p;
    }

    Literal emit_or(Literal a, Literal b) {
        return emit_and(a.negate(), b.negate()).negate();
    }

    Literal emit_xor(Literal a, Literal b) {
        if (a == false_lit) return b;
        if (b == false_lit) return a;
        if (a == true_lit) return b.negate();
        if (b == true_lit) return a.negate();
        if (a == b) return false_lit;
        if (a == b.negate()) return true_lit;
        Literal p = eng->create_bool_var(nullptr)->get_pos_lit();
        eng->add_formula_clause({p.negate(), a.negate(), b.negate()});
        eng->add_formula_clause({p.negate(), a, b});
        eng->add_formula_clause({p, a.negate(), b});
        eng->add_formula_clause({p, a, b.negate()});
        return p;
    }

    Literal encode_pb(Term* t) {
        auto* app = t->as_app();
        std::vector<pb::NormalizedPbLe> ineqs;
        if (!pb::normalize_pb_to_le(app->function()->name(), app->function()->indices(), app->parameters(), ineqs)) {
            return Literal();
        }
        auto mk_aux = [&]() { return eng->create_bool_var(nullptr)->get_pos_lit(); };
        std::function<std::vector<Literal>(const std::vector<Literal>&, size_t, size_t, size_t)>
            build_tot = [&](const std::vector<Literal>& xs, size_t lo, size_t hi, size_t cap)
            -> std::vector<Literal> {
                const size_t n = hi - lo;
                if (n == 0 || cap == 0) return {};
                if (n == 1) return {xs[lo]};
                size_t mid = lo + n / 2;
                auto L = build_tot(xs, lo, mid, cap);
                auto R = build_tot(xs, mid, hi, cap);
                size_t nl = L.size(), nr = R.size();
                size_t out_len = std::min(nl + nr, cap);
                std::vector<Literal> out;
                out.reserve(out_len);
                for (size_t i = 0; i < out_len; ++i) out.push_back(mk_aux());
                for (size_t a = 0; a <= nl; ++a) {
                    for (size_t b = 0; b <= nr; ++b) {
                        size_t s = a + b;
                        if (s == 0 || s > out_len) continue;
                        if (a == 0) eng->add_formula_clause({R[b - 1].negate(), out[s - 1]});
                        else if (b == 0) eng->add_formula_clause({L[a - 1].negate(), out[s - 1]});
                        else eng->add_formula_clause({L[a - 1].negate(), R[b - 1].negate(), out[s - 1]});
                    }
                }
                for (size_t a = 0; a <= nl; ++a) {
                    for (size_t b = 0; b <= nr; ++b) {
                        size_t s = a + b + 1;
                        if (s > out_len) continue;
                        if (a == nl && b < nr) eng->add_formula_clause({R[b], out[s - 1].negate()});
                        else if (b == nr && a < nl) eng->add_formula_clause({L[a], out[s - 1].negate()});
                        else if (a < nl && b < nr) eng->add_formula_clause({L[a], R[b], out[s - 1].negate()});
                    }
                }
                return out;
            };

        Literal res = true_lit;
        for (const auto& le : ineqs) {
            if (le.rhs.is_negative()) return false_lit;
            if (le.total_weight <= le.rhs) continue;
            std::vector<Literal> lits;
            lits.reserve(le.lits.size());
            for (const auto& [st, neg] : le.lits) {
                Literal l = encode(st);
                if (l.is_null()) return Literal();
                lits.push_back(neg ? l.negate() : l);
            }
            Literal cur;
            if (le.unit_weights) {
                size_t n = lits.size();
                size_t k = static_cast<size_t>(le.rhs.to_u64());
                if (k == 0) {
                    cur = true_lit;
                    for (Literal l : lits) cur = emit_and(cur, l.negate());
                } else if (k == n - 1) {
                    cur = false_lit;
                    for (Literal l : lits) cur = emit_or(cur, l.negate());
                } else if (k <= n / 2) {
                    cur = build_tot(lits, 0, n, k + 1)[k].negate();
                } else {
                    std::vector<Literal> nl;
                    nl.reserve(n);
                    for (Literal l : lits) nl.push_back(l.negate());
                    size_t need = n - k;
                    cur = build_tot(nl, 0, n, need)[need - 1];
                }
            } else {
                std::vector<Literal> acc;
                for (size_t i = 0; i < lits.size(); ++i) {
                    Literal li = lits[i];
                    const BigInt& w = le.weights[i];
                    size_t wbits = w.bit_length();
                    Literal carry = false_lit;
                    size_t b = 0;
                    while (b < wbits || carry != false_lit) {
                        Literal wb = (b < wbits && w.test_bit(b)) ? li : false_lit;
                        Literal ab = (b < acc.size()) ? acc[b] : false_lit;
                        Literal s1 = emit_xor(ab, wb);
                        Literal sum = emit_xor(s1, carry);
                        Literal next_c = emit_or(emit_and(ab, wb), emit_and(carry, s1));
                        if (b < acc.size()) acc[b] = sum;
                        else acc.push_back(sum);
                        carry = next_c;
                        ++b;
                    }
                }
                size_t cmp_bits = std::max(acc.size(), le.rhs.bit_length());
                cur = true_lit;
                for (size_t b = 0; b < cmp_bits; ++b) {
                    Literal ab = (b < acc.size()) ? acc[b] : false_lit;
                    if (le.rhs.test_bit(b)) cur = emit_or(ab.negate(), cur);
                    else cur = emit_and(ab.negate(), cur);
                }
            }
            res = emit_and(res, cur);
        }
        cache_lit(t, res);
        return res;
    }

    Literal encode(Term* t) {
        if (!t) return Literal();
        if (t == th.true_term()) return true_lit;
        if (t == th.false_term()) return false_lit;
        if (t->is_annotated()) return encode(t->as_annot()->subterm());
        if (auto it = lit_cache.find(t); it != lit_cache.end()) return it->second;
        if (!t->is_application()) return Literal();

        auto* app = t->as_app();
        std::string_view nm = app->function()->name();
        auto ps = app->parameters();
        if (nm == smtlib::NOT && ps.size() == 1) {
            Literal sub = encode(ps[0]);
            return sub.is_null() ? Literal() : sub.negate();
        }
        if (app->function()->is_uninterpreted() && ps.empty()) {
            Literal l = eng->create_bool_var(t)->get_pos_lit();
            cache_lit(t, l);
            return l;
        }
        if (pb::is_pb_op(nm)) {
            return encode_pb(t);
        }
        if (nm == smtlib::AND) {
            if (ps.empty()) return true_lit;
            std::vector<Literal> cls;
            cls.reserve(ps.size());
            for (Term* c : ps) {
                Literal cl = encode(c);
                if (cl.is_null()) return Literal();
                cls.push_back(cl);
            }
            Literal p = eng->create_bool_var(t)->get_pos_lit();
            cache_lit(t, p);
            std::vector<Literal> big{p};
            for (Literal cl : cls) {
                eng->add_formula_clause({p.negate(), cl});
                big.push_back(cl.negate());
            }
            eng->add_formula_clause(std::move(big));
            return p;
        }
        if (nm == smtlib::OR) {
            if (ps.empty()) return false_lit;
            std::vector<Literal> cls;
            cls.reserve(ps.size());
            for (Term* c : ps) {
                Literal cl = encode(c);
                if (cl.is_null()) return Literal();
                cls.push_back(cl);
            }
            Literal p = eng->create_bool_var(t)->get_pos_lit();
            cache_lit(t, p);
            std::vector<Literal> big{p.negate()};
            for (Literal cl : cls) {
                eng->add_formula_clause({p, cl.negate()});
                big.push_back(cl);
            }
            eng->add_formula_clause(std::move(big));
            return p;
        }
        if (nm == smtlib::IMPLIES && ps.size() >= 2) {
            std::vector<Literal> lits;
            lits.reserve(ps.size());
            for (size_t i = 0; i + 1 < ps.size(); ++i) {
                Literal al = encode(ps[i]);
                if (al.is_null()) return Literal();
                lits.push_back(al.negate());
            }
            Literal cl = encode(ps.back());
            if (cl.is_null()) return Literal();
            lits.push_back(cl);
            Literal p = eng->create_bool_var(t)->get_pos_lit();
            cache_lit(t, p);
            std::vector<Literal> big{p.negate()};
            for (Literal l : lits) {
                eng->add_formula_clause({p, l.negate()});
                big.push_back(l);
            }
            eng->add_formula_clause(std::move(big));
            return p;
        }
        if (nm == smtlib::ITE && ps.size() == 3) {
            Literal c = encode(ps[0]);
            Literal tl = encode(ps[1]);
            Literal el = encode(ps[2]);
            if (c.is_null() || tl.is_null() || el.is_null()) return Literal();
            Literal p = eng->create_bool_var(t)->get_pos_lit();
            cache_lit(t, p);
            eng->add_formula_clause({p.negate(), c.negate(), tl});
            eng->add_formula_clause({p.negate(), c, el});
            eng->add_formula_clause({p, c.negate(), tl.negate()});
            eng->add_formula_clause({p, c, el.negate()});
            return p;
        }
        if (nm == smtlib::XOR && ps.size() >= 2) {
            Literal acc = encode(ps[0]);
            if (acc.is_null()) return Literal();
            for (size_t i = 1; i < ps.size(); ++i) {
                Literal b = encode(ps[i]);
                if (b.is_null()) return Literal();
                acc = emit_xor(acc, b);
            }
            cache_lit(t, acc);
            return acc;
        }
        if (nm == smtlib::EQUALS && ps.size() >= 2 && ps[0]->sort()->is_bool_sort()) {
            std::vector<Literal> lits;
            lits.reserve(ps.size());
            for (Term* c : ps) {
                Literal l = encode(c);
                if (l.is_null()) return Literal();
                lits.push_back(l);
            }
            Literal p = eng->create_bool_var(t)->get_pos_lit();
            cache_lit(t, p);
            std::vector<Literal> big{p};
            for (size_t i = 0; i + 1 < lits.size(); ++i) {
                Literal a = lits[i];
                Literal b = lits[i + 1];
                Literal e = (lits.size() == 2) ? p : eng->create_bool_var(nullptr)->get_pos_lit();
                eng->add_formula_clause({e.negate(), a.negate(), b});
                eng->add_formula_clause({e.negate(), a, b.negate()});
                eng->add_formula_clause({e, a.negate(), b.negate()});
                eng->add_formula_clause({e, a, b});
                if (lits.size() > 2) {
                    eng->add_formula_clause({p.negate(), e});
                    big.push_back(e.negate());
                }
            }
            if (lits.size() > 2) eng->add_formula_clause(std::move(big));
            return p;
        }
        if (nm == smtlib::DISTINCT && ps.size() >= 2 && ps[0]->sort()->is_bool_sort()) {
            if (ps.size() >= 3) return false_lit;
            Literal a = encode(ps[0]);
            Literal b = encode(ps[1]);
            if (a.is_null() || b.is_null()) return Literal();
            Literal p = emit_xor(a, b);
            cache_lit(t, p);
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
                cache_lit(t, conj[0]);
                return conj[0];
            }
            Literal p = eng->create_bool_var(t)->get_pos_lit();
            cache_lit(t, p);
            std::vector<Literal> big{p};
            for (Literal l : conj) {
                eng->add_formula_clause({p.negate(), l});
                big.push_back(l.negate());
            }
            eng->add_formula_clause(std::move(big));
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
                    if (ta) { always_false = true; break; }
                    if (un) continue;
                    if (sp.size() != 2) return Literal();
                    pairs.push_back(std::move(sp));
                }
                if (always_false) break;
            }
            if (always_false) return false_lit;
            if (pairs.empty()) return true_lit;
            Literal p = eng->create_bool_var(t)->get_pos_lit();
            cache_lit(t, p);
            std::vector<Literal> big{p};
            for (const auto& sp : pairs) {
                Literal l0 = mk_edge_lit(sp[0]);
                Literal l1 = mk_edge_lit(sp[1]);
                Literal d = eng->create_bool_var(nullptr)->get_pos_lit();
                eng->add_formula_clause({d.negate(), l0.negate(), l1.negate()});
                eng->add_formula_clause({d, l0});
                eng->add_formula_clause({d, l1});
                eng->add_formula_clause({p.negate(), d});
                big.push_back(d.negate());
            }
            eng->add_formula_clause(std::move(big));
            return p;
        }
        return Literal();
    }

    // Asserts top-level formulas; injects unconditional unit DL bounds directly as
    // scoped axiom edges so they never allocate DlAtoms or enter CDCL search.
    bool assert_top(Term* t) {
        if (t == th.true_term()) return true;
        if (t == th.false_term()) { eng->add_formula_clause({}); return true; }
        if (t->is_annotated()) return assert_top(t->as_annot()->subterm());
        if (t->is_application()) {
            auto* app = t->as_app();
            std::string_view nm = app->function()->name();
            auto ps = app->parameters();
            if (nm == smtlib::AND) {
                for (Term* c : ps) if (!assert_top(c)) return false;
                return true;
            }
            // Fast path: unconditional DL comparison/equality -> scoped axiom edge(s).
            if ((nm == smtlib::LEQ || nm == smtlib::LT || nm == smtlib::GEQ ||
                 nm == smtlib::GT || nm == smtlib::EQUALS) && ps.size() >= 2 &&
                ps[0]->sort()->is_numeric_sort()) {
                for (size_t i = 0; i + 1 < ps.size(); ++i) {
                    std::vector<DlEdgeSpec> sp;
                    bool ta = false, un = false;
                    if (!parse_dl_atom(ps[i], ps[i + 1], nm, is_int, var_ids, id_to_var, sp, ta, un)) {
                        return false;
                    }
                    if (un) { eng->add_formula_clause({}); return true; }
                    if (ta) continue;
                    for (const auto& es : sp) {
                        if (!add_axiom_edge(es)) return true; // sets unsat_before_search_ or overflow_
                    }
                }
                return true;
            }
            // Fast path: negated unconditional strict/non-strict DL comparison -> reversed axiom edge.
            if (nm == smtlib::NOT && ps.size() == 1 && ps[0]->is_application()) {
                auto* inner = ps[0]->as_app();
                std::string_view inm = inner->function()->name();
                if (inner->num_params() == 2 && inner->param(0)->sort()->is_numeric_sort() &&
                    (inm == smtlib::LEQ || inm == smtlib::LT || inm == smtlib::GEQ || inm == smtlib::GT)) {
                    std::string_view neg_op = (inm == smtlib::LEQ) ? smtlib::GT
                                            : (inm == smtlib::LT)  ? smtlib::GEQ
                                            : (inm == smtlib::GEQ) ? smtlib::LT
                                                                   : smtlib::LEQ;
                    std::vector<DlEdgeSpec> sp;
                    bool ta = false, un = false;
                    if (!parse_dl_atom(inner->param(0), inner->param(1), neg_op, is_int, var_ids, id_to_var, sp, ta, un)) {
                        return false;
                    }
                    if (un) { eng->add_formula_clause({}); return true; }
                    if (ta) return true;
                    for (const auto& es : sp) {
                        if (!add_axiom_edge(es)) return true;
                    }
                    return true;
                }
            }
            if (nm == smtlib::OR) {
                std::vector<Literal> cl;
                cl.reserve(ps.size());
                for (Term* c : ps) {
                    Literal l = encode(c);
                    if (l.is_null()) return false;
                    cl.push_back(l);
                }
                eng->add_formula_clause(std::move(cl));
                return true;
            }
        }
        Literal l = encode(t);
        if (l.is_null()) return false;
        eng->add_formula_clause({l});
        return true;
    }
};

DiffLogicSolver::DiffLogicSolver(Theory& th, LogProxy& logger, TerminationRequest* term_req)
    : th_(th), logger_(logger), term_req_(term_req) {}

DiffLogicSolver::~DiffLogicSolver() = default;

bool DiffLogicSolver::can_handle(const Theory& th) {
    if (!th.has_logic()) return false;
    const std::string& name = th.logic().name();
    return name == "QF_IDL" || name == "QF_RDL";
}

bool DiffLogicSolver::should_use_fw(bool is_int, size_t num_vars, size_t num_atoms, size_t num_eqs) noexcept {
    if (is_int) {
        // Helix's IdlFW exploits total unimodularity directly and outperforms LinArSolve
        // across the full <= kMaxIdlDim range (even on sparse/equality-heavy QF_IDL).
        return num_vars + 1 <= kMaxIdlDim;
    }
    if (num_vars + 1 > kMaxRdlDim) return false;
    // Calibrated from Yices2's create_auto_rdl_solver + Helix benchmarks:
    //   - small graphs (<= 200 vars) or no-equality scheduling problems -> FW
    //   - medium/large sparse graphs with equalities -> LinArSolve (Simplex, 2x-23x faster)
    //   - medium dense graphs (200 < V < 1000, atom_density >= 7.0) -> FW (4x-6x faster)
    if (num_vars <= 200 || num_eqs == 0) return true;
    if (num_vars >= 1000) return false;
    return num_atoms >= 7 * num_vars;
}

void DiffLogicSolver::push() {
    if (impl_) impl_->push();
}

void DiffLogicSolver::pop(uint32_t levels) {
    if (!impl_) return;
    for (uint32_t i = 0; i < levels; ++i) {
        if (impl_->synced_marks.empty()) {
            reset();
            return;
        }
        impl_->pop();
    }
    model_vals_.clear();
    bool_vals_.clear();
    unsat_assumptions_.clear();
}

void DiffLogicSolver::reset() {
    impl_.reset();
    model_vals_.clear();
    bool_vals_.clear();
    unsat_assumptions_.clear();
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
        if (fn->is_defined()) return evaluate(expand_definitions(th_, t));
        if (fn->is_uninterpreted()) {
            return t->sort()->is_bool_sort() ? static_cast<Term*>(th_.false_term())
                                             : static_cast<Term*>(th_.constant(Rational::zero(), t->sort()));
        }
        std::string_view nm = fn->name();
        auto ps = app->parameters();
        if (nm == smtlib::ITE && ps.size() == 3) {
            return evaluate(ps[0]) == th_.true_term() ? evaluate(ps[1]) : evaluate(ps[2]);
        }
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
        if (pb::is_pb_op(nm)) {
            std::vector<uint8_t> vals;
            vals.reserve(ps.size());
            for (Term* p : ps) vals.push_back(evaluate(p) == th_.true_term() ? 1u : 0u);
            return pb::eval_pb(nm, fn->indices(), vals) ? th_.true_term() : th_.false_term();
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
                if (!va || !vb || !va->is_constant() || !vb->is_constant()) return th_.false_term();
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
    return t->sort()->is_bool_sort() ? static_cast<Term*>(th_.false_term())
                                     : static_cast<Term*>(th_.constant(Rational::zero(), t->sort()));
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
    return solve(assertions, {}, {}, is_int);
}

DlResult DiffLogicSolver::solve(std::span<Term* const> assertions,
                                std::span<const size_t> assertion_marks,
                                std::span<Term* const> assumptions,
                                bool is_int) {
    model_vals_.clear();
    bool_vals_.clear();
    unsat_assumptions_.clear();
    is_int_ = is_int;

    if (assertions.empty() && assumptions.empty()) return DlResult::SAT;

    // Verify incremental lockstep; rebuild cleanly if out of sync or switching IDL/RDL.
    bool can_reuse = impl_ && impl_->is_int == is_int &&
                     impl_->synced_marks.size() == assertion_marks.size() &&
                     impl_->synced_assertions.size() <= assertions.size();
    if (can_reuse) {
        for (size_t i = 0; i < assertion_marks.size(); ++i) {
            if (impl_->synced_marks[i] != assertion_marks[i]) { can_reuse = false; break; }
        }
    }
    if (can_reuse) {
        for (size_t i = 0; i < impl_->synced_assertions.size(); ++i) {
            if (impl_->synced_assertions[i] != assertions[i]) { can_reuse = false; break; }
        }
    }
    if (!can_reuse) {
        impl_ = std::make_unique<Impl>(th_, logger_, term_req_, is_int);
    }

    impl_->eng->set_completeness(DPLLEngine::COMPLETE);
    impl_->eng->set_random_seed(random_seed_);
    impl_->eng->set_resource_limit(resource_limit_);
    impl_->eng->set_theory_aware_branching(theory_aware_branching_);
    impl_->eng->backtrack_all();
    impl_->eng->clear_assumptions();
    impl_->eng->clear_preferred_literals();
    impl_->assump_lit_to_term.clear();
    impl_->assump_orig_indices.clear();

    auto normalize_term = [&](Term* raw) -> Term* {
        Term* t = strip_annotations(raw);
        if (!t) return nullptr;
        t = formula_unlet(t);
        if (!t) return nullptr;
        t = expand_definitions(th_, t);
        if (!t) return nullptr;
        t = formula_unlet(t);
        if (!t) return nullptr;
        return strip_annotations(t);
    };

    // Sync only newly added assertions, validating & registering variables per scope
    // on rebuild so var_marks accurately tracks every scope's introduced vertices.
    const size_t start_idx = impl_->synced_assertions.size();
    const bool rebuild_scopes = (start_idx == 0 && impl_->synced_marks.empty() && !assertion_marks.empty());
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
    auto check_fw_profile = [&](size_t extra_atoms, size_t extra_eqs) -> bool {
        const size_t nvars = impl_->id_to_var.size() > 0 ? (impl_->id_to_var.size() - 1) : 0;
        return should_use_fw(is_int, nvars, impl_->profile_atoms + extra_atoms, impl_->profile_eqs + extra_eqs);
    };
    if (rebuild_scopes) {
        size_t pos = 0;
        for (size_t lvl = 0; lvl <= assertion_marks.size(); ++lvl) {
            size_t end = (lvl < assertion_marks.size()) ? assertion_marks[lvl] : assertions.size();
            std::vector<Term*> lvl_work;
            lvl_work.reserve(end - pos);
            Impl::ProfileStats st;
            for (size_t i = pos; i < end; ++i) {
                Term* t = normalize_term(assertions[i]);
                if (!t || !impl_->validate_term(t, vis, st)) { reset(); return DlResult::UNSUPPORTED; }
                lvl_work.push_back(t);
            }
            impl_->profile_atoms += st.num_atoms;
            impl_->profile_eqs += st.num_eqs;
            if (!check_fw_profile(0, 0)) { reset(); return DlResult::UNSUPPORTED; }
            impl_->ensure_matrix_dim();
            if (impl_->overflowed()) { reset(); return DlResult::UNSUPPORTED; }
            for (size_t j = 0; j < lvl_work.size(); ++j) {
                if (!impl_->unsat_before_search()) {
                    if (!impl_->assert_top(lvl_work[j])) { reset(); return DlResult::UNSUPPORTED; }
                    if (impl_->overflowed()) { reset(); return DlResult::UNSUPPORTED; }
                }
                impl_->synced_assertions.push_back(assertions[pos + j]);
            }
            pos = end;
            if (lvl < assertion_marks.size()) {
                impl_->push();
            }
        }
    } else {
        std::vector<Term*> new_work;
        new_work.reserve(assertions.size() - start_idx);
        Impl::ProfileStats st;
        for (size_t i = start_idx; i < assertions.size(); ++i) {
            Term* t = normalize_term(assertions[i]);
            if (!t || !impl_->validate_term(t, vis, st)) { reset(); return DlResult::UNSUPPORTED; }
            new_work.push_back(t);
        }
        impl_->profile_atoms += st.num_atoms;
        impl_->profile_eqs += st.num_eqs;
        if (!check_fw_profile(0, 0)) { reset(); return DlResult::UNSUPPORTED; }
        impl_->ensure_matrix_dim();
        if (impl_->overflowed()) { reset(); return DlResult::UNSUPPORTED; }
        for (size_t j = 0; j < new_work.size(); ++j) {
            if (!impl_->unsat_before_search()) {
                if (!impl_->assert_top(new_work[j])) { reset(); return DlResult::UNSUPPORTED; }
                if (impl_->overflowed()) { reset(); return DlResult::UNSUPPORTED; }
            }
            impl_->synced_assertions.push_back(assertions[start_idx + j]);
        }
    }

    std::vector<Term*> assump_work;
    assump_work.reserve(assumptions.size());
    Impl::ProfileStats assump_st;
    for (Term* a : assumptions) {
        Term* t = normalize_term(a);
        if (!t || !impl_->validate_term(t, vis, assump_st)) { reset(); return DlResult::UNSUPPORTED; }
        assump_work.push_back(t);
    }
    if (!check_fw_profile(assump_st.num_atoms, assump_st.num_eqs)) { reset(); return DlResult::UNSUPPORTED; }
    impl_->ensure_matrix_dim();
    if (impl_->overflowed()) { reset(); return DlResult::UNSUPPORTED; }
    if (impl_->unsat_before_search()) {
        return DlResult::UNSAT;
    }

    if (!assump_work.empty()) {
        std::vector<Literal> alits;
        alits.reserve(assump_work.size());
        for (size_t i = 0; i < assump_work.size(); ++i) {
            Literal al = impl_->encode(assump_work[i]);
            if (al.is_null()) { reset(); return DlResult::UNSUPPORTED; }
            if (al == impl_->true_lit) continue; // tautology can never be part of unsat assumptions
            alits.push_back(al);
            impl_->assump_lit_to_term[al] = assumptions[i];
            impl_->assump_orig_indices.push_back(static_cast<uint32_t>(i));
        }
        if (!alits.empty()) impl_->eng->set_assumptions(std::move(alits));
    }

    if (!preferred_terms_.empty()) {
        std::vector<Literal> plits;
        plits.reserve(preferred_terms_.size());
        for (Term* raw_p : preferred_terms_) {
            Term* t = normalize_term(raw_p);
            if (!t) continue;
            const size_t saved_vars = impl_->id_to_var.size();
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> pvis;
            Impl::ProfileStats pst;
            if (!impl_->validate_term(t, pvis, pst)) {
                while (impl_->id_to_var.size() > saved_vars) {
                    impl_->var_ids.erase(impl_->id_to_var.back());
                    impl_->id_to_var.pop_back();
                }
                continue;
            }
            impl_->ensure_matrix_dim();
            if (impl_->overflowed()) {
                reset();
                return DlResult::UNSUPPORTED;
            }
            Literal pl = impl_->encode(t);
            if (!pl.is_null() && pl != impl_->true_lit && pl != impl_->false_lit) {
                plits.push_back(pl);
            }
        }
        if (!plits.empty()) {
            impl_->eng->set_preferred_literals(std::move(plits));
        }
    }

    bool sat = impl_->eng->solve();
    if (impl_->overflowed()) {
        reset();
        return DlResult::UNSUPPORTED;
    }
    if (!sat) {
        if (!assumptions.empty()) {
            for (Literal l : impl_->eng->get_unsat_assumptions()) {
                if (auto it = impl_->assump_lit_to_term.find(l); it != impl_->assump_lit_to_term.end()) {
                    unsat_assumptions_.push_back(it->second);
                } else {
                    unsat_assumptions_.push_back(l.get_smt_formula(th_));
                }
            }
        }
        return DlResult::UNSAT;
    }
    if (impl_->eng->get_completeness() != DPLLEngine::COMPLETE) {
        return DlResult::UNKNOWN;
    }

    const uint32_t dim = static_cast<uint32_t>(impl_->id_to_var.size());
    if (is_int) {
        std::vector<int64_t> pot;
        if (!impl_->idl_th->extract_potentials(pot)) { reset(); return DlResult::UNSUPPORTED; }
        const int64_t shift = pot[0];
        for (uint32_t v = 1; v < dim; ++v) {
            int64_t shifted = 0;
            if (__builtin_sub_overflow(pot[v], shift, &shifted)) { reset(); return DlResult::UNSUPPORTED; }
            model_vals_[impl_->id_to_var[v]] = Rational::value_of(shifted, 1);
        }
    } else {
        std::vector<Rational> pot;
        if (!impl_->rdl_th->extract_potentials(pot)) { reset(); return DlResult::UNSUPPORTED; }
        const Rational shift = pot[0];
        for (uint32_t v = 1; v < dim; ++v) {
            model_vals_[impl_->id_to_var[v]] = pot[v].sub(shift);
        }
    }
    for (const auto& [term, lit] : impl_->lit_cache) {
        if (term && term->is_application() && term->as_app()->num_params() == 0 &&
            term->as_app()->function()->is_uninterpreted() && term->sort()->is_bool_sort()) {
            bool_vals_[term] = impl_->eng->is_true(lit);
        }
    }
    return DlResult::SAT;
}

namespace {

std::optional<Rational> dl_extract_ground_rational(Term* t, int depth = 0) {
    if (!t || depth > 16) return std::nullopt;
    t = strip_annotations(t);
    if (t->is_constant()) {
        auto* ct = t->as_const();
        if (ct->is_numeral() || ct->is_decimal() ||
            ct->const_kind() == ConstantKind::RationalVal) {
            return ct->rational();
        }
        return std::nullopt;
    }
    if (!t->is_application()) return std::nullopt;
    auto* app = t->as_app();
    const std::string_view nm = app->function()->name();
    if (nm == smtlib::MINUS && app->num_params() == 1) {
        if (auto r = dl_extract_ground_rational(app->param(0), depth + 1)) {
            return r->negate();
        }
        return std::nullopt;
    }
    if (nm == smtlib::DIVIDE && app->num_params() == 2) {
        auto r0 = dl_extract_ground_rational(app->param(0), depth + 1);
        auto r1 = dl_extract_ground_rational(app->param(1), depth + 1);
        if (r0 && r1 && !r1->is_zero()) return r0->div(*r1);
        return std::nullopt;
    }
    return std::nullopt;
}

} // namespace

DlConsequenceStatus DiffLogicSolver::run_consequences(
    std::span<Term* const> canon_vars,
    std::span<Term* const> orig_vars,
    std::span<Term* const> ref_vals,
    std::vector<DlConsequence>& out_fixed,
    uint32_t chunk_size) {

    out_fixed.clear();
    if (canon_vars.empty()) return DlConsequenceStatus::Done;
    if (canon_vars.size() != orig_vars.size() || canon_vars.size() != ref_vals.size()) {
        return DlConsequenceStatus::Unsupported;
    }
    if (!impl_ || impl_->overflowed() || impl_->unsat_before_search() ||
        !impl_->eng || impl_->eng->is_unsat()) {
        return DlConsequenceStatus::Unsupported;
    }

    const bool is_int = impl_->is_int;

    // 1. Build candidate list while performing O(1) initial SAT model pruning:
    //    - Absent variables have zero constraints -> guaranteed unfixed.
    //    - Numeric variables whose FW interval [-M[0,u], M[u,0]] != {ref_val} in the
    //      current complete SAT state have a concrete model witness != ref_val -> unfixed!
    std::vector<DPLLEngine::ConsequenceCandidate> cands;
    cands.reserve(canon_vars.size());
    for (size_t i = 0; i < canon_vars.size(); ++i) {
        Term* cv = strip_annotations(canon_vars[i]);
        Term* rv_term = strip_annotations(ref_vals[i]);
        if (!cv || !rv_term) continue;

        const bool is_bool = cv->sort()->real_sort()->is_bool_sort();
        if (is_bool) {
            auto it = impl_->lit_cache.find(cv);
            if (it == impl_->lit_cache.end()) continue; // unconstrained Bool -> unfixed
            Literal bl = it->second;
            if (bl.is_null() || impl_->eng->is_undecided(bl)) continue;
            DPLLEngine::ConsequenceCandidate cc;
            cc.canon_var = cv;
            cc.orig_var = orig_vars[i];
            cc.ref_val = rv_term;
            cc.is_bool = true;
            cc.bool_lit = bl;
            cc.diseq_lit = (rv_term == th_.true_term()) ? bl.negate() : bl;
            cands.push_back(std::move(cc));
        } else {
            auto vit = impl_->var_ids.find(cv);
            if (vit == impl_->var_ids.end()) continue; // unconstrained numeric var -> unfixed
            const uint32_t u = vit->second;
            auto rv = dl_extract_ground_rational(rv_term);
            if (!rv.has_value()) continue;
            if (is_int) {
                if (rv->is_small() && rv->is_integral() &&
                    rv->small_num() != std::numeric_limits<int64_t>::min()) {
                    if (impl_->idl_th->can_differ_from_const(u, rv->small_num())) {
                        continue; // Proven unfixed in O(1) from initial SAT FW matrix!
                    }
                }
            } else {
                if (impl_->rdl_th->can_differ_from_const(u, *rv)) {
                    continue; // Proven unfixed in O(1) from initial SAT FW matrix!
                }
            }
            DPLLEngine::ConsequenceCandidate cc;
            cc.canon_var = cv;
            cc.orig_var = orig_vars[i];
            cc.ref_val = rv_term;
            cc.is_bool = false;
            cands.push_back(std::move(cc));
        }
    }

    if (cands.empty()) {
        return DlConsequenceStatus::Done;
    }

    // 2. Wire white-box callbacks directly into the internal DPLLEngine + IdlFW/RdlFW matrix.
    DPLLEngine::ConsequenceCallbacks cbs;

    cbs.mk_diseq_lit = [&](Term* var, Term* val, bool& out_always_true) -> Literal {
        out_always_true = false;
        auto vit = impl_->var_ids.find(var);
        if (vit == impl_->var_ids.end()) return Literal();
        auto rv = dl_extract_ground_rational(val);
        if (!rv.has_value()) return Literal();
        if (is_int && (!rv->is_small() || !rv->is_integral() ||
                       rv->small_num() == std::numeric_limits<int64_t>::min())) {
            impl_->idl_th->set_overflow();
            return Literal();
        }
        Term* eq_t = th_.mk_eq(var, val);
        if (auto it = impl_->lit_cache.find(eq_t); it != impl_->lit_cache.end()) {
            Literal el = it->second;
            if (el == impl_->true_lit) {
                out_always_true = true;
                return Literal();
            }
            if (el == impl_->false_lit) return Literal();
            return el.negate();
        }
        const uint32_t u = vit->second;
        Literal l_le = impl_->mk_edge_lit(DlEdgeSpec{u, 0, *rv, 0});
        Literal l_ge = impl_->mk_edge_lit(DlEdgeSpec{0, u, rv->negate(), 0});
        Literal p = impl_->eng->create_bool_var(eq_t)->get_pos_lit();
        impl_->cache_lit(eq_t, p);
        impl_->eng->add_formula_clause({p.negate(), l_le});
        impl_->eng->add_formula_clause({p.negate(), l_ge});
        impl_->eng->add_formula_clause({p, l_le.negate(), l_ge.negate()});
        if (is_int) impl_->idl_th->trigger_scan_propagations();
        else impl_->rdl_th->trigger_scan_propagations();
        return p.negate();
    };

    cbs.cc_check_and_explain_eq = [&](Term* var, Term* val, std::vector<Literal>& out_reasons) -> bool {
        auto vit = impl_->var_ids.find(var);
        if (vit == impl_->var_ids.end()) return false;
        auto rv = dl_extract_ground_rational(val);
        if (!rv.has_value()) return false;
        if (is_int) {
            if (!rv->is_small() || !rv->is_integral() ||
                rv->small_num() == std::numeric_limits<int64_t>::min()) {
                return false;
            }
            return impl_->idl_th->explain_eq_const(vit->second, rv->small_num(), out_reasons);
        }
        return impl_->rdl_th->explain_eq_const(vit->second, *rv, out_reasons);
    };

    cbs.cc_is_definitely_diseq = [&](Term* var, Term* val) -> bool {
        auto vit = impl_->var_ids.find(var);
        if (vit == impl_->var_ids.end()) return true;
        auto rv = dl_extract_ground_rational(val);
        if (!rv.has_value()) return false;
        if (is_int) {
            if (!rv->is_small() || !rv->is_integral() ||
                rv->small_num() == std::numeric_limits<int64_t>::min()) {
                return false;
            }
            return impl_->idl_th->can_differ_from_const(vit->second, rv->small_num());
        }
        return impl_->rdl_th->can_differ_from_const(vit->second, *rv);
    };

    cbs.values_equal = [](Term* a, Term* b) -> bool {
        a = strip_annotations(a);
        b = strip_annotations(b);
        if (a == b) return true;
        auto ra = dl_extract_ground_rational(a);
        auto rb = dl_extract_ground_rational(b);
        return ra.has_value() && rb.has_value() && *ra == *rb;
    };

    std::vector<DPLLEngine::FixedConsequence> raw_fixed;
    auto status = impl_->eng->run_consequences(cands, cbs, raw_fixed, chunk_size);

    if (impl_->overflowed()) {
        reset();
        return DlConsequenceStatus::Unsupported;
    }

    if (status == DPLLEngine::ConsequenceStatus::Done) {
        out_fixed.reserve(raw_fixed.size());
        for (auto& fc : raw_fixed) {
            DlConsequence dc;
            dc.orig_var = fc.orig_var;
            dc.ref_val = fc.ref_val;
            dc.is_bool = fc.is_bool;
            dc.assump_indices.reserve(fc.assump_indices.size());
            for (uint32_t idx : fc.assump_indices) {
                if (idx < impl_->assump_orig_indices.size()) {
                    dc.assump_indices.push_back(impl_->assump_orig_indices[idx]);
                }
            }
            std::sort(dc.assump_indices.begin(), dc.assump_indices.end());
            dc.assump_indices.erase(
                std::unique(dc.assump_indices.begin(), dc.assump_indices.end()),
                dc.assump_indices.end());
            out_fixed.push_back(std::move(dc));
        }
        return DlConsequenceStatus::Done;
    }

    if (impl_->eng->is_termination_requested()) {
        return DlConsequenceStatus::Aborted;
    }
    return DlConsequenceStatus::Unsupported;
}

} // namespace helix::dl
