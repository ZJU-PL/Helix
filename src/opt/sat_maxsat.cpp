#include "opt/sat_maxsat.hpp"
#include "logic/pb_utils.hpp"
#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "opt/lp_relaxation.hpp"
#include "sat/sat_solver_factory.hpp"
#include "util/logger.hpp"

#include <algorithm>
#include <chrono>
#include <cmath>
#include <memory>
#include <random>
#include <sstream>
#include <unordered_map>
#include <unordered_set>

namespace helix::opt {

namespace {

bool is_pure_prop_term(const Term* root) {
    if (!root) return true;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    uint32_t def_expansions = 0;
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (!t->sort() || !t->sort()->real_sort()->is_bool_sort()) return false;
        if (t->is_quantified() || t->is_lambda() || t->is_match() || t->is_constant()) return false;
        if (t->is_variable()) continue;
        if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) {
                if (!v || !v->sort()->real_sort()->is_bool_sort()) return false;
                stk.push_back(v);
            }
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_application()) {
            const auto* app = t->as_app();
            const FunctionSymbol* fn = app->function();
            if (fn->is_defined() && fn->definition()) {
                if (++def_expansions > 256) return false;
                for (Term* p : app->parameters()) stk.push_back(p);
                stk.push_back(fn->definition());
                continue;
            }
            if (fn->is_uninterpreted()) {
                if (app->num_params() != 0) return false;
                continue;
            }
            std::string_view nm = fn->name();
            if (nm == "true" || nm == "false") continue;
            if (nm == smtlib::NOT || nm == smtlib::AND || nm == smtlib::OR ||
                nm == smtlib::IMPLIES || nm == smtlib::XOR ||
                nm == smtlib::EQUALS || nm == smtlib::DISTINCT || nm == smtlib::ITE ||
                pb::is_pb_op(nm)) {
                for (Term* p : app->parameters()) stk.push_back(p);
                continue;
            }
            return false;
        }
    }
    return true;
}

struct DeadlineState {
    bool has_deadline = false;
    std::chrono::steady_clock::time_point deadline;
    bool timed_out = false;

    explicit DeadlineState(int64_t timeout_ms) {
        if (timeout_ms > 0) {
            has_deadline = true;
            deadline = std::chrono::steady_clock::now() + std::chrono::milliseconds(timeout_ms);
        }
    }

    bool expired() {
        if (!has_deadline) return false;
        if (timed_out) return true;
        if (std::chrono::steady_clock::now() >= deadline) {
            timed_out = true;
            return true;
        }
        return false;
    }

    static int terminate_cb(void* st) {
        return static_cast<DeadlineState*>(st)->expired() ? 1 : 0;
    }
};

// Lazy balanced binary-tree Totalizer directly over SAT literals (`int32_t`).
struct SatTotalizer {
    struct Node {
        std::unique_ptr<Node> left;
        std::unique_ptr<Node> right;
        std::vector<int32_t> outputs; // outputs[j] = "at least j+1 inputs are TRUE"
        size_t num_inputs = 0;
        size_t emitted_bound = 0;
        std::unordered_set<uint64_t> emitted_pairs;
    };

    SatSolver& sat;
    std::unique_ptr<Node> root;

    SatTotalizer(SatSolver& s, const std::vector<int32_t>& inputs) : sat(s) {
        if (!inputs.empty()) {
            root = build(inputs, 0, inputs.size());
        }
    }

    size_t size() const noexcept { return root ? root->num_inputs : 0; }

    int32_t output(size_t idx) {
        ensure_bound(idx + 1);
        return root->outputs[idx];
    }

    void ensure_bound(size_t bound) {
        if (!root) return;
        increase_node(root.get(), std::min(bound, root->num_inputs));
    }

private:
    std::unique_ptr<Node> build(const std::vector<int32_t>& inputs, size_t lo, size_t hi) {
        auto n = std::make_unique<Node>();
        size_t len = hi - lo;
        n->num_inputs = len;
        if (len == 1) {
            n->outputs.push_back(inputs[lo]);
            n->emitted_bound = 1;
            return n;
        }
        size_t mid = lo + len / 2;
        n->left = build(inputs, lo, mid);
        n->right = build(inputs, mid, hi);
        return n;
    }

    void increase_node(Node* n, size_t bound) {
        if (!n || bound <= n->emitted_bound || n->num_inputs <= 1) return;
        size_t target = std::min(bound, n->num_inputs);
        while (n->outputs.size() < target) {
            n->outputs.push_back(sat.new_var());
        }
        size_t l_max = std::min(n->left->num_inputs, target);
        size_t r_max = std::min(n->right->num_inputs, target);
        increase_node(n->left.get(), l_max);
        increase_node(n->right.get(), r_max);

        for (size_t a = 0; a <= l_max; ++a) {
            for (size_t b = 0; b <= r_max; ++b) {
                size_t sum = a + b;
                if (sum == 0 || sum > target) continue;
                uint64_t key = (static_cast<uint64_t>(a) << 32) | static_cast<uint64_t>(b);
                if (!n->emitted_pairs.insert(key).second) continue;
                int32_t out_lit = n->outputs[sum - 1];
                if (a > 0 && b == 0) {
                    sat.add_clause({-n->left->outputs[a - 1], out_lit});
                } else if (a == 0 && b > 0) {
                    sat.add_clause({-n->right->outputs[b - 1], out_lit});
                } else {
                    sat.add_clause({-n->left->outputs[a - 1], -n->right->outputs[b - 1], out_lit});
                }
            }
        }
        n->emitted_bound = target;
    }
};

// Tseitin CNF + native PB-to-SAT encoder over `SatSolver`.
class SatCnfEncoder {
public:
    SatCnfEncoder(Theory& th, SatSolver& sat, bool record_clauses)
        : th_(th), sat_(sat), record_clauses_(record_clauses) {
        true_lit_ = sat_.new_var();
        false_lit_ = -true_lit_;
        emit_clause({true_lit_});
    }

    int32_t true_lit() const noexcept { return true_lit_; }
    int32_t false_lit() const noexcept { return false_lit_; }

    void emit_clause(std::initializer_list<int32_t> lits) {
        sat_.add_clause(lits);
        if (record_clauses_) {
            hard_clauses_.emplace_back(lits.begin(), lits.end());
        }
        if (lits.size() == 2) {
            auto it = lits.begin();
            int32_t a = *it++;
            int32_t b = *it;
            binary_clauses_.emplace_back(a, b);
        }
    }

    void emit_clause_vec(const std::vector<int32_t>& lits) {
        sat_.add_clause(lits);
        if (record_clauses_) {
            hard_clauses_.push_back(lits);
        }
        if (lits.size() == 2) {
            binary_clauses_.emplace_back(lits[0], lits[1]);
        }
    }

    int32_t var_for_fun(FunctionSymbol* fn) {
        auto it = fun_to_var_.find(fn);
        if (it != fun_to_var_.end()) return it->second;
        int32_t v = sat_.new_var();
        fun_to_var_.emplace(fn, v);
        var_funs_.emplace_back(fn, v);
        return v;
    }

    int32_t lookup_var(FunctionSymbol* fn) const {
        auto it = fun_to_var_.find(fn);
        return it == fun_to_var_.end() ? 0 : it->second;
    }

    int32_t mk_and(int32_t a, int32_t b) {
        if (a == false_lit_ || b == false_lit_ || a == -b) return false_lit_;
        if (a == true_lit_) return b;
        if (b == true_lit_ || a == b) return a;
        int32_t g = sat_.new_var();
        emit_clause({-g, a});
        emit_clause({-g, b});
        emit_clause({g, -a, -b});
        return g;
    }

    int32_t mk_or(int32_t a, int32_t b) {
        if (a == true_lit_ || b == true_lit_ || a == -b) return true_lit_;
        if (a == false_lit_) return b;
        if (b == false_lit_ || a == b) return a;
        int32_t g = sat_.new_var();
        emit_clause({g, -a});
        emit_clause({g, -b});
        emit_clause({-g, a, b});
        return g;
    }

    int32_t mk_xor(int32_t a, int32_t b) {
        if (a == false_lit_) return b;
        if (b == false_lit_) return a;
        if (a == true_lit_) return -b;
        if (b == true_lit_) return -a;
        if (a == b) return false_lit_;
        if (a == -b) return true_lit_;
        int32_t g = sat_.new_var();
        emit_clause({-g, -a, -b});
        emit_clause({-g, a, b});
        emit_clause({g, -a, b});
        emit_clause({g, a, -b});
        return g;
    }

    int32_t mk_maj(int32_t a, int32_t b, int32_t c) {
        if (a == false_lit_) return mk_and(b, c);
        if (b == false_lit_) return mk_and(a, c);
        if (c == false_lit_) return mk_and(a, b);
        if (a == true_lit_) return mk_or(b, c);
        if (b == true_lit_) return mk_or(a, c);
        if (c == true_lit_) return mk_or(a, b);
        if (a == b) return a;
        if (a == c) return a;
        if (b == c) return b;
        if (a == -b) return c;
        if (a == -c) return b;
        if (b == -c) return a;
        int32_t g = sat_.new_var();
        emit_clause({-a, -b, g});
        emit_clause({-a, -c, g});
        emit_clause({-b, -c, g});
        emit_clause({a, b, -g});
        emit_clause({a, c, -g});
        emit_clause({b, c, -g});
        return g;
    }

    int32_t mk_ite(int32_t c, int32_t t, int32_t e) {
        if (c == true_lit_) return t;
        if (c == false_lit_) return e;
        if (t == e) return t;
        if (t == true_lit_) return mk_or(c, e);
        if (t == false_lit_) return mk_and(-c, e);
        if (e == true_lit_) return mk_or(-c, t);
        if (e == false_lit_) return mk_and(c, t);
        int32_t g = sat_.new_var();
        emit_clause({-c, -t, g});
        emit_clause({-c, t, -g});
        emit_clause({c, -e, g});
        emit_clause({c, e, -g});
        emit_clause({-t, -e, g});
        emit_clause({t, e, -g});
        return g;
    }

    int32_t mk_and_vec(const std::vector<int32_t>& lits) {
        std::vector<int32_t> clean;
        clean.reserve(lits.size());
        for (int32_t l : lits) {
            if (l == false_lit_) return false_lit_;
            if (l == true_lit_) continue;
            clean.push_back(l);
        }
        if (clean.empty()) return true_lit_;
        if (clean.size() == 1) return clean[0];
        int32_t g = sat_.new_var();
        std::vector<int32_t> big;
        big.reserve(clean.size() + 1);
        big.push_back(g);
        for (int32_t l : clean) {
            emit_clause({-g, l});
            big.push_back(-l);
        }
        emit_clause_vec(big);
        return g;
    }

    int32_t mk_or_vec(const std::vector<int32_t>& lits) {
        std::vector<int32_t> clean;
        clean.reserve(lits.size());
        for (int32_t l : lits) {
            if (l == true_lit_) return true_lit_;
            if (l == false_lit_) continue;
            clean.push_back(l);
        }
        if (clean.empty()) return false_lit_;
        if (clean.size() == 1) return clean[0];
        int32_t g = sat_.new_var();
        std::vector<int32_t> big;
        big.reserve(clean.size() + 1);
        big.push_back(-g);
        for (int32_t l : clean) {
            emit_clause({g, -l});
            big.push_back(l);
        }
        emit_clause_vec(big);
        return g;
    }

    // Exact bidirectional binary-adder encoding of `sum_i w_i * l_i <= rhs` (all w_i > 0).
    int32_t encode_pb_le_bidir(const std::vector<int32_t>& lits,
                               const std::vector<BigInt>& weights,
                               const BigInt& rhs,
                               const BigInt& total_weight) {
        if (rhs.is_negative()) return false_lit_;
        if (total_weight <= rhs) return true_lit_;
        if (rhs.is_zero()) {
            std::vector<int32_t> negs;
            negs.reserve(lits.size());
            for (int32_t l : lits) negs.push_back(-l);
            return mk_and_vec(negs);
        }

        struct SumNode {
            std::vector<int32_t> bits;
            BigInt max_val;
        };

        std::vector<SumNode> cur;
        cur.reserve(lits.size());
        for (size_t i = 0; i < lits.size(); ++i) {
            if (weights[i].is_zero()) continue;
            uint32_t bw = static_cast<uint32_t>(std::max<size_t>(1, weights[i].bit_length()));
            SumNode nd;
            nd.max_val = weights[i];
            nd.bits.assign(bw, false_lit_);
            for (uint32_t b = 0; b < bw; ++b) {
                if (weights[i].test_bit(b)) nd.bits[b] = lits[i];
            }
            cur.push_back(std::move(nd));
        }
        if (cur.empty()) return true_lit_;

        while (cur.size() > 1) {
            std::vector<SumNode> next;
            next.reserve((cur.size() + 1) / 2);
            for (size_t i = 0; i < cur.size(); i += 2) {
                if (i + 1 >= cur.size()) {
                    next.push_back(std::move(cur[i]));
                    continue;
                }
                const auto& A = cur[i];
                const auto& B = cur[i + 1];
                BigInt mval = A.max_val + B.max_val;
                uint32_t out_w = static_cast<uint32_t>(std::max<size_t>(1, mval.bit_length()));
                SumNode res;
                res.max_val = std::move(mval);
                res.bits.resize(out_w, false_lit_);
                int32_t carry = false_lit_;
                for (uint32_t b = 0; b < out_w; ++b) {
                    int32_t ab = b < A.bits.size() ? A.bits[b] : false_lit_;
                    int32_t bb = b < B.bits.size() ? B.bits[b] : false_lit_;
                    int32_t t = mk_xor(ab, bb);
                    res.bits[b] = mk_xor(t, carry);
                    if (b + 1 < out_w) {
                        carry = mk_maj(ab, bb, carry);
                    }
                }
                next.push_back(std::move(res));
            }
            cur = std::move(next);
        }

        const auto& sum_bits = cur[0].bits;
        // Exact comparator `sum_bits <= rhs` (with `rhs < total_weight <= 2^{w}-1`).
        int32_t le = true_lit_;
        for (size_t b = 0; b < sum_bits.size(); ++b) {
            if (rhs.test_bit(b)) {
                le = mk_or(-sum_bits[b], le);
            } else {
                le = mk_and(-sum_bits[b], le);
            }
        }
        return le;
    }

    // Assert a PB `<=` inequality directly at top level (can use compact one-way encodings!).
    void assert_pb_le_top(const std::vector<int32_t>& lits,
                          const std::vector<BigInt>& weights,
                          const BigInt& rhs,
                          const BigInt& total_weight,
                          bool unit_weights) {
        if (rhs.is_negative()) {
            emit_clause({});
            return;
        }
        if (total_weight <= rhs) return;
        if (rhs.is_zero()) {
            for (int32_t l : lits) emit_clause({-l});
            return;
        }
        if (unit_weights && rhs.is_one()) {
            if (lits.size() <= 6) {
                for (size_t i = 0; i < lits.size(); ++i) {
                    for (size_t j = i + 1; j < lits.size(); ++j) {
                        emit_clause({-lits[i], -lits[j]});
                    }
                }
            } else {
                // Sinz sequential counter for at-most-1 (3n - 4 clauses, arc-consistent!).
                std::vector<int32_t> s(lits.size() - 1);
                for (auto& v : s) v = sat_.new_var();
                emit_clause({-lits[0], s[0]});
                for (size_t i = 1; i + 1 < lits.size(); ++i) {
                    emit_clause({-lits[i], s[i]});
                    emit_clause({-s[i - 1], s[i]});
                    emit_clause({-lits[i], -s[i - 1]});
                }
                emit_clause({-lits.back(), -s.back()});
                // Also record syntactic mutex clique for mutex preprocessing!
                syntactic_mutexes_.push_back(lits);
            }
            return;
        }
        if (unit_weights && !record_clauses_ && rhs <= BigInt(64) && lits.size() <= 256) {
            size_t k = static_cast<size_t>(rhs.to_i64());
            SatTotalizer tot(sat_, lits);
            int32_t over = tot.output(k); // sum >= k + 1
            emit_clause({-over});
            return;
        }
        // Record pairwise mutexes for weighted PB where w_i + w_j > rhs.
        if (lits.size() <= 64) {
            for (size_t i = 0; i < lits.size(); ++i) {
                for (size_t j = i + 1; j < lits.size(); ++j) {
                    if (weights[i] + weights[j] > rhs) {
                        binary_clauses_.emplace_back(-lits[i], -lits[j]);
                    }
                }
            }
        }
        int32_t le = encode_pb_le_bidir(lits, weights, rhs, total_weight);
        emit_clause({le});
    }

    int32_t encode(Term* t) {
        if (!t) return true_lit_;
        while (t->is_annotated()) t = t->as_annot()->subterm();
        if (t->is_let()) t = formula_unlet(t);
        if (auto it = cache_.find(t); it != cache_.end()) return it->second;

        if (!t->is_application()) {
            throw SMTLIBException("SatCnfEncoder: unexpected non-application term");
        }
        auto* app = t->as_app();
        FunctionSymbol* fn = app->function();
        if (fn->is_defined() && fn->definition()) {
            Term* exp = expand_definitions(th_, t);
            int32_t r = encode(exp);
            cache_[t] = r;
            return r;
        }
        if (fn->is_uninterpreted() && app->num_params() == 0) {
            int32_t v = var_for_fun(fn);
            cache_[t] = v;
            return v;
        }
        std::string_view nm = fn->name();
        auto ps = app->parameters();
        int32_t res = true_lit_;
        if (nm == "true") {
            res = true_lit_;
        } else if (nm == "false") {
            res = false_lit_;
        } else if (nm == smtlib::NOT && ps.size() == 1) {
            res = -encode(ps[0]);
        } else if (nm == smtlib::AND) {
            std::vector<int32_t> ls;
            ls.reserve(ps.size());
            for (Term* p : ps) ls.push_back(encode(p));
            res = mk_and_vec(ls);
        } else if (nm == smtlib::OR) {
            std::vector<int32_t> ls;
            ls.reserve(ps.size());
            for (Term* p : ps) ls.push_back(encode(p));
            res = mk_or_vec(ls);
        } else if (nm == smtlib::IMPLIES && ps.size() >= 2) {
            std::vector<int32_t> ls;
            ls.reserve(ps.size());
            for (size_t i = 0; i + 1 < ps.size(); ++i) ls.push_back(-encode(ps[i]));
            ls.push_back(encode(ps.back()));
            res = mk_or_vec(ls);
        } else if (nm == smtlib::XOR && ps.size() >= 2) {
            res = encode(ps[0]);
            for (size_t i = 1; i < ps.size(); ++i) res = mk_xor(res, encode(ps[i]));
        } else if (nm == smtlib::EQUALS && ps.size() >= 2) {
            if (ps.size() == 2) {
                res = -mk_xor(encode(ps[0]), encode(ps[1]));
            } else {
                std::vector<int32_t> eqs;
                eqs.reserve(ps.size() - 1);
                int32_t prev = encode(ps[0]);
                for (size_t i = 1; i < ps.size(); ++i) {
                    int32_t cur = encode(ps[i]);
                    eqs.push_back(-mk_xor(prev, cur));
                    prev = cur;
                }
                res = mk_and_vec(eqs);
            }
        } else if (nm == smtlib::DISTINCT) {
            if (ps.size() <= 1) res = true_lit_;
            else if (ps.size() == 2) res = mk_xor(encode(ps[0]), encode(ps[1]));
            else res = false_lit_;
        } else if (nm == smtlib::ITE && ps.size() == 3) {
            res = mk_ite(encode(ps[0]), encode(ps[1]), encode(ps[2]));
        } else if (pb::is_pb_op(nm)) {
            std::vector<pb::NormalizedPbLe> ineqs;
            if (!pb::normalize_pb_to_le(nm, fn->indices(), ps, ineqs)) {
                throw SMTLIBException("Invalid PB operator in SatCnfEncoder");
            }
            std::vector<int32_t> parts;
            parts.reserve(ineqs.size());
            for (const auto& le : ineqs) {
                std::vector<int32_t> plits;
                plits.reserve(le.lits.size());
                for (const auto& [lt, neg] : le.lits) {
                    int32_t el = encode(lt);
                    plits.push_back(neg ? -el : el);
                }
                parts.push_back(encode_pb_le_bidir(plits, le.weights, le.rhs, le.total_weight));
            }
            res = mk_and_vec(parts);
        } else {
            throw SMTLIBException("Unsupported operator in SatCnfEncoder: " + std::string(nm));
        }
        cache_[t] = res;
        return res;
    }

    // Assert a formula at top level (decomposes top-level AND / OR / IMPLIES / PB directly!).
    void assert_formula(Term* t) {
        if (!t) return;
        while (t->is_annotated()) t = t->as_annot()->subterm();
        if (t->is_let()) t = formula_unlet(t);
        if (t->is_application()) {
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            if (fn->is_defined() && fn->definition()) {
                assert_formula(expand_definitions(th_, t));
                return;
            }
            std::string_view nm = fn->name();
            auto ps = app->parameters();
            if (nm == "true") return;
            if (nm == "false") { emit_clause({}); return; }
            if (nm == smtlib::AND) {
                for (Term* p : ps) assert_formula(p);
                return;
            }
            if (nm == smtlib::OR) {
                std::vector<int32_t> cl;
                cl.reserve(ps.size());
                for (Term* p : ps) {
                    int32_t l = encode(p);
                    if (l == true_lit_) return;
                    if (l != false_lit_) cl.push_back(l);
                }
                emit_clause_vec(cl);
                return;
            }
            if (nm == smtlib::IMPLIES && ps.size() >= 2) {
                std::vector<int32_t> cl;
                cl.reserve(ps.size());
                for (size_t i = 0; i + 1 < ps.size(); ++i) {
                    int32_t l = -encode(ps[i]);
                    if (l == true_lit_) return;
                    if (l != false_lit_) cl.push_back(l);
                }
                int32_t last = encode(ps.back());
                if (last == true_lit_) return;
                if (last != false_lit_) cl.push_back(last);
                emit_clause_vec(cl);
                return;
            }
            if (nm == smtlib::NOT && ps.size() == 1) {
                Term* sub = ps[0];
                while (sub->is_annotated()) sub = sub->as_annot()->subterm();
                if (sub->is_application() && sub->as_app()->function()->name() == smtlib::AND) {
                    std::vector<int32_t> cl;
                    cl.reserve(sub->as_app()->num_params());
                    for (Term* p : sub->as_app()->parameters()) {
                        int32_t l = -encode(p);
                        if (l == true_lit_) return;
                        if (l != false_lit_) cl.push_back(l);
                    }
                    emit_clause_vec(cl);
                    return;
                }
                if (sub->is_application() && sub->as_app()->function()->name() == smtlib::OR) {
                    for (Term* p : sub->as_app()->parameters()) {
                        assert_formula(th_.mk_not(p));
                    }
                    return;
                }
            }
            if (pb::is_pb_op(nm)) {
                std::vector<pb::NormalizedPbLe> ineqs;
                if (!pb::normalize_pb_to_le(nm, fn->indices(), ps, ineqs)) {
                    throw SMTLIBException("Invalid PB operator in SatCnfEncoder");
                }
                for (const auto& le : ineqs) {
                    std::vector<int32_t> plits;
                    plits.reserve(le.lits.size());
                    for (const auto& [lt, neg] : le.lits) {
                        int32_t el = encode(lt);
                        plits.push_back(neg ? -el : el);
                    }
                    assert_pb_le_top(plits, le.weights, le.rhs, le.total_weight, le.unit_weights);
                }
                return;
            }
        }
        int32_t l = encode(t);
        if (l == true_lit_) return;
        if (l == false_lit_) { emit_clause({}); return; }
        emit_clause({l});
    }

    const std::vector<std::vector<int32_t>>& hard_clauses() const noexcept { return hard_clauses_; }
    const std::vector<std::pair<int32_t, int32_t>>& binary_clauses() const noexcept { return binary_clauses_; }
    const std::vector<std::vector<int32_t>>& syntactic_mutexes() const noexcept { return syntactic_mutexes_; }

    OptModelSnapshot extract_model(const std::vector<int8_t>& assign) const {
        OptModelSnapshot snap;
        snap.available = true;
        std::ostringstream os;
        os << "(\n";
        for (FunctionSymbol* f : th_.all_declared_funs_order()) {
            if (f->num_params() != 0 || !f->is_uninterpreted() || f->is_defined() ||
                f->is_intern() || f->is_constructor() || f->is_selector() || f->is_tester()) continue;
            if (!f->name().empty() && f->name().rfind("@opt_", 0) == 0) continue;
            Sort* rs = f->return_sort()->real_sort();
            Term* val = nullptr;
            if (rs->is_bool_sort()) {
                int32_t v = lookup_var(f);
                bool b = (v > 0 && static_cast<size_t>(v) < assign.size()) ? (assign[static_cast<size_t>(v)] > 0) : false;
                val = b ? th_.true_term() : th_.false_term();
            } else if (rs->is_int_sort()) {
                val = th_.numeral(BigInt::zero(), th_.int_sort());
            } else if (rs->is_real_sort()) {
                val = th_.constant(Rational::zero(), th_.real_sort());
            } else if (rs->is_bitvec_sort()) {
                val = th_.bitvec_const(BigInt::zero(), rs->bitvec_width());
            } else {
                continue;
            }
            snap.const_interps.emplace_back(f, val);
            os << "  (define-fun " << print_term::quote_identifier(f->name()) << " () "
               << f->return_sort()->to_string() << " "
               << print_term::format_term(val, false) << ")\n";
        }
        os << ")";
        snap.model_string = os.str();
        return snap;
    }

    std::vector<int8_t> snapshot_sat_assign() const {
        int32_t nv = sat_.num_vars();
        std::vector<int8_t> a(static_cast<size_t>(nv) + 1, -1);
        for (int32_t v = 1; v <= nv; ++v) {
            int32_t val = sat_.value(v);
            a[static_cast<size_t>(v)] = (val > 0) ? 1 : -1;
        }
        return a;
    }

private:
    Theory& th_;
    SatSolver& sat_;
    bool record_clauses_ = false;
    int32_t true_lit_ = 1;
    int32_t false_lit_ = -1;
    std::unordered_map<Term*, int32_t, TermPtrHash, TermPtrEq> cache_;
    std::unordered_map<FunctionSymbol*, int32_t> fun_to_var_;
    std::vector<std::pair<FunctionSymbol*, int32_t>> var_funs_;
    std::vector<std::vector<int32_t>> hard_clauses_;
    std::vector<std::pair<int32_t, int32_t>> binary_clauses_;
    std::vector<std::vector<int32_t>> syntactic_mutexes_;
};

struct SatActiveSoft {
    int32_t lit = 0; // must be TRUE to avoid penalty
    Rational weight;
    SatTotalizer* tot = nullptr;
    size_t out_idx = 0;
};

template <typename Vec>
bool sat_max_weight_below(const Vec& active, bool has_cap, const Rational& cap, Rational& out) {
    bool found = false;
    for (const auto& a : active) {
        if (has_cap && !(a.weight < cap)) continue;
        if (!found || a.weight > out) {
            out = a.weight;
            found = true;
        }
    }
    return found;
}

template <typename Vec>
Rational sat_min_weight(const Vec& active) {
    Rational m = active[0].weight;
    for (size_t i = 1; i < active.size(); ++i) {
        if (active[i].weight < m) m = active[i].weight;
    }
    return m;
}

// Primal and dual mutex preprocessing directly on `SatSolver`.
void preprocess_sat_mutexes(SatSolver& sat,
                            SatCnfEncoder& enc,
                            std::vector<SatActiveSoft>& active,
                            Rational& core_lower,
                            DeadlineState& dl) {
    if (active.size() < 2 || active.size() > 512) return;

    // Build mutex adjacency from syntactic binary clauses, syntactic at-most-1, and CaDiCaL propagate().
    auto run_pass = [&](bool dual) -> bool {
        if (active.size() < 2 || dl.expired()) return false;
        std::unordered_map<int32_t, size_t> lit_to_idx;
        lit_to_idx.reserve(active.size() * 2 + 1);
        for (size_t i = 0; i < active.size(); ++i) {
            int32_t k = dual ? -active[i].lit : active[i].lit;
            lit_to_idx[k] = i;
        }

        std::vector<std::unordered_set<size_t>> adj(active.size());
        auto add_edge = [&](size_t i, size_t j) {
            if (i != j) {
                adj[i].insert(j);
                adj[j].insert(i);
            }
        };

        // 1. Syntactic binary clauses (a | b) mean (!a => b), i.e., mutex(!a, !b).
        for (const auto& [a, b] : enc.binary_clauses()) {
            auto ita = lit_to_idx.find(-a);
            auto itb = lit_to_idx.find(-b);
            if (ita != lit_to_idx.end() && itb != lit_to_idx.end()) {
                add_edge(ita->second, itb->second);
            }
        }
        // 2. Syntactic at-most-1 groups.
        for (const auto& grp : enc.syntactic_mutexes()) {
            std::vector<size_t> members;
            for (int32_t l : grp) {
                auto it = lit_to_idx.find(l);
                if (it != lit_to_idx.end()) members.push_back(it->second);
            }
            for (size_t i = 0; i < members.size(); ++i) {
                for (size_t j = i + 1; j < members.size(); ++j) {
                    add_edge(members[i], members[j]);
                }
            }
        }
        // 3. Fast CaDiCaL unit-propagation probing (0 decisions, microseconds per lit!).
        std::vector<size_t> dead_indices;
        if (sat.supports_propagate()) {
            std::vector<int32_t> implied;
            for (size_t i = 0; i < active.size(); ++i) {
                if (dl.expired()) break;
                int32_t probe_lit = dual ? -active[i].lit : active[i].lit;
                sat.assume(probe_lit);
                int pr = sat.propagate(implied);
                if (pr == SatSolver::UNSAT) {
                    dead_indices.push_back(i);
                    sat.add_clause({-probe_lit});
                    continue;
                }
                if (pr == SatSolver::UNKNOWN || pr == SatSolver::SAT) {
                    for (int32_t imp : implied) {
                        auto it = lit_to_idx.find(-imp);
                        if (it != lit_to_idx.end() && it->second != i) {
                            add_edge(i, it->second);
                        }
                    }
                }
            }
        }

        // Remove dead (forced-false in primal, forced-true in dual) literals first.
        std::vector<bool> used(active.size(), false);
        for (size_t di : dead_indices) {
            used[di] = true;
            if (!dual) {
                core_lower = core_lower.add(active[di].weight);
            }
        }

        // Greedy maximal clique partitioning (largest degree first).
        std::vector<size_t> order;
        order.reserve(active.size());
        for (size_t i = 0; i < active.size(); ++i) {
            if (!used[i] && !adj[i].empty()) order.push_back(i);
        }
        std::sort(order.begin(), order.end(), [&](size_t a, size_t b) {
            if (adj[a].size() != adj[b].size()) return adj[a].size() > adj[b].size();
            return active[a].weight > active[b].weight;
        });

        std::vector<std::vector<size_t>> cliques;
        for (size_t seed : order) {
            if (used[seed]) continue;
            std::vector<size_t> clique{seed};
            used[seed] = true;
            // Collect neighbors sorted by descending degree.
            std::vector<size_t> cands;
            for (size_t nb : adj[seed]) {
                if (!used[nb]) cands.push_back(nb);
            }
            std::sort(cands.begin(), cands.end(), [&](size_t a, size_t b) {
                if (adj[a].size() != adj[b].size()) return adj[a].size() > adj[b].size();
                return active[a].weight > active[b].weight;
            });
            for (size_t c : cands) {
                if (used[c]) continue;
                bool fits = true;
                for (size_t m : clique) {
                    if (!adj[c].count(m)) { fits = false; break; }
                }
                if (fits) {
                    clique.push_back(c);
                    used[c] = true;
                }
            }
            if (clique.size() >= 2) {
                cliques.push_back(std::move(clique));
            } else {
                used[seed] = false;
            }
        }

        if (cliques.empty() && dead_indices.empty()) return false;

        std::vector<SatActiveSoft> next_active;
        next_active.reserve(active.size());
        for (size_t i = 0; i < active.size(); ++i) {
            if (!used[i]) next_active.push_back(active[i]);
        }

        // Apply mutex clique folding transformation for each clique.
        for (auto& clq : cliques) {
            std::sort(clq.begin(), clq.end(), [&](size_t a, size_t b) {
                return active[a].weight > active[b].weight;
            });
            Rational prev_w = Rational::zero();
            for (size_t idx = clq.size(); idx-- > 0;) {
                const Rational& w = active[clq[idx]].weight;
                Rational delta = w.sub(prev_w);
                if (!delta.is_zero()) {
                    if (!dual) {
                        core_lower = core_lower.add(delta.mul(Rational::value_of(static_cast<int64_t>(idx))));
                    }
                    std::vector<int32_t> members;
                    members.reserve(idx + 1);
                    for (size_t j = 0; j <= idx; ++j) {
                        members.push_back(active[clq[j]].lit);
                    }
                    int32_t folded = dual ? enc.mk_and_vec(members) : enc.mk_or_vec(members);
                    next_active.push_back({folded, delta, nullptr, 0});
                }
                while (idx > 0 && active[clq[idx - 1]].weight == w) --idx;
                prev_w = w;
            }
        }

        active = std::move(next_active);
        return !cliques.empty();
    };

    if (!run_pass(/*dual=*/false)) {
        (void)run_pass(/*dual=*/true);
    }
}

// Fast weighted MaxSAT SLS (WalkSAT/ProbSAT-style) over recorded hard clauses + soft literals.
// Always verifies hard clause satisfaction before reporting a candidate model.
bool run_sat_sls(int32_t num_vars,
                 const std::vector<std::vector<int32_t>>& hard_clauses,
                 const std::vector<std::pair<int32_t, Rational>>& orig_softs,
                 int64_t seed,
                 DeadlineState& dl,
                 std::vector<int8_t>& out_assign,
                 Rational& out_cost) {
    if (num_vars <= 0 || num_vars > 50000 || hard_clauses.size() > 200000) return false;
    for (const auto& cl : hard_clauses) {
        if (cl.empty()) return false;
    }

    std::mt19937_64 rng(seed == 0 ? 0x51a7c0deULL : static_cast<uint64_t>(seed));
    std::vector<int8_t> assign(static_cast<size_t>(num_vars) + 1, -1);
    if (!out_assign.empty() && static_cast<int32_t>(out_assign.size()) > num_vars) {
        assign = out_assign;
    } else {
        for (int32_t v = 1; v <= num_vars; ++v) assign[static_cast<size_t>(v)] = (rng() & 1) ? 1 : -1;
        // Bias towards satisfying softs initially.
        for (const auto& [lit, _] : orig_softs) {
            int32_t v = std::abs(lit);
            if (v >= 1 && v <= num_vars) assign[static_cast<size_t>(v)] = (lit > 0) ? 1 : -1;
        }
    }

    auto lit_true = [&](int32_t l) -> bool {
        int32_t v = std::abs(l);
        if (v < 1 || v > num_vars) return false;
        return (l > 0) ? (assign[static_cast<size_t>(v)] > 0) : (assign[static_cast<size_t>(v)] < 0);
    };

    // Build occurrence lists for hard clauses.
    std::vector<std::vector<size_t>> pos_occ(static_cast<size_t>(num_vars) + 1);
    std::vector<std::vector<size_t>> neg_occ(static_cast<size_t>(num_vars) + 1);
    std::vector<uint32_t> sat_count(hard_clauses.size(), 0);
    std::vector<size_t> unsat_list;
    std::vector<int64_t> unsat_pos(hard_clauses.size(), -1);
    std::vector<double> hard_w(hard_clauses.size(), 10.0);

    for (size_t ci = 0; ci < hard_clauses.size(); ++ci) {
        uint32_t sc = 0;
        for (int32_t l : hard_clauses[ci]) {
            int32_t v = std::abs(l);
            if (v < 1 || v > num_vars) continue;
            if (l > 0) pos_occ[static_cast<size_t>(v)].push_back(ci);
            else neg_occ[static_cast<size_t>(v)].push_back(ci);
            if (lit_true(l)) ++sc;
        }
        sat_count[ci] = sc;
        if (sc == 0) {
            unsat_pos[ci] = static_cast<int64_t>(unsat_list.size());
            unsat_list.push_back(ci);
        }
    }

    // Soft weights per variable (scaled to double for fast inner-loop scoring; exact Rational checked on commit!).
    std::vector<double> soft_pos_w(static_cast<size_t>(num_vars) + 1, 0.0);
    std::vector<double> soft_neg_w(static_cast<size_t>(num_vars) + 1, 0.0);
    double max_sw = 1.0;
    for (const auto& [lit, w] : orig_softs) {
        int32_t v = std::abs(lit);
        if (v < 1 || v > num_vars) continue;
        double wd = w.to_double();
        if (!std::isfinite(wd) || wd > 1e200) return false;
        if (wd > max_sw) max_sw = wd;
        if (lit > 0) soft_pos_w[static_cast<size_t>(v)] += wd;
        else soft_neg_w[static_cast<size_t>(v)] += wd;
    }
    for (double& hw : hard_w) hw = std::max(10.0, max_sw * 4.0);

    auto flip_var = [&](int32_t v) {
        bool was_pos = (assign[static_cast<size_t>(v)] > 0);
        assign[static_cast<size_t>(v)] = was_pos ? -1 : 1;
        const auto& dec_list = was_pos ? pos_occ[static_cast<size_t>(v)] : neg_occ[static_cast<size_t>(v)];
        const auto& inc_list = was_pos ? neg_occ[static_cast<size_t>(v)] : pos_occ[static_cast<size_t>(v)];
        for (size_t ci : dec_list) {
            if (--sat_count[ci] == 0) {
                unsat_pos[ci] = static_cast<int64_t>(unsat_list.size());
                unsat_list.push_back(ci);
            }
        }
        for (size_t ci : inc_list) {
            if (sat_count[ci]++ == 0) {
                int64_t p = unsat_pos[ci];
                if (p >= 0) {
                    size_t last = unsat_list.back();
                    unsat_list[static_cast<size_t>(p)] = last;
                    unsat_pos[last] = p;
                    unsat_list.pop_back();
                    unsat_pos[ci] = -1;
                }
            }
        }
    };

    auto flip_delta = [&](int32_t v) -> double {
        // Negative delta = improvement.
        bool was_pos = (assign[static_cast<size_t>(v)] > 0);
        double d = 0.0;
        const auto& dec_list = was_pos ? pos_occ[static_cast<size_t>(v)] : neg_occ[static_cast<size_t>(v)];
        const auto& inc_list = was_pos ? neg_occ[static_cast<size_t>(v)] : pos_occ[static_cast<size_t>(v)];
        for (size_t ci : dec_list) {
            if (sat_count[ci] == 1) d += hard_w[ci];
        }
        for (size_t ci : inc_list) {
            if (sat_count[ci] == 0) d -= hard_w[ci];
        }
        if (was_pos) d += soft_pos_w[static_cast<size_t>(v)] - soft_neg_w[static_cast<size_t>(v)];
        else d += soft_neg_w[static_cast<size_t>(v)] - soft_pos_w[static_cast<size_t>(v)];
        return d;
    };

    auto eval_exact = [&]() -> Rational {
        Rational c = Rational::zero();
        for (const auto& [lit, w] : orig_softs) {
            if (!lit_true(lit)) c = c.add(w);
        }
        return c;
    };

    bool found = false;
    Rational best_cost = Rational::zero();
    std::vector<int8_t> best_assign;

    auto check_feasible = [&]() {
        if (!unsat_list.empty()) return;
        Rational c = eval_exact();
        if (!found || c < best_cost) {
            found = true;
            best_cost = c;
            best_assign = assign;
        }
    };
    check_feasible();

    constexpr uint32_t kMaxSteps = 8000;
    for (uint32_t step = 0; step < kMaxSteps; ++step) {
        if ((step & 255) == 0 && dl.expired()) break;
        if (!unsat_list.empty()) {
            size_t ci = unsat_list[rng() % unsat_list.size()];
            const auto& cl = hard_clauses[ci];
            int32_t best_v = 0;
            double best_d = 1e300;
            if ((rng() % 100) < 15) {
                best_v = std::abs(cl[rng() % cl.size()]);
            } else {
                for (int32_t l : cl) {
                    int32_t v = std::abs(l);
                    double d = flip_delta(v);
                    if (d < best_d) {
                        best_d = d;
                        best_v = v;
                    }
                }
            }
            if (best_v > 0) {
                if (best_d >= 0.0) hard_w[ci] += max_sw;
                flip_var(best_v);
                check_feasible();
            }
        } else {
            // All hard clauses satisfied! Pick a violated soft and try to flip it.
            std::vector<int32_t> viol_vars;
            for (const auto& [lit, _] : orig_softs) {
                if (!lit_true(lit)) viol_vars.push_back(std::abs(lit));
            }
            if (viol_vars.empty()) break;
            int32_t best_v = viol_vars[rng() % viol_vars.size()];
            double best_d = flip_delta(best_v);
            size_t samples = std::min<size_t>(viol_vars.size(), 16);
            for (size_t k = 0; k < samples; ++k) {
                int32_t cand = viol_vars[rng() % viol_vars.size()];
                double d = flip_delta(cand);
                if (d < best_d) {
                    best_d = d;
                    best_v = cand;
                }
            }
            flip_var(best_v);
            check_feasible();
        }
    }

    if (found) {
        // Re-verify all hard clauses explicitly before accepting!
        assign = best_assign;
        for (const auto& cl : hard_clauses) {
            bool ok = false;
            for (int32_t l : cl) {
                if (lit_true(l)) { ok = true; break; }
            }
            if (!ok) return false;
        }
        out_assign = std::move(best_assign);
        out_cost = best_cost;
        return true;
    }
    return false;
}

} // namespace

bool is_pure_propositional_problem(std::span<Term* const> hard_constraints,
                                   const std::vector<SoftConstraint>& softs) {
    for (Term* hf : hard_constraints) {
        if (!is_pure_prop_term(hf)) return false;
    }
    for (const auto& sc : softs) {
        if (!is_pure_prop_term(sc.formula)) return false;
    }
    return true;
}

SatFeasibilityResult solve_sat_feasibility(Theory& th,
                                           std::span<Term* const> hard_constraints,
                                           std::span<Term* const> assumptions,
                                           std::string_view sat_solver,
                                           std::string_view sat_profile,
                                           int64_t timeout_ms) {
    SatFeasibilityResult out;
    NullLogger nlog;
    auto sat = make_sat_solver(sat_solver, th, nlog);
    sat->set_profile(sat_profile);
    DeadlineState dl(timeout_ms);
    if (timeout_ms > 0) sat->set_terminate(&dl, DeadlineState::terminate_cb);

    SatCnfEncoder enc(th, *sat, false);
    for (Term* hf : hard_constraints) {
        enc.assert_formula(hf);
    }

    std::vector<std::pair<int32_t, Term*>> alits;
    alits.reserve(assumptions.size());
    for (Term* a : assumptions) {
        int32_t l = enc.encode(a);
        alits.emplace_back(l, a);
        sat->assume(l);
    }

    int r = sat->solve();
    if (r == SatSolver::SAT) {
        out.status = LBool::SAT;
        out.model = enc.extract_model(enc.snapshot_sat_assign());
    } else if (r == SatSolver::UNSAT) {
        out.status = LBool::UNSAT;
        for (const auto& [l, t] : alits) {
            if (sat->failed(l)) out.unsat_assumptions.push_back(t);
        }
    } else {
        out.status = LBool::UNKNOWN;
        out.reason_unknown = dl.timed_out ? "timeout" : "incomplete";
    }
    return out;
}

MaxSmtResult solve_sat_maxsmt(Theory& th,
                              std::span<Term* const> hard_constraints,
                              const std::vector<SoftConstraint>& raw_softs,
                              std::string_view engine,
                              const MaxSmtConfig& cfg,
                              bool& out_fallback_to_smt,
                              std::vector<Term*>& out_extra_hard) {
    out_fallback_to_smt = false;
    out_extra_hard.clear();
    MaxSmtResult res;

    NullLogger nlog;
    auto sat = make_sat_solver(cfg.sat_solver, th, nlog);
    sat->set_profile(cfg.sat_profile);
    DeadlineState dl(cfg.timeout_ms);
    if (cfg.timeout_ms > 0) sat->set_terminate(&dl, DeadlineState::terminate_cb);

    SatCnfEncoder enc(th, *sat, cfg.enable_sls);
    for (Term* hf : hard_constraints) {
        enc.assert_formula(hf);
    }

    // Encode all original soft constraints as exact bidirectional Tseitin literals.
    std::vector<std::pair<int32_t, Rational>> orig_lits;
    orig_lits.reserve(raw_softs.size());
    for (const auto& sc : raw_softs) {
        if (sc.weight.is_zero()) continue;
        if (sc.weight.is_negative()) {
            throw SMTLIBException("Soft constraint weight must be non-negative");
        }
        orig_lits.emplace_back(enc.encode(sc.formula), sc.weight);
    }

    auto eval_assign_penalty = [&](const std::vector<int8_t>& assign) -> Rational {
        Rational cost = Rational::zero();
        for (const auto& [l, w] : orig_lits) {
            int32_t v = std::abs(l);
            bool sat_l = (v > 0 && static_cast<size_t>(v) < assign.size())
                ? ((l > 0) ? (assign[static_cast<size_t>(v)] > 0) : (assign[static_cast<size_t>(v)] < 0))
                : false;
            if (!sat_l) cost = cost.add(w);
        }
        return cost;
    };

    // elim_01: fold constants, merge duplicate literals, cancel complementary pairs (l, w1) + (-l, w2).
    Rational base_cost = Rational::zero();
    std::vector<SatActiveSoft> active;
    if (cfg.elim_01) {
        struct SignedW {
            int32_t var = 0;
            Rational pos_w = Rational::zero();
            Rational neg_w = Rational::zero();
        };
        std::vector<SignedW> entries;
        std::unordered_map<int32_t, size_t> vidx;
        for (const auto& [l, w] : orig_lits) {
            if (l == enc.true_lit()) continue;
            if (l == enc.false_lit()) {
                base_cost = base_cost.add(w);
                continue;
            }
            int32_t v = std::abs(l);
            bool neg = (l < 0);
            auto it = vidx.find(v);
            if (it == vidx.end()) {
                vidx.emplace(v, entries.size());
                SignedW sw;
                sw.var = v;
                if (neg) sw.neg_w = w;
                else sw.pos_w = w;
                entries.push_back(std::move(sw));
            } else {
                if (neg) entries[it->second].neg_w = entries[it->second].neg_w.add(w);
                else entries[it->second].pos_w = entries[it->second].pos_w.add(w);
            }
        }
        for (const auto& sw : entries) {
            if (sw.pos_w.is_zero() && sw.neg_w.is_zero()) continue;
            if (sw.pos_w.is_zero()) {
                active.push_back({-sw.var, sw.neg_w, nullptr, 0});
            } else if (sw.neg_w.is_zero()) {
                active.push_back({sw.var, sw.pos_w, nullptr, 0});
            } else if (sw.pos_w >= sw.neg_w) {
                base_cost = base_cost.add(sw.neg_w);
                Rational rem = sw.pos_w.sub(sw.neg_w);
                if (!rem.is_zero()) active.push_back({sw.var, rem, nullptr, 0});
            } else {
                base_cost = base_cost.add(sw.pos_w);
                Rational rem = sw.neg_w.sub(sw.pos_w);
                if (!rem.is_zero()) active.push_back({-sw.var, rem, nullptr, 0});
            }
        }
    } else {
        std::unordered_map<int32_t, size_t> lidx;
        for (const auto& [l, w] : orig_lits) {
            auto it = lidx.find(l);
            if (it == lidx.end()) {
                lidx.emplace(l, active.size());
                active.push_back({l, w, nullptr, 0});
            } else {
                active[it->second].weight = active[it->second].weight.add(w);
            }
        }
    }

    Rational core_lower = base_cost;
    Rational lp_lower = Rational::zero();
    auto best_lb = [&]() { return core_lower > lp_lower ? core_lower : lp_lower; };

    auto push_active = [&](int32_t lit, const Rational& w,
                           SatTotalizer* tot = nullptr, size_t out_idx = 0) {
        if (w.is_zero() || lit == enc.true_lit()) return;
        if (lit == enc.false_lit()) {
            core_lower = core_lower.add(w);
            return;
        }
        for (auto& a : active) {
            if (a.lit == lit) {
                a.weight = a.weight.add(w);
                if (!a.tot && tot) {
                    a.tot = tot;
                    a.out_idx = out_idx;
                }
                return;
            }
        }
        active.push_back({lit, w, tot, out_idx});
    };

    Rational total_orig_weight = Rational::zero();
    for (const auto& [_, w] : orig_lits) total_orig_weight = total_orig_weight.add(w);
    Rational upper = total_orig_weight;
    bool have_model = false;
    std::vector<int8_t> best_assign;
    OptModelSnapshot best_snap;
    bool cs_blocked = false;
    bool extra_hard_added = false;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_hard(
        hard_constraints.begin(), hard_constraints.end());

    auto record_model = [&](const std::vector<int8_t>& assign, const Rational& cost) -> bool {
        if (have_model && !(cost < upper)) return false;
        upper = cost;
        have_model = true;
        best_assign = assign;
        best_snap = enc.extract_model(best_assign);
        if (cfg.on_model) {
            cfg.on_model(best_snap);
            if (cfg.drain_extra_hard) {
                auto extra = cfg.drain_extra_hard();
                bool added_new = false;
                for (Term* ef : extra) {
                    if (!seen_hard.insert(ef).second) continue;
                    added_new = true;
                    out_extra_hard.push_back(ef);
                    if (!is_pure_prop_term(ef)) {
                        out_fallback_to_smt = true;
                        extra_hard_added = true;
                        return true;
                    }
                    enc.assert_formula(ef);
                }
                if (added_new) {
                    extra_hard_added = true;
                    // Old model may violate newly injected constraint; reset upper bound.
                    have_model = false;
                    upper = total_orig_weight;
                    lp_lower = Rational::zero();
                    return true;
                }
            }
        }
        return true;
    };

    auto finalize_sat = [&](const Rational& opt_cost) -> MaxSmtResult {
        res.status = LBool::SAT;
        res.lower = OptValue::from_rational(opt_cost);
        res.upper = OptValue::from_rational(opt_cost);
        res.const_model = std::move(best_snap.const_interps);
        res.model_string = std::move(best_snap.model_string);
        res.func_interps = std::move(best_snap.func_interps);
        res.sort_universes = std::move(best_snap.sort_universes);
        res.div_zero_interps = std::move(best_snap.div_zero_interps);
        res.fp_partial_interps = std::move(best_snap.fp_partial_interps);
        return res;
    };

    auto finalize_unknown = [&]() -> MaxSmtResult {
        res.status = LBool::UNKNOWN;
        res.reason_unknown = dl.timed_out ? "timeout" : "incomplete";
        res.lower = OptValue::from_rational(best_lb());
        res.upper = OptValue::from_rational(upper);
        if (have_model) {
            res.const_model = std::move(best_snap.const_interps);
            res.model_string = std::move(best_snap.model_string);
            res.func_interps = std::move(best_snap.func_interps);
            res.sort_universes = std::move(best_snap.sort_universes);
            res.div_zero_interps = std::move(best_snap.div_zero_interps);
            res.fp_partial_interps = std::move(best_snap.fp_partial_interps);
        }
        return res;
    };

    // Handle trivial empty active set.
    if (active.empty()) {
        while (!dl.expired()) {
            int r = sat->solve();
            if (r == SatSolver::SAT) {
                auto a = enc.snapshot_sat_assign();
                Rational c = eval_assign_penalty(a);
                extra_hard_added = false;
                record_model(a, c);
                if (out_fallback_to_smt) return res;
                if (extra_hard_added) continue;
                return finalize_sat(c);
            }
            res.status = (r == SatSolver::UNSAT) ? LBool::UNSAT : LBool::UNKNOWN;
            if (res.status == LBool::UNKNOWN) res.reason_unknown = dl.timed_out ? "timeout" : "incomplete";
            return res;
        }
        return finalize_unknown();
    }

    // 1. Generalized LP relaxation + rounding seed (skip if incremental/callbacks may add constraints).
    if (cfg.lp_relaxation && !cfg.incremental && !cfg.on_model && raw_softs.size() >= 2) {
        auto lp_res = compute_lp_relaxation(hard_constraints, raw_softs,
                                            cfg.lp_relaxation_rlimit, cfg.timeout_ms);
        if (lp_res.valid) {
            lp_lower = lp_res.lower;
            if (!lp_res.rounding.empty()) {
                for (const auto& [idx, val] : lp_res.rounding) {
                    if (val && idx < raw_softs.size()) {
                        sat->assume(enc.encode(raw_softs[idx].formula));
                    }
                }
                if (sat->solve() == SatSolver::SAT) {
                    auto a = enc.snapshot_sat_assign();
                    Rational c = eval_assign_penalty(a);
                    record_model(a, c);
                    if (out_fallback_to_smt) return res;
                    if (have_model && best_lb() >= upper) {
                        return finalize_sat(upper);
                    }
                }
            }
        }
    }

    // 2. Primal & dual mutex preprocessing (skip in incremental mode).
    if (cfg.elim_01 && !cfg.incremental && !cfg.on_model && engine != "linear") {
        preprocess_sat_mutexes(*sat, enc, active, core_lower, dl);
        if (have_model && best_lb() >= upper) {
            return finalize_sat(upper);
        }
    }

    // 3. Optional SLS initial upper-bound seeding.
    if (cfg.enable_sls && !dl.expired()) {
        std::vector<int8_t> sls_assign = best_assign;
        Rational sls_cost = Rational::zero();
        if (run_sat_sls(sat->num_vars(), enc.hard_clauses(), orig_lits, cfg.random_seed,
                        dl, sls_assign, sls_cost)) {
            record_model(sls_assign, sls_cost);
            if (out_fallback_to_smt) return res;
            if (have_model && best_lb() >= upper) {
                return finalize_sat(upper);
            }
        }
    }

    // Engine: "linear" (exact PB cost bound search directly on SatSolver).
    if (engine == "linear") {
        // Scale rational weights to exact BigInt for binary-adder PB cost bound.
        BigInt scale_lcm = BigInt::one();
        for (const auto& [_, w] : orig_lits) {
            BigInt d = w.denominator();
            BigInt g = BigInt::gcd(scale_lcm, d);
            scale_lcm = BigInt::smt_div(scale_lcm, g) * d;
        }
        std::vector<int32_t> viol_lits;
        std::vector<BigInt> scaled_w;
        BigInt total_w = BigInt::zero();
        viol_lits.reserve(orig_lits.size());
        scaled_w.reserve(orig_lits.size());
        for (const auto& [l, w] : orig_lits) {
            BigInt wi = w.mul(Rational::value_of(scale_lcm)).numerator();
            if (wi.signum() <= 0) continue;
            viol_lits.push_back(-l);
            scaled_w.push_back(wi);
            total_w += wi;
        }

        // When on_model is active, assume reified cost bounds rather than asserting them
        // permanently so dynamically injected hard constraints can backtrack to higher costs.
        int32_t cur_bound_lit = 0;
        while (true) {
            if (cur_bound_lit != 0) sat->assume(cur_bound_lit);
            int r = sat->solve();
            if (r == SatSolver::UNKNOWN) return finalize_unknown();
            if (r == SatSolver::UNSAT) {
                if (!have_model) {
                    res.status = LBool::UNSAT;
                    return res;
                }
                return finalize_sat(upper);
            }
            auto a = enc.snapshot_sat_assign();
            Rational cur = eval_assign_penalty(a);
            extra_hard_added = false;
            record_model(a, cur);
            if (out_fallback_to_smt) return res;
            if (extra_hard_added) {
                cur_bound_lit = 0;
                continue;
            }
            if (upper.is_zero() || (have_model && best_lb() >= upper)) {
                return finalize_sat(upper);
            }
            // Assert/assume scaled cost <= ceil(upper * scale_lcm) - 1.
            BigInt max_allowed = upper.mul(Rational::value_of(scale_lcm)).ceil().numerator() - BigInt::one();
            if (cfg.on_model) {
                cur_bound_lit = enc.encode_pb_le_bidir(viol_lits, scaled_w, max_allowed, total_w);
            } else {
                enc.assert_pb_le_top(viol_lits, scaled_w, max_allowed, total_w, false);
            }
        }
    }

    // Hardening helper: if core_lower + a.weight > upper, a MUST be TRUE in every model of cost <= upper.
    auto harden = [&]() {
        if (!have_model || cfg.incremental || cfg.on_model) return;
        size_t dst = 0;
        for (size_t i = 0; i < active.size(); ++i) {
            if (core_lower.add(active[i].weight) > upper) {
                sat->add_clause({active[i].lit});
            } else {
                if (dst != i) active[dst] = active[i];
                ++dst;
            }
        }
        active.resize(dst);
    };

    // LNS helper (phase saving + conflict-limited neighborhood climb).
    std::mt19937_64 lns_rng(cfg.random_seed == 0 ? 0x1a5c0deULL : static_cast<uint64_t>(cfg.random_seed));
    auto run_lns = [&]() {
        if (!cfg.enable_lns || !have_model || best_lb() >= upper || active.empty() || dl.expired()) return;
        // Apply phase saving from best model.
        int32_t nv = std::min<int32_t>(sat->num_vars(), static_cast<int32_t>(best_assign.size()) - 1);
        for (int32_t v = 1; v <= nv; ++v) {
            sat->set_phase(best_assign[static_cast<size_t>(v)] > 0 ? v : -v);
        }
        std::vector<int32_t> hardened;
        std::vector<int32_t> violated;
        hardened.reserve(active.size());
        violated.reserve(active.size());
        for (const auto& a : active) {
            int32_t v = std::abs(a.lit);
            bool is_t = (v > 0 && static_cast<size_t>(v) < best_assign.size())
                ? ((a.lit > 0) ? (best_assign[static_cast<size_t>(v)] > 0)
                               : (best_assign[static_cast<size_t>(v)] < 0))
                : false;
            if (is_t) hardened.push_back(a.lit);
            else violated.push_back(a.lit);
        }
        std::shuffle(violated.begin(), violated.end(), lns_rng);
        size_t limit_probes = std::min<size_t>(violated.size(), 24);
        for (size_t pi = 0; pi < limit_probes && !dl.expired(); ++pi) {
            int32_t cand = violated[pi];
            // Check if cand is already satisfied in updated best_assign.
            int32_t cv = std::abs(cand);
            if (cv > 0 && static_cast<size_t>(cv) < best_assign.size()) {
                bool is_t = (cand > 0) ? (best_assign[static_cast<size_t>(cv)] > 0)
                                       : (best_assign[static_cast<size_t>(cv)] < 0);
                if (is_t) {
                    hardened.push_back(cand);
                    continue;
                }
            }
            for (int32_t hl : hardened) sat->assume(hl);
            sat->assume(cand);
            sat->set_conflict_limit(static_cast<int64_t>(cfg.lns_conflicts));
            int r = sat->solve();
            if (r == SatSolver::SAT) {
                auto a = enc.snapshot_sat_assign();
                Rational c = eval_assign_penalty(a);
                hardened.push_back(cand);
                if (record_model(a, c)) {
                    if (out_fallback_to_smt || extra_hard_added) break;
                    // Refresh phase hints on improvement.
                    int32_t nv2 = std::min<int32_t>(sat->num_vars(), static_cast<int32_t>(best_assign.size()) - 1);
                    for (int32_t v = 1; v <= nv2; ++v) {
                        sat->set_phase(best_assign[static_cast<size_t>(v)] > 0 ? v : -v);
                    }
                    if (best_lb() >= upper) break;
                }
            } else if (r == SatSolver::UNSAT) {
                hardened.push_back(-cand);
            }
        }
        sat->set_conflict_limit(-1);
        for (int32_t v = 1; v <= nv; ++v) sat->unphase(v);
        harden();
    };

    // Trim small cores (subset minimization) while harvesting any free SAT models.
    auto trim_core = [&](std::vector<int32_t> core) -> std::vector<int32_t> {
        if (core.size() <= 2 || core.size() > 16) return core;
        std::vector<int32_t> trial;
        trial.reserve(core.size());
        size_t i = 0;
        uint32_t budget = 16;
        while (i < core.size() && core.size() > 1 && budget > 0 && !dl.expired()) {
            trial.clear();
            for (size_t j = 0; j < core.size(); ++j) {
                if (j != i) trial.push_back(core[j]);
            }
            --budget;
            for (int32_t l : trial) sat->assume(l);
            int r = sat->solve();
            if (r == SatSolver::UNSAT) {
                std::vector<int32_t> smaller;
                for (int32_t l : trial) {
                    if (sat->failed(l)) smaller.push_back(l);
                }
                core = smaller.empty() ? trial : std::move(smaller);
            } else {
                if (r == SatSolver::SAT) {
                    auto a = enc.snapshot_sat_assign();
                    Rational c = eval_assign_penalty(a);
                    record_model(a, c);
                    if (out_fallback_to_smt || extra_hard_added) return core;
                }
                ++i;
            }
        }
        return core;
    };

    // Real Core Rotation (MSS/MCS rotation + hitting-set core discovery).
    // Returns weighted disjoint cores (each core + its allocated weight) ready for relaxation.
    struct WeightedSatCore {
        std::vector<int32_t> lits;
        Rational weight;
    };
    auto collect_rotated_cores = [&](const std::vector<int32_t>& tier_assumps,
                                     std::vector<int32_t> first_core) -> std::vector<WeightedSatCore> {
        std::unordered_map<int32_t, Rational> rem_w;
        rem_w.reserve(active.size() * 2 + 1);
        for (const auto& a : active) rem_w[a.lit] = a.weight;

        std::vector<std::vector<int32_t>> found_cores;
        auto add_core = [&](std::vector<int32_t> c) {
            std::sort(c.begin(), c.end());
            c.erase(std::unique(c.begin(), c.end()), c.end());
            found_cores.push_back(std::move(c));
        };
        add_core(trim_core(std::move(first_core)));
        if (out_fallback_to_smt || extra_hard_added || found_cores[0].empty()) {
            return {{found_cores[0], Rational::zero()}};
        }

        // Hitting-set core collection + local MSS extension & plateau rotation.
        std::vector<int32_t> work = tier_assumps;
        uint32_t probes = 0;
        constexpr uint32_t kMaxProbes = 24;
        constexpr size_t kMaxCores = 16;

        auto drop_from_vec = [](std::vector<int32_t>& v, int32_t lit) {
            v.erase(std::remove(v.begin(), v.end(), lit), v.end());
        };
        drop_from_vec(work, found_cores.back()[0]);

        bool did_mss = false;
        while (probes < kMaxProbes && found_cores.size() < kMaxCores && !work.empty() && !dl.expired()) {
            if (have_model && best_lb() >= upper) break;
            ++probes;
            for (int32_t l : work) sat->assume(l);
            sat->set_conflict_limit(2000);
            int r = sat->solve();
            if (r == SatSolver::UNSAT) {
                std::vector<int32_t> c;
                for (int32_t l : work) {
                    if (sat->failed(l)) c.push_back(l);
                }
                sat->set_conflict_limit(-1);
                if (c.empty()) {
                    return {{{}, Rational::zero()}};
                }
                c = trim_core(std::move(c));
                if (out_fallback_to_smt || extra_hard_added) break;
                int32_t victim = c[lns_rng() % c.size()];
                add_core(std::move(c));
                drop_from_vec(work, victim);
            } else if (r == SatSolver::SAT) {
                auto a = enc.snapshot_sat_assign();
                sat->set_conflict_limit(-1);
                Rational cost = eval_assign_penalty(a);
                record_model(a, cost);
                if (out_fallback_to_smt || extra_hard_added) break;
                if (have_model && best_lb() >= upper) break;
                if (did_mss) break;
                did_mss = true;

                // Local MSS extension + backbone-to-core resolution.
                std::unordered_set<int32_t> mss;
                std::vector<int32_t> ps;
                for (int32_t l : tier_assumps) {
                    int32_t v = std::abs(l);
                    bool sat_l = (v > 0 && static_cast<size_t>(v) < a.size())
                        ? ((l > 0) ? (a[static_cast<size_t>(v)] > 0) : (a[static_cast<size_t>(v)] < 0))
                        : false;
                    if (sat_l) mss.insert(l);
                    else ps.push_back(l);
                }
                std::vector<int32_t> backbones;
                std::unordered_map<int32_t, std::vector<int32_t>> bb2core;
                std::unordered_map<int32_t, uint32_t> mss_core_hits;

                size_t p_idx = 0;
                while (p_idx < ps.size() && probes < kMaxProbes && found_cores.size() < kMaxCores && !dl.expired()) {
                    int32_t p = ps[p_idx++];
                    if (mss.count(p)) continue;
                    ++probes;
                    for (int32_t b : backbones) sat->assume(b);
                    for (int32_t m : mss) sat->assume(m);
                    sat->assume(p);
                    sat->set_conflict_limit(1000);
                    int mr = sat->solve();
                    if (mr == SatSolver::SAT) {
                        auto ma = enc.snapshot_sat_assign();
                        sat->set_conflict_limit(-1);
                        Rational mc = eval_assign_penalty(ma);
                        record_model(ma, mc);
                        if (out_fallback_to_smt || extra_hard_added) break;
                        mss.insert(p);
                        for (size_t k = p_idx; k < ps.size(); ++k) {
                            int32_t q = ps[k];
                            int32_t qv = std::abs(q);
                            bool qt = (qv > 0 && static_cast<size_t>(qv) < ma.size())
                                ? ((q > 0) ? (ma[static_cast<size_t>(qv)] > 0) : (ma[static_cast<size_t>(qv)] < 0))
                                : false;
                            if (qt) mss.insert(q);
                        }
                    } else if (mr == SatSolver::UNSAT) {
                        std::unordered_set<int32_t> resolved;
                        if (sat->failed(p)) resolved.insert(p);
                        for (int32_t m : mss) {
                            if (sat->failed(m)) resolved.insert(m);
                        }
                        for (int32_t b : backbones) {
                            if (sat->failed(b)) {
                                for (int32_t bc : bb2core[b]) resolved.insert(bc);
                            }
                        }
                        sat->set_conflict_limit(-1);
                        std::vector<int32_t> rc(resolved.begin(), resolved.end());
                        if (!rc.empty()) {
                            add_core(rc);
                            int32_t neg_p = -p;
                            backbones.push_back(neg_p);
                            std::vector<int32_t> rest;
                            for (int32_t x : rc) {
                                if (x != p) {
                                    rest.push_back(x);
                                    ++mss_core_hits[x];
                                }
                            }
                            bb2core[neg_p] = std::move(rest);
                        }
                    } else {
                        sat->set_conflict_limit(-1);
                    }
                }

                // One-step plateau rotation: drop a high-contention MSS member and retry one violated lit.
                if (!out_fallback_to_smt && !extra_hard_added && probes < kMaxProbes && !ps.empty()) {
                    int32_t hot = 0;
                    uint32_t best_hits = 1;
                    for (const auto& [m, hits] : mss_core_hits) {
                        if (hits > best_hits) { best_hits = hits; hot = m; }
                    }
                    if (hot != 0) {
                        mss.erase(hot);
                        for (int32_t p : ps) {
                            if (mss.count(p) || probes >= kMaxProbes) continue;
                            ++probes;
                            for (int32_t m : mss) sat->assume(m);
                            sat->assume(p);
                            sat->set_conflict_limit(1000);
                            int pr = sat->solve();
                            if (pr == SatSolver::SAT) {
                                auto pa = enc.snapshot_sat_assign();
                                sat->set_conflict_limit(-1);
                                Rational pc = eval_assign_penalty(pa);
                                record_model(pa, pc);
                                break;
                            }
                            sat->set_conflict_limit(-1);
                        }
                    }
                }
                break;
            } else {
                sat->set_conflict_limit(-1);
                break;
            }
        }

        // Select weighted disjoint cores (smallest cores first).
        std::sort(found_cores.begin(), found_cores.end(),
                  [](const auto& a, const auto& b) { return a.size() < b.size(); });
        std::vector<WeightedSatCore> out;
        for (auto& c : found_cores) {
            if (c.empty()) {
                out.clear();
                out.push_back({{}, Rational::zero()});
                return out;
            }
            Rational w = rem_w[c[0]];
            for (size_t i = 1; i < c.size(); ++i) {
                if (rem_w[c[i]] < w) w = rem_w[c[i]];
            }
            if (w.is_zero()) continue;
            for (int32_t l : c) rem_w[l] = rem_w[l].sub(w);
            out.push_back({std::move(c), w});
        }
        return out;
    };

    std::vector<std::unique_ptr<SatTotalizer>> totalizers;
    const bool is_rc2 = (engine == "rc2");
    const bool is_rc2bin = (engine == "rc2bin");
    const bool is_maxresw = (engine == "maxresw");
    const bool is_maxres_bin = (engine == "maxres-bin");
    const bool is_pd = (engine == "pd-maxres");

    // Helper: binary core resolution: pairs literals (a, b) -> u = a|b, v = a&b.
    auto bin_resolve = [&](const std::vector<int32_t>& core_lits, std::vector<int32_t>& out_us) {
        std::vector<int32_t> q = core_lits;
        out_us.clear();
        for (size_t i = 0; i + 1 < q.size(); i += 2) {
            int32_t a = q[i];
            int32_t b = q[i + 1];
            int32_t u = enc.mk_or(a, b);
            int32_t v = enc.mk_and(a, b);
            out_us.push_back(u);
            q.push_back(v);
        }
        if (!q.empty()) {
            sat->add_clause({-q.back()});
        }
    };

    // Helper: RC2 core exhaustion on a freshly built Totalizer starting at `start_k` (default 1 for rc2, 0 for rc2bin).
    auto exhaust_totalizer = [&](SatTotalizer* tot, const Rational& w_min, size_t& k_idx) -> bool {
        // Returns true if search already reached optimality or hit fallback.
        while (k_idx < tot->size() && !dl.expired()) {
            int32_t out_k = tot->output(k_idx);
            sat->assume(-out_k);
            int er = sat->solve();
            if (er == SatSolver::UNSAT) {
                core_lower = core_lower.add(w_min);
                ++k_idx;
                if (have_model && best_lb() >= upper) return true;
            } else if (er == SatSolver::SAT) {
                auto a = enc.snapshot_sat_assign();
                Rational c = eval_assign_penalty(a);
                record_model(a, c);
                if (out_fallback_to_smt || extra_hard_added) return true;
                if (have_model && best_lb() >= upper) return true;
                break;
            } else {
                sat->set_conflict_limit(-1);
                break;
            }
        }
        return false;
    };

    // Main stratified core-guided loop.
    Rational cur_weight = Rational::zero();
    bool stratified = sat_max_weight_below(active, false, Rational::zero(), cur_weight);
    uint32_t lns_rounds = 0;

    while (!active.empty()) {
        if (dl.expired()) return finalize_unknown();
        harden();
        if (have_model && best_lb() >= upper) {
            return finalize_sat(upper);
        }
        if (active.empty()) break;

        if (stratified) {
            Rational min_w = sat_min_weight(active);
            if (cur_weight < min_w) cur_weight = min_w;
        }

        std::vector<int32_t> tier_assumps;
        tier_assumps.reserve(active.size());
        for (const auto& a : active) {
            if (!stratified || !(a.weight < cur_weight)) {
                tier_assumps.push_back(a.lit);
            }
        }
        if (tier_assumps.empty()) {
            if (!sat_max_weight_below(active, true, cur_weight, cur_weight)) {
                stratified = false;
            }
            continue;
        }

        // Disjoint-core batching (or core rotation on first core) within current stratification tier.
        std::vector<WeightedSatCore> batch_cores;
        std::unordered_set<int32_t> blocked_lits;
        bool solved_now = false;
        bool did_cs_pivot = false;

        while (!dl.expired()) {
            extra_hard_added = false;
            std::vector<int32_t> assumps;
            assumps.reserve(tier_assumps.size());
            for (int32_t l : tier_assumps) {
                if (!blocked_lits.count(l)) assumps.push_back(l);
            }
            if (assumps.empty()) break;

            for (int32_t l : assumps) sat->assume(l);
            int r = sat->solve();
            if (r == SatSolver::UNKNOWN) return finalize_unknown();

            if (r == SatSolver::SAT) {
                const bool all_active_assumed = (assumps.size() == active.size());
                auto a = enc.snapshot_sat_assign();
                Rational cur = eval_assign_penalty(a);
                record_model(a, cur);
                if (out_fallback_to_smt) return res;
                if (extra_hard_added) {
                    batch_cores.clear();
                    break;
                }
                harden();
                if (have_model && best_lb() >= upper) {
                    return finalize_sat(upper);
                }
                if (cfg.enable_lns && lns_rounds < 4 && batch_cores.empty()) {
                    ++lns_rounds;
                    run_lns();
                    if (out_fallback_to_smt) return res;
                    if (extra_hard_added) break;
                    if (have_model && best_lb() >= upper) return finalize_sat(upper);
                }
                if (batch_cores.empty()) {
                    if (all_active_assumed) {
                        solved_now = true;
                        return finalize_sat(upper);
                    }
                    // Primal-dual correction-set pivoting (`pd-maxres`):
                    // if the current model falsifies a small set `cs` of active assumptions, pivot on `cs`!
                    if (is_pd && !cfg.incremental && !cfg.on_model) {
                        std::vector<size_t> cs_idxs;
                        Rational cs_sum = Rational::zero();
                        for (size_t i = 0; i < active.size(); ++i) {
                            int32_t l = active[i].lit;
                            int32_t v = std::abs(l);
                            bool sat_l = (v > 0 && static_cast<size_t>(v) < a.size())
                                ? ((l > 0) ? (a[static_cast<size_t>(v)] > 0) : (a[static_cast<size_t>(v)] < 0))
                                : false;
                            if (!sat_l) {
                                cs_idxs.push_back(i);
                                cs_sum = cs_sum.add(active[i].weight);
                            }
                        }
                        if (cs_idxs.empty()) {
                            return finalize_sat(upper);
                        }
                        if (cs_idxs.size() <= 12 && core_lower.add(cs_sum) >= upper) {
                            Rational w_min = active[cs_idxs[0]].weight;
                            std::vector<int32_t> cs_lits;
                            cs_lits.reserve(cs_idxs.size());
                            for (size_t ci : cs_idxs) {
                                if (active[ci].weight < w_min) w_min = active[ci].weight;
                                cs_lits.push_back(active[ci].lit);
                            }
                            for (size_t ci : cs_idxs) {
                                active[ci].weight = active[ci].weight.sub(w_min);
                            }
                            std::sort(cs_idxs.begin(), cs_idxs.end(), std::greater<size_t>());
                            for (size_t ci : cs_idxs) {
                                if (active[ci].weight.is_zero()) {
                                    active.erase(active.begin() + static_cast<ptrdiff_t>(ci));
                                }
                            }
                            // Assert hard clause (cs_0 | ... | cs_{m-1}) and add m-1 compensation softs.
                            sat->add_clause(cs_lits);
                            cs_blocked = true;
                            int32_t prev_or = cs_lits[0];
                            for (size_t j = 1; j < cs_lits.size(); ++j) {
                                int32_t aj = enc.mk_and(cs_lits[j], prev_or);
                                push_active(aj, w_min);
                                if (j + 1 < cs_lits.size()) {
                                    prev_or = enc.mk_or(prev_or, cs_lits[j]);
                                }
                            }
                            did_cs_pivot = true;
                            break;
                        }
                    }
                    Rational next_w;
                    if (sat_max_weight_below(active, true, cur_weight, next_w)) {
                        cur_weight = next_w;
                    } else {
                        return finalize_sat(upper);
                    }
                }
                break;
            }

            // UNSAT: extract core via sat->failed().
            std::vector<int32_t> core;
            for (int32_t l : assumps) {
                if (sat->failed(l)) core.push_back(l);
            }
            if (core.empty()) {
                if (cs_blocked && have_model) {
                    return finalize_sat(upper);
                }
                res.status = LBool::UNSAT;
                return res;
            }

            // Use real core rotation when enabled (not for maxresw which needs multi-weight core intact).
            if (cfg.enable_core_rotate && !is_maxresw && batch_cores.empty() && !cfg.incremental && !cfg.on_model) {
                extra_hard_added = false;
                batch_cores = collect_rotated_cores(tier_assumps, std::move(core));
                if (out_fallback_to_smt) return res;
                if (extra_hard_added) {
                    extra_hard_added = false;
                    batch_cores.clear();
                    break;
                }
                if (have_model && best_lb() >= upper) return finalize_sat(upper);
                break;
            }

            extra_hard_added = false;
            core = trim_core(std::move(core));
            if (out_fallback_to_smt) return res;
            if (extra_hard_added) {
                extra_hard_added = false;
                batch_cores.clear();
                break;
            }
            if (have_model && best_lb() >= upper) return finalize_sat(upper);

            std::unordered_set<int32_t> seen;
            std::vector<int32_t> dedup;
            for (int32_t l : core) {
                if (seen.insert(l).second) {
                    dedup.push_back(l);
                    blocked_lits.insert(l);
                }
            }
            batch_cores.push_back({std::move(dedup), Rational::zero()});
            if (batch_cores.size() >= 64) break;
        }

        if (solved_now || did_cs_pivot || batch_cores.empty()) continue;

        // Transform every harvested disjoint core according to the selected engine.
        std::unordered_map<int32_t, size_t> lit_to_idx;
        auto rebuild_map = [&]() {
            lit_to_idx.clear();
            lit_to_idx.reserve(active.size() * 2 + 1);
            for (size_t i = 0; i < active.size(); ++i) lit_to_idx[active[i].lit] = i;
        };
        rebuild_map();

        for (const auto& wc : batch_cores) {
            if (wc.lits.empty()) {
                if (cs_blocked && have_model) return finalize_sat(upper);
                res.status = LBool::UNSAT;
                return res;
            }
            std::vector<size_t> core_idxs;
            core_idxs.reserve(wc.lits.size());
            for (int32_t l : wc.lits) {
                auto it = lit_to_idx.find(l);
                if (it != lit_to_idx.end()) core_idxs.push_back(it->second);
            }
            if (core_idxs.empty()) continue;

            if (core_idxs.size() == 1) {
                size_t ci = core_idxs[0];
                Rational w_use = wc.weight.signum() > 0 ? std::min(wc.weight, active[ci].weight) : active[ci].weight;
                SatTotalizer* old_tot = active[ci].tot;
                size_t old_idx = active[ci].out_idx;
                core_lower = core_lower.add(w_use);
                active[ci].weight = active[ci].weight.sub(w_use);
                if (active[ci].weight.is_zero()) {
                    if (!old_tot) sat->add_clause({-active[ci].lit});
                    active.erase(active.begin() + static_cast<ptrdiff_t>(ci));
                }
                if (old_tot && old_idx + 1 < old_tot->size()) {
                    size_t next_idx = old_idx + 1;
                    int32_t relaxed = -old_tot->output(next_idx);
                    push_active(relaxed, w_use, old_tot, next_idx);
                }
                rebuild_map();
                if (have_model && best_lb() >= upper) return finalize_sat(upper);
                continue;
            }

            // Weighted MaxRes (`maxresw`): folds core sorted by descending weight without duplicate splits!
            if (is_maxresw) {
                std::sort(core_idxs.begin(), core_idxs.end(), [&](size_t a, size_t b) {
                    return active[a].weight > active[b].weight;
                });
                std::vector<std::pair<int32_t, Rational>> ws;
                ws.reserve(core_idxs.size());
                for (size_t ci : core_idxs) {
                    ws.emplace_back(active[ci].lit, active[ci].weight);
                }
                std::sort(core_idxs.begin(), core_idxs.end(), std::greater<size_t>());
                for (size_t ci : core_idxs) {
                    active.erase(active.begin() + static_cast<ptrdiff_t>(ci));
                }
                int32_t cur_s = ws[0].first;
                Rational cur_w = ws[0].second;
                for (size_t j = 1; j < ws.size(); ++j) {
                    int32_t nxt_s = ws[j].first;
                    Rational nxt_w = ws[j].second;
                    if (cur_w > nxt_w) {
                        push_active(cur_s, cur_w.sub(nxt_w));
                    }
                    int32_t a = enc.mk_or(cur_s, nxt_s);
                    int32_t c = enc.mk_and(cur_s, nxt_s);
                    push_active(a, nxt_w);
                    cur_s = c;
                    cur_w = nxt_w;
                }
                sat->add_clause({-cur_s});
                core_lower = core_lower.add(cur_w);
                rebuild_map();
                if (have_model && best_lb() >= upper) return finalize_sat(upper);
                continue;
            }

            // Compute w_min for this core.
            Rational w_min = active[core_idxs[0]].weight;
            for (size_t i = 1; i < core_idxs.size(); ++i) {
                if (active[core_idxs[i]].weight < w_min) w_min = active[core_idxs[i]].weight;
            }
            if (wc.weight.signum() > 0 && wc.weight < w_min) w_min = wc.weight;
            if (w_min.is_zero()) continue;

            core_lower = core_lower.add(w_min);

            struct CoreItem {
                int32_t lit;
                SatTotalizer* tot;
                size_t out_idx;
            };
            std::vector<CoreItem> items;
            items.reserve(core_idxs.size());
            for (size_t ci : core_idxs) {
                items.push_back({active[ci].lit, active[ci].tot, active[ci].out_idx});
                active[ci].weight = active[ci].weight.sub(w_min);
            }

            std::sort(core_idxs.begin(), core_idxs.end(), std::greater<size_t>());
            for (size_t ci : core_idxs) {
                if (active[ci].weight.is_zero()) {
                    active.erase(active.begin() + static_cast<ptrdiff_t>(ci));
                }
            }

            // Add blocking clause for the core (always implied by hard constraints!).
            if (!is_rc2) {
                std::vector<int32_t> blk;
                blk.reserve(items.size());
                for (const auto& ci : items) blk.push_back(-ci.lit);
                sat->add_clause(blk);
            }

            if (is_rc2 || is_rc2bin) {
                // Relax existing totalizer outputs that participated in the core.
                for (const auto& ci : items) {
                    if (ci.tot && ci.out_idx + 1 < ci.tot->size()) {
                        size_t next_idx = ci.out_idx + 1;
                        int32_t relaxed = -ci.tot->output(next_idx);
                        push_active(relaxed, w_min, ci.tot, next_idx);
                    }
                }
                if (is_rc2) {
                    std::vector<int32_t> violated;
                    violated.reserve(items.size());
                    for (const auto& ci : items) violated.push_back(-ci.lit);
                    auto tot = std::make_unique<SatTotalizer>(*sat, violated);
                    SatTotalizer* raw_tot = tot.get();
                    totalizers.push_back(std::move(tot));
                    size_t k_idx = 1;
                    // Core Exhaustion!
                    extra_hard_added = false;
                    if (exhaust_totalizer(raw_tot, w_min, k_idx)) {
                        if (out_fallback_to_smt) return res;
                        if (have_model && best_lb() >= upper) return finalize_sat(upper);
                    }
                    extra_hard_added = false;
                    if (k_idx < raw_tot->size()) {
                        int32_t next_assump = -raw_tot->output(k_idx);
                        push_active(next_assump, w_min, raw_tot, k_idx);
                    }
                } else {
                    // rc2bin: binary resolve; if > 15 outputs wrap in lazy Totalizer + exhaustion!
                    std::vector<int32_t> clits;
                    clits.reserve(items.size());
                    for (const auto& ci : items) clits.push_back(ci.lit);
                    std::vector<int32_t> us;
                    bin_resolve(clits, us);
                    if (us.size() <= 15) {
                        for (int32_t u : us) push_active(u, w_min);
                    } else {
                        std::vector<int32_t> violated;
                        violated.reserve(us.size());
                        for (int32_t u : us) violated.push_back(-u);
                        auto tot = std::make_unique<SatTotalizer>(*sat, violated);
                        SatTotalizer* raw_tot = tot.get();
                        totalizers.push_back(std::move(tot));
                        size_t k_idx = 0;
                        extra_hard_added = false;
                        if (exhaust_totalizer(raw_tot, w_min, k_idx)) {
                            if (out_fallback_to_smt) return res;
                            if (have_model && best_lb() >= upper) return finalize_sat(upper);
                        }
                        extra_hard_added = false;
                        if (k_idx < raw_tot->size()) {
                            int32_t next_assump = -raw_tot->output(k_idx);
                            push_active(next_assump, w_min, raw_tot, k_idx);
                        }
                    }
                }
            } else if (is_maxres_bin) {
                std::vector<int32_t> clits;
                clits.reserve(items.size());
                for (const auto& ci : items) clits.push_back(ci.lit);
                std::vector<int32_t> us;
                bin_resolve(clits, us);
                for (int32_t u : us) push_active(u, w_min);
            } else {
                // Standard MaxRes / pd-maxres Narodytska-Bacchus compensation clauses.
                int32_t prev_q = items[0].lit;
                for (size_t j = 1; j < items.size(); ++j) {
                    int32_t dj = sat->new_var();
                    sat->add_clause({-dj, items[j].lit, prev_q});
                    active.push_back({dj, w_min, nullptr, 0});
                    if (j + 1 < items.size()) {
                        prev_q = enc.mk_and(prev_q, items[j].lit);
                    }
                }
            }

            rebuild_map();
            if (have_model && best_lb() >= upper) return finalize_sat(upper);
        }
    }

    // Active set exhausted: verify feasibility / return optimal model.
    if (have_model && best_lb() >= upper) {
        return finalize_sat(upper);
    }
    while (!dl.expired()) {
        int fr = sat->solve();
        if (fr == SatSolver::SAT) {
            auto a = enc.snapshot_sat_assign();
            Rational cur = eval_assign_penalty(a);
            extra_hard_added = false;
            record_model(a, cur);
            if (out_fallback_to_smt) return res;
            if (extra_hard_added) continue;
            return finalize_sat(upper);
        }
        if (fr == SatSolver::UNSAT) {
            if (cs_blocked && have_model) return finalize_sat(upper);
            res.status = LBool::UNSAT;
            return res;
        }
        return finalize_unknown();
    }
    return finalize_unknown();
}

} // namespace helix::opt
