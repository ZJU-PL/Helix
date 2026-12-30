#include "opt/sat_cnf_encoder.hpp"
#include "logic/pb_utils.hpp"
#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "sat/sat_solver_factory.hpp"
#include "util/logger.hpp"

#include <algorithm>
#include <cmath>
#include <random>
#include <sstream>

namespace helix::opt {

namespace sat_detail {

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

SatTotalizer::SatTotalizer(SatSolver& s, const std::vector<int32_t>& inputs) : sat(s) {
    if (!inputs.empty()) {
        root = build(inputs, 0, inputs.size());
    }
}


int32_t SatTotalizer::output(size_t idx) {
    ensure_bound(idx + 1);
    return root->outputs[idx];
}

void SatTotalizer::ensure_bound(size_t bound) {
    if (!root) return;
    increase_node(root.get(), std::min(bound, root->num_inputs));
}

std::unique_ptr<SatTotalizer::Node> SatTotalizer::build(const std::vector<int32_t>& inputs, size_t lo, size_t hi) {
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

void SatTotalizer::increase_node(Node* n, size_t bound) {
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

SatCnfEncoder::SatCnfEncoder(Theory& th, SatSolver& sat, bool record_clauses)
    : th_(th), sat_(sat), record_clauses_(record_clauses) {
    true_lit_ = sat_.new_var();
    false_lit_ = -true_lit_;
    emit_clause({true_lit_});
}


void SatCnfEncoder::emit_clause(std::initializer_list<int32_t> lits) {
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

void SatCnfEncoder::emit_clause_vec(const std::vector<int32_t>& lits) {
    sat_.add_clause(lits);
    if (record_clauses_) {
        hard_clauses_.push_back(lits);
    }
    if (lits.size() == 2) {
        binary_clauses_.emplace_back(lits[0], lits[1]);
    }
}

int32_t SatCnfEncoder::var_for_fun(FunctionSymbol* fn) {
    auto it = fun_to_var_.find(fn);
    if (it != fun_to_var_.end()) return it->second;
    int32_t v = sat_.new_var();
    fun_to_var_.emplace(fn, v);
    var_funs_.emplace_back(fn, v);
    return v;
}

int32_t SatCnfEncoder::lookup_var(FunctionSymbol* fn) const {
    auto it = fun_to_var_.find(fn);
    return it == fun_to_var_.end() ? 0 : it->second;
}

int32_t SatCnfEncoder::mk_and(int32_t a, int32_t b) {
    if (a == false_lit_ || b == false_lit_ || a == -b) return false_lit_;
    if (a == true_lit_) return b;
    if (b == true_lit_ || a == b) return a;
    int32_t g = sat_.new_var();
    emit_clause({-g, a});
    emit_clause({-g, b});
    emit_clause({g, -a, -b});
    return g;
}

int32_t SatCnfEncoder::mk_or(int32_t a, int32_t b) {
    if (a == true_lit_ || b == true_lit_ || a == -b) return true_lit_;
    if (a == false_lit_) return b;
    if (b == false_lit_ || a == b) return a;
    int32_t g = sat_.new_var();
    emit_clause({g, -a});
    emit_clause({g, -b});
    emit_clause({-g, a, b});
    return g;
}

int32_t SatCnfEncoder::mk_xor(int32_t a, int32_t b) {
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

int32_t SatCnfEncoder::mk_maj(int32_t a, int32_t b, int32_t c) {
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

int32_t SatCnfEncoder::mk_ite(int32_t c, int32_t t, int32_t e) {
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

int32_t SatCnfEncoder::mk_and_vec(const std::vector<int32_t>& lits) {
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

int32_t SatCnfEncoder::mk_or_vec(const std::vector<int32_t>& lits) {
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
int32_t SatCnfEncoder::encode_pb_le_bidir(const std::vector<int32_t>& lits,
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
void SatCnfEncoder::assert_pb_le_top(const std::vector<int32_t>& lits,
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

int32_t SatCnfEncoder::encode(Term* t) {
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
void SatCnfEncoder::assert_formula(Term* t) {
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


OptModelSnapshot SatCnfEncoder::extract_model(const std::vector<int8_t>& assign) const {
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

std::vector<int8_t> SatCnfEncoder::snapshot_sat_assign() const {
    int32_t nv = sat_.num_vars();
    std::vector<int8_t> a(static_cast<size_t>(nv) + 1, -1);
    for (int32_t v = 1; v <= nv; ++v) {
        int32_t val = sat_.value(v);
        a[static_cast<size_t>(v)] = (val > 0) ? 1 : -1;
    }
    return a;
}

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

} // namespace sat_detail

using namespace sat_detail;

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

} // namespace helix::opt
