#include "theory/bv/bv_sls.hpp"
#include "logic/smtlib_constants.hpp"
#include "theory/bv/fast_bv.hpp"

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <random>
#include <string>
#include <vector>

namespace smtinterpol::bv {

namespace {

enum class Op : uint8_t {
    CONST, VAR,
    NOT, AND, OR, IMPLIES, XOR, ITE,
    EQ, DISTINCT,
    BVNOT, BVNEG, BVAND, BVOR, BVXOR, BVNAND, BVNOR, BVXNOR, BVCOMP,
    BVADD, BVSUB, BVMUL, BVUDIV, BVUREM, BVSDIV, BVSREM, BVSMOD,
    BVSHL, BVLSHR, BVASHR,
    CONCAT, EXTRACT, ZERO_EXTEND, SIGN_EXTEND, REPEAT, ROTATE_LEFT, ROTATE_RIGHT,
    BVULT, BVULE, BVUGT, BVUGE, BVSLT, BVSLE, BVSGT, BVSGE,
    BVNEGO, BVUADDO, BVSADDO, BVUSUBO, BVSSUBO, BVUMULO, BVSMULO, BVSDIVO,
};

uint32_t parse_u32(std::string_view s) {
    return static_cast<uint32_t>(std::stoul(std::string(s)));
}

struct Node {
    Op op = Op::CONST;
    bool is_bool = false;
    uint32_t width = 1;
    uint32_t idx0 = 0;
    uint32_t idx1 = 0;
    Term* term = nullptr;
    std::vector<uint32_t> children;
    std::vector<uint32_t> parents;
    FastBv val;
};

FastBv eval_node(const Node& nd, const std::vector<Node>& nodes) {
    auto ch = [&](size_t i) -> const FastBv& { return nodes[nd.children[i]].val; };
    uint32_t w = nd.width;
    auto bval = [](bool b) { return FastBv::from_u64(b ? 1ULL : 0ULL, 1); };

    switch (nd.op) {
        case Op::CONST:
        case Op::VAR:
            return nd.val;
        case Op::NOT: return bval(ch(0).is_zero());
        case Op::AND:
            for (uint32_t c : nd.children) if (nodes[c].val.is_zero()) return bval(false);
            return bval(true);
        case Op::OR:
            for (uint32_t c : nd.children) if (!nodes[c].val.is_zero()) return bval(true);
            return bval(false);
        case Op::IMPLIES: {
            bool v = !ch(nd.children.size() - 1).is_zero();
            for (int i = static_cast<int>(nd.children.size()) - 2; i >= 0; --i) {
                v = ch(static_cast<size_t>(i)).is_zero() || v;
            }
            return bval(v);
        }
        case Op::XOR: {
            bool v = !ch(0).is_zero();
            for (size_t i = 1; i < nd.children.size(); ++i) v = (v != !ch(i).is_zero());
            return bval(v);
        }
        case Op::ITE:
            return !ch(0).is_zero() ? ch(1) : ch(2);
        case Op::EQ: {
            for (size_t i = 1; i < nd.children.size(); ++i) {
                if (ch(i - 1) != ch(i)) return bval(false);
            }
            return bval(true);
        }
        case Op::DISTINCT:
            for (size_t i = 0; i < nd.children.size(); ++i) {
                for (size_t j = i + 1; j < nd.children.size(); ++j) {
                    if (ch(i) == ch(j)) return bval(false);
                }
            }
            return bval(true);
        case Op::BVNOT: return ch(0).bv_not();
        case Op::BVNEG: return ch(0).bv_neg();
        case Op::BVAND: {
            FastBv r = ch(0);
            for (size_t i = 1; i < nd.children.size(); ++i) r = r.bv_and(ch(i));
            return r;
        }
        case Op::BVOR: {
            FastBv r = ch(0);
            for (size_t i = 1; i < nd.children.size(); ++i) r = r.bv_or(ch(i));
            return r;
        }
        case Op::BVXOR: {
            FastBv r = ch(0);
            for (size_t i = 1; i < nd.children.size(); ++i) r = r.bv_xor(ch(i));
            return r;
        }
        case Op::BVNAND: return ch(0).bv_and(ch(1)).bv_not();
        case Op::BVNOR:  return ch(0).bv_or(ch(1)).bv_not();
        case Op::BVXNOR: return ch(0).bv_xor(ch(1)).bv_not();
        case Op::BVCOMP: return bval(ch(0) == ch(1));
        case Op::BVADD: {
            FastBv r = ch(0);
            for (size_t i = 1; i < nd.children.size(); ++i) r = r.bv_add(ch(i));
            return r;
        }
        case Op::BVSUB: return ch(0).bv_sub(ch(1));
        case Op::BVMUL: {
            FastBv r = ch(0);
            for (size_t i = 1; i < nd.children.size(); ++i) r = r.bv_mul(ch(i));
            return r;
        }
        case Op::BVUDIV: return ch(0).bv_udiv(ch(1));
        case Op::BVUREM: return ch(0).bv_urem(ch(1));
        case Op::BVSDIV: return ch(0).bv_sdiv(ch(1));
        case Op::BVSREM: return ch(0).bv_srem(ch(1));
        case Op::BVSMOD: return ch(0).bv_smod(ch(1));
        case Op::BVSHL:  return ch(0).bv_shl(ch(1));
        case Op::BVLSHR: return ch(0).bv_lshr(ch(1));
        case Op::BVASHR: return ch(0).bv_ashr(ch(1));
        case Op::CONCAT: {
            FastBv r = ch(0);
            for (size_t i = 1; i < nd.children.size(); ++i) r = FastBv::bv_concat(r, ch(i));
            return r;
        }
        case Op::EXTRACT: return ch(0).bv_extract(nd.idx0, nd.idx1);
        case Op::ZERO_EXTEND: return ch(0).bv_zext(w - nodes[nd.children[0]].width);
        case Op::SIGN_EXTEND: return ch(0).bv_sext(w - nodes[nd.children[0]].width);
        case Op::REPEAT: return ch(0).bv_repeat(nd.idx0);
        case Op::ROTATE_LEFT: return ch(0).bv_rol(nd.idx0);
        case Op::ROTATE_RIGHT: return ch(0).bv_ror(nd.idx0);
        case Op::BVULT: return bval(ch(0).ult(ch(1)));
        case Op::BVULE: return bval(ch(0).ule(ch(1)));
        case Op::BVUGT: return bval(ch(1).ult(ch(0)));
        case Op::BVUGE: return bval(ch(1).ule(ch(0)));
        case Op::BVSLT: return bval(ch(0).slt(ch(1)));
        case Op::BVSLE: return bval(ch(0).sle(ch(1)));
        case Op::BVSGT: return bval(ch(1).slt(ch(0)));
        case Op::BVSGE: return bval(ch(1).sle(ch(0)));
        case Op::BVNEGO:  return bval(ch(0).bv_nego());
        case Op::BVUADDO: return bval(ch(0).bv_uaddo(ch(1)));
        case Op::BVSADDO: return bval(ch(0).bv_saddo(ch(1)));
        case Op::BVUSUBO: return bval(ch(0).bv_usubo(ch(1)));
        case Op::BVSSUBO: return bval(ch(0).bv_ssubo(ch(1)));
        case Op::BVUMULO: return bval(ch(0).bv_umulo(ch(1)));
        case Op::BVSMULO: return bval(ch(0).bv_smulo(ch(1)));
        case Op::BVSDIVO: return bval(ch(0).bv_sdivo(ch(1)));
    }
    return bval(false);
}

bool classify_op(std::string_view fn, Op& out) noexcept {
    if (fn == smtlib::NOT) { out = Op::NOT; return true; }
    if (fn == smtlib::AND) { out = Op::AND; return true; }
    if (fn == smtlib::OR) { out = Op::OR; return true; }
    if (fn == smtlib::IMPLIES) { out = Op::IMPLIES; return true; }
    if (fn == smtlib::XOR) { out = Op::XOR; return true; }
    if (fn == smtlib::ITE) { out = Op::ITE; return true; }
    if (fn == smtlib::EQUALS) { out = Op::EQ; return true; }
    if (fn == smtlib::DISTINCT) { out = Op::DISTINCT; return true; }
    if (fn == smtlib::BVNOT) { out = Op::BVNOT; return true; }
    if (fn == smtlib::BVNEG) { out = Op::BVNEG; return true; }
    if (fn == smtlib::BVAND) { out = Op::BVAND; return true; }
    if (fn == smtlib::BVOR) { out = Op::BVOR; return true; }
    if (fn == smtlib::BVXOR) { out = Op::BVXOR; return true; }
    if (fn == smtlib::BVNAND) { out = Op::BVNAND; return true; }
    if (fn == smtlib::BVNOR) { out = Op::BVNOR; return true; }
    if (fn == smtlib::BVXNOR) { out = Op::BVXNOR; return true; }
    if (fn == smtlib::BVCOMP) { out = Op::BVCOMP; return true; }
    if (fn == smtlib::BVADD) { out = Op::BVADD; return true; }
    if (fn == smtlib::BVSUB) { out = Op::BVSUB; return true; }
    if (fn == smtlib::BVMUL) { out = Op::BVMUL; return true; }
    if (fn == smtlib::BVUDIV) { out = Op::BVUDIV; return true; }
    if (fn == smtlib::BVUREM) { out = Op::BVUREM; return true; }
    if (fn == smtlib::BVSDIV) { out = Op::BVSDIV; return true; }
    if (fn == smtlib::BVSREM) { out = Op::BVSREM; return true; }
    if (fn == smtlib::BVSMOD) { out = Op::BVSMOD; return true; }
    if (fn == smtlib::BVSHL) { out = Op::BVSHL; return true; }
    if (fn == smtlib::BVLSHR) { out = Op::BVLSHR; return true; }
    if (fn == smtlib::BVASHR) { out = Op::BVASHR; return true; }
    if (fn == smtlib::CONCAT) { out = Op::CONCAT; return true; }
    if (fn == smtlib::EXTRACT) { out = Op::EXTRACT; return true; }
    if (fn == smtlib::ZERO_EXTEND) { out = Op::ZERO_EXTEND; return true; }
    if (fn == smtlib::SIGN_EXTEND) { out = Op::SIGN_EXTEND; return true; }
    if (fn == smtlib::REPEAT) { out = Op::REPEAT; return true; }
    if (fn == smtlib::ROTATE_LEFT) { out = Op::ROTATE_LEFT; return true; }
    if (fn == smtlib::ROTATE_RIGHT) { out = Op::ROTATE_RIGHT; return true; }
    if (fn == smtlib::BVULT) { out = Op::BVULT; return true; }
    if (fn == smtlib::BVULE) { out = Op::BVULE; return true; }
    if (fn == smtlib::BVUGT) { out = Op::BVUGT; return true; }
    if (fn == smtlib::BVUGE) { out = Op::BVUGE; return true; }
    if (fn == smtlib::BVSLT) { out = Op::BVSLT; return true; }
    if (fn == smtlib::BVSLE) { out = Op::BVSLE; return true; }
    if (fn == smtlib::BVSGT) { out = Op::BVSGT; return true; }
    if (fn == smtlib::BVSGE) { out = Op::BVSGE; return true; }
    if (fn == smtlib::BVNEGO) { out = Op::BVNEGO; return true; }
    if (fn == smtlib::BVUADDO) { out = Op::BVUADDO; return true; }
    if (fn == smtlib::BVSADDO) { out = Op::BVSADDO; return true; }
    if (fn == smtlib::BVUSUBO) { out = Op::BVUSUBO; return true; }
    if (fn == smtlib::BVSSUBO) { out = Op::BVSSUBO; return true; }
    if (fn == smtlib::BVUMULO) { out = Op::BVUMULO; return true; }
    if (fn == smtlib::BVSMULO) { out = Op::BVSMULO; return true; }
    if (fn == smtlib::BVSDIVO) { out = Op::BVSDIVO; return true; }
    return false;
}

} // namespace

bool BvSls::try_solve(Theory& th,
                      std::span<Term* const> assertions,
                      ModelMap& out_model,
                      TerminationRequest* term_req,
                      uint32_t max_moves,
                      uint32_t max_ms) {
    out_model.clear();
    if (assertions.empty()) return false;

    const size_t max_nodes = 15000;
    std::vector<Node> nodes;
    std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq> tmap;
    std::vector<uint32_t> var_ids;
    std::vector<uint32_t> root_ids;
    bool supported = true;

    auto compile = [&](Term* root) -> uint32_t {
        struct Frame { Term* t; bool post; };
        std::vector<Frame> st{{root, false}};
        std::vector<uint32_t> rstack;
        while (!st.empty()) {
            if (!supported || nodes.size() > max_nodes) { supported = false; return 0; }
            Frame fr = st.back();
            st.pop_back();
            Term* t = fr.t;
            while (t && t->is_annotated()) t = t->as_annot()->subterm();
            if (!t || t->is_let() || t->is_quantified() || t->is_variable()) { supported = false; return 0; }
            Sort* rs = t->sort()->real_sort();
            if (!rs->is_bool_sort() && !rs->is_bitvec_sort()) { supported = false; return 0; }
            if (!fr.post) {
                if (auto it = tmap.find(t); it != tmap.end()) { rstack.push_back(it->second); continue; }
                if (t == th.true_term() || t == th.false_term() || t->is_constant()) {
                    Node nd;
                    nd.op = Op::CONST;
                    nd.is_bool = rs->is_bool_sort();
                    nd.width = nd.is_bool ? 1 : rs->bitvec_width();
                    nd.val = nd.is_bool ? FastBv::from_u64(t == th.true_term() ? 1ULL : 0ULL, 1)
                                        : FastBv::from_bigint(t->as_const()->rational().numerator(), nd.width);
                    nd.term = t;
                    uint32_t id = static_cast<uint32_t>(nodes.size());
                    nodes.push_back(std::move(nd));
                    tmap[t] = id;
                    rstack.push_back(id);
                    continue;
                }
                if (!t->is_application()) { supported = false; return 0; }
                auto* app = t->as_app();
                FunctionSymbol* fn = app->function();
                if (app->num_params() == 0 && fn->is_uninterpreted()) {
                    Node nd;
                    nd.op = Op::VAR;
                    nd.is_bool = rs->is_bool_sort();
                    nd.width = nd.is_bool ? 1 : rs->bitvec_width();
                    nd.term = t;
                    nd.val = FastBv::zero(nd.width);
                    uint32_t id = static_cast<uint32_t>(nodes.size());
                    nodes.push_back(std::move(nd));
                    tmap[t] = id;
                    var_ids.push_back(id);
                    rstack.push_back(id);
                    continue;
                }
                if (fn->is_uninterpreted()) { supported = false; return 0; }
                Op op;
                if (!classify_op(fn->name(), op)) { supported = false; return 0; }
                st.push_back({t, true});
                for (size_t i = app->num_params(); i > 0; --i) st.push_back({app->param(i - 1), false});
            } else {
                auto* app = t->as_app();
                FunctionSymbol* fn = app->function();
                size_t n = app->num_params();
                size_t base = rstack.size() - n;
                Op op;
                classify_op(fn->name(), op);
                Node nd;
                nd.op = op;
                nd.is_bool = rs->is_bool_sort();
                nd.width = nd.is_bool ? 1 : rs->bitvec_width();
                nd.term = t;
                if (op == Op::EXTRACT) {
                    nd.idx0 = parse_u32(fn->indices()[0]);
                    nd.idx1 = parse_u32(fn->indices()[1]);
                } else if (op == Op::REPEAT || op == Op::ROTATE_LEFT || op == Op::ROTATE_RIGHT) {
                    nd.idx0 = parse_u32(fn->indices()[0]);
                }
                nd.children.assign(rstack.begin() + static_cast<std::ptrdiff_t>(base), rstack.end());
                rstack.resize(base);
                uint32_t id = static_cast<uint32_t>(nodes.size());
                nodes.push_back(std::move(nd));
                for (uint32_t ch : nodes[id].children) nodes[ch].parents.push_back(id);
                tmap[t] = id;
                rstack.push_back(id);
            }
        }
        return rstack.back();
    };

    for (Term* a : assertions) {
        if (!a || a == th.true_term()) continue;
        if (a == th.false_term()) return false;
        uint32_t rid = compile(a);
        if (!supported) return false;
        root_ids.push_back(rid);
    }
    if (var_ids.empty()) return false;

    auto init_and_eval = [&](int mode, std::mt19937_64& rng) {
        for (uint32_t vid : var_ids) {
            uint32_t w = nodes[vid].width;
            if (mode == 0) nodes[vid].val = FastBv::zero(w);
            else if (mode == 1) nodes[vid].val = FastBv::ones(w);
            else nodes[vid].val = FastBv::random(rng, w);
        }
        for (auto& nd : nodes) {
            if (nd.op != Op::CONST && nd.op != Op::VAR) nd.val = eval_node(nd, nodes);
        }
    };

    std::vector<uint8_t> mark(nodes.size(), 0);
    std::vector<uint32_t> queue;
    auto set_var = [&](uint32_t vid, const FastBv& new_val) {
        if (nodes[vid].val == new_val) return;
        nodes[vid].val = new_val;
        queue.clear();
        for (uint32_t p : nodes[vid].parents) {
            if (!mark[p]) { mark[p] = 1; queue.push_back(p); }
        }
        for (size_t i = 0; i < queue.size(); ++i) {
            uint32_t u = queue[i];
            for (uint32_t p : nodes[u].parents) {
                if (!mark[p]) { mark[p] = 1; queue.push_back(p); }
            }
        }
        std::sort(queue.begin(), queue.end());
        for (uint32_t u : queue) {
            nodes[u].val = eval_node(nodes[u], nodes);
            mark[u] = 0;
        }
    };

    std::mt19937_64 rng(0x51a5c0de9e3779b9ULL);
    auto t0 = std::chrono::steady_clock::now();
    std::vector<uint32_t> unsat_roots;
    auto refresh_unsat = [&]() {
        unsat_roots.clear();
        for (uint32_t rid : root_ids) {
            if (nodes[rid].val.is_zero()) unsat_roots.push_back(rid);
        }
    };

    init_and_eval(0, rng);
    refresh_unsat();

    // Zero-alloc FastBv target propagation walk with essential-input awareness (Bitwuzla BvPropSolver style)
    auto pick_move = [&](uint32_t root, uint32_t& out_var, FastBv& out_val) -> bool {
        uint32_t cur = root;
        FastBv target = FastBv::from_u64(1ULL, 1);
        for (int depth = 0; depth < 128; ++depth) {
            const Node& nd = nodes[cur];
            uint32_t w = nd.width;
            if (nd.op == Op::CONST) return false;
            if (nd.op == Op::VAR) {
                out_var = cur;
                out_val = (rng() % 12 == 0) ? nd.val.flip_bit(static_cast<uint32_t>(rng())) : target;
                return true;
            }
            if (nd.children.empty()) return false;
            auto non_const = [&](size_t i) { return nodes[nd.children[i]].op != Op::CONST; };
            auto choose_child = [&](auto&& pred) -> int {
                std::vector<size_t> cands;
                for (size_t i = 0; i < nd.children.size(); ++i) {
                    if (non_const(i) && pred(i)) cands.push_back(i);
                }
                if (cands.empty()) {
                    for (size_t i = 0; i < nd.children.size(); ++i) if (non_const(i)) cands.push_back(i);
                }
                if (cands.empty()) return -1;
                return static_cast<int>(cands[static_cast<size_t>(rng() % cands.size())]);
            };

            switch (nd.op) {
                case Op::NOT:
                    cur = nd.children[0];
                    target = FastBv::from_u64(target.is_zero() ? 1ULL : 0ULL, 1);
                    break;
                case Op::AND:
                case Op::OR: {
                    int ci = target.is_zero()
                                 ? choose_child([&](size_t i) { return !nodes[nd.children[i]].val.is_zero(); })
                                 : choose_child([&](size_t i) { return nodes[nd.children[i]].val.is_zero(); });
                    if (ci < 0) return false;
                    cur = nd.children[ci];
                    break;
                }
                case Op::IMPLIES: {
                    size_t n = nd.children.size();
                    int ci = choose_child([&](size_t i) {
                        bool is_last = (i + 1 == n);
                        return target.is_zero() ? (is_last ? !nodes[nd.children[i]].val.is_zero()
                                                           : nodes[nd.children[i]].val.is_zero())
                                                : true;
                    });
                    if (ci < 0) return false;
                    cur = nd.children[ci];
                    if (static_cast<size_t>(ci) + 1 != n) {
                        target = FastBv::from_u64(target.is_zero() ? 1ULL : 0ULL, 1);
                    }
                    break;
                }
                case Op::XOR: {
                    int ci = choose_child([&](size_t) { return true; });
                    if (ci < 0) return false;
                    bool other = false;
                    for (size_t i = 0; i < nd.children.size(); ++i) {
                        if (static_cast<int>(i) != ci) other = (other != !nodes[nd.children[i]].val.is_zero());
                    }
                    cur = nd.children[ci];
                    target = FastBv::from_u64(((!target.is_zero()) != other) ? 1ULL : 0ULL, 1);
                    break;
                }
                case Op::ITE: {
                    bool cond = !nodes[nd.children[0]].val.is_zero();
                    size_t active = cond ? 1 : 2;
                    size_t other = cond ? 2 : 1;
                    bool other_matches = (nodes[nd.children[other]].val == target);
                    if (non_const(0) && (other_matches || !non_const(active) || rng() % 5 == 0)) {
                        cur = nd.children[0];
                        target = FastBv::from_u64(cond ? 0ULL : 1ULL, 1);
                    } else if (non_const(active)) {
                        cur = nd.children[active];
                    } else return false;
                    break;
                }
                case Op::EQ:
                case Op::BVCOMP: {
                    int ci = choose_child([&](size_t) { return true; });
                    if (ci < 0) return false;
                    size_t oi = (ci == 0) ? 1 : static_cast<size_t>(ci - 1);
                    const FastBv& ov = nodes[nd.children[oi]].val;
                    cur = nd.children[ci];
                    target = !target.is_zero() ? ov : ((rng() % 2 == 0) ? ov.flip_bit(static_cast<uint32_t>(rng()))
                                                                       : ov.bv_add(FastBv::one(ov.width())));
                    break;
                }
                case Op::DISTINCT: {
                    int ci = choose_child([&](size_t) { return true; });
                    if (ci < 0) return false;
                    size_t oi = (ci == 0) ? 1 : 0;
                    const FastBv& ov = nodes[nd.children[oi]].val;
                    cur = nd.children[ci];
                    target = target.is_zero() ? ov : ov.bv_add(FastBv::one(ov.width()));
                    break;
                }
                case Op::BVNOT: cur = nd.children[0]; target = target.bv_not(); break;
                case Op::BVNEG: cur = nd.children[0]; target = target.bv_neg(); break;
                case Op::BVNAND:
                case Op::BVNOR:
                case Op::BVXNOR: {
                    int ci = choose_child([&](size_t) { return true; });
                    if (ci < 0) return false;
                    if (nd.children.size() == 2) {
                        const FastBv& s = nodes[nd.children[1 - ci]].val;
                        FastBv nt = target.bv_not();
                        cur = nd.children[ci];
                        if (nd.op == Op::BVXNOR) target = nt.bv_xor(s);
                        else if (nd.op == Op::BVNAND) target = nt.bv_or(s.bv_not());
                        else target = nt.bv_and(s.bv_not());
                    } else return false;
                    break;
                }
                case Op::BVADD: {
                    int ci = choose_child([&](size_t) { return true; });
                    if (ci < 0) return false;
                    FastBv other = FastBv::zero(w);
                    for (size_t i = 0; i < nd.children.size(); ++i) {
                        if (static_cast<int>(i) != ci) other = other.bv_add(nodes[nd.children[i]].val);
                    }
                    cur = nd.children[ci];
                    target = target.bv_sub(other);
                    break;
                }
                case Op::BVSUB: {
                    int ci = choose_child([&](size_t) { return true; });
                    if (ci < 0) return false;
                    const FastBv& s = nodes[nd.children[1 - ci]].val;
                    cur = nd.children[ci];
                    target = (ci == 0) ? target.bv_add(s) : s.bv_sub(target);
                    break;
                }
                case Op::BVXOR: {
                    int ci = choose_child([&](size_t) { return true; });
                    if (ci < 0) return false;
                    FastBv other = FastBv::zero(w);
                    for (size_t i = 0; i < nd.children.size(); ++i) {
                        if (static_cast<int>(i) != ci) other = other.bv_xor(nodes[nd.children[i]].val);
                    }
                    cur = nd.children[ci];
                    target = target.bv_xor(other);
                    break;
                }
                case Op::BVAND: {
                    int ci = choose_child([&](size_t) { return true; });
                    if (ci < 0) return false;
                    cur = nd.children[ci];
                    if (nd.children.size() == 2) {
                        const FastBv& s = nodes[nd.children[1 - ci]].val;
                        FastBv not_s = s.bv_not();
                        if (target.bv_and(s) == target) {
                            // Keep bits where s==1 exact, diversify bits where s==0
                            target = target.bv_or(FastBv::random(rng, w).bv_and(not_s));
                        } else {
                            // Concise move: set required 1-bits while keeping compatible bits
                            target = nodes[cur].val.bv_and(not_s).bv_or(target);
                        }
                    } else target = nodes[cur].val.flip_bit(static_cast<uint32_t>(rng()));
                    break;
                }
                case Op::BVOR: {
                    int ci = choose_child([&](size_t) { return true; });
                    if (ci < 0) return false;
                    cur = nd.children[ci];
                    if (nd.children.size() == 2) {
                        const FastBv& s = nodes[nd.children[1 - ci]].val;
                        FastBv not_s = s.bv_not();
                        if (target.bv_or(s) == target) {
                            target = target.bv_and(FastBv::random(rng, w).bv_or(not_s));
                        } else {
                            target = nodes[cur].val.bv_or(s).bv_and(target);
                        }
                    } else target = nodes[cur].val.flip_bit(static_cast<uint32_t>(rng()));
                    break;
                }
                case Op::BVMUL: {
                    int ci = choose_child([&](size_t) { return true; });
                    if (ci < 0) return false;
                    cur = nd.children[ci];
                    if (nd.children.size() == 2) {
                        const FastBv& s = nodes[nd.children[1 - ci]].val;
                        FastBv inv;
                        if (s.try_modinv(inv)) {
                            target = target.bv_mul(inv);
                            break;
                        }
                        if (!s.is_zero() && target.bv_urem(s).is_zero()) {
                            target = target.bv_udiv(s);
                            break;
                        }
                    }
                    target = (rng() % 2 == 0) ? nodes[cur].val.flip_bit(static_cast<uint32_t>(rng()))
                                              : FastBv::random(rng, w);
                    break;
                }
                case Op::BVUDIV: {
                    int ci = choose_child([&](size_t) { return true; });
                    if (ci < 0) return false;
                    const FastBv& s = nodes[nd.children[1 - ci]].val;
                    cur = nd.children[ci];
                    if (ci == 0) {
                        target = s.is_zero() ? FastBv::random(rng, w) : target.bv_mul(s);
                    } else {
                        target = target.is_all1() ? FastBv::zero(w)
                               : (target.is_zero() ? s.bv_add(FastBv::one(w)) : s.bv_udiv(target));
                    }
                    break;
                }
                case Op::BVUREM: {
                    int ci = choose_child([&](size_t) { return true; });
                    if (ci < 0) return false;
                    const FastBv& s = nodes[nd.children[1 - ci]].val;
                    cur = nd.children[ci];
                    if (ci == 0) {
                        target = s.is_zero() ? target : target.bv_urem(s);
                    } else {
                        FastBv diff = s.bv_sub(target);
                        target = (target == s) ? FastBv::zero(w) : (diff.is_zero() ? FastBv::one(w) : diff);
                    }
                    break;
                }
                case Op::CONCAT: {
                    if (nd.children.size() != 2) {
                        int ci = choose_child([&](size_t) { return true; });
                        if (ci < 0) return false;
                        cur = nd.children[ci];
                        target = FastBv::random(rng, nodes[cur].width);
                    } else {
                        uint32_t lw = nodes[nd.children[1]].width;
                        uint32_t hw = nodes[nd.children[0]].width;
                        int ci = choose_child([&](size_t) { return true; });
                        if (ci < 0) return false;
                        cur = nd.children[ci];
                        target = (ci == 0) ? target.bv_extract(hw + lw - 1, lw)
                                           : target.bv_extract(lw - 1, 0);
                    }
                    break;
                }
                case Op::EXTRACT: {
                    uint32_t cw = nodes[nd.children[0]].width;
                    uint32_t lo = nd.idx1;
                    uint32_t hi = nd.idx0;
                    const FastBv& old = nodes[nd.children[0]].val;
                    FastBv res = target;
                    if (lo > 0) res = FastBv::bv_concat(res, old.bv_extract(lo - 1, 0));
                    if (hi + 1 < cw) res = FastBv::bv_concat(old.bv_extract(cw - 1, hi + 1), res);
                    cur = nd.children[0];
                    target = std::move(res);
                    break;
                }
                case Op::ZERO_EXTEND:
                case Op::SIGN_EXTEND:
                    cur = nd.children[0];
                    target = target.bv_extract(nodes[cur].width - 1, 0);
                    break;
                case Op::ROTATE_LEFT:
                    cur = nd.children[0];
                    target = target.bv_ror(nd.idx0);
                    break;
                case Op::ROTATE_RIGHT:
                    cur = nd.children[0];
                    target = target.bv_rol(nd.idx0);
                    break;
                case Op::BVSHL:
                case Op::BVLSHR:
                case Op::BVASHR: {
                    int ci = choose_child([&](size_t) { return true; });
                    if (ci < 0) return false;
                    cur = nd.children[ci];
                    if (ci == 0) {
                        const FastBv& s = nodes[nd.children[1]].val;
                        if (s.ult(FastBv::from_u64(w, w))) {
                            target = (nd.op == Op::BVSHL) ? target.bv_lshr(s) : target.bv_shl(s);
                        } else target = FastBv::random(rng, w);
                    } else {
                        target = FastBv::from_u64(rng() % (w + 1), w);
                    }
                    break;
                }
                case Op::BVNEGO:
                    cur = nd.children[0];
                    target = !target.is_zero() ? FastBv::min_signed(nodes[cur].width)
                                               : FastBv::zero(nodes[cur].width);
                    break;
                case Op::BVSDIVO: {
                    int ci = choose_child([&](size_t) { return true; });
                    if (ci < 0) return false;
                    cur = nd.children[ci];
                    uint32_t cw = nodes[cur].width;
                    if (!target.is_zero()) target = (ci == 0) ? FastBv::min_signed(cw) : FastBv::ones(cw);
                    else target = FastBv::zero(cw);
                    break;
                }
                case Op::BVULT:
                case Op::BVULE:
                case Op::BVUGT:
                case Op::BVUGE:
                case Op::BVSLT:
                case Op::BVSLE:
                case Op::BVSGT:
                case Op::BVSGE:
                case Op::BVUSUBO: {
                    int ci = choose_child([&](size_t) { return true; });
                    if (ci < 0) return false;
                    uint32_t cw = nodes[nd.children[ci]].width;
                    const FastBv& s = nodes[nd.children[1 - ci]].val;
                    bool want_true = !target.is_zero();
                    bool strict = (nd.op == Op::BVULT || nd.op == Op::BVUGT ||
                                   nd.op == Op::BVSLT || nd.op == Op::BVSGT || nd.op == Op::BVUSUBO);
                    bool is_lt_form = (nd.op == Op::BVULT || nd.op == Op::BVULE ||
                                       nd.op == Op::BVSLT || nd.op == Op::BVSLE || nd.op == Op::BVUSUBO);
                    bool need_less = want_true ? (ci == 0 ? is_lt_form : !is_lt_form)
                                               : (ci == 0 ? !is_lt_form : is_lt_form);
                    cur = nd.children[ci];
                    target = need_less ? (strict ? s.bv_sub(FastBv::one(cw)) : s)
                                       : (strict ? s.bv_add(FastBv::one(cw)) : s);
                    break;
                }
                default: {
                    int ci = choose_child([&](size_t) { return true; });
                    if (ci < 0) return false;
                    cur = nd.children[ci];
                    target = (rng() % 2 == 0) ? nodes[cur].val.flip_bit(static_cast<uint32_t>(rng()))
                                              : FastBv::random(rng, nodes[cur].width);
                    break;
                }
            }
        }
        return false;
    };

    for (uint32_t move = 0; move < max_moves; ++move) {
        if (unsat_roots.empty()) {
            for (uint32_t vid : var_ids) {
                const Node& nd = nodes[vid];
                Term* v = nd.is_bool ? static_cast<Term*>(nd.val.is_zero() ? th.false_term() : th.true_term())
                                     : static_cast<Term*>(th.bitvec_const(nd.val.to_bigint(), nd.width));
                out_model.emplace(nd.term, v);
            }
            return true;
        }
        if ((move & 511u) == 0) {
            if (term_req && term_req->is_termination_requested()) return false;
            auto now = std::chrono::steady_clock::now();
            if (std::chrono::duration_cast<std::chrono::milliseconds>(now - t0).count() >= max_ms) {
                return false;
            }
        }
        if (move > 0 && (move % 2000) == 0) {
            init_and_eval(static_cast<int>((move / 2000) % 3), rng);
            refresh_unsat();
            continue;
        }
        uint32_t rid = unsat_roots[rng() % unsat_roots.size()];
        uint32_t vid = 0;
        FastBv new_val;
        if (pick_move(rid, vid, new_val)) {
            set_var(vid, new_val);
        } else {
            uint32_t rv = var_ids[rng() % var_ids.size()];
            set_var(rv, nodes[rv].val.flip_bit(static_cast<uint32_t>(rng())));
        }
        refresh_unsat();
    }
    return false;
}

} // namespace smtinterpol::bv
