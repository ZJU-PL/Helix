#include "fo/fo_avatar.hpp"

#include "logic/function_symbol.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/sort.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "option/option_map.hpp"
#include "smtlib2/helix_solver.hpp"
#include "util/logger.hpp"

#include <algorithm>
#include <array>
#include <functional>
#include <numeric>
#include <sstream>

namespace helix::fo {

namespace {

int fo_cadical_timeout_cb(void* state) {
    auto* th = static_cast<TimeoutHandler*>(state);
    return (th && th->is_termination_requested()) ? 1 : 0;
}

struct LitUF {
    std::vector<uint32_t> p;
    explicit LitUF(size_t n) : p(n) { std::iota(p.begin(), p.end(), 0u); }
    uint32_t find(uint32_t x) {
        while (p[x] != x) {
            p[x] = p[p[x]];
            x = p[x];
        }
        return x;
    }
    void unite(uint32_t a, uint32_t b) {
        a = find(a);
        b = find(b);
        if (a != b) p[b] = a;
    }
};

std::string canonical_lits_key(const std::vector<FoLit>& lits) {
    std::ostringstream os;
    for (const FoLit& l : lits) {
        os << (l.positive ? '+' : '-') << (l.is_eq ? 'E' : 'P')
           << l.lhs << ':' << l.rhs << ';';
    }
    return os.str();
}

struct VecU32Hash {
    size_t operator()(const std::vector<uint32_t>& v) const noexcept {
        uint64_t h = static_cast<uint64_t>(v.size()) * 0x9e3779b97f4a7c15ULL;
        for (uint32_t x : v) {
            h ^= static_cast<uint64_t>(x) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return static_cast<size_t>(h);
    }
};

// Clone all user sorts, datatypes, defined sorts, and uninterpreted function declarations
// from `src` Theory into a fresh isolated `HelixSolver`.
} // namespace

void clone_theory_decls_for_fo(const Theory& src, HelixSolver& dst) {
    const std::string logic_name = src.has_logic() ? src.logic().name() : std::string("ALL");
    dst.set_logic(logic_name);

    std::unordered_map<SortSymbol*, SortSymbol*> dt_sym_map;
    std::unordered_map<SortSymbol*, Sort*> dt_var_map;
    std::vector<SortSymbol*> defined_sorts;

    for (const auto& e : src.declared_sorts()) {
        SortSymbol* ss = e.value;
        if (ss->is_internal()) continue;
        if (ss->is_defined()) {
            defined_sorts.push_back(ss);
            continue;
        }
        if (ss->is_datatype()) {
            dt_sym_map[ss] = dst.theory().declare_datatype_symbol(ss->name(), ss->num_params());
        } else {
            dst.declare_sort(ss->name(), ss->num_params());
        }
    }

    std::function<Sort*(Sort*)> clone_sort = [&](Sort* s) -> Sort* {
        Sort* rs = s->real_sort();
        if (rs->symbol()->is_sort_variable()) {
            if (auto vit = dt_var_map.find(rs->symbol()); vit != dt_var_map.end()) return vit->second;
        }
        std::vector<Sort*> cargs;
        cargs.reserve(rs->num_args());
        for (Sort* a : rs->args()) cargs.push_back(clone_sort(a));
        return dst.theory().get_sort(rs->name(), rs->indices(), cargs);
    };

    for (const auto& [old_sym, new_sym] : dt_sym_map) {
        std::vector<Sort*> new_params;
        dt_var_map.clear();
        for (uint32_t pi = 0; pi < old_sym->dt_params().size(); ++pi) {
            Sort* op = old_sym->dt_params()[pi];
            Sort* np = dst.theory().create_sort_variable(op->name(), pi);
            dt_var_map[op->symbol()] = np;
            new_params.push_back(np);
        }
        std::vector<DataTypeConstructor> new_ctors;
        for (const auto& oc : old_sym->dt_constructors()) {
            DataTypeConstructor nc;
            nc.name = dst.theory().intern_string(oc.name);
            for (size_t si = 0; si < oc.selectors.size(); ++si) {
                nc.selectors.push_back(dst.theory().intern_string(oc.selectors[si]));
                nc.selector_sorts.push_back(clone_sort(oc.selector_sorts[si]));
            }
            new_ctors.push_back(std::move(nc));
        }
        dst.theory().register_datatype_constructors(new_sym, new_params, new_ctors);
    }
    dt_var_map.clear();

    for (SortSymbol* ds : defined_sorts) {
        if (ds->num_params() == 0 && ds->definition()) {
            dst.define_sort(ds->name(), {}, clone_sort(ds->definition()));
        }
    }

    for (FunctionSymbol* fsym : src.all_declared_funs_order()) {
        if (!fsym->is_uninterpreted() || fsym->is_defined() ||
            fsym->is_constructor() || fsym->is_selector() || fsym->is_tester()) {
            continue;
        }
        std::vector<Sort*> ps;
        ps.reserve(fsym->num_params());
        for (Sort* s : fsym->param_sorts()) ps.push_back(clone_sort(s));
        dst.declare_fun(fsym->name(), ps, clone_sort(fsym->return_sort()));
    }
}

namespace {
} // namespace

// Isolated lightweight HelixSolver oracle for AVATAR-modulo-Helix ground theory checks.
// Instantiated lazily ONLY when `tctx->has_theory == true` and at least one ground theory
// literal is active in CaDiCaL's propositional model.
struct FoAvatar::TheoryOracle {
    static constexpr uint32_t kMaxTheoryChecks = 64;
    static constexpr size_t kMaxSatCache = 16;

    // Destruction order matters: worker_ -> opts_ -> logger_.
    DefaultLogger logger_;
    std::unique_ptr<OptionMap> opts_;
    std::unique_ptr<HelixSolver> worker_;

    const FoTermArena* arena_ = nullptr;
    const FoTheoryContext* tctx_ = nullptr;
    bool initialized_ = false;
    bool broken_ = false;
    uint32_t checks_done_ = 0;
    uint64_t assump_ctr_ = 0;

    std::unordered_map<const Sort*, Sort*> sort_cache_;
    std::unordered_map<const FunctionSymbol*, FunctionSymbol*> fun_cache_;
    std::unordered_map<FoSymId, FunctionSymbol*> skolem_cache_;
    std::unordered_map<FoTermId, Term*> term_cache_;
    // Signed SAT literal (+v / -v) -> Bool assumption constant in `worker_` (or nullptr if untranslatable)
    std::unordered_map<int32_t, Term*> sat_lit_to_assump_;
    std::unordered_map<Term*, int32_t, TermPtrHash, TermPtrEq> assump_to_sat_lit_;
    // Recent SAT-verified sorted active literal sets for O(N) subset cache hits
    std::vector<std::vector<int32_t>> sat_cache_;

    TheoryOracle(const FoTermArena* arena, const FoTheoryContext* tctx)
        : arena_(arena), tctx_(tctx) {}

    bool ensure_init() {
        if (broken_) return false;
        if (initialized_) return true;
        if (!arena_ || !tctx_ || !tctx_->has_theory || !tctx_->src_theory) {
            broken_ = true;
            return false;
        }
        try {
            logger_.set_loglevel(LogProxy::LOGLEVEL_OFF);
            opts_ = std::make_unique<OptionMap>(logger_, false);
            opts_->set(smtlib::PRODUCE_MODELS, false);
            opts_->set(smtlib::PRODUCE_PROOFS, false);
            opts_->set(smtlib::PRODUCE_UNSAT_CORES, false);
            opts_->set(smtlib::PRODUCE_INTERPOLANTS, false);
            opts_->set(smtlib::MODEL_CHECK_MODE, false);
            opts_->set(smtlib::PROOF_CHECK_MODE, false);
            opts_->set(smtlib::STRICT_LOGIC_CHECK, false);
            opts_->set(smtlib::SYGUS_INFERENCE, std::string("off"));
            opts_->set(smtlib::INDUCT_MODE, std::string("off"));
            opts_->set(smtlib::FMB_MODE, std::string("off"));
            opts_->set(smtlib::FO_SUP_MODE, std::string("off"));
            opts_->set(":produce-unsat-assumptions", true);
            opts_->set(":core.minimize", false);
            opts_->set(smtlib::TIMEOUT, int64_t{40});

            worker_ = std::make_unique<HelixSolver>(*opts_);
            clone_theory_decls_for_fo(*tctx_->src_theory, *worker_);
            initialized_ = true;
            return true;
        } catch (const std::exception&) {
            broken_ = true;
            return false;
        }
    }

    Sort* clone_sort(Sort* s) {
        if (!s) return nullptr;
        Sort* rs = s->real_sort();
        if (auto it = sort_cache_.find(rs); it != sort_cache_.end()) return it->second;
        std::vector<Sort*> cargs;
        cargs.reserve(rs->num_args());
        for (Sort* a : rs->args()) cargs.push_back(clone_sort(a));
        Sort* res = worker_->theory().get_sort(rs->name(), rs->indices(), cargs);
        sort_cache_[rs] = res;
        return res;
    }

    Sort* sort_for_fo_sort(FoSortId sid) {
        if (sid == kBoolSortId || sid == tctx_->bool_proxy_sort) {
            return worker_->theory().bool_sort();
        }
        if (sid >= tctx_->sort_to_helix.size() || !tctx_->sort_to_helix[sid]) return nullptr;
        return clone_sort(tctx_->sort_to_helix[sid]);
    }

    FunctionSymbol* clone_fun(FunctionSymbol* fn) {
        if (!fn) return nullptr;
        if (auto it = fun_cache_.find(fn); it != fun_cache_.end()) return it->second;
        Theory& dst = worker_->theory();
        std::vector<Sort*> p_sorts;
        p_sorts.reserve(fn->num_params());
        for (Sort* ps : fn->param_sorts()) p_sorts.push_back(clone_sort(ps));
        Sort* ret_sort = clone_sort(fn->return_sort());

        FunctionSymbol* res = nullptr;
        if (fn->is_model_value()) {
            res = dst.get_or_create_model_value(fn->name(), ret_sort);
        } else if (fn->is_intern() || fn->is_constructor() || fn->is_selector() || fn->is_tester()) {
            if (fn->is_uninterpreted_internal()) {
                res = dst.get_or_create_instantiated_fun(
                    fn->name(), fn->indices(), p_sorts, ret_sort, fn->flags());
            } else {
                if (fn->is_return_overload() || fn->is_constructor()) {
                    res = dst.get_function_with_result(fn->name(), fn->indices(), ret_sort, p_sorts);
                }
                if (!res) {
                    res = dst.get_function_with_result(fn->name(), fn->indices(), nullptr, p_sorts);
                }
                if (!res) {
                    res = dst.get_function_with_result(fn->name(), fn->indices(), ret_sort, p_sorts);
                }
            }
        } else if (fn->indices().empty()) {
            res = dst.get_function_with_result(fn->name(), {}, nullptr, p_sorts);
            if (res && !res->return_sort()->equals_sort(ret_sort)) {
                res = dst.get_function_with_result(fn->name(), {}, ret_sort, p_sorts);
            }
            if (!res) {
                res = dst.declare_fun(fn->name(), p_sorts, ret_sort);
            }
        } else {
            res = dst.get_or_create_instantiated_fun(
                fn->name(), fn->indices(), p_sorts, ret_sort, fn->flags());
        }
        fun_cache_[fn] = res;
        return res;
    }

    Term* clone_const(Term* ct) {
        if (!ct || !ct->is_constant()) return nullptr;
        Theory& dst = worker_->theory();
        const auto* c = ct->as_const();
        Sort* cs = clone_sort(c->sort());
        switch (c->const_kind()) {
            case ConstantKind::Numeral:
                return dst.numeral(c->as_bigint(), cs);
            case ConstantKind::Decimal:
                return dst.decimal(c->raw_string());
            case ConstantKind::RationalVal:
                return dst.constant(c->rational(), cs);
            case ConstantKind::BitVec:
                return dst.bitvec_const(c->as_bigint(), cs->bitvec_width());
            default:
                return nullptr;
        }
    }

    Term* reconstruct_term(FoTermId t) {
        if (is_var(t) || t == kNullTerm) return nullptr;
        if (auto it = term_cache_.find(t); it != term_cache_.end()) return it->second;

        const FoSymId sid = arena_->sym_of(t);
        const FoSymInfo& si = arena_->sym_info(sid);
        if (si.is_aux_def) {
            term_cache_[t] = nullptr;
            return nullptr;
        }

        Theory& dst = worker_->theory();
        Term* res = nullptr;
        if (sid == tctx_->bool_true_sym) {
            res = dst.true_term();
        } else if (sid == tctx_->bool_false_sym) {
            res = dst.false_term();
        } else if (sid < tctx_->sym_to_helix_const.size() && tctx_->sym_to_helix_const[sid]) {
            res = clone_const(tctx_->sym_to_helix_const[sid]);
        } else {
            std::vector<Term*> cargs;
            auto fargs = arena_->args(t);
            cargs.reserve(fargs.size());
            for (FoTermId a : fargs) {
                Term* ca = reconstruct_term(a);
                if (!ca) {
                    term_cache_[t] = nullptr;
                    return nullptr;
                }
                cargs.push_back(ca);
            }
            if (sid < tctx_->sym_to_helix_fn.size() && tctx_->sym_to_helix_fn[sid]) {
                FunctionSymbol* cfn = clone_fun(tctx_->sym_to_helix_fn[sid]);
                if (cfn) res = dst.term(cfn, cargs);
            } else if (si.is_skolem) {
                FunctionSymbol* sk_fn = nullptr;
                if (auto sit = skolem_cache_.find(sid); sit != skolem_cache_.end()) {
                    sk_fn = sit->second;
                } else {
                    std::vector<Sort*> ps;
                    ps.reserve(si.arg_sorts.size());
                    bool sorts_ok = true;
                    for (FoSortId as : si.arg_sorts) {
                        Sort* hs = sort_for_fo_sort(as);
                        if (!hs) { sorts_ok = false; break; }
                        ps.push_back(hs);
                    }
                    Sort* rs = sort_for_fo_sort(si.ret_sort);
                    if (sorts_ok && rs) {
                        sk_fn = dst.declare_fun("@fo_av_sk_" + std::to_string(sid), ps, rs);
                        skolem_cache_[sid] = sk_fn;
                    }
                }
                if (sk_fn) res = dst.term(sk_fn, cargs);
            }
        }

        term_cache_[t] = res;
        return res;
    }

    Term* get_or_register_lit(int32_t slit, const FoLit& pos_atom) {
        if (auto it = sat_lit_to_assump_.find(slit); it != sat_lit_to_assump_.end()) {
            return it->second;
        }
        FoLit eff = pos_atom;
        eff.positive = (slit > 0);
        Theory& dst = worker_->theory();
        Term* h_lit = nullptr;
        if (eff.is_eq) {
            Term* lt = reconstruct_term(eff.lhs);
            Term* rt = reconstruct_term(eff.rhs);
            if (lt && rt) {
                Term* eq = dst.mk_eq(lt, rt);
                h_lit = eff.positive ? eq : dst.mk_not(eq);
            }
        } else {
            Term* atom = reconstruct_term(eff.lhs);
            if (atom) {
                h_lit = eff.positive ? atom : dst.mk_not(atom);
            }
        }
        if (!h_lit) {
            sat_lit_to_assump_[slit] = nullptr;
            return nullptr;
        }
        FunctionSymbol* afn = dst.declare_fun(
            "@fo_av_a_" + std::to_string(assump_ctr_++), {}, dst.bool_sort());
        Term* assump = dst.term(afn);
        worker_->assert_term(dst.mk_implies(assump, h_lit));
        sat_lit_to_assump_[slit] = assump;
        assump_to_sat_lit_[assump] = slit;
        return assump;
    }

    // Check consistency of `active_lits` (pairs `(sat_lit, pos_atom)`).
    // Returns true iff UNSAT proved, writing conflict SAT literals (to be negated!) into `out_conflict`.
    bool check_consistency(const std::vector<std::pair<int32_t, FoLit>>& active_lits,
                           TimeoutHandler* parent_timeout,
                           std::vector<int32_t>& out_conflict) {
        out_conflict.clear();
        if (broken_ || checks_done_ >= kMaxTheoryChecks || active_lits.empty()) return false;
        if (parent_timeout && parent_timeout->is_termination_requested()) return false;

        std::vector<int32_t> sorted_slits;
        sorted_slits.reserve(active_lits.size());
        for (const auto& [sl, _] : active_lits) sorted_slits.push_back(sl);
        std::sort(sorted_slits.begin(), sorted_slits.end());

        // Fast subset check against recently verified SAT literal sets.
        for (const auto& cached : sat_cache_) {
            if (sorted_slits.size() <= cached.size() &&
                std::includes(cached.begin(), cached.end(),
                              sorted_slits.begin(), sorted_slits.end())) {
                return false;
            }
        }

        if (!ensure_init()) return false;

        int64_t eff_ms = 40;
        if (parent_timeout && parent_timeout->has_timeout()) {
            int64_t rem = parent_timeout->remaining_ms();
            if (rem <= 10) return false;
            eff_ms = std::min<int64_t>(eff_ms, std::max<int64_t>(10, rem / 4));
        }

        ++checks_done_;
        try {
            std::vector<Term*> assumps;
            std::vector<int32_t> checked_slits;
            assumps.reserve(active_lits.size());
            checked_slits.reserve(active_lits.size());
            for (const auto& [sl, atom] : active_lits) {
                Term* a = get_or_register_lit(sl, atom);
                if (a) {
                    assumps.push_back(a);
                    checked_slits.push_back(sl);
                }
            }
            if (assumps.empty()) return false;

            worker_->set_option(smtlib::TIMEOUT, eff_ms);
            LBool r = worker_->check_sat_assuming(assumps);
            if (r == LBool::UNSAT) {
                try {
                    auto failed = worker_->get_unsat_assumptions();
                    for (Term* ft : failed) {
                        if (auto it = assump_to_sat_lit_.find(ft); it != assump_to_sat_lit_.end()) {
                            out_conflict.push_back(it->second);
                        }
                    }
                } catch (const std::exception&) {
                    out_conflict.clear();
                }
                if (out_conflict.empty()) {
                    // Fail-safe: negate every active checked literal (always 100% sound!).
                    out_conflict = std::move(checked_slits);
                } else {
                    std::sort(out_conflict.begin(), out_conflict.end());
                    out_conflict.erase(std::unique(out_conflict.begin(), out_conflict.end()),
                                       out_conflict.end());
                }
                return true;
            }
            if (r == LBool::SAT) {
                if (sat_cache_.size() >= kMaxSatCache) {
                    sat_cache_.erase(sat_cache_.begin());
                }
                sat_cache_.push_back(std::move(sorted_slits));
            }
            return false;
        } catch (const std::exception&) {
            return false;
        }
    }
};

FoAvatar::FoAvatar() = default;
FoAvatar::~FoAvatar() = default;

void FoAvatar::set_timeout(TimeoutHandler* timeout) {
    timeout_ = timeout;
    if (timeout) {
        sat_.set_terminate(timeout, fo_cadical_timeout_cb);
    }
}

void FoAvatar::set_theory_context(const FoTermArena* arena, const FoTheoryContext* tctx) {
    arena_ = arena;
    tctx_ = (tctx && tctx->has_theory) ? tctx : nullptr;
    theory_oracle_.reset();
    if (tctx_) {
        theory_oracle_ = std::make_unique<TheoryOracle>(arena_, tctx_);
    }
}

bool FoAvatar::is_reconstructible_ground(const FoTermArena& arena, const FoLit& lit) const noexcept {
    auto term_ok = [&](auto& self, FoTermId t) noexcept -> bool {
        if (is_var(t) || t == kNullTerm) return false;
        const FoSymId sid = arena.sym_of(t);
        if (arena.sym_info(sid).is_aux_def) return false;
        const uint32_t off = arena.node(t).args_offset;
        const uint16_t ar = arena.arity_of(t);
        for (uint16_t i = 0; i < ar; ++i) {
            if (!self(self, arena.arg_at(off, i))) return false;
        }
        return true;
    };
    if (!term_ok(term_ok, lit.lhs)) return false;
    if (lit.is_eq && !term_ok(term_ok, lit.rhs)) return false;
    return true;
}

bool FoAvatar::lit_is_theory_relevant(const FoTermArena& arena, const FoLit& lit) const noexcept {
    if (!tctx_ || !tctx_->has_theory) return false;
    auto term_has_th = [&](auto& self, FoTermId t) noexcept -> bool {
        if (is_var(t) || t == kNullTerm) return false;
        const FoSymId sid = arena.sym_of(t);
        if (arena.sym_info(sid).is_theory) return true;
        const FoSortId so = arena.sort_of(t);
        if (so < tctx_->sort_is_theory.size() && tctx_->sort_is_theory[so]) return true;
        const uint32_t off = arena.node(t).args_offset;
        const uint16_t ar = arena.arity_of(t);
        for (uint16_t i = 0; i < ar; ++i) {
            if (self(self, arena.arg_at(off, i))) return true;
        }
        return false;
    };
    return term_has_th(term_has_th, lit.lhs) ||
           (lit.is_eq && term_has_th(term_has_th, lit.rhs));
}

void FoAvatar::add_sat_clause(std::vector<int32_t> lits,
                              const std::vector<uint32_t>& origins,
                              uint32_t proof_id,
                              bool is_theory_conflict) {
    if (proof_id != 0) has_proof_ids_ = true;
    for (int32_t l : lits) sat_.add(l);
    sat_.add(0);
    sat_clauses_.push_back(SatClauseRec{std::move(lits), origins, proof_id, is_theory_conflict});
}

std::vector<uint32_t> FoAvatar::extract_sat_unsat_origins(std::vector<uint32_t>* out_proof_ids,
                                                          bool* out_theory_involved) const {
    if (out_proof_ids) out_proof_ids->clear();
    if (out_theory_involved) *out_theory_involved = false;
    if (sat_clauses_.empty()) return {};

    CadicalSolver core_sat;
    const int32_t nvars = sat_.num_vars();
    for (int32_t i = 0; i < nvars; ++i) core_sat.new_var();

    if (has_proof_ids_ && out_proof_ids) {
        std::vector<std::pair<int32_t, size_t>> clause_sels;
        clause_sels.reserve(sat_clauses_.size());
        for (size_t idx = 0; idx < sat_clauses_.size(); ++idx) {
            const SatClauseRec& rec = sat_clauses_[idx];
            if (rec.origins.empty() && rec.proof_id == 0 && !rec.is_theory_conflict) {
                for (int32_t l : rec.lits) core_sat.add(l);
                core_sat.add(0);
            } else {
                int32_t sel = core_sat.new_var();
                clause_sels.emplace_back(sel, idx);
                for (int32_t l : rec.lits) core_sat.add(l);
                core_sat.add(-sel);
                core_sat.add(0);
            }
        }
        if (clause_sels.empty()) return {};
        for (const auto& [sel, _] : clause_sels) core_sat.assume(sel);
        core_sat.set_conflict_limit(50000);
        int res = core_sat.solve();

        std::vector<uint32_t> used;
        auto collect_rec = [&](const SatClauseRec& rec) {
            used.insert(used.end(), rec.origins.begin(), rec.origins.end());
            if (rec.proof_id != 0) out_proof_ids->push_back(rec.proof_id);
            if (rec.is_theory_conflict && out_theory_involved) *out_theory_involved = true;
        };
        if (res == 20) {
            for (const auto& [sel, idx] : clause_sels) {
                if (core_sat.failed(sel)) collect_rec(sat_clauses_[idx]);
            }
        } else {
            for (const auto& [_, idx] : clause_sels) collect_rec(sat_clauses_[idx]);
        }
        std::sort(used.begin(), used.end());
        used.erase(std::unique(used.begin(), used.end()), used.end());
        std::sort(out_proof_ids->begin(), out_proof_ids->end());
        out_proof_ids->erase(std::unique(out_proof_ids->begin(), out_proof_ids->end()),
                             out_proof_ids->end());
        return used;
    }

    std::unordered_map<std::vector<uint32_t>, int32_t, VecU32Hash> orig_to_sel;
    std::vector<std::pair<int32_t, const std::vector<uint32_t>*>> selectors;

    for (const SatClauseRec& rec : sat_clauses_) {
        if (rec.origins.empty()) {
            for (int32_t l : rec.lits) core_sat.add(l);
            core_sat.add(0);
        } else {
            auto [it, ins] = orig_to_sel.emplace(rec.origins, 0);
            if (ins) {
                it->second = core_sat.new_var();
                selectors.emplace_back(it->second, &it->first);
            }
            for (int32_t l : rec.lits) core_sat.add(l);
            core_sat.add(-it->second);
            core_sat.add(0);
        }
    }

    if (selectors.empty()) return {};

    for (const auto& [sel, _] : selectors) {
        core_sat.assume(sel);
    }
    core_sat.set_conflict_limit(50000);
    int res = core_sat.solve();

    std::vector<uint32_t> used;
    if (res == 20) {
        for (const auto& [sel, orig_ptr] : selectors) {
            if (core_sat.failed(sel)) {
                used.insert(used.end(), orig_ptr->begin(), orig_ptr->end());
            }
        }
    } else {
        // Conservative fail-safe if conflict limit hit: include all recorded origins (100% sound).
        for (const auto& [_, orig_ptr] : selectors) {
            used.insert(used.end(), orig_ptr->begin(), orig_ptr->end());
        }
    }
    std::sort(used.begin(), used.end());
    used.erase(std::unique(used.begin(), used.end()), used.end());
    return used;
}

bool FoAvatar::is_comp_active(uint32_t comp_id) const noexcept {
    int32_t v = static_cast<int32_t>(comp_id >> 1);
    if (v <= 0 || static_cast<size_t>(v) >= var_val_.size()) return false;
    int8_t val = var_val_[v];
    if (val == 0) return false;
    return (comp_id & 1u) ? (val < 0) : (val > 0);
}

bool FoAvatar::all_active(const std::vector<uint32_t>& splits) const noexcept {
    for (uint32_t cid : splits) {
        if (!is_comp_active(cid)) return false;
    }
    return true;
}

uint32_t FoAvatar::intern_component(FoTermArena& arena, std::vector<FoLit> comp) {
    normalize_clause_lits(arena, comp);

    // Check if single ground literal -> share SAT variable between `A` and `¬A`!
    bool is_single_ground = false;
    bool is_neg_ground = false;
    FoLit pos_atom;
    std::string key;
    if (comp.size() == 1) {
        const FoLit& l = comp[0];
        bool g = arena.is_ground(l.lhs) && (!l.is_eq || arena.is_ground(l.rhs));
        if (g) {
            is_single_ground = true;
            is_neg_ground = !l.positive;
            pos_atom = l;
            pos_atom.positive = true;
            orient_lit(arena, pos_atom);
            std::vector<FoLit> pos_vec{pos_atom};
            key = "G:" + canonical_lits_key(pos_vec);
        }
    }
    if (!is_single_ground) {
        key = "C:" + canonical_lits_key(comp);
    }

    int32_t svar = 0;
    auto it = comp_key_to_var_.find(key);
    if (it != comp_key_to_var_.end()) {
        svar = it->second;
    } else {
        svar = sat_.new_var();
        comp_key_to_var_[key] = svar;
        if (static_cast<size_t>(svar) >= var_val_.size()) {
            var_val_.resize(static_cast<size_t>(svar) + 1, 0);
        }
        // Bias CaDiCaL toward negative ground literals and away from heavy non-ground components.
        if (is_single_ground) {
            sat_.set_phase(-svar);
            if (tctx_ && tctx_->has_theory && ground_vars_.size() < 512 &&
                is_reconstructible_ground(arena, pos_atom)) {
                ground_vars_.push_back(svar);
                ground_var_atom_[svar] = pos_atom;
                ground_var_is_theory_[svar] = lit_is_theory_relevant(arena, pos_atom) ? 1u : 0u;
            }
            // If an unconditional unit ground fact for this exact atom was already derived,
            // assert it at SAT decision level 0 immediately!
            if (auto fit = unit_ground_facts_.find(key); fit != unit_ground_facts_.end()) {
                add_sat_clause({fit->second.sign > 0 ? svar : -svar},
                               fit->second.origins, fit->second.proof_id);
            }
        } else if (comp.size() >= 2) {
            sat_.set_phase(-svar);
        }
    }

    uint32_t cid = (static_cast<uint32_t>(svar) << 1) | (is_neg_ground ? 1u : 0u);
    if (comp_lits_.find(cid) == comp_lits_.end()) {
        comp_lits_[cid] = std::move(comp);
        known_comps_.push_back(cid);
    }
    return cid;
}

bool FoAvatar::sync_sat_model(SplitOutcome& out) {
    uint32_t th_iters = 0;
    while (true) {
        int res = sat_.solve();
        if (res == 20) {
            out.sat_unsat = true;
            out.unsat_origins = extract_sat_unsat_origins(&out.unsat_proof_ids, &out.theory_involved);
            return false;
        }
        if (res != 10) {
            // Interrupted / timeout
            return false;
        }

        // AVATAR-modulo-Helix ground theory consistency check (zero-overhead when `!tctx_`).
        if (!defer_theory_check_ && theory_oracle_ && !ground_vars_.empty() && th_iters < 16) {
            bool any_th = false;
            std::vector<std::pair<int32_t, FoLit>> active_lits;
            active_lits.reserve(ground_vars_.size());
            for (int32_t gv : ground_vars_) {
                int8_t nv = (sat_.value(gv) > 0) ? 1 : -1;
                if (ground_var_is_theory_[gv]) any_th = true;
                active_lits.emplace_back(nv > 0 ? gv : -gv, ground_var_atom_[gv]);
            }
            if (any_th) {
                std::vector<int32_t> conflict;
                if (theory_oracle_->check_consistency(active_lits, timeout_, conflict) &&
                    !conflict.empty()) {
                    ++num_theory_conflicts_;
                    ++num_sat_conflicts_;
                    ++th_iters;
                    std::vector<int32_t> cl;
                    cl.reserve(conflict.size());
                    for (int32_t sl : conflict) cl.push_back(-sl);
                    // Background theory conflict is valid with zero user assertion origins.
                    add_sat_clause(std::move(cl), {}, 0u, /*is_theory_conflict=*/true);
                    continue;
                }
            }
        }
        break;
    }

    const int32_t nvars = sat_.num_vars();
    if (static_cast<size_t>(nvars + 1) > var_val_.size()) {
        var_val_.resize(static_cast<size_t>(nvars + 1), 0);
    }

    for (uint32_t cid : known_comps_) {
        bool was_act = (active_comps_.count(cid) != 0);
        int32_t v = static_cast<int32_t>(cid >> 1);
        int8_t nv = (sat_.value(v) > 0) ? 1 : -1;
        bool now_act = (cid & 1u) ? (nv < 0) : (nv > 0);
        if (was_act && !now_act) {
            active_comps_.erase(cid);
            out.removed_comps.push_back(cid);
            out.model_changed = true;
        } else if (!was_act && now_act) {
            active_comps_.insert(cid);
            out.added_comps.push_back(cid);
            out.model_changed = true;
        }
    }
    for (int32_t v = 1; v <= nvars; ++v) {
        var_val_[v] = (sat_.value(v) > 0) ? 1 : -1;
    }
    model_initialized_ = true;
    return true;
}

FoAvatar::SplitOutcome FoAvatar::check_theory_model() {
    SplitOutcome out;
    if (!theory_oracle_ || ground_vars_.empty()) return out;
    const bool prev = defer_theory_check_;
    defer_theory_check_ = false;
    sync_sat_model(out);
    defer_theory_check_ = prev;
    return out;
}

FoAvatar::SplitOutcome FoAvatar::try_split(FoTermArena& arena,
                                           const std::vector<FoLit>& lits,
                                           const std::vector<uint32_t>& parent_splits,
                                           const std::vector<uint32_t>& clause_origins,
                                           uint32_t clause_proof_id) {
    SplitOutcome out;
    const size_t nl = lits.size();
    if (nl < 2) return out;

    // Partition literals into variable-disjoint connected components.
    LitUF uf(nl);
    std::unordered_map<FoTermId, uint32_t> var_owner;
    std::vector<FoTermId> tmp_vars;
    for (size_t i = 0; i < nl; ++i) {
        tmp_vars.clear();
        arena.collect_vars(lits[i].lhs, tmp_vars);
        if (lits[i].is_eq) arena.collect_vars(lits[i].rhs, tmp_vars);
        for (FoTermId v : tmp_vars) {
            auto it = var_owner.find(v);
            if (it == var_owner.end()) {
                var_owner[v] = static_cast<uint32_t>(i);
            } else {
                uf.unite(it->second, static_cast<uint32_t>(i));
            }
        }
    }

    // Group literals by UF root.
    std::unordered_map<uint32_t, std::vector<FoLit>> groups;
    for (size_t i = 0; i < nl; ++i) {
        groups[uf.find(static_cast<uint32_t>(i))].push_back(lits[i]);
    }
    if (groups.size() < 2) return out;

    out.did_split = true;
    ++num_splits_;

    // Intern each component and build SAT clause: `(∨_{a ∈ parent_splits} -sat_lit(a)) ∨ (∨_j sat_lit(cid_j))`.
    std::vector<uint32_t> cids;
    cids.reserve(groups.size());
    for (auto& [_, glits] : groups) {
        uint32_t cid = intern_component(arena, std::move(glits));
        if (clause_proof_id != 0) {
            comp_intro_proof_id_.emplace(cid, clause_proof_id);
        }
        cids.push_back(cid);
    }

    // Check if the SAT clause is already satisfied in the current SAT model (avoid unnecessary solve!).
    bool already_sat = model_initialized_;
    if (already_sat) {
        bool clause_true = false;
        for (uint32_t a : parent_splits) {
            if (!is_comp_active(a)) { clause_true = true; break; }
        }
        if (!clause_true) {
            for (uint32_t cid : cids) {
                if (is_comp_active(cid)) { clause_true = true; break; }
            }
        }
        already_sat = clause_true;
    }

    std::vector<int32_t> sat_cl;
    sat_cl.reserve(parent_splits.size() + cids.size());
    for (uint32_t a : parent_splits) sat_cl.push_back(-comp_to_sat_lit(a));
    for (uint32_t cid : cids) sat_cl.push_back(comp_to_sat_lit(cid));
    add_sat_clause(std::move(sat_cl), clause_origins, clause_proof_id);

    // Check if any newly interned component has unset var_val_ or clause isn't satisfied yet.
    bool any_unset = false;
    for (uint32_t cid : cids) {
        int32_t v = static_cast<int32_t>(cid >> 1);
        if (static_cast<size_t>(v) >= var_val_.size() || var_val_[v] == 0) {
            any_unset = true;
            break;
        }
    }

    if (!already_sat || any_unset) {
        sync_sat_model(out);
    } else {
        // Even when the SAT model didn't need to change, a newly interned opposite-polarity ground twin
        // (e.g. `¬P(a)` when `P(a)` was already false) may be active in the existing model and MUST be emitted!
        for (uint32_t cid : cids) {
            if (is_comp_active(cid) && active_comps_.insert(cid).second) {
                out.added_comps.push_back(cid);
                out.model_changed = true;
            }
        }
    }
    return out;
}

FoAvatar::SplitOutcome FoAvatar::propagate_unit_ground(FoTermArena& arena,
                                                       const FoLit& lit,
                                                       const std::vector<uint32_t>& parent_splits,
                                                       const std::vector<uint32_t>& clause_origins,
                                                       bool intern_if_theory,
                                                       uint32_t clause_proof_id) {
    SplitOutcome out;
    if (!arena.is_ground(lit.lhs) || (lit.is_eq && !arena.is_ground(lit.rhs))) {
        return out;
    }
    FoLit pos_l = lit;
    pos_l.positive = true;
    orient_lit(arena, pos_l);
    std::vector<FoLit> pos_vec{pos_l};
    std::string key = "G:" + canonical_lits_key(pos_vec);
    if (parent_splits.empty()) {
        int8_t pol_sign = lit.positive ? 1 : -1;
        auto [fit, inserted] = unit_ground_facts_.emplace(
            key, UnitFactRec{pol_sign, clause_origins, clause_proof_id});
        if (!inserted) {
            if (fit->second.sign != pol_sign) {
                // Direct ground unit contradiction `A` and `¬A`!
                out.sat_unsat = true;
                out.unsat_origins = merge_origins(fit->second.origins, clause_origins);
                if (fit->second.proof_id != 0) out.unsat_proof_ids.push_back(fit->second.proof_id);
                if (clause_proof_id != 0) out.unsat_proof_ids.push_back(clause_proof_id);
                return out;
            }
            if (clause_origins.size() < fit->second.origins.size()) {
                fit->second.origins = clause_origins;
                if (clause_proof_id != 0) fit->second.proof_id = clause_proof_id;
            }
        }
    }

    auto it = comp_key_to_var_.find(key);
    bool newly_interned_for_theory = false;
    if (it == comp_key_to_var_.end()) {
        if (!intern_if_theory || !tctx_ || !tctx_->has_theory || ground_vars_.size() >= 512) {
            return out;
        }
        if (!is_reconstructible_ground(arena, pos_l)) {
            return out;
        }
        // Intern this ground literal as a tracked SAT variable for AVATAR-modulo-Helix!
        int32_t svar = sat_.new_var();
        comp_key_to_var_[key] = svar;
        if (static_cast<size_t>(svar) >= var_val_.size()) {
            var_val_.resize(static_cast<size_t>(svar) + 1, 0);
        }
        ground_vars_.push_back(svar);
        ground_var_atom_[svar] = pos_l;
        ground_var_is_theory_[svar] = lit_is_theory_relevant(arena, pos_l) ? 1u : 0u;
        it = comp_key_to_var_.find(key);
        newly_interned_for_theory = true;
    }

    const int32_t svar = it->second;
    const uint32_t unit_cid = (static_cast<uint32_t>(svar) << 1) | (lit.positive ? 0u : 1u);
    if (std::binary_search(parent_splits.begin(), parent_splits.end(), unit_cid)) {
        return out; // Tautological `unit_cid => unit_cid`
    }

    bool already_sat = model_initialized_ && !newly_interned_for_theory;
    if (already_sat) {
        bool clause_true = is_comp_active(unit_cid);
        if (!clause_true) {
            for (uint32_t a : parent_splits) {
                if (!is_comp_active(a)) { clause_true = true; break; }
            }
        }
        already_sat = clause_true;
    }

    std::vector<int32_t> sat_cl;
    sat_cl.reserve(parent_splits.size() + 1);
    for (uint32_t a : parent_splits) sat_cl.push_back(-comp_to_sat_lit(a));
    sat_cl.push_back(comp_to_sat_lit(unit_cid));
    add_sat_clause(std::move(sat_cl), clause_origins, clause_proof_id);

    if (!already_sat && !(defer_theory_check_ && newly_interned_for_theory && known_comps_.empty())) {
        if (!newly_interned_for_theory) ++num_sat_conflicts_;
        sync_sat_model(out);
    }
    return out;
}

FoAvatar::SplitOutcome FoAvatar::handle_empty_clause(const std::vector<uint32_t>& splits,
                                                     const std::vector<uint32_t>& clause_origins,
                                                     uint32_t clause_proof_id) {
    SplitOutcome out;
    if (splits.empty()) {
        out.sat_unsat = true;
        out.unsat_origins = clause_origins;
        if (clause_proof_id != 0) out.unsat_proof_ids.push_back(clause_proof_id);
        return out;
    }
    ++num_sat_conflicts_;
    std::vector<int32_t> sat_cl;
    sat_cl.reserve(splits.size());
    for (uint32_t a : splits) sat_cl.push_back(-comp_to_sat_lit(a));
    add_sat_clause(std::move(sat_cl), clause_origins, clause_proof_id);
    sync_sat_model(out);
    return out;
}

} // namespace helix::fo
