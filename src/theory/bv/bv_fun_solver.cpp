#include "theory/bv/bv_fun_solver.hpp"

namespace smtinterpol::bv {

void BvFunSolver::clear() {
    uf_apps_.clear();
    uf_seen_.clear();
}

void BvFunSolver::register_app(Term* t, FunctionSymbol* fn) {
    if (uf_seen_.insert(t).second) {
        uf_apps_[fn].push_back(t);
    }
}

void BvFunSolver::check(BvRefinementCtx& ctx) {
    // Snapshot functions with >= 2 apps so emitting lemmas cannot invalidate iterators.
    std::vector<std::pair<FunctionSymbol*, std::vector<Term*>>> snapshot;
    snapshot.reserve(uf_apps_.size());
    for (const auto& [fn, apps] : uf_apps_) {
        if (apps.size() >= 2) snapshot.emplace_back(fn, apps);
    }
    std::vector<BvValKey> arg_key;
    for (const auto& [fn, apps] : snapshot) {
        (void)fn;
        ctx.check_timeout();
        std::unordered_map<std::vector<BvValKey>, Term*, BvValKeyVecHash> rep_for_sig;
        rep_for_sig.reserve(apps.size() * 2 + 1);
        for (Term* t : apps) {
            ctx.check_timeout();
            auto p = t->as_app()->parameters();
            arg_key.clear();
            arg_key.reserve(p.size());
            for (Term* arg : p) arg_key.push_back(ctx.val_key(arg));
            auto [it, inserted] = rep_for_sig.try_emplace(arg_key, t);
            if (inserted) continue;
            Term* r = it->second;
            if (!ctx.term_equal_now(t, r)) {
                std::vector<AigLit> cl;
                auto pr = r->as_app()->parameters();
                cl.reserve(p.size() + 1);
                for (size_t i = 0; i < p.size(); ++i) ctx.add_neq_reason(p[i], pr[i], cl);
                cl.push_back(ctx.mk_term_eq_encoded(t, r));
                ctx.emit(cl);
            }
        }
    }
}

void BvFunSolver::build_model_tables(
    const std::function<Term*(Term*)>& eval_term,
    const std::function<Term*(Term*)>& eval_uf_result,
    std::unordered_map<FunctionSymbol*, UfTable>& out_tables) const {
    for (const auto& [fn, apps] : uf_apps_) {
        auto& tbl = out_tables[fn];
        tbl.reserve(apps.size());
        for (Term* t : apps) {
            std::vector<Term*> av;
            av.reserve(t->as_app()->num_params());
            for (Term* p : t->as_app()->parameters()) av.push_back(eval_term(p));
            tbl.emplace_back(std::move(av), eval_uf_result(t));
        }
    }
}

} // namespace smtinterpol::bv
