#include "proof/alethe_proof.hpp"
#include "proof/alethe_proof_internal.hpp"
#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <cctype>
#include <functional>
#include <sstream>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix {

namespace alethe_detail {

std::string AletheExporter::run() {
    analyze_leaf_usage();
    init_proxy_maps();
    build_deriv_table();

    struct Frame { Term* n; bool post; };
    std::vector<Frame> st{{resolute_proof, false}};
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> done;

    while (!st.empty()) {
        auto [node, post] = st.back();
        st.pop_back();
        if (!node || done.count(node)) continue;
        Term* raw = unwrap_annot(node);
        if (!raw || !raw->is_application()) return {};
        auto* app = raw->as_app();
        std::string_view fn = app->function()->name();

        if (fn == "assume") {
            if (app->num_params() != 1) return {};
            Term* arg = unwrap_annot(app->param(0));
            const auto& lits = split_lits_map[node];
            std::vector<Term*> raw_lits = extract_raw_clause_lits(th, arg);

            // Try linking this CNF assume leaf back to an original `(assert ...)` formula first.
            if (ctx && !ctx->assertions.empty() && !unit_or_leaves.count(node)) {
                int hit_idx = -1;
                if (auto it = deriv_by_unit.find(arg); it != deriv_by_unit.end()) {
                    hit_idx = it->second;
                } else if (auto it2 = deriv_by_norm.find(make_norm_key(raw_lits)); it2 != deriv_by_norm.end()) {
                    hit_idx = it2->second;
                } else if (!orig_to_proxy_term.empty()) {
                    if (auto itl = deriv_by_lifted.find(make_lifted_key(raw_lits)); itl != deriv_by_lifted.end()) {
                        hit_idx = itl->second;
                    }
                }
                if (hit_idx < 0) {
                    if (auto it3 = deriv_by_stripped.find(make_stripped_key(raw_lits)); it3 != deriv_by_stripped.end()) {
                        hit_idx = it3->second;
                    }
                }
                if (hit_idx < 0 && raw_lits.size() >= 2 && raw_lits.size() <= 512) {
                    if (auto itc = deriv_by_canon.find(make_canon_key(raw_lits, false)); itc != deriv_by_canon.end()) {
                        hit_idx = itc->second;
                    } else if (!orig_to_proxy_term.empty()) {
                        if (auto itcl = deriv_by_canon.find(make_canon_key(raw_lits, true)); itcl != deriv_by_canon.end()) {
                            hit_idx = itcl->second;
                        }
                    }
                }
                if (hit_idx >= 0) {
                    const DerivNode& dn = deriv_nodes[hit_idx];
                    if (!dn.is_cl && dn.raw_lits.size() == 1 && dn.raw_lits[0] == arg) {
                        std::string did = materialize_deriv(hit_idx);
                        unit_id[node] = did;
                        if (lits.size() <= 1) {
                            split_id[node] = did;
                            emitted_raw_lits[node] = {arg};
                        } else {
                            std::string tid = "t" + std::to_string(next_t++);
                            step_buf << "(step " << tid << " " << fmt_clause(raw_lits)
                                     << " :rule or :premises (" << did << "))\n";
                            ++stats.total_steps; ++stats.verified_rules;
                            split_id[node] = tid;
                            emitted_raw_lits[node] = std::move(raw_lits);
                        }
                        emitted_lits[node] = lits;
                        done.insert(node);
                        continue;
                    }
                    std::string bridged_id;
                    std::vector<Term*> bridged_raw;
                    if (try_bridge_derived_clause(hit_idx, raw_lits, bridged_id, bridged_raw)) {
                        if (lits.size() <= 1) unit_id[node] = bridged_id;
                        split_id[node] = std::move(bridged_id);
                        emitted_raw_lits[node] = std::move(bridged_raw);
                        emitted_lits[node] = lits;
                        done.insert(node);
                        continue;
                    }
                }
                // Try O(1) member-indexed lookup before falling back to `deriv_by_len`
                // (handles large conjunctions of binary/small clauses where `deriv_by_len` caps out).
                if (raw_lits.size() >= 2 && raw_lits.size() <= 8) {
                    std::vector<const std::vector<int>*> buckets;
                    auto collect_bucket = [&](uint64_t id) {
                        if (!id) return;
                        if (auto mit = deriv_by_member.find(id); mit != deriv_by_member.end()) {
                            buckets.push_back(&mit->second);
                        }
                    };
                    for (Term* rl : raw_lits) {
                        Term* nl = norm_lit(th, rl);
                        collect_bucket(nl ? static_cast<uint64_t>(nl->id()) : 0ULL);
                        if (!orig_to_proxy_term.empty()) {
                            Term* ll = lift_proxies(rl, nullptr);
                            Term* nll = norm_lit(th, ll);
                            if (nll && nll != nl) collect_bucket(static_cast<uint64_t>(nll->id()));
                        }
                    }
                    std::sort(buckets.begin(), buckets.end(),
                              [](const std::vector<int>* a, const std::vector<int>* b) {
                                  return a->size() < b->size();
                              });
                    std::unordered_set<int> tried;
                    bool linked = false;
                    for (const std::vector<int>* b : buckets) {
                        for (int cidx : *b) {
                            if (tried.size() >= 128) break;
                            if (!tried.insert(cidx).second) continue;
                            if (deriv_nodes[cidx].raw_lits.size() != raw_lits.size()) continue;
                            std::string bridged_id;
                            std::vector<Term*> bridged_raw;
                            if (try_bridge_derived_clause(cidx, raw_lits, bridged_id, bridged_raw)) {
                                if (lits.size() <= 1) unit_id[node] = bridged_id;
                                split_id[node] = std::move(bridged_id);
                                emitted_raw_lits[node] = std::move(bridged_raw);
                                emitted_lits[node] = lits;
                                done.insert(node);
                                linked = true;
                                break;
                            }
                        }
                        if (linked || tried.size() >= 128) break;
                    }
                    if (linked) continue;
                }
                // Try LA-equivalence matching (e.g. `(<= x 0)` vs `(<= x 0.0)`, `(>= x 1)` vs `(not (< x 1.0))`).
                if (raw_lits.size() <= 4) {
                    if (auto bit = deriv_by_len.find(raw_lits.size()); bit != deriv_by_len.end()) {
                        bool linked = false;
                        for (int cidx : bit->second) {
                            if (deriv_nodes[cidx].is_cl && deriv_nodes[cidx].raw_lits.size() != raw_lits.size()) continue;
                            std::string bridged_id;
                            std::vector<Term*> bridged_raw;
                            if (try_bridge_derived_clause(cidx, raw_lits, bridged_id, bridged_raw)) {
                                if (lits.size() <= 1) unit_id[node] = bridged_id;
                                split_id[node] = std::move(bridged_id);
                                emitted_raw_lits[node] = std::move(bridged_raw);
                                emitted_lits[node] = lits;
                                done.insert(node);
                                linked = true;
                                break;
                            }
                        }
                        if (linked) continue;
                    }
                }
            }

            // Try emitting pure Alethe proofs for internal Clausifier axioms
            // (reflexivity, `ite` proxy branch definitions, `distinct`, Tseitin Bool gates).
            if (std::string ax_id = try_emit_internal_axiom(raw_lits); !ax_id.empty()) {
                bool is_uo = unit_or_leaves.count(node) != 0;
                if (!is_uo) {
                    if (lits.size() <= 1) unit_id[node] = ax_id;
                    split_id[node] = std::move(ax_id);
                    emitted_raw_lits[node] = std::move(raw_lits);
                    emitted_lits[node] = lits;
                    done.insert(node);
                    continue;
                }
                if (std::string uid = emit_clause_to_unit_or(ax_id, raw_lits, arg); !uid.empty()) {
                    unit_id[node] = std::move(uid);
                    split_id[node] = std::move(ax_id);
                    emitted_raw_lits[node] = std::move(raw_lits);
                    emitted_lits[node] = lits;
                    done.insert(node);
                    continue;
                }
                // Wait: if `unit_or_leaves` needs a nested `(or ...)`, leave `ax_id` unused?
                // Even cleaner: only call `emit_clause_to_unit_or` safely before emitting steps,
                // or keep `ax_id` as `split_id` and fall back to `emit_assume(arg)` for `unit_id`.
                split_id[node] = std::move(ax_id);
                unit_id[node] = emit_assume(arg);
                emitted_raw_lits[node] = std::move(raw_lits);
                emitted_lits[node] = lits;
                done.insert(node);
                continue;
            }

            std::string aid = emit_assume(arg);
            if (unit_or_leaves.count(node) || lits.size() <= 1) {
                unit_id[node] = aid;
            }
            if (lits.size() <= 1) {
                split_id[node] = aid;
                emitted_raw_lits[node] = {arg};
            } else if (split_or_leaves.count(node) || !unit_or_leaves.count(node)) {
                std::string tid = "t" + std::to_string(next_t++);
                step_buf << "(step " << tid << " " << fmt_clause(raw_lits)
                         << " :rule or :premises (" << aid << "))\n";
                ++stats.total_steps;
                ++stats.verified_rules;
                split_id[node] = tid;
                emitted_raw_lits[node] = std::move(raw_lits);
            } else {
                emitted_raw_lits[node] = {arg};
            }
            emitted_lits[node] = lits;
            done.insert(node);
            continue;
        }

        if (fn == "axiom" || fn == "oracle" || fn == "choose") {
            if (app->num_params() < 1) return {};
            Term* arg = app->param(0);
            ResoluteRule rule = (fn == "oracle") ? ResoluteRule::ORACLE : ResoluteRule::AXIOM;
            std::string param;
            if (arg->is_annotated()) {
                for (const auto& an : arg->as_annot()->annotations()) {
                    if (parse_resolute_rule(an.key, rule)) {
                        if (std::holds_alternative<std::string_view>(an.value)) {
                            param = std::string(std::get<std::string_view>(an.value));
                        }
                        break;
                    }
                }
            }
            const auto& lits = split_lits_map[node];
            std::vector<Term*> node_emitted_lits = lits;
            std::string emitted_id;
            // Handle 2-literal excluded middle `(cl (not F) F)` using a zero-hole Alethe subproof,
            // preserving raw double-negations for `:not-` and flipped equalities for `:symm`.
            if (rule == ResoluteRule::NOT_MINUS) {
                std::vector<Term*> raw_l = extract_raw_clause_lits(th, arg);
                if (raw_l.size() == 2) {
                    auto is_nn_pair = [](Term* a, Term* b) -> bool {
                        a = unwrap_annot(a); b = unwrap_annot(b);
                        if (!is_app_named(a, smtlib::NOT) || a->as_app()->num_params() != 1) return false;
                        Term* m1 = unwrap_annot(a->as_app()->param(0));
                        if (!is_app_named(m1, smtlib::NOT) || m1->as_app()->num_params() != 1) return false;
                        Term* m2 = unwrap_annot(m1->as_app()->param(0));
                        if (!is_app_named(m2, smtlib::NOT) || m2->as_app()->num_params() != 1) return false;
                        return unwrap_annot(m2->as_app()->param(0)) == b;
                    };
                    if (is_nn_pair(raw_l[0], raw_l[1]) || is_nn_pair(raw_l[1], raw_l[0])) {
                        std::string tid = "t" + std::to_string(next_t++);
                        step_buf << "(step " << tid << " " << fmt_clause(raw_l) << " :rule not_not)\n";
                        ++stats.total_steps; ++stats.verified_rules;
                        emitted_id = tid;
                        node_emitted_lits = raw_l;
                    }
                }
            }
            if (emitted_id.empty() && rule == ResoluteRule::SYMM) {
                std::vector<Term*> raw_l = extract_raw_clause_lits(th, arg);
                if (raw_l.size() == 2) {
                    auto is_symm_pair = [&](Term* neg_eq, Term* pos_eq) -> bool {
                        neg_eq = unwrap_annot(neg_eq); pos_eq = unwrap_annot(pos_eq);
                        if (!is_app_named(neg_eq, smtlib::NOT) || neg_eq->as_app()->num_params() != 1) return false;
                        Term *a0 = nullptr, *a1 = nullptr, *b0 = nullptr, *b1 = nullptr;
                        return is_eq_pair(unwrap_annot(neg_eq->as_app()->param(0)), a0, a1) &&
                               is_eq_pair(pos_eq, b0, b1) &&
                               a0 == b1 && a1 == b0 && a0 != a1 && fmt_term(a0) != fmt_term(a1);
                    };
                    if (is_symm_pair(raw_l[0], raw_l[1])) {
                        emitted_id = emit_eq_symm_bridge(unwrap_annot(raw_l[0]->as_app()->param(0)), raw_l[1]);
                        if (!emitted_id.empty()) node_emitted_lits = raw_l;
                    } else if (is_symm_pair(raw_l[1], raw_l[0])) {
                        emitted_id = emit_eq_symm_bridge(unwrap_annot(raw_l[1]->as_app()->param(0)), raw_l[0]);
                        if (!emitted_id.empty()) node_emitted_lits = raw_l;
                    }
                }
            }
            if (emitted_id.empty() && rule == ResoluteRule::SELECTSTORE2) {
                // Direct 1-to-1 Alethe 2.0 translation of primitive `:selectstore2`:
                // `(cl (= k j) (= (select (store a k v) j) (select a j)))` ->
                //   anchor + assume (not (= k j)) + arrays_row + subproof + not_not.
                std::vector<Term*> raw_l = extract_raw_clause_lits(th, arg);
                if (raw_l.size() == 2) {
                    for (int k_side = 0; k_side < 2; ++k_side) {
                        Term* eq_idx = unwrap_annot(raw_l[k_side]);
                        Term* eq_row = unwrap_annot(raw_l[1 - k_side]);
                        Term *ia = nullptr, *ib = nullptr, *ra = nullptr, *rb = nullptr;
                        if (!is_eq_pair(eq_idx, ia, ib) || !is_eq_pair(eq_row, ra, rb)) continue;
                        auto match_row = [&](Term* s_sto, Term* s_base) -> bool {
                            if (!is_app_named(s_sto, smtlib::SELECT) || s_sto->as_app()->num_params() != 2) return false;
                            if (!is_app_named(s_base, smtlib::SELECT) || s_base->as_app()->num_params() != 2) return false;
                            Term* sto = unwrap_annot(s_sto->as_app()->param(0));
                            Term* j1 = unwrap_annot(s_sto->as_app()->param(1));
                            Term* base = unwrap_annot(s_base->as_app()->param(0));
                            Term* j2 = unwrap_annot(s_base->as_app()->param(1));
                            if (j1 != j2 || !is_app_named(sto, smtlib::STORE) || sto->as_app()->num_params() != 3) return false;
                            if (unwrap_annot(sto->as_app()->param(0)) != base) return false;
                            Term* sk = unwrap_annot(sto->as_app()->param(1));
                            return (ia == sk && ib == j1) || (ia == j1 && ib == sk);
                        };
                        if (!match_row(ra, rb) && !match_row(rb, ra)) continue;
                        Term* n_eq_idx = th.term(th.not_fun(), eq_idx);
                        Term* nn_eq_idx = th.term(th.not_fun(), n_eq_idx);
                        Term* nnn_eq_idx = th.term(th.not_fun(), nn_eq_idx);
                        std::string sid = "t" + std::to_string(next_t++);
                        std::string aid = sid + ".a0";
                        std::string iid = sid + ".t0";
                        std::string s_nn = "t" + std::to_string(next_t++);
                        std::string s_out = "t" + std::to_string(next_t++);
                        step_buf << "(anchor :step " << sid << ")\n";
                        step_buf << "(assume " << aid << " " << fmt_term(n_eq_idx) << ")\n";
                        step_buf << "(step " << iid << " (cl " << fmt_term(eq_row)
                                 << ") :rule arrays_row :premises (" << aid << "))\n";
                        step_buf << "(step " << sid << " " << fmt_clause({nn_eq_idx, eq_row})
                                 << " :rule subproof :discharge (" << aid << "))\n";
                        step_buf << "(step " << s_nn << " " << fmt_clause({nnn_eq_idx, eq_idx})
                                 << " :rule not_not)\n";
                        step_buf << "(step " << s_out << " " << fmt_clause({eq_idx, eq_row})
                                 << " :rule resolution :premises (" << sid << " " << s_nn << "))\n";
                        stats.total_steps += 4;
                        stats.verified_rules += 3;
                        ++stats.resolution_steps;
                        emitted_id = std::move(s_out);
                        node_emitted_lits = {eq_idx, eq_row};
                        break;
                    }
                }
            }
            if (emitted_id.empty() && rule == ResoluteRule::CONG) {
                // Direct 1-to-1 Alethe 2.0 translation of primitive `:cong`:
                // `(cl (not (= a0 b0)) ... (= (f a0 ...) (f b0 ...)))` -> `eq_congruent`
                // (preserving exact arg count/order, including identical `(= a_i a_i)`).
                std::vector<Term*> raw_l = extract_raw_clause_lits(th, arg);
                if (raw_l.size() >= 2) {
                    Term* concl = unwrap_annot(raw_l.back());
                    Term *fa = nullptr, *fb = nullptr;
                    if (is_eq_pair(concl, fa, fb) && fa->is_application() && fb->is_application() &&
                        fa->as_app()->function() == fb->as_app()->function() &&
                        fa->as_app()->num_params() == fb->as_app()->num_params() &&
                        fa->as_app()->num_params() + 1 == raw_l.size()) {
                        bool exact = true;
                        for (size_t i = 0; i < fa->as_app()->num_params(); ++i) {
                            Term* nl = unwrap_annot(raw_l[i]);
                            if (!is_app_named(nl, smtlib::NOT) || nl->as_app()->num_params() != 1) { exact = false; break; }
                            Term *ea = nullptr, *eb = nullptr;
                            if (!is_eq_pair(unwrap_annot(nl->as_app()->param(0)), ea, eb)) { exact = false; break; }
                            Term* ai = fa->as_app()->param(i);
                            Term* bi = fb->as_app()->param(i);
                            if (ea != ai || eb != bi) { exact = false; break; }
                        }
                        if (exact) {
                            std::string tid = "t" + std::to_string(next_t++);
                            step_buf << "(step " << tid << " " << fmt_clause(raw_l) << " :rule eq_congruent)\n";
                            ++stats.total_steps;
                            ++stats.verified_rules;
                            emitted_id = std::move(tid);
                            node_emitted_lits = raw_l;
                        }
                    }
                }
            }
            if (emitted_id.empty() && rule == ResoluteRule::TRICHOTOMY) {
                std::vector<Term*> raw_l = extract_raw_clause_lits(th, arg);
                if (raw_l.size() == 3) {
                    for (size_t pi = 0; pi < 3; ++pi) {
                        bool pneg = false;
                        Term* pat = strip_neg(raw_l[pi], pneg);
                        Term *pa = nullptr, *pb = nullptr;
                        if (pneg || !is_eq_pair(pat, pa, pb) ||
                            !pa->sort()->real_sort()->is_numeric_sort() ||
                            !pb->sort()->real_sort()->is_numeric_sort()) continue;
                        Sort* ls1[2] = {pa->sort(), pb->sort()};
                        Sort* ls2[2] = {pb->sort(), pa->sort()};
                        FunctionSymbol* le_f1 = th.get_function(smtlib::LEQ, ls1);
                        FunctionSymbol* le_f2 = th.get_function(smtlib::LEQ, ls2);
                        if (!le_f1 || !le_f2) continue;
                        Term* nle_ab = th.term(th.not_fun(), th.term(le_f1, pa, pb));
                        Term* nle_ba = th.term(th.not_fun(), th.term(le_f2, pb, pa));
                        Term* o0 = unwrap_annot(raw_l[(pi + 1) % 3]);
                        Term* o1 = unwrap_annot(raw_l[(pi + 2) % 3]);
                        if ((o0 == nle_ab && o1 == nle_ba) || (o0 == nle_ba && o1 == nle_ab)) {
                            if (fmt_term(pa) == fmt_term(pb)) {
                                std::string s0 = "t" + std::to_string(next_t++);
                                step_buf << "(step " << s0 << " (cl " << fmt_term(pat) << ") :rule eq_reflexive)\n";
                                ++stats.total_steps;
                                ++stats.verified_rules;
                                emitted_id = std::move(s0);
                                node_emitted_lits = {pat};
                                break;
                            }
                            std::vector<Term*> ord{pat, nle_ab, nle_ba};
                            std::string raw_d = "t" + std::to_string(next_t++);
                            std::string s0 = "t" + std::to_string(next_t++);
                            step_buf << "(step " << raw_d << " (cl (or " << fmt_term(pat)
                                     << " " << fmt_term(nle_ab) << " " << fmt_term(nle_ba)
                                     << ")) :rule la_disequality)\n";
                            step_buf << "(step " << s0 << " " << fmt_clause(ord)
                                     << " :rule or :premises (" << raw_d << "))\n";
                            stats.total_steps += 2;
                            stats.verified_rules += 2;
                            emitted_id = std::move(s0);
                            node_emitted_lits = std::move(ord);
                            break;
                        }
                    }
                }
            }
            if (emitted_id.empty() && rule == ResoluteRule::DISTINCT_MINUS) {
                std::vector<Term*> raw_l = extract_raw_clause_lits(th, arg);
                bool handled_bool_dist = false;
                if (raw_l.size() == 2) {
                    for (size_t k = 0; k < 2; ++k) {
                        bool dneg = false;
                        Term* d_atom = strip_neg(raw_l[k], dneg);
                        if (!dneg || !is_app_named(d_atom, smtlib::DISTINCT)) continue;
                        auto dps = d_atom->as_app()->parameters();
                        if (dps.size() < 3 || !dps[0]->sort()->real_sort()->is_bool_sort()) continue;
                        Term* def_eq = raw_eq(th, d_atom, th.false_term());
                        std::string s_def = "t" + std::to_string(next_t++);
                        std::string s_ep = "t" + std::to_string(next_t++);
                        std::string s_imp = "t" + std::to_string(next_t++);
                        std::string s_fin = "t" + std::to_string(next_t++);
                        std::string fid_c = get_false_id();
                        step_buf << "(step " << s_def << " (cl " << fmt_term(def_eq) << ") :rule distinct_elim)\n";
                        step_buf << "(step " << s_ep << " "
                                 << fmt_clause({th.term(th.not_fun(), def_eq), raw_l[k], th.false_term()})
                                 << " :rule equiv_pos2)\n";
                        step_buf << "(step " << s_imp << " " << fmt_clause({raw_l[k], th.false_term()})
                                 << " :rule resolution :premises (" << s_ep << " " << s_def << "))\n";
                        step_buf << "(step " << s_fin << " " << fmt_clause({raw_l[k]})
                                 << " :rule resolution :premises (" << s_imp << " " << fid_c << "))\n";
                        stats.total_steps += 4; stats.verified_rules += 2; stats.resolution_steps += 2;
                        emitted_id = std::move(s_fin);
                        node_emitted_lits = {raw_l[k]};
                        handled_bool_dist = true;
                        break;
                    }
                }
                if (!handled_bool_dist) {
                    if (std::string d_id = try_emit_internal_axiom(raw_l); !d_id.empty()) {
                        emitted_id = std::move(d_id);
                        node_emitted_lits = std::move(raw_l);
                    }
                }
            }
            if (emitted_id.empty() &&
                (rule == ResoluteRule::ITE1 || rule == ResoluteRule::ITE2 || rule == ResoluteRule::ORACLE)) {
                std::vector<Term*> raw_l = extract_raw_clause_lits(th, arg);
                if (std::string ite_id = try_emit_internal_axiom(raw_l); !ite_id.empty()) {
                    emitted_id = std::move(ite_id);
                    node_emitted_lits = std::move(raw_l);
                }
            }
            if (emitted_id.empty() && lits.size() == 2 &&
                (rule == ResoluteRule::NOT_PLUS || rule == ResoluteRule::NOT_MINUS ||
                 rule == ResoluteRule::SYMM || rule == ResoluteRule::CONG ||
                 rule == ResoluteRule::TRANS)) {
                if (auto comp = find_complementary_pair(th, lits)) {
                    emitted_id = emit_subproof_em(lits, *comp);
                }
            }
            if (emitted_id.empty()) {
                AletheMapping am = map_axiom_to_alethe(th, rule, param, lits);
                if (am.is_hole && rule == ResoluteRule::DISTINCT_MINUS && lits.size() == 2) {
                    // Carcara 1.1.0 simplifies `(distinct b0 b1 b2 ...)` with >= 3 Bool args to `false`.
                    for (size_t k = 0; k < 2; ++k) {
                        bool neg = false;
                        Term* d_atom = strip_neg(lits[k], neg);
                        if (!neg || !is_app_named(d_atom, smtlib::DISTINCT)) continue;
                        auto ps = d_atom->as_app()->parameters();
                        if (ps.size() < 3 || !ps[0]->sort()->real_sort()->is_bool_sort()) continue;
                        Term* def_eq = raw_eq(th, d_atom, th.false_term());
                        std::string s_def = "t" + std::to_string(next_t++);
                        std::string s_ep = "t" + std::to_string(next_t++);
                        std::string s_imp = "t" + std::to_string(next_t++);
                        std::string s_fin = "t" + std::to_string(next_t++);
                        std::string fid_c = get_false_id();
                        step_buf << "(step " << s_def << " (cl " << fmt_term(def_eq) << ") :rule distinct_elim)\n";
                        step_buf << "(step " << s_ep << " "
                                 << fmt_clause({th.term(th.not_fun(), def_eq), lits[k], th.false_term()})
                                 << " :rule equiv_pos2)\n";
                        step_buf << "(step " << s_imp << " " << fmt_clause({lits[k], th.false_term()})
                                 << " :rule resolution :premises (" << s_ep << " " << s_def << "))\n";
                        step_buf << "(step " << s_fin << " " << fmt_clause({lits[k]})
                                 << " :rule resolution :premises (" << s_imp << " " << fid_c << "))\n";
                        stats.total_steps += 4; stats.verified_rules += 2; stats.resolution_steps += 2;
                        emitted_id = std::move(s_fin);
                        node_emitted_lits = {lits[k]};
                        break;
                    }
                }
                if (emitted_id.empty() && am.is_hole) {
                    std::vector<Term*> raw_l;
                    Term* uarg = unwrap_annot(arg);
                    if (uarg && uarg->is_application() && uarg->as_app()->function()->name() == smtlib::OR) {
                        for (Term* p : uarg->as_app()->parameters()) raw_l.push_back(p);
                    } else if (uarg && uarg != th.false_term()) {
                        raw_l.push_back(uarg);
                    }
                    auto is_annot_under_nots = [](Term* x) {
                        while (x && is_app_named(x, smtlib::NOT) && x->as_app()->num_params() == 1) {
                            x = x->as_app()->param(0);
                        }
                        return x && x->is_annotated();
                    };
                    bool any_annot = false;
                    for (Term* rl : raw_l) {
                        if (is_annot_under_nots(rl)) { any_annot = true; break; }
                    }
                    if (any_annot && raw_l.size() == lits.size()) {
                        std::vector<Term*> norm_raw;
                        norm_raw.reserve(raw_l.size());
                        for (Term* rl : raw_l) {
                            Term* cur = rl;
                            while (cur && is_app_named(cur, smtlib::NOT) && cur->as_app()->num_params() == 1) {
                                Term* mid = cur->as_app()->param(0);
                                if (!mid || !is_app_named(mid, smtlib::NOT) || mid->as_app()->num_params() != 1) break;
                                cur = mid->as_app()->param(0);
                            }
                            norm_raw.push_back(cur);
                        }
                        emitted_id = try_emit_bridged_core(rule, norm_raw);
                        if (!emitted_id.empty()) node_emitted_lits = std::move(norm_raw);
                    }
                    if (emitted_id.empty()) emitted_id = try_emit_bridged_core(rule, lits);
                }
                if (emitted_id.empty() && am.is_hole &&
                    (rule == ResoluteRule::ORACLE || rule == ResoluteRule::NOT_PLUS)) {
                    emitted_id = try_emit_bool_em(lits);
                }
                if (emitted_id.empty() && am.is_hole &&
                    (rule == ResoluteRule::FARKAS || rule == ResoluteRule::TRICHOTOMY)) {
                    emitted_id = try_emit_la_diseq_bridge(lits);
                }
                if (emitted_id.empty() && am.is_hole &&
                    (rule == ResoluteRule::EXPAND || rule == ResoluteRule::DEL_ANNOT) &&
                    lits.size() == 1) {
                    Term *ea = nullptr, *eb = nullptr;
                    bool eneg = false;
                    Term* eatom = strip_neg(lits[0], eneg);
                    if (!eneg && is_eq_pair(eatom, ea, eb)) {
                        Term* ua = unwrap_annot(ea);
                        Term* ub = unwrap_annot(eb);
                        bool matched = false;
                        if (rule == ResoluteRule::DEL_ANNOT) {
                            matched = (ua == ub);
                        } else {
                            if (ctx) {
                                for (const auto& [sym_t, def_t] : ctx->aux_defs) {
                                    if (is_app_named(def_t, smtlib::ABS)) continue;
                                    if ((ua == sym_t && ub == def_t) || (ub == sym_t && ua == def_t)) {
                                        matched = true;
                                        break;
                                    }
                                }
                            }
                            auto match_let_or_def = [&](Term* lhs, Term* rhs) -> bool {
                                if (lhs->is_let()) {
                                    auto* lt = lhs->as_let();
                                    std::unordered_map<TermVariable*, Term*> sub;
                                    auto vs = lt->variables();
                                    auto vals = lt->values();
                                    for (size_t i = 0; i < vs.size() && i < vals.size(); ++i) sub[vs[i]] = vals[i];
                                    if (unwrap_annot(substitute_term(th, lt->subterm(), sub)) == rhs) return true;
                                }
                                if (lhs->is_application()) {
                                    auto* app = lhs->as_app();
                                    FunctionSymbol* fn = app->function();
                                    if (fn->is_defined() && fn->definition()) {
                                        std::unordered_map<TermVariable*, Term*> sub;
                                        auto formals = fn->definition_vars();
                                        for (size_t i = 0; i < formals.size() && i < app->num_params(); ++i) {
                                            sub[formals[i]] = app->param(i);
                                        }
                                        if (unwrap_annot(substitute_term(th, fn->definition(), sub)) == rhs) return true;
                                    }
                                }
                                return false;
                            };
                            if (!matched && (match_let_or_def(ua, ub) || match_let_or_def(ub, ua))) {
                                // Only emit `refl` when the Alethe checker can verify it (aux_defs);
                                // keep `let` / `define-fun` expansion honest unless Carcara expands them.
                                matched = false;
                            }
                        }
                        if (matched) {
                            std::string s0 = "t" + std::to_string(next_t++);
                            step_buf << "(step " << s0 << " " << fmt_clause({lits[0]}) << " :rule refl)\n";
                            ++stats.total_steps; ++stats.verified_rules;
                            emitted_id = std::move(s0);
                            node_emitted_lits = {lits[0]};
                        }
                    }
                }
                if (emitted_id.empty() && am.is_hole && lits.size() == 2) {
                    if (auto comp = find_complementary_pair(th, lits)) {
                        emitted_id = emit_subproof_em(lits, *comp);
                    }
                }
                if (emitted_id.empty() && am.is_hole &&
                    (rule == ResoluteRule::OR_PLUS || rule == ResoluteRule::NOT_PLUS || rule == ResoluteRule::ORACLE)) {
                    Term* not_false = th.term(th.not_fun(), th.false_term());
                    for (Term* x : lits) {
                        Term* ux = unwrap_annot(x);
                        if (ux == th.true_term()) {
                            emitted_id = get_true_id();
                            node_emitted_lits = {ux};
                            break;
                        }
                        if (ux == not_false) {
                            emitted_id = get_false_id();
                            node_emitted_lits = {ux};
                            break;
                        }
                        Term *ea = nullptr, *eb = nullptr;
                        if (is_eq_pair(ux, ea, eb) && (ea == eb || fmt_term(ea) == fmt_term(eb))) {
                            std::string rid = "t" + std::to_string(next_t++);
                            step_buf << "(step " << rid << " (cl " << fmt_term(ux) << ") :rule eq_reflexive)\n";
                            ++stats.total_steps; ++stats.verified_rules;
                            emitted_id = std::move(rid);
                            node_emitted_lits = {ux};
                            break;
                        }
                        if (is_app_named(ux, smtlib::NOT) && ux->as_app()->num_params() == 1 &&
                            is_const_false_num_eq(ux->as_app()->param(0))) {
                            std::string rid = "t" + std::to_string(next_t++);
                            step_buf << "(step " << rid << " (cl " << fmt_term(ux) << ") :rule la_generic :args (1))\n";
                            ++stats.total_steps; ++stats.verified_rules;
                            emitted_id = std::move(rid);
                            node_emitted_lits = {ux};
                            break;
                        }
                    }
                }
                bool emitted_is_hole = false;
                if (emitted_id.empty()) {
                    std::string tid = "t" + std::to_string(next_t++);
                    step_buf << "(step " << tid << " " << fmt_clause(lits) << " :rule " << am.rule;
                    if (!am.args.empty()) step_buf << " :args (" << am.args << ")";
                    step_buf << ")";
                    if (!am.comment.empty()) step_buf << " ; resolute-rule: " << am.comment;
                    step_buf << "\n";
                    ++stats.total_steps;
                    if (am.is_hole) { ++stats.hole_steps; emitted_is_hole = true; }
                    else ++stats.verified_rules;
                    emitted_id = tid;
                }
                split_id[node] = emitted_id;
                if (unit_or_leaves.count(node)) {
                    Term* rl = leaf_raw_map[node];
                    std::string uid = emitted_is_hole ? std::string{} : emit_clause_to_unit_or(emitted_id, node_emitted_lits, rl);
                    if (uid.empty()) {
                        uid = "t" + std::to_string(next_t++);
                        step_buf << "(step " << uid << " " << fmt_clause({rl}) << " :rule hole)"
                                 << " ; resolute-rule: " << resolute_rule_name(rule) << " (unit-or)\n";
                        ++stats.total_steps;
                        ++stats.hole_steps;
                    }
                    unit_id[node] = std::move(uid);
                }
            } else {
                split_id[node] = emitted_id;
                if (unit_or_leaves.count(node)) {
                    Term* rl = leaf_raw_map[node];
                    std::string uid = emit_clause_to_unit_or(emitted_id, node_emitted_lits, rl);
                    if (uid.empty()) {
                        uid = "t" + std::to_string(next_t++);
                        step_buf << "(step " << uid << " " << fmt_clause({rl}) << " :rule hole)"
                                 << " ; resolute-rule: " << resolute_rule_name(rule) << " (unit-or)\n";
                        ++stats.total_steps;
                        ++stats.hole_steps;
                    }
                    unit_id[node] = std::move(uid);
                }
            }
            emitted_raw_lits[node] = node_emitted_lits;
            if (rule == ResoluteRule::CONG || rule == ResoluteRule::TRANS ||
                rule == ResoluteRule::SYMM || rule == ResoluteRule::REFL ||
                rule == ResoluteRule::TRICHOTOMY ||
                rule == ResoluteRule::IFF_MINUS1 || rule == ResoluteRule::IFF_MINUS2 ||
                rule == ResoluteRule::IFF_PLUS1 || rule == ResoluteRule::IFF_PLUS2 ||
                rule == ResoluteRule::NOT_MINUS || rule == ResoluteRule::DISTINCT_MINUS ||
                rule == ResoluteRule::SELECTSTORE2 || rule == ResoluteRule::ITE1 ||
                rule == ResoluteRule::ITE2 || rule == ResoluteRule::ORACLE) {
                // Keep exact oriented/double-negated raw literals in `emitted_raw_lits`,
                // while indexing normalized literals in `emitted_lits` for resolution matching.
                std::vector<Term*> normed;
                normed.reserve(node_emitted_lits.size());
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> ns;
                for (Term* x : node_emitted_lits) {
                    Term* nx = norm_lit(th, x);
                    if (ns.insert(nx).second) normed.push_back(nx);
                }
                emitted_lits[node] = std::move(normed);
            } else {
                emitted_lits[node] = std::move(node_emitted_lits);
            }
            done.insert(node);
            continue;
        }

        if (fn == "res") {
            if (app->num_params() != 3) return {};
            Term* p1 = app->param(1);
            Term* p2 = app->param(2);
            if (!post) {
                st.push_back({node, true});
                if (!done.count(p1)) st.push_back({p1, false});
                if (!done.count(p2)) st.push_back({p2, false});
                continue;
            }
            Term* piv = norm_lit(th, app->param(0));
            Term* npiv = neg_norm_lit(th, app->param(0));
            const auto& c1 = emitted_lits[p1];
            const auto& c2 = emitted_lits[p2];
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> s1(c1.begin(), c1.end());
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> s2(c2.begin(), c2.end());
            auto r1_it = leaf_raw_map.find(p1);
            auto r2_it = leaf_raw_map.find(p2);
            Term* rl1 = (r1_it != leaf_raw_map.end()) ? r1_it->second : nullptr;
            Term* rl2 = (r2_it != leaf_raw_map.end()) ? r2_it->second : nullptr;
            bool dir1 = s1.count(piv) && s2.count(npiv);
            bool dir2 = s1.count(npiv) && s2.count(piv);
            bool use_u1 = false, use_u2 = false;
            if (!dir1 && !dir2) {
                if ((s1.count(piv) || rl1 == piv) && (s2.count(npiv) || rl2 == npiv)) {
                    dir1 = true; use_u1 = !s1.count(piv); use_u2 = !s2.count(npiv);
                } else if ((s1.count(npiv) || rl1 == npiv) && (s2.count(piv) || rl2 == piv)) {
                    dir2 = true; use_u1 = !s1.count(npiv); use_u2 = !s2.count(piv);
                } else {
                    // Sound proof trimming: if a child derived a strictly stronger clause (subset)
                    // that already omits the pivot, forward that stronger clause directly!
                    bool p1_has = s1.count(piv) || s1.count(npiv) || rl1 == piv || rl1 == npiv;
                    bool p2_has = s2.count(piv) || s2.count(npiv) || rl2 == piv || rl2 == npiv;
                    if (!p1_has) {
                        split_id[node] = split_id[p1];
                        emitted_lits[node] = c1;
                        emitted_raw_lits[node] = emitted_raw_lits.count(p1) ? emitted_raw_lits[p1] : c1;
                        done.insert(node);
                        continue;
                    }
                    if (!p2_has) {
                        split_id[node] = split_id[p2];
                        emitted_lits[node] = c2;
                        emitted_raw_lits[node] = emitted_raw_lits.count(p2) ? emitted_raw_lits[p2] : c2;
                        done.insert(node);
                        continue;
                    }
                    return {};
                }
            }
            std::string id1 = (use_u1 && unit_id.count(p1)) ? unit_id[p1] : split_id[p1];
            std::string id2 = (use_u2 && unit_id.count(p2)) ? unit_id[p2] : split_id[p2];
            Term* drop1 = dir1 ? piv : npiv;
            Term* drop2 = dir1 ? npiv : piv;
            std::vector<Term*> rc1;
            if (use_u1) {
                Term* raw_u = unwrap_annot(p1)->as_app()->param(0);
                rc1 = {unwrap_annot(raw_u)};
            } else {
                rc1 = emitted_raw_lits.count(p1) ? emitted_raw_lits[p1] : c1;
            }
            std::vector<Term*> rc2;
            if (use_u2) {
                Term* raw_u = unwrap_annot(p2)->as_app()->param(0);
                rc2 = {unwrap_annot(raw_u)};
            } else {
                rc2 = emitted_raw_lits.count(p2) ? emitted_raw_lits[p2] : c2;
            }

            auto norm_lifted = [&](Term* t) -> Term* {
                return norm_lit(th, orig_to_proxy_term.empty() ? t : lift_proxies(t, nullptr));
            };
            auto lift_raw = [&](Term* t) -> Term* {
                t = unwrap_annot(t);
                return orig_to_proxy_term.empty() ? t : lift_proxies(t, nullptr);
            };
            Term* drop1_l = norm_lifted(drop1);
            Term* drop2_l = norm_lifted(drop2);
            // Align raw pivot orientation and double negations for strict Carcara 1.1.0 resolution.
            auto align_side_to = [&](std::string& cur_id, std::vector<Term*>& rc,
                                     Term* drop_norm_l, Term* target_raw) {
                auto is_feq = [&](Term* a, Term* b) -> bool {
                    a = unwrap_annot(a); b = unwrap_annot(b);
                    bool na = is_app_named(a, smtlib::NOT) && a->as_app()->num_params() == 1;
                    bool nb = is_app_named(b, smtlib::NOT) && b->as_app()->num_params() == 1;
                    if (na != nb) return false;
                    if (na) { a = unwrap_annot(a->as_app()->param(0)); b = unwrap_annot(b->as_app()->param(0)); }
                    Term *a0 = nullptr, *a1 = nullptr, *b0 = nullptr, *b1 = nullptr;
                    return is_eq_pair(a, a0, a1) && is_eq_pair(b, b0, b1) && a0 != a1 &&
                           fmt_term(a0) != fmt_term(a1) &&
                           lift_raw(a0) == lift_raw(b1) && lift_raw(a1) == lift_raw(b0);
                };
                auto count_nots = [](Term* t) -> int {
                    t = unwrap_annot(t);
                    int n = 0;
                    while (t && is_app_named(t, smtlib::NOT) && t->as_app()->num_params() == 1) {
                        ++n;
                        t = unwrap_annot(t->as_app()->param(0));
                    }
                    return n;
                };
                int want_nots = count_nots(target_raw);
                for (size_t pass = 0; pass < rc.size(); ++pass) {
                    Term* bad = nullptr;
                    for (Term* x : rc) {
                        if (norm_lifted(x) == drop_norm_l && lift_raw(x) != lift_raw(target_raw)) {
                            bad = x; break;
                        }
                    }
                    if (!bad) break;
                    Term* step_bl = bad;
                    while (lift_raw(step_bl) != lift_raw(target_raw) && count_nots(step_bl) >= want_nots + 2) {
                        Term* mid = unwrap_annot(step_bl->as_app()->param(0));
                        Term* next_bl = unwrap_annot(mid->as_app()->param(0));
                        Term* not_step_bl = th.term(th.not_fun(), step_bl);
                        std::string s_nn = "t" + std::to_string(next_t++);
                        step_buf << "(step " << s_nn << " " << fmt_clause({not_step_bl, next_bl}) << " :rule not_not)\n";
                        ++stats.total_steps; ++stats.verified_rules;
                        std::vector<Term*> nxt;
                        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
                        for (Term* y : rc) if (y != step_bl && seen.insert(y).second) nxt.push_back(y);
                        if (seen.insert(next_bl).second) nxt.push_back(next_bl);
                        std::string rid = "t" + std::to_string(next_t++);
                        step_buf << "(step " << rid << " " << fmt_clause(nxt)
                                 << " :rule resolution :premises (" << cur_id << " " << s_nn << "))\n";
                        ++stats.total_steps; ++stats.resolution_steps;
                        cur_id = std::move(rid);
                        rc = std::move(nxt);
                        step_bl = next_bl;
                        if (lift_raw(step_bl) == lift_raw(target_raw)) break;
                    }
                    if (lift_raw(step_bl) != lift_raw(target_raw) && is_feq(step_bl, target_raw)) {
                        Term* sym_tgt = target_raw;
                        bool tneg = false;
                        Term* tatom_raw = is_app_named(target_raw, smtlib::NOT) && target_raw->as_app()->num_params() == 1
                            ? target_raw->as_app()->param(0) : target_raw;
                        (void)tneg;
                        if (lift_raw(step_bl) != unwrap_annot(step_bl) || (tatom_raw && tatom_raw->is_annotated())) {
                            bool bneg = false;
                            Term* batom = strip_neg(step_bl, bneg);
                            Term *ba = nullptr, *bb = nullptr;
                            if (is_eq_pair(batom, ba, bb)) {
                                Term* eq_ba = th.mk_eq(bb, ba);
                                sym_tgt = bneg ? th.term(th.not_fun(), eq_ba) : eq_ba;
                            }
                        }
                        std::string br = emit_eq_symm_bridge(step_bl, sym_tgt);
                        if (!br.empty()) {
                            std::vector<Term*> nxt;
                            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
                            for (Term* y : rc) if (y != step_bl && seen.insert(y).second) nxt.push_back(y);
                            if (seen.insert(sym_tgt).second) nxt.push_back(sym_tgt);
                            std::string rid = "t" + std::to_string(next_t++);
                            step_buf << "(step " << rid << " " << fmt_clause(nxt)
                                     << " :rule resolution :premises (" << cur_id << " " << br << "))\n";
                            ++stats.total_steps; ++stats.resolution_steps;
                            cur_id = std::move(rid);
                            rc = std::move(nxt);
                        }
                    }
                    if (step_bl == bad && !is_feq(step_bl, target_raw)) break;
                }
            };
            // Always align every raw variant matching `drop1`/`drop2` (e.g. when a CC clause
            // contains both `(not (= (f a) b))` and `(not (= b (f a)))`) for strict Carcara 1.1.0 resolution.
            if (!use_u1 && !use_u2) {
                Term* r1 = nullptr; Term* r2 = nullptr;
                for (Term* x : rc1) if (norm_lifted(x) == drop1_l) { r1 = x; break; }
                for (Term* x : rc2) if (norm_lifted(x) == drop2_l) { r2 = x; break; }
                if (r1 && r2) {
                    bool r2_neg = is_app_named(r2, smtlib::NOT) && r2->as_app()->num_params() == 1;
                    Term* r2_atom = r2_neg ? unwrap_annot(r2->as_app()->param(0)) : r2;
                    Term* want_r1 = r2_neg ? r2_atom : th.term(th.not_fun(), r2);
                    align_side_to(id1, rc1, drop1_l, want_r1);
                    Term* cur_r1 = nullptr;
                    for (Term* x : rc1) if (norm_lifted(x) == drop1_l) { cur_r1 = x; break; }
                    if (cur_r1) {
                        bool r1_neg = is_app_named(cur_r1, smtlib::NOT) && cur_r1->as_app()->num_params() == 1;
                        Term* r1_atom = r1_neg ? unwrap_annot(cur_r1->as_app()->param(0)) : cur_r1;
                        Term* want_r2 = r1_neg ? r1_atom : th.term(th.not_fun(), cur_r1);
                        align_side_to(id2, rc2, drop2_l, want_r2);
                    }
                }
            } else if (use_u1 && !use_u2 && rc1.size() == 1) {
                Term* r1 = rc1[0];
                bool r1_neg = is_app_named(r1, smtlib::NOT) && r1->as_app()->num_params() == 1;
                Term* want_r2 = r1_neg ? unwrap_annot(r1->as_app()->param(0)) : th.term(th.not_fun(), r1);
                align_side_to(id2, rc2, drop2_l, want_r2);
            } else if (!use_u1 && use_u2 && rc2.size() == 1) {
                Term* r2 = rc2[0];
                bool r2_neg = is_app_named(r2, smtlib::NOT) && r2->as_app()->num_params() == 1;
                Term* want_r1 = r2_neg ? unwrap_annot(r2->as_app()->param(0)) : th.term(th.not_fun(), r2);
                align_side_to(id1, rc1, drop1_l, want_r1);
            }

            std::vector<Term*> out_norm;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> out_norm_seen;
            if (!use_u1) {
                for (Term* l : c1) if (norm_lifted(l) != drop1_l && out_norm_seen.insert(l).second) out_norm.push_back(l);
            }
            if (!use_u2) {
                for (Term* l : c2) if (norm_lifted(l) != drop2_l && out_norm_seen.insert(l).second) out_norm.push_back(l);
            }
            std::vector<Term*> out_raw;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> out_raw_seen;
            if (!use_u1) {
                for (Term* l : rc1) if (norm_lifted(l) != drop1_l && out_raw_seen.insert(l).second) out_raw.push_back(l);
            }
            if (!use_u2) {
                for (Term* l : rc2) if (norm_lifted(l) != drop2_l && out_raw_seen.insert(l).second) out_raw.push_back(l);
            }
            std::string tid = "t" + std::to_string(next_t++);
            step_buf << "(step " << tid << " " << fmt_clause(out_raw)
                     << " :rule resolution :premises (" << id1 << " " << id2 << "))\n";
            ++stats.total_steps;
            ++stats.resolution_steps;
            bool derived_empty = out_raw.empty();
            split_id[node] = tid;
            emitted_lits[node] = std::move(out_norm);
            emitted_raw_lits[node] = std::move(out_raw);
            done.insert(node);
            if (derived_empty) break;
            continue;
        }
        if (fn == "quant" && app->num_params() == 3) {
            Term* oq = unwrap_annot(app->param(0));
            Term* sq = unwrap_annot(app->param(1));
            Term* eq_q = th.term(th.get_equals_fun(th.bool_sort()), oq, sq);
            Term* norm_q = norm_lit(th, eq_q);
            std::string tid = "t" + std::to_string(next_t++);
            step_buf << "(step " << tid << " " << fmt_clause({eq_q}) << " :rule hole)\n";
            ++stats.total_steps;
            ++stats.hole_steps;
            split_id[node] = tid;
            leaf_raw_map[node] = norm_q;
            emitted_lits[node] = {norm_q};
            emitted_raw_lits[node] = {eq_q};
            done.insert(node);
            continue;
        }
        return {};
    }

    // In Alethe, a bare `(assume a0 false)` or `(assume a0 (not true))` must be explicitly
    // closed with `:rule false`/`:rule true` + `:rule resolution` to derive `(cl)`.
    {
        Term* rr = unwrap_annot(resolute_proof);
        if (rr && rr->is_application() && rr->as_app()->function()->name() == "assume" &&
            rr->as_app()->num_params() == 1) {
            Term* arg = unwrap_annot(rr->as_app()->param(0));
            std::string aid = split_id.count(resolute_proof) ? split_id[resolute_proof]
                                                             : (unit_id.count(resolute_proof) ? unit_id[resolute_proof] : "");
            if (!aid.empty() && arg == th.false_term()) {
                std::string fid = get_false_id();
                std::string eid = "t" + std::to_string(next_t++);
                step_buf << "(step " << eid << " (cl) :rule resolution :premises (" << aid << " " << fid << "))\n";
                ++stats.total_steps;
                ++stats.resolution_steps;
            } else if (!aid.empty() && arg == neg_norm_lit(th, th.true_term())) {
                std::string tid_true = get_true_id();
                std::string eid = "t" + std::to_string(next_t++);
                step_buf << "(step " << eid << " (cl) :rule resolution :premises (" << aid << " " << tid_true << "))\n";
                ++stats.total_steps;
                ++stats.resolution_steps;
            }
        }
    }

    std::string body = assume_buf.str() + step_buf.str();
    std::string sh_defs = sh_def_buf.str();
    std::ostringstream def_buf;
    if (ctx && !ctx->aux_defs.empty()) {
        auto is_sym_char = [](unsigned char c) -> bool {
            return std::isalnum(c) || c == '_' || c == '.' || c == '-' || c == '@' || c == '!';
        };
        // Single linear token pass over `body` and `sh_defs` to collect all referenced `@...` symbols.
        std::unordered_set<std::string> body_syms;
        auto scan_syms = [&](const std::string& text) {
            for (size_t i = 0; i < text.size(); ) {
                if (text[i] == '@' && (i == 0 || !is_sym_char(static_cast<unsigned char>(text[i - 1])))) {
                    size_t j = i + 1;
                    while (j < text.size() && is_sym_char(static_cast<unsigned char>(text[j]))) ++j;
                    body_syms.emplace(text.substr(i, j - i));
                    i = j;
                } else {
                    ++i;
                }
            }
        };
        scan_syms(body);
        scan_syms(sh_defs);
        std::unordered_map<std::string, std::pair<Term*, Term*>> def_by_name;
        std::vector<std::string> def_names;
        for (const auto& [proxy, orig] : ctx->aux_defs) {
            if (!proxy || !orig || !proxy->is_application()) continue;
            auto* pa = proxy->as_app();
            if (pa->num_params() != 0) continue;
            std::string nm(pa->function()->name());
            if (nm.empty() || nm[0] != '@') continue;
            if (def_by_name.emplace(nm, std::make_pair(proxy, unwrap_annot(orig))).second) {
                def_names.push_back(nm);
            }
        }
        // Memoized check for whether a term has any proper descendant in `orig_to_proxy_name`,
        // preventing exponential DAG-to-tree string expansion in `print_term::append`.
        std::unordered_map<Term*, bool, TermPtrHash, TermPtrEq> has_proxy_memo;
        std::function<bool(Term*)> has_proxy_desc = [&](Term* t) -> bool {
            t = unwrap_annot(t);
            if (!t || !t->is_application()) return false;
            if (auto it = has_proxy_memo.find(t); it != has_proxy_memo.end()) return it->second;
            bool res = false;
            auto* app = t->as_app();
            for (Term* ch : app->parameters()) {
                Term* cu = unwrap_annot(ch);
                if (orig_to_proxy_name.count(cu) || proxy_to_orig.count(cu) || has_proxy_desc(cu)) {
                    res = true;
                    break;
                }
            }
            has_proxy_memo.emplace(t, res);
            return res;
        };
        std::function<void(std::string&, Term*, Term*, std::vector<std::string>&)> fmt_with_proxies =
            [&](std::string& out, Term* t, Term* root, std::vector<std::string>& deps) {
                t = unwrap_annot(t);
                if (!t) return;
                if (t != root) {
                    if (auto it = orig_to_proxy_name.find(t); it != orig_to_proxy_name.end()) {
                        out += it->second;
                        deps.push_back(it->second);
                        return;
                    }
                    if (t->is_application() && t->as_app()->num_params() == 0) {
                        std::string_view pnm = t->as_app()->function()->name();
                        if (!pnm.empty() && pnm[0] == '@' && def_by_name.count(std::string(pnm))) {
                            out += pnm;
                            deps.emplace_back(pnm);
                            return;
                        }
                    }
                }
                if (!t->is_application() || t->as_app()->num_params() == 0 || !has_proxy_desc(t)) {
                    print_term::append(out, t);
                    return;
                }
                auto* app = t->as_app();
                out.push_back('(');
                out += app->function()->indexed_name();
                for (Term* ch : app->parameters()) {
                    out.push_back(' ');
                    fmt_with_proxies(out, ch, root, deps);
                }
                out.push_back(')');
            };
        std::unordered_set<std::string> emitted_def;
        std::unordered_set<std::string> active_def;
        std::function<void(const std::string&)> emit_def_rec = [&](const std::string& nm) {
            if (emitted_def.count(nm) || !active_def.insert(nm).second) return;
            auto it = def_by_name.find(nm);
            if (it == def_by_name.end()) { active_def.erase(nm); return; }
            std::string rhs;
            std::vector<std::string> deps;
            Term* lifted_rhs = lift_proxies(it->second.second, it->second.second);
            fmt_with_proxies(rhs, lifted_rhs, lifted_rhs, deps);
            for (const std::string& other : deps) {
                if (other != nm) emit_def_rec(other);
            }
            def_buf << "(define-fun " << nm << " () " << it->second.first->sort()->to_string()
                    << " " << rhs << ")\n";
            emitted_def.insert(nm);
            active_def.erase(nm);
        };
        for (const std::string& nm : def_names) {
            if (body_syms.count(nm)) emit_def_rec(nm);
        }
    }

    if (out_stats) *out_stats = stats;
    return def_buf.str() + sh_defs + body;
}

} // namespace alethe_detail

std::string AletheProof::export_from_resolute(Theory& th, Term* resolute_proof,
                                              AletheStats* out_stats,
                                              const AletheExportContext* ctx) {
    if (!resolute_proof) return {};
    alethe_detail::AletheExporter exporter(th, resolute_proof, out_stats, ctx);
    return exporter.run();
}

} // namespace helix
