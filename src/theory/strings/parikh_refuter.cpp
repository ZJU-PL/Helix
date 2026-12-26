#include "theory/strings/parikh_refuter.hpp"

#include "theory/strings/unicode_string.hpp"

#include <algorithm>

namespace helix::strings {

ParikhRefuter::ParikhRefuter(StringState& state) : state_(state) {}

void ParikhRefuter::push() {
    encoded_eqs_marks_.push_back(encoded_eqs_order_.size());
    defined_keys_marks_.push_back(defined_keys_order_.size());
    alphabet_id_marks_.push_back(alphabet_id_order_.size());
}

void ParikhRefuter::pop() {
    if (!encoded_eqs_marks_.empty()) {
        size_t m = encoded_eqs_marks_.back();
        encoded_eqs_marks_.pop_back();
        while (encoded_eqs_order_.size() > m) {
            encoded_eqs_.erase(encoded_eqs_order_.back());
            encoded_eqs_order_.pop_back();
        }
    }
    if (!defined_keys_marks_.empty()) {
        size_t m = defined_keys_marks_.back();
        defined_keys_marks_.pop_back();
        while (defined_keys_order_.size() > m) {
            defined_keys_.erase(defined_keys_order_.back());
            defined_keys_order_.pop_back();
        }
    }
    if (!alphabet_id_marks_.empty()) {
        size_t m = alphabet_id_marks_.back();
        alphabet_id_marks_.pop_back();
        while (alphabet_id_order_.size() > m) {
            alphabet_to_id_.erase(alphabet_id_order_.back());
            alphabet_id_order_.pop_back();
        }
    }
}

void ParikhRefuter::backtrack_all() {}

uint32_t ParikhRefuter::get_or_assign_alphabet_id(const std::vector<uint32_t>& sorted_alphabet) {
    if (auto it = alphabet_to_id_.find(sorted_alphabet); it != alphabet_to_id_.end()) {
        return it->second;
    }
    uint32_t id = next_alphabet_id_++;
    alphabet_to_id_.emplace(sorted_alphabet, id);
    alphabet_id_order_.push_back(sorted_alphabet);
    return id;
}

uint32_t ParikhRefuter::char_index(uint32_t cp, const std::vector<uint32_t>& alphabet) const noexcept {
    for (size_t i = 0; i < alphabet.size(); ++i) {
        if (alphabet[i] == cp) return static_cast<uint32_t>(i);
    }
    return static_cast<uint32_t>(alphabet.size()); // catch-all "other" bucket
}

void ParikhRefuter::collect_alphabet(const std::vector<Term*>& side,
                                     std::vector<uint32_t>& alphabet) const {
    for (Term* t : side) {
        if (!StringState::is_string_const(t)) continue;
        UString u = from_utf8(t->as_const()->raw_string());
        for (uint32_t cp : u) {
            if (alphabet.size() >= kMaxProjectedChars) return;
            if (std::find(alphabet.begin(), alphabet.end(), cp) == alphabet.end()) {
                alphabet.push_back(cp);
            }
        }
    }
}

std::vector<ParikhRefuter::Block> ParikhRefuter::build_blocks(
    const std::vector<Term*>& side,
    const std::vector<uint32_t>& alphabet) const {
    std::vector<Block> blocks;
    blocks.reserve(side.size());
    for (Term* t : side) {
        if (!t || StringState::is_empty_string_const(t)) continue;
        Block b;
        b.term = t;
        if (StringState::is_string_const(t)) {
            b.is_const = true;
            UString u = from_utf8(t->as_const()->raw_string());
            b.char_indices.reserve(u.size());
            for (uint32_t cp : u) b.char_indices.push_back(char_index(cp, alphabet));
        }
        blocks.push_back(std::move(b));
    }
    return blocks;
}

Term* ParikhRefuter::cnt1(Term* var, uint32_t c, uint32_t alph_id) {
    Term* args[3] = {var, state_.mk_int(static_cast<int64_t>(c)), state_.mk_int(static_cast<int64_t>(alph_id))};
    return state_.get_or_create_skolem("pk_c1", args, state_.int_sort());
}

Term* ParikhRefuter::cnt2(Term* var, uint32_t c, uint32_t d, uint32_t alph_id) {
    Term* args[4] = {
        var,
        state_.mk_int(static_cast<int64_t>(c)),
        state_.mk_int(static_cast<int64_t>(d)),
        state_.mk_int(static_cast<int64_t>(alph_id))
    };
    return state_.get_or_create_skolem("pk_c2", args, state_.int_sort());
}

Term* ParikhRefuter::first_char(Term* var, uint32_t c, uint32_t alph_id) {
    Term* args[3] = {var, state_.mk_int(static_cast<int64_t>(c)), state_.mk_int(static_cast<int64_t>(alph_id))};
    return state_.get_or_create_skolem("pk_fst", args, state_.th().bool_sort());
}

Term* ParikhRefuter::last_char(Term* var, uint32_t c, uint32_t alph_id) {
    Term* args[3] = {var, state_.mk_int(static_cast<int64_t>(c)), state_.mk_int(static_cast<int64_t>(alph_id))};
    return state_.get_or_create_skolem("pk_lst", args, state_.th().bool_sort());
}

Term* ParikhRefuter::window2(Term* var) {
    Term* args[1] = {var};
    return state_.get_or_create_skolem("pk_w2", args, state_.int_sort());
}

Term* ParikhRefuter::indicator(Term* cond) {
    if (cond == state_.th().true_term()) return state_.mk_int(1);
    if (cond == state_.th().false_term()) return state_.mk_int(0);
    Term* args[1] = {cond};
    Term* ind = state_.get_or_create_skolem("pk_ind", args, state_.int_sort());
    if (defined_keys_.insert(ind).second) {
        defined_keys_order_.push_back(ind);
        Term* zero = state_.mk_int(0);
        Term* one = state_.mk_int(1);
        state_.emit_global_lemma(state_.th().mk_implies(cond, state_.th().mk_eq(ind, one)));
        state_.emit_global_lemma(state_.th().mk_implies(state_.th().mk_not(cond), state_.th().mk_eq(ind, zero)));
    }
    return ind;
}

bool ParikhRefuter::ensure_k1_defs(Term* var, uint32_t p, uint32_t alph_id) {
    Term* key = cnt1(var, 0, alph_id);
    if (!defined_keys_.insert(key).second) return false;
    defined_keys_order_.push_back(key);

    Term* zero = state_.mk_int(0);
    std::vector<Term*> sum_terms;
    sum_terms.reserve(p);
    bool emitted = false;
    for (uint32_t c = 0; c < p; ++c) {
        Term* ci = cnt1(var, c, alph_id);
        sum_terms.push_back(ci);
        emitted |= state_.emit_global_lemma(state_.mk_int_ge(ci, zero));
        if (state_.has_conflict()) return true;
    }
    emitted |= state_.emit_global_lemma(state_.th().mk_eq(state_.mk_int_add(sum_terms), state_.mk_len(var)));
    return emitted;
}

bool ParikhRefuter::ensure_k2_defs(Term* var, uint32_t p, uint32_t alph_id) {
    bool emitted = ensure_k1_defs(var, p, alph_id);
    if (state_.has_conflict()) return true;

    Term* key = cnt2(var, 0, 0, alph_id);
    if (!defined_keys_.insert(key).second) return emitted;
    defined_keys_order_.push_back(key);

    Term* zero = state_.mk_int(0);
    Term* one = state_.mk_int(1);
    Term* two = state_.mk_int(2);
    Term* len_v = state_.mk_len(var);
    Term* is_emp = state_.th().mk_eq(len_v, zero);
    Term* is_one = state_.th().mk_eq(len_v, one);

    // 1. First / last letter one-hot indicators
    std::vector<Term*> fs, ls;
    fs.reserve(p);
    ls.reserve(p);
    for (uint32_t c = 0; c < p; ++c) {
        fs.push_back(first_char(var, c, alph_id));
        ls.push_back(last_char(var, c, alph_id));
    }
    for (uint32_t c = 0; c < p; ++c) {
        for (uint32_t d = c + 1; d < p; ++d) {
            emitted |= state_.emit_global_lemma(
                state_.th().mk_or(state_.th().mk_not(fs[c]), state_.th().mk_not(fs[d])));
            emitted |= state_.emit_global_lemma(
                state_.th().mk_or(state_.th().mk_not(ls[c]), state_.th().mk_not(ls[d])));
        }
        // len(var) = 1 => first(c) <=> last(c)
        emitted |= state_.emit_global_lemma(
            state_.th().mk_implies(is_one, state_.th().mk_eq(fs[c], ls[c])));
    }
    emitted |= state_.emit_global_lemma(state_.th().mk_eq(is_emp, state_.th().mk_not(state_.th().mk_or(fs))));
    emitted |= state_.emit_global_lemma(state_.th().mk_eq(is_emp, state_.th().mk_not(state_.th().mk_or(ls))));
    if (state_.has_conflict()) return true;

    // 2. Window count w2 = max(0, len(var) - 1)
    Term* w2 = window2(var);
    Term* fits = state_.mk_int_ge(len_v, two);
    emitted |= state_.emit_global_lemma(state_.mk_int_ge(w2, zero));
    emitted |= state_.emit_global_lemma(state_.th().mk_implies(fits, state_.th().mk_eq(w2, state_.mk_int_sub(len_v, one))));
    emitted |= state_.emit_global_lemma(state_.th().mk_implies(state_.th().mk_not(fits), state_.th().mk_eq(w2, zero)));
    if (state_.has_conflict()) return true;

    // 3. Bigram non-negativity + window marginal sum
    std::vector<Term*> all_c2;
    all_c2.reserve(static_cast<size_t>(p) * p);
    for (uint32_t c = 0; c < p; ++c) {
        for (uint32_t d = 0; d < p; ++d) {
            Term* bij = cnt2(var, c, d, alph_id);
            all_c2.push_back(bij);
            emitted |= state_.emit_global_lemma(state_.mk_int_ge(bij, zero));
        }
    }
    emitted |= state_.emit_global_lemma(state_.th().mk_eq(state_.mk_int_add(all_c2), w2));
    if (state_.has_conflict()) return true;

    // 4. De-Bruijn flow conservation:
    //    sum_d cnt2(var, c, d) = cnt1(var, c) - ind(last(var, c))
    //    sum_d cnt2(var, d, c) = cnt1(var, c) - ind(first(var, c))
    for (uint32_t c = 0; c < p; ++c) {
        std::vector<Term*> out_edges, in_edges;
        out_edges.reserve(p);
        in_edges.reserve(p);
        for (uint32_t d = 0; d < p; ++d) {
            out_edges.push_back(cnt2(var, c, d, alph_id));
            in_edges.push_back(cnt2(var, d, c, alph_id));
        }
        Term* c1 = cnt1(var, c, alph_id);
        emitted |= state_.emit_global_lemma(
            state_.th().mk_eq(state_.mk_int_add(out_edges), state_.mk_int_sub(c1, indicator(ls[c]))));
        emitted |= state_.emit_global_lemma(
            state_.th().mk_eq(state_.mk_int_add(in_edges), state_.mk_int_sub(c1, indicator(fs[c]))));
        if (state_.has_conflict()) return true;
    }

    return emitted;
}

bool ParikhRefuter::encode_k1(const WordEquation& weq, const std::vector<uint32_t>& alphabet, uint32_t alph_id) {
    const uint32_t p = static_cast<uint32_t>(alphabet.size()) + 1; // +1 for catch-all bucket
    auto lblocks = build_blocks(weq.lhs, alphabet);
    auto rblocks = build_blocks(weq.rhs, alphabet);

    bool emitted = false;
    for (const Block& b : lblocks) {
        if (!b.is_const) emitted |= ensure_k1_defs(b.term, p, alph_id);
        if (state_.has_conflict()) return true;
    }
    for (const Block& b : rblocks) {
        if (!b.is_const) emitted |= ensure_k1_defs(b.term, p, alph_id);
        if (state_.has_conflict()) return true;
    }

    auto side_total = [&](const std::vector<Block>& blocks, uint32_t c) -> Term* {
        int64_t const_sum = 0;
        std::vector<Term*> terms;
        for (const Block& b : blocks) {
            if (b.is_const) {
                for (uint32_t idx : b.char_indices) {
                    if (idx == c) ++const_sum;
                }
            } else {
                terms.push_back(cnt1(b.term, c, alph_id));
            }
        }
        if (const_sum > 0) terms.push_back(state_.mk_int(const_sum));
        if (terms.empty()) return state_.mk_int(0);
        return state_.mk_int_add(terms);
    };

    for (uint32_t c = 0; c < p; ++c) {
        Term* lt = side_total(lblocks, c);
        Term* rt = side_total(rblocks, c);
        if (lt != rt) {
            emitted |= state_.emit_lemma(weq.exp, state_.th().mk_eq(lt, rt));
            if (state_.has_conflict()) return true;
        }
    }
    return emitted;
}

bool ParikhRefuter::encode_k2(const WordEquation& weq, const std::vector<uint32_t>& alphabet, uint32_t alph_id) {
    const uint32_t p = static_cast<uint32_t>(alphabet.size()) + 1;
    if (p > kMaxBigramAlphabet + 1) return false;

    auto lblocks = build_blocks(weq.lhs, alphabet);
    auto rblocks = build_blocks(weq.rhs, alphabet);
    if (lblocks.size() + rblocks.size() > 8) return false;

    bool emitted = false;
    for (const Block& b : lblocks) {
        if (!b.is_const) emitted |= ensure_k2_defs(b.term, p, alph_id);
        if (state_.has_conflict()) return true;
    }
    for (const Block& b : rblocks) {
        if (!b.is_const) emitted |= ensure_k2_defs(b.term, p, alph_id);
        if (state_.has_conflict()) return true;
    }

    Term* zero = state_.mk_int(0);
    auto block_is_empty = [&](const Block& b) -> Term* {
        if (b.is_const) return state_.th().false_term();
        return state_.th().mk_eq(state_.mk_len(b.term), zero);
    };
    auto block_first = [&](const Block& b, uint32_t c) -> Term* {
        if (b.is_const) {
            return (!b.char_indices.empty() && b.char_indices.front() == c)
                ? state_.th().true_term() : state_.th().false_term();
        }
        return first_char(b.term, c, alph_id);
    };
    auto block_last = [&](const Block& b, uint32_t c) -> Term* {
        if (b.is_const) {
            return (!b.char_indices.empty() && b.char_indices.back() == c)
                ? state_.th().true_term() : state_.th().false_term();
        }
        return last_char(b.term, c, alph_id);
    };

    auto side_bigrams = [&](const std::vector<Block>& blocks, uint32_t c, uint32_t d) -> Term* {
        int64_t const_sum = 0;
        std::vector<Term*> terms;
        for (const Block& b : blocks) {
            if (b.is_const) {
                for (size_t k = 0; k + 1 < b.char_indices.size(); ++k) {
                    if (b.char_indices[k] == c && b.char_indices[k + 1] == d) ++const_sum;
                }
            } else {
                terms.push_back(cnt2(b.term, c, d, alph_id));
            }
        }
        // Straddling boundary bigrams across adjacent non-empty blocks
        for (size_t i = 0; i < blocks.size(); ++i) {
            Term* lc = block_last(blocks[i], c);
            if (lc == state_.th().false_term()) continue;
            for (size_t j = i + 1; j < blocks.size(); ++j) {
                Term* fd = block_first(blocks[j], d);
                if (fd != state_.th().false_term()) {
                    std::vector<Term*> conds;
                    if (!blocks[i].is_const) conds.push_back(state_.th().mk_not(block_is_empty(blocks[i])));
                    if (!blocks[j].is_const) conds.push_back(state_.th().mk_not(block_is_empty(blocks[j])));
                    for (size_t t = i + 1; t < j; ++t) {
                        conds.push_back(block_is_empty(blocks[t]));
                    }
                    if (lc != state_.th().true_term()) conds.push_back(lc);
                    if (fd != state_.th().true_term()) conds.push_back(fd);
                    Term* cond = conds.empty() ? state_.th().true_term() : state_.th().mk_and(conds);
                    terms.push_back(indicator(cond));
                }
                // A non-empty constant block blocks all further adjacency across it.
                if (blocks[j].is_const) break;
            }
        }
        if (const_sum > 0) terms.push_back(state_.mk_int(const_sum));
        if (terms.empty()) return state_.mk_int(0);
        return state_.mk_int_add(terms);
    };

    for (uint32_t c = 0; c < p; ++c) {
        for (uint32_t d = 0; d < p; ++d) {
            Term* lt = side_bigrams(lblocks, c, d);
            Term* rt = side_bigrams(rblocks, c, d);
            if (lt != rt) {
                emitted |= state_.emit_lemma(weq.exp, state_.th().mk_eq(lt, rt));
                if (state_.has_conflict()) return true;
            }
        }
    }
    return emitted;
}

Clause* ParikhRefuter::check_parikh() {
    if (!state_.config().strings_parikh) return nullptr;
    if (state_.is_incomplete()) return nullptr;
    if (state_.config().split_limit >= 0 && state_.splits_used() >= state_.config().split_limit) {
        return nullptr;
    }
    const auto& eqs = state_.hard_equations();
    if (eqs.empty()) return nullptr;

    auto make_canonical_key = [](const std::vector<Term*>& a, const std::vector<Term*>& b, uint8_t lvl) {
        auto lex_lt = [](const std::vector<Term*>& x, const std::vector<Term*>& y) {
            if (x.size() != y.size()) return x.size() < y.size();
            for (size_t i = 0; i < x.size(); ++i) {
                uint32_t ix = x[i] ? x[i]->id() : 0u;
                uint32_t iy = y[i] ? y[i]->id() : 0u;
                if (ix != iy) return ix < iy;
            }
            return false;
        };
        return lex_lt(b, a) ? EqKey{b, a, lvl} : EqKey{a, b, lvl};
    };

    for (const WordEquation& weq : eqs) {
        std::vector<uint32_t> alphabet;
        collect_alphabet(weq.lhs, alphabet);
        collect_alphabet(weq.rhs, alphabet);
        if (alphabet.empty()) continue;

        // Canonical sorted alphabet + unique alphabet_id (prevents cross-alphabet Skolem collisions!)
        std::sort(alphabet.begin(), alphabet.end());
        alphabet.erase(std::unique(alphabet.begin(), alphabet.end()), alphabet.end());
        uint32_t alph_id = get_or_assign_alphabet_id(alphabet);

        // k=1 letter-frequency LIA conservation (pure linear constraints, zero Boolean splits)
        EqKey key1 = make_canonical_key(weq.lhs, weq.rhs, 1);
        if (k1_encoded_count_ < kMaxK1PerCheck && encoded_eqs_.find(key1) == encoded_eqs_.end()) {
            encoded_eqs_.insert(key1);
            encoded_eqs_order_.push_back(key1);
            ++k1_encoded_count_;
            bool emitted = encode_k1(weq, alphabet, alph_id);
            if (state_.has_conflict()) return state_.take_conflict();
            if (emitted) return nullptr;
        }

        // Optional k=2 bigram refinement: deferred until genuine looping (avoiding overhead
        // on easily satisfiable equations) and strictly capped per check-sat.
        if (weq.is_looping &&
            (weq.split_count >= 4 || state_.splits_used() >= 6) &&
            k2_encoded_count_ < kMaxK2PerCheck &&
            alphabet.size() <= kMaxBigramAlphabet) {
            EqKey key2 = make_canonical_key(weq.lhs, weq.rhs, 2);
            if (encoded_eqs_.find(key2) == encoded_eqs_.end()) {
                encoded_eqs_.insert(key2);
                encoded_eqs_order_.push_back(key2);
                ++k2_encoded_count_;
                bool emitted = encode_k2(weq, alphabet, alph_id);
                if (state_.has_conflict()) return state_.take_conflict();
                if (emitted) return nullptr;
            }
        }
    }
    return nullptr;
}

} // namespace helix::strings
