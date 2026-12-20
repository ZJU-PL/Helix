#pragma once

#include <cstddef>
#include <cstdint>
#include <functional>
#include <memory>
#include <unordered_map>
#include <utility>
#include <vector>

namespace smtinterpol {

// Hash-consed Directed Acyclic Word Graph (DAWG) modeled on SMTInterpol's Dawg.java
// (used for conflict-driven quantifier instantiation filtering over equivalence-class tuples).
//
// Each non-final node maps discrete Letters to child Dawg nodes plus a default `else_trans`
// wildcard branch; identical transitions equal to `else_trans` are collapsed away so storage
// stays compact even across large E-graph domains.
template <typename Letter, typename Value, typename LetterHash = std::hash<Letter>>
class Dawg {
public:
    struct Node {
        bool is_final = true;
        Value final_val{};
        const Node* else_trans = nullptr;
        std::vector<std::pair<Letter, const Node*>> transitions;

        const Node* step(const Letter& key) const {
            if (is_final) return this;
            for (const auto& [k, child] : transitions) {
                if (k == key) return child;
            }
            return else_trans;
        }
    };

    Dawg() = default;

    const Node* create_const(size_t depth, Value val) {
        const Node* cur = make_final(val);
        for (size_t i = 0; i < depth; ++i) {
            cur = create_node({}, cur);
        }
        return cur;
    }

    const Node* create_node(std::vector<std::pair<Letter, const Node*>> trans,
                            const Node* else_trans) {
        // Drop entries that collapse into the wildcard branch
        std::vector<std::pair<Letter, const Node*>> clean;
        clean.reserve(trans.size());
        for (auto& [k, child] : trans) {
            if (child && child != else_trans) {
                clean.emplace_back(k, child);
            }
        }
        auto node = std::make_unique<Node>();
        node->is_final = false;
        node->else_trans = else_trans;
        node->transitions = std::move(clean);
        const Node* raw = node.get();
        owned_.push_back(std::move(node));
        return raw;
    }

    // Point-update: return a new DAWG identical to `root` except mapping `key` -> `val`.
    const Node* insert(const Node* root, const std::vector<Letter>& key, Value val) {
        if (!root) root = create_const(key.size(), Value{});
        return insert_rec(root, key, 0, val);
    }

    // Lookup the value assigned to `key` (returns `Value{}` if `root` is null).
    Value get_value(const Node* root, const std::vector<Letter>& key) const {
        const Node* cur = root;
        if (!cur) return Value{};
        for (const Letter& k : key) {
            if (!cur || cur->is_final) break;
            cur = cur->step(k);
        }
        return (cur && cur->is_final) ? cur->final_val : Value{};
    }

    // Combine two DAWGs pointwise using `combinator(v1, v2)` with memoization.
    template <typename Combinator>
    const Node* combine(const Node* a, const Node* b, Combinator&& comb) {
        std::unordered_map<uint64_t, const Node*> cache;
        return combine_rec(a, b, comb, cache);
    }

    // Clear all owned nodes (used on Solver pop/reset).
    void clear() {
        owned_.clear();
        finals_.clear();
    }

    size_t node_count() const noexcept { return owned_.size(); }

private:
    const Node* make_final(Value val) {
        auto it = finals_.find(val);
        if (it != finals_.end()) return it->second;
        auto node = std::make_unique<Node>();
        node->is_final = true;
        node->final_val = val;
        const Node* raw = node.get();
        owned_.push_back(std::move(node));
        finals_[val] = raw;
        return raw;
    }

    const Node* insert_rec(const Node* node, const std::vector<Letter>& key, size_t pos, Value val) {
        if (pos == key.size()) {
            return make_final(val);
        }
        const Letter& k = key[pos];
        if (node->is_final) {
            const Node* else_sub = create_const(key.size() - pos - 1, node->final_val);
            const Node* hit_sub = insert_rec(else_sub, key, pos + 1, val);
            if (hit_sub == else_sub) return create_node({}, else_sub);
            return create_node({{k, hit_sub}}, else_sub);
        }
        std::vector<std::pair<Letter, const Node*>> next_trans;
        next_trans.reserve(node->transitions.size() + 1);
        bool found = false;
        for (const auto& [tk, tc] : node->transitions) {
            if (tk == k) {
                next_trans.emplace_back(tk, insert_rec(tc, key, pos + 1, val));
                found = true;
            } else {
                next_trans.emplace_back(tk, tc);
            }
        }
        if (!found) {
            next_trans.emplace_back(k, insert_rec(node->else_trans, key, pos + 1, val));
        }
        return create_node(std::move(next_trans), node->else_trans);
    }

    template <typename Combinator>
    const Node* combine_rec(const Node* a, const Node* b, Combinator&& comb,
                            std::unordered_map<uint64_t, const Node*>& cache) {
        uint64_t key = (static_cast<uint64_t>(reinterpret_cast<uintptr_t>(a)) * 0x9e3779b97f4a7c15ULL) ^
                       static_cast<uint64_t>(reinterpret_cast<uintptr_t>(b));
        if (auto it = cache.find(key); it != cache.end()) return it->second;
        const Node* res = nullptr;
        if (a->is_final && b->is_final) {
            res = make_final(comb(a->final_val, b->final_val));
        } else if (a->is_final) {
            const Node* else_r = combine_rec(a, b->else_trans, comb, cache);
            std::vector<std::pair<Letter, const Node*>> nt;
            for (const auto& [tk, tc] : b->transitions) {
                nt.emplace_back(tk, combine_rec(a, tc, comb, cache));
            }
            res = create_node(std::move(nt), else_r);
        } else if (b->is_final) {
            const Node* else_r = combine_rec(a->else_trans, b, comb, cache);
            std::vector<std::pair<Letter, const Node*>> nt;
            for (const auto& [tk, tc] : a->transitions) {
                nt.emplace_back(tk, combine_rec(tc, b, comb, cache));
            }
            res = create_node(std::move(nt), else_r);
        } else {
            const Node* else_r = combine_rec(a->else_trans, b->else_trans, comb, cache);
            std::unordered_map<Letter, const Node*, LetterHash> bmap;
            for (const auto& [tk, tc] : b->transitions) bmap[tk] = tc;
            std::vector<std::pair<Letter, const Node*>> nt;
            for (const auto& [tk, tc] : a->transitions) {
                auto bit = bmap.find(tk);
                const Node* bc = (bit != bmap.end()) ? bit->second : b->else_trans;
                if (bit != bmap.end()) bmap.erase(bit);
                nt.emplace_back(tk, combine_rec(tc, bc, comb, cache));
            }
            for (const auto& [tk, tc] : bmap) {
                nt.emplace_back(tk, combine_rec(a->else_trans, tc, comb, cache));
            }
            res = create_node(std::move(nt), else_r);
        }
        cache[key] = res;
        return res;
    }

    std::vector<std::unique_ptr<Node>> owned_;
    std::unordered_map<Value, const Node*> finals_;
};

} // namespace smtinterpol
