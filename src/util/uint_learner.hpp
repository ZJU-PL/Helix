#pragma once

#include <algorithm>
#include <cstdint>
#include <vector>

namespace helix {

// Lightweight epsilon-greedy reinforcement learner over unsigned indices.
class UintLearner {
public:
    static constexpr uint32_t kEpsilonMax = 1000;
    static constexpr uint32_t kDefaultEpsilon = 150;
    static constexpr uint32_t kMinEpsilon = 20;
    static constexpr double kDefaultAlpha = 0.1;
    static constexpr double kDefaultInitQ = 100.0;

    explicit UintLearner(uint32_t seed = 0xabcdef98u) noexcept : rng_state_(seed) {}

    void set_seed(uint32_t seed) noexcept { rng_state_ = seed ? seed : 1u; }
    void set_epsilon(uint32_t eps) noexcept { epsilon_ = std::min(eps, kEpsilonMax); }
    uint32_t epsilon() const noexcept { return epsilon_; }
    void set_alpha(double alpha) noexcept { alpha_ = std::clamp(alpha, 0.0, 1.0); }
    void set_init_q(double q) noexcept { init_q_ = q; }

    void ensure_size(size_t n) {
        if (q_vals_.size() < n) q_vals_.resize(n, init_q_);
    }

    void resize(size_t n) {
        q_vals_.resize(n, init_q_);
        latest_.erase(std::remove_if(latest_.begin(), latest_.end(),
                                     [n](uint32_t i) { return i >= n; }),
                      latest_.end());
    }

    void clear() {
        q_vals_.clear();
        latest_.clear();
        latest_reward_ = 0.0;
        epsilon_ = kDefaultEpsilon;
    }

    void reset_round() {
        latest_.clear();
        latest_reward_ = 0.0;
    }

    void record_used(uint32_t idx) {
        ensure_size(static_cast<size_t>(idx) + 1);
        latest_.push_back(idx);
    }

    void add_reward(double r) noexcept { latest_reward_ += r; }

    void update_index_reward(uint32_t idx, double r) {
        ensure_size(static_cast<size_t>(idx) + 1);
        q_vals_[idx] = (1.0 - alpha_) * q_vals_[idx] + alpha_ * r;
    }

    void commit_round() {
        if (!latest_.empty() && latest_reward_ != 0.0) {
            for (uint32_t idx : latest_) {
                if (idx < q_vals_.size()) {
                    q_vals_[idx] = (1.0 - alpha_) * q_vals_[idx] + alpha_ * latest_reward_;
                }
            }
        }
        latest_.clear();
        latest_reward_ = 0.0;
    }

    void decay_epsilon() noexcept {
        if (epsilon_ > kMinEpsilon) {
            uint32_t next = (epsilon_ * 95u) / 100u;
            epsilon_ = std::max(kMinEpsilon, next);
        }
    }

    double q_value(uint32_t idx) const noexcept {
        return idx < q_vals_.size() ? q_vals_[idx] : init_q_;
    }

    // Reorders `indices` via epsilon-greedy policy:
    // - with probability epsilon/1000: deterministic Fisher-Yates shuffle (explore)
    // - otherwise: sort descending by Q value with deterministic index tie-break (exploit).
    void order_candidates(std::vector<uint32_t>& indices) {
        if (indices.size() <= 1) return;
        for (uint32_t idx : indices) ensure_size(static_cast<size_t>(idx) + 1);
        uint32_t r = next_rand() % kEpsilonMax;
        if (r < epsilon_) {
            for (size_t i = indices.size() - 1; i > 0; --i) {
                size_t j = next_rand() % (i + 1);
                std::swap(indices[i], indices[j]);
            }
            return;
        }
        std::sort(indices.begin(), indices.end(), [this](uint32_t a, uint32_t b) {
            double qa = q_vals_[a];
            double qb = q_vals_[b];
            if (qa != qb) return qa > qb;
            return a < b;
        });
    }

private:
    uint32_t next_rand() noexcept {
        rng_state_ = rng_state_ * 1664525u + 1013904223u;
        return rng_state_ >> 8;
    }

    uint32_t rng_state_;
    uint32_t epsilon_ = kDefaultEpsilon;
    double alpha_ = kDefaultAlpha;
    double init_q_ = kDefaultInitQ;
    double latest_reward_ = 0.0;
    std::vector<double> q_vals_;
    std::vector<uint32_t> latest_;
};

} // namespace helix
