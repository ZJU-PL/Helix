#pragma once

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <new>
#include <string_view>
#include <type_traits>
#include <vector>

namespace smtinterpol {

// High-speed chunked bump allocator (faster than JVM TLAB for immutable Terms,
// Sorts, FunctionSymbols, Clauses, and interned strings).
class ChunkedArena {
public:
    explicit ChunkedArena(size_t initial_chunk_size = 64 * 1024)
        : chunk_size_(initial_chunk_size) {}

    ~ChunkedArena() { reset(true); }

    ChunkedArena(const ChunkedArena&) = delete;
    ChunkedArena& operator=(const ChunkedArena&) = delete;

    ChunkedArena(ChunkedArena&& other) noexcept
        : chunks_(std::move(other.chunks_)),
          cur_(other.cur_),
          end_(other.end_),
          chunk_size_(other.chunk_size_),
          total_allocated_(other.total_allocated_) {
        other.cur_ = nullptr;
        other.end_ = nullptr;
        other.total_allocated_ = 0;
    }

    void* allocate(size_t bytes, size_t alignment = alignof(std::max_align_t)) {
        uintptr_t cur_addr = reinterpret_cast<uintptr_t>(cur_);
        size_t misalign = cur_addr & (alignment - 1);
        size_t padding = misalign ? (alignment - misalign) : 0;
        size_t needed = padding + bytes;
        if (static_cast<size_t>(end_ - cur_) >= needed) {
            void* result = cur_ + padding;
            cur_ += needed;
            return result;
        }
        return allocate_slow(bytes, alignment);
    }

    template <typename T, typename... Args>
    T* create(Args&&... args) {
        static_assert(std::is_trivially_destructible_v<T>,
                      "ChunkedArena::create requires trivially destructible types");
        void* mem = allocate(sizeof(T), alignof(T));
        return ::new (mem) T(std::forward<Args>(args)...);
    }

    template <typename T>
    T* allocate_array(size_t count) {
        if (count == 0) return nullptr;
        static_assert(std::is_trivially_destructible_v<T>,
                      "ChunkedArena::allocate_array requires trivially destructible types");
        return static_cast<T*>(allocate(sizeof(T) * count, alignof(T)));
    }

    // Allocate an object T followed immediately by count trailing elements of U
    template <typename T, typename U>
    T* allocate_flex(size_t count) {
        size_t align = std::max(alignof(T), alignof(U));
        size_t offset = (sizeof(T) + alignof(U) - 1) & ~(alignof(U) - 1);
        size_t total = offset + sizeof(U) * count;
        return static_cast<T*>(allocate(total, align));
    }

    std::string_view copy_string(std::string_view sv) {
        char* buf = static_cast<char*>(allocate(sv.size() + 1, 1));
        if (!sv.empty()) {
            std::memcpy(buf, sv.data(), sv.size());
        }
        buf[sv.size()] = '\0';
        return std::string_view(buf, sv.size());
    }

    void reset(bool release_memory = false) {
        if (release_memory) {
            for (auto& c : chunks_) {
                std::free(c.ptr);
            }
            chunks_.clear();
            cur_ = nullptr;
            end_ = nullptr;
            total_allocated_ = 0;
        } else if (!chunks_.empty()) {
            // Keep first chunk only or reset all
            for (size_t i = 1; i < chunks_.size(); ++i) {
                std::free(chunks_[i].ptr);
            }
            chunks_.resize(1);
            cur_ = chunks_[0].ptr;
            end_ = chunks_[0].ptr + chunks_[0].size;
            total_allocated_ = chunks_[0].size;
        }
    }

    size_t total_allocated() const noexcept { return total_allocated_; }

private:
    struct Chunk {
        uint8_t* ptr;
        size_t size;
    };

    void* allocate_slow(size_t bytes, size_t alignment) {
        size_t alloc_size = std::max(chunk_size_, bytes + alignment);
        if (chunks_.size() >= 4 && chunk_size_ < 4 * 1024 * 1024) {
            chunk_size_ *= 2;
            alloc_size = std::max(chunk_size_, bytes + alignment);
        }
        uint8_t* raw = static_cast<uint8_t*>(std::malloc(alloc_size));
        if (!raw) throw std::bad_alloc();
        chunks_.push_back({raw, alloc_size});
        total_allocated_ += alloc_size;
        cur_ = raw;
        end_ = raw + alloc_size;
        uintptr_t cur_addr = reinterpret_cast<uintptr_t>(cur_);
        size_t misalign = cur_addr & (alignment - 1);
        size_t padding = misalign ? (alignment - misalign) : 0;
        void* result = cur_ + padding;
        cur_ += padding + bytes;
        return result;
    }

    std::vector<Chunk> chunks_;
    uint8_t* cur_ = nullptr;
    uint8_t* end_ = nullptr;
    size_t chunk_size_;
    size_t total_allocated_ = 0;
};

} // namespace smtinterpol
