// Shared helpers for the XL industrial-scale Lattix benchmark suite:
// deterministic workload generators bit-identical to rust_reference/src/main.rs,
// relation filling/size helpers independent of storage provider, timing and RSS.
#pragma once

#include <sys/resource.h>

#include <algorithm>
#include <array>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <string>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

namespace lattix_bench {

using Unary = std::tuple<uint32_t>;
using Edge = std::tuple<uint32_t, uint32_t>;
using WEdge = std::tuple<uint32_t, uint32_t, uint32_t>;
using Triple = std::tuple<uint32_t, uint32_t, uint32_t>;
using Quad = std::tuple<uint32_t, uint32_t, uint32_t, uint32_t>;
using Quint = std::tuple<uint32_t, uint32_t, uint32_t, uint32_t, uint32_t>;

struct Lcg {
    uint64_t state;
    uint32_t next() {
        state = state * 6364136223846793005ULL + 1442695040888963407ULL;
        return static_cast<uint32_t>(state >> 33);
    }
};

// ============================================================================
// Axis 1: Doop-Style 1-CFA Context-Sensitive, Field-Sensitive Points-To + CG
// ============================================================================

struct Doop1CfaInput {
    std::vector<Unary> entry_method;
    std::vector<Quad> alloc_in;        // (m, var, heap, type)
    std::vector<Triple> move_in;       // (m, dst, src)
    std::vector<Quad> load_in;         // (m, dst, base, fld)
    std::vector<Quad> store_in;        // (m, base, fld, src)
    std::vector<Quad> cast_in;         // (m, dst, src, target_type)
    std::vector<Edge> subtype;         // (sub, sup)
    std::vector<Quad> vcall_in;        // (m, cs, recv, sig)
    std::vector<Triple> actual_arg;    // (cs, idx, var)
    std::vector<Edge> call_ret;        // (cs, ret_var)
    std::vector<Triple> dispatch_table;// (type, sig, target_m)
    std::vector<Edge> this_var;        // (m, this_v)
    std::vector<Triple> formal_arg;    // (m, idx, formal_v)
    std::vector<Edge> method_ret;      // (m, ret_v)
};

// Realistic modular OOP program for 1-CFA context-sensitive, field-sensitive
// Doop-style analysis with type-filtered casts & on-the-fly virtual call graph.
// Organized into 64 modular subsystems (1,920 methods, 5,760 callsites) with bounded
// polymorphic dispatch so 1-CFA produces ~16.5M derived var_pts+field_pts facts
// (~2.4 GB RSS, multi-ten-second serial baseline) without global heap collapse.
inline Doop1CfaInput doop_1cfa_program(uint32_t num_subsystems = 64, uint32_t methods_per_sub = 30,
                                       uint32_t vars_per_method = 22, uint32_t num_fields = 8,
                                       uint32_t num_sigs = 8, uint64_t seed = 202701) {
    Doop1CfaInput in;
    Lcg rng{seed};
    const uint32_t num_methods = num_subsystems * methods_per_sub;

    // 1. Class hierarchy: 0 = Object, 1..num_subsystems = subsystem base interfaces,
    //    (num_subsystems+1).. = concrete classes (4 concrete classes per subsystem)
    const uint32_t kFirstConcrete = num_subsystems + 1u;
    const uint32_t num_concrete = num_subsystems * 4u;
    for (uint32_t s = 0; s < num_subsystems; ++s) {
        in.subtype.emplace_back(1u + s, 0u);
    }
    for (uint32_t s = 0; s < num_subsystems; ++s) {
        for (uint32_t k = 0; k < 4u; ++k) {
            const uint32_t ty = kFirstConcrete + s * 4u + k;
            in.subtype.emplace_back(ty, 1u + s);
        }
    }

    // 2. Entry methods: 2 entry roots per subsystem (32 entry methods total)
    for (uint32_t s = 0; s < num_subsystems; ++s) {
        in.entry_method.emplace_back(s * methods_per_sub + 0u);
        in.entry_method.emplace_back(s * methods_per_sub + 1u);
    }

    // 3. Dispatch table: each concrete type resolves signatures within its own subsystem
    //    (4 concrete subtypes -> up to 3-4 polymorphic targets per virtual callsite)
    for (uint32_t s = 0; s < num_subsystems; ++s) {
        const uint32_t mbase = s * methods_per_sub;
        for (uint32_t k = 0; k < 4u; ++k) {
            const uint32_t ty = kFirstConcrete + s * 4u + k;
            for (uint32_t sig = 0; sig < num_sigs; ++sig) {
                const uint32_t target_m = mbase + 2u + ((sig * 3u + k) % (methods_per_sub - 2u));
                in.dispatch_table.emplace_back(ty, sig, target_m);
            }
        }
    }

    uint32_t next_heap = 1;
    uint32_t next_cs = 1;

    for (uint32_t s = 0; s < num_subsystems; ++s) {
        const uint32_t mbase = s * methods_per_sub;
        const uint32_t ty_base = kFirstConcrete + s * 4u;
        for (uint32_t lm = 0; lm < methods_per_sub; ++lm) {
            const uint32_t m = mbase + lm;
            const uint32_t vbase = m * vars_per_method;
            // Convention: vbase+0 = this, vbase+1 = arg0, vbase+2 = arg1, vbase+3 = ret
            in.this_var.emplace_back(m, vbase + 0);
            in.formal_arg.emplace_back(m, 0u, vbase + 1);
            in.formal_arg.emplace_back(m, 1u, vbase + 2);
            in.method_ret.emplace_back(m, vbase + 3);

            // 2 heap allocations per method (typed within this subsystem; occasionally next subsystem)
            for (uint32_t a = 0; a < 2u; ++a) {
                const uint32_t h = next_heap++;
                const uint32_t ty = ty_base + ((lm + a * 2u + (rng.next() % 2u)) % 4u);
                in.alloc_in.emplace_back(m, vbase + 4u + a, h, ty);
            }

            // Intra-method moves
            in.move_in.emplace_back(m, vbase + 6, vbase + 0);
            in.move_in.emplace_back(m, vbase + 7, vbase + 1);
            in.move_in.emplace_back(m, vbase + 8, vbase + 2);
            in.move_in.emplace_back(m, vbase + 9, vbase + 4);
            in.move_in.emplace_back(m, vbase + 10, vbase + 5);
            in.move_in.emplace_back(m, vbase + 3, vbase + 9);
            in.move_in.emplace_back(m, vbase + 3, vbase + 13);
            for (uint32_t k = 0; k < 7u; ++k) {
                const uint32_t src = vbase + (rng.next() % 14u);
                const uint32_t dst = vbase + 6u + (rng.next() % (vars_per_method - 6u));
                if (src != dst) {
                    in.move_in.emplace_back(m, dst, src);
                }
            }

            // Type-filtered casts (targeting either subsystem interface or specific concrete class)
            for (uint32_t k = 0; k < 3u; ++k) {
                const uint32_t src = vbase + (rng.next() % 12u);
                const uint32_t dst = vbase + 12u + k;
                const uint32_t target_ty = (k == 0u) ? (1u + s) : (ty_base + (rng.next() % 4u));
                if (src != dst) {
                    in.cast_in.emplace_back(m, dst, src, target_ty);
                }
            }

            // Field-sensitive stores: base.fld = src
            for (uint32_t k = 0; k < 3u; ++k) {
                const uint32_t base = vbase + (k == 0u ? 0u : (4u + (k % 2u)));
                const uint32_t src = vbase + 6u + (rng.next() % 10u);
                const uint32_t fld = (lm + k * 3u) % num_fields;
                in.store_in.emplace_back(m, base, fld, src);
            }

            // Field-sensitive loads: dst = base.fld
            for (uint32_t k = 0; k < 4u; ++k) {
                const uint32_t dst = vbase + 13u + (k % 8u);
                const uint32_t base = vbase + (k == 0u ? 0u : (rng.next() % 10u));
                const uint32_t fld = (lm + k * 2u) % num_fields;
                in.load_in.emplace_back(m, dst, base, fld);
            }

            // Virtual callsites (bounded call DAG depth inside subsystem + sparse back calls)
            const uint32_t num_calls = (lm < 20u) ? 3u : 1u;
            for (uint32_t c = 0; c < num_calls; ++c) {
                const uint32_t cs = next_cs++;
                const uint32_t recv = vbase + (c == 0u ? 4u : (c == 1u ? 5u : 7u));
                const uint32_t sig = (lm / 3u + c + 1u) % num_sigs;
                const uint32_t arg0 = vbase + 4u + (rng.next() % 8u);
                const uint32_t arg1 = vbase + 6u + (rng.next() % 8u);
                const uint32_t retv = vbase + 15u + (c % 6u);
                in.vcall_in.emplace_back(m, cs, recv, sig);
                in.actual_arg.emplace_back(cs, 0u, arg0);
                in.actual_arg.emplace_back(cs, 1u, arg1);
                in.call_ret.emplace_back(cs, retv);
            }
        }
    }
    (void)num_methods;
    (void)num_concrete;
    return in;
}

// ============================================================================
// Axis 2: XL Field-Sensitive Andersen Points-To & XL Steensgaard
// ============================================================================

struct AndersenInput {
    std::vector<Edge> alloc;
    std::vector<Edge> assign;
    std::vector<Triple> load;
    std::vector<Triple> store;
    std::vector<Quad> vcall;
    std::vector<Quad> dispatch;
};

// XL synthetic modular OOP program (~340k input constraints, ~15-30M derived
// pts + fpts tuples, multi-GB RSS, 15-45s serial baseline).
inline AndersenInput andersen_program(uint32_t num_modules = 600, uint32_t vars_per_mod = 160,
                                      uint32_t objs_per_mod = 20, uint32_t num_fields = 16,
                                      uint32_t num_sigs = 12, uint32_t cluster_size = 6,
                                      uint64_t seed = 314159) {
    AndersenInput in;
    Lcg rng{seed};

    for (uint32_t m = 0; m < num_modules; ++m) {
        const uint32_t vbase = m * vars_per_mod;
        const uint32_t obase = m * objs_per_mod;

        for (uint32_t o = 0; o < objs_per_mod; ++o) {
            const uint32_t obj = obase + o;
            const uint32_t v = vbase + (o * 7) % vars_per_mod;
            in.alloc.emplace_back(v, obj);
        }

        // Assignment chains + local cycles (SCCs)
        for (uint32_t i = 0; i + 1 < vars_per_mod; ++i) {
            if (i % 16 != 15) {
                in.assign.emplace_back(vbase + i + 1, vbase + i);
            }
        }
        for (uint32_t c = 0; c < 10; ++c) {
            const uint32_t start = vbase + (c * 16) % (vars_per_mod - 7);
            in.assign.emplace_back(start, start + 6);
        }
        for (uint32_t k = 0; k < 85; ++k) {
            const uint32_t src = vbase + (rng.next() % vars_per_mod);
            const uint32_t dst = vbase + (rng.next() % vars_per_mod);
            if (src != dst) {
                in.assign.emplace_back(dst, src);
            }
        }

        // Cross-module assigns within component clusters
        const uint32_t cluster_start = (m / cluster_size) * cluster_size;
        const uint32_t cluster_len = std::min<uint32_t>(cluster_size, num_modules - cluster_start);
        for (uint32_t k = 0; k < 14; ++k) {
            const uint32_t target_m = cluster_start + (rng.next() % cluster_len);
            const uint32_t src = vbase + (rng.next() % vars_per_mod);
            const uint32_t dst = target_m * vars_per_mod + (rng.next() % vars_per_mod);
            if (src != dst) {
                in.assign.emplace_back(dst, src);
            }
        }

        // Field-sensitive stores: base.f = src
        for (uint32_t k = 0; k < 42; ++k) {
            const uint32_t base = vbase + (rng.next() % vars_per_mod);
            const uint32_t src = vbase + (rng.next() % vars_per_mod);
            const uint32_t f = rng.next() % num_fields;
            in.store.emplace_back(base, f, src);
        }

        // Field-sensitive loads: dst = base.f
        for (uint32_t k = 0; k < 56; ++k) {
            const uint32_t dst = vbase + (rng.next() % vars_per_mod);
            const uint32_t base = vbase + (rng.next() % vars_per_mod);
            const uint32_t f = rng.next() % num_fields;
            in.load.emplace_back(dst, base, f);
        }

        // Virtual dispatch table: each object supports 2 method signatures
        for (uint32_t o = 0; o < objs_per_mod; ++o) {
            const uint32_t obj = obase + o;
            for (uint32_t t = 0; t < 2; ++t) {
                const uint32_t sig = (o + t * 5) % num_sigs;
                const uint32_t formal = vbase + ((o * 7 + t * 11) % vars_per_mod);
                const uint32_t mret = vbase + ((o * 7 + t * 11 + 5) % vars_per_mod);
                in.dispatch.emplace_back(obj, sig, formal, mret);
            }
        }

        // Virtual call sites
        for (uint32_t k = 0; k < 32; ++k) {
            const uint32_t recv = vbase + (rng.next() % vars_per_mod);
            const uint32_t sig = rng.next() % num_sigs;
            const uint32_t actual = vbase + (rng.next() % vars_per_mod);
            const uint32_t ret = vbase + (rng.next() % vars_per_mod);
            in.vcall.emplace_back(recv, sig, actual, ret);
        }
    }
    return in;
}

struct Facts {
    std::vector<Edge> alloc;
    std::vector<Edge> assign;
    std::vector<Triple> load;
    std::vector<Triple> store;
    bool ok = false;
};

// XL synthetic Steensgaard dataset (~1.15M constraints across 576k vars, 96 fields,
// ~2B+ implicit equivalence pairs, multi-second on both Rust and C++).
inline Facts steensgaard_xl(uint32_t num_clusters = 1800, uint32_t vars_per_cluster = 320,
                            uint32_t num_fields = 96, uint64_t seed = 271828) {
    Facts f;
    f.ok = true;
    Lcg rng{seed};
    const uint32_t total_vars = num_clusters * vars_per_cluster;

    f.alloc.reserve(static_cast<std::size_t>(num_clusters) * 48);
    f.assign.reserve(static_cast<std::size_t>(num_clusters) * 330);
    f.load.reserve(static_cast<std::size_t>(num_clusters) * 160);
    f.store.reserve(static_cast<std::size_t>(num_clusters) * 120);

    for (uint32_t c = 0; c < num_clusters; ++c) {
        const uint32_t vbase = c * vars_per_cluster;
        const uint32_t obase = total_vars + c * 64;

        for (uint32_t i = 0; i < 48; ++i) {
            f.alloc.emplace_back(vbase + (i * 6) % vars_per_cluster, obase + (i % 64));
        }
        for (uint32_t i = 0; i + 1 < vars_per_cluster; ++i) {
            if (i % 8 != 7) {
                f.assign.emplace_back(vbase + i + 1, vbase + i);
            }
        }
        for (uint32_t k = 0; k < 45; ++k) {
            const uint32_t a = vbase + (rng.next() % vars_per_cluster);
            const uint32_t b = vbase + (rng.next() % vars_per_cluster);
            if (a != b) {
                f.assign.emplace_back(a, b);
            }
        }
        for (uint32_t k = 0; k < 120; ++k) {
            const uint32_t x = vbase + (rng.next() % vars_per_cluster);
            const uint32_t fld = (c * 5 + rng.next() % 16) % num_fields;
            const uint32_t y = vbase + (rng.next() % vars_per_cluster);
            f.store.emplace_back(x, fld, y);
        }
        for (uint32_t k = 0; k < 160; ++k) {
            const uint32_t p = vbase + (rng.next() % vars_per_cluster);
            const uint32_t q = vbase + (rng.next() % vars_per_cluster);
            const uint32_t fld = (c * 5 + rng.next() % 16) % num_fields;
            f.load.emplace_back(p, q, fld);
        }
        // Multi-hop cross-cluster links every 8 clusters -> rich unification cascade
        if (c % 8 != 7 && c + 1 < num_clusters) {
            const uint32_t next_base = (c + 1) * vars_per_cluster;
            for (uint32_t k = 0; k < 4; ++k) {
                const uint32_t a = vbase + (rng.next() % vars_per_cluster);
                const uint32_t b = next_base + (rng.next() % vars_per_cluster);
                f.assign.emplace_back(a, b);
            }
        }
    }
    return f;
}

inline Facts read_facts(const std::string& dir) {
    Facts f;
    std::unordered_map<std::string, uint32_t> ids;
    auto intern = [&](const std::string& s) {
        auto [it, inserted] = ids.emplace(s, static_cast<uint32_t>(ids.size()));
        return it->second;
    };
    auto read = [&](const std::string& name, std::size_t arity, auto&& emit) {
        std::ifstream in(dir + "/" + name);
        if (!in) {
            return false;
        }
        std::string line;
        std::vector<uint32_t> fields;
        while (std::getline(in, line)) {
            if (!line.empty() && line.back() == '\r') {
                line.pop_back();
            }
            if (line.empty()) {
                continue;
            }
            fields.clear();
            std::size_t start = 0;
            while (true) {
                const std::size_t tab = line.find('\t', start);
                fields.push_back(
                    intern(line.substr(start, tab == std::string::npos ? std::string::npos : tab - start)));
                if (tab == std::string::npos) {
                    break;
                }
                start = tab + 1;
            }
            if (fields.size() != arity) {
                return false;
            }
            emit(fields);
        }
        return true;
    };
    f.ok = read("alloc.facts", 2, [&](const auto& x) { f.alloc.emplace_back(x[0], x[1]); }) &&
           read("assign.facts", 2, [&](const auto& x) { f.assign.emplace_back(x[0], x[1]); }) &&
           read("load.facts", 3, [&](const auto& x) { f.load.emplace_back(x[0], x[1], x[2]); }) &&
           read("store.facts", 3, [&](const auto& x) { f.store.emplace_back(x[0], x[1], x[2]); });
    return f;
}

inline std::string default_facts_dir() {
    if (const char* env = std::getenv("LATTIX_STEENSGAARD_FACTS")) {
        return env;
    }
    return "/Users/rainoftime/Downloads/ascent/byods/ascent-byods-rels/examples/steensgaard/"
           "openjdk_javalang_steensgaard";
}

// ============================================================================
// Axis 4: Extreme Adversarial WCOJ + Massive Scale-Free Cyclic Queries
// ============================================================================

struct BowtieInput {
    std::vector<Edge> r;
    std::vector<Edge> s;
    std::vector<Edge> t;
};

// XL NPRR worst-case bowtie/star instance for tri(x,y,z) <-- r(x,y), s(y,z), t(z,x).
// With H=20 hubs and L=14,000 spokes per hub, EVERY binary join order materializes
// 3.92 BILLION intermediate pairs (~10-25s in hash nested-loop), while WCOJ Leapfrog
// Triejoin finishes in ~50 ms (200x+ algorithmic separation!).
inline BowtieInput bowtie_graph(uint32_t hubs = 20, uint32_t spokes = 14000, uint32_t cross_per_hub = 500,
                                uint64_t seed = 101) {
    BowtieInput in;
    const std::size_t per_rel = static_cast<std::size_t>(hubs) * (2ULL * spokes + cross_per_hub);
    in.r.reserve(per_rel);
    in.s.reserve(per_rel);
    in.t.reserve(per_rel);

    Lcg rng{seed};
    for (uint32_t h = 0; h < hubs; ++h) {
        const uint32_t base = hubs + h * spokes;
        for (uint32_t i = 0; i < spokes; ++i) {
            const uint32_t sp = base + i;
            in.r.emplace_back(h, sp);
            in.r.emplace_back(sp, h);
            in.s.emplace_back(h, sp);
            in.s.emplace_back(sp, h);
            in.t.emplace_back(h, sp);
            in.t.emplace_back(sp, h);
        }
        auto add_cross = [&](std::vector<Edge>& rel) {
            for (uint32_t k = 0; k < cross_per_hub; ++k) {
                const uint32_t a = base + (rng.next() % spokes);
                uint32_t b = base + (rng.next() % spokes);
                if (b == a) {
                    b = base + ((a - base + 1) % spokes);
                }
                rel.emplace_back(a, b);
            }
        };
        add_cross(in.t);
        add_cross(in.r);
        add_cross(in.s);
    }
    return in;
}

// Deterministic Barabási-Albert scale-free preferential-attachment graph.
inline std::vector<Edge> ba_graph(uint32_t n, uint32_t m0, uint32_t m, bool directed_both, uint64_t seed) {
    Lcg rng{seed};
    std::vector<uint32_t> targets;
    targets.reserve(static_cast<std::size_t>(m0) * m0 + 2ULL * n * m);
    std::vector<Edge> edges;
    edges.reserve((directed_both ? 2ULL : 1ULL) * (static_cast<std::size_t>(m0) * (m0 - 1) / 2 +
                                                   static_cast<std::size_t>(n - m0) * m));

    auto emit = [&](uint32_t u, uint32_t v) {
        targets.push_back(u);
        targets.push_back(v);
        if (directed_both) {
            edges.emplace_back(u, v);
            edges.emplace_back(v, u);
        } else {
            const uint32_t lo = u < v ? u : v;
            const uint32_t hi = u < v ? v : u;
            edges.emplace_back(lo, hi);
        }
    };

    for (uint32_t u = 0; u < m0; ++u) {
        for (uint32_t v = u + 1; v < m0; ++v) {
            emit(u, v);
        }
    }

    std::vector<uint32_t> picked;
    picked.reserve(m);
    for (uint32_t u = m0; u < n; ++u) {
        picked.clear();
        const uint32_t pool = static_cast<uint32_t>(targets.size());
        uint32_t attempts = 0;
        while (picked.size() < m && attempts < m * 16) {
            ++attempts;
            const uint32_t cand = targets[rng.next() % pool];
            if (cand == u) {
                continue;
            }
            bool dup = false;
            for (uint32_t prev : picked) {
                if (prev == cand) {
                    dup = true;
                    break;
                }
            }
            if (!dup) {
                picked.push_back(cand);
            }
        }
        for (uint32_t cand : picked) {
            emit(u, cand);
        }
    }
    return edges;
}

// ============================================================================
// Axis 5: XL Transitive Closure (22M - 354M closure pairs, multi-GB RSS)
// ============================================================================

inline std::vector<Edge> chain(uint32_t n) {
    std::vector<Edge> v;
    v.reserve(n);
    for (uint32_t x = 0; x < n; ++x) {
        v.emplace_back(x, x + 1);
    }
    return v;
}

inline std::vector<Edge> rand_graph(uint32_t n, uint32_t m, uint64_t seed) {
    Lcg r{seed};
    std::vector<Edge> v;
    v.reserve(m);
    for (uint32_t i = 0; i < m; ++i) {
        const uint32_t x = r.next() % n;
        const uint32_t y = r.next() % n;
        v.emplace_back(x, y);
    }
    return v;
}

inline std::vector<Edge> tc_input(const std::string& w) {
    if (w == "rand5k") {
        return rand_graph(5000, 15000, 42);
    }
    if (w == "chain15k") {
        return chain(15000);
    }
    if (w == "rand15k") {
        return rand_graph(15000, 45000, 42);
    }
    if (w == "rand20k") {
        return rand_graph(20000, 60000, 99);
    }
    std::fprintf(stderr, "unknown tc workload %s\n", w.c_str());
    std::exit(2);
}

// ============================================================================
// Axis 6: XL Lattice Fixpoints & Multi-Core Scaling (APSP, SSSP, ConstProp)
// ============================================================================

inline std::vector<WEdge> apsp_graph(uint32_t n = 2500, uint32_t m = 25000, uint64_t seed = 3) {
    Lcg r{seed};
    std::vector<WEdge> v;
    v.reserve(m);
    for (uint32_t i = 0; i < m; ++i) {
        const uint32_t x = r.next() % n;
        const uint32_t y = r.next() % n;
        const uint32_t w = r.next() % 100 + 1;
        v.emplace_back(x, y, w);
    }
    return v;
}

inline std::vector<WEdge> sssp_graph(uint32_t n = 200000, uint32_t m = 1200000, uint64_t seed = 17) {
    Lcg r{seed};
    std::vector<WEdge> v;
    v.reserve(m);
    for (uint32_t i = 0; i < m; ++i) {
        const uint32_t x = r.next() % n;
        const uint32_t y = r.next() % n;
        const uint32_t w = r.next() % 100 + 1;
        v.emplace_back(x, y, w);
    }
    return v;
}

inline std::vector<Unary> sssp_sources(uint32_t k = 64) {
    std::vector<Unary> s;
    s.reserve(k);
    for (uint32_t i = 0; i < k; ++i) {
        s.emplace_back(i);
    }
    return s;
}

struct ConstPropInput {
    std::vector<Edge> cfg_edge;
    std::vector<Quad> call_edge;
    std::vector<std::tuple<uint32_t, uint32_t, int64_t>> assign_const;
    std::vector<Triple> assign_copy;
    std::vector<std::tuple<uint32_t, uint32_t, uint32_t, int64_t>> assign_add_const;
    std::vector<Quad> assign_binop_add;
    std::vector<Triple> param_map;
    std::vector<Triple> ret_map;
};

// Large interprocedural CFG + Call Graph for ConstProp<int64_t> dataflow lattice:
// 50,000 functions x 32 CFG nodes (1.6M CFG nodes, globally unique per-function var IDs,
// branches/loops causing genuine Constant(v) folding + Top joins, ~14.7M lattice facts).
inline ConstPropInput constprop_program(uint32_t num_funcs = 50000, uint32_t nodes_per_func = 32,
                                        uint32_t vars_per_func = 12, uint64_t seed = 98765) {
    ConstPropInput in;
    Lcg rng{seed};

    in.cfg_edge.reserve(static_cast<std::size_t>(num_funcs) * (nodes_per_func + 5));
    in.call_edge.reserve(static_cast<std::size_t>(num_funcs) * 2);

    for (uint32_t f = 0; f < num_funcs; ++f) {
        const uint32_t pbase = f * nodes_per_func;
        const uint32_t vbase = f * vars_per_func;
        const uint32_t exit_pt = pbase + nodes_per_func - 1;

        for (uint32_t i = 0; i + 1 < nodes_per_func; ++i) {
            in.cfg_edge.emplace_back(pbase + i, pbase + i + 1);
        }
        in.cfg_edge.emplace_back(pbase + 2, pbase + 7);
        in.cfg_edge.emplace_back(pbase + 9, pbase + 15);
        in.cfg_edge.emplace_back(pbase + 19, pbase + 26);
        // Back-edge loop: promotes loop-carried var to Top while invariants stay Constant!
        in.cfg_edge.emplace_back(pbase + 23, pbase + 13);

        for (uint32_t v = 0; v < 4; ++v) {
            const int64_t imm = static_cast<int64_t>((f * 13u + v * 7u) % 100u);
            in.assign_const.emplace_back(pbase + 0, vbase + v, imm);
        }
        if ((f & 1u) == 0u) {
            in.assign_const.emplace_back(pbase + 4, vbase + 3u, static_cast<int64_t>(999));
        }

        in.assign_copy.emplace_back(pbase + 3, vbase + 4u, vbase + 0u);
        in.assign_copy.emplace_back(pbase + 5, vbase + 5u, vbase + 1u);
        in.assign_add_const.emplace_back(pbase + 8, vbase + 6u, vbase + 4u, 10);
        in.assign_add_const.emplace_back(pbase + 11, vbase + 7u, vbase + 5u, -3);
        in.assign_const.emplace_back(pbase + 10, vbase + 8u, 0);
        in.assign_add_const.emplace_back(pbase + 17, vbase + 8u, vbase + 8u, 1);

        in.assign_binop_add.emplace_back(pbase + 14, vbase + 9u, vbase + 6u, vbase + 7u);
        in.assign_binop_add.emplace_back(pbase + 20, vbase + 10u, vbase + 9u, vbase + 2u);
        in.assign_binop_add.emplace_back(pbase + 27, vbase + 11u, vbase + 10u, vbase + 3u);
        in.assign_copy.emplace_back(exit_pt, vbase + 0u, vbase + 10u);

        for (uint32_t c = 0; c < 2; ++c) {
            const uint32_t call_pt = pbase + 6u + c * 11u;
            const uint32_t ret_pt = call_pt + 1u;
            const uint32_t stride = 1u + (rng.next() % 16u);
            const uint32_t callee = (f + stride) % num_funcs;
            const uint32_t callee_entry = callee * nodes_per_func;
            const uint32_t callee_exit = callee_entry + nodes_per_func - 1;
            const uint32_t cvbase = callee * vars_per_func;
            in.call_edge.emplace_back(call_pt, callee_entry, callee_exit, ret_pt);
            in.param_map.emplace_back(call_pt, vbase + ((c * 2u) % vars_per_func), cvbase + 1u);
            in.param_map.emplace_back(call_pt, vbase + ((c * 2u + 4u) % vars_per_func), cvbase + 2u);
            in.ret_map.emplace_back(call_pt, cvbase + 10u, vbase + ((5u + c) % vars_per_func));
        }
    }
    return in;
}

// ============================================================================
// Axis 7: XL Magic Sets & XL Dilworth Covering (5-column, 1.5M tuples, 10 queries)
// ============================================================================

struct MagicDepInput {
    std::vector<Edge> dep_edge;
    std::vector<Edge> taint_tag;
};

// XL layered dependency/taint graph: N = 200,000 nodes (400 modules x 500 nodes),
// M ~ 1,000,000 forward DAG edges. Full bottom-up reachability produces ~49.9M
// pairs (~10-20s, ~2.5-3.5 GB RSS), while --magic prunes to <0.3% tuples (<50 ms)!
inline MagicDepInput xl_magic_dep_graph(uint32_t num_modules = 400, uint32_t mod_size = 500,
                                        uint32_t deg = 5, uint64_t seed = 77) {
    MagicDepInput in;
    Lcg rng{seed};
    const uint32_t total_nodes = num_modules * mod_size;
    in.dep_edge.reserve(static_cast<std::size_t>(total_nodes) * deg);
    in.taint_tag.reserve(total_nodes / 5);

    for (uint32_t m = 0; m < num_modules; ++m) {
        const uint32_t base = m * mod_size;
        for (uint32_t i = 0; i + 1 < mod_size; ++i) {
            const uint32_t u = base + i;
            in.dep_edge.emplace_back(u, u + 1);
            const uint32_t rem = mod_size - 1 - i;
            const uint32_t span = rem < 40 ? rem : 40;
            for (uint32_t d = 1; d < deg; ++d) {
                const uint32_t step = 1 + (rng.next() % span);
                in.dep_edge.emplace_back(u, u + step);
            }
            if ((u % 5u) == 0u) {
                in.taint_tag.emplace_back(u, rng.next() % 16u);
            }
        }
    }
    return in;
}

struct Covering5Input {
    std::vector<Quint> fact5;
    std::vector<Unary> q0;
    std::vector<Edge> q01;
    std::vector<Triple> q012;
    std::vector<Quad> q0123;
    std::vector<Unary> q1;
    std::vector<Edge> q12;
    std::vector<Triple> q123;
    std::vector<Unary> q2;
    std::vector<Edge> q23;
    std::vector<Triple> q234;
};

// XL 5-column relation (2.0M high-cardinality tuples) queried across 10 distinct
// column subsets (200k probes each). Default/Rust materialize 11 hash indices (~2.3 GB);
// btree_rel --covering synthesizes 3 Dilworth covering B-Trees (~650 MB)!
inline Covering5Input covering5_dataset(uint32_t num_facts = 2000000, uint32_t num_probes = 200000,
                                        uint64_t seed = 12345) {
    Covering5Input in;
    Lcg rng{seed};
    in.fact5.reserve(num_facts);

    constexpr uint32_t kDom = 250000;
    for (uint32_t i = 0; i < num_facts; ++i) {
        const uint32_t a = rng.next() % kDom;
        const uint32_t b = (a * 3u + (rng.next() % 8u)) % kDom;
        const uint32_t c = (b * 5u + (rng.next() % 8u)) % kDom;
        const uint32_t d = (c * 7u + (rng.next() % 8u)) % kDom;
        const uint32_t e = (d * 11u + (rng.next() % 8u)) % kDom;
        in.fact5.emplace_back(a, b, c, d, e);
    }

    in.q0.reserve(num_probes);
    in.q01.reserve(num_probes);
    in.q012.reserve(num_probes);
    in.q0123.reserve(num_probes);
    in.q1.reserve(num_probes);
    in.q12.reserve(num_probes);
    in.q123.reserve(num_probes);
    in.q2.reserve(num_probes);
    in.q23.reserve(num_probes);
    in.q234.reserve(num_probes);

    for (uint32_t i = 0; i < num_probes; ++i) {
        const auto& [a, b, c, d, e] = in.fact5[rng.next() % num_facts];
        const uint32_t bump = (i & 1u) ? 5000u : 0u;
        in.q0.emplace_back((a + bump) % kDom);
        in.q1.emplace_back((b + bump) % kDom);
        in.q2.emplace_back((c + bump) % kDom);
        in.q01.emplace_back(a, (b + bump) % kDom);
        in.q012.emplace_back(a, b, (c + bump) % kDom);
        in.q0123.emplace_back(a, b, c, (d + bump) % kDom);
        in.q12.emplace_back(b, (c + bump) % kDom);
        in.q123.emplace_back(b, c, (d + bump) % kDom);
        in.q23.emplace_back(c, (d + bump) % kDom);
        in.q234.emplace_back(c, d, (e + bump) % kDom);
    }
    return in;
}

// ============================================================================
// Runtime helpers
// ============================================================================

template <class Rel, class Vec>
void fill(Rel& rel, const Vec& tuples) {
    for (const auto& t : tuples) {
        if constexpr (requires { rel.insert(t); }) {
            rel.insert(t);
        } else {
            rel.push_back(t);
        }
    }
}

template <class Rel>
std::size_t rel_size(const Rel& rel) {
    if constexpr (requires { rel.size(); }) {
        return static_cast<std::size_t>(rel.size());
    } else if constexpr (requires { rel.len(); }) {
        return static_cast<std::size_t>(rel.len());
    } else {
        return static_cast<std::size_t>(rel.to_vec().size());
    }
}

inline double peak_rss_mb() {
    struct rusage ru {};
    getrusage(RUSAGE_SELF, &ru);
#if defined(__APPLE__)
    return static_cast<double>(ru.ru_maxrss) / (1024.0 * 1024.0); // bytes
#else
    return static_cast<double>(ru.ru_maxrss) / 1024.0; // kilobytes
#endif
}

template <class F>
double time_ms(F&& f) {
    const auto t0 = std::chrono::steady_clock::now();
    f();
    const auto t1 = std::chrono::steady_clock::now();
    return std::chrono::duration<double, std::milli>(t1 - t0).count();
}

inline void report(const std::string& c, double ms, std::size_t size, const std::string& extra = "") {
    if (extra.empty()) {
        std::printf("RESULT impl=cpp case=%s ms=%.3f size=%zu rss_mb=%.1f\n", c.c_str(), ms, size, peak_rss_mb());
    } else {
        std::printf("RESULT impl=cpp case=%s ms=%.3f size=%zu rss_mb=%.1f %s\n", c.c_str(), ms, size, peak_rss_mb(),
                    extra.c_str());
    }
    std::fflush(stdout);
}

inline int run_cases(int argc, char** argv, const std::vector<std::pair<std::string, std::function<void()>>>& cases) {
    const std::string want = argc > 1 ? argv[1] : "all";
    bool found = false;
    for (const auto& [name, fn] : cases) {
        if (want == "all" || want == name) {
            fn();
            found = true;
        }
    }
    if (!found) {
        std::fprintf(stderr, "unknown case '%s'; available:", want.c_str());
        for (const auto& [name, fn] : cases) {
            std::fprintf(stderr, " %s", name.c_str());
        }
        std::fprintf(stderr, "\n");
        return 2;
    }
    return 0;
}

} // namespace lattix_bench
