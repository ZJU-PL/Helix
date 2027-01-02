// Embedded benchmark harness for real compiled Soufflé 2.5 (-g generated C++).
// Loads official .facts files via obj.loadAll(fact_dir), times ONLY pure
// in-memory obj.run() (excluding disk I/O), and prints exact relation sizes
// and peak RSS for 1:1 apples-to-apples comparison with Lattix and Rust Ascent.
//
// Compile with:
//   -DSOUFFLE_GEN_CPP="\"sf_<name>.cpp\"" -DSOUFFLE_CLASS=souffle::Sf_sf_<name>

#define __EMBEDDED_SOUFFLE__
#include SOUFFLE_GEN_CPP

#include <sys/resource.h>

#include <chrono>
#include <cstddef>
#include <cstdio>
#include <cstdlib>
#include <string>

int main(int argc, char** argv) {
    if (argc < 4) {
        std::fprintf(stderr, "Usage: %s <facts_dir> <threads> <rel1,rel2,...>\n", argv[0]);
        return 2;
    }
    const std::string fact_dir = argv[1];
    const std::size_t threads = static_cast<std::size_t>(std::strtoull(argv[2], nullptr, 10));
    const std::string rels_csv = argv[3];

    SOUFFLE_CLASS obj;
#if defined(_OPENMP)
    obj.setNumThreads(threads);
#else
    (void)threads;
#endif
    obj.loadAll(fact_dir);

    const auto t0 = std::chrono::steady_clock::now();
    obj.run();
    const auto t1 = std::chrono::steady_clock::now();
    const double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();

    std::size_t total = 0;
    std::string extra;
    std::size_t pos = 0;
    while (pos <= rels_csv.size()) {
        const std::size_t comma = rels_csv.find(',', pos);
        const std::string rname = (comma == std::string::npos)
                                      ? rels_csv.substr(pos)
                                      : rels_csv.substr(pos, comma - pos);
        if (!rname.empty()) {
            auto* rel = obj.getRelation(rname);
            const std::size_t sz = rel ? rel->size() : 0;
            total += sz;
            if (!extra.empty()) {
                extra += ' ';
            }
            extra += rname + "=" + std::to_string(sz);
        }
        if (comma == std::string::npos) {
            break;
        }
        pos = comma + 1;
    }

    struct rusage ru {};
    getrusage(RUSAGE_SELF, &ru);
#if defined(__APPLE__)
    const double rss_mb = static_cast<double>(ru.ru_maxrss) / (1024.0 * 1024.0);
#else
    const double rss_mb = static_cast<double>(ru.ru_maxrss) / 1024.0;
#endif
    std::printf("RESULT impl=souffle ms=%.3f size=%zu rss_mb=%.1f %s\n", ms, total, rss_mb, extra.c_str());
    std::fflush(stdout);
    return 0;
}
