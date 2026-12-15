// Independent support/sign scan at the prime 2^31-1.
// Requires ~2 GiB RAM.  The array stores atomic 0/1 occupancy, not multiplicities.
// Compile: g++ -O3 -march=native -fopenmp Submission/scan_mersenne_signs_478.cpp -o /tmp/scan_mersenne_signs_478
// Run: OMP_NUM_THREADS=32 /tmp/scan_mersenne_signs_478
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <omp.h>

constexpr uint64_t p = (uint64_t(1) << 31) - 1;
constexpr uint64_t q = p - 1;

static inline uint32_t product_mod_p(uint32_t a, uint32_t b) {
    uint64_t x = uint64_t(a) * b;
    x = (x & p) + (x >> 31);
    if (x >= p) x -= p;
    return uint32_t(x);
}

int main() {
    // Lucas--Lehmer, with prime exponent 31.
    uint64_t ll = 4;
    for (int i = 0; i < 29; ++i) ll = (ll * ll + p - 2) % p;
    assert(ll == 0);

    constexpr int blocks = 768;
    std::vector<uint32_t> prod(blocks), start(blocks);
    const double begun = omp_get_wtime();
    #pragma omp parallel for schedule(dynamic)
    for (int b = 0; b < blocks; ++b) {
        const uint64_t lo = q * b / blocks, hi = q * (b + 1) / blocks;
        uint32_t x = 1;
        for (uint64_t n = lo + 1; n <= hi; ++n) x = product_mod_p(x, uint32_t(n));
        prod[b] = x;
    }
    uint32_t x = 1;
    for (int b = 0; b < blocks; ++b) {
        start[b] = x;
        x = product_mod_p(x, prod[b]);
    }
    assert(x == q);  // Wilson's identity as a checksum.

    auto* occ = static_cast<unsigned char*>(calloc(p, 1));
    if (!occ) return 2;
    #pragma omp parallel for schedule(dynamic)
    for (int b = 0; b < blocks; ++b) {
        const uint64_t lo = q * b / blocks, hi = q * (b + 1) / blocks;
        uint32_t f = start[b];
        for (uint64_t n = lo + 1; n <= hi; ++n) {
            f = product_mod_p(f, uint32_t(n));
            __atomic_fetch_or(occ + f, static_cast<unsigned char>(1), __ATOMIC_RELAXED);
        }
    }

    unsigned long long support = 0, both_missing = 0, both_occupied = 0;
    #pragma omp parallel for reduction(+:support,both_missing,both_occupied) schedule(static)
    for (uint64_t a = 1; a < p; ++a) {
        const bool u = occ[a] != 0, v = occ[p - a] != 0;
        support += u;
        both_missing += (!u && !v);
        both_occupied += (u && v);
    }
    assert(both_missing % 4 == 0 && both_occupied % 2 == 0);
    const uint64_t d = both_missing / 4, b = both_occupied / 2;
    const uint64_t g = q / 2 - b;
    assert(support == q - 2 * d - g);
    printf("p=%llu support=%llu support/p=%.12Lf d=%llu g=%llu "
           "missing=%llu missing/p=%.12Lf elapsed=%.2fs threads=%d\n",
           (unsigned long long)p, support, (long double)support / p,
           (unsigned long long)d, (unsigned long long)g,
           (unsigned long long)(2 * d + g), (long double)(2 * d + g) / p,
           omp_get_wtime() - begun, omp_get_max_threads());
    free(occ);
}
