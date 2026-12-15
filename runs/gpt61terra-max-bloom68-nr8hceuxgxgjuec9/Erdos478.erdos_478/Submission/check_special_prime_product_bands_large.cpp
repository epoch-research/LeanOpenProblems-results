// Independent large-prime check of the polynomial images in (4) of
// SpecialPrimeProductOrbits478.md. No factorial arrays or asymptotic
// assertions are used. Compile with g++ -O3, then run [prime].
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

static bool is_prime(uint32_t p) {
    if (p < 2) return false;
    for (uint32_t d = 2; uint64_t(d) * d <= p; ++d)
        if (p % d == 0) return false;
    return true;
}

int main(int argc, char **argv) {
    uint32_t p = argc > 1 ? std::strtoul(argv[1], nullptr, 10) : 10000019;
    if (!is_prime(p) || p < 5 || p > 1000000000) return 2;
    std::vector<unsigned char> b1(p), b2(p);
    for (uint32_t n = 2; n < p; ++n) {
        uint32_t v = uint64_t(n) * (n - 1) % p;
        if (!(n & 1) && v) v = p - v;
        b1[v] = 1;
    }
    for (uint32_t n = 3; n < p; ++n) {
        uint32_t v = uint64_t(n) * (n - 1) % p;
        v = uint64_t(v) * (n - 2) % p;
        if ((n & 1) && v) v = p - v;
        b2[v] = 1;
    }
    uint64_t s2 = (p - 1) / 2, s3 = s2;
    for (uint32_t a = 1; a < p; a += 2) {
        s2 += b1[a];
        s3 += b1[a] || b2[a];
    }
    std::printf("p=%u s2=%llu s3=%llu s2/p=%.12f s3/p=%.12f\n", p,
                static_cast<unsigned long long>(s2),
                static_cast<unsigned long long>(s3), double(s2) / p, double(s3) / p);
}
