// Independent direct-triangle check for GapTraceRichEnergy478.md.
// Build: g++ -O3 -std=c++17 Submission/check_gap_trace_independent_478.cpp -o /tmp/check-gap478
// Run:   /tmp/check-gap478
#include <iostream>
#include <vector>
using namespace std;

int main() {
    int checked = 0;
    for (int p = 3; p <= 2003; p += 2) {
        bool prime = true;
        for (int d = 2; d * d <= p; ++d) {
            if (p % d == 0) { prime = false; break; }
        }
        if (!prime) continue;

        const int q = p - 1;
        vector<long long> f(p, 1), inv(p, 1), counts(p);
        for (int i = 2; i < p; ++i)
            inv[i] = (p - (p / i) * inv[p % i] % p) % p;
        for (int i = 1; i < p; ++i) {
            f[i] = f[i - 1] * i % p;
            ++counts[f[i]];
        }
        long long c2 = 0;
        for (long long r : counts) c2 += r * (r - 1) / 2;
        long long A = 0, B = 0, t1 = 0, t2 = 0, t3 = 0, tm = 0, roots = 0;
        for (int n = 0; n < p; ++n) {
            A = (A + f[n]) % p;
            B = (B + (n % 2 ? -f[n] : f[n]) + p) % p;
        }
        // Compute P_d(x) directly in the nonwrapping triangle.
        for (int x = 0; x < q; ++x) {
            long long z = 1;
            for (int d = 1; d <= q - x; ++d) {
                z = z * (x + d) % p;
                t1 = (t1 + z) % p;
                t2 = (t2 + z * z) % p;
                t3 = (t3 + z * z % p * z) % p;
                tm = (tm + inv[z]) % p;
                roots += z == 1;
            }
        }
        // Evaluate the T2 formula by its hypergeometric term recurrence.
        long long h2 = 1, a = 1;
        for (int k = 0; k < q / 2; ++k) {
            a = a * 2 * (2 * k + 1) % p;
            for (int j = 0; j < 3; ++j) a = a * inv[k + 1] % p;
            h2 = (h2 + a) % p;
        }
        // Evaluate the T3 formula by its hypergeometric term recurrence.
        long long h3 = 1, b = 1;
        for (int n = 0; n < q / 3; ++n) {
            long long denominator = 8;
            for (int j = 0; j < 5; ++j) denominator = denominator * (n + 1) % p;
            for (int j = 0; j < 3; ++j) denominator = denominator * (2 * n + 1) % p;
            b = (p - b * 3 % p * (3 * n + 1) % p * (3 * n + 2) % p
                       * inv[denominator] % p) % p;
            h3 = (h3 + b) % p;
        }
        h3 = (p - h3) % p;
        long long inverse_trace = 0, fac = 1;
        for (int n = 1; n <= p - 2; ++n) {
            fac = fac * n % p;
            if (n % 2) inverse_trace = (inverse_trace + 2 * inv[n] * inv[fac]) % p;
        }
        if (!(roots == c2 + counts[1] && t1 == p - 1 && t2 == h2 &&
              t3 == h3 && tm == inverse_trace && A * B % p == (1 - tm + p) % p)) {
            cerr << "FAIL p=" << p << " roots=" << roots << " C2=" << c2
                 << " r1=" << counts[1] << " traces=" << t1 << ',' << t2
                 << ',' << t3 << ',' << tm << " formula=" << h2 << ','
                 << h3 << ',' << inverse_trace << '\n';
            return 1;
        }
        ++checked;
    }
    cout << "Independent direct triangle, roots, T1/T2/T3/inverse, recurrences "
         << "and Kurepa identity verified for " << checked << " odd primes through 2003.\n";
}
