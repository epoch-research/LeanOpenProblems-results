// Exact smooth-number check for the k=4*ell exceptional cases in
// Erdos672OddRoot.md.  Only positive n<=k and 2<=d<=D are checked.
// For each ell the program proves that none of these primitive progressions
// has all terms supported on primes <=k.  No perfect-power witness is claimed.
//
// c++ -O3 -std=c++17 -fopenmp Submission/Erdos672OddRootSmooth4.cpp -o /tmp/e672root4
// OMP_NUM_THREADS=24 /tmp/e672root4
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <unordered_set>
#include <vector>

using U = std::uint64_t;

static std::vector<int> primes_through(int k) {
  std::vector<int> p;
  for (int x = 2; x <= k; ++x) {
    bool prime = true;
    for (int q = 2; q*q <= x; ++q) if (x % q == 0) { prime = false; break; }
    if (prime) p.push_back(x);
  }
  return p;
}

// Unique factorization gives each k-smooth number exactly once.
static void generate(std::vector<U>& out, const std::vector<int>& p,
                     int t, U x, U upper) {
  if (t == int(p.size())) { out.push_back(x); return; }
  U y = x;
  for (;;) {
    generate(out, p, t + 1, y, upper);
    if (y > upper / U(p[t])) break;
    y *= U(p[t]);
  }
}

// Independently test the remaining terms by exact division.
static bool smooth(U x, const std::vector<int>& p) {
  for (int a : p) {
    if (x == 1) return true;
    if (U(a)*U(a) > x) return x <= U(p.back());
    while (x % U(a) == 0) x /= U(a);
  }
  return x == 1;
}

int main() {
  for (int ell : {11,13,17,19,23,29,31}) {
    const int k = 4*ell;
    const U b = U(2)*ell*(2*ell-1);
    const U C = (2*b*b*b + 2)/3;       // ceil(2*b^3/3)
    const U D = (C - 1)/(k - 1);
    const auto primes = primes_through(k);
    std::vector<U> all;
    generate(all, primes, 0, 1, U(k) + 3*D);
    std::sort(all.begin(), all.end());
    assert(std::adjacent_find(all.begin(),all.end()) == all.end());
    std::unordered_set<U> in;
    in.reserve(all.size()*2);
    in.insert(all.begin(), all.end());
    const std::vector<U> first(all.begin(),
        std::upper_bound(all.begin(),all.end(),U(k)+D));
    long long tested=0, stage2=0, stage3=0, stage4=0, hits=0;
    #pragma omp parallel for schedule(dynamic) reduction(+:tested,stage2,stage3,stage4,hits)
    for (int n=1; n<=k; ++n) {
      const auto begin=std::lower_bound(first.begin(),first.end(),U(n)+2);
      const auto end=std::upper_bound(first.begin(),first.end(),U(n)+D);
      for (auto it=begin; it!=end; ++it) {
        const U d=*it-U(n);
        if (std::gcd(U(n),d) != 1) continue;
        ++tested;
        if (!in.count(U(n)+2*d)) continue;
        ++stage2;
        if (!in.count(U(n)+3*d)) continue;
        ++stage3;
        int i=4;
        for (; i<k && smooth(U(n)+U(i)*d,primes); ++i)
          if (i==4) ++stage4;
        if (i==k) {
          #pragma omp critical
          std::printf("UNEXPECTED smooth progression ell=%d n=%d d=%llu\n",
                      ell,n,(unsigned long long)d);
          ++hits;
        }
      }
    }
    std::printf("ell=%d k=%d C=%llu D=%llu first=%zu universe=%zu "
                "tested=%lld stage2=%lld stage3=%lld stage4=%lld hits=%lld\n",
        ell,k,(unsigned long long)C,(unsigned long long)D,first.size(),
        all.size(),tested,stage2,stage3,stage4,hits);
    if (hits != 0) return 1;
  }
}
