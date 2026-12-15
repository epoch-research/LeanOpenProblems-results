// Exact enumeration of all twists for specified primes. Finite diagnostics only.
// g++ -O3 -std=c++17 Submission/twist_factorial_stats.cpp -o /tmp/twiststats478
// /tmp/twiststats478 101 1009 10007 40009
#include <algorithm>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <limits>
#include <vector>

bool is_prime(int p) {
  if (p < 2) return false;
  for (int d = 2; 1LL*d*d <= p; ++d) if (p % d == 0) return false;
  return true;
}

int main(int argc, char **argv) {
  if (argc < 2) {
    std::cerr << "Pass one or more primes.\n";
    return 1;
  }
  for (int z = 1; z < argc; ++z) {
    int p = std::stoi(argv[z]), q = p-1;
    if (!is_prime(p) || p == 2) {
      std::cerr << "Expected an odd prime: " << p << "\n";
      return 1;
    }
    std::vector<int> hist(p), support(p);
    std::vector<long long> collisions(p);
    long long cmin = std::numeric_limits<long long>::max(), cmax = 0;
    int amin = 0, amax = 0, smin = q+1, smax = 0;
    long double sum_c = 0, sum_s = 0, scaled_fourth = 0;
    for (int a = 1; a < p; ++a) {
      std::fill(hist.begin(), hist.end(), 0);
      int f = 1, s = 0;
      long long c = 0;
      for (int n = 1; n <= q; ++n) {
        f = static_cast<long long>(f)*a % p;
        f = static_cast<long long>(f)*n % p;
        c += hist[f]++;
        s += hist[f] == 1;
      }
      collisions[a] = c;
      support[a] = s;
      sum_c += c;
      sum_s += s;
      long double x = (c - p/2.0L)/p;
      scaled_fourth += x*x*x*x;
      if (c < cmin) cmin = c, amin = a;
      if (c > cmax) cmax = c, amax = a;
      smin = std::min(smin, s);
      smax = std::max(smax, s);
    }
    for (int a = 1; a < p; ++a) {
      if (std::abs(support[a] - support[p-a]) > 1) {
        std::cerr << "Wilson support identity failed\n";
        return 1;
      }
    }
    std::cout << std::fixed << std::setprecision(7)
              << "p=" << p
              << " meanC/p=" << static_cast<double>(sum_c/(static_cast<long double>(p)*q))
              << " meanS/p=" << static_cast<double>(sum_s/(static_cast<long double>(p)*q))
              << " E4/p^3=" << static_cast<double>(scaled_fourth*p/q)
              << " max_C_deviation/p="
              << static_cast<double>(std::max(std::abs(cmin-p/2.0L),
                                               std::abs(cmax-p/2.0L))/p)
              << " Cmin=" << cmin << "@" << amin
              << " Cmax=" << cmax << "@" << amax
              << " Smin=" << smin << " Smax=" << smax
              << " C1=" << collisions[1] << " C-1=" << collisions[p-1]
              << " S1=" << support[1] << " S-1=" << support[p-1] << '\n';
  }
}
