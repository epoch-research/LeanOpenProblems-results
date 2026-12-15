// Exact finite check of the Wilson-orbit degree-excess certificate.
// Build: g++ -std=c++17 -O3 -fopenmp Submission/check_wilson_degree_range_478.cpp -o /tmp/wilson-degree-478
// Run:   OMP_NUM_THREADS=16 /tmp/wilson-degree-478 100000
// The program does not read or modify Submission/Spec.lean.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

using u64 = std::uint64_t;

struct Result {
  int p = 0, overload = 0, deficit = 0, high_degree_sum = 0, edges_retained = 0;
  bool ok = false;
};

static Result test_prime(int p) {
  const int q = p - 1, m = q / 2;
  std::vector<int> f(m + 1), orbit(m + 1), degree(m + 1, 0);
  f[0] = 1;
  for (int n = 1; n <= m; ++n) f[n] = (u64(f[n-1]) * n) % p;

  // Wilson gives (m!)^2=(-1)^(m+1), hence this is (m!)^-1.
  int inverse_factorial = (m & 1) ? f[m] : p - f[m];
  const int midpoint_orbit = std::min(f[m], p - f[m]);
  for (int n = m; n >= 0; --n) {
    int a = f[n], b = inverse_factorial;
    int v = std::min(std::min(a, p-a), std::min(b, p-b));
    orbit[n] = v;
    degree[v] += 2;
    if (n) inverse_factorial = (u64(inverse_factorial) * n) % p;
  }
  if (inverse_factorial != 1 || orbit[0] != 1 || orbit[m] != midpoint_orbit)
    return Result{};
  // Degree counts the two adjacent half-path edges, with endpoint corrections.
  --degree[orbit[0]];
  --degree[orbit[m]];

  int overload = 0, high_degree_sum = 0, degree_sum = 0;
  for (int v = 1; v <= m; ++v) {
    int d = degree[v];
    int orbit_size = (v == 1 || v == midpoint_orbit) ? 2 : 4;
    if (orbit_size == 4 && (d & 1)) return Result{};
    if (d > orbit_size) overload += d - orbit_size;
    if (d > 4) high_degree_sum += d;
    degree_sum += d;
  }
  int retained = 0;
  for (int n = 1; n <= m; ++n)
    if (degree[orbit[n-1]] <= 4 && degree[orbit[n]] <= 4) ++retained;

  // Independent direct factorial calculation, used only as a cross-check.
  std::vector<unsigned char> seen(p, 0);
  int fac = 1, support = 0;
  for (int n = 1; n <= q; ++n) {
    fac = (u64(fac) * n) % p;
    if (!seen[fac]) { seen[fac] = 1; ++support; }
  }
  const int deficit = q - support;
  bool ok = degree_sum == q && overload <= deficit &&
            high_degree_sum <= 3 * overload && m - retained <= high_degree_sum;
  return Result{p, overload, deficit, high_degree_sum, retained, ok};
}

int main(int argc, char **argv) {
  int limit = argc > 1 ? std::stoi(argv[1]) : 100000;
  // The simple 64-bit product bounds below are safe far beyond this limit.
  if (limit < 5 || limit > 10000000) throw std::runtime_error("invalid limit");
  std::vector<bool> composite(limit + 1, false);
  for (int i = 2; u64(i) * i <= u64(limit); ++i)
    if (!composite[i]) for (int j = i*i; j <= limit; j += i) composite[j] = true;
  std::vector<int> primes;
  for (int p = 5; p <= limit; ++p) if (!composite[p]) primes.push_back(p);
  std::vector<Result> results(primes.size());
  #pragma omp parallel for schedule(dynamic, 4)
  for (std::size_t i = 0; i < primes.size(); ++i) results[i] = test_prime(primes[i]);

  Result min_over = results.front(), min_D = results.front();
  for (const Result &r : results) {
    if (!r.ok || r.p == 0) {
      std::cerr << "FAILED at p=" << r.p << "\n";
      return 1;
    }
    if (u64(r.overload) * min_over.p < u64(min_over.overload) * r.p) min_over = r;
    if (u64(r.deficit) * min_D.p < u64(min_D.deficit) * r.p) min_D = r;
  }
  std::cout << "prime count=" << results.size() << " first=" << results.front().p
            << " last=" << results.back().p << "\n";
  std::cout << "minimum degree-overload/p=" << min_over.overload << "/" << min_over.p
            << " (direct deficit=" << min_over.deficit << ", half-edges retained="
            << min_over.edges_retained << ", high-degree sum=" << min_over.high_degree_sum
            << ")\n";
  std::cout << "minimum direct deficit/p=" << min_D.deficit << "/" << min_D.p << "\n";
  std::cout << "Verified degree identity consequences and overload<=D for every prime.\n";
  std::cout << "Spec.lean not accessed.\n";
}
