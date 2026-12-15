// Exact finite residue-cover certificate for Erdos672OddGlobal.md.
// C++17; no floating point and no external libraries.
//   c++ -O3 -std=c++17 Submission/Erdos672OddSieve.cpp -o /tmp/e672odd
//   /tmp/e672odd
// A zero exit certifies the close-pair cover lemma for 4 <= k <= 43,
// the stronger central-window lemma at k=35, and the displayed k=44 model.
// For 44 <= k <= 54 it also checks the joint close-pair/three-AP sieve;
// its number-theoretic use explicitly invokes the three-powers theorem.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using U64 = std::uint64_t;

static bool is_prime(int p) {
  if (p < 2) return false;
  for (int q = 2; q * q <= p; ++q) if (p % q == 0) return false;
  return true;
}

// For 5 <= p < k, a nonzero p-row of l-power-free coefficients is
// contained in exactly one residue class with at least TWO indices.  The
// latter condition is essential for p > k/2: a singleton row must be zero
// when the complete product is an l-th power.  If the actual row is empty,
// any class in this list is a harmless superset.
struct CoverCheck {
  int k;
  U64 window;
  bool test_three_power_AP;
  std::vector<int> primes;
  std::vector<std::vector<U64>> rows;
  std::vector<U64> remaining;
  std::vector<unsigned long long> nodes, pruned;
  std::vector<int> choice, witness;

  CoverCheck(int kk, U64 ww, bool three = false)
      : k(kk), window(ww), test_three_power_AP(three) {
    assert(4 <= k && k < 63);
    assert((window >> k) == 0);
    for (int p = 5; p < k; ++p) {
      if (!is_prime(p)) continue;
      primes.push_back(p);
      std::vector<U64> row;
      for (int r = 0; r < std::min(p, k - p); ++r) {
        U64 mask = 0;
        for (int i = r; i < k; i += p) mask |= U64(1) << i;
        assert(__builtin_popcountll(mask) >= 2);
        row.push_back(mask);
      }
      assert(!row.empty());
      rows.push_back(row);
    }
    remaining.assign(rows.size() + 1, 0);
    nodes.assign(rows.size() + 1, 0);
    pruned.assign(rows.size() + 1, 0);
    for (int t = int(rows.size()) - 1; t >= 0; --t) {
      remaining[t] = remaining[t + 1];
      for (U64 m : rows[t]) remaining[t] |= m;
    }
  }

  static bool has_close_pair(U64 z) {
    return (z & (z >> 1)) != 0 || (z & (z >> 2)) != 0;
  }

  bool has_three_AP(U64 z) const {
    for (int h = 1; 2*h < k; ++h)
      if ((z & (z >> h) & (z >> (2*h))) != 0) return true;
    return false;
  }

  // Returns true iff an actual countermodel is found.  Pruning is sound:
  // a pattern uncovered even after taking the UNION of every still-available
  // choice is uncovered in every completion.  The three-AP test is enabled
  // only for the separately identified application of Darmon--Merel.
  bool search(std::size_t t, U64 covered) {
    ++nodes[t];
    U64 forced_free = window & ~(covered | remaining[t]);
    if (has_close_pair(forced_free) ||
        (test_three_power_AP && has_three_AP(forced_free))) {
      ++pruned[t];
      return false;
    }
    if (t == rows.size()) {
      witness = choice;
      return true;
    }
    for (int r = 0; r < int(rows[t].size()); ++r) {
      choice.push_back(r);
      if (search(t + 1, covered | rows[t][r])) return true;
      choice.pop_back();
    }
    return false;
  }

  unsigned long long total_nodes() const {
    unsigned long long sum = 0;
    for (auto x : nodes) sum += x;
    return sum;
  }
};

int main() {
  for (int k = 4; k <= 43; ++k) {
    U64 all = (U64(1) << k) - 1;
    CoverCheck c(k, all);
    if (c.search(0, 0)) {
      std::cerr << "UNEXPECTED countermodel at k=" << k << '\n';
      return 1;
    }
    if (k >= 35)
      std::cout << "k=" << k << ": no residue cover; nodes="
                << c.total_nodes() << '\n';
  }

  // These certificates additionally use the three-powers theorem when
  // interpreted arithmetically.  No such theorem is introduced as an axiom.
  for (int k = 44; k <= 54; ++k) {
    U64 all = (U64(1) << k) - 1;
    CoverCheck c(k, all, true);
    if (c.search(0, 0)) {
      std::cerr << "UNEXPECTED close-pair/three-AP countermodel at k=" << k << '\n';
      return 1;
    }
    std::cout << "k=" << k << ": no close-pair/three-AP cover; nodes="
              << c.total_nodes() << '\n';
  }

  // Positions 6,...,28 of the 35-term AP, not merely an arbitrary pair.
  const U64 central = ((U64(1) << 29) - 1) ^ ((U64(1) << 6) - 1);
  CoverCheck c35(35, central);
  if (c35.search(0, 0)) {
    std::cerr << "UNEXPECTED central-window countermodel\n";
    return 1;
  }
  std::cout << "k=35, indices 6..28: no residue cover; nodes="
            << c35.total_nodes() << '\n';

  // The central bound h <= 2 cannot be improved to h = 1 using this
  // residue-cover information alone.
  const std::vector<int> p35 = {5,7,11,13,17,19,23,29,31};
  const std::vector<int> r35 = {1,3,8,2,13,15,0,5,2};
  assert(p35 == c35.primes);
  U64 bad35 = 0;
  for (std::size_t t = 0; t < p35.size(); ++t) {
    assert(r35[t] < int(c35.rows[t].size()));
    bad35 |= c35.rows[t][r35[t]];
  }
  U64 free35 = ((U64(1) << 35) - 1) & ~bad35;
  assert(!(free35 & (free35 >> 1)));
  assert(CoverCheck::has_close_pair(central & free35));
  std::cout << "k=35 residue model: no uncovered adjacent indices\n";

  // This is a COVER model only, not an AP perfect-power witness.  It shows
  // why the certificate cannot simply be extrapolated from k=43 to k=44.
  CoverCheck c44(44, (U64(1) << 44) - 1);
  const std::vector<int> r44 = {0,0,1,11,0,8,18,4,0,1,2,0};
  assert(r44.size() == c44.rows.size());
  U64 bad44 = 0;
  for (std::size_t t = 0; t < r44.size(); ++t) {
    assert(r44[t] < int(c44.rows[t].size()));
    bad44 |= c44.rows[t][r44[t]];
  }
  U64 free44 = c44.window & ~bad44;
  assert(!CoverCheck::has_close_pair(free44));
  assert(c44.has_three_AP(free44));  // in fact indices 3,6,9
  std::cout << "k=44 residue model (NOT a counterexample), free indices:";
  for (int i = 0; i < 44; ++i) if ((free44 >> i) & 1) std::cout << ' ' << i;
  std::cout << '\n';
}
