// Exhaustive bitset/orbit search for reflected full modular Costas words.
//
// g++ -O3 -std=c++17 -fopenmp Submission/enumerate_modular_costas.cpp -o /tmp/costas_exact
// /tmp/costas_exact 30 16 > /tmp/costas30.out
// python Submission/summarize_compiled_costas.py 30 /tmp/costas30.out
//
// Each shard fixes the lexicographically unit-minimal pair (v_2,v_3).
// It assigns one representative from each coset modulo m/2 in the first
// half. For every first-half pair, the two bits recorded are exactly the
// same-half and cross-half reflected difference orbits. A COMPLETE footer is
// printed only after all shards finish. The Python postprocessor independently
// checks that the shard list is exactly complete, expands every unit orbit,
// and checks all signed modular differences directly. Orders m>=6 only.
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>
#include <omp.h>

using Word = std::vector<int>;
using Bits = std::uint64_t;

struct ShardResult {
  std::uint64_t nodes = 0;
  std::vector<Word> words;
};

struct Search {
  int m, t, first, second;
  std::array<int, 32> x{};
  std::array<Bits, 64> used{};
  const std::array<std::array<int, 64>, 64>& dist;
  ShardResult result;

  Search(int length, int a, int b,
         const std::array<std::array<int, 64>, 64>& distances)
      : m(length), t(length / 2), first(a), second(b), dist(distances) {
    x[0] = 0;
  }

  void try_value(int k, Bits cosets, int a) {
    int q = a % t;
    if (cosets & (Bits(1) << q)) return;
    std::array<int, 32> same{}, cross{};
    std::array<Bits, 32> same_bit{}, cross_bit{};
    int made = 0;
    bool valid = true;
    for (int i = 0; i < k; ++i) {
      int c = dist[a][x[i]];
      assert(1 <= c && c < t);
      int h1 = k - i, h2 = m - 1 - k - i;
      assert(h1 != h2);
      Bits bit1 = Bits(1) << c, bit2 = Bits(1) << (t - c);
      if ((used[h1] & bit1) || (used[h2] & bit2)) {
        valid = false;
        break;
      }
      used[h1] |= bit1;
      used[h2] |= bit2;
      same[made] = h1; cross[made] = h2;
      same_bit[made] = bit1; cross_bit[made] = bit2;
      ++made;
    }
    if (valid) {
      x[k] = a;
      visit(k + 1, cosets | (Bits(1) << q));
    }
    for (int i = 0; i < made; ++i) {
      used[same[i]] ^= same_bit[i];
      used[cross[i]] ^= cross_bit[i];
    }
  }

  void visit(int k, Bits cosets) {
    ++result.nodes;
    if (k == t) {
      Word v(m);
      for (int i = 0; i < t; ++i) {
        v[i] = x[i];
        v[m - 1 - i] = (x[i] + t) % m;
      }
      // Check each emitted word in the original signed-lag formulation.
      assert(v[0] == 0);
      Bits values = 0;
      for (int a : v) { assert(!(values & (Bits(1) << a))); values |= Bits(1) << a; }
      for (int h = 1; h < m; ++h) {
        Bits differences = 0;
        for (int i = 0; i < m - h; ++i) {
          int d = (v[i + h] - v[i] + m) % m;
          assert(!(differences & (Bits(1) << d)));
          differences |= Bits(1) << d;
        }
      }
      result.words.push_back(std::move(v));
      return;
    }
    if (k == 1) { try_value(k, cosets, first); return; }
    if (k == 2) { try_value(k, cosets, second); return; }
    for (int q = 1; q < t; ++q) {
      if (cosets & (Bits(1) << q)) continue;
      try_value(k, cosets, q);
      try_value(k, cosets, q + t);
    }
  }
};

int main(int argc, char** argv) {
  if (argc < 2 || argc > 3) {
    std::cerr << "Usage: " << argv[0] << " EVEN_M [THREADS]\n";
    return 2;
  }
  int m = std::atoi(argv[1]);
  int threads = argc == 3 ? std::atoi(argv[2]) : 16;
  if (m < 6 || m > 64 || (m & 1) || threads < 1) {
    std::cerr << "Require 6 <= EVEN_M <= 64 and THREADS >= 1\n";
    return 2;
  }
  int t = m / 2;
  std::vector<int> units;
  for (int u = 1; u < m; ++u) if (std::gcd(u, m) == 1) units.push_back(u);
  std::vector<std::pair<int, int>> shards;
  for (int a = 1; a < m; ++a) {
    if (a % t == 0) continue;
    for (int b = 1; b < m; ++b) {
      if (b % t == 0 || b % t == a % t) continue;
      bool canonical = true;
      for (int u : units) {
        std::pair<int, int> image{u * a % m, u * b % m};
        if (image < std::pair<int, int>{a, b}) { canonical = false; break; }
      }
      if (canonical) shards.emplace_back(a, b);
    }
  }
  std::array<std::array<int, 64>, 64> dist{};
  for (int a = 0; a < m; ++a) for (int b = 0; b < m; ++b) {
    int d = std::abs(a - b);
    dist[a][b] = std::min(d, m - d);
  }
  omp_set_num_threads(threads);
  std::vector<ShardResult> output(shards.size());
  std::atomic<int> completed{0};
  #pragma omp parallel for schedule(dynamic, 1)
  for (int s = 0; s < static_cast<int>(shards.size()); ++s) {
    Search solver(m, shards[s].first, shards[s].second, dist);
    solver.visit(1, Bits(1));  // v_1=0 uses the zero coset.
    output[s] = std::move(solver.result);
    int done = ++completed;
    if (done % 10 == 0 || done == static_cast<int>(shards.size())) {
      #pragma omp critical
      std::cerr << "m=" << m << " completed_shards=" << done
                << "/" << shards.size() << '\n';
    }
  }
  std::uint64_t nodes = 0, words = 0;
  for (std::size_t s = 0; s < shards.size(); ++s) {
    const auto& r = output[s];
    nodes += r.nodes;
    words += r.words.size();
    std::cout << "SHARD " << shards[s].first << ' ' << shards[s].second
              << ' ' << r.nodes << ' ' << r.words.size() << '\n';
    for (const Word& v : r.words) {
      std::cout << "WORD";
      for (int a : v) std::cout << ' ' << a;
      std::cout << '\n';
    }
  }
  std::cout << "COMPLETE " << m << ' ' << shards.size() << ' ' << nodes
            << ' ' << words << '\n';
}
