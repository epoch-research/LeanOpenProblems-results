#!/usr/bin/env python3
"""Exact finite checks for HeavyResolution184ResearchExtensions.md.

No optimizer is used.  We check actual simple cycles and exact rational edge
loads, original-degree masses, matroid exchange witnesses, and the two
explicit product templates.  The finite tests do not replace the proofs.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from random import Random

import networkx as nx
import Amplification184Verify as av
from HeavyResolution184ResearchVerify import binary_rank


def edge(u, v):
    return av.edge(u, v)


def edges_of_cycle(c):
    return av.cycle_edges(c)


def diagonal_torus(n):
    """Two Hamilton cycles partition C_n square C_n, for every n >= 3."""
    assert n >= 3
    first = [((j - i) % n, j) for j in range(n) for i in range(n)]
    all_edges = ({edge((i, j), ((i + 1) % n, j)) for i in range(n) for j in range(n)} |
                 {edge((i, j), (i, (j + 1) % n)) for i in range(n) for j in range(n)})
    first_edges = set(edges_of_cycle(first))
    assert first_edges <= all_edges and len(first_edges) == n * n
    complement = all_edges - first_edges
    g = nx.Graph()
    g.add_edges_from(complement)
    assert len(g) == n * n and nx.is_connected(g)
    assert all(d == 2 for _, d in g.degree())
    second, prev, cur = [], None, min(g.nodes)
    while cur not in second:
        second.append(cur)
        x, y = sorted(g.neighbors(cur))
        nxt = x if x != prev else y
        prev, cur = cur, nxt
    assert cur == second[0] and len(second) == n * n
    assert Counter(e for c in (first, second) for e in edges_of_cycle(c)) == {e: 1 for e in all_edges}
    return first, second


def cube8_template():
    """Pair two Q4 Hamilton decompositions and switch each C16 x C16 torus."""
    result = []
    tori = diagonal_torus(16)
    for c in av.hamilton_cube_cycles(4):
        for torus in tori:
            result.append([c[x] | (c[y] << 4) for x, y in torus])
    expected = {edge(v, v ^ (1 << i)) for v in range(256) for i in range(8)}
    assert len(result) == 4
    assert all(len(c) == 256 and len(set(c)) == 256 for c in result)
    assert Counter(e for c in result for e in edges_of_cycle(c)) == {e: 1 for e in expected}
    return result


def ternary4_template():
    """Pair two C3^2 Hamilton decompositions and switch each C9 x C9 torus."""
    result = []
    tori = diagonal_torus(9)
    for c in av.odd_torus_cycles(3, 2):
        for torus in tori:
            result.append([c[x] + 9 * c[y] for x, y in torus])
    expected = set()
    for v in range(81):
        z = list(av.base_digits(v, 3, 4))
        for i in range(4):
            w = z.copy()
            w[i] = (w[i] + 1) % 3
            expected.add(edge(v, av.base_number(w, 3)))
    assert len(result) == 4
    assert all(len(c) == 81 and len(set(c)) == 81 for c in result)
    assert Counter(e for c in result for e in edges_of_cycle(c)) == {e: 1 for e in expected}
    return result


# A static exact certificate; this verifier never imports or runs an optimizer.
QUINARY3_HAMILTON = [[0, 1, 21, 121, 101, 76, 96, 71, 51, 26, 46, 47, 22, 122, 102, 2, 7, 107, 82, 77, 97, 72, 52, 27,
  28, 48, 23, 123, 103, 3, 8, 108, 83, 78, 98, 73, 53, 54, 74, 70, 50, 25, 29, 49, 24, 124, 104,
  4, 9, 109, 105, 5, 6, 106, 81, 56, 31, 32, 33, 38, 13, 113, 88, 63, 64, 69, 44, 19, 119, 115,
  15, 16, 116, 91, 66, 41, 42, 17, 117, 92, 67, 68, 43, 18, 118, 93, 94, 90, 85, 89, 84, 79, 99,
  95, 75, 80, 55, 30, 35, 36, 37, 12, 112, 87, 62, 57, 58, 59, 34, 39, 14, 114, 110, 10, 11, 111,
  86, 61, 60, 65, 40, 45, 20, 120, 100],
 [0, 4, 29, 28, 3, 2, 22, 21, 46, 41, 40, 15, 10, 5, 30, 25, 45, 70, 65, 90, 95, 96, 97, 98, 99,
  94, 89, 64, 39, 35, 60, 85, 86, 91, 92, 93, 88, 87, 82, 83, 84, 59, 55, 56, 51, 50, 54, 79, 75,
  76, 81, 80, 105, 110, 115, 120, 124, 123, 122, 121, 116, 117, 118, 119, 114, 113, 112, 111, 106,
  107, 108, 109, 104, 100, 101, 1, 26, 31, 6, 7, 8, 13, 12, 17, 16, 11, 36, 61, 66, 71, 72, 73,
  74, 69, 68, 63, 62, 67, 42, 37, 38, 43, 44, 49, 48, 47, 27, 32, 57, 52, 77, 102, 103, 78, 53,
  58, 33, 34, 9, 14, 19, 18, 23, 24, 20],
 [0, 5, 9, 8, 33, 28, 53, 52, 51, 76, 77, 78, 79, 104, 103, 108, 113, 118, 123, 98, 93, 68, 73,
  48, 43, 42, 47, 72, 67, 66, 65, 69, 94, 119, 124, 99, 74, 49, 45, 46, 71, 70, 95, 120, 121, 96,
  91, 90, 115, 116, 111, 110, 85, 80, 84, 109, 114, 89, 88, 83, 58, 63, 38, 39, 44, 40, 35, 10,
  14, 13, 18, 17, 22, 23, 3, 4, 24, 19, 15, 20, 21, 16, 41, 36, 31, 30, 34, 29, 54, 59, 64, 60,
  55, 50, 75, 100, 105, 106, 101, 102, 107, 112, 117, 122, 97, 92, 87, 86, 81, 82, 57, 56, 61, 62,
  37, 32, 7, 12, 11, 6, 1, 2, 27, 26, 25]]

def quinary3_template():
    expected = set()
    for v in range(125):
        z = list(av.base_digits(v, 5, 3))
        for i in range(3):
            w = z.copy()
            w[i] = (w[i] + 1) % 5
            expected.add(edge(v, av.base_number(w, 5)))
    assert len(QUINARY3_HAMILTON) == 3
    assert all(len(c) == 125 and len(set(c)) == 125 for c in QUINARY3_HAMILTON)
    assert Counter(e for c in QUINARY3_HAMILTON for e in edges_of_cycle(c)) == {e: 1 for e in expected}
    return QUINARY3_HAMILTON

def quinary4_template():
    result = []
    for c in av.odd_torus_cycles(5, 2):
        for torus in diagonal_torus(25):
            result.append([c[x] + 25 * c[y] for x, y in torus])
    expected = set()
    for v in range(625):
        z = list(av.base_digits(v, 5, 4))
        for i in range(4):
            w = z.copy()
            w[i] = (w[i] + 1) % 5
            expected.add(edge(v, av.base_number(w, 5)))
    assert len(result) == 4
    assert all(len(c) == 625 and len(set(c)) == 625 for c in result)
    assert Counter(e for c in result for e in edges_of_cycle(c)) == {e: 1 for e in expected}
    return result


def binary_params(m):
    assert m >= 10 and m % 2 == 0
    t = 2
    while (1 << (t + 3)) + (t + 2) // 2 <= m:
        t += 2
    k, r = divmod(m, t)
    assert r % 2 == 0
    b = r // 2
    assert b <= k
    return t, [t] * (k - b) + [t + 2] * b


def half_params(p, m):
    assert p >= 3 and p % 2 and m >= 1
    t = 1
    while p ** t < m:
        t += 1
    if t == 1:
        return t, [1] * m, 0
    k, r = divmod(m, t)
    assert k >= r
    return t, [t] * k, r


def near_inverse_p_params(p, m):
    assert p >= 3 and p % 2 and m >= 1
    t = 1
    while (p ** 3 + 1) * p ** t < 2 * p * p * m:
        t += 1
    if t == 1:
        return t, [1] * m, 0
    k, r = divmod(m, t)
    assert k >= r
    return t, [t] * (k - r) + [t + 1] * r, r


def verify_rank_inequalities():
    best = Fraction(1)
    best_m = None
    for m in range(10, 100001, 2):
        t, caps = binary_params(m)
        k = len(caps)
        b = caps.count(t + 2)
        assert sum(caps) == m
        for s in range(1, t + 1):
            assert k * s >= (1 << s) - 1
        assert m - b >= (1 << (t + 1)) - 1
        assert 65 * (1 << t) >= 8 * m
        assert 33 * (1 << t) >= 4 * (m + 1)
        rat = Fraction(1 << t, m)
        if rat < best:
            best, best_m = rat, m
    assert (best, best_m) == (Fraction(8, 65), 130)
    for p in (3, 5, 7, 11, 19, 101):
        for m in range(1, 10001):
            t, caps, r = near_inverse_p_params(p, m)
            assert sum(caps) == m
            assert (p ** 3 + 1) * p ** min(caps) >= 2 * p * p * m
            if t >= 2:
                k = len(caps)
                for s in range(1, t):
                    assert k * s >= (p ** s - 1) // 2
                assert m - r >= (p ** t - 1) // 2
            t, caps, r = half_params(p, m)
            assert sum(caps) + r == m
            assert p ** min(caps) >= m
            if t >= 2:
                k = len(caps)
                for s in range(1, t):
                    assert k * s >= (p ** s - 1) // 2
    print('Rank/capacity arithmetic: binary even m=10..100000, six odd primes and m<=10000; '
          f'binary minimum {best} at m={best_m}.')


def binary_lift(dim, groups, q8):
    out = []
    vertices = set(range(1 << dim))
    for group in groups:
        span = av.xor_span(group)
        unseen = set(vertices)
        while unseen:
            rep = min(unseen)
            orbit = {rep ^ z for z in span}
            assert orbit <= unseen
            unseen -= orbit
            template = q8 if len(group) == 8 else av.hamilton_cube_cycles(len(group))
            out.extend([[rep ^ span[z] for z in cycle] for cycle in template])
    return out


def verify_binary_actual(q8):
    rng = Random(184_419)
    for dim, m in ((4, 10), (4, 14), (6, 32), (6, 34), (6, 62),
                   (7, 64), (7, 66), (7, 124), (8, 130), (8, 132), (8, 134)):
        pool = list(range(1, 1 << dim))
        rng.shuffle(pool)
        gens = pool[:m]
        t, caps = binary_params(m)
        groups, depth = av.matroid_exchange_partition(gens, caps)
        cycles = binary_lift(dim, groups, q8)
        expected = {edge(v, v ^ g) for v in range(1 << dim) for g in gens}
        assert Counter(e for c in cycles for e in edges_of_cycle(c)) == {e: 1 for e in expected}
        assert all(65 * len(c) >= 8 * m for c in cycles)
        print(f'binary integral: n={1 << dim}, m={m}, sizes={sorted(set(caps))}, '
              f'cycles={len(cycles)}, min mass={min(Fraction(len(c), m) for c in cycles)}, '
              f'exchange depth={depth}')


def verify_odd_binary_actual(q8):
    rng = Random(184_423)
    for dim, m in ((6, 33), (6, 35), (7, 65), (8, 131), (8, 135)):
        pool = list(range(1, 1 << dim))
        rng.shuffle(pool)
        gens = pool[:m]
        kept, removed = gens[:-1], gens[-1]
        t, caps = binary_params(m - 1)
        groups, _ = av.matroid_exchange_partition(kept, caps)
        cycles = binary_lift(dim, groups, q8)
        expected = {edge(v, v ^ g) for v in range(1 << dim) for g in kept}
        residual = {edge(v, v ^ removed) for v in range(1 << dim)}
        assert Counter(e for c in cycles for e in edges_of_cycle(c)) == {e: 1 for e in expected}
        assert expected.isdisjoint(residual) and len(residual) == 1 << (dim - 1)
        assert all(33 * len(c) >= 4 * m for c in cycles)
        print(f'odd binary: n={1 << dim}, degree={m}, exact residual={len(residual)}, '
              f'min mass={min(Fraction(len(c), m) for c in cycles)}')


def prime_edges(p, dim, gens):
    out = set()
    for z in range(p ** dim):
        v = av.base_digits(z, p, dim)
        for g in gens:
            out.add(edge(z, av.base_number(av.vector_add_p(v, g, p), p)))
    return out


def verify_prime_actual(ternary4):
    av.ODD_TORUS_HAMILTON[3, 4] = ternary4
    av.ODD_TORUS_HAMILTON[5, 3] = quinary3_template()
    av.ODD_TORUS_HAMILTON[5, 4] = quinary4_template()
    rng = Random(184_420)
    cases = ((3, 3, 8), (3, 3, 9), (3, 3, 11), (3, 3, 13),
             (3, 4, 15), (3, 4, 17), (3, 4, 19), (3, 4, 20),
             (3, 4, 22), (3, 4, 39), (3, 4, 40),
             (5, 3, 13), (5, 3, 14), (5, 3, 15), (5, 3, 20), (5, 3, 30), (5, 3, 61), (5, 3, 62),
             (5, 4, 65), (5, 4, 67),
             (7, 3, 26), (7, 3, 42), (7, 2, 23), (7, 2, 24), (11, 2, 60))
    for p, dim, m in cases:
        pool = av.prime_directions(p, dim)
        rng.shuffle(pool)
        gens = pool[:m]
        t, caps, _ = near_inverse_p_params(p, m)
        groups, depth = av.matroid_exchange_prime(gens, caps, p)
        cycles = av.prime_torus_lift(p, dim, groups)
        expected = prime_edges(p, dim, gens)
        assert Counter(e for c in cycles for e in edges_of_cycle(c)) == {e: 1 for e in expected}
        assert all(Fraction(len(c), 2 * m) >= Fraction(p * p, p ** 3 + 1) for c in cycles)
        print(f'odd integral: p={p}, n={p ** dim}, m={m}, sizes={sorted(set(caps))}, '
              f'cycles={len(cycles)}, min mass={min(Fraction(len(c), 2*m) for c in cycles)}, '
              f'exchange depth={depth}')


def max_flat_size(p, gens, t):
    max_size = 0
    for basis in combinations(gens, t):
        if av.prime_rank(basis, p) != t:
            continue
        size = sum(av.prime_rank(basis + (g,), p) == t for g in gens)
        max_size = max(max_size, size)
    return max_size


def verify_half_rounding():
    rng = Random(184_421)
    cases = ((3, 3, 7), (3, 3, 8), (3, 3, 9), (3, 3, 10),
             (3, 3, 11), (3, 3, 13), (5, 2, 11), (5, 3, 13))
    for p, dim, m in cases:
        pool = av.prime_directions(p, dim)
        rng.shuffle(pool)
        gens = pool[:m]
        t, caps, r = half_params(p, m)
        kept, discarded = gens[:m-r], gens[m-r:]
        groups, _ = av.matroid_exchange_prime(kept, caps, p)
        cycles = av.prime_torus_lift(p, dim, groups)
        expected = prime_edges(p, dim, kept)
        residual = prime_edges(p, dim, discarded)
        assert Counter(e for c in cycles for e in edges_of_cycle(c)) == {e: 1 for e in expected}
        assert expected.isdisjoint(residual) and len(residual) == r * p ** dim
        assert all(2 * len(c) >= 2 * m for c in cycles)
        flat = max_flat_size(p, gens, t)
        passes = flat <= m-r
        if passes:
            k = m // t
            full_caps = [t] * (k-r) + [t+1] * r
            full_groups, _ = av.matroid_exchange_prime(gens, full_caps, p)
            full_cycles = av.prime_torus_lift(p, dim, full_groups)
            assert Counter(e for c in full_cycles for e in edges_of_cycle(c)) == {
                e: 1 for e in prime_edges(p, dim, gens)}
            assert all(2 * len(c) >= 2 * m for c in full_cycles)
        print(f'half-heavy: p={p}, n={p ** dim}, m={m}, t={t}, '
              f'actual remainder={len(residual)}, r={r}, largest rank-t flat={flat}, '
              f'flat hypothesis={passes}')
    # The failed flat hypothesis really obstructs this *independent-group*
    # proof; it is not an unrestricted packing lower bound.
    assert max_flat_size(5, av.prime_directions(5, 2)[:11], 2) == 11
    assert max_flat_size(3, av.prime_directions(3, 3)[:11], 3) == 11


def complete_matchings(k):
    """k proper matchings partition K_k, with one empty one for even k."""
    assert k >= 2
    n = k if k % 2 == 0 else k + 1
    inf, modulus = n - 1, n - 1
    result = []
    for j in range(modulus):
        pairs = [edge(inf, j)]
        pairs += [edge((j + z) % modulus, (j - z) % modulus)
                  for z in range(1, n // 2)]
        result.append({e for e in pairs if max(e) < k})
    if k % 2 == 0:
        result.append(set())
    assert len(result) == k
    assert Counter(e for m in result for e in m) == {
        edge(u, v): 1 for u in range(k) for v in range(u + 1, k)}
    return result


def systematic_subsets(marginals, minimum):
    """Exact systematic sampling of [0,1]-marginals with a lower size quota."""
    cumulative = [Fraction(0)]
    for z in marginals:
        assert 0 <= z <= 1
        cumulative.append(cumulative[-1] + z)
    assert cumulative[-1] >= minimum
    breaks = {Fraction(0), Fraction(1)}
    for x in cumulative:
        breaks.add(x - x.numerator // x.denominator)
    breaks = sorted(breaks)
    result = []
    for lo, hi in zip(breaks, breaks[1:]):
        if lo == hi:
            continue
        u = (lo + hi) / 2
        subset = []
        for i in range(len(marginals)):
            a, b = cumulative[i], cumulative[i+1]
            if any(a <= u + j < b for j in range(len(marginals) + 1)):
                subset.append(i)
        assert len(subset) >= minimum
        result.append((tuple(subset), hi - lo))
    assert sum(q for _, q in result) == 1
    for i, x in enumerate(marginals):
        assert sum(q for s, q in result if i in s) == x
    return result


def join_fractional(k, a, core):
    """Actual exact 1/2-heavy partition of I_a join H on k core vertices."""
    assert k >= 2 and a >= 3 * k
    core = {edge(*e) for e in core}
    assert all(0 <= u < v < k for u, v in core)
    degree = [sum(v in e for e in core) for v in range(k)]
    cycles = []
    for matching in complete_matchings(k):
        matching &= core
        covered = set(v for e in matching for v in e)
        blocks = [list(e) for e in sorted(matching)]
        blocks += [[v] for v in range(k) if v not in covered]
        assert len(blocks) == k - len(matching) >= (k + 1) // 2
        for shift in range(a):
            cycle = []
            for i, block in enumerate(blocks):
                cycle.append(k + (i + shift) % a)
                cycle.extend(block)
            assert len(cycle) == len(set(cycle)) >= 3
            cycles.append((cycle, Fraction(1, a)))
    load = Counter()
    for c, q in cycles:
        for e in edges_of_cycle(c):
            load[e] += q
    assert all(load[e] == 1 for e in core)
    for v in range(k):
        assert all(load[edge(v, k+i)] == Fraction(2*k-degree[v], a) for i in range(a))
    assert set(load) <= core | {edge(v, k+i) for v in range(k) for i in range(a)}
    lam = [Fraction(a - 2*k + d, 2) for d in degree]
    biggest = max(lam)
    marginals = [x / biggest for x in lam]
    cutoff = max(2, (k + 1) // 2)
    for subset, probability in systematic_subsets(marginals, cutoff):
        for shift in range(a):
            cycle = []
            for i, v in enumerate(subset):
                cycle.extend((k + (i + shift) % a, v))
            assert len(cycle) == len(set(cycle)) >= 4
            cycles.append((cycle, biggest * probability / a))
    expected = core | {edge(v, k+i) for v in range(k) for i in range(a)}
    loads = Counter()
    for c, q in cycles:
        assert q > 0 and set(edges_of_cycle(c)) <= expected
        for e in edges_of_cycle(c):
            loads[e] += q
        weight = sum(Fraction(1, a + degree[v]) if v < k else Fraction(1, k) for v in c)
        assert weight >= Fraction(1, 2)
    assert loads == {e: 1 for e in expected}
    return cycles


def verify_joins():
    count = 0
    for k in range(2, 6):
        all_core = list(combinations(range(k), 2))
        for mask in range(1 << len(all_core)):
            core = {all_core[j] for j in range(len(all_core)) if mask >> j & 1}
            a = 3*k + (mask % 2)
            join_fractional(k, a, core)
            count += 1
    rng = Random(184_422)
    for k in (6, 7, 8, 11):
        all_core = list(combinations(range(k), 2))
        for i in range(8):
            core = {e for e in all_core if rng.randrange(2)}
            join_fractional(k, 3*k + i, core)
            count += 1
    print(f'Arbitrary-core joins: {count} exact fractional partitions, '
          'including all H on k=2..5; every cycle and edge load checked.')


def walecki_even(k):
    assert k >= 4 and k % 2 == 0
    q, mod = k // 2, k - 1
    cycles = []
    for j in range(q - 1):
        c = [k-1, j]
        for z in range(1, q):
            c.extend(((j-z) % mod, (j+z) % mod))
        cycles.append(c)
    assert len(cycles) == q-1
    edges = [e for c in cycles for e in edges_of_cycle(c)]
    assert len(edges) == len(set(edges)) == k * (q-1)
    return cycles


def biclique_factor(k, side):
    assert k >= 2 and k % 2 == 0 and len(side) >= k and len(side) % 2 == 0
    result = []
    for j in range(len(side) // 2):
        c = []
        for i in range(k):
            c.extend((i, side[(2*j+i) % len(side)]))
        result.append(c)
    expected = {edge(v, w) for v in range(k) for w in side}
    assert Counter(e for c in result for e in edges_of_cycle(c)) == {e: 1 for e in expected}
    return result


def verify_overlap():
    for k in (4, 6, 8):
        core_cycles = walecki_even(k)
        h, a = len(core_cycles), 3*k
        n = k + h*a
        graph = nx.Graph()
        graph.add_nodes_from(range(n))
        frac = Counter()
        integral_cycles = []
        core_edges = set()
        for i, core_cycle in enumerate(core_cycles):
            side = list(range(k+i*a, k+(i+1)*a))
            core = set(edges_of_cycle(core_cycle))
            assert core.isdisjoint(core_edges)
            core_edges |= core
            cross = {edge(v, w) for v in range(k) for w in side}
            graph.add_edges_from(core | cross)
            local = join_fractional(k, a, core)
            for c, q in local:
                c = [v if v < k else side[v-k] for v in c]
                assert sum(v >= k for v in c) >= k//2
                for e in edges_of_cycle(c):
                    frac[e] += q
            integral_cycles.extend(biclique_factor(k, side))
        assert frac == {edge(u, v): 1 for u, v in graph.edges()}
        assert all(d % 2 == 0 for _, d in graph.degree())
        assert nx.node_connectivity(graph) == k
        loads = Counter(e for c in integral_cycles for e in edges_of_cycle(c))
        assert all(z == 1 for z in loads.values())
        assert set(graph.edges()) == set(loads) | core_edges
        assert not (set(loads) & core_edges) and len(core_edges) == h*k
        assert all(sum(Fraction(1, graph.degree(v)) for v in c) >= 1
                   for c in integral_cycles)
        local_max = a + 2
        overlap = sum(d - (local_max if v < k else k) for v, d in graph.degree())
        assert overlap == k * (h-1) * (a+2)
        print(f'overlap k={k}, n={n}, |E|={graph.number_of_edges()}, I={overlap}, '
              f'integral residual={len(core_edges)}; exact fractional loads 1.')


def main():
    q8, ternary4 = cube8_template(), ternary4_template()
    verify_rank_inequalities()
    verify_binary_actual(q8)
    verify_odd_binary_actual(q8)
    verify_prime_actual(ternary4)
    verify_half_rounding()
    verify_joins()
    verify_overlap()
    print('All extension checks passed. The universal small-c question remains open.')


if __name__ == '__main__':
    main()
