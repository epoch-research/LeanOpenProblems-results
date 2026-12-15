#!/usr/bin/env python3
"""Finite, exact checks for HeavyResolution184Research.md.

Run from /workspace/leanproject:
    python3 -B Submission/HeavyResolution184ResearchVerify.py

The script uses NetworkX for cycle enumeration and imports exact, independently
checked finite cube/torus certificates from Amplification184Verify.py.  All
load, threshold, degree, cut, and rank assertions use integers or Fractions.
These finite checks are not proofs of the universal/asymptotic statements.
"""
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations
from random import Random

import networkx as nx

from Amplification184Verify import (
    base_digits, base_number, cube_lift_partition, cycle_edges, edge,
    hamilton_cube_cycles, independent_add, matroid_exchange_partition,
    matroid_exchange_prime, odd_torus_cycles, prime_directions, prime_rank, prime_torus_lift,
    vector_add_p, xor_span,
)


def binary_rank(vectors):
    basis = {}
    return sum(independent_add(basis, x) for x in vectors)


def exchange_multiset(vectors, capacities, rank):
    """Partition a multiset into independent sets by augmenting exchanges.

    Elements are indexed, so equal vectors are parallel but distinct.  This
    is only a finite witness generator.  All returned independent sets and
    all capacities are checked separately; the proof uses matroid union.
    """
    assert sum(capacities) == len(vectors)
    groups = [[] for _ in capacities]
    max_depth = 0
    for root in range(len(vectors)):
        parents, queue, sink = {root: None}, deque([root]), None
        while queue and sink is None:
            x = queue.popleft()
            for j, group in enumerate(groups):
                base = [vectors[i] for i in group]
                if len(group) < capacities[j] and rank(base + [vectors[x]]) == len(group) + 1:
                    sink = (x, j)
                    break
                for y in group:
                    swapped = [vectors[i] for i in group if i != y] + [vectors[x]]
                    if y not in parents and rank(swapped) == len(group):
                        parents[y] = (x, j)
                        queue.append(y)
        assert sink is not None, (root, len(vectors), capacities)
        x, j = sink
        groups[j].append(x)
        depth = 0
        while parents[x] is not None:
            predecessor, j = parents[x]
            groups[j].remove(x)
            groups[j].append(predecessor)
            x = predecessor
            depth += 1
        max_depth = max(max_depth, depth)
    assert [len(g) for g in groups] == capacities
    assert sorted(i for g in groups for i in g) == list(range(len(vectors)))
    result = [[vectors[i] for i in g] for g in groups]
    assert all(rank(g) == len(g) for g in result)
    return result, max_depth


def binary_fractional_t(m):
    assert m >= 2
    t = 2
    while 5 * (1 << t) < 4 * m:
        t += 1
    return t


def odd_fractional_t(p, m):
    assert p >= 3 and p % 2 and m >= 1
    t = 1
    while p**t < m:
        t += 1
    return t


def integral_capacities(m):
    assert m >= 32 and m % 2 == 0
    t = 2 * ((m.bit_length() - 1) // 2)
    k = (m + t - 1) // t
    b = (k * t - m) // 2
    a = k - b
    assert t >= 4 and a >= 0 and b >= 0
    assert a * t + b * (t - 2) == m
    return t, [t] * a + [t - 2] * b


def odd_integral_capacities(p, m):
    assert p >= 3 and p % 2 and m >= 1
    t = 1
    while p ** (t + 1) <= 2 * m + 1:
        t += 1
    if t == 1:
        return t, [1] * m
    k = (m + t - 1) // t
    b = k * t - m
    a = k - b
    assert a >= 0 and b >= 0 and a * t + b * (t - 1) == m
    return t, [t] * a + [t - 1] * b


def verify_integer_rank_bounds():
    for m in range(2, 30001):
        t = binary_fractional_t(m)
        assert (1 << t) * 5 >= 4 * m
        for s in range(1, t):
            assert t * ((1 << s) - 1) <= m * s, (m, t, s)
        if m >= 32 and m % 2 == 0:
            t, caps = integral_capacities(m)
            assert 16 * (1 << (t - 2)) > m
            counts = Counter(caps)
            for s in range(1, t):
                assert (1 << s) - 1 <= sum(num * min(s, cap) for cap, num in counts.items()), (m, t, s)
    for p in (3, 5, 7, 11, 19, 101):
        for m in range(1, 10001):
            t = odd_fractional_t(p, m)
            for s in range(1, t):
                assert t * ((p**s - 1) // 2) <= m * s, (p, m, t, s)
            ti, caps = odd_integral_capacities(p, m)
            assert p ** (min(caps) + 2) >= 2 * m
            counts = Counter(caps)
            for s in range(1, ti):
                assert (p**s - 1) // 2 <= sum(num * min(s, cap) for cap, num in counts.items()), (p, m, ti, s)
    print('Exact integer rank/capacity checks: binary degrees 2..30000; '
          'six odd primes, m <= 10000.')


def binary_edges(dim, gens):
    return {edge(v, v ^ s) for v in range(1 << dim) for s in gens}


def rotate_bits(z, t, shift):
    return sum(((z >> i) & 1) << ((i + shift) % t) for i in range(t))


def binary_fractional_cycles(dim, gens):
    """Actual heavy cycles, all with weight 1/(t*2^(t+1))."""
    m = len(gens)
    t = binary_fractional_t(m)
    groups, depth = exchange_multiset(gens * t, [t] * m, binary_rank)
    assert Counter(s for group in groups for s in group) == Counter({s: t for s in gens})
    cycles = []
    gray = [i ^ (i >> 1) for i in range(1 << t)]
    for group in groups:
        span = xor_span(group)
        unseen = set(range(1 << dim))
        while unseen:
            rep = min(unseen)
            coset = {rep ^ z for z in span}
            assert len(coset) == 1 << t and coset <= unseen
            unseen -= coset
            for shift in range(t):
                for a in range(1 << t):
                    c = [rep ^ span[rotate_bits(z, t, shift) ^ a] for z in gray]
                    assert len(c) == len(set(c)) == 1 << t
                    assert 5 * len(c) >= 4 * m
                    cycles.append(c)
    coefficient_denominator = t * (1 << (t + 1))
    counts = Counter(e for c in cycles for e in cycle_edges(c))
    expected = binary_edges(dim, gens)
    assert counts == {e: coefficient_denominator for e in expected}
    return cycles, coefficient_denominator, depth


def verify_binary_fractional():
    rng = Random(184_902)
    cases = ((3, 2), (3, 3), (3, 6), (4, 5), (4, 8), (4, 15),
             (5, 9), (5, 17), (5, 20), (5, 24), (5, 31))
    total_cycles = 0
    max_depth = 0
    for dim, m in cases:
        pool = list(range(1, 1 << dim))
        rng.shuffle(pool)
        gens = pool[:m]
        cycles, denom, depth = binary_fractional_cycles(dim, gens)
        total_cycles += len(cycles)
        max_depth = max(max_depth, depth)
        assert all(Fraction(len(c), m) >= Fraction(4, 5) for c in cycles)
        print(f'binary fractional: |V|={1 << dim}, degree={m}, '
              f't={binary_fractional_t(m)}, cycles={len(cycles)}, coeff=1/{denom}')
    assert max_depth > 0
    return total_cycles


def verify_odd_fractional():
    rng = Random(184_903)
    cases = ((3, 2, 2), (3, 2, 4), (3, 3, 8), (3, 3, 12),
             (3, 3, 13), (5, 2, 4), (5, 2, 8), (5, 2, 12))
    total_cycles = 0
    for p, dim, m in cases:
        pool = prime_directions(p, dim)
        rng.shuffle(pool)
        gens = pool[:m]
        t = odd_fractional_t(p, m)
        groups, _ = exchange_multiset(gens * t, [t] * m,
                                       lambda z: prime_rank(z, p))
        assert Counter(g for group in groups for g in group) == Counter({g: t for g in gens})
        cycles = prime_torus_lift(p, dim, groups)
        expected = set()
        vertices = [base_digits(v, p, dim) for v in range(p**dim)]
        for v in vertices:
            for s in gens:
                expected.add(edge(base_number(v, p), base_number(vector_add_p(v, s, p), p)))
        counts = Counter(e for cycle in cycles for e in cycle_edges(cycle))
        assert counts == {e: t for e in expected}
        assert all(Fraction(len(c), 2 * m) >= Fraction(1, 2) for c in cycles)
        total_cycles += len(cycles)
        print(f'odd fractional: p={p}, |V|={p**dim}, degree={2*m}, '
              f't={t}, cycles={len(cycles)}, coeff=1/{t}')
    return total_cycles


def verify_odd_integral():
    rng = Random(184_908)
    cases = ((3, 2, 4), (3, 3, 8), (3, 3, 12), (3, 3, 13),
             (5, 2, 8), (5, 2, 12), (7, 2, 23), (7, 2, 24), (11, 1, 5))
    for p, dim, m in cases:
        pool = prime_directions(p, dim)
        rng.shuffle(pool)
        gens = pool[:m]
        t, capacities = odd_integral_capacities(p, m)
        groups, depth = matroid_exchange_prime(gens, capacities, p)
        cycles = prime_torus_lift(p, dim, groups)
        expected = set()
        vertices = [base_digits(v, p, dim) for v in range(p**dim)]
        for v in vertices:
            for s in gens:
                expected.add(edge(base_number(v, p), base_number(vector_add_p(v, s, p), p)))
        counts = Counter(e for cycle in cycles for e in cycle_edges(cycle))
        assert counts == {e: 1 for e in expected}
        assert all(Fraction(len(c), 2 * m) >= Fraction(1, p * p) for c in cycles)
        print(f'odd integral: p={p}, |V|={p**dim}, degree={2*m}, '
              f'group sizes={sorted(set(capacities))}, cycles={len(cycles)}, '
              f'min mass={min(Fraction(len(c), 2*m) for c in cycles)}, '
              f'exchange-depth={depth}')


def verify_binary_integral():
    rng = Random(184_904)
    cases = ((6, 32), (6, 34), (6, 40), (6, 62), (7, 64), (7, 98), (7, 124))
    for dim, m in cases:
        pool = list(range(1, 1 << dim))
        rng.shuffle(pool)
        gens = pool[:m]
        t, capacities = integral_capacities(m)
        groups, depth = matroid_exchange_partition(gens, capacities)
        cycles = cube_lift_partition(dim, groups)
        counts = Counter(e for c in cycles for e in cycle_edges(c))
        assert counts == {e: 1 for e in binary_edges(dim, gens)}
        assert all(16 * len(c) >= m for c in cycles)
        print(f'binary integral: |V|={1 << dim}, degree={m}, '
              f'group sizes={sorted(set(capacities))}, cycles={len(cycles)}, '
              f'min mass={min(Fraction(len(c), m) for c in cycles)}, '
              f'exchange-depth={depth}')


def layer_permutation(q, rng):
    image = {}
    for layer in range(4):
        dest = list(range(layer * q, (layer + 1) * q))
        rng.shuffle(dest)
        image.update({layer * q + j: dest[j] for j in range(q)})
    return image


def verify_overlapping_cells():
    rng = Random(184_905)
    q, dim = 16, 6
    d = q.bit_length() - 1
    A = [0, 1, 2, 3, 4, 5, 6, 8]
    B = [0, 1, 2, 4, 7, 8, 11, 13]
    assert len(set(A)) == len(set(B)) == q // 2
    assert {0, 1, 2, 4, 8} <= set(A) & set(B)
    generators = [[(1 << (d + 1)) | a for a in A],
                  [(1 << d) | b for b in B]]
    maps = [layer_permutation(q, rng), layer_permutation(q, rng)]
    cell_edges, integral, fractional = [], [], []
    for gens, perm in zip(generators, maps):
        es = {edge(perm[u], perm[v]) for u, v in binary_edges(dim, gens)}
        cell_edges.append(es)
        groups = [gens[i:i+2] for i in range(0, len(gens), 2)]
        assert all(binary_rank(g) == 2 for g in groups)
        cs = cube_lift_partition(dim, groups)
        integral.extend([[perm[v] for v in c] for c in cs])
        fs, denom, _ = binary_fractional_cycles(dim, gens)
        fractional.append(([[perm[v] for v in c] for c in fs], denom))
    assert not cell_edges[0] & cell_edges[1]
    graph_edges = cell_edges[0] | cell_edges[1]
    deg = Counter(v for e in graph_edges for v in e)
    assert len(deg) == 4 * q and set(deg.values()) == {q}
    G = nx.Graph()
    G.add_nodes_from(range(4 * q))
    G.add_edges_from(graph_edges)
    assert nx.is_biconnected(G)
    assert Counter(e for c in integral for e in cycle_edges(c)) == {e: 1 for e in graph_edges}
    assert all(Fraction(len(c), q) >= Fraction(1, 32) for c in integral)
    loads = Counter()
    for cycles, denom in fractional:
        assert all(Fraction(len(c), q) >= Fraction(2, 5) for c in cycles)
        for c in cycles:
            for e in cycle_edges(c):
                loads[e] += Fraction(1, denom)
    assert loads == {e: Fraction(1) for e in graph_edges}
    n = 4 * q
    overlap_budget = n * (q - q // 2)
    assert len(graph_edges) == n * n // 8 == overlap_budget
    print(f'arbitrary-permuted overlapping cells: n={n}, edges={len(graph_edges)}, '
          f'I={overlap_budget}; exact integral and fractional heavy partitions checked.')


def cycle_masks(n):
    all_edges = list(combinations(range(n), 2))
    index = {e: i for i, e in enumerate(all_edges)}
    g = nx.complete_graph(n)
    return all_edges, [sum(1 << index[e] for e in cycle_edges(c))
                       for c in nx.simple_cycles(g)]


def rank_mask(n, edges, mask):
    parent = list(range(n))
    def root(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v
    rank = 0
    for i, (u, v) in enumerate(edges):
        if mask >> i & 1:
            a, b = root(u), root(v)
            if a != b:
                parent[a] = b
                rank += 1
    return rank


def verify_exhaustive_cut_bound():
    n = 5
    edges, masks = cycle_masks(n)
    total = 0
    for gmask in range(1 << len(edges)):
        ds = [0] * n
        for i, (u, v) in enumerate(edges):
            if gmask >> i & 1:
                ds[u] += 1
                ds[v] += 1
        for c, rho in ((Fraction(1, 10), Fraction(4, 5)),
                       (Fraction(1, 5), Fraction(9, 10))):
            heavy = []
            for cmask in masks:
                if cmask & gmask != cmask:
                    continue
                used = {v for i, e in enumerate(edges) if cmask >> i & 1 for v in e}
                if sum((Fraction(1, ds[v]) for v in used), Fraction()) >= c:
                    heavy.append(cmask)
            jmask = gmask
            while True:
                js = [0] * n
                for i, (u, v) in enumerate(edges):
                    if jmask >> i & 1:
                        js[u] += 1
                        js[v] += 1
                covered = 0
                for cmask in heavy:
                    if cmask & jmask == cmask:
                        covered |= cmask
                ucount = (jmask & ~covered).bit_count()
                bad = [v for v in range(n) if ds[v] and js[v] < rho * ds[v]]
                x = sum(js[v] for v in bad)
                r = rank_mask(n, edges, jmask)
                kappa, beta = 1 - 4 * c / rho, 1 - 2 * c / rho
                assert kappa * ucount <= 2 * r + beta * x
                total += 1
                if jmask == 0:
                    break
                jmask = (jmask - 1) & gmask
    print(f'cut bound: {total} exhaustive five-vertex (G,F,c,rho) cases.')


def verify_series_normalization():
    n = 6
    edges, all_cycles = cycle_masks(n)
    rng = Random(184_907)
    graphs = nontrivial_classes = 0
    for gmask in range(1 << len(edges)):
        deg = [0] * n
        included = []
        for i, (u, v) in enumerate(edges):
            if gmask >> i & 1:
                deg[u] += 1
                deg[v] += 1
                included.append(i)
        if any(d % 2 for d in deg):
            continue
        cs = [cm for cm in all_cycles if cm & gmask == cm]
        signatures = {}
        for i in included:
            sig = tuple(j for j, cm in enumerate(cs) if cm >> i & 1)
            assert sig  # even graphs have no bridges
            signatures.setdefault(sig, []).append(i)
        values = {i: Fraction(rng.randint(-8, 4), 4) for i in included}
        updated = values.copy()
        forest_mask = 0
        for group in signatures.values():
            if len(group) > 1:
                nontrivial_classes += 1
            for i in group[:-1]:
                updated[i] = Fraction(1)
                forest_mask |= 1 << i
            updated[group[-1]] = sum((values[i] for i in group), Fraction()) - (len(group) - 1)
            assert all(updated[i] <= 1 for i in group)
            assert sum(updated[i] < 0 for i in group) <= 1
        assert sum(values.values(), Fraction()) == sum(updated.values(), Fraction())
        for cm in cs:
            assert sum((values[i] for i in included if cm >> i & 1), Fraction()) == \
                   sum((updated[i] for i in included if cm >> i & 1), Fraction())
        r = rank_mask(n, edges, gmask)
        assert rank_mask(n, edges, forest_mask) == forest_mask.bit_count() <= r
        assert sum(len(g) for g in signatures.values() if len(g) > 1) <= 2 * r
        pairs_from_cuts = set()
        for vertex_mask in range(1, (1 << n) - 1):
            crossing = [i for i in included
                        if ((vertex_mask >> edges[i][0]) & 1) != ((vertex_mask >> edges[i][1]) & 1)]
            if len(crossing) == 2:
                pairs_from_cuts.add(tuple(sorted(crossing)))
        pairs_from_classes = {tuple(sorted((a, b))) for group in signatures.values()
                              for a, b in combinations(group, 2)}
        assert pairs_from_cuts == pairs_from_classes
        graphs += 1
    assert nontrivial_classes > 0
    print(f'series normalization: {graphs} even six-vertex graphs; '
          f'{nontrivial_classes} nontrivial classes, all 2-edge cuts checked.')


def support_bound_nx(G, J, c, rho):
    ds = dict(G.degree())
    js = dict(J.degree())
    U = {edge(*e) for e in J.edges()}
    light = heavy = 0
    for cyc in nx.simple_cycles(J):
        w = sum((Fraction(1, ds[v]) for v in cyc), Fraction())
        if w >= c:
            heavy += 1
            U.difference_update(cycle_edges(cyc))
        else:
            light += 1
    bad = {v for v in G if ds[v] and js[v] < rho * ds[v]}
    x = sum(js[v] for v in bad)
    # Verify the displayed cut formula independently.
    internal = sum(1 for u, v in J.edges() if u in bad and v in bad)
    crossing = sum(1 for u, v in J.edges() if (u in bad) != (v in bad))
    assert x == 2 * internal + crossing
    r = len(G) - nx.number_connected_components(J)
    kappa, beta = 1 - 4 * c / rho, 1 - 2 * c / rho
    assert kappa * len(U) <= 2 * r + beta * x
    return len(U), r, x, light, heavy


def verify_padded_cut_cases():
    rng = Random(184_906)
    core_n, original_degree = 9, 40
    G = nx.complete_graph(core_n)
    triangles = []
    next_v = core_n
    for v in range(core_n):
        for _ in range((original_degree - (core_n - 1)) // 2):
            a, b = next_v, next_v + 1
            next_v += 2
            G.add_edges_from(((v, a), (a, b), (b, v)))
            triangles.append((v, a, b))
    assert len(G) == 297 and all(G.degree(v) == original_degree for v in range(core_n))
    summed_light = summed_heavy = summed_u = 0
    for trial in range(30):
        J = nx.Graph()
        J.add_nodes_from(G.nodes())
        for e in combinations(range(core_n), 2):
            if rng.random() < 0.37:
                J.add_edge(*e)
        for v, a, b in triangles:
            for e in ((v, a), (a, b), (b, v)):
                if rng.random() < (0.20 if trial % 2 else 0.85):
                    J.add_edge(*e)
        for c, rho in ((Fraction(1, 10), Fraction(4, 5)),
                       (Fraction(1, 5), Fraction(9, 10))):
            u, _, _, light, heavy = support_bound_nx(G, J, c, rho)
            summed_light += light
            summed_heavy += heavy
            summed_u += u
    assert summed_light and summed_heavy and summed_u
    print(f'padded degree-40 tests: 60 cases, {summed_light} light cycles, '
          f'{summed_heavy} heavy cycles, {summed_u} unsupported-edge occurrences.')


def verify_weak_counterexample():
    # K_{qk}, even, with q private (in J) cliques and crossing F.  A feasible
    # signed dual with tiny positive and negative values has X=Theta(n^2)
    # while total negative mass tends to zero; it is NOT optimal.
    q, k = 21, 9
    n = q * k
    c, rho = Fraction(1, 10), Fraction(4, 5)
    assert n % 2 == 1 and Fraction(k, n - 1) < c
    assert Fraction(k - 1, n - 1) < rho
    e_j = q * k * (k - 1) // 2
    e_f = n * (n - 1) // 2 - e_j
    epsilon = Fraction(1, n**3)
    x = n * (k - 1)
    negative_mass = epsilon * e_f
    positive_mass = epsilon * e_j / (k - 1)
    assert x >= 8 * n and negative_mass < Fraction(1, n)
    assert positive_mass - negative_mass < 0
    # Every heavy cycle uses at least one F edge and has at most k-1
    # consecutive J edges per F edge.  Thus y(C)<=0.  K_n has a heavy
    # Walecki partition, so zero is the optimal dual, unlike this example.
    print(f'weak nonoptimal dual: n={n}, positive-edge count={e_j}, X={x}, '
          f'negative mass={negative_mass}, objective={positive_mass-negative_mass}.')



def weak_scale_check(graph, y, c, lambda_mode, optimum=None, pi_mode='degree'):
    """Check §2.5 against all actual simple cycles, using original degrees.

    The unsupported-edge conclusion is checked for any feasible dual. Bounds
    involving p are checked only when an explicit matching primal/dual
    certificate supplies the optimum. No LP optimizer is used.
    """
    nodes = set(graph)
    E = {edge(u, v) for u, v in graph.edges()}
    assert set(y) == E and all(value <= 1 for value in y.values())
    degree = dict(graph.degree())
    components = [set(C) for C in nx.connected_components(graph) if len(C) >= 2]
    index = {v: i for i, C in enumerate(components) for v in C}
    M = [sum((Fraction(1, degree[v]) for v in C), Fraction()) for C in components]
    assert all(m > 0 for m in M)
    alphas = [Fraction(lambda_mode(i)) for i in range(len(components))]
    assert all(0 <= a <= 1 for a in alphas)
    potential = {ed: (Fraction(1, degree[ed[0]]) + Fraction(1, degree[ed[1]])) / 2
                 for ed in E}
    pi = {}
    for i, comp in enumerate(components):
        if pi_mode == 'degree':
            pi.update({v: Fraction(1, degree[v]) / M[i] for v in comp})
        elif pi_mode == 'max':
            maxima = {v: max([Fraction(0)] + [-y[ed] for ed in E if v in ed and y[ed] < 0])
                      for v in comp}
            total = sum(maxima.values(), Fraction())
            pi.update({v: maxima[v] / total if total else Fraction(0) for v in comp})
        else:
            assert pi_mode == 'spike'
            pivot = min(comp)
            pi.update({v: Fraction(v == pivot) for v in comp})
        assert sum((pi[v] for v in comp), Fraction()) <= 1
    tau = {}
    for ed in E:
        i = index[ed[0]]
        assert index[ed[1]] == i
        vertex_budget = (pi[ed[0]] + pi[ed[1]]) / 2
        tau[ed] = alphas[i] / (len(components[i]) - 1) + (1 - alphas[i]) * vertex_budget
        if pi_mode == 'degree':
            assert vertex_budget == potential[ed] / M[i]
        assert tau[ed] >= 0
    strong = {ed for ed in E if y[ed] < 0 and -y[ed] >= tau[ed]}
    sat = {ed for ed in E if y[ed] == 1}
    records = []
    cycle_budgets = 0
    for C in nx.simple_cycles(graph):
        es = set(cycle_edges(C))
        W = sum((Fraction(1, degree[v]) for v in C), Fraction())
        assert sum((potential[ed] for ed in es), Fraction()) == W
        if W >= c:
            assert sum((y[ed] for ed in es), Fraction()) <= 0
        for ed in es:
            assert sum((tau[f] for f in es if f != ed), Fraction()) <= 1
            cycle_budgets += 1
        records.append((es, W))
    heavy_J = set().union(*(es for es, W in records if W >= c and not (es & strong)))
    J_edges = E - strong
    unsupported = J_edges - heavy_J
    assert sat <= unsupported
    J = graph.copy()
    J.remove_edges_from(strong)
    rank_J = len(nodes) - nx.number_connected_components(J)
    rank_G = len(nodes) - nx.number_connected_components(graph)
    if c < Fraction(1, 4):
        assert (1 - 4 * c) * len(unsupported) <= 2 * rank_J + 4 * c * len(strong)
        rho = Fraction(8) * c if c < Fraction(1, 8) else (1 + 4 * c) / 2
        kappa, beta = 1 - 4 * c / rho, 1 - 2 * c / rho
        B = {v for v in nodes if degree[v] and J.degree(v) < rho * degree[v]}
        X = sum(J.degree(v) for v in B)
        assert kappa * len(unsupported) <= 2 * rank_J + beta * X
        for v in B:
            assert sum(v in ed for ed in strong) > (1 - rho) * degree[v]
        if optimum is not None:
            assert sum(y.values(), Fraction()) == optimum
            assert optimum <= len(sat) <= len(unsupported)
            assert (1 - 4 * c) * optimum <= 2 * rank_J + 4 * c * len(strong)
            assert kappa * optimum <= 2 * rank_J + beta * X
            Nall = [sum((-y[ed] for ed in E if index[ed[0]] == i and y[ed] < 0), Fraction())
                    for i in range(len(components))]
            assert (1 - 4 * c) * optimum <= 2 * rank_G + 4 * c * sum(
                (len(components[i]) - 1) * Nall[i] for i in range(len(components)))
            if pi_mode == 'degree' and not any(alphas):
                charge = Fraction()
                for i, comp in enumerate(components):
                    N = sum((-y[ed] for ed in strong if index[ed[0]] == i), Fraction())
                    incidence = sum((Fraction(sum(v in ed for ed in strong), degree[v])
                                     for v in B & comp), Fraction())
                    assert N >= incidence / (2 * M[i])
                    charge += max(degree[v] for v in comp) * M[i] * N
                assert kappa * optimum <= 2 * rank_J + 2 * beta * rho * charge / (1 - rho)
    return len(strong), len(sat), len(unsupported), cycle_budgets


def verify_weak_scale_optimality():
    c = Fraction(1, 10)
    G = nx.Graph()
    G.add_nodes_from(range(10))  # one isolate; two nontrivial components
    C5 = [0, 1, 2, 3, 4]
    C3 = [5, 6, 7]
    G.add_edges_from(cycle_edges(C5) + cycle_edges(C3) + [(7, 8)])
    E = {edge(u, v) for u, v in G.edges()}
    five = cycle_edges(C5)
    tri = cycle_edges(C3)
    primal_load = Counter(five + tri)
    residual = {ed: Fraction(1) - primal_load[ed] for ed in E}
    assert all(z >= 0 for z in residual.values()) and sum(residual.values()) == 1
    assert all(sum((Fraction(1, G.degree(v)) for v in C), Fraction()) >= c
               for C in (C5, C3))
    modes = [lambda i: 0, lambda i: 1, lambda i: Fraction(1, 2),
             lambda i: i % 2]
    checks = 0
    for mode in ('boundary', 'ultraweak'):
        y = dict.fromkeys(E, Fraction())
        if mode == 'boundary':
            y[five[0]] = 1
            for ed in five[1:]:
                y[ed] = Fraction(-1, 4)  # equality at 1/(n_i-1)
            y[edge(5, 6)] = 1
            y[edge(5, 7)] = -1
        else:
            y[five[0]] = Fraction(4, 100)
            for ed in five[1:]:
                y[ed] = Fraction(-1, 100)
            y[edge(5, 6)] = Fraction(2, 100)
            y[edge(5, 7)] = y[edge(6, 7)] = Fraction(-1, 100)
        y[edge(7, 8)] = 1
        assert sum(y.values(), Fraction()) == 1
        assert sum((y[ed] for ed in five), Fraction()) == 0
        assert sum((y[ed] for ed in tri), Fraction()) == 0
        assert all(not residual[ed] or y[ed] == 1 for ed in E)
        for pi_mode in ('degree', 'max', 'spike'):
            for j, lam in enumerate(modes):
                f, sat, u, _ = weak_scale_check(
                    G, y, c, lam, optimum=Fraction(1), pi_mode=pi_mode)
                if mode == 'ultraweak' and pi_mode in ('degree', 'max'):
                    assert f == 0 and sat == u == 1
                if mode == 'boundary' and j == 1:
                    assert f == 5 and sat == 3 and u == 4
                checks += 1
    rng = Random(184_250)
    random_checks = budgets = 0
    thresholds = [Fraction(1, 10), Fraction(1, 5), Fraction(3, 4),
                  Fraction(1), Fraction(3, 2)]
    for _ in range(160):
        n = rng.randrange(3, 8)
        graph = nx.Graph()
        graph.add_nodes_from(range(n))
        graph.add_edges_from((u, v) for u, v in combinations(range(n), 2)
                             if rng.randrange(4) != 0)
        edges = {edge(u, v) for u, v in graph.edges()}
        forest = {edge(u, v) for u, v in nx.minimum_spanning_edges(graph, data=False)}
        nonforest = edges - forest
        vals = [Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(1)]
        y = {ed: (rng.choice(vals) if ed in forest else -rng.choice(vals)) for ed in edges}
        c = rng.choice(thresholds)
        deg = dict(graph.degree())
        for C in nx.simple_cycles(graph):
            W = sum((Fraction(1, deg[v]) for v in C), Fraction())
            if W < c:
                continue
            ce = set(cycle_edges(C))
            excess = sum((y[ed] for ed in ce), Fraction())
            if excess > 0:
                available = sorted(ce & nonforest)
                assert available
                y[available[0]] -= excess
        for pi_mode in ('degree', 'max', 'spike'):
            for lam in modes:
                _, _, _, nbudgets = weak_scale_check(
                    graph, y, c, lam, pi_mode=pi_mode)
                budgets += nbudgets
                random_checks += 1
    print(f'Optimal-dual weak-scale cuts: {checks} exact primal/dual '
          f'boundary and ultraweak cases, {random_checks} seeded feasible-dual '
          f'comparisons, {budgets} actual cycle/edge cutoff budgets; '
          'component sizes, original potentials, and localized charges checked.')


def verify_endpoint_counterexample():
    """Check actual cycles, original weights, and matching primal/dual values at c=1."""
    for a in (3, 5, 7, 9):
        graph = nx.complete_graph(a)
        core_edges = {edge(u, v) for u, v in combinations(range(a), 2)}
        private_cycles = []
        for v in range(a):
            u, w = a + 2 * v, a + 2 * v + 1
            graph.add_edges_from(((v, u), (u, w), (w, v)))
            private_cycles.append((v, u, w))
        assert len(graph) == 3 * a
        assert all(graph.degree(v) == a + 1 for v in range(a))
        assert all(graph.degree(v) == 2 for v in range(a, 3 * a))
        assert all(degree % 2 == 0 for _, degree in graph.degree())
        observed_heavy, cycle_count = set(), 0
        for cycle in nx.simple_cycles(graph):
            cycle_count += 1
            weight = sum((Fraction(1, graph.degree(v)) for v in cycle), Fraction(0))
            edges = set(cycle_edges(cycle))
            dual_value = len(edges & core_edges)  # y=1 on core, 0 elsewhere
            if weight >= 1:
                assert dual_value == 0
                observed_heavy.add(frozenset(edges))
            else:
                assert edges <= core_edges and weight <= Fraction(a, a + 1)
        expected_heavy = {frozenset(cycle_edges(cycle)) for cycle in private_cycles}
        assert observed_heavy == expected_heavy
        # Integral private triangles give this deficit; the feasible signed
        # dual gives the same lower bound, including against all fractional
        # packings and all possible mixed cycles.
        loads = Counter(e for cycle in private_cycles for e in cycle_edges(cycle))
        assert max(loads.values()) == 1
        assert set(map(lambda e: edge(*e), graph.edges())) - set(loads) == core_edges
        assert len(core_edges) == a * (a - 1) // 2
        print(f'Endpoint c=1: a={a}, n={3*a}, {cycle_count} actual cycles; '
              f'exact primal/dual deficit={len(core_edges)}.')

def main():
    verify_integer_rank_bounds()
    b = verify_binary_fractional()
    p = verify_odd_fractional()
    verify_binary_integral()
    verify_odd_integral()
    verify_overlapping_cells()
    verify_exhaustive_cut_bound()
    verify_series_normalization()
    verify_padded_cut_cases()
    verify_weak_counterexample()
    verify_weak_scale_optimality()
    verify_endpoint_counterexample()
    print(f'All checks passed: {b} binary and {p} odd-prime fractional-cycle occurrences. '
          'Finite computations do not establish the universal question.')


if __name__ == '__main__':
    main()
