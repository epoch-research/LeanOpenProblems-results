#!/usr/bin/env python3
"""Exact finite checks of the Hamilton-fractional switches in HeavyResolution.

No optimizer is needed: all cycle weights are Fraction objects, and the
32-vertex integral cell partitions are static certificates.  The recursively
constructed solutions explicitly use simple spanning cycles and exact edge
loads.  Finite checks are not a proof of the universal packing problem.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import permutations
from math import factorial
from random import Random

import networkx as nx

from Amplification184Verify import cycle_edges, edge, independent_add, prime_rank


def binary_rank(gens):
    basis = {}
    return sum(independent_add(basis, g) for g in gens)


def add_cycle(out, cycle, weight):
    if not weight:
        return
    cycle = tuple(cycle)
    key = tuple(sorted(cycle_edges(cycle)))
    if key in out:
        out[key] = (out[key][0], out[key][1] + weight)
    else:
        out[key] = (cycle, weight)


def span_binary(gens):
    span = {0}
    for g in gens:
        span |= {v ^ g for v in span}
    return span


def verify_weighted_cycles(cycles, vertices, edges):
    loads = Counter()
    for cycle, weight in cycles:
        assert weight > 0
        assert len(cycle) == len(vertices) and set(cycle) == set(vertices)
        for e in cycle_edges(cycle):
            loads[e] += weight
    assert loads == {e: Fraction(1) for e in edges}


def prism_lift(cycles, degree, axis):
    """Exact Hamilton-fractional lift through a binary coloop."""
    n = len(cycles[0][0])
    assert n >= 4 and n % 2 == 0 and 2 <= degree <= n - 1
    theta = Fraction(n * (degree - 1),
                     n * (degree - 1) + 2 * (n - 1 - degree))
    h = theta * Fraction(n - 1, n) + (1 - theta) * Fraction(1, 2)
    v = theta * Fraction(2, n) + (1 - theta)
    assert degree * v == 2 * h
    out = {}
    for cycle, weight in cycles:
        # Delete the same horizontal edge from both copies of the cycle,
        # and join the resulting paths with two vertical edges.
        for i in range(n):
            path = cycle[i + 1:] + cycle[:i + 1]
            lifted = path + tuple(x ^ axis for x in reversed(path))
            add_cycle(out, lifted, weight * theta / (h * n))
        # Alternate horizontal perfect matchings between the two copies;
        # all n vertical edges are then used by one Hamilton cycle.
        for shift in (0, 1):
            lifted = []
            for i in range(n):
                flip = axis if (i + shift) % 2 else 0
                lifted.extend((cycle[i] ^ flip, cycle[(i + 1) % n] ^ flip))
            add_cycle(out, lifted, weight * (1 - theta) / (2 * h))
    return tuple(out.values())


@lru_cache(maxsize=None)
def binary_hamilton(gens):
    """Inductive exact Hamilton partition in the span of distinct generators."""
    gens = tuple(sorted(gens))
    assert len(gens) >= 2 and len(set(gens)) == len(gens) and 0 not in gens
    rank = binary_rank(gens)
    if len(gens) == 2:
        a, b = gens
        result = (((0, a, a ^ b, b), Fraction(1)),)
    else:
        coloop = next((g for g in gens
                       if binary_rank(tuple(x for x in gens if x != g)) < rank), None)
        if coloop is not None:
            smaller = tuple(x for x in gens if x != coloop)
            assert len(smaller) >= 2
            result = prism_lift(binary_hamilton(smaller), len(smaller), coloop)
        else:
            out = {}
            for g in gens:
                smaller = tuple(x for x in gens if x != g)
                assert binary_rank(smaller) == rank
                for cycle, weight in binary_hamilton(smaller):
                    add_cycle(out, cycle, weight / (len(gens) - 1))
            result = tuple(out.values())
    vertices = span_binary(gens)
    expected = {edge(v, v ^ g) for v in vertices for g in gens}
    assert len(vertices) == 1 << rank
    verify_weighted_cycles(result, vertices, expected)
    return result


def torus_low_vertical(n, m):
    """One Hamilton cycle in C_n x C_m with few vertical edges.

    In the odd/odd long-direction case an odd closed walk chooses the
    deleted row edges.  With n even and m odd we instead use the snake,
    obtaining the slightly weaker bound 2/(n-2).
    """
    assert n >= 3 and m >= 3
    out = []
    if m % 2 == 0:
        for j in range(m):
            xs = range(n) if j % 2 == 0 else range(n - 1, -1, -1)
            out.extend((i, j) for i in xs)
    elif n % 2 == 0 or m - 1 <= n:
        for j in range(m):
            xs = range(1, n) if j % 2 == 0 else range(n - 1, 0, -1)
            out.extend((i, j) for i in xs)
        out.extend((0, j) for j in range(m - 1, -1, -1))
    else:
        assert n % 2 == 1 and m >= n and (m - n) % 2 == 0
        walk = list(range(n)) + [0]
        walk.extend(x for _ in range((m - n) // 2) for x in (1, 0))
        assert len(walk) == m + 1 and walk[0] == walk[-1]
        for j in range(m):
            x, y = walk[j:j + 2]
            assert (x - y) % n in (1, n - 1)
            step = -1 if (x + 1) % n == y else 1
            out.extend(((x + step * i) % n, j) for i in range(n))
            assert out[-1][0] == y
    assert len(out) == n * m and len(set(out)) == n * m
    edges = cycle_edges(out)
    for (x, y), (xx, yy) in edges:
        assert ((x == xx and (y - yy) % m in (1, m - 1)) or
                (y == yy and (x - xx) % n in (1, n - 1)))
    vertical = sum(x == xx for (x, _), (xx, _) in edges)
    ratio = Fraction(vertical, n * m - vertical)
    if n % 2 == 0 and m % 2 == 1 and m - 1 > n:
        assert ratio < Fraction(2, n - 2)
    else:
        assert ratio <= Fraction(2, n - 1)
    return tuple(out), vertical


def product_lift(first, degree_first, second, degree_second):
    """Exact Hamilton lift: same parity, or the even-order factor noncomplete."""
    n, m = len(first[0][0]), len(second[0][0])
    assert n >= 3 and m >= 3
    assert 2 <= degree_first <= n - 1 and 2 <= degree_second <= m - 1
    assert (n % 2 == m % 2 or
            (n % 2 == 0 and degree_first <= n - 2) or
            (m % 2 == 0 and degree_second <= m - 2))
    low_a, vertical_a = torus_low_vertical(n, m)
    low_b, horizontal_b = torus_low_vertical(m, n)
    low_b = tuple((y, x) for x, y in low_b)
    total = n * m
    diff_a = degree_first * vertical_a - degree_second * (total - vertical_a)
    diff_b = degree_first * (total - horizontal_b) - degree_second * horizontal_b
    assert diff_a <= 0 <= diff_b
    theta = Fraction(1, 2) if diff_a == diff_b == 0 else Fraction(diff_b, diff_b - diff_a)
    h = (theta * (total - vertical_a) + (1 - theta) * horizontal_b) / total
    v = (theta * vertical_a + (1 - theta) * (total - horizontal_b)) / total
    assert degree_first * v == degree_second * h
    scale = Fraction(2, 1) / (degree_second * h)
    out = {}
    for ca, wa in first:
        for cb, wb in second:
            assert len(ca) == n and len(cb) == m
            for shape, probability in ((low_a, theta), (low_b, 1 - theta)):
                if not probability:
                    continue
                coefficient = scale * wa * wb * probability / total
                for shift_a in range(n):
                    for shift_b in range(m):
                        cycle = [(ca[(i + shift_a) % n], cb[(j + shift_b) % m])
                                 for i, j in shape]
                        add_cycle(out, cycle, coefficient)
    return tuple(out.values())


def complete_mixed_lift(n, second, degree_second):
    """Exceptional mixed parity: K_n with n even, second factor odd."""
    m = len(second[0][0])
    assert n >= 4 and n % 2 == 0 and m >= 3 and m % 2 == 1
    assert 2 <= degree_second <= m - 1

    # An odd closed walk in K_n chooses entry/exit vertices for each layer.
    # Completeness supplies a Hamilton path between any distinct pair.
    walk = [0, 1, 2, 0] + [x for _ in range((m - 3) // 2) for x in (1, 0)]
    assert len(walk) == m + 1 and walk[0] == walk[-1]
    low_vertical = []
    for j in range(m):
        start, end = walk[j:j + 2]
        assert start != end
        row = [start] + [x for x in range(n) if x not in (start, end)] + [end]
        low_vertical.extend((x, j) for x in row)
    assert len(low_vertical) == n * m and len(set(low_vertical)) == n * m

    # A torus cycle with n horizontal edges gives the opposite extreme.
    reverse_shape, horizontal_count = torus_low_vertical(m, n)
    assert horizontal_count == n
    low_horizontal = tuple((x, y) for y, x in reverse_shape)
    ha, va = Fraction(2, n), Fraction(1, n)
    hb, vb = Fraction(2, m * (n - 1)), Fraction(m - 1, m)
    diff_a, diff_b = 2 * va - degree_second * ha, 2 * vb - degree_second * hb
    assert diff_a <= 0 <= diff_b
    theta = Fraction(1, 2) if diff_a == diff_b == 0 else Fraction(diff_b, diff_b - diff_a)
    h = theta * ha + (1 - theta) * hb
    v = theta * va + (1 - theta) * vb
    assert 2 * v == degree_second * h
    out = {}
    for cycle, weight in second:
        for shape, prob in ((low_vertical, theta), (low_horizontal, 1 - theta)):
            if not prob:
                continue
            coefficient = weight * prob / (v * factorial(n) * m)
            for perm in permutations(range(n)):
                for shift in range(m):
                    lifted = [(perm[x], cycle[(y + shift) % m]) for x, y in shape]
                    add_cycle(out, lifted, coefficient)
    return tuple(out.values())


def add_prime(a, b, p):
    return tuple((x + y) % p for x, y in zip(a, b))


def scale_prime(a, k, p):
    return tuple((k * x) % p for x in a)


def span_prime(gens, p):
    dim = len(gens[0])
    span = {(0,) * dim}
    for g in gens:
        span = {add_prime(v, scale_prime(g, k, p), p)
                for v in span for k in range(p)}
    return span


@lru_cache(maxsize=None)
def prime_hamilton(p, gens):
    """Inductive exact Hamilton partition for odd-prime vector groups."""
    assert p in (3, 5, 7)  # the verifier's finite cases; the proof is general
    gens = tuple(sorted(gens))
    assert gens and len(set(gens)) == len(gens)
    assert all(any(g) and tuple((-x) % p for x in g) not in gens for g in gens)
    rank = prime_rank(gens, p)
    out = {}
    if rank == 1:
        for g in gens:
            add_cycle(out, [scale_prime(g, k, p) for k in range(p)], Fraction(1))
    else:
        coloop = next((g for g in gens
                       if prime_rank(tuple(x for x in gens if x != g), p) < rank), None)
        if coloop is None:
            for g in gens:
                smaller = tuple(x for x in gens if x != g)
                assert prime_rank(smaller, p) == rank
                for cycle, weight in prime_hamilton(p, smaller):
                    add_cycle(out, cycle, weight / (len(gens) - 1))
        else:
            smaller = tuple(x for x in gens if x != coloop)
            prior = prime_hamilton(p, smaller)
            axis_cycle = ((tuple(range(p)), Fraction(1)),)
            product = product_lift(prior, 2 * len(smaller), axis_cycle, 2)
            for cycle, weight in product:
                add_cycle(out, [add_prime(x, scale_prime(coloop, j, p), p)
                                for x, j in cycle], weight)
    result = tuple(out.values())
    vertices = span_prime(gens, p)
    expected = {edge(v, add_prime(v, g, p)) for v in vertices for g in gens}
    assert len(vertices) == p ** rank
    verify_weighted_cycles(result, vertices, expected)
    return result


def verify_torus_shapes():
    for n in range(3, 26):
        for m in range(3, 26):
            _, a = torus_low_vertical(n, m)
            _, b = torus_low_vertical(m, n)
            for d in range(2, n):
                for f in range(2, m):
                    if n % 2 != m % 2:
                        if (n % 2 == 0 and d == n - 1) or (m % 2 == 0 and f == m - 1):
                            continue  # not claimed when the even-order factor is complete
                    assert d * a <= f * (n * m - a), (n, m, d, f)
                    assert f * b <= d * (n * m - b), (n, m, d, f)
    for n, m in ((3, 3), (3, 5), (5, 3), (3, 11), (9, 3),
                 (4, 4), (4, 6), (6, 4), (4, 11), (11, 4), (6, 9), (9, 6)):
        cycle, vertical = torus_low_vertical(n, m)
        counts = Counter()
        for i in range(n):
            for j in range(m):
                shifted = [((x + i) % n, (y + j) % m) for x, y in cycle]
                counts.update(cycle_edges(shifted))
        horiz = {edge((x, y), ((x + 1) % n, y))
                 for x in range(n) for y in range(m)}
        vert = {edge((x, y), (x, (y + 1) % m))
                for x in range(n) for y in range(m)}
        assert len(horiz) == len(vert) == n * m and not horiz & vert
        assert counts == ({e: n * m - vertical for e in horiz} |
                          {e: vertical for e in vert})
    print('Generalized torus switches: all 3<=n,m<=25 and all claimed degrees; '
          'twelve explicit translated-orbit edge counts.')


def verify_product_examples():
    # K4 with a 1/2-weight Hamilton orbit, C6, K5 with two Hamilton cycles,
    # and two unequal odd cycles.  These are unrestricted simple cycles.
    k4 = (((0, 1, 2, 3), Fraction(1, 2)),
          ((0, 1, 3, 2), Fraction(1, 2)),
          ((0, 2, 1, 3), Fraction(1, 2)))
    k5 = (((0, 1, 2, 3, 4), Fraction(1)),
          ((0, 2, 4, 1, 3), Fraction(1)))
    c3 = (((0, 1, 2), Fraction(1)),)
    c4 = ((tuple(range(4)), Fraction(1)),)
    c6 = ((tuple(range(6)), Fraction(1)),)
    c11 = ((tuple(range(11)), Fraction(1)),)
    k6_minus_matching = (((5, 0, 4, 1, 3, 2), Fraction(1)),
                         ((5, 1, 0, 2, 4, 3), Fraction(1)))
    for first, d, second, f, name in ((k4, 3, c6, 2, 'K4 x C6'),
                                      (k5, 4, c3, 2, 'K5 x C3'),
                                      (c3, 2, c11, 2, 'C3 x C11'),
                                      (c4, 2, c11, 2, 'C4 x C11'),
                                      (c11, 2, k6_minus_matching, 4, 'C11 x (K6-M)')):
        va, vb = set(first[0][0]), set(second[0][0])
        ea = {e for c, _ in first for e in cycle_edges(c)}
        eb = {e for c, _ in second for e in cycle_edges(c)}
        verify_weighted_cycles(first, va, ea)
        verify_weighted_cycles(second, vb, eb)
        result = product_lift(first, d, second, f)
        vertices = {(x, y) for x in va for y in vb}
        edges = ({edge((u, y), (v, y)) for u, v in ea for y in vb} |
                 {edge((x, u), (x, v)) for u, v in eb for x in va})
        verify_weighted_cycles(result, vertices, edges)
        print(f'Exact Hamilton product {name}: {len(result)} cycles, '
              f'{len(vertices)} vertices, degree {d+f}.')


def verify_complete_mixed_examples():
    c3 = (((0, 1, 2), Fraction(1)),)
    c11 = ((tuple(range(11)), Fraction(1)),)
    k5 = (((0, 1, 2, 3, 4), Fraction(1)),
          ((0, 2, 4, 1, 3), Fraction(1)))
    _, old_vertical = torus_low_vertical(4, 11)
    assert 3 * old_vertical > 2 * (44 - old_vertical)  # old torus bound fails
    for n, second, degree, name in ((4, c11, 2, 'K4 x C11'),
                                     (4, k5, 4, 'K4 x K5'),
                                     (6, c3, 2, 'K6 x C3')):
        result = complete_mixed_lift(n, second, degree)
        vb = set(second[0][0])
        eb = {e for cycle, _ in second for e in cycle_edges(cycle)}
        vertices = {(x, y) for x in range(n) for y in vb}
        edges = ({edge((x, y), (z, y)) for x in range(n) for z in range(x + 1, n) for y in vb} |
                 {edge((x, u), (x, v)) for x in range(n) for u, v in eb})
        verify_weighted_cycles(result, vertices, edges)
        print(f'Exceptional complete-factor product {name}: {len(result)} cycles, '
              f'{len(vertices)} vertices; exact load 1.')


def verify_binary_induction():
    cases = ((2, (1, 2)), (3, (1, 2, 3)), (4, (1, 2, 3, 4, 8)),
             (4, (1, 2, 3, 4, 5, 8)), (3, tuple(range(1, 8))),
             (5, (1, 2, 3, 4, 5, 8, 16)))
    for dim, gens in cases:
        cycles = binary_hamilton(tuple(sorted(gens)))
        span, unseen, loads = span_binary(gens), set(range(1 << dim)), Counter()
        count = 0
        while unseen:
            rep = min(unseen)
            coset = {rep ^ v for v in span}
            assert coset <= unseen
            unseen -= coset
            for cycle, weight in cycles:
                translated = tuple(rep ^ v for v in cycle)
                assert set(translated) == coset
                for e in cycle_edges(translated):
                    loads[e] += weight
                count += 1
        expected = {edge(v, v ^ g) for v in range(1 << dim) for g in gens}
        assert loads == {e: Fraction(1) for e in expected}
        assert Fraction(len(span), len(gens)) > 1
        print(f'Binary full-Hamilton fractional: |V|={1 << dim}, '
              f'degree={len(gens)}, component order={len(span)}, '
              f'{count} translated cycles; exact load 1.')


def verify_prime_induction():
    cases = ((3, 2, ((1, 0), (0, 1))),
             (3, 2, ((1, 0), (0, 1), (1, 1), (1, 2))),
             (3, 3, ((1, 0, 0), (0, 1, 0), (0, 0, 1))),
             (3, 3, ((1, 0, 0), (0, 1, 0), (1, 1, 0), (0, 0, 1))),
             (5, 1, ((1,), (2,))),
             (5, 2, ((1, 0), (0, 1), (2, 0))),
             (7, 2, ((1, 0), (0, 1))))
    for p, dim, gens in cases:
        gens = tuple(sorted(gens))
        cycles = prime_hamilton(p, gens)
        span = span_prime(gens, p)
        from itertools import product
        unseen = set(product(range(p), repeat=dim))
        loads, count = Counter(), 0
        while unseen:
            rep = min(unseen)
            coset = {add_prime(rep, v, p) for v in span}
            assert coset <= unseen
            unseen -= coset
            for cycle, weight in cycles:
                translated = tuple(add_prime(rep, v, p) for v in cycle)
                assert set(translated) == coset
                for e in cycle_edges(translated):
                    loads[e] += weight
                count += 1
        all_vertices = list(product(range(p), repeat=dim))
        expected = {edge(v, add_prime(v, g, p)) for v in all_vertices for g in gens}
        assert loads == {e: Fraction(1) for e in expected}
        assert Fraction(len(span), 2 * len(gens)) > 1
        print(f'Odd-prime full-Hamilton fractional: p={p}, |V|={p**dim}, '
              f'degree={2*len(gens)}, component order={len(span)}, '
              f'{count} translated cycles; exact load 1.')


def verify_odd_prism_obstruction():
    graph = nx.cartesian_product(nx.cycle_graph(5), nx.path_graph(2))
    hamilton = [c for c in nx.simple_cycles(graph) if len(c) == 10]
    assert len(hamilton) == 5
    assert all(sum(u[0] == v[0] for u, v in cycle_edges(c)) == 2
               for c in hamilton)
    # Every exact Hamilton partition would have total coefficient 3/2,
    # so would load the five matching edges only 3 times in total, not 5.
    assert 2 * Fraction(3, 2) < 5
    squares = [[(i, 0), ((i + 1) % 5, 0), ((i + 1) % 5, 1), (i, 1)]
               for i in range(5)]
    rims = [[(i, j) for i in range(5)] for j in range(2)]
    counts = Counter(e for c in squares + rims for e in cycle_edges(c))
    assert counts == {edge(*e): 2 for e in graph.edges()}
    assert min(Fraction(len(c), 3) for c in squares + rims) == Fraction(4, 3)
    print('Odd-prism limitation: C5 x K2 has no exact Hamilton partition, '
          'but its seven ordinary cycles have exact 1/2 loads.')


# Static Hamilton-decomposition certificates on the two 32-vertex components
# for the q=16 overlapping-cell example.  No solver is imported or trusted.
SHARED_CELL_HAMILTON = (
    (
        (0, 16, 2, 26, 14, 22, 3, 27, 8, 29, 5, 19, 11, 25, 15, 23,
         1, 21, 13, 24, 12, 20, 6, 30, 10, 31, 9, 28, 4, 17, 7, 18),
        (0, 19, 7, 31, 11, 29, 9, 25, 13, 27, 15, 26, 8, 30, 12, 28,
         14, 24, 10, 18, 6, 16, 5, 17, 1, 20, 4, 22, 2, 23, 3, 21),
        (0, 22, 6, 19, 2, 18, 1, 25, 12, 31, 13, 29, 15, 28, 8, 24,
         11, 30, 14, 27, 10, 26, 9, 17, 3, 16, 4, 23, 5, 21, 7, 20),
        (0, 24, 9, 27, 11, 26, 12, 29, 14, 31, 15, 30, 13, 28, 10, 25,
         8, 16, 1, 19, 3, 18, 4, 21, 6, 23, 7, 22, 5, 20, 2, 17),
    ),
    (
        (0, 16, 4, 19, 3, 24, 5, 20, 6, 18, 2, 22, 13, 31, 14, 30,
         15, 29, 10, 26, 8, 25, 11, 28, 12, 27, 9, 17, 1, 21, 7, 23),
        (0, 17, 5, 18, 9, 25, 1, 19, 7, 16, 2, 26, 14, 28, 13, 29,
         12, 30, 10, 24, 15, 27, 11, 31, 8, 21, 4, 22, 6, 23, 3, 20),
        (0, 18, 15, 20, 4, 31, 7, 28, 8, 16, 1, 22, 14, 25, 13, 26,
         11, 19, 2, 21, 5, 29, 9, 30, 3, 17, 6, 27, 10, 23, 12, 24),
        (0, 27, 3, 18, 10, 17, 12, 20, 9, 24, 8, 19, 14, 21, 13, 16,
         11, 22, 7, 26, 1, 28, 4, 25, 2, 31, 15, 23, 5, 30, 6, 29),
    ),
)


def layer_permutation(q, rng):
    out = {}
    for layer in range(4):
        dest = list(range(layer * q, (layer + 1) * q))
        rng.shuffle(dest)
        out.update({layer * q + j: dest[j] for j in range(q)})
    return out


def verify_shared_cell_certificate():
    q, dim = 16, 6
    direction_lists = ([0, 1, 2, 3, 4, 5, 6, 8],
                       [0, 1, 2, 4, 7, 8, 11, 13])
    rng = Random(184_905)
    permutations = [layer_permutation(q, rng), layer_permutation(q, rng)]
    all_edges, cycles, cells = set(), [], []
    for kind, (directions, cert, perm) in enumerate(
            zip(direction_lists, SHARED_CELL_HAMILTON, permutations)):
        small_gens = [16 | a for a in directions]
        small_edges = {edge(v, v ^ g) for v in range(32) for g in small_gens}
        assert Counter(e for c in cert for e in cycle_edges(c)) == {e: 1 for e in small_edges}
        assert all(set(c) == set(range(32)) for c in cert)
        gen = [(32 if kind == 0 else 16) | a for a in directions]
        cell_edges = {edge(perm[v], perm[v ^ g]) for v in range(1 << dim) for g in gen}
        assert not all_edges & cell_edges
        all_edges |= cell_edges
        cells.append(cell_edges)
        for fixed in (0, 1):
            def embed(v):
                high, low = v >> 4, v & 15
                return ((32 * high + 16 * fixed + low) if kind == 0 else
                        (32 * fixed + 16 * high + low))
            cycles.extend([[perm[embed(v)] for v in c] for c in cert])
    assert Counter(e for c in cycles for e in cycle_edges(c)) == {e: 1 for e in all_edges}
    graph = nx.Graph()
    graph.add_nodes_from(range(64))
    graph.add_edges_from(all_edges)
    assert nx.is_biconnected(graph) and set(dict(graph.degree()).values()) == {16}
    assert len(all_edges) == 512 and all(Fraction(len(c), 16) == 2 for c in cycles)
    overlap = sum(graph.degree(v) - max(sum(v in e for e in es) for es in cells)
                  for v in graph)
    assert overlap == 512
    print('Two relabeled shared cells: n=64, I=512; static certificate '
          'partitions all edges into 16 actual cycles of original mass 2.')



def verify_many_overlapping_cells():
    # GF(2^5) using the primitive polynomial x^5+x^2+1.  The first 30
    # nonzero powers form six disjoint vector-space bases; the 31st is the
    # direction of the perfect matching removed from K_32.
    n, dim, polynomial = 32, 5, 0b100101
    powers, x = [], 1
    for _ in range(n - 1):
        powers.append(x)
        x <<= 1
        if x & n:
            x ^= polynomial
    assert x == 1 and len(set(powers)) == n - 1
    gens, forbidden = powers[:-1], powers[-1]
    cells = [gens[i:i + dim] for i in range(0, len(gens), dim)]
    assert len(cells) == 6 and all(len(cell) == binary_rank(cell) == dim for cell in cells)
    all_edges, cell_of = set(), {}
    for i, cell in enumerate(cells):
        es = {edge(v, v ^ g) for v in range(n) for g in cell}
        assert not es & all_edges
        all_edges |= es
        cell_of.update({e: i for e in es})
    assert all_edges == {edge(u, v) for u in range(n) for v in range(u + 1, n)
                         if (u ^ v) != forbidden}
    assert len(all_edges) == 480

    # Exact Hamilton fractional partitions of the six odd-degree cells.
    # A Gray Hamilton orbit under cyclic coordinate rotations and translations
    # covers each cell edge exactly 2n times.
    gray = [i ^ (i >> 1) for i in range(n)]
    loads = Counter()
    for cell in cells:
        local_counts = Counter()
        for shift in range(dim):
            rotated = cell[shift:] + cell[:shift]
            span = [0]
            for g in rotated:
                span += [v ^ g for v in span]
            assert len(span) == n and len(set(span)) == n
            for a in range(n):
                cycle = [a ^ span[z] for z in gray]
                assert len(set(cycle)) == n
                local_counts.update(cycle_edges(cycle))
        expected = {edge(v, v ^ g) for v in range(n) for g in cell}
        assert local_counts == {e: 2 * n for e in expected}
        for e, count in local_counts.items():
            loads[e] += Fraction(count, 2 * n)
    assert loads == {e: Fraction(1) for e in all_edges}
    assert Fraction(n, n - 2) > 1

    # Walecki cycles on K_32 minus a 1-factor.  Relabel the remaining
    # matching to the forbidden generator matching, and check every edge.
    k, modulus = n // 2, n - 1
    walecki = []
    for j in range(k - 1):
        cycle = [modulus, j]
        for t in range(1, k):
            cycle.extend(((j - t) % modulus, (j + t) % modulus))
        walecki.append(cycle)
    standard = Counter(e for c in walecki for e in cycle_edges(c))
    complete = {edge(u, v) for u in range(n) for v in range(u + 1, n)}
    leftover = sorted(complete - set(standard))
    target = sorted({edge(v, v ^ forbidden) for v in range(n)})
    assert len(leftover) == len(target) == n // 2 and max(standard.values()) == 1
    relabel = {}
    for source, dest in zip(leftover, target):
        relabel.update(zip(source, dest))
    assert len(relabel) == len(set(relabel.values())) == n
    switched = [[relabel[v] for v in c] for c in walecki]
    assert len(switched) == 15 and all(len(c) == n and len(set(c)) == n for c in switched)
    assert Counter(e for c in switched for e in cycle_edges(c)) == {e: 1 for e in all_edges}
    assert any(len({cell_of[e] for e in cycle_edges(c)}) > 1 for c in switched)

    # Each cell is odd regular, so a cell-restricted integral packing leaves
    # at least one incident edge at every vertex in each of the six cells.
    cellwise_lower = len(cells) * n // 2
    overlap = n * ((n - 2) - dim)
    assert cellwise_lower == 96 and overlap == 800
    print('Six spanning odd cells: n=32, I=800; local Hamilton fractional loads 1, '
          f'cell-restricted integral residual >=96, but {len(switched)} global '
          'Hamilton cycles cover all 480 edges.')


def main():
    verify_torus_shapes()
    verify_product_examples()
    verify_complete_mixed_examples()
    verify_binary_induction()
    verify_prime_induction()
    verify_odd_prism_obstruction()
    verify_shared_cell_certificate()
    verify_many_overlapping_cells()
    print('All fractional Hamilton/product and finite shared-cell checks passed.')


if __name__ == '__main__':
    main()
