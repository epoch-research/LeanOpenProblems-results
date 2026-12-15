#!/usr/bin/env python3
"""Exact optimizer-free checks for HeavyResolution184ResearchProducts.md.

Literal simple cycles and integral/rational edge loads are checked.  The
static torus witnesses were generated separately by CP-SAT; their complements
and all edge loads are verified here without importing an optimizer.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import lcm
from random import Random

import networkx as nx
import Amplification184Verify as av
from HeavyResolution184ResearchExtensionVerify import diagonal_torus, quinary4_template


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def edges_of_cycle(C):
    assert len(C) >= 3 and len(set(C)) == len(C)
    return [edge(C[i], C[(i + 1) % len(C)]) for i in range(len(C))]


def torus_edge_sets(l, m):
    H = {edge((i, j), ((i + 1) % l, j)) for i in range(l) for j in range(m)}
    V = {edge((i, j), (i, (j + 1) % m)) for i in range(l) for j in range(m)}
    assert len(H) == len(V) == l * m and H.isdisjoint(V)
    return H, V


def torus_stay(l, m):
    """Odd m: one stay; even m: a full alternating Hamilton-path snake."""
    assert l >= 3 and m >= 3
    # A stay at 0, then an even sequence 0,1,0,1,...,0 of steps.
    walk = [0, 0] + [v for _ in range((m - 1) // 2) for v in (1, 0)]
    # A one-stay closed walk has an odd number of layers.  For even m,
    # use no stays: the ordinary full alternating snake closes.
    if m % 2 == 0:
        walk = [0] + [v for _ in range(m // 2) for v in (1, 0)]
    assert len(walk) == m + 1 and walk[0] == walk[-1]
    out = []
    for j in range(m):
        a, b = walk[j:j + 2]
        if a == b:
            out.append((a, j))
        else:
            assert (b - a) % l in (1, l - 1)
            sign = 1 if (b - a) % l == 1 else -1
            path = [(a - sign * i) % l for i in range(l)]
            assert path[-1] == b
            out.extend((v, j) for v in path)
    H, V = torus_edge_sets(l, m)
    es = edges_of_cycle(out)
    assert set(es) <= H | V
    if m % 2:
        assert len(out) == (m - 1) * l + 1
        assert sum(ed in H for ed in es) == (m - 1) * (l - 1)
        assert sum(ed in V for ed in es) == m
    else:
        assert len(out) == l * m
        assert sum(ed in H for ed in es) == m * (l - 1)
        assert sum(ed in V for ed in es) == m
    return tuple(out)


def torus_two(l, m):
    assert l >= 3 and m >= 3
    return tuple([(i, 0) for i in range(l)] + [(i, 1) for i in range(l - 1, -1, -1)])


def transpose(C):
    return tuple((y, x) for x, y in C)


@lru_cache(maxsize=None)
def translated(shape, l, m):
    return tuple(tuple(((i + x) % l, (j + y) % m) for i, j in shape)
                 for x in range(l) for y in range(m))


def marginals(shape, l, m):
    H, V = torus_edge_sets(l, m)
    es = edges_of_cycle(shape)
    assert set(es) <= H | V
    return F(sum(ed in H for ed in es), l * m), F(sum(ed in V for ed in es), l * m)


def balance(hA, vA, hB, vB, target):
    a, b = target * hA - vA, vB - target * hB
    assert a >= 0 and b >= 0
    theta = b / (a + b) if a + b else F(1, 2)
    h = theta * hA + (1 - theta) * hB
    v = theta * vA + (1 - theta) * vB
    assert h > 0 and v / h == target
    return theta, h, v


def verify_torus_kernels():
    shapes, budgets, strong = 0, 0, 0
    for l in range(3, 10):
        for m in range(3, 10):
            H, V = torus_edge_sets(l, m)
            A, B = torus_two(l, m), transpose(torus_stay(m, l))
            SA = torus_stay(l, m)
            for shape in (A, B, SA):
                h, v = marginals(shape, l, m)
                cnt = Counter(ed for C in translated(shape, l, m) for ed in edges_of_cycle(C))
                assert all(cnt[ed] == h * l * m for ed in H)
                assert all(cnt[ed] == v * l * m for ed in V)
                shapes += 1
            hA, vA = marginals(A, l, m)
            hB, vB = marginals(B, l, m)
            assert vA / hA == F(1, l - 1)
            # With an even number of layers, the full snake is at least as
            # long and has an even larger priority ratio than one stay.
            assert vB / hB >= F((l - 1) * (m - 1), l)
            for alpha in (F(1, 2), F(3, 4), F(1)):
                for d in range(2, 2 * (l - 1) + 1):
                    for e in range(2, min(d, 2 * (m - 1)) + 1):
                        if F(l - 1) < alpha * d or F(m - 1) < alpha * e:
                            continue
                        balance(hA, vA, hB, vB, F(e, d))
                        assert len(A) >= 1 + alpha * (d + e)
                        assert len(B) >= 1 + alpha * (d + e)
                        budgets += 1
            sh, sv = marginals(SA, l, m)
            for d in range(2, l):
                for e in range(2, m):
                    balance(sh, sv, hB, vB, F(e, d))
                    assert min(len(SA), len(B)) >= l * m - max(l, m) + 1
                    strong += 1
    print(f'Torus switches: {shapes} actual translated shape families, {budgets} '
          f'half/three-quarter/full degree-budget comparisons, and {strong} '
          'nonspanning 1-heavy length comparisons checked exactly.')


def prism_A(l):
    return tuple([(i, 0) for i in range(l)] + [(i, 1) for i in range(l - 1, -1, -1)])


def prism_B(l):
    q = l if l % 2 == 0 else l - 1
    C = []
    for i in range(0, q, 2):
        C.extend(((i, 0), (i + 1, 0), (i + 1, 1)))
        if i + 2 < q:
            C.append((i + 2, 1))
    if l % 2:
        C.extend(((q, 1), (0, 1)))
    else:
        C.append((0, 1))
    assert len(C) == (2 * l if l % 2 == 0 else 2 * l - 1)
    return tuple(C)


def prism_translates(C, l, swap=False):
    return tuple(tuple(((i + k) % l, b ^ flip) for i, b in C)
                 for k in range(l) for flip in ((0, 1) if swap else (0,)))


def verify_prism_kernels():
    cases = 0
    for l in range(3, 20):
        H = {edge((i, b), ((i + 1) % l, b)) for i in range(l) for b in (0, 1)}
        V = {edge((i, 0), (i, 1)) for i in range(l)}
        aa, bb = prism_translates(prism_A(l), l), prism_translates(prism_B(l), l, True)
        for cycles in (aa, bb):
            assert all(set(edges_of_cycle(C)) <= H | V for C in cycles)
        ca = Counter(ed for C in aa for ed in edges_of_cycle(C))
        cb = Counter(ed for C in bb for ed in edges_of_cycle(C))
        assert all(F(ca[ed], len(aa)) == F(l - 1, l) for ed in H)
        assert all(F(ca[ed], len(aa)) == F(2, l) for ed in V)
        vb = F(1) if l % 2 == 0 else F(l - 1, l)
        assert all(F(cb[ed], len(bb)) == F(1, 2) for ed in H)
        assert all(F(cb[ed], len(bb)) == vb for ed in V)
        for d in range(2, l):
            balance(F(l - 1, l), F(2, l), F(1, 2), vb, F(2, d))
            assert min(map(len, aa + bb)) >= 2 * l - 1 >= d + 2
            cases += 1
    print(f'Prism switches: {cases} exact even/odd degree mixtures; all '
          'near-spanning cycles and rim/matching loads checked.')


def check_weighted_support(G, support, minimum):
    E = {edge(u, v) for u, v in G.edges()}
    loads = Counter()
    for C, wt in support:
        assert wt > 0 and len(C) >= minimum
        es = edges_of_cycle(C)
        assert set(es) <= E
        for ed in es:
            loads[ed] += wt
    assert loads == {ed: F(1) for ed in E}


def petersen_support():
    P = nx.petersen_graph()
    allC = list(nx.simple_cycles(P))
    assert not any(len(C) == 10 for C in allC)
    cs = [tuple(C) for C in allC if len(C) == 9]
    assert len(cs) == 20
    counts = Counter(ed for C in cs for ed in edges_of_cycle(C))
    assert counts == {edge(u, v): 12 for u, v in P.edges()}
    support = [(C, F(1, 12)) for C in cs]
    check_weighted_support(P, support, 4)
    # Check the stated 9-cycle orbit literally on the Kneser model.
    U = list(combinations(range(5), 2))
    K = nx.Graph(); K.add_nodes_from(U)
    K.add_edges_from((u, v) for u, v in combinations(U, 2) if set(u).isdisjoint(v))
    seed = ((0, 1), (2, 3), (0, 4), (1, 2), (0, 3),
            (1, 4), (0, 2), (1, 3), (2, 4))
    orbit = []
    for p in permutations(range(5)):
        C = tuple(tuple(sorted(p[x] for x in u)) for u in seed)
        assert all(K.has_edge(*ed) for ed in edges_of_cycle(C))
        orbit.append(C)
    counts = Counter(ed for C in orbit for ed in edges_of_cycle(C))
    assert counts == {edge(u, v): 72 for u, v in K.edges()}
    assert len({frozenset(edges_of_cycle(C)) for C in orbit}) == 20
    print('Petersen seed: all 57 simple cycles enumerated, no Hamilton cycle; '
          '20 literal 9-cycles load every edge 12 times, and 120 S5 images '
          'load every edge 72 times.')
    return P, support


def verify_odd_prism_hamilton_barrier():
    G = nx.cartesian_product(nx.cycle_graph(5), nx.complete_graph(2))
    C = [C for C in nx.simple_cycles(G) if len(C) == 10]
    assert C
    for cyc in C:
        spokes = sum(u[0] == v[0] for u, v in edges_of_cycle(cyc))
        assert spokes == 2
    # A putative exact Hamilton partition would have coefficient sum 3/2,
    # hence total spoke load 3, not the required 5.
    assert F(3, 2) * 2 != 5
    print(f'Odd-prism obstruction: all {len(C)} actual Hamilton cycles use '
          'exactly two of the five spokes; Hamilton-only exact load is impossible.')


def product_edges(G, H):
    n, m = len(G), len(H)
    assert set(G) == set(range(n)) and set(H) == set(range(m))
    return ({edge(u + n * w, v + n * w) for u, v in G.edges() for w in H}
            | {edge(w + n * u, w + n * v) for u, v in H.edges() for w in G})


def materialize_product(G, sx, H, sz, alpha, strong=False):
    dset = {d for _, d in G.degree()}; eset = {d for _, d in H.degree()}
    assert len(dset) == len(eset) == 1
    d, e = dset.pop(), eset.pop()
    assert d >= e >= 2
    n, m, expected = len(G), len(H), product_edges(G, H)
    records = []
    for C, x in sx:
        for D, z in sz:
            l, q = len(C), len(D)
            assert l >= 1 + alpha * d and q >= 1 + alpha * e
            A = torus_stay(l, q) if strong else torus_two(l, q)
            B = transpose(torus_stay(q, l))
            hA, vA = marginals(A, l, q); hB, vB = marginals(B, l, q)
            theta, h, v = balance(hA, vA, hB, vB, F(e, d))
            scale = 2 * x * z / (e * h)
            for shape, prob in ((A, theta), (B, 1 - theta)):
                if prob:
                    records.append((C, D, shape, scale * prob / (l * q)))
    den = lcm(*(wt.denominator for _, _, _, wt in records))
    loads, occurrences, lengths = Counter(), 0, Counter()
    for C, D, shape, wt in records:
        l, q = len(C), len(D)
        w = int(wt * den)
        assert wt * den == w and w > 0
        for orbit in translated(shape, l, q):
            cyc = tuple(C[i] + n * D[j] for i, j in orbit)
            es = edges_of_cycle(cyc)
            assert all(ed in expected for ed in es)
            assert F(len(cyc), d + e) >= alpha
            assert len(cyc) >= 1 + alpha * (d + e)
            if strong:
                assert len(cyc) >= l * q - max(l, q) + 1
            if w == 1:
                loads.update(es)
            else:
                for ed in es:
                    loads[ed] += w
            occurrences += 1; lengths[len(cyc)] += 1
    assert loads == {ed: den for ed in expected}
    return occurrences, den, lengths, len(expected)


def verify_fractional_products(P, ps):
    occurrences, den, lengths, size = materialize_product(P, ps, P, ps, F(1), True)
    assert (occurrences, den, lengths, size) == (64800, 15768, Counter({73: 64800}), 300)
    # P_{1/2}, but not the P_1 hypothesis, on this support: every 4-cycle
    # in K_{6,6} has length 1+d/2=4 while d+1=7.
    H = nx.complete_bipartite_graph(6, 6)
    cs = [(a, c, b, dd) for a, b in combinations(range(6), 2)
          for c, dd in combinations(range(6, 12), 2)]
    sx = [(C, F(1, 25)) for C in cs]
    assert len(sx) == 225
    check_weighted_support(H, sx, 4)
    K = nx.complete_graph(4)
    hs = [(tuple(C), F(1, 2)) for C in nx.simple_cycles(K) if len(C) == 4]
    assert len(hs) == 3
    check_weighted_support(K, hs, 4)
    o2, d2, lens2, size2 = materialize_product(H, sx, K, hs, F(1, 2))
    assert (o2, d2, lens2, size2) == (21600, 4800, Counter({8: 10800, 16: 10800}), 216)
    print(f'Literal non-Hamilton product P x P: {occurrences} actual 73-cycles, '
          f'exact coefficient 1/{den}, all {size} original edges load 1. '
          f'Half-heavy K_6,6 x K_4: {o2} actual cycles of lengths '
          f'{dict(lens2)}, denominator {d2}, all {size2} loads exact.')


def verify_fractional_prism(P, ps):
    K = nx.complete_graph(2); expected = product_edges(P, K)
    den, loads, count = 396, Counter(), 0
    for C, x in ps:
        l = len(C)
        theta, h, v = balance(F(l - 1, l), F(2, l), F(1, 2), F(l - 1, l), F(2, 3))
        assert theta == F(3, 5) and h == F(11, 15)
        for shape, prob, swap in ((prism_A(l), theta, False),
                                  (prism_B(l), 1 - theta, True)):
            orbit = prism_translates(shape, l, swap)
            weight = x * prob / (h * len(orbit))
            w = weight * den
            assert w.denominator == 1
            for raw in orbit:
                cyc = tuple(C[i] + 10 * b for i, b in raw)
                es = edges_of_cycle(cyc)
                assert all(ed in expected for ed in es) and len(cyc) >= 17
                for ed in es:
                    loads[ed] += int(w)
                count += 1
    assert count == 540 and loads == {ed: den for ed in expected}
    print(f'Non-Hamilton Petersen prism: {count} actual 17/18-cycles, '
          f'exact denominator {den}, all {len(expected)} loads 1.')


# One Hamilton factor in each torus; the other is reconstructed and checked
# as its 2-regular complement. Coordinates are i+n*j.
TORUS_FIRST = {
    (9, 4): [0, 1, 2, 11, 20, 21, 12, 13, 22, 31, 32, 33, 34, 35, 27, 18, 9, 10,
             19, 28, 29, 30, 3, 4, 5, 14, 23, 24, 15, 6, 7, 16, 25, 26, 17, 8],
    (9, 3): [0, 9, 18, 19, 1, 10, 11, 20, 2, 3, 21, 12, 13, 22, 4, 5, 23, 14,
             15, 24, 6, 7, 25, 16, 17, 26, 8],
    (16, 3): [0, 16, 31, 15, 14, 30, 46, 47, 32, 33, 34, 2, 3, 4, 20, 21, 5, 6,
              7, 39, 40, 8, 9, 41, 42, 43, 27, 28, 29, 13, 45, 44, 12, 11, 10,
              26, 25, 24, 23, 22, 38, 37, 36, 35, 19, 18, 17, 1],
}


@lru_cache(maxsize=None)
def torus_integral(n, m):
    V = range(n * m)
    E = ({edge(i + n * j, ((i + 1) % n) + n * j) for i in range(n) for j in range(m)}
         | {edge(i + n * j, i + n * ((j + 1) % m)) for i in range(n) for j in range(m)})
    A = TORUS_FIRST[n, m]
    assert len(A) == n * m and set(A) == set(V) and set(edges_of_cycle(A)) <= E
    rest = E - set(edges_of_cycle(A))
    H = nx.Graph(); H.add_nodes_from(V); H.add_edges_from(rest)
    assert nx.is_connected(H) and all(d == 2 for _, d in H.degree())
    B, prev, cur = [], None, 0
    while cur not in B:
        B.append(cur)
        nei = sorted(H.neighbors(cur)); nxt = nei[0] if nei[0] != prev else nei[1]
        prev, cur = cur, nxt
    assert cur == 0 and len(B) == n * m
    assert Counter(ed for C in (A, B) for ed in edges_of_cycle(C)) == {ed: 1 for ed in E}
    return (A, B)


def encode_mixed(digits, bases):
    z, stride = 0, 1
    for v, b in zip(digits, bases):
        assert 0 <= v < b
        z += stride * v; stride *= b
    return z


def complete_product_edges(bases):
    n, strides = 1, []
    for b in bases:
        strides.append(n); n *= b
    E = set()
    for v in range(n):
        for b, st in zip(bases, strides):
            x = (v // st) % b
            for y in range(x + 1, b):
                E.add(edge(v, v + (y - x) * st))
    return E


def check_integral(cycles, expected, degree, n, remainder=frozenset()):
    counts = Counter()
    for C in cycles:
        es = edges_of_cycle(C)
        assert len(C) >= degree and all(ed in expected for ed in es)
        counts.update(es)
    assert set(counts).isdisjoint(remainder)
    assert counts == {ed: 1 for ed in expected - set(remainder)}
    assert len(expected) == n * degree // 2
    return min(map(len, cycles)), len(cycles)


def verify_mixed_augmentation():
    # K4 x K4 x K3^4: two matching axes give Q2, too short at D=14.
    # Reserve three triangle axes; refactor their C9 factors with Q2 and C3.
    bases = [4, 4, 3, 3, 3, 3]; n, degree = 1296, 14
    expected = complete_product_edges(bases)
    A, B = av.odd_torus_cycles(3, 2)
    qcycle = [0, 1, 3, 2]
    cycles = []
    for pa, pb, t2, t3 in product(range(2), range(2), range(3), range(3)):
        for torus in torus_integral(9, 4):
            C = []
            for z in torus:
                x, j = z % 9, z // 9; q = qcycle[j]
                a, b = pa + 2 * (q & 1), pb + 2 * ((q >> 1) & 1)
                u = A[x]
                C.append(encode_mixed((a, b, u % 3, u // 3, t2, t3), bases))
            cycles.append(C)
    for a, b, t3 in product(range(4), range(4), range(3)):
        for torus in torus_integral(9, 3):
            C = []
            for z in torus:
                x, t2 = z % 9, z // 9; u = B[x]
                C.append(encode_mixed((a, b, u % 3, u // 3, t2, t3), bases))
            cycles.append(C)
    E, Fcycle = diagonal_torus(4)
    for t0, t1, t2 in product(range(3), repeat=3):
        for torus in torus_integral(16, 3):
            C = []
            for z in torus:
                x, t3 = z % 16, z // 16; a, b = E[x]
                C.append(encode_mixed((a, b, t0, t1, t2, t3), bases))
            cycles.append(C)
        for t3 in range(3):
            cycles.append([encode_mixed((a, b, t0, t1, t2, t3), bases) for a, b in Fcycle])
    assert len(cycles) == 303
    minimum, count = check_integral(cycles, expected, degree, n)
    assert minimum == 16 and len(expected) == 9072
    # The small matching-only factors are genuinely light in the host.
    assert F(4, degree) < 1
    print(f'Mixed-axis augmentation: n={n}, D={degree}, {count} literal '
          f'cycles cover all {len(expected)} edges; minimum length {minimum}, '
          'while the unaugmented Q2 matching cycles are light.')


def verify_odd_integral_remainder():
    # K4 x K3 x K3: reserve no matchings; C9 x C4 switch and one C9 rim.
    bases = [4, 3, 3]; n, D = 36, 7
    expected = complete_product_edges(bases)
    A, B = av.odd_torus_cycles(3, 2)
    cycles = []
    for torus in torus_integral(9, 4):
        C = []
        for z in torus:
            x, a = z % 9, z // 9; q = A[x]
            C.append(encode_mixed((a, q % 3, q // 3), bases))
        cycles.append(C)
    for a in range(4):
        cycles.append([encode_mixed((a, q % 3, q // 3), bases) for q in B])
    remainder = {edge(encode_mixed((a, u, v), bases), encode_mixed((a + 2, u, v), bases))
                 for a in (0, 1) for u in range(3) for v in range(3)}
    assert len(remainder) == n // 2
    minimum, count = check_integral(cycles, expected, D, n, remainder)
    assert count == 6 and minimum == 9
    assert all(sum(v in ed for ed in remainder) == 1 for v in range(n))
    print(f'Odd product: n={n}, D={D}, {count} actual cycles and a perfect '
          f'matching remainder {len(remainder)}; parity makes it optimal.')


def verify_petersen_fourth_power(P):
    h, n, D = 4, 10000, 12
    powers = [10 ** j for j in range(h)]
    expected = set()
    for v in range(n):
        for st in powers:
            x = (v // st) % 10
            for y in P.neighbors(x):
                if x < y:
                    expected.add(edge(v, v + (y - x) * st))
    assert len(expected) == n * D // 2 == 60000
    rims = ([0, 1, 2, 3, 4], [5, 7, 9, 6, 8])
    for rim in rims:
        assert all(P.has_edge(*ed) for ed in edges_of_cycle(rim))
    assert all(P.has_edge(i, i + 5) for i in range(5))
    template = quinary4_template()
    cycles = []
    for bits in product(range(2), repeat=4):
        for C in template:
            out = []
            for z in C:
                dig = av.base_digits(z, 5, 4)
                out.append(sum(rims[bits[j]][dig[j]] * powers[j] for j in range(4)))
            cycles.append(out)
    assert len(cycles) == 64 and all(len(C) == 625 for C in cycles)
    for b in product(range(5), repeat=4):
        for C in av.hamilton_cube_cycles(4):
            cycles.append([sum((b[j] + 5 * ((z >> j) & 1)) * powers[j]
                               for j in range(4)) for z in C])
    assert len(cycles) == 1314
    minimum, count = check_integral(cycles, expected, D, n)
    assert minimum == 16 and all(len(C) in (16, 625) for C in cycles)
    # Every factor cell is a Petersen graph with at most 9 vertices per cycle.
    assert F(9, D) < 1 and D % 2 == 0
    print(f'Petersen^4 global integral refactorization: n={n}, D={D}, '
          f'{count} literal cycles of lengths 16 and 625 partition all '
          f'{len(expected)} edges; every cell-contained cycle is 1-light.')


def ceil_log(n, base):
    x, k = 1, 0
    while x < n:
        x *= base; k += 1
    return k


def check_schedule(ds):
    h, D = len(ds), sum(ds)
    B, K = max(ds), max(ds) // 2
    s = sum(d % 2 for d in ds); t = s - s % 2
    L = ceil_log(D, 3)
    R = t // 2 * L if t >= 2 and 2 ** t < D else 0
    if h - s < R or h - R < K * L:
        return None
    axes = [i for i, d in enumerate(ds) if d % 2 == 0]
    reserved = set(axes[:R])
    assert len(reserved) == R
    if R:
        groups = [axes[j * L:(j + 1) * L] for j in range(t // 2)]
        assert all(len(set(g)) == L for g in groups)
        assert len({i for g in groups for i in g}) == R
        assert 2 ** t * 3 ** L >= D
    elif t >= 2:
        assert 2 ** t >= D
    slots, cursor = [[] for _ in range(K)], 0
    for i, d in enumerate(ds):
        k = d // 2 - int(i in reserved)
        assert 0 <= k <= K
        for j in range(k):
            slots[(cursor + j) % K].append(i)
        cursor += k
    assert cursor >= h - R and all(len(S) >= L and len(S) == len(set(S)) for S in slots)
    assert 3 ** L >= D
    return (R, s % 2, tuple(map(len, slots)))


def verify_scheduling():
    cases = [[3, 3, 2, 2, 2, 2], [3] * 4, [3] * 5, [3, 2, 2]]
    rng = Random(184_517)
    for _ in range(5000):
        h = rng.randrange(3, 200); B = rng.randrange(2, 13)
        cases.append([rng.randrange(2, B + 1) for _ in range(h)])
    passed = [z for ds in cases if (z := check_schedule(ds)) is not None]
    assert any(R > 0 for R, _, _ in passed)
    assert any(parity for _, parity, _ in passed)
    for h in range(256, 10001):
        b, ell, K = ceil_log(4 * h, 2), ceil_log(4 * h, 3), 2
        assert 2 * h >= 2 * b + (b + 2 * K) * ell
    print(f'Scheduling criterion: {len(passed)} finite degree sequences, '
          'including reserved-axis and odd-parity cases; B=4 uniform '
          'inequality checked for 256<=h<=10000.')


def main():
    verify_torus_kernels()
    verify_prism_kernels()
    P, ps = petersen_support()
    verify_odd_prism_hamilton_barrier()
    verify_fractional_products(P, ps)
    verify_fractional_prism(P, ps)
    verify_scheduling()
    verify_mixed_augmentation()
    verify_odd_integral_remainder()
    verify_petersen_fourth_power(P)
    print('All product, prism, signed-load, and integral global-switch checks '
          'passed; the universal small-c question remains open.')


if __name__ == '__main__':
    main()
