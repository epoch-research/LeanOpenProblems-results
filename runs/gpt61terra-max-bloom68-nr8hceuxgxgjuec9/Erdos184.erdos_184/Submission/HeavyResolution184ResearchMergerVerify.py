#!/usr/bin/env python3
"""Exact optimizer-free checks for HeavyResolution184ResearchMerger.md.

Finite checks only falsify assumptions; the manuscript contains the proofs
and explicitly leaves the general merger and universal packing questions open.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations
from math import factorial
import networkx as nx


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def cycle_edges(C):
    assert len(C) >= 3 and len(set(C)) == len(C)
    return [edge(C[i], C[(i + 1) % len(C)]) for i in range(len(C))]


def mass(G, C):
    return sum((F(1, G.degree(v)) for v in C), F())


def all_cycles(G):
    cycles = []
    for C in nx.simple_cycles(G):
        es = frozenset(cycle_edges(C))
        assert all(G.has_edge(*ed) for ed in es)
        cycles.append((tuple(C), es))
    assert len({es for _, es in cycles}) == len(cycles)
    return cycles


def verify_merger_graph(G):
    assert nx.is_biconnected(G)
    records = all_cycles(G)
    counts = Counter()
    checked = 0
    for ia, ib in combinations_with_replacement(range(len(records)), 2):
        A, EA = records[ia]
        B, EB = records[ib]
        q = len(set(A) & set(B))
        if ia != ib and q > 2:
            continue
        counts[q if ia != ib else 'same'] += 1
        # All lengths are supported on their respective reference cycles.
        # This is the hardest direction for a nonnegative merger check.
        sa, sb = sorted(EA), sorted(EB)
        common = sorted(EA & EB)
        cases = [
            ({ed: 1 for ed in EA}, {ed: 1 for ed in EB}),
            ({sa[0]: 1}, {sb[-1]: 1}),
            ({ed: (3 * ed[0] + 7 * ed[1] + ia) % 5 for ed in EA},
             {ed: (11 * ed[0] + 2 * ed[1] + ib + 1) % 7 for ed in EB}),
        ]
        if common:
            cases.append(({common[0]: 1}, {common[0]: 1}))
        for u, v in cases:
            wa, wb = sum(u.get(ed, 0) for ed in EA), sum(v.get(ed, 0) for ed in EB)
            witness = [C for C, EC in records
                       if 2 * sum(u.get(ed, 0) for ed in EC) >= wa
                       and 2 * sum(v.get(ed, 0) for ed in EC) >= wb]
            assert witness
            checked += 1
    return counts, checked


def verify_small_intersections():
    counts = Counter()
    graphs = checks = 0
    for n in range(3, 6):
        possible = list(combinations(range(n), 2))
        for mask in range(1 << len(possible)):
            G = nx.Graph()
            G.add_nodes_from(range(n))
            G.add_edges_from(ed for i, ed in enumerate(possible) if mask >> i & 1)
            if not nx.is_biconnected(G):
                continue
            cc, tested = verify_merger_graph(G)
            counts.update(cc); checks += tested; graphs += 1
    # Two disjoint reference triangles in one 2-connected graph.
    G = nx.Graph()
    G.add_edges_from([(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3),
                      (0, 3), (1, 4)])
    cc, tested = verify_merger_graph(G)
    counts.update(cc); checks += tested; graphs += 1
    assert all(counts[k] > 0 for k in (0, 1, 2, 'same'))
    print(f'Two-cycle half-merger: {graphs} actual 2-connected graphs; '
          f'{checks} exact weight comparisons, pair intersection counts={dict(counts)}.')


def verify_cover_dual_comparison():
    c = F(1, 10)
    G = nx.Graph()
    G.add_nodes_from(range(10))
    C5, C3 = [0, 1, 2, 3, 4], [5, 6, 7]
    five, tri = cycle_edges(C5), cycle_edges(C3)
    G.add_edges_from(five + tri + [(7, 8)])
    E = {edge(u, v) for u, v in G.edges()}
    y = dict.fromkeys(E, F())
    y[five[0]] = 1
    for ed in five[1:]:
        y[ed] = F(-1, 4)
    y[edge(5, 6)] = 1
    y[edge(5, 7)] = -1
    y[edge(7, 8)] = 1
    cycles = all_cycles(G)
    assert {frozenset(five), frozenset(tri)} == {es for _, es in cycles}
    assert all(mass(G, C) >= c and sum(y[ed] for ed in es) <= 0 for C, es in cycles)
    # Packing these two cycles leaves only the bridge.  Its dual has the
    # same value, certifying optimality without an optimizer.
    primal_load = Counter(five + tri)
    z = {ed: 1 - primal_load[ed] for ed in E}
    assert all(v >= 0 for v in z.values()) and sum(z.values()) == sum(y.values()) == 1
    R = {ed for ed in E if y[ed] == 1}
    T = max(sum(max(-y[ed], 0) for ed in es) for _, es in cycles)
    cover_load = Counter(five + tri + [edge(7, 8)])
    assert all(cover_load[ed] >= 1 for ed in E)
    cover_cost = 3
    assert T == 1 and len(R) == cover_cost * max(1, T) == 3
    assert sum(z.values()) <= len(R)
    # Weak entries of order 1/n, but with constant >1: the whole odd
    # cycle is a zero-deficit primal, and the signed dual has objective 0.
    q, k = 101, 3
    H = nx.cycle_graph(q)
    C = list(range(q))
    es = cycle_edges(C)
    y = {ed: (F(1) if i < k else -F(k, q-k)) for i, ed in enumerate(es)}
    assert sum(y.values(), F()) == 0 and mass(H, C) >= c
    assert len({ed for ed in es if y[ed] == 1}) == k
    assert all(-y[ed] <= F(4, q) for ed in es if y[ed] < 0)
    T = sum(max(-y[ed], 0) for ed in es)
    assert T == k and len({ed for ed in es if y[ed] == 1}) == max(1, T)
    qv = {v: max([F(0)] + [max(-y[ed], 0) for ed in es if v in ed]) for v in H}
    assert sum(qv.values(), F()) <= 4
    # A different optimal dual on the same type of even host can have
    # arbitrarily large T, while the zero dual is also optimal.
    for kk in range(2, 101):
        n = 3 * kk
        cyc = nx.cycle_graph(n)
        C = list(range(n))
        es = cycle_edges(C)
        z = {ed: (F(1) if i < kk else F(-1, 2)) for i, ed in enumerate(es)}
        assert mass(cyc, C) >= c and sum(z.values(), F()) == 0
        assert sum(max(-z[ed], 0) for ed in es) == kk
        assert all(v <= 1 for v in z.values())  # the full cycle certifies p=0
    print('Cover/optimal-dual comparison: exact bridge primal/dual and cover '
          'certificate, plus a 101-cycle with 3 saturated edges and O(1/n) '
          'negative entries; both mark bounds are attained. 99 optimal-dual '
          'cycle examples with unbounded T also checked.')


def walecki_odd(n):
    assert n >= 3 and n % 2 == 1
    h, mod, inf = (n - 1) // 2, n - 1, n - 1
    cycles = []
    for j in range(h):
        C = [inf, j]
        for d in range(1, h):
            C += [(j - d) % mod, (j + d) % mod]
        C += [(j - h) % mod]
        cycles.append(C)
    assert Counter(ed for C in cycles for ed in cycle_edges(C)) == Counter(
        {ed: 1 for ed in combinations(range(n), 2)})
    return cycles


def verify_ring_cliques():
    c = F(1, 10)
    results = []
    for D in (32, 34, 40, 50):
        m = -(-4 * c.numerator * D // c.denominator)
        assert D % 2 == 0 and F(3, D) < c and m >= 3
        G = nx.Graph()
        cells = []
        for i in range(m):
            private = list(range(m + i * (D - 1), m + (i + 1) * (D - 1)))
            cell = [i, (i + 1) % m] + private
            cells.append(cell)
            G.add_edges_from(combinations(cell, 2))
        assert len(G) == m * D and G.number_of_edges() == m * D * (D + 1) // 2
        assert nx.is_biconnected(G)
        assert all(G.degree(v) == (2 * D if v < m else D) for v in G)
        assert all(d % 2 == 0 for _, d in G.degree())
        anchor = list(range(m))
        assert all(G.has_edge(*ed) for ed in cycle_edges(anchor))
        assert mass(G, anchor) == F(m, 2 * D) >= 2 * c
        # Every vertex and edge has an actual original-light triangle in its
        # cell, so no vertex or edge is an anchor of all-heavy cycles.
        triangle_checks = 0
        for cell in cells:
            for u, v in combinations(cell, 2):
                w = next(x for x in cell if x != u and x != v)
                C = [u, v, w]
                assert all(G.has_edge(*ed) for ed in cycle_edges(C)) and mass(G, C) < c
                triangle_checks += 1
        assert triangle_checks == G.number_of_edges()
        # Literal Walecki Hamilton factors on every clique use the original
        # anchor degrees 2D and private degrees D: their mass is exactly 1.
        base = walecki_odd(D + 1)
        cycles = [[cell[v] for v in C] for cell in cells for C in base]
        loads = Counter(ed for C in cycles for ed in cycle_edges(C))
        assert loads == Counter({edge(u, v): 1 for u, v in G.edges()})
        assert all(mass(G, C) == 1 for C in cycles)
        # Independent literal mixed-cell cycles: choose either the direct
        # anchor edge or a path through private vertices in each cell.
        for seed in range(12):
            C = []
            for i, cell in enumerate(cells):
                C.append(i)
                take = (17 * i + 13 * seed) % 4
                C.extend(cell[2:2 + take])
            assert all(G.has_edge(*ed) for ed in cycle_edges(C))
            assert mass(G, C) >= mass(G, anchor) >= 2 * c
        results.append((D, m, len(G), G.number_of_edges(), len(cycles)))
    print('Overlapping clique rings (D,m,n,edges,1-heavy cycles): '
          f'{results}; all original degrees, light-triangle obstructions, '
          'literal full loads, and mixed-cycle samples checked.')


def subdivided_core():
    A0, B0 = [0, 1, 2, 3], [1, 3, 0, 2]
    G = nx.Graph()
    mids = []
    for j, seq in enumerate((A0, B0)):
        row = []
        for i in range(4):
            w = 4 + 4 * j + i
            row.append(w)
            G.add_edges_from([(seq[i], w), (w, seq[(i + 1) % 4])])
        mids.append(row)
    def expanded(seq, row):
        return [v for i in range(4) for v in (seq[i], row[i])]
    return G, expanded(A0, mids[0]), expanded(B0, mids[1]), A0, mids


def verify_one_third_barrier():
    results = []
    for alpha in (F(1, 2), F(2, 5), F(3, 8), F(17, 50)):
        D = 8
        while F(D + 14, 3 * D + 10) >= alpha:
            D += 2
        core, A, B, A0, mids = subdivided_core()
        assert nx.is_biconnected(core) and len(core) == 12
        low = set(mids[1][1:])
        high = set(core) - low
        assert len(low) == 3 and len(high) == 9
        ell = {edge(A0[i], mids[0][i]): 1 for i in (0, 1, 3)}
        G = core.copy()
        triangles = []
        nxt = 12
        for v in sorted(high):
            count = (D - G.degree(v)) // 2
            assert count >= 0 and G.degree(v) + 2 * count == D
            for _ in range(count):
                u, w = nxt, nxt + 1
                nxt += 2
                G.add_edges_from([(v, u), (u, w), (w, v)])
                triangles.append([v, u, w])
        assert len(G) == 9 * D - 14 and nx.is_connected(G)

        assert all(G.degree(v) == D for v in high)
        assert all(G.degree(v) == 2 for v in set(G) - high)
        assert all(d % 2 == 0 for _, d in G.degree())
        blocks = [frozenset(X) for X in nx.biconnected_components(G)]
        assert blocks.count(frozenset(core)) == 1
        assert Counter(blocks) == Counter([frozenset(core)] + list(map(frozenset, triangles)))
        assert sum(ell.get(ed, 0) for ed in cycle_edges(A)) == 3
        WB = mass(G, B)
        assert WB == F(3, 2) + F(5, D)
        signatures = all_cycles(core)
        assert len(signatures) == 19
        best = F()
        for C, es in signatures:
            le = sum(ell.get(ed, 0) for ed in es)
            if le >= 2:
                assert len(set(C) & low) <= 1
                assert mass(G, C) <= F(1, 2) + F(7, D)
            best = max(best, min(F(le, 3), mass(G, C) / WB))
        for C in triangles:
            assert all(G.has_edge(*ed) for ed in cycle_edges(C))
            assert sum(ell.get(ed, 0) for ed in cycle_edges(C)) == 0
            assert mass(G, C) > 0
        witness = [0, mids[0][0], 1, mids[0][1], 2, mids[0][2], 3, mids[1][1]]
        assert sum(ell.get(ed, 0) for ed in cycle_edges(witness)) == 2
        assert mass(G, witness) == F(1, 2) + F(7, D)
        assert best == F(D + 14, 3 * D + 10) < alpha
        results.append((str(alpha), D, len(G), str(best), len(triangles)))
    assert results[-1][:4] == ('17/50', 532, 4774, '273/803')
    print('One-third merger barrier (alpha,D,n,exact maximum,private triangles): '
          f'{results}; every simple core cycle and every private triangle checked.')


def verify_three_arc_barrier():
    n = 6
    seqs = [list(range(n)), [5, 2, 4, 0, 3, 1]]
    G = nx.Graph()
    paths = []
    for color, seq in enumerate(seqs):
        row = []
        for i in range(n):
            w = n + color * n + i
            P = frozenset((edge(seq[i], w), edge(w, seq[(i + 1) % n])))
            row.append(P)
            G.add_edges_from(P)
        paths.append(row)
    assert len(G) == 18 and nx.is_biconnected(G)
    arcs = [[paths[color][i] | paths[color][i + 1] for i in (0, 2, 4)]
            for color in (0, 1)]
    shared = [[2, 0, 1], [2, 3, 3], [5, 0, 5]]
    for i, j in ((i, j) for i in range(3) for j in range(3)):
        aa = [seqs[0][(2 * i + k) % n] for k in range(3)]
        bb = [seqs[1][(2 * j + k) % n] for k in range(3)]
        assert shared[i][j] in set(aa) & set(bb)
        assert shared[i][j] == aa[1] or shared[i][j] == bb[1]
    records = all_cycles(G)
    assert len(records) == 63
    witness = None
    for C, es in records:
        assert all(not (aa <= es and bb <= es) for aa in arcs[0] for bb in arcs[1])
        red = tuple(i for i, P in enumerate(paths[0]) if P <= es)
        blue = tuple(i for i, P in enumerate(paths[1]) if P <= es)
        if len(red) >= 2 and len(blue) >= 2:
            witness = (red, blue, C)
    assert witness is not None
    print(f'Three-arc shortcut: all {len(records)} actual cycles checked, '
          f'no full red/blue arc pair; a one-third/one-third witness has '
          f'path-index sets {witness[0]}, {witness[1]}.')


def verify_balanced_external_routes():
    """Literal route/core-cycle averaging, including cuts and weak credits."""
    results = []
    for a in (4, 6):
        b, n, D, k = 6 * a + 1, 7 * a + 1, 7 * a, a // 2
        A, B = list(range(a)), list(range(a, n))
        G = nx.complete_graph(n)
        assert all(G.degree(v) == D and D % 2 == 0 for v in G)
        c, core_mass, t = F(1, 5), sum((F(1, D) for _ in A), F()), F(1, a - 1)
        assert core_mass == F(1, 7) < c
        assert t * (a - 1) == 1 and t * a * (a - 1) / 2 == k
        paths = [[B[v] for v in C] for C in walecki_odd(b)[:k]]
        assert all(len(P) == b and set(P) == set(B) for P in paths)
        internal = Counter(edge(P[i], P[i + 1]) for P in paths for i in range(b - 1))
        assert all(q == 1 for q in internal.values())
        assert all(core_mass + sum((F(1, G.degree(v)) for v in P), F()) >= c
                   for P in paths)
        # Every outside vertex is shared by all k paths; only edge loads,
        # not vertex-disjointness or independent cell decompositions, matter.
        assert all(sum(v in P for P in paths) == k for v in B)
        endpoint_frequency = Counter(v for P in paths for v in (P[0], P[-1]))
        route_counts, pair_counts, cycle_counts = Counter(), Counter(), Counter()
        occurrences = 0
        core_edges = {edge(u, v) for u, v in combinations(A, 2)}
        cross_edges = {edge(u, v) for u in A for v in B}
        all_edges = {edge(u, v) for u, v in G.edges()}
        assert len(all_edges) == n * D // 2
        y = {ed: (F(1, a * a) if ed in core_edges else
                  -F(a - 1, 2 * a * a) if ed in cross_edges else F())
             for ed in all_edges}
        assert all(value <= 1 for value in y.values())
        for P in paths:
            for u in A:
                for v in A:
                    if u == v:
                        continue
                    route = [u] + P + [v]
                    assert len(set(route)) == len(route)
                    assert all(x in B for x in route[1:-1])
                    route_edges = [edge(route[i], route[i + 1])
                                   for i in range(len(route) - 1)]
                    assert not (set(route_edges) & core_edges)
                    route_counts.update(route_edges)
                    pair_counts[edge(u, v)] += 1
                    remaining = [x for x in A if x not in (u, v)]
                    for perm in permutations(remaining):
                        C = route + list(perm)
                        es = cycle_edges(C)
                        assert len(C) == n and set(C) == set(G)
                        assert all(ed in all_edges for ed in es)
                        assert mass(G, C) == F(n, D) >= c
                        assert sum((y[ed] for ed in es), F()) == 0
                        # Homogeneous feasibility: y<=1 is not needed by (8a).
                        assert sum((2 * a * a * y[ed] for ed in es), F()) == 0
                        cycle_counts.update(es)
                        occurrences += 1
        assert occurrences == k * factorial(a)
        route_den, cycle_den = a * (a - 1), factorial(a)
        assert all(F(pair_counts[ed], route_den) == t for ed in core_edges)
        loads = {ed: F(route_counts[ed], route_den) for ed in all_edges}
        assert all(0 <= load <= 1 for load in loads.values())
        assert all(loads[ed] == 1 for ed in internal)
        assert all(loads[edge(u, v)] == F(endpoint_frequency[v], a) <= F(1, 2)
                   for u in A for v in B)
        assert all(F(cycle_counts[ed], cycle_den) ==
                   (1 if ed in core_edges else loads[ed]) for ed in all_edges)
        YA = sum((y[ed] for ed in core_edges), F())
        outside_signed = sum((loads[ed] * y[ed] for ed in all_edges - core_edges), F())
        outside_positive = sum((loads[ed] * max(y[ed], 0)
                                for ed in all_edges - core_edges), F())
        outside_negative = sum((loads[ed] * max(-y[ed], 0)
                                for ed in all_edges - core_edges), F())
        assert YA == F(a - 1, 2 * a)
        assert YA + outside_signed == 0
        assert YA + outside_positive == outside_negative
        assert sum(y.values(), F()) == (1 - b) * YA < 0
        # All possible mixed-cycle color-run signatures satisfy dual
        # feasibility; core-only cycles are light and outside-only have y=0.
        signatures = 0
        for aa in range(1, a + 1):
            assert F(aa, D) <= core_mass < c
            for bb in range(1, b + 1):
                if aa + bb < 3:
                    continue
                for runs in range(1, min(aa, bb) + 1):
                    signed = F(aa - runs, a * a) - F(runs * (a - 1), a * a)
                    assert signed <= 0
                    signatures += 1
        # The same homogeneous constraints hold after scaling core y to 2.
        assert max(2 * a * a * y[ed] for ed in core_edges) == 2 > 1
        # Check every possible core/outside cut cardinality, both by its
        # formula and by the literal edge boundary in H=G-E(G[A]).
        external = all_edges - core_edges
        cuts = 0
        for s in range(a + 1):
            for z in range(b + 1):
                U = set(A[:s]) | set(B[:z])
                boundary = sum((u in U) != (v in U) for u, v in external)
                assert boundary == s * (b - z) + (a - s) * z + z * (b - z)
                assert t * s * (a - s) <= boundary
                cuts += 1
        assert k * max(c - core_mass, 0) <= F(b, 2)
        # Full unrestricted integral 1-heavy partition: this is not a deficit.
        hamiltons = walecki_odd(n)
        assert all(mass(G, C) == F(n, D) >= 1 for C in hamiltons)
        assert Counter(ed for C in hamiltons for ed in cycle_edges(C)) == Counter(
            {ed: 1 for ed in all_edges})
        results.append((a, n, occurrences, cuts, signatures, str(YA)))
    print('Balanced overlapping routes (a,n,actual Hamilton occurrences,cut sizes,'
          f'mixed signatures,exact credit): {results}; all route/core loads, '
          'weak-dual equalities, original masses, and full partitions checked.')


def main():
    verify_small_intersections()
    verify_cover_dual_comparison()
    verify_ring_cliques()
    verify_one_third_barrier()
    verify_three_arc_barrier()
    verify_balanced_external_routes()
    print('All merger, cover, external-route, and original-degree checks passed; '
          'no general positive merger constant or universal small-c theorem '
          'is asserted.')


if __name__ == '__main__':
    main()
