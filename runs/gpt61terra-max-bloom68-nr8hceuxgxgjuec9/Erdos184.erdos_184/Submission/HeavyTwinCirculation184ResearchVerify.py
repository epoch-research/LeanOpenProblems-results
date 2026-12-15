#!/usr/bin/env python3
"""Non-exhaustive exact checks for HeavyTwinCirculation184Research.md.

Only Python's standard library is required. These finite checks do not prove
or independently implement the colored detachment / flow theorems.
"""
from collections import Counter
from fractions import Fraction
import random


def edge(u, v):
    assert u != v
    return frozenset((u, v))


def twin_graph(sizes, links, clique=()):
    clique = set(clique)
    vertices = [(i, j) for i, size in enumerate(sizes) for j in range(size)]
    allowed = {frozenset(x) for x in links}
    edges = set()
    for i, u in enumerate(vertices):
        for v in vertices[i + 1:]:
            if (u[0] == v[0] and u[0] in clique) or (
                u[0] != v[0] and frozenset((u[0], v[0])) in allowed
            ):
                edges.add(edge(u, v))
    degrees = {u: 0 for u in vertices}
    for e in edges:
        u, v = tuple(e)
        degrees[u] += 1
        degrees[v] += 1
    return vertices, edges, degrees


def check_partition(vertices, edges, degrees, cycles, expected_weight):
    used = set()
    n = len(vertices)
    for cyc in cycles:
        assert len(cyc) == n and set(cyc) == set(vertices)
        assert len(set(cyc)) == len(cyc)
        ce = {edge(cyc[i], cyc[(i + 1) % n]) for i in range(n)}
        assert len(ce) == n and ce <= edges and not (used & ce)
        assert sum((Fraction(1, degrees[v]) for v in cyc), Fraction()) == expected_weight
        used.update(ce)
    assert used == edges


def check_c8():
    sizes = (4, 4, 2, 2, 4, 4, 2, 2)
    links = [(i, (i + 1) % 8) for i in range(8)]
    vertices, edges, degrees = twin_graph(sizes, links)
    texts = [
        '00 13 03 71 02 11 01 70 60 50 61 53 41 52 40 51 42 30 43 31 20 10 21 12',
        '00 70 03 11 20 12 01 71 61 52 43 51 60 53 40 50 42 31 41 30 21 13 02 10',
        '00 11 21 31 40 30 20 13 01 10 03 12 02 70 61 51 41 50 43 53 42 52 60 71',
    ]
    cycles = [[(int(t[0]), int(t[1])) for t in s.split()] for s in texts]
    assert set(degrees.values()) == {6} and len(edges) == 72
    products = [sizes[u] * sizes[v] for u, v in links]
    assert set(products) == {4, 8, 16}
    assert all(p % 3 for p in products)  # no interface is divisible by q=3
    assert sum(p < 6 for p in products) == 2  # removing two C8 edges disconnects it
    check_partition(vertices, edges, degrees, cycles, Fraction(4))


def check_mixed_join():
    sizes = (3, 4, 3)  # P, B, Q
    vertices, edges, degrees = twin_graph(sizes, [(0, 1), (1, 2)], {0, 2})
    words = [
        'b1 q0 b0 p2 p1 b2 q1 q2 b3 p0',
        'b1 q1 b3 p1 b0 q2 q0 b2 p0 p2',
        'p0 p1 b1 q2 b2 p2 b3 q0 q1 b0',
    ]
    translate = {'p': 0, 'b': 1, 'q': 2}
    cycles = [[(translate[t[0]], int(t[1:])) for t in s.split()] for s in words]
    assert set(degrees.values()) == {6} and len(edges) == 30
    check_partition(vertices, edges, degrees, cycles, Fraction(5, 3))
    for a in range(1, 101):
        n, d, q = 3 * a + 1, 2 * a, a
        assert (a - 1) + (a + 1) == 2 * a  # clique vertex degree
        assert a + a == 2 * a                # independent vertex degree
        assert a * (a + 1) >= d              # thick spanning tree
        assert q * n == a * (3 * a + 1)      # all edges via Hamilton cycles
        assert Fraction(n, d) > 1


def lift_euler(sizes, directed):
    """Construct a directed Euler tour then give every occurrence a fresh clone."""
    out = {u: [] for u in range(len(sizes))}
    for (u, v), multiplicity in sorted(directed.items()):
        assert multiplicity >= 0 and isinstance(multiplicity, int)
        out[u].extend([v] * multiplicity)
    indeg = Counter()
    outdeg = Counter()
    for (u, v), m in directed.items():
        outdeg[u] += m
        indeg[v] += m
    assert all(indeg[v] == outdeg[v] <= sizes[v] for v in out)
    start = next(v for v in out if outdeg[v])
    stack, reversed_tour = [start], []
    while stack:
        v = stack[-1]
        if out[v]:
            stack.append(out[v].pop())
        else:
            reversed_tour.append(stack.pop())
    tour = list(reversed(reversed_tour))
    assert tour[0] == tour[-1] and len(tour) == sum(outdeg.values()) + 1
    counts = Counter()
    cycle = []
    for v in tour[:-1]:
        cycle.append((v, counts[v]))
        counts[v] += 1
    assert all(counts[v] == outdeg[v] for v in out)
    assert len(cycle) >= 3 and len(set(cycle)) == len(cycle)
    return cycle


def check_nonregular_integral():
    """Check four explicit 1-heavy cycles and the role/slot counts."""
    sizes = (2, 2, 6)
    base_edges = [(0, 1), (0, 2), (1, 2)]
    vertices, edges, degrees = twin_graph(sizes, base_edges)
    assert len(vertices) == 10 and len(edges) == 28
    texts = [
        'a0 b0 c0 a1 c1 b1 c2',
        'a0 c0 b1 a1 c2 b0 c1',
        'a0 b1 c3 a1 c4 b0 c5',
        'a0 c3 b0 a1 c5 b1 c4',
    ]
    translate = {'a': 0, 'b': 1, 'c': 2}
    used = set()
    for text in texts:
        cyc = [(translate[t[0]], int(t[1:])) for t in text.split()]
        assert len(cyc) == 7 and len(set(cyc)) == 7
        assert Counter(v[0] for v in cyc) == {0: 2, 1: 2, 2: 3}
        ce = {edge(cyc[i], cyc[(i + 1) % len(cyc)]) for i in range(len(cyc))}
        assert ce <= edges and len(ce) == 7 and not (used & ce)
        assert sum((Fraction(1, degrees[v]) for v in cyc), Fraction()) == Fraction(5, 4)
        used |= ce
    assert used == edges

    # A connected 5-role multigraph underlying all s.  There are s templates,
    # each with the following role multiplicities multiplied by s.
    roles = [((0, 0), (1, 0), 1), ((0, 0), (2, 0), 1),
             ((0, 1), (2, 0), 2), ((1, 0), (2, 0), 1),
             ((1, 1), (2, 0), 2)]
    for s in range(1, 31):
        N, D, delta, L = (2*s, 2*s, 6*s), (8*s, 8*s, 4*s), 8*s, 2
        b = tuple(n // L for n in N)
        t = tuple(L * d // delta for d in D)
        r = tuple(t[v] * b[v] for v in range(3))
        assert t == (2, 2, 1) and r == (2*s, 2*s, 3*s)
        assert Fraction(sum(r), 1) == 7*s
        assert sum((Fraction(r[v], D[v]) for v in range(3)), Fraction()) == Fraction(5, 4)
        assert delta // 2 == 4*s and delta // 2 % (L*L) == 0
        assert N[0] * N[2] >= delta and N[1] * N[2] >= delta
        aggregates = Counter()
        for x in range(L):
            for y in range(L):
                shifts = (x, y, (x+y) % L)
                for (u, ru), (v, rv), multiplicity in roles:
                    su, sv = (ru + shifts[u]) % L, (rv + shifts[v]) % L
                    aggregates[(u, su, v, sv)] += s*s*multiplicity
        for u, v in base_edges:
            for su in range(L):
                for sv in range(L):
                    assert aggregates[(u, su, v, sv)] == b[u] * b[v]
    return len(used)


def check_integral_remainder():
    """A bipartite L=2 case with Delta/2 not divisible by L^2."""
    sizes, links = (2, 6, 10), [(0, 1), (1, 2)]
    vertices, edges, degrees = twin_graph(sizes, links)
    assert [degrees[(i, 0)] for i in range(3)] == [6, 12, 6]
    delta, L = 12, 2
    assert (delta // 2) % (L*L) != 0
    assert all(sizes[u] * sizes[v] >= delta for u, v in links)
    parts = [[(0, 0)] + [(2, i) for i in range(5)],
             [(0, 1)] + [(2, i) for i in range(5, 10)]]
    cycles = []
    for side in parts:
        for j in (0, 1):
            cyc = []
            for i in range(6):
                cyc += [(1, i), side[(i + 2*j + 1) % 6]]
            cycles.append(cyc)
    used = set()
    for cyc in cycles:
        assert len(cyc) == 12 and len(set(cyc)) == 12
        assert Counter(v[0] for v in cyc) == {0: 1, 1: 6, 2: 5}
        ce = {edge(cyc[i], cyc[(i+1) % len(cyc)]) for i in range(len(cyc))}
        assert len(ce) == 12 and ce <= edges and not (ce & used)
        assert sum((Fraction(1, degrees[v]) for v in cyc), Fraction()) == Fraction(3, 2)
        used |= ce
    assert len(edges - used) == 24 < L*L*len(vertices)
    assert all(sum(v in e for e in edges - used) % 2 == 0 for v in vertices)
    # One explicit selected base template and a valid role detachment.
    # Selected multiplicities are 2 and 10, out of Q' capacities 3 and 15.
    roles = [((0, 0), (1, 0), 2), ((1, 0), (2, 0), 4),
             ((1, 1), (2, 0), 6)]
    aggregate = Counter()
    for x in range(2):
        for y in range(2):
            shifts = (x, y, x)  # quotient is bipartite
            for (u, ru), (v, rv), mult in roles:
                aggregate[(u, (ru+shifts[u]) % 2, v, (rv+shifts[v]) % 2)] += mult
    for u, v, expected in [(0, 1, 2), (1, 2, 10)]:
        for su in range(2):
            for sv in range(2):
                assert aggregate[(u, su, v, sv)] == expected
    assert 4 * ((3-2) + (15-10)) == 24

    # Non-bipartite, even-interface example: triangular prism with N_v=4.
    prism_edges = [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)]
    color = [0,1,2,1,2,0]
    assert all(color[u] != color[v] for u, v in prism_edges)
    assert 12 // 2 % 4 != 0 and 12 // (2*4) == 1
    selected = {frozenset((u, v)): (4 if abs(u-v) == 3 else 2) for u, v in prism_edges}
    assert all(sum(m for e, m in selected.items() if v in e) == 8 for v in range(6))
    assert all(0 <= m <= 4 and m % 2 == 0 for m in selected.values())
    tree = [(0,1),(1,2),(3,4),(4,5),(0,3)]
    assert all(selected[frozenset(e)] >= 2 for e in tree)
    return len(edges - used)


def check_fractional_triangle():
    sizes = (5, 6, 7)
    base_edges = [(0, 1), (0, 2), (1, 2)]
    vertices, edges, degrees = twin_graph(sizes, base_edges)
    D = [degrees[(v, 0)] for v in range(3)]
    assert D == [13, 12, 11]
    delta = max(D)
    assert all(sizes[u] * sizes[v] >= 2 * delta for u, v in base_edges)
    templates = [(3, 2, 3), (2, 3, 3), (2, 3, 4)]
    weights = [Fraction(4, 13), Fraction(6, 13), Fraction(3, 13)]
    assert sum(weights) == 1
    masses = []
    for vals in templates:
        directed = {}
        for (u, v), z in zip(base_edges, vals):
            directed[u, v] = directed[v, u] = z
            x = Fraction(sizes[u] * sizes[v], delta)
            assert x.numerator // x.denominator <= z <= -(-x.numerator // x.denominator)
        cyc = lift_euler(sizes, directed)
        assert all(edge(cyc[i], cyc[(i + 1) % len(cyc)]) in edges for i in range(len(cyc)))
        mass = sum((Fraction(1, degrees[v]) for v in cyc), Fraction())
        assert mass > 1
        masses.append(mass)
    for i, (u, v) in enumerate(base_edges):
        mean_arc = sum((w * a[i] for w, a in zip(weights, templates)), Fraction())
        assert mean_arc == Fraction(sizes[u] * sizes[v], delta)
        edge_inclusion_probability = 2 * mean_arc / (sizes[u] * sizes[v])
        assert edge_inclusion_probability == Fraction(2, delta)
        assert edge_inclusion_probability * Fraction(delta, 2) == 1
    # There are 5+7 odd-degree vertices, so no complete integral cycle partition.
    assert sum(degrees[v] % 2 for v in vertices) == 12
    return masses


def check_thick_skeleton_fractional():
    sizes = (2, 3, 8)
    base_edges = [(0, 1), (0, 2), (1, 2)]
    _, edges, degrees = twin_graph(sizes, base_edges)
    D, delta = (11, 10, 5), 11
    assert [degrees[(v, 0)] for v in range(3)] == list(D)
    assert sizes[0] * sizes[1] < delta
    assert sizes[0] * sizes[2] >= delta and sizes[1] * sizes[2] >= delta
    templates = [(0, 2, 3), (0, 2, 2), (1, 1, 2)]
    weights = [Fraction(2, 11), Fraction(3, 11), Fraction(6, 11)]
    assert sum(weights) == 1
    lower = sum((Fraction(sizes[v] * g, D[v]) for v, g in enumerate((8, 8, 5))), Fraction()) / (2 * delta)
    for vals in templates:
        directed = {}
        for (u, v), val in zip(base_edges, vals):
            x = Fraction(sizes[u] * sizes[v], delta)
            assert x.numerator // x.denominator <= val <= -(-x.numerator // x.denominator)
            directed[u, v] = directed[v, u] = val
        assert vals[1] >= 1 and vals[2] >= 1
        cyc = lift_euler(sizes, directed)
        assert all(edge(cyc[i], cyc[(i + 1) % len(cyc)]) in edges for i in range(len(cyc)))
        assert sum((Fraction(1, degrees[v]) for v in cyc), Fraction()) > lower
    for i, (u, v) in enumerate(base_edges):
        mean = sum((w * a[i] for w, a in zip(weights, templates)), Fraction())
        assert mean == Fraction(sizes[u] * sizes[v], delta)
        assert 2 * mean / (sizes[u] * sizes[v]) == Fraction(2, delta)
    return lower


def check_clique_loops():
    sizes = (5, 6, 5)
    links = [(0, 1), (1, 2)]
    vertices, edges, degrees = twin_graph(sizes, links, {0, 2})
    assert set(degrees.values()) == {10}
    z = {(0, 1): 3, (1, 0): 3, (1, 2): 3, (2, 1): 3, (0, 0): 2, (2, 2): 2}
    cyc = lift_euler(sizes, z)
    assert set(cyc) == set(vertices)
    assert all(edge(cyc[i], cyc[(i + 1) % len(cyc)]) in edges for i in range(len(cyc)))
    assert len(cyc) == 16 and Fraction(len(cyc), 10) > 1
    assert Fraction(z[0, 1] + z[1, 0], sizes[0] * sizes[1]) == Fraction(2, 10)
    assert Fraction(z[0, 0], sizes[0] * (sizes[0] - 1) // 2) == Fraction(2, 10)


def check_peeling():
    rng = random.Random(184)
    cases = 0
    for n in (20, 37, 61, 83):
        universe = [(u, v) for u in range(n) for v in range(u + 1, n)]
        edges = {e for e in universe if rng.randrange(10) < 3}
        original = Counter(v for e in edges for v in e)
        ordered = sorted(edges)
        for alpha in (Fraction(1, 5), Fraction(1, 4), Fraction(2, 5)):
            for q in (0, 1, len(edges) // 10, len(edges) // 2):
                initial = set(rng.sample(ordered, q))
                live = edges - initial
                extra = 0
                while True:
                    deg = Counter(v for e in live for v in e)
                    bad = next((v for v in range(n) if 0 < deg[v] and deg[v] < alpha * original[v]), None)
                    if bad is None:
                        break
                    removed = {e for e in live if bad in e}
                    live -= removed
                    extra += len(removed)
                assert (1 - 2 * alpha) * (q + extra) <= q
                assert all(not deg[v] or deg[v] >= alpha * original[v] for v in range(n))
                cases += 1
    return cases


def main():
    check_c8()
    check_mixed_join()
    covered = check_nonregular_integral()
    remaining = check_integral_remainder()
    masses = check_fractional_triangle()
    skeleton_lower = check_thick_skeleton_fractional()
    check_clique_loops()
    cases = check_peeling()
    print('PASS: C8 blow-up: 3 explicit Hamilton cycles partition all 72 edges')
    print('PASS: mixed clique/independent graph: 3 explicit Hamilton cycles partition all 30 edges')
    print('PASS: mixed-join backbone formulas for a=1,...,100')
    print(f'PASS: K_(2,2,6) integral cycles cover {covered} edges; slot counts for s=1,...,30')
    print(f'PASS: nondivisible bipartite case has 4 heavy cycles and {remaining} residual edges')
    print('PASS: exact K_{5,6,7} fractional mixture; cycle masses:', ', '.join(map(str, masses)))
    print('PASS: exact fractional K_{2,3,8} mixture with thin interface; lower mass:', skeleton_lower)
    print('PASS: clique-loop Euler lift and uniform marginal calculation')
    print(f'PASS: degree-retention peeling in {cases} deterministic random cases')


if __name__ == '__main__':
    main()
