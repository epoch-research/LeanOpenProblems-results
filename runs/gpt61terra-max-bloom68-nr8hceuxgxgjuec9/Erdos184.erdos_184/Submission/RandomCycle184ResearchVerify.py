#!/usr/bin/env python3
"""Exact and finite checks for RandomCycle184Research.md.

Run from the project root:
    python3 -B Submission/RandomCycle184ResearchVerify.py

Uses only the Python standard library.  Infinite theorems have independent
proofs in the note; finite checks are not a proof of a universal statement.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations
from math import ceil
from random import Random


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def cycle_edges(vertices):
    assert len(vertices) >= 3 and len(vertices) == len(set(vertices)), vertices
    result = tuple(edge(vertices[i], vertices[(i + 1) % len(vertices)])
                   for i in range(len(vertices)))
    assert len(set(result)) == len(vertices)
    return result


def mass(vertices, degrees):
    return sum((F(1, degrees[v]) for v in vertices), F())


def degrees_of(n, edges):
    degrees = [0] * n
    for u, v in edges:
        assert 0 <= u < v < n
        degrees[u] += 1
        degrees[v] += 1
    return degrees


def walecki(vertices):
    """Hamilton decomposition of an odd complete graph, including its edges."""
    n = len(vertices)
    assert n >= 3 and n % 2 == 1 and len(set(vertices)) == n
    m = (n - 1) // 2
    for i in range(m):
        ids = [n - 1, i]
        for j in range(1, m):
            ids.extend(((i - j) % (n - 1), (i + j) % (n - 1)))
        ids.append((i - m) % (n - 1))
        yield tuple(vertices[j] for j in ids)


def complete_bipartite_factors(A, B):
    """p,q even, p<=q: q/2 cycles each with p vertices on each side."""
    p, q = len(A), len(B)
    assert p >= 2 and p % 2 == q % 2 == 0 and p <= q
    assert not (set(A) & set(B))
    for t in range(q // 2):
        out = []
        for i in range(p):
            out.extend((A[i], B[(2 * t + i) % q]))
        yield tuple(out)


def clique_near_hamilton(vertices):
    """Hamilton cycles of a clique, leaving a 1-factor only when n is even."""
    n = len(vertices)
    assert n >= 2 and len(set(vertices)) == n
    if n % 2:
        assert n >= 3
        return list(walecki(vertices))
    m, modulus = n // 2, n - 1
    infinity = vertices[-1]

    def factor(t):
        result = {edge(infinity, vertices[t])}
        result |= {edge(vertices[(t+j) % modulus],
                        vertices[(t-j) % modulus]) for j in range(1, m)}
        assert len(result) == m
        return result

    out = []
    for j in range(1, m):
        edges = factor(2*j - 1) | factor(2*j)
        adj = {v: [] for v in vertices}
        for u, v in edges:
            adj[u].append(v)
            adj[v].append(u)
        assert all(len(adj[v]) == 2 for v in vertices)
        path = [vertices[0]]
        previous, current = None, vertices[0]
        while True:
            nxt = next(v for v in adj[current] if v != previous)
            if nxt == path[0]:
                break
            assert nxt not in path
            path.append(nxt)
            previous, current = current, nxt
        assert len(path) == n and set(cycle_edges(path)) == edges
        out.append(tuple(path))
    return out


def balanced_split_cycles(a, b):
    assert a >= 2 and b >= 1 and a <= 2*b and b <= 2*a
    A, B = list(range(a)), list(range(a, a+b))
    out = clique_near_hamilton(A)
    ap, bp = a - a % 2, b - b % 2
    if min(ap, bp) >= 2:
        if ap <= bp:
            out += list(complete_bipartite_factors(A[:ap], B[:bp]))
        else:
            out += list(complete_bipartite_factors(B[:bp], A[:ap]))
    return out


def split_cycle(a, b, j):
    assert a >= 2 and 1 <= j <= min(a, b)
    out = []
    for i in range(a):
        out.append(i)
        if i < j:
            out.append(a + i)
    assert len(out) == a + j
    cycle_edges(out)
    return tuple(out)


def split_types(a, b):
    """Cycles and total orbit weights in the general split-cell theorem."""
    if b == 0:
        assert a >= 3
        return [(tuple(range(a)), F(a - 1, 2))]
    assert a >= 2
    if b < a:
        out = [(split_cycle(a, b, b), F(a, 2))]
        if b > 1:
            assert a >= 3
            out.append((tuple(range(a)), F(b - 1, 2)))
        return out
    if a % 2 == 0:
        j = a // 2
    elif b == a:
        j = (a - 1) // 2
    else:
        j = (a + 1) // 2
    assert 1 <= j < a
    r = F((a - 1) * j, b * (a - j))
    assert 0 <= r <= 1
    return [(split_cycle(a, b, j), F(a * (a - 1), 2 * (a - j))),
            (split_cycle(a, b, a), F(b, 2) * (1 - r))]


def orbit_cycles(a, b, representative, total):
    """Aggregate the full S_a x S_b orbit by undirected cycle edge set."""
    if not total:
        return []
    pa = list(permutations(range(a)))
    pb = list(permutations(range(a, a + b)))
    coefficient = total / (len(pa) * len(pb))
    aggregate = {}
    for xa in pa:
        for xb in pb:
            image = xa + xb
            vertices = tuple(image[v] for v in representative)
            key = frozenset(cycle_edges(vertices))
            if key in aggregate:
                old_vertices, old_weight = aggregate[key]
                aggregate[key] = (old_vertices, old_weight + coefficient)
            else:
                aggregate[key] = (vertices, coefficient)
    return list(aggregate.values())


def check_split_cells():
    # All displayed orbit types, including a=2,b=1 and odd a=b.
    cells = 0
    for a in range(2, 6):
        for b in range(0, 6):
            if b == 0 and a == 2:
                continue
            # Avoid unnecessarily enumerating a 5! x 5! group here.
            if a == b == 5:
                continue
            es = {edge(u, v) for u, v in combinations(range(a + b), 2)
                  if u < a or v < a}
            ds = degrees_of(a + b, es)
            loads = {e: F() for e in es}
            for representative, total in split_types(a, b):
                for vertices, weight in orbit_cycles(a, b, representative, total):
                    assert weight > 0 and mass(vertices, ds) >= F(1, 2)
                    w = mass(vertices, ds)
                    assert F(len(vertices), 1) <= 3 * min(ds[v] for v in vertices) * w
                    for e in cycle_edges(vertices):
                        assert e in es
                        loads[e] += weight
            assert all(load == 1 for load in loads.values()), (a, b, loads)
            cells += 1

    # Much larger parameter range, checked from exact orbit edge-type counts.
    arithmetic = 0
    for a in range(2, 101):
        for b in range(1, 101):
            AA = F(a * (a - 1), 2)
            AB = a * b
            loads_aa = loads_ab = F()
            ds = [a + b - 1] * a + [a] * b
            for vertices, total in split_types(a, b):
                ee = cycle_edges(vertices)
                c_aa = sum(u < a and v < a for u, v in ee)
                c_ab = len(ee) - c_aa
                loads_aa += total * c_aa / AA
                loads_ab += total * F(c_ab, AB)
                w = mass(vertices, ds)
                assert w >= F(1, 2)
                assert len(vertices) <= 3 * min(ds[v] for v in vertices) * w
            assert loads_aa == loads_ab == 1, (a, b, loads_aa, loads_ab)
            arithmetic += 1
    print(f'Split orbits: {cells} full exact group checks and {arithmetic} '
          'exact edge-type/weight checks.')


def make_overlap_cells(specs):
    """Each split cell has the common independent vertices 0,1."""
    n = 2
    cells = []
    all_edges = set()
    for a, b in specs:
        assert a >= 2 and b >= 2
        A = list(range(n, n + a))
        n += a
        B = [0, 1] + list(range(n, n + b - 2))
        n += b - 2
        vertices = A + B
        edges = {edge(vertices[u], vertices[v])
                 for u, v in combinations(range(a + b), 2)
                 if u < a or v < a}
        assert not (edges & all_edges)
        all_edges |= edges
        cells.append((a, b, vertices, edges))
    return n, all_edges, cells


def check_overlap_transfer():
    rng = Random(184031)
    cases = 0
    for _ in range(18):
        specs = [(rng.randrange(2, 5), rng.randrange(2, 5))
                 for _ in range(rng.randrange(2, 5))]
        n, es, cells = make_overlap_cells(specs)
        D = degrees_of(n, es)
        local_degrees = defaultdict(list)
        for a, b, vertices, _ in cells:
            for j, v in enumerate(vertices):
                local_degrees[v].append(a + b - 1 if j < a else a)
        I = sum(D[v] - max(local_degrees[v]) for v in local_degrees)
        P = sum(F(d * (D[v] - d), D[v])
                for v, vals in local_degrees.items() for d in vals)
        assert P <= 2 * I
        for c in (F(1, 10), F(1, 4), F(49, 100)):
            kept = {e: F() for e in es}
            lost_by_cycles = F()
            for a, b, vertices, _ in cells:
                for rep, total in split_types(a, b):
                    for local, x in orbit_cycles(a, b, rep, total):
                        actual = tuple(vertices[v] for v in local)
                        if mass(actual, D) >= c:
                            for e in cycle_edges(actual):
                                kept[e] += x
                        else:
                            lost_by_cycles += x * len(actual)
            assert all(0 <= q <= 1 for q in kept.values())
            deficit = sum((1 - q for q in kept.values()), F())
            assert deficit == lost_by_cycles
            assert deficit <= F(3 * I, 1) / (1 - 2 * c)
            cases += 1
    print(f'Harmonic transfer: {cases} actual overlapping-cell fractional '
          'packings, exact deficits, and I budgets checked.')



def check_balanced_split_integral_transfer():
    local_cases = 0
    for a in range(2, 21):
        for b in range((a + 1)//2, 2*a + 1):
            es = {edge(u, v) for u, v in combinations(range(a+b), 2)
                  if u < a or v < a}
            D = degrees_of(a+b, es)
            used = set()
            for C in balanced_split_cycles(a, b):
                ee = set(cycle_edges(C))
                assert ee <= es and not (ee & used)
                assert mass(C, D) >= F(1, 3)
                assert len(C) <= 2 * min(D[v] for v in C) * mass(C, D)
                used |= ee
            assert len(es - used) <= F(3, 2)*(a+b)
            local_cases += 1

    rng = Random(184035)
    overlap_cases = 0
    for _ in range(20):
        specs = []
        for _ in range(rng.randrange(2, 5)):
            a = rng.randrange(2, 9)
            b = rng.randrange(max(2, (a+1)//2), 2*a+1)
            specs.append((a, b))
        n, es, cells = make_overlap_cells(specs)
        D = degrees_of(n, es)
        local_degrees = defaultdict(list)
        for a, b, vertices, _ in cells:
            for j, v in enumerate(vertices):
                local_degrees[v].append(a+b-1 if j < a else a)
        I = sum(D[v] - max(local_degrees[v]) for v in local_degrees)
        assert sum(len(vertices) for _, _, vertices, _ in cells) <= n + F(I, 2)
        for c in (F(1, 10), F(1, 4), F(33, 100)):
            used = set()
            local_deficit = discarded = 0
            for a, b, vertices, cell_edges in cells:
                local_used = set()
                for local in balanced_split_cycles(a, b):
                    actual = tuple(vertices[v] for v in local)
                    ee = set(cycle_edges(actual))
                    assert ee <= cell_edges and not (ee & local_used)
                    local_used |= ee
                    if mass(actual, D) >= c:
                        assert not (ee & used)
                        used |= ee
                    else:
                        discarded += len(ee)
                local_deficit += len(cell_edges - local_used)
            residual = len(es - used)
            assert residual == local_deficit + discarded
            assert residual <= (F(3, 2)*n +
                                (F(3, 4) + F(2, 1)/(1-3*c))*I)
            overlap_cases += 1

    for a in range(4, 21, 2):
        b = a - 1
        es = {edge(u, v) for u, v in combinations(range(a+b), 2)
              if u < a or v < a}
        D = degrees_of(a+b, es)
        assert all(d % 2 == 0 for d in D)
        used = set()
        for C in balanced_split_cycles(a, b):
            ee = set(cycle_edges(C))
            assert not (ee & used) and mass(C, D) >= F(1, 2)
            used |= ee
        assert len(es - used) == 3*a//2
    print(f'Balanced split integral transfer: {local_cases} local cells, '
          f'{overlap_cases} overlapping packings, and dense even examples.')


def check_robust_whole_packings():
    cases = 0
    for a in (6, 8, 10, 12):
        b, t = a * a + 1, a
        n, es, cells = make_overlap_cells([(a, b)] * t)
        D = degrees_of(n, es)
        assert n == a**3 + a*a - a + 2
        assert len(es) == a**4 + (a**3 + a*a) // 2
        assert all(d % 2 == 0 for d in D)
        assert D[0] == D[1] == a*a
        assert 2 * a * (t - 1) == 2 * a * (a - 1)
        covered = set()
        sample = 0
        for _, _, vertices, _ in cells:
            A, B = vertices[:a], vertices[a:]
            assert all(D[v] == a*a + a for v in A)
            assert all(D[v] == a for v in B[2:])
            # Exact orbit loads for Q_(a-1) and Q_a.
            mixed_total = F(a * (a - 1), 2)
            alternating_total = F(b - (a - 1)**2, 2)
            assert alternating_total == a
            assert mixed_total / F(a * (a - 1), 2) == 1
            assert (mixed_total * 2 * (a - 1) + alternating_total * 2 * a) == a * b
            assert F(a - 3, a) >= F(1, 2)
            Bkeep = B[:-1]  # removed B vertex is private; q=b-1=a^2 is even
            for C in complete_bipartite_factors(A, Bkeep):
                ee = set(cycle_edges(C))
                assert ee <= es and not (ee & covered)
                assert mass(C, D) >= F(1, 2)
                covered |= ee
                sample += 1
        residual = es - covered
        assert sample == a**3 // 2 and len(covered) == a**4
        assert len(residual) == a*a*(a+1)//2 and len(residual) <= 6*n
        cases += 1
    print(f'Robust split families: {cases} even, overlapping actual graph '
          'packings; all cycles are >=1/2-heavy and residuals are linear.')



def check_robust_parities_and_exceptions():
    # Two split cells with q common independent vertices, plus an exceptional
    # edge on their clique sides.  This exercises odd a, odd b, q=0,1,2, and
    # in particular the exceptional triangle a=2,b=1.
    cases = 0
    for q in range(3):
        for a in range(max(2, 2*(q + 1)), 11):
            for delta in range(3):
                b = (a - 1)**2 + delta
                shared = list(range(q))
                n = q
                cells = []
                all_edges = set()
                for _ in range(2):
                    A = list(range(n, n + a))
                    n += a
                    B = shared + list(range(n, n + b - q))
                    n += b - q
                    es = {edge(u, v) for u, v in combinations(A, 2)}
                    es |= {edge(u, v) for u in A for v in B}
                    assert not (all_edges & es)
                    all_edges |= es
                    cells.append((A, B, es))
                exceptional = edge(cells[0][0][0], cells[1][0][0])
                assert exceptional not in all_edges
                all_edges.add(exceptional)
                D = degrees_of(n, all_edges)
                used = set()
                for A, B, es in cells:
                    nonprivate = [v for v in B if D[v] != a]
                    assert len(nonprivate) == q
                    assert all(D[v] == a for v in B if v not in nonprivate)
                    assert F(a - 1 - q, a) >= F(1, 2)
                    mixed = F(a*(a - 1), 2)
                    alternating = F(b - (a - 1)**2, 2)
                    assert mixed / F(a*(a - 1), 2) == 1
                    assert (mixed*2*(a - 1) + alternating*2*a) == a*b
                    if alternating:
                        assert b >= a
                    ap, bp = a - a % 2, b - b % 2
                    cell_used = set()
                    if (a, b) != (2, 1):
                        assert bp >= ap >= 2
                        for C in complete_bipartite_factors(A[:ap], B[:bp]):
                            ee = set(cycle_edges(C))
                            assert ee <= es and not (ee & used)
                            assert mass(C, D) >= F(1, 2)
                            used |= ee
                            cell_used |= ee
                    assert len(es - cell_used) <= 3*b
                assert len(all_edges - used) <= 6*n + 1
                cases += 1
    print(f'Robust split parity/boundary checks: {cases} two-cell graphs, '
          'including exceptional singleton edges and the a=2,b=1 triangle.')


def core_graph():
    """Three 5-vertex odd blocks, cubic H, and its cone h=16."""
    H = set()
    for i in range(3):
        for u, v in combinations(range(5), 2):
            if (u, v) not in {(0, 1), (0, 2), (3, 4)}:
                H.add(edge(5 * i + u, 5 * i + v))
        H.add(edge(5 * i, 15))
    assert len(H) == 24
    assert degrees_of(16, H) == [3] * 16
    core = H | {edge(16, v) for v in range(16)}
    assert len(core) == 40
    return H, core


def core_paths(H):
    adj = [set() for _ in range(16)]
    for u, v in H:
        adj[u].add(v)
        adj[v].add(u)
    result = []
    for u, v in sorted(H):
        left = sorted(adj[u] - {v})
        right = sorted(adj[v] - {u})
        assert len(left) == len(right) == 2
        matching = next(p for p in permutations(right)
                        if all(x != y for x, y in zip(left, p)))
        for x, y in zip(left, matching):
            result.append((x, u, v, y))
    assert len(result) == 48
    edge_counts = Counter()
    endpoint_counts = Counter()
    for P in result:
        assert len(P) == len(set(P)) == 4
        endpoint_counts[P[0]] += 1
        endpoint_counts[P[-1]] += 1
        edge_counts.update(edge(u, v) for u, v in zip(P, P[1:]))
    assert set(edge_counts) == H and all(x == 6 for x in edge_counts.values())
    assert all(endpoint_counts[v] == 6 for v in range(16))
    return result


def no_perfect_matching(H):
    adj = [0] * 16
    for u, v in H:
        adj[u] |= 1 << v
        adj[v] |= 1 << u

    @lru_cache(None)
    def count(mask):
        if mask == 0:
            return 1
        bit = mask & -mask
        u = bit.bit_length() - 1
        others = mask ^ bit
        candidates = adj[u] & others
        out = 0
        while candidates:
            b = candidates & -candidates
            candidates ^= b
            out += count(others ^ b)
        return out

    return count((1 << 16) - 1) == 0


def all_simple_cycles(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    for root in range(n):
        def dfs(v, mask, path):
            for w in adj[v]:
                if w == root and len(path) >= 3 and path[1] < v:
                    yield tuple(path)
                elif w > root and not (mask & (1 << w)):
                    yield from dfs(w, mask | (1 << w), path + [w])
        yield from dfs(root, 1 << root, [root])


HARD_CYCLES = [
    (0, 3, 1, 2, 16, 4), (0, 15, 5, 9, 16),
    (1, 4, 2, 3, 16), (5, 8, 6, 7, 16),
    (6, 9, 7, 8, 16), (10, 14, 12, 11, 16, 15),
    (11, 13, 12, 16, 14),
]
HARD_RESIDUAL = {(10, 13), (10, 16), (13, 16)}


def gadget_graph(c, k):
    assert 0 < c <= F(5, 16) and k >= 1
    D = max(16, 2 * ((F(2, 1) / c).__floor__() + 1))
    assert D % 2 == 0 and 4 < c * D <= 5
    H, core = core_graph()
    paths = core_paths(H)
    next_id = 2 * k + 1
    shared = 0
    clique = list(range(2 * k + 1))
    E = {edge(u, v) for u, v in combinations(clique, 2)}
    cores, triangles = [], []
    for _ in range(k):
        verts = list(range(next_id, next_id + 17))
        next_id += 17
        cores.append(verts)
        for u, v in core:
            E.add(edge(verts[u], verts[v]))
        chosen_shared = False
        for u in range(17):
            d0 = 4 if u < 16 else 16
            assert (D - d0) % 2 == 0
            for _ in range((D - d0) // 2):
                if u == 0 and not chosen_shared:
                    x = shared
                    y = next_id
                    next_id += 1
                    chosen_shared = True
                else:
                    x, y = next_id, next_id + 1
                    next_id += 2
                C = (verts[u], x, y)
                triangles.append(C)
                for e in cycle_edges(C):
                    assert e not in E
                    E.add(e)
        assert chosen_shared
    n = next_id
    assert n == (17 * D - 62) * k + 1
    assert len(E) == 2 * k*k + (51 * D // 2 - 79) * k
    deg = degrees_of(n, E)
    assert deg[shared] == 4 * k
    assert all(deg[v] == D for V in cores for v in V)
    assert all(d % 2 == 0 for d in deg)
    assert all(mass(C, deg) >= c for C in triangles)

    # Exact fractional cycle partition: 48 coefficient-1/6 core cycles,
    # and coefficient 1 on each private triangle and clique Hamilton cycle.
    loads = {e: F() for e in E}
    for V in cores:
        for path in paths:
            C = tuple(V[v] for v in path) + (V[16],)
            assert mass(C, deg) >= c
            for e in cycle_edges(C):
                assert e in E
                loads[e] += F(1, 6)
    for C in triangles:
        for e in cycle_edges(C):
            loads[e] += 1
    hamilton = list(walecki(clique))
    for C in hamilton:
        assert mass(C, deg) >= c
        for e in cycle_edges(C):
            loads[e] += 1
    assert all(x == 1 for x in loads.values())

    # Independent integral upper witness, with exactly three residual core edges.
    used = set()
    for V in cores:
        for C0 in HARD_CYCLES:
            C = tuple(V[v] for v in C0)
            assert mass(C, deg) >= c
            ee = set(cycle_edges(C))
            assert ee <= E and not (ee & used)
            used |= ee
    for C in triangles + hamilton:
        ee = set(cycle_edges(C))
        assert ee <= E and not (ee & used)
        used |= ee
    expect = {edge(V[u], V[v]) for V in cores for u, v in HARD_RESIDUAL}
    assert E - used == expect and len(expect) == 3 * k
    return D, n, len(E)


def check_integrality_gap():
    H, core = core_graph()
    assert no_perfect_matching(H)
    core_cycles = list(all_simple_cycles(17, core))
    assert len(core_cycles) == 1833
    selected = set()
    for C in HARD_CYCLES:
        ee = set(cycle_edges(C))
        assert ee <= core and not (ee & selected)
        selected |= ee
    assert core - selected == HARD_RESIDUAL
    for c in (F(5, 16), F(3, 10), F(1, 4), F(1, 5), F(1, 8),
              F(1, 17), F(1, 100)):
        for k in (1, 3):
            D, n, m = gadget_graph(c, k)
            assert all((F(len(C), D) >= c) == (len(C) >= 5)
                       for C in core_cycles)
            print(f'Gap c={c}, k={k}: D={D}, n={n}, m={m}, '
                  f'fractional deficit 0; integral witness {3*k}.')
    print('Matching lower certificate: the cubic base has no perfect matching; '
          'all 1,833 core cycles were enumerated.')


def cycles_Kn(n):
    for tail in permutations(range(1, n)):
        if tail[0] < tail[-1]:
            yield (0,) + tail


def check_hamilton_moments():
    for n in (5, 7, 9):
        E = list(combinations(range(n), 2))
        edge_count = Counter()
        pair_count = Counter()
        count = 0
        for C in cycles_Kn(n):
            ee = sorted(cycle_edges(C))
            edge_count.update(ee)
            pair_count.update(combinations(ee, 2))
            count += 1
        p = F(2, n - 1)
        assert all(F(edge_count[e], count) == p for e in E)
        for e, f in combinations(E, 2):
            expected = F(2 if set(e) & set(f) else 4, (n - 1)*(n - 2))
            assert F(pair_count[(e, f)], count) == expected
        # Fixed vertex degrees force positive covariance somewhere among
        # disjoint edge pairs for every nondegenerate Hamilton-cycle law.
        for e in E:
            adj = sum((F(pair_count[tuple(sorted((e, f)))], count) - p*p
                       for f in E if f != e and set(e) & set(f)), F())
            dis = sum((F(pair_count[tuple(sorted((e, f)))], count) - p*p
                       for f in E if not (set(e) & set(f))), F())
            assert adj == -2*p*(1-p) and dis == p*(1-p)
        # For a 4-cycle alternating signed vector, the exact covariance
        # acts as multiplication by p; all such vectors lie in ker(incidence).
        z = {edge(0, 1): F(1), edge(2, 3): F(1),
             edge(0, 2): F(-1), edge(1, 3): F(-1)}
        assert all(sum(z.get(e, 0) for e in E if v in e) == 0
                   for v in range(n))
        for e in E:
            s = F()
            for f in E:
                if e == f:
                    q = p
                else:
                    q = F(2 if set(e) & set(f) else 4,
                          (n - 1)*(n - 2))
                s += (q - p*p) * z.get(f, 0)
            assert s == p * z.get(e, 0)
        print(f'Uniform Hamilton moments: n={n}, {count} cycles, exact '
              'edge/pair probabilities and covariance checked.')


def pivot_columns(M):
    A = [[F(x) for x in row] for row in M]
    r = 0
    pivots = []
    for col in range(len(A[0])):
        pivot = next((i for i in range(r, len(A)) if A[i][col]), None)
        if pivot is None:
            continue
        A[r], A[pivot] = A[pivot], A[r]
        q = A[r][col]
        A[r] = [x / q for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][col]:
                q = A[i][col]
                A[i] = [x - q*y for x, y in zip(A[i], A[r])]
        pivots.append(col)
        r += 1
        if r == len(A):
            break
    return pivots


def solve_fraction(A, b):
    n = len(b)
    M = [list(A[i]) + [b[i]] for i in range(n)]
    for col in range(n):
        pivot = next(i for i in range(col, n) if M[i][col])
        M[col], M[pivot] = M[pivot], M[col]
        q = M[col][col]
        M[col] = [x / q for x in M[col]]
        for i in range(n):
            if i != col and M[i][col]:
                q = M[i][col]
                M[i] = [x - q*y for x, y in zip(M[i], M[col])]
    return [row[-1] for row in M]


def check_exact_random_tilt():
    # A manageable exact instance of the general empirical covariance repair.
    n, T = 7, 1500
    rng = Random(184034)
    allC = list(cycles_Kn(n))
    samples = [allC[rng.randrange(len(allC))] for _ in range(T)]
    E = list(combinations(range(n), 2))
    pivots = pivot_columns([[int(v in e) for e in E] for v in range(n)])
    assert len(pivots) == n
    free = [j for j in range(len(E)) if j not in pivots]
    assert len(free) == len(E) - n
    I = [[int(E[j] in set(cycle_edges(C))) for j in free] for C in samples]
    mu = [F(sum(row[j] for row in I), T) for j in range(len(free))]
    p = F(2, n - 1)
    cov = [[F(sum(row[i]*row[j] for row in I), T) - mu[i]*mu[j]
            for j in range(len(free))] for i in range(len(free))]
    beta = solve_fraction(cov, [x - p for x in mu])
    weights = [(1 - sum((F(row[j]) - mu[j])*beta[j]
                        for j in range(len(free)))) / T for row in I]
    assert min(weights) > 0 and sum(weights, F()) == 1
    loads = {e: F() for e in E}
    for C, w in zip(samples, weights):
        for e in cycle_edges(C):
            loads[e] += w / p
    assert all(q == 1 for q in loads.values())
    print(f'Exact empirical covariance correction: n={n}, {T} random '
          f'Hamilton samples, all {len(E)} fractional loads exactly 1.')


def check_average_trap():
    cases = 0
    for c in (F(1, 4), F(1, 5), F(1, 8), F(1, 20)):
        n = 401
        target = F(3, 4) * c * (n - 1)
        a = 2 * (target // 2) + 1
        a = int(a)
        b = n - a
        assert a >= 3 and a % 2 == 1 and b % 2 == 0 and a - 1 <= b
        assert a < c * (n - 1) <= 2 * (a - 1)
        S, B = list(range(a)), list(range(a, n))
        small = list(walecki(S))
        large = list(walecki(B + [S[0]]))
        crossing = list(complete_bipartite_factors(S[1:], B))
        all_cycles = small + large + crossing
        used = set()
        for C in all_cycles:
            ee = set(cycle_edges(C))
            assert not (ee & used)
            used |= ee
        assert used == {edge(u, v) for u, v in combinations(range(n), 2)}
        assert all(F(len(C), n - 1) < c for C in small)
        assert all(F(len(C), n - 1) >= c for C in large + crossing)
        assert len(all_cycles) == n - (a + 1)//2 <= n - 1
        heavy_used = set(e for C in large + crossing for e in cycle_edges(C))
        residual = used - heavy_used
        assert residual == {edge(u, v) for u, v in combinations(S, 2)}
        assert len(residual) == a * (a - 1) // 2
        assert sum((F(len(C), n - 1) for C in all_cycles), F()) == F(n, 2)
        cases += 1
        print(f'Average-mass trap: c={c}, n={n}, a={a}, '
              f'{len(all_cycles)} cycles, light residual {len(residual)}.')
    assert cases == 4


def walk_distribution(n):
    assert n >= 3
    survival = F(1)
    ans = {}
    for t in range(3, n + 1):
        hazard = F(t - 2, n - 2)
        ans[t] = survival * hazard
        survival *= 1 - hazard
    assert survival == 0 and sum(ans.values(), F()) == 1
    return ans


def walk_enumeration(n):
    """All histories of first-repetition nonbacktracking walk, exactly."""
    probabilities = defaultdict(F)
    for u in range(n):
        for v in range(n):
            if u == v:
                continue
            initial = F(1, n*(n - 1))
            def extend(path, probability):
                for w in range(n):
                    if w in (path[-1], path[-2]):
                        continue
                    q = probability / (n - 2)
                    if w in path:
                        s = path.index(w)
                        C = tuple(path[s:])
                        probabilities[frozenset(cycle_edges(C))] += q
                    else:
                        extend(path + (w,), q)
            extend((u, v), initial)
    assert sum(probabilities.values(), F()) == 1
    return probabilities


def check_first_collision_walk():
    for n in range(3, 81):
        dist = walk_distribution(n)
        ET = sum((t*q for t, q in dist.items()), F())
        EL = sum((F(t + 3, 2)*q for t, q in dist.items()), F())
        assert EL == (ET + 3) / 2
    for n in (5, 6, 7):
        probs = walk_enumeration(n)
        E = list(combinations(range(n), 2))
        edge_prob = {e: F() for e in E}
        EL = F()
        for ee, probability in probs.items():
            EL += len(ee)*probability
            for e in ee:
                edge_prob[e] += probability
        assert all(q == EL / len(E) for q in edge_prob.values())
        EL2 = sum((F(t + 3, 2)*q for t, q in walk_distribution(n).items()), F())
        assert EL == EL2
        c = F(1, 2)
        threshold = ceil(c * (n - 1))
        heavy_len = sum((len(ee)*q for ee, q in probs.items()
                         if len(ee) >= threshold), F())
        scaled = {e: sum((q/(EL/len(E)) for ee, q in probs.items()
                          if e in ee and len(ee) >= threshold), F()) for e in E}
        assert all(q == heavy_len / EL for q in scaled.values())
        print(f'First-collision NB walk: n={n}, {len(probs)} cycle types, '
              f'E[length]={EL}; symmetric exact fractional partition checked.')


def main():
    check_split_cells()
    check_overlap_transfer()
    check_balanced_split_integral_transfer()
    check_robust_whole_packings()
    check_robust_parities_and_exceptions()
    check_integrality_gap()
    check_hamilton_moments()
    check_exact_random_tilt()
    check_average_trap()
    check_first_collision_walk()
    print('All exact finite checks passed; see the note for infinite proofs.')


if __name__ == '__main__':
    main()
