#!/usr/bin/env python3
"""Exact, dependency-free checks for the cycle-decomposition LP examples.

Companion: LPGapResearch.md.  All checks are integer or rational arithmetic;
no optimization solver, floating-point tolerance, or Lean axiom is involved.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product


def edge(a, b):
    assert a != b
    return tuple(sorted((a, b)))


def path_edges(path):
    return [edge(a, b) for a, b in zip(path, path[1:])]


def cycle_edges(cycle):
    return path_edges(cycle) + [edge(cycle[-1], cycle[0])]


def components(vertices, edges):
    adj = {v: set() for v in vertices}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    unseen = set(vertices)
    ans = []
    while unseen:
        start = next(iter(unseen))
        todo, component = [start], {start}
        unseen.remove(start)
        while todo:
            for w in adj[todo.pop()]:
                if w in unseen:
                    unseen.remove(w)
                    component.add(w)
                    todo.append(w)
        ans.append(component)
    return ans


def all_cycles(vertices, edges):
    """Every unoriented simple cycle once; intended only for tiny graphs."""
    vertices = sorted(vertices)
    adj = {v: set() for v in vertices}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    for start in vertices:
        def dfs(v, path, seen):
            if len(path) >= 3 and start in adj[v] and path[1] < path[-1]:
                yield tuple(path)
            for w in sorted(adj[v]):
                if w > start and w not in seen:
                    yield from dfs(w, path + [w], seen | {w})
        yield from dfs(start, [start], {start})


def hamilton_cycles(vertices, edges):
    """Every unoriented Hamilton cycle once, rooted at the least vertex."""
    vertices = sorted(vertices)
    adj = {v: set() for v in vertices}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    start = vertices[0]
    def dfs(v, path, seen):
        if len(path) == len(vertices):
            if start in adj[v] and path[1] < path[-1]:
                yield tuple(path)
            return
        for w in sorted(adj[v] - seen):
            yield from dfs(w, path + [w], seen | {w})
    yield from dfs(start, [start], {start})


# Petersen graph P: outer 5-cycle, spokes, inner 5-cycle with step 2.
P_EDGES = {edge(i, (i + 1) % 5) for i in range(5)}
P_EDGES |= {edge(i, i + 5) for i in range(5)}
P_EDGES |= {edge(5 + i, 5 + (i + 2) % 5) for i in range(5)}
assert len(P_EDGES) == 15
assert all(sum(v in e for e in P_EDGES) == 3 for v in range(10))

# Vertex j of L(P) denotes this particular edge of P.
P_EDGE_OF = {
    0: (6, 8), 1: (6, 9), 2: (0, 4), 3: (3, 4), 4: (0, 5),
    5: (7, 9), 6: (2, 7), 7: (3, 8), 8: (1, 6), 9: (5, 8),
    10: (1, 2), 11: (5, 7), 12: (4, 9), 13: (2, 3), 14: (0, 1),
}
assert {edge(*e) for e in P_EDGE_OF.values()} == P_EDGES
G0_VERTICES = set(P_EDGE_OF)
G0_EDGES = {edge(i, j) for i in G0_VERTICES for j in G0_VERTICES
            if i < j and set(P_EDGE_OF[i]) & set(P_EDGE_OF[j])}
assert len(G0_EDGES) == 30
assert all(sum(v in e for e in G0_EDGES) == 4 for v in G0_VERTICES)
F_VERTICES = G0_VERTICES - {0}
F_EDGES = {e for e in G0_EDGES if 0 not in e}
LEFT, RIGHT = (1, 8), (7, 9)
assert len(F_VERTICES) == 14 and len(F_EDGES) == 26
assert {e[1] if e[0] == 0 else e[0] for e in G0_EDGES if 0 in e} == set(LEFT + RIGHT)

# Eight spanning paths of F; each L_i-to-R_j endpoint pair occurs twice.
PATHS = [
    (1, 5, 12, 3, 2, 14, 8, 10, 13, 6, 11, 4, 9, 7),
    (1, 8, 10, 14, 2, 12, 3, 7, 13, 6, 5, 11, 4, 9),
    (1, 8, 14, 10, 6, 5, 11, 9, 4, 2, 12, 3, 13, 7),
    (1, 12, 5, 11, 6, 10, 8, 14, 4, 2, 3, 13, 7, 9),
    (8, 1, 5, 12, 2, 14, 4, 9, 11, 6, 10, 13, 3, 7),
    (8, 1, 12, 5, 6, 10, 13, 7, 3, 2, 14, 4, 11, 9),
    (8, 10, 14, 4, 2, 12, 1, 5, 11, 6, 13, 3, 7, 9),
    (8, 14, 10, 13, 6, 5, 1, 12, 3, 2, 4, 11, 9, 7),
]
assert all(len(path) == 14 and set(path) == F_VERTICES for path in PATHS)
assert all(set(path_edges(path)) <= F_EDGES for path in PATHS)
paths_by_pair = defaultdict(list)
for path in PATHS:
    paths_by_pair[path[0], path[-1]].append(path)
assert set(paths_by_pair) == set(product(LEFT, RIGHT))
assert all(len(paths) == 2 for paths in paths_by_pair.values())
assert Counter(e for path in PATHS for e in path_edges(path)) == {e: 4 for e in F_EDGES}

# A particularly useful path has a complementary port-to-port path and triangle.
P0 = PATHS[0]
Q0 = (8, 1, 12, 2, 4, 14, 10, 6, 5, 11, 9)
TRIANGLE = (3, 7, 13)
assert set(path_edges(P0)) | set(path_edges(Q0)) | set(cycle_edges(TRIANGLE)) == F_EDGES
assert len(set(path_edges(P0)) | set(path_edges(Q0)) | set(cycle_edges(TRIANGLE))) == 13 + 10 + 3

# Independent finite sanity checks of the two Petersen-based obstruction lemmas.
assert list(hamilton_cycles(set(range(10)), P_EDGES)) == []
g0_hamilton = list(hamilton_cycles(G0_VERTICES, G0_EDGES))
assert len(g0_hamilton) == 160
assert all(len(components(G0_VERTICES, G0_EDGES - set(cycle_edges(c)))) > 1
           for c in g0_hamilton)
f_hamilton = list(hamilton_cycles(F_VERTICES, F_EDGES))
assert len(f_hamilton) == 52
cases_two_paths = 0
for cycle in f_hamilton:
    residual = F_EDGES - set(cycle_edges(cycle))
    cc = components(F_VERTICES, residual)
    degrees = Counter(v for e in residual for v in e)
    if len(cc) == 2 and all(sum(degrees[v] == 1 for v in comp) == 2 for comp in cc):
        pairs = {frozenset(v for v in comp if degrees[v] == 1) for comp in cc}
        assert pairs == {frozenset(LEFT), frozenset(RIGHT)}
        cases_two_paths += 1
assert cases_two_paths == 32
print('Petersen checks: 0 Hamilton cycles; L(P) 160, none complementary; F 52, 32 two-path complements.')


def ring(k):
    assert k >= 3
    vertices = {(i, v) for i in range(k) for v in F_VERTICES}
    edges = {edge((i, u), (i, v)) for i in range(k) for u, v in F_EDGES}
    edges |= {edge((i, RIGHT[j]), ((i + 1) % k, LEFT[j]))
              for i in range(k) for j in (0, 1)}
    assert len(vertices) == 14 * k and len(edges) == 28 * k
    assert len(components(vertices, edges)) == 1
    assert all(sum(v in e for e in edges) == 4 for v in vertices)

    # For even k, three bits (A,B,C) give 8 global Hamilton cycles:
    # alternate connector states A,B and let C choose each local path.
    # For odd k, use independent connector and local-choice bits instead.
    if k % 2 == 0:
        seeds = (([a if i % 2 == 0 else b for i in range(k)], [choice] * k)
                 for a, b, choice in product((0, 1), repeat=3))
    else:
        seeds = ((state_choice[:k], state_choice[k:])
                 for state_choice in product((0, 1), repeat=2*k))
    global_cycles = []
    for states, choices in seeds:
        cycle = []
        for i in range(k):
            pair = LEFT[states[(i - 1) % k]], RIGHT[states[i]]
            local = paths_by_pair[pair][choices[i]]
            cycle.extend((i, v) for v in local)
        assert len(cycle) == len(vertices) and set(cycle) == vertices
        assert set(cycle_edges(cycle)) <= edges
        global_cycles.append(cycle)
    assert Counter(e for c in global_cycles for e in cycle_edges(c)) == {
        e: len(global_cycles)//2 for e in edges}
    if k % 2 == 0:
        assert len({frozenset(cycle_edges(c)) for c in global_cycles}) == 8

    # An actual partition into k+2 cycles (two global cycles, k triangles).
    h = [(i, v) for i in range(k) for v in P0]
    q = [(i, v) for i in range(k) for v in Q0]
    decomposition = [h, q] + [[(i, v) for v in TRIANGLE] for i in range(k)]
    assert all(len(c) == len(set(c)) and set(cycle_edges(c)) <= edges for c in decomposition)
    assert Counter(e for c in decomposition for e in cycle_edges(c)) == {e: 1 for e in edges}
    return len(vertices), len(edges), len(decomposition)


for k in (3, 4, 5, 6, 10):
    n, m, pieces = ring(k)
    print(f'4-regular ring k={k}: n={n}, m={m}, fractional value=2, '
          f'cycle partition shown={pieces}=k+2.')


def signed_dual_chain(k):
    assert k >= 2
    shortcut = edge(0, k)
    direct = [edge(i, i + 1) for i in range(k)]
    detour = [(edge(i, k + 1 + i), edge(k + 1 + i, i + 1)) for i in range(k)]
    edges = {shortcut} | set(direct) | {e for pair in detour for e in pair}
    dcycle = list(range(k + 1))
    tcycle = [0]
    for i in range(k):
        tcycle += [k + 1 + i, i + 1]
    triangles = [(i, i + 1, k + 1 + i) for i in range(k)]
    cycles = [dcycle, tcycle] + triangles
    cover = Counter(e for c in cycles for e in cycle_edges(c))
    assert cover == {e: 2 for e in edges}  # weight 1/2 per cycle
    w = {shortcut: Fraction(1) - Fraction(k, 2)}
    for i in range(k):
        w[direct[i]] = Fraction(1, 2)
        for e in detour[i]:
            w[e] = Fraction(1, 4)
    assert all(x <= 1 for x in w.values())
    all_cs = list(all_cycles(set(range(2*k + 1)), edges))
    assert len(all_cs) == k + 2**k
    assert all(sum(w[e] for e in cycle_edges(c)) == 1 for c in all_cs)
    assert sum(w.values()) == 1 + Fraction(k, 2)
    # The two long cycles cover all edges, and a nonnegative dual proves
    # the fractional covering (rather than partitioning) optimum is 2.
    assert set(cycle_edges(dcycle)) | set(cycle_edges(tcycle)) == edges
    wc = {e: Fraction(0) for e in edges}
    for i in (0, 1):
        wc[direct[i]] = Fraction(1, 2)
        wc[detour[i][0]] = Fraction(1, 2)
    assert sum(wc.values()) == 2
    assert all(sum(wc[e] for e in cycle_edges(c)) <= 1 for c in all_cs)
    return len(edges), len(all_cs), sum(w.values())


for k in (3, 5, 8):
    m, number_cycles, value = signed_dual_chain(k)
    print(f'signed-dual chain k={k}: n={2*k+1}, m={m}, cycles={number_cycles}, '
          f'fractional partition={value}, fractional cover=2, integral partition=k+1.')


def mobius_ladder(m):
    assert m >= 3 and m % 2 == 1
    n = 2*m
    matchings = [
        {edge(2*i, 2*i+1) for i in range(m)},
        {edge(2*i+1, (2*i+2) % n) for i in range(m)},
        {edge(i, i+m) for i in range(m)},
    ]
    assert all(len(a) == m for a in matchings)
    assert all(len({v for e in a for v in e}) == n for a in matchings)
    edges = set.union(*matchings)
    assert len(edges) == 3*m
    cycles = [matchings[i] | matchings[j] for i, j in ((0,1), (0,2), (1,2))]
    assert all(len(c) == n and len(components(set(range(n)), c)) == 1 for c in cycles)
    assert Counter(e for c in cycles for e in c) == {e: 2 for e in edges}
    # Cycle 0 plus the matching 2 is an integral partition of size m+1.
    assert cycles[0] | matchings[2] == edges and not (cycles[0] & matchings[2])
    return n, len(edges), Fraction(3,2), m+1


for m in (3, 5, 7, 11, 21):
    n, edges, f, integer = mobius_ladder(m)
    print(f'Möbius ladder m={m}: n={n}, m_edges={edges}, fractional={f}, '
          f'odd-cut LP and integral={integer}.')


def bipartite_prime(p, t):
    # For these checks p is odd prime. A and each B block are Z/pZ.
    assert p > 2 and all(p % d for d in range(2, p))
    aa = [(0, i) for i in range(p)]
    bb = [(1, r, j) for r in range(t) for j in range(p)]
    edges = {edge(a, b) for a in aa for b in bb}
    frac_counts = Counter()
    integral_counts = Counter()
    for r in range(t):
        def offset_edges(offset):
            return {edge((0, i), (1, r, (i + offset) % p)) for i in range(p)}
        for h in range(p):
            z = offset_edges(h) | offset_edges((h + 1) % p)
            assert len(z) == 2*p and len(components(set(aa) | {(1, r, j) for j in range(p)}, z)) == 1
            frac_counts.update(z)
        integral_counts.update(offset_edges(0))
        for h in range(1, (p+1)//2):
            z = offset_edges(h) | offset_edges((-h) % p)
            assert len(z) == 2*p and len(components(set(aa) | {(1, r, j) for j in range(p)}, z)) == 1
            integral_counts.update(z)
    assert frac_counts == {e: 2 for e in edges}
    assert integral_counts == {e: 1 for e in edges}
    b = p*t
    return p+b, Fraction(b, 2), b + Fraction((p-1)*b, 2*p)


for p in (3, 5, 7):
    n, f, integer = bipartite_prime(p, p)
    print(f'K_{{p,p²}}, p={p}: n={n}, fractional={f}, integral={integer}.')
print('All exact checks passed.')
