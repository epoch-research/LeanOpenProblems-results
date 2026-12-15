#!/usr/bin/env python3
"""Exact certificates for HeavyDual184Research.md.

Run from the project root:
    python3 -B Submission/HeavyDual184ResearchVerify.py
    python3 -B Submission/HeavyDual184ResearchVerify.py --exhaustive

The default checker uses only the standard library.  The optional exhaustive
run enumerates every undirected simple cycle of a 32+2-vertex core; its
vertices are much fewer than those of the padded graph.  No numerical LP
solver is used.  Infinite assertions require the proofs in the note.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations
from math import factorial, gcd


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def cycle_edges(vertices):
    assert len(vertices) >= 3
    assert len(set(vertices)) == len(vertices), vertices
    es = {edge(vertices[i], vertices[(i + 1) % len(vertices)])
          for i in range(len(vertices))}
    assert len(es) == len(vertices)
    return es


def ceilq(x):
    return -(-x.numerator // x.denominator)


def determinant(matrix):
    """Exact determinant of a square matrix, using rational elimination."""
    n = len(matrix)
    assert all(len(row) == n for row in matrix)
    M = [[Q(x) for x in row] for row in matrix]
    ans = Q(1)
    for j in range(n):
        pivot_row = next((i for i in range(j, n) if M[i][j]), None)
        if pivot_row is None:
            return Q(0)
        if pivot_row != j:
            M[j], M[pivot_row] = M[pivot_row], M[j]
            ans = -ans
        pivot = M[j][j]
        ans *= pivot
        for i in range(j + 1, n):
            factor = M[i][j] / pivot
            for k in range(j, n):
                M[i][k] -= factor * M[j][k]
    return ans


def simple_cycles(adj):
    """Each undirected simple cycle once, by least vertex and orientation."""
    for start in range(len(adj)):
        path = [start]
        seen = {start}

        def dfs(v):
            for w in adj[v]:
                if w == start:
                    if len(path) >= 3 and path[1] < path[-1]:
                        yield tuple(path)
                elif w > start and w not in seen:
                    seen.add(w)
                    path.append(w)
                    yield from dfs(w)
                    path.pop()
                    seen.remove(w)

        yield from dfs(start)


def graph_adj(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        adj[u].add(v)
        adj[v].add(u)
    return adj


def num_components(n, edges):
    adj = graph_adj(n, edges)
    unseen = set(range(n))
    cc = 0
    while unseen:
        cc += 1
        todo = [unseen.pop()]
        while todo:
            v = todo.pop()
            for w in adj[v]:
                if w in unseen:
                    unseen.remove(w)
                    todo.append(w)
    return cc


def connected_after_each_vertex_removed(n, edges):
    adj = graph_adj(n, edges)
    if n < 3:
        return False
    for deleted in range(n):
        start = (deleted + 1) % n
        seen = {start}
        todo = [start]
        while todo:
            v = todo.pop()
            for w in adj[v]:
                if w != deleted and w not in seen:
                    seen.add(w)
                    todo.append(w)
        if len(seen) != n - 1:
            return False
    return True


def make_factor(N, step):
    assert N % 2 == 0 and 0 < step < N // 2 and gcd(N, step) == 1
    order = [(i * step) % N for i in range(N)]
    assert len(set(order)) == N
    return order, cycle_edges(order)


def make_core(N, h, steps):
    assert N % 2 == h % 2 == 0 and h >= 2
    hubs = list(range(N, N + h))
    factors, guard = [], set()
    for step in steps:
        order, es = make_factor(N, step)
        assert not (guard & es)
        guard |= es
        factors.append((order, es))
    d = 2 * len(steps)
    spoke = {edge(a, v) for a in hubs for v in range(N)}
    assert not (spoke & guard)
    assert len(guard) == N * d // 2 and len(spoke) == h * N
    core = guard | spoke
    deg = Counter(v for e in core for v in e)
    assert all(deg[v] == h + d for v in range(N))
    assert all(deg[a] == N for a in hubs)
    return hubs, factors, guard, spoke, core


def linked_cycle(hubs, paths):
    """A cycle alternating all hubs with pairwise vertex-disjoint paths."""
    assert len(paths) == len(hubs)
    out = [hubs[0]]
    for j, path in enumerate(paths):
        assert path
        out.extend(path)
        if j + 1 < len(hubs):
            out.append(hubs[j + 1])
    cycle_edges(out)  # simplicity, including the closing edge
    return out


def check_padding(N, h, d, core):
    """Actually instantiate the private triangles, on modest examples."""
    assert N - h - d >= 0 and (N - h - d) % 2 == 0
    out = set(core)
    nextv = N + h
    for v in range(N):
        for _ in range((N - h - d) // 2):
            u, w = nextv, nextv + 1
            nextv += 2
            out.update({edge(v, u), edge(u, w), edge(w, v)})
    n_formula = N * (N - h - d + 1) + h
    assert nextv == n_formula and nextv % 2 == 0
    deg = Counter(v for e in out for v in e)
    assert all(deg[v] == N for v in range(N + h))
    assert all(deg[v] == 2 for v in range(N + h, nextv))
    assert all(deg[v] % 2 == 0 for v in range(nextv))
    assert num_components(nextv, out) == 1
    return nextv, out


def check_uniqueness_comparisons(N, h, k, hubs, factors, core):
    """Verify the actual heavy cycles used to force y_e <= y_f.

    For each Hamilton factor and every ordered pair of its distinct edges,
    choose a (k-1)-edge interval adjacent to f and vertex-disjoint from e.
    The extra h-2 rim paths are singletons.  All these are genuine simple
    cycles of length k+2h, not just formal inequalities.
    """
    tested = 0
    for order, factor_edges in factors:
        for f in range(N):
            ff = edge(order[f], order[(f + 1) % N])
            assert ff in factor_edges
            candidates = [
                [order[(f - k + 1 + j) % N] for j in range(k)],
                [order[(f + 1 + j) % N] for j in range(k)],
            ]
            for e in range(N):
                if e == f:
                    continue
                ee = [order[e], order[(e + 1) % N]]
                path = next((P for P in candidates if not set(P).intersection(ee)), None)
                assert path is not None, (N, k, f, e)
                used = set(path) | set(ee)
                unused = [v for v in range(N) if v not in used]
                assert len(unused) >= h - 2
                paths = [path, ee] + [[v] for v in unused[:h - 2]]
                cyc = linked_cycle(hubs, paths)
                es = cycle_edges(cyc)
                assert es <= core and len(cyc) == k + 2 * h
                # The (k-1)-path together with f is a k-edge factor interval.
                assert len(cycle_edges_for_path(path) | {ff}) == k
                tested += 1
    return tested


def cycle_edges_for_path(path):
    return {edge(path[i], path[i + 1]) for i in range(len(path) - 1)}


def check_guard_family(N, h, steps, c, *, actual_padding=False,
                       compare_all=False, exhaustive=False):
    c = Q(c)
    d = 2 * len(steps)
    r = ceilq(c * N)
    k = r - 2 * h
    assert 0 < c < Q(1, 4)
    assert N % 2 == h % 2 == d % 2 == 0
    assert N >= h + d and k > max(2, d) and k >= h
    assert N >= 2 * k + 1
    hubs, factors, guard, spoke, core = make_core(N, h, steps)
    assert connected_after_each_vertex_removed(N + h, core)
    n = N * (N - h - d + 1) + h
    assert n % 2 == 0
    if actual_padding:
        n2, _ = check_padding(N, h, d, core)
        assert n2 == n

    counts = Counter()
    selected_count = 0
    for order, factor in factors:
        for i in range(N):
            long_path = [order[(i + j) % N] for j in range(k + 1)]
            singletons = [[order[(i + k + j) % N]] for j in range(1, h)]
            cyc = linked_cycle(hubs, [long_path] + singletons)
            es = cycle_edges(cyc)
            assert es <= core and len(cyc) == r
            assert len(es & factor) == k
            assert len(es & guard) == k and len(es & spoke) == 2 * h
            counts.update(es)
            selected_count += 1
    assert selected_count == N * len(factors)
    assert all(counts[e] == k for e in guard)
    assert all(counts[e] == d for e in spoke)
    assert Q(d, k) < 1
    primal = Q(h * N) * (1 - Q(d, k))
    dual = Q(h * N) - Q(2 * h, k) * len(guard)
    assert primal == dual

    # Every conceivable heavy core cycle has t<=2h spoke edges and
    # q=|C|-t>=k guard edges.  Check that the displayed signed dual is
    # nonpositive on the larger set of all such integer signatures.
    for t in range(0, 2 * h + 1, 2):
        for length in range(r, N + h + 1):
            q = length - t
            if q >= 0:
                assert q >= k
                assert k * t - 2 * h * q <= 0

    # Explicit pointwise support: a guard Hamilton cycle covers its edges;
    # a hub plus N-1 factor edges covers every spoke at that hub.
    assert factors
    order, _ = factors[0]
    for j, v in enumerate(order):
        arc = [order[(j + x) % N] for x in range(N)]
        for hub in hubs:
            cyc = [hub] + arc
            es = cycle_edges(cyc)
            assert edge(hub, v) in es and es <= core
            assert Q(len(cyc), N) > 1 > c
    assert all(Q(N, N) >= c for _ in factors)
    assert 1 + Q(1, N) >= c  # each private triangle

    comparison_count = 0
    if compare_all:
        comparison_count = check_uniqueness_comparisons(
            N, h, k, hubs, factors, core)
    if exhaustive:
        assert h == 2 and d == 2
        adj = graph_adj(N + h, core)
        all_count = heavy_count = 0
        for cyc in simple_cycles(adj):
            all_count += 1
            es = cycle_edges(cyc)
            t = len(es & spoke)
            q = len(es & guard)
            assert t + q == len(cyc) and t <= 2 * h
            if Q(len(cyc), N) >= c:
                heavy_count += 1
                assert k * t - 2 * h * q <= 0
        assert all_count == 319921 and heavy_count == 313537
        print(f"  exhaustive core: {all_count} cycles, {heavy_count} heavy")

    print(f"guard N={N}, h={h}, d={d}, c={c}, k={k}, n={n}, "
          f"negative edges={len(guard)}, y_guard={-Q(2*h,k)}, "
          f"fractional deficit={primal}, comparisons={comparison_count}")
    return (n, k, primal, (hubs, factors, guard, spoke, core))


def check_exact_ring_rounding(N, h, c):
    c = Q(c)
    d = 2
    r = ceilq(c * N)
    k = r - 2 * h
    hubs, factors, guard, spoke, core = make_core(N, h, [1])
    assert k > max(d, 2) and k >= h and N >= 2 * k + 1
    s, rem = divmod(N, k)
    lengths = [k + rem] + [k] * (s - 1)
    assert s >= 2 and sum(lengths) == N and min(lengths) >= h
    boundaries = [0]
    for length in lengths:
        boundaries.append(boundaries[-1] + length)
    used = set()
    for i in range(s):
        start, end = boundaries[i], boundaries[i + 1]
        long_path = [j % N for j in range(start, end + 1)]
        # Use distinct internal vertices of the next segment, not endpoints.
        j = (i + 1) % s
        next_start = boundaries[j]
        singletons = [[(next_start + x) % N] for x in range(1, h)]
        cyc = linked_cycle(hubs, [long_path] + singletons)
        es = cycle_edges(cyc)
        assert len(cyc) >= r and es <= core and not (used & es)
        used |= es
    assert guard <= used
    assert len(used & spoke) == 2 * h * s
    integral = h * N - 2 * h * s
    fractional = Q(h * N) * (1 - Q(2, k))
    assert integral - fractional == 2 * h * (Q(N, k) - s)
    assert len(core - used) == integral
    print(f"ring rounding N={N}, h={h}, c={c}, k={k}, "
          f"fractional={fractional}, integral={integral}, gap={integral-fractional}")
    return fractional, integral


def check_shared_padding(N, h, steps, c):
    """Show the cheap shared padding kills the signed witness, and give an
    actual full heavy integral partition of the resulting regular graph."""
    c = Q(c)
    d = 2 * len(steps)
    r = ceilq(c * N)
    k = r - 2 * h
    hubs, factors, guard, spoke, core = make_core(N, h, steps)
    q = N - h - d
    assert q >= 0 and q % 2 == 0
    pads = list(range(N + h, N + h + q))
    A = hubs + pads
    assert len(A) == N - d and len(A) % 2 == 0
    cross = {edge(a, v) for a in A for v in range(N)}
    G = cross | guard
    assert len(G) == N * (N - d) + d * N // 2
    deg = Counter(v for e in G for v in e)
    assert all(deg[v] == N for v in range(N + len(A)))
    assert (N + len(A)) % 2 == 0

    # The failed dual sets padding edges to zero.  This heavy cycle uses
    # two positive original hub-spokes and no negative guard edge.
    t = ceilq(Q(r - 2, 2))
    assert 1 <= t <= q and t + 1 <= N
    witness = [hubs[0], 0]
    for j in range(t):
        witness.extend([pads[j], j + 1])
    es = cycle_edges(witness)
    assert es <= G and len(witness) >= r and not (es & guard)
    assert len(es & spoke) == 2
    signed_value = Q(len(es & spoke)) - Q(2 * h, k) * len(es & guard)
    assert signed_value == 2

    # K_{a,N}: even translates of the displayed alternating cycle.
    used = set()
    a = len(A)
    for j in range(N // 2):
        cyc = []
        for i in range(a):
            cyc.extend([A[i], (2 * j + i) % N])
        es = cycle_edges(cyc)
        assert es <= cross and not (used & es)
        assert Q(len(cyc), N) >= c
        used |= es
    assert used == cross
    for order, factor in factors:
        assert not (used & factor)
        assert Q(len(order), N) >= c
        used |= factor
    assert used == G
    print(f"shared padding N={N}, h={h}, d={d}, n={N+a}: "
          f"dual violation={signed_value}, full heavy partition "
          f"cycles={N//2 + d//2}")


def matching(q, j):
    return {edge(x, q + (x + j) % q) for x in range(q)}


def matching_pair_cycle(q, a, b):
    assert a % q != b % q and gcd(a - b, q) == 1
    out = []
    x = 0
    for _ in range(q):
        out.extend([x, q + (x + a) % q])
        x = (x + a - b) % q
    assert x == 0
    es = cycle_edges(out)
    assert es == matching(q, a) | matching(q, b)
    return es


def is_prime(q):
    return q >= 2 and all(q % p for p in range(2, int(q**0.5) + 1))


def check_support_rounding(q):
    assert is_prime(q) and q >= 7
    k = 2 * (q // 6)
    assert k > 0 and k % 2 == 0 and 3 * k <= q
    ms = [matching(q, j) for j in range(3 * k)]
    G = set().union(*ms)
    assert len(G) == 3 * k * q
    support, per_edge = [], Counter()
    for i in range(k):
        block = []
        for a, b in [(0, 1), (0, 2), (1, 2)]:
            es = matching_pair_cycle(q, 3 * i + a, 3 * i + b)
            block.append(es)
            per_edge.update(es)
        assert all(len(block[a] & block[b]) == q
                   for a in range(3) for b in range(a))
        support.append(block)
    assert set(per_edge) == G and set(per_edge.values()) == {2}
    assert Q(2 * q, 3 * k) > 1
    # One supported cycle per block is maximum and attains the bound.
    chosen = set()
    for block in support:
        assert not (chosen & block[0])
        chosen |= block[0]
    assert len(G - chosen) == k * q
    # Keep one original cycle in every block, pair the leftover matchings.
    full = set(chosen)
    for i in range(0, k, 2):
        es = matching_pair_cycle(q, 3 * i + 2, 3 * (i + 1) + 2)
        assert not (full & es)
        full |= es
    assert full == G
    print(f"support q={q}, n={2*q}, k={k}, residual within support={k*q}, "
          f"global residual=0")


def check_linear_intersection_rounding(q):
    """Connected even-regular example, with support-cycle intersections
    at most one edge, but quadratic residual for any support-only rounding.
    """
    assert is_prime(q) and q >= 5
    r = next(g for g in range(2, q)
             if len({pow(g, j, q) for j in range(q - 1)}) == q - 1)
    a = pow(1 + r, -1, q)
    assert r not in (1, q - 1) and (2 * a - 1) % q != 0

    # The linear map from unordered cycle-index pairs to unordered clique
    # vertex pairs must be a bijection.  It identifies each shared edge.
    labeled = {}
    for i in range(q):
        for j in range(i + 1, q):
            t = j - i
            u = (i + a * t) % q
            v = (i + (1 - a) * t) % q
            e = edge(u, v)
            assert e not in labeled
            labeled[e] = frozenset((i, j))
    clique = {edge(i, j) for i in range(q) for j in range(i + 1, q)}
    assert set(labeled) == clique

    powers = [pow(r, t, q) for t in range(q - 1)]
    assert len(set(powers)) == q - 1
    local, local_orders = [], []
    for i in range(q):
        C = [(i + x) % q for x in powers]
        E = cycle_edges(C)
        assert len(C) == q - 1 and i not in C
        assert E == {e for e, pair in labeled.items() if i in pair}
        local.append(E)
        local_orders.append(C)
    assert all(len(local[i] & local[j]) == 1
               for i in range(q) for j in range(i))

    # Exact rank certificate: use the q active edge constraints indexed by
    # pairs {i,i+1}.  Their q-by-q matrix is I+P for an odd cyclic shift,
    # with determinant 2.  The cross cycle has its own independent active
    # edge.  Together with the zero coordinates, this proves extremality.
    pairs = set(labeled.values())
    assert all(frozenset((i, (i + 1) % q)) in pairs for i in range(q))
    mat = [[int(j == i or j == (i + 1) % q) for j in range(q)]
           for i in range(q)]
    assert determinant(mat) == 2

    second = [{edge(u + q, v + q) for u, v in C} for C in local]
    cross = matching_pair_cycle(q, 0, 1)
    G = clique | {edge(u + q, v + q) for u, v in clique} | cross
    deg = Counter(v for e in G for v in e)
    assert len(G) == q * (q + 1) and all(deg[v] == q + 1 for v in range(2 * q))
    assert q % 2 == 1 and all(deg[v] % 2 == 0 for v in range(2 * q))
    assert connected_after_each_vertex_removed(2 * q, G)
    assert Q(q - 1, q + 1) >= Q(1, 2)
    assert Q(2 * q, q + 1) > 1

    # One half of every local cycle and one of the cross cycle partitions G.
    loads = Counter()
    for E in local + second:
        for e in E:
            loads[e] += Q(1, 2)
    for e in cross:
        loads[e] += 1
    assert set(loads) == G and all(x == 1 for x in loads.values())
    support = local + second + [cross]
    coeff = [Q(1, 2)] * (2 * q) + [Q(1)]
    actual_collision = Q(0)
    for i, E in enumerate(support):
        for j in range(i):
            intersection = E & support[j]
            assert len(intersection) <= 1
            if intersection:
                actual_collision += coeff[i] * coeff[j] * min(len(E), len(support[j]))
    assert actual_collision == Q(q * (q - 1)**2, 4)
    chosen = local[0] | second[0] | cross
    assert len(G - chosen) == (q - 1) * (q - 2)
    # Every two local cycles in the same copy meet; other support pairs
    # are edge-disjoint.  Thus this is the exact support-only minimum.

    # New Hamilton cycles in each clique plus the cross cycle cover G.
    full = set(cross)
    for shift in (0, q):
        for C in walecki(q):
            E = cycle_edges([v + shift for v in C])
            assert not (full & E)
            assert Q(len(C), q + 1) >= Q(1, 2)
            full |= E
    assert full == G
    collision = Q(q * (q - 1)**2, 4)
    print(f'linear-intersection support q={q}, n={2*q}, root={r}, '
          f'residual={len(G-chosen)}, Q={collision}, global residual=0')
    check_switched_half_support(q, local_orders, local, labeled, clique)


def check_switched_half_support(q, orders, local, labeled, clique):
    """All support coefficients are 1/2, every edge occurs twice, and
    support pairs meet in at most two edges, on a connected even graph.
    """
    removed = next(e for e, pair in labeled.items() if pair == frozenset((0, 1)))
    s, t = removed

    def cut_path(C):
        j = next(j for j in range(len(C))
                 if edge(C[j], C[(j + 1) % len(C)]) == removed)
        P = [C[(j + 1 + k) % len(C)] for k in range(len(C))]
        if P[0] != s:
            P.reverse()
        assert P[0] == s and P[-1] == t
        assert cycle_edges_for_path(P) == cycle_edges(C) - {removed}
        return P

    cross = {edge(s, s + q), edge(t, t + q)}
    second = {edge(u + q, v + q) for u, v in clique - {removed}}
    G = (clique - {removed}) | second | cross
    deg = Counter(v for e in G for v in e)
    assert len(G) == q * (q - 1)
    assert all(deg[v] == q - 1 and deg[v] % 2 == 0 for v in range(2 * q))
    assert connected_after_each_vertex_removed(2 * q, G)

    group_a = local[2:]
    group_b = [{edge(u + q, v + q) for u, v in E} for E in group_a]
    mixed = []
    for i in (0, 1):
        P = cut_path(orders[i])
        C = P + [v + q for v in reversed(P)]
        mixed.append(cycle_edges(C))
        assert len(C) == 2 * (q - 1)
    support = group_a + group_b + mixed
    assert len(support) == 2 * q - 2
    per_edge = Counter(e for C in support for e in C)
    assert set(per_edge) == G and set(per_edge.values()) == {2}
    assert all(Q(len(C), q - 1) >= 1 for C in support)
    assert mixed[0] & mixed[1] == cross
    collision = Q(0)
    for i, C in enumerate(support):
        for D in support[:i]:
            common = C & D
            assert len(common) <= 2
            if common:
                collision += Q(min(len(C), len(D)), 4)
    assert collision == Q(q * (q - 1)**2, 4)
    assert all(len(C & D) == 1 for C in group_a + group_b for D in mixed)

    # A full-rank active-constraint minor proves this half-integral point
    # extreme, even in the polytope containing every heavy cycle.
    selected_edges = []
    for group in (group_a, group_b):
        for i in range(len(group)):
            common = group[i] & group[(i + 1) % len(group)]
            assert len(common) == 1
            selected_edges.append(next(iter(common)))
    for D in mixed:
        common = D & group_a[0]
        assert len(common) == 1
        selected_edges.append(next(iter(common)))
    minor = [[int(e in C) for C in support] for e in selected_edges]
    assert abs(determinant(minor)) == 4

    # Each unaffected clique group is a conflict clique; either mixed cycle
    # conflicts with all other support cycles.  Both candidate optimum forms
    # cover exactly 2(q-1) edges and leave (q-1)(q-2).
    for group in (group_a, group_b):
        assert all(len(group[i] & group[j]) == 1
                   for i in range(len(group)) for j in range(i))
    chosen = group_a[0] | group_b[0]
    assert len(chosen) == len(mixed[0]) == 2 * (q - 1)
    assert len(G - chosen) == (q - 1) * (q - 2)

    # Splice the two Walecki factors containing the removed edges; keep all
    # the other factors unchanged.  This gives a full heavy partition.
    full = set()
    spliced = 0
    for C in walecki(q):
        es = cycle_edges(C)
        if removed in es:
            P = cut_path(C)
            C2 = P + [v + q for v in reversed(P)]
            es2 = cycle_edges(C2)
            assert not (full & es2) and Q(len(C2), q - 1) > 1
            full |= es2
            spliced += 1
        else:
            for shift in (0, q):
                es2 = {edge(u + shift, v + shift) for u, v in es}
                assert not (full & es2) and Q(len(C), q - 1) > 1
                full |= es2
    assert spliced == 1 and full == G
    print(f'all-half switched support q={q}, n={2*q}, '
          f'residual={len(G-chosen)}, rank determinant=4, global residual=0')


def walecki(N):
    assert N >= 3 and N % 2 == 1
    m = (N - 1) // 2
    inf = 2 * m
    out = []
    for j in range(m):
        residues = [j]
        for t in range(1, m):
            residues.extend([(j - t) % (2 * m), (j + t) % (2 * m)])
        residues.append((j - m) % (2 * m))
        cyc = [inf] + residues
        assert len(cyc) == N
        out.append(cyc)
    return out


def subdivide_edge(cycle, a, b, w):
    out = []
    changed = 0
    for i, v in enumerate(cycle):
        out.append(v)
        if {v, cycle[(i + 1) % len(cycle)]} == {a, b}:
            out.append(w)
            changed += 1
    assert changed <= 1
    return out, changed


def check_anchor_cover(N):
    """K_N with one edge subdivided, exact rooted fractional cover."""
    assert N % 2 == 1 and N >= 5
    a, b, w = 0, 1, N
    G = {edge(i, j) for i in range(N) for j in range(i + 1, N)
         if {i, j} != {a, b}}
    G |= {edge(a, w), edge(b, w)}
    assert connected_after_each_vertex_removed(N + 1, G)
    vertices = list(range(2, N))
    cnt = Counter()
    number = 0
    for perm in permutations(vertices):
        cyc = [a, w, b] + list(perm)
        es = cycle_edges(cyc)
        assert es <= G
        cnt.update(es)
        number += 1
    assert number == factorial(N - 2)
    coef = Q(N - 2, number)
    assert sum([coef] * number) == N - 2
    for e in G:
        load = cnt[e] * coef
        if w in e:
            assert load == N - 2
        elif a in e or b in e:
            assert load == 1
        else:
            assert load == 2
    # The rooted-cover dual: give length 1 to ax, x!=a,b, and 0 elsewhere.
    assert sum(1 for e in G if a in e and w not in e) == N - 2
    # Rooted packing: total coefficient <=1; all such cycles have <=N+1 edges.
    assert len(G) - (N + 1) == N * (N - 3) // 2

    full = set()
    subdivided = 0
    for C in walecki(N):
        C, changed = subdivide_edge(C, a, b, w)
        subdivided += changed
        es = cycle_edges(C)
        assert es <= G and not (full & es)
        mass = sum((Q(1, 2) if v == w else Q(1, N - 1)) for v in C)
        assert mass > 1
        full |= es
    assert subdivided == 1 and full == G
    print(f"anchor clique N={N}, n={N+1}, exact rooted cover={N-2}, "
          f"rooted packing deficit={N*(N-3)//2}, global residual=0")


def check_two_measure_counterexample():
    """K4's two distinct Hamilton cycles, with each edge subdivided.

    The graph is simple and 2-connected.  The integer table is exactly the
    19-cycle certificate in the note; padding and subdivisions then realize
    the same failure with original-degree vertex weights.
    """
    A = [0, 1, 2, 3]
    B = [0, 2, 3, 1]
    wa, wb = [4, 2, 2, 1], [3, 3, 0, 1]
    G = set()
    for i in range(4):
        for cycle, mid in [(A, 4 + i), (B, 8 + i)]:
            u, v = cycle[i], cycle[(i + 1) % 4]
            G |= {edge(u, mid), edge(mid, v)}
    assert connected_after_each_vertex_removed(12, G)
    adj = graph_adj(12, G)
    records = []
    for C in simple_cycles(adj):
        a_value = sum(wa[i] for i in range(4) if 4 + i in C)
        b_value = sum(wb[i] for i in range(4) if 8 + i in C)
        records.append((a_value, b_value))
        assert not (2 * a_value >= sum(wa) and 2 * b_value >= sum(wb))
    assert len(records) == 19
    assert max(b for a, b in records if a >= 5) == 3
    # Degree-180 padding: A_i gets 20*wa_i internal vertices, each core
    # vertex reaches degree 180 with private triangles; no mixed cycles.
    L, D = 20, 180
    core_vertices = 4 + L * sum(wa) + 4
    triangles = 4 * ((D - 4) // 2) + (core_vertices - 4) * ((D - 2) // 2)
    assert core_vertices == 188 and triangles == 16728
    n = core_vertices + 2 * triangles
    A_mass = Q(4 + L * sum(wa), D)
    assert n == 33644 and A_mass > 1
    assert Q(4 * L + 8, D) < A_mass / 2
    print(f"two-measure merger: {len(records)} cycle signatures; "
          f"original-degree realization n={n}, W(A)={A_mass}, "
          f"no cycle retains both halves")


def check_deletion_lemma_sample():
    """Exact unsupported set in a sparse subgraph of original K_24,24."""
    N = 24
    c = Q(1, 5)
    V = 2 * N
    G = {edge(a, N + b) for a in range(N) for b in range(N)}
    J = set()
    J |= {edge(a, N + b) for a in range(2) for b in range(4)}
    J |= {edge(a, N + b) for a in range(2, 5) for b in range(4, 7)}
    J.add(edge(5, N + 7))
    F = G - J
    adj = graph_adj(V, J)
    heavy_edges = set()
    for cyc in simple_cycles(adj):
        if Q(len(cyc), N) >= c:
            heavy_edges |= cycle_edges(cyc)
    unsupported = J - heavy_edges
    assert len(J) == 18 and len(unsupported) == 9
    rank = V - num_components(V, J)
    assert rank == 11
    assert (1 - 4 * c) * len(unsupported) <= 2 * rank + 4 * c * len(F)
    print(f"deletion bound sample: |J|={len(J)}, |F|={len(F)}, "
          f"unsupported={len(unsupported)}, rank(J)={rank}")


def check_two_edge_lifting(c, q):
    """Even 2-connected graph with two individually supported edges whose
    unique common cycle is light, but which has a full heavy partition.
    """
    c = Q(c)
    assert q >= 2 and q % 2 == 0 and q * c > 4
    u, v, x, y = 0, 1, 2, 3
    groups = {z: list(range(4 + i*q, 4 + (i+1)*q))
              for i, z in enumerate((x, y, v))}
    n = 4 + 3*q
    G = {edge(u, x), edge(u, y), edge(x, v), edge(y, v)}
    for z, vs in groups.items():
        for p in vs:
            G.update({edge(u, p), edge(p, z)})
    deg = Counter(w for e in G for w in e)
    assert deg[u] == 2 + 3*q and all(deg[z] == 2 + q for z in (x, y, v))
    assert all(deg[p] == 2 for vs in groups.values() for p in vs)
    assert n % 2 == 0 and all(deg[w] % 2 == 0 for w in range(n))
    assert connected_after_each_vertex_removed(n, G)
    # Removing u leaves a tree: the unique x-y path is x-v-y.
    remainder = {e for e in G if u not in e}
    assert len(remainder) == n - 2
    adj = graph_adj(n, remainder)
    seen, todo = {x}, [x]
    while todo:
        a = todo.pop()
        for b in adj[a]:
            if b not in seen:
                seen.add(b)
                todo.append(b)
    assert len(seen) == n - 1 and u not in seen
    mass_common = Q(1, 2+3*q) + 3*Q(1, 2+q)
    assert mass_common < c
    # Two four-cycles use the core edges; pair all remaining two-edge paths.
    chosen = set()
    special = [groups[v][0], groups[v][1]]
    cycles = [[u, x, v, special[0]], [u, y, v, special[1]]]
    for z, vs in groups.items():
        available = vs[2:] if z == v else vs
        cycles.extend([u, available[i], z, available[i+1]]
                      for i in range(0, len(available), 2))
    for cyc in cycles:
        es = cycle_edges(cyc)
        assert es <= G and not (chosen & es)
        assert sum(Q(1, deg[w]) for w in cyc) > Q(1, 2) >= c
        chosen |= es
    assert chosen == G
    print(f'two-edge lift c={c}, q={q}, n={n}, '
          f'unique common mass={mass_common}, full residual=0')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--exhaustive', action='store_true',
                        help='also enumerate all 319,921 cycles of the N=32 core')
    args = parser.parse_args()
    check_deletion_lemma_sample()
    check_two_edge_lifting(Q(1, 5), 22)
    check_two_edge_lifting(Q(1, 20), 100)
    check_guard_family(32, 2, [1], Q(1, 5), actual_padding=True,
                       compare_all=True, exhaustive=args.exhaustive)
    check_guard_family(64, 2, [1, 3], Q(1, 5), actual_padding=True,
                       compare_all=True)
    check_guard_family(128, 4, [1, 3, 5, 7], Q(1, 5), compare_all=True)
    check_guard_family(512, 2, [1, 3, 5, 7], Q(1, 20))
    for N, h in [(32, 2), (50, 2), (100, 4), (150, 6)]:
        f, z = check_exact_ring_rounding(N, h, Q(1, 5))
        if N % 50 == 0 and h == 2 * (N // 50):
            t = N // 50
            assert f == 100 * t * t - Q(100 * t, 3)
            assert z == 100 * t * t - 32 * t
    check_shared_padding(64, 2, [1, 3], Q(1, 5))
    check_shared_padding(128, 4, [1, 3, 5, 7], Q(1, 5))
    for q in [7, 11, 13, 17, 19, 23, 29]:
        check_support_rounding(q)
    for q in [5, 7, 11, 13, 17, 19, 23, 29]:
        check_linear_intersection_rounding(q)
    for N in [5, 7, 9]:
        check_anchor_cover(N)
    check_two_measure_counterexample()
    print('All exact HeavyDual184 certificates passed.')


if __name__ == '__main__':
    main()
