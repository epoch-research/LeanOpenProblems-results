#!/usr/bin/env python3
"""Finite certificates for LinkedReservoir184Research.md.

These checks do not prove the all-orders theorems or the external Lovasz,
CFS, bipartite-partition, linkedness, or vertex-sampling inputs.  They check
actual sample-layer routes under faults, batch edge accounting, finite graph
cuts, exact rational fractional flows, and independent small integer-flow
feasibility calculations.  Uses networkx, numpy, and scipy/HiGHS.
"""

from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, exp, factorial, log, log2, sqrt
from random import Random

import networkx as nx
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix

from EndpointRebalancing184Verify import (
    check_edge_partition, cycle_edges, path_edges, reselect,
)
from Original184Verify import (
    complete_edges, edge, euclid_bipartite, even_complete_decomposition, walecki,
)
from HierarchyRouter184Verify import product_partition


def degrees(edges):
    d = Counter(v for e in edges for v in e)
    return max(d.values(), default=0)


def make_layers(adj, s):
    """Exactly the fixed original-graph layers in the paper proof."""
    n = len(adj)
    s = Fraction(s)
    ans = []
    for root in range(n):
        first = {root} | adj[root]
        curr = set(first)
        stages = []
        while 4 * len(curr) < 3 * n:
            new = {v for v in range(n) if v not in curr and
                   4 * n * s.denominator * len(adj[v] & curr)
                   >= s.numerator * len(curr)}
            assert new
            stages.append((set(curr), new))
            curr |= new
        assert 4 * len(curr) >= 3 * n
        ans.append((first, stages, curr))
    return ans


def erase_loops(walk):
    path, loc = [], {}
    for v in walk:
        if v in loc:
            i = loc[v]
            for z in path[i + 1:]:
                del loc[z]
            path = path[:i + 1]
        else:
            loc[v] = len(path)
            path.append(v)
    return path


def layer_descent(adj, data, root, z, U, forbidden_vertices, faults):
    first, stages, _ = data[root]
    walk = [z]
    while walk[-1] not in first:
        v = walk[-1]
        stage = next((old, added) for old, added in stages if v in added)
        old, _ = stage
        choices = sorted(w for w in adj[v] & old & U
                         if w not in forbidden_vertices and edge(v, w) not in faults)
        assert choices
        walk.append(choices[0])
    v = walk[-1]
    assert v != root and root in adj[v] and edge(v, root) not in faults
    walk.append(root)
    assert len(walk) == len(set(walk))
    return walk


def local_sample_routes():
    # Actual layer sample counts are used: the theorem's asymptotic numerical
    # hypotheses deliberately do not hold in small finite test graphs.
    m, per_side = 50, 32
    n = 2 * m
    L, R = set(range(m)), set(range(m, n))
    adj = [set(R) if v in L else set(L) for v in range(n)]
    U = set(range(per_side)) | set(range(m, m + per_side))
    data = make_layers(adj, Fraction(m, 2))
    pred_min = min(len(adj[z] & old & U)
                   for _, stages, _ in data for old, added in stages for z in added)
    inter_min = min(len(data[x][2] & data[y][2] & U)
                    for x, y in combinations(range(n), 2))
    f, w = 3, 4
    assert pred_min == 32 and inter_min == 64
    assert pred_min > w + 3*f + 2 and inter_min > w + 2*f + 2
    candidate_edges = [edge(a, b) for a in sorted(U & L) for b in sorted(U & R)]
    rng = Random(1842026)
    trials, max_len = 0, 0
    for _ in range(800):
        a, b = rng.sample(sorted(U), 2)
        banned = set(rng.sample(sorted(U - {a, b}), w))
        edges = candidate_edges[:]
        rng.shuffle(edges)
        fault_degree = Counter()
        faults = set()
        for x, y in edges:
            if fault_degree[x] < f and fault_degree[y] < f and rng.randrange(2):
                faults.add(edge(x, y))
                fault_degree[x] += 1
                fault_degree[y] += 1
        assert degrees(faults) <= f
        T0 = banned | {a, b}
        T0 |= {v for v in U if v != a and edge(a, v) in faults}
        T0 |= {v for v in U if v != b and edge(b, v) in faults}
        common = (data[a][2] & data[b][2] & U) - T0
        assert common
        z = min(common)
        p = layer_descent(adj, data, a, z, U, T0, faults)
        q = layer_descent(adj, data, b, z, U, T0, faults)
        route = erase_loops(list(reversed(p)) + q[1:])
        assert route[0] == a and route[-1] == b
        assert len(route) == len(set(route)) and set(route) <= U
        assert not (set(route) & banned)
        assert all(v in adj[u] and edge(u, v) not in faults
                   for u, v in zip(route, route[1:]))
        max_len = max(max_len, len(route) - 1)
        trials += 1
    print(f'layer sample: {trials} explicit fault/vertex-avoiding routes, '
          f'predecessor supply {pred_min}, max tested length {max_len}')


def connected_after_faults(adj, faults, removed=()):
    alive = set(range(len(adj))) - set(removed)
    if len(alive) <= 1:
        return True
    seen = {next(iter(alive))}
    todo = deque(seen)
    while todo:
        v = todo.popleft()
        for u in adj[v] & alive:
            if u not in seen and edge(v, u) not in faults:
                seen.add(u)
                todo.append(u)
    return seen == alive


def sampled_fault_exhaustion():
    # Sample 7 of each side of K_8,8 and exhaust all one-edge / one-vertex
    # fault combinations.  Unlike the preceding full-sample test, this also
    # checks proper induced reservoirs and simultaneous two-type faults.
    m, n = 8, 16
    left, right = set(range(m)), set(range(m, n))
    adj = [set(right) if v in left else set(left) for v in range(n)]
    data = make_layers(adj, Fraction(4))
    checks = 0
    for a in combinations(sorted(left), 7):
        for b in combinations(sorted(right), 7):
            U = set(a) | set(b)
            supply = min(len(adj[z] & old & U) for _, stages, _ in data
                         for old, added in stages for z in added)
            intersection = min(len(data[x][2] & data[y][2] & U)
                               for x, y in combinations(U, 2))
            assert supply == 7 and intersection == 14
            assert supply > 1+3*1+2 and intersection > 1+2*1+2
            ids = {v: i for i, v in enumerate(sorted(U))}
            sampled_adj = [set() for _ in U]
            for v in U:
                for w in adj[v] & U:
                    sampled_adj[ids[v]].add(ids[w])
            sample_edges = [edge(ids[v], ids[w]) for v in U
                            for w in adj[v] & U if v < w]
            for e in sample_edges:
                for removed in range(len(U)):
                    assert connected_after_faults(sampled_adj, {e}, {removed})
                    checks += 1
    assert checks == 43904
    print(f'proper induced-sample exhaustion: {checks} edge-plus-vertex faults')


def all_matching_faults():
    # All maximum-degree-1 fault sets of K_6,6.  Actual predecessor supply
    # 6 exceeds w+3f+2=5, so this is a finite non-vacuous local-fault test.
    m = 6
    left, right = set(range(m)), set(range(m, 2*m))
    adj = [set(right) if v in left else set(left) for v in range(2*m)]
    data = make_layers(adj, Fraction(m, 2))
    U = set(range(2*m))
    assert min(len(adj[z] & old & U) for _, st, _ in data
               for old, added in st for z in added) == m
    assert min(len(data[a][2] & data[b][2] & U)
               for a, b in combinations(U, 2)) == 2*m
    count = 0
    for j in range(m + 1):
        for chosen in combinations(range(m), j):
            for rhs in permutations(range(m), j):
                F = {edge(x, m + y) for x, y in zip(chosen, rhs)}
                assert degrees(F) <= 1 and connected_after_faults(adj, F)
                count += 1
    expected = sum(comb(m, j)**2 * factorial(j) for j in range(m + 1))
    assert count == expected == 13327
    print(f'local-fault exhaustion: {count} matchings in K_6,6; every residue connected')


def theorem_arithmetic():
    # A large exact symbolic-scale instance, including the ceilings/floors.
    x, z = 10**9, 10**6
    n, F = x**4, z**2
    s = 40 * x**3 * z
    q = Fraction(1, 4*F)
    b = q * s*s / (8*n)
    assert s <= n and b == 50*x*x and q*s*s == 400*x**6
    k = b.numerator // (100*b.denominator)
    assert k >= b/200 and 22*k < b/4
    assert Fraction(n, k) <= b/8
    assert q*s/2 >= 4*b
    # Check the elementary log-log upper estimate over an initial range.
    for j in range(2, 100001):
        r = int(np.ceil(1 + log2(log2(2*j + 2))))
        b0 = 16*log(2*j)
        assert r <= 4*sqrt(j) and b0 <= 40*sqrt(j)
        assert b0/4 + 3*b0/8 + 2 < b0
        assert 4*j*j*exp(-b0/4) < 1
    log2_F = 5*log2(4097) + 6*log2(log(8194))
    log2_ratio = (2*log2_F - 4096)/36
    assert log2_ratio < -100
    print('threshold arithmetic: b=50 sqrt(n), all batch inequalities exact; '
          f'new/old scale at n=2^4096 is 2^{log2_ratio:.2f} up to constants')


def make_hamming(d, k):
    words = list(product(range(k), repeat=d))
    index = {v: i for i, v in enumerate(words)}
    G = nx.Graph()
    G.add_nodes_from(range(len(words)))
    for v in words:
        for j in range(d):
            for a in range(v[j] + 1, k):
                w = list(v)
                w[j] = a
                G.add_edge(index[v], index[tuple(w)])
    return G


def exact_h(G):
    n = len(G)
    assert n <= 16 and set(G) == set(range(n))
    masks = [sum(1 << w for w in G[v]) for v in range(n)]
    best_num, best_den = None, 1
    for mask in range(1, 1 << n):
        a = mask.bit_count()
        if a > n//2:
            continue
        b, bits = 0, mask
        while bits:
            low = bits & -bits
            v = low.bit_length() - 1
            b += (masks[v] & ~mask).bit_count()
            bits -= low
        if best_num is None or b*best_den < best_num*a:
            best_num, best_den = b, a
    return Fraction(best_num, best_den)


def hamming_and_cubes():
    cases = [(3, 2), (4, 2), (2, 3), (2, 4), (3, 3)]
    exacts = []
    for d, k in cases:
        G = make_hamming(d, k)
        N = k**d
        assert len(G) == N and all(v == d*(k-1) for _, v in G.degree())
        eig = np.linalg.eigvalsh(nx.laplacian_matrix(G).toarray())
        assert abs(eig[1] - k) < 1e-8
        if N <= 16:
            h = exact_h(G)
            assert Fraction(k, 2) <= h <= (k+1)//2
            if k % 2 == 0:
                assert h == Fraction(k, 2)
            exacts.append(f'H({d},{k})={h}')
    # Materialize and verify full edge partitions from prior independent
    # finite product certificates, rather than inferring them from spectra.
    for d, k in [(3, 2), (2, 3), (2, 4), (3, 3)]:
        cycles, singles = product_partition([range(k)] * d)
        assert len(cycles) + len(singles) <= 5*k**d/4
    rng = Random(1843)
    tests = 0
    for d in (3, 5, 7, 9, 11):
        n = 1 << d
        for size in sorted({1, max(1, n // (4*(d+1)))}):
            for _ in range(20):
                U = set(rng.sample(range(n), size))
                covered = set(U)
                for v in U:
                    covered.update(v ^ (1 << j) for j in range(d))
                uncovered = set(range(n)) - covered
                assert len(uncovered) >= n - (d+1)*size
                assert all(all((v ^ (1 << j)) not in U for j in range(d))
                           for v in uncovered)
                tests += 1
    print('Hamming: exact h values ' + ', '.join(exacts) +
          f'; 4 actual product partitions; {tests} odd-cube parity neighborhoods')


def hub_separator_sampling():
    rng = np.random.default_rng(18431)
    lines = []
    for t in (8, 16, 24):
        m, q, num = t*t, 1/t, 6000
        hubs = rng.binomial(t, q, size=num)
        a = rng.binomial(m, q, size=num)
        b = rng.binomial(m, q, size=num)
        empirical = float(np.mean((hubs == 0) & (a > 0) & (b > 0)))
        exact = (1-q)**t * (1-(1-q)**m)**2
        assert abs(empirical - exact) < 5*sqrt(exact*(1-exact)/num) + 0.01
        lines.append(f't={t}: {empirical:.3f} vs {exact:.3f}')
    # A materialized example and random cut checks of the deterministic bound.
    t, m = 8, 64
    A, B, H = list(range(m)), list(range(m, 2*m)), list(range(2*m, 2*m+t))
    G = nx.Graph()
    G.add_nodes_from(A+B+H)
    for part in (A, B, H):
        G.add_edges_from(combinations(part, 2))
    G.add_edges_from((u, v) for u in H for v in A+B)
    n = len(G)
    assert min(dict(G.degree()).values()) == m+t-1
    assert Fraction(m+t-1, 1) - Fraction(n, 2) + 1 == Fraction(t, 2)
    assert nx.cut_size(G, A) == m*t
    rr = Random(1844)
    for _ in range(120):
        S = set(rr.sample(range(n), rr.randint(1, n//2)))
        assert 2*nx.cut_size(G, S) >= t*len(S)
    U = set(A[:8] + B[:8])
    assert not nx.is_connected(G.subgraph(U))
    assert min(dict(G.subgraph(U).degree()).values()) == 7
    print('hub separator sampled disconnection: ' + '; '.join(lines))


def hub_clique_expansion(p, t):
    """Exact h by symmetry of the four classes X,Y,A,B."""
    half = t//2
    best_num, best_den = None, 1
    for a in range(half+1):
        for b in range(half+1):
            u = a+b
            for x in range(p+1):
                for y in range(p+1):
                    v = x+y
                    size = u+v
                    if not 1 <= size <= p+half:
                        continue
                    boundary = (v*(2*p-v) + u*(t-u) +
                                a*(p-x) + x*(half-a) +
                                b*(p-y) + y*(half-b))
                    if best_num is None or boundary*best_den < best_num*size:
                        best_num, best_den = boundary, size
    return Fraction(best_num, best_den)


def clique_reservoir_obstruction():
    checked = []
    for t in (2, 4, 6):
        p = t**3
        cycles_odd = walecki(2*p+1)
        paths = [tuple(c[1:]) for c in cycles_odd]
        assert len(paths) == p and all(len(P) == 2*p for P in paths)
        assert len({v for P in paths for v in (P[0], P[-1])}) == 2*p
        outside_edges = set().union(*(path_edges(P) for P in paths))
        assert sum(len(path_edges(P)) for P in paths) == len(outside_edges)
        assert outside_edges == complete_edges(2*p)
        X, Y = [P[0] for P in paths], [P[-1] for P in paths]
        A = list(range(2*p, 2*p + t//2))
        B = list(range(2*p+t//2, 2*p+t))
        core = A+B
        reservoir_edges = {edge(u, v) for u, v in combinations(core, 2)}
        cross1 = {edge(u, v) for u in A for v in X}
        cross2 = {edge(u, v) for u in B for v in Y}
        E = outside_edges | reservoir_edges | cross1 | cross2
        assert p > len(A)*len(B)
        h = hub_clique_expansion(p, t)
        assert h >= Fraction(p, 4)
        # Independent materialized partition of the full graph.
        old_c, old_s = even_complete_decomposition(2*p)
        uc, us = even_complete_decomposition(t)
        uc = [[2*p+v for v in C] for C in uc]
        us = [edge(2*p+a, 2*p+b) for a, b in us]
        c1, s1, _ = euclid_bipartite(A, X)
        c2, s2, _ = euclid_bipartite(B, Y)
        all_c, all_s = old_c+uc+c1+c2, old_s+us+s1+s2
        check_edge_partition(E, cycles=all_c, singles=all_s)
        N = 2*p+t
        assert 2*(len(all_c)+len(all_s)) <= 5*N-4
        checked.append(f't={t}, h={h}, capacity {len(A)*len(B)}<{p}, '
                       f'pieces {len(all_c)+len(all_s)}')
    print('tiny clique reservoirs: ' + '; '.join(checked))


def cycle_clique(k):
    G = nx.Graph()
    G.add_nodes_from(range(4*k))
    for i in range(4):
        G.add_edges_from((i*k+a, i*k+b) for a, b in combinations(range(k), 2))
        G.add_edges_from((i*k+j, ((i+1) % 4)*k+j) for j in range(k))
    demands = [(j, 2*k+j) for j in range(k)] + [
        (k+j, 3*k+j) for j in range(k)
    ]
    return G, demands


def check_fractional_cycle_clique(k, G):
    load = Counter()
    for i in range(k):
        a, b, c, d = i, k+i, 2*k+i, 3*k+i
        for P in ((a, b, c), (a, d, c), (b, a, d), (b, c, d)):
            assert all(G.has_edge(x, y) for x, y in zip(P, P[1:]))
            for x, y in zip(P, P[1:]):
                load[edge(x, y)] += Fraction(1, 2)
    cross = {edge(i*k+j, ((i+1) % 4)*k+j)
             for i in range(4) for j in range(k)}
    assert set(load) == cross and all(load[e] == 1 for e in cross)
    assert all(a <= 1 for a in load.values())


def integer_multiflow(G, demands):
    """Unit-capacity directed-arc integer feasibility; cycles may be discarded."""
    E, n, K = list(G.edges()), len(G), len(demands)
    m = len(E)
    nvar, nrow = 2*K*m, K*n+m
    rr, cc, vv = [], [], []
    for a in range(K):
        for j, (u, v) in enumerate(E):
            for orientation, (x, y) in enumerate(((u, v), (v, u))):
                col = 2*(a*m+j)+orientation
                rr.extend((a*n+x, a*n+y, K*n+j))
                cc.extend((col, col, col))
                vv.extend((1.0, -1.0, 1.0))
    mat = coo_matrix((vv, (rr, cc)), shape=(nrow, nvar)).tocsr()
    lo, hi = np.zeros(nrow), np.zeros(nrow)
    for a, (u, v) in enumerate(demands):
        lo[a*n+u] = hi[a*n+u] = 1
        lo[a*n+v] = hi[a*n+v] = -1
    lo[K*n:], hi[K*n:] = -np.inf, 1
    res = milp(np.zeros(nvar), integrality=np.ones(nvar),
               bounds=Bounds(np.zeros(nvar), np.ones(nvar)),
               constraints=LinearConstraint(mat, lo, hi),
               options={'time_limit': 60})
    if res.status == 0:
        sol = np.rint(res.x).astype(int)
        assert np.max(np.abs(sol-res.x)) < 1e-7
        assert np.all(mat.dot(sol) >= lo-1e-7) and np.all(mat.dot(sol) <= hi+1e-7)
        extracted = []
        for a, (s, t) in enumerate(demands):
            D = nx.DiGraph()
            D.add_nodes_from(G.nodes())
            for j, (u, v) in enumerate(E):
                if sol[2*(a*m+j)]:
                    D.add_edge(u, v)
                if sol[2*(a*m+j)+1]:
                    D.add_edge(v, u)
            extracted.append(nx.shortest_path(D, s, t))
        used = set()
        for P in extracted:
            pe = path_edges(P)
            assert not (used & pe)
            used |= pe
    return res.status


def fractional_integral_gap():
    statuses = []
    for k in (1, 2, 3, 4, 5):
        G, demands = cycle_clique(k)
        assert nx.node_connectivity(G) == k+1
        assert len({v for e in demands for v in e}) == 4*k
        for S in (set(range(2*k)), set(range(k, 3*k))):
            assert nx.cut_size(G, S) == 2*k
            assert all((u in S) != (v in S) for u, v in demands)
        check_fractional_cycle_clique(k, G)
        status = integer_multiflow(G, demands)
        assert status == (2 if k % 2 else 0), (k, status)
        statuses.append(f'{k}:{"infeasible" if status == 2 else "feasible"}')
    print('C4 square K_k: exact half-flows; integer MILP k=' + ', '.join(statuses))


def quadratic_budget_examples():
    rng = Random(1845)
    aggregate_cuts = 0
    for b in (4, 8, 12):
        m = b*b+1
        A, B = list(range(m)), list(range(m, 2*m))
        E = {edge(u, v) for u, v in combinations(A, 2)}
        E |= {edge(u, v) for u, v in combinations(B, 2)}
        E |= {edge(u, v) for u in A[:b] for v in B[:b]}
        adj = [set() for _ in range(2*m)]
        for u, v in E:
            adj[u].add(v)
            adj[v].add(u)
        f = b//4
        assert m > b*b
        for _ in range(20):
            W = set(rng.sample(range(2*m), b//4))
            order = list(E)
            rng.shuffle(order)
            F, deg = set(), Counter()
            for u, v in order:
                if deg[u] < f and deg[v] < f and rng.randrange(4) == 0:
                    F.add(edge(u, v))
                    deg[u] += 1
                    deg[v] += 1
            assert degrees(F) <= b/4
            assert connected_after_faults(adj, F, W)
        assert sum(1 for u, v in E if u in A and v in B) == b*b
        if b <= 8:
            # Every cut is represented by four cardinalities: hub/nonhub
            # vertices on each side.  Check both asserted inequalities (5a).
            for ah, ax, bh, bx in product(range(b+1), range(m-b+1),
                                           range(b+1), range(m-b+1)):
                a, c = ah+ax, bh+bx
                z = a+c
                if not 1 <= z <= m:
                    continue
                cut = a*(m-a) + c*(m-c) + ah*(b-bh) + bh*(b-ah)
                assert 64*cut >= b*min(z, b)
                assert 64*m*cut >= b*b*z  # u=2m, h>=b^2/(32u)
                aggregate_cuts += 1
    assert aggregate_cuts > 100000
    print(f'quadratic bottleneck: {aggregate_cuts} aggregate cuts checked; '
          'random local faults survive, while b^2+1 distinct demands exceed b^2')


def batched_cycles():
    outside = set(range(20))
    U = set(range(100, 160))
    originals = [
        (0, 1, 2, 3), (3, 4, 5, 6), (0, 7, 8, 9), (9, 10, 11, 12),
        (6, 13, 2, 4), (12, 8, 5, 1), (0, 14, 10, 13), (0, 15, 11, 4),
    ]
    original_cycle = (14, 15, 16)
    assert len(originals)+1 <= len(outside)/2
    kept, loads, sat, erased, initial = reselect(originals, outside, 2)
    assert erased == {edge(0, 14), edge(0, 15)}
    assert max(loads.values()) <= 2 and len(kept) == 8
    paths = [P for _, P in kept]
    assert all(set(P) <= outside for P in paths)
    E = set(initial) | cycle_edges(original_cycle)
    assert not (initial & cycle_edges(original_cycle))
    E |= {edge(u, v) for u, v in combinations(sorted(U), 2)}
    for x in sorted(outside):
        # Shared attachment neighborhoods deliberately force reservoir-vertex
        # reuse across batches and previously used core-edge avoidance.
        E |= {edge(x, 100+j) for j in range(10)}
    G = nx.Graph()
    G.add_nodes_from(outside | U)
    G.add_edges_from(E)
    k, T, d = 2, 4, 2
    assert len(paths) == k*T
    assert all(len(set(G[x]) & U) >= d+2*k-1
               for P in paths for x in (P[0], P[-1]))
    # K_60 minus any max-degree-6 edge set has connectivity at least
    # 60-2*6=48, so the linkedness hypothesis 22*k=44 is fulfilled.
    assert len(U)-2*(2*(T-1)) >= 22*k
    used_attachments, used_core, new_cycles = set(), set(), []
    core_visits = Counter()
    long_connectors = 0
    for off in range(0, len(paths), k):
        batch = paths[off:off+k]
        assigned, terminals = [], set()
        for P in batch:
            pair = []
            for x in (P[0], P[-1]):
                options = sorted(u for u in set(G[x]) & U
                                 if u not in terminals and edge(x, u) not in used_attachments)
                assert options
                u = options[0]
                pair.append(u)
                terminals.add(u)
                used_attachments.add(edge(x, u))
            assigned.append(tuple(pair))
        assert len(terminals) == 2*len(batch)
        assert degrees(used_core) <= 2*(off//k)
        available = nx.Graph()
        available.add_nodes_from(U)
        available.add_edges_from(e for e in combinations(sorted(U), 2)
                                 if edge(*e) not in used_core)
        batch_vertices = set()
        batch_edges = set()
        for P, (a, b) in zip(batch, assigned):
            forbidden = (terminals-{a, b}) | batch_vertices
            sub = available.subgraph(U-forbidden)
            Q = nx.shortest_path(sub, a, b)
            if len(Q) > 2:
                assert edge(a, b) in used_core
                long_connectors += 1
            assert not (batch_vertices & set(Q))
            batch_vertices.update(Q)
            core_visits.update(Q)
            qe = path_edges(Q)
            assert not (qe & (used_core | batch_edges))
            batch_edges |= qe
            C = tuple(P) + (b,) + tuple(reversed(Q))[1:]
            assert len(set(C)) == len(C)
            assert cycle_edges(C) <= E
            new_cycles.append(C)
        used_core |= batch_edges
    assert degrees(used_core) <= 2*T
    assert max(core_visits.values()) == T and long_connectors > 0
    used = set(erased) | cycle_edges(original_cycle)
    for C in new_cycles:
        assert not (used & cycle_edges(C))
        used |= cycle_edges(C)
    residue = E-used
    assert all(u in U or v in U for u, v in residue)
    check_edge_partition(E, cycles=[original_cycle]+new_cycles,
                         singles=sorted(erased | residue))
    # A path touching U can instead create a figure eight with distinct edges.
    x, y, a, b, c = 0, 1, 100, 101, 102
    P = (x, a, y)
    connector = (x, b, a, c, y)
    assert not (path_edges(P) & path_edges(connector))
    closed_walk = P + tuple(reversed(connector))[1:]
    assert len(set(closed_walk[:-1])) < len(closed_walk)-1
    assert path_edges(P) | path_edges(connector) == (
        cycle_edges((x, a, b)) | cycle_edges((y, a, c)))
    print(f'actual batching: {len(paths)} retained paths in {T} batches, '
          f'{len(erased)} repacked edges, max core visit {max(core_visits.values())}, '
          f'{long_connectors} non-direct connectors; {len(E)} graph edges partition-checked')


def main():
    theorem_arithmetic()
    local_sample_routes()
    all_matching_faults()
    sampled_fault_exhaustion()
    batched_cycles()
    fractional_integral_gap()
    quadratic_budget_examples()
    hub_separator_sampling()
    clique_reservoir_obstruction()
    hamming_and_cubes()
    print('All finite checks passed. These checks do not prove the infinite theorems.')


if __name__ == '__main__':
    main()
