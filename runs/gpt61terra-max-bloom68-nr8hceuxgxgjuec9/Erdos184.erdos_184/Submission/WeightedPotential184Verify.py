#!/usr/bin/env python3
"""Finite checks for WeightedPotential184Research.md.

Checks actual simple cycles and original reciprocal-degree/strength masses using
exact rational arithmetic.  CP-SAT is used for finite Hamilton factorizations
and exact small packing optima; its answers are independently checked edge by
edge.  No finite search establishes the all-orders Hamilton theorem or Erdős 184.

Dependencies: networkx, python-igraph, ortools, nauty geng.  The existing
StrengthGlobal184Verify.strength_mincuts computes original edge strengths.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import lcm
from random import Random
import subprocess
import time

import networkx as nx
from ortools.sat.python import cp_model
from StrengthGlobal184Verify import strength_mincuts


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def cycle_edges(c):
    assert len(c) >= 3 and len(set(c)) == len(c), c
    ee = {edge(c[i], c[(i + 1) % len(c)]) for i in range(len(c))}
    assert len(ee) == len(c)
    return ee


def check_partition(edges, cycles, singles=()):
    expected = set(edges)
    seen = set()
    for c in cycles:
        cc = cycle_edges(c)
        assert cc <= expected
        assert not seen & cc
        seen.update(cc)
    for e in singles:
        e = edge(*e)
        assert e in expected and e not in seen
        seen.add(e)
    assert seen == expected, (len(seen), len(expected), seen ^ expected)


def degrees(n, edges):
    ans = [0] * n
    for a, b in edges:
        ans[a] += 1
        ans[b] += 1
    return ans


def mass(c, deg):
    assert all(deg[v] for v in c)
    return sum((Fraction(1, deg[v]) for v in c), Fraction())


def strength_mass(c, strengths):
    return sum((Fraction(1, strengths[e]) for e in cycle_edges(c)), Fraction())


def walecki(n):
    """Hamilton-cycle partition of odd K_n."""
    assert n >= 3 and n % 2 == 1
    mod, half = n - 1, (n - 1) // 2
    cs = []
    for i in range(half):
        c = [n - 1, i]
        for j in range(1, half):
            c.extend(((i - j) % mod, (i + j) % mod))
        c.append((i - half) % mod)
        cs.append(c)
    return cs


def even_complete_decomposition(n):
    """Hamilton cycles and one matching partition K_n, n even."""
    assert n >= 4 and n % 2 == 0
    half = (n - 2) // 2
    matching = {edge(i, i + half) for i in range(half)}
    matching.add(edge(n - 2, n - 1))
    cs = []
    for c in walecki(n - 1):
        hit = cycle_edges(c) & matching
        assert len(hit) == 1
        e = next(iter(hit))
        i = next(i for i in range(len(c)) if edge(c[i], c[(i + 1) % len(c)]) == e)
        cs.append(c[:i + 1] + [n - 1] + c[i + 1:])
    check_partition(combinations(range(n), 2), cs, matching)
    return cs, matching


def all_cycles(n, edges):
    """All undirected simple cycles, canonically oriented, for small graphs."""
    edges = sorted({edge(*e) for e in edges})
    ids = {e: i for i, e in enumerate(edges)}
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    for row in adj:
        row.sort()
    out = []

    def rec(root, u, used, path):
        for v in adj[u]:
            if v == root:
                if len(path) >= 3 and path[1] < u:
                    c = tuple(path)
                    mask = sum(1 << ids[e] for e in cycle_edges(c))
                    out.append((mask, c))
            elif v > root and not (used >> v) & 1:
                path.append(v)
                rec(root, v, used | (1 << v), path)
                path.pop()

    for root in range(n):
        rec(root, root, 1 << root, [root])
    assert len({x[0] for x in out}) == len(out)
    return edges, out


def exact_heavy_cycles(n, edges, threshold):
    edges, candidates = all_cycles(n, edges)
    deg = degrees(n, edges)
    scale = lcm(*(d for d in deg if d)) if edges else 1
    w = [scale // d if d else 0 for d in deg]
    good = [(mask, c) for mask, c in candidates
            if threshold.denominator * sum(w[v] for v in c) >=
            threshold.numerator * scale]
    return edges, good


def exact_cover_by_heavy(n, edges, threshold, node_limit=100000):
    """Exact-cover DFS; a returned solution is checked independently."""
    edges, candidates = exact_heavy_cycles(n, edges, threshold)
    candidates.sort(key=lambda z: (-len(z[1]), z[1]))
    by_edge = [[] for _ in edges]
    for mask, c in candidates:
        for i in range(len(edges)):
            if (mask >> i) & 1:
                by_edge[i].append((mask, c))
    nodes = 0

    @lru_cache(maxsize=None)
    def rec(remaining):
        nonlocal nodes
        nodes += 1
        if nodes > node_limit:
            raise RuntimeError('exact-cover search limit, not an infeasibility proof')
        if not remaining:
            return ()
        best = None
        work = remaining
        while work:
            i = (work & -work).bit_length() - 1
            work &= work - 1
            opts = [(mask, c) for mask, c in by_edge[i] if mask & remaining == mask]
            if not opts:
                return None
            if best is None or len(opts) < len(best):
                best = opts
            if len(best) == 1:
                break
        for mask, c in best:
            rest = rec(remaining ^ mask)
            if rest is not None:
                return (c,) + rest
        return None

    result = rec((1 << len(edges)) - 1)
    if result is not None:
        check_partition(edges, result)
        deg = degrees(n, edges)
        assert all(mass(c, deg) >= threshold for c in result)
    return result, nodes, len(candidates)


def cpsat_heavy_optimum(n, graph_edges, threshold, seconds=30):
    """True optimum of edge coverage if CP-SAT reports OPTIMAL."""
    edges, cs = exact_heavy_cycles(n, graph_edges, threshold)
    model = cp_model.CpModel()
    x = [model.NewBoolVar('c%d' % i) for i in range(len(cs))]
    for i in range(len(edges)):
        model.Add(sum(x[j] for j, (mask, _) in enumerate(cs) if (mask >> i) & 1) <= 1)
    model.Maximize(sum(len(c) * x[j] for j, (_, c) in enumerate(cs)))
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    solver.parameters.max_time_in_seconds = seconds
    status = solver.Solve(model)
    if status != cp_model.OPTIMAL:
        raise RuntimeError(('packing optimality not certified', solver.StatusName(status)))
    chosen = [c for j, (_, c) in enumerate(cs) if solver.BooleanValue(x[j])]
    used = set()
    deg = degrees(n, edges)
    for c in chosen:
        cc = cycle_edges(c)
        assert cc <= set(edges) and not cc & used and mass(c, deg) >= threshold
        used.update(cc)
    assert len(used) == round(solver.ObjectiveValue())
    residual = set(edges) - used
    assert all(d % 2 == 0 for d in degrees(n, residual))
    return chosen, residual, len(cs)


def hamilton_factors(n, edges, regular_degree, seconds=30):
    """CP-SAT Hamilton edge partition; independently verify the witness."""
    edges = set(edges)
    assert regular_degree % 2 == 0
    assert degrees(n, edges) == [regular_degree] * n
    k = regular_degree // 2
    model = cp_model.CpModel()
    arcs, rows = {}, [[] for _ in range(k)]
    for a, b in sorted(edges):
        for j in range(k):
            x = model.NewBoolVar(f'x_{j}_{a}_{b}')
            y = model.NewBoolVar(f'x_{j}_{b}_{a}')
            arcs[j, a, b], arcs[j, b, a] = x, y
            rows[j].extend(((a, b, x), (b, a, y)))
        model.Add(sum(arcs[j, a, b] + arcs[j, b, a] for j in range(k)) == 1)
    successors = []
    for j in range(k):
        model.AddCircuit(rows[j])
        out = sum(v * arcs[j, 0, v] for v in range(1, n) if (j, 0, v) in arcs)
        inc = sum(v * arcs[j, v, 0] for v in range(1, n) if (j, v, 0) in arcs)
        model.Add(out < inc)  # orient each undirected cycle at 0
        successors.append(out)
        if j:
            model.Add(successors[j - 1] < successors[j])  # reorder factors
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_search_workers = 8
    solver.parameters.random_seed = 184
    status = solver.Solve(model)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        raise RuntimeError(('no finite witness produced', solver.StatusName(status)))
    cycles = []
    for j in range(k):
        nxt = {u: v for u, v, _ in rows[j] if solver.BooleanValue(arcs[j, u, v])}
        c = [0]
        for _ in range(n - 1):
            c.append(nxt[c[-1]])
        assert nxt[c[-1]] == 0 and len(set(c)) == n
        cycles.append(c)
    check_partition(edges, cycles)
    return cycles


def join_instance(m, b, h_edges):
    """Return bad and switched absorbers plus both regular remainders."""
    assert m >= 3 and m % 2 == 1 and b % 2 == 0 and b >= 3 * m
    h_edges = {edge(*e) for e in h_edges}
    assert all(0 <= a < z < m for a, z in h_edges)
    dh = degrees(m, h_edges)
    assert all(d % 2 == 0 for d in dh)
    A, B = list(range(m)), list(range(m, m + b))
    G = set(combinations(B, 2)) | {edge(a, x) for a in A for x in B} | h_edges
    n = m + b
    dg = degrees(n, G)
    assert all(d % 2 == 0 for d in dg)
    assert all(dg[x] == n - 1 for x in B)
    base, _ = even_complete_decomposition(b)
    T = [[m + x for x in c] for c in base[:(m - 1) // 2]]
    TE = set().union(*(cycle_edges(c) for c in T))
    assert sum(map(len, T)) == len(TE)
    R0 = G - h_edges - TE
    assert degrees(n, R0) == [b] * n

    used_endpoints = [set() for _ in A]
    switched = []
    for j, c in enumerate(T):
        insert = {}
        for a in A:
            if j >= dh[a] // 2:
                continue
            for i, x in enumerate(c):
                y = c[(i + 1) % len(c)]
                e = edge(x, y)
                if e not in insert and x not in used_endpoints[a] and y not in used_endpoints[a]:
                    insert[e] = a
                    used_endpoints[a].update((x, y))
                    break
            else:
                raise AssertionError(('greedy absorber failed', m, b, j, a))
        out = []
        for i, x in enumerate(c):
            out.append(x)
            e = edge(x, c[(i + 1) % len(c)])
            if e in insert:
                out.append(insert[e])
        assert len(out) == len(set(out))
        switched.append(out)
    SE = set().union(*(cycle_edges(c) for c in switched))
    assert sum(map(len, switched)) == len(SE)
    R1 = G - SE
    assert h_edges <= R1 and degrees(n, R1) == [b] * n
    assert all(set(B) <= set(c) for c in T + switched)
    return G, dg, T, R0, switched, R1


def all_even_graphs(m):
    """Cycle-space basis of K_m: triangles 0,i,j."""
    basis = []
    for i, j in combinations(range(1, m), 2):
        basis.append({edge(0, i), edge(i, j), edge(0, j)})
    for bits in range(1 << len(basis)):
        result = set()
        for i, block in enumerate(basis):
            if (bits >> i) & 1:
                result ^= block
        assert all(d % 2 == 0 for d in degrees(m, result))
        yield result


def check_retention(n, original, residual, threshold):
    deg, rem = degrees(n, original), degrees(n, residual)
    g = nx.Graph()
    g.add_nodes_from(range(n))
    g.add_edges_from(residual)
    total = Fraction()
    for S in nx.connected_components(g):
        if len(S) == 1:
            continue
        assert all(rem[v] > 0 for v in S)
        r = sum((Fraction(rem[v], deg[v]) for v in S), Fraction())
        assert r < threshold * (len(S) - 1), (S, r, threshold)
        total += r
    return total


def test_join_and_solvers(seconds):
    m, b, c = 5, 20, Fraction(3, 4)
    h_list = list(all_even_graphs(m))
    assert len(h_list) == len({tuple(sorted(H)) for H in h_list}) == 64
    assert Fraction(m, b) < c < Fraction(b, m + b - 1)
    for H in h_list:
        G, dg, T, R0, S, R1 = join_instance(m, b, H)
        assert all(mass(z, dg) >= c for z in T + S)
        assert all(mass(z, dg) < c for _, z in all_cycles(m, H)[1])
        check_retention(m + b, G, H, c)
        assert len(T) + b // 2 == len(S) + b // 2 == (m + b - 1) // 2
    H_triangle = {edge(0, 1), edge(1, 2), edge(2, 0)}
    H_cycle = {edge(i, (i + 1) % 5) for i in range(5)}
    H_bow = H_triangle | {edge(0, 3), edge(3, 4), edge(4, 0)}
    H_clique = set(combinations(range(m), 2))
    cases = [('triangle+pads', H_triangle), ('C5', H_cycle),
             ('bowtie', H_bow), ('K5', H_clique)]
    for label, H in cases:
        G, dg, T, R0, S, R1 = join_instance(m, b, H)
        order = sorted(G)
        ss = strength_mincuts(m + b, order)
        strength = dict(zip(order, ss))
        assert min(ss) >= b and max(ss) <= m + b - 1
        assert all(16 <= d < 32 for d in dg)
        assert all(16 <= s < 32 for s in ss)
        if label == 'triangle+pads':
            graph = nx.Graph()
            graph.add_nodes_from(range(m + b))
            graph.add_edges_from(G)
            assert nx.node_connectivity(graph) == nx.edge_connectivity(graph) == b
        bad_ham = hamilton_factors(m + b, R0, b, seconds)
        good_ham = hamilton_factors(m + b, R1, b, seconds)
        bad, good = bad_ham + T, good_ham + S
        check_partition(G - H, bad)
        check_partition(G, good)
        assert all(mass(z, dg) >= c and strength_mass(z, strength) >= c
                   for z in bad + good)
        assert all(set(range(m, m + b)) <= set(z) for z in bad + good)
        assert all(len(z) == m + b for z in bad_ham + good_ham)
        assert len(bad) == len(good) == (m + b - 1) // 2
        if label == 'K5':
            num_new = sum(bool(cycle_edges(z) & H) for z in good)
            assert num_new >= 3
        print(f'join {label}: {len(G)} edges, {len(H)} exact light residual edges, '
              f'bad/good each {len(bad)} cycles; CP-SAT Hamilton witnesses checked')
    print('join absorber: all 64 even H on 5 vertices; both remainders regular, '
          'all actual splices and all masses checked')


def multipartite_cycles(q, m):
    assert q >= 3 and q % 2 and m >= 3 and m % 2
    out = []
    for base in walecki(q):
        for r in range(m):
            offsets = [r, r, 1 - 2 * r]
            offsets += [x for _ in range((q - 3) // 2) for x in (r, -r)]
            assert len(offsets) == q and sum(offsets) % m == 1
            x, c = 0, []
            for _ in range(m):
                for i, part in enumerate(base):
                    c.append(part * m + x)
                    x = (x + offsets[i]) % m
            assert x == 0 and len(set(c)) == q * m
            out.append(c)
    return out


def test_clique_residuals():
    for q, m, c in [(5, 5, Fraction(1)), (9, 9, Fraction(1, 4)),
                    (21, 21, Fraction(1, 4))]:
        n = q * m
        G = set(combinations(range(n), 2))
        cross = {e for e in G if e[0] // m != e[1] // m}
        residue = G - cross
        bad = multipartite_cycles(q, m)
        check_partition(cross, bad)
        check_partition(G, walecki(n))
        assert len(bad) == (q - 1) * m // 2
        assert Fraction(n, n - 1) >= c
        assert Fraction(m, n - 1) < c
        assert len(residue) == q * m * (m - 1) // 2
        residual_mass = Fraction(len(residue), n - 1)
        assert residual_mass == Fraction(n * (m - 1), 2 * (n - 1))
        print(f'K_{n}: {len(bad)} heavy Hamilton cycles leave {len(residue)} '
              f'edges in {q} light K_{m}; residual edge-mass {residual_mass}')
    # The c=1 construction leaves an arbitrary nonclique even H alongside
    # visible clique components, with all original strengths in one band.
    q = m = 5
    n, b = q * m, (q - 1) * m
    H = {edge(0, 1), edge(1, 2), edge(2, 0),
         edge(0, 3), edge(3, 4), edge(4, 0)}
    G, dg, _, _, _, _ = join_instance(m, b, H)
    cross = {e for e in G if e[0] // m != e[1] // m}
    residual = G - cross
    expected = H | {e for e in G if e[0] // m == e[1] // m and e[0] >= m}
    assert residual == expected
    cs = multipartite_cycles(q, m)
    check_partition(cross, cs)
    assert all(mass(z, dg) > 1 for z in cs)
    graph = nx.Graph()
    graph.add_nodes_from(range(n))
    graph.add_edges_from(residual)
    nontrivial = [graph.subgraph(S) for S in nx.connected_components(graph) if len(S) > 1]
    assert sorted(map(len, nontrivial)) == [5] * 5
    assert sum(nx.density(J) == 1 for J in nontrivial) == 4
    ss = strength_mincuts(n, sorted(G))
    assert all(16 <= s < 32 for s in ss)
    assert Fraction(m, b) < 1
    print('c=1 multipartite example: one nonclique even residue plus four cliques, '
          'all in one original dyadic strength band')


def affine_lines(p):
    pts = [(x, y) for x in range(p) for y in range(p)]
    ix = {v: i for i, v in enumerate(pts)}
    lines = []
    for x in range(p):
        lines.append([ix[x, y] for y in range(p)])
    for a in range(p):
        for t in range(p):
            lines.append([ix[x, (a * x + t) % p] for x in range(p)])
    return lines


def test_affine_overlap():
    for p in (3, 5, 7, 11):
        n = p * p
        lines = affine_lines(p)
        assert len(lines) == p * (p + 1)
        seen = set()
        vertex_load = Counter()
        local = walecki(p)
        local_cycles = []
        for L in lines:
            ee = set(combinations(sorted(L), 2))
            assert not seen & ee
            seen.update(ee)
            vertex_load.update(L)
            local_cycles.extend([[L[x] for x in c] for c in local])
        assert seen == set(combinations(range(n), 2))
        assert set(vertex_load.values()) == {p + 1}
        check_partition(seen, local_cycles)
        check_partition(seen, walecki(n))
        assert len(local_cycles) == p * (n - 1) // 2
        assert sum(map(len, lines)) == n * (p + 1)
        # alpha=(p-1)/(n-1)=1/(p+1), equality in the degree-mass budget.
        assert Fraction(p - 1, n - 1) == Fraction(1, p + 1)
        print(f'affine p={p}: {len(lines)} edge-disjoint clique cells, '
              f'local/global cycle counts {len(local_cycles)}/{(n - 1) // 2}')



def apex_switch_instance(m):
    """Bad and globally switched 1-heavy packings of an even 2-connected graph."""
    assert m >= 5 and m % 2 == 1
    core = set(combinations(range(m), 2)) - {
        edge(v, (v + 1) % m) for v in range(m)
    }
    apex = 5 * m
    leaf = lambda v, j: m + 4 * v + j
    E = set(core)
    for v in range(m):
        for j in range(4):
            x = leaf(v, j)
            E.update((edge(v, x), edge(x, apex)))
    n = apex + 1
    assert degrees(n, E) == [m + 1] * m + [2] * (4 * m) + [4 * m]
    bad = [[apex, leaf(v, 2 * j), v, leaf(v, 2 * j + 1)]
           for v in range(m) for j in range(2)]
    check_partition(E, bad, core)

    # A graceful path with differences k,k-1,...,2 and its translates
    # partition K_m minus the difference-1 Hamilton cycle.
    k = (m - 1) // 2
    order, lo, hi = [], 0, k
    while lo <= hi:
        order.append(lo)
        lo += 1
        if lo <= hi:
            order.append(hi)
            hi -= 1
    assert sorted(order) == list(range(k + 1))
    assert [abs(order[i + 1] - order[i]) for i in range(k)] == list(range(k, 0, -1))
    base = order[:-1]
    paths = [[(v + shift) % m for v in base] for shift in range(m)]
    used = [0] * m
    good = []
    for p in paths:
        a, b = p[0], p[-1]
        assert a != b and used[a] < 2 and used[b] < 2
        xa, xb = leaf(a, used[a]), leaf(b, used[b])
        used[a] += 1
        used[b] += 1
        good.append([apex, xa] + p + [xb])
    assert used == [2] * m
    good += [[apex, leaf(v, 2), v, leaf(v, 3)] for v in range(m)]
    check_partition(E, good)
    return n, E, core, bad, good


def test_apex_switch():
    for m in (5, 7, 9, 21):
        n, E, core, bad, good = apex_switch_instance(m)
        G = nx.Graph()
        G.add_nodes_from(range(n))
        G.add_edges_from(E)
        H = G.subgraph(range(m))
        assert nx.is_biconnected(G) and nx.is_connected(H)
        assert len(core) == m * (m - 3) // 2 < m * (m - 1) // 2
        deg = degrees(n, E)
        assert all(mass(z, deg) > 1 for z in bad + good)
        assert Fraction(m, m + 1) < 1
        assert len(bad) == len(good) == 2 * m == deg[5 * m] // 2
        assert len({frozenset(cycle_edges(c)) for c in bad} &
                   {frozenset(cycle_edges(c)) for c in good}) == m
        if m == 5:
            chosen, residual, _ = cpsat_heavy_optimum(n, E, Fraction(1))
            assert not residual and len(chosen) == 2 * m
        print(f'apex switch: m={m}, n={n}, 2-connected; {2*m} bad heavy '
              f'cycles leave {len(core)} nonclique core edges; the same number '
              'of explicit heavy cycles partitions all edges')


def flower(r):
    assert r >= 4 and r % 2 == 0
    t = (r - 2) // 2
    core = (0, 1, 2)
    E = set(combinations(core, 2))
    cs = []
    nextv = 3
    for root in core:
        for _ in range(t):
            V = list(range(nextv, nextv + r + 1))
            nextv += r + 1
            gap = edge(V[0], V[1])
            E.update(set(combinations(V, 2)) - {gap})
            E.update((edge(root, V[0]), edge(root, V[1])))
            for c0 in walecki(r + 1):
                c = [V[z] for z in c0]
                if gap in cycle_edges(c):
                    i = next(i for i in range(len(c))
                             if edge(c[i], c[(i + 1) % len(c)]) == gap)
                    c.insert(i + 1, root)
                cs.append(c)
    return nextv, E, cs, set(combinations(core, 2))


def unavoidable_light_core(m, t):
    """Even graph: K_m minus a Hamilton cycle, with t private triangles per vertex."""
    assert m >= 7 and m % 2 == 1 and t >= 1
    factors = walecki(m)
    missing = cycle_edges(factors[0])
    core = set(combinations(range(m), 2)) - missing
    edges = set(core)
    petals = []
    nxt = m
    for v in range(m):
        for _ in range(t):
            c = [v, nxt, nxt + 1]
            nxt += 2
            petals.append(c)
            edges.update(cycle_edges(c))
    n = m * (1 + 2 * t)
    assert nxt == n
    assert degrees(n, edges) == [m - 3 + 2 * t] * m + [2] * (n - m)
    check_partition(edges, petals + factors[1:])
    return n, edges, core, petals, factors[1:]


def test_unavoidable_light_core():
    # The c=1 case has n=5m and a connected nonclique residual of Theta(n^2)
    # edges under EVERY degree-heavy packing.  The lower thresholds illustrate
    # the same obstruction, but have t growing with m and hence only Theta(n)
    # forced residual edges when the threshold is fixed below 1.
    for m, t, c in [(7, 2, Fraction(1)), (9, 2, Fraction(1)),
                    (7, 3, Fraction(3, 4)), (7, 6, Fraction(1, 2))]:
        n, E, core, petals, core_factors = unavoidable_light_core(m, t)
        deg = degrees(n, E)
        D = m - 3 + 2 * t
        assert Fraction(m, D) < c <= 1
        assert all(mass(z, deg) > 1 for z in petals)
        assert all(mass(z, deg) < c for z in core_factors)
        H = nx.Graph()
        H.add_nodes_from(range(m))
        H.add_edges_from(core)
        assert nx.is_connected(H) and len(core) == m * (m - 3) // 2
        assert len(core) < m * (m - 1) // 2  # not a clique component
        # Enumerate ALL simple cycles, then solve the edge-packing objective.
        _, candidates = exact_heavy_cycles(n, E, c)
        heavy_edge_sets = {frozenset(cycle_edges(z)) for _, z in candidates}
        assert heavy_edge_sets == {frozenset(cycle_edges(z)) for z in petals}
        chosen, residual, count = cpsat_heavy_optimum(n, E, c)
        assert len(chosen) == count == len(petals) == m * t
        assert residual == core
        assert len(petals) + len(core_factors) == (n - 3) // 2
        if c == 1:
            order = sorted(E)
            strength = dict(zip(order, strength_mincuts(n, order)))
            assert all(strength[e] == m - 3 for e in core)
            assert all(strength[e] == 2 for e in E - core)
            assert all(strength_mass(z, strength) > 1 for z in petals + core_factors)
        print(f'unavoidable light core: m={m}, t={t}, c={c}, n={n}; '
              f'all heavy cycles are {len(petals)} petals, '
              f'{len(core)} nonclique core edges forced; ordinary partition '
              f'{(n - 3) // 2} cycles')
    # Larger constructive checks need no exponential cycle enumeration: the
    # core-support weight bound proves every core cycle light uniformly.
    for m in (101, 301):
        n, E, core, petals, core_factors = unavoidable_light_core(m, 2)
        deg = degrees(n, E)
        assert Fraction(m, m + 1) < 1
        assert all(mass(z, deg) > 1 for z in petals)
        assert all(mass(z, deg) < 1 for z in core_factors)
        assert len(core) == m * (m - 3) // 2 and len(core) > 5 * n
        assert len(petals) + len(core_factors) == (n - 3) // 2
        print(f'large light-core witness: n={n}, {len(core)} forced core edges, '
              f'{len(petals) + len(core_factors)} ordinary cycles checked')


def arbitrary_core_padding(m, core):
    """Hide any even m-vertex graph at threshold 1 using private triangles."""
    assert m >= 3 and m % 2 == 1
    core = {edge(*e) for e in core}
    dh = degrees(m, core)
    assert all(d % 2 == 0 for d in dh)
    E, petals, nxt = set(core), [], m
    for v, d in enumerate(dh):
        t = (m + 1 - d) // 2
        assert t >= 1 and d + 2 * t == m + 1
        for _ in range(t):
            c = [v, nxt, nxt + 1]
            nxt += 2
            petals.append(c)
            E.update(cycle_edges(c))
    missing = m * (m - 1) // 2 - len(core)
    n = 3 * m + 2 * missing
    assert nxt == n and degrees(n, E) == [m + 1] * m + [2] * (n - m)
    return n, E, petals


def test_arbitrary_core_padding():
    for H in all_even_graphs(5):
        n, E, petals = arbitrary_core_padding(5, H)
        _, candidates = exact_heavy_cycles(n, E, Fraction(1))
        assert {frozenset(cycle_edges(z)) for _, z in candidates} == {
            frozenset(cycle_edges(z)) for z in petals
        }
        assert not (H & set().union(*(cycle_edges(z) for z in petals)))
    print('arbitrary threshold-1 padding: all 64 even cores on 5 vertices; '
          'every heavy cycle is an actual private triangle')


def test_intrinsic_obstructions():
    for r, c in [(8, Fraction(1, 2)), (10, Fraction(2, 5)), (12, Fraction(1, 3))]:
        n, E, cs, core = flower(r)
        deg = degrees(n, E)
        assert deg == [r] * n and Fraction(3, r) < c
        check_partition(E, cs, core)
        assert all(mass(z, deg) > 1 >= c for z in cs)
        G = nx.Graph()
        G.add_nodes_from(range(n))
        G.add_edges_from(E)
        blocks = [{edge(a, b) for a, b in block} for block in nx.biconnected_component_edges(G)]
        assert core in blocks and all(not (core & x) or x == core for x in blocks)
        print(f'regular flower r={r}: {n} vertices, {len(cs)} heavy cycles; '
              'exactly 3 necessarily uncovered core edges')
    for k, c in [(5, Fraction(1)), (9, Fraction(3, 4)), (13, Fraction(2, 3))]:
        n, x, y = k + 2, k, k + 1
        E = {edge(x, y)} | {edge(v, u) for v in range(k) for u in (x, y)}
        G = nx.Graph()
        G.add_nodes_from(range(n))
        G.add_edges_from(E)
        assert nx.is_biconnected(G)
        light = Fraction(1, 2) + Fraction(2, k + 1)
        assert light < c
        chosen, residual, ncycles = cpsat_heavy_optimum(n, E, c)
        assert len(residual) == 3 and edge(x, y) in residual
        assert len(chosen) == (k - 1) // 2
        ss = strength_mincuts(n, sorted(E))
        assert set(ss) == {2}
        print(f'2-connected book k={k}, c={c}: CP-SAT exact residual 3, '
              f'central triangle mass {light}; {ncycles} heavy candidates')
    # For every fixed c>1 large cliques have no c-heavy cycles at all.
    n, c = 7, Fraction(6, 5)
    E = set(combinations(range(n), 2))
    chosen, residual, count = cpsat_heavy_optimum(n, E, c)
    assert not chosen and residual == E and count == 0
    check_partition(E, walecki(n))
    print(f'K_7, c={c}: CP-SAT finds no heavy cycle; ordinary partition uses 3')


def test_anchored_atlas():
    checked, es_count = 0, 0
    for G in nx.graph_atlas_g():
        n = len(G)
        if n < 3 or not nx.is_biconnected(G):
            continue
        E, candidates = all_cycles(n, G.edges())
        deg = degrees(n, E)
        best = {e: Fraction() for e in E}
        for _, c in candidates:
            w = mass(c, deg)
            for e in cycle_edges(c):
                best[e] = max(best[e], w)
        for a, b in E:
            assert best[a, b] >= Fraction(1, 2) + (Fraction(1, deg[a]) + Fraction(1, deg[b])) / 2
        checked += 1
        es_count += len(E)
    print(f'anchored Bondy--Fan inequality: {es_count} edges in {checked} '
          'biconnected atlas graphs, exact rational cycle enumeration')


def test_exhaustive_even(max_n):
    total = 0
    for n in range(3, max_n + 1):
        count, nodes = 0, 0
        proc = subprocess.Popen(['geng', '-q', '-c', str(n)], stdout=subprocess.PIPE)
        for line in proc.stdout:
            G = nx.from_graph6_bytes(line.strip())
            if any(d % 2 for _, d in G.degree()):
                continue
            result, calls, _ = exact_cover_by_heavy(n, G.edges(), Fraction(2, 3))
            assert result is not None, ('no full heavy partition found', n, line.strip())
            deg = dict(G.degree())
            assert all(sum((Fraction(1, deg[v]) for v in c), Fraction()) >= Fraction(1, 2)
                       for c in result)
            count += 1
            nodes = max(nodes, calls)
        assert proc.wait() == 0
        total += count
        print(f'connected even n={n}: {count} unlabeled graphs; all partition '
              f'into 2/3-heavy cycles; max exact-cover states {nodes}')
    print(f'finite total: {total} connected even graphs (not an all-orders theorem)')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--exhaustive9', action='store_true', help='also enumerate all connected even graphs on 9 vertices')
    p.add_argument('--solver-seconds', type=float, default=30)
    args = p.parse_args()
    start = time.monotonic()
    test_join_and_solvers(args.solver_seconds)
    test_clique_residuals()
    test_affine_overlap()
    test_apex_switch()
    test_unavoidable_light_core()
    test_arbitrary_core_padding()
    test_intrinsic_obstructions()
    test_anchored_atlas()
    test_exhaustive_even(9 if args.exhaustive9 else 8)
    print(f'all finite tests passed in {time.monotonic() - start:.2f} seconds')


if __name__ == '__main__':
    main()
