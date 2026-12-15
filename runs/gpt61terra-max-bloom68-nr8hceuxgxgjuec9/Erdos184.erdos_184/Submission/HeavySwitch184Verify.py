#!/usr/bin/env python3
"""Exact finite checks for HeavySwitch184Research.md, not a proof of Erdős 184.

Uses exact rational cycle weights; CP-SAT status OPTIMAL is required for
packing-optimum claims.  It independently checks every returned partition.
Dependencies: networkx, ortools, python-igraph; nauty geng for exhaustive
checks.  The infinite assertions in the note have separate proofs.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import lcm
from random import Random
import subprocess
import time

import networkx as nx
from ortools.sat.python import cp_model

from WeightedPotential184Verify import (
    all_cycles, check_partition, cpsat_heavy_optimum, cycle_edges, degrees,
    edge, exact_heavy_cycles, mass, walecki,
)
from StrengthGlobal184Verify import strength_mincuts


CORE = {
    (0, 6), (0, 8), (1, 6), (1, 8),
    (2, 7), (2, 8), (3, 7), (3, 8),
    (4, 7), (4, 8), (5, 7), (5, 8),
    (6, 7), (6, 8), (7, 8),
}
CORE_CYCLES = ((0, 6, 1, 8), (2, 7, 6, 8), (3, 7, 4, 8))
CORE_REMAINDER = {(5, 7), (5, 8), (7, 8)}
CORE_FRACTIONAL = (
    (F(1), (0, 6, 1, 8)),
    (F(1, 2), (2, 7, 4, 8)),
    (F(1, 2), (2, 7, 5, 8)),
    (F(1), (3, 7, 6, 8)),
    (F(1, 2), (4, 7, 5, 8)),
)


def graph(n, edges):
    g = nx.Graph()
    g.add_nodes_from(range(n))
    g.add_edges_from(edges)
    assert not list(nx.selfloop_edges(g))
    return g


def map_cycle(c, base):
    return tuple(base + v for v in c)


def weight_max(n, edges, orig_degrees):
    _, cs = all_cycles(n, edges)
    return max((mass(c, orig_degrees) for _, c in cs), default=F(0))


def ceil_fraction(x):
    return -((-x.numerator) // x.denominator)


def light_leaf_peeling(n, h_edges, orig_degrees, threshold, audit_cycles=True):
    """Check the strictly bounded, acyclic orientation of a light bridgeless H."""
    h_edges = {edge(*e) for e in h_edges}
    h = graph(n, h_edges)
    assert not list(nx.bridges(h)), 'H must have no bridges'
    if audit_cycles:
        assert weight_max(n, h_edges, orig_degrees) < threshold
    order = []
    while h.number_of_edges():
        comp = next(h.subgraph(vs).copy() for vs in nx.connected_components(h)
                    if h.subgraph(vs).number_of_edges())
        cuts = set(nx.articulation_points(comp))
        blocks = list(nx.biconnected_components(comp))
        block = next(b for b in blocks if len(set(b) & cuts) <= 1)
        options = [v for v in sorted(block - cuts)
                   if F(comp.degree(v), orig_degrees[v]) < threshold]
        assert options, (threshold, sorted(block), sorted(cuts))
        v = options[0]
        assert h.degree(v) == comp.degree(v)
        order.append(v)
        h.remove_node(v)
    order.extend(sorted(h.nodes))
    assert len(order) == n and len(set(order)) == n
    pos = {v: i for i, v in enumerate(order)}
    out = [0] * n
    for u, v in h_edges:
        out[u if pos[u] < pos[v] else v] += 1
    for v, d in enumerate(orig_degrees):
        if d:
            assert F(out[v], d) < threshold
            assert out[v] <= ceil_fraction(threshold * d) - 1
        else:
            assert out[v] == 0
    bound = sum(ceil_fraction(threshold * d) - 1 for d in orig_degrees if d)
    assert len(h_edges) <= bound
    assert not sum(orig_degrees) or len(h_edges) < threshold * sum(orig_degrees)
    return order, out, bound


def circulant_switch(a, D, b, c, verify_strength=True):
    """One bad maximal packing and a full 1-heavy switch, by explicit formula."""
    assert a > 0 and a % 2 == 0 and D % 2 == 0 and b % 2 == 0
    assert b & (b - 1) == 0 and a < D <= b
    d = D - a
    assert d <= b // 2 and d % 2 == 0
    A, B = range(a), range(a, a + b)
    cross = {edge(u, v) for u in A for v in B}
    factors = [[a + (q * i % b) for i in range(b)] for q in range(1, d, 2)]
    r_edges = set()
    for cycle in factors:
        ce = cycle_edges(cycle)
        assert not r_edges & ce
        r_edges |= ce
    E = cross | r_edges
    n = a + b
    dg = degrees(n, E)
    assert dg == [b] * a + [D] * b
    assert len(E) == b * (a + D) // 2

    # Every signed odd difference appears twice, with opposite starting parity.
    s = d // 2
    p = []
    for j in range(s):
        p.extend((2 * j, d - 1 - 2 * j))
    p.append(d)
    assert sorted(p) == list(range(d + 1))
    diff = Counter((abs(p[i + 1] - p[i]), p[i] % 2) for i in range(d))
    assert diff == Counter({(q, parity): 1 for q in range(1, d, 2)
                            for parity in (0, 1)})
    for q in range(1, d, 2):
        signed = [p[i + 1] - p[i] for i in range(d)
                  if abs(p[i + 1] - p[i]) == q]
        assert len(signed) == 2 and signed[0] == signed[1]

    switched = []
    for j in range(b // 2):
        cyc = []
        for i in range(a):
            cyc.extend((i, a + ((2 * j + i) % b)))
        cyc.extend(a + ((2 * j + a - 1 + p[i]) % b)
                   for i in range(1, d + 1))
        assert len(cyc) == a + D and len(set(cyc)) == len(cyc)
        assert mass(cyc, dg) == 1 + F(a, b)
        switched.append(cyc)
    check_partition(E, switched)

    assert F(a, b) + F(a, D) < c <= 1
    assert all(mass(cyc, dg) == F(b, D) >= c for cyc in factors)
    check_partition(E, factors, cross)
    # The formula for the maximum residual cycle mass is attained by a 2a-cycle.
    assert F(a, b) + F(a, D) < c
    if n <= 20:
        assert weight_max(n, cross, dg) == F(a, b) + F(a, D)
    g = graph(n, E)
    assert nx.is_connected(g)
    if verify_strength:
        vals = strength_mincuts(n, sorted(E))
        assert set(vals) == {D}
        assert nx.edge_connectivity(g) == D
        assert nx.node_connectivity(g) >= a
    light_leaf_peeling(n, cross, dg, c, audit_cycles=n <= 20)
    print('SWITCH', (a, D, b), 'threshold', c, 'n', n, 'm', len(E),
          'bad residual', len(cross), 'good cycles', len(switched),
          'good mass', 1 + F(a, b), 'strength', D if verify_strength else 'not checked')
    return n, E, factors, switched


def c1_ear_compatibility(m, run_cpsat=False):
    """Quadratic unavoidable residual, with every edge 1-supported."""
    assert m >= 7 and m % 2 == 1
    core = set(combinations(range(m), 2))
    E, n, petals = set(core), m, []
    for v in range(2, m):
        C = (v, n, n + 1)
        n += 2
        petals.append(C)
        E |= cycle_edges(C)
    ears = []
    for _ in range(2):
        a, b = n, n + 1
        n += 2
        ears.append((a, b))
        E |= {edge(0, a), edge(a, b), edge(b, 1)}
    assert n == 3 * m and len(E) == m * (m - 1) // 2 + 3 * m
    dg = degrees(n, E)
    assert dg[:m] == [m + 1] * m and dg[m:] == [2] * (n - m)
    assert all(d % 2 == 0 for d in dg)
    assert nx.is_connected(graph(n, E))

    q = m - 2
    paths = [[0] + list(range(2, m)) + [1],
             [0] + [2 + ((2 + 2 * i) % q) for i in range(q)] + [1]]
    selected = [path + [b, a] for path, (a, b) in zip(paths, ears)]
    assert all(len(set(C)) == m + 2 and mass(C, dg) == 2 - F(1, m + 1)
               for C in selected)
    used = set().union(*(cycle_edges(C) for C in selected))
    assert len(used) == sum(len(C) for C in selected)
    residual = core - used
    assert len(residual) == (m - 1) * (m - 4) // 2
    assert all(d % 2 == 0 for d in degrees(n, residual))
    check_partition(E, selected + petals, residual)
    assert all(mass(C, dg) > 1 for C in petals)
    # Below m/(m+1), the original Hamilton factorization of K_m,
    # all petals, and the two-ear cycle give a full heavy partition.
    a1, b1 = ears[0]
    a2, b2 = ears[1]
    ear_union = (0, a1, b1, 1, b2, a2)
    core_hamilton = walecki(m)
    check_partition(E, core_hamilton + petals + [ear_union])
    assert all(mass(C, dg) == F(m, m + 1) for C in core_hamilton)
    assert mass(ear_union, dg) == 2 + F(2, m + 1)

    # Explicit 1-heavy witnesses for every edge, not just their union size.
    supported = set()
    for C in petals:
        supported |= cycle_edges(C)
    for a, b in ears:
        C = (0, 1, b, a)
        assert mass(C, dg) > 1
        supported |= cycle_edges(C)
    for u, v in core:
        if (u, v) == (0, 1):
            P = [0, 1]
        elif 0 in (u, v) or 1 in (u, v):
            w = next(x for x in (u, v) if x not in (0, 1))
            P = [0, w, 1]
        else:
            P = [0, u, v, 1]
        a, b = ears[0]
        C = P + [b, a]
        assert edge(u, v) in cycle_edges(C) and mass(C, dg) > 1
        supported |= cycle_edges(C)
    assert supported == E
    extra = ''
    if run_cpsat:
        chosen, rem, count = cpsat_heavy_optimum(n, E, F(1), seconds=90)
        assert len(rem) == len(residual)
        check_partition(E, chosen, rem)
        extra = f'CP-SAT certified from {count} eligible cycles'
    print('C=1 PURE COMPATIBILITY', 'm', m, 'n', n, 'edges', len(E),
          'all edges 1-supported', True, 'opt residual', len(residual), extra)


def target_degrees(c):
    assert 0 < c <= 1
    if c <= F(1, 2):
        D = 2 * int(F(2, 1) / c)
        ans = [D] * 9
        assert D >= 8 and 3 < c * D <= 4
    elif c <= F(7, 8):
        x = c - F(1, 2)
        D = 2 * int(F(3, 1) / (2 * x))
        ans = [2] * 6 + [D] * 3
        assert D >= 8 and 2 < x * D <= 3
    else:
        ans = [2] * 6 + [4, 8, 8]
    return ans


def compatibility_gadget(c, k, run_cpsat=True):
    """k core blocks, private petals, and a shared hub; exact optimum 3k."""
    assert 0 < c <= 1 and k >= 1
    target = target_degrees(c)
    core_deg = degrees(9, CORE)
    assert core_deg == [2] * 6 + [4, 6, 8]
    n = 9 * k
    E, petals, use_petals = set(), [], []
    core_blocks, selected, residual = [], [], set()
    for i in range(k):
        base = 9 * i
        block = {edge(base + u, base + v) for u, v in CORE}
        assert not E & block
        E |= block
        core_blocks.append(block)
        selected.extend(map_cycle(cyc, base) for cyc in CORE_CYCLES)
        residual |= {edge(base + u, base + v) for u, v in CORE_REMAINDER}
        b_choice = None
        for v in range(9):
            add = target[v] - core_deg[v]
            assert add >= 0 and add % 2 == 0
            for _ in range(add // 2):
                x, y = n, n + 1
                n += 2
                cyc = (base + v, x, y)
                E |= cycle_edges(cyc)
                if v == 7 and b_choice is None:
                    b_choice = len(petals)
                petals.append(cyc)
        assert b_choice is not None
        use_petals.append(b_choice)
    hub = n
    n += 1
    for j in use_petals:
        v, x, y = petals[j]
        E.remove(edge(x, y))
        cyc = (v, x, hub, y)
        petals[j] = cyc
        E |= {edge(x, hub), edge(y, hub)}
    dg = degrees(n, E)
    assert dg[hub] == 2 * k and all(d % 2 == 0 for d in dg)
    for i in range(k):
        assert dg[9 * i:9 * i + 9] == target
    assert nx.is_connected(graph(n, E))
    check_partition(E, selected + petals, residual)
    assert len(residual) == 3 * k
    assert all(mass(cyc, dg) >= c for cyc in selected + petals)

    # Blocks really are precisely the nine-vertex cores and the petals.
    actual_blocks = {frozenset(edge(*e) for e in block)
                     for block in nx.biconnected_component_edges(graph(n, E))}
    expected_blocks = {frozenset(block) for block in core_blocks}
    expected_blocks |= {frozenset(cycle_edges(cyc)) for cyc in petals}
    assert actual_blocks == expected_blocks
    _, base_cycles = all_cycles(9, CORE)
    assert len(base_cycles) == 28
    supported = set()
    for i, block in enumerate(core_blocks):
        good = []
        for _, cyc in base_cycles:
            C = map_cycle(cyc, 9 * i)
            assert (mass(C, dg) >= c) == (len(C) >= 4)
            if len(C) >= 4:
                good.append(C)
                supported |= cycle_edges(C)
        assert len(good) == 21
        assert set().union(*(cycle_edges(C) for C in good)) == block
        frac_cover = Counter()
        for amount, cyc in CORE_FRACTIONAL:
            C = map_cycle(cyc, 9 * i)
            assert mass(C, dg) >= c
            for e in cycle_edges(C):
                frac_cover[e] += amount
        missing = edge(9 * i + 7, 9 * i + 8)
        assert all(frac_cover[e] == (0 if e == missing else 1) for e in block)
        assert sum(frac_cover.values(), F(0)) == 14
    for cyc in petals:
        assert mass(cyc, dg) > 1
        supported |= cycle_edges(cyc)
    assert supported == E
    if run_cpsat:
        chosen, rem, count = cpsat_heavy_optimum(n, E, c, seconds=60)
        assert len(rem) == 3 * k
        check_partition(E, chosen, rem)
        assert all(mass(cyc, dg) >= c for cyc in chosen)
    else:
        count = 'not run'
    print('COMPATIBILITY', 'c', c, 'copies', k, 'n', n, 'm', len(E),
          'all edges supported', True, 'optimal residual', len(residual),
          'CP-SAT candidates', count)
    return n, E, residual


def raw_nine_vertex_witness():
    dg = degrees(9, CORE)
    assert nx.is_biconnected(graph(9, CORE))
    assert nx.to_graph6_bytes(graph(9, CORE), header=False).strip() == b'H??E@~~'
    for c in (F(9, 10), F(1)):
        es, cs = exact_heavy_cycles(9, CORE, c)
        masks = 0
        for mask, _ in cs:
            masks |= mask
        assert len(cs) == 21 and masks == (1 << len(es)) - 1
        chosen, res, _ = cpsat_heavy_optimum(9, CORE, c)
        assert len(res) == 3
        check_partition(CORE, chosen, res)
        assert all(mass(C, dg) >= c for C in chosen)
        print('NINE-VERTEX CP-SAT', 'c', c, 'heavy cycles', len(cs),
              'residual', sorted(res))


def check_unsupported_bound(n, E, c):
    """Audit all combinatorial charges in the unsupported-edge proof."""
    assert 0 < c < F(1, 4) and n >= 1
    E = {edge(*e) for e in E}
    g = graph(n, E)
    dg = degrees(n, E)
    es, cycles = all_cycles(n, E)
    good = [(mask, C) for mask, C in cycles if mass(C, dg) >= c]
    sup = 0
    for mask, _ in good:
        sup |= mask
    unsupported = {e for i, e in enumerate(es) if not (sup >> i) & 1}
    blocks = [frozenset(edge(*e) for e in B)
              for B in nx.biconnected_component_edges(g)]
    block_of = {e: i for i, B in enumerate(blocks) for e in B}
    assert set(block_of) == E
    local = [degrees(n, B) for B in blocks]
    best = {}
    for v in range(n):
        if dg[v]:
            best[v] = max((i for i, row in enumerate(local) if row[v]),
                          key=lambda i: local[i][v])
    rank = n - nx.number_connected_components(g)
    assert sum(dg[v] - local[best[v]][v] for v in best) <= rank
    light = [True] * len(blocks)
    for mask, C in cycles:
        ce = cycle_edges(C)
        i = block_of[next(iter(ce))]
        assert all(block_of[e] == i for e in ce)
        if mass(C, dg) >= 2 * c:
            light[i] = False
    P = {v for v in best if light[best[v]]}
    removed = {e for e in E if best[e[0]] != block_of[e] or best[e[1]] != block_of[e]}
    assert len(removed) <= rank
    retained = E - removed
    assert all((u in P) == (v in P) for u, v in retained)
    H = {e for e in retained if e[0] in P}
    dh = degrees(n, H)
    S = sum(dg[v] - dh[v] for v in P)
    assert S <= 2 * len(removed)
    assert weight_max(n, H, dg) < 2 * c
    assert unsupported <= removed | H
    if P:
        assert (1 - 4 * c) * len(H) <= len(P) - 1 + 4 * c * len(removed)
    assert (1 - 4 * c) * len(unsupported) <= 2 * (n - 1)
    return len(unsupported), len(removed), len(H)


def hub_chain_obstruction(L, d, c, run_cpsat=False):
    """Two-connected pure-compatibility obstruction, for any fixed c>1/2."""
    assert L >= d + 1 and d >= 5 and d % 2 == 1 and F(1, 2) < c <= 1
    T = nx.path_graph(L)
    leaves, next_vertex = [], L
    for i in range(L):
        count = d - 1 if i in (0, L - 1) else d - 2
        row = list(range(next_vertex, next_vertex + count))
        leaves.append(row)
        T.add_edges_from((i, x) for x in row)
        next_vertex += count
    N = next_vertex
    assert N == L * (d - 1) + 2 and N % 2 == 0 and nx.is_tree(T)
    G = T.copy()
    root = N
    G.add_edges_from((root, v) for v in T)
    dg = degrees(N + 1, G.edges)
    assert dg[:L] == [d + 1] * L and dg[L:N] == [2] * (N - L)
    assert dg[root] == N and nx.is_biconnected(G)
    assert F(1, 2) + F(1, d + 1) + F(1, N) < c
    # A heavy path with a hub endpoint has at least four hubs and hence
    # at least three chain edges, by the displayed strict inequality.
    assert (c - F(1, 2)) * (d + 1) - F(d + 1, N) > 3
    supported = set()
    for i, row in enumerate(leaves):
        assert len(row) >= 2
        for j, leaf in enumerate(row):
            C = (root, leaf, i, row[(j + 1) % len(row)])
            assert mass(C, dg) > 1
            supported |= cycle_edges(C)
        end = 0 if 2 * i >= L - 1 else L - 1
        P = nx.shortest_path(T, i, leaves[end][0])
        C = (root,) + tuple(P)
        assert mass(C, dg) >= 1
        supported |= cycle_edges(C)
    for i in range(L - 1):
        C = (root, leaves[i][0], i, i + 1, leaves[i + 1][0])
        assert mass(C, dg) > 1
        supported |= cycle_edges(C)
    assert supported == {edge(*e) for e in G.edges}
    lower = L - 2 * ((L - 1) // 3)
    assert lower >= F(L, 3)
    extra = ''
    if run_cpsat:
        chosen, rem, num = cpsat_heavy_optimum(N + 1, G.edges, c, seconds=90)
        assert len(rem) >= lower
        check_partition(G.edges, chosen, rem)
        extra = f'CP-SAT optimum residual {len(rem)} from {num} cycles'
    print('2-CONNECTED HUB CHAIN', 'c', c, 'L', L, 'd', d, 'n', N + 1,
          'forced spokes', lower, 'all edges 1-supported', True, extra)


def random_peeling_checks():
    """Check genuine maximal-packing residuals in random even graphs."""
    rng = Random(184204)
    total, nonempty = 0, 0
    for n in range(3, 10):
        for _ in range(25):
            E = set()
            for _ in range(rng.randrange(2, 16)):
                a, b, c = rng.sample(range(n), 3)
                E.symmetric_difference_update({edge(a, b), edge(b, c), edge(c, a)})
            dg = degrees(n, E)
            assert all(d % 2 == 0 for d in dg)
            for c in (F(1, 3), F(1, 2), F(2, 3), F(9, 10), F(1)):
                es, good = exact_heavy_cycles(n, E, c)
                rng.shuffle(good)
                used = 0
                for mask, _ in good:
                    if not mask & used:
                        used |= mask
                H = {e for i, e in enumerate(es) if not ((used >> i) & 1)}
                assert all(d % 2 == 0 for d in degrees(n, H))
                light_leaf_peeling(n, H, dg, c)
                total += 1
                nonempty += bool(H)
    print('LIGHT-PEEL exact checks:', total, 'maximal residuals, nonempty', nonempty)


def unsupported_checks():
    # The original light triangle is not itself a block-degree heavy cycle.
    D = 16
    E = {(0, 1), (0, 2), (1, 2)}
    n = 3
    for v in range(3):
        for _ in range((D - 2) // 2):
            E |= cycle_edges((v, n, n + 1))
            n += 2
    assert degrees(n, E)[:3] == [D] * 3
    counts = check_unsupported_bound(n, E, F(1, 5))
    assert counts[0] == 3
    print('UNSUPPORTED', 'c', F(1, 5), 'n', n, 'unsupported', counts[0],
          'removed block edges', counts[1])
    # A denser light block: K_5 with original degree 26 at each core vertex.
    n, D = 5, 26
    E = set(combinations(range(5), 2))
    for v in range(5):
        for _ in range((D - 4) // 2):
            E |= cycle_edges((v, n, n + 1))
            n += 2
    counts = check_unsupported_bound(n, E, F(1, 5))
    assert counts[0] == 10
    print('UNSUPPORTED K5', 'c', F(1, 5), 'n', n, 'unsupported', counts[0])
    rng = Random(184)
    for n in range(2, 9):
        for _ in range(40):
            p = rng.random()
            g = nx.gnp_random_graph(n, p, seed=rng.randrange(1 << 32))
            check_unsupported_bound(n, g.edges, F(1, 5))
    print('BLOCK-CHARGE random exact checks: 280 graphs')


def rank_density_obstruction(r=18):
    """BF/forest-rank inequalities alone do not imply the tempting ratio."""
    assert r % 6 == 0 and r >= 18
    base = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3),
            (1, 5), (1, 6), (2, 3), (2, 4), (2, 5)]
    n, s = 7 * r, r // 6
    H = {edge(u * r + i, v * r + j)
         for u, v in base for i in range(r) for j in range(r)}
    added = {edge(t * r + i, t * r + ((i + q) % r))
             for t in (4, 6) for q in range(1, s + 1) for i in range(r)}
    assert not H & added
    E = H | added
    dg = degrees(n, E)
    target = [3 * r, 5 * r, 5 * r, 3 * r, 4 * r // 3, 2 * r, 4 * r // 3]
    assert all(dg[v] == target[v // r] for v in range(n))
    assert all(d % 2 == 0 for d in dg)
    assert all(d % 2 == 0 for d in degrees(n, H))
    assert len(H) == 10 * r * r and len(E) == 31 * r * r // 3
    assert nx.is_biconnected(graph(n, H))
    assert not list(nx.bridges(graph(n, H)))
    x = [F(r, d) for d in target]
    size_scores, rank_scores = [], []
    for mask in range(1, 1 << 7):
        a = sum((x[u] + x[v] for u, v in base
                 if (mask >> u) & 1 and (mask >> v) & 1), F(0))
        t = mask.bit_count()
        size_scores.append(a / t)
        rank_scores.append(a / (F(t) - F(1, r)))
    assert max(size_scores) == F(13, 14)
    if r == 18:
        assert max(rank_scores) == F(117, 125)
    t = F(937, 1000)
    assert max(rank_scores) < t < F(15, 16)
    assert F(len(H), len(E)) == F(30, 31) > 2 * t / (1 + t)
    # A full alternating cycle in the blowup of base edge 2--4 is heavy;
    # hence this does NOT disprove an inequality assuming all H cycles light.
    C = [v for i in range(r) for v in (2 * r + i, 4 * r + i)]
    assert cycle_edges(C) <= H and mass(C, dg) == F(19, 20) > t
    print('RANK-DENSITY shortcut false', 'n', n, 'H edges', len(H),
          'G edges', len(E), 'max rank density', max(rank_scores),
          'target', F(15, 16), 'actual heavy cycle', mass(C, dg))


def cubic_matching_obstruction(k, c=F(9, 10), run_cpsat=False):
    """Two-connected cone with linear many forced residual spokes."""
    assert k >= 1 and k % 2 == 1
    Q = nx.Graph()
    Q.add_node(('C', 0))
    lc, tc, cc = 0, 0, 1
    for _ in range(3):
        Q.add_edge(('C', 0), ('L', lc))
        lc += 1
    for _ in range((k - 1) // 2):
        leaf = next(v for v in Q if v[0] == 'L')
        parent = next(iter(Q[leaf]))
        Q.remove_node(leaf)
        t = ('T', tc)
        tc += 1
        Q.add_edge(parent, t)
        for _ in range(2):
            centre = ('C', cc)
            cc += 1
            Q.add_edge(t, centre)
            for _ in range(2):
                Q.add_edge(centre, ('L', lc))
                lc += 1
    assert nx.is_tree(Q)
    H, loc, count = nx.Graph(), {}, 0
    central = []
    for node in Q:
        if node[0] != 'L':
            loc[node] = count
            H.add_node(count)
            if node[0] == 'C':
                central.append(count)
            count += 1
        else:
            V = list(range(count, count + 5))
            count += 5
            loc[node] = V[0]
            p, a, b, x, y = V
            H.add_edges_from(set(combinations(V, 2)) -
                             {edge(p, a), edge(p, b), edge(x, y)})
    H.add_edges_from((loc[u], loc[v]) for u, v in Q.edges)
    N = count
    assert N == 9 * k + 7 and all(d == 3 for _, d in H.degree)
    assert nx.is_connected(H) and N % 2 == 0
    remaining = H.copy()
    remaining.remove_nodes_from(central)
    odd = sum(len(comp) % 2 for comp in nx.connected_components(remaining))
    assert odd == 2 * k + 1 and len(central) == k
    nu = len(nx.max_weight_matching(H, maxcardinality=True))
    assert N - 2 * nu >= k + 1
    G = H.copy()
    root = N
    G.add_edges_from((root, v) for v in H)
    dg = [G.degree(v) for v in range(N + 1)]
    assert dg == [4] * N + [N] and nx.is_biconnected(G)
    assert c > F(3, 4) + F(1, N) and c <= 1
    # Verify every edge is in a >=1-heavy root cycle of a three-edge H path.
    covered = set()
    for v in H:
        for a in H[v]:
            for b in H[a]:
                for d in H[b]:
                    if len({v, a, b, d}) == 4:
                        C = (root, v, a, b, d)
                        assert mass(C, dg) == 1 + F(1, N)
                        covered |= cycle_edges(C)
    assert covered == {edge(*e) for e in G.edges}
    extra = ''
    if run_cpsat:
        chosen, rem, count_cycles = cpsat_heavy_optimum(N + 1, G.edges, c, seconds=90)
        assert len(rem) >= N - 2 * nu
        extra = f'CP-SAT optimum residual {len(rem)} from {count_cycles} cycles'
    print('2-CONNECTED', 'k', k, 'n', N + 1, 'spoke lower bound', N - 2 * nu,
          'all edges individually supported', True, extra)


def full_blowup_cpsat(k, c=F(1), seconds=90):
    """Find and independently verify a full heavy partition of the core blowup."""
    n = 9 * k
    E = sorted({edge(u * k + i, v * k + j)
                for u, v in CORE for i in range(k) for j in range(k)})
    dg = degrees(n, E)
    assert all(d % 2 == 0 for d in dg)
    L = lcm(*dg)
    K = int(F(n, 2) / c)
    model = cp_model.CpModel()
    arc, selected, active, lens = {}, {}, {}, []
    for z in range(K):
        active[z] = model.NewBoolVar(f'a{z}')
        arcs = []
        for v in range(n):
            selected[z, v] = model.NewBoolVar(f'v{z}_{v}')
            arcs.append((v, v, selected[z, v].Not()))
            model.Add(selected[z, v] <= active[z])
        for u, v in E:
            for x, y in ((u, v), (v, u)):
                arc[z, x, y] = model.NewBoolVar(f'x{z}_{x}_{y}')
                arcs.append((x, y, arc[z, x, y]))
        model.AddCircuit(arcs)
        length = sum(selected[z, v] for v in range(n))
        model.Add(length >= 3 * active[z])
        model.Add(c.denominator * sum((L // dg[v]) * selected[z, v] for v in range(n))
                  >= c.numerator * L * active[z])
        if lens:
            model.Add(lens[-1] >= length)
        lens.append(length)
    for u, v in E:
        model.Add(sum(arc[z, u, v] + arc[z, v, u] for z in range(K)) == 1)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_search_workers = 8
    solver.parameters.random_seed = 184
    status = solver.Solve(model)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        raise RuntimeError(('No blowup partition certified', solver.StatusName(status)))
    result = []
    for z in range(K):
        if not solver.Value(active[z]):
            continue
        nxt = {}
        for u, v in E:
            if solver.Value(arc[z, u, v]):
                nxt[u] = v
            if solver.Value(arc[z, v, u]):
                nxt[v] = u
        C = [min(nxt)]
        while nxt[C[-1]] != C[0]:
            C.append(nxt[C[-1]])
        assert len(C) == len(nxt) and mass(C, dg) >= c
        result.append(C)
    check_partition(E, result)
    print('BLOWUP CP-SAT', 'factor', k, 'n', n, 'm', len(E), 'c', c,
          'full heavy cycles', len(result), 'all independently verified')


def exact_cover_candidates(edges, good, node_limit=1_000_000):
    """Exhaustive exact cover DFS, or raises if the node limit is exceeded."""
    full = (1 << len(edges)) - 1
    by_edge = [[] for _ in edges]
    for mask, _ in good:
        work = mask
        while work:
            bit = work & -work
            work -= bit
            by_edge[bit.bit_length() - 1].append(mask)
    nodes = 0
    @lru_cache(None)
    def rec(rem):
        nonlocal nodes
        nodes += 1
        if nodes > node_limit:
            raise RuntimeError('exact-cover search unknown, node limit exceeded')
        if not rem:
            return ()
        work, best = rem, None
        while work:
            bit = work & -work
            work -= bit
            choices = [mask for mask in by_edge[bit.bit_length() - 1]
                       if mask & rem == mask]
            if not choices:
                return None
            if best is None or len(choices) < len(best):
                best = choices
            if len(best) == 1:
                break
        for mask in best:
            rest = rec(rem ^ mask)
            if rest is not None:
                return (mask,) + rest
        return None
    result = rec(full)
    if result is not None:
        union = 0
        for mask in result:
            assert not union & mask
            union |= mask
        assert union == full
    return result


def exhaustive_even_biconnected(n, thresholds):
    """All connected, 2-vertex-connected, even unlabeled graphs of order n."""
    t0 = time.monotonic()
    proc = subprocess.Popen(['geng', '-q', '-C', str(n)], stdout=subprocess.PIPE)
    stats = {t: Counter() for t in thresholds}
    samples = {t: [] for t in thresholds}
    for line in proc.stdout:
        G = nx.from_graph6_bytes(line.strip())
        dg = [G.degree(v) for v in range(n)]
        if any(d % 2 for d in dg):
            continue
        es, cycles = all_cycles(n, G.edges)
        L = lcm(*dg)
        data = [(sum(L // dg[v] for v in C), mask, C) for mask, C in cycles]
        full = (1 << len(es)) - 1
        for t in thresholds:
            st = stats[t]
            st['total'] += 1
            good = [(mask, C) for w, mask, C in data
                    if t.denominator * w >= t.numerator * L]
            support = 0
            for mask, _ in good:
                support |= mask
            if support != full:
                st['unsupported'] += 1
                continue
            st['supported'] += 1
            try:
                sol = exact_cover_candidates(es, good)
            except RuntimeError:
                st['unknown'] += 1
                continue
            if sol is None:
                st['compatibility'] += 1
                if len(samples[t]) < 3:
                    samples[t].append(line.strip().decode())
            else:
                st['full'] += 1
                by_mask = {mask: C for mask, C in good}
                check_partition(es, [by_mask[mask] for mask in sol])
    proc.stdout.close()
    assert proc.wait() == 0
    for t in thresholds:
        st = stats[t]
        assert st['total'] == st['unsupported'] + st['supported']
        assert st['supported'] == st['full'] + st['compatibility'] + st['unknown']
        print('EXHAUSTIVE', n, 'c', t, dict(st), 'examples', samples[t])
    print('EXHAUSTIVE seconds', round(time.monotonic() - t0, 2))
    return stats


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--exhaustive9', action='store_true',
                        help='also audit every biconnected even graph on 9 vertices')
    parser.add_argument('--blowup3', action='store_true',
                        help='also ask CP-SAT for a full 1-heavy partition of 3-blowup')
    args = parser.parse_args()
    raw_nine_vertex_witness()
    c1_ear_compatibility(7, run_cpsat=True)
    c1_ear_compatibility(9, run_cpsat=True)
    c1_ear_compatibility(21)
    for c in (F(1), F(9, 10), F(7, 8), F(3, 4), F(3, 5), F(1, 2),
              F(2, 5), F(1, 4), F(1, 10)):
        compatibility_gadget(c, 1)
    compatibility_gadget(F(9, 10), 3)
    circulant_switch(2, 6, 8, F(2, 3))
    circulant_switch(2, 8, 16, F(1, 2))
    circulant_switch(4, 14, 32, F(1, 2))
    random_peeling_checks()
    unsupported_checks()
    rank_density_obstruction()
    hub_chain_obstruction(8, 7, F(9, 10), run_cpsat=True)
    hub_chain_obstruction(12, 7, F(9, 10), run_cpsat=True)
    hub_chain_obstruction(42, 41, F(3, 5))
    cubic_matching_obstruction(1, run_cpsat=True)
    cubic_matching_obstruction(3, run_cpsat=True)
    cubic_matching_obstruction(5)
    full_blowup_cpsat(2)
    if args.blowup3:
        full_blowup_cpsat(3)
    result8 = exhaustive_even_biconnected(8, [F(1)])
    assert result8[F(1)]['total'] == result8[F(1)]['full'] == 162
    if args.exhaustive9:
        result9 = exhaustive_even_biconnected(9, [F(3, 4), F(4, 5), F(9, 10), F(1)])
        assert (result9[F(3, 4)]['total'], result9[F(3, 4)]['unsupported'],
                result9[F(3, 4)]['full'], result9[F(3, 4)]['compatibility']) == (1648, 0, 1648, 0)
        assert (result9[F(4, 5)]['unsupported'], result9[F(4, 5)]['full'],
                result9[F(4, 5)]['compatibility']) == (1, 1647, 0)
        assert (result9[F(9, 10)]['unsupported'], result9[F(9, 10)]['full'],
                result9[F(9, 10)]['compatibility']) == (1, 1641, 6)
        assert (result9[F(1)]['unsupported'], result9[F(1)]['full'],
                result9[F(1)]['compatibility']) == (1, 1634, 13)
        assert all(not result9[t]['unknown'] for t in result9)
    print('ALL FINITE CHECKS PASSED; no universal statement follows from finite tests.')


if __name__ == '__main__':
    main()
