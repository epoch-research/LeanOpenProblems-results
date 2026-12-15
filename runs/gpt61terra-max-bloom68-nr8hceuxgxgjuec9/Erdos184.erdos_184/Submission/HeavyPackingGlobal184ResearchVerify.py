#!/usr/bin/env python3
"""Finite certificates for HeavyPackingGlobal184Research.md.

Uses exact rational weights and checks actual simple cycles and edge
multiplicities.  The LP check uses SciPy only as an independent numerical
check; the note gives exact primal and dual/parity proofs.  Infinite claims
are proved in the accompanying note, not inferred from these tests.
"""
from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations, permutations
from math import gcd
from random import Random

import networkx as nx
import numpy as np
from scipy.optimize import linprog

from WeightedPotential184Verify import all_cycles, walecki
from HeavySwitch184Verify import (
    CORE, CORE_CYCLES, CORE_FRACTIONAL, CORE_REMAINDER,
    circulant_switch,
)
from CoverGlobal184ResearchVerify import k4_matching, paley


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def cycle_edges(c):
    assert len(c) >= 3 and len(set(c)) == len(c), c
    ans = {edge(c[i], c[(i + 1) % len(c)]) for i in range(len(c))}
    assert len(ans) == len(c)
    return ans


def degrees(n, es):
    d = [0] * n
    for u, v in es:
        d[u] += 1
        d[v] += 1
    return d


def mass(c, deg):
    assert all(deg[v] > 0 for v in c)
    return sum((F(1, deg[v]) for v in c), F(0))


def make_graph(n, es):
    g = nx.Graph()
    g.add_nodes_from(range(n))
    g.add_edges_from(es)
    assert nx.number_of_selfloops(g) == 0
    return g


def fractional_check(n, es, weighted_cycles, c=None):
    """Return the exact edge capacities, checking all cycles in the host."""
    deg = degrees(n, es)
    cover = {e: F(0) for e in es}
    for amount, cyc in weighted_cycles:
        amount = F(amount)
        assert amount >= 0
        ee = cycle_edges(cyc)
        assert ee <= es
        if c is not None and amount:
            assert mass(cyc, deg) >= c, (cyc, mass(cyc, deg), c)
        for e in ee:
            cover[e] += amount
    assert all(F(0) <= x <= F(1) for x in cover.values())
    return cover


def exact_partition(n, es, cycles, leftover=()):
    leftover = set(leftover)
    cover = fractional_check(n, es, [(F(1), c) for c in cycles])
    assert {e for e, x in cover.items() if x == 0} == leftover
    assert all(x == (0 if e in leftover else 1) for e, x in cover.items())
    return cover


def even_residual(n, es):
    assert all(d % 2 == 0 for d in degrees(n, es))


def bipartite_factors(A, B):
    """Explicit 2|A|-cycles partition K_{A,B}, |A|<=|B| both even."""
    a, b = len(A), len(B)
    assert 2 <= a <= b and a % 2 == b % 2 == 0
    ans = []
    for t in range(b // 2):
        z = []
        for i in range(a):
            z += [A[i], B[(2 * t + i) % b]]
        ans.append(tuple(z))
    return ans


def block_parents(n, es, block_edges):
    """Root the incidence forest, including non-articulation vertices."""
    sets = [set(e for uv in E for e in uv) for E in block_edges]
    inc = [[] for _ in range(n)]
    for i, vs in enumerate(sets):
        for v in vs:
            inc[v].append(i)
    g = make_graph(n, es)
    seen_v, seen_b, parent = set(), set(), {}
    for component in nx.connected_components(g):
        root = min(component)
        assert root not in seen_v
        seen_v.add(root)
        queue = deque([root])
        while queue:
            v = queue.popleft()
            for i in inc[v]:
                if i in seen_b:
                    continue
                seen_b.add(i)
                parent[i] = v
                for u in sets[i] - {v}:
                    assert u not in seen_v
                    seen_v.add(u)
                    queue.append(u)
    assert len(seen_v) == n and len(seen_b) == len(sets)
    return sets, parent, nx.number_connected_components(g)


def transfer_audit(n, es, block_cycles, c, s=F(1), homogeneous=True):
    """Exact audit of all inequalities used in the transfer theorem.

    block_cycles is a list of (edge set, [(rational weight, cycle), ...]).
    Local deficits may be nonzero.  Tests all block, root, and edge capacities.
    """
    assert 0 < c < s
    block_edges = [set(be) for be, _ in block_cycles]
    assert sum(map(len, block_edges)) == len(es)
    assert set().union(*block_edges) == es if block_edges else not es
    g = make_graph(n, es)
    actual = {frozenset(edge(u, v) for u, v in be)
              for be in nx.biconnected_component_edges(g)}
    assert actual == {frozenset(be) for be in block_edges}
    block_vs, parent, cc = block_parents(n, es, block_edges)
    deg = degrees(n, es)
    max_block_degree = [0]*n
    rank = n - cc
    assert sum(len(vs) - 1 for vs in block_vs) == rank
    S = 0
    P = F(0)
    weighted_P = F(0)
    baseline = F(0)
    lost = F(0)
    kept = []
    discarded = []
    all_integral = True
    lam = 1 - c / s
    for i, (be, cycles) in enumerate(block_cycles):
        vs = block_vs[i]
        db = {v: 0 for v in vs}
        for u, v in be:
            db[u] += 1
            db[v] += 1
        if not be:
            continue
        S += db[parent[i]]
        qdeg = [0] * n
        for v in vs:
            qdeg[v] = db[v]
            max_block_degree[v] = max(max_block_degree[v], db[v])
        ccov = {e: F(0) for e in be}
        local_lost = F(0)
        for x, cyc in cycles:
            x = F(x)
            all_integral &= x.denominator == 1
            ee = cycle_edges(cyc)
            assert ee <= be and mass(cyc, qdeg) >= s
            for e in ee:
                ccov[e] += x
            if mass(cyc, deg) < c:
                local_lost += x * len(cyc)
                discarded.append((x, cyc))
            else:
                kept.append((x, cyc))
        assert all(0 <= x <= 1 for x in ccov.values())
        baseline += sum((1 - x for x in ccov.values()), F(0))
        P_i = sum((F(db[v] * (deg[v] - db[v]), deg[v]) for v in vs), F(0))
        P += P_i
        if homogeneous:
            dvals = set(db.values())
            if len(dvals) == 1:
                q = F(1, next(iter(dvals)))
                beta = F(1, 2)
            else:
                bgraph = make_graph(n, be)
                sub = bgraph.subgraph(vs)
                assert nx.is_bipartite(sub)
                colors = nx.algorithms.bipartite.color(sub)
                sides = [{v for v in vs if colors[v] == k} for k in (0, 1)]
                ds = [{db[v] for v in side} for side in sides]
                assert all(len(a) == 1 for a in ds)
                a, b = [next(iter(a)) for a in ds]
                q = (F(1, a) + F(1, b)) / 2
                beta = F(max(a, b), a + b)
            assert F(1, 2) / q <= beta * min(db.values())
            for x, cyc in cycles:
                assert mass(cyc, qdeg) == q * len(cyc)
            assert local_lost <= beta * P_i / lam
            weighted_P += beta * P_i
        else:
            ratio = F(max(db.values()), min(db.values()))
            assert local_lost <= ratio * P_i / (2 * lam)
            weighted_P += ratio * P_i / 2
        lost += local_lost
    I = sum(deg[v]-max_block_degree[v] for v in range(n))
    assert I <= S <= rank
    assert I <= P <= 2*I
    assert P <= 2 * S
    assert lost <= weighted_P / lam
    cover = fractional_check(n, es, kept, c)
    deficit = sum((1 - x for x in cover.values()), F(0))
    assert deficit == baseline + lost
    if baseline == 0:
        # The residual is explicitly a nonnegative combination of whole
        # simple cycles, not merely an arbitrary vector satisfying capacities.
        dropped_cover = fractional_check(n, es, discarded)
        assert all(1 - cover[e] == dropped_cover[e] for e in es)
    if homogeneous:
        assert deficit <= baseline + F(2 * rank, 1) / lam
    nonisolated = sum(d > 0 for d in deg)
    assert sum((x for x, _ in kept), F(0)) <= F(nonisolated, 2) / c
    if all_integral:
        res = {e for e, x in cover.items() if not x}
        assert all(x in (0, 1) for x in cover.values())
        even_residual(n, res)  # original graphs in these tests are even
    return deficit, baseline, lost, S, P


def overlap_audit(n, es, cells, c, s=F(1)):
    """Exact transfer audit for edge-disjoint cells with vertex overlap."""
    assert 0 < c < s
    assert sum(len(be) for be, _ in cells) == len(es)
    assert (set().union(*(be for be, _ in cells)) == es if cells else not es)
    dg = degrees(n, es)
    max_cell_degree = [0]*n
    P = weighted_P = baseline = lost = F(0)
    kept, discarded = [], []
    betas = []
    all_integral = True
    lam = 1-c/s
    for be, local in cells:
        assert be
        vs = {v for e in be for v in e}
        dl = degrees(n, be)
        for v in vs:
            max_cell_degree[v] = max(max_cell_degree[v], dl[v])
        positive = {dl[v] for v in vs}
        if len(positive) == 1:
            beta = F(1, 2)
        else:
            sub = make_graph(n, be).subgraph(vs)
            if nx.is_bipartite(sub):
                colors = nx.algorithms.bipartite.color(sub)
                sides = [{v for v in vs if colors[v] == k} for k in (0, 1)]
                vals = [{dl[v] for v in side} for side in sides]
            else:
                vals = []
            if len(vals) == 2 and all(len(a) == 1 for a in vals):
                a, b = [next(iter(a)) for a in vals]
                beta = F(max(a, b), a+b)
            else:
                beta = F(max(positive), 2*min(positive))
        betas.append(beta)
        Pi = sum((F(dl[v]*(dg[v]-dl[v]), dg[v]) for v in vs), F(0))
        P += Pi
        weighted_P += beta*Pi
        cov = {e: F(0) for e in be}
        loss_i = F(0)
        for x, C in local:
            x = F(x)
            assert x >= 0 and cycle_edges(C) <= be and mass(C, dl) >= s
            all_integral &= x.denominator == 1
            for e in cycle_edges(C):
                cov[e] += x
            if mass(C, dg) < c:
                loss_i += x*len(C)
                discarded.append((x, C))
            else:
                kept.append((x, C))
        assert all(0 <= x <= 1 for x in cov.values())
        assert loss_i <= beta*Pi/lam
        baseline += sum((1-x for x in cov.values()), F(0))
        lost += loss_i
    I = sum(dg[v]-max_cell_degree[v] for v in range(n))
    assert I <= P <= 2*I
    assert lost <= weighted_P/lam <= 2*max(betas, default=0)*I/lam
    cov = fractional_check(n, es, kept, c)
    deficit = sum((1-x for x in cov.values()), F(0))
    assert deficit == baseline + lost
    if baseline == 0:
        dropped_cov = fractional_check(n, es, discarded)
        assert all(1-cov[e] == dropped_cov[e] for e in es)
    if all_integral and all(d % 2 == 0 for d in dg):
        assert all(x in (0, 1) for x in cov.values())
        even_residual(n, {e for e in es if not cov[e]})
    return deficit, baseline, I, P


def random_block_tree(rng, steps, fractional, regular_only=False):
    n, es, blocks = 1, set(), []
    for _ in range(steps):
        anchor = rng.randrange(n)
        if regular_only or rng.randrange(2) == 0:
            size = rng.choice((3, 5, 7, 9))
            vs = [anchor] + list(range(n, n + size - 1))
            n += size - 1
            be = {edge(u, v) for u, v in combinations(vs, 2)}
            local = [tuple(vs[i] for i in cyc) for cyc in walecki(size)]
            perm = vs[:]
            rng.shuffle(perm)
            second = [tuple(perm[i] for i in cyc) for cyc in walecki(size)]
        else:
            a = rng.choice((2, 4, 6))
            b = rng.choice([j for j in (2, 4, 6, 8, 10) if j >= a])
            vs = [anchor] + list(range(n, n + a + b - 1))
            n += a + b - 1
            rng.shuffle(vs)
            A, B = vs[:a], vs[a:]
            be = {edge(u, v) for u in A for v in B}
            local = bipartite_factors(A, B)
            A2, B2 = A[:], B[:]
            rng.shuffle(A2)
            rng.shuffle(B2)
            second = bipartite_factors(A2, B2)
        assert not es.intersection(be)
        es |= be
        xcycles = [(F(1, 2), z) for z in local + second] if fractional else [(F(1), z) for z in local]
        blocks.append((be, xcycles))
    n += rng.randrange(3)  # include isolated vertices in the rank budget
    even_residual(n, es)
    return n, es, blocks


def test_even_reduction():
    rng = Random(1843061)
    count = 0
    for n in range(21):
        for _ in range(7):
            threshold = rng.random()
            es = {edge(u, v) for u, v in combinations(range(n), 2)
                  if rng.random() < threshold}
            g = make_graph(n, es)
            parity = [d % 2 for d in degrees(n, es)]
            J = set()
            comps = list(nx.connected_components(g))
            for comp in comps:
                root = min(comp)
                tree_edges = list(nx.bfs_edges(g, root))
                parent = {v: u for u, v in tree_edges}
                order = [root] + [v for u, v in tree_edges]
                for v in reversed(order[1:]):
                    if parity[v]:
                        J.add(edge(v, parent[v]))
                        parity[v] ^= 1
                        parity[parent[v]] ^= 1
                assert parity[root] == 0
            assert J <= es and len(J) <= n-len(comps)
            assert not any(parity)
            even_residual(n, es-J)
            count += 1
    print('EVEN REDUCTION', count, 'arbitrary graphs; spanning-forest parity checked')


def test_transfer():
    for n in (0, 1, 7):
        assert transfer_audit(n, set(), [], F(1, 5))[:3] == (0, 0, 0)
    for a in range(2, 14, 2):
        for b in range(a, 18, 2):
            n = a + b
            A, B = list(range(a)), list(range(a, n))
            es = {edge(u, v) for u in A for v in B}
            factors = bipartite_factors(A, B)
            exact_partition(n, es, factors)
            dd = degrees(n, es)
            assert all(mass(z, dd) == 1 + F(a, b) for z in factors)
    rng = Random(1842025)
    tests, positive = 0, 0
    for regular_only in (False, True):
        for fractional in (False, True):
            for _ in range(55):
                n, es, blocks = random_block_tree(rng, rng.randrange(1, 15), fractional, regular_only)
                c = rng.choice((F(1, 5), F(2, 5), F(3, 4), F(9, 10)))
                deficit, baseline, lost, S, P = transfer_audit(n, es, blocks, c)
                assert baseline == 0
                if regular_only:
                    assert deficit <= F(n - nx.number_connected_components(make_graph(n, es)), 1) / (1 - c)
                tests += 1
                positive += lost > 0
    assert positive
    print('TRANSFER', tests, 'random rooted block trees; positive discarded loss', positive,
          'and 33 explicit even-complete-bipartite factorizations')



def test_general_transfer():
    """Random nonregular even cores with many attached petals, s=1/3."""
    rng = Random(1843030)
    positive = 0
    for _ in range(45):
        ncore = 9
        core = set()
        for _ in range(rng.randrange(3, 20)):
            C = tuple(rng.sample(range(ncore), rng.randrange(3, ncore+1)))
            core.symmetric_difference_update(cycle_edges(C))
        even_residual(ncore, core)
        assert len({d for d in degrees(ncore, core) if d}) > 1
        cg = make_graph(ncore, core)
        local = []
        for be0 in nx.biconnected_component_edges(cg):
            be = {edge(u, v) for u, v in be0}
            work = make_graph(ncore, be)
            cycles = []
            while work.number_of_edges():
                walk = nx.find_cycle(work)
                C = tuple(u for u, v in walk)
                assert cycle_edges(C) == {edge(u, v) for u, v in walk}
                work.remove_edges_from(walk)
                cycles.append((F(1), C))
            local.append((be, cycles))
        n, es = ncore, set(core)
        for v in range(ncore):
            for _ in range(rng.randrange(8, 13)):
                C = (v, n, n+1)
                n += 2
                be = cycle_edges(C)
                es |= be
                local.append((be, [(F(1), C)]))
        deficit, baseline, lost, _, _ = transfer_audit(n, es, local, F(1, 5), F(1, 3), homogeneous=False)
        assert baseline == 0 and deficit == lost
        positive += lost > 0
    assert positive
    print('GENERAL TRANSFER', 45, 'nonregular even cores with petals;',
          'positive discarded loss', positive)


def test_overlapping_cells():
    rng = Random(1843051)
    positive = genuine_fractional = 0
    for d in (4, 6, 8):
        for ncore in (10, 12, 14):
            for trial in range(10):
                core = nx.random_regular_graph(d, ncore, seed=rng.randrange(1 << 32))
                core_edges = {edge(u, v) for u, v in core.edges()}
                work = core.copy()
                groups = [[], []]
                while work.number_of_edges():
                    walk = nx.find_cycle(work)
                    C = tuple(u for u, v in walk)
                    assert cycle_edges(C) == {edge(u, v) for u, v in walk}
                    work.remove_edges_from(walk)
                    groups[rng.randrange(2)].append(C)
                cells = []
                for cycles in groups:
                    if cycles:
                        be = set().union(*(cycle_edges(C) for C in cycles))
                        if trial % 2 == 0:
                            edges = list(be)
                            rng.shuffle(edges)
                            alt_graph = nx.Graph()
                            alt_graph.add_nodes_from(range(ncore))
                            alt_graph.add_edges_from(edges)
                            alternate = []
                            while alt_graph.number_of_edges():
                                walk = nx.find_cycle(alt_graph)
                                C = tuple(u for u, v in walk)
                                assert cycle_edges(C) == {edge(u, v) for u, v in walk}
                                alt_graph.remove_edges_from(walk)
                                alternate.append(C)
                            if ({frozenset(cycle_edges(C)) for C in cycles} !=
                                    {frozenset(cycle_edges(C)) for C in alternate}):
                                genuine_fractional += 1
                            local = [(F(1, 2), C) for C in cycles + alternate]
                        else:
                            local = [(F(1), C) for C in cycles]
                        cells.append((be, local))
                n, es = ncore, set(core_edges)
                for v in range(ncore):
                    for _ in range(rng.randrange(3, 10)):
                        C = (v, n, n+1)
                        n += 2
                        be = cycle_edges(C)
                        es |= be
                        cells.append((be, [(F(1), C)]))
                deficit, baseline, I, P = overlap_audit(n, es, cells, F(1, 5), F(1, 3))
                assert baseline == 0 and I <= P <= 2*I
                positive += deficit > 0
    assert positive and genuine_fractional
    print('OVERLAP TRANSFER', 90, 'random overlapping-cell graphs;',
          'positive discarded loss', positive,
          'nonidentical fractional local partitions', genuine_fractional)

    # Two overlapping K_{2,9} cells have odd local degree at their shared
    # vertices, but their sum is even.  Four-cycle orbit averaging gives an
    # exact fractional local partition with a genuinely fractional residual.
    b, n = 9, 20
    es, cells, high, sides, petals = set(), [], [], [], []
    for j in range(2):
        side = list(range(2+j*b, 2+(j+1)*b))
        sides.append(side)
        be = {edge(v, x) for v in (0, 1) for x in side}
        es |= be
        local = [(F(1, b-1), (0, x, 1, y))
                 for x, y in combinations(side, 2)]
        cells.append((be, local))
        high += side[2:]
    for v in high:
        for _ in range(8):
            C = (v, n, n+1)
            n += 2
            be = cycle_edges(C)
            es |= be
            cells.append((be, [(F(1), C)]))
            petals.append(C)
    assert n == 244 and all(d % 2 == 0 for d in degrees(n, es))
    deficit, baseline, I, P = overlap_audit(n, es, cells, F(1, 2))
    assert deficit == 21 and baseline == 0 and I == n-2
    dg = degrees(n, es)
    kept = [(x, C) for _, local in cells for x, C in local if mass(C, dg) >= F(1, 2)]
    cov = fractional_check(n, es, kept, F(1, 2))
    expected = {edge(v, x) for v in (0, 1) for x in high}
    assert {e: 1-cov[e] for e in es if cov[e] < 1} == {e: F(3, 4) for e in expected}
    within = [(0, side[i], 1, side[i+1]) for side in sides for i in range(0, 8, 2)]
    mixed = (0, sides[0][-1], 1, sides[1][-1])
    assert len(within) == 8 and len(petals) == 112
    assert min(mass(C, dg) for C in within+[mixed]) == F(2, 9) > F(1, 5)
    assert all(mass(C, dg) > 1 for C in petals)
    exact_partition(n, es, within + [mixed] + petals)
    print('OVERLAP SEMIREGULAR: 2 K_2,9 cells, odd local/even original',
          'degrees; fractional transfer deficit 21 at 1/2; exact global',
          '1/5-heavy parity switch with zero residual')

    # Base graph H0 plus four side triangles decomposes into R0 and B0.
    H0 = (0,6,1,7,2,8,3,9,4,10,5,11)
    R0 = (0,6,10,8,3,5,4,9,11,7,1,2)
    B0 = (0,11,5,10,4,3,9,7,2,8,6,1)
    base_tri = ((0,1,2), (3,4,5), (6,8,10), (7,9,11))
    base_union = cycle_edges(H0) | set().union(*(cycle_edges(C) for C in base_tri))
    exact_partition(12, base_union, [R0, B0])
    shifted = {edge(0, 6), edge(3, 9)}
    def voltage(C):
        return sum((1 if C[i] < 6 else -1)
                   for i in range(len(C)) if edge(C[i], C[(i+1) % len(C)]) in shifted)
    assert [voltage(C) for C in (H0, R0, B0)] == [2, 1, 1]

    rows = []
    for q in (1, 3, 5, 9, 15):
        a, n = 6*q, 12*q
        def vtx(base, t):
            return (base*q+t) if base < 6 else a+(base-6)*q+t
        def lift(C):
            out, t = [], 0
            for _ in range(q):
                for i, v in enumerate(C):
                    out.append(vtx(v, t))
                    nxt = C[(i+1) % len(C)]
                    if edge(v, nxt) in shifted:
                        t = (t + (1 if v < 6 else -1)) % q
            assert t == 0 and len(set(out)) == n
            return tuple(out)
        H, red, blue = (lift(C) for C in (H0, R0, B0))
        triangles = [tuple(vtx(v, t) for v in C)
                     for t in range(q) for C in base_tri]
        tri_edges = set().union(*(cycle_edges(C) for C in triangles))
        assert len(tri_edges) == n
        exact_partition(n, cycle_edges(H) | tri_edges, [red, blue])
        A, B = list(H[::2]), list(H[1::2])
        assert set(A) == set(range(a)) and set(B) == set(range(a, n))
        cross = {edge(u, v) for u in A for v in B}
        factors = bipartite_factors(A, B)
        assert cycle_edges(factors[0]) == cycle_edges(H)
        es = cross | tri_edges
        exact_partition(n, es, factors + triangles)
        switched = factors[1:] + [red, blue]
        exact_partition(n, es, switched)
        dg = degrees(n, es)
        assert set(dg) == {a+2} and all(mass(C, dg) > 1 for C in switched)
        assert len(switched) == a//2+1 and len(switched)*n == len(es)
        cells = [(cross, [(F(1), C) for C in factors])]
        cells += [(cycle_edges(C), [(F(1), C)]) for C in triangles]
        deficit, baseline, I, P = overlap_audit(n, es, cells, F(1, 5))
        assert baseline == 0 and I == 2*n and P == F(4*a*n, a+2)
        assert deficit == (0 if q == 1 else n)
        g = make_graph(n, es)
        assert nx.is_biconnected(g)
        x0, x1, y0 = vtx(0, 0), vtx(1, 0), vtx(6, 0)
        assert len(set(g[x0]) & set(g[x1])) == a+1
        assert len(set(g[x0]) & set(g[y0])) == 4
        rows.append((q, n, int(deficit), len(switched)))
    # Even lift order is a genuine compatibility issue: H0 has two
    # components although red and blue each remain spanning Hamilton cycles.
    for q in (2, 4, 6):
        a, n = 6*q, 12*q
        def vtx(base, t):
            return (base*q+t) if base < 6 else a+(base-6)*q+t
        def lift_components(C):
            seen, components = set(), []
            for start in range(q):
                if start in seen:
                    continue
                out, t = [], start
                while True:
                    assert t not in seen
                    seen.add(t)
                    for i, v in enumerate(C):
                        out.append(vtx(v, t))
                        nxt = C[(i+1) % len(C)]
                        if edge(v, nxt) in shifted:
                            t = (t + (1 if v < 6 else -1)) % q
                    if t == start:
                        break
                assert len(out) == len(set(out))
                components.append(tuple(out))
            return components
        hs, reds, blues = (lift_components(C) for C in (H0, R0, B0))
        assert len(hs) == 2 and all(len(C) == n//2 for C in hs)
        assert len(reds) == len(blues) == 1
        triangles = [tuple(vtx(v, t) for v in C)
                     for t in range(q) for C in base_tri]
        union = set().union(*(cycle_edges(C) for C in hs + triangles))
        exact_partition(n, union, reds + blues)
    print('OVERLAP GLOBAL SWITCH (odd q,n,fixed-support residual,1-heavy cycles):',
          rows, '; even-q two-component parity checked')


def test_edge_transitive_orbit():
    # Kneser model of Petersen: 10 two-sets; edges join disjoint two-sets.
    two = list(combinations(range(5), 2))
    pind = {frozenset(z): i for i, z in enumerate(two)}
    pedges = [edge(i, j) for i, j in combinations(range(10), 2)
              if set(two[i]).isdisjoint(two[j])]
    assert len(pedges) == 15
    vindex = {e: i for i, e in enumerate(pedges)}
    es = {edge(i, j) for i, j in combinations(range(15), 2)
          if set(pedges[i]) & set(pedges[j])}
    assert len(es) == 30 and set(degrees(15, es)) == {4}
    _, cycles = all_cycles(15, sorted(es))
    C = next(tuple(c) for _, c in cycles if len(c) == 15)
    images, automorphisms, orbit_e = [], [], set()
    e0 = next(iter(es))
    for perm in permutations(range(5)):
        pv = {i: pind[frozenset(perm[x] for x in two[i])] for i in range(10)}
        lv = {i: vindex[edge(pv[u], pv[v])] for i, (u, v) in enumerate(pedges)}
        images.append(tuple(lv[v] for v in C))
        automorphisms.append(lv)
        orbit_e.add(edge(lv[e0[0]], lv[e0[1]]))
    assert orbit_e == es and len(images) == 120
    weighted = [(F(1, 60), c) for c in images]
    cov = fractional_check(15, es, weighted, F(1))
    assert all(v == 1 for v in cov.values())
    assert sum(x for x, _ in weighted) == 2
    # Repeat the transfer with a nonspanning heavy orbit and attached petals;
    # some orbit cycles become light in the original graph. The retained
    # fractional packing and its cycle-cone residual are checked exactly.
    short = next(tuple(c) for _, c in cycles if len(c) == 5)
    orbit = [(F(1, 20), tuple(a[v] for v in short)) for a in automorphisms]
    graph_edges, n, petal_blocks = set(es), 15, []
    for v in short[:3]:
        for _ in range(5):
            Cpetal = (v, n, n+1)
            n += 2
            ee = cycle_edges(Cpetal)
            graph_edges |= ee
            petal_blocks.append((ee, [(F(1), Cpetal)]))
    blocks = [(es, orbit)] + petal_blocks
    deficit, baseline, lost, _, _ = transfer_audit(n, graph_edges, blocks, F(9, 10))
    assert baseline == 0 and 0 < lost == deficit < len(es)
    # Explicit integral refactorization; every cycle has original mass > 1.
    switched = [(0,1,2,12,6,9,10,13,8,7,4,14,11),
                (0,2,5,4,3,13,1,8,6,7,14), (3,5,12,9,11,10)]
    exact_partition(15, es, switched)
    assert all(mass(C, degrees(15, es)) > 1 for C in switched)
    # Exact finite certificate that Petersen has no Hamilton cycle:
    # all six perfect matchings leave two five-cycles.
    pg = make_graph(10, set(pedges))
    def matchings(U):
        if not U:
            yield ()
            return
        v = min(U)
        for w in sorted(set(pg.neighbors(v)) & U):
            for rest in matchings(U - {v, w}):
                yield ((v, w),) + rest
    matches = list(matchings(set(range(10))))
    assert len(matches) == 6
    for M in matches:
        R = pg.copy()
        R.remove_edges_from(M)
        assert sorted(len(C) for C in nx.connected_components(R)) == [5, 5]
        assert all(d == 2 for _, d in R.degree())
    print('EDGE-TRANSITIVE ORBIT Petersen line graph: 120 automorphisms,',
          'fractional cycle cost 2, actual three-cycle switch,',
          'padded-orbit fractional deficit', lost,
          'and six-matchings certificate for Petersen non-Hamiltonicity')


def core_gadget(k):
    c, D = F(1, 5), 20
    n = 9 * k
    es, petals, choices, core_blocks = set(), [], [], []
    for j in range(k):
        off = 9 * j
        block = {edge(off + u, off + v) for u, v in CORE}
        core_blocks.append(block)
        es |= block
        local_deg = degrees(9, CORE)
        chosen = None
        for v in range(9):
            for _ in range((D - local_deg[v]) // 2):
                x, y = n, n + 1
                n += 2
                cyc = (off + v, x, y)
                es |= cycle_edges(cyc)
                if v == 7 and chosen is None:
                    chosen = len(petals)
                petals.append(cyc)
        assert chosen is not None
        choices.append(chosen)
    hub = n
    n += 1
    for i in choices:
        v, x, y = petals[i]
        es.remove(edge(x, y))
        petals[i] = (v, x, hub, y)
        es |= cycle_edges(petals[i]) - {edge(v, x), edge(v, y)}
    assert n == 159 * k + 1 and len(es) == 241 * k
    return n, es, core_blocks, petals


def test_parity_gap():
    c = F(1, 5)
    local_deg = degrees(9, CORE)
    _, cs = all_cycles(9, sorted(CORE))
    heavy = [(mask, tuple(C)) for mask, C in cs if len(C) >= 4]
    assert len(cs) == 28 and len(heavy) == 21
    spokes = {e for e in CORE if 8 in e}
    tree = set(CORE) - spokes
    assert len(spokes) == 8 and len(tree) == 7
    for _, cyc in heavy:
        ee = cycle_edges(cyc)
        assert len(ee & spokes) == 2 and len(ee & tree) >= 2
    # Numerically corroborate, but do not use as the proof of, the LP values.
    E = sorted(CORE)
    A = np.array([[int(e in cycle_edges(C)) for _, C in heavy] for e in E], float)
    base = linprog(-A.sum(axis=0), A_ub=A, b_ub=np.ones(len(E)),
                   bounds=(0, None), method='highs')
    assert base.success and abs(len(E) + base.fun - 1) < 1e-8
    rows = []
    for v in range(8):
        row = np.zeros(len(E))
        row[E.index(edge(v, 8))] = 1
        for e in tree:
            if v in e:
                row[E.index(e)] -= 1
        rows.append(row)
    # Variables are cycle weights x and residuals z; these rows are
    # z_{v8} <= sum of residual tree edges at v.
    rows = np.asarray(rows)
    parity = linprog(np.r_[np.zeros(len(heavy)), np.ones(len(E))],
                     A_ub=np.hstack((np.zeros((8, len(heavy))), rows)),
                     b_ub=np.zeros(8),
                     A_eq=np.hstack((A, np.eye(len(E)))), b_eq=np.ones(len(E)),
                     bounds=(0, None), method='highs')
    assert parity.success and abs(parity.fun - 3) < 1e-8
    for k in (1, 2, 5):
        n, es, cores, petals = core_gadget(k)
        deg = degrees(n, es)
        assert all(x % 2 == 0 for x in deg)
        integ = [tuple(9*j + v for v in C) for j in range(k) for C in CORE_CYCLES] + petals
        rem = {edge(9*j+u, 9*j+v) for j in range(k) for u, v in CORE_REMAINDER}
        exact_partition(n, es, integ, rem)
        assert len(rem) == 3*k and all(mass(C, deg) >= c for C in integ)
        frac = [(F(x), tuple(9*j+v for v in C)) for j in range(k)
                for x, C in CORE_FRACTIONAL] + [(F(1), C) for C in petals]
        cov = fractional_check(n, es, frac, c)
        deficit = {e: 1-x for e, x in cov.items() if x < 1}
        assert deficit == {edge(9*j+7, 9*j+8): F(1) for j in range(k)}
        # Isolate each core vertex together with its external attached branch.
        # Its global cut is exactly the corresponding singleton cut in the core.
        g = make_graph(n, es)
        for j, be in enumerate(cores):
            temp = g.copy()
            temp.remove_edges_from(be)
            for v in range(8):
                v += 9*j
                branch = nx.node_connected_component(temp, v)
                assert branch.intersection(range(9*j, 9*j+9)) == {v}
                cut = {e for e in es if (e[0] in branch) != (e[1] in branch)}
                assert cut == {e for e in be if v in e}
        # Direct bounded-ratio transfer has s=19/24, R=4; check its
        # entire rooted-block calculation and the exact three-edge loss.
        assert min(mass(C, local_deg) for C in CORE_CYCLES + ((5, 7, 8),)) == F(19, 24)
        local = []
        for j, block in enumerate(cores):
            cc = [tuple(9*j+v for v in C) for C in CORE_CYCLES + ((5, 7, 8),)]
            local.append((block, [(F(1), C) for C in cc]))
        local += [(cycle_edges(C), [(F(1), C)]) for C in petals]
        loss, baseline, _, _, _ = transfer_audit(n, es, local, c, F(19, 24), homogeneous=False)
        assert baseline == 0 and loss == 3*k
        assert loss <= F(4*(n-1), 1)/(1-c/F(19, 24))
    print('PARITY GAP c=1/5: exact fractional k, integral and cut-parity LP 3k;',
          'global branch cuts checked for k=1,2,5')


def two_factor_components(es, vertices):
    vs = set(vertices)
    adj = {v: [] for v in vs}
    for u, v in es:
        assert u in vs and v in vs
        adj[u].append(v)
        adj[v].append(u)
    assert all(len(z) == 2 for z in adj.values())
    seen, cs = set(), []
    while seen != vs:
        start = min(vs - seen)
        cyc = [start]
        prev, cur = None, start
        while True:
            nxt = next(v for v in adj[cur] if v != prev)
            if nxt == start:
                break
            assert nxt not in cyc
            cyc.append(nxt)
            prev, cur = cur, nxt
        assert len(cyc) >= 3
        seen.update(cyc)
        cs.append(tuple(cyc))
    assert set().union(*(cycle_edges(c) for c in cs)) == set(es)
    return cs


def test_paley():
    for p in (5, 13, 17, 29, 37, 41):
        S, n = paley(p), 4*p
        h = len(S)
        assert p % 4 == 1 and h % 2 == 0
        mats, owners, support = {}, {}, []
        for t in S:
            mm = [k4_matching(p, t, j) for j in range(3)]
            mats[t] = mm
            for a in range(3):
                for e in mm[a]:
                    assert e not in owners
                    owners[e] = t
            for a, b in ((0, 1), (1, 2), (2, 0)):
                cs = two_factor_components(mm[a] | mm[b], range(n))
                assert len(cs) == 1 and len(cs[0]) == n
                support.extend(cs)
        es = set(owners)
        deg = degrees(n, es)
        assert set(deg) == {3*h} and all(d % 2 == 0 for d in deg)
        frac = fractional_check(n, es, [(F(1, 2), C) for C in support], F(1))
        assert all(x == 1 for x in frac.values())
        for a in S:
            for b in S:
                mixed = two_factor_components(mats[a][0] | mats[b][1], range(n))
                assert len(mixed) == 1 and len(mixed[0]) == n
        out, mixed = [], []
        for j in range(0, h, 2):
            a, b = S[j:j+2]
            out += two_factor_components(mats[a][1] | mats[a][2], range(n))
            out += two_factor_components(mats[b][0] | mats[b][2], range(n))
            z = two_factor_components(mats[a][0] | mats[b][1], range(n))[0]
            out.append(z)
            mixed.append(z)
        exact_partition(n, es, out)
        assert len(out) == 3*h//2 and all(mass(C, deg) >= 1 for C in out)
        transitions = 0
        for C in out:
            seq = [edge(C[i], C[(i+1) % n]) for i in range(n)]
            transitions += sum(owners[seq[i-1]] != owners[seq[i]] for i in range(n))
        assert transitions == n*h//2
        assert len(es) == n*3*h//2
        # One fixed support cycle per cubic block leaves one matching.
        fixed = support[::3]
        cov = fractional_check(n, es, [(1, C) for C in fixed], F(1))
        assert sum(1-x for x in cov.values()) == n*h//2
    print('PALEY', 6, 'prime lifts: exact half-cover, optimal Hamilton switch,',
          'zero residual, quadratic fixed-support deficit and mixed transitions')


def offset_matching(m, a):
    return {edge(i, m + (i + a) % m) for i in range(m)}


def make_offset_blocks(m, h, extra=()):
    n = 2*m
    mats = [[offset_matching(m, 3*i+j) for j in range(3)] for i in range(h)]
    es = set().union(*(M for mm in mats for M in mm))
    assert len(es) == 3*h*m
    for d in extra:
        M = offset_matching(m, d)
        assert M.isdisjoint(es)
        es |= M
    for mm in mats:
        for a, b in combinations(range(3), 2):
            assert len(two_factor_components(mm[a] | mm[b], range(n))) == 1
    return n, es, mats


def exchange_from_pairs(n, es, mats, pairs, choices, c, unpaired=None):
    deg = degrees(n, es)
    Delta = max(deg)
    r = n
    assert c * Delta < r
    out, dropped, T = [], set(), 0
    used = set()
    for (i, j), (a, b) in zip(pairs, choices):
        assert i not in used and j not in used
        used |= {i, j}
        ai, bj = [x for x in range(3) if x != a], [x for x in range(3) if x != b]
        ci = two_factor_components(mats[i][ai[0]] | mats[i][ai[1]], range(n))
        cj = two_factor_components(mats[j][bj[0]] | mats[j][bj[1]], range(n))
        assert len(ci) == len(cj) == 1
        out += ci + cj
        mixed = two_factor_components(mats[i][a] | mats[j][b], range(n))
        T += len(mixed) - 1
        local_loss = 0
        for C in mixed:
            if mass(C, deg) >= c:
                out.append(C)
            else:
                dropped |= cycle_edges(C)
                local_loss += len(C)
        assert local_loss <= (c*Delta)/(1-c*F(Delta, r)) * (len(mixed)-1)
    if unpaired is not None:
        assert unpaired not in used
        used.add(unpaired)
        out += two_factor_components(mats[unpaired][1] | mats[unpaired][2], range(n))
        dropped |= mats[unpaired][0]
    assert used == set(range(len(mats)))
    outside = es - set().union(*(M for mm in mats for M in mm))
    rem = dropped | outside
    exact_partition(n, es, out, rem)
    assert all(mass(C, deg) >= c for C in out)
    assert len(rem) <= len(outside) + (r//2 if unpaired is not None else 0) + (c*Delta)/(1-c*F(Delta, r))*T
    if all(d % 2 == 0 for d in deg):
        even_residual(n, rem)
    return out, rem, T, outside


def test_matching_bound():
    c, m, h = F(1, 5), 105, 34
    n, es, mats = make_offset_blocks(m, h)
    pairs = ([(i, i+7) for i in range(7)] +
             [(i, i+7) for i in range(14, 21)] +
             [(28, 29), (30, 31), (32, 33)])
    out, rem, T, outside = exchange_from_pairs(n, es, mats, pairs, [(0, 0)]*17, c)
    assert not outside and len(rem) == 14*n and T == 286
    pairs2 = [(2*i, 2*i+1) for i in range(h//2)]
    out2, rem2, T2, _ = exchange_from_pairs(n, es, mats, pairs2, [(2, 0)]*(h//2), c)
    assert not rem2 and T2 == 0 and len(out2) == 3*h//2
    # Odd number of odd-degree cubic blocks: an outside matching is needed
    # for the host to be even; neither matching in the residual is even alone.
    n, es, mats = make_offset_blocks(15, 3, extra=(9,))
    out3, rem3, T3, outside = exchange_from_pairs(n, es, mats, [(0, 1)], [(2, 0)], c, unpaired=2)
    assert len(outside) == n//2 and len(rem3) == n and T3 == 0
    assert any(d % 2 for d in degrees(n, outside))
    even_residual(n, rem3)
    print('MATCHING BOUND composite m=105: bad choices residual 2940,',
          'good choices 0; odd-block outside-matching parity checked')


def graceful(L):
    return tuple(j//2 if j % 2 == 0 else L - j//2 for j in range(L+1))


def graceful_instance(p, c):
    assert p >= 3 and all(p % j for j in range(2, int(p**0.5)+1))
    L = (c.numerator*p)//(4*c.denominator)
    assert 1 <= L < (p-1)//2 and p > 4/c
    D = 2
    while D <= 4/c:
        D += 2
    t = (D-2)//2
    k = (p-1)//2 - L
    P = graceful(L)
    assert sorted(P) == list(range(L+1))
    assert [abs(P[i+1]-P[i]) for i in range(L)] == list(range(L, 0, -1))
    delta = P[-1]
    assert gcd(delta, p) == 1
    es = {edge(u, v) for u, v in combinations(range(p), 2)}
    n = p
    short = []
    Cshort = []
    for j in range(p):
        x, y = n, n+1
        n += 2
        short.append((x, y))
        path = tuple((j+z) % p for z in P)
        C = path + (y, x)
        es |= cycle_edges(C)
        Cshort.append(C)
    extended = []
    for d in range(L+1, (p-1)//2+1):
        x1, y1, x2, y2 = n, n+1, n+2, n+3
        n += 4
        H = [(i*d) % p for i in range(p)]
        path = [0] + list(reversed(H[1:]))
        C1 = tuple(path + [y1, x1])
        C2 = (0, d, y2, x2)
        es |= cycle_edges(C1) | cycle_edges(C2)
        extended += [C1, C2]
    core_block = set(es)
    petals = []
    for xy in short:
        for v in xy:
            for _ in range(t):
                x, y = n, n+1
                n += 2
                C = (v, x, y)
                es |= cycle_edges(C)
                petals.append(C)
    assert n == (3+4*t)*p + 4*k
    assert len(es) == p*(p-1)//2 + 3*p + 6*k + 6*t*p
    dg = degrees(n, es)
    even_residual(n, es)
    bg = make_graph(n, core_block)
    assert nx.is_biconnected(bg.subgraph(set(range(p)) | {x for xy in short for x in xy} |
                                          set(v for C in extended for v in C)))
    local_deg = degrees(n, core_block)
    assert min(local_deg[v] for v in range(p)) == p+1
    assert max(local_deg[v] for v in range(p)) == 2*p-2*L
    assert all(local_deg[x] == local_deg[y] == 2 and dg[x] == dg[y] == D for x, y in short)
    assert all(mass(C, local_deg) > 1 for C in Cshort + extended)
    assert all(mass(C, dg) < c for C in Cshort)
    assert all(mass(C, dg) > 1 for C in extended + petals)
    exact_partition(n, es, Cshort + extended + petals)
    residual = set().union(*(cycle_edges(C) for C in Cshort))
    assert len(residual) == p*(L+3)
    exact_partition(n, es, extended + petals, residual)
    mu = sum((F(1, dg[v]) for v in range(p)), F(0))
    assert mu > F(1, 2) > c
    switched = [tuple((d*i) % p for i in range(p)) for d in range(1, L+1)]
    C = []
    for i in range(p):
        j = (i*delta) % p
        C += [j, short[j][0], short[j][1]]
    switched.append(tuple(C))
    assert len(switched) == L+1
    assert set().union(*(cycle_edges(C) for C in switched)) == residual
    assert sum(len(C) for C in switched) == len(residual)
    assert all(mass(C, dg) >= mu > c for C in switched)
    exact_partition(n, es, extended + petals + switched)
    if p == 23:
        local = [(core_block, [(F(1), C) for C in Cshort + extended])]
        local += [(cycle_edges(C), [(F(1), C)]) for C in petals]
        loss, baseline, _, _, _ = transfer_audit(n, es, local, c, F(1), homogeneous=False)
        assert baseline == 0 and loss == len(residual)
    # The quadratic fixed-support residual is not claimed maximal.
    assert mass(switched[0], dg) >= c
    return n, len(es), L, len(residual), len(extended)+len(petals)+len(switched)


def test_general_path_ear_exchange():
    """Test the exchange with arbitrary signed paths and composite moduli."""
    rng = Random(1843041)
    total = 0
    for m in (3, 5, 9, 15, 21, 25, 35, 49, 55, 77):
        accepted, attempts = 0, 0
        while accepted < 10:
            attempts += 1
            assert attempts <= 10000
            L = rng.randrange(1, min(6, (m-1)//2) + 1)
            P = tuple(rng.sample(range(m), L+1))
            differences = [(P[i+1]-P[i]) % m for i in range(L)]
            ds = [min(d, m-d) for d in differences]
            delta = (P[-1]-P[0]) % m
            if (len(set(ds)) != L or gcd(delta, m) != 1 or
                    any(gcd(d, m) != 1 for d in ds)):
                continue
            old = [tuple((v+j) % m for v in P) + (m+2*j+1, m+2*j)
                   for j in range(m)]
            union = set().union(*(cycle_edges(C) for C in old))
            assert len(union) == m*(L+3)
            new = [tuple((i*d) % m for i in range(m)) for d in ds]
            ear, j = [], 0
            for _ in range(m):
                ear += [(P[0]+j) % m, m+2*j, m+2*j+1]
                j = (j+delta) % m
            assert j == 0
            new.append(tuple(ear))
            n, es, petals = 3*m, set(union), []
            for v in range(m):
                for _ in range(rng.randrange(5)):
                    C = (v, n, n+1)
                    n += 2
                    es |= cycle_edges(C)
                    petals.append(C)
            exact_partition(n, union, new)
            exact_partition(n, es, old + petals)
            exact_partition(n, es, new + petals)
            even_residual(n, es)
            dg = degrees(n, es)
            mu = sum((F(1, dg[v]) for v in range(m)), F(0))
            assert all(mass(C, dg) == mu for C in new[:-1])
            assert mass(new[-1], dg) >= mu
            accepted += 1
            total += 1
    print('GENERAL PATH/EAR EXCHANGE', total,
          'arbitrary signed paths over prime and composite odd moduli')


def test_graceful_switch():
    rows = []
    for p in (23, 41, 61, 101):
        rows.append((p,) + graceful_instance(p, F(1, 5)))
    print('GRACEFUL GLOBAL SWITCH c=1/5 (prime,n,edges,L,old residual,new cycles):', rows)


def test_c1_and_linear_sharpness():
    for m in (7, 11, 23, 61):
        D, n = m+1, 3*m
        assert m % 2 and F(m, D) < 1
        es = {edge(u, v) for u, v in combinations(range(m), 2)}
        petals = []
        for v in range(m):
            C = (v, m+2*v, m+2*v+1)
            petals.append(C)
            es |= cycle_edges(C)
        dg = degrees(n, es)
        assert all(d == D for d in dg[:m])
        assert all(mass(C, dg) > 1 for C in petals)
        rem = {edge(u, v) for u, v in combinations(range(m), 2)}
        exact_partition(n, es, petals, rem)
        full = [tuple(C) for C in walecki(m)] + petals
        exact_partition(n, es, full)
        assert all(mass(C, dg) >= F(1, 5) for C in full)
    c = F(1, 5)
    for m in (7, 17, 31):
        D = 2
        while F(m, D) >= c:
            D += 2
        t = (D-m+1)//2
        assert t >= 0 and m-1+2*t == D
        n, es, petals = m, {edge(u, v) for u, v in combinations(range(m), 2)}, []
        for v in range(m):
            for _ in range(t):
                C = (v, n, n+1)
                n += 2
                es |= cycle_edges(C)
                petals.append(C)
        assert n == m*(D-m+2)
        dg = degrees(n, es)
        rem = {edge(u, v) for u, v in combinations(range(m), 2)}
        exact_partition(n, es, petals, rem)
        assert max(F(len(C), D) for C in walecki(m)) < c
        assert all(mass(C, dg) > 1 for C in petals)
    print('ENDPOINT AND SHARPNESS: c=1 quadratic forced core; c=1/5',
          'edge-transitive blocks have genuinely linear necessary deficit')


def main():
    test_even_reduction()
    test_transfer()
    test_general_transfer()
    test_overlapping_cells()
    test_edge_transitive_orbit()
    test_parity_gap()
    test_paley()
    test_matching_bound()
    test_general_path_ear_exchange()
    test_graceful_switch()
    test_c1_and_linear_sharpness()
    for a in (2, 4, 8):
        circulant_switch(a, 8*a, 32*a, F(1, 5), verify_strength=False)
    print('ALL CHECKS PASSED; finite tests are not universal proofs')


if __name__ == '__main__':
    main()
