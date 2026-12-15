#!/usr/bin/env python3
"""Exact finite checks for the balanced-path and cone lemmas.

This is not a proof of Erdős 184. The companion paper proof uses Tutte's
perfect matching theorem. Requirements: NetworkX, python-igraph, nauty geng.
All path and cone coefficients below are verified with Fraction arithmetic.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from random import Random
import subprocess
import time

import igraph as ig
import networkx as nx
from StrengthGlobal184Verify import (check_partition, cycle_edges, edge,
                                     strength_mincuts, twin_cycle, twin_path,
                                     walecki)


def max_disjoint_pairs(edges):
    """Maximum matching of the disjointness graph, exact bitmask DP."""
    n = len(edges)
    allowed = [sum(1 << j for j, f in enumerate(edges) if not set(e) & set(f))
               for e in edges]

    @lru_cache(None)
    def solve(mask):
        if not mask:
            return 0
        first = mask & -mask
        i = first.bit_length()-1
        remaining = mask ^ first
        ans = solve(remaining)
        choices = allowed[i] & remaining
        while choices:
            bit = choices & -choices
            choices ^= bit
            ans = max(ans, 1+solve(remaining ^ bit))
        return ans

    return solve((1 << n)-1)


def pairing_formula_checks():
    """All multisets of <=8 edges on 5 vertices and <=10 on 4."""
    tested = 0
    for n, cap in ((4, 10), (5, 8)):
        base = list(combinations(range(n), 2))
        triples = list(combinations(range(n), 3))
        for m in range(cap+1):
            for ids in combinations_with_replacement(range(len(base)), m):
                edges = [base[i] for i in ids]
                degree = Counter(v for e in edges for v in e)
                multiplicity = Counter(edges)
                maximum = max([0]+list(degree.values())+
                              [sum(multiplicity[e] for e in combinations(tri, 2))
                               for tri in triples])
                actual = max_disjoint_pairs(edges)
                assert actual == min(m//2, m-maximum), (n, edges, actual, maximum)
                tested += 1
    print(f'Disjoint-edge pairing: exact maximum checked on {tested} labelled '
          'edge multisets, including parallel edges and triangle bottlenecks.')


def local_arm_checks():
    """Exhaust the 4-regular radius-two arm types, including outside identifications."""
    vertices = range(4)
    inside = list(combinations(vertices, 2))
    subsets = list(range(1, 16))

    def configurations(residual):
        def rec(i, left, chosen):
            if not any(left):
                yield tuple(chosen)
                return
            if i == len(subsets):
                return
            mask = subsets[i]
            bits = [b for b in vertices if mask >> b & 1]
            for count in range(min(left[b] for b in bits)+1):
                rest = list(left)
                for b in bits:
                    rest[b] -= count
                chosen.append((mask, count))
                yield from rec(i+1, tuple(rest), chosen)
                chosen.pop()
        yield from rec(0, tuple(residual), [])

    tested = 0
    for mask in range(1 << len(inside)):
        adj = [set() for _ in vertices]
        for i, (a, b) in enumerate(inside):
            if mask >> i & 1:
                adj[a].add(b)
                adj[b].add(a)
        residual = [3-len(adj[v]) for v in vertices]
        for config in configurations(residual):
            arms = [(b, a) for b in vertices for a in adj[b]]
            outside = 4
            for subset, count in config:
                for _ in range(count):
                    arms.extend((b, outside) for b in vertices if subset >> b & 1)
                    outside += 1
            assert len(arms) == 12
            degree = Counter(v for e in arms for v in e)
            multiplicity = Counter(edge(*e) for e in arms)
            assert max(degree.values()) <= 6 and max(multiplicity.values()) <= 2
            assert max_disjoint_pairs(arms) == 6
            tested += 1
    assert tested == 4777
    print('Four-arm pairing: all 4777 possible radius-two types for a '
          '4-regular center, including repeated outside neighbors, checked.')


def balanced_paths(g, length):
    """Construct the theorem's exact balanced path multiset for length <=4."""
    n = g.number_of_nodes()
    assert set(g) == set(range(n)) and n > 0
    degrees = set(dict(g.degree()).values())
    assert len(degrees) == 1
    r = next(iter(degrees))
    assert 1 <= length <= min(r, 4)
    paths = []
    if length == 1:
        paths.extend(((u, v), Fraction(1)) for u, v in g.edges())
    elif length == 2:
        weight = Fraction(1, 2*(r-1))
        for v in g:
            paths.extend(((a, v, b), weight)
                         for a, b in combinations(sorted(g[v]), 2))
    elif length == 3:
        weight = Fraction(1, 3*(r-1))
        for u, v in g.edges():
            left = [(0, a) for a in g[u] if a != v]
            right = [(1, b) for b in g[v] if b != u]
            d = nx.Graph()
            d.add_nodes_from(left, bipartite=0)
            d.add_nodes_from(right, bipartite=1)
            d.add_edges_from((a, b) for a in left for b in right if a[1] != b[1])
            match = nx.algorithms.bipartite.maximum_matching(d, top_nodes=left)
            assert len(match) == 2*(r-1)
            for a in left:
                paths.append(((a[1], u, v, match[a][1]), weight))
    else:
        weight = Fraction(1, 4*(r-1))
        for v in g:
            arms = [(b, a) for b in g[v] for a in g[b] if a != v]
            assert len(arms) == r*(r-1)
            degree = Counter(x for f in arms for x in f)
            multiplicity = Counter(edge(*f) for f in arms)
            assert max(degree.values()) <= len(arms)//2
            assert max(multiplicity.values()) <= 2 and len(arms)//2 >= 6
            d = nx.Graph()
            d.add_nodes_from(range(len(arms)))
            d.add_edges_from((i, j) for i, j in combinations(range(len(arms)), 2)
                             if not set(arms[i]) & set(arms[j]))
            matching = nx.max_weight_matching(d, maxcardinality=True)
            assert len(matching) == len(arms)//2
            for i, j in matching:
                b, a = arms[i]
                c, d0 = arms[j]
                paths.append(((a, b, v, c, d0), weight))
    return paths


def check_path_certificate(g, length, paths, check_cone=False):
    n = g.number_of_nodes()
    r = next(iter(dict(g.degree()).values()))
    expected = {edge(*e) for e in g.edges()}
    loads = {e: Fraction() for e in expected}
    endpoints = [Fraction() for _ in range(n)]
    total = Fraction()
    cone_load = {e: Fraction() for e in expected}
    cone_load.update({(v, n): Fraction() for v in range(n)})
    for path, weight in paths:
        assert weight > 0 and len(path) == length+1 and len(set(path)) == len(path)
        ee = [edge(a, b) for a, b in zip(path, path[1:])]
        assert set(ee) <= expected
        for e in ee:
            loads[e] += weight
            if check_cone:
                cone_load[e] += weight
        endpoints[path[0]] += weight
        endpoints[path[-1]] += weight
        if check_cone:
            assert length == r
            cone_load[edge(n, path[0])] += weight
            cone_load[edge(n, path[-1])] += weight
            assert Fraction(length+1, r+1) == 1  # delete any cone-cycle edge
        total += weight
    assert all(value == 1 for value in loads.values())
    assert endpoints == [Fraction(r, length)]*n
    assert total == Fraction(n*r, 2*length)
    if check_cone:
        cone_edges = sorted(cone_load)
        assert all(value == 1 for value in cone_load.values())
        assert strength_mincuts(n+1, cone_edges) == [r+1]*len(cone_edges)
        assert total == Fraction(n, 2)


def nonbacktracking_paths(g, length):
    n = g.number_of_nodes()
    r = next(iter(dict(g.degree()).values()))
    weight = Fraction(1, 2*length*(r-1)**(length-1))
    paths = []
    def visit(path):
        if len(path) == length+1:
            assert len(set(path)) == len(path)
            paths.append((tuple(path), weight))
            return
        for v in g[path[-1]]:
            if len(path) < 2 or v != path[-2]:
                path.append(v)
                visit(path)
                path.pop()
    for v in g:
        visit([v])
    return paths


def regular_graph_checks():
    counts = Counter()
    for r, orders in ((1, (2,)), (2, (3, 4, 5, 6, 7)),
                      (3, (4, 6, 8, 10)), (4, (5, 6, 7, 8, 9, 10)),
                      (5, (6, 8, 10)), (6, (7, 8, 9))):
        for n in orders:
            proc = subprocess.Popen(['geng', '-q', '-c', f'-d{r}', f'-D{r}', str(n)],
                                    stdout=subprocess.PIPE)
            for line in proc.stdout:
                g = nx.from_graph6_bytes(line.strip())
                for length in range(1, min(r, 4)+1):
                    paths = balanced_paths(g, length)
                    check_path_certificate(g, length, paths, check_cone=(length == r))
                counts[r] += 1
            proc.stdout.close()
            assert proc.wait() == 0
    assert counts == {1: 1, 2: 5, 3: 27, 4: 85, 5: 64, 6: 6}
    # Include disconnected regular graphs, as permitted by the theorem.
    g = nx.disjoint_union(nx.complete_graph(5), nx.complete_graph(5))
    for length in range(1, 5):
        check_path_certificate(g, length, balanced_paths(g, length),
                               check_cone=(length == 4))
    # Exercise the all-r length-4 lemma beyond degree six.
    rng = Random(184)
    for r in (7, 8, 9):
        for _ in range(3):
            g = nx.random_regular_graph(r, 2*r+2, seed=rng.randrange(10**9))
            check_path_certificate(g, 4, balanced_paths(g, 4))
    print(f'Balanced paths: exact coefficients on {sum(counts.values())} '
          f'connected regular graphs, by degree {dict(counts)}; disconnected '
          'and higher-degree examples checked.')


def projective_plane_four():
    """Incidence graph of the order-4 projective plane, over GF(4)."""
    def mul(a, b):
        z = 0
        while b:
            if b & 1:

                z ^= a
            a <<= 1
            if a & 4:
                a ^= 7  # x^2+x+1
            b >>= 1
        return z
    points = [('a', x, y) for x in range(4) for y in range(4)]
    points += [('i', m) for m in range(4)] + [('i', 'vertical')]
    index = {point: i for i, point in enumerate(points)}
    lines = []
    for m in range(4):
        for b in range(4):
            lines.append([('a', x, mul(m, x) ^ b) for x in range(4)]+[('i', m)])
    for x in range(4):
        lines.append([('a', x, y) for y in range(4)]+[('i', 'vertical')])
    lines.append([('i', m) for m in range(4)]+[('i', 'vertical')])
    g = nx.Graph()
    g.add_nodes_from(range(42))
    for i, line in enumerate(lines):
        assert len(set(line)) == 5
        g.add_edges_from((index[p], 21+i) for p in line)
    assert set(dict(g.degree()).values()) == {5}
    assert nx.is_bipartite(g)
    # No 4-cycles: any two points share at most one line.
    assert all(len(set(g[u]) & set(g[v])) <= 1 for u, v in combinations(range(21), 2))
    return g


def high_girth_checks():
    for g, length in ((nx.cycle_graph(9), 8), (nx.petersen_graph(), 4),
                      (nx.heawood_graph(), 5), (projective_plane_four(), 5)):
        paths = nonbacktracking_paths(g, length)
        r = next(iter(dict(g.degree()).values()))
        check_path_certificate(g, length, paths, check_cone=(length == r))
        print(f'Nonbacktracking certificate: {g.number_of_nodes()} vertices, '
              f'degree {r}, path length {length}, {len(paths)} oriented paths.')



def orbit_paths(igraph_graph):
    """Explicit automorphism-average certificate, allowing two vertex orbits."""
    n = igraph_graph.vcount()
    g = nx.Graph()
    g.add_nodes_from(range(n))
    g.add_edges_from(igraph_graph.get_edgelist())
    assert nx.is_connected(g)
    r = next(iter(dict(g.degree()).values()))
    assert all(d == r for _, d in g.degree())
    autos = igraph_graph.get_automorphisms_vf2()
    es = {edge(*e) for e in g.edges()}
    u, v = next(iter(es))
    assert {edge(p[u], p[v]) for p in autos} == es
    orbit = {p[u] for p in autos}

    def find_path(start):
        def visit(path):
            if len(path) == r+1:
                return tuple(path)
            for w in sorted(g[path[-1]]):
                if w not in path:
                    ans = visit(path+[w])
                    if ans is not None:
                        return ans
            return None
        ans = visit([start])
        assert ans is not None
        return ans

    if len(orbit) == n:
        seeds = [(find_path(u), Fraction(1))]
    else:
        other = set(g)-orbit
        assert len(orbit) == len(other) and all((a in orbit) != (b in orbit)
                                                 for a, b in es)
        assert {p[v] for p in autos} == other
        if r % 2:
            seeds = [(find_path(u), Fraction(1))]
        else:
            seeds = [(find_path(u), Fraction(1, 2)),
                     (find_path(next(iter(other))), Fraction(1, 2))]
    paths = []
    for path, mass in seeds:
        weight = Fraction(n, 2*len(autos))*mass
        paths.extend((tuple(p[x] for x in path), weight) for p in autos)
    return g, paths, len(autos), len(orbit)


def edge_transitive_checks():
    for label, h in [('Petersen', ig.Graph.Famous('Petersen')),
                     ('Folkman', ig.Graph.Famous('Folkman')),
                     ('complete-7', ig.Graph.Full(7)),
                     ('K5,5', ig.Graph.Full_Bipartite(5, 5))]:
        g, paths, aut_count, orbit_size = orbit_paths(h)
        r = next(iter(dict(g.degree()).values()))
        check_path_certificate(g, r, paths, check_cone=True)
        print(f'Edge-transitive orbit certificate: {label}, degree {r}, '
              f'{aut_count} automorphisms, first vertex orbit {orbit_size}.')


def bad_heavy_cone(r):
    assert r >= 3 and r % 2 == 1
    block = nx.complete_graph(r+2)
    block.remove_edges_from([(0, 1), (0, 2)]+
                            [(i, i+1) for i in range(3, r+2, 2)])
    assert block.degree(0) == r-1 and all(block.degree(v) == r
                                         for v in range(1, r+2))
    hgraph = nx.disjoint_union_all([block.copy() for _ in range(r)])
    z = hgraph.number_of_nodes()
    hgraph.add_node(z)
    hgraph.add_edges_from((z, i*(r+2)) for i in range(r))
    assert all(d == r for _, d in hgraph.degree())
    hub = hgraph.number_of_nodes()
    graph = hgraph.copy()
    graph.add_node(hub)
    graph.add_edges_from((hub, v) for v in hgraph)
    return hgraph, graph, z, hub


def explicit_clone_cycles(size):
    """Cycle partition of K_size[2K1] using Walecki's base decomposition."""
    assert size >= 3
    out = []
    if size % 2:
        for c in walecki(size):
            out.extend(twin_cycle(c))
    else:
        for c in walecki(size+1):
            assert c[0] == size
            out.extend(twin_path(c[1:]))
    assert len(out) <= size
    expected = {edge(2*a+x, 2*b+y) for a, b in combinations(range(size), 2)
                for x in (0, 1) for y in (0, 1)}
    check_partition(expected, out)
    return out


def heavy_fractional_orbit_certificate(r):
    """Check the exact compressed orbit certificate and its automorphism group.

    The stored coefficients are total masses on group-averaged path orbits.
    We verify transitivity using generators rather than enumerate the huge group.
    """
    assert r >= 5 and r % 2 == 1
    hgraph, _, z, _ = bad_heavy_cone(r)
    m, blocksize = r-1, r+2
    halves = m//2
    # Missing pairs are c_i,c_(i+halves); consecutive c's are adjacent.
    cs = [3+2*i for i in range(halves)] + [4+2*i for i in range(halves)]
    assert all(not hgraph.has_edge(cs[i], cs[i+halves]) for i in range(halves))
    assert all(hgraph.has_edge(a, b) for a, b in zip(cs, cs[1:]))
    p, a, b = 0, 1, 2
    p1 = blocksize
    if r == 5:
        c0, c1, c2, c3 = cs
        reps = [
            ([p, c0, a, b, c2, c1], Fraction(3)),
            ([a, b, c0, c1, c2, c3], Fraction(1)),
            ([a, c0, p, c2, c1, b], Fraction(3)),
            ([a, c0, c1, c2, c3, b], Fraction(1)),
            ([c0, p, c2, c1, a, c3], Fraction(4)),
            ([c0, a, c2, c1, b, c3], Fraction(3)),
            ([z, p, c0, c1, a, b], Fraction(1)),
            ([p, z, p1, blocksize+c0, blocksize+a, blocksize+c2], Fraction(2)),
        ]
    else:
        reps = [
            ([p, cs[0], a, cs[1], b]+cs[2:m-1], Fraction(r+1, 2)),
            ([a, b, cs[0], p]+cs[1:m-1], Fraction(2*r, 3)),
            ([a]+cs+[b], Fraction(2*r, 3)),
            ([cs[0], p, cs[1], a, cs[2], b]+cs[3:m-1],
             Fraction(3*r*r-10*r-3, 6)),
            ([cs[0], a, b]+cs[1:], Fraction(r, 3)),
            ([z, p]+cs, Fraction(1)),
            ([p, z, p1]+[blocksize+x for x in cs[:m-1]], Fraction(r-1, 2)),
        ]
    nodes = set(hgraph)
    edges = {edge(*e) for e in hgraph.edges()}
    def vtype(v):
        if v == z:
            return 'z'
        q = v % blocksize
        return 'p' if q == 0 else ('A' if q in (1, 2) else 'c')
    def etype(e):
        u, v = e
        types = {vtype(u), vtype(v)}
        if 'z' in types:
            assert types == {'z', 'p'}
            return 'zp'
        assert u//blocksize == v//blocksize
        if types == {'p', 'c'}:
            return 'pc'
        if types == {'A'}:
            return 'ab'
        if types == {'A', 'c'}:
            return 'Ac'
        assert types == {'c'}
        return 'cc'
    vtypes, etypes = ('z', 'p', 'A', 'c'), ('zp', 'pc', 'ab', 'Ac', 'cc')
    vsizes = [sum(vtype(v) == name for v in nodes) for name in vtypes]
    esizes = [sum(etype(e) == name for e in edges) for name in etypes]
    assert vsizes == [1, r, 2*r, r*(r-1)]
    assert esizes == [r, r*(r-1), r, 2*r*(r-1), r*(r-1)*(r-3)//2]

    # Generators: adjacent blocks, a/b, one missing-pair flip, adjacent
    # missing-pair swaps. Conjugation by block and pair swaps propagates them.
    generators = []
    for i in range(r-1):
        perm = list(range(len(nodes)))
        for j in range(blocksize):
            x, y = i*blocksize+j, (i+1)*blocksize+j
            perm[x], perm[y] = perm[y], perm[x]
        generators.append(perm)
    def local_swaps(swaps):
        perm = list(range(len(nodes)))
        for x, y in swaps:
            perm[x], perm[y] = perm[y], perm[x]
        generators.append(perm)
    local_swaps([(a, b)])
    local_swaps([(cs[0], cs[halves])])
    for i in range(halves-1):
        local_swaps([(cs[i], cs[i+1]), (cs[i+halves], cs[i+halves+1])])
    vu, eu = nx.utils.UnionFind(nodes), nx.utils.UnionFind(edges)
    for perm in generators:
        assert set(perm) == nodes and perm[z] == z
        image = {edge(perm[u], perm[v]) for u, v in edges}
        assert image == edges
        for v in nodes:
            vu.union(v, perm[v])
        for u, v in edges:
            eu.union((u, v), edge(perm[u], perm[v]))
    vertex_orbits = {frozenset(x) for x in vu.to_sets()}
    edge_orbits = {frozenset(x) for x in eu.to_sets()}
    assert vertex_orbits == {frozenset(v for v in nodes if vtype(v) == name)
                             for name in vtypes}
    assert edge_orbits == {frozenset(e for e in edges if etype(e) == name)
                           for name in etypes}

    weighted = [Fraction() for _ in range(9)]
    actual_rows = []
    for path, mass in reps:
        assert mass > 0 and len(path) == r+1 and len(set(path)) == r+1
        path_edges = [edge(u, v) for u, v in zip(path, path[1:])]
        assert set(path_edges) <= edges
        ec, vc = Counter(etype(e) for e in path_edges), Counter(vtype(v) for v in (path[0], path[-1]))
        row = [ec[t] for t in etypes] + [vc[t] for t in vtypes]
        actual_rows.append(row)
        weighted = [x+mass*y for x, y in zip(weighted, row)]
    assert weighted == esizes+vsizes
    assert sum(mass for _, mass in reps) == Fraction(len(nodes), 2)
    if r >= 7:
        expected_rows = [
            [0, 1, 0, 4, r-5, 0, 1, 0, 1],
            [0, 2, 1, 1, r-4, 0, 0, 1, 1],
            [0, 0, 0, 2, r-2, 0, 0, 2, 0],
            [0, 2, 0, 4, r-6, 0, 0, 0, 2],
            [0, 0, 1, 2, r-3, 0, 0, 0, 2],
            [1, 1, 0, 0, r-2, 1, 0, 0, 1],
            [2, 1, 0, 0, r-3, 0, 1, 0, 1],
        ]
        assert actual_rows == expected_rows
    print(f'Exact fractional orbit certificate r={r}: {len(reps)} paths, '
          f'{len(generators)} verified generators, {len(edge_orbits)} edge '
          f'and {len(vertex_orbits)} vertex orbits, total mass {sum(x for _, x in reps)}.')


def heavy_fractional_orbit_checks():
    for r in (5, 7, 9, 11, 13, 21):
        heavy_fractional_orbit_certificate(r)
    # The seven type-count identities are polynomial in r, with degree at
    # most three. Prove them symbolically, not only at the tested values.
    import sympy as sp
    r = sp.symbols('r', integer=True, positive=True)
    weights = [(r+1)/2, 2*r/3, 2*r/3, (3*r*r-10*r-3)/6, r/3, 1, (r-1)/2]
    rows = [
        [0, 1, 0, 4, r-5, 0, 1, 0, 1],
        [0, 2, 1, 1, r-4, 0, 0, 1, 1],
        [0, 0, 0, 2, r-2, 0, 0, 2, 0],
        [0, 2, 0, 4, r-6, 0, 0, 0, 2],
        [0, 0, 1, 2, r-3, 0, 0, 0, 2],
        [1, 1, 0, 0, r-2, 1, 0, 0, 1],
        [2, 1, 0, 0, r-3, 0, 1, 0, 1],
    ]
    sizes = [r, r*(r-1), r, 2*r*(r-1), r*(r-1)*(r-3)/2,
             1, r, 2*r, r*(r-1)]
    assert all(sp.expand(sum(w*row[i] for w, row in zip(weights, rows))-sizes[i]) == 0
               for i in range(9))
    assert sp.expand(sum(weights)-(r+1)**2/2) == 0
    print('All nine orbit-load identities and the total mass verified symbolically for all r.')


def heavy_integral_obstruction_checks():
    for r in (3, 5, 7, 9, 11):
        hgraph, graph, z, hub = bad_heavy_cone(r)
        N, n = hgraph.number_of_nodes(), graph.number_of_nodes()
        expected = {edge(*e) for e in graph.edges()}
        assert N == (r+1)**2 and len(expected) == N*(r+2)//2
        assert all(d % 2 == 0 for _, d in graph.degree())
        assert nx.is_biconnected(graph)
        assert {edge(z, i*(r+2)) for i in range(r)} <= {edge(*e) for e in nx.bridges(hgraph)}
        es = sorted(expected)
        assert strength_mincuts(n, es) == [r+1]*len(es)
        # Actual unrestricted partition using the clone-block construction.
        M, size = r+3, (r+3)//2
        templates = explicit_clone_cycles(size)
        cycles, singles = [], []
        for i in range(r):
            base = i*(r+2)
            p, a, b = base, base+1, base+2
            pairs = [(hub, p), (a, b)] + [(base+j, base+j+1)
                                           for j in range(3, r+2, 2)]
            assert len(pairs) == size
            desired_deletions = {edge(p, a), edge(p, b)}
            affected = 0
            for template in templates:
                c = [pairs[x//2][x % 2] for x in template]
                ee = cycle_edges(c)
                if ee & desired_deletions:
                    singles.extend(sorted(ee-desired_deletions))
                    affected += 1
                else:
                    cycles.append(c)
            assert affected <= 2
            singles.extend((edge(hub, p), edge(a, b)))
        singles.extend(edge(z, i*(r+2)) for i in range(r))
        singles.append(edge(z, hub))
        check_partition(expected, cycles, singles)
        assert len(cycles)+len(singles) <= r*(Fraction(M, 2)+2*M+2)+r+1
        assert len(cycles)+len(singles) < 4*n
        if r == 3:
            # Exact fractional sharp-heavy partition from Theorem 2A.
            check_path_certificate(hgraph, 3, balanced_paths(hgraph, 3),
                                   check_cone=True)
            assert len(nx.max_weight_matching(hgraph, maxcardinality=True)) < N//2
            # Explicit upper certificate for the exact three-singleton claim.
            hard_cycles = [[0, 3, 1, 2, 16, 4], [0, 15, 5, 9, 16],
                           [1, 4, 2, 3, 16], [5, 8, 6, 7, 16],
                           [6, 9, 7, 8, 16], [10, 14, 12, 11, 16, 15],
                           [11, 13, 12, 16, 14]]
            hard_singles = [(10, 13), (10, 16), (13, 16)]
            assert all(len(c) >= r+2 for c in hard_cycles)
            check_partition(expected, hard_cycles, hard_singles)
            # An Eulerian graph cannot have a nonempty singleton set of size 1 or 2.
            for s in (1, 2):
                assert all(any(d % 2 for d in Counter(v for e in choice for v in e).values())
                           for choice in combinations(es, s))
        print(f'Intrinsic heavy obstruction r={r}: n={n}, m={len(es)}, '
              f'strength={r+1}; unrestricted explicit partition '
              f'{len(cycles)} cycles and {len(singles)} singletons.')


def main():
    start = time.monotonic()
    pairing_formula_checks()
    local_arm_checks()
    regular_graph_checks()
    high_girth_checks()
    edge_transitive_checks()
    heavy_integral_obstruction_checks()
    heavy_fractional_orbit_checks()
    print(f'All balanced-path checks passed in {time.monotonic()-start:.1f}s.')


if __name__ == '__main__':
    main()
