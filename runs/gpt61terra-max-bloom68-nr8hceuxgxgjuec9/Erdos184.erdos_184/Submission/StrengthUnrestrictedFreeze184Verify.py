#!/usr/bin/env python3
"""Finite checks for the unrestricted k-exchange barrier, not an EG proof.

The infinite existence and linear unrestricted bound are proved/cited in
StrengthAugmentation184Research.md.  This file checks two small examples,
a genuine five-triangle switch, and an explicit 3-cycle partition of one.
"""
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, product
from random import Random

import igraph as ig
import networkx as nx

from StrengthAugmentation184Verify import balanced_berge_merge, cycle_edges, edge


def shortest_cycle(g):
    """Shortest simple cycle by BFS, with a vertex witness."""
    best = None
    for root in g:
        parent, dist = {root: None}, {root: 0}
        queue = deque([root])
        while queue:
            u = queue.popleft()
            for v in g[u]:
                if v not in parent:
                    parent[v], dist[v] = u, dist[u] + 1
                    queue.append(v)
                elif parent[u] != v and parent[v] != u:
                    left, x = [], u
                    while x is not None:
                        left.append(x)
                        x = parent[x]
                    right, x = [], v
                    left_set = set(left)
                    while x not in left_set:
                        right.append(x)
                        x = parent[x]
                    cyc = left[:left.index(x)+1] + list(reversed(right))
                    assert len(cyc) >= 3 and len(cyc) == len(set(cyc))
                    assert all(g.has_edge(a, b) for a, b in
                               zip(cyc, cyc[1:] + cyc[:1]))
                    if best is None or len(cyc) < len(best):
                        best = cyc
    return best


def check(name, n, triples, prescribed_partition=None):
    assert all(len(T) == 3 for T in triples)
    triangles = [cycle_edges(sorted(T)) for T in triples]
    edges = Counter(e for C in triangles for e in C)
    assert all(v == 1 for v in edges.values())
    G = nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from(edges)
    degrees = set(dict(G.degree()).values())
    assert len(degrees) == 1 and next(iter(degrees)) % 2 == 0
    D = next(iter(degrees))
    g = ig.Graph(n=n, edges=sorted(edges))
    assert g.is_connected() and g.edge_connectivity() == D
    # Therefore every original edge strength is exactly D, not only a
    # local/min-cut surrogate.

    I = nx.Graph()
    I.add_nodes_from(('v', x) for x in range(n))
    I.add_nodes_from(('t', i) for i in range(len(triples)))
    I.add_edges_from((('v', x), ('t', i))
                     for i, T in enumerate(triples) for x in T)
    witness = shortest_cycle(I)
    assert witness is not None and len(witness) == 10
    assert max(len(set(G[u]) & set(G[v])) for u, v in combinations(G, 2)) <= 1
    assert Fraction(3, D) < 1

    # Finite sanity checks: 4 selected triangle blocks have precisely those
    # triangle edge-blocks, as implied for every selection by girth 10.
    rng = Random(184)
    for _ in range(32):
        selected = rng.sample(range(len(triangles)), 4)
        Q = nx.Graph()
        Q.add_edges_from(e for j in selected for e in triangles[j])
        blocks = {frozenset(edge(u, v) for u, v in b)
                  for b in nx.biconnected_component_edges(Q)}
        assert blocks == {triangles[j] for j in selected}

    ids = [x for kind, x in witness if kind == 't']
    assert len(ids) == 5
    weights = {e: Fraction(1, D) for e in edges}
    merged = balanced_berge_merge([triangles[i] for i in ids], weights)
    assert all(Fraction(len(C) - 1, D) >= 1 for C in merged)
    switched = [C for i, C in enumerate(triangles) if i not in ids] + merged
    assert len(switched) == len(triangles) - 3
    assert Counter(e for C in switched for e in C) == edges

    if prescribed_partition is not None:
        cycles = [cycle_edges(vs) for vs in prescribed_partition]
        assert Counter(e for C in cycles for e in C) == edges
        assert len(cycles) == 3
        part_info = 'explicit 3-cycle edge partition'
    else:
        part_info = 'original triangle partition checked'
    print(f'{name}: n={n}, m={len(edges)}, strength={D}, '
          f'incidence girth={len(witness)}, triangle pieces={len(triangles)}; '
          f'5 -> 2 switch lengths {sorted(map(len, merged))}; {part_info}')


def square_partition_barrier():
    for m in (2, 3, 5, 9):
        side, n = 2*m, 4*m
        square_vertices = [[2*i, side+2*j, 2*i+1, side+2*j+1]
                           for i in range(m) for j in range(m)]
        squares = [cycle_edges(vs) for vs in square_vertices]
        assert all(len(set(A) & set(B)) in (0, 2)
                   for A, B in combinations(square_vertices, 2))
        all_edges = {edge(a, side+b) for a in range(side) for b in range(side)}
        assert Counter(e for C in squares for e in C) == Counter(all_edges)
        hamilton = []
        for j in range(m):
            path, x = [0], 0
            for step in range(side):
                path.append(side + (x+2*j) % side)
                x = (x-1) % side
                if step+1 < side:
                    path.append(x)
            assert x == 0 and len(path) == n
            hamilton.append(cycle_edges(path))
        assert Counter(e for C in hamilton for e in C) == Counter(all_edges)
        assert len(squares) == m*m and len(hamilton) == m
    print('square barrier: four complete bipartite examples checked, '
          'no clean ring but optimal Hamilton partitions')


def explicit_affine_two_trap():
    for a in (2, 3):
        points = list(product(range(3), repeat=a))
        pos = {v: i for i, v in enumerate(points)}
        n, h = len(points), (len(points)-1)//2
        zero = (0,)*a
        def add_scaled(x, y, c):
            return tuple((u+c*v) % 3 for u, v in zip(x, y))
        lines = {frozenset(pos[add_scaled(x, v, c)] for c in range(3))
                 for x in points for v in points if v != zero}
        triangles = [cycle_edges(sorted(T)) for T in lines]
        assert len(triangles) == n*(n-1)//6
        old_loads = Counter(e for C in triangles for e in C)
        complete = set(combinations(range(n), 2))
        assert set(old_loads) == complete and all(x == 1 for x in old_loads.values())
        assert all(len(A & B) <= 1 for A, B in combinations(lines, 2))

        # Walecki's h Hamilton cycles, on finite vertices 0..2h-1 and infinity.
        hamilton = []
        for j in range(h):
            vertices = [2*h, j]
            for s in range(1, h):
                vertices.extend(((j-s) % (2*h), (j+s) % (2*h)))
            vertices.append((j-h) % (2*h))
            assert len(vertices) == n
            hamilton.append(cycle_edges(vertices))
        assert Counter(e for C in hamilton for e in C) == old_loads
        assert len(hamilton) == (n-1)//2

        # A noncollinear plane triangle gives an actual 3-to-2 merge.
        A = zero
        B = (1, 0) + (0,)*(a-2)
        C = (1, 1) + (0,)*(a-2)
        def line_through(x, y):
            direction = tuple((v-u) % 3 for u, v in zip(x, y))
            return cycle_edges([pos[add_scaled(x, direction, c)] for c in range(3)])
        ring = [line_through(A, B), line_through(B, C), line_through(C, A)]
        weights = {e: Fraction(1, n-1) for e in complete}
        merged = balanced_berge_merge(ring, weights)
        assert sum(map(len, merged)) == 9
        print(f'affine triple system: n={n}, quadratic input={len(triangles)}, '
              f'optimal global cycles={len(hamilton)}, '
              f'3 -> 2 switch lengths {sorted(map(len, merged))}')


def petersen_line_graph():
    P = nx.petersen_graph()
    old_edges = sorted(edge(u, v) for u, v in P.edges())
    pos = {e: i for i, e in enumerate(old_edges)}
    triples = [frozenset(pos[edge(v, u)] for u in P[v]) for v in sorted(P)]
    partition = [
        [0, 1, 7, 9, 13, 12, 8, 11, 2, 10, 14, 6, 5, 3, 4],
        [12, 4, 13, 14, 9, 1, 2, 0, 3, 6, 10, 11],
        [8, 5, 7],
    ]
    check('Petersen line graph', len(old_edges), triples, partition)


def girth_ten_incidence():
    # An explicit 126-vertex cubic bipartite graph of girth 10, independently
    # checked by BFS; no assumption about the name of this LCF graph is used.
    B = nx.LCF_graph(126, [17, -9, 37, -37, 9, -17], 21)
    assert set(dict(B.degree()).values()) == {3}
    assert nx.is_connected(B) and nx.is_bipartite(B)
    assert len(shortest_cycle(B)) == 10
    points, blocks = nx.bipartite.sets(B)
    points, blocks = sorted(points), sorted(blocks)
    pos = {v: i for i, v in enumerate(points)}
    triples = [frozenset(pos[v] for v in B[u]) for u in blocks]
    check('126-vertex incidence example', len(points), triples)


if __name__ == '__main__':
    square_partition_barrier()
    explicit_affine_two_trap()
    petersen_line_graph()
    girth_ten_incidence()
    print('all exact strength, girth, local-rigidity, switch and partition checks passed')
