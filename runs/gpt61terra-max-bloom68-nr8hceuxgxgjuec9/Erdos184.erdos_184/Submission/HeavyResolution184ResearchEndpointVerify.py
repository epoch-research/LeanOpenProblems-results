#!/usr/bin/env python3
"""Exact certificates for the 2-connected all-supported c=1 counterexample.

No LP/MILP solver is used.  Every asserted packing cycle is materialized and
checked with original-degree Fraction weights; the signed dual is checked via
its cut/block structure.  The proof in HeavyResolution184Research.md treats
all simple cycles, not only the cycles materialized here.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations

import networkx as nx


def edge(u, v):
    return (min(u, v), max(u, v))


def cycle_edges(cycle):
    assert len(cycle) >= 3 and len(set(cycle)) == len(cycle)
    return [edge(cycle[i], cycle[(i + 1) % len(cycle)]) for i in range(len(cycle))]


def build_example(a):
    assert a >= 7 and a % 2 == 1
    r, s = 0, 1
    nside, k = a + 1, (a + 1) // 2
    sides = [list(range(a + j * nside, a + (j + 1) * nside)) for j in range(2)]
    graph = nx.complete_graph(a)
    for root, side in zip((r, s), sides):
        graph.add_edges_from((side[i], side[(i + 1) % nside]) for i in range(nside))
        graph.add_edges_from((side[i], side[k + i]) for i in range(1, k))
        graph.add_edges_from((root, v) for v in side)
    cross = {edge(sides[0][i], sides[1][i]) for i in (0, k)}
    graph.add_edges_from(cross)
    assert len(graph) == 3 * a + 2
    assert graph.degree(r) == graph.degree(s) == 2 * a
    assert all(graph.degree(v) == a - 1 for v in range(2, a))
    assert all(graph.degree(v) == 4 for side in sides for v in side)
    assert all(d % 2 == 0 for _, d in graph.degree())
    assert nx.is_biconnected(graph)
    return graph, sides, cross


def weight(graph, cycle):
    return sum((Fraction(1, graph.degree(v)) for v in cycle), Fraction())


def core_hamilton_paths(a):
    ordinary = list(range(2, a))
    m = len(ordinary)
    assert m >= 5 and m % 2 == 1
    first = [0] + ordinary + [1]
    permutation = list(range(2, m, 2)) + list(range(1, m - 3, 2)) + [m, m - 2]
    assert sorted(permutation) == list(range(1, m + 1))
    second = [0] + [ordinary[i - 1] for i in permutation] + [1]
    def path_edges(path):
        return {edge(u, v) for u, v in zip(path, path[1:])}
    assert len(first) == len(second) == a
    assert not path_edges(first) & path_edges(second)
    return first, second


def side_cycles(root, side):
    k = len(side) // 2
    top, bottom = side[:k], side[k:]
    paths = [[top[i - 1], top[i], bottom[i], bottom[i - 1]]
             for i in range(2, k)]
    paths.append([top[k - 1], bottom[0], bottom[1], top[1], top[0], bottom[k - 1]])
    assert sorted(v for path in paths for v in (path[0], path[-1])) == sorted(side[1:k] + side[k + 1:])
    return [[root] + path for path in paths]


def core_path_through(e):
    u, v = e
    if {u, v} == {0, 1}:
        return [0, 1]
    if 0 in e:
        return [0, v if u == 0 else u, 1]
    if 1 in e:
        return [0, v if u == 1 else u, 1]
    return [0, u, v, 1]


def verify(a):
    graph, sides, cross = build_example(a)
    nside, k = a + 1, (a + 1) // 2
    all_edges = {edge(u, v) for u, v in graph.edges()}
    core = set(range(a))
    core_edges = {edge(u, v) for u, v in combinations(range(a), 2)}
    assert len(all_edges) == len(core_edges) + 5 * nside

    # Dual y=1 on core edges, y=-(a-1) on the two cross edges, 0 elsewhere.
    core_mass = sum((Fraction(1, graph.degree(v)) for v in core), Fraction())
    assert core_mass == 1 - Fraction(1, a * (a - 1)) < 1
    graph_without_cross = graph.copy()
    graph_without_cross.remove_edges_from(cross)
    blocks = [set(b) for b in nx.biconnected_components(graph_without_cross)]
    assert core in blocks
    assert all(b == core for b in blocks if len(b & core) >= 2)
    # Hence any simple cycle with core edges and no negative edge lies wholly
    # in the light core.  A simple cycle with a cross edge contains an outside
    # vertex and hence at most a-1 core edges, so its signed sum is <=0.
    dual_objective = len(core_edges) - len(cross) * (a - 1)
    assert dual_objective == (a - 1) * (a - 4) // 2

    first, second = core_hamilton_paths(a)
    left, right = sides
    cycles = [first + [right[0], left[0]], second + [right[k], left[k]]]
    cycles += side_cycles(0, left) + side_cycles(1, right)
    loads = Counter()
    for cycle in cycles:
        assert weight(graph, cycle) >= 1
        for e in cycle_edges(cycle):
            assert e in all_edges
            loads[e] += 1
    assert max(loads.values()) == 1
    leftover = all_edges - set(loads)
    assert leftover <= core_edges and len(leftover) == dual_objective
    assert dual_objective == (len(graph) - 5) * (len(graph) - 14) // 18

    # Every edge is supported: all noncore edges are in the displayed packing;
    # an arbitrary core edge has a core r-s path through it and a fixed long
    # outside r-s path containing five degree-four vertices.
    supported = set(loads)
    external_return = [right[0], left[0], left[1], left[2], left[3]]
    for e in core_edges:
        cycle = core_path_through(e) + external_return
        assert e in cycle_edges(cycle) and weight(graph, cycle) >= 1
        assert set(cycle_edges(cycle)) <= all_edges
        supported.update(cycle_edges(cycle))
    assert supported == all_edges
    print(f'2-connected all-supported c=1: a={a}, n={len(graph)}, '
          f'|E|={len(all_edges)}, exact fractional/integral deficit={dual_objective}; '
          f'{len(cycles)} explicitly checked packing cycles.')


def walecki_core_paths(a):
    """Four disjoint Hamilton paths with ends (r,u),(r,v),(s,u),(s,v)."""
    assert a >= 13 and a % 2 == 1
    h, modulus = (a - 1) // 2, a - 1
    assert h >= 6
    # Walecki labels infinity, 0, 2, 5 are sent to r=0, s=1, u=2, v=3.
    label = {0: 1, 2: 2, 5: 3}
    remaining_labels = [j for j in range(modulus) if j not in label]
    label.update(zip(remaining_labels, range(4, a)))
    assert len(label) == modulus and len(set(label.values())) == modulus
    hcycles = {}
    for j in (1, 2, 3, 5):
        finite = [j]
        for t in range(1, h):
            finite.extend(((j - t) % modulus, (j + t) % modulus))
        finite.append((j - h) % modulus)
        hcycles[j] = [0] + [label[z] for z in finite]
        assert len(hcycles[j]) == a and len(set(hcycles[j])) == a
    assert sum(len(cycle_edges(c)) for c in hcycles.values()) == len(
        set(e for c in hcycles.values() for e in cycle_edges(c)))
    paths = []
    for j, start, end in ((2, 0, 2), (5, 0, 3), (1, 1, 2), (3, 1, 3)):
        cycle = hcycles[j]
        target = edge(start, end)
        pos = next(i for i, e in enumerate(cycle_edges(cycle)) if e == target)
        path = cycle[pos + 1:] + cycle[:pos + 1]
        if path[0] != start:
            path.reverse()
        assert path[0] == start and path[-1] == end and len(path) == a
        paths.append(path)
    return paths


def verify_three_connected(a, threshold):
    """Check the exact c=1 and all-supported c>=1 3-connected family."""
    assert a >= 13 and a % 2 == 1
    nside, k = a + 1, (a + 1) // 2
    assert k >= 4 * threshold
    r, s, u, v = 0, 1, 2, 3
    sides = [list(range(a + j * nside, a + (j + 1) * nside)) for j in range(2)]
    graph = nx.complete_graph(a)
    gateways = set()
    for root, side in zip((r, s), sides):
        graph.add_edges_from((side[i], side[(i + 1) % nside]) for i in range(nside))
        graph.add_edges_from((side[i], side[k + i]) for i in range(1, k))
        graph.add_edges_from((root, z) for z in side)
        gateways.update({edge(u, side[0]), edge(v, side[k])})
    graph.add_edges_from(gateways)
    assert len(gateways) == 4 and len(graph) == 3 * a + 2
    assert graph.degree(r) == graph.degree(s) == 2 * a
    assert graph.degree(u) == graph.degree(v) == a + 1
    assert all(graph.degree(z) == a - 1 for z in range(4, a))
    assert all(graph.degree(z) == 4 for side in sides for z in side)
    assert all(d % 2 == 0 for _, d in graph.degree())
    all_edges = {edge(x, y) for x, y in graph.edges()}
    core_edges = {edge(x, y) for x, y in combinations(range(a), 2)}
    assert len(all_edges) == len(core_edges) + 5 * nside + 2

    # Verify 3-vertex-connectivity by every possible two-vertex deletion.
    # Since the graph is even, this also implies edge-connectivity >=4.
    adjacency = {z: tuple(graph[z]) for z in graph}
    nodes = tuple(graph)
    for x, y in combinations(nodes, 2):
        start = next(z for z in nodes if z != x and z != y)
        reached, stack = {start}, [start]
        while stack:
            current = stack.pop()
            for z in adjacency[current]:
                if z != x and z != y and z not in reached:
                    reached.add(z)
                    stack.append(z)
        assert len(reached) == len(nodes) - 2, (a, x, y)
    assert nx.is_biconnected(graph)
    assert nx.edge_connectivity(graph) == 4  # even cuts and minimum degree 4

    core_mass = sum((Fraction(1, graph.degree(z)) for z in range(a)), Fraction())
    assert core_mass == 1 - Fraction(5 * a + 1, a * (a * a - 1)) < 1 <= threshold
    graph_without_gateways = graph.copy()
    graph_without_gateways.remove_edges_from(gateways)
    blocks = [set(b) for b in nx.biconnected_components(graph_without_gateways)]
    assert set(range(a)) in blocks
    assert all(b == set(range(a)) for b in blocks if len(b & set(range(a))) >= 2)
    # No gateway: core-using cycles are light.  A cycle containing a gateway
    # has at most a-1 core edges.  Thus y=1 on core and -(a-1) on each of
    # the four gateways is feasible against every c-heavy cycle, c>=1.
    dual_objective = len(core_edges) - 4 * (a - 1)
    assert dual_objective == (a - 1) * (a - 8) // 2 > 0

    # Four disjoint core Hamilton paths close through the four gateways.
    # Side cycles then cover every other outside edge.  This attains the
    # signed-dual lower bound for c=1, integrally and fractionally.
    paths = walecki_core_paths(a)
    left, right = sides
    cycles = [paths[0] + [left[0]], paths[1] + [left[k]],
              paths[2] + [right[0]], paths[3] + [right[k]]]
    cycles += side_cycles(r, left) + side_cycles(s, right)
    loads = Counter()
    for cycle in cycles:
        assert weight(graph, cycle) >= 1
        es = cycle_edges(cycle)
        assert set(es) <= all_edges
        loads.update(es)
    assert max(loads.values()) == 1
    leftover = all_edges - set(loads)
    assert leftover <= core_edges and len(leftover) == dual_objective
    assert dual_objective == (len(graph) - 5) * (len(graph) - 26) // 18

    # Explicit supporting cycles for every edge at the specified c>=1.
    supported = set()
    def add_support(cycle):
        es = set(cycle_edges(cycle))
        assert es <= all_edges and weight(graph, cycle) >= threshold
        supported.update(es)
    for root, side in zip((r, s), sides):
        add_support(side)  # all ring edges
        for i in range(1, k):
            add_support([side[(i + j) % nside] for j in range(k + 1)])
        for i in range(nside):
            add_support([root] + side[i:] + side[:i])  # all spokes
        add_support([root] + list(reversed(side[:k])) + [u])
        add_support([root] + list(reversed(side[k:])) + [v])
    def anchored_path(e):
        x, y = e
        if {x, y} == {r, u}:
            return [r, u]
        if r in e:
            return [r, y if x == r else x, u]
        if u in e:
            return [r, y if x == u else x, u]
        return [r, x, y, u]
    for e in core_edges:
        cycle = anchored_path(e) + sides[0][:k]
        assert e in cycle_edges(cycle)
        add_support(cycle)
    assert supported == all_edges
    print(f'3-connected all-supported c={threshold}: a={a}, n={len(graph)}, '
          f'|E|={len(all_edges)}, dual lower bound={dual_objective}; '
          f'exact c=1 fractional/integral deficit={len(leftover)}.')


def main():
    for a in (7, 9, 11, 21, 51):
        verify(a)
    for a, c in ((13, 1), (17, 1), (17, 2), (31, 3), (51, 5)):
        verify_three_connected(a, c)
    print('All exact endpoint primal/dual, connectivity, and edge-support checks passed.')


if __name__ == '__main__':
    main()
