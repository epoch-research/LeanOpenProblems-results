#!/usr/bin/env python3
"""Deterministic, non-exhaustive checks for GlobalRepacking184Research.md.

Uses NetworkX for graph construction, connectivity, and a base Euler tour.
These finite checks are not proofs of the infinite claims and do not optimize tau.
"""

from itertools import combinations
import networkx as nx


def edge(a, b):
    assert a != b
    return (a, b) if a < b else (b, a)


def path_edges(path):
    assert len(path) >= 2 and len(path) == len(set(path))
    return {edge(a, b) for a, b in zip(path, path[1:])}


def cycle_edges(cycle):
    assert len(cycle) >= 3 and len(cycle) == len(set(cycle))
    return {edge(cycle[j], cycle[(j + 1) % len(cycle)])
            for j in range(len(cycle))}


def block_paths(k, scale, modulus, a, b):
    # q=4k+3, and the old endpoints 0 and q-2 are replaced by a,b.
    raw_p = [0] + list(range(1, 4 * k + 1)) + [4 * k + 1]
    raw_q = [0]
    for j in range(k):
        raw_q.extend((4 * j + 2, 4 * j + 4, 4 * j + 1, 4 * j + 3))
    raw_q.append(4 * k + 1)

    def vertex(z):
        return a if z == 0 else b if z == 4 * k + 1 else scale * z % modulus

    return [vertex(z) for z in raw_p], [vertex(z) for z in raw_q]


def block_partition(k, scale, modulus, a, b):
    def v(z):
        return scale * z % modulus

    small = [[v(4*j+1), v(4*j+2), v(4*j+4), v(4*j+3)]
             for j in range(k)]
    outer = [a]
    for j in range(k):
        outer.extend((v(4*j+1), v(4*j+4)))
    outer.append(b)
    for j in reversed(range(k)):
        outer.extend((v(4*j+3), v(4*j+2)))
    return small + [outer]


def check_overlay(q):
    assert q % 4 == 3
    assert all(q % d for d in range(2, int(q**0.5) + 1))
    k = (q-3)//4
    indices = list(range(q//8 + 1, (q-1)//6 + 1))
    t = len(indices)
    assert t >= 2
    differences = [j*i for j in (1, 2, 3) for i in indices]
    assert len(differences) == len(set(differences))
    assert all(0 < d < q/2 for d in differences)
    all_edges, loads = set(), {v: 0 for v in range(1, q)}
    for idx, i in enumerate(indices):
        a, b = q + 2*idx, q + 2*idx + 1
        p, z = block_paths(k, i, q, a, b)
        ep, ez = path_edges(p), path_edges(z)
        assert ep.isdisjoint(ez)
        layer = ep | ez
        assert layer.isdisjoint(all_edges)
        all_edges |= layer
        for endpoint in (p[0], p[-1], z[0], z[-1]):
            loads[endpoint] = loads.get(endpoint, 0) + 1
        core = set(range(1, q)) - {(-i) % q, (-2*i) % q}
        assert set(p[1:-1]) == set(z[1:-1]) == core
        explicit = block_partition(k, i, q, a, b)
        covered = set()
        for c in explicit:
            ce = cycle_edges(c)
            assert ce.isdisjoint(covered)
            covered |= ce
        assert covered == layer and len(explicit) == k+1
        assert nx.is_biconnected(nx.Graph(list(layer)))
    n = q-1+2*t
    assert 2*t <= n/2
    assert all(loads[v] == 0 for v in range(1, q))
    assert all(loads[q+j] == 2 for j in range(2*t))
    graph = nx.Graph()
    graph.add_nodes_from(range(1, q))
    graph.add_edges_from(all_edges)
    assert graph.number_of_nodes() == n
    assert all(d % 2 == 0 for _, d in graph.degree())
    assert nx.is_biconnected(graph)
    core = graph.subgraph(range(1, q))
    min_degree = min(dict(core.degree()).values())
    assert min_degree >= 4*t-12
    if q >= 397:
        assert 8*min_degree >= q-1
    print(f"overlay q={q}: n={n}, t={t}, edges={len(all_edges)}, "
          f"independent exact cost={t*(k+1)}, core min-degree={min_degree}")


def check_deletion(k):
    # Use the same K4-block paths without modular wrap or rescaling.
    q = 4*k+3
    a, b, x, y = 0, q-2, q, q+1
    p, z = block_paths(k, 1, q, a, b)
    core_edges = path_edges(p) | path_edges(z)
    explicit = block_partition(k, 1, q, a, b)
    assert set().union(*(cycle_edges(c) for c in explicit)) == core_edges
    assert sum(len(cycle_edges(c)) for c in explicit) == len(core_edges)
    reserve = cycle_edges([a, x, b, y])
    augmented = core_edges | reserve
    pieces = [cycle_edges(p + [x]), cycle_edges(z + [y])]
    assert pieces[0].isdisjoint(pieces[1]) and pieces[0] | pieces[1] == augmented
    assert len(reserve) == 4 and core_edges.isdisjoint(reserve)
    assert all(d % 2 == 0 for _, d in nx.Graph(list(augmented)).degree())
    assert nx.is_biconnected(nx.Graph(list(core_edges)))
    assert nx.is_biconnected(nx.Graph(list(augmented)))
    # Two pieces are necessary: a has degree four in the augmented graph.
    assert nx.Graph(list(augmented)).degree[a] == 4
    print(f"deletion k={k}: two pieces before deleting x,y; "
          f"exactly {k+1} after (lower bound is the block proof)")


def walecki(n):
    assert n >= 3 and n % 2 == 1
    m = (n-1)//2
    cycles = []
    for t in range(m):
        vertices = [n-1, t]
        for j in range(1, m):
            vertices.extend(((t-j) % (2*m), (t+j) % (2*m)))
        vertices.append((t-m) % (2*m))
        assert len(vertices) == n
        cycles.append(vertices)
    return cycles


def factor(r, i):
    m = 2*r-1
    pairs = [(m, i)]
    pairs.extend((((i+j) % m), ((i-j) % m)) for j in range(1, r))
    assert len({v for p in pairs for v in p}) == 2*r
    return pairs


def check_tour(r):
    s = list(range(2*r))
    ts = list(range(2*r, 4*r-1))
    n = len(s)+len(ts)
    seen_s_edges = set()
    for i in range(len(ts)):
        for x, y in factor(r, i):
            assert edge(x, y) not in seen_s_edges
            seen_s_edges.add(edge(x, y))
    assert seen_s_edges == {edge(a, b) for a, b in combinations(s, 2)}
    base = nx.complete_graph(ts)
    walk = [ts[0]]
    starts, visited = [], set()
    for a, b in nx.eulerian_circuit(base, source=ts[0]):
        assert walk[-1] == a
        if a not in visited:
            visited.add(a)
            for x, y in factor(r, a-ts[0]):
                starts.append(len(walk)-1)
                walk.extend((x, y, a))
        walk.append(b)
    assert visited == set(ts) and walk[-1] == walk[0]
    euler_edges = [edge(a, b) for a, b in zip(walk, walk[1:])]
    L = len(euler_edges)
    assert L == n*(n-1)//2 and len(set(euler_edges)) == L
    assert set(euler_edges) == {edge(a, b) for a, b in combinations(range(n), 2)}
    assert len(starts) == r*(2*r-1) == (n*n-1)//8
    slots = set()
    for a in starts:
        assert walk[a] == walk[a+3]
        triple = {(a-1) % L, a % L, (a+1) % L}
        assert len(triple) == 3 and slots.isdisjoint(triple)
        slots |= triple
    cycles = walecki(n)
    colour = {}
    for i, c in enumerate(cycles):
        for e in cycle_edges(c):
            assert e not in colour
            colour[e] = i
    assert set(colour) == set(euler_edges)
    assert len(cycles) == (n-1)//2
    word = [colour[e] for e in euler_edges]
    broken = {j for j in range(L) if word[j] != word[(j+1) % L]}
    for a in starts:
        assert any(j in broken for j in ((a-1) % L, a % L, (a+1) % L))
    assert len(broken) >= len(starts)
    print(f"tour r={r}: n={n}, protected triangles={len(starts)}, "
          f"Walecki cycles={len(cycles)}, broken transitions={len(broken)}")


def check_detachment_example():
    # Two triangles sharing a; z is an isolate making p=n/2.
    a, b, c, x, y, z = range(6)
    paths = [[a, x, b], [b, a, c], [c, y, a]]
    originals = set().union(*(path_edges(p) for p in paths))
    assert originals == cycle_edges([a,x,b]) | cycle_edges([a,c,y])
    next_private = 6
    by_vertex = {}
    detached = []
    for p in paths:
        q = p[:]
        for idx in (0, -1):
            old = q[idx]
            q[idx] = next_private
            by_vertex.setdefault(old, []).append(next_private)
            next_private += 1
        detached.append(q)
    matching = {edge(*ends) for ends in by_vertex.values()}
    assert len(matching) == 3
    h_edges = matching | set().union(*(path_edges(p) for p in detached))
    h = nx.Graph(list(h_edges))
    assert h.number_of_nodes() == 9 and h.number_of_edges() == 9
    assert nx.is_connected(h) and all(d == 2 for _, d in h.degree())
    print("detachment example: one 9-cycle projects to two core triangles")


def check_flower(core_n):
    assert core_n % 2 == 1 and core_n >= 3
    graph = nx.complete_graph(core_n)
    petals = []
    for v in range(core_n):
        a, b, c = core_n+3*v, core_n+3*v+1, core_n+3*v+2
        petals.append([v,a,b,c])
        graph.add_edges_from(cycle_edges(petals[-1]))
        # Exactly two edges leave the private triple, both incident to v.
        private = {a,b,c}
        leaving = {edge(u,w) for u in private for w in graph.neighbors(u)
                   if w not in private}
        assert leaving == {edge(v,a), edge(v,c)}
    pieces = [cycle_edges(c) for c in walecki(core_n)+petals]
    covered = set()
    for p in pieces:
        assert covered.isdisjoint(p)
        covered |= p
    assert covered == {edge(a,b) for a,b in graph.edges()}
    assert graph.number_of_nodes() == 4*core_n
    assert len(pieces) == (core_n-1)//2+core_n
    print(f"flower core={core_n}: n={4*core_n}, pieces={len(pieces)}, "
          f"every perfect matching avoids all core edges (private-triple parity)")


def check_hamilton_matching(core_n):
    # Replace the ring edges by private 4-edge paths and add an even core.
    # Odd private triples force every perfect matching to avoid core edges.
    assert core_n >= 3 and core_n % 2 == 1
    graph = nx.complete_graph(core_n)
    ring = []
    triples = []
    for v in range(core_n):
        a, b, c = core_n+3*v, core_n+3*v+1, core_n+3*v+2
        triples.append({a,b,c})
        ring.extend((v,a,b,c))
    ring_edges = cycle_edges(ring)
    graph.add_edges_from(ring_edges)
    assert len(ring) == 4*core_n and nx.is_biconnected(graph)
    assert all(d % 2 == 0 for _, d in graph.degree())
    for v, private in enumerate(triples):
        leaving = {edge(u,w) for u in private for w in graph.neighbors(u)
                   if w not in private}
        assert len(leaving) == 2
        assert leaving == {edge(v,core_n+3*v),
                           edge((v+1)%core_n,core_n+3*v+2)}
    alternates = []
    for start in (0, 1):
        matching = {edge(ring[j],ring[(j+1)%len(ring)])
                    for j in range(start, len(ring), 2)}
        assert len(matching) == len(ring)//2
        assert len({v for e in matching for v in e}) == len(ring)
        alternates.append(matching)
    assert alternates[0].isdisjoint(alternates[1])
    print(f"Hamilton ring core={core_n}: n={len(ring)}, exactly two perfect "
          f"matchings (private-triple parity), neither contains a core edge")


if __name__ == '__main__':
    for q in (59, 103, 503, 1019):
        check_overlay(q)
    for k in (1, 3, 20):
        check_deletion(k)
    for r in (2, 3, 8, 25):
        check_tour(r)
    check_detachment_example()
    check_flower(7)
    check_hamilton_matching(7)
    print('All deterministic checks passed; no exhaustive cycle search was used.')
