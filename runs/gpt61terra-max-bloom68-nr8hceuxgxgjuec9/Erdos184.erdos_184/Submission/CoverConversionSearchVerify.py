#!/usr/bin/env python3
"""Finite checks for the cycle-cover versus edge-decomposition constructions.

This is not a proof of the general Erdős--Gallai conjecture.  The uniform
families are proved separately in DecompositionLiteratureSearch.md.
"""

from collections import Counter
from functools import lru_cache
from fractions import Fraction
from itertools import product


def edge(a, b):
    assert a != b
    return tuple(sorted((a, b)))


def cycle_edges(vertices):
    assert len(vertices) >= 3 and len(set(vertices)) == len(vertices)
    return frozenset(edge(vertices[i], vertices[(i + 1) % len(vertices)])
                     for i in range(len(vertices)))


def is_cycle(edges):
    if not edges:
        return False
    adj = {}
    for u, v in edges:
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
    if len(adj) < 3 or any(len(ns) != 2 for ns in adj.values()):
        return False
    visited, todo = set(), [next(iter(adj))]
    while todo:
        u = todo.pop()
        if u not in visited:
            visited.add(u)
            todo.extend(adj[u] - visited)
    return len(visited) == len(adj)


def component_count(vertices, edges):
    adj = {v: set() for v in vertices}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    seen, count = set(), 0
    for start in vertices:
        if start not in seen:
            count += 1
            todo = [start]
            while todo:
                u = todo.pop()
                if u not in seen:
                    seen.add(u)
                    todo.extend(adj[u] - seen)
    return count


def fractional_saturation(vertices, edges, select_cover):
    """Check the exact-rational Pyber-to-fractional saturation algorithm.

    select_cover(H) supplies a cycle/edge cover of the positive-capacity H.
    A production general-graph cover oracle is not implemented here.
    """
    vertices, edges = set(vertices), set(edges)
    k = len(vertices) - component_count(vertices, edges)
    remaining = {e: Fraction(1) for e in edges}
    weights = Counter()
    rounds = []
    while remaining:
        cover = [frozenset(p) for p in select_cover(set(remaining))]
        assert len(cover) <= k
        assert all(len(piece) == 1 or is_cycle(piece) for piece in cover)
        assert all(set(piece) <= set(remaining) for piece in cover)
        multiplicity = Counter(e for piece in cover for e in piece)
        assert set(multiplicity) == set(remaining)
        delta = min(remaining[e] / multiplicity[e] for e in remaining)
        assert delta > 0
        rounds.append(delta)
        for piece in cover:
            weights[piece] += delta
        new_remaining = {e: capacity - delta*multiplicity[e]
                         for e, capacity in remaining.items()}
        assert all(x >= 0 for x in new_remaining.values())
        assert any(x == 0 for x in new_remaining.values())
        remaining = {e: x for e, x in new_remaining.items() if x > 0}
    assert sum(rounds) <= 1
    assert all(sum(weight for p, weight in weights.items() if e in p) == 1
               for e in edges)
    cost = sum(weights.values())
    assert cost <= k
    return cost, rounds


def check_k39():
    # Three K_3,3 blocks.  In each, M0+M1 and M1+M2 are two
    # Hamilton cycles covering all 9 edges; M1 occurs in both.
    cover, partition, residual_cover = [], [], []
    full = set()
    for j in range(3):
        m = [frozenset(edge(i, 3 + 3*j + (i+s) % 3) for i in range(3))
             for s in range(3)]
        for x in (m[0] | m[1], m[1] | m[2]):
            assert is_cycle(x)
            cover.append(x)
        partition.append(m[1] | m[2])
        residual_cover.append(m[0] | m[2])
        partition.extend(frozenset([e]) for e in m[0])
        full.update(m[0] | m[1] | m[2])
    assert len(full) == 27 and len(cover) == 6 and len(partition) == 12
    assert set.union(*(set(c) for c in cover)) == full
    assert set.union(*(set(c) for c in partition)) == full
    assert sum(map(len, partition)) == len(full)
    # The nine right-side vertices have degree 3; singleton edges meet at most
    # one of them; bipartite simple cycles use at most 2*3=6 edges.
    # Thus if s>=9 and c cycles are used, 6c+s>=27 and s+c>=12.
    for s in range(9, 28):
        assert s + max(0, (27-s+5)//6) >= 12
    def select(h):
        if h == full:
            return cover
        assert h == set.union(*(set(c) for c in residual_cover))
        return residual_cover
    cost, rounds = fractional_saturation(range(12), full, select)
    assert cost == Fraction(27, 6) == Fraction(9, 2)
    assert rounds == [Fraction(1, 2), Fraction(1, 2)]
    print('K_{3,9}: 6-cycle cover; certified partition=12; fractional optimum=9/2; 2 saturation rounds')


def prime(p):
    return p >= 2 and all(p % d for d in range(2, int(p**0.5)+1))


def block(p, r):
    assert prime(p) and p >= 5 and 0 < r < p
    k = (p-1)//2
    ports = [(2*i*r) % p for i in range(k+1)]
    middles = [((2*i+1)*r) % p for i in range(k)]
    long = cycle_edges([(j*r) % p for j in range(p)])
    short = cycle_edges(ports)
    shortcut = edge(ports[-1], ports[0])
    assert long & short == {shortcut}
    triangles = [cycle_edges([ports[i], middles[i], ports[i+1]])
                 for i in range(k)]
    target = set(long | short)
    assert set.union(*(set(c) for c in triangles), {shortcut}) == target
    assert sum(map(len, triangles)) + 1 == len(target) == 3*k+1
    return k, ports, middles, long, short, shortcut, triangles


def all_cycles(edges):
    adj = {}
    for u, v in edges:
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
    result = set()
    for start in sorted(adj):
        def visit(u, path, seen):
            for v in adj[u]:
                if v == start and len(path) >= 3:
                    result.add(cycle_edges(path))
                elif v > start and v not in seen:
                    visit(v, path+[v], seen | {v})
        visit(start, [start], {start})
    return result


def exact_tau(edges):
    edges = sorted(edges)
    pos = {e: i for i, e in enumerate(edges)}
    cycles = all_cycles(edges)
    pieces = [sum(1 << pos[e] for e in c) for c in cycles]
    pieces += [1 << i for i in range(len(edges))]
    by_edge = [[piece for piece in pieces if piece & (1 << i)]
               for i in range(len(edges))]

    @lru_cache(None)
    def opt(mask):
        if not mask:
            return 0
        i = (mask & -mask).bit_length()-1
        return 1 + min(opt(mask ^ piece) for piece in by_edge[i]
                       if piece & mask == piece)
    return opt((1 << len(edges))-1), cycles, opt.cache_info().currsize


@lru_cache(None)
def minimum_cover(graph):
    """Exhaustive small-graph cycle/edge cover oracle, allowing overlap."""
    edges = sorted(graph)
    positions = {e: i for i, e in enumerate(edges)}
    pieces = sorted(all_cycles(edges), key=lambda p: (-len(p), sorted(p)))
    pieces += [frozenset([e]) for e in edges]
    masks = [sum(1 << positions[e] for e in piece) for piece in pieces]
    by_edge = [[j for j, mask in enumerate(masks) if mask & (1 << i)]
               for i in range(len(edges))]

    @lru_cache(None)
    def opt(uncovered):
        if not uncovered:
            return ()
        i = (uncovered & -uncovered).bit_length() - 1
        return min(((j,) + opt(uncovered & ~masks[j]) for j in by_edge[i]),
                   key=len)

    return tuple(pieces[j] for j in opt((1 << len(edges)) - 1))


def check_all_small_graphs():
    """Exercise saturation with exact covers on every labelled graph n<=5."""
    total = multi_round = 0
    max_rounds = 0
    for n in range(6):
        vertices = set(range(n))
        possible_edges = [edge(i, j) for i in range(n) for j in range(i+1, n)]
        for bits in range(1 << len(possible_edges)):
            graph = {e for i, e in enumerate(possible_edges) if bits & (1 << i)}

            def select(h):
                cover = minimum_cover(frozenset(h))
                assert len(cover) <= n - component_count(vertices, h)
                return cover

            cost, rounds = fractional_saturation(vertices, graph, select)
            assert cost <= n - component_count(vertices, graph)
            total += 1
            multi_round += len(rounds) > 1
            max_rounds = max(max_rounds, len(rounds))
    print(f'all labelled graphs n<=5: {total} exact covers checked; '
          f'{multi_round} multi-round saturation runs; max rounds={max_rounds}')


def check_theta(length):
    assert length >= 2
    paths = []
    for j in range(3):
        vertices = [0] + [2 + j*(length-1) + t for t in range(length-1)] + [1]
        paths.append(frozenset(edge(vertices[i], vertices[i+1])
                               for i in range(length)))
    graph = set.union(*(set(p) for p in paths))
    cycles = [paths[0] | paths[1], paths[0] | paths[2], paths[1] | paths[2]]
    def select(h):
        assert h == graph
        return cycles
    cost, rounds = fractional_saturation(range(3*length-1), graph, select)
    exact, enumerated, _ = exact_tau(graph)
    assert enumerated == set(cycles) and exact == length+1
    assert cost == Fraction(3, 2) and rounds == [Fraction(1, 2)]
    print(f'theta length={length}: exact fractional=3/2; integral={exact}')


def check_exact(p):
    lo, hi = p//8 + 1, p//4
    for r in range(lo, hi+1):
        k, ports, mids, long, short, shortcut, triangles = block(p, r)
        graph = long | short
        expected = set(triangles)
        for choices in product((0, 1), repeat=k):
            path = [ports[0]]
            for i, use_detour in enumerate(choices):
                if use_detour:
                    path.append(mids[i])
                path.append(ports[i+1])
            expected.add(cycle_edges(path))
        value, cycles, states = exact_tau(graph)
        assert cycles == expected and value == k+1
        print(f'p={p}, r={r}: {len(cycles)} simple cycles; exact tau={value}; DP states={states}')


def check_many(p):
    assert prime(p) and p >= 5
    rs = range(p//8 + 1, p//4 + 1)
    covers, components, repetitions = [], [], []
    for r in rs:
        k, ports, mids, a, b, e, tris = block(p, r)
        h = a | b
        assert all(not (h & other) for other in components)
        components.append(h)
        covers.extend([a, b])
        repetitions.append(e)
    counts = Counter(e for c in covers for e in c)
    assert set(e for e, multiplicity in counts.items() if multiplicity == 2) == set(repetitions)
    assert all(mult in (1, 2) for mult in counts.values())
    assert len(counts) == len(components) * (3*k + 1)
    degrees = [sum(v in e for e in counts) for v in range(p)]
    t = len(components)
    assert min(degrees) >= 2*t
    if p >= 41:
        assert 5*min(degrees) >= p
    local_cost = t*(k+1)
    print(f'p={p}: {t} independent conflict pairs, {2*t} covering cycles, '
          f'{t} repeated edges, min degree={min(degrees)}, local repair={local_cost}')


if __name__ == '__main__':
    check_all_small_graphs()
    check_k39()
    for length in (2, 3, 5, 8):
        check_theta(length)
    for p in (5, 7, 11, 13):
        check_exact(p)
    for p in (17, 31, 41, 53, 79, 101):
        check_many(p)
    print('All checks passed.')
