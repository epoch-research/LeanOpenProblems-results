#!/usr/bin/env python3
"""Reproducible finite checks for CycleOverlapFactorResearch.md.

Uses only Python's standard library.  The general claims in the note are proved
mathematically; the Hamilton lists below are finite certificates, not evidence
for the product-of-cycles theorem in general.
"""

from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations, permutations, product
from math import factorial, log


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def is_cycle(edges):
    adj = defaultdict(list)
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    if not adj or any(len(neighbors) != 2 for neighbors in adj.values()):
        return False
    seen, todo = set(), [next(iter(adj))]
    while todo:
        u = todo.pop()
        if u not in seen:
            seen.add(u)
            todo.extend(adj[u])
    return len(seen) == len(adj)


def cycle_edges(vertices):
    assert len(vertices) >= 3 and len(set(vertices)) == len(vertices)
    result = {edge(vertices[i], vertices[(i + 1) % len(vertices)])
              for i in range(len(vertices))}
    assert len(result) == len(vertices) and is_cycle(result)
    return result


def check_partition(expected, cycles, singletons=()):
    counts = Counter()
    for c in cycles:
        assert is_cycle(c)
        counts.update(c)
    for e in singletons:
        counts[e] += 1
    assert set(counts) == expected
    assert all(count == 1 for count in counts.values())


def grid_edges(sizes):
    vertices = list(product(*(range(s) for s in sizes)))
    edges = set()
    for u in vertices:
        for i, size in enumerate(sizes):
            for x in range(size):
                if x != u[i]:
                    v = list(u)
                    v[i] = x
                    edges.add(edge(u, tuple(v)))
    return vertices, edges


def test_fiber_entropy():
    # An irregular subgraph with each individual fiber sparse, but the fiber
    # graph in a coordinate varies with the other coordinates.
    sizes = (2, 3, 2)
    vertices, all_edges = grid_edges(sizes)
    edges = set()
    for u, v in all_edges:
        i = next(j for j in range(len(sizes)) if u[j] != v[j])
        code = u[i] + 2 * v[i] + sum((j + 1) * u[j]
                                      for j in range(len(sizes)) if j != i)
        if code % 3:
            edges.add((u, v))
    assert len(edges) < len(all_edges)
    signatures = set()
    for t in (0, 1):
        sig = frozenset((u[1], v[1]) for u, v in edges
                        if u[0] == v[0] == t and u[2] == v[2] == 0
                        and u[1] != v[1])
        signatures.add(sig)
    assert len(signatures) == 2  # not a fixed Cartesian factor

    q, gamma = 0.5, 1.0
    gamma_product = gamma / (1 - 2 ** (-q))
    for mask in range(1, 1 << len(vertices)):
        U = {vertices[z] for z in range(len(vertices)) if mask & (1 << z)}
        t = len(U)
        ent_sum = 0.0
        power_sum = 0.0
        for i in range(len(sizes)):
            fibers = Counter(tuple(x[j] for j in range(len(sizes)) if j != i)
                             for x in U)
            ent_sum += sum(s * log(s) / t for s in fibers.values())
            power_sum += sum(s ** (1 + q) - s for s in fibers.values())
        assert ent_sum <= log(t) + 1e-10
        assert power_sum <= t ** (1 + q) - t + 1e-9
        induced = sum(u in U and v in U for u, v in edges)
        assert induced <= gamma_product * (t ** (1 + q) - t) + 1e-9
    print("sparse-fiber entropy: all 4095 subsets of an irregular grid checked")

    # Forest fibers tensorize to the hypercube edge-isoperimetric bound.
    cube_vertices, cube_edges = grid_edges((2, 2, 2, 2))
    for mask in range(1, 1 << len(cube_vertices)):
        U = {cube_vertices[z] for z in range(len(cube_vertices))
             if mask & (1 << z)}
        e = sum(u in U and v in U for u, v in cube_edges)
        assert e <= len(U) * log(len(U), 2) / 2 + 1e-9
    assert len(cube_edges) == len(cube_vertices) * log(len(cube_vertices), 2) / 2
    print("forest-fiber bound: all 65535 subsets of Q4 checked; equality on Q4")

    # A single C3 is (epsilon,1)-sparse for every epsilon in (0,1), but the
    # same gamma=1 does not persist unchanged under products.
    vertices, edges = grid_edges((3, 3))
    q = 0.01
    assert 3 <= 3 ** (1 + q)
    assert len(edges) == 18 > len(vertices) ** (1 + q)
    print("gamma=1 does not tensorize unchanged: C3 square C3 has 18 edges")


# Finite Hamilton decompositions of products of cycles.  Entries use the
# lexicographic index in product(range(d_1),...,range(d_s)).  They are checked
# from scratch before use and are not assumed to imply the infinite theorem.
CERTIFICATES = {
    (3, 3, 3): [
        [0, 6, 24, 25, 7, 8, 26, 20, 23, 22, 21, 3, 12, 13, 14, 17, 16,
         15, 9, 18, 19, 10, 11, 2, 5, 4, 1],
        [0, 2, 8, 5, 23, 21, 24, 26, 17, 15, 12, 14, 11, 9, 10, 16, 25,
         22, 13, 4, 3, 6, 7, 1, 19, 20, 18],
        [0, 3, 5, 14, 23, 26, 25, 19, 22, 4, 7, 16, 13, 10, 1, 2, 20,
         11, 17, 8, 6, 15, 24, 18, 21, 12, 9],
    ],
    (3, 4): [
        [0, 1, 2, 6, 7, 3, 11, 10, 9, 5, 4, 8],
        [0, 3, 2, 10, 6, 5, 1, 9, 8, 11, 7, 4],
    ],
    (4, 4): [
        [0, 1, 13, 9, 8, 4, 5, 6, 10, 11, 7, 3, 2, 14, 15, 12],
        [0, 3, 15, 11, 8, 12, 13, 14, 10, 9, 5, 1, 2, 6, 7, 4],
    ],
}


def cartesian_cycle_edges(lengths):
    vertices = list(product(*(range(s) for s in lengths)))
    all_edges = set()
    for u in vertices:
        for i, size in enumerate(lengths):
            v = list(u)
            v[i] = (v[i] + 1) % size
            all_edges.add(edge(u, tuple(v)))
    return vertices, all_edges


def certified_cycles(lengths):
    vertices, expected = cartesian_cycle_edges(lengths)
    cycles = [cycle_edges([vertices[i] for i in certificate])
              for certificate in CERTIFICATES[lengths]]
    assert len(cycles) == len(lengths)
    assert all(len(c) == len(vertices) for c in cycles)
    check_partition(expected, cycles)
    return cycles


def lift_cell(canonical_cycles, component_cycles, base, active):
    def lift(u):
        v = list(base)
        for index, coord in enumerate(active):
            v[coord] = component_cycles[index][u[index]]
        return tuple(v)
    return [{edge(lift(u), lift(v)) for u, v in c} for c in canonical_cycles]


def factor_product_edges(factors):
    """Factor = (order, list of 2-factors, optional perfect matching)."""
    orders = [n for n, _, _ in factors]
    factor_edges = []
    for n, levels, matching in factors:
        counts = Counter()
        for level in levels:
            assert set().union(*(set(c) for c in level)) == set(range(n))
            assert sum(len(c) for c in level) == n
            for c in level:
                counts.update(cycle_edges(c))
        if matching:
            assert {v for e in matching for v in e} == set(range(n))
            assert len(matching) * 2 == n
            counts.update(edge(u, v) for u, v in matching)
        assert all(count == 1 for count in counts.values())
        factor_edges.append(set(counts))
    vertices = list(product(*(range(n) for n in orders)))
    E = set()
    for u in vertices:
        for i, edges in enumerate(factor_edges):
            for x, y in edges:
                if u[i] == x or u[i] == y:
                    v = list(u)
                    v[i] = y if u[i] == x else x
                    E.add(edge(u, tuple(v)))
    return vertices, E


def test_anchor_factorization():
    # The anchor has 2-factors C3+C3 and C6.  The second factor has C3+C3;
    # the third has C3.  Thus the first level has four C3^3 cells, and the
    # second has 18 C6 cells.  The component-count formula gives 4*3+18=30.
    factors = [
        (6, [[[0, 2, 4], [1, 3, 5]], [[0, 1, 2, 3, 4, 5]]], None),
        (6, [[[0, 1, 2], [3, 4, 5]]], None),
        (3, [[[0, 1, 2]]], None),
    ]
    vertices, expected = factor_product_edges(factors)
    cycles = []
    canonical = certified_cycles((3, 3, 3))
    for components in product(factors[0][1][0], factors[1][1][0],
                              factors[2][1][0]):
        cycles.extend(lift_cell(canonical, components, [0, 0, 0], (0, 1, 2)))
    for x, y in product(range(6), range(3)):
        cycles.append(cycle_edges([(a, x, y) for a in factors[0][1][1][0]]))
    check_partition(expected, cycles)
    assert len(vertices) == 108 and len(cycles) == 30 <= (3 / 6) * len(vertices)
    print("anchor product: 108 vertices, 432 edges, 30 verified cycles")

    # K3 square K4 square K2 square K2: the K4 Hamilton cycle and K3 form
    # 4 cells C3 square C4.  Of the three matching directions, leave K4's
    # matching and combine the other two into 12 squares.
    factors = [
        (3, [[[0, 1, 2]]], None),
        (4, [[[0, 1, 2, 3]]], [(0, 2), (1, 3)]),
        (2, [], [(0, 1)]),
        (2, [], [(0, 1)]),
    ]
    vertices, expected = factor_product_edges(factors)
    cycles, singles = [], []
    canonical = certified_cycles((3, 4))
    for x, y in product(range(2), repeat=2):
        cycles.extend(lift_cell(canonical, ([0, 1, 2], [0, 1, 2, 3]),
                                [0, 0, x, y], (0, 1)))
    for a, b in product(range(3), range(4)):
        cycles.append(cycle_edges([(a, b, 0, 0), (a, b, 1, 0),
                                   (a, b, 1, 1), (a, b, 0, 1)]))
    for a, x, y in product(range(3), range(2), range(2)):
        singles.extend(edge((a, u, x, y), (a, v, x, y))
                       for u, v in factors[1][2])
    check_partition(expected, cycles, singles)
    degrees = Counter(v for e in singles for v in e)
    assert max(degrees.values()) == 1
    assert (len(vertices), len(cycles), len(singles)) == (48, 20, 24)
    print("mixed-parity Hamming: 20 cycles, 24 matching edges on 48 vertices")

    # Cost of pairing directions separately versus using all directions at
    # once, for K3^r.  The inequality at r=10 needs no enumeration of 3^10.
    for r in (2, 4, 10, 20):
        n = 3 ** r
        separate_pair_count = r * n // 9
        full_product_count = r
        assert separate_pair_count >= full_product_count
        if r >= 10:
            assert separate_pair_count > n
    print("K3^r: pairwise cell accounting is superlinear although r cycles suffice")


def test_hybrid_partition():
    # Sparse coordinate s=0,1: each s-fiber has at most one edge, but only
    # some are present.  Dense coordinates carry K3 square K4 for s=0 and
    # K3 square C4 for s=1, so the dense factors genuinely vary with s.
    common = (3, [[[0, 1, 2]]], None)
    cycle4 = (4, [[[0, 1, 2, 3]]], None)
    complete4 = (4, [[[0, 1, 2, 3]]], [(0, 2), (1, 3)])
    dense = [factor_product_edges([common, complete4])[1],
             factor_product_edges([common, cycle4])[1]]
    assert dense[0] != dense[1]
    expected = {edge((s,) + u, (s,) + v)
                for s in range(2) for u, v in dense[s]}
    sparse = {edge((0, a, b), (1, a, b))
              for a, b in product(range(3), range(4)) if (a + b) % 2 == 0}
    expected |= sparse
    cycles = []
    for s in range(2):
        cycles.extend(lift_cell(certified_cycles((3, 4)),
                                ([0, 1, 2], [0, 1, 2, 3]), [s, 0, 0], (1, 2)))
    singles = list(sparse)
    singles.extend(edge((0, a, u), (0, a, v))
                   for a in range(3) for u, v in complete4[2])
    check_partition(expected, cycles, singles)
    assert (len(expected), len(cycles), len(singles)) == (60, 4, 12)
    print("hybrid varying dense fibers: 24 vertices, 60 edges, 4 cycles and 12 singles")


def twisted_vertices(k, r):
    m = k // 2
    alphabet = list(product(range(2), range(m)))
    return list(product(alphabet, repeat=r))


def twisted_edges(k, r):
    assert k % 8 == 0 and k >= 8
    m, d = k // 2, k // 4
    vertices = twisted_vertices(k, r)
    E = set()
    for u in vertices:
        for i in range(r):
            parity = sum(u[j][0] for j in range(i + 1, r)) % 2
            a, b = u[i]
            for h in range(d):
                v = list(u)
                v[i] = (1 - a, (b + (1 - 2 * a) * (parity * d + h)) % m)
                E.add(edge(u, tuple(v)))
    return vertices, E


def coordinate_value(x, k, level):
    m = k // 2
    if x % 2 == 0:
        return (0, (x // 2) % m)
    return (1, ((x + 1) // 2 + 2 * level) % m)


def vertical_order(k, level, parity):
    m, d = k // 2, k // 4
    result = []
    for t in range(m):
        result.extend(((0, (-t) % m),
                       (1, (-t + 2 * level + parity * d) % m)))
    assert len(result) == len(set(result)) == k
    return result


def twisted_pair_cycles(k, r, i, j, base, level):
    assert i < j
    p_j = sum(base[h][0] for h in range(j + 1, r)) % 2
    c = sum(base[h][0] for h in range(i + 1, r) if h != j) % 2
    yvalues = vertical_order(k, level, p_j)

    def node(x, y):
        u = list(base)
        u[i] = coordinate_value(x, k, level)
        u[j] = yvalues[y % k]
        return tuple(u)

    horizontal, vertical = set(), set()
    for y in range(k):
        assert yvalues[y][0] == y % 2
        step = 1 + (k // 2) * (c ^ (y % 2))
        for x in range(k):
            horizontal.add(edge(node(x, y), node((x + step) % k, y)))
            vertical.add(edge(node(x, y), node(x, y + 1)))
    assert len(horizontal) == len(vertical) == k * k
    assert horizontal.isdisjoint(vertical)

    gaps, links, zvalues = set(), set(), []
    z = 0
    for y in range(k):
        step = 1 + (k // 2) * (c ^ (y % 2))
        nxt = (z + step) % k
        gaps.add(edge(node(z, y), node(nxt, y)))
        links.add(edge(node(nxt, y), node(nxt, y + 1)))
        zvalues.append(nxt)
        z = nxt
    assert z == 0 and len(set(zvalues)) == k
    first = (horizontal - gaps) | links
    second = (horizontal | vertical) - first
    assert len(first) == len(second) == k * k
    assert is_cycle(first) and is_cycle(second)
    return first, second


def test_twisted(k, r):
    vertices, E = twisted_edges(k, r)
    n, m, d, levels = k ** r, k // 2, k // 4, k // 8
    assert len(vertices) == n and len(E) == n * r * d // 2
    adj = defaultdict(set)
    for u, v in E:
        adj[u].add(v)
        adj[v].add(u)
    assert all(len(adj[u]) == r * d for u in vertices)
    seen, todo = set(), [vertices[0]]
    while todo:
        u = todo.pop()
        if u not in seen:
            seen.add(u)
            todo.extend(adj[u] - seen)
    assert len(seen) == n

    # No two distinct coordinate directions make a 4-cycle.  Every simple
    # 4-cycle in a grid is either contained in one line or of this form.
    for u in vertices:
        by_direction = defaultdict(list)
        for v in adj[u]:
            diffs = [j for j in range(r) if u[j] != v[j]]
            assert len(diffs) == 1
            by_direction[diffs[0]].append(v)
        assert all(len(by_direction[i]) == d for i in range(r))
        for i, j in combinations(range(r), 2):
            for v, w in product(by_direction[i], by_direction[j]):
                z = list(u)
                z[i], z[j] = v[i], w[j]
                z = tuple(z)
                assert z not in adj[v] or z not in adj[w]

    # Independently construct every cycle in the pairwise twisted-torus proof.
    alphabet = list(product(range(2), range(m)))
    cycles = []
    for i in range(0, r - 1, 2):
        j = i + 1
        other = [h for h in range(r) if h not in (i, j)]
        for assignment in product(alphabet, repeat=r - 2):
            base = [(0, 0)] * r
            for h, value in zip(other, assignment):
                base[h] = value
            for level in range(levels):
                cycles.extend(twisted_pair_cycles(k, r, i, j, base, level))
    if r % 2:
        i = r - 1
        for assignment in product(alphabet, repeat=r - 1):
            base = list(assignment) + [(0, 0)]
            for level in range(levels):
                order = vertical_order(k, level, 0)
                cycles.append(cycle_edges([tuple(base[:i] + [value])
                                           for value in order]))
    check_partition(E, cycles)
    predicted = (2 * levels * (r // 2) * (n // (k * k))
                 + (levels * (n // k) if r % 2 else 0))
    assert len(cycles) == predicted
    print(f"twisted k={k}, r={r}: {n} vertices, {len(E)} edges, "
          f"{len(cycles)} cycles; no mixed 4-cycles")
    return vertices, E


def components(nodes, adj):
    unused = set(nodes)
    answer = []
    while unused:
        start = next(iter(unused))
        seen, todo = set(), [start]
        while todo:
            u = todo.pop()
            if u not in seen:
                seen.add(u)
                todo.extend(adj[u] - seen)
        unused -= seen
        answer.append(seen)
    return answer


def shortest_path(adj, start, goal, banned_edge=None):
    parent, todo = {start: None}, deque([start])
    while todo:
        u = todo.popleft()
        if u == goal:
            path = []
            while u is not None:
                path.append(u)
                u = parent[u]
            return list(reversed(path))
        for v in adj[u]:
            if banned_edge is not None and frozenset((u, v)) == banned_edge:
                continue
            if v not in parent:
                parent[v] = u
                todo.append(v)
    return None


def lift_component_cycle(k, E):
    """Realize a shortest cycle of the row/column-component incidence graph."""
    row_adj, col_adj = defaultdict(set), defaultdict(set)
    for u, v in E:
        if u[1] == v[1]:
            row_adj[u].add(v)
            row_adj[v].add(u)
        else:
            assert u[0] == v[0]
            col_adj[u].add(v)
            col_adj[v].add(u)
    parts = []
    for y in range(k):
        parts.extend(components([(x, y) for x in range(k)], row_adj))
    nrows = len(parts)
    for x in range(k):
        parts.extend(components([(x, y) for y in range(k)], col_adj))
    aux = defaultdict(set)
    incidence = {}
    for a in range(nrows):
        for b in range(nrows, len(parts)):
            intersection = parts[a] & parts[b]
            assert len(intersection) <= 1
            if intersection:
                aux[a].add(b)
                aux[b].add(a)
                incidence[frozenset((a, b))] = next(iter(intersection))
    assert all(len(aux[a]) >= 2 for a in range(len(parts)))
    best = None
    for a in range(len(parts)):
        for b in aux[a]:
            path = shortest_path(aux, a, b, frozenset((a, b)))
            if path is not None and (best is None or len(path) < len(best)):
                best = path
    assert best is not None and len(best) >= 4
    walk = []
    for j, a in enumerate(best):
        before, after = best[j - 1], best[(j + 1) % len(best)]
        start = incidence[frozenset((before, a))]
        finish = incidence[frozenset((a, after))]
        path = shortest_path(row_adj if a < nrows else col_adj, start, finish)
        assert path is not None and set(path) <= parts[a]
        if not walk:
            walk.extend(path)
        else:
            assert walk[-1] == path[0]
            walk.extend(path[1:])
    assert walk[0] == walk[-1] and len(set(walk[:-1])) == len(walk) - 1
    edges = cycle_edges(walk[:-1])
    assert edges <= E
    assert any(u[0] != v[0] for u, v in edges)
    assert any(u[1] != v[1] for u, v in edges)
    return edges


def test_local_mixing():
    # All 3^8 choices of perfect matchings in the 4 horizontal and 4
    # vertical lines.  Each fiber has minimum degree 1 = k/4.  Each graph is
    # 2-regular, so its components are themselves mixed cycles.
    matchings = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
    for choice in product(range(3), repeat=8):
        E = set()
        for y in range(4):
            E.update(edge((a, y), (b, y)) for a, b in matchings[choice[y]])
        for x in range(4):
            E.update(edge((x, a), (x, b)) for a, b in matchings[choice[4 + x]])
        adj = defaultdict(set)
        for u, v in E:
            adj[u].add(v)
            adj[v].add(u)
        assert all(len(adj[(x, y)]) == 2 for x, y in product(range(4), repeat=2))
        for component in components(list(product(range(4), repeat=2)), adj):
            C = {e for e in E if e[0] in component}
            assert is_cycle(C)
            assert any(u[0] != v[0] for u, v in C)
            assert any(u[1] != v[1] for u, v in C)
    # Exercise the component-incidence proof, not just the degree-2 special
    # case, on the connected dense fibers of the k=8 twisted grid.
    V, E0 = twisted_edges(8, 2)
    relabel = {u: (2 * u[0][1] + u[0][0], 2 * u[1][1] + u[1][0]) for u in V}
    E = {edge(relabel[u], relabel[v]) for u, v in E0}
    mixed = lift_component_cycle(8, E)
    assert len(mixed) == 6  # in particular, no mixed 4-cycle is needed
    print("local mixing: all 6561 matching grids checked; incidence lift gives a mixed 6-cycle")


def compatible_switch_count(rows, cols):
    """Count transition-compatible incidence Hamilton cycles exactly."""
    k = len(rows)
    assert len(cols) == k
    assert all(set(order) == set(range(k)) for order in rows + cols)
    row_pairs = [cycle_edges(order) for order in rows]
    col_pairs = [cycle_edges(order) for order in cols]
    tested = compatible = 0
    for rest in permutations(range(1, k)):
        row_order = (0,) + rest
        for col_order in permutations(range(k)):
            if col_order[0] > col_order[-1]:  # reverse orientation
                continue
            tested += 1
            if all(edge(col_order[j - 1], col_order[j]) in row_pairs[row_order[j]]
                   for j in range(k)) and all(
                    edge(row_order[j], row_order[(j + 1) % k]) in col_pairs[col_order[j]]
                    for j in range(k)):
                compatible += 1
    assert tested == factorial(k) * factorial(k - 1) // 2
    return tested, compatible


def fiber_factor_edges(rows, cols):
    """Edges of the two prescribed Hamilton factors in each grid line."""
    k = len(rows)
    expected = set()
    for y in range(k):
        expected.update(edge(k * y + x, k * y + z)
                        for x, z in cycle_edges(rows[y]))
    for x in range(k):
        expected.update(edge(k * y + x, k * z + x)
                        for y, z in cycle_edges(cols[x]))
    assert len(expected) == 2 * k * k
    return expected


def verify_complete_fiber_extensions(orders):
    """Verify small Walecki extensions including the prescribed first cycle."""
    for order in orders:
        k = len(order)
        cycles = [cycle_edges(order)]
        matching = []
        if k == 4:
            matching = [edge(order[0], order[2]), edge(order[1], order[3])]
        elif k == 5:
            cycles.append(cycle_edges([order[i] for i in (0, 2, 4, 1, 3)]))
        elif k == 6:
            cycles.append(cycle_edges([order[i] for i in (0, 2, 4, 1, 5, 3)]))
            matching = [edge(order[1], order[3]), edge(order[2], order[5]),
                        edge(order[0], order[4])]
        else:
            raise ValueError("only small factor extensions are certified")
        assert len({v for e in matching for v in e}) == 2 * len(matching)
        check_partition({edge(u, v) for u, v in combinations(order, 2)},
                        cycles, matching)


def test_prescribed_fiber_switch_obstruction():
    # Check the deterministic proof's disjoint distance-m pair sets for
    # both parities and many sizes, then exhaust the small incidence cases.
    for k in range(4, 201):
        m = k // 2
        A = list(range(k))
        B = list(range(0, k, 2)) + list(range(1, k, 2))
        assert len(set(B)) == k
        distances = lambda C: {edge(C[i], C[(i + m) % k]) for i in range(k)}
        assert distances(A).isdisjoint(distances(B))
        if k <= 6:
            rows = [A] * k
            cols = [A] * m + [B] * (k - m)
            assert compatible_switch_count(rows, cols)[1] == 0
            verify_complete_fiber_extensions(rows + cols)

    # For deterministic k=4 and 5, independently verify that the factor
    # graph nevertheless has a two-Hamilton-cycle decomposition.
    small_certificates = {
        4: [
            [0, 1, 5, 6, 7, 11, 3, 2, 10, 9, 13, 14, 15, 12, 8, 4],
            [0, 12, 13, 1, 2, 14, 6, 10, 11, 8, 9, 5, 4, 7, 15, 3],
        ],
        5: [
            [0, 1, 2, 12, 13, 3, 4, 14, 10, 11, 6, 5, 9, 8, 7, 17, 18,
             19, 15, 16, 21, 22, 23, 24, 20],
            [0, 5, 10, 15, 20, 21, 1, 6, 7, 22, 12, 11, 16, 17, 2, 3,
             18, 8, 23, 13, 14, 24, 9, 19, 4],
        ],
    }
    for k, certificates in small_certificates.items():
        m = k // 2
        A = list(range(k))
        B = list(range(0, k, 2)) + list(range(1, k, 2))
        E = fiber_factor_edges([A] * k, [A] * m + [B] * (k - m))
        assert all(set(seq) == set(range(k * k)) and len(seq) == k * k
                   for seq in certificates)
        check_partition(E, [cycle_edges(seq) for seq in certificates])

    # Separately chosen prescribed factors in K6 fibers, not full fibers.
    k = 6
    rows = [
        [2, 1, 5, 4, 0, 3], [4, 1, 5, 0, 2, 3],
        [5, 2, 4, 1, 3, 0], [1, 3, 5, 0, 4, 2],
        [0, 2, 5, 4, 3, 1], [5, 4, 3, 2, 0, 1],
    ]
    cols = [
        [5, 2, 4, 0, 3, 1], [4, 0, 1, 2, 5, 3],
        [0, 3, 4, 2, 1, 5], [3, 2, 4, 5, 0, 1],
        [3, 1, 2, 4, 5, 0], [2, 1, 4, 3, 5, 0],
    ]
    assert compatible_switch_count(rows, cols) == (43200, 0)
    verify_complete_fiber_extensions(rows + cols)
    certificates = [
        [0, 3, 2, 20, 22, 4, 5, 1, 7, 13, 16, 10, 9, 8, 14, 17, 11, 6,
         30, 32, 33, 34, 35, 31, 19, 25, 27, 28, 29, 26, 24, 12, 15,
         21, 23, 18],
        [0, 24, 25, 1, 2, 32, 8, 6, 18, 22, 10, 7, 11, 29, 23, 35, 5,
         17, 12, 30, 31, 13, 15, 27, 33, 3, 9, 21, 19, 20, 26, 14, 16,
         28, 34, 4],
    ]
    assert all(set(seq) == set(range(k * k)) and len(seq) == k * k
               for seq in certificates)
    check_partition(fiber_factor_edges(rows, cols),
                    [cycle_edges(seq) for seq in certificates])
    first_moment = Fraction(factorial(k) * factorial(k - 1), 2) * Fraction(2, k - 1) ** (2 * k)
    assert first_moment == Fraction(7077888, 9765625) < 1
    print("fiber switches: disjoint distance sets k=4..200; a K6 instance defeats all 43200 switches")


def test_snake_fragmentation():
    # Exhaust every possible +-1/+-2 closed row walk on small odd grids.
    # Starting the walk at row zero is WLOG by translation invariance.
    for k in (7, 9, 11, 13, 15, 17):
        m = k // 2
        closed = 0
        for signs in product((-1, 1), repeat=k):
            if (sum(signs[:m]) + 2 * sum(signs[m:])) % k:
                continue
            closed += 1
            z, visited = 0, {0}
            for x, sign in enumerate(signs):
                z = (z + sign * (1 if x < m else 2)) % k
                visited.add(z)
            assert z == 0 and 8 * (k - len(visited)) >= k + 1
        assert closed > 0

    # Check the net-displacement inequality in the proof on a wider range.
    for m in range(3, 101):
        k = 2 * m + 1
        for a in range(-m, m + 1, 2):
            for b in range(-(m + 1), m + 2, 2):
                if (a + 2 * b) % k == 0:
                    assert 2 * (abs(a) + abs(b)) <= 3 * m + 1

    # Construct actual Hamilton snakes, and check that every unvisited row
    # is a separate cycle component of the actual complementary 2-factor.
    for k in (7, 9, 11, 15, 21):
        m = k // 2
        A = list(range(k))
        B = list(range(0, k, 2)) + list(range(1, k, 2))
        rows = [A] * k
        cols = [A] * m + [B] * (m + 1)
        horizontal = set()
        vertical = set()
        for y in range(k):
            horizontal.update(edge(k * y + x, k * y + z)
                              for x, z in cycle_edges(A))
        for x in range(k):
            vertical.update(edge(k * y + x, k * z + x)
                            for y, z in cycle_edges(cols[x]))
        assert horizontal.isdisjoint(vertical)
        E = fiber_factor_edges(rows, cols)
        assert E == horizontal | vertical
        if m % 2 == 0:
            a_signs = [1] * ((m + 2) // 2) + [-1] * ((m - 2) // 2)
            b_signs = [1] * (m // 2) + [-1] * ((m + 2) // 2)
        else:
            a_signs = [1] * ((m + 3) // 2) + [-1] * ((m - 3) // 2)
            b_signs = [1] * m + [-1]
        signs = a_signs + b_signs
        assert len(signs) == k
        z, gaps, links, visited = 0, set(), set(), set()
        for x, sign in enumerate(signs):
            prev = z
            z = (z + sign * (1 if x < m else 2)) % k
            gaps.add(edge(k * prev + x, k * z + x))
            links.add(edge(k * z + x, k * z + (x + 1) % k))
            visited.add(z)
        assert z == 0 and len(gaps) == len(links) == k
        assert gaps <= vertical and links <= horizontal
        snake = (vertical - gaps) | links
        assert len(snake) == k * k and is_cycle(snake)
        remainder = E - snake
        adj = defaultdict(set)
        for u, v in remainder:
            adj[u].add(v)
            adj[v].add(u)
        assert all(len(adj[v]) == 2 for v in range(k * k))
        parts = components(range(k * k), adj)
        for y in set(range(k)) - visited:
            assert {k * y + x for x in range(k)} in parts
        assert 8 * (k - len(visited)) >= k + 1
    print("snake obstruction: all closed walks through k=17; complement components checked through k=21")


def test_dense_fiber_cuts():
    # A full k-by-k grid with dense row and column fibers need not have a
    # high-capacity balanced cut, even when every fiber is connected and the
    # whole graph has bounded diameter.
    for k in (4, 6, 8, 12):
        half = k // 2
        vertices = list(product(range(k), repeat=2))
        left = {(x, y) for x, y in vertices if x < half}
        right = set(vertices) - left
        assert len(left) == len(right) == k * k // 2
        for cross_every_row in (True, False):
            E = set()
            for x in range(k):  # each column is a complete graph
                E.update(edge((x, y), (x, z))
                         for y, z in combinations(range(k), 2))
            for y in range(k):  # two cliques in each row
                for group in (range(half), range(half, k)):
                    E.update(edge((x, y), (z, y))
                             for x, z in combinations(group, 2))
                if cross_every_row or y == 0:
                    E.add(edge((0, y), (half, y)))
            adj, row_adj, col_adj = defaultdict(set), defaultdict(set), defaultdict(set)
            for u, v in E:
                adj[u].add(v)
                adj[v].add(u)
                fiber_adj = row_adj if u[1] == v[1] else col_adj
                assert u[1] == v[1] or u[0] == v[0]
                fiber_adj[u].add(v)
                fiber_adj[v].add(u)
            assert all(len(row_adj[v]) >= half - 1 for v in vertices)
            assert all(len(col_adj[v]) == k - 1 for v in vertices)
            assert len(components(vertices, adj)) == 1
            assert all(len(components([(x, y) for y in range(k)], col_adj)) == 1
                       for x in range(k))
            cut = {e for e in E if (e[0] in left) != (e[1] in left)}
            assert len(cut) == (k if cross_every_row else 1)
            if cross_every_row:
                assert all(len(components([(x, y) for x in range(k)], row_adj)) == 1
                           for y in range(k))
                diameter = 0
                for start in vertices:
                    distances, todo = {start: 0}, deque([start])
                    while todo:
                        u = todo.popleft()
                        for v in adj[u]:
                            if v not in distances:
                                distances[v] = distances[u] + 1
                                todo.append(v)
                    assert len(distances) == k * k
                    diameter = max(diameter, max(distances.values()))
                assert diameter <= 4
            else:
                # The unique balanced-cut edge is a bridge, and its deletion
                # leaves exactly the two equally sized Hamming products.
                only = next(iter(cut))
                u, v = only
                adj[u].remove(v)
                adj[v].remove(u)
                parts = components(vertices, adj)
                assert len(parts) == 2 and {frozenset(P) for P in parts} == {
                    frozenset(left), frozenset(right)}
    print("dense-fiber cuts: connected fibers have cut k; one-row variant has a bridge")


def test_deletion_barrier():
    for length in (7, 17, 41):
        C = cycle_edges(list(range(length)))
        removed = edge(0, length - 1)
        path = C - {removed}
        assert len(path) == length - 1 and not is_cycle(path)
        # It is the path 0--1--...--(length-1), and hence acyclic.  Each
        # of its edges must be a singleton in any cycle-and-edge partition.
        assert path == {edge(i, i + 1) for i in range(length - 1)}
    print("deletion barrier: one removed edge can turn one cycle into L-1 singletons")


def test_edge_count_and_forest_obstructions():
    for p in (11, 31, 101):
        assert all(p % j for j in range(2, int(p ** 0.5) + 1))
        cycles = [cycle_edges([(i * step) % p for i in range(p)])
                  for step in range(1, (p - 1) // 2 + 1)]
        complete = {edge(u, v) for u, v in combinations(range(p), 2)}
        check_partition(complete, cycles)
        q = int((p ** 0.9) / 2)
        remaining = set().union(*cycles[:q])
        degrees = Counter(v for e in remaining for v in e)
        assert set(degrees.values()) == {2 * q}
        assert len(remaining) == p * q <= (p ** 1.9) / 2 + 1e-9
        assert len(cycles[q:]) < p / 2
    # Every edge of a star is a bridge, so no cycle removal can reduce the
    # hub's degree, even though almost all vertices are degree-one leaves.
    for m in (5, 25, 125):
        star = {edge(0, j) for j in range(1, m + 1)}
        assert len(star) == m and not is_cycle(star)
        assert all(0 in e for e in star)
    print("edge-count gap and forest obstruction: primes 11,31,101 and stars verified")


def main():
    test_fiber_entropy()
    for lengths in CERTIFICATES:
        certified_cycles(lengths)
    test_anchor_factorization()
    test_hybrid_partition()
    for k, r in ((8, 2), (8, 3), (8, 4), (16, 2), (16, 3), (24, 2)):
        test_twisted(k, r)
    test_local_mixing()
    test_prescribed_fiber_switch_obstruction()
    test_snake_fragmentation()
    test_dense_fiber_cuts()
    test_deletion_barrier()
    test_edge_count_and_forest_obstructions()
    print("All finite checks passed.  Infinite statements require the proofs in the note.")


if __name__ == "__main__":
    main()
