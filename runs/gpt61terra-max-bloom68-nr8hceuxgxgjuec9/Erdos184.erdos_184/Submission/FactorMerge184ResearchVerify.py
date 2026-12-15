#!/usr/bin/env python3
"""Finite checks for FactorMerge184Research.md (standard library only).

The asymptotic lower bounds are proved in the note; these checks build actual
simple graphs and edge partitions and test small instances independently.
"""

from collections import Counter, deque
from itertools import combinations
from math import gcd
import argparse
import time


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def degrees(n, edges):
    deg = [0] * n
    for u, v in edges:
        assert 0 <= u < v < n
        deg[u] += 1
        deg[v] += 1
    return deg


def adjacency(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    return adj


def components(n, edges):
    adj = adjacency(n, edges)
    unseen = set(range(n))
    out = []
    while unseen:
        root = min(unseen)
        unseen.remove(root)
        stack = [root]
        part = [root]
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if v in unseen:
                    unseen.remove(v)
                    stack.append(v)
                    part.append(v)
        out.append(part)
    return out


def lengths(n, edges):
    return sorted(map(len, components(n, edges)))


def check_factors(n, factors):
    assert len(factors) == 2
    a, b = factors
    assert isinstance(a, set) and isinstance(b, set)
    assert not (a & b)
    assert len(a) == len(b) == n
    assert degrees(n, a) == [2] * n
    assert degrees(n, b) == [2] * n
    whole = a | b
    assert len(whole) == 2 * n
    assert degrees(n, whole) == [4] * n
    return whole


def cut_edges(edges, side):
    return {e for e in edges if (e[0] in side) != (e[1] in side)}


def root_edge_connectivity(n, edges, k=4, targets=None):
    """Certify k unit edge-disjoint paths from 0 to each specified target.

    The initial residual capacity is 1 in each direction; the paired residual
    arcs implement an undirected unit-capacity edge.  All targets certify the
    global edge connectivity, not merely connectivity to a few sampled nodes.
    """
    to = []
    adj = [[] for _ in range(n)]
    for u, v in sorted(edges):
        i = len(to)
        to.extend((v, u))
        adj[u].append(i)
        adj[v].append(i + 1)
    if targets is None:
        targets = range(1, n)
    for target in targets:
        assert 0 < target < n
        cap = [1] * len(to)
        flow = 0
        for _ in range(k):
            parent = [-1] * n
            parent[0] = -2
            queue = deque([0])
            while queue and parent[target] == -1:
                u = queue.popleft()
                for a in adj[u]:
                    v = to[a]
                    if cap[a] and parent[v] == -1:
                        parent[v] = a
                        queue.append(v)
                        if v == target:
                            break
            if parent[target] == -1:
                break
            v = target
            while v != 0:
                a = parent[v]
                cap[a] -= 1
                cap[a ^ 1] += 1
                v = to[a ^ 1]
            flow += 1
        if flow < k:
            return False, target, flow
    return True, None, k


def connected_after_deleting_each_vertex(n, edges):
    adj = adjacency(n, edges)
    for deleted in range(n):
        root = 0 if deleted else 1
        seen = {deleted, root}
        stack = [root]
        while stack:
            for v in adj[stack.pop()]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        if len(seen) != n:
            return False, deleted
    return True, None


def line_bicubic(left, right, xedges):
    """Line graph, with its two natural triangle factors, of a simple X."""
    left, right = tuple(left), tuple(right)
    xedges = sorted(xedges)
    assert len(xedges) == len(set(xedges))
    all_nodes = set(left) | set(right)
    assert set(left).isdisjoint(right)
    stars = {v: [] for v in all_nodes}
    for i, (u, v) in enumerate(xedges):
        assert u in left and v in right
        stars[u].append(i)
        stars[v].append(i)
    assert all(len(stars[v]) == 3 for v in all_nodes)
    out = []
    for side in (left, right):
        f = set()
        for v in side:
            for i, j in combinations(stars[v], 2):
                assert edge(i, j) not in f
                f.add(edge(i, j))
        out.append(f)
    check_factors(len(xedges), out)
    return xedges, stars, out


def switch_triangles(xedges, stars, factors, matching, left):
    """Switch the actual line-graph edges indexed by the X-minus-M cycles."""
    n_x = len(stars)
    assert set(stars) == set(range(n_x))
    assert set(matching) <= set(xedges)
    assert degrees(n_x, matching) == [1] * n_x
    z = set(xedges) - set(matching)
    assert degrees(n_x, z) == [2] * n_x
    out = [set(factors[0]), set(factors[1])]
    changed = set()
    for node in range(n_x):
        ids = [i for i in stars[node] if xedges[i] in z]
        assert len(ids) == 2
        e = edge(*ids)
        assert e not in changed
        changed.add(e)
        old = 0 if node in left else 1
        assert e in out[old] and e not in out[1 - old]
        out[old].remove(e)
        out[1 - old].add(e)
    assert len(changed) == n_x
    check_factors(len(xedges), out)
    return tuple(out), z


def seed_Q():
    # Cubic bipartite X_*: the centers are 0 and 10.
    alpha, beta = 0, 10
    a = lambda j, t: 1 + 3 * j + t
    b = lambda j, t: 11 + 3 * j + t
    xe = set()
    for j in range(3):
        for i in range(3):
            for k in range(3):
                if (i, k) != (0, 0):
                    xe.add((a(j, i), b(j, k)))
        xe.add((alpha, b(j, 0)))
        xe.add((a(j, 0), beta))
    xe, stars, factors = line_bicubic(range(10), range(10, 20), xe)
    lookup = {e: i for i, e in enumerate(xe)}
    matching = {
        (alpha, b(0, 0)), (a(0, 0), beta),
        (a(0, 1), b(0, 1)), (a(0, 2), b(0, 2)),
    }
    for j in (1, 2):
        matching |= {(a(j, 0), b(j, 1)), (a(j, 1), b(j, 0)),
                     (a(j, 2), b(j, 2))}
    assert len(matching) == 10
    assert degrees(20, matching) == [1] * 20
    z = set(xe) - matching
    assert degrees(20, z) == [2] * 20
    assert lengths(20, z) == [6, 14]

    # Actually switch the alternating edge of every original star triangle.
    red, blue = map(set, factors)
    switched = set()
    for node in range(20):
        chosen = [i for i in stars[node] if xe[i] in z]
        assert len(chosen) == 2
        e = edge(*chosen)
        assert e not in switched
        switched.add(e)
        if node < 10:
            assert e in red and e not in blue
            red.remove(e)
            blue.add(e)
        else:
            assert e in blue and e not in red
            blue.remove(e)
            red.add(e)
    assert len(switched) == 20
    factors = (red, blue)
    whole = check_factors(30, factors)
    assert lengths(30, red) == [9, 21]
    assert lengths(30, blue) == [9, 21]
    w = lookup[(a(0, 1), b(0, 1))]
    for f in factors:
        assert next(len(c) for c in components(30, f) if w in c) == 9

    x = [lookup[(alpha, b(j, 0))] for j in range(3)]
    y = [lookup[(a(j, 0), beta)] for j in range(3)]
    lobes = [{lookup[(a(j, i), b(j, k))]
              for i in range(3) for k in range(3) if (i, k) != (0, 0)}
             for j in range(3)]
    assert w in lobes[0]
    return factors, w, whole, x, y, lobes


def seed_route_library():
    """Four-component seed factorizations for all six choices of two ports."""
    a = lambda j, t: 1 + 3 * j + t
    b = lambda j, t: 11 + 3 * j + t
    xe = {(a(j, i), b(j, k)) for j in range(3)
          for i in range(3) for k in range(3) if (i, k) != (0, 0)}
    xe |= {(0, b(j, 0)) for j in range(3)}
    xe |= {(a(j, 0), 10) for j in range(3)}
    xe, stars, original = line_bicubic(range(10), range(10, 20), xe)
    w = xe.index((a(0, 1), b(0, 1)))
    whole = original[0] | original[1]
    ports = {v if u == w else u for u, v in whole if w in (u, v)}
    assert w == 7 and ports == {4, 6, 8, 10}
    # Row i is the right mate of left vertex i, 0 <= i < 10.
    rows = [
        (14, 12, 13, 11, 10, 15, 16, 18, 17, 19),
        (11, 10, 13, 12, 15, 14, 16, 18, 17, 19),
        (11, 10, 12, 13, 15, 14, 16, 18, 17, 19),
    ]
    library = {}
    for row in rows:
        matching = {(i, row[i]) for i in range(10)}
        out, z = switch_triangles(xe, stars, original, matching, set(range(10)))
        assert lengths(20, z) == [6, 14]
        assert all(lengths(30, f) == [9, 21] for f in out)
        assert out[0] | out[1] == whole
        first = frozenset(v if u == w else u for u, v in out[0] if w in (u, v))
        second = frozenset(ports - first)
        library[first] = out
        library[second] = out[::-1]
    assert set(library) == {frozenset(p) for p in combinations(ports, 2)}
    return w, ports, library


def check_nonham_structure(whole, x, y, lobes, missing=None):
    """Check all hypotheses of the two odd-central-triangle obstruction."""
    vertices = set(range(30))
    if missing is not None:
        vertices.remove(missing)
    es = {e for e in whole if missing not in e}
    assert {edge(*p) for p in combinations(x, 2)} <= es
    assert {edge(*p) for p in combinations(y, 2)} <= es
    sides = [set(s) & vertices for s in lobes]
    assert all(sides) and len(set(x + y)) == 6
    assert all(not (s & set(x + y)) for s in sides)
    assert set(x + y) | set.union(*sides) == vertices
    for j, side in enumerate(sides):
        ce = cut_edges(es, side)
        assert len(ce) == 4
        outside = Counter(v if u in side else u for u, v in ce)
        assert outside == Counter({x[j]: 2, y[j]: 2})
        for port, other_ports in ((x[j], x), (y[j], y)):
            expected = {edge(port, z) for z in other_ports if z != port}
            assert {e for e in es if port in e and e not in ce} == expected
    # A Hamilton cycle must use one lobe edge and one center edge at each x_j.
    # There is no set of triangle edges giving degree one at all three nodes.
    triangle = list(combinations(range(3), 2))
    for mask in range(8):
        ds = [0, 0, 0]
        for i, (u, v) in enumerate(triangle):
            if mask >> i & 1:
                ds[u] += 1
                ds[v] += 1
        assert ds != [1, 1, 1]


def host_line(r):
    assert r >= 3
    xe = {(i, r + (i + d) % r) for i in range(r) for d in range(3)}
    xedges, _, factors = line_bicubic(range(r), range(r, 2 * r), xe)
    assert len(xedges) == 3 * r
    assert all(lengths(3 * r, f) == [3] * r for f in factors)
    return tuple(factors)


def host_hamilton(r):
    xe = {(i, r + (i + d) % r) for i in range(r) for d in range(3)}
    xe, stars, initial = line_bicubic(range(r), range(r, 2 * r), xe)
    matching = {(i, r + (i + 2) % r) for i in range(r)}
    out, z = switch_triangles(xe, stars, initial, matching, set(range(r)))
    assert lengths(2 * r, z) == [2 * r]
    assert all(lengths(3 * r, f) == [3 * r] for f in out)
    assert out[0] | out[1] == initial[0] | initial[1]
    return out


def bipartite_template(s):
    assert s >= 4
    red = {edge(i, s + (i + d) % s) for i in range(s) for d in (0, 1)}
    blue = {edge(i, s + (i + d) % s) for i in range(s) for d in (2, 3)}
    check_factors(2 * s, (red, blue))
    assert lengths(2 * s, red) == lengths(2 * s, blue) == [2 * s]
    hole = s
    neigh = [{v if u == hole else u for u, v in f if hole in (u, v)}
             for f in (red, blue)]
    assert neigh[0] == {0, s - 1}
    assert neigh[1] == {s - 2, s - 3}
    assert not neigh[0] & neigh[1]
    return (red, blue), hole


def check_all_template_pairings(s):
    """Independently check all six offset pairs on the fixed template graph."""
    assert gcd(s, 6) == 1
    whole = None
    for pair in combinations(range(4), 2):
        other = set(range(4)) - set(pair)
        fs = tuple({edge(i, s + (i + d) % s) for i in range(s) for d in ds}
                   for ds in (pair, other))
        current = check_factors(2 * s, fs)
        if whole is None:
            whole = current
        assert current == whole
        assert all(lengths(2 * s, f) == [2 * s] for f in fs)


def replace_vertices(host_factors, template_factors, hole, return_terminals=False):
    """Replace every host vertex by template minus hole; match colors exactly.

    This creates literal simple-graph edge sets, rather than cycle covers or
    multiedges.  A host vertex's two edges in a color use the endpoints of the
    corresponding template path in that color.
    """
    host_n = len(host_factors[0])
    templ_n = len(template_factors[0])
    check_factors(host_n, host_factors)
    check_factors(templ_n, template_factors)
    block = templ_n - 1
    new_n = host_n * block
    idx = {v: v if v < hole else v - 1 for v in range(templ_n) if v != hole}
    host_adj = [adjacency(host_n, f) for f in host_factors]
    ports = []
    insides = []
    for f in template_factors:
        ports.append(sorted(v if u == hole else u for u, v in f if hole in (u, v)))
        insides.append({e for e in f if hole not in e})
    assert all(len(p) == 2 for p in ports)
    assert not set(ports[0]) & set(ports[1])
    factors = [set(), set()]
    terminals = {}
    for v in range(host_n):
        for color in range(2):
            for u, z in insides[color]:
                e = edge(v * block + idx[u], v * block + idx[z])
                assert e not in factors[color]
                factors[color].add(e)
            assert len(host_adj[color][v]) == 2
            for neighbor, p in zip(sorted(host_adj[color][v]), ports[color]):
                terminals[(v, neighbor)] = v * block + idx[p]
    for color, f in enumerate(host_factors):
        for u, v in f:
            e = edge(terminals[(u, v)], terminals[(v, u)])
            assert e not in factors[color]
            factors[color].add(e)
    check_factors(new_n, factors)
    if return_terminals:
        return new_n, tuple(factors), terminals
    return new_n, tuple(factors)


def refactor_pocket_host(r, old_seed_graph, terminals):
    """Lift two host Hamilton cycles via the three explicit seed routings."""
    host_new = host_hamilton(r)
    w, ports, library = seed_route_library()
    host_n = 3 * r
    block = 29
    out = [set(), set()]
    host_adj = [adjacency(host_n, f) for f in host_new]
    for v in range(host_n):
        red_pair = set()
        for z in host_adj[0][v]:
            local = terminals[(v, z)] - v * block
            p = local if local < w else local + 1
            red_pair.add(p)
        assert red_pair <= ports and len(red_pair) == 2
        local_factors = library[frozenset(red_pair)]
        for color in range(2):
            for u, z in local_factors[color]:
                if w not in (u, z):
                    u = u if u < w else u - 1
                    z = z if z < w else z - 1
                    out[color].add(edge(v * block + u, v * block + z))
    for color in range(2):
        for u, v in host_new[color]:
            out[color].add(edge(terminals[(u, v)], terminals[(v, u)]))
    n = 87 * r
    whole = check_factors(n, out)
    assert whole == old_seed_graph[0] | old_seed_graph[1]
    assert all(len(components(n, f)) == 3 * r + 1 for f in out)
    assert lengths(n, out[0]) == lengths(n, out[1])
    assert min(lengths(n, out[0])) >= 9
    return tuple(out)


def recolor_inflation(base_factors, inflated_factors, s):
    """Lift an arbitrary base recoloring without changing any graph edge.

    For gcd(s,6)=1, every pair of the four offset matchings is Hamiltonian.
    """
    assert s >= 5 and gcd(s, 6) == 1
    base_n = len(base_factors[0])
    h = 2 * s - 1
    inflated_n = base_n * h
    whole = check_factors(inflated_n, inflated_factors)
    base_whole = check_factors(base_n, base_factors)
    external = {}
    for u, v in whole:
        if u // h != v // h:
            key = edge(u // h, v // h)
            assert key not in external
            external[key] = (u, v)
    assert set(external) == base_whole
    colors = [set(), set()]
    offsets = [[set(), set()] for _ in range(base_n)]
    for c, f in enumerate(base_factors):
        for a, b in f:
            e = external[(a, b)]
            colors[c].add(e)
            for g in (a, b):
                end = e[0] if e[0] // h == g else e[1]
                assert end // h == g
                local = end % h
                # The missing template vertex is V_0=s; all ports lie in U.
                assert 0 <= local < s
                d = (-local) % s
                assert d in range(4)
                offsets[g][c].add(d)
    for g in range(base_n):
        assert len(offsets[g][0]) == len(offsets[g][1]) == 2
        assert offsets[g][0] | offsets[g][1] == set(range(4))
        for c in range(2):
            for d in offsets[g][c]:
                for u in range(s):
                    v = s + (u + d) % s
                    if v == s:  # removed vertex V_0
                        continue
                    iv = v - 1
                    colors[c].add(edge(g * h + u, g * h + iv))
    assert check_factors(inflated_n, colors) == whole
    for c in range(2):
        assert lengths(inflated_n, colors[c]) == [h * k for k in lengths(base_n, base_factors[c])]
    return tuple(colors)


def project_inflation(base_n, block, factors):
    """Check projection and the exact component-count identity for a coloring."""
    n = base_n * block
    check_factors(n, factors)
    projected = [set(), set()]
    inside_cycles = []
    for color, f in enumerate(factors):
        external = []
        for u, v in f:
            if u // block != v // block:
                external.append(edge(u // block, v // block))
        assert len(external) == len(set(external))
        projected[color] = set(external)
        internal_count = sum(len({v // block for v in c}) == 1
                             for c in components(n, f))
        inside_cycles.append(internal_count)
    check_factors(base_n, projected)
    for c in range(2):
        assert len(components(n, factors[c])) == (
            len(components(base_n, projected[c])) + inside_cycles[c])
    return tuple(projected), tuple(inside_cycles)


def try_alternating_square(factors, s):
    """An actual edge swap inside the first K_4,4-minus-a-vertex gadget."""
    assert s == 4
    hole = s
    idx = lambda u: u if u < hole else u - 1
    u0, u2, v1, v3 = map(idx, (0, 2, s + 1, s + 3))
    sq = [edge(u0, v1), edge(v1, u2), edge(u2, v3), edge(v3, u0)]
    red, blue = map(set, factors)
    assert sq[0] in red and sq[2] in red
    assert sq[1] in blue and sq[3] in blue
    for i, e in enumerate(sq):
        old, new = (red, blue) if i % 2 == 0 else (blue, red)
        old.remove(e)
        assert e not in new
        new.add(e)
    return red, blue


def two_cut_chain(m, q):
    assert m >= 3 and q >= 5 and q % 2 == 1
    n = m * q
    v = lambda i, x: i * q + x % q
    red = {edge(v(i, x), v(i, x + 1)) for i in range(m) for x in range(q)}
    blue = {edge(v(i, x), v(i, x + 2)) for i in range(m) for x in range(q)}
    fs = [red, blue]
    ports = ((0, 1), (2, 4))
    for i in range(m - 1):
        c = i % 2
        u, z = ports[c]
        for j in (i, i + 1):
            fs[c].remove(edge(v(j, u), v(j, z)))
        for x in (u, z):
            e = edge(v(i, x), v(i + 1, x))
            assert e not in fs[0] and e not in fs[1]
            fs[c].add(e)
    whole = check_factors(n, fs)
    for i in range(m - 1):
        side = set(range((i + 1) * q))
        cut = cut_edges(whole, side)
        assert len(cut) == 2
        assert cut <= fs[i % 2]
    nr, nb = (len(lengths(n, f)) for f in fs)
    assert nr + nb == m + 1
    assert all(l in (q, 2 * q) for f in fs for l in lengths(n, f))
    if m % 2:
        assert nr == nb == (m + 1) // 2
    return tuple(fs)


def enumerate_two_factorizations(n, whole):
    """Exhaust degree-two assignments, fixing the first edge's color."""
    es = sorted(whole)
    inc = [[] for _ in range(n)]
    for i, (u, v) in enumerate(es):
        inc[u].append(i)
        inc[v].append(i)
    assert all(len(row) == 4 for row in inc)
    histogram = Counter()

    def dfs(state):
        while True:
            change = False
            for row in inc:
                c0 = sum(state[e] == 0 for e in row)
                c1 = sum(state[e] == 1 for e in row)
                if c0 > 2 or c1 > 2:
                    return
                if c0 == 2 or c1 == 2:
                    color = 1 if c0 == 2 else 0
                    for e in row:
                        if state[e] == -1:
                            state[e] = color
                            change = True
            if not change:
                break
        if -1 not in state:
            red = {es[i] for i, c in enumerate(state) if c == 0}
            blue = whole - red
            check_factors(n, (red, blue))
            count = len(components(n, red)) + len(components(n, blue))
            histogram[count] += 1
            return
        candidates = [(sum(state[e] == -1 for e in row), row) for row in inc
                      if any(state[e] == -1 for e in row)]
        _, row = min(candidates, key=lambda x: x[0])
        e = next(e for e in row if state[e] == -1)
        for c in (0, 1):
            child = state.copy()
            child[e] = c
            dfs(child)

    start = [-1] * len(es)
    start[0] = 0
    dfs(start)
    return histogram


def enumerate_zero_crossing(whole, w):
    """Exhaust a pocket color that avoids all four boundary edges.

    The complementary color uses all four boundary edges.  Count the cycles
    wholly inside the pocket in both colors.  This is a finite cross-check of
    the independent odd-center proof in the note.
    """
    n = 30
    es = sorted(e for e in whole if w not in e)
    inc = [[] for _ in range(n)]
    for i, (u, v) in enumerate(es):
        inc[u].append(i)
        inc[v].append(i)
    total = 0
    hist = Counter()

    def dfs(state):
        nonlocal total
        while True:
            changed = False
            for row in inc:
                if not row:
                    continue
                red = sum(state[i] == 1 for i in row)
                unknown = [i for i in row if state[i] == -1]
                if red > 2 or red + len(unknown) < 2:
                    return
                if red == 2 or red + len(unknown) == 2:
                    col = 0 if red == 2 else 1
                    for i in unknown:
                        state[i] = col
                        changed = True
            if not changed:
                break
        if -1 not in state:
            total += 1
            red = {es[i] for i, col in enumerate(state) if col == 1}
            blue = set(es) - red
            rd = degrees(n, red)
            assert all(rd[v] == 2 for v in range(n) if v != w)
            cr = sum(w not in comp for comp in components(n, red))
            bd = degrees(n, blue)
            cb = sum(w not in comp and all(bd[v] == 2 for v in comp)
                     for comp in components(n, blue))
            hist[(cr, cb)] += 1
            return
        rows = [(sum(state[e] == -1 for e in row), row) for row in inc
                if any(state[e] == -1 for e in row)]
        _, row = min(rows, key=lambda t: t[0])
        e = next(e for e in row if state[e] == -1)
        for col in (0, 1):
            child = state.copy()
            child[e] = col
            dfs(child)

    dfs([-1] * len(es))
    assert total == 51630
    assert all(a >= 2 and b >= 1 for a, b in hist)
    assert sum(hist.values()) == total
    return total, hist


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--large', action='store_true')
    args = parser.parse_args()
    now = time.time()

    seed, w, whole, x, y, lobes = seed_Q()
    assert root_edge_connectivity(30, whole)[0]
    assert connected_after_deleting_each_vertex(30, whole)[0]
    check_nonham_structure(whole, x, y, lobes)
    check_nonham_structure(whole, x, y, lobes, missing=w)
    print('Q: 30 vertices, 4-edge-connected; factor lengths [9,21] twice;')
    print('   Q and Q-w satisfy the odd-triangle non-Hamiltonian certificate.')
    ports = {v if u == w else u for u, v in whole if w in (u, v)}
    assert ports <= lobes[0] - {w}
    rw, rp, library = seed_route_library()
    assert rw == w and rp == ports and len(library) == 6
    total, zero_hist = enumerate_zero_crossing(whole, w)
    print(f'   Exhausted {total} zero-boundary pocket factors; '
          f'minimum private cycles {min(a+b for a, b in zero_hist)}; '
          'all six 2+2 port routes checked.')

    for q in (5, 7, 11, 31):
        m = q if q <= 11 else 9
        factors = two_cut_chain(m, q)
        n = m * q
        if n <= 121:
            assert connected_after_deleting_each_vertex(n, factors[0] | factors[1])[0]
        print(f'2-cut chain m={m}, q={q}: n={n}, counts=' +
              str(tuple(len(components(n, f)) for f in factors)))
    small = two_cut_chain(3, 5)
    hist = enumerate_two_factorizations(15, small[0] | small[1])
    assert min(hist) == 4
    print(f'2-cut chain m=3,q=5 exhaustive, first color fixed: {dict(sorted(hist.items()))}')

    rs = (3, 4, 5, 8) if not args.large else (3, 4, 5, 8, 16, 32)
    for r in rs:
        host = host_line(r)
        host_n = 3 * r
        if r <= 8:
            assert root_edge_connectivity(host_n, host[0] | host[1])[0]
        n, seed_graph, terminals = replace_vertices(host, seed, w, True)
        assert n == 87 * r
        expected = [21] * (3 * r) + [24] * r
        assert all(lengths(n, f) == expected for f in seed_graph)
        if r == 3:
            assert root_edge_connectivity(n, seed_graph[0] | seed_graph[1])[0]
        alternative = refactor_pocket_host(r, seed_graph, terminals)
        print(f'4-edge-cut seed r={r}: n={n}, factor counts {4*r},{4*r};'
              f' exact optimum {6*r+2}, achieved by literal recoloring')
        if r not in ((3, 8) if not args.large else (3, 8, 16, 32)):
            continue
        if r == 3:
            t4, h4 = bipartite_template(4)
            n4, big4 = replace_vertices(seed_graph, t4, h4)
            assert root_edge_connectivity(n4, big4[0] | big4[1])[0]
            changed = try_alternating_square(big4, 4)
            check_factors(n4, changed)
            changed_proj, changed_internal = project_inflation(n, 7, changed)
            assert changed_proj == seed_graph and changed_internal == (1, 1)
            print('  switched a genuine alternating 4-cycle: projection unchanged;'
                  ' one new internal cycle per factor')
        s = max(5, r)
        while gcd(s, 6) != 1:
            s += 1
        template, hole = bipartite_template(s)
        check_all_template_pairings(s)
        if s <= 8:
            assert root_edge_connectivity(2 * s, template[0] | template[1])[0]
        big_n, big = replace_vertices(seed_graph, template, hole)
        h = 2 * s - 1
        if r == 3:
            assert root_edge_connectivity(big_n, big[0] | big[1])[0]
        assert big_n == 87 * r * h
        target = [21 * h] * (3 * r) + [24 * h] * r
        assert all(lengths(big_n, f) == target for f in big)
        proj, internal = project_inflation(n, h, big)
        assert proj == seed_graph and internal == (0, 0)
        alternative_big = recolor_inflation(alternative, big, s)
        alt_proj, alt_internal = project_inflation(n, h, alternative_big)
        assert alt_proj == alternative and alt_internal == (0, 0)
        assert sum(len(components(big_n, f)) for f in alternative_big) == 6*r+2
        assert lengths(big_n, alternative_big[0]) == lengths(big_n, alternative_big[1])
        assert min(lengths(big_n, alternative_big[0])) >= 9*h
        print(f'  inflated s={s}: n={big_n}, L={21*h},'
              f' a=b={4*r}, exact optimum {6*r+2}')
    print(f'All checks passed in {time.time()-now:.2f}s.')


if __name__ == '__main__':
    main()
