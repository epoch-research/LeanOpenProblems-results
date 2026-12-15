#!/usr/bin/env python3
"""Exact finite checks for biregular bipartite Cartesian products.

Every reported cycle is a literal simple cycle, with original product
weights.  Orbit counts are integer counts; no optimizer is used.  The general
statements are proved in the companion note, not inferred from these tests.
"""
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial, ceil, prod
from random import Random

TARGET = Fraction(2)
STAR_AUX = Fraction(128, 67)  # Independent earlier harmonic estimate.


def canonical_edge(x, y):
    return (x, y) if x < y else (y, x)


def degree(v, a, b):
    return sum(b if x < a else a for x in v)


def level(v, a):
    return sum(x < a for x in v)


def adjacent(x, y, a):
    diff = [i for i in range(len(x)) if x[i] != y[i]]
    return len(diff) == 1 and ((x[diff[0]] < a) != (y[diff[0]] < a))


def edges_of_cycle(C):
    return [canonical_edge(x, y) for x, y in zip(C, C[1:] + C[:1])]


def check_cycle(C, a, b):
    assert len(C) >= 4 and len(set(C)) == len(C)
    assert all(adjacent(x, y, a) for x, y in zip(C, C[1:] + C[:1]))
    assert len(set(edges_of_cycle(C))) == len(C)
    return sum((Fraction(1, degree(v, a, b)) for v in C), Fraction())


def check_harmonic_ratio(C, a, b):
    """Check |C|/W(C) <= twice the least original degree on C."""
    mass = check_cycle(C, a, b)
    assert Fraction(len(C)) <= 2 * min(degree(v, a, b) for v in C) * mass
    return mass


def graph_edges(h, a, b):
    out = []
    for v in product(range(a + b), repeat=h):
        for i, x in enumerate(v):
            if x < a:
                for z in range(b):
                    w = v[:i] + (a + z,) + v[i + 1:]
                    out.append(canonical_edge(v, w))
    assert len(out) == len(set(out))
    return out


def edge_layers(edges, a, h, b):
    result = [[] for _ in range(h)]
    for e in edges:
        r = min(level(e[0], a), level(e[1], a))
        result[r].append(e)
    for r in range(h):
        assert len(result[r]) == h * comb(h - 1, r) * a**(r + 1) * b**(h - r)
    return result


def star_layer_zero(q, b):
    """A literal alternating layer-0 cycle of length 4*b**(q-1).

    State 0 is the star center, states 1..b are the leaves.
    """
    assert q >= 2 and b >= 2
    if q == 2:
        hubs = []
        for z in range(1, b + 1):
            hubs.extend(((z, 0), (0, z)))
        C = []
        for u, v in zip(hubs, hubs[1:] + hubs[:1]):
            assert u.count(0) == v.count(0) == 1
            w = tuple(u[i] or v[i] for i in range(2))
            C.extend((u, w))
        assert len(C) == 4 * b
        return C

    base = star_layer_zero(q - 1, b)
    idx = next(i for i, v in enumerate(base) if v.count(0) == 1)
    hub = base[idx]
    prev = base[(idx - 1) % len(base)]
    nxt = base[(idx + 1) % len(base)]
    oldaxis = hub.index(0)
    axes = [oldaxis] + [i for i in range(q - 1) if i != oldaxis]

    def bijection(fixed):
        assert len(set(fixed.values())) == len(fixed)
        assert 0 not in fixed and 0 not in fixed.values()
        d = {0: 0, **fixed}
        free_in = [i for i in range(1, b + 1) if i not in d]
        free_out = [i for i in range(1, b + 1) if i not in d.values()]
        d.update(zip(free_in, free_out))
        assert sorted(d) == sorted(d.values()) == list(range(b + 1))
        return d

    C = []
    for j in range(b):
        # The path begins at p_{j-1} and ends at p_j.
        pprev = ((j - 1) % b) + 1
        pcurr = j + 1
        maps = [bijection({nxt[oldaxis]: pprev, prev[oldaxis]: pcurr})]
        maps += [bijection({hub[axes[i]]: 1}) for i in range(1, q - 1)]
        transformed = [tuple(maps[i][v[axes[i]]] for i in range(q - 1))
                       for v in base]
        path = transformed[idx + 1:] + transformed[:idx]
        assert path[0] == (pprev,) + (1,) * (q - 2)
        assert path[-1] == (pcurr,) + (1,) * (q - 2)
        C.extend(v + (j + 1,) for v in path)
        C.append((pcurr,) + (1,) * (q - 2) + (0,))
    assert len(C) == 4 * b**(q - 1)
    assert len(set(C)) == len(C)
    assert all(adjacent(x, y, 1) for x, y in zip(C, C[1:] + C[:1]))
    return C


def layer_A(h, a, b, r):
    """Subdivided Hamilton cycle of K_{b x (r+2)}."""
    k = r + 2
    assert 0 <= r <= h - 2 and k >= 2
    classes = [(i, z) for z in range(b) for i in range(k)]

    def hub(cls):
        i, z = cls
        v = [0] * k + [a] * (h - k)
        v[i] = a + z
        return tuple(v)

    def low(x, y):
        (i, z), (j, w) = x, y
        assert i != j
        v = [0] * k + [a] * (h - k)
        v[i], v[j] = a + z, a + w
        return tuple(v)

    C = []
    for x, y in zip(classes, classes[1:] + classes[:1]):
        C.extend((hub(x), low(x, y)))
    assert len(C) == 2 * b * (r + 2)
    return C


def layer_A_twice(h, a, b, r):
    """Splice two copies of A through a further high-coordinate hub."""
    assert b >= 2 and 0 <= r <= h - 3
    C = layer_A(h, a, b, r)
    extra = r + 2  # This coordinate is frozen low in the first copy.
    idx = next(i for i, v in enumerate(C) if level(v, a) == r + 1)
    path0 = C[idx + 1:] + C[:idx]  # remove one hub, keep its two neighbors

    def change(v, value):
        z = list(v)
        z[extra] = value
        return tuple(z)

    path1 = [change(v, a + 1) for v in path0]
    connector_q = change(path0[-1], 0)
    connector_p = change(path0[0], 0)
    C2 = path0 + [connector_q] + list(reversed(path1)) + [connector_p]
    assert len(C2) == 2 * len(C)
    return C2


def layer_B(h, a, b, r):
    """Embed the recursive star-layer cycle with r fixed high coordinates."""
    q = h - r
    C = []
    for v in star_layer_zero(q, b):
        C.append((0,) * r + tuple(0 if z == 0 else a + z - 1 for z in v))
    assert len(C) == 4 * b**(q - 1)
    return C


def top_star(h, b):
    """Two top layers for K_{1,b}^h."""
    a = 1
    L = (h - 1) * b
    classes = [(i, z) for z in range(b) for i in range(h)][:L + 1]

    def hub(cls):
        i, z = cls
        v = [0] * h
        v[i] = a + z
        return tuple(v)

    def low(x, y):
        (i, z), (j, w) = x, y
        assert i != j
        v = [0] * h
        v[i], v[j] = a + z, a + w
        return tuple(v)

    C = [(0,) * h, hub(classes[0])]
    for x, y in zip(classes, classes[1:]):
        C.extend((low(x, y), hub(y)))
    assert len(C) == 2 * L + 2
    return C


def top_two_axes(a, b):
    """A 2(a+b)-cycle using 2a top and 2b lower edges."""
    assert 2 <= a <= b
    HH = [(i, 0) for i in range(a)]
    hubs = []
    for t in range(b + 1):
        if t % 2 == 0:
            i = t // 2
            hi = a - 1 if t == b and b % 2 == 0 else 0
            hubs.append((hi, a + i))       # high-low
        else:
            i = t // 2
            hi = 0 if t == b and b % 2 else 1
            hubs.append((a + i, hi))       # low-high
    path = [hubs[0]]
    for u, v in zip(hubs, hubs[1:]):
        if u[0] < a:
            low = (v[0], u[1])
        else:
            low = (u[0], v[1])
        assert level(low, a) == 0
        path.extend((low, v))
    forbidden = b // 2 if b % 2 else None
    labels = [z for z in range(b) if z != forbidden][:a - 1]
    assert len(labels) == a - 1
    top_hubs = [(a + z, 0) for z in labels]
    C = [HH[0]] + path + [HH[-1]]
    for i in reversed(range(a - 1)):
        C.append(top_hubs[i])
        if i > 0:
            C.append(HH[i])
    assert len(C) == 2 * (a + b)
    return C


def odd_bipartite_path(k):
    """A simple U_0-to-V_0 path with odd k edges in K_{m,m}, m>=(k+1)/2."""
    assert k >= 1 and k % 2 == 1
    m = (k - 1) // 2
    hubs = [('U', 0)]
    for i in range(1, m + 1):
        hubs.extend([('V', i), ('U', i)])
    hubs.append(('V', 0))
    assert len(hubs) == k + 1 and len(set(hubs)) == len(hubs)
    return hubs


def top_two_axes_mixed(a, b, K, L):
    """A mixed 2K+2L-cycle using only a common low and its high-neighbor star.

    Unlike top_two_axes, this embeds into an arbitrary (a,b)-biregular
    bipartite factor. Top and bottom subdivided paths meet only at their ends.
    """
    assert 2 <= a <= b and K % 2 == L % 2 == 1
    assert 1 <= K <= 2 * a - 1 and 1 <= L <= 2 * b - 1

    def subdivided_path(k, upper):
        symbolic = odd_bipartite_path(k)
        if upper:
            hub = lambda side, i: (i, a) if side == 'U' else (a, i)
        else:
            hub = lambda side, i: (0, a + i) if side == 'U' else (a + i, 0)
        C = [hub(*symbolic[0])]
        for (side1, i), (side2, j) in zip(symbolic, symbolic[1:]):
            assert side1 != side2
            U = hub(side1, i) if side1 == 'U' else hub(side2, j)
            V = hub(side1, i) if side1 == 'V' else hub(side2, j)
            mid = (U[0], V[1]) if upper else (V[0], U[1])
            C.extend((mid, hub(side2, j)))
        return C

    top, bottom = subdivided_path(K, True), subdivided_path(L, False)
    assert top[0] == bottom[0] and top[-1] == bottom[-1]
    C = top + list(reversed(bottom))[1:-1]
    assert len(C) == 2 * (K + L)
    return C


def mixed_lengths(a, b):
    """Return (K,L) for two 2-heavy cycles bracketing lower/top ratio b/a."""
    assert 2 <= a <= b
    Kminus = 2 * a - 1
    Lminus = (b * Kminus) // a
    if Lminus % 2 == 0:
        Lminus -= 1
    assert b <= Lminus <= 2 * b - 1
    assert Fraction(Lminus, Kminus) <= Fraction(b, a) <= 2 * b - 1
    return (Kminus, Lminus), (1, 2 * b - 1)


def top_many_axes(h, a, b):
    """Balanced a-tag cycle in the top two layers, h>=3, a>=2."""
    assert h >= 3 and 2 <= a <= b
    q, N = h - 1, (h - 1) * b

    def high(j):
        return (j,) + (0,) * (h - 1)

    def hub(j, cls):
        i, z = cls
        assert 1 <= i < h and 0 <= z < b
        v = list(high(j))
        v[i] = a + z
        return tuple(v)

    def low(j, x, y):
        (i, z), (k, w) = x, y
        assert i != k
        v = list(high(j))
        v[i], v[k] = a + z, a + w
        return tuple(v)

    C = []
    lengths = []
    for j in range(a):
        k = N // a + (j < N % a)
        L = k - 1
        lengths.append(k)
        prev = (j - 1) % a
        part1 = [j, prev] + [z for z in range(b) if z not in (j, prev)]
        parts = {1: part1}
        for i in range(2, h):
            parts[i] = list(range(b))
        order = [(i, parts[i][z]) for z in range(b) for i in range(1, h)]
        assert order[0] == (1, j) and order[q] == (1, prev)
        assert 0 <= L < N - q
        segment = [order[(N - L + t) % N] for t in range(L + 1)]
        assert segment[-1] == (1, j) and (1, prev) not in segment
        C.append(high(j))
        C.append(hub(j, segment[0]))
        for x, y in zip(segment, segment[1:]):
            C.extend((low(j, x, y), hub(j, y)))
        switch = [0] * h
        # The first low symbol is a common neighbor of every chosen high tag;
        # the second symbol distinguishes the switches. This also embeds in
        # an arbitrary semiregular bipartite factor, not just K_{a,b}.
        switch[0] = a
        switch[1] = a + j
        C.append(tuple(switch))
        C.append(hub((j + 1) % a, (1, j)))
    assert sum(lengths) == N and len(C) == 2 * (N + a)
    return C


def top_cycle(h, a, b):
    if a == 1:
        return top_star(h, b)
    if h == 2:
        return top_two_axes(a, b)
    return top_many_axes(h, a, b)


def transformations(h, a, b):
    factor_maps = []
    for hi in permutations(range(a)):
        for lo in permutations(range(a, a + b)):
            factor_maps.append(hi + lo)
    for axes in permutations(range(h)):
        for maps in product(factor_maps, repeat=h):
            yield axes, maps


def transform(v, axes, maps):
    out = [0] * len(v)
    for i, x in enumerate(v):
        out[axes[i]] = maps[i][x]
    return tuple(out)


def verify_full_orbit(h, a, b):
    edges = graph_edges(h, a, b)
    layers = edge_layers(edges, a, h, b)
    reps = []
    for r in range(h - 2):
        ca = layer_A_twice(h, a, b, r)
        cb = layer_B(h, a, b, r)
        C = ca if len(ca) >= len(cb) else cb
        mass = check_harmonic_ratio(C, a, b)
        assert mass >= TARGET
        assert {min(level(u, a), level(v, a)) for u, v in edges_of_cycle(C)} == {r}
        reps.append((C, [r]))
    Ctop = top_cycle(h, a, b)
    mass = check_harmonic_ratio(Ctop, a, b)
    assert mass >= 2
    counts = Counter(min(level(u, a), level(v, a)) for u, v in edges_of_cycle(Ctop))
    assert counts == {h - 1: 2 * a, h - 2: 2 * (h - 1) * b}
    reps.append((Ctop, [h - 2, h - 1]))

    total = factorial(h) * (factorial(a) * factorial(b))**h
    for C, chosen in reps:
        orbit_counts = Counter()
        seen = 0
        for axes, maps in transformations(h, a, b):
            image = [transform(v, axes, maps) for v in C]
            orbit_counts.update(edges_of_cycle(image))
            seen += 1
        assert seen == total
        if len(chosen) == 1:
            r = chosen[0]
            assert set(orbit_counts) == set(layers[r])
            assert all(orbit_counts[e] * len(layers[r]) == total * len(C)
                       for e in layers[r])
        else:
            assert set(orbit_counts) == set(layers[h - 2] + layers[h - 1])
            mt = len(layers[h - 1])
            assert all(orbit_counts[e] * mt == total * 2 * a
                       for r in chosen for e in layers[r])
    return len(edges), total, len(reps)


def star_potential(v, J):
    centers = v.count(0)
    return (-1 if centers % 2 else 1) * int(any(v[i] == 0 for i in J))


def support_y(e, J):
    u, v = e
    return -star_potential(u, J) - star_potential(v, J)


def verify_support_example(c=Fraction(1)):
    h, b, t = 4, 3, 2
    J = set(range(t))
    edges = graph_edges(h, 1, b)
    ys = {e: support_y(e, J) for e in edges}
    assert set(ys.values()) == {-1, 0, 1}
    exact = t * b**t * (b - 1)**(h - t)
    assert sum(ys.values()) == exact == 72
    stats = Counter()
    for q in range(2, h + 1):
        for axes in combinations(range(h), q):
            other = [i for i in range(h) if i not in axes]
            for leafs in product(range(1, b + 1), repeat=q):
                for frozen in product(range(b + 1), repeat=len(other)):
                    vertices = []
                    for bits in product(range(2), repeat=q):
                        v = [None] * h
                        for i, x in zip(other, frozen):
                            v[i] = x
                        for i, z, bit in zip(axes, leafs, bits):
                            v[i] = z if bit else 0
                        vertices.append(tuple(v))
                    W = sum((Fraction(1, degree(v, 1, b)) for v in vertices), Fraction())
                    if q <= t:
                        assert W < c
                    else:
                        assert sum(star_potential(v, J) for v in vertices) == 0
                    if W >= c:
                        stats[(q, 'heavy')] += 1
                    else:
                        stats[(q, 'light')] += 1
    # A genuine unrestricted heavy cycle violates this fixed-support dual.
    C = layer_A(h, 1, b, 0)
    W = check_cycle(C, 1, b)
    assert W == Fraction(5, 2) >= c
    assert sum(ys[e] for e in edges_of_cycle(C)) == 12 > 0
    return exact, len(edges), dict(stats), W


def paired_star_cycles(h, b, pair, fixed):
    """All b paths in the 2-star cell; fixed is the other h-2 leaf values."""
    assert h % 2 == 0 and b % 2 == 1
    i, j = pair
    other = [x for x in range(h) if x not in pair]
    assert len(fixed) == len(other) and all(1 <= z <= b for z in fixed)
    r = (b - 1) // 2

    def vertex(x, y):
        v = [None] * h
        v[i], v[j] = x, y
        for k, z in zip(other, fixed):
            v[k] = z
        return tuple(v)

    for t in range(b):
        hubs = []
        for z in range(r + 1):
            hubs.append(((t + z) % b + 1, 0))
            hubs.append((0, (t - z) % b + 1))
        assert len(hubs) == b + 1
        C = [vertex(0, 0), vertex(*hubs[0])]
        for u, v in zip(hubs, hubs[1:]):
            low = (u[0] or v[0], u[1] or v[1])
            C.extend((vertex(*low), vertex(*v)))
        assert len(C) == 2 * b + 2
        yield C


def paired_star_hamilton_cycles(h, b, pair, fixed):
    """Subdivided Hamilton cycles from paired cyclic K_{b,b} matchings."""
    assert h >= 2 and b >= 2
    i, j = pair
    other = [x for x in range(h) if x not in pair]
    assert len(fixed) == len(other) and all(1 <= z <= b for z in fixed)

    def vertex(x, y):
        v = [None] * h
        v[i], v[j] = x, y
        for k, z in zip(other, fixed):
            v[k] = z
        return tuple(v)

    for t in range(b // 2):
        d = 2 * t
        C = []
        for k in range(b):
            ii = (-k) % b
            jj = (ii + d) % b
            ii_next = (ii - 1) % b
            C.extend((vertex(ii + 1, 0), vertex(ii + 1, jj + 1),
                      vertex(0, jj + 1), vertex(ii_next + 1, jj + 1)))
        assert len(C) == 4 * b
        yield C


def verify_two_star_exact(b):
    """An exact unrestricted 2-heavy integral optimum for K_{1,b}^2."""
    h = 2
    edges = set(graph_edges(h, 1, b))
    if b % 2:
        cycles = list(paired_star_cycles(h, b, (0, 1), ()))
        expected = 0
        exact_mass = Fraction(1) + Fraction(b, 2) + Fraction(1, 2 * b)
    else:
        cycles = list(paired_star_hamilton_cycles(h, b, (0, 1), ()))
        expected = 2 * b
        exact_mass = Fraction(b) + Fraction(2 * b, b + 1)
    covered = set()
    for C in cycles:
        assert check_harmonic_ratio(C, 1, b) == exact_mass >= TARGET
        ce = set(edges_of_cycle(C))
        assert covered.isdisjoint(ce)
        covered.update(ce)
    assert covered <= edges and len(edges - covered) == expected
    if b % 2 == 0:
        hubs = {(0, z) for z in range(1, b + 1)} | {(z, 0) for z in range(1, b + 1)}
        assert len(hubs) == 2 * b
        assert all(sum(v in e for e in edges) == b + 1 for v in hubs)
        assert all(sum(v in e for v in hubs) == 1 for e in edges)
        # Each original odd-degree hub forces at least one residual edge, and
        # every edge is incident to exactly one hub: the lower bound is 2b.
    return b, len(edges), len(cycles), expected, exact_mass


def verify_overlapping_star_squares():
    """Two edge-disjoint, fully vertex-overlapping even product cells."""
    b = 3
    vertices = list(product(range(b + 1), repeat=2))
    index = {v: i for i, v in enumerate(vertices)}
    E1 = {tuple(sorted((index[x], index[y]))) for x, y in graph_edges(2, 1, b)}
    perm = [0, 7, 6, 11, 15, 8, 14, 4, 13, 9, 5, 2, 10, 12, 3, 1]
    assert sorted(perm) == list(range(16))
    E2 = {tuple(sorted((perm[x], perm[y]))) for x, y in E1}
    assert E1.isdisjoint(E2)
    E = E1 | E2
    d1 = Counter(v for e in E1 for v in e)
    d2 = Counter(v for e in E2 for v in e)
    D = {v: d1[v] + d2[v] for v in range(16)}
    assert all(D[v] % 2 == 0 for v in D)
    assert max(max(Fraction(D[v], d1[v]), Fraction(D[v], d2[v])) for v in D) == 3
    I = sum(min(d1[v], d2[v]) for v in D)
    assert I == 36 and len(E) == 48

    # Explicit articulation check; the two cells overlap at all vertices.
    adj = {v: set() for v in D}
    for x, y in E:
        adj[x].add(y)
        adj[y].add(x)
    for removed in range(16):
        root = next(v for v in D if v != removed)
        seen, stack = {root}, [root]
        while stack:
            for w in adj[stack.pop()] - {removed} - seen:
                seen.add(w)
                stack.append(w)
        assert len(seen) == 15

    base = list(paired_star_cycles(2, b, (0, 1), ()))
    actual = []
    covered = set()
    for mapping in (tuple(range(16)), tuple(perm)):
        for C in base:
            assert check_harmonic_ratio(C, 1, b) >= TARGET
            vs = [mapping[index[v]] for v in C]
            ce = {tuple(sorted((x, y))) for x, y in zip(vs, vs[1:] + vs[:1])}
            assert covered.isdisjoint(ce) and ce <= E
            covered.update(ce)
            W = sum((Fraction(1, D[v]) for v in vs), Fraction())
            actual.append((W, ce))
    assert covered == E
    tests = {}
    for c in (Fraction(2, 3), Fraction(1), Fraction(4, 3), Fraction(7, 5)):
        kept = set().union(*(es for W, es in actual if W >= c))
        residual = len(E - kept)
        assert residual <= Fraction(2 * I, 1) / (1 - c / 2)
        tests[c] = residual
    assert tests[Fraction(1)] == 0 and tests[Fraction(4, 3)] == 8
    return len(D), len(E), I, min(W for W, _ in actual), tests


def verify_seeded_overlap_transfer():
    """Actual mixed-parity star cells, arbitrary overlaps and exceptional edges."""
    rng = Random(184)
    n = 128
    checks = 0
    for case in range(80):
        occupied, cells = set(), []
        bs = [rng.randrange(1, 6) for _ in range(3)]
        for b in bs:
            vertices = list(product(range(b + 1), repeat=2))
            index = {v: i for i, v in enumerate(vertices)}
            local_edges = {tuple(sorted((index[x], index[y])))
                           for x, y in graph_edges(2, 1, b)}
            for attempt in range(500):
                mapping = [0] + rng.sample(range(1, n), len(vertices) - 1)
                actual = {tuple(sorted((mapping[x], mapping[y]))) for x, y in local_edges}
                if occupied.isdisjoint(actual):
                    break
            else:
                raise AssertionError(('could not construct disjoint cells', case, bs))
            occupied.update(actual)
            d = Counter(v for e in actual for v in e)
            base = (paired_star_cycles(2, b, (0, 1), ()) if b % 2
                    else paired_star_hamilton_cycles(2, b, (0, 1), ()))
            cycles = []
            cycle_edges = set()
            for C in base:
                assert check_harmonic_ratio(C, 1, b) >= TARGET
                w = [mapping[index[v]] for v in C]
                ce = {tuple(sorted((x, y))) for x, y in zip(w, w[1:] + w[:1])}
                assert ce <= actual and cycle_edges.isdisjoint(ce)
                cycle_edges.update(ce)
                cycles.append((w, ce))
            assert len(actual - cycle_edges) == (0 if b % 2 else 2 * b)
            cells.append((b, actual, d, cycles))
        E0 = set()
        while len(E0) < 5:
            x, y = rng.sample(range(n), 2)
            e = tuple(sorted((x, y)))
            if e not in occupied:
                E0.add(e)
        edges = occupied | E0
        D = Counter(v for e in edges for v in e)
        I = sum(D[v] - max(d[v] for _, _, d, _ in cells) for v in range(n))
        P = [sum((Fraction(d[v] * (D[v] - d[v]), D[v]) for v in d), Fraction())
             for _, _, d, _ in cells]
        assert sum(P) <= 2 * I
        assert any(sum(v in d for _, _, d, _ in cells) >= 2 for v in range(n))
        for c in (Fraction(1, 5), Fraction(1), Fraction(4, 3), Fraction(19, 10)):
            lam = 1 - c / 2
            kept, lost, local_residual = set(), [], 0
            for b, actual, d, cycles in cells:
                lost_j = 0
                local_residual += 0 if b % 2 else 2 * b
                for w, ce in cycles:
                    W = sum((Fraction(1, D[v]) for v in w), Fraction())
                    if W >= c:
                        assert kept.isdisjoint(ce)
                        kept.update(ce)
                    else:
                        lost_j += len(ce)
                lost.append(lost_j)
            assert all(Fraction(x) <= p / lam for x, p in zip(lost, P))
            residual = len(edges - kept)
            assert residual == len(E0) + local_residual + sum(lost)
            assert residual <= len(E0) + local_residual + Fraction(2 * I, 1) / lam
            checks += 1
    return checks


def verify_dense_overlap(h=4, b=17):
    """Two large even star powers glued on many independent leaf vertices."""
    assert h >= 4 and h % 2 == 0 and b % 2 == 1 and b >= h * h
    n0 = (b + 1)**h
    k = n0 // h

    def idx(w):
        z = 0
        for x in w:
            z = z * (b + 1) + x
        return z

    shared = set()
    for w in product(range(1, b + 1), repeat=h):
        if len(shared) == k:
            break
        shared.add(idx(w))
    assert len(shared) == k >= 2
    second, next_id = [None] * n0, n0
    for j in range(n0):
        if j in shared:
            second[j] = j
        else:
            second[j] = next_id
            next_id += 1
    n = next_id
    assert n == 2 * n0 - k
    E1, E2 = set(), set()
    for w in product(range(b + 1), repeat=h):
        x = idx(w)
        for i, value in enumerate(w):
            if value == 0:
                for leaf in range(1, b + 1):
                    z = w[:i] + (leaf,) + w[i + 1:]
                    y = idx(z)
                    E1.add(tuple(sorted((x, y))))
                    E2.add(tuple(sorted((second[x], second[y]))))
    assert len(E1) == len(E2) == h * b * (b + 1)**(h - 1)
    assert E1.isdisjoint(E2)
    edges = E1 | E2
    D = [0] * n
    for x, y in edges:
        D[x] += 1
        D[y] += 1
    assert all(d > 0 and d % 2 == 0 for d in D)
    assert all(D[j] == 2 * h for j in shared)
    # Each cell's original degrees increase by at most a factor of 2.
    for w in product(range(b + 1), repeat=h):
        j, d = idx(w), degree(w, 1, b)
        assert D[j] <= 2 * d and D[second[j]] <= 2 * d

    covered, cycles, minmass = set(), 0, None
    for mapping in (range(n0), second):
        for i in range(0, h, 2):
            for fixed in product(range(1, b + 1), repeat=h - 2):
                for C in paired_star_hamilton_cycles(h, b, (i, i + 1), fixed):
                    assert check_harmonic_ratio(C, 1, b) >= 4
                    z = [mapping[idx(w)] for w in C]
                    ce = {tuple(sorted((x, y))) for x, y in zip(z, z[1:] + z[:1])}
                    assert covered.isdisjoint(ce) and ce <= edges
                    covered.update(ce)
                    W = sum((Fraction(1, D[v]) for v in z), Fraction())
                    assert W >= Fraction(b, h) >= 4
                    minmass = W if minmass is None else min(minmass, W)
                    cycles += 1
    residual = edges - covered
    hp = h
    local_covered = hp * b**(h - 1) * (b - 1)
    assert len(covered) == 2 * local_covered
    assert len(residual) == 2 * (len(E1) - local_covered) <= 2 * n0
    rd = Counter(v for e in residual for v in e)
    assert all(d % 2 == 0 for d in rd.values())
    return n0, k, n, len(edges), cycles, len(residual), minmass


def verify_large_star_integral(h, b):
    """Literal unrestricted 4-heavy cycles and the exact uncovered count."""
    assert h >= 2 and b >= h * h
    covered = set()
    cycles = 0
    minmass = None
    for i in range(0, h - 1, 2):
        for fixed in product(range(1, b + 1), repeat=h - 2):
            for C in paired_star_hamilton_cycles(h, b, (i, i + 1), fixed):
                W = check_harmonic_ratio(C, 1, b)
                assert W >= Fraction(2 * b, h) >= 4
                ce = set(edges_of_cycle(C))
                assert covered.isdisjoint(ce)
                covered.update(ce)
                cycles += 1
                minmass = W if minmass is None else min(minmass, W)
    edges = set(graph_edges(h, 1, b))
    n = (b + 1)**h
    hp = 2 * (h // 2)
    expected_covered = hp * b**(h - 1) * (b - b % 2)
    assert len(covered) == expected_covered and covered <= edges
    remainder = edges - covered
    expected = h * b * (b + 1)**(h - 1) - expected_covered
    assert len(remainder) == expected and expected <= 2 * n
    if h % 2 == 0:
        assert expected <= n
    if h % 2 == 0 and b % 2 == 1:
        residual_degree = Counter(v for e in remainder for v in e)
        assert all(d % 2 == 0 for d in residual_degree.values())
    return n, len(edges), cycles, len(remainder), minmass


def verify_literal_integral():
    h, b, c = 4, 3, Fraction(1)
    covered = set()
    cycles = 0
    minmass = None
    for i in range(0, h, 2):
        for fixed in product(range(1, b + 1), repeat=h - 2):
            for C in paired_star_cycles(h, b, (i, i + 1), fixed):
                W = check_cycle(C, 1, b)
                assert W >= c
                ce = set(edges_of_cycle(C))
                assert covered.isdisjoint(ce)
                covered.update(ce)
                minmass = W if minmass is None else min(minmass, W)
                cycles += 1
    edges = set(graph_edges(h, 1, b))
    assert covered <= edges
    remainder = edges - covered
    expected = h * b * ((b + 1)**(h - 1) - b**(h - 1)) - h * b**(h - 1)
    assert len(remainder) == expected == 336
    assert len(covered) == h * b**(h - 1) * (b + 1) == 432
    assert cycles == h * b**(h - 1) // 2 == 54
    # G is even, so a cycle-packing remainder must be even.
    residual_degree = Counter(v for e in remainder for v in e)
    assert all(d % 2 == 0 for d in residual_degree.values())
    return cycles, len(covered), len(remainder), minmass


def ceil_log2_fraction(x):
    assert x > 0
    k = 0
    while Fraction(2)**k < x:
        k += 1
    while Fraction(2)**(k - 1) >= x:
        k -= 1
    return k


def verify_asymptotic_arithmetic():
    cases = 0
    for c in (Fraction(1), Fraction(1, 5), Fraction(1, 100), TARGET):
        K = ceil_log2_fraction(4 / c)
        hs = [h for h in (16, 24, 40, 80, 200, 400, 512)
              if h >= 4 / c and h >= 4 * K]
        for h in hs:
            b = 2**(h // 2) - 1
            t = h // 2 - K
            assert 1 <= t < h and b + 1 >= 4 * h
            assert Fraction(1, h) + Fraction(2**t - 1, b) < c
            factor = Fraction(b**t * (b - 1)**(h - t), (b + 1)**h)
            assert factor >= Fraction(1, 2)
            assert t >= h // 4
            n = (b + 1)**h
            R = h * b * ((b + 1)**(h - 1) - b**(h - 1)) - h * b**(h - 1)
            assert 0 <= R * (b + 1) <= h * (h - 1) * n
            assert Fraction(b, h) >= c
            assert Fraction(2**h, h * b) >= c  # nonempty heavy cube support
            cases += 1
    return cases


def verify_inequalities():
    for h in range(3, 2001):
        for r in range(h - 2):
            s = h - r - 2
            if 2 * (r + 2) < h:
                assert 4 * (2**s) > 4 * h  # otherwise doubled A has mass >= 2
    for b in range(2, 81):
        for q in range(2, 101):
            numerator = 2 * q - 3 * b - 1
            if numerator > 0:
                assert 16 * numerator <= 3 * b**(q - 1)
    star_cases = 0
    for h in range(2, 201):
        for b in range(2, 21):
            for r in range(h - 1):
                q = h - r
                largest = max(b * (r + 2), 2 * b**(q - 1))
                denom = 2 * b * r + b + 2 * q - 1
                assert 67 * largest >= 32 * denom
                star_cases += 1
    # Near-minimum case, checked exactly rather than by floating point.
    h, b, r = 19, 2, 14
    d0, d1 = h + (b - 1) * r, h + (b - 1) * (r + 1)
    mass = b * (r + 2) * (Fraction(1, d0) + Fraction(1, d1))
    assert mass == Fraction(1072, 561) > STAR_AUX
    return star_cases, mass


def incidence_factor(k):
    """Vertex-edge incidence graph of K_k, with the S_k side-preserving group."""
    pairs = list(combinations(range(k), 2))
    u, v = k, len(pairs)
    lookup = {e: i for i, e in enumerate(pairs)}
    E = {canonical_edge((i,), (u + j,)) for j, p in enumerate(pairs) for i in p}
    E = {tuple(sorted((x[0], y[0]))) for x, y in E}
    group = []
    for p in permutations(range(k)):
        low = [u + lookup[tuple(sorted((p[x], p[y])))] for x, y in pairs]
        group.append(tuple(p) + tuple(low))
    return u, v, E, group


def heawood_factor():
    """Fano incidence graph and a 21-element regular incidence group."""
    u = v = 7
    D = {0, 1, 3}
    E = {(x, u + y) for x in range(u) for y in range(v) if (y - x) % 7 in D}
    group = []
    for k in (1, 2, 4):
        delta = next(z for z in range(7) if {(k * d + z) % 7 for d in D} == D)
        for t in range(7):
            group.append(tuple((k * x + t) % 7 for x in range(7)) +
                         tuple(u + (k * y + t + delta) % 7 for y in range(7)))
    return u, v, E, group


def cycle_six_factor():
    """C_6 with its six side-preserving edge-transitive automorphisms."""
    u = v = 3
    E = {(i, u + j) for i in range(3) for j in (i, (i - 1) % 3)}
    group = []
    for s in (-1, 1):
        for t in range(3):
            hi = tuple((s * i + t) % 3 for i in range(3))
            lo = tuple(u + ((j + t) if s == 1 else (-j - 1 + t)) % 3
                       for j in range(3))
            group.append(hi + lo)
    return u, v, E, group


def disjoint_stars_factor(components, b):
    """Disjoint union of isomorphic stars, with its full side-preserving group."""
    assert components >= 1 and b >= 1
    u, v = components, components * b
    E = {(i, u + i * b + j) for i in range(u) for j in range(b)}
    group = []
    for p in permutations(range(u)):
        for maps in product(list(permutations(range(b))), repeat=u):
            highs = tuple(p[i] for i in range(u))
            lows = tuple(u + p[i] * b + maps[i][j]
                         for i in range(u) for j in range(b))
            group.append(highs + lows)
    return u, v, E, group


def prism_incidence_factor():
    """Subdivision of the cubic triangular prism; not edge-transitive."""
    u = 6
    base = {tuple(sorted(e)) for e in
            ((0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3),
             (0, 3), (1, 4), (2, 5))}
    pairs = sorted(base)
    assert all(sum(i in e for e in base) == 3 for i in range(u))
    lookup = {e: i for i, e in enumerate(pairs)}
    group = []
    for p in permutations(range(u)):
        if {tuple(sorted((p[x], p[y]))) for x, y in base} == base:
            group.append(tuple(p) + tuple(u + lookup[tuple(sorted((p[x], p[y])))]
                                          for x, y in pairs))
    E = {(x, u + j) for j, pair in enumerate(pairs) for x in pair}
    e_triangle, e_rung = (0, u + lookup[(0, 1)]), (0, u + lookup[(0, 3)])
    assert e_rung not in {(p[e_triangle[0]], p[e_triangle[1]]) for p in group}
    assert len(group) == 12
    return u, len(pairs), E, group


def disjoint_factor(F1, F2):
    """Bipartite disjoint union with highs ordered before lows."""
    u1, v1, E1, _ = F1
    u2, v2, E2, _ = F2
    u = u1 + u2
    def lift1(x):
        return x if x < u1 else u + x - u1
    def lift2(x):
        return u1 + x if x < u2 else u + v1 + x - u2
    E = {(lift1(x), lift1(y)) for x, y in E1} | {(lift2(x), lift2(y)) for x, y in E2}
    return u, v1 + v2, E, []


def verify_incomplete_factor(factor, h=3):
    u, v, FE, group = factor
    assert h >= 2 and all(0 <= x < u <= y < u + v for x, y in FE)
    bset = {sum(x == i for x, y in FE) for i in range(u)}
    aset = {sum(y == u + i for x, y in FE) for i in range(v)}
    assert len(aset) == len(bset) == 1
    a, b = aset.pop(), bset.pop()
    assert 1 <= a <= b and b >= 2 and u * b == v * a == len(FE)
    group_set = set(group)
    assert len(group_set) == len(group) and tuple(range(u + v)) in group_set
    assert all(tuple(p[q[i]] for i in range(u + v)) in group_set
               for p in group for q in group)
    for p in group:
        assert len(p) == u + v and sorted(p) == list(range(u + v))
        assert all(p[i] < u for i in range(u)) and all(p[i] >= u for i in range(u, u + v))
        assert {(p[x], p[y]) for x, y in FE} == FE
    e0 = next(iter(FE))
    assert {(p[e0[0]], p[e0[1]]) for p in group} == FE

    common_low = u
    H = sorted(x for x, y in FE if y == common_low)
    assert len(H) == a
    lows = [common_low] + sorted(y for x, y in FE if x == H[0] and y != common_low)
    assert len(lows) == b

    def embed(C):
        return [tuple(H[z] if z < a else lows[z - a] for z in w) for w in C]

    def is_edge(x, y):
        diff = [i for i in range(h) if x[i] != y[i]]
        if len(diff) != 1:
            return False
        i = diff[0]
        return tuple(sorted((x[i], y[i]))) in FE

    def mass(C):
        return sum((Fraction(1, sum(b if z < u else a for z in w)) for w in C), Fraction())

    edges = []
    for x in product(range(u + v), repeat=h):
        for i, z in enumerate(x):
            if z < u:
                for q, y in FE:
                    if q == z:
                        w = x[:i] + (y,) + x[i + 1:]
                        edges.append(canonical_edge(x, w))
    assert len(edges) == len(set(edges)) == h * len(FE) * (u + v)**(h - 1)
    layers = [[] for _ in range(h)]
    for e in edges:
        layers[min(level(e[0], u), level(e[1], u))].append(e)
    for r in range(h):
        assert len(layers[r]) == h * comb(h - 1, r) * u**r * v**(h - 1 - r) * len(FE)
    assert len(layers[h - 2]) * a == len(layers[h - 1]) * (h - 1) * b

    reps = []
    for r in range(h - 2):
        A, B = layer_A_twice(h, a, b, r), layer_B(h, a, b, r)
        C = embed(A if len(A) >= len(B) else B)
        reps.append((C, {r: len(C)}))
    if h == 2 and a >= 2:
        for K, L in mixed_lengths(a, b):
            reps.append((embed(top_two_axes_mixed(a, b, K, L)), {1: 2 * K, 0: 2 * L}))
    else:
        abstract_top = top_star(h, b) if a == 1 else top_many_axes(h, a, b)
        reps.append((embed(abstract_top), {h - 1: 2 * a, h - 2: 2 * (h - 1) * b}))

    order = factorial(h) * len(group)**h
    top_orbit_loads = []
    for C, layer_counts in reps:
        assert len(C) >= 4 and len(C) == len(set(C))
        assert all(is_edge(x, y) for x, y in zip(C, C[1:] + C[:1]))
        assert mass(C) >= TARGET
        mind = min(sum(b if z < u else a for z in w) for w in C)
        assert Fraction(len(C)) <= 2 * mind * mass(C)
        assert Counter(min(level(x, u), level(y, u)) for x, y in edges_of_cycle(C)) == layer_counts
        counts = Counter()
        seen = 0
        for axes in permutations(range(h)):
            for maps in product(group, repeat=h):
                image = [transform(w, axes, maps) for w in C]
                counts.update(edges_of_cycle(image))
                seen += 1
        assert seen == order
        assert set(counts) == {e for r in layer_counts for e in layers[r]}
        for r, num in layer_counts.items():
            assert all(counts[e] * len(layers[r]) == order * num for e in layers[r])
        if len(layer_counts) == 1:
            r = next(iter(layer_counts))
            scale = Fraction(len(layers[r]), order * layer_counts[r])
            assert all(scale * counts[e] == 1 for e in layers[r])
        else:
            scale = Fraction(len(layers[h - 1]), order * layer_counts[h - 1])
            assert all(scale * counts[e] == 1 for e in layers[h - 1])
            lower_load = Fraction(len(layers[h - 1]) * layer_counts[h - 2],
                                  len(layers[h - 2]) * layer_counts[h - 1])
            assert all(scale * counts[e] == lower_load for e in layers[h - 2])
            top_orbit_loads.append(lower_load)
    if len(top_orbit_loads) == 1:
        assert top_orbit_loads == [1]
        mix = (Fraction(1),)
    else:
        low, high = top_orbit_loads
        assert low <= 1 <= high and high > low
        theta = (high - 1) / (high - low)
        assert 0 <= theta <= 1 and theta * low + (1 - theta) * high == 1
        mix = (theta, 1 - theta)
    return (u + v, a, b, len(FE), len(group), len(edges), order, tuple(top_orbit_loads), mix)


def rooted_double_star_embeddings(factor):
    """All uniformly weighted root-edge/neighbor-order embeddings."""
    u, v, E, _ = factor
    assert all(0 <= x < u <= y < u + v for x, y in E)
    bset = {sum(x == i for x, y in E) for i in range(u)}
    aset = {sum(y == u + i for x, y in E) for i in range(v)}
    assert len(aset) == len(bset) == 1
    a, b = aset.pop(), bset.pop()
    assert 1 <= a <= b and u * b == v * a == len(E)
    maps = []
    for root_high, root_low in sorted(E):
        high_rest = sorted(x for x, y in E if y == root_low and x != root_high)
        low_rest = sorted(y for x, y in E if x == root_high and y != root_low)
        for hi in permutations(high_rest):
            for lo in permutations(low_rest):
                m = (root_high,) + hi + (root_low,) + lo
                assert len(set(m)) == a + b
                maps.append(m)
    count = len(maps)
    assert count == len(E) * factorial(a - 1) * factorial(b - 1)
    for i in range(a):
        frequency = Counter(m[i] for m in maps)
        assert set(frequency) == set(range(u))
        assert all(frequency[x] * u == count for x in range(u))
    for j in range(b):
        frequency = Counter(m[a + j] for m in maps)
        assert set(frequency) == set(range(u, u + v))
        assert all(frequency[x] * v == count for x in range(u, u + v))
    for i in range(a):
        for j in range(b):
            if i != 0 and j != 0:
                continue
            frequency = Counter((m[i], m[a + j]) for m in maps)
            assert set(frequency) == E
            assert all(frequency[e] * len(E) == count for e in E)
    return a, b, maps


def verify_biregular_product(factors):
    """Count every local-embedding image, not assuming any automorphism."""
    h = len(factors)
    assert h >= 2
    data = [rooted_double_star_embeddings(F) for F in factors]
    a, b = data[0][:2]
    assert b >= 2 and all((ai, bi) == (a, b) for ai, bi, _ in data)
    maps_by_factor = [entry[2] for entry in data]
    sizes = [u + v for u, v, _, _ in factors]
    assert all(u * b == v * a for u, v, _, _ in factors)

    def true_level(w):
        return sum(z < factors[i][0] for i, z in enumerate(w))

    edges = []
    for w in product(*(range(n) for n in sizes)):
        for i, (u, v, E, _) in enumerate(factors):
            if w[i] < u:
                for x, y in E:
                    if x == w[i]:
                        z = w[:i] + (y,) + w[i + 1:]
                        edges.append(canonical_edge(w, z))
    assert len(edges) == len(set(edges))
    layers = [[] for _ in range(h)]
    for e in edges:
        layers[min(true_level(e[0]), true_level(e[1]))].append(e)
    vprod = prod(v for _, v, _, _ in factors)
    for r in range(h):
        expected = h * comb(h - 1, r) * a * vprod * Fraction(a, b)**r
        assert expected.denominator == 1 and len(layers[r]) == expected
    assert len(layers[h - 2]) * a == len(layers[h - 1]) * (h - 1) * b

    templates = []
    for r in range(h - 2):
        A, B = layer_A_twice(h, a, b, r), layer_B(h, a, b, r)
        C = A if len(A) >= len(B) else B
        templates.append((C, {r: len(C)}))
    if h == 2 and a >= 2:
        for K, L in mixed_lengths(a, b):
            templates.append((top_two_axes_mixed(a, b, K, L), {1: 2 * K, 0: 2 * L}))
    else:
        C = top_star(h, b) if a == 1 else top_many_axes(h, a, b)
        templates.append((C, {h - 1: 2 * a, h - 2: 2 * (h - 1) * b}))

    order = factorial(h) * prod(map(len, maps_by_factor))
    top_loads, minmass = [], None
    for C, layer_counts in templates:
        mass = check_harmonic_ratio(C, a, b)
        assert mass >= TARGET
        minmass = mass if minmass is None else min(minmass, mass)
        assert Counter(min(level(x, a), level(y, a)) for x, y in edges_of_cycle(C)) == layer_counts
        # The abstract changed coordinate always belongs to the double-star.
        for x, y in zip(C, C[1:] + C[:1]):
            i = next(j for j in range(h) if x[j] != y[j])
            high, low = (x[i], y[i]) if x[i] < a else (y[i], x[i])
            assert high == 0 or low == a
        counts, seen = Counter(), 0
        for axes in permutations(range(h)):
            for maps in product(*maps_by_factor):
                image = []
                for w in C:
                    z = [None] * h
                    for i, symbol in enumerate(w):
                        actual_axis = axes[i]
                        z[actual_axis] = maps[actual_axis][symbol]
                    image.append(tuple(z))
                counts.update(edges_of_cycle(image))
                seen += 1
        assert seen == order and sum(counts.values()) == order * len(C)
        assert set(counts) == {e for r in layer_counts for e in layers[r]}
        for r, number in layer_counts.items():
            assert all(counts[e] * len(layers[r]) == order * number for e in layers[r])
        if len(layer_counts) == 1:
            r = next(iter(layer_counts))
            assert all(Fraction(len(layers[r]), order * len(C)) * counts[e] == 1
                       for e in layers[r])
        else:
            scale = Fraction(len(layers[h - 1]), order * layer_counts[h - 1])
            lower = Fraction(len(layers[h - 1]) * layer_counts[h - 2],
                             len(layers[h - 2]) * layer_counts[h - 1])
            assert all(scale * counts[e] == 1 for e in layers[h - 1])
            assert all(scale * counts[e] == lower for e in layers[h - 2])
            top_loads.append(lower)
    if len(top_loads) == 1:
        assert top_loads == [1]
        mix = (Fraction(1),)
    else:
        low, high = top_loads
        assert low <= 1 <= high and high > low
        theta = (high - 1) / (high - low)
        mix = (theta, 1 - theta)
        assert 0 <= theta <= 1 and theta * low + (1 - theta) * high == 1
    return (tuple(sizes), a, b, prod(sizes), len(edges), order, minmass, tuple(top_loads), mix)


def verify_matching_factor(components, h):
    """Exact Gray-cycle orbit in a disconnected matching power."""
    u, v, FE, side_group = disjoint_stars_factor(components, 1)
    assert u == v and len(FE) == u
    full_group = []
    for p in side_group:
        for flips in product(range(2), repeat=u):
            q = list(p)
            for i, flip in enumerate(flips):
                if flip:
                    q[i], q[u + i] = q[u + i], q[i]
            assert {tuple(sorted((q[x], q[y]))) for x, y in FE} == FE
            full_group.append(tuple(q))
    assert len(set(full_group)) == len(full_group) == factorial(u) * 2**u
    gray = [i ^ (i >> 1) for i in range(2**h)]
    C = [tuple(u if (mask >> j) & 1 else 0 for j in range(h)) for mask in gray]
    assert len(set(C)) == 2**h and Fraction(len(C), h) >= TARGET
    assert all(sum(x[i] != y[i] for i in range(h)) == 1
               for x, y in zip(C, C[1:] + C[:1]))
    edges = set()
    for x in product(range(2 * u), repeat=h):
        for i, z in enumerate(x):
            if z < u:
                y = x[:i] + (u + z,) + x[i + 1:]
                edges.add(canonical_edge(x, y))
    assert len(edges) == h * u * (2 * u)**(h - 1)
    counts = Counter()
    seen = 0
    for axes in permutations(range(h)):
        for maps in product(full_group, repeat=h):
            counts.update(edges_of_cycle([transform(w, axes, maps) for w in C]))
            seen += 1
    assert seen == factorial(h) * len(full_group)**h
    assert set(counts) == edges
    assert all(counts[e] * len(edges) == seen * len(C) for e in edges)
    assert all(Fraction(len(edges), seen * len(C)) * counts[e] == 1 for e in edges)
    return (components, h, len(edges), seen)


def verify_mixed_arithmetic():
    """Bound checks for many ratios, with literal cycles on a smaller grid."""
    total, literal, unequal_mix = 0, 0, 0
    for a in range(2, 51):
        for b in range(a, 251):
            pairs = mixed_lengths(a, b)
            rhos = []
            for K, L in pairs:
                mass = Fraction(K, 2 * b) + Fraction(K + L, a + b) + Fraction(L, 2 * a)
                assert mass >= TARGET and 2 * a * L >= b * K
                assert Fraction(2 * (K + L)) <= 2 * (2 * a) * mass
                rhos.append(Fraction(a * L, b * K))
                if a <= 8 and b <= 16:
                    C = top_two_axes_mixed(a, b, K, L)
                    assert check_cycle(C, a, b) == mass
                    assert Counter(min(level(x, a), level(y, a))
                                   for x, y in edges_of_cycle(C)) == {1: 2 * K, 0: 2 * L}
                    literal += 1
            low, high = rhos
            assert low <= 1 <= high and high > low
            theta = (high - 1) / (high - low)
            assert 0 <= theta <= 1 and theta * low + (1 - theta) * high == 1
            unequal_mix += 0 < theta < 1
            total += 1
    return total, literal, unequal_mix


def verify_projective_plane(q):
    """C4-free even host: product-cell method fails, but p_1=0 by flags."""
    assert q in (3, 5, 7)  # prime moduli for this finite check

    def norm(w):
        i = next(i for i, x in enumerate(w) if x % q)
        inv = pow(w[i] % q, -1, q)
        return tuple((x * inv) % q for x in w)

    points = sorted({norm(w) for w in product(range(q), repeat=3) if any(w)})
    N = q * q + q + 1
    assert len(points) == N
    # A line is represented by a normalized normal vector.
    flags = {(p, ell) for p in points for ell in points
             if sum(x * y for x, y in zip(p, ell)) % q == 0}
    assert len(flags) == (q + 1) * N
    adjpoint = {p: {ell for x, ell in flags if x == p} for p in points}
    assert all(len(adjpoint[p]) == q + 1 for p in points)
    assert all(len(adjpoint[x] & adjpoint[y]) == 1 for x, y in combinations(points, 2))

    def shear(flag, i, j):
        pp, ll = flag
        p, ell = list(pp), list(ll)
        p[i] = (p[i] + p[j]) % q
        ell[j] = (ell[j] - ell[i]) % q  # inverse transpose
        return norm(p), norm(ell)

    seen = {min(flags)}
    queue = deque(seen)
    while queue:
        flag = queue.popleft()
        for i in range(3):
            for j in range(3):
                if i != j:
                    image = shear(flag, i, j)
                    assert image in flags
                    if image not in seen:
                        seen.add(image)
                        queue.append(image)
    assert seen == flags  # explicit flag transitivity

    P = {(0, p) for p in points}
    L = {(1, ell) for ell in points}
    graph = {v: [] for v in P | L}
    for p, ell in flags:
        x, y = (0, p), (1, ell)
        graph[x].append(y)
        graph[y].append(x)
    for v in graph:
        graph[v].sort()
        assert len(graph[v]) == q + 1 and len(graph[v]) % 2 == 0
    start, target = min(P), q + 2

    def search(path, used):
        u = path[-1]
        if len(path) >= target and start in graph[u]:
            return path
        if len(path) > 2 * target:
            return None
        for v in graph[u]:
            if v not in used:
                result = search(path + [v], used | {v})
                if result is not None:
                    return result
        return None

    C = search([start], {start})
    assert C is not None and len(C) == len(set(C))
    assert all(y in graph[x] for x, y in zip(C, C[1:] + C[:1]))
    assert Fraction(len(C), q + 1) > 1
    return q, len(graph), len(flags), len(C), Fraction(len(C), q + 1)


def main():
    out = []
    for h, a, b in ((2, 1, 2), (2, 2, 3), (3, 2, 2), (3, 2, 3),
                    (4, 1, 3), (4, 2, 2), (5, 1, 2)):
        out.append(((h, a, b), verify_full_orbit(h, a, b)))
    print('Exact full group-orbit edge loads (h,a,b)->(edges, group order, orbit types):', out)
    C4 = (2, 2, {(x, 2 + y) for x in range(2) for y in range(2)}, [])
    C6, A, P = cycle_six_factor(), incidence_factor(4), prism_incidence_factor()
    generic = [
        ('nontransitive, two factors', [A, P]),
        ('nontransitive, three unequal factors', [A, P, disjoint_factor(A, A)]),
        ('C4, C6, and disconnected C4+C6', [C4, C6, disjoint_factor(C4, C6)]),
        ('three different disjoint-star factors', [disjoint_stars_factor(i, 2) for i in (1, 2, 3)]),
    ]
    print('Exact local-embedding loads, no transitivity assumption:')
    for name, factors in generic:
        print(' ', name, verify_biregular_product(factors))
    factories = (('C6', cycle_six_factor), ('subdivided K4', lambda: incidence_factor(4)),
                 ('Heawood', heawood_factor), ('two disjoint 2-stars',
                                               lambda: disjoint_stars_factor(2, 2)))
    noncomplete = [((name, h), verify_incomplete_factor(factory(), h))
                   for name, factory in factories for h in (2, 3)]
    print('Non-complete/disconnected factor orbits:')
    for item in noncomplete:
        print(' ', item)
    print('Disconnected matching Gray-cycle orbits:',
          [verify_matching_factor(2, h) for h in (2, 3, 4)])
    print('Two-factor mixed-ratio tests (parameter pairs, literal cycles, nontrivial mixtures):',
          verify_mixed_arithmetic())
    tests = 0
    for h in range(2, 9):
        for a, b in ((1, 2), (1, 3), (2, 2), (2, 3), (3, 4), (4, 5)):
            top = top_cycle(h, a, b)
            assert check_harmonic_ratio(top, a, b) >= TARGET
            counts = Counter(min(level(u, a), level(v, a)) for u, v in edges_of_cycle(top))
            assert counts == {h - 1: 2 * a, h - 2: 2 * (h - 1) * b}
            for r in range(h - 2):
                A, A2, B = layer_A(h, a, b, r), layer_A_twice(h, a, b, r), layer_B(h, a, b, r)
                assert check_harmonic_ratio(A, a, b) > 0 and check_harmonic_ratio(B, a, b) > 0
                assert check_harmonic_ratio(A2, a, b) > 0
                assert check_harmonic_ratio(A2 if len(A2) >= len(B) else B, a, b) >= TARGET
                if a == 1:
                    assert check_cycle(A if len(A) >= len(B) else B, a, b) >= STAR_AUX
                tests += 1
    print('Literal representative cycles checked:', tests, 'top-cycle families checked:', 7 * 6)
    star_cases, near = verify_inequalities()
    print('Earlier star harmonic bound:', star_cases, 'integer parameter cases; near-minimum mass', near)
    print('All heavy Hamilton-subcube support tests:')
    for c in (Fraction(1), TARGET):
        print(' c=', c, verify_support_example(c))
    print('Literal global integral switch (cycles, covered, residual, minimum W):',
          verify_literal_integral())
    print('Fully vertex-overlapping product cells and transfer checks:',
          verify_overlapping_star_squares())
    print('Mixed-parity overlapping-cell transfer comparisons:', verify_seeded_overlap_transfer())
    print('C4-free even projective incidence graphs (q,n,m,long cycle,W):',
          [verify_projective_plane(q) for q in (3, 5, 7)])
    print('Dense 2-cell even overlap (n0, shared, n, m, cycles, residual, min W):',
          verify_dense_overlap())
    two_star = [verify_two_star_exact(b) for b in range(1, 21)]
    print('Exact 2-heavy integral optima for two-star products: cases', len(two_star),
          'samples', two_star[:4], two_star[-2:])
    print('High-degree 4-heavy integral switches (n, m, cycles, residual, min W):',
          [((h, b), verify_large_star_integral(h, b)) for h, b in ((2, 4), (3, 9), (4, 17))])
    integral_cases = 0
    for h in range(2, 251):
        for b in (h * h, h * h + 1, 2 * h * h + 1):
            n, hp = (b + 1)**h, 2 * (h // 2)
            R = h * b * (b + 1)**(h - 1) - hp * b**(h - 1) * (b - b % 2)
            assert 0 <= R <= 2 * n and 2 * b >= 4 * h
            if h % 2 == 0:
                assert R <= n
            integral_cases += 1
    print('High-degree integral bound exact-arithmetic cases:', integral_cases)
    print('Extreme even-star family exact-rational arithmetic cases:', verify_asymptotic_arithmetic())
    print('All product, original-mass, full-orbit, fixed-support and unrestricted checks passed.')


if __name__ == '__main__':
    main()
