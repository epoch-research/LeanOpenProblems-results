#!/usr/bin/env python3
"""Exact standard-library checks for Amplification184Research.md.

All listed partitions are checked as sets of actual edges; no solver status,
floating-point tolerance, or unverified greedy lower bound is used.  The
infinite statements in the note have mathematical proofs.
"""
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt
from random import Random


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def path_edges(path):
    return [edge(u, v) for u, v in zip(path, path[1:])]


def cycle_edges(c):
    assert len(c) >= 3 and len(set(c)) == len(c)
    return path_edges(c) + [edge(c[-1], c[0])]


def adjacencies(vertices, edges):
    out = {v: set() for v in vertices}
    for u, v in edges:
        out[u].add(v)
        out[v].add(u)
    return out


def components(vertices, edges):
    adj = adjacencies(vertices, edges)
    unseen = set(vertices)
    result = []
    while unseen:
        s = unseen.pop()
        comp, stack = {s}, [s]
        while stack:
            for w in adj[stack.pop()] & unseen:
                unseen.remove(w)
                comp.add(w)
                stack.append(w)
        result.append(comp)
    return result


def hamilton_cycles(vertices, edges):
    """Exhaust all undirected Hamilton cycles, rooted and direction-normalized."""
    vertices = set(vertices)
    adj = adjacencies(vertices, edges)
    root = min(vertices)

    def dfs(path, seen):
        if len(path) == len(vertices):
            if root in adj[path[-1]] and path[1] < path[-1]:
                yield tuple(path)
            return
        for w in sorted(adj[path[-1]] - seen):
            yield from dfs(path + [w], seen | {w})

    yield from dfs([root], {root})


# Vertex j of the line graph L(Petersen) represents P_EDGE_OF[j].
P_EDGE_OF = {
    0: (6, 8), 1: (6, 9), 2: (0, 4), 3: (3, 4), 4: (0, 5),
    5: (7, 9), 6: (2, 7), 7: (3, 8), 8: (1, 6), 9: (5, 8),
    10: (1, 2), 11: (5, 7), 12: (4, 9), 13: (2, 3), 14: (0, 1),
}
P_EDGES = {edge(i, (i + 1) % 5) for i in range(5)}
P_EDGES |= {edge(i, i + 5) for i in range(5)}
P_EDGES |= {edge(5 + i, 5 + (i + 2) % 5) for i in range(5)}
H_VERTICES = set(range(15))
H_EDGES = {edge(u, v) for u, v in combinations(range(15), 2)
           if set(P_EDGE_OF[u]) & set(P_EDGE_OF[v])}
F_VERTICES = set(range(1, 15))
F_EDGES = {e for e in H_EDGES if 0 not in e}
LEFT, RIGHT = (1, 8), (7, 9)
PATHS = [
    (1, 5, 12, 3, 2, 14, 8, 10, 13, 6, 11, 4, 9, 7),
    (1, 8, 10, 14, 2, 12, 3, 7, 13, 6, 5, 11, 4, 9),
    (1, 8, 14, 10, 6, 5, 11, 9, 4, 2, 12, 3, 13, 7),
    (1, 12, 5, 11, 6, 10, 8, 14, 4, 2, 3, 13, 7, 9),
    (8, 1, 5, 12, 2, 14, 4, 9, 11, 6, 10, 13, 3, 7),
    (8, 1, 12, 5, 6, 10, 13, 7, 3, 2, 14, 4, 11, 9),
    (8, 10, 14, 4, 2, 12, 1, 5, 11, 6, 13, 3, 7, 9),
    (8, 14, 10, 13, 6, 5, 1, 12, 3, 2, 4, 11, 9, 7),
]
Q0 = (8, 1, 12, 2, 4, 14, 10, 6, 5, 11, 9)
TRIANGLE = (3, 7, 13)
BY_PAIR = defaultdict(list)
for p in PATHS:
    BY_PAIR[p[0], p[-1]].append(p)


def verify_gadget():
    assert {edge(*e) for e in P_EDGE_OF.values()} == P_EDGES
    assert len(P_EDGES) == 15 and len(H_EDGES) == 30 and len(F_EDGES) == 26
    assert all(len(a) == 4 for a in adjacencies(H_VERTICES, H_EDGES).values())
    assert not list(hamilton_cycles(range(10), P_EDGES))
    hs = list(hamilton_cycles(H_VERTICES, H_EDGES))
    assert len(hs) == 160
    assert all(len(components(H_VERTICES, H_EDGES - set(cycle_edges(c)))) > 1
               for c in hs)
    fs = list(hamilton_cycles(F_VERTICES, F_EDGES))
    assert len(fs) == 52
    qualifying = 0
    for c in fs:
        rest = F_EDGES - set(cycle_edges(c))
        deg = Counter(v for e in rest for v in e)
        comps = components(F_VERTICES, rest)
        if (len(comps) == 2 and all(deg[v] in (1, 2) for v in F_VERTICES)
                and all(sum(deg[v] == 1 for v in z) == 2 for z in comps)):
            ends = {frozenset(v for v in z if deg[v] == 1) for z in comps}
            assert ends == {frozenset(LEFT), frozenset(RIGHT)}
            qualifying += 1
    assert qualifying == 32
    assert set(BY_PAIR) == set(product(LEFT, RIGHT))
    assert all(len(v) == 2 for v in BY_PAIR.values())
    assert all(set(p) == F_VERTICES and len(p) == 14 for p in PATHS)
    assert all(set(path_edges(p)) <= F_EDGES for p in PATHS)
    assert Counter(e for p in PATHS for e in path_edges(p)) == {e: 4 for e in F_EDGES}
    hc = [(0,) + p for p in PATHS]
    assert Counter(e for c in hc for e in cycle_edges(c)) == {e: 4 for e in H_EDGES}
    cycles = [(0,) + PATHS[0], (0,) + Q0, TRIANGLE]
    assert Counter(e for c in cycles for e in cycle_edges(c)) == {e: 1 for e in H_EDGES}
    print('Petersen: 0 Hamilton; L(P): 160 Hamilton, no Hamilton complement; '
          'F: 52 Hamilton, 32 path complements, all correctly paired.')
    print('Checked 8 half-cover Hamilton cycles and a 3-cycle partition of L(P).')


def ring(k):
    assert k >= 3
    verts = set(range(14 * k))
    eds = {edge(14 * i + u - 1, 14 * i + v - 1)
           for i in range(k) for u, v in F_EDGES}
    eds |= {edge(14 * i + u - 1, 14 * ((i + 1) % k) + v - 1)
            for i in range(k) for u, v in zip(RIGHT, LEFT)}
    assert len(eds) == 28 * k
    assert all(len(z) == 4 for z in adjacencies(verts, eds).values())
    return verts, eds


# A fixed proper four-coloring of R_k, arranged by its ordered F blocks.
COLOR_A = (0, 1, 2, 4, 1, 0, 0, 1, 1, 2, 2, 4, 1, 0)
COLOR_B = (1, 0, 1, 1, 0, 1, 0, 0, 2, 2, 4, 2, 4, 4)
COLOR_C = (1, 0, 1, 1, 0, 1, 2, 0, 0, 2, 2, 2, 0, 4)


def ring_four_coloring(k):
    assert k >= 3
    return list(COLOR_A + COLOR_B * (k - 2) + COLOR_C)


def verify_ring_coloring():
    # Check each local block and all connector types, proving the pattern for
    # every k >= 3 rather than inferring it from finitely many rings.
    for c in (COLOR_A, COLOR_B, COLOR_C):
        assert all(c[u - 1] != c[v - 1] for u, v in F_EDGES)
    for a, b in ((COLOR_A, COLOR_B), (COLOR_B, COLOR_B),
                 (COLOR_B, COLOR_C), (COLOR_C, COLOR_A)):
        assert all(a[u - 1] != b[v - 1] for u, v in zip(RIGHT, LEFT))
    for k in range(3, 21):
        vertices, edges = ring(k)
        c = ring_four_coloring(k)
        assert len(c) == len(vertices) and set(c) == {0, 1, 2, 4}
        assert all(c[u] != c[v] for u, v in edges)
        assert c == proper_five_coloring(len(vertices), edges)
        expected = {(0, 1): 7*k + 5, (0, 2): 5*k + 3,
                    (0, 4): 4*k - 4, (1, 2): 4*k + 4,
                    (1, 4): 5*k - 5, (2, 4): 3*k - 3}
        got = Counter(tuple(sorted((c[u], c[v]))) for u, v in edges)
        assert got == expected
    print('Four-color ring pattern and color-pair edge counts verified.')


def verify_ring(k, check_fraction=True):
    verts, eds = ring(k)
    def lift(i, v):
        return 14 * i + v - 1
    a = [lift(i, v) for i in range(k) for v in PATHS[0]]
    b = [lift(i, v) for i in range(k) for v in Q0]
    cs = [a, b] + [[lift(i, v) for v in TRIANGLE] for i in range(k)]
    assert len(cs) == k + 2
    assert Counter(e for c in cs for e in cycle_edges(c)) == {e: 1 for e in eds}
    if check_fraction:
        # Exhaust all connector and local choice states for the selected k.
        cnt, samples = Counter(), 0
        for states in product((0, 1), repeat=k):
            for choices in product((0, 1), repeat=k):
                c = []
                for i in range(k):
                    pair = LEFT[states[(i - 1) % k]], RIGHT[states[i]]
                    c.extend(lift(i, v) for v in BY_PAIR[pair][choices[i]])
                assert len(c) == len(verts) and set(c) == verts
                cnt.update(cycle_edges(c))
                samples += 1
        assert cnt == {e: samples // 2 for e in eds}
    return verts, eds


# CP-SAT found this disjoint permuted copy and four Hamilton cycles.  They are
# verified directly here, without importing CP-SAT or trusting solver status.
OVERLAY_PERM = [
    6, 11, 38, 15, 32, 25, 26, 19, 12, 29, 31, 30, 7, 33,
    0, 17, 14, 9, 24, 35, 3, 8, 28, 20, 40, 5, 4, 39,
    36, 34, 13, 1, 23, 10, 27, 21, 22, 16, 41, 2, 18, 37,
]
OVERLAY_CYCLES = [
    [0, 7, 13, 1, 11, 2, 12, 6, 27, 22, 41, 35, 37, 34, 40, 9,
     5, 14, 25, 31, 36, 38, 33, 29, 30, 32, 39, 28, 21, 16, 15,
     17, 24, 18, 19, 23, 26, 20, 8, 3, 10, 4],
    [0, 11, 4, 3, 13, 9, 7, 26, 19, 24, 22, 1, 2, 6, 8, 39,
     29, 31, 12, 15, 25, 18, 16, 20, 28, 35, 40, 33, 32, 38,
     30, 34, 36, 23, 27, 17, 14, 21, 37, 41, 10, 5],
    [0, 24, 35, 22, 20, 4, 14, 6, 19, 29, 41, 31, 38, 26, 16,
     10, 18, 13, 27, 21, 23, 2, 34, 1, 3, 36, 7, 25, 32, 28,
     40, 37, 33, 15, 11, 30, 39, 9, 17, 5, 12, 8],
    [0, 26, 12, 9, 28, 3, 14, 18, 27, 15, 31, 32, 6, 30, 40,
     24, 5, 4, 35, 20, 39, 17, 22, 19, 33, 11, 38, 7, 29, 25,
     16, 37, 1, 41, 23, 10, 8, 21, 36, 2, 13, 34],
]


def verify_two_copy_overlay():
    verts, a = ring(3)
    assert set(OVERLAY_PERM) == verts
    b = {edge(OVERLAY_PERM[u], OVERLAY_PERM[v]) for u, v in a}
    assert not (a & b) and len(a) == len(b) == 84
    all_e = a | b
    assert all(len(z) == 8 for z in adjacencies(verts, all_e).values())
    assert all(set(c) == verts and len(c) == 42 for c in OVERLAY_CYCLES)
    assert Counter(e for c in OVERLAY_CYCLES for e in cycle_edges(c)) == {e: 1 for e in all_e}
    counts = [(len(set(cycle_edges(c)) & a), len(set(cycle_edges(c)) & b))
              for c in OVERLAY_CYCLES]
    assert counts == [(30, 12), (28, 14), (16, 26), (10, 32)]
    cuts = []
    for p in (list(range(42)), OVERLAY_PERM):
        for i in range(3):
            s = set(p[14 * i:14 * (i + 1)])
            cuts.append(sum((u in s) != (v in s) for u, v in all_e))
    assert cuts == [50, 48, 46, 42, 44, 46]
    print('42-vertex overlay: two edge-disjoint R_3 copies, exact tau=4; '
          f'block cuts {cuts}.')


# CP-SAT difference-label certificate for R_3 (the solver is not needed below).
LABELS_173 = [
    0, 172, 168, 100, 1, 90, 35, 105, 41, 51, 171, 116, 145, 86,
    115, 170, 72, 155, 161, 88, 2, 82, 7, 60, 148, 6, 10, 143,
    47, 141, 56, 125, 45, 122, 104, 129, 135, 146, 169, 121, 93, 167,
]


def difference(x, y, p):
    return min((x - y) % p, (y - x) % p)


def verify_173():
    verts, e = ring(3)
    p = 173
    assert len(set(LABELS_173)) == len(verts) and all(0 <= x < p for x in LABELS_173)
    d = [difference(LABELS_173[u], LABELS_173[v], p) for u, v in e]
    assert len(set(d)) == 84
    assert set(range(1, 87)) - set(d) == {36, 67}
    global_edges = Counter(edge((LABELS_173[u] + t) % p, (LABELS_173[v] + t) % p)
                           for t in range(p) for u, v in e)
    assert len(global_edges) == 84 * p and set(global_edges.values()) == {1}
    assert all(len(a) == 168 for a in adjacencies(range(p), global_edges).values())
    step_cycles = []
    for a in sorted(d):
        assert gcd(a, p) == 1
        c = [(j * a) % p for j in range(p)]
        assert len(set(c)) == p
        step_cycles.append(c)
    assert Counter(z for c in step_cycles for z in cycle_edges(c)) == global_edges
    for t in range(p):
        cd = Counter(difference((LABELS_173[u] + t) % p, (LABELS_173[v] + t) % p, p)
                     for u, v in e)
        assert cd == {a: 1 for a in d}
    cuts, induced = [], []
    for i in range(3):
        s = set(LABELS_173[14 * i:14 * (i + 1)])
        cuts.append(sum((u in s) != (v in s) for u, v in global_edges))
        induced.append(sum(u in s and v in s for u, v in global_edges))
    assert cuts == [2174, 2174, 2172] and induced == [89, 89, 90]
    print('173-vertex cyclic overlay: 173 R_3 copies; exact tau=84; '
          f'missing differences 36,67; block cuts {cuts}.')


def is_prime(x):
    return x >= 2 and all(x % d for d in range(2, isqrt(x) + 1))


def next_prime(x):
    while not is_prime(x):
        x += 1
    return x


def sidon_labels(h):
    q = next_prime(max(3, h))
    a = [2 * q * i + (i * i % q) for i in range(h)]
    assert len(set(a)) == h
    diffs = [a[j] - a[i] for i in range(h) for j in range(i + 1, h)]
    assert min(diffs) > 0 and len(set(diffs)) == h * (h - 1) // 2
    return q, a


def canon(x, p):
    x %= p
    return min(x, p - x)


def scale_pack(differences, p, r):
    assert is_prime(p)
    m = len(differences)
    assert len(set(differences)) == m and 0 not in differences
    assert r <= ((p - 1) // 2) // (m * m)
    inverses = [pow(d, -1, p) for d in differences]
    forbidden, result = set(), []
    for _ in range(r):
        a = next(x for x in range(1, (p + 1) // 2) if x not in forbidden)
        result.append(a)
        forbidden.update(canon(a * x * y, p) for x in differences for y in inverses)
    sets = [{canon(a * d, p) for d in differences} for a in result]
    assert all(len(s) == m for s in sets)
    assert len(set().union(*sets)) == m * r
    return result


def verify_sidon_and_scaling():
    for k in (3, 4, 5, 8, 10):
        verts, e = ring(k)
        h = len(verts)
        q, a = sidon_labels(h)
        b = max(a)
        p = next_prime(2 * b + 1)
        assert 4 * h * (h - 1) < p < 16 * h * h
        ds = [difference(a[u], a[v], p) for u, v in e]
        assert len(set(ds)) == len(e) == 28 * k
        assert all(gcd(d, p) == 1 for d in ds)
        print(f'Sidon ring k={k}: q={q}, p={p}, {p} copies, '
              f'local sum={p * (k + 2)}, exact global tau={28 * k}.')
    # Exhaust all translated edges in the k=3 prime-order overlay.  Represent
    # each edge uniquely by (its difference class, start of the +d arc).
    verts, e = ring(3)
    _, a = sidon_labels(len(verts))
    p = next_prime(2 * max(a) + 1)
    ds = sorted(abs(a[u] - a[v]) for u, v in e)
    index = {d: i for i, d in enumerate(ds)}
    seen = bytearray(len(ds) * p)
    for u, v in e:
        d = abs(a[u] - a[v])
        start = min(a[u], a[v])
        base = index[d] * p
        for t in range(p):
            pos = base + (start + t) % p
            assert not seen[pos]
            seen[pos] = 1
    assert sum(seen) == p * len(e) and all(seen)
    # Two scaled classes, using exactly the theorem's safe packing threshold.
    p = 30011
    r = ((p - 1) // 2) // (len(e) ** 2)
    assert r == 2
    ds = sorted(difference(a[u], a[v], p) for u, v in e)
    assert len(set(ds)) == len(e)
    scales = scale_pack(ds, p, r)
    print(f'Scaling test: p={p}, scales={scales}, {p*r} disjoint copies, '
          f'{len(e)*r} Hamilton cycles (exact optimum).')


def verify_cut_budget():
    # Exhaust all G and connected edge-subgraphs H on up to five vertices.
    total = 0
    for n in range(2, 6):
        possible = list(combinations(range(n), 2))
        for gm in range(1 << len(possible)):
            gedges = {e for i, e in enumerate(possible) if gm >> i & 1}
            gd = Counter(v for e in gedges for v in e)
            gs = list(gedges)
            for hm in range(1, 1 << len(gs)):
                he = {e for i, e in enumerate(gs) if hm >> i & 1}
                sv = {v for e in he for v in e}
                if len(components(sv, he)) != 1:
                    continue
                hd = Counter(v for e in he for v in e)
                h, m, delta = len(sv), len(he), max(hd.values())
                b = sum((u in sv) != (v in sv) for u, v in gedges)
                lhs = sum((Fraction(hd[v], gd[v]) for v in sv), Fraction())
                sharp = Fraction((2 * m) ** 2, 2 * m * (h - 1) + delta * b)
                simple = Fraction(4 * m, 2 * (h - 1) + b)
                uniform = Fraction(4, b + 2)
                assert lhs >= sharp >= simple >= uniform
                total += 1
    assert Fraction(52 ** 2, 52 * 13 + 4 * 4) == Fraction(676, 173)
    # Equality in the uniform b=4 bound: six edge-gadgets in K4.
    assert 6 * Fraction(4, 2 + 4) == 4
    print(f'Cut-budget inequality checked for {total} connected subgraphs '
          'of all graphs on 2..5 vertices; K4 attains equality.')


def proper_five_coloring(n, edges):
    assert n >= 4
    palette = [0, 1, 2, 4, 3]
    color = [0, 1, 2, 4] + [None] * (n - 4)
    for v in range(4, n):
        used = {color[u if w == v else w] for u, w in edges if v in (u, w)}
        color[v] = next(c for c in palette if c not in used)
    assert all(color[u] != color[v] for u, v in edges)
    assert set((0, 1, 2, 4)) <= set(color)
    return color


def bipartite_four_matchings(color, edges, ca, cb):
    """Regularize the bipartite graph, then take four perfect matchings."""
    left = [v for v, c in enumerate(color) if c == ca]
    right = [v for v, c in enumerate(color) if c == cb]
    ll, rr = {v: i for i, v in enumerate(left)}, {v: i for i, v in enumerate(right)}
    size = max(len(left), len(right))
    original = set()
    for u, v in edges:
        if color[u] == ca and color[v] == cb:
            original.add((ll[u], rr[v]))
        elif color[v] == ca and color[u] == cb:
            original.add((ll[v], rr[u]))
    cnt = Counter(original)
    dl = [4] * size
    dr = [4] * size
    for i, j in original:
        dl[i] -= 1
        dr[j] -= 1
    assert min(dl + dr) >= 0
    i = j = 0
    while True:
        while i < size and not dl[i]:
            i += 1
        while j < size and not dr[j]:
            j += 1
        if i == size or j == size:
            assert i == j == size
            break
        x = min(dl[i], dr[j])
        cnt[i, j] += x
        dl[i] -= x
        dr[j] -= x
    remaining = set(original)
    groups = []
    for _ in range(4):
        support = [[j for j in range(size) if cnt[i, j] > 0] for i in range(size)]
        mr = [-1] * size
        def augment(i, seen):
            for j in support[i]:
                if j in seen:
                    continue
                seen.add(j)
                if mr[j] == -1 or augment(mr[j], seen):
                    mr[j] = i
                    return True
            return False
        assert all(augment(i, set()) for i in range(size))
        group = []
        for j, i in enumerate(mr):
            assert i >= 0 and cnt[i, j] > 0
            cnt[i, j] -= 1
            if (i, j) in remaining:
                remaining.remove((i, j))
                group.append(edge(left[i], right[j]))
        if group:
            assert len({v for e in group for v in e}) == 2 * len(group)
            groups.append(group)
    assert not remaining and not any(cnt.values())
    return groups


def grid_torus_cycles(base):
    """Two edge-disjoint Hamilton cycles in C_even x C4, by the note's weave."""
    l = len(base)
    assert l >= 4 and l % 2 == 0 and len(set(base)) == l
    shift = (max(base) + 1).bit_length() - 1
    assert set(base) == set(range(1 << shift)) and l == 1 << shift
    gray = (0, 1, 3, 2)
    def vertex(i, j):
        return base[i % l] | (gray[j % 4] << shift)
    red, blue = [], []
    for r in range(l // 2):
        x = 2 * r
        red += [vertex(x, 0), vertex(x+1, 0), vertex(x+1, 3),
                vertex(x+2, 3), vertex(x+2, 2), vertex(x+3, 2),
                vertex(x+3, 1), vertex(x+2, 1)]
        blue += [vertex(x, 0), vertex(x, 3), vertex(x+1, 3),
                 vertex(x+1, 2), vertex(x+2, 2), vertex(x+2, 1),
                 vertex(x+1, 1), vertex(x+1, 0)]
    assert len(red) == len(blue) == 4 * l
    return red, blue


def even_cube_cycles(t):
    assert t >= 2 and t % 2 == 0
    if t == 2:
        return [[0, 1, 3, 2]]
    old = even_cube_cycles(t - 2)
    red, blue = grid_torus_cycles(old[0])
    layers = [0, 1, 2, 3]
    result = [red, blue]
    for c in old[1:]:
        result.extend([[v | (j << (t - 2)) for v in c] for j in layers])
    assert len(result) == (2 ** t + 8) // 12
    assert len(result[0]) == 2 ** t
    return result


# A finite Q_6 Hamilton-decomposition certificate.  Found by CP-SAT and
# independently checked below; the verifier does not import a solver.
Q6_HAMILTON = [
    [0, 1, 3, 7, 15, 11, 10, 8, 9, 13, 5, 37, 39, 35, 43, 47,
     63, 55, 53, 61, 45, 41, 33, 32, 40, 42, 58, 56, 57, 59, 51, 49,
     17, 25, 29, 21, 23, 31, 27, 19, 18, 16, 24, 26, 30, 14, 6, 22,
     54, 38, 46, 62, 60, 44, 12, 28, 20, 4, 36, 52, 48, 50, 34, 2],
    [0, 4, 6, 38, 34, 32, 36, 44, 45, 13, 12, 14, 46, 42, 10, 2,
     3, 19, 51, 35, 33, 37, 53, 21, 17, 16, 48, 49, 57, 41, 9, 1,
     5, 7, 23, 55, 39, 47, 15, 31, 63, 61, 29, 28, 60, 52, 20, 22,
     30, 62, 54, 50, 18, 26, 58, 59, 43, 11, 27, 25, 24, 56, 40, 8],
    [0, 16, 20, 21, 5, 4, 12, 8, 24, 28, 30, 31, 29, 13, 15, 14,
     10, 26, 27, 59, 63, 62, 58, 50, 51, 55, 54, 52, 53, 49, 33, 1,
     17, 19, 23, 22, 18, 2, 6, 7, 39, 38, 36, 37, 45, 47, 46, 44,
     40, 41, 43, 42, 34, 35, 3, 11, 9, 25, 57, 61, 60, 56, 48, 32],
]


def hamilton_cube_cycles(t):
    """Materialized Hamilton decompositions used by the finite tests."""
    assert t in (2, 4, 6)
    return Q6_HAMILTON if t == 6 else even_cube_cycles(t)


# Checked finite Hamilton decompositions of C_p^t.  Vertices are encoded in
# base p, with the first coordinate as the least significant digit.
ODD_TORUS_HAMILTON = {
    (3, 2): [
        [0, 3, 5, 8, 6, 7, 4, 1, 2],
        [0, 6, 3, 4, 5, 2, 8, 7, 1],
    ],
    (3, 3): [
        [0, 18, 24, 25, 16, 10, 1, 19, 22, 4, 13, 12, 3, 21, 23,
         5, 14, 17, 11, 2, 20, 26, 8, 7, 6, 15, 9],
        [0, 3, 5, 8, 2, 1, 4, 7, 25, 22, 21, 18, 20, 19, 10, 13,
         16, 17, 15, 12, 9, 11, 14, 23, 26, 24, 6],
        [0, 2, 5, 4, 3, 6, 8, 17, 26, 25, 19, 18, 9, 10, 11, 20,
         23, 22, 13, 14, 12, 21, 24, 15, 16, 7, 1],
    ],
    (5, 2): [
        [0, 4, 3, 2, 7, 8, 9, 5, 10, 14, 13, 18, 23, 22, 21,
         20, 24, 19, 15, 16, 17, 12, 11, 6, 1],
        [0, 20, 15, 10, 11, 16, 21, 1, 2, 22, 17, 18, 19, 14,
         9, 4, 24, 23, 3, 8, 13, 12, 7, 6, 5],
    ],
    (7, 2): [
        [0, 7, 8, 15, 22, 29, 36, 37, 38, 31, 30, 23, 24, 25, 32,
         39, 46, 47, 40, 33, 26, 19, 18, 17, 16, 9, 10, 11, 12, 13,
         20, 14, 21, 27, 34, 28, 35, 41, 48, 6, 5, 4, 3, 45, 44, 2,
         1, 43, 42],
        [0, 6, 13, 7, 14, 15, 16, 23, 22, 21, 28, 29, 30, 37, 44,
         43, 36, 35, 42, 48, 47, 5, 12, 19, 20, 27, 26, 25, 18, 11,
         4, 46, 45, 38, 39, 40, 41, 34, 33, 32, 31, 24, 17, 10, 3,
         2, 9, 8, 1],
    ],
}


def cube_pieces(t):
    """Return cycles as lists, and edges as 2-lists."""
    if t == 1:
        return [[0, 1]]
    if t % 2 == 0:
        return even_cube_cycles(t)
    prev = even_cube_cycles(t - 1)
    return prev + [[v | (1 << (t - 1)) for v in c] for c in prev] + [
        [v, v | (1 << (t - 1))] for v in range(1 << (t - 1))]


def piece_edges(piece):
    return [edge(*piece)] if len(piece) == 2 else cycle_edges(piece)


def verify_cubes():
    for t in range(1, 10):
        pieces = cube_pieces(t)
        expected = {edge(v, v ^ (1 << j)) for v in range(1 << t) for j in range(t)}
        assert Counter(e for z in pieces for e in piece_edges(z)) == {e: 1 for e in expected}
        assert 4 * len(pieces) <= 3 * (1 << t)
        if t % 2 == 0:
            assert len(pieces) == ((1 << t) + 8) // 12
            assert len(pieces[0]) == 1 << t
    for t in (2, 4, 6):
        cs = hamilton_cube_cycles(t)
        expected = {edge(v, v ^ (1 << j)) for v in range(1 << t) for j in range(t)}
        assert len(cs) == t // 2 and all(set(c) == set(range(1 << t)) for c in cs)
        assert Counter(e for c in cs for e in cycle_edges(c)) == {e: 1 for e in expected}
    print('Explicit cube partitions checked in dimensions 1..9; Hamilton '
          'decompositions checked in dimensions 2, 4, 6.')


def linear_image(v, colors):
    image = 0
    while v:
        bit = v & -v
        image ^= colors[bit.bit_length() - 1]
        v ^= bit
    return image


def xor_span(gens):
    s = [0]
    for g in gens:
        s += [x ^ g for x in s]
    assert len(set(s)) == len(s)
    return s


def verify_binary_ring_symbolic():
    for k in (3, 4, 5):
        verts, eds = ring(k)
        n = len(verts)
        colors = ring_four_coloring(k)
        used = sorted(set(colors))
        groups = []
        for a, b in combinations(used, 2):
            groups.extend((a, b, g) for g in bipartite_four_matchings(colors, eds, a, b))
        assert Counter(e for _, _, group in groups for e in group) == {e: 1 for e in eds}
        reps = {c: colors.index(c) for c in used}
        for ca, cb, group in groups:
            def voltage(e):
                u, v = e
                assert {colors[u], colors[v]} == {ca, cb}
                return (1 << u) ^ (1 << v) ^ (1 << reps[ca]) ^ (1 << reps[cb])
            vs = list(map(voltage, group))
            assert all(linear_image(v, colors) == 0 for v in vs)
            w = [v ^ vs[0] for v in vs[1:]]
            assert len(xor_span(w)) == 1 << (len(group) - 1)
        assert len(groups) <= 4 * len(used) * (len(used) - 1) // 2
        print(f'Binary ring k={k}: h={n}, q={len(used)}, {len(groups)} matching '
              f'classes, sizes={[len(g) for _, _, g in groups]}; '
              'all voltage differences independent.')


def even_edges_to_cycles(edges):
    adj = defaultdict(set)
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    assert all(len(a) % 2 == 0 for a in adj.values())
    cycles = []
    while True:
        start = next((v for v, a in adj.items() if a), None)
        if start is None:
            break
        path, positions = [start], {start: 0}
        while True:
            v = path[-1]
            prev = path[-2] if len(path) > 1 else None
            nxt = next(w for w in adj[v] if w != prev)
            if nxt in positions:
                cycle = path[positions[nxt]:]
                assert len(cycle) >= 3
                for a, b in cycle_edges(cycle):
                    adj[a].remove(b)
                    adj[b].remove(a)
                cycles.append(cycle)
                break
            positions[nxt] = len(path)
            path.append(nxt)
    return cycles


def verify_binary_full():
    # Fully materialize the binary overlay of H=L(P): 2^15 possible ambient
    # vertices.  Its copies are edge-disjoint and each isolated copy has tau=3.
    n0 = 15
    colors = proper_five_coloring(n0, H_EDGES)
    used = sorted(set(colors))
    kernel = [x for x in range(1 << n0) if linear_image(x, colors) == 0]
    assert len(kernel) == 1 << (n0 - 3)
    kernel_set = set(kernel)
    reps = {c: colors.index(c) for c in used}
    active = {x ^ (1 << reps[c]) for x in kernel for c in used}
    assert len(active) == len(used) * len(kernel)
    graph = Counter(edge(x ^ (1 << u), x ^ (1 << v))
                    for x in kernel for u, v in H_EDGES)
    assert set(graph.values()) == {1} and len(graph) == len(kernel) * len(H_EDGES)
    assert {v for e in graph for v in e} == active
    # Decompose each color-pair matching class into actual hypercube components.
    pieces = []
    class_sizes = []
    for ca, cb in combinations(used, 2):
        for group in bipartite_four_matchings(colors, H_EDGES, ca, cb):
            class_sizes.append(len(group))
            def voltage(e):
                u, v = e
                return (1 << u) ^ (1 << v) ^ (1 << reps[ca]) ^ (1 << reps[cb])
            volt = [voltage(e) for e in group]
            delta = [v ^ volt[0] for v in volt[1:]]
            w = xor_span(delta)
            assert set(w) <= kernel_set
            unseen = set(kernel)
            template = cube_pieces(len(group))
            while unseen:
                r = min(unseen)
                orbit = {r ^ z for z in w}
                assert orbit <= unseen
                unseen -= orbit
                def lift(z):
                    wk = 0
                    for j, dv in enumerate(delta, 1):
                        if z >> j & 1:
                            wk ^= dv
                    if z.bit_count() % 2:
                        return (1 << reps[cb]) ^ r ^ wk ^ volt[0]
                    return (1 << reps[ca]) ^ r ^ wk
                pieces.extend([[lift(z) for z in part] for part in template])
    counts = Counter(e for piece in pieces for e in piece_edges(piece))
    assert counts == graph
    assert 1 <= len(pieces) <= 12 * len(active)
    singles = [piece_edges(z)[0] for z in pieces if len(z) == 2]
    nonsingle = [z for z in pieces if len(z) > 2]
    assert len(singles) == len(set(singles))
    replacement = even_edges_to_cycles(singles)
    assert len(replacement) <= len(singles)
    final = nonsingle + replacement
    assert Counter(e for c in final for e in cycle_edges(c)) == graph
    # Every closed cycle's odd set of original directions is even in H.
    for c in final:
        parity = 0
        for u, v in cycle_edges(c):
            d = u ^ v
            assert d.bit_count() == 2
            a, b = (i for i in range(n0) if d >> i & 1)
            assert edge(a, b) in H_EDGES
            parity ^= d
        assert parity == 0
    print(f'Binary L(P) overlay: {len(kernel)} edge-disjoint copies on '
          f'{len(active)} active vertices; {len(graph)} edges; '
          f'matching sizes {class_sizes}; {len(pieces)} initial pieces; '
          f'{len(final)} verified cycles after singleton conversion.')



def polynomial_remainder(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def first_irreducible_polynomial(degree):
    # Any reducible binary polynomial has a monic factor of degree <= degree/2.
    for p in range((1 << degree) + 1, 1 << (degree + 1), 2):
        if all(polynomial_remainder(p, d)
               for j in range(1, degree // 2 + 1)
               for d in range((1 << j) + 1, 1 << (j + 1), 2)):
            return p
    raise AssertionError('no irreducible polynomial found')


def field_multiply(a, b, p, degree):
    z = 0
    while b:
        if b & 1:
            z ^= a
        b >>= 1
        a <<= 1
        if a & (1 << degree):
            a ^= p
    return z


def independent_add(basis, x):
    while x:
        b = x.bit_length() - 1
        if b in basis:
            x ^= basis[b]
        else:
            basis[b] = x
            return True
    return False


def binary_capacity_parameters(m, affine):
    """Compact sizes/counts for the independent groups in the proof."""
    assert m >= 2 and m % 2 == 0
    d = m.bit_length() - 1
    if affine:
        if d % 2:
            t = d + 1
        elif 2 * m <= 3 * (1 << d):
            t = d
        else:
            t = d + 2
    else:
        # Maximal even t satisfying the rank-capacity criterion.
        t, j = 2, 4
        while j <= m and (1 << (j - 1)) - 1 <= m:
            if (m // j) * (j - 1) >= (1 << (j - 1)) - 1:
                t = j
            j += 2
    assert t >= 2 and t % 2 == 0
    num, rest = divmod(m, t)
    assert num >= 1 and rest % 2 == 0
    return t, num, rest


def binary_capacities(m, affine):
    """Materialized group sizes; use only for small witness instances."""
    t, num, rest = binary_capacity_parameters(m, affine)
    return [t] * num + ([rest] if rest else [])


def vector_basis(ids, vectors):
    """Row-echelon basis with coefficient masks in the given list of ids."""
    basis = {}
    for pos, i in enumerate(ids):
        x, mask = vectors[i], 1 << pos
        while x:
            p = x.bit_length() - 1
            if p not in basis:
                basis[p] = (x, mask)
                break
            y, coeff = basis[p]
            x ^= y
            mask ^= coeff
        assert x, 'dependent group'
    return basis


def vector_reduce(x, basis):
    mask = 0
    while x:
        p = x.bit_length() - 1
        if p not in basis:
            return x, mask
        y, coeff = basis[p]
        x ^= y
        mask ^= coeff
    return 0, mask


def matroid_exchange_partition(vectors, capacities):
    """Find a prescribed independent partition by shortest exchange paths.

    This is used only as a finite witness generator.  Every returned group is
    independently checked by exact Gaussian elimination; the infinite proof
    relies instead on the matroid union rank criterion in the note.
    """
    assert len(set(vectors)) == len(vectors) and all(vectors)
    assert sum(capacities) == len(vectors)
    groups = [[] for _ in capacities]
    max_depth = 0
    for root in range(len(vectors)):
        bases = [vector_basis(g, vectors) for g in groups]
        parents, queue, sink = {root: None}, deque([root]), None
        while queue and sink is None:
            x = queue.popleft()
            for j, g in enumerate(groups):
                remainder, support = vector_reduce(vectors[x], bases[j])
                if remainder and len(g) < capacities[j]:
                    sink = x, j
                    break
                exchange = g if remainder else [i for pos, i in enumerate(g)
                                                  if support >> pos & 1]
                for y in exchange:
                    if y not in parents:
                        parents[y] = (x, j)
                        queue.append(y)
        assert sink is not None, 'no augmenting path found'
        x, j = sink
        groups[j].append(x)
        depth = 0
        while parents[x] is not None:
            pred, j = parents[x]
            groups[j].remove(x)
            groups[j].append(pred)
            x = pred
            depth += 1
        assert x == root
        max_depth = max(max_depth, depth)
        assert all(len(g) <= cap for g, cap in zip(groups, capacities))
        for g in groups:
            vector_basis(g, vectors)
        assert len({i for g in groups for i in g}) == root + 1
    assert [len(g) for g in groups] == capacities
    return [[vectors[i] for i in g] for g in groups], max_depth


def cube_lift_partition(dim, groups):
    """Materialize the Hamilton-cube partition of an F_2^dim Cayley graph."""
    vertices = set(range(1 << dim))
    cs = []
    for gens in groups:
        t = len(gens)
        assert t in (2, 4, 6)
        span = xor_span(gens)
        unseen = set(vertices)
        while unseen:
            representative = min(unseen)
            orbit = {representative ^ v for v in span}
            assert orbit <= unseen
            unseen -= orbit
            for cycle in hamilton_cube_cycles(t):
                cs.append([representative ^ span[z] for z in cycle])
    return cs


def verify_binary_matroid():
    # Check all even subsets of F_2^4 minus 0 and of the affine hyperplanes
    # in F_2^4 and F_2^5.  Existence is demonstrated by actual partitions.
    total, max_depth = 0, 0
    for dim, affine in ((4, False), (4, True), (5, True)):
        pool = (list(range(1 << (dim - 1), 1 << dim)) if affine
                else list(range(1, 1 << dim)))
        for mask in range(1, 1 << len(pool)):
            m = mask.bit_count()
            if m % 2:
                continue
            vectors = [v for j, v in enumerate(pool) if mask >> j & 1]
            groups, depth = matroid_exchange_partition(vectors, binary_capacities(m, affine))
            assert sorted(v for g in groups for v in g) == sorted(vectors)
            max_depth = max(max_depth, depth)
            total += 1
    # Deterministic random larger cases, including concentrated affine sets.
    rng = Random(184)
    for dim in range(5, 10):
        for affine in (False, True):
            for _ in range(12):
                pool = (list(range(1 << (dim - 1), 1 << dim)) if affine
                        else list(range(1, 1 << dim)))
                rng.shuffle(pool)
                m = 2 * rng.randrange(1, len(pool) // 2 + 1)
                vectors = pool[:m]
                groups, depth = matroid_exchange_partition(vectors, binary_capacities(m, affine))
                assert sorted(v for g in groups for v in g) == sorted(vectors)
                max_depth = max(max_depth, depth)
                total += 1
    # Verify the integer rank inequalities and cycle-count formulas on a
    # broad finite range plus large threshold/binary-transition instances.
    ms = set(range(2, 10002, 2))
    for d in range(2, 61):
        for m in ((1 << d), (1 << d) + 2, 3 * (1 << (d - 1)),
                  3 * (1 << (d - 1)) + 2, (1 << (d + 1)) - 2):
            if m >= 2 and not m % 2:
                ms.add(m)
    for m in ms:
        for affine in (False, True):
            t, ell, rest = binary_capacity_parameters(m, affine)
            for rank in range(1, t):
                cardinality = (1 << (rank - 1)) if affine else (1 << rank) - 1
                assert cardinality <= ell * rank + min(rest, rank)
            ratio = Fraction(ell * t, 1 << (t + 1))
            if rest:
                ratio += Fraction(rest, 1 << (rest + 1))
            assert ratio <= (1 if affine else Fraction(3, 2))
            if not affine:
                assert (m // (t + 2)) * (t + 1) < (1 << (t + 1)) - 1
                assert (m - rest <= 5 * (1 << (t - 1)) if rest
                        else m <= 3 * (1 << t))
    # Materialize actual cube-cycle partitions of a dense non-bipartite and a
    # dense bipartite 64-vertex Cayley graph, not just the generator groups.
    for affine, vectors in ((False, list(range(2, 64))),
                            (True, list(range(32, 64)))):
        groups, depth = matroid_exchange_partition(
            vectors, binary_capacities(len(vectors), affine))
        max_depth = max(max_depth, depth)
        cs = cube_lift_partition(6, groups)
        expected = {edge(v, v ^ s) for v in range(64) for s in vectors}
        assert Counter(e for c in cs for e in cycle_edges(c)) == {e: 1 for e in expected}
        bound = 64 if affine else Fraction(3 * 64, 2)
        assert len(cs) <= bound
        print(f'64-vertex {"affine" if affine else "general"} Cayley graph: '
              f'{len(vectors)} generators, {len(cs)} explicitly checked cycles.')
    assert max_depth >= 1
    print(f'Binary matroid: {total} actual independent partitions, '
          f'{len(ms)} integer threshold checks, max exchange depth {max_depth}.')


def prime_capacity_parameters(p, m):
    """The maximal-rank-threshold grouping used for odd-prime Cayley graphs."""
    assert is_prime(p) and p % 2 and m >= 1
    t, j, power = 1, 2, p
    # A feasible j must satisfy (p^(j-1)-1)/2 <= m.
    while j <= m and power - 1 <= 2 * m:
        if 2 * (m // j) * (j - 1) >= power - 1:
            t = j
        j += 1
        power *= p
    ell, rest = divmod(m, t)
    return t, ell, rest


def prime_rank(vectors, p):
    if not vectors:
        return 0
    mat = [list(v) for v in vectors]
    rows, cols, rank = len(mat), len(mat[0]), 0
    for col in range(cols):
        pivot = next((i for i in range(rank, rows) if mat[i][col] % p), None)
        if pivot is None:
            continue
        mat[rank], mat[pivot] = mat[pivot], mat[rank]
        inv = pow(mat[rank][col], -1, p)
        mat[rank] = [(inv * x) % p for x in mat[rank]]
        for i in range(rank + 1, rows):
            q = mat[i][col] % p
            if q:
                mat[i] = [(x - q * y) % p for x, y in zip(mat[i], mat[rank])]
        rank += 1
        if rank == rows:
            break
    return rank


def matroid_exchange_prime(vectors, capacities, p):
    """Finite prime-field witness via exact shortest matroid exchanges."""
    assert len(set(vectors)) == len(vectors) and sum(capacities) == len(vectors)
    groups = [[] for _ in capacities]
    max_depth = 0
    for root in range(len(vectors)):
        parents, queue, sink = {root: None}, deque([root]), None
        while queue and sink is None:
            x = queue.popleft()
            for j, group in enumerate(groups):
                base = [vectors[i] for i in group]
                if (len(group) < capacities[j]
                        and prime_rank(base + [vectors[x]], p) == len(group) + 1):
                    sink = x, j
                    break
                for y in group:
                    swapped = [vectors[i] for i in group if i != y] + [vectors[x]]
                    if y not in parents and prime_rank(swapped, p) == len(group):
                        parents[y] = (x, j)
                        queue.append(y)
        assert sink is not None
        x, j = sink
        groups[j].append(x)
        depth = 0
        while parents[x] is not None:
            pred, j = parents[x]
            groups[j].remove(x)
            groups[j].append(pred)
            x, depth = pred, depth + 1
        assert x == root
        max_depth = max(max_depth, depth)
        assert all(len(g) <= cap for g, cap in zip(groups, capacities))
        assert all(prime_rank([vectors[i] for i in g], p) == len(g) for g in groups)
        assert len({i for g in groups for i in g}) == root + 1
    assert [len(g) for g in groups] == capacities
    return [[vectors[i] for i in g] for g in groups], max_depth


def base_digits(x, p, d):
    return tuple((x // p**j) % p for j in range(d))


def base_number(v, p):
    return sum(x * p**j for j, x in enumerate(v))


def vector_add_p(a, b, p):
    return tuple((x + y) % p for x, y in zip(a, b))


def prime_directions(p, d):
    result = []
    for x in range(1, p**d):
        v = base_digits(x, p, d)
        neg = tuple((-y) % p for y in v)
        if x < base_number(neg, p):
            result.append(v)
    assert len(result) == (p**d - 1) // 2
    return result


def odd_torus_cycles(p, t):
    if t == 1:
        return [list(range(p))]
    return ODD_TORUS_HAMILTON[p, t]


def verify_odd_torus_templates():
    for p, t in ODD_TORUS_HAMILTON:
        n, cs = p**t, odd_torus_cycles(p, t)
        expected = set()
        for z in range(n):
            digits = base_digits(z, p, t)
            for j in range(t):
                new = list(digits)
                new[j] = (new[j] + 1) % p
                expected.add(edge(z, base_number(new, p)))
        assert len(cs) == t and all(set(c) == set(range(n)) for c in cs)
        assert Counter(e for c in cs for e in cycle_edges(c)) == {e: 1 for e in expected}


def prime_torus_lift(p, dim, groups):
    vertices = {base_digits(x, p, dim) for x in range(p**dim)}
    cycles = []
    for generators in groups:
        t, span = len(generators), [(0,) * dim]
        for g in generators:
            span = [tuple((x[j] + coeff * g[j]) % p for j in range(dim))
                    for coeff in range(p) for x in span]
        assert len(set(span)) == p**t
        unseen = set(vertices)
        while unseen:
            representative = min(unseen)
            orbit = {vector_add_p(representative, v, p) for v in span}
            assert orbit <= unseen
            unseen -= orbit
            for cycle in odd_torus_cycles(p, t):
                cycles.append([base_number(vector_add_p(representative, span[z], p), p)
                               for z in cycle])
    return cycles


def verify_odd_prime_matroid():
    verify_odd_torus_templates()
    total, max_depth = 0, 0
    for p, dim in ((3, 3), (5, 2)):
        pool = prime_directions(p, dim)
        for mask in range(1, 1 << len(pool)):
            vectors = [v for j, v in enumerate(pool) if mask >> j & 1]
            t, ell, rest = prime_capacity_parameters(p, len(vectors))
            caps = [t] * ell + ([rest] if rest else [])
            groups, depth = matroid_exchange_prime(vectors, caps, p)
            assert sorted(v for g in groups for v in g) == sorted(vectors)
            max_depth = max(max_depth, depth)
            total += 1
    # Test the all-m integer inequalities without constructing large graphs.
    checked = 0
    for p in (3, 5, 7, 11, 101):
        ms = set(range(1, 5001))
        for j in range(1, 20):
            for m in (p**j // 2, p**j // 2 + 1, p**j - 2, p**j - 1):
                if m > 0:
                    ms.add(m)
        for m in ms:
            t, ell, rest = prime_capacity_parameters(p, m)
            for rank in range(1, t):
                assert 2 * ell * rank >= p**rank - 1
            assert 2 * (m // (t + 1)) * t < p**t - 1
            if t == 1:
                assert m <= p - 2
            elif rest:
                assert ell * t <= (p - 1) * p**(t - 1)
            else:
                assert m <= p**t
            ratio = Fraction(ell * t, p**t)
            if rest:
                ratio += Fraction(rest, p**rest)
            assert ratio <= 1
            checked += 1
    # Explicit product-cycle partitions, including a worst-case-count test
    # and an exact 24-Hamilton-cycle decomposition of K_49.
    for p, dim, m in ((3, 4, 19), (5, 2, 12), (7, 2, 24)):
        vectors = prime_directions(p, dim)[:m]
        t, ell, rest = prime_capacity_parameters(p, m)
        groups, depth = matroid_exchange_prime(vectors, [t] * ell + ([rest] if rest else []), p)
        max_depth = max(max_depth, depth)
        cs = prime_torus_lift(p, dim, groups)
        expected = set()
        for v in product(range(p), repeat=dim):
            for g in vectors:
                for sign in (1, -1):
                    w = tuple((x + sign * y) % p for x, y in zip(v, g))
                    expected.add(edge(base_number(v, p), base_number(w, p)))
        assert len(expected) == m * p**dim
        assert Counter(e for c in cs for e in cycle_edges(c)) == {e: 1 for e in expected}
        assert len(cs) <= p**dim
        if (p, dim, m) == (3, 4, 19):
            assert len(cs) == p**dim == 81
        if (p, dim, m) in ((5, 2, 12), (7, 2, 24)):
            assert expected == set(combinations(range(p**dim), 2))
            assert len(cs) == m and all(len(c) == p**dim for c in cs)
        print(f'Odd-prime Cayley p={p}, dim={dim}, {m} direction pairs: '
              f'{len(cs)} explicitly checked cycles.')
    print(f'Odd-prime matroid: {total} exhaustive set partitions, '
          f'{checked} integer threshold checks, max exchange depth {max_depth}.')


def verify_semiregular_binary():
    """Materialize bounded-orbit constructions with inner and cross edges."""
    rng, d, a = Random(1842026), 3, 8
    checked, even_count = 0, 0
    for q in range(1, 5):
        for require_even in (False, True):
            for _ in range(12):
                inside = [{s for s in range(1, a) if rng.getrandbits(1)} for _ in range(q)]
                across = {(i, j): {s for s in range(a) if rng.getrandbits(1)}
                          for i, j in combinations(range(q), 2)}
                if require_even:
                    for i in range(q):
                        parity = len(inside[i]) + sum(len(v) for (j, k), v in across.items()
                                                      if i in (j, k))
                        if parity % 2:
                            inside[i] ^= {1}
                graph, cycles, singles = set(), [], []
                for i, gen_set in enumerate(inside):
                    gens = sorted(gen_set)
                    for s in gens:
                        graph |= {edge(i*a+x, i*a+(x ^ s)) for x in range(a)}
                    if len(gens) % 2:
                        s = gens.pop()
                        singles.extend(edge(i*a+x, i*a+(x ^ s))
                                       for x in range(a) if x < (x ^ s))
                    if gens:
                        groups, _ = matroid_exchange_partition(
                            gens, binary_capacities(len(gens), affine=False))
                        cycles.extend([[i*a+v for v in c] for c in cube_lift_partition(d, groups)])
                for (i, j), gen_set in across.items():
                    volts = sorted(gen_set)
                    for s in volts:
                        graph |= {edge(i*a+x, j*a+(x ^ s)) for x in range(a)}
                    if len(volts) % 2:
                        s = volts.pop()
                        singles.extend(edge(i*a+x, j*a+(x ^ s)) for x in range(a))
                    if volts:
                        groups, _ = matroid_exchange_partition(
                            [a | v for v in volts], binary_capacities(len(volts), affine=True))
                        def lift(x):
                            return (j*a+(x ^ a)) if x & a else (i*a+x)
                        cycles.extend([[lift(v) for v in c] for c in cube_lift_partition(d+1, groups)])
                assert Counter(e for c in cycles for e in cycle_edges(c)) + Counter(singles) == {
                    e: 1 for e in graph}
                assert len(cycles) + len(singles) <= Fraction((3*q+1)*q*a, 2)
                degrees = Counter(v for e in graph for v in e)
                is_even = all(degrees[v] % 2 == 0 for v in range(q*a))
                assert not require_even or is_even
                if is_even:
                    replacement = even_edges_to_cycles(singles)
                    assert len(replacement) <= len(singles)
                    final = cycles + replacement
                    assert Counter(e for c in final for e in cycle_edges(c)) == {e: 1 for e in graph}
                    even_count += 1
                checked += 1
    assert checked == 96 and even_count >= 48
    print(f'Semiregular binary action: {checked} explicit q<=4 partitions, '
          f'{even_count} of them cycle-only on even graphs.')


def compressed_binary(k):
    """Explicit APN/Sidon compression; do not form its huge ambient graph."""
    vertices, edges = ring(k)
    h = len(vertices)
    colors = ring_four_coloring(k)
    used = sorted(set(colors))
    sizes = Counter(colors)
    field_order = 1
    while field_order < 8 * max(sizes.values()):
        field_order *= 2
    r = field_order.bit_length() - 1
    assert r >= 3 and 5 * field_order >= 8 * h and field_order < 16 * h
    irreducible = first_irreducible_polynomial(r)
    count = Counter()
    xs = []
    for c in colors:
        x = (c << (r - 3)) | count[c]
        count[c] += 1
        assert 0 <= x < field_order
        xs.append(x)
    labels = [x | (field_multiply(field_multiply(x, x, irreducible, r), x,
                                 irreducible, r) << r) for x in xs]
    assert len(set(labels)) == h
    diffs = [labels[i] ^ labels[j] for i, j in combinations(range(h), 2)]
    assert len(set(diffs)) == h * (h - 1) // 2
    assert all(((labels[i] >> (r - 3)) & 7) == colors[i] for i in range(h))
    # Independent EVEN groups in each color pair.  These need no matching
    # assumption: Sidon uniqueness and linear independence suffice.
    reps = {c: colors.index(c) for c in used}
    groups, leftover = [], []
    for ca, cb in combinations(used, 2):
        es = sorted(e for e in edges if {colors[e[0]], colors[e[1]]} == {ca, cb})
        volt = {e: labels[e[0]] ^ labels[e[1]] ^ labels[reps[ca]] ^ labels[reps[cb]]
                for e in es}
        while len(es) >= 2:
            basis, chosen = {}, []
            for e in es:
                if independent_add(basis, (1 << (2 * r)) | volt[e]):
                    chosen.append(e)
            if len(chosen) % 2:
                chosen.pop()
            assert len(chosen) >= 2 and len(chosen) % 2 == 0
            independent = {}
            assert all(independent_add(independent, (1 << (2 * r)) | volt[e])
                       for e in chosen)
            selected = set(chosen)
            groups.append((ca, cb, chosen, volt))
            es = [e for e in es if e not in selected]
        if es:
            leftover.append((ca, cb, es[0], volt[es[0]]))
    assert Counter(e for _, _, es, _ in groups for e in es) + Counter(
        e for _, _, e, _ in leftover) == {e: 1 for e in edges}
    kernel_size = 1 << (2 * r - 3)
    active_size = len(used) * kernel_size
    # The leftover graph on color labels is even: the full overlay is even,
    # and each even independent group has even degree.  Lifting any simple
    # color-cycle gives K cycles if its total voltage is zero and K/2 cycles
    # otherwise, because every nonzero element has order two.
    rem_voltage = {edge(ca, cb): v for ca, cb, _, v in leftover}
    assert len(rem_voltage) == len(leftover)
    residual_cycles = even_edges_to_cycles(rem_voltage)
    assert Counter(e for c in residual_cycles for e in cycle_edges(c)) == {
        e: 1 for e in rem_voltage}
    residual_cost = Fraction()
    for c in residual_cycles:
        voltage = 0
        for e in cycle_edges(c):
            voltage ^= rem_voltage[e]
        residual_cost += 1 if voltage == 0 else Fraction(1, 2)
    elementary = (sum((Fraction(2 * (((1 << len(es)) + 8) // 12), 1 << len(es))
                       for _, _, es, _ in groups), Fraction()) + residual_cost) / len(used)
    # The classical Hamilton decomposition of Q_even improves this bound;
    # this symbolic count is not used for the explicit finite partition below.
    hamilton = (sum((Fraction(len(es), 1 << len(es)) for _, _, es, _ in groups),
                    Fraction()) + residual_cost) / len(used)
    return dict(k=k, h=h, field_order=field_order, r=r, poly=irreducible,
                colors=colors, used=used, labels=labels, edges=edges, reps=reps,
                kernel_size=kernel_size, active_size=active_size, groups=groups,
                leftover=leftover, residual_cycles=residual_cycles,
                residual_cost=residual_cost, elementary=elementary, hamilton=hamilton)


APN_41_CYCLE = [
    8583, 15120, 0, 15141, 1732, 4900, 10241, 3488, 6208, 10899,
    387, 9250, 8990, 4557, 10648, 11940, 7750, 9747, 15939, 3745,
    273, 6465, 6673, 5537, 3201, 16322, 15506, 4994, 2722, 1561,
    10505, 6730, 5165, 5391, 7084, 5911, 3111, 576, 2705, 12544, 5037,
]


def verify_compressed_binary():
    for k in (3, 4, 5, 8, 10, 20, 40, 80, 160):
        data = compressed_binary(k)
        naive = Fraction(k + 2, len(data['used']))
        print(f'Compressed binary k={k}: N={data["active_size"]}, '
              f'isolated-sum/N={naive}, independent groups={len(data["groups"])}, '
              f'elementary upper/N={float(data["elementary"]):.4f}, '
              f'cube-Hamilton upper/N={float(data["hamilton"]):.4f}.')
    data = compressed_binary(3)
    assert data['field_order'] == 128 and data['poly'] == 0x83
    assert len(data['used']) == 4 and data['kernel_size'] == 2048
    assert data['hamilton'] * data['active_size'] == 2028
    assert not data['leftover']
    r, a, colors = data['r'], data['labels'], data['colors']
    kernel = [x for x in range(1 << (2 * r)) if ((x >> (r - 3)) & 7) == 0]
    assert len(kernel) == data['kernel_size']
    kernel_set = set(kernel)
    active = {t ^ a[data['reps'][c]] for c in data['used'] for t in kernel}
    assert len(active) == data['active_size'] == 8192
    graph = Counter(edge(t ^ a[u], t ^ a[v])
                    for t in kernel for u, v in data['edges'])
    assert len(graph) == 172032 and set(graph.values()) == {1}
    assert {v for e in graph for v in e} == active
    pieces = []
    for ca, cb, group, volts in data['groups']:
        vs = [volts[e] for e in group]
        diffs = [v ^ vs[0] for v in vs[1:]]
        span = xor_span(diffs)
        assert set(span) <= kernel_set
        unseen = set(kernel)
        template = even_cube_cycles(len(group))
        while unseen:
            representative = min(unseen)
            orbit = {representative ^ w for w in span}
            assert orbit <= unseen
            unseen -= orbit
            def lift(z):
                w = 0
                for j, d in enumerate(diffs, 1):
                    if z >> j & 1:
                        w ^= d
                if z.bit_count() % 2:
                    return a[data['reps'][cb]] ^ representative ^ w ^ vs[0]
                return a[data['reps'][ca]] ^ representative ^ w
            pieces.extend([[lift(z) for z in part] for part in template])
    assert Counter(e for c in pieces for e in cycle_edges(c)) == graph
    assert len(pieces) == data['elementary'] * len(active)
    assert len(pieces) < 5 * data['kernel_size']
    # A mixed cycle with a genuinely nonempty odd base-vertex boundary.
    dd = {a[u] ^ a[v]: edge(u, v) for u, v in data['edges']}
    assert len(dd) == len(data['edges'])
    assert set(cycle_edges(APN_41_CYCLE)) <= set(graph)
    odd = 0
    for x, y in cycle_edges(APN_41_CYCLE):
        u, v = dd[x ^ y]
        odd ^= (1 << u) ^ (1 << v)
    assert {i for i in range(data['h']) if odd >> i & 1} == {0, 1, 5, 25, 33, 38}
    assert len(APN_41_CYCLE) == 41
    print(f'Compressed k=3: {len(graph)} edges partitioned into {len(pieces)} '
          f'explicit cycles; a 41-cycle has six odd base vertices. '
          'Naive isolated sum is 10240.')

def verify_compressed_matroid_partition():
    # Check exact odd-pair residuals and the unconditional symbolic bound.
    for k in (3, 4, 5, 10, 20, 40, 80, 160):
        z = compressed_binary(k)
        colors, labels, reps, eds = z['colors'], z['labels'], z['reps'], z['edges']
        pair_volts = defaultdict(list)
        for u, v in sorted(eds):
            ca, cb = sorted((colors[u], colors[v]))
            voltage = labels[u] ^ labels[v] ^ labels[reps[ca]] ^ labels[reps[cb]]
            pair_volts[ca, cb].append(voltage)
        assert set(pair_volts) == set(combinations((0, 1, 2, 4), 2))
        cost = Fraction()
        odd = {}
        for pair, volts in sorted(pair_volts.items()):
            assert len(set(volts)) == len(volts)
            m = len(volts)
            if m % 2:
                odd[pair] = volts[0]
                m -= 1
            if m:
                t, ell, rest = binary_capacity_parameters(m, affine=True)
                cost += Fraction(ell * t, 1 << t)
                if rest:
                    cost += Fraction(rest, 1 << rest)
        if k % 2:
            assert not odd
        else:
            assert set(odd) == {(0, 1), (0, 2), (1, 4), (2, 4)}
            # Choose one matching per odd pair so the color 4-cycle voltage
            # is nonzero: changing one of two distinct voltages always works.
            voltage = 0
            for x in odd.values():
                voltage ^= x
            if not voltage:
                pair = next(iter(odd))
                assert len(pair_volts[pair]) >= 2
                voltage ^= odd[pair] ^ pair_volts[pair][1]
                odd[pair] = pair_volts[pair][1]
            assert voltage != 0
            cost += Fraction(1, 2)
        ratio = cost / len(z['used'])
        assert ratio <= (3 if k % 2 else Fraction(25, 8))
        print(f'Unconditional balanced-group bound for compressed k={k}: '
              f'tau/N <= {ratio} ({float(ratio):.4f}).')

    # Materialize both odd and even k.  This independently checks the
    # nonzero-voltage residual 4-cycle as well as all generator-group cycles.
    for k, expected_edges, expected_pieces in ((3, 172032, 13056),
                                               (4, 917504, 57088)):
        z = compressed_binary(k)
        r, a, colors, reps, eds = z['r'], z['labels'], z['colors'], z['reps'], z['edges']
        kernel = [x for x in range(1 << (2 * r)) if ((x >> (r - 3)) & 7) == 0]
        graph = Counter(edge(t ^ a[u], t ^ a[v]) for t in kernel for u, v in eds)
        assert len(graph) == expected_edges and set(graph.values()) == {1}
        voltages = {}
        for ca, cb in combinations(z['used'], 2):
            es = sorted(e for e in eds if {colors[e[0]], colors[e[1]]} == {ca, cb})
            voltages[ca, cb] = [a[u] ^ a[v] ^ a[reps[ca]] ^ a[reps[cb]] for u, v in es]
        odd = {pair: vs[0] for pair, vs in voltages.items() if len(vs) % 2}
        if odd:
            total_voltage = 0
            for v in odd.values():
                total_voltage ^= v
            if not total_voltage:
                pair = next(iter(odd))
                total_voltage ^= odd[pair] ^ voltages[pair][1]
                odd[pair] = voltages[pair][1]
            assert total_voltage != 0
        pieces = []
        for (ca, cb), vs in voltages.items():
            vs = [v for v in vs if v != odd.get((ca, cb))]
            marker = 1 << (2 * r)
            generators = [marker | v for v in vs]
            groups, _ = matroid_exchange_partition(
                generators, binary_capacities(len(generators), affine=True))
            for group in groups:
                group_vs = [g ^ marker for g in group]
                diffs = [v ^ group_vs[0] for v in group_vs[1:]]
                span = xor_span(diffs)
                unseen = set(kernel)
                while unseen:
                    representative = min(unseen)
                    orbit = {representative ^ w for w in span}
                    assert orbit <= unseen
                    unseen -= orbit
                    def lift(cube_v):
                        w = 0
                        for j, d in enumerate(diffs, 1):
                            if cube_v >> j & 1:
                                w ^= d
                        if cube_v.bit_count() % 2:
                            return a[reps[cb]] ^ representative ^ w ^ group_vs[0]
                        return a[reps[ca]] ^ representative ^ w
                    for cycle in hamilton_cube_cycles(len(group)):
                        pieces.append([lift(v) for v in cycle])
        if odd:
            ring_colors = (0, 1, 4, 2)
            assert set(odd) == {edge(ring_colors[i], ring_colors[(i+1) % 4])
                                for i in range(4)}
            for representative in kernel:
                if representative < (representative ^ total_voltage):
                    x, cycle = representative, []
                    for j in range(8):
                        ca, cb = ring_colors[j % 4], ring_colors[(j + 1) % 4]
                        cycle.append(a[reps[ca]] ^ x)
                        x ^= odd[edge(ca, cb)]
                    assert x == representative and len(set(cycle)) == 8
                    pieces.append(cycle)
        assert Counter(e for c in pieces for e in cycle_edges(c)) == graph
        assert len(pieces) == expected_pieces
        print(f'Balanced-group compressed k={k}: {len(pieces)} explicitly '
              f'verified cycles partition all {len(graph)} edges.')


def main():
    verify_gadget()
    verify_ring_coloring()
    for k in (3, 4, 5, 6, 10):
        verify_ring(k, check_fraction=(k <= 5))
        print(f'Ring R_{k}: {14*k} vertices, {28*k} edges, '
              f'{k+2} verified cycles' + (', exact half-cover checked.' if k <= 5 else '.'))
    verify_two_copy_overlay()
    verify_173()
    verify_sidon_and_scaling()
    verify_cut_budget()
    verify_cubes()
    verify_binary_matroid()
    verify_odd_prime_matroid()
    verify_semiregular_binary()
    verify_binary_ring_symbolic()
    verify_binary_full()
    verify_compressed_binary()
    verify_compressed_matroid_partition()
    print('All exact checks passed.')


if __name__ == '__main__':
    main()
