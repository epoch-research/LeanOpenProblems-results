#!/usr/bin/env python3
"""Finite checks for JointParityLocalLemma184Research.md.

These tests do not prove the infinite graph, probabilistic, or CFS results.
They use only the Python standard library and do not touch Spec.lean.
"""
from __future__ import annotations

import itertools
import math
import random
from collections import Counter, defaultdict
from fractions import Fraction


def edge(x, y):
    assert x != y
    return (min(x, y), max(x, y))


class DSU:
    def __init__(self, n):
        self.p = list(range(n))

    def find(self, x):
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]
            x = self.p[x]
        return x

    def union(self, x, y):
        x, y = self.find(x), self.find(y)
        if x == y:
            return False
        self.p[x] = y
        return True


def forest(n, edges):
    dsu = DSU(n)
    out = []
    for u, v in sorted(edges):
        if dsu.union(u, v):
            out.append((u, v))
    return out


def degrees(n, edges):
    d = [0] * n
    for u, v in edges:
        d[u] += 1
        d[v] += 1
    return d


def parity_join(n, edges):
    """Subset of a spanning forest with boundary equal to boundary(edges)."""
    tr = forest(n, edges)
    adj = [[] for _ in range(n)]
    for u, v in tr:
        adj[u].append(v)
        adj[v].append(u)
    bit = [d & 1 for d in degrees(n, edges)]
    seen = set()
    result = set()
    for root in range(n):
        if root in seen:
            continue
        seen.add(root)
        parent = {root: None}
        order = [root]
        for v in order:
            for w in adj[v]:
                if w not in seen:
                    seen.add(w)
                    parent[w] = v
                    order.append(w)
        for v in reversed(order[1:]):
            if bit[v]:
                w = parent[v]
                result.add(edge(v, w))
                bit[v] ^= 1
                bit[w] ^= 1
        assert bit[root] == 0
    assert all(x == 0 for x in bit)
    return result


def verify_all_small_parity():
    cases = 0
    even_cases = 0
    for n in range(6):
        complete = list(itertools.combinations(range(n), 2))
        # An edge is absent, in G only, or in both G and R0.
        for states in itertools.product(range(3), repeat=len(complete)):
            G = {e for e, st in zip(complete, states) if st}
            R0 = {e for e, st in zip(complete, states) if st == 2}
            T = set(forest(n, G))
            H0 = G - R0 - T
            F = parity_join(n, H0)
            R = R0 | T | F
            H = G - R
            assert R0 <= R <= G and F <= H0
            assert len(T) <= max(0, n - 1) and len(F) <= max(0, n - 1)
            assert all(d % 2 == 0 for d in degrees(n, H))
            dg, dr = degrees(n, G), degrees(n, R)
            assert all((a - b) % 2 == 0 for a, b in zip(dg, dr))
            if all(d % 2 == 0 for d in dg):
                assert all(d % 2 == 0 for d in dr)
                even_cases += 1
            dsu_g, dsu_r = DSU(n), DSU(n)
            for u, v in G:
                dsu_g.union(u, v)
            for u, v in R:
                dsu_r.union(u, v)
            assert all((dsu_g.find(u) == dsu_g.find(v)) ==
                       (dsu_r.find(u) == dsu_r.find(v))
                       for u in range(n) for v in range(n))
            cG = len({dsu_g.find(v) for v in range(n)})
            assert len(R - R0) <= 2 * (n - cG)
            # Check the exact two-forest support-size certificate.
            for mask in range(1, 1 << n):
                inside = lambda e: (mask >> e[0]) & 1 and (mask >> e[1]) & 1
                s = mask.bit_count()
                assert sum(inside(e) for e in R) <= (
                    sum(inside(e) for e in R0) + 2 * (s - 1))
            cases += 1
    return cases, even_cases


def all_path_edges(vertices):
    return [edge(u, v) for u, v in zip(vertices, vertices[1:])]


def check_toy_lll_conditional():
    # Q1 has 128 equiprobable common neighbors. Q2 deterministically uses
    # neighbor 0. They collide iff Q1 chooses 0, giving lambda_1=lambda_2=1/128.
    x, a, b, u, v = 0, 1, 2, 3, 4
    z = list(range(5, 133))
    P1 = (x, u, z[1], v, a)
    P2 = (x, b)
    E1, E2 = set(all_path_edges(P1)), set(all_path_edges(P2))
    assert len(P1) == len(set(P1)) and E1.isdisjoint(E2)
    R = {edge(x, w) for w in z} | {edge(a, w) for w in z} | {edge(b, z[0])}
    assert (E1 | E2).isdisjoint(R)
    Q2 = (x, z[0], b)
    e2 = set(all_path_edges(Q2))
    valid, visits, z1good = 0, 0, 0
    for w in z:
        Q1 = (x, w, a)
        if set(all_path_edges(Q1)).isdisjoint(e2):
            valid += 1
            z1good += (w == z[1])
            visits += len(set(P1) & set(Q1)) + len(set(P2) & set(Q2))
    assert valid == 127 and z1good == 1
    assert Fraction(z1good, valid) == Fraction(1, 127)
    unconditional = Fraction(4, 1) + Fraction(1, 128)
    conditional = Fraction(visits, valid)
    assert conditional == Fraction(4, 1) + Fraction(1, 127)
    assert float(conditional) <= math.exp(4 / 128) * float(unconditional)
    # When w=z1, P1+Q1 is exactly two triangles, not one simple cycle.
    Q1 = (x, z[1], a)
    triangles = [(x, u, z[1], x), (z[1], v, a, z[1])]
    assert set(all_path_edges(Q1)) | E1 == set().union(
        *(set(all_path_edges(c)) for c in triangles))
    assert all(len(set(c[:-1])) == 3 for c in triangles)
    return valid, conditional


def projective_q2(t):
    """Blow-up of F_2 projective point/line incidence, with 7 fibers/side."""
    assert t >= 2
    bases = list(range(1, 8))
    nside = 7 * t
    n = 2 * nside
    adj = [set() for _ in range(n)]
    for p in bases:
        for ell in bases:
            if ((p & ell).bit_count() & 1) == 0:
                for i in range(t):
                    x = (p - 1) * t + i
                    for j in range(t):
                        y = nside + (ell - 1) * t + j
                        adj[x].add(y)
                        adj[y].add(x)
    return n, nside, adj


def exact_distributions(x, y, nside, adj):
    """Enumerate the stated 2- or 3-edge random connector law."""
    if (x < nside) == (y < nside):
        common = sorted(adj[x] & adj[y])
        assert common
        return [((x, z, y), 1 / len(common)) for z in common]
    if x >= nside:
        x, y = y, x
    choices = sorted(adj[y] - {x})
    out = []
    for u in choices:
        common = sorted((adj[x] & adj[u]) - {y})
        assert common
        for w in common:
            out.append(((x, w, u, y), 1 / (len(choices) * len(common))))
    return out


def choose_nonedge_matching(n, adj, count, rng):
    available = list(range(n))
    rng.shuffle(available)
    result = []
    while len(result) < count:
        x = available.pop()
        pos = next(i for i, y in enumerate(available) if y not in adj[x])
        y = available.pop(pos)
        result.append((x, y))
    assert len({v for pair in result for v in pair}) == 2 * count
    return result


def weighted_choice(dist, rng):
    x = rng.random()
    acc = 0.0
    for path, prob in dist:
        acc += prob
        if x <= acc + 1e-15:
            return path
    return dist[-1][0]


def resample_connectors(dists, rng):
    selected = [weighted_choice(d, rng) for d in dists]
    for attempts in range(5000):
        owner = {}
        violation = None
        for i, Q in enumerate(selected):
            for e in all_path_edges(Q):
                if e in owner:
                    violation = (owner[e], i)
                    break
                owner[e] = i
            if violation:
                break
        if not violation:
            return selected, attempts
        i, j = violation
        selected[i] = weighted_choice(dists[i], rng)
        selected[j] = weighted_choice(dists[j], rng)
    raise AssertionError('fixture resampling did not terminate')


def check_incidence_and_routing():
    # Exhaust the base 14-vertex incidence graph: it is C4-free and obeys
    # e(S) <= |S|^(3/2), the base inequality used in the proof.
    _, side, baseadj = projective_q2(2)
    # Contract twins by taking the first vertex from each of 14 fibers.
    baseverts = [2 * i for i in range(7)] + [side + 2 * i for i in range(7)]
    for u, v in itertools.combinations(baseverts, 2):
        common = len({w for w in baseverts if w in baseadj[u] and w in baseadj[v]})
        assert common <= 1
    baseedges = [edge(i, j) for i in range(14) for j in range(i + 1, 14)
                 if baseverts[j] in baseadj[baseverts[i]]]
    for mask in range(1, 1 << 14):
        s = mask.bit_count()
        m = sum(((mask >> u) & 1) and ((mask >> v) & 1) for u, v in baseedges)
        assert m * m <= s ** 3

    t = 12
    n, nside, adj = projective_q2(t)
    deg = [len(z) for z in adj]
    assert set(deg) == {3 * t}
    # Check every same-side pair, including clones of the same base vertex.
    minimum = min(len(adj[x] & adj[y])
                  for lo, hi in ((0, nside), (nside, n))
                  for x in range(lo, hi) for y in range(x + 1, hi))
    assert minimum == t
    rng = random.Random(1842026)
    pairs = choose_nonedge_matching(n, adj, 18, rng)
    dists = [exact_distributions(x, y, nside, adj) for x, y in pairs]
    assert all(abs(sum(p for _, p in dist) - 1) < 1e-10 for dist in dists)
    qs = []
    for dist in dists:
        q = defaultdict(float)
        for path, prob in dist:
            assert len(path) == len(set(path))
            assert 2 <= len(path) - 1 <= 3
            for u, v in zip(path, path[1:]):
                assert v in adj[u]
                q[edge(u, v)] += prob
        qs.append(q)
    total = defaultdict(float)
    for q in qs:
        for e, val in q.items():
            total[e] += val
    max_lambda = max(sum(val * (total[e] - val) for e, val in q.items()) for q in qs)
    # Check the detailed and relaxed versions of (4.1), with r=1, kappa=1.
    d = min(deg[nside:])
    D = max(deg[nside:])
    h = minimum
    bound = 2 / h + 1 / (h - 1) + 1 / (d - 1) + D / ((d - 1) * (h - 1))
    relaxed = (4 + 2 * (D / d)) / (h - 1)
    assert max(total.values()) <= bound + 1e-10 <= relaxed + 1e-10
    # The theorem's coarse sufficient codegree is not met in this small
    # fixture; its actual lambda is checked directly instead.
    assert max_lambda <= 1 / 16, max_lambda
    paths, attempts = resample_connectors(dists, rng)
    source_edges = {edge(x, y) for x, y in pairs}
    connector_edges = set()
    for (x, y), path in zip(pairs, paths):
        assert {path[0], path[-1]} == {x, y}
        es = set(all_path_edges(path))
        assert connector_edges.isdisjoint(es) and source_edges.isdisjoint(es)
        connector_edges.update(es)
        # A singleton source path and simple connector form an actual cycle.
        cyc = (path[0], *path[1:], path[0])
        assert len(cyc) >= 4 and len(set(cyc[:-1])) == len(cyc) - 1
    R = {edge(x, y) for x in range(n) for y in adj[x] if x < y}
    assert connector_edges <= R and len(R) == 21 * t * t
    # The remaining R edges really are an edge-disjoint singleton partition.
    assert (source_edges | connector_edges).isdisjoint(R - connector_edges)
    assert source_edges | connector_edges | (R - connector_edges) == R | source_edges
    return n, len(R), len(pairs), minimum, max_lambda, attempts


def partition_even_by_cycles(n, edges):
    """Finite exact cycle partition; no quantitative claim about its size."""
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    assert all(len(a) % 2 == 0 for a in adj)
    cycles = []
    used = set()
    while any(adj):
        start = next(v for v in range(n) if adj[v])
        walk, pos = [start], {start: 0}
        while True:
            v = walk[-1]
            prev = walk[-2] if len(walk) > 1 else None
            w = next(x for x in adj[v] if x != prev)
            if w in pos:
                C = walk[pos[w]:] + [w]
                assert len(C) >= 4 and len(set(C[:-1])) == len(C) - 1
                break
            pos[w] = len(walk)
            walk.append(w)
        for u, v in zip(C, C[1:]):
            e = edge(u, v)
            assert e not in used and v in adj[u] and u in adj[v]
            used.add(e)
            adj[u].remove(v)
            adj[v].remove(u)
        cycles.append(C)
    assert used == set(edges)
    return cycles


def check_even_load_two_routing():
    # Each point clone-fiber supplies a source cycle in the complement.
    # Splitting its edges gives n/2 load-two, Lovasz-sized demands.
    t = 12
    n, nside, adj = projective_q2(t)
    R = {edge(x, y) for x in range(n) for y in adj[x] if x < y}
    pairs = []
    for fiber in range(7):
        C = [fiber * t + j for j in range(t)]
        pairs.extend(zip(C, C[1:] + C[:1]))
    source = {edge(x, y) for x, y in pairs}
    p = len(pairs)
    assert p == len(source) == n // 2 and source.isdisjoint(R)
    assert degrees(n, source) == [2] * nside + [0] * nside
    assert all(d % 2 == 0 for d in degrees(n, R | source))
    dists = [exact_distributions(x, y, nside, adj) for x, y in pairs]
    qs, total = [], defaultdict(float)
    for dist in dists:
        q = defaultdict(float)
        for path, prob in dist:
            for e in all_path_edges(path):
                q[e] += prob
        qs.append(q)
        for e, prob in q.items():
            total[e] += prob
    max_lam = max(sum(val * (total[e] - val) for e, val in q.items()) for q in qs)
    assert abs(max_lam - 1 / 18) < 1e-10 and max_lam <= 1 / 16
    paths, attempts = resample_connectors(dists, random.Random(18417))
    used = set()
    for (x, y), path in zip(pairs, paths):
        E = set(all_path_edges(path))
        assert len(E) == 2 and used.isdisjoint(E) and E.isdisjoint(source)
        assert {path[0], path[-1]} == {x, y}
        used.update(E)
        # Here every source edge and its two-edge link form a triangle.
        assert len(set(path)) == 3
    leftover = R - used
    assert all(d % 2 == 0 for d in degrees(n, leftover))
    residue_cycles = partition_even_by_cycles(n, leftover)
    # p constructed triangles plus the computed cycle partition use every edge.
    assert len(used) == 2 * p and used | leftover | source == R | source
    return p, max_lam, attempts, len(residue_cycles)


def loop_erase(walk):
    out, pos = [], {}
    for v in walk:
        if v in pos:
            j = pos[v]
            for deleted in out[j + 1:]:
                del pos[deleted]
            out = out[:j + 1]
        else:
            pos[v] = len(out)
            out.append(v)
    assert len(out) == len(set(out)) and out[0] == walk[0] and out[-1] == walk[-1]
    return tuple(out)


def incidence_ring_q2(t):
    """Seven classes of clone fibers using orthogonality in F_2^3."""
    side = 7 * t
    n = 7 * side
    adj = [set() for _ in range(n)]
    for i in range(7):
        for u in range(1, 8):
            for v in range(1, 8):
                if ((u & v).bit_count() & 1) == 0:
                    for a in range(t):
                        x = i * side + (u - 1) * t + a
                        for b in range(t):
                            y = ((i + 1) % 7) * side + (v - 1) * t + b
                            adj[x].add(y)
                            adj[y].add(x)
    return n, side, adj


def quotient_walk(i, j):
    # The good-pair quotient of the ring has edges of difference +/-2.
    seen = {i}
    queue = [(i,)]
    for path in queue:
        u = path[-1]
        if u == j:
            return path
        for v in ((u + 2) % 7, (u - 2) % 7):
            if v not in seen:
                seen.add(v)
                queue.append((*path, v))
    raise AssertionError('quotient unexpectedly disconnected')


def exact_ring_connectors(x, y, side, adj, h):
    classes = quotient_walk(x // side, y // side)
    assert 1 <= len(classes) - 1 <= 3
    pivots = [range(c * side, (c + 1) * side) for c in classes[1:-1]]
    out = []
    for internal in itertools.product(*pivots):
        virtual = (x, *internal, y)
        choices = [sorted(adj[u] & adj[v])[:h] for u, v in zip(virtual, virtual[1:])]
        assert all(len(z) == h for z in choices)
        for midpoints in itertools.product(*choices):
            walk = [x]
            for z, v in zip(midpoints, virtual[1:]):
                walk.extend((z, v))
            assert all(v in adj[u] for u, v in zip(walk, walk[1:]))
            out.append(loop_erase(walk))
    return [(path, 1 / len(out)) for path in out]


def check_robust_codegree_ring():
    # q=t=2 is a finite model of the asymptotic seven-class construction.
    t = 2
    n, side, adj = incidence_ring_q2(t)
    assert n == 98 and set(map(len, adj)) == {2 * t * 3}
    good = [set() for _ in range(n)]
    for x in range(n):
        for y in range(x + 1, n):
            common = len(adj[x] & adj[y])
            diff = (y // side - x // side) % 7
            if diff == 0:
                assert common >= 2 * t
            elif diff in (2, 5):
                assert common >= t
            else:
                assert common == 0
            if common >= t:
                good[x].add(y)
                good[y].add(x)
    assert all(n - 1 - len(good[x]) == 4 * side for x in range(n))
    # The graph is triangle-free but contains the specified absolute-point C7.
    assert all(not (adj[x] & adj[y]) for x in range(n) for y in adj[x])
    absolute_point = 3  # binary 011, whose F_2 dot product with itself is 0
    C7 = [i * side + (absolute_point - 1) * t for i in range(7)]
    assert all(v in adj[u] for u, v in zip(C7, C7[1:] + C7[:1]))
    # Check all seven quotient types for the (3,1/49) robust-walk property.
    x = 0
    counts = []
    for cls in range(7):
        y = cls * side + (1 if cls == 0 else 0)
        path = quotient_walk(0, cls)
        k = max(1, len(path) - 1)
        if k == 1:
            count = int(y in good[x])
        elif k == 2:
            count = len(good[x] & good[y])
        else:
            count = sum(len(good[z] & good[y]) for z in good[x])
        assert count * 49 >= n ** (k - 1)
        counts.append((k, count))
    # Check the block-constant normalized eigenvalue cos(2*pi/7).
    lam = math.cos(2 * math.pi / 7)
    for x in range(n):
        fx = math.cos(2 * math.pi * (x // side) / 7)
        lhs = sum(math.cos(2 * math.pi * (y // side) / 7) for y in adj[x])
        assert abs(lhs / len(adj[x]) - lam * fx) < 1e-12
    # Two length-three virtual demands, each a source nonedge, with exact
    # connector distributions and actual collision-free resampling.
    pairs = [(0, side), (3 * side, 4 * side)]
    assert len({v for pair in pairs for v in pair}) == 4
    assert all(y not in adj[x] for x, y in pairs)
    dists = [exact_ring_connectors(x, y, side, adj, t) for x, y in pairs]
    qs, total = [], defaultdict(float)
    for dist in dists:
        assert abs(sum(prob for _, prob in dist) - 1) < 1e-10
        q = defaultdict(float)
        for P, prob in dist:
            assert len(P) == len(set(P)) and 2 <= len(P) - 1 <= 6
            for e in all_path_edges(P):
                q[e] += prob
        qs.append(q)
        for e, val in q.items():
            total[e] += val
    rho_bound = (4 + 4 * (3 - 1) * len(pairs) / ((1 / 49) * n)) / t
    assert max(total.values()) <= rho_bound + 1e-10
    max_lambda = max(sum(v * (total[e] - v) for e, v in q.items()) for q in qs)
    links, attempts = resample_connectors(dists, random.Random(184707))
    used = set()
    for pair, P in zip(pairs, links):
        es = set(all_path_edges(P))
        assert {P[0], P[-1]} == set(pair) and used.isdisjoint(es)
        assert es.isdisjoint({edge(*p) for p in pairs})
        used.update(es)
        # A singleton source path and its simple connector form a simple cycle.
        assert len(set(P)) == len(P) and len(P) >= 3
    return n, 4 * side, counts, max_lambda, attempts


def check_bipartite_derived_spectrum():
    # J=K_{4,4}: lambda_2=0, but the normalized spectrum includes -1.
    # The lazy spectral argument must choose even/odd virtual walk lengths.
    n, side = 8, 4
    adj = [set(range(side, n)) if x < side else set(range(side)) for x in range(n)]
    sign = [1] * side + [-1] * side
    assert all(sum(sign[y] for y in adj[x]) == -side * sign[x] for x in range(n))
    beta, K = Fraction(1, 2), 7
    c = beta ** (K + 1) / 2
    even, odd = 0, 0
    for x in range(n):
        for y in range(n):
            if x == y:
                continue
            if (x < side) == (y < side):
                k, count = 2, len(adj[x] & adj[y])
                even += 1
            else:
                k = 3
                count = sum(len(adj[z] & adj[y]) for z in adj[x])
                odd += 1
            assert Fraction(count) >= c * n ** (k - 1)
    return even, odd, c


def walecki(k):
    N = 2 * k
    cycles = []
    for j in range(k):
        C = [N, j]
        for v in range(1, k):
            C.extend(((j - v) % N, (j + v) % N))
        C.append((j - k) % N)
        assert len(C) == N + 1 == len(set(C))
        cycles.append(C)
    return cycles


def check_multiscale_clique_ring():
    # Here alpha=1/2 and m=s^2; n^alpha eventually dominates s+1.
    checked = []
    for s in (5, 7):
        m, n = s * s, s ** 3
        G = set()
        for i in range(m):
            G.update(edge(i * s + x, i * s + y)
                     for x in range(s) for y in range(x + 1, s))
        anchors = [i * s for i in range(m)]
        ring = set(all_path_edges(anchors + [anchors[0]]))
        assert ring.isdisjoint(G)
        G |= ring
        d = degrees(n, G)
        assert max(d) == s + 1 < math.sqrt(n)
        assert all(x % 2 == 0 for x in d)
        assert all(d[i * s] == s + 1 and d[i * s + 1] == s - 1 for i in range(m))
        # All nonanchors have no edges outside their own clique, so every
        # simple cycle either stays in one clique or is the anchor cycle.
        assert all(u // s == v // s for u, v in G
                   if (u % s != 0 or v % s != 0))
        pieces, covered = [], set()
        for i in range(m):
            for C in walecki((s - 1) // 2):
                C = [i * s + v for v in C]
                es = set(all_path_edges(C + [C[0]]))
                assert len(es) == s and covered.isdisjoint(es)
                pieces.append(es)
                covered |= es
        assert covered.isdisjoint(ring)
        covered |= ring
        pieces.append(ring)
        assert covered == G and len(pieces) == m * (s - 1) // 2 + 1
        checked.append((s, n, len(pieces)))
    return checked


def rotate_split(C, a, b):
    i = C.index(a)
    C = C[i:] + C[:i]
    j = C.index(b)
    return C[:j + 1], [C[0], *reversed(C[j:])]


def check_walecki_traps():
    for k in range(4, 41):
        N, m, n = 2 * k, 2 * k + 1, 4 * k + 2
        r = k // 4
        As = {(j + r) % N for j in range(k)}
        Bs = {(j + r + k) % N for j in range(k)}
        assert len(As) == len(Bs) == k and As.isdisjoint(Bs)
        As.add(N)  # infinity
        cs = walecki(k)
        allcore = set()
        P = []
        load = Counter()
        for j, C in enumerate(cs):
            ec = set(all_path_edges(C + [C[0]]))
            assert len(ec) == m and ec.isdisjoint(allcore)
            allcore.update(ec)
            aa, bb = (j + r) % N, (j + r + k) % N
            for path in rotate_split(C, aa, bb):
                assert len(path) == len(set(path)) and len(path) - 1 >= k - 1
                assert {path[0] in As, path[-1] in As} == {True, False}
                P.append(path)
                load[path[0]] += 1
                load[path[-1]] += 1
        assert len(allcore) == m * (m - 1) // 2
        assert len(P) == 2 * k <= n // 2
        assert all(load[x] == 2 for x in range(N)) and load[N] == 0
        assert len(set().union(*(set(all_path_edges(p)) for p in P))) == len(allcore)
        core_order = sorted(As) + sorted(Bs)
        cycle = []
        side = set(As)
        for v in core_order:
            cycle.extend((v, m + v))
            if v in As:
                side.add(m + v)
        reserve = set(all_path_edges(cycle + [cycle[0]]))
        assert len(cycle) == n == len(set(cycle)) == len(reserve)
        assert reserve.isdisjoint(allcore)
        crossing = sum((u in side) != (v in side) for u, v in reserve)
        assert crossing == 2
        G = reserve | allcore
        assert all(d % 2 == 0 for d in degrees(n, G))
        assert min(degrees(n, G)[:m]) == 2 * k + 2
        # k core cycles plus R is an actual edge partition meeting degree bound.
        assert len(cs) + 1 == (2 * k + 2) // 2
    return 37


def main():
    parity_cases, even_cases = verify_all_small_parity()
    print(f'Parity: {parity_cases} exhaustive graph/sample pairs; {even_cases} even-host pairs')
    valid, cond = check_toy_lll_conditional()
    print(f'Conditional LLL toy: {valid}/128 collision-free choices; visit expectation={cond}')
    n, m, p, h, lam, attempts = check_incidence_and_routing()
    print(f'Incidence routing: n={n}, reservoir edges={m}, paths={p}, '
          f'same-side codegree={h}, max lambda={lam:.6g}, resamplings={attempts}')
    n, lam, attempts, residue = check_even_load_two_routing()
    print(f'Even load-two routing: {n} paths, max lambda={lam:.6g}, '
          f'resamplings={attempts}, residue cycles={residue}')
    n, bad, counts, lam, attempts = check_robust_codegree_ring()
    print(f'Incidence ring: n={n}, zero-codegree partners/vertex={bad}, '
          f'walk types={counts}, max lambda={lam:.6g}, resamplings={attempts}')
    even, odd, c = check_bipartite_derived_spectrum()
    print(f'Bipartite virtual graph: {even} even-length and {odd} odd-length '
          f'ordered demands; c={c}; eigenvalue -1')
    print(f'Fixed-scale clique-ring traps (s,n,optimal pieces): {check_multiscale_clique_ring()}')
    print(f'Walecki connected-even traps: {check_walecki_traps()} instances k=4..40')
    print('All finite assertions passed; these checks are not an infinite proof.')


if __name__ == '__main__':
    main()
