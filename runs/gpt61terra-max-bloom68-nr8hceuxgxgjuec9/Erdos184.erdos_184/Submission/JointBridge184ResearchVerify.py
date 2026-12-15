#!/usr/bin/env python3
"""Finite checks for JointBridge184Research.md.

The asymptotic spectral, random-regular, LLL, CFS and routing theorems are
NOT proved by this file.  The two quotient fixtures have much too small a
girth, or a weak spectrum, to instantiate the asymptotic spectral theorem.
All checks are deterministic, except for fixed-seed illustrative samples.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb, ceil, log, log2
from random import Random

import networkx as nx
import numpy as np

RNG = Random(184_2026)


def E(u, v):
    assert u != v
    return frozenset((u, v))


def epairs(edges):
    return {E(u, v) for u, v in edges}


def path_edges(P):
    assert len(P) >= 2 and len(set(P)) == len(P), P
    return {E(u, v) for u, v in zip(P, P[1:])}


def cycle_edges(C):
    assert len(C) >= 3 and len(set(C)) == len(C), C
    ans = {E(C[i], C[(i + 1) % len(C)]) for i in range(len(C))}
    assert len(ans) == len(C)
    return ans


def graph_from_edges(edges):
    H = nx.Graph()
    H.add_edges_from(tuple(e) for e in edges)
    return H


def assert_partition(edge_set, pieces):
    used = set()
    for typ, verts in pieces:
        ee = cycle_edges(verts) if typ == "cycle" else path_edges(verts)
        assert not (used & ee)
        used |= ee
    assert used == set(edge_set), (len(used), len(edge_set), used ^ set(edge_set))


def even_cycle_partition(H):
    """Actually decompose a finite even graph into simple cycles."""
    K = H.copy()
    assert all(d % 2 == 0 for _, d in K.degree())
    cycles = []
    while K.number_of_edges():
        basis = nx.cycle_basis(K)
        assert basis, (K.number_of_edges(), list(K.degree()))
        C = basis[0]
        ee = cycle_edges(C)
        assert ee <= epairs(K.edges())
        K.remove_edges_from(tuple(e) for e in ee)
        assert all(d % 2 == 0 for _, d in K.degree())
        cycles.append(C)
    return cycles


def parity_forest(H):
    """A tree T-join, with H-T even. Isolates are allowed."""
    Tedges = set()
    for vertices in nx.connected_components(H):
        root = next(iter(vertices))
        tree = nx.dfs_tree(H.subgraph(vertices), root)
        parent = {root: None}
        order = list(nx.dfs_preorder_nodes(tree, root))
        for u in order:
            for v in tree.successors(u):
                parent[v] = u
        parity = {v: H.degree(v) % 2 for v in vertices}
        for v in reversed(order[1:]):
            if parity[v]:
                u = parent[v]
                Tedges.add(E(v, u))
                parity[u] ^= 1
                parity[v] = 0
        assert parity[root] == 0
    K = H.copy()
    K.remove_edges_from(tuple(e) for e in Tedges)
    assert all(d % 2 == 0 for _, d in K.degree())
    assert nx.is_forest(graph_from_edges(Tedges)) if Tedges else True
    assert len(Tedges) <= H.number_of_nodes() - nx.number_connected_components(H)
    return Tedges, K


def check_weighted_halving():
    cases = 0
    for _ in range(30_000):
        p, m = RNG.randrange(401), RNG.randrange(100_001)
        T = RNG.randrange(13)
        h = Fraction(RNG.randrange(101), RNG.randrange(1, 101))
        p0, m0 = p, m
        total = Fraction(0)
        for j in range(T):
            total += min(Fraction(p), h * m)
            p, m = RNG.randrange(p // 2 + 1), RNG.randrange(m // 2 + 1)
        assert total + 2 * min(Fraction(p), h * m) <= 2 * min(Fraction(p0), h * m0)
        cases += 1
    for d in range(2, 1001):
        n = RNG.randrange(d + 1, d + 1000)
        w = RNG.randrange(n * d // 2 + 1)
        initial = w
        T = ceil(log2(d))
        seq = [w]
        for _ in range(T):
            w = RNG.randrange(w // 2 + 1)
            seq.append(w)
        assert 2 ** T * w <= initial
        assert 2 * w <= n
        assert sum(seq[:-1]) + 2 * seq[-1] <= 2 * initial
        cases += 1
    # A real source graph and independent two-step reservoir bridges.  The
    # probabilities are exact: on K20, the two bridges collide in 4 of 324
    # outcomes.  Different source weights cannot be controlled merely by the
    # number of rejected paths; the uniform per-path bound does control them.
    p1 = [0, 20, 1]
    p2 = [2] + list(range(21, 51)) + [3]
    assert len(path_edges(p1)) == 2 and len(path_edges(p2)) == 31
    assert not (path_edges(p1) & path_edges(p2))
    centers1 = [v for v in range(20) if v not in (0, 1)]
    centers2 = [v for v in range(20) if v not in (2, 3)]
    reservoir = {E(u, v) for u, v in combinations(range(20), 2)}
    assert not (reservoir & (path_edges(p1) | path_edges(p2)))
    collisions = 0
    for z1, z2 in product(centers1, centers2):
        Q1, Q2 = [0, z1, 1], [2, z2, 3]
        bad = bool(path_edges(Q1) & path_edges(Q2))
        collisions += bad
        if not bad:
            for P, Q in ((p1, Q1), (p2, Q2)):
                U = graph_from_edges(path_edges(P) | path_edges(Q))
                C = even_cycle_partition(U)
                assert len(C) <= len(set(P) & set(Q)) - 1
    assert collisions == 4
    assert Fraction(collisions, len(centers1) * len(centers2)) == Fraction(1, 81)
    assert Fraction(1, 81) < Fraction(1, 64)
    assert Fraction(collisions * (2 + 31), 324) == Fraction(2 + 31, 81)
    print(f"weighted halving, exact bridges: {cases:,} numerical cases, 324 actual bridge pairs")


def make_edge_disjoint_paths(n, prob):
    unused = {E(i, j) for i, j in combinations(range(n), 2) if RNG.random() < prob}
    paths = []
    while unused:
        u, v = tuple(RNG.choice(tuple(unused)))
        unused.remove(E(u, v))
        P = [u, v]
        for _ in range(n):
            if RNG.random() < .4:
                break
            end = RNG.choice([0, -1])
            z = P[end]
            poss = [w for w in range(n) if w not in P and E(z, w) in unused]
            if not poss:
                continue
            w = RNG.choice(poss)
            unused.remove(E(z, w))
            if end == 0:
                P.insert(0, w)
            else:
                P.append(w)
        paths.append(P)
    return paths


def check_saturated_core():
    total = 0
    nonempty = 0
    for _ in range(6000):
        n = RNG.randrange(3, 18)
        paths = make_edge_disjoint_paths(n, RNG.uniform(.1, .8))
        r = RNG.randrange(1, 6)
        load = Counter()
        kept = []
        erased = set()
        source = set()
        for P in paths:
            ee = path_edges(P)
            assert not source & ee
            source |= ee
            available = [i for i, v in enumerate(P) if load[v] < r]
            if len(available) >= 2:
                a, b = available[0], available[-1]
                Q = P[a:b + 1]
                load[Q[0]] += 1
                load[Q[-1]] += 1
                kept.append(Q)
                erased |= ee - path_edges(Q)
            else:
                erased |= ee
        S = {v for v in range(n) if load[v] == r}
        assert all(load[v] <= r for v in range(n))
        assert r * len(S) <= 2 * len(kept) <= 2 * len(paths)
        cross = {e for e in erased if len(e & S) == 1}
        assert len(cross) <= 2 * len(paths)
        assert all(e & S for e in erased)
        used = set(erased)
        for P in kept:
            ee = path_edges(P)
            assert not used & ee
            used |= ee
        assert used == source
        nonempty += bool(S)
        total += 1
    assert nonempty > 100
    print(f"saturated-core reselection: {total:,} edge-disjoint path families; {nonempty:,} nonempty cores")


def matching_representatives(classes):
    """Exact search, no invocation of the local lemma."""
    def go(i, seen, chosen):
        if i == len(classes):
            return chosen
        for e in classes[i]:
            if not e & seen:
                z = go(i + 1, seen | set(e), chosen + [e])
                if z is not None:
                    return z
        return None
    return go(0, set(), [])


def check_rainbow_transversal():
    nbad = 0
    for k in (2, 3, 4):
        length = 64 * k + 1
        C = []
        start = 1
        for _ in range(k):
            verts = [0] + list(range(start, start + length - 1))
            start += length - 1
            C.append(cycle_edges(verts))
        assert all(not (C[i] & C[j]) for i in range(k) for j in range(i))
        G = graph_from_edges(set().union(*C))
        D = max(dict(G.degree()).values())
        assert D == 2 * k and length >= 32 * D
        choices = matching_representatives(C)
        assert choices is not None
        assert len(set().union(*choices)) == 2 * k
        # Explicitly list all bad events (e,f) and verify the actual asymmetric
        # LLL inequality, not just a symbolically stated dependency count.
        events = []
        for i, j in combinations(range(k), 2):
            for e in C[i]:
                for f in C[j]:
                    if e & f:
                        events.append((i, j, e, f))
        for i in range(k):
            weight = sum(Fraction(2, len(C[a]) * len(C[b]))
                         for a, b, _, _ in events if i in (a, b))
            assert weight <= Fraction(4 * (D - 1), length)
        for t, (i, j, e, f) in enumerate(events):
            x = Fraction(2, len(C[i]) * len(C[j]))
            deps = [z for z, (a, b, _, _) in enumerate(events)
                    if z != t and ({a, b} & {i, j})]
            sw = sum((Fraction(2, len(C[events[z][0]]) * len(C[events[z][1]]))
                      for z in deps), Fraction(0))
            assert sw <= Fraction(8 * (D - 1), length) <= Fraction(1, 4)
            pr = Fraction(1, len(C[i]) * len(C[j]))
            prod = Fraction(1)
            for z in deps:
                a, b, _, _ = events[z]
                prod *= 1 - Fraction(2, len(C[a]) * len(C[b]))
            assert pr <= x * prod
            nbad += 1
    print(f"matching transversal: 3 long-cycle bouquets, {nbad} exact LLL bad events")


def quotient_fixture():
    """K7 quotient, 3 points per fibre, one cross edge per quotient edge."""
    nbase, s = 7, 3
    L = nx.Graph()
    L.add_nodes_from((i, j) for i in range(nbase) for j in range(s))
    for i, j in combinations(range(nbase), 2):
        delta = (j - i) % nbase
        slot = min(delta, nbase - delta) - 1
        L.add_edge((i, slot), (j, slot))
    G = L.copy()
    for i in range(nbase):
        G.add_edges_from(((i, a), (i, b)) for a, b in combinations(range(s), 2))
    cross_cycles = []
    for slot in range(s):
        step = slot + 1
        C = [((i * step) % nbase, slot) for i in range(nbase)]
        assert cycle_edges(C) <= epairs(L.edges())
        cross_cycles.append(C)
    assert set().union(*(cycle_edges(C) for C in cross_cycles)) == epairs(L.edges())
    return G, L, cross_cycles


def project_cycle(C, g):
    st = []
    for a, b in zip(C, C[1:] + C[:1]):
        if a[0] != b[0]:
            st.append((a[0], b[0]))
    if not st:
        return
    assert len(st) >= g
    assert all(st[i][1] == st[(i + 1) % len(st)][0] for i in range(len(st)))
    assert len({E(a, b) for a, b in st}) == len(st)


def source_partition(H, cells):
    """Greedy simple paths plus intact local triangles; tests arbitrary partitions."""
    remaining = epairs(H.edges())
    result = []
    for V in cells:
        tri = cycle_edges(list(V))
        if tri <= remaining and RNG.randrange(2):
            remaining -= tri
            result.append(("cycle", list(V)))
    while remaining:
        e = RNG.choice(tuple(remaining))
        u, v = tuple(e)
        P = [u, v]
        remaining.remove(e)
        for _ in range(2 * len(H)):
            if RNG.random() < .45:
                break
            side = RNG.choice([0, -1])
            x = P[side]
            choices = [w for w in H.nodes if w not in P and E(x, w) in remaining]
            if not choices:
                continue
            y = RNG.choice(choices)
            remaining.remove(E(x, y))
            if side == 0:
                P.insert(0, y)
            else:
                P.append(y)
        result.append(("path", P))
    assert_partition(epairs(H.edges()), result)
    return result


def check_quotient_fixture():
    G, L, cross_cycles = quotient_fixture()
    nbase, s, g = 7, 3, 3
    assert G.number_of_nodes() == 21 and G.number_of_edges() == 42
    assert {d for _, d in L.degree()} == {2}
    assert {d for _, d in G.degree()} == {4}
    base_pairs = Counter(E(u[0], v[0]) for u, v in L.edges())
    assert len(base_pairs) == 21 and set(base_pairs.values()) == {1}
    local = [[(i, j) for j in range(s)] for i in range(nbase)]
    local_cycles = [("cycle", V) for V in local]
    allpieces = [("cycle", C) for C in cross_cycles] + local_cycles
    assert_partition(epairs(G.edges()), allpieces)
    reps = matching_representatives([cycle_edges(C) for C in cross_cycles])
    assert reps and len(set().union(*reps)) == 2 * len(reps)
    Hedges = epairs(G.edges()) - set(reps)
    paths = []
    for C, e in zip(cross_cycles, reps):
        u, v = tuple(e)
        Pgraph = graph_from_edges(cycle_edges(C) - {e})
        P = nx.shortest_path(Pgraph, u, v)
        paths.append(("path", P))
        assert path_edges(P) | {e} == cycle_edges(C)
    assert_partition(Hedges, paths + local_cycles)
    assert len(paths) + len(local_cycles) == 10 <= G.number_of_nodes() // 2
    assert all(x <= 1 for x in Counter(v for _, P in paths for v in (P[0], P[-1])).values())
    cycle_count = 0
    for C in nx.simple_cycles(G, length_bound=8):
        project_cycle(C, g)
        cycle_count += 1
    assert cycle_count > 100

    trials = links = partitions = intersecting = 0
    edges = list(epairs(G.edges()))
    for _ in range(500):
        q = RNG.choice([.1, .3, .5, .7])
        R = {e for e in edges if RNG.random() < q}
        H = G.copy()
        H.remove_edges_from(tuple(e) for e in R)
        pieces = source_partition(H, local)
        odd = 0
        for i in range(nbase):
            cut = sum(1 for e in epairs(H.edges()) if len(e & set(local[i])) == 1)
            odd += cut % 2
        inter = [P for typ, P in pieces if typ == "path" and P[0][0] != P[-1][0]]
        assert 2 * len(inter) >= odd
        Rfree = graph_from_edges(R)
        used = set()
        chosen = 0
        seen_cross_cycle = set()
        for P in inter:
            x, y = P[0], P[-1]
            if x not in Rfree or y not in Rfree:
                continue
            try:
                Q = nx.shortest_path(Rfree, x, y)
            except nx.NetworkXNoPath:
                continue
            eq, ep = path_edges(Q), path_edges(P)
            assert not (eq & ep) and not (eq & used)
            used |= eq
            Rfree.remove_edges_from(tuple(e) for e in eq)
            U = graph_from_edges(ep | eq)
            Cset = even_cycle_partition(U)
            assert len(Cset) <= len(set(P) & set(Q)) - 1
            assert_partition(ep | eq, [("cycle", C) for C in Cset])
            if len(set(P) & set(Q)) > 2:
                intersecting += 1
            cross_C = [C for C in Cset if cycle_edges(C) & epairs(L.edges())]
            assert cross_C
            C = cross_C[0]
            project_cycle(C, g)
            ce = cycle_edges(C) & epairs(L.edges())
            assert len(ce) >= g and not (ce & seen_cross_cycle)
            seen_cross_cycle |= ce
            chosen += 1
            links += 1
        assert chosen * g <= L.number_of_edges()
        partitions += len(pieces)
        trials += 1
    assert links and intersecting
    # Parity forest + simple cycles is checked for 200 actual subgraphs of L.
    for _ in range(200):
        H = L.copy()
        H.remove_edges_from([e for e in H.edges() if RNG.randrange(2)])
        T, K = parity_forest(H)
        cycles = even_cycle_partition(K)
        assert all(len(C) >= 7 for C in cycles)  # L is a union of C7s
        assert len(T) + len(cycles) <= G.number_of_nodes() + H.number_of_edges() // 7
    print(f"K7 quotient fixture: {cycle_count:,} simple cycles through length 8; "
          f"{trials} source partitions, {partitions:,} pieces, {links} actual links "
          f"({intersecting} internal intersections)")


def check_exact_quotient_parity():
    B, q = 6, Fraction(1, 5)
    theta = (1 - (1 - 2 * q) ** B) / 2
    cov = q * (1 - q) * (1 - 2 * q) ** (2 * B - 2)
    ea = eb = eab = Fraction(0)
    # Adjacent blocks share exactly one cross edge, and the other incident
    # Bernoulli variables are disjoint.
    for mask in range(1 << (2 * B - 1)):
        bits = [(mask >> i) & 1 for i in range(2 * B - 1)]
        k = sum(bits)
        w = q ** k * (1 - q) ** (2 * B - 1 - k)
        a = (bits[0] + sum(bits[1:B])) % 2
        b = (bits[0] + sum(bits[B:])) % 2
        ea += w * a
        eb += w * b
        eab += w * a * b
    assert ea == eb == theta and eab - ea * eb == cov
    # Exhaust all 2^21 samples in the K7 quotient at q=1/2 using Gray code.
    N = 7
    edges = list(combinations(range(N), 2))
    bits = 0
    hist = Counter([0])
    for t in range(1, 1 << len(edges)):
        j = (t & -t).bit_length() - 1
        u, v = edges[j]
        bits ^= (1 << u) | (1 << v)
        hist[bits.bit_count()] += 1
    for z in range(N + 1):
        expected = comb(N, z) * (1 << (len(edges) - (N - 1))) if z % 2 == 0 else 0
        assert hist[z] == expected
    assert sum(hist.values()) == 1 << 21
    print(f"quotient parity: {1 << 21:,} samples exhausted; exact adjacent covariance {cov}")


def check_long_quotient_toy():
    """The same graph has a bad reservoir and a successful joint choice."""
    N, s = 100, 3
    G = nx.Graph()
    G.add_nodes_from((i, j) for i in range(N) for j in range(s))
    cross = [E((i, 0), ((i + 1) % N, 0)) for i in range(N)]
    G.add_edges_from(tuple(e) for e in cross)
    for i in range(N):
        G.add_edges_from(((i, a), (i, b)) for a, b in combinations(range(s), 2))
    Rbad = set(cross[::2])
    H = G.copy()
    H.remove_edges_from(tuple(e) for e in Rbad)
    local = [[(i, j) for j in range(s)] for i in range(N)]
    z = sum(sum(1 for e in epairs(H.edges()) if len(e & set(V)) == 1) % 2 for V in local)
    assert z == N
    source = [("path", list(e)) for e in cross[1::2]] + [("cycle", V) for V in local]
    assert_partition(epairs(H.edges()), source)
    assert len(source) == G.number_of_nodes() // 2
    assert all(v == 1 for v in Counter(x for typ, P in source if typ == "path" for x in P).values())
    assert len(cross) // N == 1 < z // 2
    # Close the one long source path through one matching edge instead.
    Rgood = {cross[0]}
    Hgood = epairs(G.edges()) - Rgood
    X = graph_from_edges(set(cross) - Rgood)
    u, v = tuple(cross[0])
    P = nx.shortest_path(X, u, v)
    good = [("path", P)] + [("cycle", V) for V in local]
    assert_partition(Hgood, good)
    assert len(good) == 101 < G.number_of_nodes() / 2
    assert path_edges(P) | Rgood == set(cross)
    print("long quotient toy: 50 mandatory inter-block paths vs capacity 1; matching escape uses 101 cycles")


def shifts(length, s, r):
    assert length >= 3 and s % 2 == 1
    if length % 2 == 0:
        a = [r, 1 - r]
    else:
        a = [r, r, 1 - 2 * r]
    while len(a) < length:
        a.extend([r, -r])
    assert len(a) == length and sum(a) % s == 1 % s and a[0] % s == r
    return [x % s for x in a]


def lift_cycle(base, s):
    ell = len(base)
    out = []
    reps = []
    for r in range(s):
        a = shifts(ell, s, r)
        x = 0
        C = []
        for t in range(ell * s):
            j = t % ell
            C.append((base[j], x))
            x = (x + a[j]) % s
        assert x == 0 and len(set(C)) == ell * s
        out.append(C)
        e = E((base[0], r), (base[1], (2 * r) % s))
        assert e in cycle_edges(C)
        reps.append(e)
    assert len(set().union(*reps)) == 2 * s
    return out, reps


def lift_cycle_linear(base, s):
    """Partition a cycle of K_{s,s} links into at most 3s simple cycles.

    For odd s these are the Hamilton lifts.  For even s, first lift the odd
    s-1 labels, use one base cycle on the remaining label, and split each
    mixed double cover into one (odd base length) or two (even) cycles.
    """
    assert s >= 1 and len(base) >= 3
    if s % 2:
        out, _ = lift_cycle(base, s)
    else:
        m = s - 1
        out, _ = lift_cycle(base, m)
        out.append([(v, m) for v in base])
        ell = len(base)
        for r in range(m):
            X = nx.Graph()
            X.add_nodes_from((v, label) for v in base for label in (r, m))
            for j in range(ell):
                u, v = base[j], base[(j + 1) % ell]
                X.add_edge((u, m), (v, r))
                X.add_edge((u, r), (v, m))
            cs = even_cycle_partition(X)
            assert len(cs) == (1 if ell % 2 else 2)
            assert all(len(C) == (2 * ell if ell % 2 else ell) for C in cs)
            out.extend(cs)
    target = {E((base[i], x), (base[(i + 1) % len(base)], y))
              for i in range(len(base)) for x in range(s) for y in range(s)}
    assert len(out) <= 3 * s
    assert all(len(C) >= len(base) for C in out)
    assert_partition(target, [("cycle", C) for C in out])
    return out


def normalized_adjacency(H, nodes):
    A = nx.to_numpy_array(H, nodelist=nodes, dtype=float)
    degrees = A.sum(axis=1)
    assert np.min(degrees) > 0
    return A / np.sqrt(degrees[:, None] * degrees[None, :])


def check_lift_and_absorption():
    checks = 0
    for ell in range(3, 10):
        for s in (3, 5, 7, 9):
            base = list(range(ell))
            cycles, reps = lift_cycle(base, s)
            used = set()
            for C in cycles:
                ee = cycle_edges(C)
                assert not (used & ee)
                used |= ee
            target = {E((base[i], x), (base[(i + 1) % ell], y))
                      for i in range(ell) for x in range(s) for y in range(s)}
            assert used == target and len(used) == ell * s * s
            assert len(reps) == s
            checks += 1
    # K5 has a two-Hamilton-cycle partition.  Deleting the actual lifted
    # cycles leaves arbitrary irregular fibre graphs exactly, not merely up to
    # inclusion.  Numerically test the normalized perturbation estimate.
    base_cycles = [[0, 1, 2, 3, 4], [2, 4, 1, 3, 0]]
    assert len(cycle_edges(base_cycles[0]) | cycle_edges(base_cycles[1])) == 10
    for s in (3, 5, 7):
        F = nx.complete_graph(5)
        nodes = [(i, x) for i in F for x in range(s)]
        G0 = nx.Graph()
        G0.add_nodes_from(nodes)
        for i, j in F.edges():
            G0.add_edges_from(((i, x), (j, y)) for x in range(s) for y in range(s))
        cross = epairs(G0.edges())
        lifts, reps = [], []
        for C in base_cycles:
            lc, lr = lift_cycle(C, s)
            lifts += lc
            reps += lr
        assert len(set().union(*reps)) == 2 * len(reps)  # chosen base edges 01 and 24 are disjoint
        assert_partition(cross, [("cycle", C) for C in lifts])
        G = G0.copy()
        internal = set()
        for i in F:
            for x, y in combinations(range(s), 2):
                if RNG.randrange(3) == 0:
                    internal.add(E((i, x), (i, y)))
        G.add_edges_from(tuple(e) for e in internal)
        assert epairs(G.edges()) - set().union(*(cycle_edges(C) for C in lifts)) == internal
        assert min(dict(G.degree()).values()) >= 4 * s
        assert max(dict(G.degree()).values()) <= 5 * s - 1
        diff = normalized_adjacency(G, nodes) - normalized_adjacency(G0, nodes)
        assert np.max(np.abs(np.linalg.eigvalsh(diff))) <= 2 / 4 + 1e-10
        checks += 1

    # Repeat exact residual deletion for even fibres using the mixed lifts.
    # K5 is a small fixture, not a high-girth asymptotic instance.
    even_residuals = 0
    for s in (2, 4, 6, 8):
        F = nx.complete_graph(5)
        G = nx.Graph()
        G.add_nodes_from((i, x) for i in F for x in range(s))
        for i, j in F.edges():
            G.add_edges_from(((i, x), (j, y)) for x in range(s) for y in range(s))
        cross = epairs(G.edges())
        G0 = G.copy()
        lifts = []
        for C in base_cycles:
            lifts += lift_cycle_linear(C, s)
        assert_partition(cross, [("cycle", C) for C in lifts])
        internal = {E((i, x), (i, y)) for i in F for x, y in combinations(range(s), 2)
                    if RNG.randrange(3) == 0}
        G.add_edges_from(tuple(e) for e in internal)
        nodes = list(G.nodes())
        diff = normalized_adjacency(G, nodes) - normalized_adjacency(G0, nodes)
        assert np.max(np.abs(np.linalg.eigvalsh(diff))) <= 2 / 4 + 1e-10
        deleted = set().union(*(cycle_edges(C) for C in lifts))
        assert epairs(G.edges()) - deleted == internal
        assert all(len(C) >= 5 for C in lifts)
        even_residuals += 1
    print(f"even-fibre cycle-lift residuals: {even_residuals} exact deletions (toy girth)")

    # An edge-cover ownership certificate with arbitrary local fibre graphs:
    # every owned anchor is dense because the entire K_{s,s} is present.
    F = nx.cycle_graph(5)
    cover = {E(0, 1), E(2, 3), E(4, 0)}
    owner = {0: E(0, 1), 1: E(0, 1), 2: E(2, 3), 3: E(2, 3), 4: E(4, 0)}
    for s in (3, 5, 7):
        total = set()
        all_local = {i: {E((i, x), (i, y)) for x, y in combinations(range(s), 2)
                         if RNG.randrange(2)} for i in range(5)}
        anchor_parts = []
        for e in cover:
            i, j = tuple(e)
            X = {E((i, x), (j, y)) for x in range(s) for y in range(s)}
            for v in (i, j):
                if owner[v] == e:
                    X |= all_local[v]
            assert not (X & total)
            total |= X
            J = graph_from_edges(X)
            assert J.number_of_nodes() == 2 * s
            assert min(dict(J.degree()).values()) >= s
            anchor_parts.append(X)
        remainder = set()
        for i, j in F.edges():
            if E(i, j) not in cover:
                remainder |= {E((i, x), (j, y)) for x in range(s) for y in range(s)}
        assert not (remainder & total)
        all_cross = {E((i, x), (j, y)) for i, j in F.edges()
                     for x in range(s) for y in range(s)}
        assert total | remainder == all_cross | set().union(*all_local.values())
        assert len(anchor_parts) * 2 * s <= 2 * 5 * s
        checks += 1
    print(f"odd-fibre Hamilton lifts and anchor ownership: {checks} constructions")
    linear_checks = 0
    for ell in range(3, 10):
        for s in range(1, 11):
            lift_cycle_linear(list(range(ell)), s)
            linear_checks += 1
    print(f"all-parity cycle-of-links lifts: {linear_checks} complete actual edge partitions")


def walecki(s):
    assert s >= 3 and s % 2
    k = (s - 1) // 2
    mod = 2 * k
    out = []
    for i in range(k):
        C = [mod, i]
        for j in range(1, k):
            C += [(i - j) % mod, (i + j) % mod]
        C += [(i - k) % mod]
        assert len(C) == s
        out.append(C)
    assert_partition({E(i, j) for i, j in combinations(range(s), 2)}, [("cycle", C) for C in out])
    return out


def check_dense_union_and_nonmonotone():
    total = 0
    for s in (9, 11, 13, 15, 17):
        C = walecki(s)
        t = min(3, len(C))
        chosen = matching_representatives([cycle_edges(c) for c in C[:t]])
        assert chosen and len(set().union(*chosen)) == 2 * t
        local = set()
        paths = []
        for c, e in zip(C[:t], chosen):
            u, v = tuple(e)
            P = nx.shortest_path(graph_from_edges(cycle_edges(c) - {e}), u, v)
            assert len(P) == s
            assert not (local & path_edges(P))
            local |= path_edges(P)
            paths.append(P)
        H = graph_from_edges(local)
        assert H.number_of_nodes() == s and H.number_of_edges() == t * (s - 1)
        assert min(dict(H.degree()).values()) >= 2 * t - 1
        assert len({P[0] for P in paths} | {P[-1] for P in paths}) == 2 * t
        total += 1
    # tau is emphatically not edge-deletion monotone.
    triangle = nx.complete_graph(3)
    assert len(even_cycle_partition(triangle)) == 1
    path = triangle.copy(); path.remove_edge(0, 1)
    assert nx.is_forest(path) and path.number_of_edges() == 2
    print(f"dense unions of Hamilton paths: {total} exact decompositions; triangle deletion increases tau")


def cycle_single_partition(H):
    """Greedily partition actual edges into simple cycles and singleton edges."""
    K = H.copy()
    out = []
    while True:
        basis = nx.cycle_basis(K)
        if not basis:
            break
        C = basis[0]
        ee = cycle_edges(C)
        out.append(("cycle", C))
        K.remove_edges_from(tuple(e) for e in ee)
    out += [("edge", [u, v]) for u, v in K.edges()]
    assert_partition(epairs(H.edges()), out)
    return out


def check_sparse_base_absorption():
    """Actual full edge partition for C4-free bases; this is not the CFS proof."""
    # A base C5, a private leaf at every cycle vertex, and one extra
    # leaf-to-leaf edge.  The private edges cover the base.  Deleting them
    # leaves exactly one C5 and one singleton, exercising both lift types.
    F = nx.cycle_graph(5)
    F.add_edges_from((i, i + 5) for i in range(5))
    F.add_edge(5, 7)
    assert len(F) == 10 and F.number_of_edges() == 11
    for x, y in combinations(F.nodes(), 2):
        assert len(set(F.neighbors(x)) & set(F.neighbors(y))) <= 1
    cover = {E(i, i + 5) for i in range(5)}
    owner = {v: E(v % 5, v % 5 + 5) for v in F}
    assert epairs(F.edges()) - cover == cycle_edges(list(range(5))) | {E(5, 7)}
    ratios = []
    for s in range(1, 12):
        local = {}
        G = nx.Graph()
        G.add_nodes_from((i, x) for i in F for x in range(s))
        for i in F:
            local[i] = {E((i, x), (i, y)) for x, y in combinations(range(s), 2)
                        if RNG.random() < .47}
            G.add_edges_from(tuple(e) for e in local[i])
        for i, j in F.edges():
            G.add_edges_from(((i, x), (j, y)) for x in range(s) for y in range(s))
        pieces = []
        for e in cover:
            i, j = tuple(e)
            anchor = nx.Graph()
            anchor.add_nodes_from((v, x) for v in (i, j) for x in range(s))
            anchor.add_edges_from(((i, x), (j, y)) for x in range(s) for y in range(s))
            for v in (i, j):
                if owner[v] == e:
                    anchor.add_edges_from(tuple(f) for f in local[v])
            assert min(dict(anchor.degree()).values()) >= s
            pieces += cycle_single_partition(anchor)
        # Lift the remaining C5 by the all-parity construction.
        C = lift_cycle_linear(list(range(5)), s)
        pieces += [("cycle", c) for c in C]
        # Lift the remaining singleton to paired shift Hamilton cycles plus
        # one unmatched shift only when s is odd.
        u, v = 5, 7
        for shift in range(0, s - 1, 2):
            X = nx.Graph()
            X.add_nodes_from((w, x) for w in (u, v) for x in range(s))
            X.add_edges_from(((u, x), (v, (x + a) % s))
                             for a in (shift, shift + 1) for x in range(s))
            cycles = even_cycle_partition(X)
            assert len(cycles) == 1 and len(cycles[0]) == 2 * s
            pieces.append(("cycle", cycles[0]))
        if s % 2:
            pieces += [("edge", [(u, x), (v, (x + s - 1) % s)]) for x in range(s)]
        assert_partition(epairs(G.edges()), pieces)
        assert len(pieces) <= 5 * len(G)  # a finite check, not a uniform theorem
        ratios.append(round(len(pieces) / len(G), 3))
    print(f"sparse-base absorption: 11 actual whole-graph partitions; pieces/n = {ratios}")


def check_asymptotic_arithmetic():
    # Log-domain checks: no huge graph is constructed by these calculations.
    logd = 10 ** 12
    results = []
    for eta in (.10, .40):
        for delta in (.10, .50, .90):
            a = min(eta / 2, (1 - delta) / 8, .25)
            tau = (1 - delta) / 4
            logT = tau * logd
            # log(alpha0^2 mu / 9), with alpha0=d^-a/100 and T~d^tau
            lhs = (1 - delta - 2 * a) * logd - logT - log(90_000)
            rhs = log(10 * logd + logT)
            assert lhs > rhs
            # Compare the LLL success exponent 8 n/d^5 to parity failure N/(144B),
            # with s~sqrt(d), B~d^(3/2), n=N s.
            assert 5 * logd > log(1152) + 2 * logd
            # Boundary ln n = d^((1-delta)/2): weighted capacity grows like
            # a^2 ln d / (kappa^2 ln ln d), despite T=Theta(log d).
            kappa = 2.0
            r = 1 + log(logd + np.e ** np.e)
            log_ratio_idealized = 2 * log(a) + log(logd) - log(r) - 2 * log(kappa)
            assert log_ratio_idealized > log(5120)
            results.append((eta, delta, round(log_ratio_idealized, 2)))
    print(f"log-domain exponent checks: {results} (not explicit finite spectral graphs)")


def main():
    check_weighted_halving()
    check_saturated_core()
    check_rainbow_transversal()
    check_quotient_fixture()
    check_exact_quotient_parity()
    check_long_quotient_toy()
    check_lift_and_absorption()
    check_dense_union_and_nonmonotone()
    check_sparse_base_absorption()
    check_asymptotic_arithmetic()
    print("ALL JOINT-BRIDGE FINITE CHECKS PASSED")


if __name__ == "__main__":
    main()
