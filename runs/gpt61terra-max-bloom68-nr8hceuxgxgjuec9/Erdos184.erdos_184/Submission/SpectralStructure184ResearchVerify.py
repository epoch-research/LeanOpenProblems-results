#!/usr/bin/env python3
"""Finite audits for SpectralStructure184Research.md.

This script checks actual edge ownership, exact rational bridge marginals on a
small two-community example, product-kernel envelopes, original-strength
ledgers, matching lifts, and small Hamming/projective/two-hub instances. It is
not a proof of the asymptotic estimates or of Erdos--Gallai. The capacity and
concentration checks in large logarithmic parameters are numerical sanity
checks; they do not instantiate the astronomically large product graph.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import ceil, comb, exp, isclose, lgamma, log, log2, sqrt
from random import Random

import networkx as nx
import numpy as np

RNG = Random(1842026)


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def path_edges(path):
    assert len(path) >= 2 and len(set(path)) == len(path)
    return {edge(path[i], path[i + 1]) for i in range(len(path) - 1)}


def cycle_edges(cycle):
    assert len(cycle) >= 3 and len(set(cycle)) == len(cycle)
    return {edge(cycle[i], cycle[(i + 1) % len(cycle)])
            for i in range(len(cycle))}


def check_cycle_edges(es):
    g = nx.Graph()
    g.add_edges_from(es)
    assert len(es) >= 3 and nx.is_connected(g)
    assert len(g) == len(es)
    assert all(d == 2 for _, d in g.degree())


def add_piece(seen, piece, cycle=True):
    if cycle:
        check_cycle_edges(piece)
    else:
        assert len(piece) == 1
    assert not seen.intersection(piece)
    seen.update(piece)


def hamming(t, k):
    words = list(product(range(t), repeat=k))
    ids = {x: i for i, x in enumerate(words)}
    G = nx.Graph()
    G.add_nodes_from(range(len(words)))
    lines = []
    for j in range(k):
        other = [i for i in range(k) if i != j]
        for xs in product(range(t), repeat=k - 1):
            w = [0] * k
            for a, value in zip(other, xs):
                w[a] = value
            line = []
            for x in range(t):
                w[j] = x
                line.append(ids[tuple(w)])
            lines.append(tuple(line))
            G.add_edges_from(combinations(line, 2))
    return G, words, ids, lines


def original_strengths_brute(n, edges):
    """Max induced-subgraph mincut for each edge; intended only for n <= 5."""
    edges = list(edges)
    smasks = [(1 << u) | (1 << v) for u, v in edges]
    kap = [0] * len(edges)
    for S in range(1, 1 << n):
        if S.bit_count() < 2:
            continue
        available = [i for i, em in enumerate(smasks) if (em & S) == em]
        if not available:
            continue
        root = S & -S
        other = S ^ root
        b = other
        lam = len(available) + 1
        while True:
            A = b | root
            if A != S:
                B = S ^ A
                cut = sum(bool(smasks[i] & A) and bool(smasks[i] & B)
                          for i in available)
                lam = min(lam, cut)
                if lam == 0:
                    break
            if b == 0:
                break
            b = (b - 1) & other
        for i in available:
            kap[i] = max(kap[i], lam)
    assert all(x >= 1 for x in kap)
    return dict(zip(edges, kap))


def original_strengths_by_cutting(G):
    """Exact strengths via recursive cuts at each integer threshold.

    A witness with mincut >= k cannot cross an induced subgraph cut of size
    < k; conversely, each surviving induced subgraph with mincut >= k is a
    witness for all its edges. The procedure uses the original graph only.
    """
    kap = {edge(*e): 0 for e in G.edges}
    maxdeg = max((d for _, d in G.degree()), default=0)
    for k in range(1, maxdeg + 1):
        todo = [set(G)]
        while todo:
            W = todo.pop()
            if len(W) < 2:
                continue
            H = G.subgraph(W)
            if not nx.is_connected(H):
                todo.extend(set(C) for C in nx.connected_components(H))
                continue
            lam, (A, B) = nx.stoer_wagner(H)
            if lam < k:
                assert A and B and not set(A) & set(B)
                todo.extend((set(A), set(B)))
            else:
                for e in H.edges:
                    kap[edge(*e)] = k
    assert all(k >= 1 for k in kap.values())
    return kap


def rank_ledger_checks():
    """All simple graphs on five vertices, not just a sample of strengths."""
    n = 5
    pairs = list(combinations(range(n), 2))
    tested = 0
    for bits in range(1 << len(pairs)):
        E = [e for i, e in enumerate(pairs) if bits >> i & 1]
        K = original_strengths_brute(n, E)
        G = nx.Graph()
        G.add_nodes_from(range(n))
        G.add_edges_from(E)
        if bits % 32 == 0:
            assert original_strengths_by_cutting(G) == K
        phi = sum((Fraction(1, K[e]) for e in E), Fraction())
        assert phi <= n - nx.number_connected_components(G)
        weights = defaultdict(Fraction)
        for u, v in E:
            a = (u + 3 * v) % 4  # an arbitrary edge-owner partition
            weights[a, u] += Fraction(1, 2 * K[u, v])
            weights[a, v] += Fraction(1, 2 * K[u, v])
        assert sum(weights.values(), Fraction()) == phi

        # Edge-disjoint source paths: greedily concatenate unused edges.
        unused = set(E)
        paths = []
        while unused:
            u, v = min(unused)
            P = [u, v]
            unused.remove((u, v))
            while len(P) < 4:
                cand = [w for w in range(n) if w not in P
                        and edge(P[-1], w) in unused]
                if not cand:
                    break
                w = cand[0]
                unused.remove(edge(P[-1], w))
                P.append(w)
            paths.append(P)
        assert sum(len(path_edges(P)) for P in paths) == len(E)
        # For each path, include endpoints but intentionally omit some interior
        # vertices from the chosen community. It is the clipped M that is used.
        lhs = Fraction()
        count = 0
        for P in paths:
            Va = {P[0], P[-1]}
            Va.update(v for j, v in enumerate(P[1:-1]) if j % 2 == 0)
            Vsize = len(Va)
            M = len(set(P) & Va)
            z2 = min(Fraction(1, Vsize) + Fraction(1, K[e])
                     for e in path_edges(P))
            lhs += M * z2
            count += 1
        assert lhs <= count + 2 * phi
        tested += 1
    print(f'original strength: {tested} graphs on five vertices; exact rank, '
          'ownership, and clipped path-incidence inequalities')


def dyadic_overlay_checks():
    checks = 0
    for h in range(2, 8):
        n = 2 ** h
        expected = set(combinations(range(n), 2))
        seen = set()
        pieces = 0
        support = 0
        phi = Fraction()
        incidence = Fraction()
        rank_cost = Fraction()
        for j in range(1, h + 1):
            s = 2 ** j
            m = s // 2
            for first in range(0, n, s):
                A = list(range(first, first + m))
                B = list(range(first + m, first + s))
                E = {edge(a, b) for a in A for b in B}
                support += s
                phi += Fraction(len(E), n - 1)
                incidence += Fraction(s * m, n - 1)
                if m == 1:
                    add_piece(seen, E, cycle=False)
                    pieces += 1
                else:
                    assert m % 2 == 0
                    charged = Fraction(n-1, s) * Fraction(len(E), n-1)
                    assert charged == Fraction(s, 4)
                    rank_cost += charged
                    for r in range(0, m, 2):
                        C = {edge(A[x], B[(x + r) % m]) for x in range(m)}
                        C |= {edge(A[x], B[(x + r + 1) % m]) for x in range(m)}
                        assert C <= E and len(C) == 2 * m
                        add_piece(seen, C)
                        pieces += 1
        assert seen == expected
        assert support == n * h
        assert phi == Fraction(n, 2) and incidence == n
        assert pieces == n * (h + 1) // 4
        assert rank_cost == Fraction(n * (h-1), 4)

        # The same K_n also has a globally merged Walecki template K_n-M.
        factors, matching = even_complete_factors(n)
        global_seen = set()
        for C in factors:
            add_piece(global_seen, cycle_edges(C))
        for e in matching:
            add_piece(global_seen, {e}, cycle=False)
        assert global_seen == expected
        assert len(factors) + len(matching) == n-1
        charge = Fraction(n-1, n) * Fraction(n*(n-2)//2, n-1)
        assert charge == len(factors)
        checks += 1
    print(f'dyadic clique overlays: {checks} literal biclique partitions, '
          'rank-weighted local costs and exact globally merged templates')


def fixed_heavy_residual_checks():
    """Heavy Hamilton removal can leave dense, low-original-mass cliques."""
    cases = 0
    for t in (3, 5, 7, 9, 11):
        n = t*t
        original_strength = n-1
        seen, cross_cycles = set(), 0
        for groups in odd_complete_cycles(t):
            for j in range(t):
                E = set()
                for i in range(t):
                    shift = j+1 if i == t-1 else j
                    for x in range(t):
                        u = groups[i]*t+x
                        v = groups[(i+1) % t]*t+(x+shift) % t
                        E.add(edge(u, v))
                assert len(E) == n
                add_piece(seen, E)
                assert Fraction(len(E), original_strength) > 1
                cross_cycles += 1
        cross = {edge(a, b) for a, b in combinations(range(n), 2)
                 if a//t != b//t}
        assert seen == cross
        assert cross_cycles == (n-t)//2
        remainder = {edge(a, b) for a, b in combinations(range(n), 2)
                     if a//t == b//t}
        assert not cross & remainder
        assert len(remainder) == n*(t-1)//2
        max_residual_cycle_mass = Fraction(t, original_strength)
        assert max_residual_cycle_mass < 1
        if t >= 5:
            assert max_residual_cycle_mass < Fraction(1, 4)
        if t >= 9:
            assert max_residual_cycle_mass < Fraction(1, 8)
        phi_f = Fraction(len(remainder), original_strength)
        rate = Fraction(original_strength, t)
        recomputed_phi = Fraction(len(remainder), t-1)
        assert recomputed_phi == Fraction(n, 2) and phi_f < recomputed_phi
        assert Fraction(len(cross), original_strength) + phi_f == Fraction(n, 2)
        residual_seen, local_cycles = set(), 0
        for group in range(t):
            for C in odd_complete_cycles(t):
                add_piece(residual_seen, cycle_edges([group*t+x for x in C]))
                local_cycles += 1
        assert residual_seen == remainder
        assert rate*phi_f == local_cycles == (n-t)//2
        assert seen | residual_seen == set(combinations(range(n), 2))
        assert cross_cycles+local_cycles == n-t < n
        cases += 1
    print(f'fixed-original-weight greedy obstruction: {cases} multipartite '
          'Hamilton peelings leave dense low-mass cliques, all rank-paid')


def hamming_geodesic_strength_checks():
    cases = 0
    for t, k in [(3, 2), (3, 3), (4, 2), (5, 2),
                 (3, 4), (4, 4), (5, 4), (6, 2),
                 (4, 3), (3, 5), (4, 5)]:
        G, words, ids, lines = hamming(t, k)
        n, d = len(G), k * (t - 1)
        assert all(deg == d for _, deg in G.degree())
        if n <= 100:
            assert nx.edge_connectivity(G) == d
        assert len(lines) == k * n // t
        assert sum(map(len, lines)) == k * n
        owner = {}
        for B in lines:
            for uv in combinations(B, 2):
                e = edge(*uv)
                assert e not in owner
                owner[e] = True
        assert set(owner) == {edge(*e) for e in G.edges}
        for uv in G.edges:
            u, v = map(lambda i: words[i], uv)
            direction = next(j for j in range(k) if u[j] != v[j])
            routes = [[u, v]]
            for a in range(t):
                if a not in (u[direction], v[direction]):
                    w = list(u)
                    w[direction] = a
                    routes.append([u, tuple(w), v])
            for j in range(k):
                if j == direction:
                    continue
                for a in range(t):
                    if a == u[j]:
                        continue
                    x, y = list(u), list(v)
                    x[j] = y[j] = a
                    routes.append([u, tuple(x), tuple(y), v])
            assert len(routes) == d
            used = set()
            for P in routes:
                es = {edge(ids[P[i]], ids[P[i + 1]]) for i in range(len(P) - 1)}
                assert not used & es
                assert all(G.has_edge(*e) for e in es)
                used |= es
        phi = sum(Fraction(1, d) for _ in G.edges)
        assert phi == Fraction(n, 2)
        local = sum(Fraction(len(B) * (t - 1), d) for B in lines)
        assert local == n
        cases += 1
    print(f'Hamming exact strength: {cases} products; all d edge-disjoint '
          'u--v routes and line incidence/ownership verified')


def overlap_profile_template_checks():
    """Exact all subsets on K3^2 for all templates, plus sampled K3^3 subsets."""
    cases = 0
    for t, k in [(3, 2), (3, 3), (4, 2)]:
        G, words, ids, lines = hamming(t, k)
        n = len(G)
        pairs = list(combinations(range(t), 2))
        for bits in range(1 << len(pairs)):
            base = {e for j, e in enumerate(pairs) if bits >> j & 1}
            template_edges = set()
            for B in lines:
                for a, b in base:
                    template_edges.add(edge(B[a], B[b]))
            # Exact local sparsity constant of the base for epsilon = 1/2.
            gamma = 1.0
            for s in range(1, 1 << t):
                u = s.bit_count()
                m = sum((s >> a & 1) and (s >> b & 1) for a, b in base)
                gamma = max(gamma, m / (u ** 1.5))
            if n <= 16:
                subsets = range(1, 1 << n)
            else:
                subsets = [RNG.randrange(1, 1 << n) for _ in range(250)]
            for mask in subsets:
                u = mask.bit_count()
                if not u:
                    continue
                I = sum(max(0, sum(mask >> x & 1 for x in B) - 1) for B in lines)
                assert I <= 0.5 * u * log2(u) + 1e-9
                m = sum((mask >> a & 1) and (mask >> b & 1)
                        for a, b in template_edges)
                assert m <= 2 * gamma * u ** 1.75 + 1e-8
                cases += 1
    print(f'product sparse template: {cases} graph/subset checks, '
          'including entropy overlap profile and tensorized edge bound')


def matmul(A, B):
    n = len(A)
    return [[sum((A[i][k] * B[k][j] for k in range(n)), Fraction())
             for j in range(n)] for i in range(n)]


def uniformized_kernel(V, edges):
    V = list(V)
    index = {v: i for i, v in enumerate(V)}
    d = Counter(x for e in edges for x in e)
    K = max(d.values())
    P = [[Fraction() for _ in V] for _ in V]
    for u, v in edges:
        i, j = index[u], index[v]
        P[i][j] = P[j][i] = Fraction(1, K)
    for i, v in enumerate(V):
        P[i][i] = Fraction(K - d[v], K)
    assert all(sum(row) == 1 for row in P)
    return P, K, index


def analytic_complete_capacity_check():
    """A genuine finite certificate satisfying the displayed 640 threshold.

    Reservoir K_n minus the one source edge, at n=4096. The proof uses
    exact rational formulas and does not allocate the 4096-by-4096 matrix.
    This is a single dense finite graph, not an asymptotic sparse family.
    """
    n = 4096
    K, L, r = n-1, 2, 1
    assert K >= 640*r*L*L
    # P = (J-I+(e_0-e_1)(e_0-e_1)^T)/(n-1). Its nontrivial
    # eigenvalues are +/-1/(n-1), hence P^2 = J/n + (I-J/n)/(n-1)^2.
    diag = Fraction(1, n-1)
    off = Fraction(1, n) - Fraction(1, n*(n-1)**2)
    assert Fraction(3, 4*n) <= off <= diag <= Fraction(5, 4*n)
    h = [Fraction(1), Fraction(1, n-1), diag]
    p, M, z2 = 1, 2, h[2]
    kappa = n-1
    assert z2 <= Fraction(1, n) + Fraction(1, kappa)
    assert M*z2 <= p + 2*Fraction(n, 2)
    # For every 1<=u<=n, e_R(U)<=binom(u,2)<=32*u^(3/2).
    # Squaring is legitimate because both sides are nonnegative.
    for u in range(1, n+1):
        assert comb(u, 2)**2 <= 32**2*u**3
    source, connector = {(0, 1)}, {(0, 2), (1, 2)}
    assert not source & connector
    check_cycle_edges(source | connector)
    assert comb(n, 2) == len(source | connector) + (comb(n, 2)-3)
    print('full finite certificate: K_4096 minus a source edge, L=2, '
          'K=4095>=2560, exact mixing and (1/2,32)-sparsity')


def analytic_mixed_template_bridge_check():
    """Overlapping actual template and bridge community in one certificate.

    G=K_n, F is its spanning n-cycle, H is one non-cycle edge, and R is
    everything else. On the orthogonal complement of constants, the
    uniformized transition P has norm at most 5/(n-3). This follows from
    P=(J-I-A_F-A_H+D_hold)/(n-3) and the individual norm bounds 1,2,1,1.
    """
    for small in (8, 16, 32):
        C = cycle_edges(list(range(small)))
        h = {edge(0, 2)}
        R = set(combinations(range(small), 2)) - C - h
        P, m, _ = uniformized_kernel(range(small), R)
        X = np.array([[float(x) for x in row] for row in P])
        U = np.full((small, small), 1/small)
        assert m == small-3
        assert np.linalg.norm(X-U, ord=2) <= 5/m + 1e-12
        assert np.max(np.abs(X@X-U)) <= (5/m)**2 + 1e-12

    n = 4096
    m, L, r = n-3, 2, 1
    assert m >= 640*r*L*L
    error = Fraction(25, m*m)
    assert error <= Fraction(1, 4*n)
    h2 = Fraction(1, n) + error
    assert h2 <= Fraction(1, n) + Fraction(1, n-1)
    # The source has original strength n-1; the spectral Z^2 condition uses
    # the original G, not the strength of the depleted graph R union H.
    phi_h = Fraction(1, n-1)
    phi_f = Fraction(n, n-1)
    phi_g = Fraction(n, 2)
    assert 2*h2 <= 1 + 2*phi_h
    assert Fraction(n-1, n)*phi_f == 1
    assert phi_h + phi_f <= phi_g
    assert Fraction(1) + 2*phi_h <= (1 + phi_h)**2
    for u in range(1, n+1):
        assert comb(u, 2)**2 <= 32**2*u**3
    F = cycle_edges(list(range(n)))
    source = {edge(0, 2)}
    connector = {edge(0, 4), edge(2, 4)}
    assert not F & source and not F & connector and not source & connector
    seen = set()
    add_piece(seen, F)
    add_piece(seen, source | connector)
    assert len(seen) == n+3
    print('mixed finite certificate: spanning Hamilton template plus one '
          'spectral bridge in K_4096; K=4093, shared original rank ledger')


def exact_community_bridge(V, edges, demands):
    P, K, index = uniformized_kernel(V, edges)
    n = len(V)
    I = [[Fraction(i == j) for j in range(n)] for i in range(n)]
    powers = [I]

    L = None
    for s in range(1, 30):
        powers.append(matmul(powers[-1], P))
        if all(Fraction(3, 4*n) <= x <= Fraction(5, 4*n)
               for row in powers[-1] for x in row):
            L = s
            break
    assert L is not None
    for _ in range(L):
        powers.append(matmul(powers[-1], P))
    r = max(Counter(v for a, b in demands for v in (a, b)).values())
    total_edge_visits = defaultdict(Fraction)
    for a, b in demands:
        x, y = index[a], index[b]
        den = powers[2*L][x][y]
        assert den > 0
        for s in range(2*L + 1):
            marg = [powers[s][x][z] * powers[2*L-s][z][y] / den
                    for z in range(n)]
            assert sum(marg) == 1
            near = powers[s][x] if s <= L else powers[2*L-s][y]
            assert all(marg[z] <= Fraction(5, 3) * near[z] for z in range(n))
            # Source path is a single edge: both source vertices are endpoints.
            S = {x, y}
            ht = max(max(row) for row in powers[min(s, 2*L-s)])
            assert sum(marg[z] for z in S) <= Fraction(5, 3) * min(1, 2*ht)
            if s == 2*L:
                continue
            for u, v in edges:
                i, j = index[u], index[v]
                prob = (powers[s][x][i] * P[i][j] * powers[2*L-s-1][j][y]
                        + powers[s][x][j] * P[j][i] * powers[2*L-s-1][i][y]) / den
                total_edge_visits[edge(u, v)] += prob
    assert max(total_edge_visits.values()) <= Fraction(20*r*L, 3*K)
    return L, K


def bridge_and_literal_community_checks():
    A, B = set(range(7)), set(range(5, 12))
    source1 = {(0, 1), (2, 3)}
    source2 = {(10, 11)}
    R1 = set(combinations(sorted(A), 2)) - source1
    R2 = set(combinations(sorted(B), 2)) - source2 - {(5, 6)}
    assert not R1 & R2
    assert not (R1 | R2) & (source1 | source2)
    L1, K1 = exact_community_bridge(A, R1, sorted(source1))
    L2, K2 = exact_community_bridge(B, R2, sorted(source2))
    seen = set()
    for P, Q in [([0, 1], [0, 4, 1]),
                 ([2, 3], [2, 5, 3]),
                 ([10, 11], [10, 8, 11])]:
        pe, qe = path_edges(P), path_edges(Q)
        assert not pe & qe and qe <= R1 | R2
        C = pe | qe
        add_piece(seen, C)
    assert (source1 | source2) <= seen
    assert (R1 | R2) - seen == (R1 | R2) - (seen & (R1 | R2))
    # This is a finite check of the exact probabilities, not an instance of
    # the very large numerical K >= 640*r*L^2 sufficient hypothesis.
    assert K1 < 640 * L1**2 and K2 < 640 * L2**2
    print(f'two-community bridges: exact rational marginals/edge loads, '
          f'L=({L1},{L2}), K=({K1},{K2}); three literal simple cycles')


def product_kernel_checks():
    cases = 0
    for t, k in [(4, 2), (4, 3), (5, 2)]:
        H = nx.complete_graph(t)
        H.remove_edge(0, 1)
        A = nx.to_numpy_array(H)
        deg = A.sum(axis=1)
        M = int(max(deg))
        B = np.eye(t) - (np.diag(deg) - A) / M
        eig = np.linalg.eigvalsh(B)
        theta = max(abs(x) for x in eig[:-1])
        assert theta <= 0.5 + 1e-12
        eye = np.eye(t)
        n = t**k
        P = np.zeros((n, n))
        for j in range(k):
            factor = np.array([[1.]])
            for i in range(k):
                factor = np.kron(factor, B if i == j else eye)
            P += factor / k
        assert np.max(np.abs(P - P.T)) < 1e-12
        assert np.max(np.abs(P.sum(axis=1)-1)) < 1e-12
        positive = P - np.diag(np.diag(P))
        assert np.max(positive) <= 1/(k*M) + 1e-12
        L = ceil(2*k*log(16*k*t))
        power = np.eye(n)
        stationary = np.ones((n, n))/n
        for s in range(2*L + 1):
            lam = [theta + (1-theta)*ell/k for ell in range(k + 1)]
            Hs = sum(comb(k, ell) * t**(-ell) * lam[ell]**s
                     for ell in range(k))
            assert np.max(power) <= 1/n + Hs + 1e-11
            relative_error = ((1 + t*exp(-(1-theta)*s/k))**k - 1) / n
            assert np.max(np.abs(power-stationary)) <= relative_error + 1e-11
            if s >= L:
                assert np.min(power) >= 3/(4*n) - 1e-11
                assert np.max(power) <= 5/(4*n) + 1e-11
            if s < 2*L:
                power = power @ P
        # Exact closed form for the weighted heat tail on the bound H_s.
        S = 5
        closed = sum(comb(k, ell) * t**(-ell) * lam[ell]**S *
                     (1 + lam[ell])/(1-lam[ell])**3 for ell in range(k))
        numeric = 0.0
        for s in range(S, S + 500):
            Hs = sum(comb(k, ell) * t**(-ell) * lam[ell]**s
                     for ell in range(k))
            numeric += (s-S+1)**2 * Hs
        assert abs(numeric-closed) <= 1e-8 * max(1.0, closed)
        cases += 1
    print(f'product heat kernels: {cases} full matrices, every time through 2L, '
          'relative mixing and closed-form weighted tails')


def logsumexp(values):
    vals = [v for v in values if v != -float('inf')]
    if not vals:
        return -float('inf')
    m = max(vals)
    return m + log(sum(exp(v - m) for v in vals))


def parameter_and_weighted_sums():
    # Test the all-orders inequalities algebraically and in log-domain; the
    # graph itself is not instantiated. A=16, delta=1/2 is the user's scale.
    A, delta = 16.0, 0.5
    gap = A*(1-delta) - (2+delta)
    assert gap > 0
    b = ((1-delta)-delta/A)/4
    assert b > 1/(2*A)
    S = ceil(4/b)
    for k in (64, 256, 1024, 4096, 65536):
        logt = A*log(k)
        t = exp(logt)
        logn = k*logt
        logd = log(k)+logt  # replaces log(k*(t-1)) by its upper bound
        T = ceil(logn/log(2))
        # Safe lower mu and exact numerical theta estimate up to rounding.
        q = exp(-delta*logd)
        mu = (t-1)*q/T
        a = 10*sqrt(mu*log(2*t*T))
        theta_est = 6*a/mu + 2/(t-1)
        L = ceil(2*k*log(16*k*t))
        # CFS endpoint quota has this scale; constants are deliberately not
        # inferred from this toy numerical check.
        r = ceil(1 + log2(1 + logn/log(2)))
        K_lower = k*max(0.0, mu-a)
        if k == 65536:
            assert theta_est <= exp(-b*logt)
            assert K_lower >= 640*r*L*L
        theta = exp(-b*logt)
        logs = []
        for ell in range(k):
            lam = theta + (1-theta)*ell/k
            weight = (lgamma(k+1)-lgamma(ell+1)-lgamma(k-ell+1)
                      -ell*logt)
            logs.append(weight + S*log(lam) + log(1+lam) - 3*log(1-lam))
        log_moment_times_d = logd + logsumexp(logs)
        assert log_moment_times_d < log(100)
        # Baseline term d L^2/n is checked in logarithmic arithmetic.
        assert logd + 2*log(L) - logn < log(100)
    for _ in range(1000):
        p = RNG.uniform(0.01, 100)
        b0 = RNG.uniform(0.0001, 100)
        total = sum(min(p * 2**(-j), b0) for j in range(200))
        assert total <= (2 + sqrt(2))*sqrt(p*b0) + 1e-10
    print('weighted heat arithmetic: five log-domain product parameter sets, '
          'one satisfying the explicit proxy capacity; 1,000 dyadic Cauchy checks')


def matching_lift_exhaustive():
    t = 4
    base_pairs = list(combinations(range(t), 2))
    checked = 0
    for code in range(3**len(base_pairs)):
        z = code
        base = []
        lifted = []
        for a, b in base_pairs:
            state, z = z % 3, z // 3
            if state:
                base.append((a, b))
                swap = state - 1
                for i in range(2):
                    lifted.append(edge(2*a+i, 2*b+(i ^ swap)))
        for U in range(1, 1 << (2*t)):
            counts = [((U >> (2*i)) & 1) + ((U >> (2*i+1)) & 1)
                      for i in range(t)]
            eU = sum((U >> u & 1) and (U >> v & 1) for u, v in lifted)
            layers = sum(sum(counts[a] >= h and counts[b] >= h for a, b in base)
                         for h in (1, 2))
            assert eU <= layers
            assert sum(counts) == U.bit_count()
            for p in (1.25, 1.5, 1.75):
                layer_sizes = [sum(x >= h for x in counts) for h in (1, 2)]
                assert sum(x**p for x in layer_sizes) <= U.bit_count()**p + 1e-10
            checked += 1
    print(f'matching lifts: {3**len(base_pairs)} bases/lifts, {checked} subsets; '
          'layer-cake and convexity checked')


def odd_complete_cycles(v):
    assert v >= 3 and v % 2 == 1
    m, q, inf = (v-1)//2, v-1, v-1
    cycles = []
    for j in range(m):
        C = [inf, j]
        for h in range(1, m):
            C += [(j-h) % q, (j+h) % q]
        C.append((j-m) % q)
        cycles.append(C)
    return cycles


def even_complete_factors(v):
    """Literal Walecki Hamilton cycles plus one perfect matching of K_v."""
    assert v >= 4 and v % 2 == 0
    m, q, inf = v//2, v-1, v-1
    cycles = []
    for i in range(m-1):
        C = [inf, i]
        for h in range(1, m):
            C += [(i-h) % q, (i+h) % q]
        cycles.append(C)
    factor_edges = [cycle_edges(C) for C in cycles]
    union = set().union(*factor_edges)
    assert sum(map(len, factor_edges)) == len(union)
    matching = set(combinations(range(v), 2)) - union
    assert len(matching) == v//2
    assert len(set().union(*map(set, matching))) == v
    return cycles, matching


def complete_factors_and_matching(t):
    if t % 2:
        factors, matching = odd_complete_cycles(t), set()
    else:
        factors, matching = even_complete_factors(t)
    seen = set()
    for C in factors:
        add_piece(seen, cycle_edges(C))
    for e in matching:
        add_piece(seen, {e}, cycle=False)
    assert seen == set(combinations(range(t), 2))
    return factors, matching


def lift_complete_cycles(G, v, sheets):
    seen = set()
    count = 0
    for C in odd_complete_cycles(v):
        base_edges = cycle_edges(C)
        sub = nx.Graph()
        sub.add_edges_from((u, w) for u, w in G.edges
                           if edge(u // sheets, w // sheets) in base_edges)
        assert len(sub) == len(G) and all(d == 2 for _, d in sub.degree())
        comps = list(nx.connected_components(sub))
        assert len(comps) <= sheets
        for W in comps:
            E = {edge(*e) for e in sub.subgraph(W).edges}
            assert len(E) >= v and len(E) % v == 0
            add_piece(seen, E)
            count += 1
    assert seen == {edge(*e) for e in G.edges}
    assert count <= sheets*(v-1)//2 < len(G)/2
    return count


def fano_cover(sheets, seed):
    rng = Random(seed)
    blocks = []
    lines = [{i, (i+1) % 7, (i+3) % 7} for i in range(7)]
    for L in lines:
        perms = {}
        for point in sorted(L):
            perm = list(range(sheets))
            rng.shuffle(perm)
            perms[point] = perm
        for sheet in range(sheets):
            blocks.append(tuple(point*sheets + perms[point][sheet]
                                for point in sorted(L)))
    G = nx.Graph()
    G.add_nodes_from(range(7*sheets))
    owner = {}
    for j, block in enumerate(blocks):
        for uv in combinations(block, 2):
            e = edge(*uv)
            assert e not in owner
            owner[e] = j
            G.add_edge(*e)
    assert all(d == 6 for _, d in G.degree())
    assert all(sum(v in B for B in blocks) == 3 for v in G)
    for a, b in combinations(range(7), 2):
        cross = [(u, v) for u, v in G.edges
                 if edge(u//sheets, v//sheets) == (a, b)]
        assert len(cross) == sheets
    return G, blocks


def cover_and_projective_checks():
    cases = 0
    connected = 0
    for s in (1, 2, 3, 5):
        for seed in range(12):
            G, blocks = fano_cover(s, 1000*s+seed)
            if nx.is_connected(G):
                connected += 1
            # Compute original strengths rather than silently assigning degree
            # six to covers which might have smaller strong components.
            K = original_strengths_by_cutting(G)
            phi = sum((Fraction(1, K[edge(*e)]) for e in G.edges), Fraction())
            assert phi <= len(G) - nx.number_connected_components(G)
            if nx.is_connected(G) and nx.edge_connectivity(G) == 6:
                assert all(k == 6 for k in K.values())
                assert phi == Fraction(len(G), 2)
            assert sum(map(len, blocks)) == 3*len(G)
            count = lift_complete_cycles(G, 7, s)
            assert count <= Fraction(max(K.values()), 7) * phi
            assert count < len(G)/2
            cases += 1
    # The lifted source paths in a cyclic triangle cover cannot be closed
    # individually by the lifted final base edge, but together form one cycle.
    for s in (2, 3, 5, 8):
        G = nx.Graph()
        for i in range(s):
            G.add_edges_from([((0, i), (1, i)), ((1, i), (2, i)),
                              ((2, i), (0, (i+1) % s))])
        assert nx.is_connected(G) and all(d == 2 for _, d in G.degree())
        assert all(not G.has_edge((0, i), (2, i)) for i in range(s))
        assert len(G) == G.number_of_edges() == 3*s
    print(f'projective-cover controls: {cases} Fano incidence lifts '
          f'({connected} connected), actual base-cycle lifts, plus four '
          'nontrivial-monodromy path examples')


def torus_cycles(t):
    """The t-1 diagonal switches give two Hamilton cycles of C_t square C_t."""
    assert t >= 3
    H = {edge((i, j), ((i+1) % t, j)) for i in range(t) for j in range(t)}
    V = {edge((i, j), (i, (j+1) % t)) for i in range(t) for j in range(t)}
    original = H | V
    assert not H & V
    for i in range(t-1):
        hh = {edge((i, i), (i+1, i)), edge((i, i+1), (i+1, i+1))}
        vv = {edge((i, i), (i, i+1)), edge((i+1, i), (i+1, i+1))}
        assert hh <= H and vv <= V
        H, V = (H-hh) | vv, (V-vv) | hh
    assert not H & V and H | V == original
    assert len(H) == len(V) == t*t
    check_cycle_edges(H)
    check_cycle_edges(V)
    return H, V


def torus3_cycles():
    return torus_cycles(3)


def triple_torus_cycles(t):
    """Literal small C_t^3 Hamilton decompositions; no solver at runtime."""
    fixtures = {
        3: [
            [0, 9, 12, 21, 18, 20, 19, 22, 23, 26, 25, 24, 6, 7, 8,
             17, 15, 16, 13, 14, 5, 2, 11, 10, 1, 4, 3],
            [0, 6, 8, 26, 20, 23, 21, 22, 25, 19, 18, 24, 15, 12, 3,
             5, 4, 13, 10, 9, 11, 14, 17, 16, 7, 1, 2],
            [0, 1, 19, 10, 16, 25, 7, 4, 22, 13, 12, 14, 23, 5, 8,
             2, 20, 11, 17, 26, 24, 21, 3, 6, 15, 9, 18],
        ],
        4: [
            [0, 16, 20, 24, 25, 21, 17, 1, 13, 12, 8, 56, 59, 58, 57,
             53, 54, 50, 49, 33, 34, 46, 62, 14, 30, 18, 19, 35, 51,
             55, 52, 48, 32, 36, 40, 44, 60, 61, 45, 29, 28, 31, 27,
             11, 10, 9, 5, 6, 2, 3, 15, 63, 47, 43, 39, 38, 37, 41, 42,
             26, 22, 23, 7, 4],
            [0, 48, 51, 63, 59, 55, 54, 58, 62, 50, 2, 18, 22, 6, 7,
             3, 19, 16, 17, 33, 32, 35, 34, 38, 42, 43, 40, 41, 57, 9,
             25, 29, 13, 61, 49, 53, 52, 56, 60, 12, 28, 44, 45, 46,
             47, 31, 30, 26, 10, 14, 15, 11, 8, 24, 27, 23, 39, 36,
             37, 21, 20, 4, 5, 1],
            [0, 12, 15, 31, 19, 23, 20, 36, 52, 4, 8, 9, 13, 14, 2, 1,
             49, 48, 60, 63, 62, 61, 57, 56, 40, 24, 28, 16, 32, 44,
             47, 35, 39, 55, 7, 11, 59, 43, 27, 26, 25, 41, 45, 33,
             37, 53, 5, 21, 22, 38, 54, 6, 10, 58, 42, 46, 30, 29,
             17, 18, 34, 50, 51, 3],
        ],
    }
    words = list(product(range(t), repeat=3))
    pieces, seen = [], set()
    for fixture in fixtures[t]:
        assert sorted(fixture) == list(range(t**3))
        E = cycle_edges([words[i] for i in fixture])
        add_piece(seen, E)
        pieces.append(E)
    expected = set()
    for w in words:
        for j in range(3):
            x = list(w)
            x[j] = (x[j]+1) % t
            expected.add(edge(w, tuple(x)))
    assert seen == expected
    return pieces


def paired_hamming_templates(t, k):
    """Return actual per-fiber Hamilton-cycle templates and matching remainder."""
    assert t >= 3 and k >= 2 and k % 2 == 0
    G, words, ids, lines = hamming(t, k)
    factors, matching = complete_factors_and_matching(t)
    torus = torus_cycles(t)
    groups = []
    all_template_edges = set()
    for j in range(0, k, 2):
        others = [a for a in range(k) if a not in (j, j+1)]
        for values in product(range(t), repeat=k-2):
            fixed = [0]*k
            for a, value in zip(others, values):
                fixed[a] = value
            group_edges, pieces = set(), []
            for factor in factors:
                for C in torus:
                    mapped = set()
                    for (a, b), (c, d) in C:
                        x, y = fixed.copy(), fixed.copy()
                        x[j], x[j+1] = factor[a], factor[b]
                        y[j], y[j+1] = factor[c], factor[d]
                        mapped.add(edge(ids[tuple(x)], ids[tuple(y)]))
                    assert len(mapped) == t*t
                    add_piece(group_edges, mapped)
                    pieces.append(mapped)
            assert len(pieces) == (t-1 if t % 2 else t-2)
            assert not all_template_edges & group_edges
            all_template_edges |= group_edges
            vertices = {v for e in group_edges for v in e}
            assert len(vertices) == t*t
            groups.append((group_edges, pieces, vertices))
    full_edges = {edge(*e) for e in G.edges}
    assert all_template_edges <= full_edges
    remainder = full_edges - all_template_edges
    expected_remainder = {edge(line[a], line[b])
                          for line in lines for a, b in matching}
    assert remainder == expected_remainder
    return G, words, groups, remainder


def paired_hamming_rank_checks():
    cases = [(3, 2), (3, 4), (5, 4), (4, 2), (4, 4), (6, 2)]
    total_cycles = 0
    for t, k in cases:
        G, words, groups, remainder = paired_hamming_templates(t, k)
        n, d = len(G), k*(t-1)
        assert n == t**k and all(deg == d for _, deg in G.degree())
        phi_f = Fraction()
        count = 0
        for E, pieces, vertices in groups:
            # The route construction already proved kappa_X(e)=d.
            phi = Fraction(len(E), d)
            assert Fraction(d, t*t)*phi == len(pieces)
            phi_f += phi
            count += len(pieces)
        phi_r = Fraction(len(remainder), d)
        assert phi_f + phi_r == Fraction(n, 2)
        assert sum(len(v) for _, _, v in groups) == k*n//2
        assert count == Fraction(k*n*(t-1 if t % 2 else t-2), 2*t*t)
        if t % 2:
            assert not remainder
        else:
            R = nx.Graph()
            R.add_nodes_from(G)
            R.add_edges_from(remainder)
            assert all(deg == k for _, deg in R.degree())
            comps = list(nx.connected_components(R))
            assert len(comps) == (t//2)**k
            cube = nx.hypercube_graph(k)
            assert all(len(W) == 2**k and nx.is_isomorphic(R.subgraph(W), cube)
                       for W in comps)
            # The entire union, not a support sum, has codegree at most two.
            nbr = {v: set(R.neighbors(v)) for v in R}
            assert all(len(nbr[u] & nbr[v]) <= 2 for u, v in combinations(R, 2))
        total_cycles += count
    print(f'rank-paid Hamming templates: {len(cases)} odd/even paired products, '
          f'{total_cycles} actual Hamilton cycles; one globally sparse cube '
          'remainder in each even case')


def triple_hamming_rank_checks():
    """Odd-dimensional products, including an actual pair/triple mixture."""
    cases = [(3, 3), (4, 3), (3, 5), (4, 5)]
    total_cycles = 0
    for t, k in cases:
        G, words, ids, lines = hamming(t, k)
        factors, matching = complete_factors_and_matching(t)
        blocks = [tuple(range(j, j+2)) for j in range(0, k-3, 2)]
        blocks.append(tuple(range(k-3, k)))
        assert sorted(j for block in blocks for j in block) == list(range(k))
        n, d = len(G), k*(t-1)
        all_template_edges = set()
        support, count = 0, 0
        for block in blocks:
            h = len(block)
            shape = torus_cycles(t) if h == 2 else triple_torus_cycles(t)
            others = [j for j in range(k) if j not in block]
            for values in product(range(t), repeat=k-h):
                fixed = [0]*k
                for j, value in zip(others, values):
                    fixed[j] = value
                local = set()
                for factor in factors:
                    for C in shape:
                        mapped = set()
                        for a, b in C:
                            x, y = fixed.copy(), fixed.copy()
                            for z, j in enumerate(block):
                                x[j], y[j] = factor[a[z]], factor[b[z]]
                            mapped.add(edge(ids[tuple(x)], ids[tuple(y)]))
                        assert len(mapped) == t**h
                        add_piece(local, mapped)
                        count += 1
                assert Fraction(d, t**h)*Fraction(len(local), d) == h*len(factors)
                assert not all_template_edges & local
                all_template_edges |= local
                support += t**h
        expected = {edge(*e) for e in G.edges}
        assert all_template_edges <= expected
        remainder = expected-all_template_edges
        assert remainder == {edge(line[a], line[b])
                             for line in lines for a, b in matching}
        assert Fraction(len(all_template_edges)+len(remainder), d) == Fraction(n, 2)
        assert support == (k//2)*n
        assert count == sum((n//t**len(B))*len(B)*len(factors) for B in blocks)
        if t % 2:
            assert not remainder
        else:
            R = nx.Graph()
            R.add_nodes_from(G)
            R.add_edges_from(remainder)
            assert all(deg == k for _, deg in R.degree())
            comps = list(nx.connected_components(R))
            assert len(comps) == (t//2)**k
            cube = nx.hypercube_graph(k)
            assert all(len(W) == 2**k and nx.is_isomorphic(R.subgraph(W), cube)
                       for W in comps)
            nbr = {v: set(R.neighbors(v)) for v in R}
            assert all(len(nbr[u] & nbr[v]) <= 2 for u, v in combinations(R, 2))
        total_cycles += count
    print(f'odd-dimensional Hamming templates: {len(cases)} products, '
          f'{total_cycles} literal cycles from pair/triple fiber mixtures')


def arbitrary_torus_cover_checks():
    """Random full covers of K_3 square K_3, with exact original strengths."""
    base_cycles = []
    for C in torus3_cycles():
        base_cycles.append({edge(3*a+b, 3*c+d) for (a, b), (c, d) in C})
    assert not base_cycles[0] & base_cycles[1]
    base_edges = base_cycles[0] | base_cycles[1]
    cases, total_cycles = 0, 0
    for sheets in (1, 2, 3, 5):
        for seed in range(8):
            rng = Random(30000 + 100*sheets + seed)
            G = nx.Graph()
            G.add_nodes_from(range(9*sheets))
            for a, b in sorted(base_edges):
                perm = list(range(sheets))
                rng.shuffle(perm)
                G.add_edges_from((a*sheets+i, b*sheets+perm[i])
                                 for i in range(sheets))
            assert all(deg == 4 for _, deg in G.degree())
            K = original_strengths_by_cutting(G)
            phi = sum((Fraction(1, K[edge(*e)]) for e in G.edges), Fraction())
            assert phi <= len(G)-nx.number_connected_components(G)
            seen, count = set(), 0
            for C in base_cycles:
                H = nx.Graph()
                H.add_nodes_from(G)
                H.add_edges_from((u, v) for u, v in G.edges
                                 if edge(u//sheets, v//sheets) in C)
                assert all(deg == 2 for _, deg in H.degree())
                for W in nx.connected_components(H):
                    E = {edge(*e) for e in H.subgraph(W).edges}
                    assert len(E) >= 9 and len(E) % 9 == 0
                    add_piece(seen, E)
                    count += 1
            assert seen == {edge(*e) for e in G.edges}
            assert count <= Fraction(max(K.values()), 9)*phi
            total_cycles += count
            cases += 1
    print(f'arbitrary torus covers: {cases} matching covers, {total_cycles} '
          'actual lifted cycles; exact recursive-cut original-strength charges')


def two_hub_checks():
    r, s, d = 4, 9, 4
    hubs = ((0, 0), (1, 1))
    words = list(product(range(3), repeat=2))
    private = [x for x in words if x not in hubs]
    maps = []
    for j in range(r):
        mp = {hubs[0]: 0, hubs[1]: 1}
        mp.update({w: 2+j*len(private)+i for i, w in enumerate(private)})
        maps.append(mp)
    G = nx.Graph()
    G.add_nodes_from(range(2+r*(s-2)))
    cells = []
    pieces = set()
    for mp in maps:
        H = nx.Graph()
        H.add_nodes_from(mp.values())
        for a, b in combinations(words, 2):
            if sum(x != y for x, y in zip(a, b)) == 1:
                H.add_edge(mp[a], mp[b])
        assert nx.edge_connectivity(H) == d
        cell_edges = {edge(*e) for e in H.edges}
        assert not pieces & cell_edges
        pieces |= cell_edges
        G.add_edges_from(cell_edges)
        cells.append(H)
    assert nx.node_connectivity(G) == 2
    J = G.copy(); J.remove_nodes_from([0, 1])
    assert nx.number_connected_components(J) == r
    assert all(G.degree(v) == d for v in G if v not in (0, 1))
    assert G.degree(0) == G.degree(1) == r*d
    assert sum(len(H) for H in cells) == len(G)+2*(r-1)
    seen = set()
    for mp in maps:
        for C in torus3_cycles():
            mapped = {edge(mp[a], mp[b]) for a, b in C}
            add_piece(seen, mapped)
    assert seen == {edge(*e) for e in G.edges}
    phi = Fraction(G.number_of_edges(), d)
    assert phi == Fraction(r*s, 2)
    assert Fraction(d, s)*phi == len(cells)*2 == 8 < len(G)
    for C in nx.cycle_basis(G):
        owners = {j for j, mp in enumerate(maps)
                  if set(C) & set(mp.values()) - {0, 1}}
        assert len(owners) <= 2
    demands = r*(s-2)//2
    assert demands == 14 and d == 4 and 2*d == 8
    print('two-hub system: 30 vertices, four edge-disjoint 9-vertex cells, '
          'eight rank-paid cycles; 14 cross-cell demands versus capacity at most eight')


def two_hub_fine_template_checks():
    t, k, r = 3, 4, 3
    base, words, groups, remainder = paired_hamming_templates(t, k)
    assert not remainder
    s, d = len(base), k*(t-1)
    h0, h1 = words.index((0, 0, 0, 0)), words.index((1, 1, 0, 0))
    assert not base.has_edge(h0, h1)
    private = [v for v in base if v not in (h0, h1)]
    G = nx.Graph()
    n = 2+r*(s-2)
    G.add_nodes_from(range(n))
    seen, support, count = set(), 0, 0
    for cell in range(r):
        mp = {h0: 0, h1: 1}
        mp.update({v: 2+cell*len(private)+i for i, v in enumerate(private)})
        cell_edges = {edge(mp[u], mp[v]) for u, v in base.edges}
        assert not cell_edges & {edge(*e) for e in G.edges}
        G.add_edges_from(cell_edges)
        for E, pieces, vertices in groups:
            mapped_edges = {edge(mp[u], mp[v]) for u, v in E}
            mapped_vertices = {mp[v] for v in vertices}
            assert len(mapped_vertices) == t*t
            assert Fraction(d, t*t)*Fraction(len(mapped_edges), d) == len(pieces)
            local_seen = set()
            for C in pieces:
                Q = {edge(mp[u], mp[v]) for u, v in C}
                add_piece(local_seen, Q)
                add_piece(seen, Q)
                count += 1
            assert local_seen == mapped_edges
            support += len(mapped_vertices)
    assert seen == {edge(*e) for e in G.edges}
    assert all(G.degree(v) == d for v in G if v not in (0, 1))
    assert G.degree(0) == G.degree(1) == r*d
    assert all(u not in (0, 1) or v not in (0, 1) for u, v in G.edges)
    J = G.copy()
    J.remove_nodes_from((0, 1))
    assert nx.number_connected_components(J) == r
    phi = Fraction(G.number_of_edges(), d)
    assert phi == Fraction(r*s, 2)
    assert count == Fraction(d, t*t)*phi == 108
    assert support == (k//2)*r*s == 486 and n == 239
    print('two-hub fine templates: 239 vertices, 486 total fiber support, '
          '108 literal rank-paid cycles with shared hubs')


def main():
    rank_ledger_checks()
    dyadic_overlay_checks()
    fixed_heavy_residual_checks()
    hamming_geodesic_strength_checks()
    overlap_profile_template_checks()
    bridge_and_literal_community_checks()
    analytic_complete_capacity_check()
    analytic_mixed_template_bridge_check()
    product_kernel_checks()
    parameter_and_weighted_sums()
    matching_lift_exhaustive()
    paired_hamming_rank_checks()
    triple_hamming_rank_checks()
    arbitrary_torus_cover_checks()
    cover_and_projective_checks()
    two_hub_checks()
    two_hub_fine_template_checks()
    print('All finite audits passed. No finite test proves the universal conjecture.')


if __name__ == '__main__':
    main()
