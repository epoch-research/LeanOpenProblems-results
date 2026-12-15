#!/usr/bin/env python3
"""Finite and numerical audits for SampleRegularize184Research.md.

These toy cases deliberately do not satisfy the enormous asymptotic threshold
of the theorem. They check the deterministic bookkeeping, not the theorem's
probability or its unspecified inverse-mixing constant.
"""
import itertools
import math
import random
from collections import Counter

import networkx as nx
import numpy as np


def graph_bits(graph):
    vertices = list(graph.nodes())
    index = {v: i for i, v in enumerate(vertices)}
    adj = [0] * len(vertices)
    for u, v in graph.edges():
        i, j = index[u], index[v]
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    return adj


def edges_in(adj, subset):
    return sum((adj[v] & subset).bit_count() for v in range(len(adj)) if subset >> v & 1) // 2


def cross(adj, left, right):
    return sum((adj[v] & right).bit_count() for v in range(len(adj)) if left >> v & 1)


def connected(adj, subset):
    if not subset:
        return False
    seen = subset & -subset
    while True:
        expansion = seen
        for v in range(len(adj)):
            if seen >> v & 1:
                expansion |= adj[v] & subset
        if expansion == seen:
            return seen == subset
        seen = expansion


def induced_components(adj, subset):
    result = []
    todo = subset
    while todo:
        component = todo & -todo
        while True:
            nxt = component
            for v in range(len(adj)):
                if component >> v & 1:
                    nxt |= adj[v] & subset
            if nxt == component:
                break
            component = nxt
        result.append(component)
        todo &= ~component
    return result


def nontrivial_radius(adj):
    n = len(adj)
    matrix = np.array([[(adj[i] >> j) & 1 for j in range(n)] for i in range(n)], dtype=float)
    eig = np.linalg.eigvalsh(matrix)
    return max(abs(eig[0]), abs(eig[-2])) / eig[-1]


def sample_from_mask(n, edges, code):
    adj = [0] * n
    for i, (u, v) in enumerate(edges):
        if code >> i & 1:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    return adj


def audit_one(G, R, sparsity_numerator, sparsity_denominator, counts, spectral=False):
    # q=1/2, alpha0=1/2, alpha=2/5, and power p=3/2.
    n = len(G)
    d = G[0].bit_count()
    assert all(g.bit_count() == d for g in G)
    assert all(R[v] & ~G[v] == 0 for v in range(n))
    k = d / 2
    alpha0, alpha = 0.5, 0.4
    rho = nontrivial_radius(G)
    allv = (1 << n) - 1
    Zc = Zs = 0
    for S in range(1, 1 << n):
        s = S.bit_count()
        if not connected(G, S):
            continue
        if s <= n // 2:
            cg = cross(G, S, allv ^ S)
            cr = cross(R, S, allv ^ S)
            # |cr - cg/2| > (1/2)(cg/2), calculated exactly.
            if 2 * abs(2 * cr - cg) > cg:
                Zc |= S
        er = edges_in(R, S)
        # er > K s^(3/2), with K = numerator/denominator.
        if (er * sparsity_denominator) ** 2 > sparsity_numerator ** 2 * s ** 3:
            Zs |= S
    Z = Zc | Zs
    outside = allv ^ Z

    # All-subset extension of connected-cut events, including disconnected G[S].
    for S in range(1, 1 << n):
        if S & Z or S.bit_count() > n // 2:
            continue
        comps = induced_components(G, S)
        if len(comps) > 1:
            counts['disconnected_component_checks'] += 1
        assert sum(cross(G, C, allv ^ C) for C in comps) == cross(G, S, allv ^ S)
        assert sum(cross(R, C, allv ^ C) for C in comps) == cross(R, S, allv ^ S)
        cg, cr = cross(G, S, allv ^ S), cross(R, S, allv ^ S)
        assert 2 * abs(2 * cr - cg) <= cg
        s = S.bit_count()
        er = edges_in(R, S)
        rhs = k * (s * s / n + rho * s) + 2 * alpha0 * k * s
        assert 2 * er <= rhs + 1e-9
        counts['good_cut_and_density_bounds'] += 1

    # Remove any vertex with >= alpha*k neighbors in the current deleted set.
    T = 0
    while True:
        deleted = Z | T
        v = next((v for v in range(n)
                  if not (deleted >> v & 1) and 5 * (R[v] & deleted).bit_count() >= d), None)
        if v is None:
            break
        T |= 1 << v
    F = Z | T
    W = allv ^ F
    t = T.bit_count()
    assert 5 * (cross(R, T, Z) + edges_in(R, T)) >= d * t
    for v in range(n):
        if W >> v & 1:
            assert 5 * (R[v] & F).bit_count() < d
            degR = R[v].bit_count()
            degW = (R[v] & W).bit_count()
            assert (1 - alpha0 - alpha) * k - 1e-9 <= degW <= (1 + alpha0) * k + 1e-9
            assert abs(degR - k) <= alpha0 * k + 1e-9

    m = W.bit_count()
    if Z and W:
        counts['nonempty_exception_and_core'] += 1
    if T and W:
        counts['nonempty_cascade_and_core'] += 1
    if Zs:
        counts['nonempty_density_exception'] += 1
    if not W:
        counts['empty_toy_core'] += 1
        return
    f = F.bit_count() / n
    beta = alpha + alpha0 + rho + f
    for S in range(1, 1 << n):
        if S & ~W:
            continue
        s = S.bit_count()
        er = edges_in(R, S)
        assert (er * sparsity_denominator) ** 2 <= sparsity_numerator ** 2 * s ** 3
        cs = cross(R, S, W ^ S)
        predicted = k * s * (1 - s / m)
        assert abs(cs - predicted) <= beta * k * min(s, m-s) + 1e-8
        degree_sum = sum((R[v] & W).bit_count() for v in range(n) if S >> v & 1)
        quad = degree_sum - cs - k * s * s / m
        assert abs(quad) <= 2 * beta * k * s + 1e-8
        counts['core_sparsity_cut_quadratic_checks'] += 1

    if spectral and m >= 2:
        vertices = [v for v in range(n) if W >> v & 1]
        A = np.array([[(R[u] >> v) & 1 for v in vertices] for u in vertices], dtype=float)
        degrees = A.sum(axis=1)
        assert min(degrees) > 0
        B = A - (k / m) * np.ones((m, m))
        norm = A / np.sqrt(degrees[:, None] * degrees[None, :])
        rankvec = np.sqrt(k / m) / np.sqrt(degrees)
        error = norm - np.outer(rankvec, rankvec)
        eig = np.linalg.eigvalsh(norm)
        err = max(abs(np.linalg.eigvalsh(error)))
        assert abs(eig[-1] - 1) < 1e-8
        assert max(abs(eig[:-1])) <= err + 1e-8
        # Test the combinatorial estimates which are the input to Bilu--Linial.
        for X in range(1, 1 << m):
            Yrest = ((1 << m) - 1) ^ X
            Y = Yrest
            while Y:
                xx, yy = X.bit_count(), Y.bit_count()
                value = sum(B[i, j] for i in range(m) if X >> i & 1
                            for j in range(m) if Y >> j & 1)
                assert abs(value) <= 2 * beta * k * (xx + yy) + 1e-8
                assert abs(value) <= 3 * k * min(xx, yy) + 1e-8
                assert abs(value) <= math.sqrt(12 * beta) * k * math.sqrt(xx * yy) + 1e-8
                counts['disjoint_discrepancy_checks'] += 1
                Y = (Y - 1) & Yrest
        counts['rank_one_spectral_checks'] += 1


def finite_core_audits():
    counts = Counter()
    prism = nx.circular_ladder_graph(3)
    for host in (prism, nx.complete_graph(5)):
        G = graph_bits(host)
        edges = [(u, v) for u in range(len(G)) for v in range(u + 1, len(G)) if G[u] >> v & 1]
        for code in range(1 << len(edges)):
            R = sample_from_mask(len(G), edges, code)
            for kn, kd in ((1, 1), (1, 2)):
                audit_one(G, R, kn, kd, counts, spectral=(code % 19 == 0 and kn == kd))
            counts['exhaustive_host_sample_pairs'] += 1
    rng = random.Random(1842026)
    host = nx.complete_graph(8)
    G = graph_bits(host)
    edges = list(host.edges())
    for i in range(4000):
        code = rng.getrandbits(len(edges))
        R = sample_from_mask(8, edges, code)
        audit_one(G, R, 1, 1, counts, spectral=(i % 65 == 0))
    assert counts['disconnected_component_checks'] > 0
    assert counts['nonempty_exception_and_core'] > 0
    assert counts['nonempty_cascade_and_core'] > 0
    assert counts['nonempty_density_exception'] > 0
    print('FINITE CORE AUDIT:', dict(sorted(counts.items())))


def bottleneck_fixture():
    base = nx.petersen_graph()
    fiber = 5
    host = nx.lexicographic_product(base, nx.complete_graph(fiber))
    assert len(host) == 50 and set(dict(host.degree()).values()) == {19}
    A = nx.to_numpy_array(host, nodelist=sorted(host.nodes()))
    ev = np.linalg.eigvalsh(A)
    rho = max(abs(ev[0]), abs(ev[-2])) / 19
    assert abs(rho - 9 / 19) < 1e-10
    assert rho < 19 ** (-0.25)

    reservoir = nx.Graph()
    reservoir.add_nodes_from(host.nodes())
    for v in base:
        reservoir.add_edges_from(((v, x), (v, y)) for x in range(fiber) for y in range(x + 1, fiber))
    tree = nx.minimum_spanning_tree(base)
    ports = {(v, u): i for v in base for i, u in enumerate(sorted(tree.neighbors(v)))}
    for u, v in tree.edges():
        reservoir.add_edge((u, ports[u, v]), (v, ports[v, u]))
    assert set(reservoir.edges()).issubset(set(host.edges()) | {(v, u) for u, v in host.edges()})
    assert nx.is_connected(reservoir)
    assert set(dict(reservoir.degree()).values()) == {4, 5}
    q = 19 ** (-0.5)
    expected_degree = 19 * q
    assert all(expected_degree / 2 <= z <= 2 * expected_degree for _, z in reservoir.degree())
    leaf = next(v for v in tree if tree.degree(v) == 1)
    S = {(leaf, i) for i in range(fiber)}
    assert nx.cut_size(reservoir, S) == 1
    volS = sum(reservoir.degree(v) for v in S)
    volT = 2 * reservoir.number_of_edges() - volS
    adj = nx.to_numpy_array(reservoir, nodelist=sorted(reservoir.nodes()))
    deg = adj.sum(axis=1)
    evR = np.linalg.eigvalsh(adj / np.sqrt(deg[:, None] * deg[None, :]))
    lower = 1 - (1 / volS + 1 / volT)
    assert evR[-2] >= lower - 1e-10
    # Every sample configuration has strictly positive probability for 0<q<1.
    logp = reservoir.number_of_edges() * math.log(q) + (host.number_of_edges() - reservoir.number_of_edges()) * math.log1p(-q)
    assert math.isfinite(logp)
    print('BOTTLENECK FIXTURE: host rho=%.6f; R degrees 4/5; cut=1; lambda2=%.6f >= %.6f; log(sample probability)=%.3f'
          % (rho, evR[-2], lower, logp))


def lll_and_parameter_audits():
    for d in range(2, 1001):
        for T in (1, 2, 10, 10**6):
            root_weight = d**-5 / (1 - math.e * d**-4) + 2 * d**-5 / (1 - math.e * d**-4 / T)
            assert root_weight < 4 * d**-5
            assert 4 * (d + 1) * d**-5 <= 3 / 8 + 1e-14
            assert d**-3 <= math.exp(-0.75)
            for s in (1, 2, 7):
                logp = math.log(2) - (10 * math.log(d) + math.log(T)) * s
                log_x_times_d3 = -(8 * math.log(d) + math.log(T)) * s
                assert logp <= log_x_times_d3 + 1e-12
    exponent_cases = 0
    for delta in (0.05, 0.2, 0.5, 0.8, 0.95):
        for eta in (0.02, 0.1, 0.4, 1.0):
            for fraction in (0.1, 0.5, 0.99):
                a = min(eta / 2, (1 - delta) / 8, 0.25)
                b = fraction * (1 - delta) / 3
                assert 1 - delta - 2 * a - b > 0
                assert 1 - delta - 3 * b > 0
                assert 2 * a <= eta + 1e-12
                exponent_cases += 1
    assert exponent_cases == 60
    # Extreme parameter example: log d=2000, log log n=.12 log d.
    eta, delta, logd, b = 0.2, 0.5, 2000.0, 0.12
    a = min(eta / 2, (1-delta) / 8, 0.25)
    eps = a / 4
    assert b < (1-delta) / 3
    log_logn = b * logd
    log_T = log_logn - math.log(math.log(2))
    log_mu = (1-delta) * logd - log_T
    log_alpha0 = -a * logd - math.log(100)
    log_local_exponent = 2 * log_alpha0 + log_mu - math.log(9)
    assert log_local_exponent > math.log(10 * logd + log_T)
    log_L = log_logn - math.log(eps * logd)
    r = 3 + log_logn / math.log(2)
    log_collision_proxy = math.log(640 * r) + 2 * log_L - log_mu
    assert log_collision_proxy < 0
    assert 16 * b > 1  # previous delta=1/2 exponent-16 condition fails
    print('LLL/PARAMETERS: 2<=d<=1000, four T, and 60 exponent cases audited; example log d=2000, log log n=240; '
          'log local exponent=%.1f, log collision proxy=%.1f; exponent-16 test fails'
          % (log_local_exponent, log_collision_proxy))


if __name__ == '__main__':
    finite_core_audits()
    bottleneck_fixture()
    lll_and_parameter_audits()
    print('PASS: finite checks only; they do not prove asymptotic concentration, LLL, or the Bilu--Linial lemma.')
