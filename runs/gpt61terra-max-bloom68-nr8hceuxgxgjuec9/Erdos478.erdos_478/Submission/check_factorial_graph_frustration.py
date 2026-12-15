#!/usr/bin/env python3
"""Sanity checks for FactorialGraphFrustration478.md, not asymptotic proofs.

Checks the actual Wilson quotient, multiplier/edge multiplicities, character
pair orthogonality, fixed-slope alignments, and two distinct synthetic words.
Does not read or alter Spec.lean.
"""
from collections import Counter, defaultdict
from math import isqrt
import random

import networkx as nx
import numpy as np
from ortools.sat.python import cp_model
from sympy import primerange, primitive_root


def orb(a, p):
    ai = pow(int(a), -1, p)
    return min(a, p-a, ai, p-ai)


def inv_orbit_values(a, p):
    ai = pow(int(a), -1, p)
    return frozenset((a, (-a) % p, ai, (-ai) % p))


def actual(p):
    xs = [1] * p
    for n in range(1, p):
        xs[n] = xs[n-1] * n % p
    return xs


def generic_orbits(p):
    return [o for o in {inv_orbit_values(a, p) for a in range(1, p)} if len(o) == 4]


def check_wilson(xs, p):
    q = p - 1
    assert len(xs) == p
    assert xs[0] == xs[1] == 1 and xs[q] == p - 1
    assert all(xs[n] * xs[q-n] % p == (1 if n % 2 else p-1)
               for n in range(q+1))


def check_quotient_word(xs, p, expect_D=None):
    q = p - 1
    m = q // 2
    D = q - len(set(xs[1:]))
    if expect_D is not None:
        assert D == expect_D, (p, D, expect_D)
    v = [orb(x, p) for x in xs]
    assert v == v[::-1]
    full = Counter(tuple(sorted((v[n], v[n+1]))) for n in range(q))
    half = Counter(tuple(sorted((v[n], v[n+1]))) for n in range(m))
    assert full == Counter({e: 2 * c for e, c in half.items()})
    # Good generic orbits really are parity homogeneous in the full word.
    counts = Counter(xs[1:])
    for O in generic_orbits(p):
        if all(counts[a] == 1 for a in O):
            assert len({n % 2 for n in range(1, q+1) if xs[n] in O}) == 1
    return D, v, half


def check_actual(p):
    q = p-1
    m = q//2
    xs = actual(p)
    check_wilson(xs, p)
    D, v, half = check_quotient_word(xs, p)
    # One half contains each multiplier up to sign exactly once.
    ratios = [xs[n+1] * pow(xs[n], -1, p) % p for n in range(m)]
    assert {min(a, p-a) for a in ratios} == set(range(1, m+1))
    assert max(half.values(), default=0) <= 4
    assert max((w for (a, b), w in half.items() if a == b), default=0) <= 3
    if p <= 113:
        # Exact inverse-character correlation: one of each nonzero multiplier.
        g = primitive_root(p)
        log = {pow(g, j, p): j for j in range(q)}
        mat = np.zeros((q, q), dtype=np.float64)
        for a, b in zip(xs, xs[1:]):
            mat[log[a], log[b]] += 1
        ft = np.fft.fft2(mat)
        assert abs(ft[0, 0]-q) < 1e-8
        assert max(abs(ft[k, (-k) % q]) for k in range(1, q)) < 1e-8
    return D, len(set(v)), max(half.values())


def fixed_reflection_bound(p):
    xs = actual(p)
    H = max(1, round(p ** (1/3)))
    while (H+1)**3 <= p:
        H += 1
    while H**3 > p:
        H -= 1
    B = 2 + p // (H+1) + H*(H+1)
    total = 0
    for b in range(p):
        for lam in range(1, p):
            N = sum(xs[x] == lam * xs[(b-x) % p] % p for x in range(p))
            assert N <= B, (p, b, lam, N, B)
            total += 1
    # The actual contiguous-orbit closed-walk bound (one per +/- case).
    for d in range(1, min(20, p-1)):
        count = sum(orb(xs[n], p) == orb(xs[n+d], p)
                    for n in range(p-d))
        assert count <= 2*d + 2*B, (p, d, count, B)
    return total


def terrace_word(p):
    q = p-1
    assert p % 8 == 5
    h = q//4
    assert h % 2 and h >= 3
    t = 2*h
    s = [0] * (q+1)

    def c(k):
        a = k % h
        return a if a <= h//2 else a-h

    for k in range(h):
        s[2*k+1] = c(k) % t
        s[2*k+2] = (h-c(k+1) + t*(c(k+1) < 0)) % q
    s[q] = t
    for n in range(1, t):
        s[q-n] = ((n+1)*t - s[n]) % q
    g = primitive_root(p)
    xs = [pow(g, z, p) for z in s]
    check_wilson(xs, p)
    D, v, half = check_quotient_word(xs, p, 1)
    inc = [(s[i]-s[i-1]) % q for i in range(1, q+1)]
    assert len(set(inc)) == q
    assert set(s[1:]) == set(range(q)) - {3*h}
    assert Counter(s[1:])[0] == 2
    for d in range(1, q):
        assert sum(xs[n] == xs[n+d] for n in range(1, q-d+1)) <= 1
    # Explicit failure of actual lag-one multiplier-ratio injectivity.
    assert (inc[h]-inc[h-1]) % q == (inc[h+1]-inc[h]) % q
    # Only root is parity-ambiguous; it supplies exactly two uncut loops.
    color = {orb(xs[n], p): (-1)**n for n in range(1, q)}
    assert all(color[orb(xs[n], p)] == (-1)**n for n in range(1, q))
    beta = sum(color[orb(xs[n], p)] == color[orb(xs[n+1], p)] for n in range(q))
    assert beta == 2
    G = nx.MultiGraph()
    for (a, b), w in half.items():
        for _ in range(w):
            G.add_edge(a, b)
    G.remove_node(orb(1, p))
    assert nx.is_bipartite(G)
    return h, len(set(inc)), beta


def random_bipartite_graph(N, rng):
    # Four independent random perfect matchings, as in the proof.
    left = [('L', j) for j in range(N)]
    right = [('R', j) for j in range(N)]
    for trial in range(100):
        G = nx.MultiGraph()
        G.add_nodes_from(left, bipartite=0)
        G.add_nodes_from(right, bipartite=1)
        perms = []
        for _ in range(4):
            pi = list(range(N))
            rng.shuffle(pi)
            perms.append(pi)
            G.add_edges_from((left[j], right[pi[j]]) for j in range(N))
        if nx.is_connected(G):
            return G, left[0], right[perms[0][0]], trial+1
    raise RuntimeError('could not find connected 4-regular bipartite graph')


def euler_skeleton(p, rng):
    assert p % 8 == 5
    q = p-1
    m = q//2
    N = (p-5)//8
    assert N >= 4
    G, start, end, attempts = random_bipartite_graph(N, rng)
    H = G.copy()
    H.remove_edge(start, end)
    assert nx.is_connected(H)
    walk_edges = list(nx.eulerian_path(H, source=start, keys=True))
    path = [start] + [edge[1] for edge in walk_edges]
    assert len(path) == m-2
    assert path[-1] == end
    occ = defaultdict(list)
    for n, node in enumerate(path, 2):
        occ[node].append(n)
    assert len(occ) == 2*N
    assert all(len(ns) == 2 and (ns[0]-ns[1]) % 2 == 0 for ns in occ.values())
    orbits = generic_orbits(p)
    assert len(orbits) == 2*N
    rng.shuffle(orbits)
    label = dict(zip(sorted(occ), orbits))
    return G, occ, label, attempts


def euler_word(p, occ, labels, deficient, rng):
    q = p-1
    m = q//2
    g = primitive_root(p)
    iroot = pow(g, q//4, p)
    assert iroot*iroot % p == p-1
    xs = [None]*(q+1)
    xs[0] = xs[1] = xs[q-1] = 1
    xs[q] = p-1
    xs[m] = iroot
    for vertex, ns in occ.items():
        O = sorted(labels[vertex])
        a = rng.choice(O)
        n, n2 = ns
        ja = pow(a, -1, p) if n % 2 else -pow(a, -1, p) % p
        pair = {a, ja}
        choices = sorted(pair if vertex in deficient else set(O)-pair)
        b = rng.choice(choices)
        xs[n], xs[n2] = a, b
        for j in ns:
            x = xs[j]
            xs[q-j] = pow(x, -1, p) if j % 2 else -pow(x, -1, p) % p
    assert all(x is not None for x in xs)
    check_wilson(xs, p)
    D, vs, half = check_quotient_word(xs, p, 1+2*len(deficient))
    even_values = {xs[n] for n in range(2, q+1, 2)}
    odd_values = {xs[n] for n in range(1, q+1, 2)}
    assert even_values.isdisjoint(odd_values)
    h = {orb(1, p): -1, orb(iroot, p): 1}
    for vertex, ns in occ.items():
        h[min(labels[vertex])] = (-1)**ns[0]
    assert all(h[orb(xs[n], p)] == (-1)**n for n in range(1, q))
    beta = sum(h[orb(xs[n], p)] == h[orb(xs[n+1], p)] for n in range(q))
    assert beta == 2
    H = nx.MultiGraph()
    for (a, b), w in half.items():
        for _ in range(w):
            H.add_edge(a, b)
    H.remove_node(orb(1, p))
    assert nx.is_bipartite(H)
    return xs, h, vs, D


def raw_fourier_stats(xs, h, p):
    q = p-1
    g = primitive_root(p)
    logs = {pow(g, j, p): j for j in range(q)}
    M = np.zeros((q, q), dtype=np.float64)
    for a, b in zip(xs, xs[1:]):
        M[logs[a], logs[b]] += 1
    ft = np.fft.fft2(M)
    ft[0, 0] = 0
    coeff = np.fft.fft([h[orb(pow(g,j,p), p)] for j in range(q)])
    return float(np.max(np.abs(ft))), float(np.max(np.abs(coeff)))


def test_euler_model(p, seed):
    rng = random.Random(seed)
    G, occ, labels, attempts = euler_skeleton(p, rng)
    vs = sorted(occ)
    x0, h0, v0, D0 = euler_word(p, occ, labels, set(), rng)
    x1, h1, v1, D1 = euler_word(p, occ, labels, set(vs), rng)
    assert v0 == v1 and h0 == h1
    q = p-1
    # Deliberate failure of multiplier permutation, reported rather than assumed.
    ratios = [x0[n+1]*pow(x0[n], -1, p) % p for n in range(q)]
    distinct_ratio = len(set(ratios))
    assert distinct_ratio < q
    fourier = raw_fourier_stats(x0, h0, p)
    # Finite one-sided expansion check: a connected 4-regular bipartite
    # graph has its top singular value 4 and second singular value below 4.
    N = (p-5)//8
    left = [('L', j) for j in range(N)]
    right = [('R', j) for j in range(N)]
    biadj = nx.bipartite.biadjacency_matrix(G, left, right, weight=None).toarray()
    singular = np.linalg.svd(biadj, compute_uv=False)
    assert abs(singular[0] - 4) < 1e-8 and singular[1] < 4 - 1e-8
    return D0, D1, distinct_ratio, attempts, fourier, singular[1]/4


def triple_character_stat(xs, p):
    q = p-1
    g = primitive_root(p)
    logs = {pow(g, j, p): j for j in range(q)}
    mat = np.zeros((q, q, q), dtype=np.float64)
    for n in range(q-1):
        mat[logs[xs[n]], logs[xs[n+1]], logs[xs[n+2]]] += 1
    ft = np.fft.fftn(mat)
    ft[0, 0, 0] = 0
    return float(np.max(np.abs(ft)))


def solve_actual_graph(p):
    """Exact optimality, not extrapolation; Wilson copies are counted twice."""
    D, _, edges = check_quotient_word(actual(p), p)
    vertices = sorted({v for edge in edges for v in edge})
    vi = {v: j for j, v in enumerate(vertices)}
    values = []
    for task in ('tau', 'beta_half'):
        M = cp_model.CpModel()
        c = [M.NewBoolVar(f'color_{j}') for j in range(len(vertices))]
        M.Add(c[0] == 0)  # common color flip is a symmetry
        if task == 'tau':
            removed = [M.NewBoolVar(f'remove_{j}') for j in range(len(vertices))]
            for a, b in edges:
                i, j = vi[a], vi[b]
                M.AddBoolOr([removed[i], removed[j], c[i], c[j]])
                M.AddBoolOr([removed[i], removed[j], c[i].Not(), c[j].Not()])
            M.Minimize(sum(removed))
        else:
            objective = []
            for k, ((a, b), weight) in enumerate(edges.items()):
                i, j = vi[a], vi[b]
                uncut = M.NewBoolVar(f'uncut_{k}')
                M.Add(c[i] == c[j]).OnlyEnforceIf(uncut)
                M.Add(c[i] != c[j]).OnlyEnforceIf(uncut.Not())
                objective.append(weight * uncut)
            M.Minimize(sum(objective))
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = 15
        solver.parameters.num_search_workers = 8
        solver.parameters.random_seed = 42
        status = solver.Solve(M)
        assert status == cp_model.OPTIMAL, (p, task, solver.StatusName(status))
        values.append(round(solver.ObjectiveValue()))
    tau, beta_half = values
    assert D >= tau-2 and D >= (2*beta_half-8)/8
    return len(vertices), D, tau, 2*beta_half


def main():
    n = 0
    for p in primerange(3, 500):
        check_actual(p)
        n += 1
    print(f'actual Wilson/orbit/edge checks: {n} primes below 500')
    n = sum(fixed_reflection_bound(p) for p in primerange(5, 43))
    print(f'affine reflection checks: {n} (p,b,lambda) triples, primes below 43')
    for p in (19, 31, 101, 197):
        V, D, tau, beta = solve_actual_graph(p)
        print(f'actual p={p}: visited V={V}, D={D}, tau={tau}, full beta={beta} (OPTIMAL)')
    rows = []
    for p in primerange(13, 3000):
        if p % 8 == 5:
            rows.append((p, terrace_word(p)))
    print(f'terrace countermodel: {len(rows)} primes, p up to {rows[-1][0]}')
    for p in (101, 197, 1013):
        row = test_euler_model(p, 4300+p)
        D0, D1, distinct, attempts, (maxpair, maxcolor), sig2 = row
        print(f'random-graph p={p}: D={D0} or {D1}, beta=2, '
              f'distinct ratios={distinct}/{p-1}, graph attempts={attempts}, '
              f'max pair/colour chars={maxpair:.2f}/{maxcolor:.2f}, '
              f'base sigma_2/4={sig2:.3f}')
    rng = random.Random(4401)
    _, occ, labels, _ = euler_skeleton(101, rng)
    x, _, _, _ = euler_word(101, occ, labels, set(), rng)
    y, _, _, _ = euler_word(101, occ, labels, set(occ), rng)
    print('p=101 local triple-character maxima (two words): '
          f'{triple_character_stat(x,101):.2f}/{triple_character_stat(y,101):.2f}')
    print('Spec.lean was not touched.')


if __name__ == '__main__':
    main()
