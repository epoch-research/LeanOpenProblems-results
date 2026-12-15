#!/usr/bin/env python3
"""Finite audits for SpectralBridge184Research.md.

Requires numpy and networkx. Tests exact rational bridge marginals, edge
loads, path-union cycle splitting, dyadic arithmetic, finite Fourier examples,
transition-pairing, and Hamming-space Poincare calculations. These tests do
not prove the all-orders estimates, concentration, external theorems, or
Erdos 184. Run: python3 Submission/SpectralBridge184ResearchVerify.py
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import ceil, cos, e, exp, lgamma, log, log1p, log2, pi, sin, sqrt
from random import Random

import networkx as nx
import numpy as np


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def matmul(A, B):
    n = len(A)
    return [[sum((A[i][k] * B[k][j] for k in range(n)), Fraction())
             for j in range(n)] for i in range(n)]


def bridge_audit():
    # A genuinely nonregular graph: degrees 4 and 5, ratio < 3.
    G = nx.complete_graph(6)
    G.remove_edges_from([(0, 1), (2, 3)])
    n = len(G)
    A = nx.to_numpy_array(G)
    deg = [int(x) for x in A.sum(axis=1)]
    M = A / np.sqrt(np.outer(deg, deg))
    ev = np.linalg.eigvalsh(M)
    sigma = max(abs(x) for x in ev[:-1])
    assert abs(sigma - .5) < 1e-12
    L = ceil(log(12 * sqrt(3) * n) / log(1 / sigma))
    h = 2 * L
    P = [[Fraction(int(A[u, v]), deg[u]) for v in range(n)] for u in range(n)]
    powers = [[[Fraction(int(i == j)) for j in range(n)] for i in range(n)]]
    for _ in range(h):
        powers.append(matmul(powers[-1], P))
    volume = sum(deg)
    stationary = [Fraction(d, volume) for d in deg]
    for t in range(L, h + 1):
        for u in range(n):
            for v in range(n):
                assert Fraction(3, 4) * stationary[v] <= powers[t][u][v]
                assert powers[t][u][v] <= Fraction(5, 4) * stationary[v]

    demands = [(0, 1), (2, 3), (4, 5), (0, 2), (1, 3)]
    endpoint_counts = Counter(x for pair in demands for x in pair)
    r = max(endpoint_counts.values())
    assert r == 2
    bridge_vertex = {}
    for x, y in demands:
        denom = powers[h][x][y]
        assert denom > 0
        for t in range(h + 1):
            for v in range(n):
                value = powers[t][x][v] * powers[h - t][v][y] / denom
                bridge_vertex[x, y, t, v] = value
                near = powers[t][x][v] if t <= L else powers[h - t][y][v]
                assert value <= Fraction(5, 3) * near
            assert sum(bridge_vertex[x, y, t, v] for v in range(n)) == 1
        # Every set containing both endpoints is a possible source vertex set.
        for mask in range(1 << n):
            if not ((mask >> x) & 1 and (mask >> y) & 1):
                continue
            a = mask.bit_count()
            visits = sum(bridge_vertex[x, y, t, v]
                         for t in range(h + 1) for v in range(n)
                         if (mask >> v) & 1)
            upper = 18 + 6 * log(a) / log(1 / sigma) + 20 * L * a / n
            assert float(visits) <= upper + 1e-9
    # Exact expected traversal multiplicities (not merely edge-use indicators).
    max_step = Fraction()
    max_total = Fraction()
    k = min(deg)
    for u, v in G.edges:
        total = Fraction()
        for t in range(h):
            step = Fraction()
            for x, y in demands:
                den = powers[h][x][y]
                step += (powers[t][x][u] * P[u][v] * powers[h-t-1][v][y]
                         + powers[t][x][v] * P[v][u] * powers[h-t-1][u][y]) / den
            assert step <= Fraction(20 * r, k)
            max_step = max(max_step, step)
            total += step
        assert total <= Fraction(40 * r * L, k)
        max_total = max(max_total, total)
    # A bridge's exact probability of ever using e is 1 minus the bridge
    # mass that avoids e. Independence across demands then gives an exact
    # rational union bound on the number of marked/conflicting paths.
    used_prob = {}
    for u, v in G.edges:
        P_without = [row[:] for row in P]
        P_without[u][v] = P_without[v][u] = Fraction()
        no_edge = powers[0]
        for _ in range(h):
            no_edge = matmul(no_edge, P_without)
        for i, (x, y) in enumerate(demands):
            used_prob[i, edge(u, v)] = 1 - no_edge[x][y]/powers[h][x][y]
            assert 0 <= used_prob[i, edge(u, v)] <= 1
    union_conflict = Fraction()
    for i in range(len(demands)):
        term = sum(used_prob[i, edge(u, v)] *
                   sum(used_prob[j, edge(u, v)] for j in range(len(demands)) if j != i)
                   for u, v in G.edges)
        assert term <= Fraction(80 * r * L * L, k)
        union_conflict += term
    assert union_conflict <= Fraction(80 * len(demands) * r * L * L, k)
    # At the final time a bridge is certainly at its destination. A bound
    # decaying with t to 2L, instead of min(t,2L-t), is false.
    assert all(bridge_vertex[x, y, h, y] == 1 for x, y in demands)
    print(f'bridge: n={n}, deg={min(deg)}..{max(deg)}, sigma={sigma:.6g}, '
          f'L={L}, exact max step-load={float(max_step):.6g}, '
          f'max total edge-load={float(max_total):.6g}, '
          f'conflict union bound={float(union_conflict):.6g}')



def actual_bridge_round():
    """A genuine large-degree one-round test meeting the conflict condition.

    The host is K_n and the layer is K_n minus a perfect matching, whose
    matching edges are the sources. Its reservoir is too dense to claim the
    hereditary sparse certificate, so this tests a round only, not the full
    class theorem. Spectral transition values are evaluated in O(1) per draw.
    """
    n = 4096
    degree = n-2
    sigma = 2/degree
    L = 2
    assert sigma**L <= 1/(12*sqrt(3)*n)
    assert degree >= 640*L*L  # endpoint load is exactly 1
    assert n % 2 == 0
    rng = Random(2184)

    def bridge(x, y):
        assert x ^ 1 == y
        walk = [x]
        for t in range(2*L):
            u = walk[-1]
            remaining = 2*L-t-1
            forbidden = {u, u ^ 1}
            if remaining == 0:
                assert y not in forbidden
                v = y
            else:
                targets = {y, y ^ 1}
                available_special = sorted(targets-forbidden)
                forbidden_generic = targets | forbidden
                count_generic = n-len(forbidden_generic)
                if remaining == 1:
                    special_weight = 0.0
                    generic_weight = 1/degree
                else:
                    power = (-sigma)**remaining
                    special_weight = 1/n + power*(.5-1/n)
                    generic_weight = 1/n-power/n
                total_special = len(available_special)*special_weight
                total = total_special+count_generic*generic_weight
                assert total > 0
                if rng.random()*total < total_special:
                    v = rng.choice(available_special)
                else:
                    while True:
                        v = rng.randrange(n)
                        if v not in forbidden_generic:
                            break
            assert v not in forbidden
            walk.append(v)
        assert walk[-1] == y
        return walk

    def erase(walk):
        path = []
        pos = {}
        for v in walk:
            if v in pos:
                i = pos[v]
                for z in path[i+1:]:
                    del pos[z]
                path = path[:i+1]
            else:
                pos[v] = len(path)
                path.append(v)
        return path

    p = n//2
    b = 5*sqrt(3)/3
    M = p*(6*b + 2*b*log(2)/log(1/sigma) + 20*L*2/n)
    observed = []
    for trial in range(12):
        walks = [bridge(2*i, 2*i+1) for i in range(p)]
        occupancy = {}
        visits = 0
        for i, walk in enumerate(walks):
            visits += sum(v in (2*i, 2*i+1) for v in walk)
            for uv in {edge(walk[j], walk[j+1]) for j in range(2*L)}:
                occupancy.setdefault(uv, set()).add(i)
        bad = {i for ids in occupancy.values() if len(ids)>1 for i in ids}
        assert len(bad) <= p/2 and visits <= 4*M
        used = set()
        for i, walk in enumerate(walks):
            if i in bad:
                continue
            path = erase(walk)
            assert path[0] == 2*i and path[-1] == 2*i+1
            assert len(path) == len(set(path))
            edges = {edge(path[j], path[j+1]) for j in range(len(path)-1)}
            assert not (edges & used)
            assert edge(2*i, 2*i+1) not in edges  # source is outside layer
            used.update(edges)
        observed.append((len(bad), visits))
    print(f'actual bridge rounds: n={n}, L={L}, 12 trials; '
          f'max bad={max(b for b, _ in observed)}/{p}, '
          f'max own-source visits={max(v for _, v in observed)}')

def paths_between(n, x, y):
    rest = [v for v in range(n) if v not in (x, y)]
    for k in range(n - 1):
        for interior in permutations(rest, k):
            path = (x,) + interior + (y,)
            es = frozenset(edge(path[j], path[j + 1]) for j in range(len(path)-1))
            yield path, es


def split_even_graph(edges):
    """Extract actual simple cycles, preserving every edge."""
    remaining = set(edges)
    result = []
    while remaining:
        start = next(iter(remaining))[0]
        path = [start]
        index = {start: 0}
        previous = None
        while True:
            u = path[-1]
            choices = [b if a == u else a for a, b in remaining
                       if (a == u or b == u) and (b if a == u else a) != previous]
            assert choices, (remaining, path)
            v = choices[0]
            if v in index:
                cyc = path[index[v]:] + [v]
                assert len(cyc) >= 4 and len(set(cyc[:-1])) == len(cyc)-1
                ce = {edge(cyc[i], cyc[i+1]) for i in range(len(cyc)-1)}
                assert ce <= remaining
                remaining.difference_update(ce)
                result.append(ce)
                break
            index[v] = len(path)
            previous = u
            path.append(v)
    assert set().union(*result) == set(edges)
    assert sum(map(len, result)) == len(edges)
    return result


def cycle_intersection_audit():
    count = 0
    max_intersection = 0
    max_cycles = 0
    nontrivial = None
    for n in range(2, 7):
        for x, y in combinations(range(n), 2):
            P = list(paths_between(n, x, y))
            for (p, pe), (q, qe) in product(P, repeat=2):
                if pe & qe:
                    continue
                s = len(set(p) & set(q))
                assert s >= 2
                union = pe | qe
                nodes = set(p) | set(q)
                assert len(union) - len(nodes) + 1 == s - 1
                cycles = split_even_graph(union)
                assert len(cycles) <= s - 1
                count += 1
                max_intersection = max(max_intersection, s)
                max_cycles = max(max_cycles, len(cycles))
                if s >= 4 and len(cycles) >= 2 and nontrivial is None:
                    nontrivial = (p, q, s, len(cycles))
    assert nontrivial is not None
    print(f'cycle splitting: {count} edge-disjoint path pairs; '
          f'max intersections={max_intersection}, max cycles={max_cycles}; '
          f'example={nontrivial}')


def arithmetic_audit():
    rng = Random(184)
    cases = [(3, 2), (100, 2), (100, 99), (10**12, 2),
             (10**12, 10**6), (10**12, 10**12 - 1)]
    for _ in range(4000):
        n = rng.randrange(3, 10**8)
        d = rng.randrange(2, n)
        cases.append((n, d))
    max_scaled = 0.0
    for n, d in cases:
        p = n // 2
        counts = []
        while p:
            counts.append(p)
            p //= 2
        assert sum(counts) <= n
        assert sum((j+1)*p for j, p in enumerate(counts)) <= 2*n
        logsum = sum(p * log(n*d/p) for p in counts)
        assert logsum <= n * (log(d) + 2*log(2)) + 1e-5*n
        assert sum(min(d, p) for p in counts) <= d * (2 + log2(n/d)) + 1e-5*d
        for eta0 in (.125, .03125, .001):
            L = ceil(log(12*sqrt(3)*n) / (eta0*log(d)))
            ratio = eta0 * L * d * (2+log2(n/d)) / n
            assert ratio <= 25 + 1e-8
            max_scaled = max(max_scaled, ratio)
    analytic = 2 + 3/(e*log(2)) + 4/(e*e*log(2)**2)
    assert analytic < 5
    print(f'arithmetic: {len(cases)} (n,d) cases; '
          f'max eta*L*d*(2+log2(n/d))/n={max_scaled:.6g}; '
          f'analytic envelope={analytic:.6g}<5')


def parameter_audit():
    # Log-domain sanity checks of the explicit threshold in (4.1).  These
    # are real-valued surrogates at astronomical sizes, not existence tests
    # for actual finite graphs and not a replacement for the inequalities.
    tested = 0
    for eta, delta, kappa in product((.05, .2, .45, 1.0),
                                      (.25, .5, .75), (1.0, 2.0, 10.0)):
        a = (1-delta)/8
        theta = min(eta/2, a)
        B = 2 + log(12*kappa*sqrt(3*kappa))/log(3)
        lnD = max(log(3), 2*log(2)/eta, log(2)/theta,
                  log(420*kappa)/(2*a),
                  log(15360*kappa*kappa*B*B/(theta*theta*log(2)**2))/(4*a))
        x = max(200.0, 2*lnD)  # x = ln n
        while True:
            y = max(lnD, log(x)/a)  # y = ln d
            if y < x-1:
                break
            x *= 2
        T = ceil(x/log(2))
        lnM = x + log(2*T)
        lnmu = (1-delta)*y - log(T)
        alpha = 10*kappa*exp(.5*(log(lnM)-lnmu))
        sigma = exp(-theta*y)
        rho = exp(-eta*y)
        L = ceil((log(12*kappa*sqrt(3*kappa))+x)/(theta*y))
        r_upper = 2*ceil(x/log(2))+3
        ln_k = lnmu-log(kappa)
        assert alpha <= .5
        assert rho + 7*alpha <= sigma*(1+1e-10)
        assert sigma <= .5
        assert L <= B*x/(theta*y) + 1e-10
        assert ln_k + 1e-10 >= log(640*kappa*r_upper*L*L)
        assert theta*y*L + 1e-10 >= log(12*kappa*sqrt(3*kappa))+x
        tested += 1
    print(f'explicit parameters: {tested} log-domain eta/delta/kappa cases')


def quadratic_field_example(p):
    assert p >= 3 and all(p % k for k in range(2, int(sqrt(p))+1))
    squares = {(x*x) % p for x in range(p)}
    nonsquare = next(z for z in range(2, p) if z not in squares)
    F = list(product(range(p), repeat=2))
    zero = (0, 0)
    def add(x, y):
        return ((x[0]+y[0]) % p, (x[1]+y[1]) % p)
    def neg(x):
        return ((-x[0]) % p, (-x[1]) % p)
    def mul(x, y):
        return ((x[0]*y[0] + nonsquare*x[1]*y[1]) % p,
                (x[0]*y[1] + x[1]*y[0]) % p)
    S = []
    for a in F:
        if a != zero:
            b = mul(a, a)
            S.append((a, b))
            S.append((neg(a), neg(b)))
    S.extend((zero, (v, 0)) for v in range(1, p))
    Sset = set(S)
    assert len(S) == len(Sset) == 2*(p*p-1)+(p-1)
    assert all((neg(x), neg(y)) in Sset for x, y in S)
    assert all((zero, (v, 0)) in Sset for v in range(1, p))
    # Additive-character eigenvalues: trace(a+b*i)=2a.
    roots = [complex(cos(2*pi*j/p), sin(2*pi*j/p)) for j in range(p)]
    largest = 0.0
    for u, v in product(F, repeat=2):
        if u == zero and v == zero:
            continue
        val = sum(roots[(2*add(mul(u, x), mul(v, y))[0]) % p] for x, y in S)
        assert abs(val.imag) < 1e-8
        largest = max(largest, abs(val.real))
    d = len(S)
    assert largest <= 3*p+1+1e-8
    print(f'finite-field Cayley: p={p}, n={p**4}, d={d}, '
          f'max nontrivial |lambda|={largest:.6g} <= {3*p+1}, '
          f'rho={largest/d:.6g}, clique={p}')


def hamming_edges(t, k):
    vertices = list(product(range(t), repeat=k))
    idx = {v: i for i, v in enumerate(vertices)}
    edges = set()
    for v in vertices:
        for j in range(k):
            for a in range(t):
                if a == v[j]:
                    continue
                w = v[:j] + (a,) + v[j+1:]
                edges.add(edge(idx[v], idx[w]))
    return vertices, sorted(edges)


def poincare_audit():
    # Exhaust every nonempty edge subgraph of Q_3, using nonisolated support.
    vertices, edges = hamming_edges(2, 3)
    count = 0
    worst_slack = 1.0
    for mask in range(1, 1 << len(edges)):
        selected = [ed for i, ed in enumerate(edges) if (mask >> i) & 1]
        G = nx.Graph()
        G.add_edges_from(selected)
        if not nx.is_connected(G):
            continue
        nodes = sorted(G.nodes)
        A = nx.to_numpy_array(G, nodelist=nodes)
        degree = A.sum(axis=1)
        volume = degree.sum()
        pi_stat = degree / volume
        M = A / np.sqrt(np.outer(degree, degree))
        eig = np.linalg.eigvalsh(M)
        lam2 = eig[-2]
        distance = np.array([[sum(a != b for a, b in zip(vertices[u], vertices[v]))
                              for v in nodes] for u in nodes])
        mean_dist = float(pi_stat @ distance @ pi_stat)
        bound = 1/(1-lam2)
        assert mean_dist <= bound + 1e-9
        worst_slack = min(worst_slack, bound-mean_dist)
        energy = 2*len(selected)/volume
        assert abs(energy-1) < 1e-12
        count += 1
    assert count > 1000
    # Every support vertex lies in one fiber per coordinate; each edge lies in
    # exactly one fiber. Check the combinatorial sparse-piece bound on samples.
    vertices, edges = hamming_edges(3, 3)
    rng = Random(3184)
    for _ in range(100):
        chosen = [e0 for e0 in edges if rng.random() < .4]
        support = {v for uv in chosen for v in uv}
        fiber_mass = 0
        for j in range(3):
            groups = {}
            for i in support:
                key = vertices[i][:j] + vertices[i][j+1:]
                groups.setdefault(key, set()).add(i)
            fiber_mass += sum(map(len, groups.values()))
        assert fiber_mass == 3 * len(support)
        # Every subgraph of a K_3 fiber satisfies e(S) <= |S|^(3/2).
        assert len(chosen) <= 3 * sqrt(3) * len(support) + 1e-9
    print(f'Hamming Poincare: {count} connected nonempty Q_3 edge subgraphs; '
          f'min numerical slack={worst_slack:.3g}; 100 fiber-mass samples')


def transition_pairing_audit():
    # A finite girth-six example. Lengths <=2 are geodesic; the asymptotic
    # obstruction uses graphs of girth > 2d, not this small toy.
    G = nx.heawood_graph()
    rng = Random(4184)
    total_good = 0
    for _ in range(100):
        pair = {}
        terminals = []
        for v in G:
            inc = sorted(G.neighbors(v))
            rng.shuffle(inc)
            b = 1 if len(inc) % 2 else 2
            for w in inc[:b]:
                pair[v, w] = None
                terminals.append((v, w))
            for i in range(b, len(inc), 2):
                x, y = inc[i], inc[i+1]
                pair[v, x] = y
                pair[v, y] = x
        used = set()
        paths = []
        for s, v in terminals:
            if edge(s, v) in used:
                continue
            path = [s, v]
            used.add(edge(s, v))
            while pair[path[-1], path[-2]] is not None:
                w = pair[path[-1], path[-2]]
                e0 = edge(path[-1], w)
                assert e0 not in used
                used.add(e0)
                path.append(w)
            paths.append(path)
        endpoint_load = Counter(v for pth in paths for v in (pth[0], pth[-1]))
        assert max(endpoint_load.values()) <= 1
        good = [pth for pth in paths if len(pth)-1 <= 2]
        for pth in good:
            assert len(set(pth)) == len(pth)
            assert nx.shortest_path_length(G, pth[0], pth[-1]) == len(pth)-1
        total_good += len(good)
    assert total_good > 0
    print(f'transition pairing: 100 Heawood configurations, '
          f'{total_good} edge-disjoint-per-configuration short geodesics')


def full_transition_partition_audit():
    """Finite toy audit of the Section 6 parity-transition construction.

    The 4-regular incidence graph of PG(2,3) has girth 6, not >100d;
    it tests exact edge accounting, not the asymptotic theorem or its
    concentration.  Sample statuses and permutations are independent.
    """
    p = 3
    projective = set()
    for x in product(range(p), repeat=3):
        if x == (0, 0, 0):
            continue
        first = next(v for v in x if v)
        inv = pow(first, -1, p)
        projective.add(tuple(inv*v % p for v in x))
    projective = sorted(projective)
    assert len(projective) == 13
    G = nx.Graph()
    G.add_nodes_from(range(26))
    for i, point in enumerate(projective):
        for j, line in enumerate(projective):
            if sum(a*b for a, b in zip(point, line)) % p == 0:
                G.add_edge(i, 13+j)
    assert nx.is_connected(G)
    assert {v for v, deg in G.degree if deg != 4} == set()
    girth = len(G) + 1
    for u, v in list(G.edges):
        G.remove_edge(u, v)
        girth = min(girth, 1 + nx.shortest_path_length(G, u, v))
        G.add_edge(u, v)
    assert girth == 6
    E = {edge(u, v) for u, v in G.edges}
    assert len(E) == 52
    rng = Random(6184)
    trial_count = total_paths = total_cycles = total_short = 0

    def erase(trail):
        # Chronological loop erasure, retaining each removed simple cycle.
        path = [trail[0]]
        position = {trail[0]: 0}
        cycles = []
        for v in trail[1:]:
            if v in position:
                j = position[v]
                cycle = path[j:] + [v]
                assert len(cycle) >= 4 and len(set(cycle[:-1])) == len(cycle)-1
                cycles.append(cycle)
                for w in path[j+1:]:
                    del position[w]
                path = path[:j+1]
            else:
                position[v] = len(path)
                path.append(v)
        return path, cycles

    for q in (0.0, .1, .25, .4, .5, .7, .9, 1.0):
        for _ in range(50):
            sampled = {uv for uv in sorted(E) if rng.random() < q}
            H = G.copy()
            H.remove_edges_from(sampled)
            source_edges = E - sampled
            pair = {}
            terminals = []
            for v in G:
                order = sorted(G.neighbors(v))
                rng.shuffle(order)  # uniform order of original incidences
                order = [w for w in order if edge(v, w) in source_edges]
                if len(order) % 2:
                    terminals.append((v, order[0]))
                    pair[v, order[0]] = None
                    order = order[1:]
                for j in range(0, len(order), 2):
                    x, y = order[j:j+2]
                    pair[v, x], pair[v, y] = y, x
            odd = {v for v, deg in H.degree if deg % 2}
            assert {v for v, w in terminals} == odd
            assert len(pair) == 2*len(source_edges)
            used = set()
            open_trails = []
            for start, w in terminals:
                if edge(start, w) in used:
                    continue
                trail = [start, w]
                used.add(edge(start, w))
                while pair[trail[-1], trail[-2]] is not None:
                    nxt = pair[trail[-1], trail[-2]]
                    uv = edge(trail[-1], nxt)
                    assert uv not in used
                    used.add(uv)
                    trail.append(nxt)
                assert trail[0] != trail[-1]
                open_trails.append(trail)
            assert 2*len(open_trails) == len(odd)
            closed_trails = []
            while used != source_edges:
                u, v = min(source_edges - used)
                first_edge = edge(u, v)
                trail = [u, v]
                used.add(first_edge)
                while True:
                    nxt = pair[trail[-1], trail[-2]]
                    assert nxt is not None
                    uv = edge(trail[-1], nxt)
                    if uv in used:
                        assert uv == first_edge and trail[-1] == u and nxt == v
                        break
                    used.add(uv)
                    trail.append(nxt)
                assert trail[-1] == trail[0]
                closed_trails.append(trail)
            assert used == source_edges

            paths, cycles = [], []
            for trail in open_trails:
                path, removed = erase(trail)
                assert len(path) >= 2 and path[0] == trail[0] and path[-1] == trail[-1]
                assert len(path) == len(set(path))
                paths.append(path)
                cycles.extend(removed)
                if len(trail)-1 <= 2:
                    # Girth six makes these original trails geodesics.
                    assert path == trail
                    assert nx.shortest_path_length(G, trail[0], trail[-1]) == len(trail)-1
                    total_short += 1
            for trail in closed_trails:
                path, removed = erase(trail)
                assert path == [trail[0]]
                cycles.extend(removed)
            load = Counter(v for path in paths for v in (path[0], path[-1]))
            assert set(load) == odd and all(c == 1 for c in load.values())
            assert all(len(c)-1 >= girth for c in cycles)
            assert girth*len(cycles) <= len(source_edges)
            all_piece_edges = Counter(edge(piece[j], piece[j+1])
                                      for piece in paths+cycles
                                      for j in range(len(piece)-1))
            assert set(all_piece_edges) == source_edges
            assert all(count == 1 for count in all_piece_edges.values())
            assert len(paths) == len(odd)//2
            trial_count += 1
            total_paths += len(paths)
            total_cycles += len(cycles)
    assert total_paths > 0 and total_cycles > 0 and total_short > 0
    print(f'full parity-transition partition: {trial_count} PG(2,3) samples, '
          f'{total_paths} simple paths, {total_cycles} simple cycles, '
          f'{total_short} short geodesics; endpoint load <=1 and exact edge partitions')


def odd_clique_blowup_audit():
    # Each base cycle lifts to s Hamilton cycles covering its complete
    # bipartite links: all matching-label maps are bijections and each
    # lifted cycle has total Z_s shift one. This is a finite structural test.
    cases = 0
    for length, s in product(range(3, 10), (3, 5, 7, 9, 11)):
        all_edges = set()
        shifts_by_edge = [set() for _ in range(length)]
        for r in range(s):
            if length % 2 == 0:
                shifts = [z for _ in range(length//2) for z in (r, -r)]
                shifts[0] += 1
            else:
                shifts = [r, r, 1-2*r] + [z for _ in range((length-3)//2)
                                            for z in (r, -r)]
            assert len(shifts) == length and sum(shifts) % s == 1
            C = nx.Graph()
            for j, shift in enumerate(shifts):
                shifts_by_edge[j].add(shift % s)
                for x in range(s):
                    u = j*s+x
                    v = ((j+1) % length)*s+(x+shift) % s
                    uv = edge(u, v)
                    assert uv not in all_edges
                    all_edges.add(uv)
                    C.add_edge(u, v)
            assert len(C) == length*s and C.number_of_edges() == length*s
            assert nx.is_connected(C) and all(deg == 2 for _, deg in C.degree)
        assert all(len(labels) == s for labels in shifts_by_edge)
        assert len(all_edges) == length*s*s
        cases += 1
    for s in (3, 5, 7, 9, 11):
        used = set()
        for r in range(0, s-1, 2):
            C = nx.Graph()
            for shift in (r, r+1):
                for x in range(s):
                    uv = edge(x, s+(x+shift) % s)
                    assert uv not in used
                    used.add(uv)
                    C.add_edge(*uv)
            assert len(C) == 2*s and nx.is_connected(C)
            assert all(deg == 2 for _, deg in C.degree)
        remainder = {edge(x, s+(x+s-1) % s) for x in range(s)}
        assert not (used & remainder) and len(used | remainder) == s*s
    spectra = 0
    for F in (nx.cycle_graph(5), nx.complete_graph(5), nx.petersen_graph()):
        A = nx.to_numpy_array(F)
        degrees = A.sum(axis=1)
        assert len(set(degrees)) == 1
        for s in (3, 5, 7):
            B = np.kron(A, np.ones((s, s))) + np.kron(np.eye(len(F)),
                                                       np.ones((s, s))-np.eye(s))
            observed = np.linalg.eigvalsh(B)
            expected = np.sort(np.concatenate((s*np.linalg.eigvalsh(A)+s-1,
                                                -np.ones((s-1)*len(F)))))
            assert np.allclose(observed, expected, atol=1e-8)
            assert np.all(B.sum(axis=1) == s*(degrees[0]+1)-1)
            spectra += 1
    print(f'odd clique blowup: {cases} cycle lifts, 5 bipartite decompositions, '
          f'{spectra} adjacency spectra')


def fresh_stop_probability_audit():
    # Sum the exact binomial formula for the stop hazard at a fresh vertex.
    # These finite examples test the constants but not their asymptotics.
    checked = 0
    minimum_success = 1.0
    zeta = exp(-6)/18
    for d, delta in product((100, 1000, 10000), (.25, .5, .75)):
        q = d**(-delta)
        stop = 0.0
        for x in range(1, d, 2):  # h=d-x is odd
            log_prob = (lgamma(d)-lgamma(x+1)-lgamma(d-x)
                        + x*log(q)+(d-1-x)*log1p(-q))
            stop += exp(log_prob)/(d-x)
        start = (1-(1-2*q)**d)/2
        assert start >= 1/3 and 1/(3*d) <= stop <= 3/d
        success = start*((1-stop)**(d//2-1)-(1-stop)**d)
        assert success >= zeta
        minimum_success = min(minimum_success, success)
        checked += 1
    print(f'fresh-vertex stop hazard: {checked} binomial cases, '
          f'min success={minimum_success:.6g} >= e^-6/18={zeta:.6g}')


def main():
    bridge_audit()
    actual_bridge_round()
    cycle_intersection_audit()
    arithmetic_audit()
    parameter_audit()
    for p in (3, 5, 7, 11):
        quadratic_field_example(p)
    poincare_audit()
    transition_pairing_audit()
    full_transition_partition_audit()
    odd_clique_blowup_audit()
    fresh_stop_probability_audit()
    print('All finite audits passed; none is an all-order proof.')


if __name__ == '__main__':
    main()
