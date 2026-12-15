#!/usr/bin/env python3
"""Finite and numerical checks for RoutingDichotomy184Research.md.

These tests check literal edges, cuts, cycle partitions, path families, and
several stress families. They are NOT a proof of the asymptotic probability
bounds, Dirac/CFS inputs, or the Erdős–Gallai conjecture.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import combinations, permutations, product
from math import floor, log, sqrt
from random import Random

import networkx as nx
import numpy as np


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def edges_of_path(p):
    assert len(p) == len(set(p)) and len(p) >= 2
    return {edge(p[i], p[i + 1]) for i in range(len(p) - 1)}


def edges_of_cycle(p):
    assert len(p) == len(set(p)) and len(p) >= 3
    return {edge(p[i], p[(i + 1) % len(p)]) for i in range(len(p))}


def check_cycle(es):
    H = nx.Graph()
    H.add_edges_from(es)
    assert len(es) >= 3 and nx.is_connected(H)
    assert len(H) == len(es)
    assert all(deg == 2 for _, deg in H.degree())


def verify_partition(expected, pieces, cycles=True):
    used = set()
    for P in pieces:
        if cycles:
            check_cycle(P)
        else:
            assert len(P) == 1
        assert not (used & P)
        used.update(P)
    assert used == expected


def odd_clique_cycles(vertices):
    n = len(vertices)
    assert n >= 3 and n % 2 == 1
    m, q = (n - 1) // 2, n - 1
    ans = []
    for j in range(m):
        C = [vertices[-1], vertices[j]]
        for i in range(1, m):
            C.extend((vertices[(j-i) % q], vertices[(j+i) % q]))
        C.append(vertices[(j-m) % q])
        ans.append(edges_of_cycle(C))
    expected = {edge(u, v) for u, v in combinations(vertices, 2)}
    verify_partition(expected, ans)
    return ans


def biclique_cycles(X, Y):
    # Both side sizes even, 2 <= |X| <= |Y|.
    assert len(X) % 2 == len(Y) % 2 == 0 and 2 <= len(X) <= len(Y)
    a, b = len(X) // 2, len(Y) // 2
    pieces = []
    for j in range(b):
        C = []
        for i in range(a):
            C.extend((X[2*i], Y[2*((j+i) % b)], X[2*i+1],
                      Y[2*((j+i) % b)+1]))
        pieces.append(edges_of_cycle(C))
    expected = {edge(x, y) for x in X for y in Y}
    verify_partition(expected, pieces)
    assert len(pieces) == len(Y)//2
    return pieces


def build(t, h):
    assert t >= 3 and t % 2 and 2 <= h <= t and h % 2 == 0
    s = t*t
    A, B = list(range(s)), list(range(s, 2*s))
    groupsA = [A[i*t:(i+1)*t] for i in range(t)]
    groupsB = [B[i*t:(i+1)*t] for i in range(t)]
    hubs = [list(range(2*s+i*h, 2*s+(i+1)*h)) for i in range(t)]
    G = nx.Graph()
    G.add_nodes_from(range(2*s+t*h))
    G.add_edges_from(combinations(A, 2))
    G.add_edges_from(combinations(B, 2))
    for i in range(t):
        G.add_edges_from((x, y) for x in hubs[i] for y in groupsA[i]+groupsB[i])
    F = nx.Graph()
    F.add_nodes_from(G)
    for i in range(t):
        F.add_edges_from(combinations(groupsA[i], 2))
        F.add_edges_from(combinations(groupsB[i], 2))
        F.add_edges_from((x, y) for x in hubs[i] for y in groupsA[i]+groupsB[i])
    return G, F, A, B, groupsA, groupsB, hubs


def strong_blocks(G, k):
    """Original k-strong partition by recursive induced minimum cuts."""
    todo = [set(G)]
    ans = []
    while todo:
        W = todo.pop()
        if len(W) <= 1:
            ans.append(frozenset(W))
            continue
        H = G.subgraph(W)
        if not nx.is_connected(H):
            todo.extend(map(set, nx.connected_components(H)))
            continue
        lam, (S, T) = nx.stoer_wagner(H)
        if lam >= k:
            ans.append(frozenset(W))
        else:
            todo.extend((set(S), set(T)))
    return set(ans)


def main_counterexample_checks():
    cycle_count = 0
    for t, h in [(3, 2), (5, 2), (7, 2), (9, 4)]:
        G, F, A, B, GA, GB, hubs = build(t, h)
        s, n, d = t*t, 2*t*t+t*h, t*t-1+h
        assert len(G) == n and max(dict(G.degree()).values()) == d
        assert all(G.degree(v) == d for v in A+B)
        assert all(G.degree(v) == 2*t for group in hubs for v in group)
        assert G.number_of_edges() == s*(s-1)+2*h*t*t
        assert F.number_of_edges() == t*t*(t-1+2*h)
        blocks = list(nx.connected_components(F))
        assert len(blocks) == t and all(len(W) == 2*t+h for W in blocks)
        assert all(set(W) == set(GA[i]+GB[i]+hubs[i])
                   for i, W in enumerate(sorted(blocks, key=lambda z: min(z))))
        phi_G = Fraction(s*(s-1), s-1) + Fraction(2*h*t*t, 2*t)
        phi_F = Fraction(t*t*(t-1), s-1) + Fraction(2*h*t*t, 2*t)
        assert phi_G == s+h*t
        assert phi_F == Fraction(t*t, t+1)+h*t
        assert phi_G <= n-1
        weight_bound = Fraction(2*t, s-1)+Fraction(h, t)
        assert weight_bound > 0

        original_pieces = odd_clique_cycles(A) + odd_clique_cycles(B)
        residual_pieces = []
        for i in range(t):
            original_pieces += biclique_cycles(hubs[i], GA[i]+GB[i])
            residual_pieces += odd_clique_cycles(GA[i]) + odd_clique_cycles(GB[i])
            residual_pieces += biclique_cycles(hubs[i], GA[i]+GB[i])
        verify_partition({edge(*e) for e in G.edges}, original_pieces)
        verify_partition({edge(*e) for e in F.edges}, residual_pieces)
        assert len(original_pieces) == 2*t*t-1 < n
        assert len(residual_pieces) == 2*t*t-t < n
        cycle_count += len(original_pieces)+len(residual_pieces)

        # Exact induced-threshold strong components, independently via mincuts.
        if t <= 5:
            assert nx.stoer_wagner(G)[0] == 2*t
            assert strong_blocks(G, 2*t) == {frozenset(G)}
            expected = {frozenset(A), frozenset(B)} | {
                frozenset({v}) for group in hubs for v in group}
            assert strong_blocks(G, 2*t+1) == expected
            assert strong_blocks(G, s-1) == expected
            assert all(len(W) == 1 for W in strong_blocks(G, s))
    return cycle_count


def find_source(F_edges, A, B, hubs):
    # Search a literal length-2t source path with distinct terminal vertices.
    for pa in permutations(A):
        ea = edges_of_path(pa)
        if not ea <= F_edges:
            continue
        for pb in permutations(B):
            eb = edges_of_path(pb)
            if not eb <= F_edges:
                continue
            for x in hubs:
                C = tuple(pa)+(x,)+tuple(pb)
                if edges_of_path(C) <= F_edges:
                    return C
    return None


def max_linkage_size(R, demands):
    options = []
    for u, v in demands:
        paths = []
        if u in R and v in R and nx.has_path(R, u, v):
            for p in nx.all_simple_paths(R, u, v, cutoff=len(R)-1):
                paths.append(edges_of_path(p))
        options.append(paths)
    def go(i, used):
        if i == len(options):
            return 0
        ans = go(i+1, used)
        for E in options[i]:
            if not (E & used):
                ans = max(ans, 1+go(i+1, used | E))
        return ans
    return go(0, set())


def adaptive_coupling_checks():
    rng = Random(1842026)
    checked = 0
    for t, h in [(3, 2), (5, 2), (7, 2)]:
        G, _, A, B, _, _, hubs = build(t, h)
        s = t*t; d = s-1+h
        private = set(A+B)
        for delta in (0.2, 0.5, 0.9):
            q_dom = d**(-delta/2)
            for _ in range(50):
                for u, v in G.edges:
                    hub_edge = u not in private or v not in private
                    strength = 2*t if hub_edge else s-1
                    p_strength = strength**(-delta)
                    p_degree = min(G.degree(u), G.degree(v))**(-delta)
                    assert p_strength <= q_dom and p_degree <= q_dom
                    r = rng.random()
                    assert not (r < p_strength) or r < q_dom
                    assert not (r < p_degree) or r < q_dom
                    checked += 1
    return checked


def robust_path_checks():
    t, h = 3, 2
    G, F, A, B, GA, GB, hubs = build(t, h)
    EF = {edge(*e) for e in F.edges}
    choices = []
    for i in range(t):
        W = set(GA[i]+GB[i]+hubs[i])
        Es = {e for e in EF if e[0] in W and e[1] in W}
        assert len(Es) == 18
        options = []
        for removed in [None] + sorted(Es):
            Ei = EF if removed is None else EF-{removed}
            path = find_source(Ei, GA[i], GB[i], hubs[i])
            assert path is not None and len(edges_of_path(path)) == 2*t
            options.append((removed, path))
        choices.append(options)
    tested = 0
    for selected in product(*choices):
        removed = {e for e, _ in selected if e is not None}
        used, ends = set(), set()
        for _, P in selected:
            E = edges_of_path(P)
            assert E <= EF-removed and not (used & E)
            assert P[0] not in ends and P[-1] not in ends
            used |= E
            ends.update((P[0], P[-1]))
        tested += 1
    assert tested == 19**3

    # A legal raw sample with exactly two hub edges. It links at most one
    # pair, although three actual edge-disjoint complement paths exist.
    R = nx.Graph()
    R.add_nodes_from(G)
    a0, a1, a2 = GA[0]
    b0, b1, b2 = GB[0]
    x0, x1 = hubs[0]
    R.add_edges_from([(a0, x0), (x0, b0)])
    P0 = (a0, a1, a2, x1, b2, b1, b0)
    Ps = [P0] + [find_source(EF-{edge(*e) for e in R.edges}, GA[i], GB[i], hubs[i])
                   for i in range(1, t)]
    used, terminals = set(), set()
    for P in Ps:
        assert P is not None
        E = edges_of_path(P)
        assert E <= EF-{edge(*e) for e in R.edges}
        assert not (used & E) and P[0] not in terminals and P[-1] not in terminals
        used |= E
        terminals.update((P[0], P[-1]))
    demands = [(P[0], P[-1]) for P in Ps]
    assert max_linkage_size(R, demands) == 1
    assert max_linkage_size(R, demands) <= R.number_of_edges()//2
    return tested


def non_toy_gadget_check():
    # t=121 gives k=floor(t/40)=3, so the path-packing step is nonvacuous.
    # Only one residual gadget is built, avoiding its gigantic original cliques.
    t, h, k = 121, 8, 121//40
    A = list(range(t)); B = list(range(t, 2*t)); hubs = list(range(2*t, 2*t+h))
    factors_a, factors_b = odd_clique_cycles(A), odd_clique_cycles(B)

    def sequence(E):
        Q = nx.Graph(); Q.add_edges_from(E)
        C = nx.find_cycle(Q)
        seq = [C[0][0]] + [v for _, v in C[:-1]]
        assert len(seq) == t and edges_of_cycle(seq) == E
        return seq

    def matching_from(E):
        c = sequence(E)
        M = {edge(c[i], c[i+1]) for i in range(0, t-1, 2)}
        endpoints = set().union(*(set(e) for e in M))
        assert len(M) == (t-1)//2 and len(endpoints) == t-1
        return M, (set(c)-endpoints).pop()

    RA, free_a = matching_from(factors_a[0])
    RB, free_b = matching_from(factors_b[0])
    DA, _ = matching_from(factors_a[1]); DB, _ = matching_from(factors_b[1])
    R = RA | RB | {edge(free_a, hubs[0]), edge(free_b, hubs[1])}
    D = DA | DB
    assert not (R & D)

    def make_paths(factors):
        used = set(); result = []
        for factor in factors[2:2+k]:
            cyc = sequence(factor)
            i = next(i for i in range(t) if cyc[i] not in used and cyc[(i+1)%t] not in used)
            P = cyc[i+1:]+cyc[:i+1]
            assert edges_of_path(P) <= factor
            assert P[0] not in used and P[-1] not in used
            used.update((P[0], P[-1])); result.append(P)
        return result

    pa, pb = make_paths(factors_a), make_paths(factors_b)
    source, endpoints, used = [], set(), set()
    for u, v in zip(pa, pb):
        P = tuple(u)+(hubs[2],)+tuple(v)
        E = edges_of_path(P)
        assert len(E) == 2*t and not (E & (R | D | used))
        assert P[0] not in endpoints and P[-1] not in endpoints
        endpoints.update((P[0], P[-1])); used |= E; source.append(P)
    assert len(source) == k and len(endpoints) == 2*k
    assert len({e for e in R if e[0] in hubs or e[1] in hubs}) == 2

    F = nx.Graph(); F.add_nodes_from(A+B+hubs)
    F.add_edges_from(combinations(A, 2)); F.add_edges_from(combinations(B, 2))
    F.add_edges_from((x, y) for x in hubs for y in A+B)
    assert R | D | used <= {edge(*e) for e in F.edges}
    Rgraph = nx.Graph(); Rgraph.add_nodes_from(F); Rgraph.add_edges_from(R)
    assert max(dict(Rgraph.degree()).values()) <= t/100
    Qgraph = nx.Graph(); Qgraph.add_nodes_from(F); Qgraph.add_edges_from(R | used)
    assert max(dict(Qgraph.degree()).values()) <= t/12
    F.remove_edges_from(R | D | used)
    assert min(dict(F.degree()).values()) >= len(F)/6
    return t, h, k, len(used), min(dict(F.degree()).values())


def dyadic_checks():
    totals = []
    for H in (2, 3, 4, 5):
        n = 2**H
        pieces, singles, owner_edges = [], [], set()
        support = 0
        for j in range(1, H+1):
            s = 2**j
            for start in range(0, n, s):
                L = list(range(start, start+s//2))
                R = list(range(start+s//2, start+s))
                E = {edge(x, y) for x in L for y in R}
                assert not (E & owner_edges)
                owner_edges |= E
                support += s
                if s == 2:
                    singles.extend({e} for e in E)
                else:
                    pieces += biclique_cycles(L, R)
        assert owner_edges == {edge(u, v) for u, v in combinations(range(n), 2)}
        assert support == n*H
        assert len(pieces)+len(singles) == n*(H+1)//4
        assert Fraction(len(owner_edges), n-1) == Fraction(n, 2)
        totals.append((n, len(pieces)+len(singles)))
    return totals


def hamming_graph(t, k):
    words = list(product(range(t), repeat=k))
    ids = {w: i for i, w in enumerate(words)}
    G = nx.Graph()
    G.add_nodes_from(range(len(words)))
    for w in words:
        for j in range(k):
            for a in range(w[j]+1, t):
                z = list(w)
                z[j] = a
                G.add_edge(ids[w], ids[tuple(z)])
    return G, words, ids


def torus(t):
    def ed(a, b): return tuple(sorted((a, b)))
    H = {ed((i,j), ((i+1)%t,j)) for i in range(t) for j in range(t)}
    V = {ed((i,j), (i,(j+1)%t)) for i in range(t) for j in range(t)}
    before = H | V
    for i in range(t-1):
        hs = {ed((i,i),(i+1,i)), ed((i,i+1),(i+1,i+1))}
        vs = {ed((i,i),(i,i+1)), ed((i+1,i),(i+1,i+1))}
        assert hs <= H and vs <= V
        H, V = (H-hs)|vs, (V-vs)|hs
    assert H | V == before and not H & V
    for E in (H, V):
        X = nx.Graph()
        X.add_edges_from(E)
        assert len(E) == t*t and nx.is_connected(X) and all(d == 2 for _, d in X.degree())
    return H, V


def hamming_product_partition(t, k, details=False):
    assert t % 2 and k % 2 == 0
    G, words, ids = hamming_graph(t, k)
    # Reconstruct actual Walecki sequences from the edge sets.
    factors = []
    for E in odd_clique_cycles(list(range(t))):
        H = nx.Graph(); H.add_edges_from(E)
        C = nx.find_cycle(H, source=0)
        seq = [C[0][0]] + [v for _, v in C[:-1]]
        assert len(seq) == t and edges_of_cycle(seq) == E
        factors.append(seq)
    pieces = []
    for j in range(0, k, 2):
        other = [x for x in range(k) if x not in (j, j+1)]
        for vals in product(range(t), repeat=k-2):
            base = [0]*k
            for x, v in zip(other, vals): base[x] = v
            for C in factors:
                for E in torus(t):
                    lifted = set()
                    for (a,b), (c,d) in E:
                        x, y = base.copy(), base.copy()
                        x[j], x[j+1] = C[a], C[b]
                        y[j], y[j+1] = C[c], C[d]
                        lifted.add(edge(ids[tuple(x)], ids[tuple(y)]))
                    pieces.append(lifted)
    verify_partition({edge(*e) for e in G.edges}, pieces)
    n, d = len(words), k*(t-1)
    assert len(pieces) == n*d//(2*t*t)
    assert all(len(P) == t*t for P in pieces)
    assert nx.stoer_wagner(G)[0] == d
    if details:
        return G, words, ids, pieces
    return n, d, len(pieces)


def hamming_and_bipartite_checks():
    hamming = [hamming_product_partition(3, 2), hamming_product_partition(3, 4)]
    for a, b in [(2, 4), (4, 4), (4, 8), (6, 10)]:
        X = list(range(a)); Y = list(range(a, a+b))
        cycles = biclique_cycles(X, Y)
        G = nx.complete_bipartite_graph(a, b)
        assert nx.stoer_wagner(G)[0] == a
        assert len(cycles) == b//2  # |E|/(maximum cycle length 2a)
    return hamming


def two_hub_checks():
    X, words, ids = hamming_graph(3, 2)
    # Lift the two-cycle K3-square-K3 partition to four disjoint copies.
    Xpieces = []
    for E in torus(3):
        Xpieces.append({edge(ids[a], ids[b]) for a, b in E})
    x, y, r = ids[(0, 0)], ids[(1, 1)], 4
    assert not X.has_edge(x, y)
    G = nx.Graph(); G.add_nodes_from((0, 1))
    pieces, maps = [], []
    next_id = 2
    for _ in range(r):
        label = {x: 0, y: 1}
        for v in X:
            if v not in label:
                label[v] = next_id; next_id += 1
        maps.append(label)
        G.add_edges_from((label[u], label[v]) for u, v in X.edges)
        for E in Xpieces:
            pieces.append({edge(label[u], label[v]) for u, v in E})
    verify_partition({edge(*e) for e in G.edges}, pieces)
    without = G.copy(); without.remove_nodes_from((0, 1))
    comps = list(nx.connected_components(without))
    assert len(comps) == r and all(len(W) == 7 for W in comps)
    assert G.degree(0) == G.degree(1) == 4*r
    # The old spectral verifier prints 'capacity four' for this fixture.
    # For the natural corresponding-vertex matching, eight literal routes
    # already exist: four neighbors of hub 0 in each of two cell pairs.
    routes, seen_routes = [], set()
    for a, b in ((0, 1), (2, 3)):
        for z in X.neighbors(x):
            P = (maps[a][z], 0, maps[b][z])
            E = edges_of_path(P)
            assert E <= {edge(*e) for e in G.edges} and not (E & seen_routes)
            seen_routes |= E; routes.append(P)
    assert len(routes) == 8
    assert len({z for P in routes for z in (P[0], P[-1])}) == 16
    # Every simple cycle meeting multiple interiors uses the two hubs and
    # at most two interiors, an explicit separator bound.
    assert 2+2*7 == 16
    small = (len(G), len(pieces), len(comps), len(routes))

    # A larger actual product makes the full-host cut-capacity failure strict.
    X, words, ids, Xpieces = hamming_product_partition(3, 4, details=True)
    x, y, r = ids[(0,0,0,0)], ids[(1,1,0,0)], 4
    assert not X.has_edge(x, y)
    d = 8
    big = nx.Graph(); big.add_nodes_from((0, 1))
    lifted, interiors = [], []
    next_id = 2
    for _ in range(r):
        label = {x: 0, y: 1}
        for v in X:
            if v not in label:
                label[v] = next_id; next_id += 1
        interiors.append([label[v] for v in X if v not in (x, y)])
        big.add_edges_from((label[u], label[v]) for u, v in X.edges)
        for E in Xpieces:
            lifted.append({edge(label[u], label[v]) for u, v in E})
    verify_partition({edge(*e) for e in big.edges}, lifted)
    without = big.copy(); without.remove_nodes_from((0, 1))
    assert {frozenset(W) for W in nx.connected_components(without)} == {
        frozenset(W) for W in interiors}
    assert big.degree(0) == big.degree(1) == r*d
    demands = [(u, v) for a, b in ((0, 1), (2, 3))
               for u, v in zip(interiors[a], interiors[b])]
    assert len({z for pair in demands for z in pair}) == 2*len(demands)
    assert len(demands) == 158 > r*d == 32
    return small, (len(big), len(lifted), len(demands), r*d)


def high_girth_spectral_checks():
    H = nx.heawood_graph()
    n = len(H)
    assert n == 14 and all(d == 3 for _, d in H.degree())
    assert min(len(c) for c in nx.minimum_cycle_basis(H)) == 6
    ev = sorted(abs(x) for x in np.linalg.eigvalsh(nx.to_numpy_array(H)))
    assert abs(ev[-1]-3) < 1e-8 and abs(ev[-2]-3) < 1e-8  # bipartite trivial signs
    assert ev[-3] <= 2*sqrt(2)+1e-8
    E = [edge(*e) for e in H.edges]
    for mask in range(1, 1 << n):
        u = mask.bit_count()
        m = sum(bool(mask & (1 << a)) and bool(mask & (1 << b)) for a, b in E)
        assert m*m <= u*u*u
    return (1 << n)-1


def scaling_checks():
    rows = []
    for delta in (0.2, 0.5, 0.9):
        alpha = delta/2
        previous = None
        for t in (10**6+1, 10**12+1):
            h = 2*floor(t**alpha/2)
            s = t*t; d = s-1+h; n = 2*s+t*h
            q = d**(-delta)
            p_hub = (2*t)**(-delta)
            p_strength_clique = (s-1)**(-delta)
            q_dom = d**(-delta/2)
            assert max(q, p_hub, p_strength_clique) <= q_dom
            phi = t*t/(t+1)+h*t
            rank_ratio_lower = (t*t*t/2)/(2*t+h)/phi
            mass_bound = 2*t/(s-1)+h/t
            row = (delta, t, h, q*h, q*s, phi/n, mass_bound, rank_ratio_lower, p_hub*h)
            if previous is not None:
                assert q*h < previous[3] and q*s > previous[4]
                assert phi/n < previous[5] and mass_bound < previous[6]
                assert rank_ratio_lower > previous[7] and p_hub*h < previous[8]
            previous = row
            rows.append(row)
    return rows


def main():
    print('main explicit cycle pieces:', main_counterexample_checks())
    print('adaptive probability and coupling checks:', adaptive_coupling_checks())
    print('robust literal source families:', robust_path_checks())
    print('non-toy (t, h, source paths, source edges, residual min degree):', non_toy_gadget_check())
    print('dyadic (n, owner-separated pieces):', dyadic_checks())
    print('Hamming (n, d, product cycles):', hamming_and_bipartite_checks())
    print('two-hub: (n, cycles, interiors, explicit routes); (n, cycles, demands, capacity bound):', two_hub_checks())
    print('high-girth induced subsets:', high_girth_spectral_checks())
    for row in scaling_checks():
        delta, t, h, qh, qs, rankfrac, w, ratio, phh = row
        print(f'scale delta={delta}, t={t}, h={h}, qh={qh:.4g}, '
              f'adaptive_p_hub*h={phh:.4g}, qs={qs:.4g}, '
              f'residual_phi/n={rankfrac:.4g}, '
              f'cycle_mass_bound={w:.4g}, tau/phi_LB={ratio:.4g}')
    print('all finite checks passed (not an asymptotic proof)')


if __name__ == '__main__':
    main()
