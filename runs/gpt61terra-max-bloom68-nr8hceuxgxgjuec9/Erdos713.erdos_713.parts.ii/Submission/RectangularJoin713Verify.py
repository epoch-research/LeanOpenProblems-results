#!/usr/bin/env python3
"""Finite/algebraic checks for RectangularJoin713.md; not asymptotic proofs."""

from itertools import combinations, product
from math import exp, floor, log, sin, cos, sqrt

import networkx as nx
import numpy as np
from scipy.optimize import minimize_scalar


def close(x, y, rel=1e-9):
    return abs(x-y) <= rel * max(1.0, abs(x), abs(y))


def has_uncolored_copy(host, pattern):
    return nx.algorithms.isomorphism.GraphMatcher(host, pattern).subgraph_is_monomorphic()


def double_cover(g):
    d = nx.Graph()
    d.add_nodes_from((x, side) for x in g for side in (0, 1))
    for x, y in g.edges:
        d.add_edge((x, 0), (y, 1))
        d.add_edge((y, 0), (x, 1))
    assert d.number_of_edges() == 2*g.number_of_edges()
    return d


def quotient_opposite_nonedge(h, u, v, colors):
    assert not h.has_edge(u, v) and colors[u] != colors[v]
    # A frozenset records the merged pair, all other vertices get singleton labels.
    label = {w: (frozenset((u, v)) if w == u or w == v else frozenset((w,)))
             for w in h}
    q = nx.Graph()
    q.add_nodes_from(label.values())
    q.add_edges_from((label[x], label[y]) for x, y in h.edges)
    assert q.number_of_nodes() == h.number_of_nodes()-1
    assert nx.number_of_selfloops(q) == 0
    assert not has_uncolored_copy(q, h)
    d = double_cover(q)
    emb = {w: (label[w], colors[w]) for w in h}
    assert len(set(emb.values())) == len(h)
    assert all(d.has_edge(emb[x], emb[y]) for x, y in h.edges)
    assert has_uncolored_copy(d, h)
    # Retain validity when the base host is padded beyond |H|.
    q.add_nodes_from(("isolate", i) for i in range(3))
    assert not has_uncolored_copy(q, h)
    assert has_uncolored_copy(double_cover(q), h)


def has_complete_bipartite(g, s, t):
    vertices = list(g)
    for roots in combinations(vertices, s):
        common = set(vertices)
        for u in roots:
            common.intersection_update(g.neighbors(u))
        if len(common) >= t:
            return True
    return False


def check_cover():
    c8 = nx.cycle_graph(8)
    quotient_opposite_nonedge(c8, 0, 3, {i: i % 2 for i in c8})
    cube = nx.hypercube_graph(3)
    colors = {u: sum(u) % 2 for u in cube}
    quotient_opposite_nonedge(cube, (0, 0, 0), (1, 1, 1), colors)
    # Exhaust every five-vertex graph for several complete bipartite cores.
    n = 5
    potential = list(combinations(range(n), 2))
    patterns = [(1, 2), (2, 2), (2, 3), (3, 3)]
    checked = 0
    for mask in range(1 << len(potential)):
        g = nx.Graph()
        g.add_nodes_from(range(n))
        g.add_edges_from(edge for i, edge in enumerate(potential) if mask & (1 << i))
        d = double_cover(g)
        for s, t in patterns:
            if not has_complete_bipartite(g, s, t):
                assert not has_complete_bipartite(d, s, t)
                checked += 1
    # A C8-free bipartite graph can fold to K4, which contains C4.
    labels = [0, 1, 2, 3, 1, 0, 3, 2]
    fold = nx.Graph()
    fold.add_nodes_from(range(4))
    fold.add_edges_from((labels[i], labels[(i+1) % 8]) for i in range(8))
    assert nx.is_isomorphic(fold, nx.complete_graph(4))
    assert not has_complete_bipartite(c8, 2, 2)
    assert has_complete_bipartite(fold, 2, 2)
    print('double-cover/quotient checks passed;', checked, 'complete-core cases')


def projective_points(q):
    result = set()
    for vec in product(range(q), repeat=3):
        if vec == (0, 0, 0):
            continue
        leading = next(v for v in vec if v)
        inverse = pow(leading, -1, q)
        result.add(tuple(v*inverse % q for v in vec))
    assert len(result) == q*q+q+1
    return sorted(result)


def dot(x, y, q):
    return sum(a*b for a, b in zip(x, y)) % q


def no_c4_by_codegrees(g):
    verts = list(g)
    return all(len(set(g.neighbors(u)) & set(g.neighbors(v))) <= 1
               for u, v in combinations(verts, 2))


def check_projective_graphs():
    for q in (2, 3, 5, 7):
        pts = projective_points(q)
        q2 = len(pts)
        polarity = nx.Graph()
        polarity.add_nodes_from(pts)
        polarity.add_edges_from((x, y) for x, y in combinations(pts, 2)
                                if dot(x, y, q) == 0)
        absolute = sum(dot(x, x, q) == 0 for x in pts)
        assert 2*polarity.number_of_edges() == q2*(q+1)-absolute
        assert all(q <= polarity.degree(x) <= q+1 for x in pts)
        assert no_c4_by_codegrees(polarity)
        matrix = np.array([[int(dot(x, y, q) == 0) for y in pts] for x in pts], dtype=int)
        assert np.array_equal(matrix @ matrix, q*np.eye(q2, dtype=int)+np.ones((q2, q2), dtype=int))
        adjacency = matrix-np.diag(np.diag(matrix))
        assert np.linalg.eigvalsh(adjacency)[0] >= -sqrt(q)-1-1e-9
        if q <= 3:
            best_cut = max(sum(bool(mask & (1 << i)) != bool(mask & (1 << j))
                               for i in range(q2) for j in range(i+1, q2)
                               if adjacency[i, j])
                           for mask in range(1 << q2))
            assert best_cut <= polarity.number_of_edges()/2+(sqrt(q)+1)*q2/4+1e-9
        incidence = nx.Graph()
        incidence.add_nodes_from((0, x) for x in pts)
        incidence.add_nodes_from((1, y) for y in pts)
        incidence.add_edges_from(((0, x), (1, y)) for x in pts for y in pts
                                 if dot(x, y, q) == 0)
        assert incidence.number_of_edges() == q2*(q+1)
        assert all(incidence.degree(v) == q+1 for v in incidence)
        assert no_c4_by_codegrees(incidence)
    print('projective polarity and incidence checks passed for q=2,3,5,7')


def check_isolates_and_stars():
    # H=2K2 plus three isolated vertices is genuinely H-free on six vertices,
    # and padding can create H.  The property uses non-induced copies.
    h = nx.Graph()
    h.add_nodes_from(range(7))
    h.add_edges_from([(0, 1), (2, 3)])
    six = nx.complete_bipartite_graph(3, 3)
    seven = nx.complete_bipartite_graph(3, 4)
    assert not has_uncolored_copy(six, h)
    assert has_uncolored_copy(seven, h)
    for m in range(1, 5):
        for n in range(1, 5):
            if m*n > 12:
                continue
            positions = list(product(range(m), range(n)))
            best = 0
            for mask in range(1 << len(positions)):
                edges = [edge for i, edge in enumerate(positions) if mask & (1 << i)]
                matching_two = any(a != c and b != d
                                   for (a, b), (c, d) in combinations(edges, 2))
                if not matching_two:
                    best = max(best, len(edges))
            assert best == max(m, n), (m, n, best)
    print('isolate-padding and 2K2-star checks passed')


def R_formula(alpha, a, b):
    u, v = min(a, b), max(a, b)
    delta = alpha - 1
    if v <= u/delta:
        val = (a+b)**alpha
    else:
        val = alpha**alpha * delta**(1-alpha) * v*u**delta
    return val/(a*b)


def check_family_cut_characterization():
    alpha, c, d = sqrt(2), .45, .12
    threshold = lambda k: c*k**alpha+d*k
    # For every graph on five vertices and every disjoint cut, a violating
    # crossing graph must have a violating connected component.
    verts = range(5)
    potential = list(combinations(verts, 2))
    total_violations = 0
    for mask in range(1 << len(potential)):
        edges = [edge for i, edge in enumerate(potential) if mask & (1 << i)]
        for colors in product(range(3), repeat=5):
            active = sum(value != 0 for value in colors)
            crossing = [(u, v) for u, v in edges if {colors[u], colors[v]} == {1, 2}]
            if len(crossing) <= threshold(active):
                continue
            total_violations += 1
            graph = nx.Graph(crossing)
            assert any(graph.subgraph(component).number_of_edges() > threshold(len(component))
                       for component in nx.connected_components(graph))
    assert total_violations > 0

    # For a bipartite host, constraints on its natural subrectangles are
    # equivalent to constraints on all (possibly mixed) disjoint cuts.
    positions = list(product(range(3), range(3, 6)))
    arbitrary, natural = [], []
    for colors in product(range(3), repeat=6):
        active = sum(value != 0 for value in colors)
        crossmask = sum(1 << i for i, (u, v) in enumerate(positions)
                        if {colors[u], colors[v]} == {1, 2})
        arbitrary.append((crossmask, threshold(active)))
    for vertex_mask in range(1 << 6):
        active = vertex_mask.bit_count()
        crossmask = sum(1 << i for i, (u, v) in enumerate(positions)
                        if vertex_mask & (1 << u) and vertex_mask & (1 << v))
        natural.append((crossmask, threshold(active)))
    for host in range(1 << len(positions)):
        bad_arbitrary = any((host & selected).bit_count() > cap
                            for selected, cap in arbitrary)
        bad_natural = any((host & selected).bit_count() > cap
                          for selected, cap in natural)
        assert bad_arbitrary == bad_natural

    # The linear term lets the prescribed sharp coefficient 2c be arbitrary.
    for alpha in (1.1, sqrt(2), 1.5, 1.9):
        beta = 2-alpha
        for target in (1e-6, 1.0, 100.0):
            c = target/2
            d = max(0, 8/beta-c)
            for k in range(1, 100):
                assert beta*(c*k**alpha+d*k)/2 + 1e-9 >= 4*k
    print('connected-family and mixed-cut checks passed;', total_violations, 'violating cuts')


def check_optimizer():
    for alpha in (1.1, sqrt(2), 1.5, 1.9):
        for a, b in ((1., 1.), (1., 1.5), (1., 4.), (0.2, 2.), (3., .4)):
            # Homogeneity makes the only candidates lie on x=a or y=b.
            def objective(x, y):
                return (x+y)**alpha/(x*y)
            first = minimize_scalar(lambda y: objective(a, y),
                                    bounds=(b*1e-9, b), method='bounded',
                                    options={'xatol': 1e-12})
            second = minimize_scalar(lambda x: objective(x, b),
                                     bounds=(a*1e-9, a), method='bounded',
                                     options={'xatol': 1e-12})
            numerical = min(first.fun, second.fun, objective(a, b))
            assert close(numerical, R_formula(alpha, a, b), rel=1e-7), (alpha, a, b)
    alpha = sqrt(2)
    assert close(1/(alpha-1), alpha+1)
    print('rectangular optimizer checks passed; sqrt(2) breakpoint =', alpha+1)


def check_oscillatory_array():
    for beta in (.1, 2-sqrt(2), .5, .9):
        eps = min(beta, 1-beta)/8
        c = 2**(beta-1)

        def kval(t):
            return 2+(1-(2/t)**beta)*(1+eps*sin(log(t)))

        def f(n):
            return 0.0 if n <= 1 else c*n*(n-1)*n**(-beta)

        def z(m, n):
            if not m or not n:
                return 0.0
            t = m+n
            return c*m*n*t**(-beta)*kval(t)

        for j in range(1001):
            t = 2*exp(j*log(1e6/2)/1000)
            s = (2/t)**beta
            k = kval(t)
            tkprime = beta*s + eps*(beta*s*sin(log(t))+(1-s)*cos(log(t)))
            assert k >= 2-1e-12
            assert k <= 4*(1-1/t)+1e-12
            assert tkprime-beta*k < 0
            assert tkprime+(1-beta)*k > 0
        for n in range(2, 101):
            assert f(n) <= n*(n-1)/2 + 1e-9
            for k in range(2, n+1):
                assert f(k)+1e-9 >= k*(k-1)/(n*(n-1))*f(n)
            for k in range(1, n):
                assert f(n)+1e-9 >= f(k)+f(n-k)
        for m in range(1, 16):
            for n in range(1, 16):
                assert z(m, n) <= min(m*n, f(m+n))+1e-9
                assert z(m+1, n)+1e-9 >= z(m, n)
                for mm in range(1, m+1):
                    assert z(mm, n)+1e-9 >= mm/m*z(m, n)
                for host in range(m+n, m+n+5):
                    assert z(m, n)+1e-9 >= 2*m*n/(host*(host-1))*f(host)
        for m1, n1, m2, n2 in product(range(5), repeat=4):
            assert z(m1+m2, n1+n2)+1e-9 >= z(m1, n1)+z(m2, n2)
            assert z(m1+m2, n1) <= z(m1, n1)+z(m2, n1)+1e-9
        phase_hi = round(exp(0.5*3.141592653589793 + 8*2*3.141592653589793))
        phase_lo = round(exp(1.5*3.141592653589793 + 8*2*3.141592653589793))
        assert sin(log(phase_hi)) > 0.999999
        assert sin(log(phase_lo)) < -0.999999
    print('sharp-f / oscillatory-z numerical array checks passed')


if __name__ == '__main__':
    check_cover()
    check_projective_graphs()
    check_isolates_and_stars()
    check_family_cut_characterization()
    check_optimizer()
    check_oscillatory_array()
    print('All finite checks passed. Asymptotic statements still require the proofs in the note.')
