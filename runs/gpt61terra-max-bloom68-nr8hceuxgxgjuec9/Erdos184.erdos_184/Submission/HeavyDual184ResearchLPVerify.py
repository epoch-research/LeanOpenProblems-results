#!/usr/bin/env python3
"""Independent *numerical* LP cross-check for HeavyDual184Research.md.

Optional dependencies: networkx, numpy, scipy.  Run from the project root:
    python3 -B Submission/HeavyDual184ResearchLPVerify.py

This does not import the standard-library exact verifier.  NetworkX generates
all undirected core cycles, and SciPy/HiGHS optimizes over the full set of
heavy-cycle inequalities.  Floating-point results are checks, not proofs.
"""
from fractions import Fraction
from time import monotonic

import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


def main():
    started = monotonic()
    N, h, d, c = 26, 2, 2, Fraction(6, 25)
    # The original graph is this core plus 11 private triangles at each
    # rim vertex.  All 28 core vertices have original degree 26; private
    # triangles are heavy and use no core edges.
    padding_triangles_per_rim = (N - h - d) // 2
    n = N + h + 2 * N * padding_triangles_per_rim
    assert padding_triangles_per_rim == 11 and n == 600
    G = nx.Graph()
    G.add_nodes_from(range(N + h))
    G.add_edges_from((i, (i + 1) % N) for i in range(N))
    G.add_edges_from((a, i) for a in range(N, N + h) for i in range(N))
    edges = list(G.edges())
    edge_index = {frozenset(e): i for i, e in enumerate(edges)}
    assert len(edges) == 78

    # Each row of A is the incidence vector of one heavy core cycle.  The
    # exact threshold is length >= ceil(c*N) = 7, with no floating comparison.
    r = (c.numerator * N + c.denominator - 1) // c.denominator
    assert r == 7
    row, col = [], []
    total = heavy = 0
    for cycle in nx.simple_cycles(G):
        total += 1
        if len(cycle) < r:
            continue
        for a, b in zip(cycle, cycle[1:] + cycle[:1]):
            row.append(heavy)
            col.append(edge_index[frozenset((a, b))])
        heavy += 1
    assert total == 136826 and heavy == 132653
    A = coo_matrix((np.ones(len(row), dtype=np.int8), (row, col)),
                   shape=(heavy, len(edges))).tocsr()
    zeros = np.zeros(heavy)
    bounds = [(None, 1)] * len(edges)
    expected = Fraction(52, 3)

    # This is the signed deficit dual: maximize sum y subject to y(C)<=0
    # for every heavy cycle and y_e<=1, with no lower bound on y_e.
    result = linprog(-np.ones(len(edges)), A_ub=A, b_ub=zeros,
                     bounds=bounds, method='highs')
    assert result.success, result.message
    assert abs(-result.fun - float(expected)) < 1e-7
    assert np.max(A @ result.x) < 1e-7

    # Independently optimize individual coordinates over the optimum face.
    # The dihedral symmetries of the rim and permutation of the two hubs
    # act transitively on each of the guard and spoke edge classes.
    checks = [('min spoke', (N, 0), 1, 1.0),
              ('min guard', (0, 1), 1, -4.0 / 3),
              ('max guard', (0, 1), -1, -4.0 / 3)]
    for label, e, sign, target in checks:
        objective = np.zeros(len(edges))
        coordinate = edge_index[frozenset(e)]
        objective[coordinate] = sign
        face = linprog(objective, A_ub=A, b_ub=zeros,
                       A_eq=np.ones((1, len(edges))),
                       b_eq=[float(expected)], bounds=bounds, method='highs')
        assert face.success, (label, face.message)
        assert abs(face.x[coordinate] - target) < 1e-7, (label, face.x[coordinate])
        print(f'{label}: {face.x[coordinate]:.12g}, expected {target:.12g}')
    print(f'NetworkX enumerated {total} core cycles, {heavy} heavy; '
          f'HiGHS deficit={-result.fun:.12g} (expected {expected}); '
          f'n={n}; {monotonic()-started:.2f}s')
    print('Independent numerical LP cross-check passed (not an exact proof).')


if __name__ == '__main__':
    main()
