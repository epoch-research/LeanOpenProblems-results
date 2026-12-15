#!/usr/bin/env python3
"""Finite sanity checks for CycleDecompositionPeelingResearch.md.

The arguments in the note are mathematical and do not depend on these tests.
The last exact-optimization check is optional and requires networkx and OR-Tools.
"""

from collections import Counter
from itertools import combinations, product
from math import log


def edge(u, v):
    return tuple(sorted((u, v)))


def is_hamilton_cycle(edges, vertices):
    adj = {v: [] for v in vertices}
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    if any(len(neighbors) != 2 for neighbors in adj.values()):
        return False
    seen, stack = set(), [next(iter(adj))]
    while stack:
        u = stack.pop()
        if u not in seen:
            seen.add(u)
            stack.extend(adj[u])
    return len(seen) == len(adj)


def torus(k, difference):
    # difference is coprime to k in every call below.
    def a(i, j):
        return ((i * difference) % k, (j * difference) % k)

    path = [a(i, i - h) for i in range(k) for h in range(k)]
    first = {edge(path[j], path[(j + 1) % len(path)]) for j in range(len(path))}
    all_edges = {
        edge(a(i, j), a(i + 1, j)) for i, j in product(range(k), repeat=2)
    } | {
        edge(a(i, j), a(i, j + 1)) for i, j in product(range(k), repeat=2)
    }
    second = all_edges - first
    vertices = set(product(range(k), repeat=2))
    assert len(all_edges) == 2 * k * k
    assert len(first) == len(second) == k * k
    assert is_hamilton_cycle(first, vertices)
    assert is_hamilton_cycle(second, vertices)
    return first, second


def hamming(k, r):
    assert r % 2 == 0
    n = k**r
    all_edges = set()
    for v in product(range(k), repeat=r):
        for i in range(r):
            for d in range(1, (k - 1) // 2 + 1):
                w = list(v)
                w[i] = (w[i] + d) % k
                all_edges.add(edge(v, tuple(w)))
    assert len(all_edges) == n * r * (k - 1) // 2

    covered = Counter()
    num_cycles = 0
    for i in range(0, r, 2):
        other = [j for j in range(r) if j not in (i, i + 1)]
        for assignment in product(range(k), repeat=r - 2):
            base = [0] * r
            for j, value in zip(other, assignment):
                base[j] = value
            for d in range(1, (k - 1) // 2 + 1):
                for cycle in torus(k, d):
                    num_cycles += 1
                    for u, v in cycle:
                        U, V = base.copy(), base.copy()
                        U[i], U[i + 1] = u
                        V[i], V[i + 1] = v
                        covered[edge(tuple(U), tuple(V))] += 1
    assert set(covered) == all_edges and max(covered.values()) == 1
    assert num_cycles == r * (k - 1) * k ** (r - 2) // 2
    print(f"Hamming k={k}, r={r}: {n} vertices, {len(all_edges)} edges, {num_cycles} cycles")
    return all_edges


def induced_bound_small(edges):
    vertices = list(product(range(3), repeat=2))
    for mask in range(1, 1 << len(vertices)):
        U = {vertices[i] for i in range(len(vertices)) if mask >> i & 1}
        count = sum(u in U and v in U for u, v in edges)
        bound = len(U) * log(len(U), 3)  # (k-1)|U| log_k |U| / 2
        assert count <= bound + 1e-9
    print("Hamming induced-edge inequality: all 511 nonempty subsets checked")


def circulant(d):
    n = 2**d
    covered = Counter()
    pieces = 0
    for j in range(d - 1):
        for residue in range(2**j):
            cycle = [(residue + 2**j * i) % n for i in range(n // 2**j)]
            assert len(set(cycle)) == len(cycle) >= 3
            for i in range(len(cycle)):
                covered[edge(cycle[i], cycle[(i + 1) % len(cycle)])] += 1
            pieces += 1
    for i in range(n // 2):
        covered[edge(i, i + n // 2)] += 1
        pieces += 1
    all_edges = {edge(i, (i + 2**j) % n) for i in range(n) for j in range(d)}
    assert set(covered) == all_edges and max(covered.values()) == 1
    assert pieces == n - 1
    by_level = Counter()
    for u, v in all_edges:
        first_difference = next(j for j in range(d) if (u >> j & 1) != (v >> j & 1))
        by_level[first_difference] += 1
    assert [by_level[j] for j in range(d)] == [n] * (d - 1) + [n // 2]
    print(f"circulant d={d}: {len(all_edges)} edges, {pieces} pieces")


def bipartite_parts(a, b):
    assert 1 <= a <= b
    aa, bb = a - a % 2, b - b % 2
    result = []
    if a % 2:
        result.extend([{edge(('a', a - 1), ('b', j))} for j in range(b)])
    if b % 2:
        result.extend([{edge(('a', i), ('b', b - 1))} for i in range(aa)])
    if aa and bb:
        for j in range(bb // 2):
            path = []
            for i in range(aa // 2):
                path.extend([
                    ('a', 2 * i), ('b', 2 * ((j + i) % (bb // 2))),
                    ('a', 2 * i + 1), ('b', 2 * ((j + i) % (bb // 2)) + 1),
                ])
            assert len(set(path)) == len(path) == 2 * aa
            result.append({edge(path[z], path[(z + 1) % len(path)]) for z in range(len(path))})
    return result


def verify_bipartite():
    for a in range(1, 9):
        for b in range(a, 11):
            parts = bipartite_parts(a, b)
            covered = Counter(e for part in parts for e in part)
            expected = {edge(('a', i), ('b', j)) for i in range(a) for j in range(b)}
            assert set(covered) == expected and max(covered.values()) == 1
            assert len(parts) <= 1.5 * (a + b)
    print("complete bipartite constructions: all 1 <= a <= 8, a <= b <= 10 checked")


def split_graph(k):
    ell = k * k
    S = [('s', i) for i in range(k)]
    I = [('i', i) for i in range(ell)]
    expected = {edge(u, v) for u, v in combinations(S, 2)} | {
        edge(u, v) for u in S for v in I
    }
    parts = [{edge(S[-1], v)} for v in I]
    parts.extend([{edge(u, I[-1])} for u in S[:-1]])
    for part in bipartite_parts(k - 1, ell - 1):
        parts.append({edge(S[u[1]] if u[0] == 'a' else I[u[1]],
                           S[v[1]] if v[0] == 'a' else I[v[1]]) for u, v in part})
    for d in range(1, (k - 1) // 2 + 1):
        cycle = [S[(j * d) % k] for j in range(k)]
        assert len(set(cycle)) == k
        parts.append({edge(cycle[j], cycle[(j + 1) % k]) for j in range(k)})
    covered = Counter(e for part in parts for e in part)
    assert set(covered) == expected and max(covered.values()) == 1
    n = k + ell
    lower, upper = (3 * ell - 1) // 2, (3 * n - 4) // 2
    assert len(parts) == upper
    print(f"split k={k}: {n} vertices, certified construction {upper}, lower bound {lower}")


def optional_exact_split_checks():
    try:
        import networkx as nx
        from ortools.sat.python import cp_model
    except ImportError:
        print("optional exact split-graph checks skipped: networkx/ortools unavailable")
        return
    for ell in range(2, 7):
        graph = nx.Graph()
        graph.add_nodes_from(range(3 + ell))
        graph.add_edges_from([(0, 1), (0, 2), (1, 2)])
        graph.add_edges_from((i, 3 + j) for i in range(3) for j in range(ell))
        edges = {edge(u, v) for u, v in graph.edges()}
        cycles = [
            {edge(c[i], c[(i + 1) % len(c)]) for i in range(len(c))}
            for c in nx.simple_cycles(graph)
        ]
        model = cp_model.CpModel()
        variables = [model.new_bool_var(f'x{i}') for i in range(len(cycles))]
        for e in edges:
            model.add(sum(variables[i] for i, C in enumerate(cycles) if e in C) <= 1)
        model.maximize(sum((len(C) - 1) * variables[i] for i, C in enumerate(cycles)))
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = 20
        solver.parameters.num_search_workers = 4
        assert solver.solve(model) == cp_model.OPTIMAL
        optimum = len(edges) - round(solver.objective_value)
        expected = (3 + 4 * ell + 2) // 3  # ceil(1 + 4 ell / 3)
        assert optimum == expected
        print(f"exact split k=3, ell={ell}: optimum {optimum}")


if __name__ == '__main__':
    for k in (3, 5, 7):
        for d in range(1, (k - 1) // 2 + 1):
            torus(k, d)
    small = hamming(3, 2)
    induced_bound_small(small)
    hamming(5, 4)
    for d in (3, 4, 5, 8):
        circulant(d)
    verify_bipartite()
    for k in (3, 5, 7, 11):
        split_graph(k)
    optional_exact_split_checks()
