#!/usr/bin/env python3
"""Exact finite checks for simultaneous hierarchy-forest charging.

This does not prove or disprove Erdős 184.  The paper proof uses Edmonds'
matroid-intersection polytope theorem.  Here numerical LPs only propose
coefficients; every accepted forest mixture is rechecked with Fraction.
Requires NetworkX, python-igraph, NumPy and SciPy.
"""
import os
os.environ['OPENBLAS_NUM_THREADS'] = '1'
os.environ['OMP_NUM_THREADS'] = '1'

from collections import Counter
from fractions import Fraction
from itertools import combinations
from random import Random
import time

import networkx as nx
import numpy as np
from scipy.optimize import linprog
from StrengthGlobal184Verify import (check_partition, components, cycle_edges,
                                    edge, hierarchy_tree_certificate,
                                    strength_mincuts)


def hierarchy_forests(n, edges, strengths, integer_levels):
    """Enumerate original forests that realize all hierarchy ranks exactly."""
    if integer_levels:
        thresholds = range(1, max(strengths, default=0)+2)
    else:
        thresholds = [1]
        while thresholds[-1] <= max(strengths, default=0):
            thresholds.append(2*thresholds[-1])
    target = [components(n, [e for e, s in zip(edges, strengths) if s >= k])[0]
              for k in thresholds]
    rank = n-target[0]
    out = []
    for comb in combinations(range(len(edges)), rank):
        if all(components(n, [edges[i] for i in comb if strengths[i] >= k])[0] == t
               for k, t in zip(thresholds, target)):
            out.append(frozenset(comb))
    assert out
    return out


def exact_mixture(m, forests, marginal):
    """Find a numerical mixture, then verify every rational equality exactly."""
    matrix = np.array([[int(i in f) for f in forests] for i in range(m)]+[[1]*len(forests)],
                      dtype=float)
    target = [marginal[i] for i in range(m)]+[Fraction(1)]
    res = linprog(np.zeros(len(forests)), A_eq=matrix,
                  b_eq=np.array([float(x) for x in target]), bounds=(0, None),
                  method='highs-ds')
    assert res.success, (res.status, res.message, m, len(forests))
    for cutoff in (1e-9, 1e-12):
        support = [j for j, x in enumerate(res.x) if x > cutoff]
        cols = [forests[j] for j in support]
        def verify(coeffs):
            return (all(x >= 0 for x in coeffs) and sum(coeffs, Fraction()) == 1 and
                    all(sum((x for x, f in zip(coeffs, cols) if i in f), Fraction())
                        == target[i] for i in range(m)))
        for cap in (10**6, 10**9):
            coeffs = [Fraction(float(res.x[j])).limit_denominator(cap) for j in support]
            if verify(coeffs):
                return len(support)
        # Exact row reduction if independent floating reconstruction is insufficient.
        rows = [[Fraction(int(i in f)) for f in cols]+[target[i]] for i in range(m)]
        rows.append([Fraction(1)]*len(cols)+[Fraction(1)])
        pivots = []
        row = 0
        for col in range(len(cols)):
            pivot = next((i for i in range(row, len(rows)) if rows[i][col]), None)
            if pivot is None:
                continue
            rows[row], rows[pivot] = rows[pivot], rows[row]
            q = rows[row][col]
            rows[row] = [v/q for v in rows[row]]
            for i in range(len(rows)):
                if i != row and rows[i][col]:
                    q = rows[i][col]
                    rows[i] = [a-q*b for a, b in zip(rows[i], rows[row])]
            pivots.append(col)
            row += 1
            if row == len(rows):
                break
        if any(not any(r[:-1]) and r[-1] for r in rows):
            continue
        free = [j for j in range(len(cols)) if j not in pivots]
        for cap in (10**6, 10**9, 10**12):
            coeffs = [Fraction() for _ in cols]
            for j in free:
                coeffs[j] = Fraction(float(res.x[support[j]])).limit_denominator(cap)
            for i, j in enumerate(pivots):
                coeffs[j] = rows[i][-1]-sum((rows[i][k]*coeffs[k] for k in free), Fraction())
            if verify(coeffs):
                return len(support)
    raise AssertionError(('no exact rational reconstruction', m, len(forests), res.x))


def group_families(n, edges, strengths, rng, use_cycles=True):
    """Disjoint groups, nested unions, and packed sharp-heavy cycles."""
    families = []
    m = len(edges)
    for _ in range(3):
        ids = list(range(m))
        rng.shuffle(ids)
        groups = []
        i = 0
        while i < m:
            width = rng.randrange(1, min(m-i, 6)+1)
            group = frozenset(ids[i:i+width])
            mass = sum((Fraction(1, strengths[j]) for j in group), Fraction())
            quota = mass.numerator//mass.denominator
            if quota:
                groups.append((group, quota))
            i += width
        families.append(groups)
    if use_cycles:
        g = nx.Graph()
        g.add_nodes_from(range(n))
        g.add_edges_from(edges)
        index = {e: i for i, e in enumerate(edges)}
        assert len(index) == m
        cycles = []
        for c in nx.simple_cycles(g):
            ids = frozenset(index[e] for e in cycle_edges(c))
            mass = sum((Fraction(1, strengths[j]) for j in ids), Fraction())
            if mass >= 1+max(Fraction(1, strengths[j]) for j in ids):
                cycles.append((ids, mass))
        for _ in range(3):
            rng.shuffle(cycles)
            chosen, used = [], set()
            for ids, mass in cycles:
                if not ids & used:
                    quota = mass.numerator//mass.denominator
                    chosen.append((ids, quota))
                    used.update(ids)
            families.append(chosen)
    # Add nested unions, allowing the parent's floor-mass quota to exceed
    # the sum of its children's floor-mass quotas. Equal sets are merged.
    nested = []
    for groups in families:
        merged = {group: quota for group, quota in groups}
        additions = []
        if len(groups) >= 2:
            additions.append(groups[0][0] | groups[1][0])
        if groups:
            additions.append(frozenset(range(m)))
        for group in additions:
            mass = sum((Fraction(1, strengths[j]) for j in group), Fraction())
            quota = mass.numerator//mass.denominator
            if quota:
                merged[group] = max(merged.get(group, 0), quota)
        nested.append(list(merged.items()))
    # Empty families still check the original fixed marginals.
    return families+nested


def test_instance(n, edges, strengths, rng, counts, use_cycles=True):
    families = group_families(n, edges, strengths, rng, use_cycles=use_cycles)
    for integer_levels in (False, True):
        _, marginal = hierarchy_tree_certificate(n, edges, strengths,
                                                  integer_levels, return_marginal=True)
        forests = hierarchy_forests(n, edges, strengths, integer_levels)
        for groups in families:
            for (group, _), (other, _) in combinations(groups, 2):
                assert not group & other or group <= other or other <= group
                counts['nested_pairs'] += bool(group & other)
            for group, quota in groups:
                assert sum((Fraction(1, strengths[i]) for i in group), Fraction()) >= quota
                assert sum((marginal[i] for i in group), Fraction()) >= quota
                counts['groups'] += 1
                counts['multiunit'] += (quota >= 2)
            counts['families_with_multiple_groups'] += len(groups) >= 2
            good = [f for f in forests if all(len(f & group) >= quota
                                              for group, quota in groups)]
            assert good
            support = exact_mixture(len(edges), good, marginal)
            counts['certificates'] += 1
            counts['largest_support'] = max(counts['largest_support'], support)


def coupling_checks():
    rng = Random(1842026)
    counts = Counter()
    graph_count = 0
    for g in nx.graph_atlas_g():
        if g.number_of_nodes() > 6 or not g.number_of_edges():
            continue
        n = g.number_of_nodes()
        edges = sorted(edge(*e) for e in g.edges())
        strengths = strength_mincuts(n, edges)
        test_instance(n, edges, strengths, rng, counts)
        graph_count += 1
    # Labelled multigraph edges mimic parallel quotient edges.
    for a, b, c in ((1, 1, 1), (2, 1, 1), (2, 2, 3), (4, 2, 1)):
        edges = [(0, 1)]*a+[(0, 2)]*b+[(1, 2)]*c
        strengths = strength_mincuts(3, edges)
        test_instance(3, edges, strengths, rng, counts, use_cycles=False)
    assert graph_count == 202 and counts['multiunit'] > 0
    assert counts['families_with_multiple_groups'] > 0 and counts['nested_pairs'] > 0
    print('Hierarchy-forest group coupling: exact mixtures for', graph_count,
          'atlas graphs on <=6 vertices plus four labelled multigraphs;', dict(counts))


def dense_level_cells(n, edges, strengths, verify_partition):
    """Select actual level components satisfying alpha=1/2, beta=4."""
    alpha, beta = Fraction(1, 2), 4
    weights = dict(zip(edges, strengths))
    assert len(weights) == len(edges)
    selected, rejected, total_support = set(), set(), 0
    out_cycles, out_singles = [], []
    for j in range(max(strengths, default=0).bit_length()):
        k = 1 << j
        g = nx.Graph()
        g.add_edges_from(e for e, s in zip(edges, strengths) if k <= s < 2*k)
        for vertices in nx.connected_components(g):
            h = g.subgraph(vertices).copy()
            local = {edge(*e) for e in h.edges()}
            assert local
            if min(dict(h.degree()).values()) >= alpha*k and len(vertices) <= beta*k:
                total_support += len(vertices)
                assert not selected & local
                selected.update(local)
                mass = sum((Fraction(1, weights[e]) for e in local), Fraction())
                assert mass >= alpha*len(vertices)/4
                if verify_partition:
                    while True:
                        basis = nx.cycle_basis(h)
                        if not basis:
                            break
                        c = basis[0]
                        out_cycles.append(c)
                        h.remove_edges_from(cycle_edges(c))
                    out_singles.extend(edge(*e) for e in h.edges())
            else:
                rejected.update(local)
    assert not selected & rejected and selected | rejected == set(edges)
    phi = sum((Fraction(1, s) for s in strengths), Fraction())
    assert total_support <= 4*phi/alpha
    if verify_partition:
        check_partition(selected, out_cycles, out_singles)
        # The atlas order <=7 gives this explicit numerical bound, independent
        # of the asymptotic CFS theorem used for arbitrary dense cells.
        assert len(out_cycles)+len(out_singles) <= 3*total_support
    return len(selected), len(rejected), total_support


def dense_cell_checks():
    counts = Counter()
    for g in nx.graph_atlas_g():
        n = g.number_of_nodes()
        edges = sorted(edge(*e) for e in g.edges())
        strengths = strength_mincuts(n, edges)
        selected, rejected, support = dense_level_cells(n, edges, strengths, True)
        counts['graphs'] += 1
        counts['selected_edges'] += selected
        counts['rejected_edges'] += rejected
        counts['counted_support'] += support
    assert counts['graphs'] == 1253
    for h in (4, 5, 6, 7, 8):
        N = 1 << h
        edges = list(combinations(range(N), 2))
        strengths = [N-1]*len(edges)
        n = N
        for j in range(1, h-1):
            k = 1 << j
            for start in range(0, N, k):
                edges.extend((v, n) for v in range(start, start+k))
                strengths.extend([k]*k)
                n += 1
        assert n == 2*N-4
        selected, rejected, support = dense_level_cells(n, edges, strengths, False)
        assert rejected == N*(h-3)
        assert selected == N*(N-1)//2+N
        counts['dyadic_rejected'] += rejected
        # Choosing even the q highest-degree vertices in each original low
        # parent still leaves many edges in star forests with min degree one.
        for q in (1, 2):
            remaining = 0
            for j in range(2, h-1):
                k = 1 << j
                low = [e for e, s in zip(edges, strengths) if s == k]
                degrees = Counter(v for e in low for v in e)
                hubs = {v for v, _ in degrees.most_common(q)}
                rest = [e for e in low if not set(e) & hubs]
                assert len(rest) == N-q*k  # at least four stars at every level
                forest = nx.Graph(rest)
                assert nx.is_forest(forest) and min(dict(forest.degree()).values()) == 1
                remaining += len(rest)
            assert remaining == N*(h-3)-q*(N//2-4)
            counts[f'dyadic_after_{q}_hubs'] += remaining
    print('Dense-cell clearing: exact support charge and explicit finite '
          'partitions on atlas; dyadic low-degree residue checked;', dict(counts))


def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, int(p**0.5)+1))


def long_cycle_in_residue(n, edges, threshold):
    """Find an actual simple cycle of at least threshold edges by DFS."""
    adjacency = [set() for _ in range(n)]
    for u, v in edges:
        adjacency[u].add(v)
        adjacency[v].add(u)
    for root in range(n):
        path, seen = [root], {root}
        def visit(u):
            if len(path) >= threshold and root in adjacency[u]:
                return path.copy()
            for v in sorted(adjacency[u]):
                if v > root and v not in seen:
                    seen.add(v)
                    path.append(v)
                    ans = visit(v)
                    if ans is not None:
                        return ans
                    path.pop()
                    seen.remove(v)
            return None
        ans = visit(root)
        if ans is not None:
            return ans
    return None


def prime_heavy_packing(p):
    """One-level graph and edge-partition into p-edge sharp-heavy cycles."""
    assert p >= 3 and p % 2 and is_prime(p)
    h = (p-1)//2
    core = list(range(p))
    def leaf(scale, missing):
        return p+(scale-1)*p+missing
    n = p*(h+1)
    edges = {edge(u, v) for u, v in combinations(core, 2)}
    for scale in range(1, h+1):
        for missing in core:
            edges.update(edge(leaf(scale, missing), v) for v in core if v != missing)
    cycles = []
    first_edges = []
    inv2 = pow(2, -1, p)
    for scale in range(1, h+1):
        for x in core:
            c = [x]
            for j in range(1, h+1):
                missing = (x+scale*((j-1)**2+j*j)*inv2) % p
                c.extend([leaf(scale, missing), (x+scale*j*j) % p])
            assert len(c) == p and len(set(c)) == p
            first_edges.append(edge(c[0], c[1]))
            cycles.append(c)
    check_partition(edges, cycles)
    assert n == p*(p+1)//2
    assert len(cycles) == p*(p-1)//2
    assert len(edges) == p*p*(p-1)//2
    assert all(Fraction(len(c), p-1) == 1+Fraction(1, p-1) for c in cycles)
    # A global refactorization is optimal: pair the nonzero bipartite
    # difference matchings within each scale, then use core difference cycles.
    optimal = []
    for scale in range(1, h+1):
        for a in range(1, h+1):
            c = []
            for j in range(p):
                x = 2*a*j % p
                c.extend([x, leaf(scale, (x+a) % p)])
            optimal.append(c)
    for a in range(1, h+1):
        optimal.append([a*j % p for j in range(p)])
    check_partition(edges, optimal)
    assert len(optimal) == h*(h+1)
    core_degree = sum(0 in e for e in edges)
    assert core_degree == 2*len(optimal)  # universal degree lower bound
    assert all(len(c) >= p for c in optimal)
    # Explicit tree: one edge of each cycle, then a core star.
    tree = set(first_edges) | {edge(0, v) for v in range(1, p)}
    assert len(tree) == n-1 and components(n, tree)[0] == 1
    intersections = [len(cycle_edges(c) & tree) for c in cycles]
    assert Counter(intersections) == {1: len(cycles)-(p-1), 2: p-1}
    assert all(sum(v in e for e in edges) % 2 == 0 for v in range(n))
    hitting_lower = Fraction(len(edges))-Fraction(p*(n-1), 2)
    assert hitting_lower == Fraction(p*(p-1)*(p-2), 4)
    if p >= 5:
        assert hitting_lower > n-1
    if p <= 17:
        es = sorted(edges)
        assert strength_mincuts(n, es) == [p-1]*len(es)
        if p >= 5:
            # Check explicit long-cycle witnesses in the complement of the
            # constructed tree and three independently randomized trees.
            rng = Random(184+p)
            trees = [tree]
            for _ in range(3):
                shuffled = es.copy()
                rng.shuffle(shuffled)
                uf = nx.utils.UnionFind(range(n))
                trial = set()
                for u, v in shuffled:
                    if uf[u] != uf[v]:
                        uf.union(u, v)
                        trial.add((u, v))
                assert len(trial) == n-1
                trees.append(trial)
            for trial in trees:
                assert Fraction(len(edges-trial)) > Fraction(p*(n-1), 2)
                witness = long_cycle_in_residue(n, edges-trial, p)
                assert witness is not None and len(witness) >= p
                assert cycle_edges(witness) <= edges-trial
                assert Fraction(len(witness)-1, p-1) >= 1
    print(f'Sharp one-edge charge p={p}: n={n}, charged cycles={len(cycles)}, '
          f'only {p-1} can receive a second tree edge; optimum={len(optimal)}; '
          f'universal hitting lower bound={hitting_lower}.')


def dense_heavy_hitting(p):
    """One-scale subfamily: quadratic all-heavy-cycle hitting obstruction."""
    assert p >= 3 and p % 2 and is_prime(p)
    h, n = (p-1)//2, 2*p
    core = range(p)
    edges = {edge(u, v) for u, v in combinations(core, 2)}
    edges.update(edge(x, p+t) for x in core for t in core if x != t)
    cycles = []
    for a in range(1, h+1):
        c = []
        for j in range(p):
            x = 2*a*j % p
            c.extend([x, p+(x+a) % p])
        cycles.append(c)
    for a in range(1, h+1):
        cycles.append([a*j % p for j in range(p)])
    check_partition(edges, cycles)
    assert len(edges) == 3*p*(p-1)//2
    assert len(cycles) == p-1
    assert sum(0 in e for e in edges) == 2*(p-1)  # exact optimum
    assert all(len(c) >= p for c in cycles)
    es = sorted(edges)
    assert strength_mincuts(n, es) == [p-1]*len(es)
    assert all(sum(v in e for e in edges) % 2 == 0 for v in range(n))
    if p <= 13:
        g = nx.Graph()
        g.add_nodes_from(range(n))
        g.add_edges_from(edges)
        assert nx.node_connectivity(g) == p-1
    hitting_lower = Fraction(len(edges))-Fraction(p*(n-1), 2)
    assert hitting_lower == Fraction(p*(p-2), 2) == Fraction(n*(n-4), 8)
    if p >= 7:
        assert hitting_lower > n-1
        rng = Random(18431+p)
        for _ in range(3):
            shuffled = es.copy()
            rng.shuffle(shuffled)
            uf, tree = nx.utils.UnionFind(range(n)), set()
            for u, v in shuffled:
                if uf[u] != uf[v]:
                    uf.union(u, v)
                    tree.add((u, v))
            assert len(tree) == n-1
            witness = long_cycle_in_residue(n, edges-tree, p)
            assert witness is not None and len(witness) >= p
            assert cycle_edges(witness) <= edges-tree
    print(f'Dense all-heavy hitting obstruction p={p}: n={n}, strength={p-1}, '
          f'optimal cycles={p-1}, hitting lower bound={hitting_lower}.')


def main():
    start = time.monotonic()
    coupling_checks()
    dense_cell_checks()
    for p in (3, 5, 7, 11, 13, 17, 23, 31):
        prime_heavy_packing(p)
        dense_heavy_hitting(p)
    print(f'All forest-charge checks passed in {time.monotonic()-start:.1f}s.')


if __name__ == '__main__':
    main()
