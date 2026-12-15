#!/usr/bin/env python3
"""Exact certificates for small fractional sharp-heavy cycle partitions.

This is finite evidence only, not a proof of Erdős 184 or of a universal
fractional theorem.  It needs NetworkX, python-igraph, SciPy and nauty geng.

For every unlabeled biconnected graph up to --max-n vertices, enumerate actual
simple cycles C satisfying
    sum_{f in C} 1/kappa(f) >= 1 + max_{f in C} 1/kappa(f).
Use a numerical LP only to suggest coefficients; every accepted solution is
reconstructed and checked with exact rational arithmetic.  Infeasible or
unreconstructable instances are reported, never treated as proofs.
"""
import os
os.environ['OPENBLAS_NUM_THREADS'] = '1'
os.environ['OMP_NUM_THREADS'] = '1'
os.environ['MKL_NUM_THREADS'] = '1'

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
from math import lcm
import subprocess
import time

import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix
from StrengthGlobal184Verify import strength_mincuts


def sharp_cycle_matrix(n, edges, strengths):
    """DFS enumerates each undirected simple cycle once; test mass exactly."""
    scale = lcm(*strengths)
    weights = [scale // k for k in strengths]
    adj = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        adj[u].append((v, i))
        adj[v].append((u, i))
    offsets = [0]
    indices = []

    def dfs(root, u, seen, first, mass, maximum, path):
        for v, i in adj[u]:
            if v == root:
                mx = max(maximum, weights[i])
                if len(path) >= 2 and first < u and mass + weights[i] >= scale + mx:
                    indices.extend(path)
                    indices.append(i)
                    offsets.append(len(indices))
            elif v > root and not ((seen >> v) & 1):
                path.append(i)
                dfs(root, v, seen | (1 << v), v if first < 0 else first,
                    mass + weights[i], max(maximum, weights[i]), path)
                path.pop()

    for root in range(n):
        dfs(root, root, 1 << root, -1, 0, 0, [])
    a = csc_matrix((np.ones(len(indices), dtype=float),
                    np.asarray(indices, dtype=np.int32),
                    np.asarray(offsets, dtype=np.int32)),
                   shape=(len(edges), len(offsets)-1))
    return a, offsets, indices, scale, weights


def exact_certificate(edges, offsets, indices, scale, weights, candidate):
    """Check nonnegative rational coefficients, simple cycles and all rows."""
    def check(coefficients):
        sums = [Fraction() for _ in edges]
        max_denominator = 1
        for j, x in coefficients:
            if x <= 0:
                return None
            max_denominator = max(max_denominator, x.denominator)
            col = indices[offsets[j]:offsets[j+1]]
            assert len(col) >= 3 and len(set(col)) == len(col)
            assert sum(weights[i] for i in col) >= scale + max(weights[i] for i in col)
            local = Counter(v for i in col for v in edges[i])
            assert len(local) == len(col) and all(d == 2 for d in local.values())
            # Independently verify the selected column is connected.
            e0 = edges[col[0]]
            visited, stack = {e0[0]}, [e0[0]]
            neighbors = {v: [] for v in local}
            for i in col:
                u, v = edges[i]
                neighbors[u].append(v)
                neighbors[v].append(u)
            while stack:
                for v in neighbors[stack.pop()]:
                    if v not in visited:
                        visited.add(v)
                        stack.append(v)
            assert len(visited) == len(local)
            for i in col:
                sums[i] += x
        if all(x == 1 for x in sums):
            return max_denominator, len(coefficients)
        return None

    for cap in (10**6, 10**9):
        coefficients = [(j, Fraction(float(x)).limit_denominator(cap))
                        for j, x in enumerate(candidate) if x > 1e-10]
        result = check(coefficients)
        if result:
            return result

    # Large determinants can defeat independent float reconstruction.  Solve
    # exactly on the LP's positive support, allowing for dependent columns.
    for cutoff in (1e-10, 1e-14):
        support = [j for j, x in enumerate(candidate) if x > cutoff]
        columns = [set(indices[offsets[j]:offsets[j+1]]) for j in support]
        rows = [[Fraction(int(i in col)) for col in columns] + [Fraction(1)]
                for i in range(len(edges))]
        pivots = []
        row = 0
        for col in range(len(support)):
            pivot = next((r for r in range(row, len(rows)) if rows[r][col]), None)
            if pivot is None:
                continue
            rows[row], rows[pivot] = rows[pivot], rows[row]
            z = rows[row][col]
            rows[row] = [a/z for a in rows[row]]
            for r in range(len(rows)):
                if r != row and rows[r][col]:
                    z = rows[r][col]
                    rows[r] = [a-z*b for a, b in zip(rows[r], rows[row])]
            pivots.append(col)
            row += 1
            if row == len(rows):
                break
        if any(not any(r[:-1]) and r[-1] for r in rows):
            continue
        free = [j for j in range(len(support)) if j not in pivots]
        for cap in (10**6, 10**9, 10**12):
            x = [Fraction() for _ in support]
            for j in free:
                x[j] = Fraction(float(candidate[support[j]])).limit_denominator(cap)
            for r, col in enumerate(pivots):
                x[col] = rows[r][-1] - sum((rows[r][j]*x[j] for j in free), Fraction())
            if any(a < 0 for a in x):
                continue
            result = check([(j, a) for j, a in zip(support, x) if a])
            if result:
                return result
    return None


def check_graph(g):
    n = g.number_of_nodes()
    edges = sorted((min(u, v), max(u, v)) for u, v in g.edges())
    strengths = strength_mincuts(n, edges)
    assert min(strengths) >= 2
    a, offsets, indices, scale, weights = sharp_cycle_matrix(n, edges, strengths)
    assert a.shape[1] > 0
    result = linprog(np.zeros(a.shape[1]), A_eq=a, b_eq=np.ones(len(edges)),
                     bounds=(0, None), method='highs')
    if not result.success:
        raise AssertionError(('LP failure', result.status, result.message,
                              nx.to_graph6_bytes(g, header=False).strip(),
                              edges, strengths))
    certificate = exact_certificate(edges, offsets, indices, scale, weights, result.x)
    if certificate is None:
        raise AssertionError(('rational reconstruction failed',
                              nx.to_graph6_bytes(g, header=False).strip(),
                              edges, strengths))
    return certificate


def run_count(n, m):
    command = ['geng', '-q', '-C', str(n), f'{m}:{m}']
    proc = subprocess.Popen(command, stdout=subprocess.PIPE)
    count = 0
    max_denominator = 0
    max_support = 0
    try:
        for line in proc.stdout:
            graph = nx.from_graph6_bytes(line.strip())
            den, support = check_graph(graph)
            count += 1
            max_denominator = max(max_denominator, den)
            max_support = max(max_support, support)
    finally:
        proc.stdout.close()
    code = proc.wait()
    assert code == 0, (command, code)
    return n, m, count, max_denominator, max_support


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-n', type=int, default=8, choices=range(3, 10))
    parser.add_argument('--workers', type=int, default=8)
    args = parser.parse_args()
    assert args.workers >= 1
    tasks = [(n, m) for n in range(3, args.max_n+1)
             for m in range(n, n*(n-1)//2+1)]
    count = Counter()
    max_denominator = 0
    max_support = 0
    start = time.monotonic()
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        futures = [pool.submit(run_count, n, m) for n, m in tasks]
        for future in as_completed(futures):
            n, m, found, den, support = future.result()
            count[n] += found
            max_denominator = max(max_denominator, den)
            max_support = max(max_support, support)
    for n in sorted(count):
        print(f'{n} vertices: {count[n]} biconnected unlabeled graphs, '
              'all exact rational certificates.')
    print(f'Maximum coefficient denominator {max_denominator}; maximum '
          f'support {max_support}. All {sum(count.values())} graphs passed '
          f'in {time.monotonic()-start:.1f}s.')


if __name__ == '__main__':
    main()
