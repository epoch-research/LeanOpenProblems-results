#!/usr/bin/env python3
"""Certify vertex-disjoint spliced odd cycles in actual Wilson-orbit graphs.

Example:
    OPENBLAS_NUM_THREADS=1 python3 Submission/check_wilson_spliced_pack_478.py \
        --low 5003 --high 100000 --workers 12 \
        --csv Submission/wilson_spliced_pack_range_478.csv

The symmetric grid and short-return deletion hit every single contiguous
closed factorial interval.  This program checks, for each prime separately,
that the remaining half-graph contains the displayed number of vertex-disjoint
simple odd cycles.  It explicitly checks the physical half-edge indices and
at least two long switches on every cycle.  All accepting arithmetic is exact.
It does not read or modify Spec.lean.
"""
import argparse
import csv
import hashlib
from collections import defaultdict, deque
from fractions import Fraction
from multiprocessing import Pool

from check_wilson_long_cycle_478 import half_word, integer_root, primes_upto


def cover_and_word(p):
    """Return the symmetric-grid, all-short-return cover and the half word."""
    half = half_word(p)
    full = half + half[-2::-1]
    H = integer_root(p, 6)
    cover = set(half[::H + 1])
    cover.add(half[-1])
    for d in range(1, H + 1):
        cover.update(full[i] for i in range(p - d) if full[i] == full[i + d])

    # Independently check that every surviving full-word run is short and has
    # distinct vertices. This proves that no contiguous closed walk survives.
    run = set()
    for v in full:
        if v in cover:
            run.clear()
        else:
            assert v not in run
            run.add(v)
            assert len(run) <= H
    assert len(cover) ** 6 <= 7 ** 6 * p ** 5
    # This tighter linear inequality is certified only on the scanned range.
    assert 1000 * len(cover) <= 87 * p, (p, len(cover))
    return cover, half, H


def find_odd_cycle(neighbors, ordered, alive):
    """Return a simple odd cycle by BFS parity conflict, or None."""
    depth = {}
    parent = {}
    for root in ordered:
        if root not in alive or root in depth:
            continue
        depth[root] = 0
        parent[root] = None
        queue = deque([root])
        while queue:
            a = queue.popleft()
            for b in neighbors[a]:
                if b not in alive:
                    continue
                if b not in depth:
                    depth[b] = depth[a] + 1
                    parent[b] = a
                    queue.append(b)
                elif (depth[a] - depth[b]) % 2 == 0:
                    # The BFS-tree path from a to b plus edge ab is odd.
                    u, v = a, b
                    left, right = [], []
                    while depth[u] > depth[v]:
                        left.append(u)
                        u = parent[u]
                    while depth[v] > depth[u]:
                        right.append(v)
                        v = parent[v]
                    while u != v:
                        left.append(u)
                        right.append(v)
                        u = parent[u]
                        v = parent[v]
                    return left + [u] + right[::-1]
    return None


def certify_prime(p):
    cover, half, H = cover_and_word(p)
    m = (p - 1) // 2

    # Label maximal surviving time segments.  Edges retain their physical
    # indices, even when several edges join the same pair of orbit vertices.
    segment = [None] * (m + 1)
    next_segment = 0
    for i, v in enumerate(half):
        if v not in cover:
            if i == 0 or half[i - 1] in cover:
                next_segment += 1
            segment[i] = next_segment
    neighbors = defaultdict(list)
    physical_edge = {}
    ecount = 0
    for i in range(1, m + 1):
        a, b = half[i - 1], half[i]
        if a in cover or b in cover:
            continue
        assert segment[i] == segment[i - 1] is not None
        neighbors[a].append(b)
        neighbors[b].append(a)
        physical_edge.setdefault((min(a, b), max(a, b)), i)
        ecount += 1

    def greedy_pack(ordered):
        alive = set(neighbors)
        result = []
        while True:
            cycle = find_odd_cycle(neighbors, ordered, alive)
            if cycle is None:
                return result
            result.append(cycle)
            alive.difference_update(cycle)

    ordered = sorted(neighbors)
    cycles = greedy_pack(ordered)
    root_order = 'ascending'
    # A deterministic alternate root order is a finite certificate fallback;
    # it makes no assumption about the performance of the greedy heuristic.
    if 800 * len(cycles) < p:
        alternate = greedy_pack(ordered[::-1])
        if len(alternate) > len(cycles):
            cycles = alternate
            root_order = 'descending'

    # Verify the cycles from scratch as a certificate, independently of the
    # BFS construction.  Each odd cycle forces every vertex transversal to
    # use a distinct vertex, and every cut to leave a distinct edge uncut.
    used_vertices = set()
    min_switches = None
    max_length = 0
    for cycle in cycles:
        n = len(cycle)
        assert 3 <= n <= 221 and n % 2 == 1
        assert len(set(cycle)) == n and not (set(cycle) & used_vertices)
        assert not (set(cycle) & cover)
        used_vertices.update(cycle)
        max_length = max(max_length, n)
        indices = []
        for a, b in zip(cycle, cycle[1:] + cycle[:1]):
            edge = physical_edge[(min(a, b), max(a, b))]
            assert {half[edge - 1], half[edge]} == {a, b}
            indices.append(edge)
        assert len(set(indices)) == n
        assert len({segment[edge] for edge in indices}) >= 2

        def endpoint(edge, vertex):
            a, b = half[edge - 1], half[edge]
            assert a != b and vertex in (a, b)
            return edge - 1 if a == vertex else edge

        switches = 0
        for j, vertex in enumerate(cycle):
            i1 = endpoint(indices[j - 1], vertex)
            i2 = endpoint(indices[j], vertex)
            if i1 != i2:
                assert abs(i1 - i2) > H
                switches += 1
        assert switches >= 2
        min_switches = switches if min_switches is None else min(min_switches, switches)

    # The stated finite theorem below uses this inequality on the whole range.
    assert 800 * len(cycles) >= p, (p, len(cycles), len(cover), ecount)
    return (p, H, len(cover), ecount, len(cycles), len(used_vertices),
            max_length, min_switches or 0, root_order)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--low', type=int, default=5003)
    parser.add_argument('--high', type=int, default=100000)
    parser.add_argument('--workers', type=int, default=12)
    parser.add_argument('--csv')
    args = parser.parse_args()
    primes = [p for p in primes_upto(args.high) if p >= args.low and p >= 67]
    assert primes
    with Pool(args.workers) as pool:
        rows = sorted(pool.imap_unordered(certify_prime, primes, chunksize=4))
    assert [row[0] for row in rows] == primes
    if args.csv:
        with open(args.csv, 'w', newline='') as out:
            writer = csv.writer(out)
            writer.writerow(['p', 'H', 'covered_orbits', 'surviving_half_edges',
                             'disjoint_odd_cycles', 'cycle_vertices',
                             'max_cycle_length', 'min_long_switches', 'root_order'])
            writer.writerows(rows)
        with open(args.csv, 'rb') as source:
            digest = hashlib.sha256(source.read()).hexdigest()
        print(f'wrote {args.csv}; SHA256={digest}')
    worst = min(rows, key=lambda r: Fraction(r[4], r[0]))
    largest_cover = max(rows, key=lambda r: Fraction(r[2], r[0]))
    print(f'certified {len(rows)} primes from {rows[0][0]} to {rows[-1][0]}')
    print(f'minimum cycles/p={worst[4]}/{worst[0]} at p={worst[0]}')
    print(f'maximum cover/p={largest_cover[2]}/{largest_cover[0]} at p={largest_cover[0]}')
    print(f'maximum cycle length={max(r[6] for r in rows)}; '
          f'minimum long switches per cycle={min(r[7] for r in rows)}')
    print(f'descending-root fallbacks={[(r[0], r[4]) for r in rows if r[8] == "descending"]}')
    print('All cycles are vertex-disjoint, odd, outside the cover, and use >=2 long switches.')
    print('Verified cycles >= p/800 for every prime; Spec.lean not accessed.')


if __name__ == '__main__':
    main()
