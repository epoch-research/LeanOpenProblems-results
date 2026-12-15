#!/usr/bin/env python3
"""Finite checks for Original184Research.md; uses only the Python standard library.

Run: python3 Submission/Original184Verify.py
Run with --slow to also exhaustively optimize the 16-vertex switching example.
The mathematical proofs, rather than these finite tests, establish the families.
"""

from functools import lru_cache
from itertools import combinations, product
from math import gcd
import sys


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def complete_edges(n):
    return set(combinations(range(n), 2))


def cycle_edges(path):
    assert len(path) >= 3 and len(set(path)) == len(path), path
    result = {edge(path[i], path[(i + 1) % len(path)]) for i in range(len(path))}
    assert len(result) == len(path)
    return result


def check_partition(expected, cycles, singles):
    seen = set()
    for path in cycles:
        es = cycle_edges(path)
        assert not (seen & es), (path, seen & es)
        seen.update(es)
    for e in singles:
        assert e not in seen, e
        seen.add(e)
    assert seen == expected, (len(seen), len(expected), seen ^ expected)


def balanced_bipartite(left, right):
    """Cycles and (if necessary) singleton edges of a balanced K_{s,s}."""
    s = len(left)
    assert s == len(right) and s > 0
    cycles = []
    for r in range(0, s - 1, 2):
        cycle = []
        for i in range(s):
            cycle.extend((left[i], right[(i + r + 1) % s]))
        cycles.append(cycle)
    singles = []
    if s % 2:
        singles = [edge(left[i], right[(i + s - 1) % s]) for i in range(s)]
    return cycles, singles


def euclid_bipartite(left, right):
    """Recursively tile a complete bipartite graph by balanced ones."""
    left, right = list(left), list(right)
    cycles, singles, square_mass = [], [], 0
    while left and right:
        if len(left) > len(right):
            left, right = right, left
        s = len(left)
        q, rem = divmod(len(right), s)
        for j in range(q):
            c, e = balanced_bipartite(left, right[j * s:(j + 1) * s])
            cycles.extend(c)
            singles.extend(e)
        square_mass += q * s
        new_left = right[q * s:]
        assert len(new_left) == rem
        left, right = new_left, left
    return cycles, singles, square_mass


def verify_bipartite():
    for a in range(1, 36):
        for b in range(1, 36):
            left, right = list(range(a)), list(range(a, a + b))
            expected = {edge(x, y) for x in left for y in right}
            cycles, singles, mass = euclid_bipartite(left, right)
            check_partition(expected, cycles, singles)
            assert mass == a + b - gcd(a, b)
            assert 2 * (len(cycles) + len(singles)) <= 3 * mass
    for a in range(1, 16):
        for q in range(1, 9):
            b = q * a
            left, right = list(range(a)), list(range(a, a + b))
            cycles, singles, _ = euclid_bipartite(left, right)
            check_partition({edge(x, y) for x in left for y in right}, cycles, singles)
            expected = q * (a // 2 if a % 2 == 0 else (3 * a - 1) // 2)
            assert len(cycles) + len(singles) == expected
    # Euclid's decomposition is not necessarily the optimum: K_{3,4}.
    cycles = [[0, 3, 1, 4], [1, 5, 2, 6]]
    singles = [edge(2, 3), edge(2, 4), edge(0, 5), edge(0, 6)]
    expected = {edge(x, y) for x in range(3) for y in range(3, 7)}
    check_partition(expected, cycles, singles)
    eu_c, eu_s, _ = euclid_bipartite(range(3), range(3, 7))
    assert len(cycles) + len(singles) == 6 and len(eu_c) + len(eu_s) == 7
    assert exact_tau(7, expected)[0] == 6
    print('bipartite: checked all 1 <= a,b <= 35 and the exact divisible families')
    print('  K_{3,4}: explicit optimum 6 pieces; the Euclidean construction uses 7')


def walecki(n):
    """The standard Hamilton-cycle partition of odd-order K_n."""
    assert n >= 3 and n % 2 == 1
    modulus, m, infinity = n - 1, (n - 1) // 2, n - 1
    cycles = []
    for i in range(m):
        path = [infinity, i]
        for j in range(1, m):
            path.extend(((i - j) % modulus, (i + j) % modulus))
        path.append((i - m) % modulus)
        cycles.append(path)
    return cycles


def even_complete_decomposition(k):
    """Partition K_k (even k) into Hamilton cycles and a perfect matching."""
    assert k >= 2 and k % 2 == 0
    if k == 2:
        return [], [(0, 1)]
    m = (k - 2) // 2
    base = walecki(k - 1)
    matching = [edge(i, i + m) for i in range(m)] + [edge(k - 2, k - 1)]
    finite_matching = set(matching[:-1])
    cycles = []
    for path in base:
        cut = cycle_edges(path) & finite_matching
        assert len(cut) == 1
        e = next(iter(cut))
        i = next(i for i in range(len(path))
                 if edge(path[i], path[(i + 1) % len(path)]) == e)
        cycles.append(path[:i + 1] + [k - 1] + path[i + 1:])
    check_partition(complete_edges(k), cycles, matching)
    assert len(cycles) == (k - 2) // 2
    return cycles, matching


def blowup_cycle(base, s):
    """Decompose a uniform s-fold blowup of the base simple cycle."""
    k = len(base)
    assert k >= 3 and len(set(base)) == k and s >= 1
    cycles = []
    for r in range(s):
        if k % 2 == 0:
            offsets = [r + 1, -r] + [x for _ in range((k - 2) // 2) for x in (r, -r)]
        else:
            if s % 2:
                gamma = 1 - 2 * r
            elif r < s // 2:
                gamma = 1 - 2 * r
            else:
                gamma = 2 - 2 * r
            offsets = [r, r, gamma] + [x for _ in range((k - 3) // 2) for x in (r, -r)]
        assert len(offsets) == k
        visited = set()
        for start in range(s):
            if start in visited:
                continue
            path, x = [], start
            while x not in visited:
                visited.add(x)
                for i, part in enumerate(base):
                    path.append(part * s + x)
                    x = (x + offsets[i]) % s
            assert x == start
            cycles.append(path)
        assert len(visited) == s
    return cycles


def verify_balanced_multipartite():
    for k in range(1, 11):
        for s in range(1, 10):
            n = k * s
            if k == 1:
                base_cycles, matching = [], []
            elif k % 2:
                base_cycles, matching = walecki(k), []
            else:
                base_cycles, matching = even_complete_decomposition(k)
            cycles, singles = [], []
            for base in base_cycles:
                cycles.extend(blowup_cycle(base, s))
            for a, b in matching:
                c, e = balanced_bipartite(range(a * s, (a + 1) * s),
                                          range(b * s, (b + 1) * s))
                cycles.extend(c)
                singles.extend(e)
            expected = {edge(x, y) for x, y in combinations(range(n), 2) if x // s != y // s}
            check_partition(expected, cycles, singles)
            assert 4 * (len(cycles) + len(singles)) <= 5 * n
            if k % 2 and s % 2:
                assert not singles and len(cycles) == s * (k - 1) // 2
                assert all(len(path) == n for path in cycles)
    print('balanced multipartite: checked 1 <= k <= 10, 1 <= s <= 9; bound 5n/4')


def tripartite_hamiltons(A, B, C):
    """Hamilton partition of K_{a,a,a} for a a power of 3."""
    a = len(A)
    assert a == len(B) == len(C) and a > 0
    cycles = []
    for r in range(a):
        assert gcd(3 * r + 1, a) == 1
        i, path = 0, []
        for _ in range(a):
            path.extend((A[i], B[(i + r) % a], C[(i + 2 * r) % a]))
            i = (i + 3 * r + 1) % a
        assert i == 0
        cycles.append(path)
    return cycles


def bad_longest(h):
    """Remove a globally longest cycle at every step, yet use n*h/3 cycles."""
    n = 3 ** h
    original = complete_edges(n)
    remaining = set(original)
    chosen = []
    for j in range(h, 0, -1):
        L, a = 3 ** j, 3 ** (j - 1)
        # Every remaining edge lies within one L-vertex block. Thus no cycle
        # is longer than L at this stage, even after some edges are removed.
        assert all(u // L == v // L for u, v in remaining)
        for start in range(0, n, L):
            A = list(range(start, start + a))
            B = list(range(start + a, start + 2 * a))
            C = list(range(start + 2 * a, start + 3 * a))
            for path in tripartite_hamiltons(A, B, C):
                es = cycle_edges(path)
                assert len(path) == L and es <= remaining
                remaining.difference_update(es)
                chosen.append(path)
        assert remaining == {e for e in original if e[0] // a == e[1] // a}
    assert not remaining
    assert len(chosen) == n * h // 3
    check_partition(original, chosen, [])
    return chosen


def verify_greedy():
    for h in range(1, 5):
        n = 3 ** h
        cycles = bad_longest(h)
        optimum = walecki(n)
        check_partition(complete_edges(n), optimum, [])
        assert len(optimum) == (n - 1) // 2
        print(f'longest greedy K_{n}: {len(cycles)} cycles; Hamilton optimum {len(optimum)}')
    paths = bad_longest(2)
    assert len(paths) == 6 and [len(x) for x in paths] == [9, 9, 9, 3, 3, 3]
    print('  K_9 greedy sequence:', paths)


def enumerate_cycle_masks(n, edges):
    """Every simple cycle once; bit positions refer to sorted edges."""
    edges = sorted(edges)
    index = {e: i for i, e in enumerate(edges)}
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    result = []

    def visit(start, v, path, visited):
        for w in adj[v]:
            if w == start and len(path) >= 3:
                if path[1] > path[-1]:
                    continue
                mask = 0
                for i in range(len(path)):
                    e = edge(path[i], path[(i + 1) % len(path)])
                    mask |= 1 << index[e]
                result.append(mask)
            elif w > start and not ((visited >> w) & 1):
                visit(start, w, path + [w], visited | (1 << w))

    for start in range(n):
        visit(start, start, [start], 1 << start)
    assert len(result) == len(set(result))
    return result


def exact_tau(n, edges):
    """Exact exponential DP: first uncovered edge is in a cycle or is single."""
    edges = sorted(edges)
    cycles = enumerate_cycle_masks(n, edges)
    containing = [[] for _ in edges]
    for c in cycles:
        bits = c
        while bits:
            bit = bits & -bits
            containing[bit.bit_length() - 1].append(c)
            bits -= bit
    for options in containing:
        options.sort(key=int.bit_count, reverse=True)

    @lru_cache(None)
    def dp(mask):
        if not mask:
            return 0
        bits, best_options, chosen_bit = mask, None, None
        while bits:
            bit = bits & -bits
            options = [c for c in containing[bit.bit_length() - 1] if c & mask == c]
            if not options:
                return 1 + dp(mask ^ bit)
            if best_options is None or len(options) < len(best_options):
                best_options, chosen_bit = options, bit
            bits -= bit
        best = 1 + dp(mask ^ chosen_bit)
        for c in best_options:
            best = min(best, 1 + dp(mask ^ c))
        return best

    value = dp((1 << len(edges)) - 1)
    return value, len(cycles), dp.cache_info().currsize


def affine_triangles(h):
    points = list(product(range(3), repeat=h))
    number = {v: i for i, v in enumerate(points)}
    lines = set()
    for i, j in combinations(range(len(points)), 2):
        x, y = points[i], points[j]
        z = tuple((-a - b) % 3 for a, b in zip(x, y))
        lines.add(tuple(sorted((i, j, number[z]))))
    return sorted(lines)


def verify_frozen():
    for h in (2, 3):
        n = 3 ** h
        triangles = affine_triangles(h)
        assert len(triangles) == n * (n - 1) // 6
        check_partition(complete_edges(n), triangles, [])
        assert all(len(set(x) & set(y)) <= 1 for x, y in combinations(triangles, 2))
        if h == 2:
            for x, y in combinations(triangles, 2):
                e = cycle_edges(x) | cycle_edges(y)
                assert len(enumerate_cycle_masks(n, e)) == 2
        print(f'affine K_{n}: {len(triangles)} triangles; every pair of cycles is frozen')


def diamond_chain(k):
    # junctions 0,...,k; the two internal vertices of block i are new.
    junctions = list(range(k + 1))
    P, Q = [junctions[0]], [junctions[0]]
    block_cycles = []
    for i in range(1, k + 1):
        x, y = k + 2 * i - 1, k + 2 * i
        P.extend((x, junctions[i]))
        Q.extend((y, junctions[i]))
        block_cycles.append([junctions[i - 1], x, junctions[i], y])
    return 3 * k + 1, P, Q, block_cycles


def path_edges(p):
    assert len(p) == len(set(p))
    return {edge(x, y) for x, y in zip(p, p[1:])}


def verify_path_switching():
    for k in range(1, 8):
        n, P, Q, blocks = diamond_chain(k)
        ep, eq = path_edges(P), path_edges(Q)
        assert not (ep & eq)
        assert len(set(P) & set(Q)) == k + 1
        check_partition(ep | eq, blocks, [])
        assert len(enumerate_cycle_masks(n, ep | eq)) == k
        if k <= 3:
            assert exact_tau(n, ep | eq)[0] == k
    print('two paths: k diamond blocks give exactly k cycles, with k+1 common vertices')


def verify_many_hamilton_paths():
    for p in (2, 4, 6, 8, 10):
        n, u, v = 2 * p + 2, 2 * p, 2 * p + 1
        used, endpoints = set(), set()
        for cycle in walecki(2 * p + 1):
            assert cycle[0] == u
            internal = cycle[1:]
            endpoints.update((internal[0], internal[-1]))
            path = [u] + internal + [v]
            assert len(path) == n and set(path) == set(range(n))
            edges = path_edges(path)
            assert not (edges & used)
            used.update(edges)
        assert len(endpoints) == 2 * p and complete_edges(2 * p) <= used
        degrees = [0] * n
        for x, y in used:
            degrees[x] += 1
            degrees[y] += 1
        assert degrees == [2 * p] * (2 * p) + [p, p]
        assert all(d % 2 == 0 for d in degrees) and p <= n // 2
        overlap = n * p * (p - 1) // 2
        print(f'even graph n={n}: {p} Hamilton paths, overlap parameter Q={overlap}')


def switching_block(k):
    n = 5 * k + 1
    expected, small_cycles = set(), []
    P, Q = [0], [0]
    for i in range(k):
        u, a, b, c, d, v = (5 * i + j for j in range(6))
        expected.update(edge(x, y) for x, y in combinations((a, b, c, d), 2))
        expected.update(edge(x, y) for x, y in ((u, a), (u, b), (v, c), (v, d)))
        P.extend((a, b, c, d, v))
        Q.extend((b, d, a, c, v))
        small_cycles.extend(([u, a, c, v, d, b], [a, b, c, d]))
    e0 = edge(0, n - 1)
    expected.add(e0)
    return n, expected, P, Q, small_cycles, e0


def verify_hamilton_switching(slow):
    for k in range(1, 9):
        n, graph, P, Q, small_cycles, e0 = switching_block(k)
        ep, eq = cycle_edges(P), cycle_edges(Q)
        assert len(P) == len(Q) == n and ep & eq == {e0} and ep | eq == graph
        assert len(graph) == 10 * k + 1
        check_partition(graph, small_cycles, [e0])
        assert len(small_cycles) + 1 == 2 * k + 1
        if k <= 2 or (slow and k == 3):
            value, number_cycles, states = exact_tau(n, graph)
            assert value == 2 * k + 1
            print(f'two Hamilton cycles, k={k}: exact tau={value}; '
                  f'{number_cycles} simple cycles, {states} DP states')
    print('  all tested block constructions have two Hamilton cycles with one common edge')


def verify_representatives():
    for n, t in ((9, 1), (31, 2), (50, 3), (101, 4)):
        assert n > 12 * t - 6
        all_edges = complete_edges(n)
        used, rep_count = set(), [0] * n
        for j in range(t):
            a, b = 3 * j + 1, 3 * j + 2
            for i in range(n):
                triangle = [i, (i + a) % n, (i + a + b) % n]
                es = cycle_edges(triangle)
                assert not (used & es)
                used.update(es)
                rep_count[i] += 1
        assert rep_count == [t] * n
        remaining = all_edges - used
        assert len(remaining) == n * (n - 6 * t - 1) // 2
        degree = [0] * n
        for u, v in remaining:
            degree[u] += 1
            degree[v] += 1
        assert degree == [n - 6 * t - 1] * n
        if (n, t) == (9, 1):
            assert remaining == cycle_edges([0, 4, 8, 3, 7, 2, 6, 1, 5])
        print(f'representatives n={n}, cap={t}: {n*t} triangles; '
              f'{len(remaining)} residual edges, degree {degree[0]}')


def verify_binary_bicliques():
    for h in range(2, 7):
        n = 2 ** h
        pieces = []
        degree_in_bicliques = [0] * n
        seen_edges = set()
        cycle_count = edge_count = 0
        for j in range(h, 0, -1):
            L, s = 2 ** j, 2 ** (j - 1)
            assert all(u // L == v // L for u, v in complete_edges(n) - seen_edges)
            for start in range(0, n, L):
                A, B = range(start, start + s), range(start + s, start + 2 * s)
                for v in list(A) + list(B):
                    degree_in_bicliques[v] += 1
                cross = {edge(x, y) for x in A for y in B}
                assert not (seen_edges & cross)
                seen_edges.update(cross)
                c, e = balanced_bipartite(A, B)
                check_partition(cross, c, e)
                cycle_count += len(c)
                edge_count += len(e)
                pieces.append((len(A), len(B)))
        assert seen_edges == complete_edges(n)
        assert degree_in_bicliques == [h] * n
        assert sum(a + b for a, b in pieces) == n * h
        assert cycle_count == n * (h - 1) // 4 and edge_count == n // 2
        assert cycle_count + edge_count == n * (h + 1) // 4
        print(f'binary bicliques K_{n}: weight={n*h}, pieces={cycle_count+edge_count}')


def main():
    slow = '--slow' in sys.argv[1:]
    verify_bipartite()
    verify_balanced_multipartite()
    verify_greedy()
    verify_frozen()
    verify_path_switching()
    verify_many_hamilton_paths()
    verify_hamilton_switching(slow)
    verify_representatives()
    verify_binary_bicliques()
    print('All finite certificate checks passed.')


if __name__ == '__main__':
    main()
