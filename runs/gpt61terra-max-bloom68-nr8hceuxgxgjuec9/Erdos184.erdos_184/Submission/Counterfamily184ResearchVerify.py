#!/usr/bin/env python3
"""Reproducible finite checks for Counterfamily184Research.md.

No optimizer, network access, or nonstandard package is needed.  This checks
actual edge partitions and uses exact integer arithmetic.  The arbitrary-size
claims are established in the report, not inferred from the finite checks.
"""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt
import time

from Counterfamily184ResearchField import (
    prime_factors, singer_difference_set, validate_difference_set,
)


def edge(u, v):
    assert u != v
    return frozenset((u, v))


def cycle_edges(c):
    assert len(c) >= 3 and len(c) == len(set(c))
    return [edge(c[i], c[(i + 1) % len(c)]) for i in range(len(c))]


def check_partition(expected, pieces, cycles_only=False):
    """Pieces are ('C', cyclic vertex tuple) or ('E', endpoint pair)."""
    seen = set()
    for typ, data in pieces:
        if typ == 'C':
            edges = cycle_edges(data)
        else:
            assert typ == 'E' and not cycles_only and len(data) == 2
            edges = [edge(*data)]
        for e in edges:
            assert e in expected, ('extraneous', e)
            assert e not in seen, ('repeated', e)
            seen.add(e)
    assert seen == expected, ('missing edge count', len(expected - seen))


def cycles_from_edges(edges):
    """Recover simple cycles from a finite simple degree-2 graph."""
    adj = defaultdict(list)
    for e in edges:
        assert len(e) == 2
        u, v = tuple(e)
        adj[u].append(v)
        adj[v].append(u)
    assert all(len(vs) == 2 and vs[0] != vs[1] for vs in adj.values())
    remaining = set(adj)
    out = []
    while remaining:
        start = next(iter(remaining))
        prev, cur, seq = None, start, []
        while True:
            assert cur in remaining
            remaining.remove(cur)
            seq.append(cur)
            nxt = adj[cur][0] if adj[cur][0] != prev else adj[cur][1]
            prev, cur = cur, nxt
            if cur == start:
                break
        assert len(seq) >= 3
        out.append(('C', tuple(seq)))
    return out


def small_circumference(adj):
    """Exact longest simple-cycle length for small, integer-labeled graphs."""
    n = len(adj)
    best = 0

    def visit(start, end, mask, length):
        nonlocal best
        if length >= 3 and start in adj[end]:
            best = max(best, length)
        for nxt in adj[end]:
            if nxt > start and not ((mask >> nxt) & 1):
                visit(start, nxt, mask | (1 << nxt), length + 1)

    for start in range(n):
        visit(start, start, 1 << start, 1)
    return best


def squares(a, b):
    """Euclidean edge partition of K_(a,b) into square bicliques."""
    x, y = list(range(a)), list(range(b))
    blocks = []
    while x and y:
        if len(x) <= len(y):
            t = len(x)
            blocks.append((tuple(x), tuple(y[:t])))
            y = y[t:]
        else:
            t = len(y)
            blocks.append((tuple(x[:t]), tuple(y)))
            x = x[t:]
    assert sum(len(xs) for xs, _ in blocks) == a + b - gcd(a, b)
    pairs = [(u, v) for xs, ys in blocks for u in xs for v in ys]
    assert len(pairs) == a*b and len(set(pairs)) == a*b
    return blocks


def square_biclique(xs, ys, left, right):
    """An explicit square K_(s,s) partition, with singleton parity residue."""
    s = len(xs)
    assert s == len(ys) >= 1
    out = []
    for r in range(0, s - 1, 2):
        seq = []
        for x in range(s):
            seq.extend((left(xs[x]), right(ys[(x+r+1) % s])))
        out.append(('C', tuple(seq)))
    if s % 2:
        r = s - 1
        for x in range(s):
            out.append(('E', (left(xs[x]), right(ys[(x+r) % s]))))
    return out


def cycle_square_lift(base_cycle, fibers):
    """Lift a base cycle through a square, via cyclic matching factors.

    Even base cycles work for all s.  Odd base cycles work for even s.
    The input fiber lists are attached to the base vertices in cycle order.
    """
    length = len(base_cycle)
    s = len(fibers[0])
    assert length >= 3 and all(len(x) == s for x in fibers)
    assert length % 2 == 0 or s % 2 == 0
    out = []
    for r in range(s):
        if length % 2 == 0:
            offsets = [(r + 1) % s] + [(-r if i % 2 else r) % s
                                            for i in range(1, length)]
            assert sum(offsets) % s == 1 % s
        else:
            half = s // 2
            gamma = (1 - 2*r if r < half else 2 - 2*r) % s
            offsets = [r, r, gamma] + [(r if i % 2 else -r) % s
                                       for i in range(3, length)]
            assert sum(offsets) % s == (1 if r < half else 2) % s
        seen = set()
        for root in range(s):
            if root in seen:
                continue
            x = root
            seq = []
            while x not in seen:
                seen.add(x)
                for i in range(length):
                    seq.append((base_cycle[i], fibers[i][x]))
                    x = (x + offsets[i]) % s
            assert x == root
            out.append(('C', tuple(seq)))
    return out


@lru_cache(None)
def small_two_hamilton_template(length, s, offset):
    """Exhaustive finite certificate only; not a proof of the BFM theorem.

    The graph has bags i mod length and offsets offset,offset+1 from bag i
    to i+1.  The search stops only with two independently checked Hamilton
    cycles.  Call only on small cases.
    """
    assert length >= 3 and s >= 2
    vertices = [(i, x) for i in range(length) for x in range(s)]
    E = {edge((i, x), ((i+1) % length, (x+d) % s))
         for i, x in vertices for d in (offset, offset+1)}
    adj = {v: set() for v in vertices}
    for e in E:
        u, v = tuple(e)
        adj[u].add(v)
        adj[v].add(u)
    assert all(len(a) == 4 for a in adj.values())
    pos = {v: i for i, v in enumerate(vertices)}
    full = (1 << len(vertices)) - 1

    def dfs(path, mask):
        u = path[-1]
        if mask == full:
            if path[0] not in adj[u]:
                return None
            other = cycles_from_edges(E - set(cycle_edges(path)))
            if len(other) == 1:
                return (tuple(path), other[0][1])
            return None
        candidates = [v for v in adj[u] if not (mask >> pos[v]) & 1]
        candidates.sort(key=lambda v: (sum(not (mask >> pos[w]) & 1 for w in adj[v]), v))
        for v in candidates:
            out = dfs(path + [v], mask | (1 << pos[v]))
            if out is not None:
                return out
        return None

    result = dfs([vertices[0]], 1)
    assert result is not None
    check_partition(E, [('C', c) for c in result], cycles_only=True)
    assert all(len(c) == len(vertices) for c in result)
    return result


def strong_small_cycle_lift(base_cycle, fibers):
    """Use finite Hamilton certificates in place of the general BFM input."""
    s, length = len(fibers[0]), len(base_cycle)
    assert s % 2 == 0
    result = []
    for d in range(0, s, 2):
        for c in small_two_hamilton_template(length, s, d):
            result.append(('C', tuple((base_cycle[i], fibers[i][x]) for i, x in c)))
    assert len(result) == s
    return result



def path_factor(path, fibers, r):
    """Lift matching offsets r,r+1 of one square through a base path.

    Two colored cycles are spliced at successive alternating 4-cycles.
    A one-edge path lifts to one cycle.  All vertices here are actual clones.
    """
    length = len(path) - 1
    s = len(fibers[0])
    assert length >= 1 and s >= 2 and all(len(f) == s for f in fibers)

    def v(i, x):
        # Pair offsets measured from an even-position bag to an odd one.
        index = x if i % 2 == 0 else (x+r) % s
        return (path[i], fibers[i][index])

    def factor_edges(lo, hi):
        es = set()
        for i in range(lo, hi):
            a, b = (i, i+1) if i % 2 == 0 else (i+1, i)
            for x in range(s):
                for y in (x, (x+1) % s):
                    es.add(edge(v(a, x), v(b, y)))
        return es

    if length == 1:
        out = cycles_from_edges(factor_edges(0, 1))
        assert len(out) == 1
        return out

    red, blue = set(), set()

    def switch(diamond):
        assert sum(e in red for e in diamond) == 2
        assert sum(e in blue for e in diamond) == 2
        for e in diamond:
            if e in red:
                red.remove(e)
                blue.add(e)
            else:
                blue.remove(e)
                red.add(e)

    if length % 2 == 0:
        for i in range(0, length, 2):
            for x in range(s):
                for y in (x, (x+1) % s):
                    eleft = edge(v(i, x), v(i+1, y))
                    eright = edge(v(i+2, x), v(i+1, y))
                    (red if x == 0 else blue).add(eleft)
                    (red if x != 0 else blue).add(eright)
        for i in range(2, length, 2):
            a, ap = v(i, 0), v(i, 1)
            bl, br = v(i-1, 1), v(i+1, 1)
            diamond = (edge(a, bl), edge(ap, bl), edge(ap, br), edge(a, br))
            assert diamond[0] in blue and diamond[1] in red
            assert diamond[2] in blue and diamond[3] in red
            switch(diamond)
    else:
        # Three-interface start.  At its last bag, exactly label 1 is blue.
        for x in range(s):
            for y in (x, (x+1) % s):
                (red if x != 0 else blue).add(edge(v(0, x), v(1, y)))
                (red if (x, y) in ((0, 0), (1, 1)) else blue).add(
                    edge(v(2, x), v(1, y)))
                (red if y != 1 else blue).add(edge(v(2, x), v(3, y)))
        # Each two-interface extension has opposite colors at its first bag.
        # The alternating diamond merges both pairs of cycles simultaneously.
        for i in range(3, length, 2):
            for x in range(s):
                for y in (x, (x+1) % s):
                    (red if y == 1 else blue).add(edge(v(i+1, x), v(i, y)))
                    (red if y != 1 else blue).add(edge(v(i+1, x), v(i+2, y)))
            b0, b1 = v(i, 0), v(i, 1)
            al, ar = v(i-1, 0), v(i+1, 0)
            diamond = (edge(b0, al), edge(b1, al), edge(b1, ar), edge(b0, ar))
            assert diamond[0] in red and diamond[1] in blue
            assert diamond[2] in red and diamond[3] in blue
            switch(diamond)
    assert not (red & blue) and red | blue == factor_edges(0, length)
    rc, bc = cycles_from_edges(red), cycles_from_edges(blue)
    assert len(rc) == len(bc) == 1
    out = rc + bc
    check_partition(factor_edges(0, length), out, cycles_only=True)
    return out


def path_square_lift(path, fibers):
    s = len(fibers[0])
    assert s >= 2 and s % 2 == 0
    return [piece for r in range(0, s, 2)
            for piece in path_factor(path, fibers, r)]


def blown_edges(base_edges, fibers):
    return {edge((u, x), (v, y)) for e in base_edges for u, v in [tuple(e)]
            for x in fibers[u] for y in fibers[v]}


def base_partition_dp(n, edges):
    """All minimum path/cycle partitions for subgraphs of a small base graph."""
    edges = list(edges)
    edge_id = {edge(u, v): i for i, (u, v) in enumerate(edges)}
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    candidates = {}

    def visit(path, mask):
        if len(path) >= 2:
            candidates.setdefault(mask, ('P', tuple(path)))
        start, end = path[0], path[-1]
        for w in adj[end]:
            if w == start and len(path) >= 3:
                cm = mask | (1 << edge_id[edge(end, w)])
                candidates.setdefault(cm, ('C', tuple(path)))
            elif w not in path:
                visit(path + [w], mask | (1 << edge_id[edge(end, w)]))

    for v in range(n):
        visit([v], 0)
    per = [[] for _ in edges]
    for mask, piece in candidates.items():
        for j in range(len(edges)):
            if mask & (1 << j):
                per[j].append((mask, piece))
    count = 1 << len(edges)
    dp = [0] + [n*n+1] * (count-1)
    pick = [None] * count
    for mask in range(1, count):
        j = (mask & -mask).bit_length() - 1
        for p, piece in per[j]:
            if p & mask == p and dp[mask ^ p] + 1 < dp[mask]:
                dp[mask] = dp[mask ^ p] + 1
                pick[mask] = (p, piece)
        assert pick[mask] is not None
    return edges, dp, pick


def dp_pieces(mask, pick):
    out = []
    while mask:
        p, piece = pick[mask]
        out.append(piece)
        mask ^= p
    return out


def uniform_lift(base_pieces, s, strong=False):
    out = []
    for typ, vertices in base_pieces:
        fibers = [tuple(range(s)) for _ in vertices]
        if typ == 'P':
            out.extend(path_square_lift(vertices, fibers))
        elif strong and len(vertices) % 2:
            out.extend(strong_small_cycle_lift(vertices, fibers))
        else:
            out.extend(cycle_square_lift(vertices, fibers))
    return out


def rectangular_lift(base_pieces, left, a, b):
    out = []
    for xs, ys in squares(a, b):
        assert len(xs) % 2 == 0
        for typ, vertices in base_pieces:
            fibers = [xs if v in left else ys for v in vertices]
            if typ == 'P':
                out.extend(path_square_lift(vertices, fibers))
            else:
                assert len(vertices) % 2 == 0
                out.extend(cycle_square_lift(vertices, fibers))
    return out


def matching_edges(m, d):
    return {edge((0, x), (1, (x+d) % m)) for x in range(m)}


def offset_pair(m, a, b):
    assert a != b
    es = matching_edges(m, a) | matching_edges(m, b)
    out = cycles_from_edges(es)
    assert len(out) == gcd(m, (b-a) % m)
    return out


def cyclic_base(m, offsets):
    """Sorted-gap partition of a two-orbit cyclic bipartite graph."""
    offsets = sorted(offsets)
    if not offsets:
        return [], 0, 0
    out = []
    singles = 0
    if len(offsets) % 2:
        d, offsets = offsets[0], offsets[1:]
        out += [('E', ((0, x), (1, (x+d) % m))) for x in range(m)]
        singles = m
    if offsets:
        assert len(offsets) % 2 == 0
        p0 = [(offsets[i], offsets[i+1]) for i in range(0, len(offsets), 2)]
        p1 = [(offsets[i], offsets[(i+1) % len(offsets)])
              for i in range(1, len(offsets), 2)]
        gap0 = sum((b-a) % m for a, b in p0)
        gap1 = sum((b-a) % m for a, b in p1)
        assert gap0 + gap1 == m
        for a, b in (p0 if gap0 <= gap1 else p1):
            out.extend(offset_pair(m, a, b))
    c = len(out) - singles
    assert c <= m//2
    return out, c, singles


def cyclic_unequal(a, b, offsets):
    """Lift a cyclic base partition to orbit lengths a and b."""
    g = gcd(a, b)
    A, B = a//g, b//g
    base, c, s0 = cyclic_base(g, offsets)
    out = []
    for typ, data in base:
        if typ == 'C':
            for xs, ys in squares(A, B):
                fibers = [xs if v[0] == 0 else ys for v in data]
                out.extend(cycle_square_lift(data, fibers))
        else:
            u, v = data
            if u[0] != 0:
                u, v = v, u
            for xs, ys in squares(A, B):
                out.extend(square_biclique(xs, ys,
                    lambda x, u=u: (u, x), lambda y, v=v: (v, y)))

    def flatten(v):
        (side, residue), fiber = v
        return (side, residue + g*fiber)

    flattened = [(typ, tuple(flatten(v) for v in data)) for typ, data in out]
    return flattened, c, s0


def min_matching(v, D):
    """Exact minimum gcd-cost matching, with one dummy if |D| is odd."""
    D = tuple(D)
    k = len(D)
    N = k + (k % 2)
    choice = {}

    @lru_cache(None)
    def rec(mask):
        if mask == 0:
            return 0
        a_bit = mask & -mask
        a = a_bit.bit_length() - 1
        rem = mask ^ a_bit
        best = None
        rest = rem
        while rest:
            bit = rest & -rest
            b = bit.bit_length() - 1
            cost = 0 if b == k else gcd(v, D[b] - D[a])
            value = cost + rec(rem ^ bit)
            if best is None or value < best:
                best, chosen = value, b
            rest ^= bit
        choice[mask] = (a, chosen)
        return best

    full = (1 << N) - 1
    optimum = rec(full)
    pairs, missing = [], None
    mask = full
    while mask:
        a, b = choice[mask]
        mask ^= (1 << a) | (1 << b)
        if b == k:
            missing = D[a]
        else:
            pairs.append((D[a], D[b]))
    assert len(pairs) == k//2 and (missing is None) == (k % 2 == 0)
    return optimum, pairs, missing


def divisor_data(v):
    ds = [d for d in range(1, v+1) if v % d == 0]
    def phi(d):
        val = d
        for p in prime_factors(d):
            val = val//p*(p-1)
        return val
    T = sum(gcd(v, t) for t in range(1, v))
    assert T == sum((v//d)*phi(d) for d in ds if d > 1)
    assert T < v*max(1, len(ds)-1) if v > 1 else T == 0
    return len(ds), T


def test_bags_and_factors():
    checks = 0
    for s in range(2, 11):
        for length in range(1, 13):
            path = tuple(range(length+1))
            fibers = [tuple(range(s)) for _ in path]
            for r in sorted({0, s//2, s-1}):
                out = path_factor(path, fibers, r)
                assert len(out) == (1 if length == 1 else 2)
                checks += 1
        for length in range(3, 10):
            if length % 2 and s % 2:
                continue
            base = tuple(range(length))
            fibers = [tuple(range(s)) for _ in base]
            pieces = cycle_square_lift(base, fibers)
            expected = blown_edges({edge(base[i], base[(i+1) % length])
                                    for i in range(length)},
                                   {v: tuple(range(s)) for v in base})
            check_partition(expected, pieces, cycles_only=True)
            assert len(pieces) == (s if length % 2 == 0 else 3*s//2)
            checks += 1
    for a in range(1, 13):
        for b in range(1, 13):
            out = []
            for xs, ys in squares(a, b):
                out.extend(square_biclique(xs, ys, lambda x: (0, x), lambda y: (1, y)))
            expected = {edge((0, x), (1, y)) for x in range(a) for y in range(b)}
            check_partition(expected, out)
            assert 2*len(out) <= 3*(a+b-gcd(a, b))
            checks += 1
    for length, s in ((3, 2), (5, 2), (7, 2), (3, 4),
                      (5, 4), (7, 4), (3, 6), (5, 6)):
        base = tuple(range(length))
        fibers = [tuple(range(s)) for _ in base]
        pieces = strong_small_cycle_lift(base, fibers)
        expected = blown_edges({edge(base[i], base[(i+1) % length])
                                for i in range(length)},
                               {v: tuple(range(s)) for v in base})
        check_partition(expected, pieces, cycles_only=True)
        assert len(pieces) == s and all(len(c) == length*s for _, c in pieces)
    long_checks = 0
    for s in range(2, 21):
        for length in (13, 14, 19, 20, 35, 36, 63, 64, 101, 102):
            path = tuple(range(length+1))
            fibers = [tuple(range(s)) for _ in path]
            for r in (0, s-1):
                out = path_factor(path, fibers, r)
                assert len(out) == 2
                long_checks += 1
    print(f"path/cycle square lifts and bicliques: {checks} small cases, "
          f"{long_checks} long path factors; 8 small Hamilton factorizations")


def test_even_clones():
    tests = 0
    edges, dp, pick = base_partition_dp(5, combinations(range(5), 2))
    for mask in range(1 << len(edges)):
        assert dp[mask] <= 5//2  # Lovasz, independently verified on these bases
        base = dp_pieces(mask, pick)
        selected = {edge(*edges[j]) for j in range(len(edges)) if mask >> j & 1}
        for s in (2, 4):
            out = uniform_lift(base, s, strong=True)
            expected = blown_edges(selected, {v: tuple(range(s)) for v in range(5)})
            check_partition(expected, out, cycles_only=True)
            assert len(out) <= s*len(base)
            assert 2*len(out) <= s*5
            tests += 1
    left = set(range(3))
    base_edges = [(i, j) for i in range(3) for j in range(3, 6)]
    edges, dp, pick = base_partition_dp(6, base_edges)
    for mask in range(1 << len(edges)):
        assert dp[mask] <= 3
        base = dp_pieces(mask, pick)
        selected = {edge(*edges[j]) for j in range(len(edges)) if mask >> j & 1}
        for a, b in ((2, 2), (2, 4), (4, 2), (4, 6)):
            out = rectangular_lift(base, left, a, b)
            fibers = {v: tuple(range(a if v in left else b)) for v in range(6)}
            expected = blown_edges(selected, fibers)
            check_partition(expected, out, cycles_only=True)
            D = a+b-gcd(a, b)
            assert len(out) <= D*len(base)
            assert 2*len(out) <= D*6
            assert len(out) <= 3*a+3*b
            tests += 1
    print(f"even-clone actual partitions: {tests} (all 1024 five-vertex graphs and 512 subgraphs of K_3,3)")


def test_cyclic_orbits():
    count = 0
    for a in range(1, 11):
        for b in range(1, 11):
            g = gcd(a, b)
            A, B = a//g, b//g
            D = A+B-gcd(A, B)
            for mask in range(1 << g):
                S = {i for i in range(g) if mask >> i & 1}
                out, c, singles = cyclic_unequal(a, b, S)
                expected = {edge((0, x), (1, y)) for x in range(a) for y in range(b)
                            if (y-x) % g in S}
                check_partition(expected, out, cycles_only=(len(S) % 2 == 0))
                assert c <= g//2 and singles == (g if len(S) % 2 else 0)
                if len(S) % 2 == 0:
                    assert len(out) <= (g//2)*D
                else:
                    assert 2*len(out) <= (2*(g//2)+3*g)*D
                assert len(out) <= 2*(a+b)
                count += 1
    print(f"unequal cyclic orbit partitions: {count} exhaustive cases (a,b<=10)")


def test_multiscale():
    for k in range(2, 8):
        v = 1 << k
        layer_pairs = []
        for j in range(k-1):
            for t in range(1 << (k-j-2)):
                layer_pairs.append((2**j*(4*t+1), 2**j*(4*t+3)))
        layer_pairs.append((0, v//2))
        assert sorted(d for pair in layer_pairs for d in pair) == list(range(v))
        isolated = []
        for a, b in layer_pairs:
            isolated.extend(offset_pair(v, a, b))

        expected = {edge((0, x), (1, y)) for x in range(v) for y in range(v)}
        check_partition(expected, isolated, cycles_only=True)
        assert len(isolated) == k*v//2
        mixed = []
        for a in range(0, v, 2):
            mixed.extend(offset_pair(v, a, a+1))
        check_partition(expected, mixed, cycles_only=True)
        assert len(mixed) == v//2
    for k in range(2, 81):
        v = 1 << k
        count = sum((1 << (k-j-2))*(1 << (j+1)) for j in range(k-1)) + v//2
        assert count == k*v//2
    print("multiscale layer counts: materialized k=2..7; exact formulas k=2..80")


def test_codegree_and_cuts():
    """Exact local-sparsity and parity-forest checks on every 5-vertex graph."""
    n = 5
    es = list(combinations(range(n), 2))
    count = 0
    for mask in range(1 << len(es)):
        adj = [set() for _ in range(n)]
        E = set()
        for i, (u, v) in enumerate(es):
            if mask >> i & 1:
                adj[u].add(v)
                adj[v].add(u)
                E.add(edge(u, v))
        mu = max([1] + [len(adj[u] & adj[v]) for u, v in combinations(range(n), 2)])
        for subset in range(1, 1 << n):
            U = {v for v in range(n) if subset >> v & 1}
            eU = sum(e <= U for e in E)
            assert eU*eU <= mu*len(U)**3
        parent = [-1]*n
        order = []
        components = 0
        for root in range(n):
            if parent[root] != -1:
                continue
            parent[root] = root
            components += 1
            stack = [root]
            while stack:
                v = stack.pop()
                order.append(v)
                for w in adj[v]:
                    if parent[w] == -1:
                        parent[w] = v
                        stack.append(w)
        target = [len(adj[v]) % 2 for v in range(n)]
        chosen = set()
        for v in reversed(order):
            p = parent[v]
            if p != v and target[v]:
                chosen.add(edge(v, p))
                target[v] ^= 1
                target[p] ^= 1
        assert not any(target) and len(chosen) <= n-components
        for subset in range(1 << n):
            U = {v for v in range(n) if subset >> v & 1}
            parityG = sum(len(e & U) == 1 for e in E) % 2
            parityS = sum(len(e & U) == 1 for e in chosen) % 2
            assert parityG == parityS
        # Exact best singleton count and circumference: the lower bound from
        # just these two statistics is never more than 2n.
        T = {v for v in range(n) if len(adj[v]) % 2}
        s0 = min_tjoin_dp(tuple(range(n)), list(E), T)
        length = max(1, small_circumference(adj))
        assert (length == 1) == (len(E) == n-components)
        if len(E) == n*(n-1)//2:
            assert length == n
        certificate = s0 + (len(E)-s0+length-1)//length
        assert s0 <= len(chosen) and certificate <= 2*n
        if len(E) >= 2*n:
            assert n*length > len(E)
        count += 1
    # Check the squared closed-form consequence of the two-path count.
    for u in range(1, 201):
        for mu in range(1, 21):
            mmax = (u + isqrt(u*u*(1+4*mu*(u-1)))) // 4
            assert mmax*mmax <= mu*u**3
    for k in range(1, 81):
        assert sum(1 << (k-i) for i in range(1, k+1)) == (1 << k)-1
    # The girth-specific Moore/Pósa bound gives, with r=floor((g-1)/2),
    #   cycles/n <= 48/g + 160/(7**r * (1-2**(1-r))) <= 88/g.
    # Every inequality is checked using integers, not floating point.
    for g in range(5, 2001):
        r = (g-1)//2
        assert r >= 2 and g <= 2*r+2
        assert 7**r >= 16*(r+1)
        p = 1 << (r-1)
        assert 4*g*p <= 7**r * (p-1)
    # Also check the weaker bounded-codegree/girth optimization independently.
    for g in list(range(5, 10001)) + [2**i-1 for i in range(4, 61)]:
        D = 1
        while D*D < g:
            D *= 2
        assert D*D >= g and D*D < 4*g
        assert (240*g+D*D)**2 <= 242**2 * D*D*g
    print(f"bounded-codegree, odd-cut, and O(n/g) high-girth inequalities: {count} graphs")


def certify_projective_girth_six(expected, v, k):
    """Check the exact incidence axioms and an actual 6-cycle witness."""
    adj = {(side, x): set() for side in (0, 1) for x in range(v)}
    for e in expected:
        u, w = tuple(e)
        assert u[0] != w[0]
        adj[u].add(w)
        adj[w].add(u)
    assert all(len(N) == k for N in adj.values())
    # Unique common neighbors in each part exclude all 4-cycles; bipartiteness
    # excludes odd cycles.  Exhibit a 6-cycle, so its girth is exactly 6.
    for side in (0, 1):
        for x, y in combinations(range(v), 2):
            assert len(adj[(side, x)] & adj[(side, y)]) == 1
    root = (0, 0)
    line1, line2 = sorted(adj[root])[:2]
    point1 = next(x for x in sorted(adj[line1]) if x != root)
    point2 = next(x for x in sorted(adj[line2]) if x != root)
    (line3,) = adj[point1] & adj[point2]
    witness = (root, line1, point1, line3, point2, line2)
    assert len(set(witness)) == 6 and set(cycle_edges(witness)) <= expected
    return witness


def test_high_girth_examples():
    # Three disjoint C_g have exact optimum 3 = n/g for every tested g.
    for g in range(5, 101):
        pieces = [('C', tuple((part, i) for i in range(g))) for part in range(3)]
        expected = set().union(*(set(cycle_edges(c)) for _, c in pieces))
        check_partition(expected, pieces, cycles_only=True)
        components = cycles_from_edges(expected)
        assert len(components) == 3 and all(len(c) == g for _, c in components)
        assert len(pieces)*g == 3*g and 88*(3*g) >= g*len(pieces)
    # A tree forces every edge to be a singleton; c=1 and tau=n-1.
    for n in range(1, 101):
        pieces = [('E', (i, i+1)) for i in range(n-1)]
        check_partition({edge(i, i+1) for i in range(n-1)}, pieces)
        assert len(pieces) == n-1
    print("high-girth sharp-order cycle examples and forest singleton examples: checked")



def test_geometry():
    rows = []
    for q in (2, 3, 4, 5, 7, 8, 9, 11, 13, 16):
        v, D, metadata = singer_difference_set(q)
        validate_difference_set(v, D)
        divcount, T = divisor_data(v)
        k = len(D)
        cost, pairs, missing = min_matching(v, D)
        denominator = 2*((k-1) if k % 2 == 0 else k)
        assert denominator*cost <= T  # optimum no larger than random mean
        pieces = []
        for a, b in pairs:
            pieces.extend(offset_pair(v, a, b))
        if missing is not None:
            pieces.extend(('E', ((0, x), (1, (x+missing) % v))) for x in range(v))
        expected = set().union(*(matching_edges(v, d) for d in D))
        check_partition(expected, pieces, cycles_only=(k % 2 == 0))
        certify_projective_girth_six(expected, v, k)
        assert len(expected) == v*k
        if k % 2 == 0:
            assert 6*len(pieces) <= 88*(2*v)  # even high-girth bound
        else:
            assert 6*len(pieces) <= 6*(2*v-1) + 88*(2*v)
        lower = k//2 + (v if k % 2 else 0)
        # In these specific instances unit-difference pairings attain the
        # universal parity/edge-count lower bound, proving exact optima.
        assert len(pieces) == lower
        rows.append((q, v, len(D), divcount, T, len(pieces)))
    assert 919 in range(2, 1000) and not any(919 % p == 0 for p in range(2, isqrt(919)+1))
    v = 919*919+919+1
    assert v == 3*7*13*19*163
    phi = 2*6*12*18*162
    assert phi == 419904 and 2*phi < 920**2
    # Unit-difference matching is only sufficient: the following graph has
    # no such matching but has two explicit Hamilton cycles.
    v, D = 6, (0, 1, 2, 4)
    unit = [(a, b) for a, b in combinations(D, 2) if gcd(v, a-b) == 1]
    assert unit == [(0, 1), (1, 2)]
    c1 = ((0,0),(1,0),(0,2),(1,2),(0,1),(1,1),
          (0,5),(1,3),(0,3),(1,5),(0,4),(1,4))
    c2 = ((0,0),(1,1),(0,3),(1,4),(0,2),(1,3),
          (0,1),(1,5),(0,5),(1,0),(0,4),(1,2))
    expected = set().union(*(matching_edges(v, d) for d in D))
    check_partition(expected, [('C', c1), ('C', c2)], cycles_only=True)
    assert len(expected) == 24
    print("Singer q,v,k,d(v),T(v),exact tau:")
    for row in rows:
        print("  ", *row)
    print("unit-matching necessity trap and q=919 degree barrier: checked")


def test_two_sums_and_singletons():
    # K5 and K2 join C5, with the common edge uv removed.
    u, v, a, b, c, x, y, p, q, r = 'uvabcxypqr'
    J1 = {edge(z, w) for z, w in combinations((u, v, a, b, c), 2)}
    J2 = {edge(x, y)} | {edge(z, w) for z in (x, y) for w in (u, p, q, r, v)}
    J2 |= {edge(z, w) for z, w in zip((u, p, q, r, v), (p, q, r, v, u))}
    C1 = [('C', (u, v, a, b, c)), ('C', (u, a, c, v, b))]
    C2 = [('C', (x, y, r)), ('C', (x, u, p, y, v, r, q)),
          ('C', (x, p, q, y, u, v))]
    check_partition(J1, C1, cycles_only=True)
    check_partition(J2, C2, cycles_only=True)
    assert sum(u in e for e in J1) == 4
    assert sum(x in e for e in J2) == 6
    G = (J1 | J2) - {edge(u, v)}
    cycles = [('C', (a, u, p, q, x, y, v, b, c)),
              ('C', (a, b, u, x, p, y, r, v)),
              ('C', (u, c, v, x, r, q, y))]
    check_partition(G, cycles, cycles_only=True)
    assert len(G) == 24 and sum(x in e for e in G) == 6
    # A singleton port invalidates the naive even-graph splice inequality.
    old = {edge('u', 'v')}
    tri = {edge('u', 'v'), edge('u', 'w'), edge('v', 'w')}
    result = (old | tri) - {edge('u', 'v')}
    assert result == {edge('u', 'w'), edge('v', 'w')}

    # Four simultaneous triangle ports, each with one internal filler
    # triangle.  One base piece is a singleton, so its substituted path is
    # deliberately left as two singleton edges.
    base_edges = [('a','b'), ('b','c'), ('c','a'), ('c','d')]
    W = [('w'+str(i), 'z'+str(i), 't'+str(i)) for i in range(4)]
    subgraph, filler = set(), []
    for (aa, bb), (ww, zz, tt) in zip(base_edges, W):
        subgraph |= {edge(aa, ww), edge(ww, bb), edge(ww, zz),
                     edge(zz, tt), edge(tt, ww)}
        filler.append(('C', (ww, zz, tt)))
    replacement = [('C', ('a', W[0][0], 'b', W[1][0], 'c', W[2][0])),
                   ('E', ('c', W[3][0])), ('E', (W[3][0], 'd'))] + filler
    check_partition(subgraph, replacement)
    assert len(replacement) == 2 + 4*(2-1) + (3-2) == 7
    print("2-sum strict-mixing, singleton trap, and simultaneous ports: checked")


def min_tjoin_dp(vertices, edges, T):
    """Exact minimum T-join for very small graphs, with edge-subset DP."""
    index = {v: i for i, v in enumerate(vertices)}
    n = len(vertices)
    inf = len(edges)+1
    dp = [0] + [inf]*((1 << n)-1)
    for e in edges:
        u, v = tuple(e)
        toggle = (1 << index[u]) | (1 << index[v])
        nxt = dp[:]
        for state, value in enumerate(dp):
            if value+1 < nxt[state ^ toggle]:
                nxt[state ^ toggle] = value+1
        dp = nxt
    target = sum(1 << index[v] for v in T)
    return dp[target]


def test_odd_path_parity():
    tests = 0
    for A, B in ((1, 1), (1, 3), (3, 1), (3, 3), (3, 5), (5, 3)):
        for L in range(2, 8):
            bags = [A if i % 2 == 0 else B for i in range(L+1)]
            vertices = [(i, x) for i, sz in enumerate(bags) for x in range(sz)]
            E = {edge((i, x), (i+1, y)) for i in range(L)
                 for x in range(bags[i]) for y in range(bags[i+1])}
            S = {edge((0, x), (1, 0)) for x in range(bags[0])}
            S |= {edge((L-1, 0), (L, y)) for y in range(bags[L])}
            S |= {edge((i, 0), (i+1, 0)) for i in range(1, L-1)}
            target = bags[0] + bags[L] + L - 2
            assert len(S) == target and S <= E
            oddS = {v for v in vertices if sum(v in e for e in S) % 2}
            oddG = {v for v in vertices if sum(v in e for e in E) % 2}
            assert oddS == oddG == {(i, x) for i in (0, L) for x in range(bags[i])}
            if len(vertices) <= 15:
                assert min_tjoin_dp(vertices, E, oddG) == target
            tests += 1
    print(f"odd-by-odd path clone parity/T-join: {tests} cases")


def main():
    start = time.time()
    test_bags_and_factors()
    test_even_clones()
    test_cyclic_orbits()
    test_multiscale()
    test_codegree_and_cuts()
    test_high_girth_examples()
    test_geometry()
    test_two_sums_and_singletons()
    test_odd_path_parity()
    print(f"ALL CHECKS PASSED in {time.time()-start:.2f}s")


if __name__ == '__main__':
    main()
