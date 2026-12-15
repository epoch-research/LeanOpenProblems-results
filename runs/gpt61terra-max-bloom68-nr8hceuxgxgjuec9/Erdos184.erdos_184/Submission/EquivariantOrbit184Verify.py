#!/usr/bin/env python3
"""Check one-orbit partitions of odd-prime torus products.

The small triangle examples are checked edge-by-edge in the whole lift.  The
larger complete-graph examples check the finite fundamental-path certificates
symbolically, without enumerating exponentially many vertices.  The infinite
existence result uses a separate probabilistic proof, not these examples.
"""
from collections import Counter
from itertools import combinations, product
from random import Random


def edge(a, b):
    assert a != b
    return (a, b) if a < b else (b, a)


def euler_tour(n, es):
    adj = [set() for _ in range(n)]
    for u, v in es:
        adj[u].add(v); adj[v].add(u)
    assert all(len(a) % 2 == 0 for a in adj)
    stack, reverse = [0], []
    while stack:
        u = stack[-1]
        if adj[u]:
            v = min(adj[u])
            adj[u].remove(v); adj[v].remove(u); stack.append(v)
        else:
            reverse.append(stack.pop())
    w = reverse[::-1]
    assert len(w) == len(es) + 1 and w[0] == w[-1] and not any(adj)
    assert Counter(edge(u, v) for u, v in zip(w, w[1:])) == {e: 1 for e in es}
    return w


def add(x, y, times=1, prime=3):
    return tuple((a + times*b) % prime for a, b in zip(x, y))


def certificate(n, r, seed, twisted=False, prime=3, base_edges=None):
    """A literal fundamental path, using no search in the verifier."""
    assert prime in (3,5)
    # The default is K_n for odd n.  Other connected even bases are allowed.
    es = (list(combinations(range(n), 2)) if base_edges is None
          else sorted(edge(*e) for e in base_edges))
    m = len(es)
    assert r >= m
    volts = {e: (0,)*r for e in es}
    if twisted:
        # Nonzero holonomy on any base triangle containing edge (0,1).
        volts[(0,1)] = (1,) + (0,)*(r-1)
    w = euler_tour(n, es)
    # Each base step has one distinct anchor direction after arrival.
    blocks = [[j] for j in range(m)]
    for v in range(n):
        js = [j for j in range(m) if w[j+1] == v]
        assert js
        used = {i for j in js for i in blocks[j]}
        blocks[js[0]].extend(i for i in range(r) if i not in used)
    rng = Random(seed)
    signs = {(v, i): rng.choice((-1, 1)) for v in range(n) for i in range(r)}
    x = [0]*r
    path = [(w[0], tuple(x))]
    types = []
    for j in range(m):
        u, v = w[j], w[j+1]
        e = edge(u, v)
        x = list(add(x, volts[e], 1 if u < v else -1, prime))
        path.append((v, tuple(x)))
        types.append(('base', e))
        for i in blocks[j]:
            x[i] = (x[i] + signs[v, i]) % prime
            path.append((v, tuple(x)))
            types.append(('fiber', v, i))
    h = tuple(x)
    assert any(h) and path[-1][0] == path[0][0]
    expected_types = {('base', e) for e in es}
    expected_types |= {('fiber', v, i) for v in range(n) for i in range(r)}
    assert Counter(types) == {e: 1 for e in expected_types}
    def coset(x):
        return min(add(x, h, -k, prime) for k in range(prime))
    projected = [(v, coset(x)) for v, x in path[:-1]]
    assert len(projected) == m+n*r and len(set(projected)) == len(projected)
    assert (path[-1][0], coset(path[-1][1])) == projected[0]
    # The prime translates of the fundamental path concatenate to one simple cycle.
    cycle = [(v, add(x, h, k, prime)) for k in range(prime) for v, x in path[:-1]]
    assert len(cycle) == prime*(m+n*r) and len(set(cycle)) == len(cycle)
    return es, volts, h, cycle


def check_entire_lift(n, r, seed, twisted=False, prime=3, base_edges=None):
    es, volts, h, base_cycle = certificate(n, r, seed, twisted, prime, base_edges)
    universe = list(product(range(prime), repeat=r))
    cosets = {min(add(x, h, k, prime) for k in range(prime)) for x in universe}
    assert len(cosets) == prime**(r-1)
    cycles = [[(v, add(x, shift, prime=prime)) for v, x in base_cycle] for shift in sorted(cosets)]
    pieces = [frozenset(edge(a, b) for a, b in zip(c, c[1:]+c[:1])) for c in cycles]
    assert all(len(p) == len(base_cycle) for p in pieces) and len(set(pieces)) == len(pieces)
    observed = Counter(e for p in pieces for e in p)
    expected = set()
    for v in range(n):
        for x in universe:
            for i in range(r):
                y = list(x); y[i] = (y[i]+1) % prime
                expected.add(edge((v, x), (v, tuple(y))))
    for u, v in es:
        for x in universe:
            expected.add(edge((u, x), (v, add(x, volts[(u,v)], prime=prime))))
    assert observed == {e: 1 for e in expected}
    if twisted:
        # The nonzero base-cycle holonomy rules out every projected base triangle.
        for x in universe:
            y = add(x, volts[(0,1)], prime=prime)
            assert edge((0,x),(2,y)) not in expected
    # Explicitly verify invariance of the set of cycle pieces under each generator.
    piece_set = set(pieces)
    for i in range(r):
        shift = tuple(int(i == j) for j in range(r))
        for p in pieces:
            moved = frozenset(edge((a[0], add(a[1], shift, prime=prime)), (b[0], add(b[1], shift, prime=prime)))
                              for a, b in p)
            assert moved in piece_set
    print(f'Base n={n} lift (p={prime}, r={r}, twisted={twisted}): N={n*prime**r}, edges={len(expected)}, '
          f'{len(cycles)} invariant-orbit cycles of length {len(base_cycle)}')


if __name__ == '__main__':
    check_entire_lift(3, 3, 16)
    check_entire_lift(3, 4, 0)
    check_entire_lift(3, 3, 3, twisted=True)
    check_entire_lift(3, 4, 2, twisted=True)
    check_entire_lift(3, 3, 0, prime=5)
    check_entire_lift(3, 3, 0, twisted=True, prime=5)
    bowtie = {(0,1),(0,2),(1,2),(0,3),(0,4),(3,4)}
    check_entire_lift(5, 6, 0, base_edges=bowtie)
    check_entire_lift(5, 6, 0, twisted=True, base_edges=bowtie)
    for n, r in ((5, 10), (7, 21), (9, 36)):
        es, volts, h, c = certificate(n, r, 0)
        print(f'K{n} symbolic certificate: r={r}, quotient-path length={len(c)//3}, '
              f'projected base edges={len(es)} (no lift enumeration)')
    print('All finite orbit certificates passed; the infinite theorem is proved separately.')
