#!/usr/bin/env python3
"""Independent checks for SplitTensor184Research.md.

All saved certificates are explicit vertex lists.  This program reconstructs
*every* edge of the tensor graph and removes each claimed cycle/edge exactly
once; no optimizer or numerical tolerance is used for the certificates.

    python3 Submission/SplitTensor184Verify.py
    python3 Submission/SplitTensor184Verify.py --large   # also check 6.48m edges

The infinite twin-class theorem has a separate proof in the note.  The small
construction check below implements its Euclidean bicliques and longest-cycle
peeling.  No change to Spec.lean or additional Python packages is required.
"""
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, gcd
from pathlib import Path
import gzip
import json
import sys

HERE = Path(__file__).resolve().parent


def vertex_number(word, base):
    z = 0
    for x in word:
        z = z * base + x
    return z


def vertex_word(z, base, k):
    a = [0] * k
    for i in range(k - 1, -1, -1):
        z, a[i] = divmod(z, base)
    assert z == 0
    return tuple(a)


def edge_id(a, b, n):
    assert a != b and 0 <= a < n and 0 <= b < n
    if a > b:
        a, b = b, a
    return a * n + b


def tensor_graph(p, k):
    """Materialize unordered edges as a set of unique integer identifiers."""
    g, n = p * (p + 1), (p * (p + 1)) ** k
    nbr = [tuple(y for y in range(g) if y != x) if x < p
           else tuple(range(p)) for x in range(g)]
    words = [vertex_word(x, g, k) for x in range(n)]
    es = set()
    for a, word in enumerate(words):
        for nw in product(*(nbr[x] for x in word)):
            b = vertex_number(nw, g)
            if a < b:
                es.add(a * n + b)
    assert 2 * len(es) == (g * (2 * p - 1)) ** k
    return words, es


def alpha(p, k):
    s = sum(comb(k, j) * p ** (k + j)
            for j in range(k // 2 + 1, k + 1))
    if k % 2 == 0:
        s += (comb(k, k // 2) // 2) * p ** (3 * k // 2)
    return s


def lower(p, k):
    g, u, D = p * (p + 1), p ** k, p * (p + 1) - 1
    n, a = g ** k, alpha(p, k)
    numer = u * D ** k - 2 * a + n - u
    assert numer >= 0 and numer % (2 * u) == 0
    return a + numer // (2 * u)


def check_explicit_partition(expected, n, cycles, singles):
    """Consumes a copy of the expected set, detecting repeats and omissions."""
    remaining = set(expected)
    for c in cycles:
        assert len(c) >= 3 and len(c) == len(set(c))
        for a, b in zip(c, c[1:] + c[:1]):
            e = edge_id(a, b, n)
            assert e in remaining, ('cycle edge missing/repeated', a, b)
            remaining.remove(e)
    for a, b in singles:
        e = edge_id(a, b, n)
        assert e in remaining, ('singleton missing/repeated', a, b)
        remaining.remove(e)
    assert not remaining, ('uncovered edges', len(remaining))


def verify_certificate(filename, p, k, ns, nc, exact):
    with gzip.open(HERE / 'Certificates' / filename, 'rt', encoding='utf-8') as f:
        d = json.load(f)
    assert (d['p'], d['k'], d['n']) == (p, k, (p * (p + 1)) ** k)
    n = d['n']
    cs, ss = d['cycles'], d['singles']
    assert (len(ss), len(cs)) == (ns, nc)
    words, es = tensor_graph(p, k)
    assert sum(map(len, cs)) + len(ss) == len(es)
    check_explicit_partition(es, n, cs, ss)
    core = {v for v, word in enumerate(words) if all(x < p for x in word)}
    assert len(core) == p ** k
    deg = Counter(v for e in ss for v in e)
    core_single_degree = (2 * alpha(p, k) - n + len(core)) // len(core)
    assert set(deg[v] for v in core) == {core_single_degree}
    assert all(deg[v] == 1 for v in range(n) if v not in core)
    assert len(ss) == alpha(p, k)
    if exact:
        assert all(core <= set(c) for c in cs)
        assert len(cs) + len(ss) == lower(p, k)
    else:
        assert len(cs) + len(ss) >= lower(p, k)
    masks = Counter()
    for c in cs:
        layers = set()
        for a, b in zip(c, c[1:] + c[:1]):
            layers.add(sum(1 << i for i in range(k)
                           if words[a][i] < p and words[b][i] < p))
        masks[len(layers)] += 1
    mixed = sum(v for key, v in masks.items() if key > 1)
    print(f'{filename}: {n} vertices, {len(es)} edges, {ns} singletons, '
          f'{nc} simple cycles; {mixed} cycles mix tensor layers; '
          f'{"exact" if exact else "upper"} = {ns + nc}; lower = {lower(p, k)}')
    return len(es), mixed


def balanced_square(left, right):
    assert len(left) == len(right) and set(left).isdisjoint(right)
    s = len(left)
    cs = [[v for i in range(s) for v in (left[i], right[(i + r + 1) % s])]
          for r in range(0, s - 1, 2)]
    ss = [(left[i], right[(i + s - 1) % s]) for i in range(s)] if s % 2 else []
    return cs, ss


def euclidean_biclique(left, right):
    left, right = list(left), list(right)
    original = len(left) + len(right)
    common = gcd(len(left), len(right))
    cs, ss, side_sum = [], [], 0
    while left and right:
        if len(left) > len(right):
            left, right = right, left
        s = len(left)
        c, e = balanced_square(left, right[:s])
        cs.extend(c)
        ss.extend(e)
        side_sum += s
        right = right[s:]
    assert side_sum == original - common
    assert 2 * (len(cs) + len(ss)) <= 3 * side_sum
    return cs, ss


def peeling(adj, vertices):
    """Construct the elementary 2h(1+ceil(log2 h)) partition of G[vertices]."""
    vertices = set(vertices)
    h = len(vertices)
    assert all(adj[v] <= vertices for v in vertices)
    m = sum(len(adj[v]) for v in vertices) // 2
    cs = []
    while h and m > 2 * h:
        threshold = (m + h - 1) // h
        alive = set(vertices)
        degree = {v: len(adj[v]) for v in vertices}
        queue = deque(v for v in vertices if degree[v] < threshold)
        while queue:
            v = queue.popleft()
            if v not in alive:
                continue
            alive.remove(v)
            for w in adj[v]:
                if w in alive:
                    degree[w] -= 1
                    if degree[w] == threshold - 1:
                        queue.append(w)
        assert alive and all(degree[v] >= threshold for v in alive)
        v = min(alive)
        path, position = [v], {v: 0}
        while True:
            free = [w for w in adj[v] if w in alive and w not in position]
            if not free:
                break
            v = min(free)
            position[v] = len(path)
            path.append(v)
        close = [w for w in adj[v]
                 if w in position and position[w] <= len(path) - 3]
        assert close
        w = min(close, key=position.get)
        c = path[position[w]:]
        assert len(c) >= threshold + 1
        for a, b in zip(c, c[1:] + c[:1]):
            assert b in adj[a] and a in adj[b]
            adj[a].remove(b)
            adj[b].remove(a)
        m -= len(c)
        cs.append(c)
    singles = [(v, w) for v in vertices for w in adj[v] if v < w]
    assert len(singles) == m
    assert len(cs) + len(singles) <= 2 * h * (1 + max(0, h - 1).bit_length())
    return cs, singles


def euclidean_cost(a, b):
    """Number of pieces in the exact square-block construction of K_(a,b)."""
    cost = 0
    while a and b:
        if a > b:
            a, b = b, a
        blocks, b = divmod(b, a)
        block_cost = a // 2 if a % 2 == 0 else (3 * a - 1) // 2
        cost += blocks * block_cost
    return cost


def twin_bound(p, k, cutoff):
    """Explicit uniform construction bound with good A-count <= cutoff.

    Return (upper, exceptional vertex count, exceptional edge count).
    Requires 0 <= 2*cutoff < k.  The edge count includes the all-A layer
    and counts ordered endpoint words, then divides by two.
    """
    assert 0 <= 2 * cutoff < k
    D = p * (p + 1) - 1
    h = sum(comb(k, m) * p ** (2 * k - m)
            for m in range(cutoff + 1, k + 1))
    ew2 = 0
    for s in range(k + 1):
        if k - s <= cutoff:
            continue
        for t in range(k - s + 1):
            if k - t <= cutoff:
                continue
            r = k - s - t
            ew2 += (comb(k, s) * comb(k - s, t)
                    * p ** (3 * k - 2 * r) * (p - 1) ** r)
    assert ew2 % 2 == 0
    ew = ew2 // 2
    core_cost = sum(comb(k, m) * p ** m *
                    euclidean_cost(p ** (2 * (k - m)), p ** (k - m) * D ** m)
                    for m in range(cutoff + 1))
    peel_bound = 2 * h * (1 + max(0, h - 1).bit_length())
    return core_cost + min(ew, peel_bound), h, ew


def verify_twin_construction(p, k):
    words, es = tensor_graph(p, k)
    n = len(words)
    # Exact theta_* cutoff: no logarithms or floating-point rounding.
    cutoff = max(m for m in range(k + 1) if 3 ** (k - m) >= 11 ** m)
    assert 2 * cutoff < k
    adj = [set() for _ in range(n)]
    for e in es:
        a, b = divmod(e, n)
        adj[a].add(b)
        adj[b].add(a)
    groups = {}
    for v, word in enumerate(words):
        a_mask = tuple(i for i, x in enumerate(word) if x < p)
        if len(a_mask) <= cutoff:
            key = (a_mask, tuple(word[i] for i in a_mask))
            groups.setdefault(key, []).append(v)
    good = {v for group in groups.values() for v in group}
    bad = set(range(n)) - good
    assert all(not (adj[v] & good) for v in good)
    D, sum_d = p * (p + 1) - 1, 0
    cs, ss = [], []
    for (a_mask, _), group in sorted(groups.items()):
        m, s = len(a_mask), k - len(a_mask)
        neighbors = adj[group[0]]
        assert len(group) == p ** (2 * s)
        assert len(neighbors) == p ** s * D ** m
        assert all(adj[v] == neighbors for v in group)
        assert neighbors <= bad
        sum_d += len(neighbors)
        c, e = euclidean_biclique(group, sorted(neighbors))
        assert len(c) + len(e) == euclidean_cost(len(group), len(neighbors))
        cs.extend(c)
        ss.extend(e)
    assert sum_d ** 238 <= n ** 237
    assert len(bad) ** 238 <= n ** 237
    bad_adj = [adj[v] & bad if v in bad else set() for v in range(n)]
    upper, h, ew = twin_bound(p, k, cutoff)
    assert h == len(bad) and 2 * ew == sum(len(bad_adj[v]) for v in bad)
    c, e = peeling(bad_adj, bad)
    cs.extend(c)
    ss.extend(e)
    check_explicit_partition(es, n, cs, ss)
    assert len(cs) + len(ss) <= upper
    assert 2 * (len(cs) + len(ss)) <= (
        3 * (len(good) + sum_d)
        + 4 * len(bad) * (1 + max(0, len(bad) - 1).bit_length()))
    print(f'constructive twin/peeling p={p}, k={k}: '
          f'{n} vertices, {len(good)} good, {len(bad)} exceptional, '
          f'{len(cs)} cycles + {len(ss)} edges; every edge checked')


def majority(mask, k):
    s = mask.bit_count()
    return 2 * s > k or (2 * s == k and bool(mask & 1))


def verify_counting_and_uniform_inequalities():
    # D <= p^(11/5), and the two strict rational inequalities used to
    # establish q(3)*12^(1/300)<1, checked without floating-point arithmetic.
    assert 11 ** 5 < 3 * 9 ** 5
    assert Fraction(130, 119) ** 13 * Fraction(3, 4) ** 4 < 1
    binomial = sum(Fraction(comb(300, j), 119 ** j) for j in range(7))
    assert binomial > 12
    assert Fraction(-3, 13) + Fraction(7, 300) < 0
    # Sharper balanced-Chernoff exponent delta_* > 1/238.  These are
    # exact rational checks, not floating point estimates.
    assert 3 ** 227 > 11 ** 104  # 104/331 < log(3)/log(33)
    r = Fraction(98961, 100000)
    assert Fraction(993, 908) ** 331 * Fraction(227, 312) ** 104 < r ** 331
    assert sum(Fraction(comb(238, j) * 1039 ** j, 98961 ** j)
               for j in range(10)) > 12
    assert Fraction(243, 256) > Fraction(49, 50) ** 3
    assert 12 * 49 ** 100 > 50 ** 100  # delta_* < 1/100
    # Exact rational audit of the explicit constant <257.
    assert sum(Fraction(1, factorial(j)) for j in range(6)) == Fraction(163, 60)
    assert 2 * (Fraction(1, 3) + Fraction(1, 81) + Fraction(1, 1215)) == Fraction(842, 1215)
    assert sum(Fraction(7, 10) ** j / factorial(j) for j in range(4)) > 2
    assert Fraction(3, 2) + Fraction(476 * 36450 * 9520, 68623 * 9443) < 257
    for p in (3, 4, 5, 6, 7, 9, 11, 101):
        g, D = p * (p + 1), p * (p + 1) - 1
        assert D ** 5 < p ** 11 and p ** 3 >= g
        for k in range(1, 21):
            n = g ** k
            h = sum(comb(k, m) * p ** (2 * k - m)
                    for m in range(k + 1) if 13 * m > 4 * k)
            sum_d = p ** k * sum(comb(k, m) * D ** m
                                  for m in range(k + 1) if 13 * m <= 4 * k)
            assert h ** 300 <= n ** 299
            assert sum_d ** 195 <= n ** 194
            # The optimal cutoff theta_* has an exact integer test:
            # m/k <= theta_* iff 3^(k-m) >= 11^m.
            good = lambda m: 3 ** (k - m) >= 11 ** m
            h_opt = sum(comb(k, m) * p ** (2 * k - m)
                        for m in range(k + 1) if not good(m))
            sd_opt = p ** k * sum(comb(k, m) * D ** m
                                   for m in range(k + 1) if good(m))
            assert h_opt ** 238 <= n ** 237
            assert sd_opt ** 238 <= n ** 237
            # Independent majority family and exact stratification-restricted
            # edge-count lower bound; it is NOT an unrestricted lower bound.
            a = sum(p ** (k + S.bit_count()) for S in range(1 << k)
                    if majority(S, k)) if k <= 12 else alpha(p, k)
            assert a == alpha(p, k)
            if k <= 12:
                restricted = Fraction(0)
                for S in range(1 << k):
                    if not majority(S, k):
                        continue
                    s = S.bit_count()
                    complement = ((1 << k) - 1) ^ S
                    T = complement
                    while True:
                        t, r = T.bit_count(), k - s - T.bit_count()
                        e = p ** (3 * k - 2 * r) * (p - 1) ** r
                        small = p ** (k + min(s, t))
                        restricted += Fraction(e, 2 * small)
                        if T == 0:
                            break
                        T = (T - 1) & complement
                closed = Fraction(sum(p ** (2 * S.bit_count()) *
                                      (2 * p - 1) ** (k - S.bit_count())
                                      for S in range(1 << k) if majority(S, k)), 2)
                assert restricted == closed
                assert 4 * restricted >= (p * p + 2 * p - 1) ** k
    # A maximum-degree core P also maximizes the entire single-set
    # odd-incidence certificate: for a given size, choose the highest degrees.
    for p, k in ((3, 1), (3, 2), (3, 3), (3, 4), (5, 1), (5, 2), (7, 2)):
        n, u, D, a = (p * (p + 1)) ** k, p ** k, p * (p + 1) - 1, alpha(p, k)
        v = 2 * a - n
        assert v >= 0
        top = u * (D ** k - 1) - v
        pref = size = 0
        for s in range(k + 1):
            amount = comb(k, s) * p ** (k + s)
            degree = D ** (k - s) * p ** s
            for _ in range(amount):
                pref += degree - 1
                size += 1
                assert (pref - v) * u <= top * size
        assert size == n
    print('majority, sharp Chernoff, twin and restricted-orbit inequalities: '
          'exact integer/rational checks passed')


def two_regular_cycle(edges, n):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    assert all(len(z) == 2 for z in adj)
    seq, prev, v = [0], -1, 0
    while True:
        nxt = min(adj[v] - {prev})
        if nxt == 0:
            break
        assert nxt not in seq
        seq.append(nxt)
        prev, v = v, nxt
    assert len(seq) == n
    return seq


def walecki_odd(n):
    if n == 1:
        return []
    m, mod = (n - 1) // 2, n - 1
    base = [x for i in range(m) for x in (i, mod - 1 - i)]
    return [[n - 1] + [(x + shift) % mod for x in base] for shift in range(m)]


def verify_four_regular_cayley():
    for p in (3, 5, 7, 9, 11):
        n = p * p
        def v(x, y):
            return (x % p) * p + (y % p)
        all_edges, red = set(), set()
        for x, y in product(range(p), repeat=2):
            horizontal = tuple(sorted((v(x, y), v(x + 1, y))))
            vertical = tuple(sorted((v(x, y), v(x, y + 1))))
            all_edges.update((horizontal, vertical))
            if x != (y - 1) % p:
                red.add(horizontal)
            if x == y:
                red.add(vertical)
        torus = [two_regular_cycle(red, n),
                 two_regular_cycle(all_edges - red, n)]
        cs = []
        for c1 in walecki_odd(p):
            for c2 in walecki_odd(p):
                for c in torus:
                    out = []
                    for z in c:
                        x, y = divmod(z, p)
                        out.append(c1[(x + y) % p] * p + c2[(x - y) % p])
                    cs.append(out)
        expected = {edge_id(a, b, n) for a, b in combinations(range(n), 2)
                    if a // p != b // p and a % p != b % p}
        assert len(cs) == (p - 1) ** 2 // 2
        check_explicit_partition(expected, n, cs, [])
    print('4-regular torus factors: odd p=3,5,7,9,11 Hamilton partitions checked')


def verify_reversible_spectrum():
    for p in (3, 5, 7, 9):
        g, D = p * (p + 1), p * (p + 1) - 1
        nbr = [list(range(p)) if x >= p else [y for y in range(g) if y != x]
               for x in range(g)]
        basis = [([1] * g, Fraction(1)),
                 ([-p * p] * p + [D] * (p * p), Fraction(-p * p, D))]
        for i in range(1, p):
            f = [0] * g
            f[0], f[i] = -1, 1
            basis.append((f, Fraction(-1, D)))
        for i in range(p + 1, g):
            f = [0] * g
            f[p], f[i] = -1, 1
            basis.append((f, Fraction(0)))
        assert len(basis) == g
        for f, lam in basis:
            for v in range(g):
                assert Fraction(sum(f[w] for w in nbr[v]), len(nbr[v])) == lam * f[v]
        assert Fraction(p - 1, D) == 1 - Fraction(p * p, D)
        assert p * p < D
    print('seed reversible spectrum and absolute gap: exact rational checks passed')


def main():
    large = '--large' in sys.argv
    assert all(x == '--large' for x in sys.argv[1:])
    verify_counting_and_uniform_inequalities()
    verify_four_regular_cayley()
    verify_reversible_spectrum()
    for p, k in ((3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (5, 1), (7, 1)):
        verify_twin_construction(p, k)
    assert lower(3, 2) == 164
    assert lower(3, 3) == 2101
    assert lower(3, 4) == 24728
    assert lower(5, 2) == 1158
    assert lower(7, 2) == 4232
    verify_certificate('F3Tensor3.json.gz', 3, 3, 1458, 643, True)
    verify_certificate('F5Tensor2.json.gz', 5, 2, 750, 408, True)
    verify_certificate('F7Tensor2.json.gz', 7, 2, 2744, 1488, True)
    if large:
        verify_certificate('F3Tensor4.json.gz', 3, 4, 17496, 9600, False)
    print('All checks passed.  Finite checks do not replace the infinite proof.')


if __name__ == '__main__':
    main()
