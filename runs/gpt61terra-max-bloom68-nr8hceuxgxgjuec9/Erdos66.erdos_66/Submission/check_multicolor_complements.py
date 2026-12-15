#!/usr/bin/env python3
"""Exact finite checks for MultiColorComplementaryDigits.md.

All convolutions below count ordered pairs.  Numpy is used only for exact
integer enumeration/bincount, never FFT.  The computations illustrate the
proved finite identities; they are not proofs of asymptotic statements.
"""
from __future__ import annotations

from itertools import combinations, product
from math import ceil, prod
import random

import numpy as np


def line_digits(q: int, k: int, seed: int):
    rng = random.Random(seed)
    slopes = list(range(k))
    intercepts = [rng.randrange(q) for _ in slopes]
    x = np.arange(q, dtype=np.int64)
    lines = np.array([x + q * ((s * x + b) % q)
                      for s, b in zip(slopes, intercepts)], dtype=np.int64)
    return slopes, intercepts, lines


def cyclic_convolution_indices(a, b, modulus):
    a = np.asarray(a, dtype=np.int64)
    b = np.asarray(b, dtype=np.int64)
    sums = ((a[:, None] + b[None, :]) % modulus).ravel()
    return np.bincount(sums, minlength=modulus)


def ordinary_convolution_indices(a, b, maxsum):
    a = np.asarray(a, dtype=np.int64)
    b = np.asarray(b, dtype=np.int64)
    return np.bincount((a[:, None] + b[None, :]).ravel(), minlength=maxsum + 1)


def check_lines(q: int, k: int, seed: int):
    slopes, intercepts, lines = line_digits(q, k, seed)
    m = q * q
    points = lines.ravel()
    multiplicity = np.bincount(points, minlength=m)
    union = np.flatnonzero(multiplicity)
    labeled = cyclic_convolution_indices(points, points, m)
    boolean = cyclic_convolution_indices(union, union, m)
    self_sum = np.zeros(m, dtype=np.int64)
    t = np.arange(m, dtype=np.int64)
    u, v = t % q, t // q
    for i in range(k):
        direct = cyclic_convolution_indices(lines[i], lines[i], m)
        s, b = slopes[i], intercepts[i]
        formula = ((u + 1) * (((2 * b + s * u) % q) == v)
                   + (q - u - 1) * (((2 * b + s * u + 1) % q) == v))
        assert np.array_equal(direct, formula)
        self_sum += direct
    cross = labeled - self_sum
    assert np.all(cross >= 0)
    max_cross = 0
    for i, j in combinations(range(k), 2):
        cij = cyclic_convolution_indices(lines[i], lines[j], m)
        assert int(cij.sum()) == q * q
        assert int(cij.max()) <= 2
        max_cross = max(max_cross, int(cij.max()))
    intersections = []
    for i, j in combinations(range(k), 2):
        x = ((intercepts[j] - intercepts[i])
             * pow((slopes[i] - slopes[j]) % q, -1, q)) % q
        y = (slopes[i] * x + intercepts[i]) % q

        p = x + q * y
        assert p in lines[i] and p in lines[j]
        intersections.append(p)
    u_overlap = cyclic_convolution_indices(intersections, points, m)
    assert np.all(labeled >= boolean)
    assert np.all(labeled - boolean <= 2 * u_overlap)
    assert len(union) >= k * q - k * (k - 1) // 2
    active = np.zeros(m, dtype=np.int64)
    for line in lines:
        active += cyclic_convolution_indices(line, line, m) > 0
    assert int(self_sum.max()) <= q * int(active.max())
    assert int(cross.sum()) == k * (k - 1) * m
    print(f"lines q={q} k={k}: |D|={len(union)}; "
          f"Q_D in [{boolean.min()},{boolean.max()}], "
          f"target={k*(k-1)}, max |Q-target|={np.max(np.abs(boolean-k*(k-1)))}; "
          f"max concurrency={multiplicity.max()}, self-active={active.max()}, "
          f"max cross-pair={max_cross}")


def check_dense_expectation(q: int, k: int, permutation_seed=None):
    """Exhaustively verify joint probabilities for an arbitrary encoding.

    q=4 uses F_4 with t^2+t+1; q=5 uses the prime field.
    """
    assert (q, k) in [(4, 3), (5, 3)]
    m = q * q
    encode = list(range(m))
    if permutation_seed is not None:
        random.Random(permutation_seed).shuffle(encode)
    decode = [0] * m
    for point, digit in enumerate(encode):
        decode[digit] = point

    def mul(a, b):
        if q == 5:
            return a * b % q
        result = 0
        while b:
            if b & 1:
                result ^= a
            a <<= 1
            if a & 4:
                a ^= 0b111
            b >>= 1
        return result

    def add(a, b):
        return (a + b) % q if q == 5 else a ^ b

    def minus(a, b):
        return (a - b) % q if q == 5 else a ^ b

    def line(s, b):
        return [encode[x + q * add(mul(s, x), b)] for x in range(q)]

    sum_q = np.zeros(m, dtype=np.int64)
    sum_self = np.zeros(m, dtype=np.int64)
    for offsets in product(range(q), repeat=k):
        lines = [line(s, b) for s, b in enumerate(offsets)]
        union = sorted(set().union(*map(set, lines)))
        sum_q += cyclic_convolution_indices(union, union, m)
        for digit_line in lines:
            sum_self += cyclic_convolution_indices(digit_line, digit_line, m)
    denom = q ** k
    for t in range(m):
        expected_num = 0
        for z in range(m):
            other = (t - z) % m
            if z == other:
                expected_num += denom - (q - 1) ** k
                continue
            point, point2 = decode[z], decode[other]
            x, y = point % q, point // q
            x2, y2 = point2 % q, point2 // q
            common = sum(minus(y, mul(s, x)) == minus(y2, mul(s, x2))
                         for s in range(k))
            assert common in (0, 1)
            expected_num += (denom - 2 * (q - 1) ** k
                             + (q - 1) ** common * (q - 2) ** (k - common))
        assert sum_q[t] == expected_num
        delta_num = denom - (q - 1) ** k
        # Multiply by denom^2 to avoid floating-point probability arithmetic.
        assert abs(int(sum_q[t]) * denom - m * delta_num ** 2) <= (k + q + 2) * denom ** 2
        assert int(sum_self[t]) <= (q + 2) * denom
    encoding = 'natural' if permutation_seed is None else f'permuted-{permutation_seed}'
    print(f"dense Boolean expectation: F_{q}, k={k}, {encoding} encoding, "
          f"all {denom} intercept tuples and all {m} cyclic targets checked")


def check_colored_recurrence():
    q, k = 7, 3
    m = q * q
    _, _, lines = line_digits(q, k, 61)
    used = set()
    fibers = []
    for line in lines:
        fiber = sorted(set(map(int, line)) - used)
        used.update(map(int, line))
        fibers.append(fiber)
    macros = [{0, 2, 3, 6}, {0, 1, 4, 6}, {1, 2, 5, 7}]
    A = sorted({m * a + d for i in range(k) for a in macros[i] for d in fibers[i]})
    assert len(A) == sum(len(macros[i]) * len(fibers[i]) for i in range(k))
    max_a = max(A)
    actual = ordinary_convolution_indices(A, A, 2 * max_a)
    for macro in range((2 * max_a) // m + 1):
        for t in range(m):
            n = macro * m + t
            if n > 2 * max_a:
                break
            value = 0
            for i in range(k):
                for j in range(k):
                    local = ordinary_convolution_indices(fibers[i], fibers[j], 2 * m - 2)
                    local_low = int(local[t])
                    local_high = int(local[t + m]) if t + m < len(local) else 0
                    r0 = sum(a + b == macro for a in macros[i] for b in macros[j])
                    r1 = sum(a + b == macro - 1 for a in macros[i] for b in macros[j])
                    value += local_low * r0 + local_high * r1
            assert value == actual[n], (macro, t, value, actual[n])
    print(f"colored carry recurrence: all {2*max_a+1} integer targets checked")


def check_two_target_dependency():
    """Exact vertex/edge dependence bookkeeping for two different sums."""
    from fractions import Fraction

    n, m, denominator = 8, 11, 16
    numerators = [2, 3, 2, 4, 1, 2, 3, 1, 2, 4, 1, 2]
    p = [Fraction(x, denominator) for x in numerators]
    edges_n = [(x, n - x) for x in range(n + 1) if x < n - x]
    edges_m = [(x, m - x) for x in range(m + 1) if x < m - x]
    edges = edges_n + edges_m
    b1 = sum((p[a] * p[b]) * (p[c] * p[d])
             for a, b in edges for c, d in edges
             if {a, b} & {c, d})
    b2 = sum(prod(p[x] for x in sorted({a, b, c, d}))
             for a, b in edges for c, d in edges
             if (a, b) != (c, d) and {a, b} & {c, d})
    shared_vertex_sum = sum(p[i] * p[n - i] * p[m - i]
                            for i in range(n + 1)
                            if i != n - i and i != m - i)
    assert b2 == 2 * shared_vertex_sum

    total = denominator ** len(p)
    first = second = both = mass = 0
    for bits in range(1 << len(p)):
        weight = 1
        for i, pi in enumerate(numerators):
            weight *= pi if (bits >> i) & 1 else denominator - pi
        sn = sum(((bits >> a) & 1) * ((bits >> b) & 1) for a, b in edges_n)
        sm = sum(((bits >> a) & 1) * ((bits >> b) & 1) for a, b in edges_m)
        mass += weight
        first += weight * (sn == 0)
        second += weight * (sm == 0)
        both += weight * (sn == 0 and sm == 0)
    assert mass == total
    covariance = abs(Fraction(both, total) - Fraction(first * second, total * total))
    interpolation_bound = sum(p[i] * (1 - p[i]) * p[n - i] * p[m - i]
                              for i in range(n + 1)
                              if i != n - i and i != m - i)
    assert covariance <= interpolation_bound <= b2
    assert covariance <= 6 * (b1 + b2)
    print(f"two-target covariance/dependency: {len(edges)} edges, "
          f"all {1 << len(p)} vertex states checked")


def check_dyadic_obstruction():
    total = 0
    for T in range(1, 7):
        for bits in range(1 << (2 * T + 1)):
            rs = []
            for n in range(T, 2 * T + 1):
                rs.append(sum(((bits >> a) & 1) * ((bits >> (n - a)) & 1)
                              for a in range(n + 1)))
            assert not (rs[0] > 0 and len(set(rs)) == 1)
            total += 1
    print(f"dyadic parity obstruction: {total} Boolean prefixes checked")


def digit_words(q, r):
    return list(product(range(q), repeat=r))


def check_coupled_bad():
    for r in range(1, 7):
        n = 25 ** r - 1
        A = set()
        counts = [0, 0, 0]
        for word in digit_words(5, r):
            total = sum(word) % 3
            counts[total] += 1
            if total in (0, 1):
                A.add(sum(6 * x * 25 ** j for j, x in enumerate(word)))
        predicted = sum(counts[a] for a in (0, 1) if (4 * r - a) % 3 in (0, 1))
        direct = sum((n - a) in A for a in A)
        assert direct == predicted
        # 2 + 2 omega + omega^2 has modulus 1, so each residue differs
        # from 5^r/3 by at most 2/3.
        assert all(abs(3 * a - 5 ** r) <= 2 for a in counts)
        expected_multiplier = 2 if r % 3 == 1 else 1
        assert abs(3 * direct - expected_multiplier * 5 ** r) <= 4
        if r == 6:
            print(f"coupled base-25 branch: r={r}, n={n}, ordered r_A(n)={direct}, "
                  f"density among words={len(A)}/{5**r}")


def check_dense_mixed_characteristic():
    """Check the >1/2-density carry argument with different characteristics."""
    primes = [2, 3, 5, 7]
    slopes = [1, 2, 4, 3]
    intercepts = [1, 2, 1, 4]
    coords = list(product(*(range(p) for p in primes)))
    words = [x for x in coords if sum(x) % 3 != 2]
    P = len(coords)
    assert 2 * len(words) > P
    block_m = 1
    encoded = []
    for word in words:
        scale = 1
        value = 0
        for p, s, b, x in zip(primes, slopes, intercepts, word):
            value += (x + p * ((s * x + b) % p)) * scale
            scale *= p * p
        encoded.append(value)
        block_m = scale
    h = []
    m_minus_w = 0
    for p, s, b in zip(primes, slopes, intercepts):
        # The coordinate x is active; y is active precisely when s != 0.
        active = [True, s % p != 0]
        best = None
        for candidate in range(p):
            group_target = [candidate, (2 * b + s * candidate) % p]
            w = sum(on and v == p - 1 for on, v in zip(active, group_target))
            m = sum(active)
            if best is None or w > best[1]:
                best = (candidate, w, m)
        candidate, w, m = best
        if p == 2:
            assert 1 - m + w >= 1 / 8
        else:
            assert m - w <= 2 * (1 - 1 / p) + 1e-12
        h.append(candidate)
        m_minus_w += m - w
    pairs = []
    for i, x in enumerate(words):
        for j, y in enumerate(words):
            if all((x[t] + y[t]) % primes[t] == h[t] for t in range(len(primes))):
                pairs.append(encoded[i] + encoded[j])
    assert len(pairs) >= 2 * len(words) - P
    _, frequencies = np.unique(pairs, return_counts=True)
    assert len(frequencies) <= 2 ** m_minus_w
    theoretical = (2 * len(words) / P - 1) * P ** (1 / 8)
    assert int(frequencies.max()) + 1e-12 >= theoretical
    assert max(pairs) < 2 * block_m
    print(f"dense mixed-prime product: P={P}, |B|={len(words)}, "
          f"group pairs={len(pairs)}, distinct ordinary sums={len(frequencies)}, "
          f"largest ordinary count={frequencies.max()}")


def check_affine_product_coupled_mask():
    q, r = 7, 4
    base = q * q
    words = [w for w in digit_words(q, r) if sum(w) % 3 != 2]
    x = np.array(words, dtype=np.int64)
    slopes = [1, 2, 3, 4]
    intercepts = [0, 1, 2, 3]
    encoded = np.zeros(len(words), dtype=np.int64)
    for j in range(r):
        encoded += (x[:, j] + q * ((slopes[j] * x[:, j] + intercepts[j]) % q)) * base ** j
    group = np.zeros((len(words), len(words)), dtype=np.int64)
    for j in range(r):
        group += ((x[:, j, None] + x[None, :, j]) % q) * q ** j
    hist = np.bincount(group.ravel(), minlength=q ** r)
    z = int(hist.argmax())
    assert hist[z] >= ceil(len(words) ** 2 / (q ** r))
    pair_sums = (encoded[:, None] + encoded[None, :])[group == z]
    _, ordinary_counts = np.unique(pair_sums, return_counts=True)
    assert len(ordinary_counts) <= 4 ** r
    assert int(ordinary_counts.max()) >= ceil(int(hist[z]) / (4 ** r))
    print(f"coupled affine product: q={q}, r={r}, |B|={len(words)}/{q**r}, "
          f"group target count={hist[z]}, ordinary carry values={len(ordinary_counts)}, "
          f"largest ordinary count={ordinary_counts.max()}")


def check_nonfield_subspace_mask():
    """Coupled mask on two affine half-dimensional non-field-line planes."""
    specs = [
        # Both graph maps are nonzero and singular, so neither is multiplication
        # by a field element under any field basis on the projected coordinates.
        (2, 3, [[1, 0, 0], [0, 1, 0], [0, 0, 1],
                [1, 0, 0], [0, 1, 0], [1, 0, 0]], [1, 0, 1, 1, 1, 0]),
        (3, 2, [[1, 0], [0, 1], [1, 0], [0, 0]], [2, 1, 1, 2]),
    ]
    components = []
    total_m_minus_w = 0
    for p, d, matrix, offset in specs:
        coeffs = list(product(range(p), repeat=d))
        linear = [tuple(sum(a * b for a, b in zip(row, v)) % p for row in matrix)
                  for v in coeffs]
        assert len(set(linear)) == p ** d
        points = [tuple((offset[i] + v[i]) % p for i in range(2 * d)) for v in linear]
        active = [any(row) for row in matrix]
        m = sum(active)
        targets = [tuple((2 * offset[i] + h[i]) % p for i in range(2 * d))
                   for h in linear]
        target = max(targets, key=lambda t: sum(active[i] and t[i] == p - 1
                                                 for i in range(2 * d)))
        w = sum(active[i] and target[i] == p - 1 for i in range(2 * d))
        if p == 2:
            assert d - m + w >= d / 8
        else:
            assert (p ** d) / (2 ** (m - w)) >= p ** (d / 8)
        total_m_minus_w += m - w
        components.append((p, d, coeffs, points, target))

    all_words = list(product(*(range(len(c[2])) for c in components)))
    def keep(word):
        score = sum((j + 1) * sum(components[j][2][idx])
                    for j, idx in enumerate(word))
        return score % 3 != 2
    words = [word for word in all_words if keep(word)]
    P = len(all_words)
    assert 2 * len(words) > P
    assert any(keep((a, c)) and keep((a, d)) and keep((b, c)) and not keep((b, d))
               for a in range(8) for b in range(8)
               for c in range(9) for d in range(9))

    def encode(word):
        place = 1
        value = 0
        for idx, (p, d, _, points, _) in zip(word, components):
            value += place * sum(digit * p ** i for i, digit in enumerate(points[idx]))
            place *= p ** (2 * d)
        return value

    encoded = {word: encode(word) for word in words}
    sums = []
    for x in words:
        for y in words:
            if all(all((points[x[j]][i] + points[y[j]][i]) % p == target[i]
                       for i in range(2 * d))
                   for j, (p, d, _, points, target) in enumerate(components)):
                sums.append(encoded[x] + encoded[y])
    assert len(sums) >= 2 * len(words) - P
    counts = np.bincount(sums)
    assert np.count_nonzero(counts) <= 2 ** total_m_minus_w
    assert int(counts.max()) >= ceil(len(sums) / (2 ** total_m_minus_w))
    assert int(counts.max()) >= (2 * len(words) / P - 1) * P ** (1 / 8)
    print(f"coupled non-field subspaces: P={P}, |B|={len(words)}, "
          f"group pairs={len(sums)}, largest ordinary count={counts.max()}")


def check_global_entangled_subspace():
    """A single non-product binary affine half-plane with a coupled mask."""
    d = 6
    identity = [[int(i == j) for j in range(d)] for i in range(d)]
    graph = [[1, 1, 0, 1, 0, 0], [0, 1, 1, 0, 1, 0],
             [1, 0, 1, 0, 0, 1], [1, 1, 1, 0, 1, 0],
             [0, 1, 0, 1, 1, 1], [1, 0, 1, 1, 1, 0]]
    assert graph[5] == [a ^ b for a, b in zip(graph[0], graph[1])]
    assert any(any(row[:3]) and any(row[3:]) for row in graph)
    matrix = identity + graph
    offset = [1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0]
    coeffs = list(product(range(2), repeat=d))
    linear = [tuple(sum(a * b for a, b in zip(row, v)) % 2 for row in matrix)
              for v in coeffs]
    assert len(set(linear)) == 2 ** d
    target = max(linear, key=sum)  # 2*offset=0 in F_2
    m = sum(any(row) for row in matrix)
    w = sum(target)
    assert d - m + w >= d / 8
    keep = lambda v: sum(v) % 3 != 2
    words = [v for v in coeffs if keep(v)]
    halves = list(product(range(2), repeat=3))
    assert any(keep(a + c) and keep(a + e) and keep(b + c) and not keep(b + e)
               for a in halves for b in halves for c in halves for e in halves)
    encoded = {}
    for v, h in zip(coeffs, linear):
        encoded[v] = sum(((offset[i] + h[i]) % 2) * 2 ** i for i in range(2 * d))
    z = sum(target[i] * 2 ** i for i in range(2 * d))
    sums = [encoded[x] + encoded[y] for x in words for y in words
            if encoded[x] ^ encoded[y] == z]
    P = 2 ** d
    assert len(sums) >= 2 * len(words) - P
    hist = np.bincount(sums)
    assert np.count_nonzero(hist) <= 2 ** (m - w)
    assert int(hist.max()) >= ceil(len(sums) / (2 ** (m - w)))
    assert int(hist.max()) >= (2 * len(words) / P - 1) * P ** (1 / 8)
    print(f"globally entangled binary plane: P={P}, |B|={len(words)}, "
          f"group pairs={len(sums)}, largest ordinary count={hist.max()}")


def check_window_stitching():
    """Two finite stages of the one-set, guarded-window construction."""
    stages = []
    G = set()
    for q, k, reference, seed in [(5, 2, 1000, 11), (7, 2, 300000, 13)]:
        _, _, lines = line_digits(q, k, seed)
        D = set(map(int, lines.ravel()))
        M = q * q
        a = reference // (10 * M)
        b = (9 * reference) // (10 * M)
        clusters = [{a * M + d for d in D}, {(a + 1) * M + d for d in D},
                    {b * M + d for d in D}]
        G.update(set().union(*clusters))
        start = (a + b + 1) * M
        hole = (a + b + 4) * M
        stages.append((M, D, start, hole))
    max_n = max(stage[3] for stage in stages)
    rng = random.Random(2027)
    import math
    A0 = {n for n in range(max_n + 1)
          if rng.random() < min(1.0, 0.35 * math.sqrt(math.log(n + 2) / (n + 1)))}
    removed = set()
    for M, D, start, hole in stages:
        for n in list(range(start, start + M)) + [hole]:
            for x in A0:
                y = n - x
                if y in A0:
                    removed.add(max(x, y))
            for g in G:
                x = n - g
                if x in A0:
                    removed.add(x)
    A = (A0 - removed) | G
    for M, D, start, hole in stages:
        cyclic = cyclic_convolution_indices(sorted(D), sorted(D), M)
        for t in range(M):
            n = start + t
            actual = sum((n - x) in A for x in A)
            assert actual == 2 * int(cyclic[t])
        assert sum((hole - x) in A for x in A) == 0
    print(f"guarded infinite-window recursion: {len(stages)} finite stages, "
          f"{sum(x[0] for x in stages)} exact targets and {len(stages)} holes checked")


def main():
    check_lines(67, 16, 113)
    check_lines(101, 20, 127)
    check_dense_expectation(4, 3)
    check_dense_expectation(4, 3, 204)
    check_dense_expectation(5, 3)
    check_dense_expectation(5, 3, 205)
    check_colored_recurrence()
    check_two_target_dependency()
    check_dyadic_obstruction()
    check_coupled_bad()
    check_dense_mixed_characteristic()
    check_affine_product_coupled_mask()
    check_nonfield_subspace_mask()
    check_global_entangled_subspace()
    check_window_stitching()
    print("all exact finite checks passed")


if __name__ == '__main__':
    main()
