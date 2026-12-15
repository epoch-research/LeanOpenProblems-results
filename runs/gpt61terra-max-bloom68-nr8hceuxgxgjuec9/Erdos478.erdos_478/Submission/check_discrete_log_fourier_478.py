#!/usr/bin/env python3
"""Finite checks for DiscreteLogFourier478.md; not a proof of asymptotics."""

import itertools
import math
from collections import Counter
from fractions import Fraction

import numpy as np
import sympy as sp


def factorial_log_word(p):
    """Logs modulo p-1 of 0!,..., (p-1)!, for one primitive root."""
    m = p - 1
    g = int(sp.primitive_root(p))
    logs = [0] * p
    v = 1
    for e in range(m):
        logs[v] = e
        v = (v * g) % p
    out, v = [0], 1
    for n in range(1, p):
        v = v * n % p
        out.append(logs[v])
    return out


def delta_logs(values, p, shifts):
    m = p - 1
    vals = values[:]
    for h in shifts:
        vals = [(vals[(x + h) % p] - vals[x]) % m for x in range(p)]
    return vals


def arc_check(p, shifts):
    """Check the exact adjacent ratio and the sharper degree bound per arc."""
    k, m = len(shifts), p - 1
    logs = factorial_log_word(p)
    b = delta_logs(logs, p, shifts)
    g = int(sp.primitive_root(p))
    scalars = [pow(g, e, p) for e in b]
    subset_sums = [
        sum(h for i, h in enumerate(shifts) if (mask >> i) & 1) % p
        for mask in range(1 << k)
    ]
    cuts = sorted({(-1 - a) % p for a in subset_sums})
    for x in range(p):
        if x in cuts:
            continue
        num = den = 1
        for mask, a in enumerate(subset_sums):
            z = (x + 1 + a) % p
            if (k - mask.bit_count()) % 2 == 0:
                num = num * z % p
            else:
                den = den * z % p
        lhs = scalars[(x + 1) % p] * pow(scalars[x], -1, p) % p
        assert lhs == num * pow(den, -1, p) % p

    arcs = []
    for i, cut in enumerate(cuts):
        nxt = cuts[(i + 1) % len(cuts)]
        size = (nxt - cut) % p or p
        arcs.append([(cut + 1 + z) % p for z in range(size)])
    assert sum(map(len, arcs)) == p
    q = 1 << (k - 1)
    for arc in arcs:
        for d in range(1, len(arc)):
            collisions = sum(b[x] == b[y] for x, y in zip(arc, arc[d:]))
            assert collisions <= q * d - k, (p, shifts, d, collisions)
    return sum(c * c for c in Counter(b).values())


def test_formal_leading_terms():
    x = sp.symbols("x")
    for k in range(1, 5):
        hs = [1, 3, 6, 9][:k]
        q = 1 << (k - 1)
        for d in (1, 2, 3):
            num = den = sp.Integer(1)
            for r in range(d):
                for mask in range(1 << k):
                    factor = x + 1 + r + sum(
                        h for i, h in enumerate(hs) if (mask >> i) & 1
                    )
                    if (k - mask.bit_count()) % 2 == 0:
                        num *= factor
                    else:
                        den *= factor
            poly = sp.Poly(num - den, x)
            assert poly.degree() == q * d - k
            assert poly.LC() == d * (-1) ** (k + 1) * math.factorial(k - 1) * math.prod(hs)
    print("formal degree and leading coefficients: k<=4, gaps<=3 passed")


def test_unit_derivative(p):
    logs = factorial_log_word(p)
    m = p - 1
    n = np.arange(p)
    for exponent in range(1, m):
        a = np.exp(2j * np.pi * exponent * np.array(logs) / m)
        u = a[(n + 1) % p] * np.conjugate(a)
        sgn = (-1) ** exponent
        for h in range(1, p):
            corr = np.sum(u[(n + h) % p] * np.conjugate(u))
            # Compute chi(h) using the factorial-log helper's primitive root.
            g = int(sp.primitive_root(p))
            hlog = int(sp.discrete_log(p, h, g))
            chi = np.exp(2j * np.pi * exponent * hlog / m)
            assert abs(corr - (-1 + sgn * chi + np.conjugate(chi))) < 1e-8
        u2four = sum(abs(np.sum(u[(n + h) % p] * np.conjugate(u))) ** 2 for h in range(p)) / p ** 3
        c = 3 if (2 * exponent) % m else 3 + 2 * sgn
        assert abs(u2four - (p * p + c * m) / p ** 3) < 1e-10
    print("exact cyclic derivative correlations passed at p=", p)


def gowers_power(values, s):
    """Normalized U^s power, using the squared-Fourier identity at s=2."""
    p = len(values)
    if s == 2:
        return float(np.sum(np.abs(np.fft.fft(values) / p) ** 4))
    return float(np.mean([
        gowers_power(np.roll(values, -h) * np.conjugate(values), s - 1)
        for h in range(p)
    ]))


def test_short_direction(p):
    """Check cyclic endpoints and (6a) for all characters and directions."""
    logs = np.array(factorial_log_word(p))
    m = p - 1
    g = int(sp.primitive_root(p))
    log_table = {pow(g, e, p): e for e in range(m)}
    x = np.arange(p)
    for exponent in range(1, m):
        phase = np.exp(2j * np.pi * exponent * logs / m)
        for h in range(1, p):
            ell = min(h, p - h)
            u = np.roll(phase, -h) * np.conjugate(phase)
            for s in (2, 3):
                power = gowers_power(u, s)
                assert 1 / p - 1e-10 <= power <= 3 * 4 ** (s - 1) * ell ** 2 / p + 1e-10
            if h <= m // 2:
                poly = np.ones(p, dtype=np.int64)
                for j in range(1, h + 1):
                    poly = poly * (x + j) % p
                model = np.array([
                    0 if v == 0 else np.exp(2j * np.pi * exponent * log_table[int(v)] / m)
                    for v in poly
                ])
                assert np.count_nonzero(np.abs(u - model) > 1e-8) == h
    print("all-character short-direction Gowers bounds passed at p=", p)



def check_sine_bound(p):
    m = p - 1
    word = factorial_log_word(p)[1:]
    freq = Counter(word)
    e = sum(r * r for r in freq.values())
    for H in (1, 2, 3, min(7, m), max(1, round(math.pi * math.sqrt(m / 2))), m):
        upper = (m + H - 1) * (H + 1) / 4 * (
            1 + (2 * m - 1) * math.tan(math.pi / (2 * (H + 1))) ** 2
        )
        assert e <= upper + 1e-8, (p, H, e, upper)
        w = [math.sin(math.pi * (j + 1) / (H + 1)) for j in range(H)]
        if H <= 100:
            distance = sum(abs(i - j) * w[i] * w[j] for i in range(H) for j in range(H))
            exact = (H + 1) * math.cos(math.pi / (H + 1)) / (
                4 * math.sin(math.pi / (2 * (H + 1))) ** 2
            )
            assert abs(distance - exact) < 1e-8 * max(1, H ** 3)
    print("weighted finite collision bound passed at p=", p)


def high_energy_model(p, seed=478, alpha=0.0):
    """Wilson/gap-bound model with tunable support and high collision energy."""
    assert 0 <= alpha < 1
    m, t = p - 1, (p - 1) // 2
    limit = t - 2 - math.floor(alpha * t)
    q = int(sp.prevprime(math.isqrt(limit) + 1))
    length_filler = t - q * q - 2
    assert q >= 5 and length_filler >= 0
    orbits = []
    visited = set()
    for a in range(m):
        if a in visited:
            continue
        orbit = {a, (-a) % m, (a + t) % m, (t - a) % m}
        visited |= orbit
        if len(orbit) == 4:
            orbits.append(sorted(orbit))
    # Two same-parity filler positions may share an orbit, with values z,z+t;
    # their Wilson-reflected values are then the other two orbit elements.
    fillers = list(range(2 + q * q, t))
    groups = []
    for parity in (0, 1):
        positions = [n for n in fillers if n % 2 == parity]
        groups.extend(positions[i:i + 2] for i in range(0, len(positions), 2))
    K = 2 * q + len(groups)
    assert K <= len(orbits), (p, q, length_filler, K, len(orbits))
    rng = np.random.default_rng(seed)
    chosen = rng.choice(len(orbits), size=K, replace=False)
    labels = [orbits[i][int(rng.integers(4))] for i in chosen]
    S = [0] * (m + 1)
    S[0] = S[1] = 0
    for a in range(q):
        for b in range(q):
            S[2 + a * q + b] = labels[(a % 2) * q + (b + a * a) % q]
    for group, z in zip(groups, labels[2 * q:]):
        S[group[0]] = z
        if len(group) == 2:
            S[group[1]] = (z + t) % m
    S[t] = 0 if t % 2 else t // 2
    S[m] = t
    for n in range(1, t):
        S[m - n] = ((n + 1) * t - S[n]) % m
    assert all((S[n] + S[m - n] - (n + 1) * t) % m == 0 for n in range(m + 1))
    vals = np.array(S[1:])
    filler_values = [S[n] for n in fillers] + [S[m - n] for n in fillers]
    assert len(set(filler_values)) == 2 * length_filler
    for h in range(1, m):
        c_h = int(np.count_nonzero(vals[:-h] == vals[h:]))
        assert c_h <= h, (p, h, c_h)
    freq = Counter(S[1:])
    assert 2 * length_filler <= len(freq) <= 2 * length_filler + 6 * q + 4
    C2 = sum(v * (v - 1) // 2 for v in freq.values())
    assert C2 >= q * (q - 1) ** 2 // 4
    # Orbit-label difference energy controls two-pair cube coincidences.
    orbit_id = np.array([min(z, (-z) % m, (z + t) % m, (t - z) % m) for z in S])
    assert np.array_equal(orbit_id, orbit_id[(m - np.arange(p)) % p])
    D = np.array([np.count_nonzero(orbit_id == np.roll(orbit_id, -h))
                  for h in range(p)], dtype=np.int64)
    for h in range(1, p):
        if h not in (2, p - 2):
            assert D[h] <= 8 * q + 20, (p, alpha, h, D[h], q)
    assert D @ D <= 3 * p * p + p * (8 * q + 20) ** 2
    increments = [(S[i] - S[i - 1]) % m for i in range(1, m + 1)]
    diffs = [(increments[i + 1] - increments[i]) % m for i in range(m - 1)]
    assert len(set(increments)) < m and len(set(diffs)) < m - 1
    print("high-energy model", p, "alpha", round(alpha, 4), "q", q,
          "filler", length_filler, "support/m", round(len(freq) / m, 5),
          "C2", C2, "orbit gap energy/p^2", round((D @ D) / p ** 2, 4),
          "Costas fails: yes")
    return S


def model_ideal_gowers_example(p, seed=478, theta=0.5, force_fail=False):
    """Random quotient permutation; tune reflected matches via paired lifts."""
    assert 0 <= theta <= 1
    m, t = p - 1, (p - 1) // 2
    assert t % 2 == 0
    r = t // 2
    rng = np.random.default_rng(seed)
    forced = (1, 2, 3) if force_fail else ()
    assert not forced or r > 3
    remaining = [j for j in range(t) if j not in (0, r) and j not in forced]
    perm = list(forced) + list(rng.permutation(remaining))
    positions = {int(q): i for i, q in enumerate(perm, start=2)}
    S = [0] * (m + 1)
    S[1] = 0
    predicted_collisions = 1  # the fixed zero quotient
    for q in range(1, r):
        i, j = positions[q], positions[t - q]
        bi = 0 if q in forced else int(rng.integers(2))
        if i % 2 == j % 2:
            bj = bi ^ (i % 2) ^ int(rng.random() >= theta)
        else:
            bj = int(rng.integers(2))
        S[i] = q + t * bi
        S[j] = (t - q) + t * bj
        predicted_collisions += int((bi + bj - i) % 2 == 0)
        predicted_collisions += int((bi + bj - j) % 2 == 0)
    S[t] = (r + t * int(rng.integers(2))) % m
    S[m] = t
    for i in range(1, t):
        S[m - i] = ((i + 1) * t - S[i]) % m
    assert all((S[i] + S[m - i] - (i + 1) * t) % m == 0 for i in range(m + 1))
    vals = np.array(S[1:])
    assert len(set(S[1:t + 1])) == t
    assert len(set(S[t + 1:m + 1])) == t
    for h in range(1, m):
        assert np.count_nonzero(vals[:-h] == vals[h:]) <= h
    counts = Counter(S[1:])
    assert max(counts.values()) <= 2
    C2 = sum(v * (v - 1) // 2 for v in counts.values())
    assert C2 == predicted_collisions == m - len(counts)
    if force_fail:
        assert [S[i] - S[i - 1] for i in (2, 3, 4)] == [1, 1, 1]
    print("quotient model", p, "theta", round(theta, 4),
          "forced non-Costas", force_fail, "support/m", round(len(counts) / m, 5),
          "C2/m", round(C2 / m, 5), "max multiplicity", max(counts.values()))
    return S



def test_matching_expectation():
    """Enumerate perfect matchings behind the tunable collision model."""
    def matchings(vertices):
        if not vertices:
            yield []
            return
        first = vertices[0]
        for i in range(1, len(vertices)):
            for rest in matchings(vertices[1:i] + vertices[i + 1:]):
                yield [(first, vertices[i])] + rest

    for N in range(2, 6):
        same = [sum((a - b) % 2 == 0 for a, b in pairs)
                for pairs in matchings(list(range(2 * N)))]
        assert Fraction(sum(same), len(same)) == Fraction(N * (N - 1), 2 * N - 1)
    print("tunable quotient matching expectation passed for N<=5")


def test_binary_cube_geometry():
    """Four distinct cube vertices are independent or a parallelogram."""
    def rank_mod(rows, p):
        mat = [list(row) for row in rows]
        rank = 0
        for column in range(len(mat[0])):
            pivot = next((j for j in range(rank, len(mat)) if mat[j][column] % p), None)
            if pivot is None:
                continue
            mat[rank], mat[pivot] = mat[pivot], mat[rank]
            inv = pow(mat[rank][column] % p, -1, p)
            mat[rank] = [(v * inv) % p for v in mat[rank]]
            for j in range(len(mat)):
                if j != rank:
                    factor = mat[j][column] % p
                    mat[j] = [(a - factor * b) % p for a, b in zip(mat[j], mat[rank])]
            rank += 1
            if rank == len(mat):
                break
        return rank

    for s in (3, 4, 5):
        vertices = list(itertools.product((0, 1), repeat=s))
        for p in (3, 5):
            for v in itertools.combinations(vertices, 4):
                rank = rank_mod([(1,) + z for z in v], p)
                assert rank >= 3
                if rank == 3:
                    assert any(all((v[a][j] + v[b][j] - v[c][j] - v[d][j]) % p == 0
                                   for j in range(s))
                               for a, b, c, d in ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)))
    print("binary-cube four-vertex geometry passed for s<=5, p=3,5")


def gowers_average_by_energy(p, s, word=None):
    m = p - 1
    a = np.array(factorial_log_word(p) if word is None else word, dtype=np.int64)
    index = np.arange(p, dtype=np.int64)
    total = 0
    def visit(vals, remaining):
        nonlocal total
        if not remaining:
            c = np.bincount(vals, minlength=m)
            total += int(c @ c)
            return
        for h in range(p):
            visit((vals[(index + h) % p] - vals) % m, remaining - 1)
    visit(a, s - 1)
    all_char_mean = total / p ** (s + 1)
    return (m * all_char_mean - 1) / (m - 1)


def test_wilson_and_parseval(p):
    m = p - 1
    logs = factorial_log_word(p)
    counts = np.bincount(logs[1:], minlength=m)
    c2 = sum(int(v) * (int(v) - 1) // 2 for v in counts)
    spectrum = m * np.fft.ifft(counts)
    assert abs(sum(abs(z) ** 2 for z in spectrum[1:]) - 2 * m * c2) < 1e-7 * m * m
    for exponent in range(2, m, 2):
        a = np.exp(2j * np.pi * exponent * np.array(logs) / m)
        assert np.max(np.abs(a[np.array([(-1 - x) % p for x in range(p)])] - np.conjugate(a))) < 1e-8
        hat = np.fft.fft(a)
        for h in range(p):
            assert abs(np.conjugate(hat[h]) - np.exp(-2j * np.pi * h / p) * hat[h]) < 1e-8
    print("Wilson-Fourier reflection and collision Parseval passed at p=", p)


def test_target_variance():
    for p, H in ((101, 7), (1009, 11), (10007, 19)):
        hs = list(sp.primerange(3, H + 1))
        index = np.arange(p, dtype=np.int64)
        R = np.zeros(p, dtype=np.int64)
        fibres = []
        for h in hs:
            values = np.ones(p, dtype=np.int64)
            for j in range(1, h + 1):
                values = values * (index + j) % p
            counts = np.bincount(values, minlength=p)
            fibres.append(counts)
            R += counts
        mu = sum((p - h) / (p - 1) for h in hs)
        var = float(np.sum((R[1:] - mu) ** 2))
        variance_by_pairs = sum(
            int(f[1:] @ g[1:]) - (p - hs[i]) * (p - hs[j]) / (p - 1)
            for i, f in enumerate(fibres) for j, g in enumerate(fibres)
        )
        assert abs(var - variance_by_pairs) < 1e-6
        assert abs(var - len(hs) * p) < len(hs) ** 2 * H ** 2 * math.sqrt(p)
        print("prime-gap variance", p, H, "variance/(Lp)", round(var / (len(hs) * p), 5))


def test_prime_gap_target():
    p = 4337
    for d in (3, 5):
        roots = []
        for n in range(1, p - d):
            x = 1
            for j in range(1, d + 1):
                x = x * (n + j) % p
            if x == 1:
                roots.append(n)
        assert len(roots) == d
        print("prime", p, "gap", d, "roots", roots)


def test_direct_large_prime():
    """Direct occupancy count, an illustration rather than an asymptotic test."""
    p = 1_000_003
    assert sp.isprime(p)
    counts = np.zeros(p, dtype=np.int32)
    value = 1
    for n in range(1, p):
        value = value * n % p
        counts[value] += 1
    support = int(np.count_nonzero(counts))
    wide = counts.astype(np.int64)
    c2 = int(np.sum(wide * (wide - 1) // 2))
    assert (support, c2) == (632_283, 500_145)
    print("direct factorial count", p, "support", support, "C2", c2,
          "support/p", round(support / p, 7), "C2/p", round(c2 / p, 7))


def main():
    test_formal_leading_terms()
    for p in (5, 7, 11, 17, 23, 31):
        check_sine_bound(p)
    for p in (5, 7, 11, 17):
        test_unit_derivative(p)
        test_short_direction(p)
        for k in (1, 2, 3):
            directions = list(itertools.product(range(1, p), repeat=k))
            rng = np.random.default_rng(p * 10 + k)
            if len(directions) > 300:
                directions = [directions[i] for i in rng.choice(len(directions), size=300, replace=False)]
            for hs in directions:
                arc_check(p, hs)
    print("higher derivatives, cyclic cuts and root bounds: passed")
    test_matching_expectation()
    test_binary_cube_geometry()
    high = high_energy_model(1009)
    high_energy_model(10007)
    target_high = high_energy_model(1009, alpha=1 - 1 / math.e)
    high_energy_model(10007, alpha=1 - 1 / math.e)
    sparse = model_ideal_gowers_example(1009)
    tuned = model_ideal_gowers_example(1009, theta=4 / math.e - 0.5, force_fail=True)
    model_ideal_gowers_example(10009, theta=4 / math.e - 0.5, force_fail=True)
    for name, word in (("high-energy", high), ("high-energy-target", target_high),
                       ("quotient-permutation", sparse), ("quotient-target", tuned)):
        z = np.exp(2j * np.pi * np.arange(1, 1008)[:, None] * np.array(word)[None, :] / 1008)
        max_fourier = float(np.max(np.abs(np.fft.fft(z, axis=1))))
        print(name, "max full additive-time Fourier", round(max_fourier, 4),
              "mean U2^4", round(gowers_average_by_energy(1009, 2, word), 7))
    test_wilson_and_parseval(31)
    test_wilson_and_parseval(101)
    test_target_variance()
    test_prime_gap_target()
    test_direct_large_prime()
    for p in (31, 61, 101):
        for s in (2, 3):
            v = gowers_average_by_energy(p, s)
            print("actual", p, "U", s, "average power", f"{v:.9g}", "p times", f"{p*v:.6g}")
    print("All finite checks passed; these do not prove asymptotic statements.")


if __name__ == "__main__":
    main()
