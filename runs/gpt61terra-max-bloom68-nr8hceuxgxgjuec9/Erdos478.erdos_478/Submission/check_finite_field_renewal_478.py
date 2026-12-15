#!/usr/bin/env python3
"""Exact and numerical checks for FiniteFieldRenewal478.md.

The small-prime checks use exact integer/Fraction arithmetic except for
complex multiplicative characters.  The large-prime table is numerical
illustration, not evidence of an asymptotic proof.  No Spec file is touched.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import comb, cos, exp, isqrt, pi, sin, sqrt


def primes_through(n):
    return [p for p in range(3, n + 1, 2)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def factorials(p):
    f = [1]
    for i in range(1, p):
        f.append(f[-1] * i % p)
    return f


def data(p, L):
    q = p - 1
    f = factorials(p)
    last = [0] * p
    delta = [0] * (q + 1)
    local = [0] * (q + 1)
    sizes = [0] * (q + 1)
    s = 0
    for n in range(1, q + 1):
        old = last[f[n]]
        delta[n] = int(old == 0)
        local[n] = int(old == 0 or n - old > L)
        assert delta[n] <= local[n]
        s += delta[n]
        sizes[n] = s
        last[f[n]] = n
    return f, delta, local, sizes


def gap_counts(f):
    q = len(f) - 1
    where = defaultdict(list)
    for i in range(1, q + 1):
        where[f[i]].append(i)
    c = [0] * q
    for indices in where.values():
        for k, i in enumerate(indices):
            for j in indices[k + 1:]:
                c[j - i] += 1
    return c


def exact_basic(p):
    q = p - 1
    f = factorials(p)
    assert f[0] == 1 and f[q] == p - 1
    for n in range(q + 1):
        assert f[n] * f[q - n] % p == (1 if n % 2 else p - 1)
    odd, even = Counter(), Counter()
    for n in range(1, q + 1):
        (odd if n % 2 else even)[f[n]] += 1
    for a in range(1, p):
        inv = pow(a, -1, p)
        neg = (-a) % p
        minv = (-inv) % p
        assert odd[a] == odd[inv]
        assert even[a] + (a == 1) == even[minv] + (a == p - 1)
        assert odd[a] + even[a] + odd[neg] + even[neg] == (
            odd[inv] + even[inv] + odd[minv] + even[minv])
    c = gap_counts(f)
    for d in range(1, q):
        assert c[d] <= d
    assert sum(abs(q * c[d] - (q - d)) for d in range(1, q)) >= q * q // 4
    if p >= 5:
        legendre = 0 if p == 5 else (1 if pow(5, (p - 1) // 2, p) == 1 else -1)
        assert c[2] == 1 + legendre
    for L in range(min(6, q - 1) + 1):
        _, eps, local, sizes = data(p, L)
        E = sum(1 - local[n] for n in range(1, q + 1))
        assert E <= L * (L + 1) // 2
        assert sum(local[n] - eps[n] for n in range(1, q + 1)) == q - sizes[q] - E
        hazard_diff = Fraction()
        for n in range(1, q + 1):
            assert 1 == eps[n] + sum(eps[i] * (f[i] == f[n]) for i in range(1, n))
            local_size = len(set(f[max(1, n - L):n]))
            hazard = Fraction(eps[n], q - sizes[n - 1])
            local_hazard = Fraction(local[n], q - local_size)
            hazard_diff += abs(hazard - local_hazard)
        assert hazard_diff >= Fraction(q - sizes[q] - E, q)
    return c


def exact_renewal(p):
    q = p - 1
    t = Fraction(q - 1, q)
    L = min(4, q - 1)
    f, eps, local, sizes = data(p, L)
    e = [Fraction(0)] + [Fraction(1 - eps[n]) - Fraction(sizes[n - 1], q)
                         for n in range(1, q + 1)]
    D = sum((t ** (q - n) * e[n] for n in range(1, q + 1)), Fraction())
    absolute_D = sum((t ** (q - n) * abs(e[n]) for n in range(1, q + 1)), Fraction())
    assert absolute_D >= t ** (q - 1) * (Fraction(q, 3) - Fraction(1, 2))
    assert D == q * (1 - t ** q) - sizes[q]
    DL = sum((eps[i] * t ** (q - j) * (Fraction(int(f[i] == f[j])) - Fraction(1, q))
              for j in range(1, q + 1) for i in range(1, j) if j - i > L), Fraction())
    assert abs(D - DL) <= Fraction(L * (L + 1), 2) + L
    # Exact first-return renewal kernel.
    for i in range(1, q + 1):
        first_return = next((j for j in range(i + 1, q + 1) if f[j] == f[i]), None)
        for n in range(i + 1, q + 1):
            R = int(f[n] == f[i])
            rhs = int(first_return == n)
            if first_return is not None and first_return < n:
                rhs += int(f[n] == f[first_return])
            assert R == rhs
    # Exact occupancy PGF recurrence for several rational z, including z=0.
    for z in (Fraction(0), Fraction(1, 3), Fraction(1, 2), Fraction(1)):
        counts = [0] * p
        Fprev = Fraction(1)
        alpha = 1 + (z - 1) / q
        errsum = Fraction()
        for n in range(1, q + 1):
            mark = z ** counts[f[n]]  # Python defines 0**0 == 1.
            errsum += alpha ** (q - n) * (mark - Fprev)
            counts[f[n]] += 1
            Fnew = sum((z ** counts[a] for a in range(1, p)), Fraction()) / q
            assert Fnew == Fprev + (z - 1) * mark / q
            Fprev = Fnew
        assert Fprev == alpha ** q + (z - 1) * errsum / q


def primitive_root(p):
    q = p - 1
    factors = [r for r in range(2, q + 1) if q % r == 0 and
               all(r % d for d in range(2, isqrt(r) + 1))]
    return next(g for g in range(1, p)
                if all(pow(g, q // r, p) != 1 for r in factors))


def character_checks(p):
    q = p - 1
    L = 3
    f, eps, local, sizes = data(p, L)
    g = primitive_root(p)
    logs = [0] * p
    x = 1
    for e in range(q):
        logs[x] = e
        x = x * g % p
    assert x == 1
    def chi(k, a):
        if a == 0:
            return 0j
        ang = 2 * pi * (k * logs[a] % q) / q
        return complex(cos(ang), sin(ang))
    for d in range(1, min(12, q - 1)):
        good = [i for i in range(1, q - d + 1) if local[i]]
        error = sum(1 - local[i] for i in range(1, q - d + 1))
        assert error <= L * (L + 1) // 2
        for k in range(1, q):
            u = sum(chi(k, f[i+d] * pow(f[i], -1, p) % p) for i in good)
            assert abs(u) <= (d - 1) * sqrt(p) + 1 + error + 1e-7
    # Joint consecutive-gap mixed characters, including principal factors.
    gaps = (2, 3)
    D = sum(gaps)
    if D >= q:
        return
    good = [i for i in range(1, q - D + 1) if local[i]]
    error = sum(1 - local[i] for i in range(1, q - D + 1))
    for k1, k2 in product(range(q), repeat=2):
        if k1 == k2 == 0:
            continue
        S = 0j
        for i in good:
            a = f[i+2] * pow(f[i], -1, p) % p
            b = f[i+5] * pow(f[i+2], -1, p) % p
            S += chi(k1, a) * chi(k2, b)
        dstar = 2 * (k1 != 0) + 3 * (k2 != 0)
        bound = (dstar - 1) * sqrt(p) + D - dstar + 1 + error
        assert abs(S) <= bound + 1e-7
    # Verify the full adaptive Fourier expansion and source time Parseval.
    tbase = 1 - 1/q
    direct = 0.0
    fourier = 0j
    for i in range(1, q + 1):
        if not eps[i]:
            continue
        for j in range(i + L + 1, q + 1):
            ratio = f[j] * pow(f[i], -1, p) % p
            weight = tbase ** (q - j)
            direct += weight * (int(ratio == 1) - 1/q)
            fourier += weight * sum(chi(k, ratio) for k in range(1, q)) / q
    assert abs(direct - fourier) < 1e-7
    K = min(7, q - 1)
    time_energy = 0.0
    for t in range(2*q):
        energy = 0.0
        for k in range(1, K + 1):
            A = 0j
            for i in range(1, q + 1):
                ang = -2 * pi * t * i / (2*q)
                A += eps[i] * chi(k, f[i]).conjugate() * complex(cos(ang), sin(ang))
            energy += abs(A) ** 2
        assert energy <= q * sizes[q] + 1e-6
        time_energy += energy
    assert abs(time_energy - 2*q*K*sizes[q]) < 1e-5


def random_block_check(p, H):
    q = p - 1
    f = factorials(p)
    blocks = [f[i:min(i+H, q+1)] for i in range(1, q + 1, H)]
    b = [len(set(block)) for block in blocks]
    E = sum(len(block) - size for block, size in zip(blocks, b))
    assert E <= H * (H - 1) // 2
    if q ** len(blocks) > 500000:
        return
    nohit = total_support = 0
    number = q ** len(blocks)
    for phases in product(range(1, p), repeat=len(blocks)):
        values = {phase * v % p for phase, block in zip(phases, blocks) for v in block}
        nohit += 1 not in values
        total_support += len(values)
    excluded = 1
    for size in b:
        excluded *= q - size
    assert nohit == excluded
    assert total_support == q * (number - excluded)


def numeric(p):
    q = p - 1
    L = round(q ** (1 / 3))
    f, eps, local, sizes = data(p, L)
    hist = Counter(f[1:])
    occ = Counter(hist.values())
    m2 = sum(comb(r, 2) for r in hist.values()) / q
    e_local = sum(1 - x for x in local[1:])
    source_tv = 1 - sizes[q] / (q - e_local)
    long_discard = (q - sizes[q] - e_local) / q
    return (p, sizes[q] / q, (q - sizes[q]) / q, m2, L,
            e_local, source_tv, long_discard, occ.get(1, 0) / q)


def main():
    for p in primes_through(101):
        exact_basic(p)
        if p <= 43:
            exact_renewal(p)
    for p in (13, 19, 31):
        character_checks(p)
    for p in (5, 7, 11, 13):
        random_block_check(p, 3)
    print('Exact identities, gap lower bounds, Wilson symmetry, character estimates,')
    print('and independent-phase block formulas: all checks passed.')
    print('p  support/q  void/q  C2/q  L  local_repeats  source_TV  lost_mass  singleton/q')
    for p in (101, 103, 1009, 1013, 10007, 10009, 100003, 1000003):
        print('%d %.7f %.7f %.7f %d %d %.7f %.7f %.7f' % numeric(p))
    for p in (101, 103, 1009, 1013, 10007):
        q = p - 1
        c = gap_counts(factorials(p))
        absolute = sum(abs(c[d] - (q - d) / q) for d in range(1, q)) / q
        print('gap-errors p=%d c2=%d sum_abs/q=%.6f (lower bound 0.25)' %
              (p, c[2], absolute))


if __name__ == '__main__':
    main()
