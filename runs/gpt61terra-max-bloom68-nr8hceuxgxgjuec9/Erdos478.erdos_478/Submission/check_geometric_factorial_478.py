#!/usr/bin/env python3
"""Independent, standard-library checks for GeometricFactorialNew478.md.

This verifies exact finite certificates; it does not verify Chebotarev or any
asymptotic theorem. Polynomials are coefficient lists in ascending order.
"""
from itertools import permutations, product
from math import factorial, gcd


def trim(a, mod):
    a = [x % mod for x in a]
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a or [0]


def add(a, b, mod):
    c = [0] * max(len(a), len(b))
    for i, x in enumerate(a):
        c[i] += x
    for i, x in enumerate(b):
        c[i] += x
    return trim(c, mod)


def scale(a, c, mod):
    return trim([c * x for x in a], mod)


def sub(a, b, mod):
    return add(a, scale(b, -1, mod), mod)


def mul(a, b, mod):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return trim(c, mod)


def derivative(a, mod):
    return trim([i * a[i] for i in range(1, len(a))], mod)


def rem_monic(a, g, mod):
    a = trim(a, mod)
    g = trim(g, mod)
    assert g[-1] == 1
    while len(a) >= len(g) and a != [0]:
        shift, coef = len(a) - len(g), a[-1]
        for i, x in enumerate(g):
            a[i + shift] = (a[i + shift] - coef * x) % mod
        a = trim(a, mod)
    return a


def qmul(a, b, g, mod):
    return rem_monic(mul(a, b, mod), g, mod)


def qpow(a, n, g, mod):
    out = [1]
    a = rem_monic(a, g, mod)
    while n:
        if n & 1:
            out = qmul(out, a, g, mod)
        a = qmul(a, a, g, mod)
        n //= 2
    return out


def qproduct_linear(n, g, mod):
    out = [1]
    for i in range(1, n + 1):
        out = qmul(out, [i, 1], g, mod)
    return out


def evaluate(a, x, mod):
    out = 0
    for c in reversed(a):
        out = (out * x + c) % mod
    return out


def no_root_cubic(g):
    assert len(g) == 4 and g[-1] == 1
    return all(evaluate(g, a, 7) != 0 for a in range(7))


# All cubics are monic, with coefficients listed from constant to leading.
g3a = [6, 2, 2, 1]  # x^3 + 2x^2 + 2x + 6
g3b = [6, 6, 3, 1]  # x^3 + 3x^2 + 6x + 6
g4a = [5, 3, 0, 1]  # x^3 + 3x + 5
g4b = [2, 1, 1, 1]  # x^3 + x^2 + x + 2
g5a = [1, 4, 0, 1]  # x^3 + 4x + 1
g5b = [1, 0, 4, 1]  # x^3 + 4x^2 + 1
g2a = [4, 0, 3, 1]  # x^3 + 3x^2 + 4
g2b = [3, 2, 6, 1]  # x^3 + 6x^2 + 2x + 3

# d0, period, r, g, h, BA^k mod g/h, (F_d0/7) mod (g,h).
# A period is 49*t, and k increases by 7*t.
ROWS = [
    (815,   1862, 3, g3b, g3a, 1, 6, [4, 2, 4], None),
    (1047,  1862, 4, g4b, g4a, 1, 6, [1, 1, 3], None),
    (3841, 16758, 5, g5b, g5a, 1, 6, [2, 1, 2], None),
    (12917,16758, 2, g2a, g2b, 1, 6, [2, 5, 5], None),
    (116,   1862, 4, g4b, g4a, 1, 1, [1, 1, 3], [1, 1, 3]),
    (1746,  1862, 3, g3b, g3a, 1, 1, [4, 2, 4], [4, 2, 4]),
]


def check_certificates():
    A = [0, -1, 0, 0, 0, 0, 0, 1]  # x^7 - x
    for d0, period, r, g, h, cg, ch, eg, eh in ROWS:
        k, rr = divmod(d0, 7)
        assert rr == r and period % 49 == 0
        t = period // 49
        assert no_root_cubic(g) and no_root_cubic(h) and g != h
        B = [1]
        for i in range(1, r + 1):
            B = mul(B, [i, 1], 7)
        H = sub(mul(A, derivative(B, 7), 7), scale(B, k, 7), 7)
        assert H == scale(mul(mul(B, g, 7), h, 7), r, 7)
        for f, c in [(g, cg), (h, ch)]:
            assert qpow(A, t, f, 7) == [1]
            assert qmul(B, qpow(A, k, f, 7), f, 7) == [c]
        # Evaluate F_d0 and the 49-term period in each claimed 7-adic lift.
        for f, expected in [(g, eg), (h, eh)]:
            W = qproduct_linear(49, f, 49)
            assert qpow(W, t, f, 49) == [1]
            if expected is None:
                continue
            V = qproduct_linear(d0 % 49, f, 49)
            F = sub(qmul(qpow(W, d0 // 49, f, 49), V, f, 49), [1], 49)
            assert F == trim(scale(expected, 7, 49), 49)
            assert expected != [0] and len(trim(expected, 7)) <= 3
        print(f'local certificate d={d0} (mod {period}): passed')
    # The reflection swaps the two cubic factors in each even row.
    for r, g, h in [(3, g3a, g3b), (4, g4a, g4b)]:
        reflected = [0]
        power = [1]
        for coeff in g:
            reflected = add(reflected, scale(power, -coeff, 7), 7)
            power = mul(power, [-r - 1, -1], 7)
        assert reflected == h
    print('even-row reflection swaps cubics: passed')


def falling(x, j):
    out = 1
    for k in range(j):
        out *= x - k
    return out


def matching(j):
    return sum(factorial(j) // (2**t * factorial(t) * factorial(j - 2*t))
               for t in range(j//2 + 1))


def check_finite_group_models():
    # The exact fixed-root factorial moments of S_n and C_2 wr S_m.
    for n in range(2, 8):
        sums = [0] * (n + 1)
        count = 0
        for p in permutations(range(n)):
            fixed = sum(i == p[i] for i in range(n))
            for j in range(n + 1):
                sums[j] += falling(fixed, j)
            count += 1
        assert all(s == count for s in sums)
    for m in range(1, 6):
        sums = [0] * (m + 1)
        count = 0
        for p in permutations(range(m)):
            for bits in product((0, 1), repeat=m):
                fixed = 2 * sum(i == p[i] and bits[i] == 0 for i in range(m))
                for j in range(m + 1):
                    sums[j] += falling(fixed, j)
                count += 1
        assert all(sums[j] == matching(j) * count for j in range(m + 1))
    # The derived subgroup V_even semidirect A_m has the same low-order
    # tuple orbits as the full wreath product when j <= m-2.
    m = 5
    sums = [0] * (m - 1)
    count = 0
    for p in permutations(range(m)):
        inversions = sum(p[i] > p[j] for i in range(m) for j in range(i + 1, m))
        if inversions % 2:
            continue
        for bits in product((0, 1), repeat=m):
            if sum(bits) % 2:
                continue
            fixed = 2 * sum(i == p[i] and bits[i] == 0 for i in range(m))
            for j in range(m - 1):
                sums[j] += falling(fixed, j)
            count += 1
    assert count == 960
    assert all(sums[j] == matching(j) * count for j in range(m - 1))
    print('finite symmetric/wreath and derived-subgroup moments: passed')


def check_group_family_density():
    modulus = 16758
    chosen = {a for a in range(1, modulus + 1) if gcd(a, modulus) == 1 and
              (a % 931 in (116, 815) or a in (3841, 12917))}
    units = sum(gcd(a, modulus) == 1 for a in range(1, modulus + 1))
    assert len(chosen) == 14 and units == 4536
    # Base prime classes of the odd-gap and even-gap families are disjoint.
    odd_bases = {116, 815, 3841 % 931, 12917 % 931}
    even_bases = {58, 873}
    assert odd_bases.isdisjoint(even_bases)
    print(f'odd-gap AP density {len(chosen)}/{units}=1/324; bases disjoint: passed')


def check_bad_characteristic_example():
    P = [1]
    for i in range(1, 6):
        P = mul(P, [i, 1], 29)
    rhs = scale(mul(mul([7, 1], [7, 1], 29),
                    mul([-1, 1], [-1, 1], 29), 29), 5, 29)
    assert derivative(P, 29) == rhs
    print('p=29, d=5 non-Morse derivative example: passed')


def prime(n):
    if n < 2:
        return False
    return all(n % k for k in range(2, int(n**0.5) + 1))


def check_actual_factorial_rows():
    for p in (10007, 10009, 20011):
        assert prime(p)
        f = [1] * p
        for n in range(1, p):
            f[n] = f[n - 1] * n % p
        invf = [0] * p
        invf[-1] = pow(f[-1], -1, p)
        for n in range(p - 1, 0, -1):
            invf[n - 1] = invf[n] * n % p
        for d in (2677, 2909, 5702, 9194):
            if d >= p:
                continue
            roots = [n for n in range(p - d)
                     if f[n + d] * invf[n] % p == 1]
            for n in roots:
                assert f[n + d] == f[n]
            if d % 2 == 0:
                assert all((p - d - 1 - n) in set(roots) for n in roots)
                center = (p - d - 1) // 2
                assert len(roots) % 2 == (center in roots)
            c = sum(n > 0 for n in roots)
            assert c == len(roots) - int(f[d] == 1)
            print(f'  p={p}, d={d}: rho_d(1)={len(roots)}, actual c_d={c}')
    print('actual finite factorial-row and endpoint identities: passed')


if __name__ == '__main__':
    check_certificates()
    check_finite_group_models()
    check_group_family_density()
    check_bad_characteristic_example()
    check_actual_factorial_rows()
    print('ALL FINITE CHECKS PASSED (not an asymptotic proof).')
