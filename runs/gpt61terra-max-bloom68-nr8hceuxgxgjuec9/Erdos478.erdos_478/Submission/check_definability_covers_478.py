#!/usr/bin/env python3
"""Finite checks for DefinabilitySupportCovers478.md (standard library only).

These tests do not prove any asymptotic or identify a formula for A_p.
They check Wilson's support obstruction, translated power-coset models,
the exceptional quadratic rational-cover family, and synthetic reflected
words with that prescribed support.  No specification file is modified.
"""

from math import ceil, isqrt, log, pi, sqrt
import random


def primes_up_to(limit):
    prime = bytearray(b"\x01") * (limit + 1)
    prime[0:2] = b"\x00\x00"
    for n in range(2, isqrt(limit) + 1):
        if prime[n]:
            prime[n * n : limit + 1 : n] = b"\x00" * (((limit - n * n) // n) + 1)
    return [n for n in range(2, limit + 1) if prime[n]]


def factorials(p):
    f = [1]
    for n in range(1, p):
        f.append((n * f[-1]) % p)
    return f


def legendre(x, p):
    x %= p
    if not x:
        return 0
    return 1 if pow(x, (p - 1) // 2, p) == 1 else -1


def divisors(n):
    return [d for d in range(2, n + 1) if n % d == 0]


def primitive_root(p):
    q, d, factors = p - 1, p - 1, []
    for k in range(2, isqrt(d) + 1):
        if d % k == 0:
            factors.append(k)
            while d % k == 0:
                d //= k
    if d > 1:
        factors.append(d)
    for g in range(2, p):
        if all(pow(g, q // ell, p) != 1 for ell in factors):
            return g
    raise AssertionError("no primitive root")


def bad_points(U, p):
    ans = set()
    for x in U:
        if not x:
            continue
        inv = pow(x, -1, p)
        if inv not in U and (-inv) % p not in U:
            ans.add(x)
    return ans


def orbit(x, p):
    inv = pow(x, -1, p)
    return frozenset((x, (-x) % p, inv, (-inv) % p))


def exceptional_cover(p, s):
    return {y for y in range(1, p) if legendre(y * y - s * y + 1, p) >= 0}


def choose_parameter(p, f, prefix):
    m = (p - 1) // 2
    targets = set()
    for x in f[: prefix + 1] + [f[m]]:
        targets.update((x, (-x) % p))
    for s in range(1, p):
        if (s * s - 4) % p == 0:
            continue
        if all(legendre(x * x - s * x + 1, p) == 1 for x in targets):
            return s
    return None


def synthetic_word(p, prefix, s):
    """Produce one reflected, non-factorial word with support exactly U_s."""
    q, m = p - 1, (p - 1) // 2
    f = factorials(p)
    U = exceptional_cover(p, s)
    W = {a for a in U if (-a) % p in U}
    assert 2 * prefix + 2 < q
    assert s % p not in (0, 2, p - 2)
    assert all(x in U and (-x) % p in U for x in f[: prefix + 1])
    assert f[m] in U and (-f[m]) % p in U
    assert all(pow(x, -1, p) in U for x in U)

    w = [None] * (q + 1)

    def assign(n, value):
        assert 0 <= n < m and w[n] is None and w[q - n] is None
        assert value in U
        mirror = (pow(value, -1, p) * (1 if n % 2 else -1)) % p
        assert mirror in U
        w[n], w[q - n] = value, mirror

    for n in range(prefix + 1):
        assign(n, f[n])
    w[m] = f[m]
    even = [n for n in range(prefix + 1, m) if n % 2 == 0]
    odd = [n for n in range(prefix + 1, m) if n % 2 == 1]

    # The other square root of -1 is a special orbit when p == 1 mod 4.
    if p % 4 == 1:
        assign(odd.pop(), f[m])

    seen = set()
    n4 = n2 = 0
    for a in sorted(U):
        o = orbit(a, p)
        if o in seen:
            continue
        seen.add(o)
        if len(o) < 4:
            continue
        intersection = o & U
        assert len(intersection) in (2, 4)
        if len(intersection) == 4:
            assert len(even) >= 2
            assign(even.pop(), a)
            assign(even.pop(), (-a) % p)
            n4 += 1
        else:
            assert len(odd) >= 1
            assign(odd.pop(), a)
            n2 += 1

    rng = random.Random(20250310 + p)
    choices_U, choices_W = sorted(U), sorted(W)
    for n in even:
        assign(n, rng.choice(choices_W))
    for n in odd:
        assign(n, rng.choice(choices_U))
    assert all(x is not None for x in w)
    assert set(w[1:]) == U
    assert w[: prefix + 1] == f[: prefix + 1]
    assert all(w[n] * w[q - n] % p == (1 if n % 2 else p - 1)
               for n in range(q + 1))
    actual_product = model_product = 1
    for n in range(1, q + 1):
        actual_product = actual_product * f[n] % p
        model_product = model_product * w[n] % p
    assert actual_product == model_product
    assert all(any((t * a) % p in U for a in U) for t in range(1, p))
    return w, U, W, n2, n4


def multiplicative_spectrum(p, values):
    # Exact count vector, followed by direct complex DFT; only a sanity check.
    from cmath import exp
    g, q = primitive_root(p), p - 1
    log_g, z = {}, 1
    for j in range(q):
        log_g[z] = j
        z = z * g % p
    counts = [0] * q
    for x in values:
        counts[log_g[x]] += 1
    max_value = 0.0
    for k in range(1, q):
        omega = exp(2j * pi * k / q)
        phase = 1 + 0j
        total = 0j
        for count in counts:
            total += count * phase
            phase *= omega
        max_value = max(max_value, abs(total))
    return max_value


def main():
    # Exact support law and the combinatorial robustness inequality.
    n_cases = 0
    max_normalized_error = 0.0
    for p in primes_up_to(73):
        if p == 2:
            continue
        q = p - 1
        f, g = factorials(p), primitive_root(p)
        A = set(f[1:])
        assert all(pow(x, -1, p) in A or (-pow(x, -1, p)) % p in A for x in A)
        for m in divisors(q):
            H = {pow(g, m * j, p) for j in range(q // m)}
            # g^j, 0 <= j < m, represents every H-coset.
            for j in range(m):
                a = pow(g, j, p)
                for v in range(1, p):
                    U = {(v + a * h) % p for h in H} - {0}
                    B = bad_points(U, p)
                    assert len(B) <= 2 * len(A ^ U)
                    target = p / m * (1 - 1 / m) ** 2
                    max_normalized_error = max(max_normalized_error,
                                               abs(len(B) - target) / sqrt(p))
                    assert abs(len(B) - target) <= 16 * sqrt(p) + 10
                    n_cases += 1
    print(f"Wilson/coset checks: {n_cases} cases, "
          f"max |bad-main|/sqrt(p)={max_normalized_error:.3f}")

    # All translated quadratic polynomial images up to 199, with both
    # square/nonsquare leading coefficients and every possible centre.
    # Equality for small p is allowed; the theorem is asymptotic.
    equalities = []
    for p in primes_up_to(199):
        if p == 2:
            continue
        f, g = factorials(p), primitive_root(p)
        A = set(f[1:])
        squares_with_zero = {x * x % p for x in range(p)}
        for a in (1, g):
            for v in range(p):
                U = {(v + a * x) % p for x in squares_with_zero}
                if U == A:
                    equalities.append((p, v, a))
                bad = bad_points(U, p)
                assert len(bad) <= 2 * len(A ^ U)
    print("Exact quadratic-image equalities through 199:", equalities)

    # Check the two-point branch-set lemma on P^1(F_p), and sample every
    # rational two-branch-value cover in general position through p=73.
    branch_cases = 0
    for p in primes_up_to(73):
        if p < 5:
            continue
        inf = p  # formal point at infinity
        points = list(range(p)) + [inf]
        f, g = factorials(p), primitive_root(p)
        A = set(f[1:])

        def neg(x):
            return x if x in (0, inf) else (-x) % p

        def inv(x):
            return inf if x == 0 else 0 if x == inf else pow(x, -1, p)

        for i, u in enumerate(points):
            for v in points[i + 1:]:
                D = frozenset((u, v))
                TD = frozenset(map(inv, D))
                SD = frozenset(neg(inv(x)) for x in D)
                dependent = False
                for mask in range(1, 8):
                    xor = set()
                    for j, E in enumerate((D, TD, SD)):
                        if (mask >> j) & 1:
                            xor.symmetric_difference_update(E)
                    dependent |= not xor
                stable = any(frozenset(fn(x) for x in D) == D
                             for fn in (neg, inv, lambda x: neg(inv(x))))
                assert dependent == stable
                if dependent or inf in D:
                    continue
                for scale in (1, g):
                    U = {y for y in range(1, p)
                         if legendre(scale * (y - u) * (y - v), p) >= 0}
                    bad = len(bad_points(U, p))
                    assert bad <= 2 * len(A ^ U)
                    assert abs(bad - p / 8) <= 16 * sqrt(p) + 10
                    branch_cases += 1
    print(f"Generic rational quadratic branch checks: {branch_cases} cases")

    # A nontrivial Boolean combination with transverse translated-square
    # branch points, checking both union and intersection predictions.
    for p in (101, 211, 503):
        f = factorials(p)
        A = set(f[1:])
        sq = {x * x % p for x in range(1, p)}
        shifts = None
        for u in range(1, p):
            for v in range(u + 1, p):
                branch = [u, pow(u, -1, p), (-pow(u, -1, p)) % p,
                          v, pow(v, -1, p), (-pow(v, -1, p)) % p]
                if len(set(branch)) == 6:
                    shifts = (u, v)
                    break
            if shifts:
                break
        assert shifts is not None
        U1 = {(shifts[0] + x) % p for x in sq} - {0}
        U2 = {(shifts[1] + x) % p for x in sq} - {0}
        for U, alpha in ((U1 | U2, 0.75), (U1 & U2, 0.25)):
            bad = len(bad_points(U, p))
            assert bad <= 2 * len(A ^ U)
            assert abs(bad - alpha * (1 - alpha)**2 * p) <= 32 * sqrt(p)
        print(f"Transverse Boolean coset checks p={p}, shifts={shifts}: passed")

    # Exact cardinality of U_s and finite falsification of this candidate.
    for p in (101, 1009):
        q, m = p - 1, (p - 1) // 2
        A = set(factorials(p)[1:])
        sizes = set()
        for s in range(p):
            U = exceptional_cover(p, s)
            sizes.add(len(U))
            if (s * s - 4) % p:
                assert len(U) in (m - 1, m)
            else:
                assert len(U) == q
            assert U != A
        print(f"p={p}: |A|={len(A)}, possible |U_s|={sorted(sizes)}; no parameter works")

    # Actual constructive witness for the model, including a running prefix,
    # Wilson reflection, exact global product, support, and quotient coverage.
    for p, prefix in ((101, 3), (211, 4), (1009, 3), (2003, 4)):
        f = factorials(p)
        s = choose_parameter(p, f, prefix)
        assert s is not None
        w, U, W, n2, n4 = synthetic_word(p, prefix, s)
        assert U != set(f[1:])
        spectrum = multiplicative_spectrum(p, w[1:]) if p <= 1009 else None
        bound = None if spectrum is None else spectrum / sqrt(p * log(p))
        print(f"model p={p}, K={prefix}, s={s}, |U|={len(U)}, |W|={len(W)}, "
              f"half/full orbits={n2}/{n4}, spectral ratio={bound}")

    # Exact rational nonsquare witnesses for several fixed exceptional covers.
    from fractions import Fraction
    from math import factorial
    for s in (Fraction(0), Fraction(1), Fraction(3), Fraction(5, 2)):
        for k in range(3, 24, 2):
            N = factorial(k)
            delta_times_N2 = Fraction(N * N + 1) - s * N
            assert delta_times_N2 > 0
            num, den = delta_times_N2.numerator, delta_times_N2.denominator
            assert isqrt(num) ** 2 != num or isqrt(den) ** 2 != den
            for p in (101, 211, 503):
                if k + 1 < p:
                    f = factorials(p)
                    assert f[p - 1 - k] == pow(N, -1, p)
    print("Fixed-cover reciprocal-factorial nonsquare witnesses: passed")

    # For the p-curvature generating polynomial, verify the exact linear
    # coefficient system used in the low-rational-degree obstruction.
    for p in primes_up_to(37):
        if p < 5:
            continue
        f = factorials(p)
        for d in range((p - 2) // 2 + 1):
            # M[n,i]=(n-i)!/(n-d)!, n=d+1,...,p-1.
            matrix = [[f[n - i] * pow(f[n - d], -1, p) % p
                       for i in range(d + 1)] for n in range(d + 1, p)]
            rank = 0
            for col in range(d + 1):
                pivot = next((r for r in range(rank, len(matrix)) if matrix[r][col]), None)
                assert pivot is not None
                matrix[rank], matrix[pivot] = matrix[pivot], matrix[rank]
                inv = pow(matrix[rank][col], -1, p)
                matrix[rank] = [(x * inv) % p for x in matrix[rank]]
                for r in range(rank + 1, len(matrix)):
                    z = matrix[r][col]
                    if z:
                        matrix[r] = [(a - z * b) % p
                                     for a, b in zip(matrix[r], matrix[rank])]
                rank += 1
            assert rank == d + 1
    print("Generating-polynomial rational-degree coefficient systems: passed")


if __name__ == "__main__":
    main()
