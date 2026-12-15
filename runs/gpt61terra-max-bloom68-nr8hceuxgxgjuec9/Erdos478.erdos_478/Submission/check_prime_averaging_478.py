#!/usr/bin/env python3
"""Finite sanity checks for PrimeAveraging478.md (not proofs of asymptotics)."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, gcd, log, prod

from sympy import factorint, primerange, resultant, symbols, totient


def facs(p):
    f = [1] * p
    for j in range(1, p):
        f[j] = f[j - 1] * j % p
    return f


def c2(values):
    return sum(comb(r, 2) for r in Counter(values).values())


def primes_dividing_over(z, x):
    assert z != 0
    return [int(p) for p in factorint(abs(z)) if p > x]


def local_rational_tests():
    checked = 0
    for a, b in [(1, 2), (1, 3), (2, 3), (1, 4), (1, 5), (2, 5), (3, 7)]:
        assert gcd(a, b) == 1
        for p in primerange(max(4 * b * 6, 13), 1000):
            m, r = divmod(a * p, b)
            assert gcd(r, b) == 1
            f = facs(p)
            for j in range(6):
                for k in range(j + 1, 6):
                    h = k - j
                    u = prod(b * i - r for i in range(j + 1, k + 1))
                    Q = u - b**h
                    Qs = u - (-1)**h * b**h
                    assert gcd(Q, b) == gcd(Qs, b) == 1
                    assert (f[m + j] == f[m + k]) == (Q % p == 0)
                    assert (f[p - 1 - m - j] == f[p - 1 - m - k]) == (Qs % p == 0)
                    checked += 1
    print('rational-window divisibility and Wilson identities:', checked)


def rational_first_moment_exact():
    checked = 0
    for a, b in [(1, 2), (1, 3), (2, 3), (1, 4), (2, 5)]:
        for N in range(2, 8):
            X = 4 * b * N
            counts = Counter()
            log_sum = 0.0
            for r in range(1, b):
                if gcd(r, b) != 1:
                    continue
                for j, k in combinations(range(N), 2):
                    h = k - j
                    u = prod(b * i - r for i in range(j + 1, k + 1))
                    for sign, side in [(1, 'I'), ((-1)**h, 'J')]:
                        z = u - sign * b**h
                        assert z != 0 and gcd(z, b) == 1
                        log_sum += log(abs(z))
                        for p in primes_dividing_over(z, X):
                            if a * p % b == r:
                                counts[(p, side)] += 1
            actual = sum(counts.values())
            assert actual <= 2 * int(totient(b)) * comb(N, 3)
            assert actual <= log_sum / log(X) + 1e-9
            coarse = 2 * int(totient(b)) * comb(N + 1, 3) * log(2 * b * N) / log(X)
            assert actual <= coarse + 1e-9
            # Reconstruct all collision counts solely from modular ratios, even for huge p.
            for p, side in counts:
                m, r = divmod(a * p, b)
                vals = []
                invb = pow(b, -1, p)
                u = 1
                for j in range(N):
                    if j:
                        u = u * (b * j - r) * invb % p
                    vals.append(u if side == 'I' else ((-1)**j * pow(u, -1, p)) % p)
                assert c2(vals) == counts[(p, side)]
                assert m >= 1 and m + N < p
            checked += 1
    print('all-p>X rational-window divisor sums and bounds:', checked)


def cross_tests():
    patterns = 0
    finite_p = 0
    for a, b in [(1, 3), (1, 4), (1, 5), (2, 5), (2, 7), (3, 8)]:
        for N in range(2, 10):
            for r in range(1, b):
                if gcd(r, b) != 1:
                    continue
                R = [Fraction(1)]
                for j in range(1, N):
                    R.append(R[-1] * Fraction(b * j - r, b))
                groups = {}
                for j, k in product(range(N), repeat=2):
                    val = (-1)**k * R[j] * R[k]
                    groups.setdefault(val, []).append((j, k))
                for entries in groups.values():
                    assert len(entries) <= 2
                    if len(entries) == 2:
                        (j, k), (u, v) = entries
                        assert (j, k) == (v, u) and (j - k) % 2 == 0
                patterns += 1
        N = 7
        X = 4 * b * N
        for p in primerange(X + 1, 1800):
            f = facs(p)
            q = p - 1
            m, r = divmod(a * p, b)
            I = [m + j for j in range(N)]
            J = [q - m - j for j in range(N)]
            assert min(I) >= 1 and max(I) < min(J) and max(J) < p
            edges = [(j, k) for j, k in product(range(N), repeat=2) if f[I[j]] == f[J[k]]]
            R = [Fraction(1)]
            for j in range(1, N):
                R.append(R[-1] * Fraction(b * j - r, b))
            Q = {e: (-1)**e[1] * R[e[0]] * R[e[1]] for e in edges}
            mods = {(x.numerator * pow(x.denominator, -1, p)) % p for x in Q.values()}
            assert len(mods) <= 1
            nontrivial = 0
            for E in edges:
                for F in edges:
                    if Q[E] != Q[F]:
                        delta = Q[E] - Q[F]
                        assert delta.numerator % p == 0
                        nontrivial += 1
            K = len(edges)
            assert nontrivial >= max(0, K * (K - 2))
            finite_p += 1
    # A genuinely nontrivial three-edge case: one swapped pair plus another edge.
    p, a, b, N = 4889, 1, 3, 50
    f = facs(p)
    m, r = divmod(a * p, b)
    edges = [(j, k) for j, k in product(range(N), repeat=2)
             if f[m+j] == f[p-1-m-k]]
    assert edges == [(6, 32), (30, 27), (32, 6)]
    R = [Fraction(1)]
    for j in range(1, N):
        R.append(R[-1] * Fraction(b*j-r, b))
    Q0 = R[6] * R[32]
    Q1 = -R[30] * R[27]
    assert Q0 != Q1 and (Q0-Q1).numerator % p == 0

    # Exhaust all primes p>X that could have K>=3 in a small nontrivial case.
    # Such p must divide a difference of two distinct rational targets.
    a, b, N, X = 1, 3, 6, 72
    candidates = set()
    target_lists = {}
    for r in range(1, b):
        if gcd(r, b) != 1:
            continue
        R = [Fraction(1)]
        for j in range(1, N):
            R.append(R[-1] * Fraction(b*j-r, b))
        Q = [(-1)**k * R[j] * R[k] for j, k in product(range(N), repeat=2)]
        target_lists[r] = Q
        for x, y in combinations(Q, 2):
            if x != y:
                for p in primes_dividing_over((x-y).numerator, X):
                    if a*p % b == r:
                        candidates.add(p)
    assert len(candidates) == 82
    hits = []
    for p in candidates:
        m, r = divmod(a*p, b)
        base = 1
        for i in range(1, m+1):
            base = base*i % p
        target = (-1)**(m+1) * pow(base*base, -1, p) % p
        K = sum(x.numerator * pow(x.denominator, -1, p) % p == target
                for x in target_lists[r])
        if K >= 3:
            hits.append((p, K))
    assert hits == [(139, 3)]
    lhs = sum(K*(K-2) for _, K in hits)
    assert lhs <= 2*int(totient(b))*N**5*log(2*b*N)/log(X)
    print('rational cross-product multiplicity patterns:', patterns, '; direct prime tests:', finite_p,
          '; all-p>X second-moment case: 82 candidates, sum=', lhs)


def endpoint_test():
    cases = 0
    for N in range(1, 9):
        X = 2 * N + 1
        all_q = []
        for m, n in combinations(range(1, N + 1), 2):
            P = prod(range(m + 1, n + 1))
            all_q.extend([P - 1, P - (-1)**(n - m)])
        for n, m in product(range(1, N + 1), repeat=2):
            if (n, m) != (1, 1):
                all_q.append(factorial(n) * factorial(m) - (-1)**(m + 1))
        counts = Counter()
        for z in all_q:
            assert z != 0
            for p in primes_dividing_over(z, X):
                counts[p] += 1
        for p, count in counts.items():
            v = [factorial(n) % p for n in range(1, N + 1)]
            reflected = [(-1)**(n + 1) * pow(factorial(n), -1, p) % p for n in range(1, N + 1)]
            assert c2(v + reflected) - 1 == count
        total = sum(counts.values())
        assert total <= 2 * comb(N, 3) + N * N * (N - 1)
        if N >= 2:
            B = ((N**3 - N) / 3 + N*N*(N + 1))*log(N) + (comb(N, 2) + N*N)*log(2)
            assert total <= B/log(X) + 1e-9
        cases += 1
    print('all-p>X two-endpoint identities and integer bounds:', cases)


def global_moment_test():
    for X in [3, 4, 6]:
        ps = list(primerange(X + 1, 2 * X + 1))
        if not ps:
            continue
        tmax = max(ps) - 1
        fact = [factorial(i) for i in range(tmax + 1)]
        subsets = []
        for j in range(1, tmax + 1):
            for T in combinations(range(1, tmax + 1), j):
                g = 0
                for n in T[1:]:
                    g = gcd(g, fact[n] // fact[T[0]] - 1)
                subsets.append((T[-1], j, g))
        mu0 = sum(Fraction(len(set(facs(p)[1:])), p) for p in ps)
        mu1 = Fraction(0)
        for t, j, g in subsets:
            sg = (-1)**(j - 1)
            mu1 += sg * sum(Fraction(1, p) for p in ps if p > t and (g == 0 or g % p == 0))
        assert mu0 == mu1
        # The second moment uses one SAME prime and the gcd of both tuple gcds.
        s0 = sum(Fraction(len(set(facs(p)[1:]))**2, p*p) for p in ps)
        s1 = Fraction(0)
        for t, j, g in subsets:
            for u, k, h in subsets:
                d = gcd(g, h)
                sg = (-1)**(j + k)
                s1 += sg * sum(Fraction(1, p*p) for p in ps if p > max(t, u) and (d == 0 or d % p == 0))
        assert s0 == s1
    print('exact finite prime-average first and second support identities: X = 3,4,6')


def resultant_tests():
    z = symbols('z')
    H = 7
    F = {h: prod(z + i for i in range(1, h + 1)) - 1 for h in range(1, H + 1)}
    N = 0
    for d, e in combinations(range(1, H + 1), 2):
        R = int(resultant(F[d], F[e], z))
        assert R != 0
        for p in primerange(2, 250):
            nu = sum(int(F[d].subs(z, x)) % p == int(F[e].subs(z, x)) % p == 0 for x in range(p))
            v, a = 0, abs(R)
            while a % p == 0:
                v += 1
                a //= p
            assert nu <= v
            N += 1
    assert int(resultant(F[3], F[5], z)) == -101
    print('common-root <= resultant valuation checks:', N)


if __name__ == '__main__':
    local_rational_tests()
    rational_first_moment_exact()
    cross_tests()
    endpoint_test()
    global_moment_test()
    resultant_tests()
    print('All finite checks passed.')
