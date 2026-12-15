#!/usr/bin/env python3
"""Finite error checks for ExceptionalTwistTransference478.md.

These tests are not proofs of asymptotic assertions or of Chebotarev.
Only the Python standard library is used.  Spec.lean is not changed.
"""

import cmath
import itertools
import math
import random
from collections import Counter
from fractions import Fraction


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, math.isqrt(n) + 1))


def primes_to(n):
    return [p for p in range(3, n + 1, 2) if is_prime(p)]


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def phi(n):
    return sum(math.gcd(x, n) == 1 for x in range(1, n + 1))


def mu(n):
    sign = 1
    for d in range(2, math.isqrt(n) + 1):
        if n % d == 0:
            n //= d
            sign = -sign
            if n % d == 0:
                return 0
            while n % d == 0:
                n //= d
    return -sign if n > 1 else sign


def generator(p):
    q = p - 1
    prime_divs = [d for d in divisors(q) if is_prime(d)]
    return next(g for g in range(2, p)
                if all(pow(g, q // d, p) != 1 for d in prime_divs))


def actual_words(p):
    out = {}
    for a in range(1, p):
        w = [1]
        for n in range(1, p):
            w.append(w[-1] * a * n % p)
        out[a] = w
    return out


def histogram(w, p):
    h = [0] * p
    for v in w:
        h[v] += 1
    return h


def pairs(w):
    return sum(c * (c - 1) // 2 for c in Counter(w).values())


def check_lag_rigidity():
    tests = 0
    for p in primes_to(97):
        q, m = p - 1, (p - 1) // 2
        for a, w in actual_words(p).items():
            inv = [pow(x, -1, p) for x in w]
            for u in range(1, p):
                ratios = [w[(x + u) % p] * inv[x] % p for x in range(p)]
                h = min(u, p - u)
                assert math.prod(ratios) % p == 1
                assert (len(set(ratios)) == q) == (h == 1)
                if h % 2 == 0:
                    assert len(set(ratios)) <= (p + h + 1) // 2
                else:
                    assert len(set(ratios)) <= p - (h - 1) // 2
                if h == 3:
                    assert len(set(ratios)) <= p - 2
                if u <= m:
                    for x in range(p - u):
                        product = 1
                        for j in range(1, u + 1):
                            product = product * (x + j) % p
                        assert ratios[x] == pow(a, u, p) * product % p
                    for k in range(u):
                        z = (pow(a, u - 1, p) * (-1 if (k + u) % 2 else 1)
                             * math.factorial(k) * math.factorial(u - 1 - k)) % p
                        assert ratios[p - u + k] == z
                tests += 1
    return tests


def check_affine_power_classification():
    tests, solutions = 0, 0
    for p in primes_to(31):
        if p < 5:
            continue
        q = p - 1
        w = actual_words(p)
        by_prefix = {}
        for b, v in w.items():
            by_prefix.setdefault(tuple(v[1:5]), []).append(b)
        ks = [k for k in range(1, q) if math.gcd(k, q) == 1]
        found = []
        for a in range(1, p):
            for u in range(1, p):
                for v in range(p):
                    for k in ks:
                        K = pow(pow(w[a][v], k, p), -1, p)
                        sig = tuple(K * pow(w[a][(u*n+v) % p], k, p) % p
                                    for n in range(1, 5))
                        for b in by_prefix.get(sig, []):
                            if all(K * pow(w[a][(u*n+v) % p], k, p) % p == w[b][n]
                                   for n in range(p)):
                                found.append((a, b, u, v, k, K))
                        tests += 1
        expected = {(a, a, 1, 0, 1, 1) for a in range(1, p)}
        expected |= {(a, p-a, p-1, p-1, q-1, p-1) for a in range(1, p)}
        assert set(found) == expected, (p, set(found) - expected)
        solutions += len(found)
    return tests, solutions


def check_q_cycle_rigidity():
    ratio_checks = 0
    large_slope_near_surjective = []
    for p in primes_to(151):
        if p < 5:
            continue
        q = p-1
        w = actual_words(p)
        units = [u for u in range(1, q) if math.gcd(u, q) == 1]
        for u in units:
            h = min(u, q-u)
            base = [w[1][(n+u-1) % q+1] * pow(w[1][n], -1, p) % p
                    for n in range(1, q+1)]
            sz = len(set(base))
            if h == 1:
                assert sz == q-1
            elif h*(h-1) < q:
                assert sz <= q-2
            elif sz >= q-1:
                large_slope_near_surjective.append((p, u, sz))
            for a in (1, 2, p-1):
                assert all(w[a][(n+u-1) % q+1] * pow(w[a][n], -1, p) % p
                           == pow(a, u, p)*base[n-1] % p
                           for n in range(1, q+1))
            ratio_checks += 1
    candidates, solutions = 0, 0
    for p in primes_to(31):
        if p < 5:
            continue
        q = p-1
        w = actual_words(p)
        units = [u for u in range(1, q) if math.gcd(u, q) == 1]
        found = []
        for a in range(1, p):
            for u in units:
                for v in range(q):
                    at_q = (v-1) % q+1
                    at_1 = (u+v-1) % q+1
                    for k in range(q):  # includes nonunits and zero
                        K = -pow(pow(w[a][at_q], k, p), -1, p) % p
                        b = K*pow(w[a][at_1], k, p) % p
                        if all(w[b][n] == K*pow(w[a][(u*n+v-1) % q+1], k, p) % p
                               for n in range(2, q+1)):
                            found.append((a, b, u, v, k, K))
                        candidates += 1
        expected = {(a, a, 1, 0, 1, 1) for a in range(1, p)}
        if p == 5:
            expected |= {(a, pow(a, -1, p), q-1, 0, 1, 1)
                         for a in range(1, p)}
        assert set(found) == expected, (p, set(found)-expected)
        solutions += len(found)
    return ratio_checks, len(large_slope_near_surjective), candidates, solutions


def check_large_slope_certificates():
    """Verify (8c)--(8e), including moments and factorial multiplication."""
    moments = products = beyond_sqrt = 0
    for p in primes_to(151):
        if p < 7:
            continue
        q = p-1
        f = [1]
        for n in range(1, q+1):
            f.append(f[-1]*n % p)
        invf = [pow(v, -1, p) for v in f]
        for h in range(1, q//2, 2):
            if math.gcd(h, q) != 1:
                continue
            ratio = [f[(n+h-1) % q+1]*invf[n] % p for n in range(1, q+1)]
            assert sum(ratio) % p == -2*f[h] % p
            if len(set(ratio)) == q-1:
                hist = Counter(ratio)
                assert {v for v in range(1, p) if v not in hist} == {f[h]}
                assert {v for v, count in hist.items() if count == 2} == {(-f[h]) % p}
            poly_values = [f[n+h]*invf[n] % p for n in range(q-h+1)]
            wrap = [f[j]*f[h-j] % p for j in range(1, h)]
            for r in (2, 4, 6, 8):
                if r >= q:
                    continue
                lhs = sum(pow(x, r, p) for x in ratio) % p
                whole = sum(pow(x, r, p) for x in poly_values) % p
                rhs = (whole+sum(pow(x, r, p) for x in wrap)) % p
                assert lhs == rhs
                if r*h < q:
                    assert whole == 0
                if len(set(ratio)) == q-1:
                    assert lhs == 0
                if h >= 3 and h*(h-1) >= q and lhs:
                    assert len(set(ratio)) <= q-2
                    beyond_sqrt += 1
                moments += 1
            for t in divisors(q):
                if t < 2 or t*h >= q:
                    continue
                positions = [i*q//t for i in range(1, t)]
                assert {h*i % t for i in range(1, t)} == set(range(1, t))
                mult = f[t*h]*pow(invf[h], t, p) % p
                plus = math.prod(math.comb(m+h, h) for m in positions) % p
                minus = math.prod(math.comb(m, h) for m in positions) % p
                expected = pow(t, -t*h, p)*mult % p
                assert plus == expected
                assert minus == (-expected if h*(t-1) % 2 else expected) % p
                products += 1
    for p, h, wanted in ((37, 7, 24), (47, 9, 44)):
        assert h*(h-1) >= p-1 and 4*h < p-1
        assert sum(pow(math.comb(h, j), -2, p) for j in range(1, h)) % p == 0
        assert sum(pow(math.comb(h, j), -4, p) for j in range(1, h)) % p == wanted
    # A coefficient correction is needed when 4*h >= q.
    p, h, q = 257, 107, 256
    assert sum(pow(math.comb(h, j), -2, p) for j in range(1, h)) % p == 0
    beta = math.comb(2*h, h) % p
    assert beta == 8 and pow(beta, 11, p) == 2
    assert pow(beta, 13, p) == (-pow(2, -1, p)) % p
    assert pow(4, h*11-1, p) == pow(4, -h*13-1, p) == 1
    poly = [1]
    for j in range(1, h+1):
        out = [0]*(len(poly)+1)
        for i, value in enumerate(poly):
            out[i] = (out[i]+j*value) % p
            out[i+1] = (out[i+1]+value) % p
        poly = out
    power = [1]
    for _ in range(4):
        out = [0]*(len(power)+len(poly)-1)
        for i, x in enumerate(power):
            for j, y in enumerate(poly):
                out[i+j] = (out[i+j]+x*y) % p
        power = out
    lhs = sum(pow(math.comb(h, j), -4, p) for j in range(1, h)) % p
    rhs = sum(power[m] for m in range(q, len(power), q))*pow(math.factorial(h), -4, p) % p
    assert (lhs, rhs) == (238, 192)
    return moments, products, beyond_sqrt


def check_fourier_and_order_means():
    identities = 0
    for p in [5, 7, 11, 13, 17, 19, 23, 31, 43, 61, 101]:
        q = p - 1
        g = generator(p)
        w = actual_words(p)
        cs = [pairs(w[a][1:]) for a in range(1, p)]
        rr = [w[a][1:].count(1) for a in range(1, p)]
        star = [pairs(w[a]) for a in range(1, p)]
        for a in range(1, p):
            h = histogram(w[a][1:], p)
            hh = histogram(w[p-a][1:], p)
            assert star[a-1] == star[p-a-1]
            assert cs[a-1] - cs[p-a-1] == h[p-1] - h[1] - 1
            for j in range(1, 5):
                cj = sum(math.comb(z, j) for z in h)
                other = sum(math.comb(z, j) for z in hh)
                assert cj - other == math.comb(hh[1], j-1) - math.comb(h[1], j-1)
                identities += 1
        z = cmath.exp(2j * math.pi / q)
        for k in range(q):
            fc = sum(cs[pow(g, t, p)-1] * z**(-k*t) for t in range(q)) / q
            fr = sum(rr[pow(g, t, p)-1] * z**(-k*t) for t in range(q)) / q
            if k % 2:
                assert abs(fc + fr) < 1e-7
                assert abs(fc) <= sum(math.gcd(n, q) for n in range(1, q)) / q + 1e-7
            identities += 1
        for r in divisors(q):
            lhs = sum(cs[a-1] for a in range(1, p) if pow(a, r, p) == 1
                      and all(pow(a, r // ell, p) != 1
                              for ell in divisors(r) if is_prime(ell)))
            rhs = sum(mu(d) * sum(cs[a-1] for a in range(1, p)
                                  if pow(a, r // d, p) == 1) for d in divisors(r))
            assert lhs == rhs
            identities += 1
    return identities


def check_projection_divisors():
    """Check the exact subgroup projector and its improved divisor bound."""
    checks = 0
    for q in range(2, 2001):
        ds = divisors(q)
        tau = len(ds)
        assert sum((Fraction(1, d) for d in ds), Fraction()) <= Fraction(q, phi(q))
        assert sum(len(divisors(s)) for s in ds) <= tau*tau
        for R in (1, 2, 5, 10, 20, 50, 100, q):
            sigma_sum = sum(sum(divisors(s)) for s in ds if s <= R)
            assert sigma_sum <= Fraction(R*tau*q, phi(q))
            for k in ds:
                mult = sum(mu(s//d) for s in ds if s <= R
                           for d in divisors(s) if d % k == 0)
                assert mult == int(k <= R)
                checks += 1
    return checks


def check_combined_projection():
    """Exact finite checks for the subgroup and two-axis Fourier projections."""
    checks = 0
    for p in (7, 11, 13, 17, 23, 31, 43):
        q = p-1
        ds = divisors(q)
        tau = len(ds)
        g = generator(p)
        powers = [pow(g, t, p) for t in range(q)]
        logs = {v: t for t, v in enumerate(powers)}
        z = [cmath.exp(2j*math.pi*t/q) for t in range(q)]
        words = actual_words(p)
        factlog = [logs[v] for v in words[1]]
        tw = [words[a] for a in powers]
        baseline = (q-1)/2
        F = [pairs(w[1:])-baseline for w in tw]
        target_order = lambda k: q//math.gcd(k, q)
        parameter_order = lambda k, d: q//math.gcd(k*d, q)
        T = [[0j]*q for _ in range(q)]
        for k in range(1, q):
            for d in range(1, q):
                T[k][d] = sum(z[(k*(factlog[n+d]-factlog[n])) % q]
                              for n in range(1, q-d+1))

        def coefficients(values):
            return [sum(values[u]*z[(-k*u) % q] for u in range(q))/q
                    for k in range(q)]

        def project(values, selected):
            coeff = coefficients(values)
            return [sum(coeff[k]*z[(k*u) % q] for k in selected)
                    for u in range(q)]

        def checkclose(x, y):
            nonlocal checks
            assert abs(x-y) < 1e-7, (p, x, y)
            checks += 1

        fhat = coefficients(F)
        for v in range(q):
            arithmetic = sum(T[k][d] for k in range(1, q)
                             for d in range(1, q) if k*d % q == v)/q
            checkclose(fhat[v], arithmetic)
        subgroup = {
            d: [sum(F[(u+d*t) % q] for t in range(q//d))/(q//d)
                for u in range(q)]
            for d in ds
        }
        empirical_coset_constant = max(abs(x)/d for d in ds for x in subgroup[d])
        H, L = max(1, q//6), max(1, q//5)
        assert H < q-L
        tails = {d for d in range(1, q) if d <= H or d >= q-L}
        middle = [d for d in range(1, q) if d not in tails]
        Ftail = [sum(w[n] == w[n+d] for d in tails
                     for n in range(1, q-d+1))
                 -sum((q-d)/q for d in tails) for w in tw]
        rs = sorted({1, 2, 3, max(1, q//4), q})
        us = sorted({1, 2, 3, max(1, q//3), q})
        for R in rs:
            low = [k for k in range(q) if q//math.gcd(k, q) <= R]
            high_even = [k for k in range(q)
                         if k % 2 == 0 and q//math.gcd(k, q) > R]
            Plow = project(F, low)
            QF = project(F, high_even)
            kernel_low = [sum(z[(k*u) % q] for k in low)/q for u in range(q)]
            kernel_high = [sum(z[(k*u) % q] for k in high_even)/q
                           for u in range(q)]
            assert sum(map(abs, kernel_low)) <= tau*tau+1e-7
            assert sum(map(abs, kernel_high)) <= 1+tau*tau+1e-7
            sigma_sum = sum(sum(divisors(s)) for s in ds if s <= R)
            assert max(map(abs, Plow)) <= empirical_coset_constant*sigma_sum+1e-7
            for u in range(q):
                by_subgroups = sum(mu(s//d)*subgroup[d][u]
                                   for s in ds if s <= R for d in divisors(s))
                checkclose(Plow[u], by_subgroups)
                direct = sum(T[k][d]*z[(k*d*u) % q]
                             for k in range(1, q) for d in range(1, q)
                             if k*d % 2 == 0 and parameter_order(k, d) > R)/q
                checkclose(QF[u], direct)
            for U in us:
                selected = [k for k in range(1, q) if target_order(k) <= U]
                A = [sum(T[k][d]*z[(k*d*u) % q]
                         for k in selected for d in range(1, q))/q
                     for u in range(q)]
                Atail = [sum(T[k][d]*z[(k*d*u) % q]
                             for k in selected for d in tails)/q
                         for u in range(q)]
                Qmid = project([F[u]-A[u]-Ftail[u]+Atail[u] for u in range(q)],
                               high_even)
                tail_bound = len(selected)*sum(q-d for d in tails)/q
                assert max(map(abs, Atail), default=0) <= tail_bound+1e-7
                for u in range(q):
                    direct_A = sum((abs(sum(z[(k*(factlog[n]+u*n)) % q]
                                                   for n in range(1, q+1)))**2-q)
                                   for k in selected)/(2*q)
                    checkclose(A[u], direct_A)
                    main = sum(T[k][d]*z[(k*d*u) % q]
                               for k in range(1, q) if target_order(k) > U
                               for d in middle if k*d % 2 == 0
                               and parameter_order(k, d) > R)/q
                    checkclose(Qmid[u], main)
    return checks


def check_tail_bounds():
    tests = 0
    for p in [7, 11, 17, 31, 61, 101]:
        q = p - 1
        for a, w in actual_words(p).items():
            for L in range(1, q):
                lo, hi = w[1:L+1], w[q-L+1:q+1]
                ctail = sum(w[i] == w[j] for i in range(1, q+1)
                            for j in range(i+1, q+1) if j-i >= q-L)
                el = sum(v*v for v in Counter(lo).values())
                er = sum(v*v for v in Counter(hi).values())
                assert ctail*ctail <= el*er
                H = max(1, math.isqrt(L))
                bound = (L+H-1) * (L*H + (H**3-H)//3)
                assert H*H*el <= bound and H*H*er <= bound
                tests += 1
    return tests


def check_symmetric_polynomial_lemma():
    rng = random.Random(478)
    tests = 0
    for n in range(2, 10):
        for _ in range(10):
            z = [cmath.exp(2j*math.pi*rng.randrange(35)/35) for _ in range(n)]
            total = sum(z)
            bound = 1/(n-1) + abs(total)**2/(n*(n-1))
            for k in range(1, n):
                v = sum(math.prod(z[i] for i in I)
                        for I in itertools.combinations(range(n), k)) / math.comb(n, k)
                assert abs(v)**2 <= bound + 1e-12
                tests += 1
    return tests


def check_short_gap_prime_data():
    """Finite root-count diagnostics, not a proof of the Chebotarev limit."""
    sums = [0] * 7
    nprimes = eligible = 0
    for p in primes_to(5000):
        if p < 7:
            continue
        roots = [set(), set(), set()]
        for x in range(p):
            v2 = (x+1)*(x+2) % p
            v3 = v2*(x+3) % p
            v5 = v3*(x+4)*(x+5) % p
            for s, v in zip(roots, (v2, v3, v5)):
                if v == 1:
                    s.add(x)
        a, b, c = map(len, roots)
        for i, value in enumerate((a, b, c, a*b, a*c, b*c, a*b*c)):
            sums[i] += value
        nprimes += 1
        # Check the nonfinal-index comparison only when its exact hypotheses hold.
        if all(0 not in s for s in roots) and all(
                roots[i].isdisjoint(roots[j]) for i in range(3) for j in range(i)):
            f = 1
            h = set()
            for n in range(1, p):
                f = f*n % p
                h.add(f)
            assert p-1-len(h) >= a+b+c
            eligible += 1
    return nprimes, eligible, [round(v/nprimes, 4) for v in sums]


def synthetic_example(p=503, seed=2):
    q, m = p-1, (p-1)//2
    g = generator(p)
    logs = {pow(g, i, p): i for i in range(q)}
    L = math.ceil(math.sqrt(2*q))
    D = 2*L + 1
    assert D < m
    used = {1, p-1}
    left = [1]
    for v in range(2, p):
        vi = pow(v, -1, p)
        orbit = {v, (-v) % p, vi, (-vi) % p}
        if len(orbit) == 4 and orbit.isdisjoint(used):
            left.extend([v, vi])
            used.update(orbit)
            if len(left) == D:
                break
    assert len(left) == D
    rng = random.Random(seed)
    free = []
    for v in range(1, p):
        if v not in used:
            assert p-v not in used
            free.append(v if rng.randrange(2) == 0 else p-v)
            used.update((v, p-v))
    rng.shuffle(free)
    left.extend(free)
    assert len(left) == m
    multipliers = left + [(-v) % p for v in reversed(left)]
    assert sorted(multipliers) == list(range(1, p))
    x = [1]
    for v in multipliers:
        x.append(x[-1] * v % p)
    assert x[1] == 1 and x[q] == p-1
    assert all(x[n] * x[q-n] % p == (p-1 if n % 2 == 0 else 1)
               for n in range(q+1))
    assert all(x[2*i+1] == 1 for i in range(L+1))
    cs = []
    for a in range(1, p):
        h = [0] * p
        v = 1
        c = 0
        for n in range(1, q+1):
            v = v*a*multipliers[n-1] % p
            c += h[v]
            h[v] += 1
        cs.append(c)
    assert cs[0] >= L*(L+1)//2 >= q
    assert cs[-1] >= L*(L+1)//2
    numerator = 0
    for i in range(1, q+1):
        for j in range(i+1, q+1):
            d = math.gcd(j-i, q)
            if (logs[x[j]]-logs[x[i]]) % d == 0:
                numerator += d
    assert numerator == sum(cs)
    even = sum(cs[a-1] for a in range(1, p) if pow(a, q//2, p) == 1) / (q//2)
    odd = sum(cs[a-1] for a in range(1, p) if pow(a, q//2, p) == p-1) / (q//2)
    gap2 = sum(x[n] == x[n+2] for n in range(1, q-1))
    assert gap2 >= L > 2  # this word is not factorial ordered
    return L, numerator/q, cs[0], cs[-1], even, odd, gap2


def main():
    print('actual cyclic lag/ratio checks:', check_lag_rigidity())
    print('affine-power candidates and exact solutions:', check_affine_power_classification())
    print('q-cycle ratios, large-slope near-surjections, candidates, solutions:',
          check_q_cycle_rigidity())
    print('q-cycle moment, multiplication, beyond-sqrt certificates:',
          check_large_slope_certificates())
    print('Fourier, Wilson and exact-order identities:', check_fourier_and_order_means())
    print('cyclic-group projector/divisor checks:', check_projection_divisors())
    print('subgroup projection / two-axis localization checks:', check_combined_projection())
    print('long-gap / window-energy checks:', check_tail_bounds())
    print('elementary symmetric mean checks:', check_symmetric_polynomial_lemma())
    print('fixed-gap prime diagnostics (number, eligible, 3 marginal/3 pair/1 triple means):',
          check_short_gap_prime_data())
    print('synthetic p=503: L, mean C2, C2(1), C2(-1), square mean, nonsquare mean, gap-2 count:')
    print(synthetic_example())
    print('All tests passed.  Finite checks are not asymptotic proofs.')


if __name__ == '__main__':
    main()
