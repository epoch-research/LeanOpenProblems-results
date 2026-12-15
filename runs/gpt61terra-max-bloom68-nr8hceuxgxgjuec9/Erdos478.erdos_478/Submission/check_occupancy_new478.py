#!/usr/bin/env python3
"""Finite, mostly exact checks for OccupancyNew478.md.

Run: python3 Submission/check_occupancy_new478.py
This uses only the Python standard library.  The synthetic words in this
script are *not* factorial words.  None of the finite checks is an
asymptotic proof.
"""
from collections import defaultdict
from fractions import Fraction as F
from math import comb, cosh, exp, factorial, isqrt, lgamma, log, pi, sqrt
import cmath
import random


def isprime(p):
    return p >= 2 and all(p % k for k in range(2, isqrt(p) + 1))


def ceil_cuberoot(n):
    a = 0
    b = 1
    while b**3 < n:
        b *= 2
    while b - a > 1:
        c = (a + b) // 2
        if c**3 >= n:
            b = c
        else:
            a = c
    return b


def factorial_values(p):
    values = [1]
    for n in range(1, p):
        values.append(values[-1] * n % p)
    return values


def multiplicities(values, p):
    out = [0] * p
    for a in values:
        out[a] += 1
    return out[1:]


def fibre_bound(q):
    h = ceil_cuberoot(3 * (q - 1))
    value = 1 + F(q - 1, h) + F(h*h - 1, 6)
    return max(2, min(q, value.numerator // value.denominator))


def cheb(n, x):
    if n == 0:
        return F(1)
    a, b = F(1), x
    for _ in range(2, n+1):
        a, b = b, 2*x*b-a
    return b


def binomial_coefficients_of_filter(M, d):
    """Exact b_j=Delta^j Q_d(0), eta, and shifted Chebyshev filter Q_d."""
    u = F(M+1, M-1)
    den = cheb(d, u)

    def Q(x):
        return (1 + cheb(d, F(M+1-2*x, M-1))) / (1+den)

    row = [Q(x) for x in range(d + 1)]
    b = []
    while row:
        b.append(row[0])
        row = [row[i+1] - row[i] for i in range(len(row)-1)]
    return b, 2/(1+den), Q


def log_cheb_coefficient_bound(M, d):
    U = 2*d/sqrt(M-1)
    # log(cosh U), evaluated without overflow for large U.
    log_cosh = U - log(2) + log(1 + exp(-2*U))
    return (log_cosh - log(2*(1-2**(-0.5)))
            + U*U/(2*log(2)))


def collision_gap_counts(values):
    positions = defaultdict(list)
    for i, value in enumerate(values, 1):
        positions[value].append(i)
    q = len(values)
    gaps = [0]*(q+1)
    for inds in positions.values():
        for k, i in enumerate(inds):
            for j in inds[k+1:]:
                gaps[j-i] += 1
    return gaps, positions


def formal_cumulants(mu, K):
    """j! [z^j] log(sum mu_j*z^j), exactly."""
    ell = [F(0)]*(K+1)
    for j in range(1, K+1):
        ell[j] = mu[j] - sum(F(k, j)*ell[k]*mu[j-k]
                             for k in range(1, j))
    return [factorial(j)*ell[j] for j in range(K+1)]


def check_actual_primes():
    primes = [3, 5, 7, 11, 13, 17, 19, 23, 31, 41, 61, 101, 127, 257]
    for p in primes:
        assert isprime(p)
        q = p-1
        word = factorial_values(p)
        r = multiplicities(word[1:], p)
        S = sum(x > 0 for x in r)
        M = fibre_bound(q)
        assert max(r) <= M
        gaps, _ = collision_gap_counts(word[1:])
        assert all(gaps[h] <= h for h in range(1, q))
        assert word[0] == word[1] == word[q-1] == 1 and word[q] == p-1
        for i in range(q+1):
            assert word[i]*word[q-i] % p == (1 if i % 2 else p-1)
        for a in range(1, p):
            ai = pow(a, -1, p)
            ra, rb, rc, rd = r[a-1], r[-a % p-1], r[ai-1], r[-ai % p-1]
            assert ra+rb == rc+rd
            missing = tuple(v == 0 for v in (ra, rb, rc, rd))
            assert sum(missing) != 3
            assert missing not in ((True, True, False, False),
                                   (False, False, True, True))
        for j in range(1, M+2):
            moment = F(sum(comb(x, j) for x in r), q)
            assert moment <= F(comb(M, j), M)
        for d in (1, 2, 3, 4, 5, 7, 8):
            b, eta, Q = binomial_coefficients_of_filter(M, d)
            C = [sum(comb(x, j) for x in r) for j in range(d+1)]
            # Spectral trace = sum_a Q_d(r(a)), including zero fibres.
            trace = sum((Q(x) for x in r), F(0))
            L = q-trace
            assert L == -sum((b[j]*C[j] for j in range(1, d+1)), F(0))
            assert (1-eta)*S <= L <= S
            assert all(0 <= Q(x) <= eta for x in range(1, M+1))
            if d % 2 == 0:
                u = F(M+1, M-1)
                h = d//2
                for x in range(M+2):
                    P = cheb(h, F(M+1-2*x, M-1))/cheb(h, u)
                    assert Q(x) == P**2
            coeff_l1 = sum((abs(x) for x in b), F(0))
            logK = log_cheb_coefficient_bound(M, d)
            assert log(float(coeff_l1)) <= logK + 1e-12
            # Finite numerical check of the explicitly bounded Poisson comparison.
            U = 2*d/sqrt(M-1)
            tail = exp(U*U/(2*log(2))+sqrt(2)-1
                       +(M+1)*log(sqrt(2))-lgamma(M+2))
            delta = max(abs(float(F(C[j],q))-1/factorial(j))
                        for j in range(1,d+1))
            bound = float(eta)+tail+exp(logK)*delta
            assert abs(S/q-(1-exp(-1))) <= bound+1e-12
            partial_tail = exp(-1)*sum(float(abs(Q(x)))/factorial(x)
                                       for x in range(M+1,M+31))
            assert partial_tail <= tail*(1+1e-12)+1e-300
        maxr = max(r)
        mu = [F(sum(comb(x, j) for x in r), q) for j in range(max(4, maxr)+1)]
        for alpha in (F(1,3), F(1,2), F(2,3)):
            Z = sum(((1-alpha)**x for x in r), F(0))/q
            assert Z == sum(((-alpha)**j * mu[j]
                             for j in range(maxr+1)), F(0))
            z = F(q-S, q)
            assert 0 <= Z-z <= (1-alpha)*(1-z)
        kap = formal_cumulants(mu, 4)
        assert kap[1] == 1
        assert kap[2] == 2*mu[2]-1
        assert kap[3] == 6*mu[3]-6*mu[2]+2
        assert kap[4] == 24*mu[4]-24*mu[3]-12*mu[2]**2+24*mu[2]-6
        for K in range(1, min(8, maxr+2)):
            B = sum(((-1)**(j-1)*sum(comb(x, j) for x in r)
                     for j in range(1, K+1)), 0)
            remainder = (-1)**K * sum(comb(x-1, K) for x in r if x >= K+1)
            assert S-B == remainder
            discrepancy = sum(abs(float(F(sum(comb(x,j) for x in r),q))
                                  -1/factorial(j)) for j in range(1,K+2))
            assert abs(S/q-(1-exp(-1))) <= 1/factorial(K+1)+discrepancy+1e-12
    print(f'actual factorials: {len(primes)} primes; exact gap, reflection,')
    print('  collision-filter, heat, cumulant and Bonferroni checks passed')


def inverse_table(p):
    inv = [0]*p
    inv[1] = 1
    for a in range(2, p):
        inv[a] = p - (p//a)*inv[p % a] % p
    return inv


def reflected_synthetic(p, z, seed=None):
    """Build the §6 word on sufficiently large p=1 mod 4, z rational.

    If seed is supplied, permute the generic orbits and randomize both the
    two pair assignment and each pair's orientation, as in the existence proof.
    """
    rng = random.Random(seed) if seed is not None else None
    assert isprime(p) and p % 4 == 1 and F(0) < z < F(1, 2)
    q, m = p-1, (p-1)//2
    inv = inverse_table(p)
    n, den = z.numerator, z.denominator
    k = isqrt(((den - 2*n)*q)//(4*den))
    r = 2*k
    assert k >= 1
    P = (z*q - (r-1))//2
    assert P >= 0
    w = [None]*(q+1)
    w[0], w[q] = 1, p-1
    w[m] = factorial_values(p)[m]
    assert w[m]**2 % p == p-1
    heavy = {1+j*r for j in range(k)}
    assert len(heavy) == k and all(0 < i < m and i % 2 for i in heavy)
    for i in heavy:
        assert w[i] is None and w[q-i] is None
        w[i] = w[q-i] = 1
    selected = [i for i in range(1, q//4)
                if i not in heavy and m-i not in heavy][:P]
    assert len(selected) == P
    paired_anchors = set(selected) | {m-i for i in selected}
    assert len(paired_anchors) == 2*P
    groups = [[i, m-i] for i in selected]
    groups.extend([[i] for i in range(1, m)
                   if i not in heavy and i not in paired_anchors])
    assert len(groups) == m-1-k-P
    assert all(len({i % 2 for i in group}) == 1 for group in groups)
    # Do not use the exceptional orbits or the orbit of 2: w_2 != 2.
    reserve = {1, p-1, w[m], (-w[m]) % p,
               2, p-2, inv[2], (-inv[2]) % p}
    seen = set(reserve)
    orbits = []
    for a in range(1, p):
        if a in seen:
            continue
        orb = {a, (-a) % p, inv[a], (-inv[a]) % p}
        assert len(orb) == 4 and not (orb & seen)
        seen |= orb
        orbits.append(orb)
    assert len(seen) == q
    if rng is not None:
        rng.shuffle(orbits)
    nxt = 0
    for parity in (0, 1):
        gs = [g for g in groups if g[0] % 2 == parity]
        for j in range(0, len(gs), 2):
            assert nxt < len(orbits), (p, z, len(groups), len(orbits))
            unused = set(orbits[nxt])
            nxt += 1
            pairs = []
            while unused:
                a = min(unused)
                b = inv[a] if parity else (-inv[a]) % p
                assert b != a and b in unused
                unused.remove(a)
                unused.remove(b)
                pairs.append((a, b))
            assert len(pairs) == 2
            if rng is not None and rng.getrandbits(1):
                pairs.reverse()
            for group, (a, b) in zip(gs[j:j+2], pairs):
                if rng is not None and rng.getrandbits(1):
                    a, b = b, a
                for i in group:
                    assert w[i] is None and w[q-i] is None
                    w[i], w[q-i] = a, b
    assert all(x is not None for x in w)
    assert w[0] == w[1] == w[q-1] == 1 and w[q] == p-1 and w[2] != 2
    assert all(w[i]*w[q-i] % p == (1 if i % 2 else p-1)
               for i in range(q+1))
    gaps, positions = collision_gap_counts(w[1:])
    assert all(gaps[d] <= d for d in range(1, q)), (
        p, z, [(d,gaps[d]) for d in range(1,q) if gaps[d] > d][:5])
    S = len(positions)
    C2 = sum(comb(len(xs), 2) for xs in positions.values())
    C3 = sum(comb(len(xs), 3) for xs in positions.values())
    assert len(positions[1]) == r
    assert q-S == r-1+2*P
    assert C2 == comb(r, 2)+2*P
    assert C3 == comb(r, 3)
    assert S-(q-C2) == comb(r-1, 2)
    third_remainder = -comb(r-1, 3) if r >= 4 else 0
    assert S-(q-C2+C3) == third_remainder
    return S, C2, C3, r, P, w


def max_character_sum(word, p):
    """Finite O(q^2) floating-point check, not used in any proof."""
    q = p-1
    factors, n, f = [], q, 2
    while f*f <= n:
        if n % f == 0:
            factors.append(f)
            while n % f == 0:
                n //= f
        f += 1
    if n > 1:
        factors.append(n)
    g = next(a for a in range(2,p)
             if all(pow(a,q//ell,p) != 1 for ell in factors))
    counts = [0]*p
    for a in word[1:]:
        counts[a] += 1
    sequence = []
    a = 1
    for _ in range(q):
        sequence.append(counts[a])
        a = a*g % p
    assert a == 1
    largest = 0.0
    for j in range(1,q):
        phase = cmath.exp(2j*pi*j/q)
        power, value = 1+0j, 0j
        for count in sequence:
            value += count*power
            power *= phase
        largest = max(largest, abs(value))
    return largest


def check_all_interval_energy(word):
    """Exhaustive exact O(q^2) finite check of the synthetic energy cap."""
    q = len(word)-1
    largest = 0.0
    for lo in range(1, q+1):
        counts = {}
        energy = 0
        for hi in range(lo, q+1):
            a = word[hi]
            old = counts.get(a, 0)
            energy += 2*old+1
            counts[a] = old+1
            N = hi-lo+1
            assert energy <= 18*N
            largest = max(largest, energy/N)
    return largest


def check_synthetic():
    ps = (1009, 4001, 10009, 40009)
    zs = (F(1,10), F(1,5), F(1,3), F(2,5), F(9,20))
    for p in ps:
        for z in zs:
            S, C2, C3, r, P, w = reflected_synthetic(
                p, z, seed=1000003*p+19*z.numerator+z.denominator)
            q = p-1
            # These only verify exact identities, not their asymptotic limits.
            assert abs(F(q-S, q)-z) < F(2, q)
            assert abs(F(C2,q)-F(1,2)) <= F(4*r+2, q)
            # Numerical sanity check near the complex root used in Rouché's proof.
            def G(u):
                return 1-F(1,q)+(1-F(r,q))*u+F(2*P,q)*u*u+(1+u)**r/q
            def dG(u):
                return 1-F(r,q)+F(4*P,q)*u+r*(1+u)**(r-1)/q
            u = cmath.exp((log(q)+pi*1j)/r)-1
            for _ in range(30):
                u -= G(u)/dG(u)
                if abs(G(u)) < 1e-10:
                    break
            assert abs(G(u)) < 1e-9
            if p == 1009 and z == F(1,5):
                energy_ratio = check_all_interval_energy(w)
                maximum = max_character_sum(w, p)
                assert maximum < 5*sqrt(q*log(2*q))
                print('  exhaustive synthetic interval-energy ratio:',
                      f'{energy_ratio:.4f}')
                print('  synthetic full-interval character sanity ratio:',
                      f'{maximum/sqrt(q*log(2*q)):.4f}')
    for p in ps:
        q = p-1
        fourth_root = 1
        while fourth_root**4 < q:
            fourth_root += 1
        tiny = F(1, fourth_root)
        for z in (tiny, F(1,2)-tiny):
            S, C2, C3, r, P, _ = reflected_synthetic(p, z, seed=p+17)
            assert abs(F(q-S, q)-z) < F(2, q)
            assert abs(F(C2, q)-F(1,2)) <= F(4*r+2, q)
    print(f'synthetic reflected words: {len(ps)*len(zs)} fixed-z and '
          f'{2*len(ps)} endpoint-scaling checks passed;')
    print('  all gap caps, recurrence failure, and exact support/C2/C3 verified')
    print('  complex-root and character checks are numerical, not proofs')


def check_filter_coefficient_grid():
    for M in (2, 3, 4, 7, 11, 37, 100, 1000, 10000):
        for d in (1, 2, 3, 4, 5):
            b, eta, Q = binomial_coefficients_of_filter(M, d)
            norm = sum((abs(x) for x in b), F(0))
            assert log(float(norm)) <= log_cheb_coefficient_bound(M, d) + 1e-12
            assert eta <= 1
            assert Q(0) == 1
            # Polynomial growth step used to bound the unbounded reference tail.
            U = 2*d/sqrt(M-1)
            for r in (M+1, M+2, 2*M+1):
                v = abs(Q(r))
                assert log(float(v)) <= U*sqrt(r)+1e-12
    print('filter coefficient/growth checks on 45 additional (M,d) pairs passed')


if __name__ == '__main__':
    check_actual_primes()
    check_filter_coefficient_grid()
    check_synthetic()
    print('All finite verification checks passed (not asymptotic proofs).')
