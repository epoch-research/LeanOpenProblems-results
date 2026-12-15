#!/usr/bin/env python3
"""Finite checks for GapTraceRichEnergy478.md; these are not proofs.

No dependencies.  The incidence theorem itself is not checked by enumeration.
"""
from collections import Counter, defaultdict
from itertools import combinations
from math import comb, factorial, isclose, pi, sin, sqrt, tan
from random import Random


def primes_below(n):
    sieve = bytearray(b'\x01') * n
    if n > 0:
        sieve[0] = 0
    if n > 1:
        sieve[1] = 0
    for i in range(2, int(sqrt(n - 1)) + 1):
        if sieve[i]:
            sieve[i*i:n:i] = bytes((n - 1 - i*i) // i + 1)
    return [i for i in range(n) if sieve[i]]


def facs(p):
    f = [1]
    for n in range(1, p):
        f.append(f[-1] * n % p)
    return f


def check_gap_traces(p):
    q, mod2, f = p - 1, p * p, facs(p)
    r = Counter(f[1:])
    c2 = sum(v * (v - 1) // 2 for v in r.values())
    r1 = r[1]
    rho_sum = 0
    fermat_sum = 0
    first_trace_integer = 0
    inv_trace = 0
    t2 = t3 = 0
    all_traces = [0] * q if p <= 43 else None
    fact = 1
    for d in range(1, p):
        fact *= d
        row_sum = 0
        row_inv = 0
        roots = 0
        # These are exactly the nonwrapping, nonzero field evaluations.
        for x in range(p - d):
            prod = 1
            for j in range(1, d + 1):
                prod *= x + j
            assert prod % p == f[x + d] * pow(f[x], -1, p) % p
            v = prod % p
            roots += v == 1
            row_sum += prod
            row_inv += pow(prod, -1, p)
            t2 = (t2 + v*v) % p
            t3 = (t3 + v*v*v) % p
            if all_traces is not None:
                power = 1
                for s in range(1, q):
                    power = power * v % p
                    all_traces[s] = (all_traces[s] + power) % p
            fermat_sum += (1 - pow(prod - 1, p * q, mod2)) % mod2
        assert row_sum == fact * comb(p, d + 1)
        assert roots <= d
        assert row_inv % p == (0 if d & 1 else
                                2 * pow((d - 1) * factorial(d - 1), -1, p) % p)
        rho_sum += roots
        first_trace_integer += row_sum
        inv_trace += row_inv
    assert rho_sum == c2 + r1
    assert fermat_sum % mod2 == rho_sum < mod2
    assert first_trace_integer % p == p - 1
    W = (factorial(q) + 1) // p
    correction = sum(((-1) ** d) * factorial(d) * pow(d + 1, -1, p)
                     for d in range(1, p - 1)) % p
    assert first_trace_integer % mod2 == (-1 + p * (W + correction)) % mod2
    A = sum(f) % p
    B = sum((-1) ** n * f[n] for n in range(p)) % p
    assert A * B % p == (1 - inv_trace) % p
    vander = sum(comb(2*k, k) * pow(factorial(k), -2, p)
                 for k in range(q//2 + 1)) % p
    dixon = -sum((-1)**n * factorial(3*n) * pow(factorial(n), -3, p)
                 * pow(factorial(2*n), -3, p)
                 for n in range(q//3 + 1)) % p
    assert (t2, t3) == (vander, dixon)
    a, total_a = 1, 1
    for k in range(q//2):
        a = a * 2 * (2*k+1) * pow((k+1)**3, -1, p) % p
        total_a = (total_a + a) % p
    b, total_b = 1, 1
    for n in range(q//3):
        b = (-b * 3 * (3*n+1) * (3*n+2)
             * pow(8*(n+1)**5*(2*n+1)**3, -1, p)) % p
        total_b = (total_b + b) % p
    assert (total_a, -total_b % p) == (t2, t3)
    if all_traces is not None:
        for s in range(1, q):
            franel = sum((-1)**(s*(k+1)) * pow(factorial(k), -s, p)
                         * sum((-1)**(s*x)*comb(k, x)**s for x in range(k+1))
                         for k in range(q)) % p
            assert all_traces[s] == franel
        assert (-sum(all_traces)) % p == rho_sum % p
    return c2, rho_sum


def triples_incidence(p, f, B):
    q, K = p - 1, len(B)
    inv = {pow(b, -1, p) for b in B}
    reps = Counter((b*b*x+b) % p for b in B for x in inv)
    U = sum(reps[z] for z in B)
    triples = [n for n in range(2, q)
               if f[n-1] in B and f[n] in B and f[n+1] in B]
    assert len(triples) <= U
    pairs = [(f[n], pow(f[n-1], -1, p)) for n in triples]
    assert len(set(pairs)) == len(pairs)
    assert all((b*b*x+b) % p in B for b, x in pairs)
    M = sum(x in B for x in f[1:])
    assert len(triples) >= 3 * M - 2 * q - 2
    lines = Counter()
    for b in B:
        for c in B:
            if b != c:
                slope = (b * pow(c, -1, p)) ** 2 % p
                intercept = (b-c) * pow(c*c, -1, p) % p
                assert intercept != 0
                lines[(slope, intercept)] += 1
    assert not lines or max(lines.values()) <= 2
    incidences_weighted = sum(mult * sum((s*x + t) % p in inv for x in inv)
                              for (s, t), mult in lines.items())
    energy = sum(v*v for v in reps.values())
    assert energy == K*K + incidences_weighted
    assert U*U <= K*energy


def windows(p, f, B, H, verify_direct):
    q = p - 1
    freq = Counter(x for x in f[1:] if x in B)
    M = sum(freq.values())
    E = sum(r*r for r in freq.values())
    w = [sin(pi * (j + 1) / (H + 1)) for j in range(H)]
    W = sum(w)
    c = [0] * H
    for d in range(1, min(H, q)):
        c[d] = sum(f[n] == f[n+d] and f[n] in B
                   for n in range(1, q-d+1))
        assert c[d] <= d
    sm = M * sum(t*t for t in w)
    sm += 2 * sum(c[d] * sum(w[j]*w[j+d] for j in range(H-d))
                  for d in range(1, H))
    if verify_direct:
        direct = 0.0
        for s in range(2-H, q+1):
            local = defaultdict(float)
            for i in range(max(1, s), min(q, s+H-1)+1):
                if f[i] in B:
                    local[f[i]] += w[i-s]
            direct += sum(z*z for z in local.values())
        assert isclose(sm, direct, rel_tol=2e-11, abs_tol=2e-9)
    assert W*W*E <= (q+H-1)*sm + 1e-8 * (1 + W*W*E)
    simplified = ((q+H-1)*(H+1)/4
                  * (1+(2*M-1)*tan(pi/(2*(H+1)))**2))
    assert E <= simplified + 1e-9 * (1 + E)


def main():
    rng = Random(478_2026)
    ps = [p for p in primes_below(102) if p > 2]
    for p in ps:
        check_gap_traces(p)
    cases = 0
    # Exhaust all B for p <= 11, and use independent random B beyond that.
    for p in [p for p in primes_below(42) if p > 2]:
        q, f = p-1, facs(p)
        allvals = list(range(1, p))
        if p <= 11:
            subsets = [set(c) for k in range(q+1)
                       for c in combinations(allvals, k)]
        else:
            subsets = [set() , set(allvals)]
            subsets += [{x for x in allvals if rng.randrange(3) == 0}
                        for _ in range(30)]
            rr = Counter(f[1:])
            subsets += [{a for a,v in rr.items() if v >= t} for t in range(1, 6)]
        for B in subsets:
            triples_incidence(p, f, B)
            Hs = {1, 2, 3, q, max(1, round(pi*sqrt(q/3)))}
            for H in Hs:
                windows(p, f, B, H, verify_direct=(cases % 23 == 0))
            cases += 1
    print(f'gap trace, mod-p^2 lift and endpoints verified for {len(ps)} odd primes through {ps[-1]}')
    print(f'incidence multiplicities, heavy-mass combinatorics and sine-window bounds verified for {cases} (p,B) cases')
    print('p  C2  inclusive_gap_roots')
    for p in (5, 7, 13, 23, 59, 101):
        c2, roots = check_gap_traces(p)
        print(f'{p:3d} {c2:3d} {roots:4d}')
    print('baseline coefficient:', pi/(4*sqrt(2)))
    print('new coefficient:     ', pi/(4*sqrt(3)))
    print('remainder exponent:  ', 34/23)


if __name__ == '__main__':
    main()
