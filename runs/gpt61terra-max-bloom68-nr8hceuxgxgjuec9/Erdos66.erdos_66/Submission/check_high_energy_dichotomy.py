#!/usr/bin/env python3
"""Finite exact checks for HighEnergyDichotomy.md; these are not asymptotic proofs."""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from math import floor, isqrt, log, sqrt


def diff_counts(s):
    return Counter(a-b for a in s for b in s)


def energy(s):
    return sum(v*v for v in diff_counts(s).values())


def primes_below(n):
    sieve = bytearray(b'\x01') * (n+1)
    sieve[0:2] = b'\x00\x00'
    for p in range(2, isqrt(n)+1):
        if sieve[p]:
            sieve[p*p:n+1:p] = b'\x00' * (((n-p*p)//p)+1)
    return [p for p in range(2, n+1) if sieve[p]]


def test_exact_collective_identity():
    tested = 0
    rho = Fraction(7, 8)
    N = 7
    for mask in range(1, 1 << (N+1)):
        A = [i for i in range(N+1) if mask & (1 << i)]
        clusters = [A[::2], A[1::2]]
        clusters = [s for s in clusters if s]
        d = Counter()
        for s in clusters:
            d.update(diff_counts(s))
        Q = sum(x*x for x in d.values())
        lhs = sum((Fraction(mult) * rho**(a+b)
                   for h, mult in d.items()
                   for a in A for b in A if a-b == h), Fraction())
        rhs = sum((rho**(a+b) for s in clusters for x in s for y in s
                   for a in A for b in A if x-y == a-b), Fraction())
        assert lhs == rhs
        assert lhs >= rho**(2*N) * Q
        # The sum-energy identity is valid without cyclic wrap.
        sums = Counter(a+b for a in A for b in A)
        assert sum(x*x for x in sums.values()) == energy(A)
        tested += 1
    return tested


def test_sidon_reflections():
    cases = 0
    for q in primes_below(37):
        if q == 2:
            continue
        for k in range(1, q+1):
            T = 100*q*q + 1  # odd, with separated sum ranges
            origin = (T+3)//4
            U = {origin + 2*q*i + (i*i % q) for i in range(k)}
            V = {T-u for u in U}
            assert len(U) == len(V) == k and not U.intersection(V)
            assert min(U) >= T/4 and max(U) <= T/3
            assert energy(U) == 2*k*k-k
            Y = U | V
            reps = sum(1 for a in Y for b in Y if a+b == T)
            assert reps == 2*k
            assert energy(Y) == 12*k*k-6*k
            if k >= 2:
                assert min(b-a for a, b in zip(sorted(U), sorted(U)[1:])) >= q+1
            cases += 1
    return cases


def test_prime_step_entropy():
    cases = 0
    for m in range(2, 10):
        for count in range(1, 7):
            ps = [p for p in primes_below(100) if p > m][:count]
            clusters = []
            occupied = set()
            for i, p in enumerate(ps):
                t = 23*i
                while any(t+j*p in occupied for j in range(m)):
                    t += 1
                C = {t+j*p for j in range(m)}
                assert not C.intersection(occupied)
                occupied |= C
                clusters.append(C)
            for i in range(count):
                for j in range(i):
                    assert (set(diff_counts(clusters[i])) & set(diff_counts(clusters[j]))) == {0}
            d = Counter()
            for C in clusters:
                assert energy(C) == (2*m**3+m)//3
                d.update(diff_counts(C))
            Q = sum(x*x for x in d.values())
            expected = (count*m)**2 + count*(2*m**3+m-3*m*m)//3
            assert Q == expected
            cases += 1
    return cases


def test_quantile_block():
    # A moderate finite instance of the quantile/greedy placement, not a limit test.
    M, K, delta = 1 << 18, 2.0, 0.4
    def g(x):
        return K*sqrt(x*log(x))
    def inverse_g(y):
        lo, hi = M, 2*M
        while lo < hi:
            mid = (lo+hi)//2
            if g(mid) < y:
                lo = mid+1
            else:
                hi = mid
        return lo
    m = floor(delta*log(M))
    k = floor((g(2*M)-g(M))/m)
    ps = [p for p in primes_below(10000) if p > m][:k]
    assert len(ps) == k
    w, b = (m-1)*ps[-1], k*m*m
    D = w+b+2
    assert D < M
    low, high = g(M), g(2*M-D)
    occupied = set()
    for i, p in enumerate(ps, 1):
        v = inverse_g(low+i*(high-low)/k)
        t = v
        while any(t+j*p in occupied for j in range(m)):
            t += 1
        assert t <= v+b
        C = {t+j*p for j in range(m)}
        assert not C.intersection(occupied)
        assert min(C) >= M and max(C) < 2*M
        occupied |= C
    assert len(occupied) == k*m
    ordered = sorted(occupied)
    j = 0
    max_err = 0.0
    for x in range(M, 2*M+1):
        while j < len(ordered) and ordered[j] <= x:
            j += 1
        max_err = max(max_err, abs(j-(g(x)-g(M))))
    assert max_err < 10*log(M)**2
    return m, k, round(max_err, 3), round(max_err/log(M)**2, 4)


def test_nested_quantiles():
    # Four compatible actual blocks, with one globally increasing prime list.
    K, delta, first_j = 2.0, 0.4, 18
    def g(x):
        return K*sqrt(x*log(x))
    ps = primes_below(100000)
    pidx = 0
    all_points = set()
    nonzero_differences = set()
    P = Q_nonzero = 0
    peak = 0.0
    crossing_max = 0
    for j in range(first_j, first_j+4):
        M = 1 << j
        m = floor(delta*log(M))
        k = floor((g(2*M)-g(M))/m)
        while ps[pidx] <= m:
            pidx += 1
        pblock = ps[pidx:pidx+k]
        assert len(pblock) == k
        pidx += k
        w, b = (m-1)*pblock[-1], k*m*m
        margin = w+b+2
        assert margin < M
        left, right = g(M), g(2*M-margin)
        stage_points = set()
        stage_intervals = []
        for i, p in enumerate(pblock, 1):
            value = left + i*(right-left)/k
            lo, hi = M, 2*M
            while lo < hi:
                mid = (lo+hi)//2
                if g(mid) < value:
                    lo = mid+1
                else:
                    hi = mid
            v = t = lo
            while any(t+r*p in stage_points for r in range(m)):
                t += 1
            assert t <= v+b
            C = {t+r*p for r in range(m)}
            assert min(C) >= M and max(C) < 2*M
            assert not C.intersection(stage_points | all_points)
            stage_points |= C
            stage_intervals.append((min(C), max(C)))
            for r in range(1, m):
                assert r*p not in nonzero_differences
                nonzero_differences.add(r*p)
            P += m*m
            Q_nonzero += (2*m**3+m)//3-m*m
        assert len(stage_points) == k*m
        all_points |= stage_points
        ordered = sorted(all_points)
        for sample in range(101):
            x = M + sample*M//100
            observed = bisect_right(ordered, x)
            expected = g(x)-g(1 << first_j)
            peak = max(peak, abs(observed-expected)/log(M)**3)
            crossing = m*sum(lo <= x < hi for lo, hi in stage_intervals)
            crossing_max = max(crossing_max, crossing)
            assert crossing <= 10*log(M)**2
        assert peak < 1
    B = len(all_points)
    Q = B*B+Q_nonzero
    assert Q >= B*B and P*P >= Q
    return B, len(nonzero_differences), round(peak, 5), crossing_max


def test_reflection_deletion():
    count = 0
    for T in range(3, 26, 2):
        # One independent decision for each reflection pair.
        for mask in range(1 << min((T+1)//2, 8)):
            pairs = [(i, T-i) for i in range(min((T+1)//2, 8)) if mask & (1 << i)]
            A = {v for pair in pairs for v in pair}
            for keep in range(len(pairs)+1):
                deleted = {large for _, large in pairs[keep:]}
                B = A-deleted
                r = sum(1 for a in B for b in B if a+b == T)
                assert r == 2*keep
                count += 1
    return count


def main():
    print('exact weighted collective identities:', test_exact_collective_identity())
    print('Sidon/reflection energy cases:', test_sidon_reflections())
    print('diversified prime-step AP cases:', test_prime_step_entropy())
    m, k, err, ratio = test_quantile_block()
    print(f'quantile block: m={m}, k={k}, max discrepancy={err}, discrepancy/log(M)^2={ratio}')
    points, diffs, nested_ratio, crossing = test_nested_quantiles()
    print(f'four nested quantile blocks: {points} points, {diffs} distinct positive AP differences, sampled max discrepancy/log(M)^3={nested_ratio}, max crossing budget={crossing}')
    print('exact odd-target deletion cases:', test_reflection_deletion())
    print('Finite checks passed; BSG, probabilistic, and limiting claims are proved separately.')


if __name__ == '__main__':
    main()
