#!/usr/bin/env python3
"""Exact finite checks for NestedMomentCounterexample.md (standard library only).

All logarithmic comparisons use rational upper/lower bounds, not floating
point.  The variance and fourth central moment are certified for 83 nested
horizons for the original set and 83 for its positive-integer translate.
"""
from fractions import Fraction as Q

A = (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 22, 29, 40, 49, 55,
     59, 65, 68, 74, 78, 84, 90, 96, 102, 109)
D = 10**10
TERMS = 25


def log_series(u):
    """Bounds for 2*atanh(u), valid for rational 0 <= u < 1."""
    u2 = u * u
    power = u
    part = Q(0)
    for j in range(TERMS):
        part += power / (2*j + 1)
        power *= u2
    part *= 2
    rem = 2 * power / ((2*TERMS + 1) * (1-u2))
    return part, part + rem


LOG2_LO, LOG2_HI = log_series(Q(1, 3))


def log_bounds(n):
    k = n.bit_length() - 1
    power2 = 1 << k
    lo, hi = log_series(Q(n-power2, n+power2))
    return k*LOG2_LO + lo, k*LOG2_HI + hi


def floor_fraction(x):
    return x.numerator // x.denominator


def run():
    r = [0] * 114
    for a in A:
        for b in A:
            if a+b <= 113:
                r[a+b] += 1

    # l[n]/D <= log n <= (l[n]+1)/D.  Both strict relative
    # 1/2 bounds and the sqrt(log n) envelope are checked exactly.
    l = [0] * 114
    for n in range(16, 114):
        lo, hi = log_bounds(n)
        lower = floor_fraction(D*lo)
        upper = floor_fraction(D*hi)
        assert lower == upper, (n, lower, upper)
        l[n] = lower
        assert 2 <= r[n] <= 6
        assert 2*D*r[n] > lower + 1
        assert 2*D*r[n] < 3*lower
        for endpoint in (Q(lower, D), Q(lower+1, D)):
            # The function (r-t)^2-t is convex in t.
            assert (r[n]-endpoint)**2 < endpoint

    min_gap = None
    max_ratio = None
    max_deviation = Q(0)
    # For each horizon N: a_n = r(n)-l[n]/D and
    # t_n = m*D*(a_n - mean(a)).
    for N in range(31, 114):
        values = [D*r[n] - l[n] for n in range(16, N+1)]
        m = len(values)
        total = sum(values)
        centered = [m*x-total for x in values]
        sum2 = sum(x*x for x in centered)
        sum4 = sum(x**4 for x in centered)
        variance = Q(sum2, m**3 * D**2)
        fourth = Q(sum4, m**5 * D**4)
        max_centered = max(Q(abs(x), m*D) for x in centered)
        assert max_centered <= 10
        max_deviation = max(max_deviation, max_centered)

        # Centering adds at most 2/D to each error from log rounding.
        # The variance perturbation is <= 40/D+4/D^2, and the fourth
        # moment perturbation is <= 8*(10+2/D)^3/D.
        dv = Q(40, D) + Q(4, D**2)
        dw = Q(8, D) * (Q(10) + Q(2, D))**3
        assert variance > dv
        assert fourth + dw < Q(247, 125) * (variance-dv)**2
        gap = 2*variance**2-fourth
        ratio = fourth/variance**2
        if min_gap is None or gap < min_gap[0]:
            min_gap = (gap, N)
        if max_ratio is None or ratio > max_ratio[0]:
            max_ratio = (ratio, N)

    # A fully positive-integer version is obtained by translating A by 1.
    # Its logarithmic target changes, so certify it separately.
    positive = tuple(a+1 for a in A)
    r_pos = [0] * 116
    for a in positive:
        for b in positive:
            if a+b <= 115:
                r_pos[a+b] += 1
    l_pos = [0] * 116
    for n in range(18, 116):
        lo, hi = log_bounds(n)
        low, high = floor_fraction(D*lo), floor_fraction(D*hi)
        assert low == high
        l_pos[n] = low
        assert 2 <= r_pos[n] <= 6
        # 0.49 log n < r(n) < 1.51 log n.
        assert 100*D*r_pos[n] > 49*(low+1)
        assert 100*D*r_pos[n] < 151*low
        for endpoint in (Q(low, D), Q(low+1, D)):
            assert (r_pos[n]-endpoint)**2 < Q(10201, 10000)*endpoint
    for N in range(33, 116):
        values = [D*r_pos[n]-l_pos[n] for n in range(18, N+1)]
        m = len(values)
        total = sum(values)
        centered = [m*x-total for x in values]
        variance = Q(sum(x*x for x in centered), m**3*D**2)
        fourth = Q(sum(x**4 for x in centered), m**5*D**4)
        assert max(Q(abs(x), m*D) for x in centered) <= 10
        dv = Q(40, D) + Q(4, D**2)
        dw = Q(8, D) * (Q(10)+Q(2, D))**3
        assert variance > dv
        assert fourth+dw < Q(1999, 1000)*(variance-dv)**2
    print('Positive translate: certified |r-log| < min(0.51 log, 1.01 sqrt(log)) on 18..115,')
    print('and central fourth/variance^2 < 1999/1000 for all nested horizons 33..115.')

    # Exact fourth cumulant of cos(2 log U), U uniform on (0,1).
    g = [Q(1, 1+4*k*k) for k in range(1, 5)]
    m1 = g[0]
    m2 = (1+g[1])/2
    m3 = (3*g[0]+g[2])/4
    m4 = (3+4*g[1]+g[3])/8
    variance = m2-m1*m1
    fourth = m4-4*m1*m3+6*m1*m1*m2-3*m1**4
    cumulant = fourth-3*variance**2
    assert variance == Q(208, 425)
    assert cumulant == -Q(27400704, 86880625)
    ratio = Q(3) + 1296*cumulant/(2+36*variance)**2
    assert ratio == Q(16202321427, 8360049841) < 2

    print('Certified 2 <= r(n) <= 6 and |r(n)-log n| < min(log n/2, sqrt(log n)) for 16 <= n <= 113.')
    print('Certified central fourth/variance^2 < 247/125 for every horizon 31 <= N <= 113.')
    print('Rounded-log maximum ratio:', float(max_ratio[0]), 'at N =', max_ratio[1])
    print('Rounded-log minimum gap 2*v^2-w:', float(min_gap[0]), 'at N =', min_gap[1])
    print('Maximum rounded-log centered deviation:', float(max_deviation))
    print('Exact limiting mixture variance, fourth cumulant:', variance, cumulant)
    print('Exact limiting empirical kurtosis:', ratio, '=', float(ratio))


if __name__ == '__main__':
    run()
