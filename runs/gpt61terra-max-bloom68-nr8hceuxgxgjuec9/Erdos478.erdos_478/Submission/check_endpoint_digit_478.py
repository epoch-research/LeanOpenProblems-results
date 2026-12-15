#!/usr/bin/env python3
"""Finite checks for EndpointDigitTransference478.md; no asymptotic claim.

Only the standard library is used.  All set memberships are computed directly
in F_p; no generic-real factorial-digit simulation is used.
"""

import cmath
import math


def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, math.isqrt(p) + 1))


def tables(p):
    assert is_prime(p)
    N = p - 1
    f = [1] * (N + 1)
    x = [1] * (N + 1)
    for n in range(1, N + 1):
        f[n] = f[n - 1] * n % p
    x[N] = pow(f[N], p - 2, p)
    for n in range(N, 0, -1):
        x[n - 1] = n * x[n] % p
    assert f[N] == p - 1 and x[N - 1] == 1
    return f, x


def prime_divisors(n):
    out = []
    for d in range(2, math.isqrt(n) + 1):
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
    if n > 1:
        out.append(n)
    return out


def primitive_root(p):
    N = p - 1
    divs = prime_divisors(N)
    return next(g for g in range(2, p)
                if all(pow(g, N // d, p) != 1 for d in divs))


def check_multiplicative_fourier(p, lag, x, weights, expected):
    N = p - 1
    g = primitive_root(p)
    logs = [0] * p
    z = 1
    for k in range(N):
        logs[z] = k
        z = z * g % p
    assert z == 1
    nonprincipal = 0j
    principal = 0.0
    seen = set()
    for n in range(1, N):
        if n > lag:
            seen.add(x[n - lag])
        principal += weights[n] * len(seen) * (1 / N - 1 / p)
    for k in range(1, N):
        char = [0j] + [cmath.exp(2j * math.pi * k * logs[a] / N)
                        for a in range(1, p)]
        seen = set()
        coefficient = 0j
        for n in range(1, N):
            if n > lag and x[n - lag] not in seen:
                seen.add(x[n - lag])
                coefficient += char[x[n - lag]].conjugate() / N
            nonprincipal += weights[n] * coefficient * char[x[n + 1]]
    assert abs(expected - (nonprincipal + principal)) < 1e-8 * p



def check_actual_sign_balance(p, x):
    N, q = p - 1, (p - 1) / p
    old_even, old_odd, old_all, old_twisted = set(), set(), set(), set()
    D, W, total = [0], 0.0, 0
    before_final = None
    for m in range(1, N + 1):
        same = old_even if m % 2 == 0 else old_odd
        opposite = old_odd if m % 2 == 0 else old_even
        E = int(x[m] in same)
        op, om = int(x[m] in opposite), int((-x[m]) % p in opposite)
        twisted = ((-1 if m % 2 else 1) * x[m]) % p
        R, T = int(x[m] in old_all), int(twisted in old_twisted)
        assert R - T == (1 - E) * (op - om)
        if m >= 2:
            W += q ** (N - m) * (R - T)
            total += R - T
        if m == N:
            before_final = set(old_all)
        same.add(x[m])
        old_all.add(x[m])
        old_twisted.add(twisted)
        D.append(len(old_all) - len(old_twisted))
    suffix = set()
    for m in range(1, N + 1):
        suffix.add(x[N - m])
        assert D[m] == len({x[j] for j in range(1, m + 1)}) - len(suffix)
        if m < N:
            assert abs(D[m]) <= min(m - 1, N - m - 1)
    assert D[N] == int(p - 1 not in before_final) and total == -D[N]
    rhs = -D[N] + sum(q ** (N - m - 1) * D[m] / p for m in range(2, N))
    assert abs(W - rhs) < 1e-8 * p

def brute(p):
    f, x = tables(p)
    N = p - 1
    lag = int(p ** (3 / 8))
    beta = (p - 1) / p
    weights = [0.0] + [beta ** (N - 1 - n) for n in range(1, N)]
    first = [False] * (N + 1)
    seen = set()
    for j in range(1, N + 1):
        first[j] = x[j] not in seen
        seen.add(x[j])

    cut = N // 2
    future = set(x[cut + 1:N + 1])
    assert 1 in future and len(future) <= cut
    preload = [1] + sorted(future - {1})
    prior, old, artificial = set(), set(), set()
    endpoint = delayed = sampling = short_hits = 0.0
    weighted_short = weighted_size_change = 0.0
    principal_fake = selected_bias = eligible_weight = 0.0
    forced_recent = {d: 0 for d in (0, 2, 3)}
    forced_zero = 0
    recurrence_checks = 0
    for n in range(1, N):
        w = weights[n]
        prior.add(x[n])
        if n > lag:
            old.add(x[n - lag])
        if n <= len(preload):
            artificial.add(preload[n - 1])
        assert len(artificial) <= n
        if n >= cut:
            assert artificial == future
            assert x[n + 1] in artificial
            assert artificial | {x[n + 1]} == artificial

        P = {(1 - d) * x[n + 1] % p for d in range(n + 1)}
        assert len(P) == n + 1
        K, K_old, K_fake = (len(P & z) for z in (prior, old, artificial))
        R, R_old = int(x[n + 1] in prior), int(x[n + 1] in old)
        short_hits += R - R_old
        weighted_short += w * (R - R_old)
        weighted_size_change += w * (len(prior) - len(old)) / p
        endpoint += w * (R - K / (n + 1))
        delayed += w * (R_old - len(old) / p)
        sampling += w * (K / (n + 1) - len(prior) / p)
        principal_fake += w * (int(x[n + 1] in artificial) - K_fake / (n + 1))
        assert R_old == sum(first[j] and f[n + 1] * x[j] % p == 1
                            for j in range(1, max(1, n - lag + 1)))

        if n >= lag + 2:
            ds = [(1 - f[n + 1] * x[n - lag - i]) % p for i in range(2)]
            available = [d for d in ds if d <= n]
        else:
            available = []
        d = available[0] if available else 0
        assert 0 <= d <= n
        hit = int((1 - d) * x[n + 1] % p in old)
        if available:
            assert hit == 1
            eligible_weight += w
            forced_zero += int(d == 0)
        selected_bias += w * (hit - K_old / (n + 1))

        if n >= (p + 1) // 2:
            d = p - n
            assert 0 <= d <= n
            assert (1 - d) * x[n + 1] % p == x[n] and x[n] in prior

        recent = set(x[max(1, n - lag + 1):n + 1])
        for d in forced_recent:
            forced_recent[d] += int((1 - d) * x[n + 1] % p in recent)

        if n + 1 < N:
            digits = {(1 - f[n + 1] * a) % p for a in prior}
            next_prior = prior | {x[n + 1]}
            next_digits = {(1 - f[n + 2] * a) % p for a in next_prior}
            assert next_digits == ({((n + 2) * d - (n + 1)) % p for d in digits}
                                   | {(-(n + 1)) % p})
            recurrence_checks += 1

    assert short_hits <= lag * (lag + 1) // 2
    assert forced_zero <= 2 * lag + 3
    assert all(v <= lag * (lag + 1) // 2 for v in forced_recent.values())
    assert abs(endpoint - delayed - (weighted_short - weighted_size_change - sampling)) < 1e-8
    assert abs(endpoint - delayed) <= (lag * (lag + 1) / 2 + lag + abs(sampling) + 1e-9)
    early = sum(weights[n] * n / p for n in range(1, cut))
    late = (1 - cut / p) * sum(weights[n] for n in range(cut, N))
    # Compare the artificial endpoint-minus-baseline directly to the proven lower bound.
    fake_set, fake_E = set(), 0.0
    for n in range(1, N):
        if n <= len(preload):
            fake_set.add(preload[n - 1])
        fake_E += weights[n] * (int(x[n + 1] in fake_set) - len(fake_set) / p)
    assert fake_E >= late - early - 1e-9
    if p <= 211:
        check_multiplicative_fourier(p, lag, x, weights, delayed)
    check_actual_sign_balance(p, x)
    print(f"p={p:5d} L={lag:3d} short={int(short_hits):3d} "
          f"selected_bias/p={selected_bias/p:+.5f} "
          f"elig_weight/p={eligible_weight/p:.5f} "
          f"true_Z/p={endpoint/p:+.5f} fake_Z/p={principal_fake/p:+.5f} "
          f"digit_recurrences={recurrence_checks}")


def synthetic_wilson(p):
    """Check the Wilson-reflective, fixed-gap-bound model from Section 3."""
    assert is_prime(p) and p % 8 == 1 and p >= 17
    N, r = p - 1, (p - 1) // 4
    assert r % 2 == 0
    iota = next(a for a in range(2, p) if a * a % p == p - 1)
    used = {1, p - 1, iota, (-iota) % p}
    generic = []
    for a in range(1, p):
        if a in used:
            continue
        inv = pow(a, -1, p)
        orbit = {a, (-a) % p, inv, (-inv) % p}
        assert len(orbit) == 4
        used.update(orbit)
        generic.append(a)
    assert len(generic) == r - 1
    reps = [None] * (r + 1)
    reps[1], reps[r // 2] = 1, iota
    for k in range(1, r + 1):
        if reps[k] is None:
            reps[k] = generic.pop()
    shift = lambda k: 1 + (k - 1 + r // 2) % r
    word = [None] * (N + 1)
    word[0], word[N] = 1, p - 1
    for k in range(1, r + 1):
        word[2 * k - 1] = reps[k]
        word[2 * k] = (-reps[shift(k)]) % p
    for j in range(1, 2 * r):
        word[N - j] = ((-1 if j % 2 == 0 else 1) * pow(word[j], -1, p)) % p
    assert word[1] == word[N - 1] == 1
    assert len(set(word[1:2 * r + 1])) == 2 * r
    assert all(word[j] * word[N - j] % p == (p - 1 if j % 2 == 0 else 1)
               for j in range(N + 1))

    A, Y = set(), set()
    history, gap_counts, differences = {}, {}, [0]
    weighted, unweighted, q = 0.0, 0, N / p
    before_final = None
    for m in range(1, N + 1):
        value = word[m]
        twisted = ((-1 if m % 2 else 1) * value) % p
        old, opposite = history.get(value, []), history.get((-value) % p, [])
        even_hit = any((j - m) % 2 == 0 for j in old)
        odd_plus = any((j - m) % 2 != 0 for j in old)
        odd_minus = any((j - m) % 2 != 0 for j in opposite)
        repeat, twisted_repeat = int(value in A), int(twisted in Y)
        assert repeat - twisted_repeat == (1 - int(even_hit)) * (int(odd_plus) - int(odd_minus))
        if m >= 2:
            weighted += q ** (N - m) * (repeat - twisted_repeat)
            unweighted += repeat - twisted_repeat
        if m == N:
            before_final = set(A)
        for j in old:
            gap_counts[m - j] = gap_counts.get(m - j, 0) + 1
        history.setdefault(value, []).append(m)
        A.add(value)
        Y.add(twisted)
        differences.append(len(A) - len(Y))
    assert all(c <= h for h, c in gap_counts.items())
    assert all(h in (r - 1, r + 1, 3 * r - 3, 3 * r - 2, 4 * r - 2)
               for h in gap_counts)
    assert differences[N] == int(p - 1 not in before_final)
    assert unweighted == -differences[N]
    right = -differences[N] + sum(q ** (N - m - 1) * differences[m] / p
                                  for m in range(2, N))
    assert abs(weighted - right) < 1e-8 * p
    weighted_D = sum(q ** (N - m - 1) * differences[m] for m in range(2, N))
    assert weighted_D >= q ** (N - 2) * (r - 2) * (r + 1) - 4 * N - 1e-8
    print(f"synthetic p={p:5d} unweighted={unweighted:+d} "
          f"weighted/p={weighted/p:.5f} all_gap_bounds=OK")


def eligibility_only(p, r=2):
    f, x = tables(p)
    N = p - 1
    lag = int(p ** (3 / 8))
    beta = (p - 1) / p
    w = beta ** (N - 2)
    count, weighted = 0, 0.0
    for n in range(1, N):
        if n >= lag + r:
            if any((1 - f[n + 1] * x[n - lag - i]) % p <= n for i in range(r)):
                count += 1
                weighted += w
        w /= beta
    weight_limit = (1 - 1 / math.e - math.factorial(r) *
                    (1 - sum(1 / math.factorial(k) for k in range(r + 1)) / math.e))
    print(f"p={p:7d} r={r} L={lag:3d} eligibility/p={count/p:.6f} "
          f"weighted/p={weighted/p:.6f} "
          f"(limits: {r/(r+1):.6f} and {weight_limit:.6f})")


if __name__ == '__main__':
    for p in (7, 11, 31, 101, 211, 503, 1009, 2003):
        brute(p)
    for p in (10007, 100003):
        eligibility_only(p)
    for r in (3, 5):
        eligibility_only(100003, r)
    for p in (17, 41, 97, 193, 1009):
        synthetic_wilson(p)
    print('all finite identity and membership checks passed')
