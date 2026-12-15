#!/usr/bin/env python3
"""Finite checks for PascalWilson478.md, not an asymptotic proof."""
from collections import Counter
from cmath import exp, pi
from math import prod


def primes_up_to(n):
    sieve = bytearray(b'\x01') * (n + 1)
    sieve[:2] = b'\x00\x00'
    for j in range(2, int(n ** 0.5) + 1):
        if sieve[j]:
            sieve[j*j:n+1:j] = b'\x00' * (((n-j*j)//j) + 1)
    return [j for j in range(3, n+1, 2) if sieve[j]]


def primitive_root(p):
    q = p-1
    factors = [r for r in range(2, q+1) if q % r == 0 and all(r % d for d in range(2, int(r**0.5)+1))]
    return next(g for g in range(2, p) if all(pow(g, q//r, p) != 1 for r in factors))


def verify_diagonal_rays(p, f, invf):
    """Check the ray recurrence and singleton fibre bound, including every center band."""
    q = p - 1
    mmax = (p - 3) // 2
    k_window = max(1, int(p ** (1 / 3)))
    by_offset = [Counter() for _ in range(mmax + 1)]

    # Exhaust all rays x=m-a and x=m+eta+a in the central bands.
    for eta in (0, 1):
        for a in range(mmax + 1):
            values = []
            previous = None
            for m in range(a, mmax + 1):
                u, v = m-a, m+eta+a
                sign = -1 if (v+1) & 1 else 1
                g = sign * f[u] * f[v] % p
                invg = sign * invf[u] * invf[v] % p
                assert g * invg % p == 1
                if previous is not None:
                    assert g == -previous * u * v % p
                previous = g
                values.append(g)
                left = f[q-v] * invf[u] % p
                right = f[q-u] * invf[v] % p
                assert left == invg
                assert right == ((-1 if eta else 1) * invg) % p
                by_offset[a][left] += 1
                if u != v:
                    by_offset[a][right] += 1
            max_fibre = max(Counter(values).values())
            # R <= 1+(L-1)/(K+1)+K(K+1), without floating point.
            assert (max_fibre - 1 - k_window*(k_window+1)) * (k_window+1) <= mmax-a

    direct = [Counter() for _ in range(mmax + 1)]
    for k in range(q):
        for x in range(k+1):
            a = abs(2*x-k)//2
            ratio = f[x+q-k] * invf[x] % p
            direct[a][ratio] += 1
    assert by_offset == direct
    running = Counter()
    for a, hits in enumerate(by_offset):
        running.update(hits)
        # The bound is simultaneous for every scalar c and every band width.
        lhs = max(running.values()) * (k_window+1)
        rhs = 4*(a+1)*((1+k_window*(k_window+1))*(k_window+1) + mmax)
        assert lhs <= rhs

    # Independently test more nonnegative-stride rays, offsets and all targets.
    for r, s in ((1, 0), (0, 1), (1, 1), (1, 2), (2, 1),
                 (2, 3), (3, 2), (0, 3), (3, 0)):
        if p <= max(r, s):
            continue
        for u0, v0 in ((0, 0), (2, 1), (-3, 2), (1, -2)):
            interval = [m for m in range(p) if 0 <= u0+r*m and 0 <= v0+s*m
                        and u0+r*m+v0+s*m < q]
            if not interval:
                continue
            assert interval == list(range(interval[0], interval[-1]+1))
            vals = []
            for m in interval:
                u, v = u0+r*m, v0+s*m
                g = (-1 if (v+1) & 1 else 1)*f[u]*f[v] % p
                assert g * f[q-v] * invf[u] % p == 1
                vals.append(g)
            for i in range(len(vals)-1):
                m = interval[i]
                u, v = u0+r*m, v0+s*m
                multiplier = (-1 if s & 1 else 1)
                multiplier *= prod(u+j for j in range(1, r+1))
                multiplier *= prod(v+j for j in range(1, s+1))
                assert vals[i+1] == vals[i]*multiplier % p
            max_fibre = max(Counter(vals).values())
            for K in {1, 2, k_window}:
                short_bound = (r+s)*K*(K+1)//2
                assert (max_fibre-1-short_bound)*(K+1) <= len(interval)-1


def verify(p, character_checks=False):
    q = p - 1
    f = [1] * p
    for n in range(1, p):
        f[n] = f[n-1] * n % p
    invf = [pow(a, -1, p) for a in f]
    assert f[q] == p-1
    assert all(f[q-n] * f[n] % p == (-1 if n % 2 == 0 else 1) % p for n in range(p))
    verify_diagonal_rays(p, f, invf)
    positive_fibres = Counter(f[1:])
    c2 = sum(n*(n-1)//2 for n in positive_fibres.values())
    r1 = positive_fibres[1]

    counts = Counter()
    row_counts = []
    all_targets = []
    previous = None
    t_previous = None
    for k in range(q+1):
        t = ((-1 if (k+1) & 1 else 1) * f[k]) % p
        row = [((-1 if x & 1 else 1) * f[k] * invf[x] * invf[k-x]) % p
               for x in range(k+1)]
        if k:
            assert t == -(k * t_previous) % p
            assert all(row[x] == ((previous[x] if x < k else 0) -
                                  (previous[x-1] if x > 0 else 0)) % p
                       for x in range(k+1))
        previous, t_previous = row, t
        targets = Counter(row)
        all_targets.append(targets)
        nrow = targets[t]
        row_counts.append(nrow)
        assert all(row[k-x] == ((-1 if k & 1 else 1) * row[x]) % p
                   for x in range(k+1))
        if k < q:
            assert all(row[x] != row[x+1] for x in range(k))
            largest = max(targets.values())
            assert largest <= q-k
            for K in {1, 2, max(1, int(p**(1/3)))}:
                assert (largest-1-K*(K-1)//2)*(K+1) <= k
            for x, value in enumerate(row):
                ratio = value * pow(t, -1, p) % p
                y = x + q - k
                assert x < y <= q and ratio == f[y] * invf[x] % p
                counts[ratio] += 1
            if k % 2 == 0:
                m = k//2
                is_center_hit = f[m]*f[m] % p == (-1 if m % 2 == 0 else 1) % p
                assert bool(nrow % 2) == is_center_hit
                assert [a for a, count in targets.items() if count & 1] == [row[m]]
                center_scalar = row[m] * pow(t, -1, p) % p
                assert f[m]*f[m]*center_scalar % p == (-1 if m % 2 == 0 else 1) % p
                assert len(targets) <= k//2 + 1 <= q//2
                if k >= 2:
                    assert targets[1] >= 2
                assert sum(targets.values()) == k+1

    direct = Counter(f[y] * invf[x] % p for y in range(p) for x in range(y))
    assert counts == direct
    assert sum(counts.values()) == p*q//2
    assert counts[1] == c2+r1
    assert sum(row_counts[:-1]) == c2+r1
    assert row_counts[-1] == p
    assert sum(row_counts) == p+c2+r1
    assert sum(n % 2 for k, n in enumerate(row_counts[:-1]) if k % 2 == 0) == sum(
        f[m]**2 % p == (-1 if m % 2 == 0 else 1) % p for m in range(q//2))
    # Check the integrated all-target bound for several gap families.
    hmax = min(q, max(1, int(p**0.75)))
    families = [list(range(1, hmax+1)), list(range(1, q+1)),
                list(range(max(1, q-hmax+1), q+1)),
                list(range(1, q+1, 2))]
    for gaps in families:
        total = sum(max(all_targets[q-h].values()) for h in gaps)
        positions = sum(p-h for h in gaps)
        cap = (2+2**(1/3)) * (len(gaps) + positions**(4/5))
        assert total <= cap + 1e-9
    if p > 5:
        leg = 1 if pow(5, q//2, p) == 1 else -1
        assert row_counts[q-2] == 1+leg

    for u, v in [(0, 0), (1, 1), (2, 3), (p-1, 2)]:
        lhs = sum(sum(((-1 if x & 1 else 1) * f[k] * invf[x] * invf[k-x]) *
                          pow(u, x, p) * pow(v, k-x, p) for x in range(k+1))
                  for k in range(q)) % p
        rhs = sum(pow((v-u) % p, k, p) for k in range(q)) % p
        assert lhs == rhs

    if character_checks:
        g = primitive_root(p)
        logg = {}
        b = 1
        for j in range(q):
            logg[b] = j
            b = b*g % p
        assert len(logg) == q
        length = 2*p
        phases = [[exp(2j*pi*r*n/length) for n in range(p)] for r in range(length)]
        kernel = [sum(phases[r][d].conjugate() for d in range(1, p))
                  for r in range(length)]
        sums = []
        for j in range(q):
            vals = [exp(2j*pi*j*logg[z]/q) for z in f]
            s = sum(n * exp(2j*pi*j*logg[c]/q) for c, n in counts.items())
            direct_s = sum(vals[y] * vals[x].conjugate() for y in range(p) for x in range(y))
            tf = sum(vals)
            eps = (-1 if j % 2 else 1)
            coeff_sum = eps * sum(vals[a].conjugate() * vals[b].conjugate() * eps**b
                                  for a in range(q) for b in range(q-a))
            fourier_s = sum(kernel[r] * abs(sum(vals[n]*phases[r][n] for n in range(p)))**2
                            for r in range(length)) / length
            tol = 2e-8 * p*p
            assert abs(s-direct_s) < tol
            assert abs(s-coeff_sum) < tol
            assert abs(s-fourier_s) < tol
            assert abs(2*s.real - (abs(tf)**2 - p)) < tol
            sums.append(s)
        assert abs(sum(sums)/q - counts[1]) < 2e-8*p*p
        for d in range(1, q+1):
            if q % d:
                continue
            for c0 in [1, g, q]:
                actual = sum(n for c, n in counts.items()
                             if pow(c*pow(c0, -1, p) % p, q//d, p) == 1)
                spec = sum(exp(-2j*pi*j*logg[c0]/q) * sums[j]
                           for j in range(0, q, q//d)) / d
                assert abs(spec-actual) < 2e-8*p*p
    return c2, r1, row_counts


def main():
    ps = primes_up_to(199)
    for p in ps:
        verify(p, character_checks=(p <= 43))
    p = 449
    q = p-1
    _, _, rows = verify(p)
    observed = [rows[q-h] for h in (2, 3, 4)]
    assert observed == [2, 3, 4]
    print(f'{len(ps)} primes through 199: endpoints, recurrence, Pascal/GF and parity identities passed')
    print('ray bounds, all scalar central bands, and sample all-target gap bounds passed')
    print('complex-character, zero-padded Fourier and coset identities passed through 43')
    print('p=449: target-row hit counts for h=2,3,4:', observed)
    print('p=11 and 13: h=2 counts:', verify(11)[2][8], verify(13)[2][10])


if __name__ == '__main__':
    main()
