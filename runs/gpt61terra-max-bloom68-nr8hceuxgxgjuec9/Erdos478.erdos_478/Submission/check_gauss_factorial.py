#!/usr/bin/env python3
"""Finite checks for GaussFactorialMultiplication.md; not asymptotic proofs."""
from collections import Counter
from math import comb, gcd, isqrt


def prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def factorials(p):
    f = [1] * p
    for n in range(1, p):
        f[n] = f[n - 1] * n % p
    return f


def order(a, p):
    u = a % p
    d = 1
    while u != 1:
        u = u * a % p
        d += 1
    return d


def check_mult(p, f, k):
    nmax = p // k
    bases = [a * p // k for a in range(k)]
    c = 1
    for t in bases:
        c = c * f[t] % p
    phase = 1
    step = pow(k, -k, p)
    for n in range(nmax + 1):
        lhs = 1
        for t in bases:
            lhs = lhs * f[t + n] % p
        assert lhs == c * phase * f[k * n] % p, (p, k, n)
        phase = phase * step % p


def check_k_ratio_moments(p, f, k):
    q = p - 1
    if q % k:
        return
    m = q // k
    h = order(pow(k, k, p), p)
    assert m % h == 0
    c = 1
    for a in range(k):
        c = c * f[a * m] % p
    counts = Counter()
    phase = 1
    step = pow(k, -k, p)
    for n in range(1, m + 1):
        phase = phase * step % p
        product = 1
        for a in range(k):
            product = product * f[a * m + n] % p
        ratio = product * pow(c * f[k * n] % p, -1, p) % p
        assert ratio == phase
        counts[ratio] += 1
    assert len(counts) == h and set(counts.values()) == {m // h}
    for j in (2, 3):
        assert sum(comb(v, j) for v in counts.values()) == h * comb(m // h, j)


def check_fourier_projection_identity(p, f, d):
    q = p - 1
    assert q % d == 0
    b = q // d
    counts = Counter(f[1:])
    quotient = Counter(pow(f[n], b, p) for n in range(1, p))
    c2 = sum(comb(v, 2) for v in counts.values())
    eh = sum(comb(v, 2) for v in quotient.values())
    # Character orthogonality expresses the high-frequency energy as this
    # integer, without any floating-point complex Fourier calculation.
    high_energy = (q * sum(v * v for v in counts.values())
                   - d * sum(v * v for v in quotient.values()))
    assert 2 * q * (b * c2 - eh) == b * (high_energy - q * (q - d))


def quotient_cells(p, f, d):
    q = p - 1
    m = q // 2
    b = q // d
    assert q % d == 0 and pow(4, b, p) == 1
    c = pow(f[m], b, p)
    cells = Counter()
    for n in range(1, m + 1):
        x = pow(f[n], b, p)
        y = pow(f[m + n], b, p)
        z = pow(f[2 * n], b, p)
        assert x * y % p == c * z % p
        cells[x, y] += 1
    return cells


def prime_factors(n):
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def primitive_root(p):
    for g in range(2, p):
        if all(pow(g, (p - 1) // ell, p) != 1
               for ell in prime_factors(p - 1)):
            return g
    raise AssertionError(p)


def check_actual_fourier_moments(p, f):
    """Check character sums in an auxiliary field containing all qth roots."""
    q = p - 1
    aux = 2 * q + 1
    while not prime(aux):
        aux += q
    zeta = pow(primitive_root(aux), (aux - 1) // q, aux)
    assert pow(zeta, q, aux) == 1
    logs = [None] * p
    a = 1
    g = primitive_root(p)
    for t in range(q):
        logs[a] = t
        a = a * g % p
    roots = [pow(zeta, t, aux) for t in range(q)]
    sums = [sum(roots[(k * logs[f[n]]) % q] for n in range(1, p)) % aux
            for k in range(q)]
    counts = Counter(f[1:])
    for d in range(1, q + 1):
        if q % d:
            continue
        b = q // d
        coset = Counter(logs[f[n]] % d for n in range(1, p))
        energy = sum(sums[k] * sums[-k % q]
                     for k in range(q) if k % b) % aux
        target = (q * sum(v * v for v in counts.values())
                  - d * sum(v * v for v in coset.values())) % aux
        assert energy == target, (p, d)
    cubic = sum(sums[k] * sums[j] * sums[(-k - j) % q]
                for k in range(q) for j in range(q)) % aux
    assert cubic == q * q * sum(v ** 3 for v in counts.values()) % aux




def check_ratio_and_energy(p, f):
    q = p - 1
    m = q // 2
    h = order(4, p)
    assert m % h == 0
    c = f[m]
    ratios = []
    phase = 1
    step = pow(4, -1, p)
    xy, xz, yz, xyz = (Counter() for _ in range(4))
    for n in range(1, m + 1):
        phase = phase * step % p
        x, y, z = f[n], f[m + n], f[2 * n]
        r = x * y * pow(c * z % p, -1, p) % p
        assert r == phase
        ratios.append(r)
        t = n % h
        xy[t, x, y] += 1
        xz[t, x, z] += 1
        yz[t, y, z] += 1
        xyz[t, x, y, z] += 1
    rc = Counter(ratios)
    assert len(rc) == h
    assert set(rc.values()) == {m // h}
    assert sum(v * v for v in rc.values()) == m * m // h
    energies = [sum(v * v for v in a.values()) for a in (xy, xz, yz, xyz)]
    assert len(set(energies)) == 1, (p, energies)


def check_aligned_gap_polynomials(p, f):
    m = (p - 1) // 2
    inv4 = pow(4, -1, p)
    phase = 1
    p4 = 1
    u, g, v = [], [], []
    for n in range(m + 1):
        inverse = pow(f[n], -1, p)
        u.append(phase * f[2 * n] * inverse * inverse % p)
        g.append(f[2 * n] * inverse % p)
        v.append(p4 * f[n] % p)
        assert u[-1] == ((-1) ** n * comb(m, n)) % p
        assert f[m + n] * inverse % p == f[m] * u[-1] % p
        phase = phase * inv4 % p
        p4 = p4 * 4 % p
    for r in range(1, m + 1):
        cu = sum(u[n] == u[n + r] for n in range(m + 1 - r))
        cg = sum(g[n] == g[n + r] for n in range(m + 1 - r))
        cv = sum(v[n] == v[n + r] for n in range(m + 1 - r))
        assert cu <= r - 1, (p, r, "u", cu)
        assert cg <= r and cv <= r, (p, r, cg, cv)


def check_permutation_deformation():
    p, q, m = 73, 72, 36
    h = set()
    a = 1
    while a not in h:
        h.add(a)
        a = 2 * a % p
    h |= {-a % p for a in h}
    assert len(h) == 18
    special = {3 * a % p for a in h}
    f = factorials(p)
    x = [1]
    increments = [None]
    for n in range(1, p):
        v = n * (2 if n in special else 1) % p
        increments.append(v)
        x.append(x[-1] * v % p)
    assert len(set(increments[1:])) == q and increments[1] == 1
    assert x[0] == x[1] == 1 and x[m] == f[m] == 27
    assert len(set(x[1:])) == 51 and len(set(f[1:])) == 43
    for n in range(q + 1):
        expected = p - 1 if (n + 1) % 2 else 1
        assert x[n] * x[q - n] % p == expected
        assert pow(x[n] * pow(f[n], -1, p) % p, len(h), p) == 1
    check_mult(p, x, 2)
    assert quotient_cells(p, x, 4) == quotient_cells(p, f, 4)
    for gap in range(1, q):
        c = sum(x[n] == x[n + gap] for n in range(1, q - gap + 1))
        assert c <= gap
    assert increments[8] * pow(increments[7], -1, p) % p == 22
    assert increments[23] * pow(increments[22], -1, p) % p == 22
    print("permutation deformation p=73: actual image=43, model image=51; "
          "same duplication constant and quotient word, but Costas fails")


def check_non_equivariant_example():
    p, q, m = 13, 12, 6
    v = [0, 1, 2, 3, 9, 8, 6, 7, 5, 4, 10, 11, 12]
    f = factorials(p)
    x = [1]
    for n in range(1, p):
        x.append(x[-1] * v[n] % p)
    assert set(v[1:]) == set(range(1, p))
    assert x[m] == f[m] == 5
    assert len(set(x[1:])) == 8 and len(set(f[1:])) == 9
    check_mult(p, x, 2)
    for n in range(q + 1):
        expected = p - 1 if (n + 1) % 2 else 1
        assert x[n] * x[q - n] % p == expected
    for gap in range(1, q):
        c = sum(x[n] == x[n + gap] for n in range(1, q - gap + 1))
        assert c <= gap
    lag_one = [v[i + 1] * pow(v[i], -1, p) % p for i in range(1, q)]
    assert len(set(lag_one)) == len(lag_one)
    assert v[3] * pow(v[1], -1, p) % p == v[8] * pow(v[6], -1, p) % p
    print("non-equivariant p=13: true duplication constant and lag-one "
          "Costas, but lag-two fails and image is 8 rather than 9")


def check_lag_one_rigidity_example():
    p, q, d = 401, 400, 2
    assert prime(p)
    # The integer bound is slightly stronger than the displayed real one.
    assert p - 3 > d ** 3 * (2 * isqrt(p) + 5)
    subgroup = {a * a % p for a in range(1, p)}
    assert len(subgroup) == 200 and {2, p - 1} <= subgroup
    # Verify the triple-coset incidence, for every possible nontrivial t.
    mincell = p
    for t in subgroup - {1}:
        cells = Counter()
        for z in range(1, p):
            a, b = (z - 1) % p, (t * z - 1) % p
            if a and b:
                cells[z in subgroup, a in subgroup, b in subgroup] += 1
        assert len(cells) == d ** 3
        mincell = min(mincell, min(cells.values()))
    assert mincell == 44
    inv = [0] + [pow(a, -1, p) for a in range(1, p)]
    f = factorials(p)
    valid = []
    for lam in subgroup:
        v = [0] + [a if a in subgroup else a * lam % p
                   for a in range(1, p)]
        ratios = [v[i + 1] * inv[v[i]] % p for i in range(1, q)]
        if len(set(ratios)) == len(ratios):
            valid.append(lam)
            s = 1 if lam == 1 else 201
            x = [1]
            for a in range(1, p):
                x.append(x[-1] * v[a] % p)
            assert all(x[a] == pow(f[a], s, p) for a in range(p))
            assert len(set(x[1:])) == len(set(f[1:])) == 251
    assert set(valid) == {1, p - 1}
    print("lag-one rigidity p=401: all 199 nontrivial t have every "
          "triple-coset cell nonempty; only lambda=+/-1 survive")



def check_synthetic_example():
    p, d, ell, s = 1777, 4, 3, 297
    assert prime(p)
    q = p - 1
    assert p % (ell * ell) == 1 + ell
    assert pow(2, q // d, p) == pow(2, q // ell, p) == 1
    assert order(2, p) == 74 and s % ell == 0 and s % d == 1
    assert (s - 1) % order(2, p) == 0 and s % 2 == 1
    f = factorials(p)
    x = [pow(a, s, p) for a in f]
    assert x[0] == x[1] == 1 and x[q] == p - 1 and x[q // 2] == f[q // 2]
    for n in range(q + 1):
        expected = p - 1 if (n + 1) % 2 else 1
        assert x[n] * x[q - n] % p == expected
        assert pow(x[n] * pow(f[n], -1, p) % p, q // d, p) == 1
    check_mult(p, x, 2)
    check_ratio_and_energy(p, x)
    check_fourier_projection_identity(p, f, d)
    check_fourier_projection_identity(p, x, d)
    assert quotient_cells(p, f, d) == quotient_cells(p, x, d)
    image = len(set(x[1:]))
    assert image == 566 and image <= q // ell
    assert len(set(f[1:])) == 1109
    assert sum(x[n] == x[n + 1] for n in range(1, q)) == 2
    assert gcd(s, q) == ell
    print(f"synthetic p={p}: actual image=1109, model image={image}, "
          f"ord(2)={order(2,p)}, adjacent model collisions=2")


def check_fermat_example():
    p = 65537
    assert prime(p)
    f = factorials(p)
    counts = Counter(f[1:])
    c2 = sum(v * (v - 1) // 2 for v in counts.values())
    c3 = sum(v * (v - 1) * (v - 2) // 6 for v in counts.values())
    assert len(counts) == 41547 and c2 == 32629 and c3 == 10900
    assert order(2, p) == 32 and order(4, p) == 16
    check_mult(p, f, 2)
    # Explicitly verify every value, not just the predicted subgroup size.
    check_ratio_and_energy(p, f)
    check_fourier_projection_identity(p, f, 8)
    cells = quotient_cells(p, f, 8)
    assert len(cells) == 64 and min(cells.values()) == 428 and max(cells.values()) == 600
    print(f"p={p}: image={len(counts)}, C2={c2}, C3={c3}, "
          f"ord(4)=16, ratio energy={(p-1)**2//(4*16)}; "
          "quotient-8 cell counts range from 428 to 600")


def main():
    tested = 0
    for p in range(3, 202, 2):
        if not prime(p):
            continue
        f = factorials(p)
        for k in range(2, min(10, p - 1) + 1):
            check_mult(p, f, k)
            check_k_ratio_moments(p, f, k)
        check_ratio_and_energy(p, f)
        check_aligned_gap_polynomials(p, f)
        if p <= 43:
            check_actual_fourier_moments(p, f)
        for d in range(1, min(10, p - 1) + 1):
            if (p - 1) % d == 0:
                check_fourier_projection_identity(p, f, d)
        quotient_cells(p, f, 2)
        tested += 1
    print(f"verified k-fold multiplication and ratio moments, phase energies, "
          f"gap bounds and spectral identities for {tested} odd primes <= 201")
    check_permutation_deformation()
    check_non_equivariant_example()
    check_lag_one_rigidity_example()
    check_synthetic_example()
    check_fermat_example()
    print("All finite checks passed; no asymptotic conclusion follows from them.")


if __name__ == "__main__":
    main()
