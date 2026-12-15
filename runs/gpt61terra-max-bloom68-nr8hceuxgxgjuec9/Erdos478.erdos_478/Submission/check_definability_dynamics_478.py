#!/usr/bin/env python3
"""Finite sanity checks for DefinabilityDynamics478.md (not proofs)."""

from itertools import permutations
from math import comb
from random import Random


def primes_through(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, int(limit**0.5) + 1):
        if sieve[p]:
            sieve[p * p: limit + 1: p] = b"\x00" * (((limit - p * p) // p) + 1)
    return [p for p in range(2, limit + 1) if sieve[p]]


def factorials(p):
    f = [1]
    for n in range(1, p):
        f.append((f[-1] * n) % p)
    return f


def rank_mod(rows, p):
    rows = [[x % p for x in row] for row in rows]
    if not rows:
        return 0
    rank = 0
    for col in range(len(rows[0])):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        inv = pow(rows[rank][col], -1, p)
        rows[rank] = [(v * inv) % p for v in rows[rank]]
        for i in range(rank + 1, len(rows)):
            c = rows[i][col]
            if c:
                rows[i] = [(a - c * b) % p for a, b in zip(rows[i], rows[rank])]
        rank += 1
        if rank == len(rows):
            break
    return rank


def bound(d):
    return (d**3 + 3*d*d + 5*d) // 3


def trim(a):
    while len(a) > 1 and not a[-1]:
        a.pop()
    return a


def polyadd(a, b, p):
    c = [0] * max(len(a), len(b))
    for i, v in enumerate(a):
        c[i] = (c[i] + v) % p
    for i, v in enumerate(b):
        c[i] = (c[i] + v) % p
    return trim(c)


def polymul(a, b, p):
    c = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            c[i + j] = (c[i + j] + u * v) % p
    return trim(c)


def polypow(a, e, p):
    r = [1]
    for _ in range(e):
        r = polymul(r, a, p)
    return r


def translate(a, j, p):
    # a(X+j)
    b = [0] * len(a)
    for n, c in enumerate(a):
        for k in range(n + 1):
            b[k] = (b[k] + c * comb(n, k) * pow(j, n - k, p)) % p
    return trim(b)


def determinant(matrix, p):
    s = len(matrix)
    out = [0]
    for perm in permutations(range(s)):
        inversions = sum(perm[i] > perm[j] for i in range(s) for j in range(i + 1, s))
        term = [1 if inversions % 2 == 0 else p - 1]
        for j, k in enumerate(perm):
            term = polymul(term, matrix[j][k], p)
        out = polyadd(out, term, p)
    return trim(out)


def check_determinants():
    random = Random(478)
    tested = 0
    for p in (5, 7, 11, 19, 101):
        for d in range(1, 5):
            for _ in range(8):
                indices = [0] + [i for i in range(1, d + 1) if random.randrange(2)]
                coeff = []
                for i in indices:
                    degree = random.randrange(d - i + 1)
                    c = [random.randrange(p) for _ in range(degree)]
                    c.append(random.randrange(1, p))
                    coeff.append(c)
                matrix = []
                g = [1]
                for j in range(len(indices)):
                    if j:
                        g = polymul(g, [j % p, 1], p)
                    matrix.append([
                        polymul(translate(a, j, p), polypow(g, i, p), p)
                        for a, i in zip(coeff, indices)
                    ])
                det = determinant(matrix, p)
                expected = sum(len(a) - 1 for a in coeff) + sum(j * i for j, i in enumerate(indices))
                assert det != [0] and len(det) - 1 == expected
                tested += 1
    return tested


def check_curvature_on_laurent_monomials(p):
    # L(t^k) = (k+1)t^(k+1) - t^k, valid also for negative k.
    for k in range(-3, 5):
        v = {k: 1}
        for _ in range(p):
            out = {}
            for exponent, c in v.items():
                out[exponent + 1] = (out.get(exponent + 1, 0) + c * (exponent + 1)) % p
                out[exponent] = (out.get(exponent, 0) - c) % p
            v = {e: c for e, c in out.items() if c}
        assert v == {k: p - 1}


def main():
    primes = [p for p in primes_through(401) if p > 2]
    graph_tests = 0
    root_tests = 0
    for p in primes:
        f = factorials(p)
        A = set(f[1:])
        assert A == set(f)  # 0! = 1!
        assert {(a * pow(b, -1, p)) % p for a in A for b in A} == set(range(1, p))
        assert p - 2 <= len(A) * (len(A) - 1)

        # Fixed-gap roots and the disjoint-root implication D >= sum rho.
        if p > 5:
            root_sets = []
            for d in (2, 3, 5):
                roots = set()
                for n in range(p):
                    product = 1
                    for j in range(1, d + 1):
                        product = product * (n + j) % p
                    if product == 1:
                        roots.add(n)
                        assert n <= p - d - 1
                        assert f[n] == f[n + d]
                assert len(roots) <= d
                root_sets.append(roots)
            all_roots = set().union(*root_sets)
            if 0 not in all_roots and sum(map(len, root_sets)) == len(all_roots):
                assert p - 1 - len(A) >= len(all_roots)
                root_tests += 1

        # Skipped-base map and the full signed orbit.
        q = p - 1
        x, y = 1, 1
        seen = []
        for _ in range(2 * q):
            seen.append((x, y))
            x, y = (1 if x == p - 1 else x + 1), (x * y) % p
        assert (x, y) == (1, 1) and len(set(seen)) == 2 * q
        expected = {(n + 1, (sgn * f[n]) % p) for n in range(q) for sgn in (1, -1)}
        assert set(seen) == expected

        # Parity of least residues encodes the natural order.
        if p <= 103:
            for x in range(p):
                for y in range(p):
                    assert (((x - y) % p) % 2 + x % 2 + y % 2) % 2 == (x < y)

        # Constant-degree graph tests; signed gamma and true graph both included.
        for d in range(1, 7):
            if p <= bound(d):
                continue
            exps = [(i, j) for i in range(d + 1) for j in range(d + 1 - i)]
            for values in (f, [((-1 if n % 2 == 0 else 1) * f[n]) % p for n in range(p)]):
                rows = [[pow(n, i, p) * pow(values[n], j, p) % p for i, j in exps]
                        for n in range(p)]
                assert rank_mod(rows, p) == len(exps)
                graph_tests += 1

        # F_p(t) = sum n!t^n satisfies t²F' +(t-1)F +1=0.
        for k in range(p + 1):
            lhs = (1 if k == 0 else 0) - (f[k] if k < p else 0)
            if k >= 1:
                lhs += k * f[k - 1]
            assert lhs % p == 0
        if p <= 101:
            check_curvature_on_laurent_monomials(p)

    # Check the advertised phase-rotation pitfall at p=101.
    f = factorials(101)
    assert (len(set(f[:-1])), len(set(f[1:]))) == (63, 64)

    det_tests = check_determinants()
    image_hits, rational_hits, many_hits = check_image_obstructions()
    print(f"checked {len(primes)} odd primes <= 401")
    print(f"checked {graph_tests} graph rank assertions")
    print(f"checked {root_tests} disjoint fixed-gap root/deficit implications")
    print(f"checked {det_tests} exact shifted-determinant degree identities")
    print("checked ratios, skipped orbit, parity/order, generating ODE and p-curvature")
    print("p=101 half-window image sizes: 63 and 64")
    print(f"checked {image_hits} fixed-polynomial-image witnesses through 5000")
    print(f"checked {rational_hits} combined polynomial/rational-map witnesses through 401")
    print(f"checked {many_hits} primes <= 401 with multiple distinct missed Wilson witnesses")
    print("all finite checks passed; they are not asymptotic proofs")


def check_image_obstructions():
    # For P1=x^2+1 and P2=x^3+2, b_5=1/120 belongs to A_p by Wilson.
    # Direct enumeration checks that it is outside both images on sample primes.
    ells = (5, 7, 11, 13, 17, 19, 23, 29, 31)
    hits = []
    rational_hits = []
    many_hits = []
    for p in primes_through(5000):
        if p <= 6:
            continue
        b = pow(120, -1, p)
        U = {(x*x + 1) % p for x in range(p)}
        U |= {(x*x*x + 2) % p for x in range(p)}
        f = None
        if b not in U:
            f = factorials(p)
            assert f[p - 6] == b
            hits.append(p)

        if p <= 401:
            # R(x)=1/(x^2+1)^2 has two geometric poles, both of order two;
            # its value at the projective point at infinity is zero.
            rational_image = {0}
            for x in range(p):
                denominator = ((x*x + 1) ** 2) % p
                if denominator:
                    rational_image.add(pow(denominator, -1, p))
            if b not in U and b not in rational_image:
                rational_hits.append(p)

            # Check several distinct factorial witnesses, not just one value.
            if p > max(ells) + 1:
                if f is None:
                    f = factorials(p)
                witnesses = set()
                for ell in ells:
                    target = pow(f[ell], -1, p)
                    assert f[p - 1 - ell] == target
                    witnesses.add(target)
                missing = len(witnesses - U)
                if missing >= 2:
                    many_hits.append((p, missing))

    assert len(hits) == 105 and hits[:7] == [13, 19, 31, 43, 67, 73, 97]
    assert rational_hits == [31, 43, 67, 73, 97, 181, 199, 283]
    assert len(many_hits) == 25 and (37, 4) in many_hits and (139, 5) in many_hits
    return len(hits), len(rational_hits), len(many_hits)


if __name__ == "__main__":
    main()
