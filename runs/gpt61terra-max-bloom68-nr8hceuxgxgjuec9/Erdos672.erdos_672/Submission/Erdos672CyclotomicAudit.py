#!/usr/bin/env python3
"""Sanity checks for the cyclotomic-lifting rigidity theorem.

The proof is symbolic and uniform, not inferred from these finite checks.
This program enumerates exact root-of-unity APs for small lengths, verifies
several split-prime residue tests, and checks the large Pocklington/cutoff
arithmetic. PARI's separate certificate checks primality of the large ell.
"""
from fractions import Fraction
from itertools import product
from math import factorial, gcd, isqrt, prod


def isprime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def primes_below(k):
    return tuple(p for p in range(2, k) if isprime(p))


def vp(n, p):
    n = abs(n)
    assert n
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def centered_integer_row(k, p, j):
    r = [vp(i-j, p) if i != j else 0 for i in range(k)]
    r[j] = -sum(r)
    assert sum(r) == 0
    return tuple(r)


def options(k, p):
    return tuple(sorted({(0,) * k} | {centered_integer_row(k, p, j) for j in range(k)}))


def profiles(k):
    ps = primes_below(k)
    for rows in product(*(options(k, p) for p in ps)):
        yield ps, rows


def nums(k, ps, rows):
    M = factorial(k-1)
    ans = []
    for i in range(k):
        c = prod((Fraction(p) ** r[i] for p, r in zip(ps, rows)), start=Fraction(1))
        v = M*c
        assert v.denominator == 1 and 1 <= v <= M*M
        ans.append(v.numerator)
    assert prod((Fraction(a, M) for a in ans), start=Fraction(1)) == 1
    return tuple(ans)


def classify(k, ps, rows):
    if all(not any(r) for r in rows):
        return 'ZERO'
    js = [j for j in range(k) if all(r == centered_integer_row(k, p, j)
                                      for p, r in zip(ps, rows))]
    if js:
        return 'BOUNDARY:' + ','.join(map(str, js))
    return 'MIXED'


def scale(c, u):
    return (c*u[0], c*u[1])


def affine(a, b, i):
    return ((1-i)*a[0] + i*b[0], (1-i)*a[1] + i*b[1])


def check_root_of_unity_APs(k, roots):
    checked = surviving = 0
    for ps, rows in profiles(k):
        cs = nums(k, ps, rows)
        allowed = [{(0, 0)} | {scale(c, u) for u in roots} for c in cs]
        for a in allowed[0]:
            for b in allowed[1]:
                if a == b == (0, 0):
                    continue
                checked += 1
                zs = [affine(a, b, i) for i in range(k)]
                if sum(z == (0, 0) for z in zs) > 1:
                    continue
                if not all(z in allow for z, allow in zip(zs, allowed)):
                    continue
                surviving += 1
                kind = classify(k, ps, rows)
                assert kind != 'MIXED', (k, rows, zs)
                if (0, 0) in zs:
                    j = zs.index((0, 0))
                    assert all(r == centered_integer_row(k, p, j) for p, r in zip(ps, rows))
                else:
                    assert kind == 'ZERO' and a == b
    return checked, surviving


def subgroup_generator(q, ell, m):
    assert (q-1) == ell*m
    factors = [p for p in range(2, m+1) if isprime(p) and m % p == 0]
    for t in range(2, q):
        g = pow(t, ell, q)
        if all(pow(g, m//p, q) != 1 for p in factors):
            assert pow(g, m, q) == 1
            return g
    raise AssertionError('no subgroup generator')


def check_split_field(k, ell, q, m, phi):
    assert isprime(ell) and isprime(q) and q == m*ell+1
    M = factorial(k-1)
    B = 2*(k-1)*M*M
    assert q > B**phi
    g = subgroup_generator(q, ell, m)
    H = {pow(g, i, q) for i in range(m)}
    assert len(H) == m
    surviving = 0
    seen = set()
    for ps, rows in profiles(k):
        cs = nums(k, ps, rows)
        allow = [{0} | {c*h % q for h in H} for c in cs]
        found = False
        for a in allow[0]:
            for b in allow[1]:
                if a == b == 0:
                    continue
                if all(((1-i)*a+i*b) % q in allow[i] for i in range(k)):
                    found = True
                    break
            if found:
                break
        if found:
            surviving += 1
            kind = classify(k, ps, rows)
            assert kind != 'MIXED', (k, ell, q, rows)
            seen.add(kind)
    assert surviving == k+1 and len(seen) == k+1
    return surviving


def check_signed_square_candidate():
    # A square product with negative terms has centered valuation rows, but
    # its positive squarefree coefficient twist can fail locally.
    k = 36
    terms = tuple(2*i-(k-1) for i in range(k))
    ps = primes_below(k)
    assert prod(terms) == prod(range(1, k, 2))**2
    assert prod(range(1, k, 2)) == 221643095476699771875
    a = tuple(prod(p for p in ps if vp(abs(t), p) % 2) for t in terms)
    assert all(a[i] == a[k-1-i] for i in range(k))
    anchors = {}
    for p in ps:
        actual = tuple(vp(a[i], p) % 2 for i in range(k))
        matches = [j for j in range(k)
                   if tuple(e % 2 for e in centered_integer_row(k, p, j)) == actual]
        assert not any(actual) or matches
        anchors[p] = matches
    assert anchors[3] == [4, 31] and anchors[5] == [5, 30]
    assert a[16:20] == (3, 1, 1, 3)
    candidates = [(n,d) for n in range(3) for d in range(3)
                  if (n,d) != (0,0) and (n+16*d) % 3 == 0
                  and (n+17*d) % 3 in (0,1) and (n+18*d) % 3 in (0,1)]
    assert not candidates
    print('k36 signed square-product row candidate: mixed, but no Q_3 point')


def main():
    check_signed_square_candidate()
    # Roots of unity in Q, Q(i), and Q(zeta_3), represented in an integral basis.
    mu2 = [(1, 0), (-1, 0)]
    mu4 = [(1, 0), (-1, 0), (0, 1), (0, -1)]
    mu6 = mu4 + [(1, 1), (-1, -1)]
    for k in range(4, 9):
        for name, roots in [('mu2', mu2), ('mu4', mu4), ('mu6', mu6)]:
            print('exact APs', k, name, check_root_of_unity_APs(k, roots))

    fields = [(4,113,227,2,1), (5,2339,4679,2,1), (6,72101,144203,2,1),
              (4,11689,46757,4,2), (5,5308453,21233813,4,2),
              (4,7853,47119,6,2)]
    for args in fields:
        print('split field', args, 'surviving profiles=', check_split_field(*args))

    # k=4, ell=3 signed counterexample: its safe prime is below the bound.
    c = (Fraction(1,3), Fraction(1,2), Fraction(1), Fraction(6))
    a = (9,4,1,6); x = (1,1,-1,-1)
    assert all(9-5*i == a[i]*x[i]**3 for i in range(4))
    assert prod(c) == 1 and 7 < 2*3*factorial(3)**2
    v = [-2,3,-6,-36]
    assert v[2]-2*v[1]+v[0] == -14
    assert all((v[i]-v[0]-i*(v[1]-v[0])) % 7 == 0 for i in range(4))
    print('k4 mixed signed model: modulus-7 determinant -14 is nonzero over Q')

    L = 2**424+150913
    Q = 2*L+1
    M = factorial(49)
    B = 98*M*M
    assert Q > B and B < 2**424
    assert pow(2, Q-1, Q) == 1 and gcd(3,Q) == 1 and L*L > Q
    print('large L=2^424+150913; Q=2L+1; B50=', B)
    print('cutoff and Pocklington arithmetic verified; validate L via PARI ECPP certificate')


if __name__ == '__main__':
    main()
