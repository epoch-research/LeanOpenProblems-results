#!/usr/bin/env python3
"""Sanity checks for the all-k, one-visible-defect isolation lemma.

The uniform lemma is proved symbolically, not by this finite checker.
"""
from math import isqrt


def isprime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def vp(n, p):
    n = abs(n)
    assert n
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def row(p, ell, k, j):
    if j == -1:
        return (0,)*k
    r = [vp(i-j, p) % ell if i != j else 0 for i in range(k)]
    r[j] = -sum(r) % ell
    return tuple(r)


def check_rows(p, ell, q):
    assert isprime(p) and isprime(ell) and isprime(q)
    assert q > p and (q-1) % (2*ell) == 0
    assert pow(p, (q-1)//ell, q) != 1
    checked = 0
    for k in range(2*q, 2*q+13):
        allrows = [row(p, ell, k, j) for j in range(k)]
        for b in range(k):
            r0 = allrows[b]
            offbranch = [i for i in range(k) if (i-b) % q]
            for r in [(0,)*k, *allrows]:
                if r == r0:
                    continue
                assert len({(r[i]-r0[i]) % ell for i in offbranch}) > 1
                checked += 1
    return checked


def check_detectors(ell, S, assignments):
    for p, q in assignments.items():
        assert p in S and q > max(S) and isprime(q) and (q-1) % (2*ell) == 0
        vals = {r: pow(r, (q-1)//ell, q) for r in S}
        assert vals[p] != 1 and all(vals[r] == 1 for r in S if r != p)
        print('ell', ell, 'p', p, 'detector', q, 'characters', vals)


def main():
    for p, ell, q in [(2,2,5), (3,2,5), (5,2,13),
                       (2,3,7), (3,3,7), (5,3,7), (7,3,13),
                       (2,5,11), (3,5,11), (2,7,29), (3,7,29)]:
        print('one-row combinatorial checks', (p,ell,q), check_rows(p,ell,q))
    check_detectors(2, [2,3,5], {2:61, 3:41, 5:73})
    check_detectors(3, [2,3,5], {2:67, 3:127, 5:307})
    check_detectors(5, [2,3], {2:41, 3:151})
    assert pow(2, 2, 7) == 4 and pow(4, 2, 7) == 2
    print('for ell=3, q=7, p=2, baseline 0, shifted 2: required characters 1 and 2 != 4')


if __name__ == '__main__':
    main()
