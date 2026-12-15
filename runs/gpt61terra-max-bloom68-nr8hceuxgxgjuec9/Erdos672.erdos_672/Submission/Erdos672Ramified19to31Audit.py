#!/usr/bin/env python3
"""Audit the listed ramified-place results for ell=19,23,29,31 and k=35..37.

The two C++ meet-in-the-middle programs provide exhaustiveness. This script
independently checks every printed complete profile, its canonical row labels,
and the *multiplicative* unit equations modulo ell^2. It does not itself
re-enumerate all prime-row combinations.
"""
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent


def primes(n):
    return tuple(p for p in range(2, n)
                 if all(p % r for r in range(2, isqrt(p)+1)))


def vp(n, p):
    n = abs(n)
    assert n
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def row(k, ell, p, j):
    if j == -1:
        return (0,) * k
    r = [0 if i == j else vp(i-j, p) % ell for i in range(k)]
    r[j] = -sum(r) % ell
    return tuple(r)


def theta(x, ell):
    assert x % ell
    return pow(x % (ell*ell), ell-1, ell*ell)


def parse(line, k, ell):
    assert line.startswith('RESULT ')
    kind, param, txt = line[7:].split(':', 2)
    param = int(param)
    labels = [tuple(map(int, part.split(':'))) for part in txt.split(',')]
    P = primes(k)
    assert tuple(p for p, j in labels) == P
    rows = tuple(row(k, ell, p, j) for p, j in labels)
    for p, j, r in zip(P, (j for p, j in labels), rows):
        assert next(h for h in range(-1, k) if row(k, ell, p, h) == r) == j
    return kind, param, rows


def check_local(k, ell, kind, param, rows):
    P = primes(k)
    ellrow = rows[P.index(ell)]
    q = ell*ell
    units = []
    for i in range(k):
        w = 1
        for p, r in zip(P, rows):
            if p != ell:
                w = w * pow(theta(p, ell), r[i], q) % q
        units.append(w)
    if kind == 'INF':
        u = param
        assert 0 <= u < ell and ellrow == (0,)*k
        for i in range(k):
            assert units[i] == units[0]*theta(1+ell*u*i, ell) % q
        return
    assert kind == 'FIN' and 0 <= param < k
    j = param
    assert ellrow == row(k, ell, ell, j)
    ref = next(i for i in range(k) if (i-j) % ell)
    for i in range(k):
        if i == j:
            continue
        e = vp(i-j, ell)
        assert ellrow[i] == e
        stripped = (i-j) // (ell**e)
        assert units[i]*theta(ref-j, ell) % q == units[ref]*theta(stripped, ell) % q


def expected(k, ell):
    P = primes(k)
    return {(tuple(row(k, ell, p, j) for p in P)) for j in range(-1, k)}


def main():
    for ell in (19, 23, 29, 31):
        for k in (35, 36, 37):
            path = HERE / f'Erdos672Ramified{ell}_{k}.txt'
            lines = path.read_text().splitlines()
            assert not any(s.startswith('REJECT ') for s in lines)
            data = [parse(s, k, ell) for s in lines]
            for kind, param, rows in data:
                check_local(k, ell, kind, param, rows)
            arrays = {rows for kind, param, rows in data}
            assert len(data) == len(arrays) == k+1 and arrays == expected(k, ell)
            assert sum(kind == 'INF' and param == 0 for kind, param, rows in data) == 1
            assert {param for kind, param, rows in data if kind == 'FIN'} == set(range(k))
            print(f'ell={ell} k={k}: {len(data)} distinct arrays; all unit equations checked')

    for pairs, product_value, sums in [([(-4,1),(-2,2),(-1,4)], -4, [-3,0,3]),
                                       ([(9,10),(6,15),(5,18)], 90, [19,21,23])]:
        assert [a*b for a,b in pairs] == [product_value]*3
        assert [a+b for a,b in pairs] == sums and sums[1]-sums[0] == sums[2]-sums[1]
    print('grouped-power identities checked exactly')


if __name__ == '__main__':
    main()
