#!/usr/bin/env python3
"""Independent Python audit of the listed cubic Q=37 matches and *all*
Q=67 extensions.  The two C++ programs certify exhaustion of the first list.
For the second field this uses an independent scalar, 2+2 meet-in-the-middle
on the four hidden primes, rechecks survivors by direct modular powers, and
compares complete row arrays with the expected boundary arrays.
"""
import argparse
from itertools import product
from math import isqrt, prod
from pathlib import Path


def primes_below(k):
    return tuple(p for p in range(2, k) if all(p % d for d in range(2, isqrt(p)+1)))


def vp(n, p):
    n = abs(n)
    assert n
    e = 0
    while n % p == 0:
        e += 1
        n //= p
    return e


def deep(k, p, j):
    r = [vp(i-j, p) % 3 if i != j else 0 for i in range(k)]
    r[j] = -sum(r) % 3
    return tuple(r)


def row_options(k, p):
    zero = (0,) * k
    seen = {zero}
    options = [(zero, -1)]
    for j in range(k):
        r = deep(k, p, j)
        if r not in seen:
            seen.add(r)
            options.append((r, j))
    return options


def char_vector(rows, q):
    k = len(next(iter(rows.values())))
    return tuple(prod(pow(p, ((q-1)//3) * row[i], q) for p, row in rows.items()) % q
                 for i in range(k))


def direct_match(rows, q, tau):
    k = len(next(iter(rows.values())))
    x = char_vector(rows, q)
    y = tuple(1 if tau == q else pow((tau+i) % q, (q-1)//3, q) for i in range(k))
    zero = next((i for i in range(k) if y[i] == 0), None)
    ref = 1 if zero == 0 else 0
    return all(i == zero or x[i] * y[ref] % q == x[ref] * y[i] % q for i in range(k))


def audit(k):
    P = primes_below(k)
    assert P == (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
    hidden = (11, 23, 29, 31)
    visible = tuple(p for p in P if p not in hidden)
    assert all(pow(p, 12, 37) == 1 for p in hidden)
    assert all(pow(p, 12, 37) != 1 for p in visible)
    opts = {p: row_options(k, p) for p in P}
    look = {p: {label: row for row, label in opts[p]} for p in P}
    path = Path(__file__).with_name(f'Erdos672CubicRows{k}.txt')
    first = []
    for line in path.read_text().splitlines():
        tokens = line.split()
        assert tokens[0] == 'ROW'
        tau = int(tokens[1].split('=')[1])
        labels = dict(map(lambda x: tuple(map(int, x.split(':'))), tokens[2:]))
        assert tuple(labels) == visible and 0 <= tau <= 37
        rows = {p: look[p][labels[p]] for p in visible}
        assert direct_match(rows, 37, tau)
        first.append((tau, rows))
    assert len({(t, tuple(rows[p] for p in visible)) for t, rows in first}) == len(first)
    assert len(first) == {35: 42, 36: 41, 37: 40}[k]

    # Primitive root 2 gives exact additive cubic logs at 67.
    log = {}
    x = 1
    for e in range(66):
        assert x not in log
        log[x] = e % 3
        x = x * 2 % 67
    assert x == 1 and len(log) == 66
    def weighted(p, row):
        return tuple(log[p] * r % 3 for r in row)
    def sumvec(u, v):
        return tuple((a+b) % 3 for a, b in zip(u, v))
    # Split 11,31 | 23,29, unlike the primary 4-deep extension loop.
    A = [(sumvec(weighted(11, a), weighted(31, d)), a, d)
         for (a, _), (d, _) in product(opts[11], opts[31])]
    B = [(sumvec(weighted(23, b), weighted(29, c)), b, c)
         for (b, _), (c, _) in product(opts[23], opts[29])]
    def context(tau):
        zero = next((i for i in range(k) if tau < 67 and (tau+i) % 67 == 0), None)
        ref = 1 if zero == 0 else 0
        pos = tuple(i for i in range(k) if i != zero and i != ref)
        return zero, ref, pos
    contexts = {context(t) for t in range(68)}
    def signature(v, ref, pos):
        return bytes((v[i]-v[ref]) % 3 for i in pos)
    tables = {}
    for zero, ref, pos in contexts:
        amap = {}
        for v, a, d in A:
            amap.setdefault(signature(v, ref, pos), []).append((a, d))
        blist = [(signature(v, ref, pos), b, c) for v, b, c in B]
        tables[zero, ref, pos] = amap, blist

    zero_row = (0,) * k
    boundary = {tuple(zero_row for _ in P)}
    boundary.update(tuple(deep(k, p, j) for p in P) for j in range(k))
    assert len(boundary) == k+1
    survivors = set()
    matches = 0
    for _, visible_rows in first:
        vec = tuple(sum(log[p] * visible_rows[p][i] for p in visible) % 3 for i in range(k))
        for tau in range(68):
            zero, ref, pos = ctx = context(tau)
            target = tuple(0 if tau == 67 else
                           (0 if i == zero else log[(tau+i) % 67]) for i in range(k))
            need = bytes((target[i]-target[ref]-vec[i]+vec[ref]) % 3 for i in pos)
            amap, blist = tables[ctx]
            for sig, b, c in blist:
                complement = bytes((u-v) % 3 for u, v in zip(need, sig))
                for a, d in amap.get(complement, ()):
                    rows = dict(visible_rows)
                    rows.update({11: a, 23: b, 29: c, 31: d})
                    assert direct_match(rows, 67, tau)
                    profile = tuple(rows[p] for p in P)
                    assert profile in boundary
                    survivors.add(profile)
                    matches += 1
    assert matches == k+1 and survivors == boundary
    # Check the same anchor-dependent Darmon--Merel grouping for every j.
    for j in range(k):
        if j >= 4 and k-1-j >= 4:
            pairs = ((-4, 1), (-2, 2), (-1, 4))
        elif j <= 3:
            pairs = ((9, 10), (6, 15), (5, 18))
        else:
            pairs = ((-9, -10), (-6, -15), (-5, -18))
        sums = [a+b for a, b in pairs]
        assert len({a*b for a, b in pairs}) == 1
        assert sums[1]-sums[0] == sums[2]-sums[1] != 0
        assert all(a*b and 0 <= j+a < k and 0 <= j+b < k for a, b in pairs)
        for p in P:
            r = deep(k, p, j)
            assert len({(r[j+a]+r[j+b]) % 3 for a, b in pairs}) == 1
    extensions = len(first) * prod(len(opts[p]) for p in hidden)
    assert extensions == {35: 2211300, 36: 3835755, 37: 6152640}[k]
    print(f'k={k} ell=3: first37={len(first)}, implicit extensions={extensions}, '
          f'passes37,67={matches}, distinct={len(survivors)}, mixed=0')


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('k', type=int, choices=(35, 36, 37))
    audit(ap.parse_args().k)
