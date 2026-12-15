#!/usr/bin/env python3
"""Audit listed field matches and final boundary profiles for k=38,...,50.

This checks every listed Q=163 and (163,97) record by direct modular powers,
tests all such records at 61, compares all surviving row arrays with the
actual boundary arrays, and checks the Darmon--Merel groupings.  It does not
by itself assert the first/two-prime lists are exhaustive: that is the job
of the two separate, different-order C++ enumerators.
"""
import argparse
from math import prod
from pathlib import Path
from Erdos672CubicRowsAudit import deep, direct_match, primes_below, row_options

COUNTS = {
    38: (53, 49, 10), 39: (62, 60, 20), 40: (57, 69, 28),
    41: (50, 68, 26), 42: (43, 71, 28), 43: (52, 78, 34),
    44: (79, 91, 46), 45: (108, 96, 50),
    46: (121, 93, 46), 47: (124, 82, 34), 48: (175, 77, 28),
    49: (206, 74, 24), 50: (209, 69, 18),
}


def labels(tokens):
    return dict(tuple(map(int, token.split(':'))) for token in tokens)


def audit(k):
    P = primes_below(k)
    hidden = (5, 13, 17, 23, 31, 37)
    assert all(pow(p, 54, 163) == 1 for p in hidden)
    visible = tuple(p for p in P if p not in hidden)
    assert all(pow(p, 54, 163) != 1 for p in visible)
    assert all(pow(p, 32, 97) != 1 for p in hidden)
    opts = {p: row_options(k, p) for p in P}
    lookup = {p: {lab: row for row, lab in opts[p]} for p in P}
    def decode(v, ps):
        assert tuple(v) == ps
        return {p: lookup[p][v[p]] for p in ps}
    zero = (0,) * k
    boundary = {tuple(zero for p in P)}
    boundary.update(tuple(deep(k, p, j) for p in P) for j in range(k))
    assert len(boundary) == k+1
    path = Path(__file__).with_name(f'Erdos672CubicExtended{k}.txt')
    first, second, final = [], [], []
    for line in path.read_text().splitlines():
        t = line.split()
        if t[0] == 'ROW':
            tau = int(t[1].split('=')[1])
            first.append((tau, decode(labels(t[2:]), visible)))
        elif t[0] == 'SECOND':
            tau1 = int(t[1].split('=')[1])
            tau2 = int(t[2].split('=')[1])
            second.append((tau1, tau2, decode(labels(t[3:]), P)))
        elif t[0] == 'FINAL':
            final.append(decode(labels(t[1:]), P))
        else:
            raise AssertionError(line)
    c1, c2, wantmixed = COUNTS[k]
    assert (len(first), len(second), len(final)) == (c1, c2, k+1)
    first_set = set()
    for tau, rows in first:
        assert 0 <= tau <= 163 and direct_match(rows, 163, tau)
        first_set.add((tau, tuple(rows[p] for p in visible)))
    assert len(first_set) == c1
    second_set, survives, mixed = set(), set(), 0
    for tau1, tau2, rows in second:
        assert 0 <= tau1 <= 163 and 0 <= tau2 <= 97
        assert all(sum(rows[p]) % 3 == 0 for p in P)
        assert direct_match(rows, 163, tau1) and direct_match(rows, 97, tau2)
        assert (tau1, tuple(rows[p] for p in visible)) in first_set
        profile = tuple(rows[p] for p in P)
        second_set.add(profile)
        common = set(range(k))
        for p in P:
            if rows[p] != zero:
                common.intersection_update(j for j in range(k) if deep(k, p, j) == rows[p])
        mixed += not bool(common)
        if any(direct_match(rows, 61, t) for t in range(62)):
            assert common
            survives.add(profile)
    assert len(second_set) == c2 and mixed == wantmixed
    final_set = {tuple(rows[p] for p in P) for rows in final}
    assert len(final_set) == k+1 and survives == final_set == boundary

    # The positive grouped products have constant coefficient class at each
    # p, and a nonzero common step.  Valid also for a subset of zero rows.
    for j in range(k):
        if j >= 4 and k-1-j >= 4:
            pairs = ((-4, 1), (-2, 2), (-1, 4))
        elif j <= 3:
            pairs = ((9, 10), (6, 15), (5, 18))
        else:
            pairs = ((-9, -10), (-6, -15), (-5, -18))
        sums = [a+b for a, b in pairs]
        products = [a*b for a, b in pairs]
        assert len(set(products)) == 1 and sums[1]-sums[0] == sums[2]-sums[1] != 0
        assert all(a*b and 0 <= j+a < k and 0 <= j+b < k for a, b in pairs)
        for p in P:
            r = deep(k, p, j)
            assert len({(r[j+a]+r[j+b]) % 3 for a, b in pairs}) == 1
    print(f'k={k}: first={c1}, two-field={c2}, mixed={mixed}, '
          f'three-field={len(survives)}=all boundaries; groupings verified')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('k', type=int, choices=tuple(COUNTS))
    audit(parser.parse_args().k)
