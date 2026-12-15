#!/usr/bin/env python3
"""Independent direct-integer check of the k=35, ell=7 two-anchor lemma.

Unlike Erdos672TwoAnchorsCheck.py, this uses ordinary integer power-free
coefficients and straightforward binary enumeration, not base-8 vectors or
Gray-code updates.  The proof reducing the global problem to these finite
checks is in Erdos672PairGrouping.md.  This is not an unrestricted solution.
"""
from itertools import combinations
from math import isqrt, prod

K, ELL = 35, 7
P = tuple(p for p in range(2, K)
          if all(p % q for q in range(2, isqrt(p) + 1)))
assert P == (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)


def valuation(n, p):
    assert n != 0
    n = abs(n)
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def deep_contribution(p, anchor):
    exps = [valuation(i - anchor, p) if i != anchor else 0
            for i in range(K)]
    exps[anchor] = -sum(exps) % ELL
    return tuple(p ** (e % ELL) for e in exps)


# Independent direct shallow classification.  The residue z is deep exactly
# when its representative in [0, p^H) is one of the 35 indices.
shallow2 = []
for p in P:
    H, modulus = 1, p
    while modulus <= K - 1:
        H += 1
        modulus *= p
    rows = []
    for z in range(K, modulus):
        exps = tuple(valuation(z - i, p) for i in range(K))
        assert max(exps) < H
        if sum(exps) % ELL == 0:
            maximum = max(exps)
            maxima = tuple(i for i, e in enumerate(exps) if e == maximum)
            rows.append((z, maxima, exps))
    if p == 2:
        assert [(z, maxima) for z, maxima, _ in rows] == [
            (40, (8,)), (42, (10,)), (49, (17,)),
            (56, (24,)), (58, (26,))]
        shallow2 = rows
    else:
        assert rows == []

# Every active deep row is represented independently by an actual integer
# p-power divisor of the power-free coefficient, not a digit encoding.
C = [[deep_contribution(p, j) for j in range(K)] for p in P]
binary = []
for a, b in combinations(range(K), 2):
    for mask in range(1 << len(P)):
        chosen = [C[t][b if mask >> t & 1 else a] for t in range(len(P))]
        coefficients = tuple(prod(row[i] for row in chosen) for i in range(K))
        if len(set(coefficients)) == K:
            binary.append(chosen)
assert len(binary) == 120

# Removing any subset of prime rows covers all active/absent choices; any
# distinct ternary choice has a distinct binary completion (as documented).
profiles = set()
for chosen in binary:
    for active in range(1 << len(P)):
        coeffs = tuple(prod(row[i] for t, row in enumerate(chosen)
                             if active >> t & 1) for i in range(K))
        if len(set(coeffs)) == K:
            profiles.add(coeffs)
assert len(profiles) == 54


def forbidden_five(A, reflected):
    def ix(t):
        return K - 1 - t if reflected else t
    for p in P:
        def v(t):
            # Coefficients can equal 1; unlike 0, it has valuation zero.
            return valuation(A[ix(t)], p)
        if (2*v(12) - v(9) - v(16)) % ELL:
            return False
        if (2*v(12) - v(8) - v(18)) % ELL:
            return False
    return True


left = sum(forbidden_five(A, False) for A in profiles)
right = sum(forbidden_five(A, True) for A in profiles)
assert (left, right) == (27, 27)
assert all(forbidden_five(A, False) or forbidden_five(A, True)
           for A in profiles)

# A shallow 2-row must have its unique maximum among the two anchors.  Check
# all choices for the other anchor and both deep rows of each remaining prime.
shallow_distinct = 0
for z, (anchor,), exps in shallow2:
    two = tuple(2 ** (e % ELL) for e in exps)
    for other in range(K):
        if other == anchor:
            continue
        for mask in range(1 << (len(P) - 1)):
            chosen = [C[t][other if mask >> (t - 1) & 1 else anchor]
                      for t in range(1, len(P))]
            coeffs = tuple(two[i] * prod(row[i] for row in chosen)
                           for i in range(K))
            shallow_distinct += len(set(coeffs)) == K
assert shallow_distinct == 0

print('independent integer-coefficient check: shallow classification passed')
print('  deep rows: 120 binary completions, 54 distinct ternary profiles')
print('  endpoint five-group violations: 27 left, 27 right')
print('  shallow 2-rows: no completion with 35 distinct coefficients')
