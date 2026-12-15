#!/usr/bin/env python3
"""Exact checks accompanying Erdos672UnrestrictedCollisions.md.

With --sat, also generate and independently verify the length-33 finite
zero-sum certificate.  The latter requires kissat, drat-trim, and lrat-check
on PATH.  This is a mathematical/computer certificate, not a Lean proof.
"""
from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt
from pathlib import Path
import argparse
import subprocess
import tempfile


def factors(n):
    assert n > 0
    out = {}
    p = 2
    while p*p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            out[p] = e
        p += 1
    if n > 1:
        out[n] = 1
    return out


def valuation(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def collision_pairs(n, d, k):
    terms = [n+i*d for i in range(k)]
    return [(i, j) for i, j in combinations(range(k), 2)
            if isqrt(terms[i]*terms[j])**2 == terms[i]*terms[j]]


def odd_product_valuation(n, d, k, p):
    return sum(valuation(n+i*d, p) for i in range(k))


def finite_ap_checks():
    # Actual positive primitive APs; none is a counterexample.
    examples = [
        (1, 1, 110, 111, 109, 1),
        (1225, 79, 26, 2, 163, 1),
        (2893471681, 734894160, 110, 10, 17, 7),
        (4085374755361, 82153503191760, 110, 6, 31, 5),
    ]
    for n, d, k, expected, p, exponent in examples:
        assert n > 0 and d > 0 and gcd(n, d) == 1
        pairs = collision_pairs(n, d, k)
        assert len(pairs) == expected, (n, d, len(pairs), expected)
        assert odd_product_valuation(n, d, k, p) == exponent
        assert exponent % 2
        print(f'n={n}, d={d}, k={k}: P={expected}, v_{p}(F)={exponent}')

    n, d, k = 2893471681, 734894160, 110
    roots = {0: 53791, 35: 169159, 37: 173449, 45: 189641, 52: 202751}
    assert all(n+i*d == x*x for i, x in roots.items())
    assert collision_pairs(n, d, k) == list(combinations(sorted(roots), 2))
    D = d // gcd(d, 4)
    assert D == 183723540 and D > 109**4
    assert factors(D) == {2: 2, 3: 1, 5: 1, 7: 2, 11: 1, 13: 1, 19: 1, 23: 1}
    pp = [p**e for p, e in factors(D).items()]
    full = (1 << len(pp))-1
    signatures = {}
    splits = {}
    for i, j in combinations(sorted(roots), 2):
        x, y = roots[i], roots[j]
        assert x < y and x % 2 and y % 2
        L, M = (y-x)//2, (y+x)//2
        assert 4*L*M == (j-i)*d
        assert gcd(L, M) == 1
        mask, u = 0, 1
        for bit, z in enumerate(pp):
            assert (L % z == 0) != (M % z == 0)
            if M % z == 0:
                mask |= 1 << bit
            else:
                u *= z
        signatures[i,j] = mask
        splits[i,j] = tuple(sorted((u, D//u)))
    assert len(set(splits.values())) == 10
    for i, j, ell in combinations(sorted(roots), 3):
        assert signatures[i,j] ^ signatures[j,ell] ^ signatures[i,ell] == 0
    assert len({min(mask, mask ^ full) for mask in signatures.values()}) == 10
    print('five-square large-D example: 10 distinct splits and all triangle identities pass')
    print('D factorization:', factors(D), 'normalized splits:', splits)

    # This six-term subproduct is square even though the full 110-product is not.
    n, d = 49, 120
    idx = [0, 1, 2, 4, 11, 15]
    rr = [7, 13, 17, 23, 37, 43]
    assert all(n+i*d == x*x for i, x in zip(idx, rr))
    assert odd_product_valuation(n, d, 110, 409) == 1
    print('49+120i: six-square subproduct exists; v_409(full product)=1')


def ec_add(P, Q, mod=None):
    # E: y^2=x^3+2x^2-148x+280.  None denotes the point at infinity.
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    z, w = Q
    if mod is not None:
        x, y, z, w = (int(v) % mod for v in (x, y, z, w))
        if x == z and (y+w) % mod == 0:
            return None
        if x == z:
            slope = (3*x*x+4*x-148)*pow(2*y, -1, mod) % mod
        else:
            slope = (w-y)*pow((z-x) % mod, -1, mod) % mod
        X = (slope*slope-2-x-z) % mod
        Y = (slope*(x-X)-y) % mod
        return (X, Y)
    x, y, z, w = map(Fraction, (x, y, z, w))
    if x == z and y == -w:
        return None
    slope = (3*x*x+4*x-148)/(2*y) if x == z else (w-y)/(z-x)
    X = slope*slope-2-x-z
    return X, slope*(x-X)-y


def ec_mul(m, P):
    Q = None
    while m:
        if m & 1:
            Q = ec_add(Q, P)
        P = ec_add(P, P)
        m //= 2
    return Q


def finite_ec_checks():
    P = (34, 192)
    assert P[1]**2 == (P[0]-10)*(P[0]-2)*(P[0]+14)
    P2 = ec_add(P, P)
    P3 = ec_add(P2, P)
    assert P2 == (11, 15)
    assert P3 == (Fraction(6466, 529), Fraction(-297024, 12167))
    for p, order in ((5, 4), (7, 6)):
        Q = None
        for m in range(1, order+1):
            Q = ec_add(Q, P, p)
            if m < order:
                assert Q is not None
        assert Q is None
    X, Y = P3
    s = (12*(X-2)+2*Y)/(X*X-4)
    assert s == Fraction(1380, 2717)
    u, v = s.denominator, s.numerator
    a = u*u-2*u*v-v*v
    b = u*u+v*v
    n0, d0 = a*a, b*b-a*a
    q = gcd(abs(a), b)
    assert gcd(n0, d0) == q*q
    assert (n0//(q*q), d0//(q*q)) == (4085374755361, 82153503191760)
    print('elliptic point: mod-5 order 4, mod-7 order 6; 3P gives the stated AP')

    # A separate large example exercises simultaneously primes 2,3,5,7,11,13.
    X, Y = ec_mul(24, P)
    Y = -Y
    s = (12*(X-2)+2*Y)/(X*X-4)
    w = (X*s*s-12*s-2)/2
    assert 0 < s < 1 and w*w == s**4-12*s**3+2*s*s+12*s+1
    u, v = s.denominator, s.numerator
    r0, r1, r2 = u*u-2*u*v-v*v, u*u+v*v, u*u+2*u*v-v*v
    r4 = u*u*w
    assert r4.denominator == 1
    r4 = int(r4)
    n0, d0 = r0*r0, r1*r1-r0*r0
    q = gcd(abs(r0), r1)
    assert gcd(n0, d0) == q*q
    n, d = n0//(q*q), d0//(q*q)
    assert gcd(n, d) == 1 and d % (8*9*5*7*11*13) == 0
    assert all(r % q == 0 for r in (r0,r1,r2,r4))
    assert all(n+i*d == (r//q)**2 for i, r in zip((0,1,2,4),(r0,r1,r2,r4)))
    assert len(str(n)) == len(str(d)) == 648
    assert len(collision_pairs(n, d, 110)) == 6
    assert odd_product_valuation(n, d, 110, 37) == 3
    print('-24P yields 648-digit primitive n,d, d divisible by 8*9*5*7*11*13, P=6, v_37(F)=3')


def zero_sum_witness_32():
    # This is only a combinatorial coloring, not an asserted actual AP.
    colors = [int(c) for c in '01333130013122212001213331300133']
    assert len(colors) == 32 and all(0 <= c < 4 for c in colors)
    for h in range(1, 32):
        for a in range(32-3*h):
            assert colors[a] ^ colors[a+h] ^ colors[a+2*h] ^ colors[a+3*h]
    print('32-term F_2^2 coloring avoiding zero-sum 4-APs passes')


def zero_sum_formula_33():
    k, rank = 33, 2
    clauses, nv = [], 0

    def var():
        nonlocal nv
        nv += 1
        return nv

    def xor(x, y, z):
        # z iff x XOR y. Check the truth table independently here.
        block = [[-x, -y, -z], [x, y, -z], [x, -y, z], [-x, y, z]]
        clauses.extend(block)

    for x, y, z in product((False, True), repeat=3):
        literal = {1: x, 2: y, 3: z}
        block = [[-1, -2, -3], [1, 2, -3], [1, -2, 3], [-1, 2, 3]]
        holds = all(any(literal[abs(t)] == (t > 0) for t in c) for c in block)
        assert holds == (z == (x ^ y))

    bits = [[var() for _ in range(rank)] for _ in range(k)]
    # Translation fixes v_0=0. GL(2,2) sends v_1 to 0 or (1,0).
    clauses += [[-bits[0][0]], [-bits[0][1]], [-bits[1][1]]]
    num_aps = 0
    for h in range(1, (k-1)//3+1):
        for a in range(k-3*h):
            num_aps += 1
            parity = []
            for b in range(rank):
                values = [bits[a+j*h][b] for j in range(4)]
                z1, z2, z = var(), var(), var()
                xor(values[0], values[1], z1)
                xor(values[2], values[3], z2)
                xor(z1, z2, z)
                parity.append(z)
            clauses.append(parity)
    assert num_aps == 165 and nv == 1056 and len(clauses) == 4128
    return nv, clauses


def sat_certificate():
    nv, clauses = zero_sum_formula_33()
    with tempfile.TemporaryDirectory(prefix='e672-global-collisions-') as td:
        p = Path(td)
        cnf, drat, lrat = p/'rank.cnf', p/'rank.drat', p/'rank.lrat'
        with cnf.open('w') as f:
            f.write(f'p cnf {nv} {len(clauses)}\n')
            for c in clauses:
                f.write(' '.join(map(str, c))+' 0\n')
        solve = subprocess.run(['kissat', '--plain', '-q', str(cnf), str(drat)],
                               capture_output=True, text=True)
        assert solve.returncode == 20 and 'UNSATISFIABLE' in solve.stdout, solve.stdout
        trim = subprocess.run(['drat-trim', str(cnf), str(drat), '-U', '-L', str(lrat)],
                              capture_output=True, text=True)
        assert trim.returncode == 0 and 's VERIFIED' in trim.stdout, trim.stdout
        check = subprocess.run(['lrat-check', str(cnf), str(lrat)],
                               capture_output=True, text=True)
        assert check.returncode == 0 and 'c VERIFIED' in check.stdout, check.stdout
    print('33-term zero-sum certificate: 165 APs, 1056 vars, 4128 clauses; RUP and LRAT verified')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--sat', action='store_true', help='also run the external RUP/LRAT certificate')
    args = parser.parse_args()
    finite_ap_checks()
    finite_ec_checks()
    zero_sum_witness_32()
    zero_sum_formula_33()
    if args.sat:
        sat_certificate()
    print('all requested exact checks PASS')


if __name__ == '__main__':
    main()
