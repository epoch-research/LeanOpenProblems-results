#!/usr/bin/env python3
"""Check the causal self-averaging identities for Erdos 478.

Uses exact rational arithmetic for the causal identities and masks at small
primes, and NumPy only for character-sum and larger numerical sanity checks.
These finite checks do not establish the asymptotic conjecture.
"""
from fractions import Fraction as F
from collections import Counter
import math
import sys

import numpy as np


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, math.isqrt(n) + 1))


def primes_through(n):
    return [p for p in range(3, n + 1, 2) if is_prime(p)]


def factorial_word(p):
    f, z = [0], 1
    for k in range(1, p):
        z = z * k % p
        f.append(z)
    return f


def synthetic_word(p):
    q = p - 1
    u = F(q, p)
    W = p * (1 - u ** q)
    S = W.numerator // W.denominator
    R = q - S
    assert R <= S
    return [0] + list(range(1, S + 1)) + list(range(1, R + 1))


def source_data(p, f):
    q = p - 1
    assert len(f) == q + 1 and all(1 <= a < p for a in f[1:])
    first = [q + 1] * p
    eps = [0] * (q + 1)
    prefixes = [set()]
    for k in range(1, q + 1):
        eps[k] = int(first[f[k]] == q + 1)
        if eps[k]:
            first[f[k]] = k
        prefixes.append(prefixes[-1] | {f[k]})
    rho = [0] + [1 - e for e in eps[1:]]
    w = [F(0)] + [F(q, p) ** (q - k) for k in range(1, q + 1)]
    a = [F(0)] + [w[k] * (F(rho[k]) - F(len(prefixes[k-1]), p))
                    for k in range(1, q + 1)]
    D = sum(a)
    W = sum(w)
    assert D == W - len(prefixes[q])
    assert W == p * (1 - F(q, p) ** q)
    # Verify the user's original sum directly.
    direct = sum((eps[j] * w[k] * (F(int(f[j] == f[k])) - F(1, p))
                  for k in range(1, q + 1) for j in range(1, k)), F(0))
    assert direct == D
    return first, eps, prefixes, rho, w, a, D


def matrix_mask(p, pred):
    return [[False if a == 0 or b == 0 or a == b else bool(pred(a, b))
             for b in range(p)] for a in range(p)]


def pieces(A, B, x, y, mask):
    # Four nonnegative integer numerators before the factors 1, 1/p, 1/p,
    # 1/p^2. A and B are sets of first-source labels in the two pasts.
    hit_x, hit_y = x in A, y in B
    U = int(hit_x and hit_y and mask[x][y])
    V = sum(mask[x][b] for b in B) if hit_x else 0
    W = sum(mask[a][y] for a in A) if hit_y else 0
    Z = sum(mask[a][b] for a in A for b in B)
    return U, V, W, Z


def test_word_exact(p, f, arithmetic):
    q = p - 1
    first, eps, prefixes, rho, w, a, D = source_data(p, f)
    inv = [0] + [pow(x, -1, p) for x in range(1, p)]
    C = {1, p - 1}
    # Select B using the actual word; the estimates allow adaptive sets.
    B = {f[k+1] * inv[f[k]] % p for k in range(1, min(q, 5))}
    B |= {1}
    all_mask = matrix_mask(p, lambda x, y: True)
    prod_mask = matrix_mask(p, lambda x, y: x * y % p in C)
    ratio_mask = matrix_mask(p, lambda x, y: y * inv[x] % p in B)
    union_mask = matrix_mask(p, lambda x, y: x * y % p in C or
                             y * inv[x] % p in B)
    generic_mask = matrix_mask(p, lambda x, y: (31*x + 17*y + x*y) % 11 < 5)
    masks = [all_mask, prod_mask, ratio_mask, union_mask, generic_mask]
    dc = len({x*inv[y] % p for x in C for y in C})
    db = len({x*inv[y] % p for x in B for y in B})
    # T[h][mask] and four nonnegative pieces of that masked correlation.
    T = [[F(0)] * len(masks) for _ in range(q)]
    P = [[[F(0)] * 4 for _ in masks] for _ in range(q)]
    G = [F(0)] * q
    Corr = [F(0)] * q
    ns, nr = [0] * q, [0] * q
    hist = [[0] * p for _ in range(q)]
    for h in range(1, q):
        for k in range(1, q - h + 1):
            x, y, ww = f[k], f[k+h], w[k] * w[k+h]
            A, BB = prefixes[k-1], prefixes[k+h-1]
            nu = int(y in A)
            diag_num = p*p*int(x == y)*rho[k] - p*(rho[k] + nu) + len(A)
            diag_direct = sum((p*int(f[j] == x)-1) *
                              (p*int(f[j] == y)-1)
                              for j in range(1, k) if eps[j])
            assert diag_num == diag_direct
            G[h] += ww * F(diag_num, p*p)
            Corr[h] += a[k] * a[k+h]
            product, quotient = x*y % p, y*inv[x] % p
            ns[h] += int(product in C)
            nr[h] += int(quotient in B)
            hist[h][quotient] += 1
            for m, mask in enumerate(masks):
                u, v, z, b = pieces(A, BB, x, y, mask)
                vals = (ww*u, ww*F(v, p), ww*F(z, p), ww*F(b, p*p))
                for r, val in enumerate(vals):
                    P[h][m][r] += val
        for m in range(len(masks)):
            U, V, W, Z = P[h][m]
            T[h][m] = U - V - W + Z
        assert Corr[h] == G[h] + T[h][0]
        # The exact shared-source expression is bounded on its own.
        assert abs(G[h]) <= h + 1
        # Each of the four nonnegative pieces of a union is subadditive.
        assert all(P[h][3][r] <= P[h][1][r] + P[h][2][r] for r in range(4))
        assert sum(P[h][1]) <= ns[h] + 3*len(C)
        assert sum(P[h][2]) <= nr[h] + 3*len(B)
        assert sum(P[h][3]) <= ns[h] + nr[h] + 3*(len(B) + len(C))
        if arithmetic:
            assert nr[h] <= h * len(B)
            # Product fiber packing, for several window lengths.
            Aroot = (p * len(C)) ** (1/3)
            for L in {1, max(1, int(Aroot)), math.isqrt(p), q}:
                assert ns[h] <= len(C) + F(p*len(C), L+1) + L*(L+1)
            excess = max(F(0), abs(T[h][1]) - 4*len(C))
            assert excess**3 <= 27*(p*len(C))**2
            # Check the short-block/quotient-set refinement for both target
            # sequences, including the integer pair-counting inequality.
            assert ns[h]**3 <= 125*p*p*dc
            assert nr[h]**3 <= 64*p*p*db
            for L in {1, 2, max(1, int((p/dc)**(1/3))),
                      max(1, int((p/db)**(1/3))), q}:
                for targets, degree_factor, delta, vals in [
                    (C, 2, dc, [f[k]*f[k+h] % p for k in range(1,q-h+1)]),
                    (B, 1, db, [f[k+h]*inv[f[k]] % p for k in range(1,q-h+1)]),
                ]:
                    blockcounts = [sum(a in targets for a in vals[i:i+L])
                                   for i in range(0, len(vals), L)]
                    assert sum(r*(r-1) for r in blockcounts) <= degree_factor*delta*L*(L-1)
            # The true full-lag Costas hierarchy and its product analogue.
            for t in range(1, q - h):
                product_ratios, gap_ratios = Counter(), Counter()
                for k in range(1, q-h-t+1):
                    product_ratios[(f[k+t]*f[k+h+t]*
                                    inv[f[k]]*inv[f[k+h]]) % p] += 1
                    pk = f[k+h] * inv[f[k]] % p
                    pkt = f[k+h+t] * inv[f[k+t]] % p
                    gap_ratios[pkt * inv[pk] % p] += 1
                assert max(product_ratios.values(), default=0) <= 2*t
                assert max(gap_ratios.values(), default=0) <= t
        else:
            # Only repeated gap S; this is not claimed to be factorial.
            if h < len(prefixes[q]):
                assert ns[h] <= h + 8

    # Check all windows and all masks with exact rational arithmetic.
    for H in range(2, q + 1):
        conv = [sum((a[t-r] if 1 <= t-r <= q else F(0)
                     for r in range(H)), F(0))
                for t in range(1, q+H)]
        conv2 = sum((v*v for v in conv), F(0))
        corr2 = H * sum(v*v for v in a) + 2*sum(
            (H-h)*Corr[h] for h in range(1, H))
        assert conv2 == corr2
        assert H*H*D*D <= (q+H-1)*conv2
        diagavg = F(2, H*H)*sum((H-h)*G[h] for h in range(1, H))
        diag_bound = F(H**3-H, 3*H*H) + F(H-1, H)
        assert diagavg <= diag_bound
        allavg = F(2, H*H)*sum((H-h)*T[h][0] for h in range(1, H))
        for m in range(len(masks)):
            mavg = F(2, H*H)*sum((H-h)*T[h][m] for h in range(1, H))
            rest = allavg - mavg
            rhs = (q+H-1) * (F(q, H) + diag_bound + max(rest, 0) + abs(mavg))
            assert D*D <= rhs
        # Actual all-target energy and the ratio-mask Cauchy step.
        V = [sum(hist[h][z] for h in range(1, H)) for z in range(p)]
        energy = sum(v*v for v in V)
        assert sum(V[z] for z in B)**2 <= len(B) * energy
        ravg = F(2, H*H)*sum((H-h)*T[h][2] for h in range(1, H))
        rup = F(2, H*H)*sum((H-h)*(nr[h]+3*len(B)) for h in range(1, H))
        assert abs(ravg) <= rup
        ratio_l1 = F(2, H*H)*sum((H-h)*nr[h] for h in range(1, H))
        assert ratio_l1*ratio_l1 <= F(4, H*H)*len(B)*energy
        if arithmetic:
            assert ratio_l1 <= len(B)*F(H*H-1,3*H)
            # A generous finite sanity check on the independently stated
            # mixed-gap estimate; this is NOT a proof of its constants.
            bound = p*H*H*(1+math.log(H)) + 10*math.sqrt(p)*H**4
            assert energy <= bound + 1e-8
            unionavg = F(2, H*H)*sum((H-h)*T[h][3] for h in range(1, H))
            rest = allavg-unionavg
            product_l1 = F(2,H*H)*sum((H-h)*ns[h] for h in range(1,H))
            assert abs(unionavg) <= (ratio_l1+product_l1 +
                                      F(3*(len(B)+len(C))*(H-1),H))
            # Check the stronger signed (11a) in exact rational arithmetic:
            # cubing the excess avoids rounding (p*|C|)^(2/3).
            known = (F(q,H) + diag_bound + rest + 3*len(B) +
                     len(B)*F(H*H-1,3*H) + 4*len(C))
            excess = max(F(0), D*D/F(q+H-1) - known)
            assert excess**3 <= 27*(p*len(C))**2
    return D, q, len(prefixes[q])




def test_arbitrary_target_sets(p):
    # For each cardinality, the largest K histogram values give the worst
    # possible adaptive set C or B. Thus these tests cover every subset for
    # the cardinality-only product packing and ratio degree inequalities.
    q = p-1
    f = factorial_word(p)
    inv = [0] + [pow(a,-1,p) for a in range(1,p)]
    for h in range(1,q):
        products = Counter(f[k]*f[k+h] % p for k in range(1,q-h+1))
        ratios = Counter(f[k+h]*inv[f[k]] % p for k in range(1,q-h+1))
        ps = sorted(range(1,p),key=lambda a: -products[a])
        rs = sorted(range(1,p),key=lambda a: -ratios[a])
        nprod = nratio = 0
        for K in range(1,q+1):
            nprod += products[ps[K-1]]
            nratio += ratios[rs[K-1]]
            L = max(1,int((p*K)**(1/3)))
            assert nprod <= K + F(p*K,L+1) + L*(L+1)
            assert max(0,nprod-K)**3 <= 27*(p*K)**2
            assert nratio <= h*K
            if K in {1,2,max(1,q//4),max(1,q//2),q}:
                C, B = ps[:K], rs[:K]
                dc = len({x*inv[y] % p for x in C for y in C})
                db = len({x*inv[y] % p for x in B for y in B})
                assert nprod**3 <= 125*p*p*dc
                assert nratio**3 <= 64*p*p*db

def character_values(p):
    q = p - 1
    factors = [d for d in range(2, q+1) if is_prime(d) and q % d == 0]
    g = next(g for g in range(2, p)
             if all(pow(g, q//d, p) != 1 for d in factors))
    logs = np.zeros(p, dtype=np.int64)
    a = 1
    for k in range(q):
        logs[a] = k
        a = a*g % p
    assert a == 1
    inv = np.zeros(p, dtype=np.int64)
    for a in range(1,p):
        inv[a] = pow(a, -1, p)
    return logs, inv


def all_char_sums(vals, logs, q):
    vals = vals[vals != 0]
    counts = np.bincount(logs[vals], minlength=q)
    return np.fft.ifft(counts) * q


def test_character_hierarchy(p):
    q = p - 1
    logs, inv = character_values(p)
    xs = np.arange(p, dtype=np.int64)
    M = math.isqrt(math.isqrt(p))
    for h in range(1, q):
        left = [np.ones(p, dtype=np.int64)]
        right = [np.ones(p, dtype=np.int64)]
        for t in range(1, M):
            left.append(left[-1] * ((xs+t) % p) % p)
            right.append(right[-1] * ((xs+h+t) % p) % p)
        for s in range(M):
            for t in range(s+1, M):
                old, new = left[s]*right[s] % p, left[t]*right[t] % p
                reduced = np.ones(p, dtype=np.int64)
                for r in range(s+1, t+1):
                    reduced = reduced*((xs+r)%p)%p
                    reduced = reduced*((xs+h+r)%p)%p
                # At least one simple zero, uniformly in h, s, t.
                roots = [(-r) % p for r in range(s+1,t+1)]
                roots += [(-h-r) % p for r in range(s+1,t+1)]
                assert 1 in Counter(roots).values()
                rational = new*inv[old] % p
                reduced_sums = all_char_sums(reduced, logs, q)
                cross_sums = all_char_sums(rational, logs, q)
                assert np.max(np.abs(cross_sums[1:] - reduced_sums[1:]), initial=0) <= 2*s+1e-8
                assert np.max(np.abs(reduced_sums[1:]), initial=0) <= (2*(t-s)-1)*math.sqrt(p)+1e-8
    # All subgroup cosets and several unions: Fourier l1 and exact product
    # counting identity for each h. Checks normalization of the structured bound.
    f = np.array(factorial_word(p), dtype=np.int64)
    for m in [d for d in range(1,q+1) if q % d == 0]:
        residues = [{j} for j in range(min(m, 3))]
        if m >= 2:
            residues.append({0, 1})
        if m >= 4:
            residues.append({0, 1, 2, 3})
        for R in residues:
            indicator = np.array([int(j % m in R) for j in range(q)])
            coeff = np.fft.fft(indicator)/q
            K = int(indicator.sum())
            assert np.abs(coeff).sum() <= math.sqrt(len(R))+1e-9
            for h in range(1, q):
                vals = f[1:q-h+1] * f[1+h:q+1] % p
                sums = all_char_sums(vals, logs, q)
                N = int(indicator[logs[vals]].sum())
                assert abs(np.dot(coeff, sums) - N) < 1e-8*p
                assert N <= K + 5*p**(7/8)*math.sqrt(len(R)) + 1e-8


def test_mixed_curves(p):
    H = min(8, p-2)
    v = np.arange(p, dtype=np.int64)
    values = []
    cur = np.ones(p, dtype=np.int64)
    for d in range(1,H+1):
        cur = cur*((v+d)%p)%p
        values.append(np.bincount(cur, minlength=p))
    for d in range(1,H+1):
        for e in range(1,H+1):
            count = int(np.dot(values[d-1], values[e-1]))
            assert count <= p*math.gcd(d,e) + 10*max(d,e)**2*math.sqrt(p) + 1e-8


def large_data(p, synthetic=False):
    q = p - 1
    ks = np.arange(1, q+1, dtype=np.int64)
    logu = math.log1p(-1/p)
    W = -p*math.expm1(q*logu)
    if synthetic:
        S = math.floor(W)
        R = q-S
        x = np.concatenate((np.arange(1,S+1,dtype=np.int64),
                            np.arange(1,R+1,dtype=np.int64)))
    else:
        x = np.empty(q, dtype=np.int64)
        f = 1
        for k in range(1,q+1):
            f = f*k % p
            x[k-1] = f
    first = np.full(p, q+1, dtype=np.int64)
    np.minimum.at(first, x, ks)
    eps = first[x] == ks
    count_before = np.cumsum(eps, dtype=np.int64)-eps
    S_actual = int(eps.sum())
    if synthetic:
        assert S_actual == S
    rho = 1-eps.astype(np.int64)
    w = np.exp((q-ks)*logu)
    a = w*(rho-count_before/p)
    D = float(a.sum())
    assert abs(D-(W-S_actual)) < 2e-8*p
    H = max(2, math.isqrt(math.isqrt(p)))
    lam = 0.0
    product_bound = 0.0
    for h in range(1,H):
        z = (x[:-h] == x[h:])*rho[:-h] - (
            rho[:-h] + (first[x[h:]] < ks[:-h]))/p + count_before[:-h]/(p*p)
        diag = np.dot(w[:-h]*w[h:], z)
        corr = np.dot(a[:-h],a[h:])
        lam += 2*(H-h)*(corr-diag)/(H*H)
        if synthetic:
            products = x[:-h]*x[h:] % p
            N = int(((products == 1) | (products == p-1)).sum())
            assert N <= h+8
            product_bound += 2*(H-h)*(N+6)/(H*H)
    return H, D/p, lam/p, product_bound/p


def synthetic_ratio_energy(p):
    q = p-1
    W = -p*math.expm1(q*math.log1p(-1/p))
    S = math.floor(W)
    R = q-S
    x = np.concatenate((np.arange(1,S+1,dtype=np.int64),
                        np.arange(1,R+1,dtype=np.int64)))
    inv = np.zeros(p, dtype=np.int64)
    for a in range(1,p):
        inv[a] = pow(a,-1,p)
    H = math.isqrt(p)
    hist = np.zeros(p,dtype=np.int64)
    for h in range(1,H+1):
        vals = x[h:] * inv[x[:-h]] % p
        hist += np.bincount(vals,minlength=p)
    energy = int(np.dot(hist,hist))
    assert energy <= 6*p*H*H
    return H, energy/(p*H*H)


def main():
    for p in primes_through(43):
        test_word_exact(p, factorial_word(p), True)
        test_arbitrary_target_sets(p)
        if p >= 7:
            test_word_exact(p, synthetic_word(p), False)
        test_mixed_curves(p)
    print('exact first-source, mask, diagonal, convolution, Costas, mixed-energy checks: primes <= 43')
    print('cardinality-only product and ratio bounds checked for all target sets: primes <= 43')
    for p in [5,7,11,17,31,43,83,101,127,257]:
        test_character_hierarchy(p)
    print('uniform product-character correlations and coset Fourier checks: through p=257')
    print('kind p H D/p full-distinct-Lambda/p product-bound/p')
    maxp = 1000003 if '--large' in sys.argv else 100003
    for p in [1009,10007,100003,1000003]:
        if p > maxp:
            continue
        assert is_prime(p)
        for syn in [False,True]:
            H, D, lam, pb = large_data(p,syn)
            print(('synthetic' if syn else 'factorial'),p,H,
                  f'{D:.9g}',f'{lam:.9g}',f'{pb:.9g}')
    for p in [1009,10007,100003]:
        H, E = synthetic_ratio_energy(p)
        print('synthetic mixed energy',p,'H',H,'E/(p H^2)',f'{E:.9g}')
    c = 1-math.exp(-1)
    I = ((-2*math.e + math.exp(2/math.e) + math.exp(2)) *
         math.exp(-2-2/math.e)/4)
    print('synthetic Lambda/p limit:',format(I,'.12f'),'c:',format(c,'.12f'))


if __name__ == '__main__':
    main()
