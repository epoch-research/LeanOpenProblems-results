#!/usr/bin/env python3
"""Exact checks for StructuralLast478.md; uses actual factorials only.

Usage: python3 Submission/check_structural_last478.py
No finite computation is an asymptotic proof.  All class, polynomial,
reflection, and auxiliary-ratio tests below use integer arithmetic mod p.
The Fourier test is a separate floating-point check of an exact identity.
"""
from collections import Counter
from itertools import combinations
from math import comb, gcd, isqrt, lcm, pi
import cmath


def icbrt(n):
    """Exact integer cube root, with no floating-point endpoint issue."""
    h = 0
    while (h+1)**3 <= n:
        h += 1
    return h


def primes_below(n):
    sieve = bytearray(b"\x01") * n
    sieve[:2] = b"\x00\x00"
    for d in range(2, isqrt(n - 1) + 1):
        if sieve[d]:
            sieve[d*d:n:d] = b"\x00" * (((n-1-d*d)//d)+1)
    return [i for i in range(n) if sieve[i]]


def order(x, p):
    u = 1
    for k in range(1, p):
        u = u*x % p
        if u == 1:
            return k
    raise AssertionError((x, p))


def character_classes(p, d):
    q = p-1
    assert q % d == 0
    # Find a primitive d-th root as a d-th-power character value.
    for a in range(2, p):
        z = pow(a, q//d, p)
        if order(z, p) == d:
            roots = {pow(z, j, p): j for j in range(d)}
            break
    else:
        raise AssertionError((p, d))
    return [None]+[roots[pow(a, q//d, p)] for a in range(1, p)], z


def polymul_linear(poly, root, p):
    # Input ascending coefficients; multiply by (1 - root*z).
    out = [0]*(len(poly)+1)
    for j, c in enumerate(poly):
        out[j] = (out[j]+c) % p
        out[j+1] = (out[j+1]-c*root) % p
    return out


def trim(a):
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def polyrem(a, b, p):
    a = trim(a[:])
    b = trim(b[:])
    inv = pow(b[-1], -1, p)
    while len(a) >= len(b) and any(a):
        t = a[-1]*inv % p
        shift = len(a)-len(b)
        for i, c in enumerate(b):
            a[shift+i] = (a[shift+i]-t*c) % p
        trim(a)
    return a


def polygcd(a, b, p):
    a, b = trim(a[:]), trim(b[:])
    while any(b):
        a, b = b, polyrem(a, b, p)
    v = pow(a[-1], -1, p)
    return [(x*v) % p for x in a]


def check_general_multiplication(p, f, K):
    """Check the simultaneous k=2,...,K actual-factorial identities."""
    q = p-1
    M = lcm(*range(2,K+1))
    if q % M:
        return
    N = q//K
    signatures = [[] for _ in range(N+1)]
    periods = []
    for k in range(2,K+1):
        C = 1
        for a in range(k):
            C = C*f[a*q//k] % p
        phase = 1
        step = pow(pow(k,k,p), -1, p)
        periods.append(order(pow(k,k,p),p))
        for n in range(1,N+1):
            phase = phase*step % p
            left = 1
            for a in range(k):
                left = left*f[a*q//k+n] % p
            assert left == C*phase*f[k*n] % p
            signatures[n].append(left*pow(f[k*n],-1,p) % p)
    L = lcm(*periods)
    affine = {(k,0) for k in range(1,K+1)}
    affine.update((1,a*q//k) for k in range(2,K+1) for a in range(1,k))
    affine = sorted(affine)
    J = len(affine)
    H = icbrt(p)
    assert K*H < p
    B = 1+q//(H+1)+K*H*(H+1)//2
    for (a,b),(c,d) in combinations(affine,2):
        assert sum(f[a*n+b] == f[c*n+d] for n in range(1,N+1)) <= B
    cnt = good = 0
    for n in range(1,N+1):
        for s in range(n+L,N+1,L):
            assert signatures[n] == signatures[s]
            x = [f[a*t+b] for t in (n,s) for a,b in affine]
            cnt += 2
            good += 2*(len(set(x)) == 2*J)
    a,b = divmod(N,L)
    assert cnt == L*a*a+2*a*b+b-N
    assert cnt-good <= (3*J*J-J)*B*((N+L-1)//L)+J*J*N
    if (p,K) == (601,4):
        assert (N,L,J,cnt,good) == (150,25,9,750,354)


def check(p):
    q = p-1
    f = [1]*p
    for i in range(1, p):
        f[i] = i*f[i-1] % p
    assert f[-1] == p-1 and f[q-1] == 1
    r = Counter(f[1:])
    S = len(r)
    D = q-S
    assert sum(r.values()) == q

    # Wilson and the parity-stable multiplicities, inclusive 0,...,q.
    ev = Counter(f[0::2]); od = Counter(f[1::2])
    for n in range(p):
        assert f[n]*f[q-n] % p == (1 if n % 2 else p-1)
    for a in range(1, p):
        ai = pow(a, -1, p)
        assert ev[a] == ev[-ai % p] and od[a] == od[ai]
        assert r[a]+r[-a % p] == r[ai]+r[-ai % p]

    # Adjacent ratios are the actual labels, and quadratic products split evenly.
    sq = {x*x % p for x in range(1, p)}
    pair_counts = Counter()
    for n in range(q):
        assert f[n+1]*pow(f[n], -1, p) % p == n+1
        assert ((f[n]*f[n+1] % p) in sq) == ((n+1) in sq)
        pair_counts[(f[n]*f[n+1] % p) in sq] += 1
    assert pair_counts[True] == pair_counts[False] == q//2

    # Actual duplication and triplication, for both residue classes mod 3.
    m = q//2
    inv4 = pow(4, -1, p)
    phase = 1
    for n in range(m+1):
        assert f[n]*f[m+n] % p == f[m]*phase*f[2*n] % p
        phase = phase*inv4 % p
    N = p//3; a = N; b = 2*p//3
    c = f[a]*f[b] % p
    inv27 = pow(27, -1, p)
    phase = 1
    for n in range(N+1):
        assert f[n]*f[a+n]*f[b+n] % p == c*phase*f[3*n] % p
        phase = phase*inv27 % p

    # Cubic product histogram, exact Jacobi table and resulting R_0 bounds.
    if q % 3 == 0:
        cls, z = character_classes(p, 3)
        cs = Counter(cls[f[n]*f[n+1]*f[n+2] % p] for n in range(q-1))
        assert [cs[i] for i in range(3)] == [q//3-1, q//3, q//3]
        R = Counter(cls[f[n]] for n in range(1, p))
        assert R[1] == R[2]
        jc = [0, 0, 0]
        for t in range(2, p):  # t=0,1 give zero character terms
            jc[(cls[t]+cls[(1-t) % p]) % 3] += 1
        # J = U + V*omega, since omega^2 = -1-omega.
        U, V = jc[0]-jc[2], jc[1]-jc[2]
        assert U*U-U*V+V*V == p
        real2 = [2*U-V, 2*V-U, -U-V]
        counts = Counter((cls[t], cls[t+1]) for t in range(1, p-1))
        sig = lambda j: 2 if j % 3 == 0 else -1
        support_classes = [sum(cls[a] == h for a in r) for h in range(3)]
        for i in range(3):
            for j in range(3):
                rhs = p-2-sig(i)-sig(j)-sig(i-j)+real2[(i+j)%3]
                assert rhs == 9*counts[(i,j)], (p,i,j,U,V,rhs,counts[(i,j)])
                caps = sum(min(support_classes[h]*support_classes[(h+i)%3],
                               support_classes[(h+i)%3]*support_classes[(h+i+j)%3],
                               2*support_classes[h]*support_classes[(h+i+j)%3])
                           for h in range(3))
                assert counts[(i,j)] <= caps
            assert sum(support_classes[h]*support_classes[(h+i)%3]
                       for h in range(3)) >= q//3
        assert 2*p+23-real2[0] <= 27*R[0]
        assert 27*R[0] <= 17*p-13+2*real2[0]
        if p <= 101:
            left = [1]
            for n in range(q-1):
                x = f[n]*f[n+1]*f[n+2] % p
                left = polymul_linear(left, pow(x,q//3,p), p)
            right = []
            for j in range(q):
                right.append(sum((-1)**k*comb(q//3,k)
                                 for k in range(j//3+1)) % p)
            assert left == right

        # Joint phases for the actual duplication and triplication identities.
        L = lcm(order(4, p), order(27, p))
        a0, b0 = divmod(N, L)
        expected = L*a0*a0+2*a0*b0+b0
        buckets = Counter(n % L for n in range(1, N+1))
        assert sum(v*v for v in buckets.values()) == expected
        slopes = [1, 1, 2, 1, 1, 3]
        offsets = [0, m, 0, N, 2*N, 0]
        def indices(t):
            return [u*t+v for u,v in zip(slopes,offsets)]
        H = icbrt(p)
        B = 1+q//(H+1)+3*H*(H+1)//2
        # Check the affine-dispersion bound for all 15 within-row comparisons.
        for i,j in combinations(range(6), 2):
            count = sum(f[indices(n)[i]] == f[indices(n)[j]]
                        for n in range(1,N+1))
            assert count <= B, (p,i,j,count,B)
        if p <= 2000 and L <= N:
            cnt = good = 0
            cross = Counter()
            for n in range(1, N+1):
                for s in range(n+L, N+1, L):
                    cnt += 2
                    x = [f[i] for i in indices(n)+indices(s)]
                    good += 2*(len(set(x)) == 12)
                    k = (s-n)//L
                    for i in range(6):
                        for j in range(6):
                            if x[i] == x[6+j]:
                                cross[(k,i,j)] += 1
                                cross[(-k,j,i)] += 1
                    r2n = f[n]*f[m+n]*pow(f[2*n],-1,p) % p
                    r2s = f[s]*f[m+s]*pow(f[2*s],-1,p) % p
                    r3n = f[n]*f[N+n]*f[2*N+n]*pow(f[3*n],-1,p) % p
                    r3s = f[s]*f[N+s]*f[2*N+s]*pow(f[3*s],-1,p) % p
                    assert r2n == r2s and r3n == r3s
            assert cnt == expected-N and good <= cnt
            for (k,i,j), count in cross.items():
                identical = (slopes[i] == slopes[j] and
                             offsets[i] == offsets[j]+slopes[j]*k*L)
                assert count <= (N if identical else B), (p,k,i,j,count,B)
            assert cnt-good <= 102*B*((N+L-1)//L)+36*N
            if p == 193:
                assert (L, cnt, good) == (48, 32, 20)
                assert [f[i] for i in indices(1)+indices(49)] == [
                    1,137,2,181,168,6,115,148,109,112,29,175]

    # Quartic four-product histogram when p = 5 mod 8.
    if p % 8 == 5:
        cls4, _ = character_classes(p, 4)
        C4 = Counter()
        for n in range(p-3):
            x = f[n]*f[n+1]*f[n+2]*f[n+3] % p
            C4[cls4[x]] += 1
        assert [C4[i] for i in range(4)] == [
            (p-5)//4, (p-1)//4, (p-5)//4, (p-1)//4]

    # Generalized simultaneous multiplication through k=4 and k=5.
    for K in (4,5):
        check_general_multiplication(p, f, K)

    # Full symmetric/derivative gcd identities at small primes.
    if p <= 101:
        Q = [1]
        for x in f[1:]:
            # Q(T) times (T-x), ascending coefficients.
            out = [0]*(len(Q)+1)
            for i, coeff in enumerate(Q):
                out[i] = (out[i]-coeff*x) % p
                out[i+1] = (out[i+1]+coeff) % p
            Q = out
        dQ = [(i*Q[i]) % p for i in range(1,len(Q))]
        assert len(polygcd(Q,dQ,p))-1 == D
        if p % 4 == 1:
            B = [1]
            for x in f[1:]:
                out = [0]*(len(B)+1)
                for i, coeff in enumerate(B):
                    out[i] = (out[i]-coeff*x*x) % p
                    out[i+1] = (out[i+1]+coeff) % p
                B = out
            assert B[q//2] == 0
        # Floating complex Fourier check, independent of the finite-field test.
        g = next(g for g in range(2,p) if order(g,p) == q)
        logs = {pow(g,j,p):j for j in range(q)}
        values = [0]*q; support = [0]*q
        for x, count in r.items():
            values[logs[x]] = count
            support[logs[x]] = 1
        aggregate = 0j
        for k in range(1,q):
            w = cmath.exp(2j*pi*k/q)
            ss = sum(values[j]*w**j for j in range(q))
            hh = sum(support[j]*w**j for j in range(q))
            term = ss*hh.conjugate()
            if p == 13 and k == 5:
                assert g == 2 and abs(term.real-(1-3**0.5)) < 1e-9
            aggregate += term
        assert abs(aggregate.real-q*D) < 1e-7*q*q
        assert abs(aggregate.imag) < 1e-7*q*q
    return S


def main():
    ps = [p for p in primes_below(2001) if p >= 5]
    for p in ps:
        check(p)
    print(f"checked {len(ps)} actual primes p<2001, including exact class, Wilson, duplication/triplication and phase counts")
    print("checked affine dispersion and simultaneous k=2,...,K multiplication for K=4,5 when lcm(1,...,K) divides p-1")
    print("checked polynomial/gcd and complex Fourier formulas at primes p<=101")
    print("p=193: 32 ordered off-diagonal phase matches, 20 with 12 distinct factorial values")
    print("p=601: K=4 gives 750 ordered phase matches, 354 with 18 distinct factorial values")
    for p,K in [(3061,5),(11941,6),(15361,6)]:
        assert all(p%d for d in range(2,isqrt(p)+1))
        f = [1]*p
        for n in range(1,p):
            f[n] = n*f[n-1] % p
        check_general_multiplication(p,f,K)
    print("checked additional general cases (p,K)=(3061,5),(11941,6),(15361,6)")
    for p in [1009, 10007, 100003, 1000003]:
        # Independent direct support only; no finite data implies a limit.
        v=1; seen=set()
        for n in range(1,p):
            v=v*n % p
            seen.add(v)
        assert v == p-1
        print(f"p={p} support={len(seen)} density={len(seen)/p:.9f}")


if __name__ == '__main__':
    main()
