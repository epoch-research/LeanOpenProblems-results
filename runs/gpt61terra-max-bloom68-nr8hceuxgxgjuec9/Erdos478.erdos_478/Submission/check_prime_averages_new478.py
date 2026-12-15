#!/usr/bin/env python3
"""Finite sanity checks for PrimeAveragesNew478.md (not asymptotic proofs)."""
from collections import Counter
from itertools import product
from math import comb, gcd, isqrt, lcm, prod


def primes_below(n):
    sieve = bytearray(b'\1') * n
    sieve[:2] = b'\0\0'
    for p in range(2, isqrt(n - 1) + 1):
        if sieve[p]:
            sieve[p*p:n:p] = b'\0' * ((n - 1 - p*p)//p + 1)
    return [i for i, ok in enumerate(sieve) if ok]


def fact_word(p):
    f = [1] * p
    for n in range(1, p):
        f[n] = f[n-1] * n % p
    return f


def order(a, p):
    o = p - 1
    t = o
    z = 2
    factors = []
    while z * z <= t:
        if t % z == 0:
            factors.append(z)
            while t % z == 0:
                t //= z
        z += 1
    if t > 1:
        factors.append(t)
    for z in factors:
        while o % z == 0 and pow(a, o // z, p) == 1:
            o //= z
    return o


def phi(n):
    return sum(gcd(i, n) == 1 for i in range(1, n + 1))


def check_word(p):
    q = p - 1
    m = q // 2
    f = fact_word(p)
    assert f[q] == p-1
    for n in range(q+1):
        assert f[n] * f[q-n] % p == (1 if n % 2 else p-1)
    for n in range(m+1):
        assert f[n]*f[m+n] % p == f[m]*pow(4, -n, p)*f[2*n] % p
    omega = order(4, p)
    assert m % omega == 0
    J = m//omega
    R = [f[n]*f[m+n]*pow(f[2*n], -1, p) % p for n in range(1,m+1)]
    hist = Counter(R)
    assert len(hist) == omega and set(hist.values()) == {J}
    assert sum(v*v for v in hist.values()) == m*J
    assert sum(comb(v, 2) for v in hist.values()) == m*(J-1)//2
    for d in range(1, q+1):
        right = q % (2*d) == 0 and pow(2, q//d, p) == 1
        assert (J % d == 0) == right, (p,d,J)
    assert sum(phi(d) for d in range(1,J+1) if J%d == 0) == J
    rr = Counter(f[1:])
    C2 = sum(comb(v,2) for v in rr.values())
    C3 = sum(comb(v,3) for v in rr.values() if v >= 3)
    D = q - len(rr)
    assert C2-C3 <= D <= C2
    C2gaps = sum(f[n] == f[n+h] for h in range(1,q) for n in range(1,q-h+1))
    assert C2 == C2gaps
    if p % 8 == 1:
        assert J % 2 == 0


def check_all_gauss(p, K):
    f = fact_word(p)
    for k in range(2, min(K, p-1)+1):
        nmax = p//k
        t = [a*p//k for a in range(k)]
        C = 1
        for a in t:
            C = C*f[a] % p
        for n in range(nmax+1):
            v = 1
            for a in t:
                v = v*f[a+n] % p
            assert v == C*pow(k, -k*n, p)*f[k*n] % p


def check_synthetic(p, K):
    q = p-1
    assert p % 9 == 4 and all(pow(k, q//3, p) == 1 for k in range(2,K+1))
    M = 4
    for k in range(2,K+1):
        M = lcm(M, order(k,p))
    assert gcd(3,M) == 1
    s = next(1 + M*t for t in range(3) if (1+M*t) % 3 == 0)
    f = fact_word(p)
    x = [pow(a,s,p) for a in f]
    m = q//2
    assert x[0] == x[1] == 1 and x[m] == f[m] and x[q] == p-1
    assert all(x[n]*x[q-n] % p == (1 if n%2 else p-1) for n in range(q+1))
    assert all(x[n]*x[m+n] % p == f[m]*pow(4,-n,p)*x[2*n] % p for n in range(m+1))
    assert all(pow(a,q//3,p) == 1 for a in x)
    assert len(set(x[1:])) <= q//3
    ratios = {x[n]*pow(x[n-1],-1,p) % p for n in range(1,q+1)}
    assert len(ratios) < q
    for k in range(2,K+1):
        t = [a*p//k for a in range(k)]
        const = 1
        for a in t: const = const*x[a] % p
        for n in range(p//k+1):
            v = 1
            for a in t: v = v*x[a+n] % p
            assert v == const*pow(k, -k*n, p)*x[k*n] % p
    return s, len(set(x[1:]))


def check_iid():
    # Exhaustive exact mean for small groups: no independence claim in asymptotics.
    for p in (3,5,7):
        q=p-1; m=q//2; total=0; count=0
        for u in product(range(1,p), repeat=q):
            R=[u[n-1]*u[m+n-1]*pow(u[2*n-1],-1,p) % p for n in range(1,m+1)]
            h=Counter(R)
            total += sum(v*v for v in h.values())
            count += 1
        # E(E_R) = m + m(m-1)/q.
        assert total*q == count*(m*q + m*(m-1))


def main():
    ps=primes_below(500)
    for p in ps:
        if p>2:
            check_word(p)
            check_all_gauss(p,12)
    cases = [(31,2),(157,2),(499,3),(643,5),(1597,5)]
    synth=[(p,K,*check_synthetic(p,K)) for p,K in cases]
    check_iid()
    print('OK:',len(ps)-1,'odd primes below 500; Wilson, Gauss, orders, moments, gaps')
    print('OK: iid ratio-energy expectation exhaustively for p=3,5,7')
    print('OK: synthetic (p,K,s,support):', synth)
    p=23; f=fact_word(p); q=p-1
    roots=sum(sum(prod((n+j)%p for j in range(1,h+1))%p==1
                  for n in range(p)) for h in range(3,q,2))
    missed=p-len(set(f[1:]))
    assert roots == 8 and missed == 7
    print('OK: p=23 odd-gap root-sum vs p-|A|:', roots, missed)
    # Lucas-Lehmer and the exact derived-ratio energy; the full histogram
    # is checked by the separate C++ program, not by this small script.
    p = (1 << 31) - 1
    ll = 4
    for _ in range(31-2): ll = (ll*ll-2) % p
    assert ll == 0 and pow(2, 31, p) == 1 and pow(2, 1, p) != 1
    m = (p-1)//2; J = m//31
    assert J == 34636833 and m*(J-1)//2 == 18595507567312368
    print('OK: Mersenne primality/order and exact derived-ratio collision count')

if __name__ == '__main__':
    main()
