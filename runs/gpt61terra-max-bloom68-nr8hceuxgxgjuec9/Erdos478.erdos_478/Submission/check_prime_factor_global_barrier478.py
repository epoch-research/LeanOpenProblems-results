from math import comb, gcd, lcm


def primes_below(n):
    ps = []
    for x in range(2, n):
        if all(x % r for r in ps if r * r <= x):
            ps.append(x)
    return ps


def order(a, p):
    z = 1
    for n in range(1, p):
        z = z * a % p
        if z == 1:
            return n
    raise AssertionError((a, p))


ps = primes_below(200)
checks = 0
for p in ps[1:]:
    q = p - 1
    f = [1] * p
    for n in range(1, p):
        f[n] = f[n-1] * n % p
    assert f[q] == q
    L = 1
    for B in range(2, p):
        k = B
        L = lcm(L, order(pow(k, k, p), p))
        roots = [a * p // k for a in range(k)]
        c = 1
        for t in roots:
            c = c * f[t] % p
        for n in range(p // k + 1):
            top = 1
            for t in roots:
                top = top * f[t+n] % p
            expected = c * f[k*n] * pow(pow(k, -k, p), n, p) % p
            assert top == expected, (p, k, n)
            checks += 1
        h = 0
        power = 1
        while power <= q // B:
            power *= B
            h += 1
        m = sum(1 for ell in ps if ell <= B and q % ell != 0)
        if m >= h:
            assert L >= comb(m, h), (p, B, L, m, h)
        N = p // B
        a, b = divmod(N, L)
        off = L*a*(a-1) + 2*a*b
        direct = sum((n-s) % L == 0 for n in range(1, N+1)
                     for s in range(1, N+1) if n != s)
        assert off == direct and off * L <= N*N
        # Formula (4) makes vector equality equivalent to the congruence.
        for n in range(1, N+1):
            for s in range(1, N+1):
                if B <= 10:  # independent modular vector comparison
                    same = all(pow(j, j*(n-s), p) == 1 for j in range(2, B+1))
                    assert same == ((n-s) % L == 0), (p, B, n, s)
        checks += 1

p = 17
f = [1]*p
for n in range(1, p):
    f[n] = f[n-1]*n % p
ix = (2,10,4,6,14,12)
assert tuple(f[i] for i in ix) == (2,14,7,6,8,12)
r1 = f[2]*f[10]*pow(f[4], -1, p) % p
r2 = f[6]*f[14]*pow(f[12], -1, p) % p
assert r1 == r2 == 4 and len({f[i] for i in ix}) == 6
print(f'checked {checks} factorial/period cases over {len(ps)-1} odd primes below 200; p=17 example passed')

from collections import Counter
p, N, L = 65537, 32768, 16
freq = Counter()
f = 1
for n in range(1, N + 1):
    f = f*n % p
    freq[n % L, f] += 1
E = sum(v*(v-1) for v in freq.values())
a, b = divmod(N, L)
T = L*a*(a-1) + 2*a*b
assert (T, E) == (67076096, 1064)
print(f'p={p}: ordered derived-ratio matches {T}, singleton matches among them {E}')
