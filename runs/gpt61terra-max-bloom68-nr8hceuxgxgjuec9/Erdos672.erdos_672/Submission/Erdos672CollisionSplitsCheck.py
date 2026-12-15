#!/usr/bin/env python3
"""Exact finite part of the collision/divisor-split reduction; standard library only.

For each relevant k=110 step, generate every positive primitive AP having at
least one repeated squarefree kernel, count all such pairs, and test the
necessary small-prime parity condition.  See Erdos672CollisionSplits.md.
"""
from collections import Counter
from math import gcd, isqrt, comb

K = 109
LENGTH = K + 1


def is_prime(n):
    return n >= 2 and all(n % p for p in range(2, isqrt(n) + 1))


def prime_power(n):
    if n < 2:
        return False
    for p in range(2, isqrt(n) + 1):
        if n % p == 0:
            while n % p == 0:
                n //= p
            return n == 1
    return True


def squarefree(n):
    return all(n % (p * p) for p in range(2, isqrt(n) + 1))


def collision_events(k, d):
    """Counter {n: number of distinct equal-kernel pairs of T_i=n+i*d}.

    Completeness: h=j-i, a=sf(T_i) divides h, x^2=T_i/a,
    y^2=T_j/a, 0<x<y, and (y-x)(y+x)=(h/a)*d.  Conversely every
    event generated below has two terms with the same squarefree kernel.
    """
    K = k - 1
    out = Counter()
    for h in range(1, k):
        for a in range(1, h + 1):
            if h % a or not squarefree(a) or gcd(a, d) != 1:
                continue
            B = (h // a) * d
            for u in range(1, isqrt(B) + 1):
                if B % u:
                    continue
                v = B // u
                if v == u or (v - u) % 2:
                    continue
                x = (v - u) // 2
                assert x > 0
                root_term = a * x * x
                for i in range(K - h + 1):
                    n = root_term - i * d
                    if n > 0 and gcd(n, d) == 1:
                        out[n] += 1
    return out


def sieve(n):
    arr = bytearray(b"\x01") * (n + 1)
    arr[0:2] = b"\x00\x00"
    for p in range(2, isqrt(n) + 1):
        if arr[p]:
            arr[p*p:n+1:p] = b"\x00" * ((n-p*p)//p + 1)
    return [p for p in range(2, n+1) if arr[p]]


FACTOR_PRIMES = sieve(50000)
PRIMES = [p for p in range(2, LENGTH) if is_prime(p)]
assert len(PRIMES) == 29


def first_odd_valuation_prime(n, d):
    # If the whole product is a square, each of these sums must be even.
    for p in PRIMES:
        parity = 0
        for i in range(LENGTH):
            t = n + i*d
            while t % p == 0:
                parity ^= 1
                t //= p
        if parity:
            return p
    return None


def squarefree_core(n):
    assert 0 < n < 50000**2
    a = 1
    for p in FACTOR_PRIMES:
        if p*p > n:
            break
        odd = False
        while n % p == 0:
            odd = not odd
            n //= p
        if odd:
            a *= p
    if n > 1:
        # All arguments tested below are < 50000^2.
        a *= n
    return a


def direct_pair_count(k, n, d):
    cs = Counter(squarefree_core(n+i*d) for i in range(k))
    return sum(comb(v, 2) for v in cs.values())


def check_generator_against_direct_factorization():
    # Exhaustive low-range comparison independent of the gap factorization.
    checks = 0
    for k in range(2, 11):
        for d in range(1, 21):
            events = collision_events(k, d)
            for n in range(1, 401):
                if gcd(n, d) == 1:
                    assert events[n] == direct_pair_count(k, n, d), (k, n, d)
                    checks += 1
    print('direct-generator cross-checks:', checks)


def check_actual_pair(k, n, d, i, j):
    a = squarefree_core(n+i*d)
    assert a == squarefree_core(n+j*d)
    x, y = isqrt((n+i*d)//a), isqrt((n+j*d)//a)
    assert n+i*d == a*x*x and n+j*d == a*y*y and x < y
    h = j-i
    assert h % a == 0
    assert (h//a)*d == y*y-x*x
    g = gcd(d, 4)
    D = d//g
    if d % 2:
        l, r = y-x, y+x
    else:
        assert x % 2 == y % 2 == 1
        l, r = (y-x)//2, (y+x)//2
    assert (l*r) % D == 0
    U = gcd(D, l)
    V = D//U
    assert gcd(U, V) == 1 and l % U == 0 and r % V == 0
    alpha, beta = l//U, r//V
    assert a*alpha*beta*(1 if d % 2 else 4//g) == h
    return min(U,V), max(U,V)


def check_actual_examples():
    # An actual positive primitive AP may have two collisions for D>K.
    assert gcd(1225,79) == 1 and 79 > 25
    check_actual_pair(26, 1225, 79, 0, 9)
    check_actual_pair(26, 1225, 79, 23, 25)
    assert 1225+79 == 8*163 and 163 > 26
    # The audited three-square example has a small reduced step.
    assert [44+5*i for i in (1,25,49)] == [7**2,13**2,17**2]
    assert gcd(44,5) == 1 and 5 <= 109
    # A different primitive AP with three actual square terms and large
    # reduced step: its three root-pair splits are all different.
    assert gcd(289,2520) == 1 and 2520//4 > 4**4
    assert [289+2520*i for i in range(3)] == [17**2,53**2,73**2]
    splits = {check_actual_pair(5,289,2520,i,j)
              for i,j in ((0,1),(0,2),(1,2))}
    assert len(splits) == 3
    # The local-only 5-term example is not a global square.
    assert (212274+1) % 7 == 0 and (212274+1) % 49 != 0
    print('actual examples: large-step two-pair AP; three-square AP with',
          'splits', sorted(splits), '; audited examples compatible')


def main():
    steps = []
    for d in range(1, 4*K + 1):
        g = gcd(d, 4)
        D = d // g
        if not (D == 1 or prime_power(D)):
            continue
        # The global collision bound already rules out D > K.
        if D > K:
            continue
        steps.append(d)
    total_events = distinct = enough_pairs = parity_survivors = 0
    max_pairs = 0
    covered = Counter()
    witnesses = Counter()
    for d in steps:
        events = collision_events(LENGTH, d)
        total_events += sum(events.values())
        distinct += len(events)
        max_pairs = max(max_pairs, max(events.values(), default=0))
        eligible = [n for n, c in events.items() if c >= 16]
        enough_pairs += len(eligible)
        surviving = []
        for n in eligible:
            assert direct_pair_count(LENGTH, n, d) == events[n], (n,d)
            witness = first_odd_valuation_prime(n, d)
            if witness is None:
                surviving.append(n)
            else:
                witnesses[witness] += 1
        parity_survivors += len(surviving)
        covered[gcd(d, 4)] += 1
        if surviving:
            raise AssertionError((d, surviving[:10]))
    print('k=110: finite rigidity-reduced steps by gcd(d,4):', dict(sorted(covered.items())))
    print('steps:', len(steps), 'collision events:', total_events,
          'distinct (d,n) candidates:', distinct, 'max pairs:', max_pairs)
    print('at least 16 pairs:', enough_pairs, 'small-prime parity survivors:', parity_survivors)
    print('first odd-valuation prime counts:', dict(sorted(witnesses.items())))
    assert parity_survivors == 0
    assert enough_pairs == 1424
    check_generator_against_direct_factorization()
    check_actual_examples()


if __name__ == '__main__':
    main()
