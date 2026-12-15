#!/usr/bin/env python3
"""Independently verify candidate records and sample entire event maps.

Build Erdos672CollisionFiniteCheck.cpp first.  This standard-library-only verifier
reruns that exhaustive search, independently factors all terms for EVERY
reported P>=16 candidate, and compares complete event maps against the
separate Python generator at small, large, odd, even and exceptional steps.
"""
from collections import Counter
from math import gcd, isqrt
from random import Random
from subprocess import run
from sys import argv
from Erdos672CollisionSplitsCheck import (
    K, LENGTH, collision_events, direct_pair_count, first_odd_valuation_prime)


def omega(n):
    total = 0
    p = 2
    while p*p <= n:
        if n % p == 0:
            total += 1
            while n % p == 0:
                n //= p
        p += 1
    return total + (n > 1)


def main():
    binary = argv[1] if len(argv) > 1 else '/tmp/e672twoprime'
    threads = argv[2] if len(argv) > 2 else '24'
    output = run([binary, '--records', threads], check=True,
                 capture_output=True, text=True).stdout.splitlines()
    assert output[-1] == 'two-prime finite certificate: PASS'
    print('\n'.join(output[:4]))
    rows = [tuple(map(int,line.split()[1:])) for line in output
            if line.startswith('CAND ')]
    assert len(rows) == 1870 and len({(d,n) for d,n,c,p in rows}) == 1870
    assert sum(n for d,n,c,p in rows) == 1737884
    witnesses = Counter()
    for d,n,c,p in rows:
        D = d//gcd(d,4)
        assert 0<n and 1<=d<=4*K*K and D<=K*K and omega(D)==2
        assert gcd(n,d)==1 and c>=16
        assert n+K*d < 50000**2  # guard the factorization routine's bound
        assert direct_pair_count(LENGTH,n,d)==c, (d,n,c)
        assert first_odd_valuation_prime(n,d)==p and p>0, (d,n,p)
        witnesses[p] += 1
    print('direct full-AP factorizations / prime-parity checks:',len(rows))
    assert dict(sorted(witnesses.items())) == {2:225,3:414,5:388,7:341,
        11:419,13:40,17:11,19:21,23:8,29:1,37:2}
    assert max(d for d,n,c,p in rows)==308
    assert max(n for d,n,c,p in rows)==6889
    rng=Random(672)
    steps = [1,2,3,4,6,15,30,60,77,79,95,105,150,203,231,308,436,
             512,991,1530,2310,6270,13090,16380,23762,47524]
    steps += [512*u for u in (97,101,103,107,109,113,121,125,127)]
    steps += [rng.randrange(1,47525) for _ in range(12)]
    steps = sorted(set(steps))
    checked_entries=0
    direct_samples=0
    for d in steps:
        raw = run([binary,'--dump',str(d)],check=True,
                  capture_output=True,text=True).stdout.splitlines()
        got = {int(n):int(c) for n,c in (line.split() for line in raw)}
        want = collision_events(LENGTH,d)
        assert got == want, (d, len(got),len(want))
        checked_entries += sum(got.values())
        # A separate, direct squarefree-core count checks representative APs;
        # avoid the fixed-bound factorer if a sampled n is too large.
        safe = [(n,c) for n,c in got.items() if n+K*d < 50000**2]
        selected = (sorted(safe,key=lambda x: (-x[1],x[0]))[:3]
                    + rng.sample(safe,min(3,len(safe))))
        for n,c in selected:
            assert direct_pair_count(LENGTH,n,d)==c, (d,n,c)
            direct_samples += 1
        print('complete collision map agrees for d:',d,
              'events:',sum(got.values()),flush=True)
    print('full-map comparisons:',len(steps),'pair entries:',checked_entries,
          'additional direct AP counts:',direct_samples)
    print('two-prime independent verification: PASS')


if __name__ == '__main__':
    main()
