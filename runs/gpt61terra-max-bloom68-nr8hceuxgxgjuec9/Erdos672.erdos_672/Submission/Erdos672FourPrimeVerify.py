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
    steps_file = argv[3] if len(argv)>3 else '/tmp/e672_four_steps.txt'
    output = run([binary, '--four-records', steps_file, threads], check=True,
                 capture_output=True, text=True).stdout.splitlines()
    assert output[-1] == 'four-prime finite certificate: PASS'
    print('\n'.join(output[:4]))
    rows = [tuple(map(int,line.split()[1:])) for line in output
            if line.startswith('CAND ')]
    assert len(rows) == 1561 and len({(d,n) for d,n,c,p in rows}) == 1561
    assert sum(n for d,n,c,p in rows) == 36201465
    witnesses = Counter()
    for d,n,c,p in rows:
        D = d//gcd(d,4)
        assert 0<n and 1<=d<=4*619333 and D<=619333 and omega(D)==4
        assert gcd(n,d)==1 and c>=16
        assert n+K*d < 50000**2  # guard the factorization routine's bound
        assert direct_pair_count(LENGTH,n,d)==c, (d,n,c)
        assert first_odd_valuation_prime(n,d)==p and p>0, (d,n,p)
        witnesses[p] += 1
    print('direct full-AP factorizations / prime-parity checks:',len(rows))
    assert dict(sorted(witnesses.items())) == {2:1,3:75,5:123,7:311,11:746,13:138,17:64,19:38,
        23:40,29:3,31:15,37:4,41:2,43:1}
    assert max(d for d,n,c,p in rows)==12320
    assert max(n for d,n,c,p in rows)==237169
    rng=Random(672)
    steps = [840,1050,2100,2310,4620,10080,12320,13650,15015,
             83978,335912,619333,2477332]
    steps += [rng.randrange(1,335913) for _ in range(4)]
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
    print('four-prime independent verification: PASS')


if __name__ == '__main__':
    main()
