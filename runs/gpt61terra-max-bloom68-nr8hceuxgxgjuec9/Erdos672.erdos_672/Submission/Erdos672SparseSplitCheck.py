#!/usr/bin/env python3
"""Exact length-110 sparse split certificate; see Erdos672CollisionSplits.md.

No floating point or external packages. It checks every possible larger
prime-power split factor V in 110..109^2, then every exceptional step.
"""
from collections import Counter
from math import gcd
from Erdos672CollisionSplitsCheck import prime_power, squarefree, collision_events

K = 109


def main():
    # B=a*r^2 with a squarefree and ar<=K.  A collision's B is in this set.
    B = {a*r*r for a in range(1,K+1) if squarefree(a)
         for r in range(1,K//a+1)}
    assert len(B) == 395 and max(B) == K*K
    exceptional = []
    scores = Counter()
    checked = 0
    for V in range(K+1, K*K+1):
        if not prime_power(V):
            continue
        checked += 1
        residues = Counter(b % V for b in B if gcd(b,V) == 1)
        m = max(residues.values(), default=0)
        for c in (1,2):
            W = V//gcd(V,c)
            mult = 1+(2*K-2)//W
            score = m*mult
            scores[c,score] += 1
            if score >= 15:
                exceptional.append((V,c,m,mult,score))
    print('sparse B size:',len(B),'max:',max(B))
    print('prime-power V in (109,11881]:',checked)
    for c in (1,2):
        print('c',c,'maximum score:',max(s for (cc,s) in scores if cc==c),
              'scores >= 10:',sorted((s,n) for (cc,s),n in scores.items() if cc==c and s>=10))
    print('scores >=15:',exceptional)
    assert exceptional == [(128,2,6,4,24)]
    # V>109^2: all B are distinct modulo V and V/gcd(V,c)>216,
    # so the score is at most one.  Thus the sole exceptional factor is 128.
    assert (K*K+1)//2 > 2*K-2
    Us = [u for u in range(1,128)
          if u*128 > K*K and u % 2 == 1 and prime_power(u)]
    assert Us == [97,101,103,107,109,113,121,125,127]
    print('exceptional complementary factors U:',Us)
    for U in Us:
        d = 4*128*U
        assert gcd(d,4) == 4
        events = collision_events(K+1,d)
        mx = max(events.values(),default=0)
        print('U:',U,'d:',d,'events:',sum(events.values()),
              'distinct:',len(events),'max pairs:',mx,flush=True)
        assert mx < 16
    print('sparse two-prime reduction certificate: PASS')

    # General fixed-split bound m(V)*(1+floor(216/(V/gcd(V,c)))).
    # For omega(D)=3 and D>109^2, the special split contributes <=1,
    # so one of the three other splits must contribute at least 5.  Its
    # larger factor V contains at most two of the three prime powers.
    M=K*K
    omega_small=[0]*(M+1)
    for p in range(2,M+1):
        if omega_small[p]==0:
            for j in range(p,M+1,p): omega_small[j]+=1
    score={c:[0]*(M+1) for c in (1,2)}
    for v in range(1,M+1):
        m=max(Counter(b%v for b in B if gcd(b,v)==1).values())
        for c in (1,2):
            score[c][v]=m*(1+(2*K-2)//(v//gcd(v,c)))
    possible_v=[v for v in range(K+1,M+1)
                if omega_small[v]<=2 and score[2][v]>=5]
    vmax=max(possible_v)
    assert vmax==671
    coarse=vmax*vmax
    print('three-prime coarse bound:',coarse,'max V:',vmax,
          'qualifying V:',len(possible_v))

    # Enumerate every D<=coarse with exactly three distinct prime factors;
    # sum the valid split-specific bounds for all its four unitary splits.
    # The sieve records each maximal prime-power component exactly once.
    components=[[] for _ in range(coarse+1)]
    isprime=bytearray(b'\1')*(coarse+1); isprime[:2]=b'\0\0'
    for p in range(2,coarse+1):
        if not isprime[p]: continue
        if p*p<=coarse:
            isprime[p*p:coarse+1:p]=b'\0'*((coarse-p*p)//p+1)
        power=p
        while power<=coarse:
            for j in range(power,coarse+1,power):
                if (j//power)%p: components[j].append(power)
            power*=p
    counts=Counter(); passing=Counter(); maxD=Counter()
    for D in range(2,coarse+1):
        pp=components[D]
        if len(pp)!=3: continue
        divisors=[1]
        for q in pp: divisors += [q*u for u in divisors]
        large=[max(u,D//u) for u in divisors if u<=D//u]
        assert len(large)==4
        for g in (1,2,4):
            if gcd(g*D,4)!=g: continue
            c=1 if g==2 else 2
            upper=sum(score[c][v] if v<=M else 1 for v in large)
            counts[g]+=1
            if upper>=16:
                passing[g]+=1
                maxD[g]=max(maxD[g],D)
    assert dict(counts)=={4:172956,1:73242,2:73242}
    assert dict(passing)=={4:4988,1:1780,2:1780}
    assert dict(maxD)=={4:83978,1:45365,2:45365}
    print('three-prime all steps by g:',dict(sorted(counts.items())))
    print('sum-of-split bounds >=16 by g:',dict(sorted(passing.items())))
    print('maximum possible D by g:',dict(sorted(maxD.items())))
    print('sparse three-prime reduction certificate: PASS')


if __name__ == '__main__':
    main()
