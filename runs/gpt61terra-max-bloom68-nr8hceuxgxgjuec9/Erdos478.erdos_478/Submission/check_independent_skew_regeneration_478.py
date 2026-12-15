#!/usr/bin/env python3
"""Finite checks of factorial block-regeneration/partial-isometry identities."""
from collections import Counter
from math import prod, exp


def icbrt(x):
    h=int(x**(1/3))
    while (h+1)**3<=x: h+=1
    while h**3>x: h-=1
    return h


def check(p):
    q=p-1
    H=icbrt(q)
    J=(q+H-1)//H
    places=[[] for _ in range(p)]
    b=[0]*J
    f=1
    for n in range(1,q+1):
        f=f*n%p
        j=(n-1)//H
        v=places[f]
        if not v or v[-1]!=j:
            v.append(j)
            b[j]+=1
    support=sum(bool(x) for x in places[1:])
    delta=q-sum(b)
    assert 0 <= delta <= H*(H-1)//2
    assert sum(len(v) for v in places)==sum(b)
    probs=[x/q for x in b]
    odds=[a/(1-a) for a in probs]
    q0=prod(1-a for a in probs)
    patterns=Counter(tuple(v) for v in places[1:])
    def pq(v):
        return q0*prod(odds[j] for j in v)
    overlap=sum(min(c/q,pq(v)) for v,c in patterns.items())
    tv=1-overlap
    q2=1-q0*(1+sum(odds))
    q_access2=sum(pq(v) for v in patterns if len(v)>=2)
    lower=q2-q_access2
    assert tv+1e-11>=lower
    assert q_access2 <= H*H/q+1e-11
    print(f'p={p:7d} H={H:3d} blocks={J:6d} S/q={support/q:.7f} delta={delta:5d} TV={tv:.6f} inaccessible_2plus={lower:.6f} Q_2plus={q2:.6f}')
    # Condition on an actual first hit in block j. The future product law is
    # also the rephased model conditional on its first hit in that block.
    for j in [0, J//2]:
        hits=[v for v in places[1:] if v and v[0]==j]
        if not hits: continue
        tail=Counter(tuple(v[1:]) for v in hits)
        qtail=prod(1-a for a in probs[j+1:])
        def pr(v):
            return qtail*prod(odds[k] for k in v)
        ctv=1-sum(min(c/len(hits),pr(v)) for v,c in tail.items())
        qinaccessible=1-qtail-sum(pr(v) for v in tail if v)
        lam=sum(probs[j+1:])
        lower2=1-exp(-lam)-H*H/q
        assert ctv+1e-11>=qinaccessible
        assert qinaccessible+1e-11>=lower2
        end=min((j+1)*H,q)
        print(f'    first hit j={j:5d} end/q={end/q:.4f} choices={len(hits):3d} conditional_TV={ctv:.6f} inaccessible={qinaccessible:.6f} coarse_bound={lower2:.6f}')


def check_partial_isometry():
    for p in [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101]:
        q=p-1
        f=1
        vals=[]
        for n in range(1,q+1):
            f=f*n%p
            vals.append(f)
        assert f==p-1
        S=len(set(vals))
        survivors=[]
        for y in range(1,p):
            z=y
            hit=False
            for n in range(1,q+1):
                z=z*n%p
                hit |= z==1
            assert z==(-y)%p
            if not hit: survivors.append(y)
        assert len(survivors)==q-S
        assert survivors
    print('partial-isometry rank and Wilson monodromy checked at 24 primes')


def check_graceful():
    for d in range(2,201):
        q=2*d
        v=[]
        low=0; high=d-1
        while low<=high:
            v.append(low); low+=1
            if low<=high:
                v.append(high); high-=1
        assert len(v)==d and set(v)==set(range(d))
        s=[0]+v+v[-2::-1]+[d]
        assert len(s)==q+1
        diffs=[(s[i]-s[i-1])%q for i in range(1,q+1)]
        assert set(diffs)==set(range(q))
        ext=s+[ (s[k]+d)%q for k in range(1,q+1)]
        assert len(set(ext[1:q+1]))==d+1
        assert len(set(ext[d+1:d+q+1]))==q-1
    print('phase-window countermodel checked for d=2,...,200')


def check_quotient(m, p):
    # Random starting phase on the actual orbit, with an independent uniform
    # quotient target. The exceptional phase is exactly t=0.
    from math import comb
    q=p-1
    assert q%m==0
    exponent=q//m
    f=1
    marks=[1]*(q+1)
    for n in range(1,q+1):
        f=f*n%p
        marks[n]=pow(f,exponent,p)
    assert marks[1:m+1]==[1]*m
    alphabet=set(marks)
    assert len(alphabet)==m
    counts={z:0 for z in alphabet}
    occupancy=[0]*(m+1)
    occupancy[0]=m
    def update(z,change):
        old=counts[z]
        occupancy[old]-=1
        counts[z]=old+change
        occupancy[old+change]+=1
    for n in range(1,m+1): update(marks[n],1)
    sums=[0]*(m+1)
    for t in range(q-m+1):
        for k in range(m+1): sums[k]+=occupancy[k]
        if t<q-m:
            update(marks[t+1],-1)
            update(marks[t+m+1],1)
    den=m*(q-m+1)
    random_hit=1-sums[0]/den
    reference=1-(1-1/m)**m
    tv=sum(abs(sums[k]/den-comb(m,k)*(1/m)**k*(1-1/m)**(m-k)) for k in range(m+1))/2
    print(f'quotient p={p:7d} m={m} fixed_hit={1/m:.6f} random_phase_hit={random_hit:.6f} binomial_hit={reference:.6f} count_TV={tv:.6f}')


if __name__=='__main__':
    check_partial_isometry()
    check_graceful()
    for p in (101,1009,10007,100003,1000003): check(p)
    for m,p in ((3,307),(4,577),(5,6581),(6,97369),(8,71761)): check_quotient(m,p)
