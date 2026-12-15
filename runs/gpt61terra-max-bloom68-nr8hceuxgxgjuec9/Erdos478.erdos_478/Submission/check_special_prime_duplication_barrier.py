#!/usr/bin/env python3
"""Check exact Wilson, duplication and quotient properties of a synthetic word.

The construction is not the factorial word and is not a counterexample to
Erdos 478. See SpecialPrimeDuplicationBarrier478.md for the proof and limits.
"""
import random
from math import isqrt, exp
from sys import argv


def factor(n):
    out=[]
    for x in range(2, isqrt(n)+1):
        if n%x == 0:
            out.append(x)
            while n%x == 0: n//=x
        if x*x > n: break
    if n>1: out.append(n)
    return out


def is_prime(p):
    return p > 1 and all(p%d for d in range(2,isqrt(p)+1))


def primitive_root(p):
    primes=factor(p-1)
    for g in range(2,p):
        if all(pow(g,(p-1)//r,p)!=1 for r in primes): return g
    raise ValueError('no generator')


def experiment(p,d,seed):
    assert is_prime(p) and p%4==3 and p>=11 and (p-1)%d==0
    q=p-1; m=q//2; r=(m-1)//2; h=q//d
    generator=primitive_root(p)
    logs=[0]*p; cosets=[[] for _ in range(d)]
    val=1
    for j in range(q):
        c=j%d; logs[val]=c; cosets[c].append(val)
        val=val*generator%p
    assert val==1 and all(len(c)==h for c in cosets)
    f=[1]*p
    for n in range(1,p): f[n]=f[n-1]*n%p
    assert f[q]==q and f[m] in (1,q)
    inv=[0]*p; inv[1]=1
    for v in range(2,p): inv[v]=p-(p//v)*inv[p%v]%p
    y=[0]*(r+1); y[1]=f[2]; y[r]=f[m-1]
    fixed={y[1],y[r]}
    slots=[[] for _ in range(d)]
    for i in range(2,r): slots[logs[f[2*i]]].append(i)
    rng=random.Random(seed)
    for c in range(d):
        pool=[v for v in cosets[c] if v not in fixed]
        if len(slots[c])>len(pool):
            raise ValueError('too many anchors in a coset for this finite prime')
        for i, v in zip(slots[c], rng.sample(pool,len(slots[c]))): y[i]=v
    x=[0]*p; x[0]=x[1]=1; x[m]=f[m]; x[q]=q
    for i in range(1,r+1): x[2*i]=y[i]
    pow4=1; inv4=pow(4,-1,p); pow4inv=1
    for n in range(1,r+1):
        pow4=pow4*4%p; pow4inv=pow4inv*inv4%p
        if n%2:
            x[n]=(-f[m]*pow4inv*y[n]*y[(m-n)//2])%p
        else:
            x[m-n]=pow4*inv[f[m]]*y[n//2]*inv[y[n]]%p
    assert x[1]==1
    for n in range(1,m): x[q-n]=(1 if n%2 else q)*inv[x[n]]%p
    assert all(x) and all(logs[x[n]]==logs[f[n]] for n in range(p))
    assert all(x[n]*x[q-n]%p==(1 if n%2 else q) for n in range(p))
    pow4inv=1
    for n in range(m+1):
        assert x[n]*x[m+n]%p==f[m]*pow4inv*x[2*n]%p
        pow4inv=pow4inv*inv4%p
    actual=len(set(f[1:])); synthetic=len(set(x[1:]));
    mult=[x[n]*inv[x[n-1]]%p for n in range(1,p)]
    adjacent=sum(x[n]==x[n-1] for n in range(2,p))
    print(f'p={p} d={d} h={h} seed={seed} '
          f'ord-bound holds={pow(2,h,p)==1} '
          f'actual={actual/p:.9f} synthetic={synthetic/p:.9f} '
          f'multipliers={len(set(mult))}/{q} adjacent={adjacent}')
    return synthetic


if __name__ == '__main__':
    if argv[1:]:
        p=int(argv[1]); d=int(argv[2]); count=int(argv[3]) if len(argv)>3 else 1
        for s in range(count): experiment(p,d,s)
    else:
        print('Predicted synthetic limit:', 1-(9/16)*exp(-0.5))
        for p,d in [(8191,2),(8191,6),(131071,2),(131071,6)]:
            for seed in range(3): experiment(p,d,seed)
