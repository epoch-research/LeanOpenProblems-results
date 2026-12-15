#!/usr/bin/env python3
"""Verify finite instances of the auxiliary-prime cyclic terrace model.

These synthetic words are not factorials.  Their arbitrary deterministic
signs need not be the balanced-signs assignment from the existence proof.
For prime P=2s-1 they can be embedded in F_P^*; infinitude of such pairs
is not assumed or asserted.
"""
import hashlib
import math
import numpy as np


def prime(n):
    return n >= 2 and all(n%d for d in range(2,math.isqrt(n)+1))


def primitive_root(p):
    q=p-1
    fac=[d for d in range(2,q+1) if q%d==0 and prime(d)]
    return next(g for g in range(2,p)
                if all(pow(g,q//d,p)!=1 for d in fac))


def make_model(s):
    assert prime(s) and s > 3
    t=s-1
    q=2*t
    P=q+1
    h=primitive_root(s)
    alog=np.empty(t,dtype=np.int64)
    log=np.empty(s,dtype=np.int64)
    v=1
    for z in range(t):
        alog[z]=v
        log[v]=z
        v=v*h%s
    assert v==1
    assert log[1]==0 and log[t]==t//2

    generic=[z for z in range(1,t//2)]
    same=[z for z in generic if int(alog[z])%2 == int(alog[t-z])%2]
    m=len(same)
    first_half=set(same[:m//2])
    lift=np.zeros(t,dtype=np.int64)
    for z in generic:
        nz,nneg=int(alog[z]),int(alog[t-z])
        if nz%2 == nneg%2:
            even=int(nz%2==0)
            both_new=(z in first_half)
            required_xor=even if both_new else 1-even
        else:
            required_xor=0
        sign=hashlib.sha256(f"terrace-sign:{s}:{z}".encode()).digest()[0]&1
        lift[z]=sign
        lift[t-z]=sign ^ required_xor

    x=np.zeros(q+1,dtype=np.int64)
    for n in range(1,t+1):
        z=int(log[n])
        x[n]=(z+t*int(lift[z]))%q
    for n in range(1,t):
        x[q-n]=((n+1)*t-x[n])%q
    x[q]=t
    assert x[0]==x[1]==0 and x[q]==t
    assert all((x[n]+x[q-n]-(n+1)*t)%q==0 for n in range(q+1))
    mult=(x[1:]-x[:-1])%q
    assert len(set(mult.tolist())) == q
    assert all((mult[q-n]-mult[n-1]-t)%q==0 for n in range(1,q+1))

    S=len(set(x[1:].tolist()))
    assert abs(S-3*t/2) <= 1
    for d in range(1,q):
        c=int(np.count_nonzero(x[1:q-d+1]==x[1+d:q+1]))
        assert c<=min(d,2)
        if d==1: assert c==0

    d1=(mult[1:]-mult[:-1])%q
    d1_distinct=len(set(d1.tolist()))
    chi_minus=1 if s%4==1 else -1
    N=s-chi_minus-4
    assert N>=0 and N%4==0
    assert d1_distinct <= q-1-N//2

    u=1-1/P
    w=np.zeros(q+1)
    w[1:]=np.power(u,q-np.arange(1,q+1))
    eps=np.zeros(q+1)
    seen=set()
    for n in range(1,q+1):
        if int(x[n]) not in seen:
            eps[n]=1
            seen.add(int(x[n]))
    pref=np.cumsum(eps)
    discrepancy=np.dot(w[1:],1-eps[1:]-pref[:-1]/P)
    assert abs(discrepancy-(w.sum()-S)) < 1e-10*P
    max_ft=0.0
    M=2*q
    for a in range(1,q):
        signal=np.zeros(M,dtype=complex)
        signal[1:q+1]=np.exp(2j*np.pi*a*x[1:]/q)
        max_ft=max(max_ft,float(np.max(np.abs(np.fft.fft(signal)))))
    scale=math.sqrt(P)*math.log(P)
    print(f"s={s:5d} P={P:6d} P_prime={str(prime(P)):5s} "
          f"S/P={S/P:.6f} D/P={discrepancy/P:+.6f} "
          f"mult={len(set(mult.tolist()))}/{q} "
          f"lag1distinct={d1_distinct}/{q-1} "
          f"max_mixed_full_sum/(sqrt(P)log(P))={max_ft/scale:.3f}")


def main():
    for s in [7,19,31,37,79,127,211,271,499]:
        make_model(s)
    print('All finite terrace-model checks passed.')


if __name__=='__main__':
    main()
