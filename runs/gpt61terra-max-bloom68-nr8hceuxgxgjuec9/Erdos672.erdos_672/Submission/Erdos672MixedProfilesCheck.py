#!/usr/bin/env python3
"""Exact arithmetic checks for the mixed, finite-cutoff profiles in the note.

Passing the checks does NOT claim an everywhere-local profile: each is
explicitly obstructed at the displayed first split prime.
"""
from itertools import combinations
from math import gcd,isqrt,prod


def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def vp(n,p):
    n=abs(n);assert n;e=0
    while n%p==0:n//=p;e+=1
    return e

def row(k,ell,p,j):
    r=[vp(i-j,p)%ell if i!=j else 0 for i in range(k)]
    r[j]=-sum(r)%ell
    assert sum(r)%ell==0
    return tuple(r)

def profile(k,ell,defect):
    ps=[p for p in range(2,k) if prime(p)]
    rs={p:row(k,ell,p,1 if p==defect else 0) for p in ps}
    return ps,rs

def coefficients(k,ell,ps,rs):
    return [prod(p**rs[p][i] for p in ps) for i in range(k)]

def field_witnesses(ell,q,a,indices):
    def chi(n):return pow(n%q,(q-1)//ell,q)
    assert all(a[i]%q for i in indices)
    x={i:chi(a[i]) for i in indices};out=[]
    if len(set(x.values()))==1:out.append('infinity')
    for z in range(q):
        values=[x[i]*pow(chi(i-z),-1,q)%q for i in indices if (i-z)%q]
        if len(set(values))<=1:out.append(z)
    return out

cases=[
    # ell, defect prime, first split prime, unmodified index set
    (43,19,173,tuple(range(2,8))),
    (71,11,569,tuple(range(2,11))+(13,)),
    (137,19,823,tuple(range(2,10))),
]
for ell,p,q,regular in cases:
    assert prime(ell) and prime(p) and prime(q)
    assert q>ell and (q-1)%ell==0
    assert pow(p,ell-1,ell*ell)==1
    assert pow(p,(q-1)//ell,q)!=1
    # Enumerate all smaller primes to check q really is the first split one.
    assert all((r-1)%ell for r in range(2,q) if prime(r))
    assert len(regular)-1>(q-1)//ell
    k=35;ps,rs=profile(k,ell,p);a=coefficients(k,ell,ps,rs)
    assert all(a[i]==i for i in regular) and a[p]==1
    assert prod(a)==prod(ps)**ell
    assert all((j-i)%gcd(a[i],a[j])==0 for i,j in combinations(range(k),2))
    assert not field_witnesses(ell,q,a,regular+(p,))
    # Explicit local solubility at the ramified exponent: n=A_0*ell^ell,
    # d=1, with A the complete endpoint profile.  Check all unit residues
    # modulo ell^2, including the center after stripping ell^ell.
    baseline={r:row(k,ell,r,0) for r in ps}
    A=coefficients(k,ell,ps,baseline)
    modulus=ell*ell;n=A[0]*ell**ell
    for i in range(k):
        term=n+i; e=0
        while term%ell==0:term//=ell;e+=1
        assert e%ell==0 and a[i]%ell
        u=term*pow(a[i],-1,modulus)%modulus
        assert pow(u,ell-1,modulus)==1
    # The same row definition remains mixed at larger lengths, with a
    # two-point r-row having unique anchor 0 and the defect row not at 0.
    for k in (35,36,37,51,110,200):
        ps,rs=profile(k,ell,p)
        r=next(t for t in ps if 2*t>=k and t!=p)
        assert [j for j in range(k) if row(k,ell,r,j)==rs[r]]==[0]
        assert rs[p]!=row(k,ell,p,0)
    print(f'ell={ell}, defect={p}: primitive all places q<{q}, positive real; '
          f'first obstruction q={q}, coefficient product at k=35 = 200560490130^{ell}')
print('PASS: exact row, product, gcd, ramified-unit and first-bad-field checks')
