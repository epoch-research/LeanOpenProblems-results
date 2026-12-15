#!/usr/bin/env python3
"""Exact checks for Erdos672OddRoot.md (not a proof of the full conjecture).

The default checks the higher-order formal expansion, arithmetic inequalities,
finite primorial cases, and the independent k=3*ell smooth-number certificate.
Add --four-independent for a slower, independent Python check of the seven
k=4*ell smooth cases.  That option uses multiprocessing with fork; it can use
several hundred MB and substantial CPU.  The separate C++ checker is faster.
"""
from bisect import bisect_left, bisect_right
from fractions import Fraction
from math import gcd, isqrt, prod
import argparse
import multiprocessing as mp


def primes_up_to(n):
    sieve = bytearray(b'\1') * (n+1)
    if n >= 0: sieve[0] = 0
    if n >= 1: sieve[1] = 0
    for p in range(2, isqrt(n)+1):
        if sieve[p]:
            sieve[p*p:n+1:p] = b'\0' * ((n-p*p)//p+1)
    return [p for p in range(2,n+1) if sieve[p]]


def primorial(n):
    return prod(primes_up_to(n))


def root_coefficients(m, ell, limit):
    # Logarithmic derivative of prod(1+i*t)^(1/ell).
    k = m*ell
    c = [Fraction(1)]
    for j in range(1,limit+1):
        c.append(sum(Fraction((-1)**(r-1)*sum(i**r for i in range(k)), ell)
                     *c[j-r] for r in range(1,j+1)) / j)
    return c


def truncated_product(factors, limit):
    v=[1]+[0]*limit
    for b in factors:
        for j in range(limit,0,-1):
            v[j]+=b*v[j-1]
    return v


def truncated_power(v, exponent, limit):
    out=[1]+[0]*limit
    for _ in range(exponent):
        nxt=[0]*(limit+1)
        for i,a in enumerate(out):
            for j,b in enumerate(v[:limit+1-i]):
                nxt[i+j]+=a*b
        out=nxt
    return out


def check_general():
    for m,ell in [(1,5),(1,7),(2,7),(2,11),(3,11),(4,11),(5,13),(6,17)]:
        k=m*ell
        c=root_coefficients(m,ell,2*m)
        assert all(x.denominator==1 for x in c)
        r=next(j for j in range(m+1,2*m+1) if c[j])
        P=truncated_product(range(k),2*m)
        Q=truncated_power([int(x) for x in c[:m+1]],ell,2*m)
        assert all(P[j]==Q[j] for j in range(r))
        assert P[r]-Q[r]==ell*c[r]
        for n,d in [(1,1),(2,3),(1,ell),(ell-1,ell),(ell+2,2*ell)]:
            assert gcd(n,d)==1
            F=prod(n+i*d for i in range(k))
            A=sum(int(c[j])*n**(m-j)*d**j for j in range(m+1))
            assert (F-A**ell) % d**(m+1)==0
            if d%ell==0:
                assert (F-A**ell) % (ell*d**(m+1))==0
        print(f'general m={m}, ell={ell}: integral coefficients, first residual r={r}, congruences OK')

    m,ell=4,191
    k=m*ell; K=k-1
    N=2**(6*m+3)*ell*K**(4*m+1)
    ratio=primorial(k)//(k**m*N**(m+1))
    assert ratio==3220387263
    print(f'general example m={m}, ell={ell}, k={k}: primorial/bound >= {ratio}')


def four_coefficients(ell):
    k=4*ell; M=2*ell
    b=[i*(k-1-i) for i in range(M)]
    e=truncated_product(b,3)
    assert e[1]%ell==e[2]%ell==e[3]%ell==0
    c1=e[1]//ell
    numerator=e[2]-ell*(ell-1)//2*c1*c1
    assert numerator%ell==0
    return b,c1,numerator//ell


def check_sharp_algebra():
    for ell in [7,11,13,17,19,23,29,31,37,53]:
        J=(ell-1)*(2*ell-1)//3
        assert 3*J==(ell-1)*(2*ell-1)
        var=Fraction((ell*ell-1)*(4*ell*ell-1),45)
        b=[i*(2*ell-1-i) for i in range(ell)]
        assert sum(b)==ell*J
        assert sum((x-J)**2 for x in b)==ell*var
        assert sum((x-J)**2 for x in b)%ell==0
        for n,d in [(1,1),(2,3),(1,ell),(ell-1,ell)]:
            A=n*(n+(2*ell-1)*d); B=A+J*d*d
            F=prod(n+i*d for i in range(2*ell))
            assert (F-B**ell) % d**4==0
            if d%ell==0: assert (F-B**ell) % (ell*d**4)==0

    for ell in [7,11,13,17,19,23,29]:
        h=(3*ell-1)//2; C=h*(h+1)//2
        assert 8*C==9*ell*ell-1
        assert sum(j*j for j in range(1,h+1))==ell*C
        assert sum(j**4 for j in range(1,h+1))%ell==0
        for t in [Fraction(0),Fraction(1,3*h*h),Fraction(2,3*h*h)]:
            a=[Fraction(j*j,1-j*j*t) for j in range(1,h+1)]
            S1=sum(a); S2=sum(x*x for x in a); S3=sum(x**3 for x in a)
            assert S1*S1<ell*S2 and S2*S2<=S1*S3
        for n,d in [(1,1),(2,3),(1,ell),(ell-1,ell)]:
            X=n+h*d; H=X**3-C*X*d*d
            F=prod(n+i*d for i in range(3*ell))
            assert H>0 and F<H**ell
            assert (F-H**ell)%d**4==0
            if d%ell==0: assert (F-H**ell)%(ell*d**4)==0
            lower=H*X-4*h**4*d**4
            if lower>0: assert lower**ell<F*X**ell

    for ell in [11,13,17,19,23,29,31]:
        b,c1,c2=four_coefficients(ell)
        bmax=b[-1]
        assert bmax==2*ell*(2*ell-1)
        for t in [Fraction(0),Fraction(1,11),Fraction(1)]:
            values=[Fraction(x,1+x*t) for x in b]
            mean=sum(values)/len(values)
            assert sum((x-mean)**3 for x in values)<0
        for n,d in [(1,1),(2,3),(1,ell),(ell-1,ell)]:
            A=n*(n+(4*ell-1)*d); D=d*d
            H=A*A+c1*A*D+c2*D*D
            F=prod(n+i*d for i in range(4*ell))
            assert H>0 and F<H**ell
            assert (F-H**ell)%d**6==0
            if d%ell==0: assert (F-H**ell)%(ell*d**6)==0
            lower=3*A*H-2*bmax**3*d**6
            if lower>0: assert lower**ell<F*(3*A)**ell
    print('sharp k=2ell,3ell,4ell identities, concavity examples, and gap bounds OK')


def minimum_split_for_strict(a,b,e):
    # Least positive integer V for which a < b*V^e.
    lo,hi=0,1
    while b*hi**e<=a: hi*=2
    while lo+1<hi:
        mid=(lo+hi)//2
        if b*mid**e<=a: lo=mid
        else: hi=mid
    return hi


def check_primorial():
    assert primorial(13)==30030 and primorial(13)>7**5
    assert primorial(19)==9699690 and primorial(19)>11**5
    assert primorial(23)==223092870 and primorial(23)>13**5
    assert primorial(31)==200560490130 and primorial(31)>175**5
    assert primorial(87)>256*64**15
    assert primorial(141)>256*124**15
    checks=0
    for ell in primes_up_to(223):
        if ell<37: continue
        k=4*ell; b=2*ell*(2*ell-1)
        C=(2*b**3+2)//3
        D=(C+k-2)//(k-1)
        assert primorial(k)>D*(C+b*D**2)**2
        checks+=1
    assert checks==37
    ell=37
    v1=minimum_split_for_strict(12*primorial(ell),(ell-1)**2*(2*ell-1),4)
    assert v1==176 and 149**1<v1<=149**2
    ell=53; J=(ell-1)*(2*ell-1)//3
    var=(ell**2-1)*(4*ell**2-1)//45; H=J*J+var
    v2=minimum_split_for_strict(primorial(2*ell)**2,J*H**2,12)
    assert v2==227893 and 107**2<v2<=107**3
    print(f'finite primorial checks OK; k=37 gives V>={v1}; k=106 gives V>={v2}')


def smooth_numbers(bound,k):
    values=[1]
    for p in primes_up_to(k):
        old=values.copy()
        for a in old:
            value=a*p
            while value<=bound:
                values.append(value)
                value*=p
    return sorted(values)


def check_three_smooth():
    expected={
      7:(727,6499,631,130,50),
      11:(2348,33789,2654,479,176),
      13:(3483,58168,4178,694,238),
      17:(7393,164949,11092,1654,554),
      19:(9749,241565,15166,2177,712),
      23:(16972,519773,32422,4300,1352)}
    for ell,exp in expected.items():
        k=3*ell; h=(k-1)//2; D=4*h**3
        universe=smooth_numbers(k+(k-1)*D,k)
        members=set(universe)
        first=universe[:bisect_left(universe,D+k)]
        stages=[0]*k; tested=0; hits=[]
        for n in range(1,k+1):
            lo=bisect_left(first,n+2); hi=bisect_left(first,n+D)
            for x in first[lo:hi]:
                d=x-n
                if gcd(n,d)!=1: continue
                tested+=1
                for i in range(2,k):
                    if n+i*d not in members: break
                    stages[i]+=1
                else: hits.append((n,d))
        observed=(len(first),tested,stages[2],stages[3],stages[4])
        assert observed==exp and not hits
        print(f'k=3ell, ell={ell}: first={len(first)}, tested={tested}, '
              f'stage2={stages[2]}, stage3={stages[3]}, stage4={stages[4]}, hits=0')


# The optional independent k=4ell check intentionally does not reuse the
# C++ program's data or results.  The shared read-only universe is inherited
# by forked workers.
_four_first=_four_members=_four_primes=None
_four_k=_four_D=0

def is_smooth(x,primes):
    for p in primes:
        if x==1: return True
        if p*p>x: return x<=primes[-1]
        while x%p==0: x//=p
    return x==1

def four_worker(n):
    first=_four_first; members=_four_members; k=_four_k; D=_four_D
    lo=bisect_left(first,n+2); hi=bisect_right(first,n+D)
    tested=s2=s3=s4=0; hits=[]
    for pos in range(lo,hi):
        d=first[pos]-n
        if gcd(n,d)!=1: continue
        tested+=1
        if n+2*d not in members: continue
        s2+=1
        if n+3*d not in members: continue
        s3+=1
        for i in range(4,k):
            if not is_smooth(n+i*d,_four_primes): break
            if i==4: s4+=1
        else: hits.append((n,d))
    return tested,s2,s3,s4,hits


def check_four_smooth(workers):
    global _four_first,_four_members,_four_primes,_four_k,_four_D
    expected={
      11:(35656,60165,620698,9901,1216,411),
      13:(61929,104223,1240262,15113,1673,565),
      17:(194408,334274,5239729,48858,4285,1342),
      19:(316506,549327,9606648,81412,6432,1935),
      23:(681667,1193897,25189180,171934,11352,3188),
      29:(1979419,3541895,94777413,560300,28194,7063),
      31:(2369044,4219999,119531090,613892,29850,7415)}
    for ell,exp in expected.items():
        k=4*ell; b=2*ell*(2*ell-1); C=(2*b**3+2)//3; D=(C-1)//(k-1)
        values=smooth_numbers(k+3*D,k)
        _four_first=values[:bisect_right(values,k+D)]
        _four_members=set(values); _four_primes=primes_up_to(k); _four_k=k; _four_D=D
        if workers==1:
            rows=list(map(four_worker,range(1,k+1)))
        else:
            with mp.get_context('fork').Pool(workers) as pool:
                rows=pool.map(four_worker,range(1,k+1))
        totals=tuple(sum(row[i] for row in rows) for i in range(4))
        hits=[pair for row in rows for pair in row[4]]
        observed=(len(_four_first),len(_four_members),*totals)
        assert observed==exp and not hits
        print(f'independent k=4ell, ell={ell}: first={observed[0]}, '
              f'universe={observed[1]}, tested={totals[0]}, '
              f'stages={totals[1:]}, hits=0',flush=True)
        _four_first=_four_members=_four_primes=None


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--four-independent',action='store_true')
    parser.add_argument('--workers',type=int,default=1)
    args=parser.parse_args()
    assert args.workers>=1
    check_general()
    check_sharp_algebra()
    check_primorial()
    check_three_smooth()
    if args.four_independent: check_four_smooth(args.workers)
    print('all requested exact checks passed')

if __name__=='__main__': main()
