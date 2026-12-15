#!/usr/bin/env python3
"""Exact finite verification of the Selmer-cubic norm/ideal parametrization.

The list equality is only a finite sanity check, not an asymptotic theorem.
All arithmetic, including the real unit-normalization test, is exact.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd

B = 500
lo, hi = F(1324717, 10**6), F(1324718, 10**6)
vmin = F(562, 1000)
assert lo**3-lo-1 < 0 < hi**3-hi-1
assert 1/hi-hi**2/4 > vmin**2
D = 2*lo**2 + 1/hi
# In the normalized region, q^(1/3) < 8, |beta_real|<8*hi,
# |beta_complex|<8.  The proof's embedding equations imply these bounds.
assert (8*hi+8+F(3,2)*hi*8/vmin)/D < 11
assert 8/vmin + 10*hi < 28
assert 8*hi + 27*hi + 10*hi**2 < 64


def norm(a, b, c):
    return a**3+2*a*a*c-a*b*b-3*a*b*c+a*c*c+b**3-b*c*c+c**3


def mul(x, y):
    a,b,c=x; u,v,w=y
    return (a*u+c*v+b*w, b*u+(a+c)*v+(b+c)*w, c*u+b*v+(a+c)*w)


def sign_at_alpha(coeff):
    """Sign of A+B*alpha+C*alpha^2 using rational isolating intervals."""
    A,B,C=coeff
    if not any(coeff):
        return 0
    left,right=lo,hi
    for _ in range(300):
        lower=A+min(B*left,B*right)+min(C*left**2,C*right**2)
        upper=A+max(B*left,B*right)+max(C*left**2,C*right**2)
        if lower > 0:
            return 1
        if upper < 0:
            return -1
        mid=(left+right)/2
        if mid**3-mid-1 < 0:
            left=mid
        else:
            right=mid
    raise AssertionError(('failed exact isolation', coeff))


def egcd(a,b):
    if b == 0:
        return abs(a), (1 if a >= 0 else -1), 0
    g,x,y=egcd(b,a%b)
    return g,y,x-(a//b)*y


found=set()
for a,b,c in product(range(-63,64),range(-27,28),range(-10,11)):
    q=norm(a,b,c)
    if not 1 < q <= B:
        continue
    K=((a+c)**2-b*(b+c), c*c-a*b, b*b-c*(a+c))
    if gcd(gcd(*K[:2]),K[2]) != 1:
        continue
    # q^(1/3)<=beta_real<alpha*q^(1/3) iff
    # beta_real^3-q >=0 and (alpha+1)*q-beta_real^3 >0.
    A,J,C=mul(mul((a,b,c),(a,b,c)),(a,b,c))
    if sign_at_alpha((A-q,J,C)) < 0:
        continue
    if sign_at_alpha((q-A,q-J,-C)) <= 0:
        continue
    L=(K[2],a*a+a*c-b*c,K[1])
    g12,s,t=egcd(K[0],K[1]); g,s2,t2=egcd(g12,K[2])
    assert g==1
    z=(s*s2,t*s2,t2)
    r=sum(x*y for x,y in zip(z,L)) % q
    assert (r**3-r-1)%q==0
    pair=(q,r)
    assert pair not in found, ('duplicate generator',pair)
    found.add(pair)

expected={(q,r) for q in range(2,B+1) for r in range(q)
          if (r**3-r-1)%q==0}
assert found == expected, ('missing',expected-found,'extra',found-expected)
print(f'Exactly {len(found)} roots modulo 2..{B} match normalized cubic generators.')
