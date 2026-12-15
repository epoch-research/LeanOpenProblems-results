"""Exact unit-normalization certificate for X^3-X-1, standard Python only."""
from fractions import Fraction as Q
from itertools import product
from math import gcd

lo, hi = Q(1324717, 10**6), Q(1324718, 10**6)
f = lambda z: z**3-z-1
assert f(lo) < 0 < f(hi)
# If alpha'=-alpha/2+iv is a nonreal root, v^2=1/alpha-alpha^2/4.
vmin = Q(562, 1000)
assert 1/hi - hi**2/4 > vmin**2
# A unit with real embedding t in [1,alpha] has conjugate |z|<=1.
# Solving the three embedding equations gives the indicated bounds.
denomin = 2*lo**2 + 1/hi
c_bound = (hi+1+Q(3,2)*hi/vmin)/denomin
assert c_bound < 2
b_bound = 1/vmin + hi
assert b_bound < 4
a_bound = hi + 3*hi + hi**2
assert a_bound < 9

def norm(a,b,c):
    return a**3+2*a*a*c-a*b*b-3*a*b*c+a*c*c+b**3-b*c*c+c**3

def real_interval(a,b,c):
    left = a + min(b*lo,b*hi) + min(c*lo**2,c*hi**2)
    right = a + max(b*lo,b*hi) + max(c*lo**2,c*hi**2)
    return left, right

possible = []
for a,b,c in product(range(-8,9),range(-3,4),range(-1,2)):
    if abs(norm(a,b,c)) != 1:
        continue
    left, right = real_interval(a,b,c)
    if right >= 1 and left <= hi:
        possible.append((a,b,c))
assert possible == [(0,1,0),(1,0,0)], possible
print('Certified exactly: the only units with real embedding in [1,alpha] are 1 and alpha.')

# Verify the Bézout-root formula on a large finite box as an additional sanity check.
def egcd(a,b):
    if b == 0:
        return abs(a), 1 if a >= 0 else -1, 0
    g,x,y = egcd(b,a%b)
    return g,y,x-(a//b)*y
count=0
for a,b,c in product(range(-7,8), repeat=3):
    n=norm(a,b,c)
    if n <= 1 or n > 500:
        continue
    k=[(a+c)**2-b*(b+c), c*c-a*b, b*b-c*(a+c)]
    l=[k[2],a*a+a*c-b*c,k[1]]
    g12,s,t=egcd(k[0],k[1]); g,s2,t2=egcd(g12,k[2])
    if g != 1:
        continue
    bez=[s*s2,t*s2,t2]
    assert sum(z*ki for z,ki in zip(bez,k)) == 1
    root=sum(z*li for z,li in zip(bez,l)) % n
    assert (root**3-root-1) % n == 0
    assert all((li-root*ki) % n == 0 for ki,li in zip(k,l))
    count += 1
print(f'Bézout root and adjugate congruences verified for {count} generators.')
