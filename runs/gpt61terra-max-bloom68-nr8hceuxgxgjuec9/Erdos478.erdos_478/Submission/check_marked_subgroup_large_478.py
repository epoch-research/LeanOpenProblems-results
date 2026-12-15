#!/usr/bin/env python3
"""One exact large-auxiliary-regime check for MarkedRootIncidence478.md.

This finite example is only a consistency check, not an asymptotic proof.
It builds a subgroup of 1,048,576 elements, so it uses more memory than the
small-case Sage checker. All theorem-parameter comparisons use integers.
"""

from sympy import integer_nthroot, isprime, primitive_root

p = 270_532_609
K = 2**20
h = r = 1
a = h*r
assert isprime(p)
assert (p-1) % K == 0
assert K >= 10**6*a**6
assert (2*K)**4 <= p**3  # K <= p^(3/4)/2

cofactor = (p-1)//K
generator = pow(int(primitive_root(p)), cofactor, p)
group = set()
x = 1
for _ in range(K):
    group.add(x)
    x = x*generator % p
assert len(group) == K and x == 1

# For h=r=1, F(t)=t+1 and G(t)=t+2, so the count is |G ∩ (G-1)|.
count = sum((x+1) % p in group for x in group)
assert count == 3894
assert count**3 <= 100**3*a**15*K**2  # (4), with no floating point

B = int(integer_nthroot(K, 3)[0])
T2_floor = int(integer_nthroot(K*K, 3)[0])
g = 1  # P(X,Y)=XY+Y-X for h=r=1, up to scalar
A, C, D = T2_floor-1, B, T2_floor//4
assert (A, B, C, D) == (10320, 101, 101, 2580)
assert g*A*B < K and (B+C-1)*K < p
assert 2*a*a*(A*D+2*a*D*D) < A*B*C
assert count*D <= 4*a*a*D+(2*a)*(B+C-1)*K  # (21)
print(f'large-regime subgroup example: p={p}, K={K}, count={count}')
print(f'auxiliary A,B,C,D={A},{B},{C},{D}; all exact checks passed')
