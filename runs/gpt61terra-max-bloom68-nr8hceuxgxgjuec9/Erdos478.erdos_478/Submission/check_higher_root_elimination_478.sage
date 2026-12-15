# Experimental characteristic-zero guide for HigherRootEnergy478.md.
# Sage/Singular exact ideal saturation; these finite checks are NOT a proof
# for arbitrary gaps or a bound in characteristics dividing resultants.
# Usage: sage Submission/check_higher_root_elimination_478.sage [span] [quint_bound]

from collections import Counter
from time import time
import sys

WMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 35
QMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 100
R = PolynomialRing(QQ, names=('u', 'z'), order='degrevlex')
u, z = R.gens()
cache = {}


def diff(n, b):
    """D_{n,b}(u,z); recurrence in even/odd powers of T."""
    key = (n, b)
    if key not in cache:
        e, o = R(1), R(0)
        for j in range(1, n+1):
            c = u+2*(b+j)
            e, o = c*e+z*o, e+c*o
        cache[key] = o
    return cache[key]


def H(n, b):
    """H_{n,b}(z) as an element of QQ[z]."""
    return diff(n, 0).subs({u: -(2*b+2*n+1)})


start = time()
counts = Counter()
examples = []
for W in range(6, WMAX+1):
    for h in range(2, W-3):
        for r in range(2, W-h-1):
            s = W-h-r
            if s < 2:
                continue
            ideal = R.ideal(diff(h, 0), diff(r, h), diff(s, h+r))
            if ideal.is_one():
                counts['empty'] += 1
                continue
            # Remove the diagonal.  For reflection-stable gap profiles remove
            # the stable line as well, to test for NON-stable residual points.
            ideal = ideal.saturation(R.ideal(z))[0]
            if ideal.is_one():
                counts['diagonal_only'] += 1
            elif h == s and r % 2 == 0:
                residual = ideal.saturation(R.ideal(u+W+1))[0]
                if residual.is_one():
                    counts['stable_only'] += 1
                else:
                    counts['stable_plus_other'] += 1
                    examples.append((h, r, s))
            else:
                counts['nonstable'] += 1
                examples.append((h, r, s))

print('span<=', WMAX, 'exact rational-ideal counts:', dict(counts))
print('nonstable residual profiles:', examples[:10])
if WMAX == 35:
    assert counts == Counter({'empty': 4855, 'stable_only': 105})

# Specialization to QQ[z] makes the stable-quintuple resultant test cheap.
A = PolynomialRing(QQ, 'v')
v = A.gen()
def quint_H(n, offset):
    e, o = A(1), A(0)
    for j in range(1, n+1):
        c = -(2*offset+2*j-1)
        e, o = c*e+v*o, e+c*o
    return o

shared = []
inner = {r: quint_H(r, 0) for r in range(1, QMAX+1)}
for r in range(1, QMAX+1):
    for h in range(1, QMAX+1):
        g = quint_H(h, r).gcd(inner[r])
        if g.degree() > 0:
            shared.append((h, r, g))
print('stable-quintuple gcds, 1<=h,r<=', QMAX, ':', len(shared))
if shared:
    print('first:', shared[0])
if QMAX == 100:
    assert not shared
print('elapsed %.2f seconds; finite characteristic-zero evidence only' % (time()-start))
