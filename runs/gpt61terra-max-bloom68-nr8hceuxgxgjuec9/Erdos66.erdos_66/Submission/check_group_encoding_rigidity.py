#!/usr/bin/env python3
"""Finite sanity checks for GroupEncodingRigidity.md; not an asymptotic proof."""

from collections import defaultdict
from math import atan, ceil, floor, isqrt, log, pi, sqrt

import numpy as np

P = 7
Q = P**2
# F_49 = F_7[z]/(z^2-3); 3 is a nonsquare in F_7.
def add(x, y):
    return (x % 7 + y % 7) % 7 + 7 * ((x // 7 + y // 7) % 7)


def neg(x):
    return (-x % 7) + 7 * (-(x // 7) % 7)


def sub(x, y):
    return add(x, neg(y))


def mul(x, y):
    a, b, c, d = x % 7, x // 7, y % 7, y // 7
    return (a*c + 3*b*d) % 7 + 7 * ((a*d + b*c) % 7)


def power(x, n):
    z = 1
    while n:
        if n & 1:
            z = mul(z, x)
        x = mul(x, x)
        n //= 2
    return z


def inv(x):
    assert x
    return power(x, Q-2)


def gadd(v, w):
    return (add(v[0], w[0]), add(v[1], w[1]), (v[2]+w[2]) % 7)


def point(t, x):
    # t labels t*z in E, and its color is t itself. This is a small
    # structurally analogous code; it is NOT the asymptotic sign code.
    z = 7*t
    return (x, add(neg(z), mul(mul(x, x), inv(add(1, z)))), t)


def digit_id(v):
    return v[0] + Q*v[1] + Q*Q*v[2]


def digits(n, length=5):
    out = []
    for _ in range(length):
        out.append(n % 7)
        n //= 7
    assert n == 0
    return out


def direct_count(A, n):
    return sum(n-a in A for a in A)


# Check the quadratic reflection and the separate affine ruling.
reflection_checks = 0
for t in range(7):
    z = 7*t
    for t2 in range(7):
        if t == t2:
            continue
        z2 = 7*t2
        aa = mul(sub(z, z2), inv(add(2, add(z, z2))))
        bb, cc = add(1, aa), sub(1, aa)
        assert aa and bb and cc
        for x in range(Q):
            for y in range(Q):
                xp = add(mul(aa, x), mul(bb, y))
                yp = sub(mul(cc, x), mul(aa, y))
                assert gadd(point(t, x), point(t2, y)) == gadd(point(t, xp), point(t2, yp))
                reflection_checks += 1

ruling_checks = 0
for u in range(Q):
    c = [point(t, mul(add(1, 7*t), u)) for t in range(7)]
    for t in range(7):
        for t2 in range(7):
            assert gadd(c[t], c[t2]) == gadd(c[(t+t2) % 7], c[0])
            ruling_checks += 1
print('reflection/ruling identities:', reflection_checks, ruling_checks)

B = [point(t, x) for t in range(7) for x in range(Q)]
D = sorted(digit_id(b) for b in B)
S = len(D)
N = 7**5
assert len(set(D)) == S == 7*Q and S*S == 7*N
DG = [digits(x) for x in D]
powers = [7**i for i in range(5)]
group = [0]*N
ordinary = [0]*(2*N)
paths = defaultdict(int)
# For each group sum, store the circular sums of the nonlinear rank warp.
warp = [j + ((N-S)*j*j)//(S*S) for j in range(S)]
assert len(set(warp)) == S and 0 <= min(warp) < max(warp) < N
by_group = defaultdict(list)
# An exact cyclic Freiman map lands in the 7-torsion subgroup of Z/49.
phi = [7*((v[0] + 3*v[2] + 2*v[4]) % 7) for v in DG]
exact_phi = {}
reference_pairs = {}
basis2 = {}
for i, di in enumerate(DG):
    for j, dj in enumerate(DG):
        z = sum(((di[k]+dj[k]) % 7)*powers[k] for k in range(5))
        group[z] += 1
        if z not in reference_pairs:
            reference_pairs[z] = (i, j)
        else:
            a0, b0 = reference_pairs[z]
            row = (1 << i) ^ (1 << j) ^ (1 << a0) ^ (1 << b0)
            while row:
                pivot = row.bit_length()-1
                if pivot in basis2:
                    row ^= basis2[pivot]
                else:
                    basis2[pivot] = row
                    break
        n = D[i]+D[j]
        ordinary[n] += 1
        carry, mask, out = 0, 0, 0
        for k in range(5):
            digit_sum = di[k]+dj[k]+carry
            out += (digit_sum % 7)*powers[k]
            carry = digit_sum // 7
            if k < 4:
                mask |= carry << k
        assert n == out+carry*N
        paths[(n, mask)] += 1
        by_group[z].append((warp[i]+warp[j]) % N)
        phisum = (phi[i]+phi[j]) % 49
        if z in exact_phi:
            assert exact_phi[z] == phisum
        else:
            exact_phi[z] = phisum
assert max(phi)-min(phi) <= 42 and len(set(phi)) == 7
assert len(basis2) == S-1
print('exact GF(2) Freiman relation rank:', len(basis2), 'of', S, 'variables')
# Check that the five ambient coordinate maps and the constant map are
# independent. They always solve the relation system, so rank S-6 is maximal.
ambient_basis = {}
for row in [np.ones(S, dtype=np.int16)] + [np.array([v[k] for v in DG], dtype=np.int16) for k in range(5)]:
    while np.any(row):
        pivot = int(np.flatnonzero(row)[-1])
        coeff = int(row[pivot])
        if pivot in ambient_basis:
            row = (row-coeff*ambient_basis[pivot]) % 7
        else:
            ambient_basis[pivot] = (row*pow(coeff, -1, 7)) % 7
            break
assert len(ambient_basis) == 6
basis7 = {}
stop = False
for i, di in enumerate(DG):
    for j, dj in enumerate(DG):
        z = sum(((di[k]+dj[k]) % 7)*powers[k] for k in range(5))
        a0, b0 = reference_pairs[z]
        row = np.zeros(S, dtype=np.int16)
        for index, sign in ((i, 1), (j, 1), (a0, -1), (b0, -1)):
            row[index] = (row[index]+sign) % 7
        while np.any(row):
            pivot = int(np.flatnonzero(row)[-1])
            coeff = int(row[pivot])
            if pivot in basis7:
                row = (row-coeff*basis7[pivot]) % 7
            else:
                basis7[pivot] = (row*pow(coeff, -1, 7)) % 7
                break
        if len(basis7) == S-6:
            stop = True
            break
    if stop:
        break
assert len(basis7) == S-6
print('exact GF(7) Freiman relation rank:', len(basis7), 'of', S, 'variables')
for n in range(2*N):
    assert ordinary[n] == sum(paths.get((n, mask), 0) for mask in range(16))
assert ordinary[N-1] == group[N-1]
print('finite code:', 'N=', N, '|B|=', S, 'mean=', S*S/N,
      'group min/max=', min(group), max(group), 'exact cyclic image=', len(set(phi)))

# Near the boundary the group count is only a RESTRICTED ordinary count.
# The two unrestricted ordinary counts can be strictly larger.
strict = 0
for h in range(1, 7):
    z = N-1-h
    lo, hi = N-1-h, N+6-h
    leakage = ordinary[lo]+ordinary[hi]-group[z]
    assert leakage >= 0
    strict += leakage > 0
    print('h=', h, 'group=', group[z], 'ordinary low/high=',
          ordinary[lo], ordinary[hi], 'other-carry leakage=', leakage)
assert strict

# Check the exact new-block boundary equation, with arbitrary later points.
A = set(D) | {N, N+1, N+2, N+3, N+5}
for h in range(1, 7):
    n = N+6-h
    cross = sum((a in D) and (n-a in A) for a in range(7-h))
    assert direct_count(A, n) == ordinary[n] + 2*cross

# Exact sup circular Freiman defect of the rank warp in this finite example.
defect = 0
for vals in by_group.values():
    for i, x in enumerate(vals):
        for y in vals[i+1:]:
            d = abs(x-y)
            defect = max(defect, min(d, N-d))
print('rank-warp exact circular defect:', defect, '/', N, '=', defect/N)
assert defect > 0

# The explicit two-square spike in the integer rank-quantile map.
for h in (1, 2, 3):
    d = 7
    s = 4*d*d*65**h
    ncode = s*s//d
    target = d*((65**h-1)//2)-2
    good = []
    maxx = isqrt(2*65**h)
    for x in range(1, maxx+1, 2):
        y2 = 2*65**h-x*x
        if y2 < 0:
            continue
        y = isqrt(y2)
        if y*y != y2 or y == 0 or y % 2 == 0:
            continue
        ell, m = (x-1)//2, (y-1)//2
        if not ell or not m:
            continue
        j, k = d*ell, d*m
        assert 0 < j*j < s and 0 < k*k < s
        aj = j + ((ncode-s)*j*j)//(s*s)
        ak = k + ((ncode-s)*k*k)//(s*s)
        assert aj == d*ell*(ell+1)-1
        assert ak == d*m*(m+1)-1
        assert aj+ak == target
        good.append((ell, m))
    assert len(good) >= (h+1)**2-2
    print('rank-square spike h=', h, 'ordered reps >=', len(good), 'target=', target)

# Check the rank-spike formula at the *actual* k=1 code parameters. Gaussian
# factorization enumerates (h+1)^2 positive ordered pairs without iterating
# through an interval of exponential length.
d = 7**3
q = 7**d
s = 7**2*q
ncode = 7*q*q
h, power65 = 0, 1
while 2*d*d*65*power65 <= s:
    power65 *= 65
    h += 1

def gaussian_mul(a, b):
    return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])

def gaussian_powers(z, count):
    out = [(1, 0)]
    for _ in range(count):
        out.append(gaussian_mul(out[-1], z))
    return out

p5, m5 = gaussian_powers((2, 1), h), gaussian_powers((2, -1), h)
p13, m13 = gaussian_powers((3, 2), h), gaussian_powers((3, -2), h)
left = [gaussian_mul(p5[j], m5[h-j]) for j in range(h+1)]
right = [gaussian_mul(p13[j], m13[h-j]) for j in range(h+1)]
target = d*(power65-1)//2-2
representations = set()
for x5 in left:
    for x13 in right:
        x, y = gaussian_mul((1, 1), gaussian_mul(x5, x13))
        x, y = abs(x), abs(y)
        assert x*x+y*y == 2*power65 and x % 2 == y % 2 == 1
        ell, m = (x-1)//2, (y-1)//2
        if not ell or not m:
            continue
        j, k = d*ell, d*m
        assert 0 < j*j < s and 0 < k*k < s
        aj = j+(ncode-s)*j*j//(s*s)
        ak = k+(ncode-s)*k*k//(s*s)
        assert aj+ak == target
        representations.add((ell, m))
assert len(representations) >= (h+1)**2-2
print('actual k=1 parameters: h=', h, 'ordered spike reps=', len(representations),
      'target bit length=', target.bit_length())

# Numerical finite check of the exact boundary convolution formula and its
# advertised explicit Kolmogorov-discrepancy error bound.
M = 2**16
c = pi/4
a = sqrt(c/pi)
scale = sqrt(M*log(M))
npnt = round(2*a*scale)
ncnt = round(scale)
old = np.array([j + ((M-npnt)*j*j)//(npnt*npnt) for j in range(npnt)], dtype=int)
new = np.array([((2*j+1)*M)//(2*ncnt) for j in range(ncnt)], dtype=int)
assert len(set(old)) == npnt and len(set(new)) == ncnt
old_indicator = np.zeros(M)
new_indicator = np.zeros(M)
old_indicator[old] = 1
new_indicator[new] = 1
fft_old = np.fft.rfft(old_indicator, 2*M)
fft_new = np.fft.rfft(new_indicator, 2*M)
pp = np.rint(np.fft.irfft(fft_old*fft_old, 2*M)).astype(int)
pc = np.rint(np.fft.irfft(fft_old*fft_new, 2*M)).astype(int)
alpha = ncnt/scale
p_mass = npnt/scale
idxp = np.arange(npnt)/scale
idxc = np.arange(ncnt)/scale
refp = 2*a*np.sqrt(old/M)
refc = alpha*new/M
ep = max(np.max(np.abs(idxp-refp)), np.max(np.abs(idxp+1/scale-refp)), abs(p_mass-2*a))
ec = max(np.max(np.abs(idxc-refc)), np.max(np.abs(idxc+1/scale-refc)))
bound = 2*(ep*(p_mass+2*a+2*alpha)+4*a*ec)

def primitive(u):
    return (c*u - (4*c/pi)*((1+u)*atan(sqrt(u))-sqrt(u))
            + (8*alpha*a/3)*u**1.5)

for u, v in ((0.20, 0.30), (0.50, 0.60), (0.90, 1.00)):
    lo, hi = ceil(u*M), ceil(v*M)
    counts = pp[M+lo:M+hi] + 2*pc[lo:hi]
    observed = counts.sum()/(M*log(M))
    predicted = primitive(hi/M)-primitive(lo/M)
    assert abs(observed-predicted) <= bound+1e-9
    print('boundary window', (u, v), 'scaled actual/prediction=',
          round(observed, 7), round(predicted, 7), 'error bound=', round(bound, 7))
print('all finite checks passed')
