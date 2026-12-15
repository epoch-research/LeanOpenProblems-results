#!/usr/bin/env python3
"""Finite consistency checks; the asymptotic statements are proved in the note."""
import math
from fractions import Fraction
import numpy as np
import mpmath as mp


def rep(bits, n):
    return sum(bits[i] * bits[n-i] for i in range(n+1) if i < len(bits) and n-i < len(bits))

# Exhaust the two-block endpoint lemma; compare the sharper inequality itself.
total = 0
for m in range(1, 8):
    for mask in range(1 << (2*m)):
        x = [(mask >> i) & 1 for i in range(2*m)]
        deleted = sum(x[i] * (1-x[m+i]) for i in range(m))
        r0, r1 = rep(x, m-1), rep(x, 2*m-1)
        assert 2*deleted >= 2*r0-r1
        total += 1
print(f"PASS: {total} exact two-block endpoint inequalities")

rng = np.random.default_rng(81065017)
for _ in range(3000):
    m = int(rng.integers(1, 14))
    j = int(rng.integers(1, 8))
    x = rng.integers(0, 2, size=(j+1)*m).tolist()
    r0, rj = rep(x, m-1), rep(x, (j+1)*m-1)
    deletion = sum(x[u] * (1-x[i*m+u]) for i in range(1, j+1) for u in range(m))
    assert 2*deletion >= (j+1)*r0-rj
print('PASS: 3000 exact many-block endpoint inequalities')

# Check the harmonic spectral factor coefficientwise in exact rational arithmetic.
b = [Fraction(1)]
H = Fraction(1)
for n in range(1, 50):
    H += Fraction(1, n+1)
    bn = (H - sum(b[i]*b[n-i] for i in range(1, n))) / 2
    b.append(bn)
    assert 0 <= b[-1] <= b[-2] <= 1
    assert sum(b[i]*b[n-i] for i in range(n+1)) == H
assert b[1] == Fraction(3, 4) and b[2] == Fraction(61, 96)
print('PASS: 50 exact fractional harmonic-convolution coefficients')

# Numerically check the analytic wrap integral at non-endpoint parameters.
mp.mp.dps = 40
for u in [mp.mpf('0.01'), mp.mpf('0.2'), mp.mpf('0.5'), mp.mpf('0.9')]:
    integral = mp.quad(lambda x: 1/mp.sqrt(x*(1+u-x)), [u, 1])
    expected = mp.pi - 4*mp.atan(mp.sqrt(u))
    assert abs(integral-expected) < mp.mpf('1e-35')
print('PASS: four independent numerical checks of the wrap-profile integral')


def conv_fft(a, b):
    n = len(a)+len(b)-1
    p2 = 1 << (n-1).bit_length()
    values = np.fft.irfft(np.fft.rfft(a, p2)*np.fft.rfft(b, p2), p2)[:n]
    rounded = np.rint(values).astype(np.int64)
    assert np.max(np.abs(values-rounded)) < 1e-6
    return rounded


def autocorr_fft(a):
    p2 = 1 << (2*len(a)-2).bit_length()
    f = np.fft.rfft(a, p2)
    vals = np.fft.irfft(f.conj()*f, p2)[:len(a)]
    out = np.rint(vals).astype(np.int64)
    assert np.max(np.abs(vals-out)) < 1e-6
    return out

# Two finite nested stages. The scale-separation asymptotic is not claimed
# for these small test sizes; the exact bounded old-cross-count is checked.
c = 1.0
old = np.array([], dtype=np.int64)
for stage, N in enumerate([100, 200000], 1):
    s = 1 if stage == 1 else 2*100+1
    k = math.floor(c*math.log(N)/2)
    ell = math.floor(4/math.sqrt(math.pi*c)*math.sqrt(N/math.log(N)))
    m = k*ell
    assert len(old) == 0 or int(old.max()) < s
    assert 2*s+2*m < N and k > 0 and s < ell
    J = (N+ell-1)//ell
    point = np.arange(J, dtype=np.int64)*ell + rng.integers(0, ell, size=J)
    point = point[point < N]
    flag = np.zeros(N, dtype=np.int64)
    flag[point] = 1
    corr = autocorr_fft(flag)
    for h in [1, ell, N//4, N//2]:
        assert corr[h] == int(np.dot(flag[:N-h], flag[h:]))
    Dmax = int(corr[1:N//2+1].max())
    assert Dmax <= N/ell**2 + math.sqrt(24*J*math.log(N))
    seed = np.arange(s, s+m, dtype=np.int64)
    high = N-s+point
    assert seed[-1] < high[0] and high[-1] < 2*N
    full = np.sort(np.concatenate((old, seed, high)))
    assert len(np.unique(full)) == len(full)
    bits = np.zeros(2*N+1, dtype=np.int64)
    bits[full] = 1
    r = conv_fft(bits, bits)
    t = np.arange(m-1, N-2*s, dtype=np.int64)
    ps = np.concatenate(([0], np.cumsum(flag)))
    windows = ps[t+1]-ps[t-m+1]
    assert np.all(np.abs(windows-k) <= 1)
    residual = r[N+t]-2*windows
    assert np.all(residual >= 0) and np.all(residual <= 4)
    assert np.all(residual % 2 == 0)
    bound = 8+c*math.log(2)
    assert np.max(np.abs(r[N+t]-c*np.log(N+t))) <= bound+1e-8
    nbad = 2*s+m-1
    assert r[nbad] >= m
    for n in [N+m-1, N+(N-2*s)//2, 2*(N-s)-1, nbad]:
        assert r[n] == int(np.dot(bits[:n+1], bits[n::-1]))
    lower_dist = (len(point)-2*Dmax)/2
    print(f'PASS stage {stage}: N={N}, k={k}, L={ell}, seed={m}, old={len(old)}, '
          f'window={len(t)}, high={len(point)}, max_overlap={Dmax}, '
          f'periodic-distance lower bound={lower_dist:g}')
    old = full
print('PASS: nested construction identities checked on all test-window targets')
