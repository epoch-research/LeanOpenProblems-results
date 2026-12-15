#!/usr/bin/env python3
"""Finite checks for SpecialFunctionsL2Barrier.md; no claim of proof by computation."""

from collections import Counter, defaultdict
from math import ceil, cos, isqrt, log, pi, sin, sqrt, tan
import random

import numpy as np
from sympy import isprime, prevprime, primerange, primitive_root


def factorials(p):
    f = [1] * p
    for n in range(1, p):
        f[n] = f[n - 1] * n % p
    return f


def moment(f, p):
    r = Counter(f[1:])
    c2 = sum(k * (k - 1) // 2 for k in r.values())
    return r, c2


def check_finite_character_identities(p):
    """Check all multiplicative characters and the additive Gauss transform."""
    assert isprime(p) and p > 2
    q = p - 1
    f = factorials(p)
    assert all(f[n] * f[q - n] % p == (-1 if n % 2 == 0 else 1) % p
               for n in range(q + 1))
    g = int(primitive_root(p))
    lg = [0] * p
    a = 1
    for i in range(q):
        lg[a] = i
        a = a * g % p
    assert a == 1
    angles = 2 * pi * np.outer(np.arange(q), np.asarray(lg)) / q
    chi = np.exp(1j * angles)
    chi[:, 0] = 0
    S = np.sum(chi[:, f[1:]], axis=1)
    r, c2 = moment(f, p)
    E = q + 2 * c2
    assert abs(np.sum(abs(S) ** 2) - q * E) < 1e-8 * p**3
    assert abs(np.sum(abs(S[1:]) ** 2) - 2 * q * c2) < 1e-8 * p**3
    assert np.max(abs(S[::2].imag)) < 1e-9 * p
    signed = sum(r[a] * r[-a % p] for a in range(1, p))
    assert abs(np.sum(abs(S[::2]) ** 2) - q * (E + signed) / 2) < 1e-8 * p**3
    assert abs(np.sum(abs(S[1::2]) ** 2) - q * (E - signed) / 2) < 1e-8 * p**3

    psi = np.exp(2j * pi * np.arange(p) / p)
    H = np.sum(psi[np.outer(np.arange(p), f[1:]) % p], axis=1)
    assert abs(np.sum(H[1:]) + q) < 1e-9 * p**2
    assert abs(np.sum(abs(H[1:]) ** 2) - (q + 2 * p * c2)) < 1e-8 * p**3
    for k in range(q):
        gauss = np.sum(np.conj(chi[k, 1:]) * psi[1:])
        mellin = np.sum(np.conj(chi[k, 1:]) * H[1:])
        assert abs(mellin - gauss * S[k]) < 1e-8 * p**2
        assert abs(abs(gauss) - (1 if k == 0 else sqrt(p))) < 1e-8 * p
    assert abs(np.sum(abs(S[1:]) ** 2)
               - (q * np.sum(abs(H[1:]) ** 2) - q*q) / p) < 1e-8 * p**3

    # Finite-field holonomic identity: (1-z(theta+1)^k) F_k=1.
    for k in range(1, q):
        coeffs = [pow(a, k, p) for a in f]
        assert coeffs[0] == 1
        for n in range(1, p):
            assert coeffs[n] == (pow(n, k, p) * coeffs[n - 1]) % p
        assert (pow(p, k, p) * coeffs[-1]) % p == 0
    assert sum(n * f[n] for n in range(p)) % p == p - 1
    # Complete mod-p character moments recover every integer-valued fiber.
    moments = [sum(pow(a, k, p) for a in f[1:]) % p for k in range(q)]
    for a in range(1, p):
        reconstructed = sum(moments[k] * pow(pow(a, -1, p), k, p)
                            for k in range(q)) * pow(q, -1, p) % p
        assert reconstructed == r[a]

    # Verify the nonnegative sine-window bound and its trigonometric identity.
    for h in set([1, 2, min(5, q), min(9, q), min(q, max(1, round(pi * sqrt(q / 2))))]):
        theta = pi / (h + 1)
        weights = [sin(theta * (j + 1)) for j in range(h)]
        lhs = sum(abs(i - j) * weights[i] * weights[j]
                  for i in range(h) for j in range(h))
        rhs = (h + 1) * cos(theta) / (4 * sin(theta / 2)**2)
        assert abs(lhs - rhs) < 1e-8 * (1 + abs(rhs))
        bound = (q + h - 1) * (h + 1) / 4 * (1 + (2*q - 1)*tan(theta / 2)**2)
        assert E <= bound + 1e-8 * (1 + bound)


def synthetic_spectral_words(q):
    """Two reflected permutation words with identical cyclic weighted spectra."""
    assert q % 4 == 0 and q >= 8
    r, t = q // 4, q // 2
    low = [0] * (q + 1)
    for k in range(1, t + 1):
        low[2*k - 1], low[2*k] = 0, k
    high = [None] * (q + 1)
    high[0], high[q] = 0, t
    for k in range(r):
        high[2*k + 1] = k
    for k in range(1, r + 1):
        high[2*k] = t - k
    for i in range(1, t):
        high[q-i] = ((i+1)*t - high[i]) % q
    for word, expected in [(low, t*(t-1)//2), (high, r)]:
        v = [(word[i] - word[i-1]) % q for i in range(1, q+1)]
        assert len(set(v)) == q and v[0] == 0
        assert all((v[q-i] - v[i-1] - t) % q == 0 for i in range(1, q+1))
        assert all((word[i] + word[q-i] - (i+1)*t) % q == 0 for i in range(q+1))
        counts = Counter(word[1:])
        assert sum(v*(v-1)//2 for v in counts.values()) == expected
        # The product of each character's cyclic weights is chi(-1).
        assert sum(v) % q == t
    return low, high


def make_gap_countermodel(p, seed):
    """The randomly relabeled reflected q0-by-q0 obstruction word."""
    assert isprime(p) and p > 2
    q, t = p-1, (p-1)//2
    if t < 12:
        return None
    Q = int(prevprime(isqrt(t-2) + 1))
    if Q < 3:
        return None
    L = t - Q*Q - 2
    K = 2*Q + L
    R = (t-1)//2
    if K > R:
        return None
    src = [None] * (q+1)
    src[0] = src[1] = 0
    for a in range(Q):
        for b in range(Q):
            src[2+a*Q+b] = 1 + Q*(a % 2) + (b+a*a) % Q
    for j in range(L):
        src[2+Q*Q+j] = 2*Q+1+j
    src[t] = 0 if t % 2 else t//2
    src[q] = t
    for i in range(1, t):
        src[q-i] = ((i+1)*t-src[i]) % q
    assert all(s is not None for s in src)
    rng = random.Random(seed)
    dest = rng.sample(range(1, R+1), K)
    phi = {0: 0, t: t}
    if t % 2 == 0:
        phi[t//2], phi[3*t//2] = t//2, 3*t//2
    for i, r in enumerate(dest, 1):
        z = (r, -r % q, (r+t) % q, (t-r) % q)[rng.randrange(4)]
        phi[i], phi[-i % q] = z, -z % q
        phi[(i+t) % q], phi[(t-i) % q] = (z+t) % q, (t-z) % q
    return [phi[s] for s in src], Q, L


def check_gap_countermodel(p, seed):
    result = make_gap_countermodel(p, seed)
    assert result is not None
    word, Q, L = result
    q, t = p-1, (p-1)//2
    assert word[0] == word[1] == 0 and word[q] == t
    assert all((word[i] + word[q-i] - (i+1)*t) % q == 0 for i in range(q+1))
    fibers = defaultdict(list)
    for i, s in enumerate(word[1:], 1):
        fibers[s].append(i)
    cd = [0] * q
    for ix in fibers.values():
        for j in range(len(ix)):
            for i in range(j):
                cd[ix[j]-ix[i]] += 1
    assert all(cd[d] <= d for d in range(1, q))
    c2 = sum(cd)
    assert 4*c2 >= Q*(Q-1)**2
    counts = np.bincount(word[1:], minlength=q)
    fft = np.fft.fft(counts)
    assert abs(sum(abs(fft)**2) - q*(q+2*c2)) < 1e-8*q*(q+2*c2)
    assert np.max(abs(fft[::2].imag)) < 1e-8*q
    # The block has repeated adjacent directed color edges, so it is not factorial.
    inc = [(word[i]-word[i-1]) % q for i in range(1, q+1)]
    assert len(set(inc)) < q
    return Q, L, c2, max(abs(fft[1:])), word


def exhaustive_linear_twist_test(p, word):
    """All nonprincipal characters, linear additive twists, and intervals."""
    q = p - 1
    n = np.arange(1, q+1)
    k = np.arange(1, q)[:, None]
    ch = np.exp(2j*pi*k*np.asarray(word[1:])[None, :] / q)
    alpha = np.arange(p)
    u = ch[:, None, :] * np.exp(2j*pi*alpha[None, :, None]*n[None, None, :] / p)
    pref = np.concatenate((np.zeros((*u.shape[:2], 1), dtype=complex),
                           np.cumsum(u, axis=2)), axis=2)
    worst = (0.0, 0)
    for length in range(1, q+1):
        val = np.max(abs(pref[:, :, length:] - pref[:, :, :q+1-length]))
        ratio = val / (length**0.75 * sqrt(log(p)))
        if ratio > worst[0]:
            worst = (float(ratio), length)
    return worst


def quadratic_congruence_check(limit):
    number = 0
    for p in primerange(5, limit):
        if p % 8 != 5:
            continue
        q, f, s = p-1, 1, 0
        for n in range(1, p):
            f = f*n % p
            s += 1 if pow(f, q//2, p) == 1 else -1
        assert s % 4 == 2 and s % p != 0
        number += 1
    return number


def short_target_check():
    p, H = 449, 4
    q, f = p-1, factorials(p)
    histogram = [0]*p
    c = []
    for d in range(1, H+1):
        row = 0
        for n in range(1, q-d+1):
            ratio = f[n+d]*pow(f[n], -1, p) % p
            histogram[ratio] += 1
            row += ratio == 1
        c.append(row)
    assert c == [0, 2, 3, 4]
    assert sum(histogram[1:]) == H*q-H*(H+1)//2
    assert histogram[1] == H*(H+1)//2-1
    return c, sum(histogram[1:])/q


def actual_table():
    for p in (1009, 10007, 100003, 1000003):
        assert isprime(p)
        q, f = p-1, factorials(p)
        r, c2 = moment(f, p)
        print(f"  p={p:7d} C2={c2:7d} E/q={(q+2*c2)/q:.8f} "
              f"nonprincipal/q^2={2*c2/q:.8f} support={len(r)}")


def main():
    for p in (3, 5, 7, 11, 13, 17, 19, 29, 43, 59, 103):
        check_finite_character_identities(p)
    for q in range(8, 205, 4):
        synthetic_spectral_words(q)
    print("Exact Gauss, Mellin, parity, Wilson, ODE and sine-window checks: passed")
    print("Reflected permutation spectral examples q=8,...,204: passed")
    c, avg = short_target_check()
    print(f"Actual p=449 short-gap c_1,...,c_4={c}, target-average={avg:.8f}")
    print(f"Quadratic p=5 mod 8 congruence: checked {quadratic_congruence_check(10000)} primes below 10000")
    for p in (59, 103, 251, 1009, 2999, 10007):
        Q, L, c2, mx, word = check_gap_countermodel(p, 42)
        print(f"  model p={p:5d} Q={Q:3d} L={L:4d} C2={c2:7d} "
              f"C2/q^(3/2)={c2/(p-1)**1.5:.6f} max_char={mx:.3f}")
        if p in (59, 103):
            ratio, length = exhaustive_linear_twist_test(p, word)
            print(f"    all chars, all linear twists, all intervals: max normalized={ratio:.6f} (N={length})")
    print("Actual factorial table:")
    actual_table()


if __name__ == '__main__':
    main()
