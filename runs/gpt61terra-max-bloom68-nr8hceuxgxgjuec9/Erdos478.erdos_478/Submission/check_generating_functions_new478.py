#!/usr/bin/env python3
"""Finite checks for GeneratingFunctionsNew478.md; synthetic models are NOT factorials.

Run: python3 Submission/check_generating_functions_new478.py
Requires numpy and sympy.  All group/word identities are exact integer checks;
FFT character magnitudes and Poisson target frequencies are floating point.
"""
from collections import Counter
from math import comb, e, factorial, log, sqrt, ceil
import random
import sys

import numpy as np
from sympy import isprime, primitive_root


def factorial_word(p):
    w = [1]
    for i in range(1, p):
        w.append(w[-1] * i % p)
    return w


def inverse_table(p):
    inv = [0] * p
    inv[1] = 1
    for a in range(2, p):
        inv[a] = p - (p // a) * inv[p % a] % p
    return inv


def generic_orbits(p):
    inv = inverse_table(p)
    visited = bytearray(p)
    four, exceptional = [], []
    for a in range(1, p):
        if visited[a]:
            continue
        orbit = sorted({a, (-a) % p, inv[a], (-inv[a]) % p})
        for x in orbit:
            visited[x] = 1
        if len(orbit) == 4:
            four.append(tuple(orbit))
        else:
            assert len(orbit) == 2
            exceptional.append(tuple(orbit))
    return four, exceptional, inv


def histogram_orbits(M, target, K, sign):
    """Rounded +/- perturbed Poisson orbit multiplicities with prescribed sum."""
    eta = 1 / (2 * e * factorial(K + 1))
    L = max(K + 1, ceil(log(max(3, M))))
    counts = []
    for j in range(L + 1):
        prob = 1 / (e * factorial(j))
        if j <= K + 1:
            prob += sign * eta * (-1) ** j * comb(K + 1, j)
        assert prob >= 0
        counts.extend([j] * int(M * prob))
    assert len(counts) <= M
    counts.extend([0] * (M - len(counts)))
    deficit = target - sum(counts)
    if deficit >= 0:
        for i in range(M):
            if deficit == 0:
                break
            if counts[i] == 0:
                counts[i] = 1
                deficit -= 1
    else:
        for i in range(M):
            if deficit == 0:
                break
            if counts[i] > 0:
                counts[i] -= 1
                deficit += 1
    assert deficit == 0 and sum(counts) == target
    assert len(counts) == M and max(counts, default=0) <= L + 1
    return counts, eta


def reflected_perturbation(p, K=2, sign=1, seed=12345):
    """Construct a synthetic word with exact Wilson reflection and given occupancy."""
    assert isprime(p) and p >= 17 and p % 2 == 1
    q, m = p - 1, (p - 1) // 2
    h = factorial_word(p)[m]
    assert h * h % p == ((-1) ** (m + 1)) % p
    orbits, exceptional, inv = generic_orbits(p)
    M = len(orbits)
    assert 4 * M + sum(map(len, exceptional)) == q
    residue = p % 8
    kappa = 0 if residue == 5 else 1
    counts, eta = histogram_orbits(M, M - kappa, K, sign)
    random.Random(seed).shuffle(counts)
    r = [0] * p
    for orbit, count in zip(orbits, counts):
        for a in orbit:
            r[a] = count
    if residue == 5:
        r[1], r[p - 1], r[h], r[-h % p] = 2, 1, 1, 0
    elif residue == 1:
        r[1], r[p - 1], r[h], r[-h % p] = 5, 2, 1, 0
    elif residue == 3:
        delta = int(h == 1)
        r[1], r[p - 1] = 2 + delta, 4 - delta
    else:
        delta = int(h == 1)
        r[1], r[p - 1] = 3 + delta, 3 - delta
    assert sum(r) == q
    assert all(r[a] + r[-a % p] == r[inv[a]] + r[-inv[a] % p] for a in range(1, p))

    w = [None] * (q + 1)
    w[0] = w[1] = w[q - 1] = 1
    w[q] = p - 1
    w[m] = h
    evens = [i for i in range(2, m) if i % 2 == 0]
    odds = [i for i in range(2, m) if i % 2 == 1]
    slot_rng = random.Random(seed ^ 0x478)
    slot_rng.shuffle(evens)
    slot_rng.shuffle(odds)

    def put_pair(slots, pair):
        i = slots.pop()
        assert w[i] is None and w[q - i] is None
        w[i], w[q - i] = pair
        assert w[i] * w[q - i] % p == (-1 if i % 2 == 0 else 1) % p

    if residue == 1:
        put_pair(evens, (1, p - 1))
        put_pair(odds, (1, 1))
    elif residue == 3:
        put_pair(odds, (p - 1, p - 1))
    elif residue == 7:
        put_pair(evens, (1, p - 1))
    assert len(evens) % 2 == len(odds) % 2 == 0
    even_units = len(evens) // 2
    assert 2 * sum(counts) == len(evens) + len(odds)
    for orbit, t in zip(orbits, counts):
        a = orbit[0]
        ai = inv[a]
        minus_a, minus_ai = (-a) % p, (-ai) % p
        assert len({a, ai, minus_a, minus_ai}) == 4
        t_even = min(t, even_units)
        even_units -= t_even
        for _ in range(t_even):
            put_pair(evens, (a, minus_ai))
            put_pair(evens, (minus_a, ai))
        for _ in range(t - t_even):
            put_pair(odds, (a, ai))
            put_pair(odds, (minus_a, minus_ai))
    assert even_units == 0 and not evens and not odds and None not in w
    assert all(w[i] * w[q - i] % p == (-1 if i % 2 == 0 else 1) % p for i in range(q + 1))
    actual_hist = Counter(w[1:])
    assert all(actual_hist.get(a, 0) == r[a] for a in range(1, p))
    return w, r, eta


def eliminate_short_collisions(w, p, H, seed):
    """Eliminate short collisions on 1..q via same-parity Wilson-pair swaps."""
    q, m = p - 1, (p - 1) // 2
    assert 0 < H < m - 2
    assert w[0] == w[1] == 1  # The deliberately excluded 0,1 collision.
    before = Counter(w[1:])
    special = (w[0], w[1], w[m], w[q - 1], w[q])
    bad = set()
    for d in range(1, H + 1):
        for i in range(1, q - d + 1):
            if w[i] == w[i + d]:
                bad.add((i, i + d))
    initial = len(bad)
    rng = random.Random(seed)
    swaps = 0
    while bad:
        i, j = next(iter(bad))
        left = [min(x, q - x) for x in (i, j)]
        movable = [x for x in left if 2 <= x < m]
        assert movable, (p, H, i, j, 'protected collision')
        u = movable[0]
        # Restrict t to the same parity, with neither pair fixed.
        candidates = range(2 + (u % 2), m, 2)
        for attempt in range(10000):
            t = candidates[rng.randrange(len(candidates))]
            S, T = (u, q - u), (t, q - t)
            if len(set(S + T)) < 4 or min(abs(a-b) for a in S for b in T) <= H:
                continue
            new = {S[0]: w[T[0]], S[1]: w[T[1]], T[0]: w[S[0]], T[1]: w[S[1]]}
            works = True
            for pos, val in new.items():
                for k in range(max(1, pos-H), min(q, pos+H) + 1):
                    if k != pos and new.get(k, w[k]) == val:
                        works = False
                        break
                if not works:
                    break
            if works:
                break
        else:
            raise AssertionError(('no safe same-parity swap', p, H, len(bad)))
        old_bad = len(bad)
        for pos in new:
            for k in range(max(1, pos-H), min(q, pos+H) + 1):
                if k != pos:
                    bad.discard((min(pos, k), max(pos, k)))
        for pos, val in new.items():
            w[pos] = val
        for pos in new:
            for k in range(max(1, pos-H), min(q, pos+H) + 1):
                if k != pos and w[k] == w[pos]:
                    bad.add((min(pos, k), max(pos, k)))
        assert len(bad) < old_bad
        swaps += 1
    assert Counter(w[1:]) == before
    assert (w[0], w[1], w[m], w[q - 1], w[q]) == special
    assert all(w[i] * w[q-i] % p == (-1 if i % 2 == 0 else 1) % p for i in range(q + 1))
    assert all(w[i] != w[i+d] for d in range(1, H+1) for i in range(1, q-d+1))
    return initial, swaps



def character_fft(p, r):
    q = p - 1
    g = int(primitive_root(p))
    a, vals = 1, np.empty(q)
    for i in range(q):
        vals[i] = r[a]
        a = a * g % p
    assert a == 1
    S = np.fft.fft(vals)
    assert abs(S[0] - q) < 1e-6
    return float(np.max(np.abs(S[1:]))), float(np.max(np.abs(S[1::2])))


def check_permutation_shift_models(p):
    """Cyclic weighted shifts: same product, source, spectrum; widely different ranges."""
    q, m = p - 1, (p - 1) // 2
    g = int(primitive_root(p))
    # High-support Walecki ordering of prefix exponents.
    v = []
    for j in range(m):
        v += [j, q - 1 - j]
    d_high = [0] + [(v[i] - v[i - 1]) % q for i in range(1, q)]
    assert sorted(d_high) == list(range(q)) and v[-1] == m
    # The low-support Euler circuit: one edge of each signed increment +/-a.
    h = ceil(sqrt(m))
    edges = [[] for _ in range(q)]
    for a in range(1, m):
        u, rem = divmod(a, h)
        x, y = (-rem) % q, (u * h) % q
        edges[x].append((y, a))
        edges[y].append((x, -a % q))
    stack, trail = [(0, None)], []
    while stack:
        x, _ = stack[-1]
        if edges[x]:
            y, label = edges[x].pop()
            stack.append((y, label))
        else:
            _, label = stack.pop()
            if label is not None:
                trail.append(label)
    trail.reverse()
    assert len(trail) == q - 2
    d_low = [0] + trail + [m]
    assert sorted(d_low) == list(range(q))

    def verify(d):
        weights = [pow(g, a, p) for a in d]
        assert weights[0] == 1 and len(set(weights)) == q
        prod, partial = 1, []
        for a in weights:
            prod = prod * a % p
            partial.append(prod)
        assert prod == p - 1
        # h solves (I-B_w)h=e0+e1; B_w e_i=w_i e_(i+1 mod q).
        hh = [0] + partial[:-1]
        Bh = [0] * q
        for i in range(q):
            Bh[(i + 1) % q] = weights[i] * hh[i] % p
        assert [(hh[i] - Bh[i]) % p for i in range(q)] == [1, 1] + [0] * (q - 2)
        return len(set(partial))
    low, high = verify(d_low), verify(d_high)
    assert low <= 2 * h + 1 and high == q
    return low, high


def main():
    for p in [101, 1009, 10007, 100049, 100003, 100069, 100103]:
        assert isprime(p)
        q = p - 1
        w = factorial_word(p)
        hist = Counter(w[1:])
        print(f'factorial p={p:6} p%8={p%8} support={len(hist):6}/{q}={len(hist)/q:.6f} C2/q={sum(comb(v,2) for v in hist.values())/q:.6f}')
        if p <= 1009:
            low, high = check_permutation_shift_models(p)
            print(f'  same-spectrum permutation-shift model support range {low} vs {high}')
        if p < 100000:
            continue
        for sign in [1, -1]:
            model, r, eta = reflected_perturbation(p, K=2, sign=sign, seed=1000 + p + sign)
            initial, swaps = eliminate_short_collisions(model, p, H=100, seed=2000+p+sign)
            assert model[2] != 2  # The model is explicitly not the factorial word.
            support = sum(v > 0 for v in r)
            collision = sum(comb(v, 2) for v in r)
            maximum, oddmaximum = character_fft(p, r)
            ratio_count = len({model[i] * pow(model[i - 1], -1, p) % p for i in range(1, q + 1)})
            expected = 1 - 1/e - sign*eta
            print(f'  SYNTHETIC sign={sign:+} support/q={support/q:.6f} target={expected:.6f} C2/q={collision/q:.6f} maxchi/sqrt(q)={maximum/sqrt(q):.3f} oddmax={oddmaximum:.1f} repaired={initial}/{swaps} distinct ratios={ratio_count}')
    if '--long' in sys.argv:
        p = 100003
        H = int((p - 1) / log(p - 1)**2)
        model, r, _ = reflected_perturbation(p, K=2, sign=1, seed=777+p)
        initial, swaps = eliminate_short_collisions(model, p, H, seed=2345+p)
        print(f'  LONG SYNTHETIC p={p} H={H} max_multiplicity={max(r)} repaired={initial}/{swaps}')

if __name__ == '__main__':
    main()
