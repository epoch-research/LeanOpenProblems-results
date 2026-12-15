#!/usr/bin/env python3
"""Exact finite checks for the reflected-window digital construction.

The construction and asymptotic proof are in AllScaleNoCarry.md.  This program
uses only the Python standard library.  It optimizes the finite phase search by
sweeping its exact breakpoints; the mathematical definition can instead
exhaustively enumerate every phase.  Finite checks do not prove asymptotics.
"""
from collections import defaultdict
from math import comb, isqrt
from random import Random

from check_all_scale_nocarry import (
    candidates_for_phase, phase_breakpoints, phase_period,
)


def window_length(m):
    return max(1, (1 << ((m - 1) // 2)) // m)


def gap_length(m):
    return 4 * window_length(m + 1)


def denominator(m):
    return 1 << (3 * (m - 1))


def weights_for_stage(m):
    M = 1 << (m - 1)
    ell = m - 1
    D = denominator(m)
    gamma_num = isqrt(ell) * comb(2 * ell, ell)
    return [min(D, gamma_num * isqrt(((1 << (2 * ell)) * ell) // (n + 1)))
            for n in range(M, 2 * M)]


class Fenwick:
    def __init__(self, values):
        self.n = len(values)
        self.t = [0] + list(values)
        for i in range(1, self.n + 1):
            j = i + (i & -i)
            if j <= self.n:
                self.t[j] += self.t[i]

    def add(self, i, delta):
        i += 1
        while i <= self.n:
            self.t[i] += delta
            i += i & -i

    def prefix(self, stop):
        s = 0
        while stop:
            s += self.t[stop]
            stop -= stop & -stop
        return s

    def range_sum(self, lo, hi):
        return self.prefix(hi) - self.prefix(lo)


def optimize_phases(weights, D, Q, g, shift=0):
    """Choose lexicographically first conditional-expectation minimizers.

    weights[i]/D is the marginal probability at position shift+i; forbidden
    positions have weight zero.  Each conflict has distance <=g<Q, hence its
    endpoints have different, independent, residue-class phases.
    """
    N = len(weights)
    assert Q > g and all(0 <= w <= D for w in weights)
    classes = [[] for _ in range(Q)]
    for i, w in enumerate(weights):
        if w:
            classes[(shift + i) % Q].append(i)
    tree = Fenwick(weights)
    pref = [0]
    for w in weights:
        pref.append(pref[-1] + w)
    initial = sum(w * (pref[min(N, i + g + 1)] - pref[i + 1])
                  for i, w in enumerate(weights))
    current = initial
    chosen, phases = set(), []
    for positions in classes:
        events = defaultdict(int)
        neighbors = []
        S = score0 = baseline = 0
        for i in positions:
            w = weights[i]
            neighbor = tree.range_sum(max(0, i - g), min(N, i + g + 1)) - w
            assert neighbor >= 0
            neighbors.append(neighbor)
            baseline += w * neighbor
            if w == D:
                score0 += neighbor
            elif w:
                if S % D + w >= D:
                    score0 += neighbor
                start, end = (-S - w) % D, (-S) % D
                if start:
                    events[start] += neighbor
                if end:
                    events[end] -= neighbor
            S += w
        score = best_score = score0
        best_phase = 0
        for phase in sorted(events):
            score += events[phase]
            if score < best_score:
                best_phase, best_score = phase, score
        S, actual_score = 0, 0
        for i, neighbor in zip(positions, neighbors):
            w = weights[i]
            selected = (S + w + best_phase) // D > (S + best_phase) // D
            if selected:
                chosen.add(i)
                actual_score += neighbor
            tree.add(i, (D if selected else 0) - w)
            S += w
        assert actual_score == best_score
        previous = current
        current += D * best_score - baseline
        assert 0 <= current <= previous
        phases.append(best_phase)
    ordered = sorted(chosen)
    collisions = 0
    left = 0
    for j, x in enumerate(ordered):
        while ordered[left] < x - g:
            left += 1
        collisions += j - left
    assert current == collisions * D * D and current <= initial
    kept = {x for j, x in enumerate(ordered)
            if j == 0 or x - ordered[j - 1] > g}
    assert len(chosen - kept) <= collisions
    assert all(y - x > g for x, y in zip(sorted(kept), sorted(kept)[1:]))
    return kept, collisions, initial, phases


def add_range(diff, lo, hi):
    """Mark the half-open range [lo, hi), clipped to the stage."""
    N = len(diff) - 1
    lo, hi = max(0, lo), min(N, hi)
    if lo < hi:
        diff[lo] += 1
        diff[hi] -= 1


def one_stage(m, B, check_all=True):
    M = 1 << (m - 1)
    L, g, k = window_length(m), gap_length(m), m // 2
    D = denominator(m)
    F = phase_period(m)
    Q = F * ((g + 1 + F - 1) // F)
    Bs = sorted(B)
    assert all(0 <= b < M for b in Bs)
    assert L <= M // 2
    assert not any(M - L <= b < M for b in Bs)
    # Select isolated old anchors, greedily keeping separation >g+L.
    eligible = []
    for i, b in enumerate(Bs):
        if not (M // 2 + L + 1 <= b <= 3 * M // 4
                and g <= b <= M - g - L):
            continue
        if i and b - Bs[i - 1] <= L:
            continue
        if i + 1 < len(Bs) and Bs[i + 1] - b <= L:
            continue
        eligible.append(b)
    pool = []
    for b in eligible:
        if not pool or b - pool[-1] > g + L:
            pool.append(b)
            if len(pool) == k * L:
                break
    forced = {2 * M - 1 - (i // k) - b for i, b in enumerate(pool)}
    assert len(forced) == len(pool)
    assert all(M + g <= f < 2 * M - g for f in forced)
    assert all(y - x > g for x, y in zip(sorted(forced), sorted(forced)[1:]))
    # Exclude every reflection for the window and its adjacent hole, the
    # boundary guards, and a gap-g neighborhood of each forced point.
    diff = [0] * (M + 1)
    add_range(diff, 0, g)
    add_range(diff, M - g, M)
    for b in Bs:
        add_range(diff, M - 1 - L - b, M - b)
    for f in forced:
        add_range(diff, f - M - g, f - M + g + 1)
    forbidden = []
    level = 0
    for v in diff[:-1]:
        level += v
        forbidden.append(level > 0)
    full_weights = weights_for_stage(m)
    allowed_weights = [0 if forbidden[i] else w for i, w in enumerate(full_weights)]
    kept, collisions, expect_num, phases = optimize_phases(
        allowed_weights, D, Q, g, shift=M)
    C = forced | {M + i for i in kept}
    Cs = sorted(C)
    assert all(y - x > g for x, y in zip(Cs, Cs[1:]))
    assert all(M + g <= x < 2 * M - g for x in C)
    counts = [0] * L
    for i in range(len(pool)):
        counts[i // k] += 1
    for t in range(L + 1):
        target = 2 * M - 1 - t
        old_old = sum(target - b in B for b in Bs)
        cross = sum(target - b in C for b in Bs)
        expected_cross = counts[t] if t < L else 0
        assert old_old == 0 and cross == expected_cross
    if check_all:
        forced_size, sw, selected = len(forced), 0, 0
        forbidden_weight = sum(w for w, is_forbidden in zip(full_weights, forbidden)
                               if is_forbidden)
        bound = D * (forced_size + Q + collisions) + forbidden_weight
        for i, w in enumerate(full_weights):
            sw += w
            selected += M + i in C
            assert abs(D * selected - sw) <= bound
        for q in (2, 3, 5, 7):
            if Q % q:
                continue
            sums, counts = [0] * q, [0] * q
            for i, w in enumerate(full_weights):
                r = (M + i) % q
                sums[r] += w
                counts[r] += M + i in C
                assert abs(D * counts[r] - sums[r]) <= bound
    return C, len(pool), L, g, Q, collisions, expect_num, phases


def brute_phases(weights, D, Q, g, shift):
    """Slow independent reference for tiny phase-search instances."""
    N = len(weights)
    edges = [(i, j) for i in range(N) for j in range(i + 1, min(N, i + g + 1))
             if weights[i] and weights[j]]
    classes = [[i for i, w in enumerate(weights) if w and (shift + i) % Q == r]
               for r in range(Q)]
    chosen, done, phases = set(), set(), []
    wdict = dict(enumerate(weights))
    for r in range(Q):
        best = None
        for phase in range(D):
            candidate = candidates_for_phase(classes[r], wdict, D, phase)
            selected = chosen | candidate
            def numer(i):
                return (D if i in selected else 0) if (shift + i) % Q in done | {r} else weights[i]
            value = sum(numer(i) * numer(j) for i, j in edges)
            if best is None or value < best[0]:
                best = (value, phase, candidate)
        phases.append(best[1])
        chosen |= best[2]
        done.add(r)
    return phases


def check_phase_search():
    rnd = Random(551210)
    breakpoint_cases = 0
    for D in range(2, 19):
        for _ in range(20):
            positions = list(range(rnd.randrange(1, 9)))
            weights = {i: rnd.randrange(D + 1) for i in positions}
            exhaustive = {frozenset(candidates_for_phase(positions, weights, D, p))
                          for p in range(D)}
            compressed = {frozenset(candidates_for_phase(positions, weights, D, p))
                          for p in phase_breakpoints(positions, weights, D)}
            assert exhaustive == compressed
            breakpoint_cases += 1
    phase_cases = 0
    for _ in range(160):
        D = rnd.randrange(2, 11)
        g = rnd.randrange(1, 4)
        Q = rnd.randrange(g + 1, g + 5)
        N = rnd.randrange(1, 17)
        shift = rnd.randrange(0, 8)
        weights = [rnd.randrange(D + 1) if rnd.randrange(4) else 0 for _ in range(N)]
        actual = optimize_phases(weights, D, Q, g, shift)[3]
        expected = brute_phases(weights, D, Q, g, shift)
        assert actual == expected, (weights, D, Q, g, shift, actual, expected)
        phase_cases += 1
    print(f'phase search: {breakpoint_cases} exhaustive breakpoint cases and '
          f'{phase_cases} brute conditional minimizations passed')


def check_seeded_full_window():
    m = 16
    M, L, g, k = 1 << (m - 1), window_length(m), gap_length(m), m // 2
    start, step = M // 2 + L + 1, g + L + 1
    anchors = [start + step * i for i in range(k * L)]
    assert anchors[-1] <= 3 * M // 4 and anchors[-1] <= M - g - L
    B = {0, *anchors}
    C, n, _, _, _, collisions, _, _ = one_stage(m, B)
    assert n == k * L
    for t in range(L):
        target = 2 * M - 1 - t
        assert 2 * sum(target - b in C for b in B) == 2 * k
    assert not any(2 * M - 1 - L - b in C for b in B)
    print(f'seeded stage: m={m}, {L} consecutive targets each have '
          f'{2*k} ordered representations; next target has zero; '
          f'{collisions} candidate conflicts')


def check_iterated(max_m):
    A = {0}
    for m in range(2, max_m + 1):
        C, n, L, g, Q, collisions, _, _ = one_stage(m, A)
        A |= C
        print(f'm={m:2d} |A|={len(A):5d} anchors={n:4d}/{(m//2)*L:4d} '
              f'window={L:3d} gap={g:4d} Q={Q:4d} '
              f'candidate-conflicts={collisions}')
    return A


if __name__ == '__main__':
    check_phase_search()
    check_seeded_full_window()
    check_iterated(18)
