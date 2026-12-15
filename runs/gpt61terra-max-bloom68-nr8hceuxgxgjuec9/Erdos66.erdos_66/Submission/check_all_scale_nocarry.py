#!/usr/bin/env python3
"""Finite exact checks for the deterministic all-scale construction.

This implements the finite conditional-expectation algorithm of
AllScaleNoCarry.md on small blocks.  It is a sanity check, not an asymptotic
proof.  Only the Python standard library is required.
"""
from math import comb, factorial, isqrt


def weight_numerator(n, ell):
    # p_n = W_n / D, D=2^(3 ell).  Here 2^ell <= n < 2^(ell+1).
    D = 1 << (3 * ell)
    gamma_num = isqrt(ell) * comb(2 * ell, ell)
    z = isqrt(((1 << (2 * ell)) * ell) // (n + 1))
    return min(D, gamma_num * z)


def phase_period(m):
    t = (m + 2).bit_length() - 1
    r = max(1, t.bit_length() - 1)
    return max(2, factorial(r))


def candidates_for_phase(positions, weights, D, phase):
    S = 0
    selected = set()
    for n in positions:
        W = weights[n]
        if (S + W + phase) // D > (S + phase) // D:
            selected.add(n)
        S += W
    return selected


def phase_breakpoints(positions, weights, D):
    S, choices = 0, {0}
    for n in positions:
        W = weights[n]
        choices.add((-S) % D)
        choices.add((-S - W) % D)
        S += W
    return sorted(choices)


def assign_phases(allowed, weights, D, Q):
    # Conditional expectation scaled by D^2.  Adjacent indices have distinct
    # residues since Q >= 2, hence their unassigned phases are independent.
    allowed = sorted(allowed)
    aset = set(allowed)
    edges = [(n, n + 1) for n in allowed if n + 1 in aset]
    by_residue = [[n for n in allowed if n % Q == r] for r in range(Q)]
    chosen, assigned = set(), set()
    def conditional(selected, done):
        def probability_numerator(n):
            return (D if n in selected else 0) if n % Q in done else weights[n]
        return sum(probability_numerator(a) * probability_numerator(b) for a, b in edges)
    initial = sum(weights[a] * weights[b] for a, b in edges)
    current = initial
    for residue in range(Q):
        positions = by_residue[residue]
        best = None
        for phase in phase_breakpoints(positions, weights, D):
            candidate = candidates_for_phase(positions, weights, D, phase)
            value = conditional(chosen | candidate, assigned | {residue})
            if best is None or value < best[0]:
                best = (value, phase, candidate)
        assert best is not None and best[0] <= current
        current = best[0]
        chosen |= best[2]
        assigned.add(residue)
    collisions = sum(n + 1 in chosen for n in chosen)
    assert current == collisions * D * D and current <= initial
    return chosen, collisions, initial


def construct(max_m):
    A = {0}
    for m in range(2, max_m + 1):
        M, ell = 1 << (m - 1), m - 1
        D, Q = 1 << (3 * ell), phase_period(m)
        B = set(A)
        assert all(0 <= b < M for b in B)
        assert all(b + 1 not in B for b in B)
        k = m // 2
        assert len(B) >= k
        forced = {2 * M - 1 - b for b in sorted(B)[:k]}
        end_forbidden = {2 * M - 1 - b for b in B}
        hole_forbidden = {2 * M - 2 - b for b in B if b <= M - 2}
        assert not forced & hole_forbidden
        assert all(x + 1 not in forced for x in forced)
        assert not (M in forced and M - 1 in B)
        forbidden = set(end_forbidden) | hole_forbidden
        forbidden |= {y for x in forced for y in (x - 1, x + 1) if M <= y < 2 * M}
        if M - 1 in B:
            forbidden.add(M)
        allowed = set(range(M, 2 * M)) - forbidden
        weights = {n: weight_numerator(n, ell) for n in range(M, 2 * M)}
        candidates, collisions, expect_num = assign_phases(allowed, weights, D, Q)
        kept = {n for n in candidates if n - 1 not in candidates}
        assert len(candidates - kept) <= collisions
        C = forced | kept
        assert all(n + 1 not in C for n in C)
        assert not (M in C and M - 1 in B)
        assert 2 * sum((2 * M - 1 - b) in C for b in B) == 2 * k
        hole = int(M - 1 in B) + 2 * sum(
            (2 * M - 2 - b) in C for b in B if b <= M - 2)
        assert hole == (1 if m >= 3 else 0)
        # The discrepancy bounds are valid even for a partial block.
        included, weight_sum, forbidden_weight = 0, 0, 0
        for n in range(M, 2 * M):
            included += n in C
            weight_sum += weights[n]
            if n in forbidden:
                forbidden_weight += weights[n]
            bound = D * (k + Q + collisions) + forbidden_weight
            assert abs(D * included - weight_sum) <= bound
        A |= C
        print(f'm={m:2d} |A|={len(A):4d} r(2^m-1)={2*k:2d} '
              f'r(2^m-2)={hole} phase_period={Q} '
              f'adjacent_candidates={collisions}')
    return A


if __name__ == '__main__':
    construct(11)
