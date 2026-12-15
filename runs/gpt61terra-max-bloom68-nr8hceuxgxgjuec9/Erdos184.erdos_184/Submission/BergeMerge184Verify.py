#!/usr/bin/env python3
"""Finite edge-by-edge checks for BergeMerge184Research.md.

Only q=4,8,16 and the 21 cycle partitions of K_5 are checked. The mathematical
arguments for the infinite families are in the note, not in this program.
Uses the Python standard library only.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from math import comb


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def cycle_edges(cycle):
    assert len(cycle) >= 3 and len(set(cycle)) == len(cycle)
    result = {edge(cycle[i], cycle[(i + 1) % len(cycle)])
              for i in range(len(cycle))}
    assert len(result) == len(cycle)
    return result


def check_partition(cycles, expected):
    """Pieces of size 2 are singleton edges; longer pieces are cycles."""
    seen = set()
    for cycle in cycles:
        es = {edge(*cycle)} if len(cycle) == 2 else cycle_edges(cycle)
        assert not (seen & es)
        seen.update(es)
    assert seen == expected


def incidence_four_count(cycles):
    """Count by pairs of vertex nodes, independently of cycle-pair count."""
    common = Counter()
    for cycle in cycles:
        for pair in combinations(sorted(cycle), 2):
            common[pair] += 1
    return sum(comb(value, 2) for value in common.values())


def gf_multiply(a, b, bits):
    """Field multiplication for the three explicitly checked irreducibles."""
    modulus = {2: 0b111, 3: 0b1011, 4: 0b10011}[bits]
    q = 1 << bits
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & q:
            a ^= modulus
    assert 0 <= result < q
    return result


def quotient_hamilton_cycles(q):
    """Pair offsets 2i,2i+1 in K_(q/2,q/2)."""
    r = q // 2
    assert r % 2 == 0
    out = []
    for i in range(r // 2):
        left = 0
        cycle = []
        for _ in range(r):
            cycle += [left, r + (left + 2 * i) % r]
            left = (left - 1) % r
        assert left == 0
        out.append(tuple(cycle))
    expected = {edge(a, b) for a in range(r) for b in range(r, q)}
    check_partition(out, expected)
    return out


def base_graph_and_squares(q):
    n = q * q
    m = n // 4
    side = n // 2
    expected = {edge(x, side + y) for x in range(side) for y in range(side)}
    initial = []
    for i in range(m):
        for j in range(m):
            initial.append((2 * i, side + 2 * j,
                            2 * i + 1, side + 2 * j + 1))
    check_partition(initial, expected)
    q0 = m * m * (m - 1)
    assert incidence_four_count(initial) == q0
    # The formula for all pair intersections, not merely the Q-count.
    for a, b in combinations(initial, 2):
        assert len(set(a) & set(b)) in (0, 2)
    return expected, initial


def optimal_hamilton_cycles(q):
    n = q * q
    side = n // 2
    m = n // 4
    out = []
    for i in range(m):
        x = 0
        cycle = []
        for _ in range(side):
            cycle += [x, side + (x + 2 * i) % side]
            x = (x - 1) % side
        assert x == 0 and len(cycle) == n
        out.append(tuple(cycle))
    return out


def linear_map(z, pairs):
    out = 0
    for j in range(pairs):
        u = (z >> (2 * j)) & 1
        v = (z >> (2 * j + 1)) & 1
        out |= v << (2 * j)
        out |= (u ^ v) << (2 * j + 1)
    return out


def linear_incidence_squares(q):
    bits = q.bit_length() - 1
    assert q == 1 << bits and bits >= 2
    m = q * q // 4
    side = 2 * m
    # H=W x F_2 is encoded as (z<<1)|last_bit.
    pairs = bits - 1
    assert side == 1 << (2 * pairs + 1)
    matching = []
    for z in range(m):
        p = z << 1
        other = (linear_map(z, pairs) << 1) | 1
        matching.append((p, other, p ^ other))
    assert {a for a, b, d in matching} | {b for a, b, d in matching} == set(range(side))
    assert len({d for a, b, d in matching}) == m
    out = []
    for p, other, delta in matching:
        assert p ^ other == delta and delta & 1
        # Every coset of <delta> has a unique even representative.
        for x in range(0, side, 2):
            out.append((x, side + (x ^ p), x ^ delta,
                        side + (x ^ p ^ delta)))
    # Check no pair of vertices appears in two supports.
    used_pairs = set()
    for square in out:
        for pair in combinations(sorted(square), 2):
            assert pair not in used_pairs
            used_pairs.add(pair)
    assert len(out) == m * m and incidence_four_count(out) == 0
    return out


def polynomial_cycles(q):
    bits = q.bit_length() - 1
    assert q == 1 << bits and bits in (2, 3, 4)
    for a in range(1, q):
        assert len({gf_multiply(a, b, bits) for b in range(q)}) == q
    quotient = quotient_hamilton_cycles(q)
    half_x = q // 2
    side = q * q // 2

    def graph_vertex(x, y):
        if x < half_x:
            return x * q + y
        return side + (x - half_x) * q + y

    out = []
    for i, xorder in enumerate(quotient):
        leading = i  # pairwise distinct field elements
        for b in range(q):
            for c in range(q):
                vertices = []
                for x in xorder:
                    y = (gf_multiply(leading, gf_multiply(x, x, bits), bits)
                         ^ gf_multiply(b, x, bits) ^ c)
                    vertices.append(graph_vertex(x, y))
                out.append(tuple(vertices))
    assert len(out) == q ** 3 // 4
    supports = [set(cycle) for cycle in out]
    off_diagonal = 0
    for a, b in combinations(supports, 2):
        common = len(a & b)
        assert common <= 2
        off_diagonal += 2 * (common - 1) ** 2
    # Independent integer checks of the centered-incidence inequalities.
    n = q * q
    k = len(out)
    diagonal = sum((len(s) - 1) ** 2 for s in supports)
    trace = sum(len(s) - 1 for s in supports)
    assert trace ** 2 <= (n + 1) * (diagonal + off_diagonal)
    assert off_diagonal <= k * (k - 1)
    T = sum(comb(len(s), 2) for s in supports)
    assert 2 * T <= n * n + 2 * n * k
    assert diagonal + off_diagonal <= (n + k) ** 2
    assert trace ** 2 <= (n + 1) * (n + k) ** 2
    assert k * q >= n * n // 4 - 2 * n * q
    expected_Q = (q ** 4 * (q - 4) * (q - 1)) // 64
    assert incidence_four_count(out) == expected_Q
    q0 = (q ** 4 * (q * q - 4)) // 64
    assert expected_Q < q0
    return out


def verify_clean_merge_switch():
    """Two valid pair switches create a clean triple in the rectangle input."""
    m = 3
    side = 2 * m
    rows = [(0, 1), (2, 3), (4, 5)]
    a, b, c, d = side, side + 1, side + 2, side + 3

    def square(row, u, v):
        return (row[0], u, row[1], v)

    for row, new in ((rows[1], ((a, c), (b, d))),
                     (rows[2], ((a, d), (b, c)))):
        old_edges = cycle_edges(square(row, a, b)) | cycle_edges(square(row, c, d))
        new_edges = cycle_edges(square(row, *new[0])) | cycle_edges(square(row, *new[1]))
        assert old_edges == new_edges
    selected = [square(rows[0], a, b), square(rows[1], a, c),
                square(rows[2], b, c)]
    assert set(selected[0]) & set(selected[1]) == {a}
    assert set(selected[0]) & set(selected[2]) == {b}
    assert set(selected[1]) & set(selected[2]) == {c}
    out = []
    for bit in (0, 1):
        out.append((a, rows[0][bit], b, rows[2][bit], c, rows[1][bit]))
    assert set().union(*(cycle_edges(x) for x in selected)) == set().union(*(cycle_edges(x) for x in out))
    assert not (cycle_edges(out[0]) & cycle_edges(out[1]))


def all_cycles_k5():
    result = {}
    for length in range(3, 6):
        for subset in combinations(range(5), length):
            first = subset[0]
            for rest in permutations(subset[1:]):
                cyc = (first,) + rest
                if cyc[1] > cyc[-1]:
                    continue
                es = frozenset(cycle_edges(cyc))
                assert es not in result
                result[es] = cyc
    assert len(result) == 37
    return result


def verify_k5():
    cycles = all_cycles_k5()
    edge_list = list(combinations(range(5), 2))
    bit = {e: 1 << i for i, e in enumerate(edge_list)}
    cyc_masks = []
    for es, vertices in cycles.items():
        mask = sum(bit[e] for e in es)
        cyc_masks.append((mask, vertices))
    full = (1 << 10) - 1

    @lru_cache(None)
    def covers(mask):
        if not mask:
            return ((),)
        first = mask & -mask
        out = []
        for idx, (cmask, _) in enumerate(cyc_masks):
            if cmask & first and cmask & mask == cmask:
                for tail in covers(mask ^ cmask):
                    out.append(tuple(sorted((idx,) + tail)))
        return tuple(sorted(set(out)))

    all_partitions = covers(full)
    assert len(all_partitions) == 21
    count = Counter(map(len, all_partitions))
    assert count == {2: 6, 3: 15}
    for partition in all_partitions:
        family = [set(cyc_masks[i][1]) for i in partition]
        if len(family) == 2:
            assert all(len(x) == 5 for x in family)
        else:
            assert sorted(map(len, family)) == [3, 3, 4]
            assert sorted(len(a & b) for a, b in combinations(family, 2)) == [1, 2, 2]
        # Universal dense-output inequalities with n=5, M=10, C=k/n.
        n, M, k = 5, 10, len(family)
        overlaps = [len(a & b) for a, b in combinations(family, 2)]
        S = sum(overlaps)
        assert 2 * n * S >= M * (M - n)
        assert n * max(overlaps) * k * (k - 1) >= M * (M - n)
        high = sum(2 * n * k * k * h >= M * (M - n) for h in overlaps)
        assert 4 * n * n * high >= M * (M - n)
        # Any arbitrary two-cycle refactoring of its union still has >=2 cycles.
        for i, j in combinations(partition, 2):
            union = cyc_masks[i][0] | cyc_masks[j][0]
            assert all(len(replacement) >= 2 for replacement in covers(union))

    original = [(0, 1, 2), (0, 3, 4), (1, 3, 2, 4)]
    target = [(0, 1, 2, 3, 4), (0, 2, 4, 1, 3)]
    complete = {edge(a, b) for a, b in edge_list}
    check_partition(original, complete)
    check_partition(target, complete)

    # The u-v arcs in the two Hamilton cycles have length sets {1,4},{2,3}.
    for u, v in edge_list:
        options = []
        for cycle in target:
            positions = {x: i for i, x in enumerate(cycle)}
            distance = (positions[v] - positions[u]) % 5
            options.append({distance, 5 - distance})
        assert set(map(frozenset, options)) == {frozenset((1, 4)), frozenset((2, 3))}
        assert all(a + b != 5 for a in options[0] for b in options[1])
    return count


def main():
    verify_clean_merge_switch()
    k5_count = verify_k5()
    print(f'K5: all {sum(k5_count.values())} cycle partitions checked; counts {dict(k5_count)}')
    for q in (4, 8, 16):
        expected, original = base_graph_and_squares(q)
        opt = optimal_hamilton_cycles(q)
        linear = linear_incidence_squares(q)
        quadratic = polynomial_cycles(q)
        for family in (opt, linear, quadratic):
            check_partition(family, expected)
        m = q * q // 4
        q0 = m * m * (m - 1)
        assert len(opt) == m and all(len(c) == 4 * m for c in opt)
        assert incidence_four_count(opt) == (4 * m - 1) * q0
        assert len(linear) == m * m
        assert len(quadratic) == q ** 3 // 4
        assert len(quadratic) * (len(quadratic) - 1) >= 2 * q0
        # Replace one cycle by singleton edges to check the mixed-piece case.
        removed = cycle_edges(quadratic[0])
        mixed = quadratic[1:] + list(removed)
        check_partition(mixed, expected)
        q_mixed = incidence_four_count(mixed)
        assert q_mixed <= q0
        vertex_load = Counter(v for piece in mixed for v in piece)
        assert all(vertex_load[v] >= m for v in range(q * q))
        assert sum(vertex_load.values()) == len(expected) + len(removed)
        S = sum(comb(load, 2) for load in vertex_load.values())
        assert S >= 2 * q0
        supports = [set(piece) for piece in mixed]
        offdiag = sum((len(a & b) - 1) ** 2 for a, b in combinations(supports, 2))
        assert offdiag == comb(len(mixed), 2) - S + 2 * q_mixed
        assert offdiag <= comb(len(mixed), 2)
        diagonal = sum((len(s) - 1) ** 2 for s in supports)
        trace = sum(len(s) - 1 for s in supports)
        assert trace ** 2 <= (q * q + 1) * (diagonal + 2 * offdiag)
        assert diagonal + 2 * offdiag <= (q * q + len(mixed)) ** 2
        assert len(mixed) * q >= len(expected) - 2 * q ** 3
        # The general ordered-pair incidence theorem, for five partitions.
        n = q * q
        for family, cap in ((original, 2), (opt, n), (linear, 1),
                            (quadratic, 2), (mixed, 2)):
            load = Counter(v for piece in family for v in piece)
            assert all(load[v] >= m for v in range(n))
            s = sum(comb(load[v], 2) for v in range(n))
            k = len(family)
            assert s >= 2 * q0 and s <= cap * comb(k, 2)
            assert cap * k * (k - 1) >= n * m * (m - 1) == 4 * q0
        # Verify the count of high-overlap pairs with C=k/n exactly,
        # avoiding floating-point comparisons in the threshold.
        for family in (opt, quadratic, mixed):
            sets = [set(piece) for piece in family]
            k = len(sets)
            high = 0
            for a, b in combinations(sets, 2):
                shared = len(a & b)
                if family is mixed:
                    assert shared <= 2
                if 32 * k * k * shared >= (n - 4) * n * n:
                    high += 1
            assert 64 * high >= n * (n - 4)
        print(f'q={q}: n={q*q}, m={m}, input={len(original)}, '
              f'optimal={len(opt)}, linear={len(linear)}, '
              f'overlap<=2={len(quadratic)}, Q0={q0}, '
              f'Qpoly={incidence_four_count(quadratic)}')
    print('All finite checks passed.')


if __name__ == '__main__':
    main()
