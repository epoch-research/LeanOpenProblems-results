#!/usr/bin/env python3
"""Exact finite certificates for GlobalExchange184Research.md.

All cycle lists are checked edge by edge.  The infinite claims are proved in
that note; finite computations do not replace those proofs.  This file uses
only the Python standard library plus the existing local ring-gadget helper.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd
from random import Random

import Amplification184Verify as ringdata
from MatroidCutSwitchVerify import all_simple_cycles


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def cycle_edges(c):
    assert len(c) >= 3 and len(c) == len(set(c)), c
    es = {edge(c[i], c[(i + 1) % len(c)]) for i in range(len(c))}
    assert len(es) == len(c)
    return es


def paths_edges(c):
    return {edge(u, v) for u, v in zip(c, c[1:])}


def check_cycles(ground, cs):
    counts = Counter(e for c in cs for e in cycle_edges(c))
    assert counts == {e: 1 for e in ground}, (len(counts), len(ground))


def gf2_rank(xs):
    pivot = {}
    for x in xs:
        while x:
            i = x.bit_length() - 1
            if i not in pivot:
                pivot[i] = x
                break
            x ^= pivot[i]
    return len(pivot)


def det(a):
    a = [[Fraction(x) for x in row] for row in a]
    n = len(a)
    assert all(len(row) == n for row in a)
    out = Fraction(1)
    for i in range(n):
        j = next((j for j in range(i, n) if a[j][i]), None)
        if j is None:
            return 0
        if i != j:
            a[i], a[j] = a[j], a[i]
            out = -out
        x = a[i][i]
        out *= x
        for j in range(i + 1, n):
            q = a[j][i] / x
            for l in range(i, n):
                a[j][l] -= q * a[i][l]
    return out


def membership(ground, cs):
    sets = [cycle_edges(c) for c in cs]
    assert all(s <= ground for s in sets)
    patterns = defaultdict(list)
    for e in ground:
        ids = tuple(i for i, s in enumerate(sets) if e in s)
        patterns[ids].append(e)
    return sets, patterns


def verify_half_support(ground, cs, desired_pair_counts):
    """Four Hamilton columns, every pair occurs, determinant and discrepancy."""
    assert len(cs) == 4
    sets, patterns = membership(ground, cs)
    want = {tuple(x): v for x, v in desired_pair_counts.items()}
    assert {p: len(es) for p, es in patterns.items()} == want
    assert set(want) == set(combinations(range(4), 2))
    assert Counter(e for s in sets for e in s) == {e: 2 for e in ground}
    rows = [tuple(int(i in pair) for i in range(4))
            for pair in ((0, 1), (0, 2), (1, 2), (0, 3))]
    assert abs(det(rows)) == 2
    idx = {e: i for i, e in enumerate(sorted(ground))}
    cols = [sum(1 << idx[e] for e in s) for s in sets]
    full = (1 << len(ground)) - 1
    assert gf2_rank(cols) == 3
    assert gf2_rank(cols + [full]) == 4
    costs = []
    signed_hamming_costs = []
    parity_costs = []
    for z in product(range(-2, 4), repeat=4):
        costs.append(sum(w * abs(z[i] + z[j] - 1)
                         for (i, j), w in want.items()))
        signed_hamming_costs.append(sum(w for (i, j), w in want.items()
                                        if z[i] + z[j] != 1))
    for z in product((0, 1), repeat=4):
        parity_costs.append(sum(w for (i, j), w in want.items()
                                if ((z[i] + z[j]) & 1) != 1))
    # This check only tests finitely many z; the triangle-counting argument in
    # the note proves the stated minimum for *all* integers.
    target = 2 * min(want.values())
    assert min(costs) == min(signed_hamming_costs) == min(parity_costs) == target
    return sets, patterns, target


def lift_cycle(base, volt, m):
    """Lift an ordered base cycle; caller arranges voltage +/-1 mod m."""
    assert m >= 1
    x = 0
    path = [(base[0], x)]
    for repeat in range(m):
        for i, u in enumerate(base):
            v = base[(i + 1) % len(base)]
            d = volt[edge(u, v)]
            x = (x + (d if u < v else -d)) % m
            w = (v, x)
            if repeat == m - 1 and i == len(base) - 1:
                assert w == path[0]
            else:
                path.append(w)
    assert len(path) == len(base) * m and len(set(path)) == len(path)
    return path


def lift_edges(base_edges, volt, m):
    return {edge((u, x), (v, (x + volt[(u, v)]) % m))
            for (u, v) in base_edges for x in range(m)}


# ---------------------------------------------------------------------------
# Exhaust the four-column structural lemma on all 4-regular graphs to order 7.


def all_hamilton_edge_sets(n, edges):
    adj = {v: {w for e in edges if v in e for w in e if w != v} for v in range(n)}
    out = []
    def visit(path, seen):
        v = path[-1]
        if len(path) == n:
            if 0 in adj[v] and path[1] < v:
                out.append(cycle_edges(path))
            return
        for w in sorted(adj[v]):
            if w not in seen:
                visit(path + [w], seen | {w})
    visit([0], {0})
    return out


def unique_rational_solution(rows, indices):
    """Solve A_I x = 1 when the selected columns are linearly independent."""
    n = len(indices)
    matrix = [[Fraction(row[i]) for i in indices] + [Fraction(1)] for row in rows]
    pivots, line = [], 0
    for col in range(n):
        j = next((j for j in range(line, len(matrix)) if matrix[j][col]), None)
        if j is None:
            continue
        matrix[line], matrix[j] = matrix[j], matrix[line]
        d = matrix[line][col]
        matrix[line] = [v/d for v in matrix[line]]
        for j in range(len(matrix)):
            if j != line and matrix[j][col]:
                d = matrix[j][col]
                matrix[j] = [a-d*b for a, b in zip(matrix[j], matrix[line])]
        pivots.append(col)
        line += 1
    if any(not any(row[:n]) and row[n] for row in matrix):
        return None
    if len(pivots) < n:
        return None  # Such columns cannot be a vertex support.
    x = [Fraction(0)] * n
    for i, col in enumerate(pivots):
        x[col] = matrix[i][n]
    return x


def positive_fractional_support(ground, cs):
    """Exact feasibility: average all vertices of the bounded support polytope."""
    s = len(cs)
    rows = sorted({tuple(int(e in c) for c in cs) for e in ground})
    covered = set()
    for mask in range(1, 1 << s):
        ix = [i for i in range(s) if (mask >> i) & 1]
        x = unique_rational_solution(rows, ix)
        if x is not None and all(a >= 0 for a in x):
            covered.update(i for i, a in zip(ix, x) if a > 0)
    return len(covered) == s


def verify_minimal_support_classification():
    def complement(n, excluded):
        return set(combinations(range(n), 2)) - set(excluded)
    c7 = {edge(i, (i+1) % 7) for i in range(7)}
    c3c4 = {edge(i, (i+1) % 3) for i in range(3)} | {
        edge(3+i, 3+(i+1) % 4) for i in range(4)}
    graphs = [(5, complement(5, ())),
              (6, complement(6, ((0,1), (2,3), (4,5)))),
              (7, complement(7, c7)), (7, complement(7, c3c4))]
    feasible = Counter()
    checked = 0
    for n, es in graphs:
        assert all(sum(v in e for e in es) == 4 for v in range(n))
        hams = all_hamilton_edge_sets(n, es)
        for s in (1, 2, 3, 4):
            for cs in combinations(hams, s):
                checked += 1
                if not positive_fractional_support(es, cs):
                    continue
                feasible[s] += 1
                complementary = any(not (a & b) for a, b in combinations(cs, 2))
                if s <= 3:
                    assert s == 2 and complementary
                elif not complementary:
                    rows = Counter(tuple(i for i, c in enumerate(cs) if e in c) for e in es)
                    assert set(rows) == set(combinations(range(4), 2))
                    assert all(x == 2 for x in map(len, rows))
    print(f'Minimal support: {checked} supports on the 4 connected 4-regular '
          f'graphs through order 7; exact positive-feasibility counts {dict(feasible)}.')


# ---------------------------------------------------------------------------
# A half-integral optimal BFS with quadratic distance from its integer span.

OCT_CS = [
    (0, 2, 1, 4, 3, 5),
    (0, 2, 5, 1, 3, 4),
    (0, 3, 1, 4, 2, 5),
    (0, 3, 5, 1, 2, 4),
]
OCT_D = (0, 4, 2, 5, 1, 3)
OCT_E = {edge(u, v) for u in range(6) for v in range(u + 1, 6)
         if u // 2 != v // 2}
B = {e: (1 if e in {(3, 4), (3, 5)} else -1) for e in OCT_E}
C = {e: int(e in {(0, 2), (0, 3)}) for e in OCT_E}


def flux(base, vals):
    s = 0
    for u, v in zip(base, base[1:] + base[:1]):
        s += vals[edge(u, v)] * (1 if u < v else -1)
    return s


def verify_octahedral_lifts():
    assert len(OCT_E) == 12
    verify_half_support(OCT_E, OCT_CS, {x: 2 for x in combinations(range(4), 2)})
    check_cycles(OCT_E, [OCT_CS[0], OCT_D])
    assert all(flux(c, B) == 0 and abs(flux(c, C)) == 1
               for c in OCT_CS + [OCT_D])
    for m in list(range(1, 13)) + [16, 21, 30]:
        full, support, output = set(), [], []
        for t in range(m):
            volt = {e: (B[e] * t + C[e]) % m for e in OCT_E}
            es = lift_edges(OCT_E, volt, m)
            assert len(es) == 12 * m and not (es & full)
            full.update(es)
            cs = [lift_cycle(c, volt, m) for c in OCT_CS]
            d = lift_cycle(OCT_D, volt, m)
            assert all(len(c) == 6 * m for c in cs + [d])
            cols, _, err = verify_half_support(
                es, cs, {x: 2 * m for x in combinations(range(4), 2)})
            assert err == 4 * m
            assert all(cols[i] & cols[j] for i, j in combinations(range(4), 2))
            check_cycles(es, [cs[0], d])
            d_edges = cycle_edges(d)
            for e in es:
                assert 2 * int(e in d_edges) == (
                    -int(e in cols[0]) + sum(int(e in cols[i]) for i in (1, 2, 3)))
            # D is outside the binary span of the original support.
            idx = {e: i for i, e in enumerate(sorted(es))}
            vec = [sum(1 << idx[e] for e in s) for s in cols]
            dv = sum(1 << idx[e] for e in d_edges)
            assert gf2_rank(vec + [dv]) == 4
            support.extend(cs)
            output += [cs[0], d]
        expected = {edge((u, x), (v, y)) for (u, v) in OCT_E
                    for x in range(m) for y in range(m)}
        assert full == expected and len(full) == 12 * m * m
        assert len(support) == 4 * m and len(output) == 2 * m
        assert Counter(e for c in support for e in cycle_edges(c)) == {e: 2 for e in full}
        check_cycles(full, output)
        assert sum(len(c) for c in output) == 12 * m * m
    print('Octahedral blow-ups: checked m=1..12,16,21,30; four-Hamilton local '
          'BFS, quadratic signed/XOR distance and support-only packing, '
          'and 2m Hamilton partition.')


# ---------------------------------------------------------------------------
# Existing Petersen ring, with a new four-cycle support.

RING_PATH_INDEX = (0, 2, 5, 6)


def ring_cycles(k):
    return [tuple(14 * i + (v - 1) for i in range(k) for v in ringdata.PATHS[j])
            for j in RING_PATH_INDEX]


def ring_partition(k):
    q = tuple(14 * i + (v - 1) for i in range(k) for v in ringdata.Q0)
    triangles = [tuple(14 * i + (v - 1) for v in ringdata.TRIANGLE)
                 for i in range(k)]
    return [ring_cycles(k)[0], q] + triangles


def verify_ring_support():
    # The old verifier exhausts the 160 and 52 Hamilton circuits needed for
    # the finite Petersen and port facts used in the paper proof of tau(R_k).
    ringdata.verify_gadget()
    for k in (3, 4, 5, 6, 7, 10, 15):
        vs, es = ringdata.ring(k)
        cs = ring_cycles(k)
        assert all(set(c) == vs for c in cs)
        counts = {x: (4 if x in ((0, 1), (2, 3)) else 5) * k
                  for x in combinations(range(4), 2)}
        cols, _, err = verify_half_support(es, cs, counts)
        assert err == 8 * k
        out = ring_partition(k)
        assert len(out) == k + 2
        check_cycles(es, out)
        d = set().union(*(cycle_edges(c) for c in out[1:]))
        assert d == es - cols[0]
        for e in es:
            assert 2 * int(e in d) == (
                -int(e in cols[0]) + sum(int(e in cols[i]) for i in (1, 2, 3)))
    print('Ring: checked four half-Hamilton cycles for all listed even/odd k, '
          'membership K4, exact 8k support discrepancy, and k+2 cycles.')


def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, int(p**0.5) + 1))


def verify_ring_overlay(k, p):
    assert k >= 3 and p >= 5 and is_prime(p)
    vs, es = ringdata.ring(k)
    n = len(vs)
    color = ringdata.ring_four_coloring(k)
    assert len(color) == n and all(color[u] != color[v] for u, v in es)
    # The two ring connectors at the last interface point from right to left.
    special = {edge(14 * (k - 1) + (ringdata.RIGHT[j] - 1),
                    ringdata.LEFT[j] - 1) for j in (0, 1)}
    assert special <= es
    base_cycles = ring_cycles(k)
    global_edges, global_support = set(), []
    _, unwound_edges = ringdata.ring(k * p)
    pair_counts = {x: (4 if x in ((0, 1), (2, 3)) else 5) * k * p
                   for x in combinations(range(4), 2)}
    for t in range(p):
        volt = {(u, v): ((-int((u, v) in special)) +
                         t * (color[v] - color[u])) % p
                for u, v in es}
        lifted = lift_edges(es, volt, p)
        assert len(lifted) == len(es) * p and not (global_edges & lifted)
        global_edges.update(lifted)
        support = [lift_cycle(c, volt, p) for c in base_cycles]
        assert all(len(c) == n * p for c in support)
        support_sets, _, err = verify_half_support(lifted, support, pair_counts)
        assert all(support_sets[i] & support_sets[j]
                   for i, j in combinations(range(4), 2))
        assert err == 8 * k * p
        global_support.extend(support)
        # Undo the gradient t*color and unwind one special connector interface.
        def unwind(w):
            v, y = w
            x = (y - t * color[v]) % p
            block, local = divmod(v, 14)
            return 14 * (k * x + block) + local
        reconstructed = {edge(unwind(u), unwind(v)) for u, v in lifted}
        assert reconstructed == unwound_edges
    expected = {edge((u, x), (v, y)) for (u, v) in es
                for x in range(p) for y in range(p)}
    assert global_edges == expected and len(expected) == 28 * k * p * p
    assert Counter(e for c in global_support for e in cycle_edges(c)) == {
        e: 2 for e in global_edges}
    # Globally mix the lift-copies by factoring every K_{p,p} independently;
    # leave offset 0 and decompose those p copies of the original ring.
    out = []
    for u, v in es:
        for a in range(1, p, 2):
            x, path = 0, []
            for _ in range(p):
                path += [(u, x), (v, (x + a) % p)]
                x = (x - 1) % p
            assert x == 0
            out.append(path)
    for x in range(p):
        out.extend([[(v, x) for v in c] for c in ring_partition(k)])
    assert len(out) == 14 * k * (p - 1) + p * (k + 2)
    check_cycles(global_edges, out)
    # Finite instantiation of the all-integer formula 8*k*p^2.
    assert p * (2 * min(pair_counts.values())) == 8 * k * p * p
    print(f'Ring overlay k={k}, p={p}: n={n*p}, m={len(global_edges)}, '
          f'LP=2p={2*p}, support distance={8*k*p*p}, '
          f'{len(out)} verified global cycles; isolated cost={p*(k*p+2)}.')


# ---------------------------------------------------------------------------
# Global cyclic successor exchange on whole matching factors.


def original_offset_edges(m, offsets):
    t = len(offsets)
    ell = len(offsets[0])
    assert m >= 1 and ell >= 3 and all(len(x) == ell for x in offsets)
    for j in range(ell):
        assert len({row[j] % m for row in offsets}) == t
    assert all(sum(row) % m == 0 for row in offsets)
    return {edge((j, x), ((j + 1) % ell, (x + row[j]) % m))
            for row in offsets for j in range(ell) for x in range(m)}


def successor_partition(m, offsets, j0=0):
    t, ell = len(offsets), len(offsets[0])
    assert t >= 1 and 0 <= j0 < ell
    ground = original_offset_edges(m, offsets)
    order = sorted(range(t), key=lambda i: offsets[i][j0] % m)
    nxt = {order[i]: order[(i + 1) % t] for i in range(t)}
    gaps = [((offsets[nxt[i]][j0] - offsets[i][j0]) % m) or m
            for i in order]
    assert sum(gaps) == m
    out, per_factor = [], []
    for i in range(t):
        shift = list(offsets[i])
        shift[j0] = offsets[nxt[i]][j0]
        remaining = set(range(m))
        these = []
        while remaining:
            x = min(remaining)
            start, cur, path = x, x, []
            while True:
                assert cur in remaining
                remaining.remove(cur)
                for j in range(ell):
                    path.append((j, cur))
                    cur = (cur + shift[j]) % m
                if cur == start:
                    break
            these.append(path)
        d = (offsets[nxt[i]][j0] - offsets[i][j0]) % m
        assert len(these) == gcd(m, d)
        assert all(len(c) == ell * m // gcd(m, d) for c in these)
        per_factor.append(len(these))
        out.extend(these)
    assert len(out) <= m
    check_cycles(ground, out)
    return ground, out, per_factor


def verify_successor():
    checked = 0
    for m in range(1, 11):
        for r in range(1, m + 1):
            for A in combinations(range(m), r):
                # A,A,-2A is valid iff 2A has no collisions.
                if len({2 * a % m for a in A}) == r:
                    offsets = [(a, a, -2 * a) for a in A]
                    _, cycles, _ = successor_partition(m, offsets, j0=1)
                    if is_prime(m) and r > 1:
                        assert len(cycles) == r
                        assert all(len(c) == 3 * m for c in cycles)
                    checked += 1
                # This four-layer zero-sum family works for all A and m.
                offsets4 = [(a, -a, a, -a) for a in A]
                successor_partition(m, offsets4, j0=2)
                checked += 1
    rng = Random(184)
    for _ in range(500):
        m = rng.randrange(3, 19)
        ell = rng.randrange(3, 7)
        t = rng.randrange(1, min(m, 7) + 1)
        # Rejection sampling verifies irregular offset tables as well.
        for attempt in range(300):
            cols = [rng.sample(range(m), t) for _ in range(ell - 1)]
            last = [(-sum(cols[j][i] for j in range(ell - 1))) % m for i in range(t)]
            if len(set(last)) == t:
                offsets = [tuple(cols[j][i] for j in range(ell - 1)) + (last[i],)
                           for i in range(t)]
                successor_partition(m, offsets, j0=rng.randrange(ell))
                checked += 1
                break
    print(f'Cyclic successor: checked {checked} actual edge partitions, '
          'including composite moduli and irregular zero-sum tables.')


def verify_frozen_global():
    m, A = 11, (0, 1, 3, 4)
    offsets = [(a, a, -2 * a) for a in A]
    ground, new_cycles, _ = successor_partition(m, offsets, j0=1)
    assert len(new_cycles) == len(A) and all(len(c) == 3 * m for c in new_cycles)
    triangles = []
    for a in A:
        for x in range(m):
            triangles.append(((0, x), (1, (x+a) % m), (2, (x+2*a) % m)))
    check_cycles(ground, triangles)
    assert len(triangles) == 44
    tested = 0
    for r in (1, 2, 3):
        for sub in combinations(triangles, r):
            edges = set().union(*(cycle_edges(c) for c in sub))
            verts = {v for e in edges for v in e}
            seen = {frozenset(cycle_edges(c)) for c in all_simple_cycles(verts, edges)}
            assert seen == {frozenset(cycle_edges(c)) for c in sub}
            tested += 1
    # Each output Hamilton cycle uses edges of 11 triangles at two slopes.
    for c in new_cycles:
        ce = cycle_edges(c)
        assert sum(bool(ce & cycle_edges(old)) for old in triangles) == 22
    print(f'Frozen p=11 example: exhausted {tested} subfamilies of <=3 '
          'triangles; one global exchange changes 44 triangles to 4 Hamilton cycles.')


# ---------------------------------------------------------------------------
# Whole-matching refactorization trap for elementary binary groups.


def binary_L(a, r):
    """The invertible map (u,v) -> (v,u+v) in each binary coordinate pair."""
    b = 0
    for j in range(r):
        u, v = (a >> (2*j)) & 1, (a >> (2*j+1)) & 1
        b |= v << (2*j)
        b |= (u ^ v) << (2*j+1)
    return b


def layered_factor_cycles(m, offsets, binary):
    """Materialize the components of one layered translation factor."""
    seen, out = set(), []
    for start in range(m):
        if start in seen:
            continue
        cur, path = start, []
        while cur not in seen:
            seen.add(cur)
            for j, a in enumerate(offsets):
                path.append((j, cur))
                cur = (cur ^ a) if binary else (cur + a) % m
        assert cur == start
        out.append(path)
    assert len(seen) == m
    return out


def complete_tripartite_edges(m):
    return {edge((j, x), ((j+1) % 3, y))
            for j in range(3) for x in range(m) for y in range(m)}


def binary_layer_refactoring(m, L, perm1, perm2):
    """Fix the first layer by factor relabelling and permute the other two."""
    assert sorted(perm1) == sorted(perm2) == list(range(m))
    out, zero_factors = [], 0
    for i in range(m):
        row = (i, L[perm1[i]], perm2[i] ^ L[perm2[i]])
        shift = row[0] ^ row[1] ^ row[2]
        cs = layered_factor_cycles(m, row, binary=True)
        if shift == 0:
            zero_factors += 1
            assert len(cs) == m and all(len(c) == 3 for c in cs)
        else:
            assert len(cs) == m//2 and all(len(c) == 6 for c in cs)
        out.extend(cs)
    assert len(out) == m*(m+zero_factors)//2
    return out


def verify_binary_whole_matching_barrier():
    # For m=4, exhaust all factor refactorings after first-layer relabelling.
    m, r = 4, 1
    ground = complete_tripartite_edges(m)
    L = [binary_L(a, r) for a in range(m)]
    hist = Counter()
    ps = list(permutations(range(m)))
    for p, q in product(ps, repeat=2):
        out = binary_layer_refactoring(m, L, p, q)
        check_cycles(ground, out)
        hist[len(out)] += 1
    assert hist == {8: 168, 10: 256, 12: 144, 16: 8}

    rng = Random(184184)
    for r in range(1, 5):
        m = 4**r
        ground = complete_tripartite_edges(m)
        assert len(ground) == 3*m*m
        L = [binary_L(a, r) for a in range(m)]
        assert len(set(L)) == len({a ^ L[a] for a in range(m)}) == m

        # Original m factors, m triangles each.
        old = [c for a in range(m)
               for c in layered_factor_cycles(m, (a, L[a], a ^ L[a]), True)]
        assert len(old) == m*m and all(len(c) == 3 for c in old)
        check_cycles(ground, old)
        del old

        # Shift the first layer by one nonzero binary element; every new
        # factor has monodromy 1 and consists of exactly m/2 six-cycles.
        shifted = [c for a in range(m)
                   for c in layered_factor_cycles(m, (a ^ 1, L[a], a ^ L[a]), True)]
        assert len(shifted) == m*m//2 and all(len(c) == 6 for c in shifted)
        check_cycles(ground, shifted)
        del shifted

        # Materialize additional arbitrary permutations of whole matchings.
        for _ in range(4 if m <= 64 else 1):
            p, q = rng.sample(range(m), m), rng.sample(range(m), m)
            out = binary_layer_refactoring(m, L, p, q)
            assert len(out) >= m*m//2
            check_cycles(ground, out)

        # Change the matching system: use cyclic rather than binary shifts.
        # Every row has odd total shift, so it is a Hamilton cycle.
        sigma = [(i ^ 1) if i < m//2 else i for i in range(m)]
        rho = [2*i if i < m//2 else 2*(i-m//2)+1 for i in range(m)]
        assert sorted(sigma) == sorted(rho) == list(range(m))
        new = []
        for i in range(m):
            assert gcd(m, i + sigma[i] + rho[i]) == 1
            cs = layered_factor_cycles(m, (i, sigma[i], rho[i]), False)
            assert len(cs) == 1 and len(cs[0]) == 3*m
            new.extend(cs)
        assert len(new) == m
        check_cycles(ground, new)
        # In particular cyclic shift 1 is not a whole binary matching.
        assert len({x ^ ((x+1) % m) for x in range(m)}) > 1
    print('Binary matching trap: exhausted 576 whole-matching refactorings at '
          'm=4; checked actual triangle, hexagon, random-refactoring and '
          'optimal Hamilton partitions for m=4,16,64,256.')


# ---------------------------------------------------------------------------
# Circular pairings on cyclic bipartite orbit pairs and an optimality trap.


def bi_pair_cycle(m, a, b):
    g, count = gcd(m, a-b), 0
    used = set()
    out = []
    for start in range(m):
        if start in used:
            continue
        x, path = start, []
        while x not in used:
            used.add(x)
            path.extend(((0, x), (1, (x+a) % m)))
            x = (x + a - b) % m
        assert x == start
        out.append(path)
        count += 1
    assert count == g and all(len(c) >= 4 for c in out)
    return out


def bi_edges(m, S):
    return {edge((0, x), (1, (x+a) % m)) for x in range(m) for a in S}


def adjacent_pairing(m, S):
    S = sorted(S)
    assert len(S) % 2 == 0 and len(S) >= 2
    t = len(S)
    gaps = [(S[(i+1) % t] - S[i]) % m for i in range(t)]
    assert sum(gaps) == m
    choices = []
    for z in (0, 1):
        indices = [(i % t, (i+1) % t) for i in range(z, t+z, 2)]
        out = [c for i, j in indices for c in bi_pair_cycle(m, S[i], S[j])]
        assert len(out) <= sum(gaps[i] for i, _ in indices)
        choices.append(out)
    out = min(choices, key=len)
    assert len(out) <= m // 2
    check_cycles(bi_edges(m, S), out)
    return out


def verify_adjacent_trap():
    checks = 0
    for m in range(2, 11):
        for t in range(2, m + 1, 2):
            for S in combinations(range(m), t):
                adjacent_pairing(m, S)
                checks += 1
    m, S = 10, (0, 1, 3, 8)
    chosen = adjacent_pairing(m, S)
    assert len(chosen) == 4
    better = bi_pair_cycle(m, 0, 3) + bi_pair_cycle(m, 1, 8)
    assert len(better) == 2 and all(len(c) == 20 for c in better)
    check_cycles(bi_edges(m, S), better)
    print(f'Adjacent bipartite pairing: checked {checks} finite sets; '
          'm=10 S={0,1,3,8} gives 4 versus the optimal 2 Hamilton cycles.')


def two_hamiltons_4circulant(n, a, b):
    """An exponential finite checker, NOT a proof of the cited BFM theorem."""
    assert gcd(n, a, b) == 1
    steps = {a % n, (-a) % n, b % n, (-b) % n}
    assert len(steps) == 4 and 0 not in steps
    es = {edge(x, (x+d) % n) for x in range(n) for d in steps}
    adj = {x: {y for y in range(n) if y != x and edge(x, y) in es} for x in range(n)}
    def complement_cycle(path):
        c = cycle_edges(path)
        rest = es - c
        nb = {x: [] for x in range(n)}
        for x, y in rest:
            nb[x].append(y); nb[y].append(x)
        if any(len(nb[x]) != 2 for x in range(n)):
            return None
        other, prev, v = [0], -1, 0
        while True:
            w = nb[v][0] if nb[v][0] != prev else nb[v][1]
            if w == 0:
                return other if len(other) == n else None
            if w in other:
                return None
            other.append(w); prev, v = v, w
    def dfs(path, seen):
        v = path[-1]
        if len(path) == n:
            if 0 not in adj[v]:
                return None
            other = complement_cycle(path)
            return (path, other) if other is not None else None
        for w in sorted(adj[v]):
            if not (seen >> w) & 1:
                found = dfs(path + [w], seen | (1 << w))
                if found is not None:
                    return found
        return None
    result = dfs([0], 1)
    assert result is not None, (n, a, b)
    check_cycles(es, result)
    return result


def verify_small_circulant_materialization():
    checked = groups = 0
    for n in range(3, 13):
        directions = range(1, (n+1)//2)
        for r in range(1, len(directions) + 1):
            for D in combinations(directions, r):
                S = sorted(set(D) | {(-d) % n for d in D})
                z = len(S)
                options = []
                for off in (0, 1):
                    matching = [frozenset((S[i % z], S[(i+1) % z]))
                                for i in range(off, z+off, 2)]
                    options.append((sum(gcd(n, *tuple(pair)) for pair in matching), matching))
                cost, matching = min(options, key=lambda x: x[0])
                out, seen = [], set()
                for pair in matching:
                    if pair in seen:
                        continue
                    seen.add(pair)
                    a, b = sorted(pair)
                    opposite = frozenset(((-a) % n, (-b) % n))
                    assert opposite in matching
                    if pair == opposite:
                        g = gcd(n, a)
                        for root in range(g):
                            out.append([(root + j*a) % n for j in range(n//g)])
                    else:
                        seen.add(opposite)
                        g = gcd(n, a, b)
                        cs = two_hamiltons_4circulant(n//g, a//g, b//g)
                        for root in range(g):
                            out.extend([[root + g*x for x in c] for c in cs])
                        groups += 1
                edges = {edge(x, (x+s) % n) for x in range(n) for s in S}
                check_cycles(edges, out)
                assert len(out) == cost <= (n-1)//2
                checked += 1
    print(f'Circulant materialization: {checked} complete partitions through n=12, '
          f'{groups} independently solved 4-regular groups.')


def verify_circulant_arithmetic():
    # This verifies the combinatorial accounting for the circulant theorem,
    # not the cited external 4-regular Cayley Hamilton-decomposition theorem.
    checked = 0
    for m in range(3, 23):
        directions = range(1, (m+1)//2)
        for r in range(1, len(directions) + 1):
            for D in combinations(directions, r):
                S = sorted(set(D) | {(-d) % m for d in D})
                n = len(S)
                assert n == 2 * len(D)
                gaps = [(S[(i+1) % n] - S[i]) % m for i in range(n)]
                assert sum(gaps) == m
                costs = []
                for z in (0, 1):
                    M = [(S[i % n], S[(i+1) % n]) for i in range(z, n+z, 2)]
                    assert {frozenset(((-a) % m, (-b) % m)) for a, b in M} == {
                        frozenset((a, b)) for a, b in M}
                    cost = sum(gcd(m, a, b) for a, b in M)
                    assert cost <= sum(gaps[i % n] for i in range(z, n+z, 2))
                    costs.append(cost)
                assert min(costs) <= (m-1)//2
                checked += 1
    print(f'Circulant matching arithmetic: checked {checked} symmetric sets '
          'through m=22, including the strict Haj\u00f3s count.')


def main():
    verify_minimal_support_classification()
    verify_octahedral_lifts()
    verify_ring_support()
    for k, p in ((3, 5), (3, 7), (4, 5), (5, 7), (3, 11), (3, 17), (3, 31)):
        verify_ring_overlay(k, p)
    verify_successor()
    verify_frozen_global()
    verify_binary_whole_matching_barrier()
    verify_adjacent_trap()
    verify_small_circulant_materialization()
    verify_circulant_arithmetic()
    print('All finite certificates passed.')


if __name__ == '__main__':
    main()
