#!/usr/bin/env python3
"""Exact, optimizer-free checks for HeavyResolution184ResearchManyCuts.md.

Finite calculations are falsification aids; the note contains the general
proof and explicitly cites the colored-detachment theorem used for rounding.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import lcm
import random


def e(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def solve(A, b):
    n = len(b)
    z = [[F(x) for x in row] + [F(v)] for row, v in zip(A, b)]
    for i in range(n):
        pivot = next(j for j in range(i, n) if z[j][i])
        z[i], z[pivot] = z[pivot], z[i]
        q = z[i][i]
        z[i] = [v / q for v in z[i]]
        for j in range(n):
            if i != j:
                q = z[j][i]
                z[j] = [x - q * y for x, y in zip(z[j], z[i])]
    return [row[-1] for row in z]


def correction(large, small, a, b, h):
    """Exact 3-orbit reduction of M z = v; verify all pair equations."""
    r = large + small
    sizes = [a] * large + [b] * small
    pairs = list(combinations(range(r), 2))
    types = [[], [], []]
    for i, j in pairs:
        types[0 if j < large else (2 if i >= large else 1)].append((i, j))
    assert all(types)
    reps = [v[0] for v in types]
    V = [0] * 3
    M = [[0] * 3 for _ in range(3)]
    data = []
    bad = 0
    for mask in range(1 << r):
        x = [1 if (mask >> i) & 1 else -1 for i in range(r)]
        if abs(sum(si * xi for si, xi in zip(sizes, x))) > h:
            bad += 1
            continue
        u, v = sum(x[:large]), sum(x[large:])
        t = [(u * u - large) // 2, u * v, (v * v - small) // 2]
        assert t == [sum(x[i] * x[j] for i, j in g) for g in types]
        q = [x[i] * x[j] for i, j in reps]
        for i in range(3):
            V[i] += q[i]
            for j in range(3):
                M[i][j] += q[i] * t[j]
        data.append((mask, x, t))
    z = solve(M, V)
    for i in range(3):
        assert sum(F(M[i][j]) * z[j] for j in range(3)) == V[i]
    den = lcm(*(v.denominator for v in z))
    nz = [int(-v * den) for v in z]
    records = []
    pair_sum = dict.fromkeys(pairs, 0)
    for mask, x, t in data:
        w = den + sum(c * v for c, v in zip(nz, t))
        assert w > 0
        records.append((mask, w))
        for i, j in pairs:
            pair_sum[i, j] += w * x[i] * x[j]
    assert all(v == 0 for v in pair_sum.values())
    total = sum(w for _, w in records)
    delta = F(bad, 1 << r)
    return sizes, records, z, den, total, delta


def cut_cycle_partition(sizes, records, theta, full):
    """Mix genuine translated alternating cycles, verifying every edge load.

    For the large case full=False, materialize selected cuts only.  For
    full=True, materialize all good cuts up to global sign, with a common
    integer denominator; no aggregate-only inference is used for the loads.
    """
    n = sum(sizes)
    r = len(sizes)
    parts = []
    start = 0
    for size in sizes:
        parts.append(list(range(start, start + size)))
        start += size
    part_of = [i for i, p in enumerate(parts) for _ in p]
    cross = {e(u, v) for u, v in combinations(range(n), 2)
             if part_of[u] != part_of[v]}
    wt = dict(records)
    allmask = (1 << r) - 1
    assert all(wt[allmask ^ mask] == w for mask, w in records)
    reps = [(mask, w) for mask, w in records if mask & 1]
    assert 2 * len(reps) == len(records)
    cutdata = []
    for mask, w in reps:
        side0 = [v for i, p in enumerate(parts) if not ((mask >> i) & 1) for v in p]
        side1 = [v for i, p in enumerate(parts) if (mask >> i) & 1 for v in p]
        A, B = (side0, side1) if len(side0) <= len(side1) else (side1, side0)
        t, q = len(A), len(B)
        assert 2 <= t <= q and len(A) + len(B) == n
        assert F(2 * t, n - 1) >= theta
        cutdata.append((mask, w, A, B))
    # Exact pair marginals in the reweighted sign distribution.
    W = sum(w for _, w in records)
    for i, j in combinations(range(r), 2):
        separated = sum(w for mask, w in records if ((mask >> i) ^ (mask >> j)) & 1)
        assert 2 * separated == W
    if not full:
        # Explicitly materialize cycles for three different smaller-side sizes.
        ts = sorted({len(A) for _, _, A, _ in cutdata})
        chosen = {ts[0], ts[len(ts) // 2], ts[-1]}
        selected = []
        for t in chosen:
            selected.append(next(item for item in cutdata if len(item[2]) == t))
        count = 0
        for _, _, A, B in selected:
            t, q = len(A), len(B)
            loads = Counter()
            for ia in range(t):
                for jb in range(q):
                    C = [v for k in range(t) for v in (A[(ia + k) % t], B[(jb + k) % q])]
                    assert len(C) == len(set(C)) == 2 * t
                    for k in range(2 * t):
                        loads[e(C[k], C[(k + 1) % (2 * t)])] += 1
                    count += 1
            expected = {e(u, v) for u in A for v in B}
            assert set(loads) == expected and set(loads.values()) == {2 * t}
        return len(records), count, len(cross), (min(ts), max(ts))
    common = lcm(*(len(A) for _, _, A, _ in cutdata))
    loads = defaultdict(int)
    count = 0
    # A concrete arbitrary-inside host, in addition to worst-case K_n.
    D = [n - sizes[part_of[v]] for v in range(n)]
    for p in parts:
        for u, v in combinations(p, 2):
            if (37 * u + 11 * v) % 3 == 0:
                D[u] += 1
                D[v] += 1
    assert all(0 < d <= n - 1 for d in D)
    checked_host_cycles = 0
    for _, w, A, B in cutdata:
        t, q = len(A), len(B)
        assert len(set(A)) == t and len(set(B)) == q and set(A).isdisjoint(B)
        unit = 2 * w * (common // t)
        # Two signs represent this cut; the global cut mixture has factor 2.
        for ia in range(t):
            for jb in range(q):
                if ia == 0 and jb == 0:
                    C = [v for k in range(t) for v in (A[k], B[k])]
                    assert len(C) == len(set(C)) == 2 * t
                    assert sum((F(1, D[v]) for v in C), F(0)) >= theta
                    checked_host_cycles += 1
                for k in range(t):
                    u, v, u2 = A[(ia + k) % t], B[(jb + k) % q], A[(ia + k + 1) % t]
                    assert part_of[u] != part_of[v] and part_of[u2] != part_of[v]
                    loads[e(u, v)] += unit
                    loads[e(u2, v)] += unit
                count += 1
    assert set(loads) == cross
    assert set(loads.values()) == {W * common}
    return len(records), count, len(cross), checked_host_cycles



def check_one_sided_moment(vals):
    """Check each step of (8), including the irrational bound, with integers."""
    assert vals and sum(vals) == 0 and any(vals)
    N = len(vals)
    plus = [v for v in vals if v > 0]
    minus = [-v for v in vals if v < 0]
    k = len(minus)
    mu = sum(plus)
    assert mu == sum(minus)
    U = sum(v * v for v in plus)
    V = sum(v * v for v in minus)
    Kp = sum(v ** 4 for v in plus)
    Km = sum(v ** 4 for v in minus)
    assert U > 0 and V > 0 and k > 0
    # All common denominator factors N cancel in these inequalities.
    assert U ** 3 <= mu ** 2 * Kp
    assert mu ** 2 <= k * V
    assert V ** 2 <= k * Km
    # k*(Kp+Km)/(U+V)^2 >= 2*sqrt(3)-3, with no floats.
    assert (k * (Kp + Km) + 3 * (U + V) ** 2) ** 2 >= 12 * (U + V) ** 4
    assert 33 * k > N


def verify_quadratic_moments():
    cases = 0
    for r in range(2, 6):
        pairs = list(combinations(range(r), 2))
        chars = [[(1 if (mask >> i) & 1 else -1) *
                  (1 if (mask >> j) & 1 else -1) for i, j in pairs]
                 for mask in range(1 << r)]
        for coef in product((-1, 0, 1), repeat=len(pairs)):
            if not any(coef):
                continue
            q = [sum(a * x for a, x in zip(coef, ch)) for ch in chars]
            var = sum(a * a for a in coef)
            assert sum(q) == 0 and sum(v * v for v in q) == (1 << r) * var
            assert sum(v ** 4 for v in q) <= (1 << r) * 15 * var * var
            check_one_sided_moment(q)
            cases += 1
    rng = random.Random(184)
    for r in range(6, 11):
        pairs = list(combinations(range(r), 2))
        for _ in range(100):
            coef = [rng.randrange(-5, 6) for _ in pairs]
            var = sum(a * a for a in coef)
            vals = []
            for mask in range(1 << r):
                x = [1 if (mask >> i) & 1 else -1 for i in range(r)]
                vals.append(sum(a * x[i] * x[j] for a, (i, j) in zip(coef, pairs)))
            assert sum(vals) == 0
            assert sum(v * v for v in vals) == (1 << r) * var
            assert sum(v ** 4 for v in vals) <= (1 << r) * 15 * var * var
            check_one_sided_moment(vals)
            cases += 1
    # An exact three-point *non-chaos* law has kurtosis 15 and negative
    # probability between eta and 1/32.  Thus 1/32 cannot follow just from
    # zero mean and the fourth-moment hypothesis.
    p, q, rr = F(13, 420), F(13, 315), F(4, 3)
    assert p + q < 1 and -p * rr + q == 0
    m2 = p * rr ** 2 + q
    m4 = p * rr ** 4 + q
    assert m4 == 15 * m2 ** 2 and p < F(1, 32) and p > F(1, 33)
    # An actual quadratic sign polynomial supplies the separate 1/8 ceiling.
    vals = []
    for x in product((-1, 1), repeat=4):
        vals.append(-(x[0] + x[1]) * (x[2] + x[3]))
    assert F(sum(v < 0 for v in vals), len(vals)) == F(1, 8)
    check_one_sided_moment(vals)
    print(f'Quadratic signs: {cases} exhaustive/seeded coefficient cases; '
          'fourth moment 15, exact one-sided steps, and eta>1/33 checked. '
          'Moment-only 1/32 and quadratic 1/8 ceilings verified.')


def cycle_edges(C):
    assert len(C) >= 3 and len(C) == len(set(C))
    return [e(C[i], C[(i + 1) % len(C)]) for i in range(len(C))]


def walecki_odd(n):
    assert n >= 3 and n % 2
    h = (n - 1) // 2
    mod, inf = 2 * h, 2 * h
    cycles = []
    for j in range(h):
        C = [inf, j]
        for d in range(1, h):
            C += [(j - d) % mod, (j + d) % mod]
        C += [(j - h) % mod]
        cycles.append(C)
    loads = Counter(x for C in cycles for x in cycle_edges(C))
    assert loads == Counter({x: 1 for x in combinations(range(n), 2)})
    return cycles


def walecki_even_minus(n):
    assert n >= 4 and n % 2 == 0
    h, mod, inf = n // 2, n - 1, n - 1
    cycles = []
    for j in range(h - 1):
        C = [inf, j]
        for d in range(1, h):
            C += [(j - d) % mod, (j + d) % mod]
        cycles.append(C)
    loads = Counter(x for C in cycles for x in cycle_edges(C))
    all_edges = set(combinations(range(n), 2))
    assert set(loads.values()) <= {1}
    matching = all_edges - set(loads)
    assert len(matching) == n // 2 and len({v for uv in matching for v in uv}) == n
    return cycles, matching


def walecki_even_double(n):
    minus, matching = walecki_even_minus(n)
    paths = [C[1:] for C in walecki_odd(n + 1)]
    ends = {e(P[0], P[-1]) for P in paths}
    assert len(ends) == n // 2 and len({v for uv in ends for v in uv}) == n
    mapping = {}
    for old, new in zip(sorted(ends), sorted(matching)):
        mapping[old[0]], mapping[old[1]] = new
    assert len(mapping) == n and len(set(mapping.values())) == n
    doubled = minus + [[mapping[v] for v in P] for P in paths]
    loads = Counter(x for C in doubled for x in cycle_edges(C))
    assert loads == Counter({x: 2 for x in combinations(range(n), 2)})
    return doubled, minus, matching


def verify_detachment_inputs():
    total = 0
    for r in range(2, 21):
        if r == 2:
            double, minus, matching = None, None, {(0, 1)}
        elif r % 2:
            base = walecki_odd(r)
        else:
            double, minus, matching = walecki_even_double(r)
        for q in range(1, 21):
            patterns = []
            residual = Counter()
            if r == 2:
                patterns = [Counter({(0, 1): 2 * q}) for _ in range(q // 2)]
                if q % 2:
                    residual[(0, 1)] = q
            elif r % 2:
                patterns = [Counter({ed: q for ed in cycle_edges(C)})
                            for C in base for _ in range(q)]
            else:
                cs = double * (q // 2) + (minus if q % 2 else [])
                patterns = [Counter({ed: q for ed in cycle_edges(C)}) for C in cs]
                if q % 2:
                    residual.update({ed: q for ed in matching})
            total_load = Counter(residual)
            for P in patterns:
                degrees = [0] * r
                for (u, v), mult in P.items():
                    assert 0 < mult <= q * q
                    degrees[u] += mult
                    degrees[v] += mult
                assert degrees == [2 * q] * r
                # Every nonzero pattern is connected on its block support.
                seen = {0}
                while True:
                    nxt = seen | {v for (u, v) in P if u in seen} | {u for (u, v) in P if v in seen}
                    if nxt == seen:
                        break
                    seen = nxt
                assert len(seen) == r
                total_load.update(P)
            assert total_load == Counter({ed: q * q for ed in combinations(range(r), 2)})
            D = (r - 1) * q
            assert len(patterns) == (D - D % 2) // 2
            assert sum(residual.values()) == (r * q // 2 if D % 2 else 0)
            if residual:
                rd = [0] * r
                for (u, v), mult in residual.items():
                    rd[u] += mult; rd[v] += mult
                assert rd == [q] * r
            total += 1
    print(f'Equipartite detachment: {total} (r,q) pairs; every connected '
          '2q-degree color and full aggregate capacity checked exactly.')


def even_bipartite_cycles(A, B):
    if len(A) > len(B):
        A, B = B, A
    p, q = len(A), len(B)
    assert p >= 2 and p % 2 == q % 2 == 0
    return [[v for i in range(p) for v in (A[i], B[(2 * j + i) % q])]
            for j in range(q // 2)]


def exact_small_equipartite(r, q):
    """Find and verify small Hamilton partitions by finite exact cover."""
    n = r * q
    assert n <= 9 and r >= 2
    part = [i // q for i in range(n)]
    all_edges = {e(u, v) for u, v in combinations(range(n), 2) if part[u] != part[v]}
    D = (r - 1) * q
    matching = set()
    if D % 2:
        assert r % 2 == 0 and q % 2 == 1
        matching = {e(i * q + j, (i + r // 2) * q + j)
                    for i in range(r // 2) for j in range(q)}
    target = sorted(all_edges - matching)
    if not target:
        return [], matching
    index = {ed: i for i, ed in enumerate(target)}
    adj = [[v for v in range(n) if v != u and e(u, v) in index] for u in range(n)]
    cycles = []
    path = [0]
    def enumerate_ham(used):
        if len(path) == n:
            if path[1] < path[-1] and e(path[-1], 0) in index:
                C = tuple(path)
                mask = sum(1 << index[ed] for ed in cycle_edges(C))
                cycles.append((mask, C))
            return
        for v in adj[path[-1]]:
            if not (used >> v) & 1:
                path.append(v); enumerate_ham(used | (1 << v)); path.pop()
    enumerate_ham(1)
    by_edge = [[] for _ in target]
    for mask, C in cycles:
        for ed in cycle_edges(C):
            by_edge[index[ed]].append((mask, C))
    def choose(left):
        if not left:
            return []
        present = [i for i in range(len(target)) if (left >> i) & 1]
        possibilities = [[(mask, C) for mask, C in by_edge[i] if mask & left == mask]
                         for i in present]
        opts = min(possibilities, key=len)
        for mask, C in opts:
            result = choose(left ^ mask)
            if result is not None:
                return [C] + result
        return None
    solution = choose((1 << len(target)) - 1)
    assert solution is not None
    assert Counter(ed for C in solution for ed in cycle_edges(C)) == Counter({ed: 1 for ed in target})
    return solution, matching


def verify_bipartite_and_grouped():
    bip = 0
    for p in range(2, 31, 2):
        for q in range(p, 31, 2):
            A, B = list(range(p)), list(range(p, p + q))
            cycles = even_bipartite_cycles(A, B)
            loads = Counter(ed for C in cycles for ed in cycle_edges(C))
            assert loads == Counter({e(u, v): 1 for u in A for v in B})
            assert all(len(C) == 2 * p for C in cycles)
            bip += 1
    small = {}
    for r, q in [(2, 1), (2, 2), (2, 3), (2, 4), (3, 1), (3, 2), (3, 3),
                 (4, 1), (4, 2), (5, 1), (6, 1)]:
        cycles, matching = exact_small_equipartite(r, q)
        D = (r - 1) * q
        assert len(matching) == (r * q // 2 if D % 2 else 0)
        assert all(len(C) == r * q for C in cycles)
        small[r, q] = cycles
    # Even host K_{2,2,2,4,4}: three 2-parts and two 4-parts.
    parts = [[2 * i, 2 * i + 1] for i in range(3)] + [list(range(6, 10)), list(range(10, 14))]
    cycles = list(small[3, 2])
    cycles += even_bipartite_cycles(parts[3], parts[4])
    cycles += even_bipartite_cycles(list(range(6)), list(range(6, 14)))
    all_edges = {e(u, v) for i, P in enumerate(parts) for Q in parts[i + 1:] for u in P for v in Q}
    loads = Counter(ed for C in cycles for ed in cycle_edges(C))
    assert loads == Counter({ed: 1 for ed in all_edges})
    degrees = [sum(v in ed for ed in all_edges) for v in range(14)]
    assert all(d % 2 == 0 for d in degrees)
    assert all(F(len(C), 13) >= F(1, 4) for C in cycles)
    assert all(sum((F(1, degrees[v]) for v in C), F(0)) >= F(1, 4) for C in cycles)
    print(f'Bipartite switches: {bip} exact full decompositions. '
          f'{len(small)} small equipartite Hamilton instances checked on actual cycles.')
    print(f'Grouped even host K_{{2,2,2,4,4}}: {len(all_edges)} cross edges '
          f'partitioned by {len(cycles)} edge-disjoint original-1/4-heavy cycles.')



def verify_extended_tail_example():
    """A literal exact partition with 1/60 < delta < 1/33."""
    r = 10
    sizes = [2] * r
    n = sum(sizes)
    theta = F(8, 19)
    L = max(4, -(-theta.numerator * (n - 1) // theta.denominator))
    h = n - L
    assert (L, h) == (8, 12)
    bad = sum(abs(2 * (2 * mask.bit_count() - r)) > h for mask in range(1 << r))
    delta = F(bad, 1 << r)
    assert delta == F(11, 512) and F(1, 60) < delta < F(1, 33)
    # Symmetric uniform layers of sizes 3,4,6,7; the first and last
    # layers each get total probability 1/4.  Integer weights 7,4,4,7
    # give exactly those probabilities and are symmetric under sign reversal.
    records = []
    for mask in range(1 << r):
        k = mask.bit_count()
        if k in (3, 4, 6, 7):
            assert abs(2 * (2 * k - r)) <= h
            records.append((mask, 7 if k in (3, 7) else 4))
    assert len(records) == 660 and sum(w for _, w in records) == 3360
    signs, cycles, cross, samples = cut_cycle_partition(sizes, records, theta, True)
    assert (signs, cycles, cross, samples) == (660, 30240, 180, 330)
    print(f'Expanded tail [2]^10: delta={delta} lies strictly between '
          f'1/60 and 1/33; {cycles} literal cycle occurrences give exact '
          f'load 1 on all {cross} cross edges, with {samples} host samples.')


def main():
    verify_quadratic_moments()
    verify_extended_tail_example()
    sizes, records, z, den, W, delta = correction(6, 5, 4, 2, 26)
    assert sizes == [4] * 6 + [2] * 5 and delta == F(3, 512)
    assert F(55) * delta > F(1, 4) and delta < F(1, 60)
    assert z == [F(-761, 107399), F(-510, 107399), F(-259, 107399)]
    a = cut_cycle_partition(sizes, records, F(4, 17), True)
    print(f'Many-cut example [4]^6[2]^5: {a[0]} good signs, {a[1]} actual '
          f'cycle occurrences, all {a[2]} cross edges at exact load 1; '
          f'{a[3]} original-host sample cycles checked.')
    print(f'  delta={delta}, m*delta={55*delta}, weights strictly positive; '
          'this passes the 1/60 theorem beyond the simpler m*delta<=1/4 bound.')
    sizes, records, z, den, W, delta = correction(7, 7, 4, 2, 35)
    assert delta == F(1, 1024) and 91 * delta < F(1, 4)
    a = cut_cycle_partition(sizes, records, F(1, 6), False)
    print(f'Explicit inverse correction [4]^7[2]^7: {a[0]} good signs; all '
          f'91 pair marginals exactly 1/2; {a[1]} actual cycles across '
          f'three selected cuts, with smaller-side range {a[3]}.')
    verify_detachment_inputs()
    verify_bipartite_and_grouped()
    print('All many-cut and grouped-refactorization checks passed; no universal '
          'small-c fractional or rounding theorem is asserted.')


if __name__ == '__main__':
    main()
