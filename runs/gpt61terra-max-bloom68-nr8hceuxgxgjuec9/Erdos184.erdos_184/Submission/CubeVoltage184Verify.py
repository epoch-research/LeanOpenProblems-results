#!/usr/bin/env python3
"""Exact finite checks for CubeVoltage184Research.md.

Run from the project root: python3 -B Submission/CubeVoltage184Verify.py
Every graph edge, simple cycle, parity-matching edge, and (when applicable)
factor degree is checked.  The infinite theorem uses the standard Hamilton
factorization theorem for even-dimensional cubes; finite cube templates here
are independently edge-checked certificates through dimension six.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from random import Random
from Amplification184Verify import hamilton_cube_cycles


def edge(a, b):
    assert a != b
    return (a, b) if a < b else (b, a)


@lru_cache(None)
def cube_hamiltons(t):
    if t == 0:
        return ()
    assert t in (2, 4, 6), ('finite checker only has Q_2,Q_4,Q_6', t)
    cs = tuple(tuple(c) for c in hamilton_cube_cycles(t))
    counts = Counter()
    for c in cs:
        assert len(c) == 1 << t and len(set(c)) == 1 << t
        for a, b in zip(c, c[1:] + c[:1]):
            counts[edge(a, b)] += 1
    expected = {edge(x, x ^ (1 << j))
                for x in range(1 << t) for j in range(t)}
    assert counts == {e: 1 for e in expected}
    assert len(cs) == t // 2
    return cs




@lru_cache(None)
def odd_cube_cycles_and_matching(t):
    """Hamilton cycles + a perfect matching on Q_t, for odd t <= 7."""
    assert t in (1, 3, 5, 7)
    if t == 1:
        return (), ((0, 1),)
    dim = t - 1
    prev = cube_hamiltons(dim)
    occupied, picked, result = set(), [], []
    for c in prev:
        for i, a in enumerate(c):
            b = c[(i + 1) % len(c)]
            if a not in occupied and b not in occupied:
                occupied.update((a, b)); picked.append((a, b))
                path = [c[(i + 1 + k) % len(c)] for k in range(len(c))]
                assert path[0] == b and path[-1] == a
                result.append(tuple(path + [v | (1 << dim) for v in reversed(path)]))
                break
        else:
            raise AssertionError('representative matching failed')
    matching = [edge(a | (side << dim), b | (side << dim))
                for a, b in picked for side in (0, 1)]
    matching += [edge(v, v | (1 << dim)) for v in range(1 << dim) if v not in occupied]
    counts = Counter()
    for c in result:
        assert len(c) == 1 << t and len(set(c)) == 1 << t
        counts.update(edge(a, b) for a, b in zip(c, c[1:] + c[:1]))
    counts.update(matching)
    expected = {edge(x, x ^ (1 << j)) for x in range(1 << t) for j in range(t)}
    assert counts == {e: 1 for e in expected}
    assert len(result) == (t-1)//2 and len(matching) == 1 << (t-1)
    assert len({x for e in matching for x in e}) == 1 << t
    return tuple(result), tuple(matching)
def graph_degrees(n, es):
    d = [0] * n
    for a, b in es:
        d[a] += 1
        d[b] += 1
    return d


def edge_color(n, es, q):
    """A small backtracking coloring, used only for graphs of order <=4."""
    ds = graph_degrees(n, es)
    ordered = sorted(es, key=lambda e: -(ds[e[0]] + ds[e[1]]))
    used = [set() for _ in range(n)]
    cols = [[] for _ in range(q)]

    def dfs(k):
        if k == len(ordered):
            return True
        a, b = ordered[k]
        for c in range(q):
            if c in used[a] or c in used[b]:
                continue
            used[a].add(c); used[b].add(c); cols[c].append((a, b))
            if dfs(k + 1):
                return True
            cols[c].pop(); used[a].remove(c); used[b].remove(c)
        return False

    assert dfs(0), (n, es, q)
    return cols


def embed(bits, coordinates):
    z = 0
    for i, p in enumerate(coordinates):
        if bits >> i & 1:
            z |= 1 << p
    return z


def construct(n, es, matching_groups, sizes, voltage, factor=False, permutations=None):
    """Construct a literal graph partition from the proof.

    For a base edge (u,v), the matching sends x in the u-fiber to
    pi(x) xor voltage[(u,v)] in the v-fiber, where pi is the optional
    coordinate permutation.  The input groups must partition es into
    matchings; each odd-size block is preserved by its edges' permutations.
    """
    es = set(es)
    q, r = len(sizes), sum(sizes)
    assert len(matching_groups) == q and all(s >= 1 and s % 2 for s in sizes)
    assert set(voltage) == es and all(0 <= t < 1 << r for t in voltage.values())
    assert set().union(*(set(m) for m in matching_groups)) == es
    assert sum(map(len, matching_groups)) == len(es)
    used = []
    for ma in matching_groups:
        endpoints = [v for e in ma for v in e]
        assert len(endpoints) == len(set(endpoints))
        used.append(set(endpoints))
    blocks, j = [], 0
    for s in sizes:
        blocks.append(tuple(range(j, j + s))); j += s
    if permutations is None:
        permutations = {e: tuple(range(r)) for e in es}
    assert set(permutations) == es
    for e, perm in permutations.items():
        assert set(perm) == set(range(r))
        owner = next(j for j, ma in enumerate(matching_groups) if e in ma)
        assert {perm[p] for p in blocks[owner]} == set(blocks[owner])
    def lift(e, x):
        return embed(x, permutations[e]) ^ voltage[e]
    deg = graph_degrees(n, es)
    delta = max(deg, default=0)
    total_slots = sum((s + 1) // 2 for s in sizes)
    slotblocks, j = [], 0
    for s in sizes:
        t = (s + 1) // 2
        slotblocks.append(tuple(range(j, j + t))); j += t
    banned = set()
    if factor:
        assert all((d + r) % 2 == 0 for d in deg)
        assert q == delta + 2
        empty = [j for j, group in enumerate(matching_groups) if not group]
        assert empty
        banned = {slotblocks[empty[-1]][0]}
        assert total_slots - len(banned) == (delta + r) // 2

    cycles = []  # (vertex list, palette slot or None, active base edge or None)
    singles = []
    for j, (ma, coords, s) in enumerate(zip(matching_groups, blocks, sizes)):
        outside = tuple(p for p in range(r) if p not in coords)
        template = cube_hamiltons(s + 1)
        for a, b in ma:
            for outside_bits in range(1 << len(outside)):
                fixed = embed(outside_bits, outside)
                def image(y):
                    x = fixed | embed(y & ((1 << s) - 1), coords)
                    if y >> s:
                        return b * (1 << r) + lift((a, b), x)
                    return a * (1 << r) + x
                for k, c in enumerate(template):
                    cycles.append(([image(y) for y in c],
                                   slotblocks[j][k] if factor else None, (a, b)))

    for v in range(n):
        inactive = [j for j in range(q) if v not in used[j]]
        coords = tuple(p for j in inactive for p in blocks[j])
        t = len(coords)
        outside = tuple(p for p in range(r) if p not in coords)
        available = [c for j in inactive for c in slotblocks[j] if c not in banned]
        if factor:
            assert t % 2 == 0
            assert len(available) >= t // 2
        if t == 0:
            continue
        if t % 2 == 0:
            template = cube_hamiltons(t)
            for outside_bits in range(1 << len(outside)):
                fixed = embed(outside_bits, outside)
                def image(y):
                    return v * (1 << r) + (fixed | embed(y, coords))
                for k, c in enumerate(template):
                    cycles.append(([image(y) for y in c],
                                   available[k] if factor else None, None))
        else:
            template, matching = odd_cube_cycles_and_matching(t)
            for outside_bits in range(1 << len(outside)):
                fixed = embed(outside_bits, outside)
                def image(y):
                    return v * (1 << r) + (fixed | embed(y, coords))
                for a, b in matching:
                    singles.append(edge(image(a), image(b)))
                for c in template:
                    cycles.append(([image(y) for y in c], None, None))

    expected = set()
    for v in range(n):
        for x in range(1 << r):
            for p in range(r):
                expected.add(edge(v * (1 << r) + x,
                                  v * (1 << r) + (x ^ (1 << p))))
    for a, b in es:
        for x in range(1 << r):
            expected.add(edge(a * (1 << r) + x, b * (1 << r) + lift((a, b), x)))
    counts, factor_degree = Counter(), Counter()
    for c, col, base_edge in cycles:
        assert len(c) >= 3 and len(c) == len(set(c))
        projected = {v >> r for v in c}
        if base_edge is None:
            assert len(projected) == 1
        else:
            assert projected == set(base_edge)
        for a, b in zip(c, c[1:] + c[:1]):
            counts[edge(a, b)] += 1
            if factor:
                assert col not in banned and col is not None
                factor_degree[(col, a)] += 1
                factor_degree[(col, b)] += 1
    counts.update(singles)
    assert counts == {e: 1 for e in expected}, ('bad partition', n, es, sizes)
    if factor:
        assert not singles
        assert all(d == 2 for d in factor_degree.values())
        assert len(set(col for _, col, _ in cycles)) <= (delta + r) // 2
        for v in range(n):
            if deg[v] == delta:
                for x in range(1 << r):
                    assert sum((col, v*(1 << r)+x) in factor_degree
                               for col in range(total_slots) if col not in banned) == (delta+r)//2
    odd_vertices = {v * (1 << r) + x for v in range(n) if (deg[v] + r) % 2
                    for x in range(1 << r)}
    single_ends = [v for e in singles for v in e]
    assert set(single_ends) == odd_vertices and len(single_ends) == len(odd_vertices)
    assert len(singles) == len(odd_vertices) // 2
    active_expected = sum(len(ma) * (1 << (r-s)) * ((s+1)//2)
                          for ma, s in zip(matching_groups, sizes))
    residual_expected = 0
    for v in range(n):
        t = sum(s for s, hit in zip(sizes, used) if v not in hit)
        if t:
            residual_expected += (1 << (r-t)) * (t//2)
    assert len(cycles) == active_expected + residual_expected
    L = min(sizes)
    N = n * (1 << r)
    analytic_bound = (Fraction(len(es), n) * Fraction(L+1, 1 << (L+1))
                      + Fraction(L, 1 << (L+1))) if n else 0
    assert Fraction(len(cycles), N) <= analytic_bound
    if factor:
        factor_bound = (Fraction(len(es), n) * Fraction(L+1, 1 << (L+1))
                        + Fraction(L, 1 << (2*L)))
        assert Fraction(len(cycles), N) <= factor_bound
    assert all(len(c) >= 1 << L for c, _, _ in cycles)
    return expected, cycles, singles


def deterministic_voltage(es, r, salt=0):
    mask = (1 << r) - 1
    return {e: (((e[0]+1)*0x9e3779b1) ^ ((e[1]+3)*0x85ebca77) ^ salt) & mask
            for e in es}


def all_small_base_graphs():
    trials = factors = 0
    for n in range(1, 5):
        potential = list(combinations(range(n), 2))
        for mask in range(1 << len(potential)):
            es = {e for i, e in enumerate(potential) if mask >> i & 1}
            d = graph_degrees(n, es)
            delta = max(d, default=0)
            base = edge_color(n, es, delta+1)
            for parity in (0, 1):
                q = delta+2 if (delta+2) % 2 == parity else delta+3
                groups = base + [[] for _ in range(q-len(base))]
                r = q
                vols = deterministic_voltage(es, r, salt=mask + parity)
                is_even = all((x+r) % 2 == 0 for x in d)
                construct(n, es, groups, [1]*q, vols, factor=is_even)
                trials += 1; factors += is_even
    print(f'All {trials} voltage products over labelled bases of order <=4:'
          f' edge-exact, parity-optimal; {factors} minimum-palette factors')


def varied_blocks():
    # P3, two genuine length-three blocks, with nonzero voltages.
    es = {(0, 1), (1, 2)}
    groups = [[(0, 1)], [(1, 2)]]
    result = construct(3, es, groups, [3, 3], {(0, 1): 13, (1, 2): 34})
    assert len(result[1]) == 48 and len(result[2]) == 64
    # A 4-cycle with two matching groups: factor palette is Delta+r over 2;
    # use a redundant empty pair so the general color-compression proof is tested.
    es = {(0, 1), (0, 3), (1, 2), (2, 3)}
    groups = [[(0, 1), (2, 3)], [(0, 3), (1, 2)], [], []]
    sizes = [3, 3, 1, 1]
    result = construct(4, es, groups, sizes, deterministic_voltage(es, 8), factor=True)
    assert len(result[2]) == 0
    perms = {e: ((1, 2, 0, 4, 5, 3, 7, 6) if e in groups[0]
                 else (2, 1, 0, 4, 5, 3, 7, 6)) for e in es}
    construct(4, es, groups, sizes, deterministic_voltage(es, 8),
              factor=True, permutations=perms)
    # One matching plus an empty matching; all cycles mix one base edge and cube edges.
    es = {(0, 1)}
    result = construct(2, es, [[(0, 1)], []], [3, 3], {(0, 1): 41})
    assert len(result[1]) == 32 and len(result[2]) == 64
    # Q_6 is independently edge checked, and its projection onto the base is a digon.
    result = construct(2, es, [[(0, 1)]], [5], {(0, 1): 7})
    assert len(result[1]) == 3 and len(result[2]) == 0
    print('Odd blocks 3,3 and 5, plus uneven blocks 3,3,1,1: actual partitions checked')


def triangle_holonomy():
    es = {(0, 1), (0, 2), (1, 2)}
    groups = [[e] for e in sorted(es)] + [[]]
    twisted, _, _ = construct(3, es, groups, [1]*4,
                               {(0, 1): 0, (1, 2): 0, (0, 2): 1}, factor=True)
    direct, _, _ = construct(3, es, groups, [1]*4,
                              {e: 0 for e in es}, factor=True)
    def triangles(edges):
        nbr = defaultdict(set)
        for a, b in edges:
            nbr[a].add(b); nbr[b].add(a)
        return sum(len(nbr[a] & nbr[b]) for a, b in edges) // 3
    assert triangles(twisted) == 0 and triangles(direct) == 16
    print('Nontrivial F_2 holonomy: twisted triangle lift has 0 triangles;'
          ' untwisted product has 16')


def construct_unrestricted(n, es, L, r, voltage, permutations, factor=False):
    """Greedy endpoint blocks for arbitrary cube-automorphism matching lifts.

    Unlike construct(), no coordinate permutation need preserve a globally
    fixed block.  The block assigned to an edge is transported by that edge's
    permutation, with disjointness checked independently at each endpoint.
    This finite verifier supports the same small cube dimensions as above.
    """
    es = set(es)
    deg = graph_degrees(n, es)
    delta = max(deg, default=0)
    assert L > 0 and L % 2 == 1 and r >= 2 * max(delta, 1) * L
    assert set(voltage) == es == set(permutations)
    assert all(0 <= z < 1 << r for z in voltage.values())
    assert all(set(p) == set(range(r)) for p in permutations.values())
    occupied = [set() for _ in range(n)]
    endpoint_blocks = {}
    for e in sorted(es):
        a,b = e
        perm = permutations[e]
        forbidden = occupied[a] | {i for i in range(r) if perm[i] in occupied[b]}
        block_a = tuple(i for i in range(r) if i not in forbidden)[:L]
        assert len(block_a) == L
        block_b = tuple(perm[i] for i in block_a)
        assert not (set(block_a) & occupied[a] or set(block_b) & occupied[b])
        occupied[a].update(block_a); occupied[b].update(block_b)
        endpoint_blocks[e] = (block_a, block_b)
    assert all(len(occupied[v]) == L*deg[v] for v in range(n))

    groups = [g for g in edge_color(n, es, delta+1) if g] if es else []
    group_of = {e:j for j,g in enumerate(groups) for e in g}
    h = (L+1)//2
    if factor:
        assert all((d+r)%2 == 0 for d in deg)
        k = (delta+r)//2
        assert len(groups)*h <= k
    else:
        k = None

    cycles, singles = [], [] # cycle entries (vertices, palette slot)
    template = cube_hamiltons(L+1)
    for e in sorted(es):
        a,b = e
        block_a, block_b = endpoint_blocks[e]
        outside = tuple(i for i in range(r) if i not in block_a)
        perm = permutations[e]
        for outside_bits in range(1 << len(outside)):
            fixed = embed(outside_bits, outside)
            def image(y):
                x = fixed | embed(y & ((1 << L)-1), block_a)
                if y >> L:
                    return b*(1 << r) + (embed(x,perm) ^ voltage[e])
                return a*(1 << r) + x
            for j,c in enumerate(template):
                cycles.append(([image(y) for y in c],
                               group_of[e]*h+j if factor else None))
    for v in range(n):
        coords = tuple(i for i in range(r) if i not in occupied[v])
        t = len(coords)
        outside = tuple(i for i in range(r) if i in occupied[v])
        assert t == r-L*deg[v] and t >= r-L*delta
        if factor:
            active_groups = {group_of[e] for e in es if v in e}
            unavailable = {j*h+i for j in active_groups for i in range(h)}
            available = [z for z in range(k) if z not in unavailable]
            assert t%2 == 0 and len(available) >= t//2
        if t%2:
            templates, matching = odd_cube_cycles_and_matching(t)
        else:
            templates, matching = cube_hamiltons(t), ()
        for outside_bits in range(1 << len(outside)):
            fixed = embed(outside_bits, outside)
            def image(y):
                return v*(1 << r) + (fixed | embed(y, coords))
            for a,b in matching:
                singles.append(edge(image(a),image(b)))
            for j,c in enumerate(templates):
                cycles.append(([image(y) for y in c], available[j] if factor else None))

    expected = set()
    for v in range(n):
        for x in range(1 << r):
            for i in range(r):
                expected.add(edge(v*(1 << r)+x, v*(1 << r)+(x ^ (1 << i))))
    for e in es:
        a,b = e
        for x in range(1 << r):
            expected.add(edge(a*(1 << r)+x,
                              b*(1 << r)+(embed(x,permutations[e]) ^ voltage[e])))
    count, fd = Counter(), Counter()
    for c,col in cycles:
        assert len(c) >= 1 << L and len(c) == len(set(c))
        for a,b in zip(c,c[1:]+c[:1]):
            count[edge(a,b)] += 1
            if factor:
                assert col is not None and 0 <= col < k
                fd[(col,a)] += 1; fd[(col,b)] += 1
    count.update(singles)
    assert count == {e:1 for e in expected}
    if factor:
        assert not singles and all(d == 2 for d in fd.values())
        for v in range(n):
            if deg[v] == delta:
                for x in range(1 << r):
                    assert all(fd[(j,v*(1 << r)+x)] == 2 for j in range(k))
    ends = [v for e in singles for v in e]
    odd_vertices = {v*(1 << r)+x for v in range(n) if (deg[v]+r)%2
                    for x in range(1 << r)}
    assert len(ends) == len(set(ends)) and set(ends) == odd_vertices
    T = r-L*delta
    N = n*(1 << r)
    bound = (Fraction(len(es),n)*Fraction(L+1, 1 << (L+1))
             + Fraction(T, 1 << (T+1)))
    assert Fraction(len(cycles),N) <= bound
    assert len(cycles) == (len(es)*(1 << (r-L))*h
        + sum((1 << (r-(r-L*d))) * ((r-L*d)//2) for d in deg))
    return expected, cycles, singles, endpoint_blocks


def all_small_unrestricted():
    trials = factors = 0
    for n in range(1, 5):
        potential = list(combinations(range(n), 2))
        for mask in range(1 << len(potential)):
            es = {e for i,e in enumerate(potential) if mask >> i & 1}
            d = graph_degrees(n, es)
            delta = max(d, default=0)
            for extra in (0,1):
                r = 2*max(delta,1)+extra
                rng = Random(10000*n+13*mask+extra)
                perms = {e:tuple(rng.sample(range(r),r)) for e in sorted(es)}
                volts = deterministic_voltage(es,r,salt=37*mask+extra)
                even = all((a+r)%2==0 for a in d)
                construct_unrestricted(n,es,1,r,volts,perms,factor=even)
                trials += 1; factors += even
    print(f'All {trials} small bases with arbitrary cube automorphisms:'
          f' edge-exact, parity-optimal; {factors} minimum-palette factors')


def unrestricted_automorphisms():
    # A triangle with two noncommuting coordinate permutations.  The first is
    # a 4-cycle, so it preserves no global one-coordinate block.  Odd voltage
    # parity forbids any lifted base triangle.
    es = {(0,1),(0,2),(1,2)}
    perms = {(0,1):(1,2,3,0), (1,2):(1,0,2,3), (0,2):(0,1,2,3)}
    voltage = {(0,1):1, (1,2):0, (0,2):0}
    assert all(perms[(0,1)][i] != i for i in range(4))
    P,Q = perms[(0,1)],perms[(1,2)]
    assert any(P[Q[i]] != Q[P[i]] for i in range(4))
    edges, cycles, singles, blocks = construct_unrestricted(
        3,es,1,4,voltage,perms,factor=True)
    assert any(set(a) != set(b) for a,b in blocks.values()) and not singles
    nbr = defaultdict(set)
    for a,b in edges:
        nbr[a].add(b); nbr[b].add(a)
    assert sum(len(nbr[a] & nbr[b]) for a,b in edges) == 0
    # A single matching edge with a cyclic coordinate permutation; this also
    # checks 3-coordinate endpoint blocks in both parity regimes.
    es={(0,1)}
    for r in (6,7):
        perms={(0,1):tuple((i+1)%r for i in range(r))}
        edges, cycles, singles, blocks = construct_unrestricted(
            2,es,3,r,{(0,1):37},perms,factor=(r==7))
        assert set(blocks[(0,1)][0]) != set(blocks[(0,1)][1])
        assert len(singles) == (0 if r==7 else (1 << r))
    print('Unrestricted cube automorphisms: noncommuting holonomy and transported'
          ' 1/3-coordinate blocks edge-checked')


if __name__ == '__main__':
    for t in (2, 4, 6):
        cube_hamiltons(t)
    for t in (1, 3, 5, 7):
        odd_cube_cycles_and_matching(t)
    all_small_base_graphs()
    varied_blocks()
    triangle_holonomy()
    unrestricted_automorphisms()
    all_small_unrestricted()
    print('All finite certificates passed.  The infinite theorem is not a finite search result.')
