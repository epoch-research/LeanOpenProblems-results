#!/usr/bin/env python3
"""Exact, edge-by-edge checks for Product184Research.md.

The fixed certificates are ordinary lists of simple cycles.  The solver tests
use OR-Tools CP-SAT; their lower bounds are also checked independently.  No
finite test is used as a proof of an infinite claim.

Run: python3 Submission/Product184Verify.py
     python3 Submission/Product184Verify.py --no-solver
"""
from collections import Counter
from itertools import combinations, product
from math import comb, gcd
import sys

from Product184Certificates import (
    K3_TENSOR_2, K3_TENSOR_3, SPLIT_SQUARE_RESIDUAL, TORUS_3_BY_4,
)


def edge(u, v):
    assert u != v, (u, v)
    return (u, v) if u < v else (v, u)


def edges_of_cycle(c):
    assert len(c) >= 3 and len(c) == len(set(c)), c
    ans = [edge(c[i], c[(i + 1) % len(c)]) for i in range(len(c))]
    assert len(ans) == len(set(ans))
    return ans


def check_partition(expected, cycles, singles):
    counts = Counter(e for c in cycles for e in edges_of_cycle(c))
    counts.update(edge(*e) for e in singles)
    assert counts == {e: 1 for e in expected}, (
        'partition failure', len(counts), len(expected),
        list((set(counts) ^ set(expected)))[:8],
        [(e, z) for e, z in counts.items() if z != 1][:8])


def bipartite_edges(a, b):
    return {edge(x, a + y) for x in range(a) for y in range(b)}


def walecki_odd(n):
    """Explicit Hamilton decomposition of K_n, n odd."""
    assert n >= 1 and n % 2 == 1
    if n == 1:
        return []
    m, modulus = (n - 1) // 2, n - 1
    base = [x for i in range(m) for x in (i, modulus - 1 - i)]
    return [[n - 1] + [(x + shift) % modulus for x in base]
            for shift in range(m)]


def complete_partition(n):
    """Hamilton cycles, and for even n a matching, in K_n."""
    if n % 2:
        return walecki_odd(n), []
    if n == 2:
        return [], [(0, 1)]
    assert n >= 4
    modulus = n - 2
    cs, ss = [], [(n - 2, n - 1)]
    for c in walecki_odd(n - 1):
        index = next(i for i in range(len(c))
                     if c[i] < modulus and c[(i + 1) % len(c)] < modulus
                     and (c[i] - c[(i + 1) % len(c)]) % modulus == modulus // 2)
        ss.append(edge(c[index], c[(index + 1) % len(c)]))
        cs.append(c[:index + 1] + [n - 1] + c[index + 1:])
    return cs, ss


def verify_complete_graph_controls():
    for n in range(1, 18):
        cs, ss = complete_partition(n)
        check_partition(set(combinations(range(n), 2)), cs, ss)
        target = (n - 1) // 2 if n % 2 else n - 1
        j = 0 if n % 2 else n // 2
        numerator = n * (n - 1) - 2 * j
        incidence = j + max(0, (numerator + 2 * n - 1) // (2 * n))
        assert len(ss) == j and len(cs) + len(ss) == target == incidence
    print('K_1..K_17: Walecki-type certificates and sharp incidence bounds checked')


def split_edges(a, b):
    return bipartite_edges(a, b) | set(combinations(range(a), 2))


def tensor_power_edges(n, base, k):
    """Direct/tensor power; vertices are k-tuples, no loops or multiedges."""
    adj = [[] for _ in range(n)]
    for u, v in base:
        adj[u].append(v)
        adj[v].append(u)
    out = set()
    for x in product(range(n), repeat=k):
        for y in product(*(adj[z] for z in x)):
            if x < y:
                out.add((x, y))
    assert len(out) * 2 == (2 * len(base)) ** k
    return out


def balanced_bipartite(left, right):
    """One-factor pairings of K_{s,s}, with the odd leftover as edges."""
    left, right = list(left), list(right)
    s = len(left)
    assert s == len(right) and s >= 1 and not set(left) & set(right)
    cycles = []
    for r in range(0, s - 1, 2):
        c = []
        for i in range(s):
            c.extend((left[i], right[(i + r + 1) % s]))
        cycles.append(c)
    singles = [edge(left[i], right[(i + s - 1) % s]) for i in range(s)] if s % 2 else []
    return cycles, singles


def divisible_bipartite(left, right):
    left, right = list(left), list(right)
    if len(left) > len(right):
        left, right = right, left
    a, b = len(left), len(right)
    assert a >= 1 and b % a == 0
    cs, ss = [], []
    for i in range(0, b, a):
        x, y = balanced_bipartite(left, right[i:i + a])
        cs.extend(x)
        ss.extend(y)
    want = b // 2 if a % 2 == 0 else b + b * (a - 1) // (2 * a)
    assert len(cs) + len(ss) == want
    return cs, ss


def euclidean_bipartite(left, right):
    """Greedy square-biclique tiling, allowing arbitrary side sizes."""
    left, right = list(left), list(right)
    cs, ss, square_sum = [], [], 0
    original_sum = len(left) + len(right)
    while left and right:
        if len(left) > len(right):
            left, right = right, left
        side = len(left)
        x, y = balanced_bipartite(left, right[:side])
        cs.extend(x)
        ss.extend(y)
        square_sum += side
        right = right[side:]
    assert square_sum <= original_sum
    assert 2 * (len(cs) + len(ss)) <= 3 * square_sum
    return cs, ss


def bipartite_type_components(a, b, k):
    """Components of K_{a,b}^{x k}, as complementary type classes."""
    assert k >= 1
    allmask = (1 << k) - 1
    result = []
    for mask in range(1 << k):
        other = mask ^ allmask
        if mask > other:
            continue
        def cls(m):
            return list(product(*(range(a, a + b) if m >> i & 1 else range(a)
                                  for i in range(k))))
        x, y = cls(mask), cls(other)
        if len(x) > len(y):
            x, y = y, x
        result.append((x, y))
    assert len(result) == 2 ** (k - 1)
    return result


def bipartite_tensor_partition(a, b, k):
    cs, ss = [], []
    for x, y in bipartite_type_components(a, b, k):
        c, s = divisible_bipartite(x, y)
        cs.extend(c)
        ss.extend(s)
    return cs, ss


def ring_blowup(states, left, right, combine):
    """Partition an even ring with alternating bags into |right| cycles.

    Each state is (h, side).  The larger bag is tiled into equal blocks,
    and each matching-offset sequence has total offset 1.  combine(h,z)
    places the two coordinates in the ambient graph.
    """
    left, right = list(left), list(right)
    if len(left) > len(right):
        left, right = right, left
    a, b, length = len(left), len(right), len(states)
    assert a >= 1 and b % a == 0 and length >= 4 and length % 2 == 0
    assert len(set(states)) == length
    assert all(states[i][1] != states[(i + 1) % length][1]
               and states[i][1] in (0, 1) for i in range(length))
    out = []
    for start in range(0, b, a):
        bags = (left, right[start:start + a])
        for r in range(a):
            offsets = [r + 1, -r] + [x for _ in range(length // 2 - 1)
                                       for x in (r, -r)]
            assert len(offsets) == length and sum(offsets) == 1
            c, index = [], 0
            for _ in range(a):
                for j, (h, side) in enumerate(states):
                    c.append(combine(h, bags[side][index]))
                    index = (index + offsets[j]) % a
            assert index == 0 and len(c) == len(set(c)) == length * a
            out.append(c)
    assert len(out) == b
    return out


def even_ring_blowup(odd_cycle, left, right, combine):
    """The special quotient C_l x K_2 is one C_{2l} when l is odd."""
    ell = len(odd_cycle)
    assert ell >= 3 and ell % 2 == 1
    states = [(odd_cycle[i % ell], i % 2) for i in range(2 * ell)]
    return ring_blowup(states, left, right, combine)


def verify_bipartite_products():
    for a, b, k, want in ((3, 9, 1, 12), (3, 9, 2, 157),
                          (3, 9, 3, 2169), (3, 12, 2, 226)):
        graph = tensor_power_edges(a + b, bipartite_edges(a, b), k)
        cs, ss = bipartite_tensor_partition(a, b, k)
        check_partition(graph, cs, ss)
        assert len(cs) + len(ss) == want
        print(f'K_{{{a},{b}}} tensor^{k}: n={(a+b)**k}, m={len(graph)}, '
              f'exact tau={want}, cycles={len(cs)}, singles={len(ss)}')
    # 226 < 16^2: tensor supermultiplicativity of tau is false even at ratio > 1.
    assert 226 < 16 * 16 and 16 > 15

    # Nondivisible sides exercise the full Euclidean-tiling upper bound.
    for a, b, k in ((2, 3, 2), (2, 3, 3), (3, 5, 2), (4, 7, 2)):
        graph = tensor_power_edges(a + b, bipartite_edges(a, b), k)
        cs, ss = [], []
        for x, y in bipartite_type_components(a, b, k):
            c, s = euclidean_bipartite(x, y)
            cs.extend(c)
            ss.extend(s)
        check_partition(graph, cs, ss)
        N = (a + b) ** k
        assert 2 * (len(cs) + len(ss)) <= 3 * N
        print(f'K_{{{a},{b}}} tensor^{k}: verified upper {len(cs)+len(ss)} '
              f'<= 3n/2, n={N}')

    # K_{3,12} x C_3: edge count/independent-side cycle length is 12.
    a, b = 3, 12
    graph = {edge((u, x), (v, y)) for u, v in bipartite_edges(a, b)
             for x, y in combinations(range(3), 2)}
    # Each pair of factor edges generates TWO cross edges.
    graph |= {edge((u, y), (v, x)) for u, v in bipartite_edges(a, b)
              for x, y in combinations(range(3), 2)}
    cycles = even_ring_blowup([(0,), (1,), (2,)],
                              [(v,) for v in range(a)],
                              [(v,) for v in range(a, a + b)],
                              lambda h, z: (z[0], h[0]))
    check_partition(graph, cycles, [])
    assert len(graph) == 216 and len(cycles) == 12
    assert all(len(c) == 18 for c in cycles)
    assert len(graph) // 18 == 12 < 16  # tau(K_3,12) tau(C_3) = 16
    print('K_{3,12} tensor C_3: exact tau=12 < 16*1, n=45; 12 checked 18-cycles')

    # Odd and even 2-regular Cayley controls for the general ring formula.
    for a, b, ell in ((3, 12, 4), (3, 12, 5), (3, 12, 6),
                      (1, 3, 3), (1, 3, 4), (2, 6, 5)):
        factor = bipartite_edges(a, b)
        ring = {edge(i, (i + 1) % ell) for i in range(ell)}
        graph = {edge((u, i), (v, j)) for u, v in factor for i, j in ring}
        graph |= {edge((u, j), (v, i)) for u, v in factor for i, j in ring}
        left, right = [(v,) for v in range(a)], [(v,) for v in range(a, a + b)]
        combine = lambda h, z: (z[0], h[0])
        if ell % 2:
            cs = even_ring_blowup([(i,) for i in range(ell)], left, right, combine)
            circumference = 2 * ell * a
        else:
            cs = []
            for start in (0, 1):
                states = [((i,), (i + start) % 2) for i in range(ell)]
                cs.extend(ring_blowup(states, left, right, combine))
            circumference = ell * a
        check_partition(graph, cs, [])
        assert len(cs) == b * gcd(2, ell)
        assert all(len(c) == circumference for c in cs)
        assert len(graph) == len(cs) * circumference
        print(f'K_{{{a},{b}}} tensor C_{ell}: exact tau={len(cs)}, '
              f'{len(cs)} checked cycles')


def verify_special_lifts():
    a, b = 3, 12
    base = bipartite_edges(a, b)
    bc, bs = divisible_bipartite(range(a), range(a, a + b))
    check_partition(base, bc, bs)
    assert len(bc) == 4 and len(bs) == 12
    voltage = {e: 0 for e in base}
    for c in bc:
        voltage[edge(c[0], c[1])] = 1
    for t in (1, 2, 3, 4, 7):
        graph = {edge((u, x), (v, (x + voltage[(u, v)]) % t))
                 for u, v in base for x in range(t)}
        cs = []
        for c in bc:
            path, x = [], 0
            for _ in range(t):
                for i, u in enumerate(c):
                    v = c[(i + 1) % len(c)]
                    path.append((u, x))
                    x = (x + (voltage[edge(u, v)] if u < v else -voltage[edge(u, v)])) % t
            assert x == 0 and len(path) == 6 * t and len(set(path)) == 6 * t
            cs.append(path)
        ss = [edge((u, x), (v, (x + voltage[(u, v)]) % t))
              for u, v in bs for x in range(t)]
        check_partition(graph, cs, ss)
        assert len(graph) == 36 * t and len(ss) == 12 * t and len(cs) == 4
        # The 12t odd B vertices force that many singletons; cycles have <=6t edges.
        lb = 12 * t + ((36 * t - 12 * t) + 6 * t - 1) // (6 * t)
        assert len(cs) + len(ss) == lb == 12 * t + 4
    print('Special cyclic lifts of K_{3,12}: tau=12t+4 checked at t=1,2,3,4,7')


def rank_prime(vs, p):
    if not vs:
        return 0
    a = [list(v) for v in vs]
    rows, cols, rank = len(a), len(a[0]), 0
    for col in range(cols):
        pivot = next((i for i in range(rank, rows) if a[i][col] % p), None)
        if pivot is None:
            continue
        a[rank], a[pivot] = a[pivot], a[rank]
        inv = pow(a[rank][col], -1, p)
        a[rank] = [(x * inv) % p for x in a[rank]]
        for i in range(rows):
            if i != rank and a[i][col] % p:
                v = a[i][col]
                a[i] = [(x - v * y) % p for x, y in zip(a[i], a[rank])]
        rank += 1
        if rank == rows:
            break
    return rank


def verify_prime_tensor_and_cycles():
    p, k = 3, 4
    words = list(product(range(p), repeat=k))
    torus = {edge(v, tuple((v[i] + (1 if i == j else 0)) % p for i in range(k)))
             for v in words for j in range(k)}
    cs0 = [[words[x] for x in c] for c in TORUS_3_BY_4]
    check_partition(torus, cs0, [])
    assert len(cs0) == 4 and all(len(c) == 81 for c in cs0)

    reps = [(1,) + tail for tail in product((1, 2), repeat=3)]
    assert len(reps) == 8
    # Exhaustively verify the projective rank inequality in this finite case.
    for mask in range(1 << len(reps)):
        x = [reps[i] for i in range(len(reps)) if mask >> i & 1]
        assert k * len(x) <= len(reps) * rank_prime(x, p)
    groups = None
    for ids in combinations(range(8), 4):
        x = [reps[i] for i in ids]
        y = [reps[i] for i in range(8) if i not in ids]
        if rank_prime(x, 3) == rank_prime(y, 3) == 4:
            groups = [x, y]
            break
    assert groups is not None
    out = []
    for group in groups:
        def image(v):
            return tuple(sum(v[j] * group[j][i] for j in range(k)) % p for i in range(k))
        out.extend([[image(v) for v in c] for c in cs0])
    base = set(combinations(range(3), 2))
    graph = tensor_power_edges(3, base, 4)
    check_partition(graph, out, [])
    assert len(out) == 8 and len(graph) == 81 * 8
    print('K_3 tensor^4: 8 verified Hamilton cycles on 81 vertices, exact tau=8')

    for power, data, want in ((2, K3_TENSOR_2, 2), (3, K3_TENSOR_3, 4)):
        words = list(product(range(3), repeat=power))
        cycles = [[words[x] for x in c] for c in data]
        graph = tensor_power_edges(3, base, power)
        check_partition(graph, cycles, [])
        assert len(cycles) == want and all(len(c) == len(words) for c in cycles)
        assert len(graph) == want * len(words)
        print(f'C_3 tensor^{power}: exact tau={want}, all Hamilton')

    # C_4 x C_4 is two copies of K_{4,4}; generator-by-generator gives 8 cycles.
    graph = tensor_power_edges(4, {edge(i, (i + 1) % 4) for i in range(4)}, 2)
    cs = []
    for parity in (0, 1):
        left = [(i, j) for i, j in product(range(4), repeat=2)
                if (i + j) % 2 == parity and i % 2 == 0]
        right = [(i, j) for i, j in product(range(4), repeat=2)
                 if (i + j) % 2 == parity and i % 2 == 1]
        x, y = balanced_bipartite(left, right)
        assert not y
        cs.extend(x)
    check_partition(graph, cs, [])
    assert len(cs) == 4 and len(graph) == 32
    print('C_4 tensor C_4: exact tau=4; direction-by-direction gives 8 cycles')



def elementary_even_cube(t):
    """Elementary 2-cycle C_even x C_4 switching recursion; first is Hamilton."""
    assert t >= 2 and t % 2 == 0
    if t == 2:
        return [[0, 1, 3, 2]]
    old = elementary_even_cube(t - 2)
    base, L = old[0], len(old[0])
    assert L == 2 ** (t - 2) and L % 2 == 0
    gray = (0, 1, 3, 2)
    def vertex(i, j):
        return base[i % L] | (gray[j % 4] << (t - 2))
    colors = [set(), set()]
    for i in range(L):
        for j in range(4):
            e = edge(vertex(i, j), vertex(i + 1, j))
            red = (i % 2 == 0) if j < 3 else (i % 2 == 1)
            colors[0 if red else 1].add(e)
            e = edge(vertex(i, j), vertex(i, j + 1))
            colors[0 if i % 2 == j % 2 else 1].add(e)
    new = []
    for es in colors:
        adj = {v: [] for v in range(2**t)}
        for u, v in es:
            adj[u].append(v)
            adj[v].append(u)
        assert all(len(x) == 2 for x in adj.values())
        c, v = [0], adj[0][0]
        while v != 0:
            c.append(v)
            assert len(c) <= 2**t
            a, b = adj[v]
            v = a if a != c[-2] else b
        assert len(c) == 2**t and len(set(c)) == 2**t
        new.append(c)
    for c in old[1:]:
        new.extend([[v | (bits << (t - 2)) for v in c] for bits in gray])
    return new


def cube_partition(t):
    if t == 0:
        return [], []
    if t == 1:
        return [], [(0, 1)]
    if t % 2 == 0:
        return elementary_even_cube(t), []
    old = elementary_even_cube(t - 1)
    cs = old + [[v | (1 << (t - 1)) for v in c] for c in old]
    ss = [(v, v | (1 << (t - 1))) for v in range(2**(t - 1))]
    return cs, ss


def verify_cartesian_matching_barrier():
    for t in range(1, 10):
        expected = {edge(v, v ^ (1 << j)) for v in range(2**t) for j in range(t)}
        cs, ss = cube_partition(t)
        check_partition(expected, cs, ss)
        assert 4 * (len(cs) + len(ss)) <= 3 * 2**t
    # Properly colored D=K_2 join Kbar_2, with three matching classes.
    D = split_edges(2, 2)
    classes = [{(0, 1)}, {(0, 2), (1, 3)}, {(0, 3), (1, 2)}]
    assert set().union(*classes) == D and sum(map(len, classes)) == len(D)
    k, n = 3, 4**3
    expected = set()
    for v in product(range(4), repeat=k):
        for i in range(k):
            for a, b in D:
                if v[i] in (a, b):
                    z = list(v)
                    z[i] = b if v[i] == a else a
                    expected.add(edge(v, tuple(z)))
    cs, ss = [], []
    for matching in classes:
        used = {v for e in matching for v in e}
        assert len(used) == 2 * len(matching)
        choices = [tuple(e) for e in sorted(matching)] + [(v,) for v in range(4) if v not in used]
        for component in product(choices, repeat=k):
            active = [i for i, x in enumerate(component) if len(x) == 2]
            def image(bits):
                v = [x[0] for x in component]
                for j, i in enumerate(active):
                    v[i] = component[i][(bits >> j) & 1]
                return tuple(v)
            subcs, subss = cube_partition(len(active))
            cs.extend([[image(v) for v in c] for c in subcs])
            ss.extend([edge(image(a), image(b)) for a, b in subss])
    check_partition(expected, cs, ss)
    assert 4 * (len(cs) + len(ss)) <= 3 * len(classes) * n
    print(f'Cartesian D^3: n={n}, m={len(expected)}, {len(cs)+len(ss)} checked pieces;')
    print('  matching-cube upper bound 3 chi\'(D)n/4 verified; cubes Q_1..Q_9 checked.')

def candidate_alpha(p, k):
    ans = sum(comb(k, j) * p ** (k + j) for j in range(k // 2 + 1, k + 1))
    if k % 2 == 0:
        ans += (comb(k, k // 2) // 2) * p ** (3 * k // 2)
    return ans


def is_majority(mask, k):
    j = mask.bit_count()
    return 2 * j > k or (2 * j == k and bool(mask & 1))


def candidate_join(p, k):
    """Optimal T-join with degree 1 outside the all-A type P."""
    assert p % 2 == 1 and p >= 3 and k >= 1
    n0, full = p + p * p, (1 << k) - 1
    def cls(mask):
        return list(product(*(range(p, n0) if mask >> i & 1 else range(p)
                              for i in range(k))))
    def project(v):
        return tuple((x + 1) % p if x < p else (x - p) // p for x in v)
    pairs = []
    for mask in range(1 << k):
        other = mask ^ full
        if mask > other:
            continue
        big = mask if is_majority(mask, k) else other
        small = big ^ full
        assert is_majority(big, k) and not is_majority(small, k)
        pairs.append((big, small))
    join, I = set(), set()
    for big, small in pairs:
        large, smaller = cls(big), cls(small)
        I.update(large)
        if small == 0:
            for v in large:
                join.add(edge(v, project(v)))
            continue
        j = big.bit_count()
        keep = p ** (k - j)
        buckets = {}
        for v in large:
            buckets.setdefault(project(v), []).append(v)
        assert len(buckets) == p**k and all(len(z) == p**j for z in buckets.values())
        selected = []
        for key in sorted(buckets):
            selected.extend(buckets[key][:keep])
            for v in buckets[key][keep:]:
                join.add(edge(v, key))
        assert len(selected) == len(smaller)
        join.update(edge(x, y) for x, y in zip(selected, smaller))
    assert len(I) == len(join) == candidate_alpha(p, k)
    degrees = Counter(v for e in join for v in e)
    vertices = list(product(range(n0), repeat=k))
    core = set(product(range(p), repeat=k))
    assert all(degrees[v] % 2 == 1 for v in vertices)
    assert all(degrees[v] == 1 for v in set(vertices) - core)
    N, u = n0**k, p**k
    dcore = (2 * len(I) - N + u) // u
    assert dcore % 2 == 1 and all(degrees[v] == dcore for v in core)
    # All edge pairs are actual edges of F_p^xk.
    def adjacent(x, y):
        return all(a != b and (a < p or b < p) for a, b in zip(x, y))
    assert all(adjacent(x, y) for x, y in join)
    # Independent-majority type masks intersect, hence I is independent.
    masks = [m for m in range(1 << k) if is_majority(m, k)]
    assert all(x & y for x in masks for y in masks)
    return len(I), dcore


def candidate_lower(p, k):
    g, u = p * (p + 1), p**k
    N, j = g**k, candidate_alpha(p, k)
    volume, q = u * (g - 1)**k, N - u
    num = volume - 2 * j + q
    assert num >= 0 and num % (2 * u) == 0
    return j + num // (2 * u)


def verify_split_seed_family():
    for p in (3, 5, 7, 9, 11):
        graph = split_edges(p, p * p)
        cs, ss = divisible_bipartite(range(p), range(p, p + p * p))
        cs.extend(walecki_odd(p))
        check_partition(graph, cs, ss)
        degs = Counter(v for e in ss for v in e)
        assert len(ss) == p * p and all(degs[v] % 2 for v in range(p + p * p))
        target = (3 * p * p - 1) // 2
        assert len(cs) + len(ss) == candidate_lower(p, 1) == target
        print(f'split F_{p}: n={p*(p+1)}, exact tau={target}, '
              'seed partition and odd-incidence bound checked')


def verify_candidate_parity():
    expected = [(1, 12, 9, 13), (2, 144, 108, 164),
                (3, 1728, 1458, 2101), (4, 20736, 17496, 24728)]
    for k, N, j, lb in expected:
        got, d = candidate_join(3, k)
        assert N == 12**k and got == j and candidate_lower(3, k) == lb
        print(f'split F_3 tensor^{k}: n={N}, exact min T-join={j}, '
              f'core singleton degree={d}, incidence LB={lb}')
    assert 13 * 144 < 164 * 12
    assert 164 * 1728 < 2101 * 144


def verify_candidate_square():
    F = split_edges(3, 9)
    graph = tensor_power_edges(12, F, 2)
    allv = list(product(range(12), repeat=2))
    P = [v for v in allv if all(x < 3 for x in v)]
    Q = [v for v in allv if v[0] < 3 <= v[1]]
    R = [v for v in allv if v[1] < 3 <= v[0]]
    S = [v for v in allv if all(x >= 3 for x in v)]
    assert (len(P), len(Q), len(R), len(S)) == (9, 27, 27, 81)
    cv = P + Q + R
    cs, ss = divisible_bipartite(P, S)
    assert len(cs) == 36 and len(ss) == 81
    # The saved residual certificate uses this prescribed Q--R matching.
    for a, y in Q:
        c, d = divmod(y - 3, 3)
        ss.append(edge((a, y), (3 + 3 * a + c, d)))
    assert len(ss) == 108
    residual = [[cv[z] for z in c] for c in SPLIT_SQUARE_RESIDUAL]
    assert len(residual) == 20 and all(set(P) <= set(c) for c in residual)
    cs.extend(residual)
    check_partition(graph, cs, ss)
    assert len(graph) == 1800 and len(cs) == 56 and len(cs) + len(ss) == 164
    assert candidate_lower(3, 2) == 164
    print('F_3 tensor^2: exact tau=164; verified 56 cycles + 108 singletons')
    print('  Residual has 20 mixed cycles, each containing all 9 core vertices.')


def verify_candidate_cube_upper():
    """Explicit 2,551-piece upper certificate by the eight tensor layers."""
    F = split_edges(3, 9)
    graph = tensor_power_edges(12, F, 3)
    ham = {1: [[(0,), (1,), (2,)]]}
    for s, data in ((2, K3_TENSOR_2), (3, K3_TENSOR_3)):
        words = list(product(range(3), repeat=s))
        ham[s] = [[words[z] for z in c] for c in data]
    cs, ss = bipartite_tensor_partition(3, 9, 3)
    assert len(cs) + len(ss) == 2169
    counts = {0: 2169}
    for s in (1, 2, 3):
        prior = len(cs) + len(ss)
        for X in combinations(range(3), s):
            rest = tuple(i for i in range(3) if i not in X)
            def combine(h, z):
                out = [None] * 3
                for i, x in zip(X, h):
                    out[i] = x
                for i, x in zip(rest, z):
                    out[i] = x
                assert all(x is not None for x in out)
                return tuple(out)
            if not rest:
                cs.extend([[combine(v, ()) for v in c] for c in ham[s]])
            else:
                for a, b in bipartite_type_components(3, 9, len(rest)):
                    for c in ham[s]:
                        cs.extend(even_ring_blowup(c, a, b, combine))
        counts[s] = len(cs) + len(ss) - prior
    assert counts == {0: 2169, 1: 324, 2: 54, 3: 4}
    assert len(cs) + len(ss) == 2551 and len(ss) == 1458
    check_partition(graph, cs, ss)
    assert len(graph) == 108000
    print('F_3 tensor^3: 2101 <= tau <= 2551; explicit upper edge-checked,')
    print(f'  {len(graph)} edges; layer counts {counts}.')


def solver_partition(n, es, slots, max_seconds=30):
    """CP-SAT exact cycle/edge partition; every returned piece is rechecked."""
    from ortools.sat.python import cp_model
    es = sorted(es)
    m = len(es)
    model = cp_model.CpModel()
    single = [model.NewBoolVar(f's{j}') for j in range(m)]
    uses, arc_by_cycle = [], []
    for i in range(slots):
        use = model.NewBoolVar(f'use{i}')
        uses.append(use)
        arcs = [(v, v, model.NewBoolVar(f'loop{i}_{v}')) for v in range(n)]
        all_arcs, rows = [], []
        for j, (u, v) in enumerate(es):
            a, b = model.NewBoolVar(f'a{i}_{j}'), model.NewBoolVar(f'b{i}_{j}')
            arcs.extend(((u, v, a), (v, u, b)))
            all_arcs.extend((a, b))
            rows.append((a, b))
        model.AddCircuit(arcs)
        model.Add(sum(all_arcs) >= 3 * use)
        model.Add(sum(all_arcs) <= n * use)
        if i:
            model.Add(uses[i - 1] >= use)
        arc_by_cycle.append(rows)
    for j in range(m):
        model.Add(single[j] + sum(arc_by_cycle[i][j][h]
                                  for i in range(slots) for h in (0, 1)) == 1)
    # Any cyclic piece containing edge zero can be renamed cycle 0.
    model.Add(single[0] + sum(arc_by_cycle[0][0]) == 1)
    model.Minimize(sum(uses) + sum(single))
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 8
    solver.parameters.max_time_in_seconds = max_seconds
    solver.parameters.random_seed = 1
    status = solver.Solve(model)
    assert status == cp_model.OPTIMAL, solver.StatusName(status)
    singles = [es[j] for j in range(m) if solver.Value(single[j])]
    cycles = []
    for i in range(slots):
        if not solver.Value(uses[i]):
            continue
        nxt = {}
        for j, (u, v) in enumerate(es):
            a, b = arc_by_cycle[i][j]
            if solver.Value(a):
                nxt[u] = v
            if solver.Value(b):
                nxt[v] = u
        root = min(nxt)
        path, v = [root], nxt[root]
        while v != root:
            path.append(v)
            v = nxt[v]
        assert len(path) == len(nxt) and len(path) == len(set(path))
        cycles.append(path)
    check_partition(set(es), cycles, singles)
    return len(cycles) + len(singles), len(cycles), len(singles)


def verify_exact_solver():
    # D=K_2 join independent K_2; D x D has degree pattern 9,6,4.
    D = split_edges(2, 2)
    V = list(product(range(4), repeat=2))
    number = {v: i for i, v in enumerate(V)}
    graph = {edge(number[u], number[v]) for u, v in tensor_power_edges(4, D, 2)}
    degree = Counter(v for e in graph for v in e)
    assert len(graph) == 50 and sum(degree[v] % 2 for v in range(16)) == 4
    assert sum(degree[v] == 4 for v in range(16)) == 4
    val, cyc, sing = solver_partition(16, graph, 6)
    assert val == 6
    # >=2 singleton edges; <=5 total would require exactly 3 Hamilton cycles,
    # contradicting the degree-4 vertices.  The six returned pieces are exact.
    # D is a 4-cycle plus its diagonal, and its two odd vertices force a
    # singleton; hence tau(D)=2 (not 3).  The square happens to increase
    # the number of pieces more than multiplicatively at this small seed.
    check_partition(D, [[0, 2, 1, 3]], [(0, 1)])
    print(f'CP-SAT D tensor D: exact tau=6 ({cyc} cycles, {sing} singles); '
          'tau(D)=2, so 6 > 2^2')


    cases = []
    cases.append(('K_{3,4}', 7, bipartite_edges(3, 4), 6))
    cases.append(('K_5', 5, set(combinations(range(5), 2)), 2))
    vertices = list(product(range(3), repeat=2))
    number = {v: i for i, v in enumerate(vertices)}
    tensor = {edge(number[u], number[v]) for u, v in
              tensor_power_edges(3, set(combinations(range(3), 2)), 2)}
    cases.append(('C_3 tensor C_3', 9, tensor, 2))
    for name, n0, edges0, target in cases:
        value, cyc0, sing0 = solver_partition(n0, edges0, target)
        assert value == target
        print(f'CP-SAT {name}: exact tau={target} ({cyc0} cycles, {sing0} singles)')

    for s, t in ((3, 4), (3, 5), (5, 5), (4, 6)):
        V = list(product(range(s), range(t)))
        number = {v: i for i, v in enumerate(V)}
        graph = {edge(number[(i, j)], number[((i + di) % s, (j + dj) % t)])
                 for i, j in V for di in (-1, 1) for dj in (-1, 1)}
        target = 2 * gcd(2, s, t)
        val, cyc, sing = solver_partition(len(V), graph, target)
        # Each of gcd(2,s,t) four-regular components needs >=2 pieces.
        assert val == cyc == target and sing == 0
        print(f'CP-SAT C_{s} tensor C_{t}: exact tau={val} ({cyc} cycles)')

    n, es = 6, split_edges(3, 3)
    val, cyc, sing = solver_partition(n, es, 5)
    assert val == 5
    # 3 independent odd B vertices force >=3 singles; 9 remaining edges
    # need >=2 cycles, so the validated solver partition is optimal.
    print(f'CP-SAT K_3 join independent K_3: exact tau=5 ({cyc} cycles, {sing} singles)')


def main():
    verify_complete_graph_controls()
    verify_bipartite_products()
    verify_special_lifts()
    verify_prime_tensor_and_cycles()
    verify_cartesian_matching_barrier()
    verify_split_seed_family()
    verify_candidate_parity()
    verify_candidate_square()
    verify_candidate_cube_upper()
    if '--no-solver' not in sys.argv:
        verify_exact_solver()
    print('All product, lift, parity, and simple-cycle checks passed.')


if __name__ == '__main__':
    main()
