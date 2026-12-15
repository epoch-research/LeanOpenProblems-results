#!/usr/bin/env python3
"""Finite checks for BipartitePairingResearch.md; all infinite claims are proved there.

Only the Python standard library is used.  In particular, the exhaustive
cycle-partition dynamic program is an exact integer calculation, not an LP.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial, prod
from random import Random


def edge(x, y):
    return tuple(sorted((x, y)))


def square_even_cycles(a, b, a_offset=0, b_offset=0):
    """Hamilton cycles of K_(a,b), a<=b and both positive and even."""
    assert 0 < a <= b and a % 2 == b % 2 == 0
    r, s = a // 2, b // 2
    out = []
    for t in range(s):
        seq = []
        for i in range(r):
            j = (t + i) % s
            seq.extend((('a', a_offset + 2*i), ('b', b_offset + 2*j),
                        ('a', a_offset + 2*i + 1), ('b', b_offset + 2*j + 1)))
        assert len(seq) == 2*a and len(set(seq)) == len(seq)
        out.append(seq)
    return out


def cycle_edge_set(c):
    return {edge(c[i], c[(i+1) % len(c)]) for i in range(len(c))}


def check_biclique(a, b):
    cs = square_even_cycles(a, b)
    seen = set()
    for c in cs:
        e = cycle_edge_set(c)
        assert len(e) == len(c) and not (seen & e)
        seen |= e
    expected = {edge(('a', i), ('b', j)) for i in range(a) for j in range(b)}
    assert seen == expected and len(cs) == b // 2


def pairing_path_edges(k, M):
    assert k >= 4 and k % 2 == M % 2 == 0
    return ([(i, i+1, j) for j in range(M) for i in range(0, k-1, 2)] +
            [(i, i+1, M+j) for j in range(M) for i in range(1, k-1, 2)])


def check_coloring(k, edges):
    used = set()
    for x, y, c in edges:
        assert 0 <= x < k and 0 <= y < k and x != y
        for z in (x, y):
            assert (z, c) not in used
            used.add((z, c))


def check_counterexample(k, M):
    assert M >= k
    H = pairing_path_edges(k, M)
    check_coloring(k, H)
    mult = Counter(edge(x, y) for x, y, _ in H)
    assert mult == {edge(i, i+1): M for i in range(k-1)}
    assert len(H) == (k-1)*M
    # Explicit bad-pairing digons, translated to cycles of the original graph.
    by_pair = defaultdict(list)
    for x, y, c in H:
        by_pair[edge(x, y)].append(c)
    bad_cycles = []
    for (x, y), cols in by_pair.items():
        for j in range(0, M, 2):
            bad_cycles.append([('a', x), ('b', cols[j]), ('a', y), ('b', cols[j+1])])
    good_cycles = (square_even_cycles(k, M) +
                   square_even_cycles(k-2, M, a_offset=1, b_offset=M))
    expected = {edge(('a', i), ('b', j)) for i in range(k) for j in range(M)}
    expected |= {edge(('a', i), ('b', M+j)) for i in range(1, k-1) for j in range(M)}
    for family in (bad_cycles, good_cycles):
        seen = set()
        for c in family:
            assert len(c) == len(set(c))
            es = cycle_edge_set(c)
            assert len(es) == len(c) and not (seen & es)
            seen |= es
        assert seen == expected
    assert len(bad_cycles) == (k-1)*M//2
    assert len(good_cycles) == M
    # An interior A vertex has degree 2M, giving the matching lower bound M.
    assert sum(('a', 1) in e for e in expected) == 2*M
    return len(good_cycles), len(bad_cycles)


def odd_square_parts(k, blocks):
    """Cycle/singleton partition of blocks disjoint K_(k,k), k odd."""
    assert k >= 3 and k % 2 == 1
    cycles, singles = [], []
    for block in range(blocks):
        for j in range((k-1)//2):
            c = []
            for x in range(k):
                i = (-x) % k
                c.extend((('a', i), ('b', block*k + (i+2*j) % k)))
            cycles.append(c)
        singles.extend(edge(('a', i), ('b', block*k + (i+k-1) % k))
                       for i in range(k))
    return cycles, singles


def odd_path_edges(k, M):
    assert k >= 3 and k % 2 == 1 and M % 2 == 0
    return ([(i, i+1, j) for j in range(M) for i in range(0, k-1, 2)] +
            [(i, i+1, M+j) for j in range(M) for i in range(1, k-1, 2)])


def check_complete_biclique_path(k, M):
    assert M % k == 0
    H = odd_path_edges(k, M)
    check_coloring(k, H)
    assert Counter(edge(x, y) for x, y, _ in H) == {
        edge(i, i+1): M for i in range(k-1)}
    by_pair = defaultdict(list)
    for x, y, c in H:
        by_pair[edge(x, y)].append(c)
    bad_cycles = []
    for (x, y), cols in by_pair.items():
        for j in range(0, M, 2):
            bad_cycles.append([('a', x), ('b', cols[j]), ('a', y), ('b', cols[j+1])])
    bad_singles = ([edge(('a', k-1), ('b', j)) for j in range(M)] +
                   [edge(('a', 0), ('b', M+j)) for j in range(M)])
    good_cycles, good_singles = odd_square_parts(k, 2*M//k)
    expected = {edge(('a', a), ('b', b)) for a in range(k) for b in range(2*M)}
    for family, singles in ((bad_cycles, bad_singles), (good_cycles, good_singles)):
        seen = set()
        for c in family:
            assert len(c) == len(set(c))
            es = cycle_edge_set(c)
            assert len(es) == len(c) and not (seen & es)
            seen |= es
        assert len(singles) == len(set(singles)) and not (seen & set(singles))
        assert seen | set(singles) == expected
    assert len(bad_cycles)+len(bad_singles) == 2*M + (k-1)*M//2
    assert len(good_cycles)+len(good_singles) == 3*M-M//k
    return len(good_cycles)+len(good_singles), len(bad_cycles)+len(bad_singles)


def odd_factorization(k):
    assert k >= 3 and k % 2 == 1
    factors = [[((i+j) % k, (i-j) % k) for j in range(1, (k+1)//2)]
               for i in range(k)]
    es = [edge(x, y) for f in factors for x, y in f]
    assert len(es) == len(set(es)) == k*(k-1)//2
    for f in factors:
        assert len({v for e in f for v in e}) == k-1
    return factors


def check_odd_complete_support(k, M):
    assert k % 2 == 1 and M % 2 == 0 and M >= k
    H = [(x, y, j) for j, f in enumerate(odd_factorization(k)) for x, y in f]
    H += [(i, i+1, j) for j in range(k, M) for i in range(0, k-1, 2)]
    H += [(i, i+1, M+j) for j in range(M) for i in range(1, k-1, 2)]
    check_coloring(k, H)
    assert len({edge(x, y) for x, y, _ in H}) == k*(k-1)//2
    R = (k-1)*(k-2)//2
    assert sum(abs(x-y) != 1 for x, y, _ in H) == R
    P = M*(k-1)-k*(k-1)//2
    assert sum(c >= k for _, _, c in H) == P
    return R, P, 2*M + max(0, (P-(k-1)*R+1)//2)


def one_factorization(k):
    assert k % 2 == 0
    q = k-1
    factors = []
    for i in range(q):
        matching = [(k-1, i)]
        matching += [((i+j) % q, (i-j) % q) for j in range(1, k//2)]
        assert len({v for e in matching for v in e}) == k
        factors.append(matching)
    es = [edge(x, y) for f in factors for x, y in f]
    assert len(es) == len(set(es)) == k*(k-1)//2
    return factors


def check_complete_support(k, M):
    assert k >= 4 and k % 2 == M % 2 == 0 and M >= k-1
    q = k-1
    H = [(x, y, j) for j, f in enumerate(one_factorization(k)) for x, y in f]
    H += [(i, i+1, j) for j in range(q, M) for i in range(0, k-1, 2)]
    H += [(i, i+1, M+j) for j in range(M) for i in range(1, k-1, 2)]
    check_coloring(k, H)
    assert len({edge(x, y) for x, y, _ in H}) == k*(k-1)//2
    off = [e for e in H if abs(e[0]-e[1]) != 1]
    R = (k-1)*(k-2)//2
    assert len(off) == R
    bulk = [(x, y, c) for x, y, c in H if c >= q]
    P = M*(k-1)-q*k//2
    assert len(bulk) == P
    # Every simple auxiliary cycle of length >=3 uses an off-path edge; it
    # has at most k-1 bulk edges.  Remaining cycles are 2-edge digons.
    lower = max(0, (P-(k-1)*R+1)//2)
    return R, P, lower


def check_shortening_obstruction(k, M):
    """A low-piece path partition whose endpoint balancing by trimming is costly."""
    assert k >= 4 and k % 4 == 0 and M % k == 0 and M >= k
    s = M // 2
    paths = []
    seen = set()
    for j in range(s):
        seq = [('a', 0)]
        for i in range(k-1):
            b = 2*((j+i//2) % s) + i % 2
            seq.extend((('b', b), ('a', i+1)))
        assert len(seq) == len(set(seq)) == 2*k-1
        es = {edge(seq[i], seq[i+1]) for i in range(len(seq)-1)}
        assert len(es) == 2*(k-1) and not (seen & es)
        seen |= es
        paths.append(seq)
    complete = {edge(('a', a), ('b', b)) for a in range(k) for b in range(M)}
    remaining = complete-seen
    assert remaining == {edge(('a', a), ('b', b))
                         for a in (0, k-1) for b in range(1, M, 2)}
    assert len(remaining) == M and len(paths) == M//2
    # If every retained endpoint must remain in A, with max M/k ends
    # per A vertex, at most M/4 starts can lie among the first k/4 A
    # vertices. The others pay k/2 singles or discard their path.
    # Without the A-side restriction, a single trim per start reaches
    # a distinct B vertex, so this is not a general load obstruction.
    first_neighbors = [p[1] for p in paths]
    assert len(set(first_neighbors)) == len(paths)
    assert M//2 - (k//4)*(M//k) == M//4
    return len(paths), len(remaining), M*k//8


def rainbow_cycle_masks(vertex_count, edges, include_digons=True):
    """Enumerate rainbow simple cycles as masks; edges=(u,v,color)."""
    adj = [[] for _ in range(vertex_count)]
    for i, (x, y, c) in enumerate(edges):
        assert x != y
        adj[x].append((y, i, c))
        adj[y].append((x, i, c))
    masks = set()
    if include_digons:
        pairs = defaultdict(list)
        for i, (x, y, c) in enumerate(edges):
            pairs[edge(x, y)].append((i, c))
        for es in pairs.values():
            for (i, c), (j, d) in combinations(es, 2):
                if c != d:
                    masks.add((1 << i) | (1 << j))
    for start in range(vertex_count):
        def dfs(v, visited, colors, mask, length):
            for w, i, c in adj[v]:
                if c in colors:
                    continue
                if w == start and length >= 2:
                    masks.add(mask | (1 << i))
                elif w > start and w not in visited:
                    dfs(w, visited | {w}, colors | {c}, mask | (1 << i), length+1)
        dfs(start, {start}, set(), 0, 0)
    return masks


def exact_partition_cost(vertex_count, edges, single_cost, include_digons=True):
    """Minimum cycle cost 1, singleton-edge cost single_cost."""
    masks = rainbow_cycle_masks(vertex_count, edges, include_digons)
    inc = [[] for _ in edges]
    for mask in masks:
        for i in range(len(edges)):
            if mask >> i & 1:
                inc[i].append(mask)
    @lru_cache(None)
    def dp(mask):
        if not mask:
            return 0
        bit = mask & -mask
        i = bit.bit_length()-1
        ans = single_cost + dp(mask ^ bit)
        for c in inc[i]:
            if mask & c == c:
                ans = min(ans, 1 + dp(mask ^ c))
        return ans
    return dp((1 << len(edges))-1)


def perfect_matchings(vertices):
    vertices = tuple(vertices)
    if not vertices:
        yield ()
        return
    x = vertices[0]
    for i in range(1, len(vertices)):
        y = vertices[i]
        for tail in perfect_matchings(vertices[1:i] + vertices[i+1:]):
            yield ((x, y),) + tail


def max_pairings(vertices):
    vertices = tuple(vertices)
    if len(vertices) % 2:
        for i in range(len(vertices)):
            for ps in perfect_matchings(vertices[:i]+vertices[i+1:]):
                yield ps
    else:
        yield from perfect_matchings(vertices)


def test_exhaustive_pairing_equivalence():
    # All 2^9 simple labelled bipartite graphs on 3+3 vertices.
    k = n = 3
    checked_pairings = 0
    for graphmask in range(1 << (k*n)):
        neighborhoods = [tuple(a for a in range(k) if graphmask >> (b*k+a) & 1)
                         for b in range(n)]
        es = [(a, k+b, b*k+a) for b, nb in enumerate(neighborhoods) for a in nb]
        direct = exact_partition_cost(k+n, es, 1, include_digons=False)
        options = [tuple(max_pairings(nb)) for nb in neighborhoods]
        unpaired = sum(len(nb) % 2 for nb in neighborhoods)
        optimum = None
        for choices in product(*options):
            h = [(a, z, b) for b, pairs in enumerate(choices) for a, z in pairs]
            val = unpaired + exact_partition_cost(k, h, 2)
            checked_pairings += 1
            optimum = val if optimum is None else min(optimum, val)
        assert optimum == direct, (graphmask, optimum, direct)
    return 1 << (k*n), checked_pairings


def test_k44_pairings():
    opts = tuple(perfect_matchings(tuple(range(4))))
    hist = Counter()
    for choices in product(opts, repeat=4):
        h = [(a, z, b) for b, pairs in enumerate(choices) for a, z in pairs]
        hist[exact_partition_cost(4, h, 2)] += 1
    assert hist == {2: 18, 3: 36, 4: 3, 10: 24}
    return dict(sorted(hist.items()))


def test_hypercubes():
    for d in range(1, 6):
        k = 1 << d
        es = [(x, x ^ (1 << i), i) for x in range(k) for i in range(d)
              if x < x ^ (1 << i)]
        check_coloring(k, es)
        assert len(es) == k*d//2
        # Small dimensions are exhaustively enumerated; for all dimensions,
        # the proof uses even parity of every coordinate in a closed walk.
        if d <= 3:
            assert not rainbow_cycle_masks(k, es)


def test_random_matching_forest_moments():
    """Check (2c) exactly, then test matching moments on small sparse graphs."""
    for D in range(2, 202, 2):
        for j in range(1, D//2+1):
            denominator = prod(D-1-2*i for i in range(j))
            assert comb(D-1, j)*factorial(j) <= 2**(j-1)*denominator
    graph_count = 0
    for d in range(2, 7):
        D = d + (d % 2)
        moment_bound = Fraction(1) + sum(
            (Fraction(2**(j-1), factorial(j)) for j in range(1, D//2+1)),
            Fraction(0))
        pairs = list(combinations(range(d), 2))
        matchings = [set(edge(a, b) for a, b in matching)
                     for matching in max_pairings(range(d))]
        for size in range(d):  # all graphs with at most d-1 edges
            for graph in combinations(pairs, size):
                es = set(graph)
                numerator = sum(2**len(es & matching) for matching in matchings)
                assert numerator*moment_bound.denominator <= (
                    len(matchings)*moment_bound.numerator)
                graph_count += 1
    return graph_count


def inverse_fraction_matrix(rows):
    """Exact inverse, or None when singular, using rational elimination."""
    m = len(rows)
    a = [[Fraction(rows[i][j]) for j in range(m)] +
         [Fraction(i == j) for j in range(m)] for i in range(m)]
    for c in range(m):
        pivot = next((r for r in range(c, m) if a[r][c]), None)
        if pivot is None:
            return None
        a[c], a[pivot] = a[pivot], a[c]
        p = a[c][c]
        a[c] = [z/p for z in a[c]]
        for r in range(m):
            if r == c or not a[r][c]:
                continue
            x = a[r][c]
            a[r] = [u-x*v for u, v in zip(a[r], a[c])]
    return [row[m:] for row in a]


def max_spanning_forest_weight(k, pairs, weights):
    parent = list(range(k))
    def root(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    total = 0
    for w, (a, b) in sorted(zip(weights, pairs), reverse=True):
        x, y = root(a), root(b)
        if x != y:
            parent[x] = y
            total += w
    return total


def exact_fractional_partition_lp(k, weight_vectors):
    """Enumerate all bases of the cycle+singleton LP for complete K_k."""
    pairs = list(combinations(range(k), 2))
    m = len(pairs)
    simple = [(a, b, i) for i, (a, b) in enumerate(pairs)]
    cycles = sorted(rainbow_cycle_masks(k, simple, include_digons=False))
    cols = [1 << i for i in range(m)] + cycles
    best = [None]*len(weight_vectors)
    inverse_count = 0
    for basis in combinations(range(len(cols)), m):
        matrix = [[(cols[j] >> i) & 1 for j in basis] for i in range(m)]
        inv = inverse_fraction_matrix(matrix)
        if inv is None:
            continue
        inverse_count += 1
        for z, weights in enumerate(weight_vectors):
            vals = []
            for row in inv:
                x = sum((row[i]*weights[i] for i in range(m)), Fraction(0))
                if x < 0:
                    break
                vals.append(x)
            if len(vals) != m:
                continue
            value = sum(vals, Fraction(0))
            if best[z] is None or value < best[z][0]:
                sol = [Fraction(0)]*len(cols)
                for j, x in zip(basis, vals):
                    sol[j] = x
                best[z] = value, sol
    for weights, optimum in zip(weight_vectors, best):
        assert optimum is not None
        value, sol = optimum
        assert sum(x > 0 for x in sol) <= m
        for i in range(m):
            assert sum((sol[j] for j, c in enumerate(cols) if c >> i & 1),
                       Fraction(0)) == weights[i]
        assert value <= max_spanning_forest_weight(k, pairs, weights)
    return pairs, cols, best, inverse_count


def test_fractional_forest_rounding():
    """Solve small LPs exactly and exercise the greedy rainbow-slack proof."""
    vectors3 = list(product(range(4), repeat=3))
    _, cols3, _, inv3 = exact_fractional_partition_lp(3, vectors3)
    assert len(cols3) == 4  # 3 singleton edges + the triangle

    vectors4 = [(0,)*6, (7,)*6, (100,)*6, (0, 1, 2, 3, 4, 5),
                (10, 0, 4, 8, 1, 11), (11, 3, 7, 5, 13, 2),
                (1, 8, 0, 11, 5, 9), (3, 3, 10, 12, 0, 4)]
    k = 4
    pairs, cols, best, inv4 = exact_fractional_partition_lp(k, vectors4)
    m = len(pairs)
    assert len(cols) == 13  # six singles + four triangles + three 4-cycles
    factor_of = {edge(a, b): f for f, factor in enumerate(one_factorization(k))
                 for a, b in factor}
    conflicts_avoided = 0
    for residual_target, (objective, sol) in zip(vectors4, best):
        # Each pair has k reserved copies.  Colors shared by a factor make
        # genuine collisions possible on disjoint edges of a support cycle.
        weights = [x+k for x in residual_target]
        stride = max(weights)+1
        pools = [[factor_of[pairs[i]]*stride+j for j in range(weights[i])]
                 for i in range(m)]
        H = [(a, b, color) for i, (a, b) in enumerate(pairs)
             for color in pools[i]]
        check_coloring(k, H)
        count = 0
        for j in range(m, len(cols)):
            copies = sol[j].numerator//sol[j].denominator
            positions = [i for i in range(m) if cols[j] >> i & 1]
            for _ in range(copies):
                colors = set()
                for i in positions:
                    assert len(pools[i]) >= k
                    at = next(r for r, c in enumerate(pools[i]) if c not in colors)
                    conflicts_avoided += (at > 0)
                    colors.add(pools[i].pop(at))
                assert len(colors) == len(positions)
                count += 1
        residual = sum(map(len, pools))
        floor_singles = sum(sol[i].numerator//sol[i].denominator for i in range(m))
        assert residual <= floor_singles + 2*k*m
        T = max_spanning_forest_weight(k, pairs, weights)
        assert count + 2*residual <= 2*objective + 4*k*m
        assert count + 2*residual <= 2*T + 4*k*m
    assert conflicts_avoided > 0
    return len(vectors3), len(vectors4), inv3, inv4, conflicts_avoided


def null_vector(rows, width):
    """A nonzero rational right-null vector for fewer rows than columns."""
    a = [[Fraction(x) for x in row] for row in rows]
    pivots = []
    rr = 0
    for col in range(width):
        pivot = next((r for r in range(rr, len(a)) if a[r][col]), None)
        if pivot is None:
            continue
        a[rr], a[pivot] = a[pivot], a[rr]
        p = a[rr][col]
        a[rr] = [x/p for x in a[rr]]
        for r in range(len(a)):
            if r != rr and a[r][col]:
                z = a[r][col]
                a[r] = [u-z*v for u, v in zip(a[r], a[rr])]
        pivots.append(col)
        rr += 1
        if rr == len(a):
            break
    free = next(j for j in range(width) if j not in pivots)
    out = [Fraction(0)]*width
    out[free] = 1
    for r, p in enumerate(pivots):
        out[p] = -a[r][free]
    assert any(out)
    assert all(sum((Fraction(row[j])*out[j] for j in range(width)), Fraction(0))
               == 0 for row in rows)
    return out


def sparse_column_round(row_count, columns, values, t):
    """Construct the rounding in (2g), by exact rational nullspace moves."""
    assert all(c.bit_count() <= t for c in columns)
    floors = [v.numerator//v.denominator for v in values]
    z = [v-f for v, f in zip(values, floors)]
    original = [sum((values[j] for j, c in enumerate(columns) if c >> i & 1),
                    Fraction(0)) for i in range(row_count)]
    heavy_steps = 0
    while True:
        active = [j for j, v in enumerate(z) if 0 < v < 1]
        if not active:
            break
        heavy = [i for i in range(row_count)
                 if sum(columns[j] >> i & 1 for j in active) > t]
        assert len(heavy) < len(active)
        heavy_steps += bool(heavy)
        matrix = [[(columns[j] >> i) & 1 for j in active] for i in heavy]
        direction = null_vector(matrix, len(active))
        limit = min((1-z[j])/h if h > 0 else z[j]/(-h)
                    for j, h in zip(active, direction) if h)
        assert limit > 0
        for j, h in zip(active, direction):
            z[j] += limit*h
            assert 0 <= z[j] <= 1
    rounded = [f + int(v) for f, v in zip(floors, z)]
    for i in range(row_count):
        new = sum(rounded[j] for j, c in enumerate(columns) if c >> i & 1)
        assert abs(new-original[i]) <= t
    assert all(f <= r <= f+1 for f, r in zip(floors, rounded))
    return rounded, heavy_steps


def test_sparse_column_rounding():
    rng = Random(184)
    heavy_total = 0
    for _ in range(100):
        rows, count, t = rng.randrange(8, 18), rng.randrange(20, 35), rng.randrange(2, 6)
        columns = []
        for _ in range(count):
            chosen = rng.sample(range(rows), rng.randrange(1, t+1))
            columns.append(sum(1 << x for x in chosen))
        values = [Fraction(7*rng.randrange(4)+rng.randrange(1, 7), 7)
                  for _ in range(count)]
        _, steps = sparse_column_round(rows, columns, values, t)
        heavy_total += steps
    assert heavy_total > 0
    return heavy_total


def incidence_rainbow_layers(copies):
    """König decomposition by regular completion and perfect matchings.

    Each copy is (support_pair_index, original_color).  The bipartite
    incidence graph may receive parallel *dummy* edges during completion.
    """
    if not copies:
        return []
    assert len(set(copies)) == len(copies)
    left_ids = sorted({x for x, _ in copies})
    right_ids = sorted({c for _, c in copies})
    L = {x: i for i, x in enumerate(left_ids)}
    R = {c: i for i, c in enumerate(right_ids)}
    q = max(len(L), len(R))
    degrees_l, degrees_r = [0]*q, [0]*q
    adj = [[] for _ in range(q)]
    right = []
    real = []
    def add(u, v, record):
        eid = len(right)
        adj[u].append(eid)
        right.append(v)
        real.append(record)
        degrees_l[u] += 1
        degrees_r[v] += 1
    for record in copies:
        add(L[record[0]], R[record[1]], record)
    delta = max(degrees_l+degrees_r)
    li = ri = 0
    while li < q and ri < q:
        if degrees_l[li] == delta:
            li += 1
        elif degrees_r[ri] == delta:
            ri += 1
        else:
            add(li, ri, None)
    assert degrees_l == degrees_r == [delta]*q
    alive = [True]*len(right)
    layers = []
    for _ in range(delta):
        match_r = [None]*q
        def augment(u, seen):
            for eid in adj[u]:
                if not alive[eid]:
                    continue
                v = right[eid]
                if v in seen:
                    continue
                seen.add(v)
                if match_r[v] is None or augment(match_r[v][0], seen):
                    match_r[v] = (u, eid)
                    return True
            return False
        for u in range(q):
            assert augment(u, set())
        chosen = [item[1] for item in match_r]
        assert len(chosen) == len(set(chosen)) == q
        layer = []
        for eid in chosen:
            alive[eid] = False
            if real[eid] is not None:
                layer.append(real[eid])
        assert len({a for a, _ in layer}) == len(layer)
        assert len({c for _, c in layer}) == len(layer)
        layers.append(layer)
    assert not any(alive)
    assert Counter(r for layer in layers for r in layer) == Counter(copies)
    return layers


def test_improved_rounding_and_layers():
    k = 4
    vectors = [(0,)*6, (7,)*6, (100,)*6, (0, 1, 2, 3, 4, 5),
               (10, 0, 4, 8, 1, 11), (11, 3, 7, 5, 13, 2),
               (1, 8, 0, 11, 5, 9), (3, 3, 10, 12, 0, 4)]
    pairs, cols, best, _ = exact_fractional_partition_lp(k, vectors)
    m = len(pairs)
    factor_of = {edge(a, b): f for f, factor in enumerate(one_factorization(k))
                 for a, b in factor}
    layer_count, total_cycles = 0, 0
    for target, (objective, sol) in zip(vectors, best):
        rounded, _ = sparse_column_round(m, cols, sol, k)
        assert sum(rounded) <= objective+m
        weights = [x+2*k for x in target]
        stride = max(weights)+1
        pools = [[factor_of[pairs[i]]*stride+j for j in range(weights[i])]
                 for i in range(m)]
        original = {(i, c) for i in range(m) for c in pools[i]}
        used = set()
        cycle_count = 0
        for j in range(m, len(cols)):
            positions = [i for i in range(m) if cols[j] >> i & 1]
            for _ in range(rounded[j]):
                colors = set()
                for i in positions:
                    assert len(pools[i]) >= k
                    at = next(r for r, c in enumerate(pools[i]) if c not in colors)
                    c = pools[i].pop(at)
                    colors.add(c)
                    assert (i, c) not in used
                    used.add((i, c))
                assert len(colors) == len(positions)
                cycle_count += 1
        singles = 0
        for i in range(m):
            for _ in range(rounded[i]):
                c = pools[i].pop()
                assert (i, c) not in used
                used.add((i, c))
                singles += 1
            assert len(pools[i]) <= 3*k
        residual = [(i, c) for i in range(m) for c in pools[i]]
        assert not (used & set(residual)) and used | set(residual) == original
        layers = incidence_rainbow_layers(residual)
        assert len(layers) <= 3*k
        layer_cost = 0
        for layer in layers:
            es = [(pairs[i][0], pairs[i][1], c) for i, c in layer]
            check_coloring(k, es)
            layer_cost += exact_partition_cost(k, es, 2)
        T = max_spanning_forest_weight(k, pairs, weights)
        assert cycle_count+2*singles <= 2*T+2*m
        # For these small tests, charging each layer's edges as singles is
        # an explicit, weaker upper bound than applying the CFS theorem.
        assert cycle_count+2*singles+layer_cost <= 2*T+2*m+6*k*m
        layer_count += len(layers)
        total_cycles += cycle_count
    return len(vectors), layer_count, total_cycles


def test_larger_layered_rounding():
    """Check k=6,8 using explicit fractional Hamilton-cycle partitions."""
    results = []
    for k in (6, 8):
        pairs = list(combinations(range(k), 2))
        m = len(pairs)
        index = {e: i for i, e in enumerate(pairs)}
        factors = one_factorization(k)
        cycle_masks = []
        for f, g in combinations(factors, 2):
            es = [(a, b, index[edge(a, b)]) for a, b in f+g]
            assert (1 << k)-1 in rainbow_cycle_masks(k, es, include_digons=False)
            cycle_masks.append(sum(1 << index[edge(a, b)] for a, b in f+g))
        columns = [1 << i for i in range(m)] + cycle_masks
        solution = [Fraction(0)]*m + [Fraction(5, 2)]*len(cycle_masks)
        target = [sum((solution[j] for j, c in enumerate(columns) if c >> i & 1),
                      Fraction(0)) for i in range(m)]
        assert all(x.denominator == 1 for x in target)
        target = [int(x) for x in target]
        rounded, _ = sparse_column_round(m, columns, solution, k)
        assert sum(rounded) <= sum(solution)+m
        weights = [x+2*k for x in target]
        stride = max(weights)+1
        factor_of = {edge(a, b): f for f, factor in enumerate(factors)
                     for a, b in factor}
        pools = [[factor_of[pairs[i]]*stride+j for j in range(weights[i])]
                 for i in range(m)]
        H = [(a, b, c) for i, (a, b) in enumerate(pairs) for c in pools[i]]
        check_coloring(k, H)
        original = {(i, c) for i in range(m) for c in pools[i]}
        used, cycle_count = set(), 0
        for j in range(m, len(columns)):
            positions = [i for i in range(m) if columns[j] >> i & 1]
            for _ in range(rounded[j]):
                colors = set()
                for i in positions:
                    assert len(pools[i]) >= k
                    at = next(r for r, c in enumerate(pools[i]) if c not in colors)
                    c = pools[i].pop(at)
                    assert (i, c) not in used
                    used.add((i, c))
                    colors.add(c)
                assert len(colors) == k
                cycle_count += 1
        assert all(x == 0 for x in rounded[:m])
        assert max(map(len, pools)) <= 3*k
        residual = [(i, c) for i in range(m) for c in pools[i]]
        assert not (used & set(residual)) and used | set(residual) == original
        layers = incidence_rainbow_layers(residual)
        assert len(layers) <= 3*k
        T = max_spanning_forest_weight(k, pairs, weights)
        assert cycle_count <= 2*T+2*m
        results.append((k, cycle_count, len(residual), len(layers)))
    return results


def main():
    for a in (2, 4, 6, 8):
        for b in range(a, 14, 2):
            check_biclique(a, b)
    print('Even-even K_(a,b): explicit optimal-cycle construction checked')
    for k, M in ((4, 4), (4, 16), (6, 6), (6, 20), (8, 12)):
        print('Path pairing k,M, optimal cycles, forced bad cycles:', k, M,
              *check_counterexample(k, M))
    for k in (3, 5, 7):
        M = 2*k
        print('Identical neighborhoods k,M,optimal,bad paired:', k, M,
              *check_complete_biclique_path(k, M))
    for k in (4, 6, 8, 10):
        M = k**3
        R, P, lower = check_complete_support(k, M)
        print('Complete support k,M,off-path,bulk,paired lower:', k, M, R, P, lower)
    for k in (3, 5, 7):
        M = 2*k**3
        R, P, lower = check_odd_complete_support(k, M)
        print('Complete support, identical neighborhoods:', k, M, R, P, lower)
    for k in (4, 8, 12):
        M = k*k
        print('Endpoint trimming k,M,paths,leftover,lower:', k, M,
              *check_shortening_obstruction(k, M))
    print('K_4,4 exact paired-cost histogram:', test_k44_pairings())
    g, p = test_exhaustive_pairing_equivalence()
    print('Pairing equality verified exhaustively on graphs/pairings:', g, p)
    test_hypercubes()
    print('Hypercube colors: properness and edge counts checked, cycles exhausted for d<=3')
    count = test_random_matching_forest_moments()
    print('Random matching moments: D<=200 and sparse graphs exhausted:', count)
    result = test_fractional_forest_rounding()
    print('Exact LPs k3/k4, invertible bases, avoided color conflicts:', result)
    print('Sparse rounding: heavy-row moves on 100 random matrices:',
          test_sparse_column_rounding())
    print('Dependent rounding + rainbow layer checks:', test_improved_rounding_and_layers())
    print('Larger k, cycles, residual edges, layers:', test_larger_layered_rounding())
    print('ALL CHECKS PASSED')


if __name__ == '__main__':
    main()
