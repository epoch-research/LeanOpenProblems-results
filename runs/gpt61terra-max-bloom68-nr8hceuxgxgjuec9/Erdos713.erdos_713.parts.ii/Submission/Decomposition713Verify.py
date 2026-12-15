#!/usr/bin/env python3
"""Finite checks for Decomposition713.md (not a proof of the theorems).

Checks the C4-flower deletion algorithm, projective-plane twin and polarity
blowup obstructions, and the numerical switching model. Copies are non-induced.
"""
from itertools import combinations
from math import comb, exp, sqrt
from random import Random


def adj_from_edges(n, edges):
    a = [set() for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < v < n
        a[u].add(v)
        a[v].add(u)
    return a


def remove(a, u, v):
    a[u].discard(v)
    a[v].discard(u)


def rooted_c4_petals(a, v):
    petals = set()
    for x, y in combinations(sorted(a[v]), 2):
        for w in a[x] & a[y]:
            if w != v:
                petals.add(frozenset((x, y, w)))
    return sorted(petals, key=lambda s: tuple(sorted(s)))


def flower_found(a, t):
    def search(petals, start, used, left):
        if left == 0:
            return True
        for i in range(start, len(petals)):
            p = petals[i]
            if not (p & used) and search(petals, i + 1, used | p, left - 1):
                return True
        return False
    return any(search(rooted_c4_petals(a, v), 0, frozenset(), t)
               for v in range(len(a)))


def all_c4(a):
    # A cycle is recorded by its four edges, not merely by its vertex set:
    # a K4 has three different (non-induced) C4s.
    result = set()
    n = len(a)
    for x, y in combinations(range(n), 2):
        for u, v in combinations(sorted(a[x] & a[y]), 2):
            edges = frozenset(tuple(sorted(z)) for z in
                              ((x, u), (u, y), (y, v), (v, x)))
            assert len(edges) == 4
            result.add(edges)
    return result


def matching_number_at_most(edges, limit):
    def search(i, used, left):
        if left == 0:
            return True
        for j in range(i, len(edges)):
            u, v = edges[j]
            if u not in used and v not in used:
                if search(j + 1, used | {u, v}, left - 1):
                    return True
        return False
    return not search(0, set(), limit + 1)


def flower_deletion_test(original, t):
    """Implement the explicit O_t(n)-edge deletion in the mathematical note."""
    assert not flower_found(original, t)
    n, d, K = len(original), t - 1, 3 * t
    a = [set(s) for s in original]
    heavy = [(u, v, frozenset(a[u] & a[v]))
             for u, v in combinations(range(n), 2) if len(a[u] & a[v]) >= K]
    shadow_degree = [0] * n
    for u, v, _ in heavy:
        shadow_degree[u] += 1
        shadow_degree[v] += 1
    assert max(shadow_degree, default=0) <= d
    for x in range(n):
        e = [(u, v) for u, v, _ in heavy if u in a[x] and v in a[x]]
        assert matching_number_at_most(e, d)
        assert len(e) <= 2 * d * d
    assert sum(len(S) for _, _, S in heavy) <= 2 * d * d * n

    for u, v, S in heavy:
        for w in S:
            remove(a, u, w)
    assert all(len(a[u] & a[v]) < K for u, v in combinations(range(n), 2))

    conflicts = set()
    for v in range(n):
        used = set()
        for petal in rooted_c4_petals(a, v):
            if not (used & petal):
                used.update(petal)
        assert len(used) <= 3 * d
        assert all(used & petal for petal in rooted_c4_petals(a, v))
        for w in used:
            conflicts.add(tuple(sorted((v, w))))
    assert len(conflicts) <= 3 * d * n
    for u, v in conflicts:
        remove(a, u, v)

    surviving = all_c4(a)
    for cycle in surviving:
        vs = set().union(*(set(e) for e in cycle))
        assert len(vs) == 4
        diagonal_pairs = set(combinations(sorted(vs), 2)) - set(cycle)
        assert diagonal_pairs & conflicts
    assert len(surviving) <= len(conflicts) * comb(K - 1, 2)
    for cycle in surviving:
        u, v = min(cycle)
        remove(a, u, v)
    assert not all_c4(a)
    m0 = sum(map(len, original)) // 2
    m1 = sum(map(len, a)) // 2
    C = 2 * d * d + 3 * d * (1 + comb(K - 1, 2))
    assert m0 - m1 <= C * n


def check_flowers():
    # Exhaustive through 5 vertices and randomized larger tests.  Beyond the
    # forbidden flower's order we test only graphs that avoid the flower.
    cases = 0
    for n in range(6):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            a = adj_from_edges(n, [e for i, e in enumerate(edges) if mask >> i & 1])
            flower_deletion_test(a, 2)
            flower_deletion_test(a, 3)
            cases += 1
    rng = Random(713)
    tested = {2: 0, 3: 0}
    for n in range(7, 13):
        edges = list(combinations(range(n), 2))
        for _ in range(140):
            p = rng.choice((0.12, 0.22, 0.35, 0.55, 0.75))
            a = adj_from_edges(n, [e for e in edges if rng.random() < p])
            for t in (2, 3):
                if not flower_found(a, t):
                    flower_deletion_test(a, t)
                    tested[t] += 1
    # A dense specific host has heavy pairs, exercising the nontrivial first
    # stage: K_{2,12} avoids every two-petal C4 flower.
    a = adj_from_edges(14, [(u, v) for u in (0, 1) for v in range(2, 14)])
    assert not flower_found(a, 2)
    assert len(a[0] & a[1]) >= 6
    flower_deletion_test(a, 2)
    print(f"C4 flower: {cases} exhaustive graphs and {tested} randomized free hosts; heavy case OK")


def bouquet_two(a, root):
    """Two labeled copies of a graph glued at root; return the vertex maps."""
    h = len(a)
    rest = [x for x in range(h) if x != root]
    maps = []
    for c in range(2):
        image = {root: 0}
        image.update({x: 1 + c*(h-1) + i for i, x in enumerate(rest)})
        maps.append(image)
    edges = set()
    for image in maps:
        for u in range(h):
            for v in a[u]:
                if u < v:
                    edges.add(tuple(sorted((image[u], image[v]))))
    return adj_from_edges(2*h-1, sorted(edges)), maps


def cycle_graph(h):
    return adj_from_edges(h, sorted({tuple(sorted((i, (i+1) % h)))
                                     for i in range(h)}))


def ladder_graph(m):
    edges = {(2*i, 2*i+1) for i in range(m)}
    edges.update((2*i+c, 2*(i+1)+c) for i in range(m-1) for c in (0, 1))
    return adj_from_edges(2*m, sorted(edges))


def bridge_double_embedding(a, root, phi):
    """Check the explicit D_r(F) embedding in (F vee F)_s^{vee 2}."""
    h = len(a)
    assert sorted(phi) == list(range(h)) and phi[root] in a[root]
    assert all((v in a[u]) == (phi[v] in a[phi[u]])
               for u in range(h) for v in range(h))
    W, wm = bouquet_two(a, root)
    K, km = bouquet_two(W, wm[0][phi[root]])
    first = [km[0][wm[1][v]] for v in range(h)]
    second = [km[1][wm[0][phi[v]]] for v in range(h)]
    assert len(set(first + second)) == 2*h
    assert second[root] in K[first[root]]  # the bridge
    for u, v in combinations(range(h), 2):
        if v in a[u]:
            assert first[v] in K[first[u]] and second[v] in K[second[u]]


def check_rooted_gluing():
    examples = [
        (adj_from_edges(2, [(0, 1)]), [1, 0]),
        (cycle_graph(4), [(v+1) % 4 for v in range(4)]),
        (cycle_graph(6), [(v+1) % 6 for v in range(6)]),
        (ladder_graph(3), [v ^ 1 for v in range(6)]),
        (ladder_graph(4), [v ^ 1 for v in range(8)]),
    ]
    checked = 0
    for a, phi in examples:
        for root in range(len(a)):
            bridge_double_embedding(a, root, phi)
            checked += 1

    # P3 end-edge gluings: aligning endpoints gives K1,3, reversing gives P4.
    # Enumerate all four-vertex hosts and verify the claimed extremal values.
    ex_star = ex_p4 = 0
    all_edges = list(combinations(range(4), 2))
    for mask in range(1 << len(all_edges)):
        edges = [e for i, e in enumerate(all_edges) if mask >> i & 1]
        g = adj_from_edges(4, edges)
        has_star = any(len(ns) >= 3 for ns in g)
        has_p4 = any(v in g[u] and w in g[v] and x in g[w]
                     for u in range(4) for v in range(4)
                     for w in range(4) for x in range(4)
                     if len({u, v, w, x}) == 4)
        if not has_star:
            ex_star = max(ex_star, len(edges))
        if not has_p4:
            ex_p4 = max(ex_p4, len(edges))
    assert (ex_star, ex_p4) == (4, 3)
    print(f"rooted gluing: {checked} bridge-double embeddings; "
          "P3 edge orientations have extremal numbers 4 and 3 at n=4")


def projective_points(q):
    points = set()
    for x in range(q):
        for y in range(q):
            for z in range(q):
                v = (x, y, z)
                if v == (0, 0, 0):
                    continue
                first = next(a for a in v if a)
                inv = pow(first, -1, q)  # q is prime in these tests
                points.add(tuple((a * inv) % q for a in v))
    return sorted(points)


def twin_plane(q):
    pts = projective_points(q)
    M = q * q + q + 1
    assert len(pts) == M
    incidence = {(i, j) for i, p in enumerate(pts) for j, l in enumerate(pts)
                 if sum(x * y for x, y in zip(p, l)) % q == 0}
    assert len(incidence) == M * (q + 1)
    edges = []
    for i, j in incidence:
        for c in (0, 1):
            edges.append((2 * i + c, 2 * M + j))
    a = adj_from_edges(3 * M, sorted(edges))
    for u, v in combinations(range(3 * M), 2):
        codeg = len(a[u] & a[v])
        if u < 2 * M and v < 2 * M:
            assert codeg == (q + 1 if u // 2 == v // 2 else 1)
        elif u >= 2 * M and v >= 2 * M:
            assert codeg == 2
        else:
            assert codeg == 0
    # Every K_{2,3} has its 2-side equal to one twin pair, so any two
    # root-preserving copies at a twin have the other twin in common.
    for u, v in combinations(range(3 * M), 2):
        if len(a[u] & a[v]) >= 3:
            assert u < 2 * M and v < 2 * M and u // 2 == v // 2
    before = sum(map(len, a)) // 2
    for i in range(M):
        neighbors = sorted(a[2 * i] & a[2 * i + 1])
        for w in neighbors[2:]:
            remove(a, 2 * i, w)
    after = sum(map(len, a)) // 2
    assert before - after == M * (q - 1)
    assert all(len(a[u] & a[v]) <= 2 for u, v in combinations(range(3 * M), 2))
    # The same number is a lower bound because the M twin groups have
    # disjoint incident edge sets and each must lose at least q-1 edges.
    print(f"twin PG(2,{q}): n={3*M}, edges={before}, exact deletions to K2,3-free={before-after}")


def polarity_blowup(q, b):
    """Check the sharp-density H-free blowup, using k=1 and prime q.

    The base polarity graph is C4-free; the b-blowup avoids b rooted copies
    of K_{2,b+1}. The proof of the asymptotic claim is in the note.
    """
    pts = projective_points(q)
    M = q*q + q + 1
    assert len(pts) == M and b >= 2
    base_edges = [(i, j) for i, j in combinations(range(M), 2)
                  if sum(x*y for x, y in zip(pts[i], pts[j])) % q == 0]
    base = adj_from_edges(M, base_edges)
    assert all(len(base[i] & base[j]) <= 1 for i, j in combinations(range(M), 2))
    loops = sum(sum(x*x for x in p) % q == 0 for p in pts)
    m0 = len(base_edges)
    assert 2*m0 == M*(q+1) - loops

    edges = [(b*i + c, b*j + d) for i, j in base_edges
             for c in range(b) for d in range(b)]
    g = adj_from_edges(b*M, edges)
    # A K_{2,b+1} pair must lie in one group. Each root has at most b-1
    # possible partners, so b root-disjoint petals are impossible.
    for u, v in combinations(range(b*M), 2):
        codeg = len(g[u] & g[v])
        if u // b == v // b:
            assert codeg == b * len(base[u // b])
        else:
            assert codeg <= b
        if codeg >= b + 1:
            assert u // b == v // b

    pair_need = sum(max(len(g[b*i] & g[b*i+1]) - b, 0) for i in range(M))
    # Each deleted edge can satisfy requirements of at most two clone groups.
    assert pair_need >= 2*b*m0 - b*M
    lower = (pair_need + 1) // 2
    assert lower >= b*m0 - (b*M)//2

    # Keep b disjoint copies of the base as an explicit F-free outcome.
    after = [set(x) for x in g]
    for i, j in base_edges:
        for c in range(b):
            for d in range(b):
                if c != d:
                    remove(after, b*i+c, b*j+d)
    assert all(len(after[u] & after[v]) <= b
               for u, v in combinations(range(b*M), 2))
    deleted = sum(map(len, g))//2 - sum(map(len, after))//2
    assert deleted == (b*b-b)*m0 and lower <= deleted
    if b == 2:
        # The construction attains the necessary count up to O(M).
        assert 2*m0 - M <= lower <= deleted == 2*m0
    print(f"polarity q={q}, clones={b}: n={b*M}, edges={b*b*m0}, "
          f"F-free deletions between {lower} and {deleted}")


def phi(t, active):
    if t < 1:
        return 0.0
    start = 1.0
    j = 0
    while t > 3 * start:
        start *= 3
        j += 1
    return 0.1 * max(0.0, min(t - start, 3 * start - t)) if j % 2 == active else 0.0


def check_switching():
    alpha, eps, C = sqrt(2), 0.1, 20.0
    beta = 2 - alpha - eps
    assert alpha - eps > 1 and beta > 0 and C * beta >= 8
    rng = Random(17)
    for _ in range(5000):
        t, s = sorted((rng.uniform(0, 500), rng.uniform(0, 500)))
        for active in (0, 1):
            # Between any two logarithmic scales the log slope is in
            # [alpha-eps, alpha+eps].
            diff = alpha * (s - t) - (phi(s, active) - phi(t, active))
            assert (alpha - eps) * (s - t) - 1e-9 <= diff
            assert diff <= (alpha + eps) * (s - t) + 1e-9
        assert min(phi(t, 0), phi(t, 1)) == 0
        assert max(phi(t, 0), phi(t, 1)) <= eps*t/2 + 1e-9
        assert max(alpha*t-phi(t, 0), alpha*t-phi(t, 1)) == alpha*t
    for j in range(8):
        t = 2 * (3 ** j)
        active, inactive = j % 2, 1 - (j % 2)
        assert abs(phi(t, active) - eps * 3**j) < 1e-8
        assert abs(phi(t, active) / t - eps/2) < 1e-12
        assert phi(t, inactive) == 0
        if j >= 6:
            assert exp(-phi(t, active)) < 1e-20
    print("switching profiles: slope, envelope, deep alternating dips and budget constants OK")


def main():
    check_flowers()
    check_rooted_gluing()
    for q in (2, 3, 5):
        twin_plane(q)
    for q, b in ((2, 2), (3, 2), (5, 2), (7, 2), (3, 3), (5, 3)):
        polarity_blowup(q, b)
    check_switching()
    print("All finite checks passed.")


if __name__ == '__main__':
    main()
