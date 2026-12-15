#!/usr/bin/env python3
"""Finite falsification checks for PairedSparse184Obstruction.md.

These computations do not prove the asymptotic probabilistic theorem.
Only Python's standard library is used.
"""
from itertools import combinations, product
from math import sqrt
from random import Random

rng = Random(1842026)


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def all_pairings(vertices):
    vertices = tuple(vertices)
    if not vertices:
        yield ()
        return
    a = vertices[0]
    for j in range(1, len(vertices)):
        b = vertices[j]
        rem = vertices[1:j] + vertices[j + 1:]
        for rest in all_pairings(rem):
            yield ((a, b),) + rest


def partner_map(pairs):
    ret = {}
    for a, b in pairs:
        assert a not in ret and b not in ret
        ret[a], ret[b] = b, a
    return ret


def discrepancy(support, edges, pairs):
    ans = 0
    for a, b in pairs:
        for v in support:
            if v != a and v != b:
                ans += (edge(a, v) in edges) != (edge(b, v) in edges)
    return ans


def neighbors(n, edges):
    ns = [set() for _ in range(n)]
    for u, v in edges:
        ns[u].add(v)
        ns[v].add(u)
    return ns


def private(ns, u, mates):
    ans = ns[u] - set(mates)
    for w in mates:
        ans = ans - ns[w]
    return ans


def exhaustive_single_piece():
    n = 5
    possible = list(combinations(range(n), 2))
    checks = 0
    for mask in range(1 << len(possible)):
        E = {e for j, e in enumerate(possible) if mask >> j & 1}
        ns = neighbors(n, E)
        for unmatched in range(n):
            support = set(range(n))
            for pairs in all_pairings(sorted(support - {unmatched})):
                pm = partner_map(pairs)
                P = sum(len(private(ns, u, [pm[u]] if u in pm else []))
                        for u in range(n))
                D = discrepancy(support, E, pairs)
                assert P == D + len(ns[unmatched]), (E, pairs, unmatched, P, D)
                checks += 1
    return checks


def random_pairing(support):
    xs = list(support)
    rng.shuffle(xs)
    return tuple(zip(xs[0:len(xs) - 1:2], xs[1:len(xs):2]))


def random_cover_checks(trials=500):
    categories = [0, 0, 0]  # discrepancy, unmatched, sparse
    repeated = overlaps = positive_private = 0
    for _ in range(trials):
        n = rng.randint(7, 16)
        all_e = list(combinations(range(n), 2))
        E = {e for e in all_e if rng.random() < 0.53}
        ns = neighbors(n, E)
        pieces = []  # (support, edges, pair map or None, pairing)
        base_support = set(rng.sample(range(n), rng.randrange(3, n + 1)))
        base_pairs = random_pairing(base_support)
        # First two pieces repeat their partners.  Other supports are arbitrary.
        for j in range(rng.randrange(2, 6)):
            if j < 2:
                S, pairs = base_support.copy(), base_pairs
            else:
                S = set(rng.sample(range(n), rng.randrange(2, n + 1)))
                pairs = random_pairing(S)
            assert len(S) - 2 * len(pairs) <= 1
            EE = {e for e in E if e[0] in S and e[1] in S and rng.random() < .67}
            pieces.append((S, EE, partner_map(pairs), pairs))
        # Cover every edge using sparse single-edge pieces.  Many overlap the
        # paired pieces; a second copy tests overlapping sparse covers as well.
        for e in E:
            pieces.append((set(e), {e}, None, ()))
            if rng.random() < .08:
                pieces.append((set(e), {e}, None, ()))
        overlaps += sum(1 for e in E if sum(e in p[1] for p in pieces) > 1)
        L = sum(len(S) for S, _, _, _ in pieces)
        D = sum(discrepancy(S, EE, pairs) for S, EE, pm, pairs in pieces if pm is not None)
        sparse_edges = sum(len(EE) for S, EE, pm, pairs in pieces if pm is None)
        unmatched_cap = sum(len(S) - 1 for S, EE, pm, pairs in pieces
                            if pm is not None and len(pm) < len(S))
        epsilon = rng.choice((0.3, 0.7, 1.0, 1.7, 2.3))
        gamma = min(epsilon, 1.0)
        K = max([len(EE) / len(S) ** (2 - epsilon)
                 for S, EE, pm, pairs in pieces if pm is None] or [0.0])
        b = rng.randrange(0, 6)
        ts, mates = [], []
        for u in range(n):
            ps = [pm[u] for S, EE, pm, pairs in pieces
                  if pm is not None and u in pm]
            t = sum(pm is not None and u in S for S, EE, pm, pairs in pieces)
            repeated += len(ps) - len(set(ps))
            ts.append(t)
            mates.append(set(ps))
        used_disc = set()
        directed_count = 0
        assigned_cat = [0, 0, 0]
        for u in range(n):
            if ts[u] > b:
                continue
            for v in private(ns, u, mates[u]):
                directed_count += 1
                choices = [i for i, (S, EE, pm, pairs) in enumerate(pieces)
                           if edge(u, v) in EE]
                assert choices
                i = rng.choice(choices)
                S, EE, pm, pairs = pieces[i]
                if pm is None:
                    cat = 2
                elif u not in pm:
                    cat = 1
                else:
                    w = pm[u]
                    assert w in mates[u] and w != v and edge(w, v) not in E
                    key = (i, edge(u, w), v)
                    assert key not in used_disc
                    used_disc.add(key)
                    cat = 0
                assigned_cat[cat] += 1
                categories[cat] += 1
        positive_private += directed_count > 0
        assert assigned_cat[0] <= D
        assert assigned_cat[1] <= unmatched_cap <= L
        assert assigned_cat[2] <= 2 * sparse_edges
        assert directed_count <= D + L + 2 * sparse_edges
        assert sparse_edges <= K * L * n ** (1 - gamma) + 1e-9
        # Compute the exact q for small b; the charging bound also works when
        # it is zero and when the support expression is negative.
        if b <= 2:
            q = n
            for u in range(n):
                others = [x for x in range(n) if x != u]
                for k in range(b + 1):
                    for T in combinations(others, k):
                        q = min(q, len(private(ns, u, T)))
            light = sum(t <= b for t in ts)
            assert directed_count >= q * light
            assert light + 1e-9 >= max(0, n - L / (b + 1))
            assert q * max(0, n - L / (b + 1)) <= D + L + 2 * K * L * n ** (1 - gamma) + 1e-8
    assert min(categories) > 0, categories
    assert repeated and overlaps and positive_private
    return categories, repeated, overlaps, positive_private


def grid_checks():
    dimensions = [(), (1,), (2,), (2, 2), (2, 2, 2), (3, 3),
                  (3, 3, 2), (7, 2), (8, 2, 2), (17, 2, 2),
                  (2, 2, 2, 2, 2), (3, 2, 2, 2), (4, 1, 3)]
    checked = 0
    for dims in dimensions:
        X = list(product(*(range(r) for r in dims)))
        s = len(X)
        large = [j for j, r in enumerate(dims) if r > sqrt(s)]
        assert len(large) <= 1
        for full in (False, True):
            small_edges, big = set(), {}
            for x in X:
                for j, r in enumerate(dims):
                    for yj in range(x[j] + 1, r):
                        y = x[:j] + (yj,) + x[j + 1:]
                        if not full and rng.random() > .48:
                            continue
                        e = (x, y)
                        if j in large:
                            fiber = x[:j] + x[j + 1:]
                            big.setdefault(fiber, set()).add(e)
                        else:
                            small_edges.add(e)
            sum_small_r = sum(r for j, r in enumerate(dims) if r > 1 and j not in large)
            assert len(small_edges) <= s * sum_small_r / 2 + 1e-9
            assert len(small_edges) <= 2 * s ** 1.75 + 1e-9
            all_edges = set(small_edges)
            for edges in big.values():
                assert not (all_edges & edges)
                all_edges.update(edges)
            if full:
                assert len(all_edges) == s * sum(r - 1 for r in dims) // 2
            fiber_support = s if large else 0
            assert s + fiber_support <= 2 * s
            # Fibers may be independently varying; exact edge partition and
            # both sparse exponents are checked for the small-direction union.
            for epsilon in (.1, .25, .6, 1.5):
                e0 = min(epsilon, .25)
                assert len(small_edges) <= 2 * s ** (2 - e0) + 1e-9
            checked += 1
    return checked


def random_private_min(n=256, max_b=2):
    masks = [0] * n
    for u in range(n):
        for v in range(u + 1, n):
            if rng.getrandbits(1):
                masks[u] |= 1 << v
                masks[v] |= 1 << u
    q0 = min(x.bit_count() for x in masks)
    q1 = q0
    q2 = q0
    for u in range(n):
        for a in range(n):
            if a == u:
                continue
            one = masks[u] & ~masks[a] & ~(1 << a)
            q1 = min(q1, one.bit_count())
            if max_b >= 2:
                for b in range(a + 1, n):
                    if b != u:
                        two = one & ~masks[b] & ~(1 << b)
                        q2 = min(q2, two.bit_count())
    assert q0 >= q1 >= q2 >= 0
    return q0, q1, q2


def main():
    exact = exhaustive_single_piece()
    cats, repeats, overlaps, positive = random_cover_checks()
    grids = grid_checks()
    mins = random_private_min()
    print(f'exhaustive single-piece identities: {exact}')
    print(f'random overlapping covers: 500; discrepancy/unmatched/sparse charges: {cats}')
    print(f'repeated partners: {repeats}; overlapping covered edges: {overlaps}; cases with private edges: {positive}')
    print(f'Cartesian and variable-fiber grid expansions: {grids}')
    print(f'random G(256,1/2), exact min private-neighbor counts for b=0,1,2: {mins}')
    print('All checks passed.  Finite checks do not prove the asymptotic claims.')


if __name__ == '__main__':
    main()
