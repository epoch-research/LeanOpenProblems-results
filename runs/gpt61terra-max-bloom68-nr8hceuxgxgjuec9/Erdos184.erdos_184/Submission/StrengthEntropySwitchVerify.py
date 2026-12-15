#!/usr/bin/env python3
"""Finite, exact checks for StrengthEntropySwitchResearch.md.

Uses the Python standard library only.  The infinite results have separate
proofs in the note; finite testing is not used as an asymptotic proof.
"""
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, permutations
from math import log
from random import Random


def ed(x, y):
    assert x != y
    return (x, y) if x < y else (y, x)


def cycle_edges(c):
    assert len(c) >= 3 and len(set(c)) == len(c)
    return {ed(c[i], c[(i + 1) % len(c)]) for i in range(len(c))}


def components(n, edges):
    p = list(range(n))

    def root(x):
        while p[x] != x:
            p[x] = p[p[x]]
            x = p[x]
        return x

    for x, y in edges:
        x, y = root(x), root(y)
        if x != y:
            p[x] = y
    labels = [root(i) for i in range(n)]
    roots = {x: i for i, x in enumerate(sorted(set(labels)))}
    labels = [roots[x] for x in labels]
    return len(roots), labels


def edge_strengths(n, edges):
    """Brute force induced witnesses, allowing labelled parallel edges.

    For a fixed vertex set adding its missing edges can only increase the
    edge connectivity, so induced witnesses suffice.  Each entry of edges
    is a separate labelled edge, even when endpoint pairs coincide.
    """
    out = [0] * len(edges)
    for mask in range(1 << n):
        verts = [v for v in range(n) if (mask >> v) & 1]
        if len(verts) < 2:
            continue
        inside = [i for i, (x, y) in enumerate(edges)
                  if (mask >> x) & 1 and (mask >> y) & 1]
        if not inside:
            continue
        first, rest = verts[0], verts[1:]
        minimum = len(inside)
        for a in range(1 << len(rest)):
            left = (1 << first)
            for i, x in enumerate(rest):
                if (a >> i) & 1:
                    left |= 1 << x
            if left == mask:
                continue
            cut = sum(((left >> edges[i][0]) & 1) !=
                      ((left >> edges[i][1]) & 1) for i in inside)
            minimum = min(minimum, cut)
        for i in inside:
            out[i] = max(out[i], minimum)
    assert all(k >= 1 for k in out)
    return out


def verify_strength_budget():
    count = 0
    quotient_edges = 0
    for n in range(6):
        possible = list(combinations(range(n), 2))
        for mask in range(1 << len(possible)):
            edges = [e for i, e in enumerate(possible) if (mask >> i) & 1]
            st = edge_strengths(n, edges)
            c, _ = components(n, edges)
            assert sum((Fraction(1, x) for x in st), Fraction(0)) <= n - c
            rank_sum = Fraction(0)
            mass_sum = Fraction(0)
            for j in range(max(st, default=0).bit_length()):
                k = 1 << j
                low = [i for i, x in enumerate(st) if k <= x < 2 * k]
                c0, lab0 = components(n, [edges[i] for i, x in enumerate(st) if x >= k])
                c1, lab1 = components(n, [edges[i] for i, x in enumerate(st) if x >= 2 * k])
                rank = c1 - c0
                mass = sum((Fraction(1, st[i]) for i in low), Fraction(0))
                assert mass <= rank
                assert all(lab0[edges[i][0]] == lab0[edges[i][1]] for i in low)
                assert all(lab1[edges[i][0]] != lab1[edges[i][1]] for i in low)
                qedges = [(lab1[edges[i][0]], lab1[edges[i][1]]) for i in low]
                qst = edge_strengths(c1, qedges)
                assert qst == [st[i] for i in low], (n, edges, st, j, qedges, qst)
                quotient_edges += len(qedges)
                rank_sum += rank
                mass_sum += mass
            assert rank_sum == n - c
            assert mass_sum == sum((Fraction(1, x) for x in st), Fraction(0))
            count += 1
    print(f"strength/rank/quotient: {count} labelled graphs, {quotient_edges} quotient-edge instances")


def walk_2regular(edges):
    adj = {}
    for x, y in edges:
        adj.setdefault(x, []).append(y)
        adj.setdefault(y, []).append(x)
    assert all(len(a) == 2 for a in adj.values())
    unseen = set(adj)
    out = []
    while unseen:
        start = min(unseen)
        c = [start]
        prev = None
        cur = start
        while True:
            a, b = adj[cur]
            nxt = a if a != prev else b
            if nxt == start:
                break
            assert nxt not in c
            c.append(nxt)
            prev, cur = cur, nxt
        assert len(c) >= 3
        unseen.difference_update(c)
        out.append(tuple(c))
    assert set().union(*(cycle_edges(c) for c in out)) == set(edges) if out else not edges
    return out


def walecki_even(n):
    assert n >= 4 and n % 2 == 0
    p = n - 1
    infinity = p
    factors = []
    for i in range(p):
        f = {ed(infinity, i)}
        for a in range(1, n // 2):
            f.add(ed((i + a) % p, (i - a) % p))
        assert len(f) == n // 2
        assert len(set(v for e in f for v in e)) == n
        factors.append(f)
    assert len(set().union(*factors)) == n * (n - 1) // 2
    cycles = []
    for i in range(0, n - 2, 2):
        cc = walk_2regular(factors[i] | factors[i + 1])
        assert len(cc) == 1 and len(cc[0]) == n
        cycles.append(cc[0])
    assert len(cycles) == (n - 2) // 2
    matching = factors[-1]
    return cycles, matching


def piece_map(cycles, matching):
    out = {e: -1 for e in matching}
    for j, c in enumerate(cycles):
        for e in cycle_edges(c):
            assert e not in out
            out[e] = j
    return out


def verify_walecki_probabilities():
    for n in (4, 6, 8):
        cycles, matching = walecki_even(n)
        pm = piece_map(cycles, matching)
        same = single = total = 0
        for perm in permutations(range(n)):
            inv = [0] * n
            for x, y in enumerate(perm):
                inv[y] = x
            a = pm[ed(inv[0], inv[1])]
            b = pm[ed(inv[2], inv[3])]
            same += a >= 0 and a == b
            single += a == -1
            total += 1
        assert Fraction(same, total) == Fraction(2, n - 1)
        assert Fraction(single, total) == Fraction(1, n - 1)
        print(f"unconditioned Walecki n={n}: P[same]={Fraction(same,total)}, P[matching]={Fraction(single,total)}")

    # Check the fixed-matching orbit bound by exhausting all automorphisms
    # for n=8,10,12. The theorem uses the simpler 4/n bound only for n>=16.
    for n in (8, 10, 12):
        cycles, matching = walecki_even(n)
        pm = piece_map(cycles, matching)
        source = sorted(matching)
        target = [(2 * i, 2 * i + 1) for i in range(n // 2)]
        same = total = 0
        for pp in permutations(range(n // 2)):
            for bits in range(1 << (n // 2)):
                mapping = {}
                for i, (x, y) in enumerate(source):
                    a, b = target[pp[i]]
                    if (bits >> i) & 1:
                        a, b = b, a
                    mapping[x], mapping[y] = a, b
                inv = [0] * n
                for x, y in mapping.items():
                    inv[y] = x
                a = pm[ed(inv[0], inv[2])]
                b = pm[ed(inv[4], inv[6])]
                assert a >= 0 and b >= 0
                same += a == b
                total += 1
        upper = Fraction(2 * (n - 3), (n - 4) * (n - 6))
        assert Fraction(same, total) <= upper
        print(f"fixed-matching n={n}: P[same]={Fraction(same,total)} <= {upper}")


def cube_isoperimetry():
    n = 16
    adj = [sum(1 << (v ^ (1 << j)) for j in range(4)) for v in range(n)]
    counts = [0] * (1 << n)
    for mask in range(1, 1 << n):
        bit = mask & -mask
        v = bit.bit_length() - 1
        before = mask ^ bit
        counts[mask] = counts[before] + (adj[v] & before).bit_count()
        u = mask.bit_count()
        # 2e <= u log_2 u, checked exactly with integer powers.
        assert (1 << (2 * counts[mask])) <= u ** u
    print("hypercube entropy inequality: all 65,535 nonempty subsets of Q_4")


def dyadic_graph(n, selected=None, match_style="cube"):
    h = n.bit_length() - 1
    assert n == 1 << h and h >= 4
    t = h - 2
    stars = {}
    cross = set()
    nxt = n
    for j in range(1, t + 1):
        k = 1 << j
        for start in range(0, n, k):
            if selected is not None and (j, start) not in selected:
                continue
            stars[j, start] = nxt
            cross.update(ed(nxt, x) for x in range(start, start + k))
            nxt += 1

    all_levels = {}
    # Build the matching system for *all* blocks so that the even-level
    # cycle construction is available when every star is present.
    for j in range(1, t + 1):
        k = 1 << j
        for start in range(0, n, k):
            if match_style == "cube" or j % 2 == 1:
                pairs = [ed(start + x, start + x + k // 2) for x in range(k // 2)]
            else:
                left = sorted(all_levels[j - 1, start])
                right = sorted(all_levels[j - 1, start + k // 2])
                assert len(left) == len(right) == k // 4
                pairs = []
                for i, ((a, b), (c, d)) in enumerate(zip(left, right)):
                    a_next = left[(i + 1) % len(left)][0]
                    pairs.extend((ed(b, c), ed(d, a_next)))
            assert len(pairs) == k // 2
            assert len(set(v for e in pairs for v in e)) == k
            assert all((x - start < k // 2) != (y - start < k // 2) for x, y in pairs)
            all_levels[j, start] = pairs

    owner = {}
    star_edges = {}
    for (j, start), v in stars.items():
        pairs = all_levels[j, start]
        star_edges[v] = pairs
        for e in pairs:
            assert e not in owner
            owner[e] = v
    fprime = {ed(x, x ^ (1 << t)) for x in range(n)}
    assert len(fprime) == n // 2 and not (fprime & owner.keys())
    # Every matched star lies in one 2^t block, and F' exits that block.
    pair_id = {}
    for i, (x, y) in enumerate(sorted(fprime)):
        pair_id[x] = pair_id[y] = i
    for pairs in star_edges.values():
        assert len({pair_id[x] for e in pairs for x in e}) == 2 * len(pairs)
    return t, stars, cross, owner, star_edges, fprime, all_levels, nxt


def random_factor_with_matching(n, target, rng):
    cycles, old = walecki_even(n)
    source, dest = sorted(old), sorted(target)
    rng.shuffle(dest)
    mapping = {}
    for (x, y), (a, b) in zip(source, dest):
        if rng.randrange(2):
            a, b = b, a
        mapping[x], mapping[y] = a, b
    return [tuple(mapping[x] for x in c) for c in cycles]


def collision_cost(cycles, owner):
    counts = Counter()
    for i, c in enumerate(cycles):
        for e in cycle_edges(c):
            if e in owner:
                counts[owner[e], i] += 1
    x = sum(v * (v - 1) // 2 for v in counts.values())
    r = sum(max(0, v - 1) for v in counts.values())
    assert r <= x
    return x, r, counts


def split_closed_trail(walk):
    assert walk[0] == walk[-1]
    stack = [walk[0]]
    where = {walk[0]: 0}
    out = []
    for v in walk[1:]:
        if v not in where:
            where[v] = len(stack)
            stack.append(v)
        else:
            i = where[v]
            c = tuple(stack[i:])
            assert len(c) >= 3 and len(set(c)) == len(c)
            out.append(c)
            for x in stack[i + 1:]:
                del where[x]
            stack = stack[:i + 1]
    assert stack == [walk[0]]
    assert sum(len(c) for c in out) == len(walk) - 1
    return out


def insert_stars(cycles, owner, counts):
    out = []
    for i, c in enumerate(cycles):
        walk = [c[0]]
        for j, x in enumerate(c):
            y = c[(j + 1) % len(c)]
            assert walk[-1] == x
            e = ed(x, y)
            if e in owner:
                walk.append(owner[e])
            walk.append(y)
        cc = split_closed_trail(walk)
        r = sum(max(0, k - 1) for (v, ci), k in counts.items() if ci == i)
        assert len(cc) <= 1 + r
        out.extend(cc)
    return out


def greedy_partition(edges):
    rem = set(edges)
    cyc, single = [], []
    while rem:
        e = min(rem)
        rem.remove(e)
        x, y = e
        adj = {}
        for a, b in rem:
            adj.setdefault(a, []).append(b)
            adj.setdefault(b, []).append(a)
        todo, parent = deque([x]), {x: None}
        while todo and y not in parent:
            a = todo.popleft()
            for b in adj.get(a, ()):
                if b not in parent:
                    parent[b] = a
                    todo.append(b)
        if y not in parent:
            single.append(e)
            continue
        path = [y]
        while path[-1] != x:
            path.append(parent[path[-1]])
        path.reverse()
        for a, b in zip(path, path[1:]):
            rem.remove(ed(a, b))
        assert len(path) >= 3
        cyc.append(tuple(path))
    return cyc, single


def check_partition(graph_edges, cycles, singles):
    seen = set()
    for c in cycles:
        ee = cycle_edges(c)
        assert len(ee) == len(c) and ee <= graph_edges and not (ee & seen)
        seen.update(ee)
    for e in singles:
        e = ed(*e)
        assert e in graph_edges and e not in seen
        seen.add(e)
    assert seen == graph_edges, (len(seen), len(graph_edges), len(graph_edges - seen))


def arbitrary_clique_switch_tests():
    """Check (11)--(13) beyond the special dyadic examples."""
    rng = Random(1840326)
    s = 6
    base_cycles, base_match = walecki_even(s)
    possible = list(combinations(range(s), 2))
    tested = 0
    for case in range(80):
        count_i = 1 + rng.randrange(7)
        available = set(possible)
        owner = {}
        per_v = {}
        cross = set()
        unmatched = set()
        for v in range(s, s + count_i):
            candidates = list(available)
            rng.shuffle(candidates)
            used = set()
            pairs = []
            for e in candidates:
                if not (set(e) & used) and rng.randrange(2):
                    pairs.append(e)
                    used.update(e)
                    available.remove(e)
                    owner[e] = v
                    cross.update(ed(v, x) for x in e)
            per_v[v] = pairs
            for x in range(s):
                if x not in used and rng.randrange(3) == 0:
                    cross.add(ed(v, x))
                    unmatched.add(ed(v, x))
        outside_edges = {ed(x, y) for x, y in combinations(range(s, s + count_i), 2)
                         if rng.randrange(3) == 0}
        sq = sum(len(p) ** 2 for p in per_v.values())
        scores = []
        best = None
        for perm in permutations(range(s)):
            cycles = [tuple(perm[x] for x in c) for c in base_cycles]
            matching = {ed(perm[x], perm[y]) for x, y in base_match}
            x, r, counts = collision_cost(cycles, owner)
            a = len(matching & owner.keys())
            scores.append(a + x)
            if best is None or a + x < best[0]:
                best = (a + x, cycles, matching, r, counts)
        assert Fraction(sum(scores), len(scores)) == Fraction(sq, s - 1)
        assert best[0] <= Fraction(sq, s - 1)
        _, base, matching, r, counts = best
        outcycles = insert_stars(base, owner, counts)
        cyc_s, one_s = greedy_partition(owner.keys())
        outcycles.extend(cyc_s)
        singles = list(one_s) + list(unmatched) + list(outside_edges)
        for e in matching:
            if e in owner:
                v = owner[e]
                singles.extend(ed(v, x) for x in e)
            else:
                singles.append(e)
        graph_edges = set(possible) | cross | outside_edges
        check_partition(graph_edges, outcycles, singles)
        rhs = (len(cyc_s) + len(one_s) + len(outside_edges) + len(unmatched)
               + s - 1 + Fraction(sq, s - 1))
        assert len(outcycles) + len(singles) <= rhs
        tested += 1
    print(f"general clique switch: {tested} random instances, all 720 relabellings each")


def dyadic_switch_tests():
    rng = Random(1842026)
    for h in (4, 5, 6, 7):
        n = 1 << h
        (t, stars, cross, owner, star_edges, target, levels, end) = dyadic_graph(n, match_style="geometric")
        assert end == 2 * n - 4
        assert len(cross) == n * t
        assert len(owner) == n * t // 2
        pair_sum = sum(len(a) * (len(a) - 1) // 2 for a in star_edges.values())
        assert pair_sum == n * ((1 << t) - 1 - t) // 4
        assert 16 * pair_sum <= n * n
        for attempt in range(2000):
            base = random_factor_with_matching(n, target, rng)
            x, r, counts = collision_cost(base, owner)
            if 4 * x <= n:
                break
        else:
            raise AssertionError("did not find the guaranteed low-collision factorization")
        outcycles = insert_stars(base, owner, counts)
        for j in range(2, t + 1, 2):
            layer = set()
            for start in range(0, n, 1 << j):
                layer.update(levels[j, start])
                layer.update(levels[j - 1, start])
                layer.update(levels[j - 1, start + (1 << (j - 1))])
            cc = walk_2regular(layer)
            assert len(cc) == n // (1 << j)
            assert all(len(c) == 1 << j for c in cc)
            outcycles.extend(cc)
        singles = []
        if t % 2:
            last = set()
            for start in range(0, n, 1 << t):
                last.update(levels[t, start])
            cc = walk_2regular(last | target)
            assert all(len(c) >= 4 and len(c) % 2 == 0 for c in cc)
            assert len(cc) <= n // 4
            outcycles.extend(cc)
        else:
            singles.extend(sorted(target))
        graph_edges = set(combinations(range(n), 2)) | cross
        check_partition(graph_edges, outcycles, singles)
        assert 3 * len(outcycles) <= 4 * n
        residual = Counter(v for e in singles for v in e)
        assert max(residual.values(), default=0) <= 1
        assert t % 2 == 0 or not singles
        print(f"full star h={h}: vertices={end}, low-layer edges={len(cross)}, cycles={len(outcycles)}, "
              f"singletons={len(singles)}, X={x}, R={r}, trials={attempt+1}")

        # A random subfamily: use bit-flip matchings, so S is a subgraph of Q_h.
        chosen = {(j, start) for j in range(1, t + 1)
                  for start in range(0, n, 1 << j) if rng.randrange(2)}
        (tt, stars, cross, owner, star_edges, target, levels, end) = dyadic_graph(n, chosen, "cube")
        assert tt == t
        for e in owner:
            z = e[0] ^ e[1]
            assert z and not (z & (z - 1))
        for attempt in range(2000):
            base = random_factor_with_matching(n, target, rng)
            x, r, counts = collision_cost(base, owner)
            if 4 * x <= n:
                break
        else:
            raise AssertionError("partial-family factorization search failed")
        outcycles = insert_stars(base, owner, counts)
        cyc_s, one_s = greedy_partition(owner.keys())
        outcycles.extend(cyc_s)
        singles = one_s + sorted(target)
        graph_edges = set(combinations(range(n), 2)) | cross
        check_partition(graph_edges, outcycles, singles)
        assert len(cyc_s) + len(one_s) <= 433 * n
        residual_outside = [v for e in singles for v in e if v >= n]
        assert not residual_outside
        print(f"partial stars h={h}: selected={len(stars)}, cycles={len(outcycles)}, "
              f"singletons={len(singles)}, outsider residual=0, X={x}")


def even_biclique_cycles(a, b):
    assert len(a) >= 2 and len(a) <= len(b) and len(a) % 2 == len(b) % 2 == 0
    r, s = len(a) // 2, len(b) // 2
    out = []
    for j in range(s):
        c = []
        for i in range(r):
            c.extend((a[2 * i], b[2 * ((j + i) % s)],
                      a[2 * i + 1], b[2 * ((j + i) % s) + 1]))
        out.append(tuple(c))
    want = {ed(x, y) for x in a for y in b}
    got = set()
    for c in out:
        ee = cycle_edges(c)
        assert not (ee & got)
        got.update(ee)
    assert got == want
    return out


def high_entropy_tests():
    for h in (4, 5, 6, 7):
        n = 1 << h
        t = h - 2
        cycles, matching = walecki_even(n)
        singles = sorted(matching)
        graph_edges = set(combinations(range(n), 2))
        nxt = n
        for j in range(1, t + 1):
            k = 1 << j
            outside_count = 0
            for start in range(0, n, k):
                a = list(range(nxt, nxt + k // 2))
                nxt += k // 2
                outside_count += len(a)
                b = list(range(start, start + k))
                add = {ed(x, y) for x in a for y in b}
                graph_edges.update(add)
                if j == 1:
                    singles.extend(sorted(add))
                else:
                    cycles.extend(even_biclique_cycles(a, b))
            assert outside_count == n // 2
        assert nxt == n + n * t // 2
        check_partition(graph_edges, cycles, singles)
        residual = Counter(v for e in singles for v in e)
        assert max(residual.values(), default=0) == 2
        assert len(cycles) <= nxt
        assert len(cycles) + len(singles) == n * (t + 3) // 2 - 1
        local_h = n * (log(1 + t / 2) + (t / 2) * log(t + 2))
        global_h = n * (t + 1) / 2 * log(t + 1)
        print(f"high entropy h={h}: vertices={nxt}, Hlocal/n={local_h/nxt:.4f}, "
              f"Hglobal/n={global_h/nxt:.4f}, max residual degree=2")


def main():
    verify_strength_budget()
    verify_walecki_probabilities()
    cube_isoperimetry()
    arbitrary_clique_switch_tests()
    dyadic_switch_tests()
    high_entropy_tests()
    print("all finite checks passed")


if __name__ == "__main__":
    main()
