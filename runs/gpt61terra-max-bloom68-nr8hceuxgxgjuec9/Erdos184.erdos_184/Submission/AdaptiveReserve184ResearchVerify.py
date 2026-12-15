#!/usr/bin/env python3
"""Finite, deterministic checks for AdaptiveReserve184Research.md.

Only Python's standard library is used.  Infinite assertions are proved in
that note; finite enumeration is not a substitute for those proofs.  No Spec
file is read or modified.  Run with --full for an independent Gray-code scan
of all 2^23 base-graph edge subsets and a larger exact tree-routing check.
"""
from __future__ import annotations

import argparse
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb
from random import Random


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def normalize(es):
    result = {edge(*e) for e in es}
    assert len(result) == len(es), (len(result), len(es))
    return result


def adj(n, es):
    a = [set() for _ in range(n)]
    for u, v in es:
        assert 0 <= u < n and 0 <= v < n and u != v
        a[u].add(v)
        a[v].add(u)
    return a


def components(n, es):
    a = adj(n, es)
    unseen = set(range(n))
    out = []
    while unseen:
        start = min(unseen)
        unseen.remove(start)
        stack, block = [start], {start}
        while stack:
            v = stack.pop()
            for w in a[v]:
                if w in unseen:
                    unseen.remove(w)
                    block.add(w)
                    stack.append(w)
        out.append(block)
    return out


def connected(n, es):
    return n <= 1 or len(components(n, es)) == 1


def forest(n, es):
    parent = list(range(n))

    def root(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    for u, v in es:
        x, y = root(u), root(v)
        if x == y:
            return False
        parent[x] = y
    return True


def tree(n, es):
    return len(es) == n - 1 and forest(n, es) and connected(n, es)


def biconnected(n, es):
    if n < 3 or not connected(n, es):
        return False
    for v in range(n):
        a = adj(n, es)
        nodes = set(range(n)) - {v}
        start = next(iter(nodes))
        seen, stack = {start}, [start]
        while stack:
            x = stack.pop()
            for y in a[x]:
                if y != v and y not in seen:
                    seen.add(y)
                    stack.append(y)
        if seen != nodes:
            return False
    return True


def degrees(n, es):
    return [len(z) for z in adj(n, es)]


def triangle_free(n, es):
    a = adj(n, es)
    return all(not (a[u] & a[v]) for u, v in es)


def pedges(p):
    assert len(p) >= 2 and len(set(p)) == len(p), p
    return [edge(u, v) for u, v in zip(p, p[1:])]


def cedges(c):
    assert len(c) >= 3 and len(set(c)) == len(c), c
    return [edge(c[i], c[(i + 1) % len(c)]) for i in range(len(c))]


def graph_path(n, es, s, t):
    """BFS, used only when a path exists or when absence is permitted."""
    a = adj(n, es)
    pred = {s: None}
    queue = deque([s])
    while queue and t not in pred:
        u = queue.popleft()
        for v in sorted(a[u]):
            if v not in pred:
                pred[v] = u
                queue.append(v)
    if t not in pred:
        return None
    result = []
    while t is not None:
        result.append(t)
        t = pred[t]
    return result[::-1]


def verify_cycle_partition(n, es, cycles):
    used = [e for c in cycles for e in cedges(c)]
    assert len(used) == len(set(used))
    assert set(used) == set(es), (len(used), len(es))
    assert all(0 <= v < n for c in cycles for v in c)


def split_path_pair(p, q):
    """Split edge-disjoint equal-endpoint simple paths into simple cycles.

    A connector can meet its source internally.  The first common vertex on
    the current source gives a cycle with one contiguous connector segment.
    """
    p, q = list(p), list(q)
    if q[0] != p[0]:
        q = q[::-1]
    assert p[0] == q[0] and p[-1] == q[-1]
    assert not (set(pedges(p)) & set(pedges(q)))
    i = j = 0
    out = []
    while i < len(p) - 1:
        qpos = {v: z for z, v in enumerate(q[j + 1 :], start=j + 1)}
        k = next(z for z in range(i + 1, len(p)) if p[z] in qpos)
        ell = qpos[p[k]]
        cycle = p[i : k + 1] + list(reversed(q[j + 1 : ell]))
        cedges(cycle)
        out.append(cycle)
        i, j = k, ell
    assert j == len(q) - 1
    assert Counter(e for c in out for e in cedges(c)) == Counter(pedges(p) + pedges(q))
    return out


def verify_routing(n, es, reserve, paths, links, old_cycles=()):
    """Check edge partition, every link, and the actual split into cycles."""
    es, reserve = set(es), set(reserve)
    assert reserve <= es and len(paths) == len(links)
    source = [e for p in paths for e in pedges(p)]
    source += [e for c in old_cycles for e in cedges(c)]
    assert len(source) == len(set(source)) and set(source) == es - reserve
    link_edges, new_cycles = [], []
    for p, q in zip(paths, links):
        assert {p[0], p[-1]} == {q[0], q[-1]}
        qe = pedges(q)
        assert set(qe) <= reserve
        link_edges.extend(qe)
        new_cycles.extend(split_path_pair(p, q))
    assert len(link_edges) == len(set(link_edges))
    used = set(link_edges)
    assert len(new_cycles) <= len(used)
    # All examples here are even.  In an even graph unused reserve is even.
    assert all(d % 2 == 0 for d in degrees(n, es))
    assert all(d % 2 == 0 for d in degrees(n, reserve - used))
    assert len(new_cycles) + len(reserve - used) <= len(reserve)
    return new_cycles


def interlaced_splitting_checks():
    """Exercise actual source/link intersections, including inverted order."""
    p = (0, 1, 2, 3, 4, 9)
    q = (0, 3, 5, 1, 6, 4, 7, 2, 8, 9)
    assert set(p[1:-1]) & set(q[1:-1]) == {1, 2, 3, 4}
    assert [v for v in q if v in set(p[1:-1])] == [3, 1, 4, 2]
    source, reserve = set(pedges(p)), set(pedges(q))
    assert not source & reserve
    cycles = verify_routing(10, source | reserve, reserve, [p], [q])
    assert len(cycles) == 3

    # Exhaust pairs of edge-disjoint simple paths with common endpoints on up
    # to seven labelled vertices.  Reversing half of the links also exercises
    # orientation normalization.  Some pairs interlace at several vertices.
    checked = interlaced = 0
    for n in range(3, 8):
        paths = [(0,) + mid + (n - 1,)
                 for k in range(n - 1)
                 for mid in permutations(range(1, n - 1), k)]
        for a, b in combinations(paths, 2):
            if set(pedges(a)) & set(pedges(b)):
                continue
            shared = set(a[1:-1]) & set(b[1:-1])
            order_a = [v for v in a[1:-1] if v in shared]
            order_b = [v for v in b[1:-1] if v in shared]
            interlaced += order_a != order_b
            split_path_pair(a, b[::-1] if checked % 2 else b)
            checked += 1
    assert checked > 0 and interlaced > 0
    print(f'Path/link splitting: {checked} edge-disjoint pairs, including '
          f'{interlaced} with inverted internal intersection order.')


def source_from_single_representatives(n, cycles, reps):
    assert len(cycles) == len(reps)
    paths, links = [], []
    for c, rep in zip(cycles, reps):
        ee = set(cedges(c))
        assert rep in ee
        p = graph_path(n, ee - {rep}, *rep)
        assert p is not None and len(pedges(p)) == len(ee) - 1
        paths.append(p)
        links.append(list(rep))
    return paths, links


def odd_masks_from_tree(n, es, odd_tree):
    """Enumerate the full all-odd affine cycle space using a tree basis."""
    es = sorted(es)
    index = {e: i for i, e in enumerate(es)}
    assert tree(n, odd_tree) and all(d % 2 for d in degrees(n, odd_tree))
    base = sum(1 << index[e] for e in odd_tree)
    basis = []
    for e in es:
        if e in odd_tree:
            continue
        p = graph_path(n, odd_tree, *e)
        b = (1 << index[e])
        for f in pedges(p):
            b ^= 1 << index[f]
        basis.append(b)
    masks = [base]
    for b in basis:
        masks += [x ^ b for x in masks]
    assert len(set(masks)) == 1 << (len(es) - n + 1)
    return es, masks


def subedges(es, mask):
    return {e for i, e in enumerate(es) if (mask >> i) & 1}


def gray_odd_masks(n, es):
    """Independent full 2^m scan, maintaining vertex-degree parity."""
    incidence = [(1 << u) | (1 << v) for u, v in es]
    target = (1 << n) - 1
    par = gray = 0
    out = set()
    for i in range(1 << len(es)):
        if par == target:
            out.add(gray)
        nxt = i + 1
        if nxt == 1 << len(es):
            break
        j = (nxt & -nxt).bit_length() - 1
        gray ^= 1 << j
        par ^= incidence[j]
    return out


def base_example():
    # a_i = i, b_i = 6+i.  Source is a six-sunlet; reserve is a tree.
    f = (2, 4, 0, 1, 0, 3)
    H = normalize([(i, (i + 1) % 6) for i in range(6)] +
                  [(i, 6 + i) for i in range(6)])
    T = normalize([(6 + i, 7 + i) for i in range(5)] +
                  [(i, 6 + f[i]) for i in range(6)])
    assert not H & T
    G = H | T
    C1 = (0, 6, 4, 10, 11, 5, 9, 3, 7, 1, 2, 8)
    C2 = (0, 1, 10, 9, 8, 7, 6, 2, 3, 4, 5)
    return G, T, H, C1, C2


def base_checks(full):
    G, T, H, C1, C2 = base_example()
    n = 12
    assert len(G) == 23 and degrees(n, G).count(4) == 11
    assert degrees(n, G).count(2) == 1
    assert triangle_free(n, G) and biconnected(n, G)
    assert tree(n, T) and connected(n, H)
    assert all(d % 2 == 1 for d in degrees(n, T))
    assert all(d % 2 == 1 for d in degrees(n, H))
    source = [[6, 0, 1, 7], [8, 2, 3, 9], [10, 4, 5, 11],
              [1, 2], [3, 4], [5, 0]]
    sedges = [e for p in source for e in pedges(p)]
    assert len(sedges) == len(set(sedges)) and set(sedges) == H
    assert Counter(v for p in source for v in (p[0], p[-1])) == Counter(range(n))
    verify_cycle_partition(n, G, [C1, C2])
    reps = [edge(0, 6), edge(0, 1)]
    paths, links = source_from_single_representatives(n, [C1, C2], reps)
    verify_routing(n, G, set(reps), paths, links)

    # Check every all-odd reservoir, not just all-odd trees.  The paper
    # obstruction is the universal endpoint/girth count, not enumeration.
    es, masks = odd_masks_from_tree(n, G, T)
    counts = Counter()
    for mask in masks:
        R = subedges(es, mask)
        J = G - R
        rd, hd = degrees(n, R), degrees(n, J)
        assert all(rd[v] % 2 == hd[v] % 2 == 1 for v in range(n))
        assert all(min(rd[v], hd[v]) == 1 for v in range(n))
        counts[(connected(n, R), connected(n, J), tree(n, R))] += 1
    assert len(masks) == 4096
    assert sum(v for (r, h, t), v in counts.items() if t) == 244
    assert counts[(True, True, True)] == 96
    if full:
        assert gray_odd_masks(n, es) == set(masks)
    print('Base n=12 m=23: 2-connected, triangle-free; 4096 odd reserves; '
          '244 odd spanning trees, 96 with connected complement; two-cycle escape.')
    return G, T, H, C1, C2, es, set(masks)


def cycle_from_2regular(n, es, start):
    a = adj(n, es)
    used_vertices = {v for e in es for v in e}
    assert start in used_vertices and all(len(a[v]) == 2 for v in used_vertices)
    c, prev, v = [], None, start
    while True:
        c.append(v)
        choices = sorted(w for w in a[v] if w != prev)
        nxt = choices[0]
        if nxt == start:
            break
        assert nxt not in c
        prev, v = v, nxt
    assert set(c) == used_vertices and set(cedges(c)) == set(es)
    return c


def even_complete_minus_matching_cycles(k, c, d):
    """Hamilton cycles of K_(2k)-{c_i d_(i+1)} by 1-factors."""
    assert k >= 3 and len(c) == len(d) == k
    q, inf = 2 * k - 1, 2 * k - 1
    mapping = {inf: c[0], 0: d[1]}
    for i in range(1, k):
        mapping[i] = c[i]
        mapping[(-i) % q] = d[(i + 1) % k]
    assert len(mapping) == 2 * k and len(set(mapping.values())) == 2 * k
    n = max(c + d) + 1

    def factor(t):
        ee = [edge(mapping[inf], mapping[t])]
        ee += [edge(mapping[(t + i) % q], mapping[(t - i) % q])
               for i in range(1, k)]
        assert len(ee) == k and len(set(v for e in ee for v in e)) == 2 * k
        return set(ee)

    matching = {edge(c[i], d[(i + 1) % k]) for i in range(k)}
    assert factor(0) == matching
    cycles = []
    for t in range(1, q, 2):
        ee = factor(t) | factor(t + 1)
        cycles.append(cycle_from_2regular(n, ee, c[0]))
    all_edges = {edge(u, v) for u, v in combinations(c + d, 2)} - matching
    verify_cycle_partition(n, all_edges, cycles)
    assert len(cycles) == k - 1 and all(len(x) == 2 * k for x in cycles)
    return all_edges, matching, cycles


def dense_two_sum(k):
    G0, T0, H0, C1, C2 = base_example()
    n = 12 + 2 * k
    c = [12 + i for i in range(k)]
    d = [12 + k + i for i in range(k)]
    B, missing, clique_cycles = even_complete_minus_matching_cycles(k, c, d)
    e1, e2 = edge(0, 8), edge(c[0], c[1])
    x1, x2 = edge(0, c[0]), edge(8, c[1])
    assert e1 in T0 and e1 in cedges(C1) and e2 in B
    G = (G0 - {e1}) | (B - {e2}) | {x1, x2}

    # Connected all-odd tree built from the base tree and an odd sunlet.
    D = normalize([edge(c[i], c[(i + 1) % k]) for i in range(k)] +
                  [edge(c[i], d[i]) for i in range(k)])
    assert D <= B and e2 in D
    Rbad = (T0 - {e1}) | (D - {e2}) | {x1, x2}
    assert tree(n, Rbad) and all(v % 2 == 1 for v in degrees(n, Rbad))
    assert all(v % 2 == 1 for v in degrees(n, G - Rbad))

    # Splice the base C1 to the unique Hamilton cycle containing e2.
    hits = [i for i, L in enumerate(clique_cycles) if e2 in cedges(L)]
    assert len(hits) == 1
    chosen = hits[0]
    p1 = graph_path(n, set(cedges(C1)) - {e1}, 0, 8)
    p2 = graph_path(n, set(cedges(clique_cycles[chosen])) - {e2}, c[0], c[1])
    mixed = p1 + list(reversed(p2))
    rest = [L for i, L in enumerate(clique_cycles) if i != chosen]
    cycles = [C2, mixed] + rest
    verify_cycle_partition(n, G, cycles)
    reps = [edge(0, 1), x1]
    for L in rest:
        e = next(e for e in cedges(L) if c[0] in e)
        reps.append(e)
    assert len(reps) == k and len(set(reps)) == k and forest(n, reps)
    paths, links = source_from_single_representatives(n, cycles, reps)
    verify_routing(n, G, set(reps), paths, links)
    assert len(cycles) == k and len(G) == 23 + 2 * k * (k - 1)
    assert biconnected(n, G) and all(v % 2 == 0 for v in degrees(n, G))
    # The degree bound plus the unique crossing cycle gives the exact optimum k.
    assert degrees(n, G)[c[0]] == 2 * k - 2 and degrees(n, G)[0] == 4
    return G, Rbad, cycles, set(reps), (c, d, e1, e2, x1, x2)


def two_sum_checks(base_es, base_masks):
    for k in (3, 4, 6, 10, 20):
        G, Rbad, cycles, good, extra = dense_two_sum(k)
        print(f'2-sum k={k}: n={12+2*k} m={len(G)}; all-odd tree '
              f'|R|={len(Rbad)}, compatible bistar |R|={len(good)}, '
              f'optimal cycles={len(cycles)}.')

    # Exhaust all global odd-reservoir colorings at k=3; check the 2-cut
    # parity and projection into one of the 4096 independently computed
    # base odd colorings.  Feasibility follows from the paper proof, not this
    # finite enumeration.
    G, Rbad, _, _, extra = dense_two_sum(3)
    c, d, e1, e2, x1, x2 = extra
    es, masks = odd_masks_from_tree(18, G, Rbad)
    index = {e: i for i, e in enumerate(es)}
    bi = {e: i for i, e in enumerate(base_es)}
    projections = Counter()
    for mask in masks:
        z1, z2 = (mask >> index[x1]) & 1, (mask >> index[x2]) & 1
        assert z1 == z2
        bmask = (1 << bi[e1]) if z1 else 0
        for e in base_es:
            if e != e1 and ((mask >> index[e]) & 1):
                bmask |= 1 << bi[e]
        assert bmask in base_masks
        projections[bmask] += 1
    assert len(masks) == 262144 and len(projections) == 4096
    assert set(projections.values()) == {64}
    print('2-sum k=3: all 262144 odd colorings project to odd base '
          'colorings, exactly 64 lifts per base coloring.')


def cyclic_transitions(word):
    return sum(word[i] != word[i - 1] for i in range(len(word)))


def projection_word_check():
    # Compression of a contiguous interval with equal endpoint colors to
    # one edge of that color never creates transitions; this is the only
    # nontrivial colored-cycle fact used by the 2-sum projection.
    checks = 0
    for n in range(3, 11):
        for word in product((0, 1), repeat=n):
            before = cyclic_transitions(word)
            for start in range(n):
                rot = word[start:] + word[:start]
                for length in range(2, n):
                    if rot[0] == rot[length - 1]:
                        after = (rot[0],) + rot[length:]
                        assert cyclic_transitions(after) <= before
                        checks += 1
    print('Colored interval compression:', checks, 'finite binary-word checks.')


def many_block_dense(t):
    """t disjoint odd-reserve obstructions inserted into one dense core."""
    assert t >= 2
    k = t + 1
    c = list(range(k))
    d = list(range(k, 2 * k))
    core, _, core_cycles = even_complete_minus_matching_cycles(k, c, d)
    selected = {edge(c[i], d[i]): i for i in range(t)}
    assert set(selected) <= core
    n = 14 * t + 2
    G0, T0, _, C1, C2 = base_example()
    base_replaced = edge(0, 8)
    base_path = graph_path(12, set(cedges(C1)) - {base_replaced}, 0, 8)
    assert base_path is not None
    G = core - set(selected)
    reserve = set()
    core_path = [c[t]] + c[:t] + d[:t] + [d[t]]
    assert len(core_path) == 2 * k and len(set(core_path)) == 2 * k
    reserve.update(pedges(core_path))
    assert reserve <= G
    blocks, cross_edges = [], []
    for i in range(t):
        offset = 2 * k + 12 * i
        shift = lambda e: edge(offset + e[0], offset + e[1])
        block = {offset + j for j in range(12)}
        x, y = edge(offset, c[i]), edge(offset + 8, d[i])
        G |= {shift(e) for e in G0 - {base_replaced}} | {x, y}
        reserve |= {shift(e) for e in T0 - {base_replaced}} | {x, y}
        blocks.append(block)
        cross_edges.append((x, y))
    assert len(G) == 2 * t * t + 25 * t
    assert tree(n, reserve) and all(x % 2 == 1 for x in degrees(n, reserve))
    assert all(x % 2 == 1 for x in degrees(n, G - reserve))
    assert biconnected(n, G) and all(x % 2 == 0 for x in degrees(n, G))
    for block, cut in zip(blocks, cross_edges):
        assert {e for e in G if (e[0] in block) != (e[1] in block)} == set(cut)

    # Replace every selected core edge by the C1 path in its own block.
    expanded = []
    for cycle in core_cycles:
        out = []
        for j, u in enumerate(cycle):
            v = cycle[(j + 1) % len(cycle)]
            out.append(u)
            e = edge(u, v)
            if e in selected:
                i = selected[e]
                offset = 2 * k + 12 * i
                pp = [offset + x for x in base_path]
                out.extend(pp if u == c[i] else reversed(pp))
        cedges(out)
        expanded.append(out)
    local_cycles = [tuple(2 * k + 12 * i + x for x in C2) for i in range(t)]
    cycles = expanded + local_cycles
    verify_cycle_partition(n, G, cycles)
    assert len(cycles) == 2 * t
    reps = [next(e for e in cedges(cycle) if c[t] in e) for cycle in expanded]
    reps += [edge(2 * k + 12 * i, 2 * k + 12 * i + 1) for i in range(t)]
    assert len(set(reps)) == 2 * t and forest(n, reps)
    paths, links = source_from_single_representatives(n, cycles, reps)
    verify_routing(n, G, set(reps), paths, links)
    rd = degrees(n, reps)
    assert all(any(rd[v] % 2 == 0 for v in block) for block in blocks)
    # Starting from an all-odd edge set, each changed edge can account
    # for at most two newly even vertices.
    assert len(reserve ^ set(reps)) * 2 >= t
    assert degrees(n, G)[c[t]] == 2 * t
    return G, reserve, cycles, set(reps), blocks, cross_edges


def many_block_checks(base_es, base_masks):
    for t in (2, 3, 5, 10, 20):
        G, odd_tree, cycles, R, blocks, cuts = many_block_dense(t)
        print(f'Many blocks t={t}: n={14*t+2} m={len(G)}; odd spanning '
              f'tree |R|={len(odd_tree)}, optimal cycles={len(cycles)}, '
              f'compatible forest |R|={len(R)}, forced even-degree '
              f'anchor vertices >= {len(blocks)}.')
        if t != 2:
            continue
        # For each block, enumerate every all-odd local base coloring and
        # extend it by arbitrary-looking colors outside that block.  This
        # tests the projection even when the rest is not all odd.
        replaced = edge(0, 8)
        checks = 0
        for i, (block, cross) in enumerate(zip(blocks, cuts)):
            offset = 2 * (t + 1) + 12 * i
            local = {e for e in G if e[0] in block and e[1] in block}
            outside = G - local - set(cross)
            for mask in base_masks:
                chosen = subedges(base_es, mask)
                r = {edge(offset + u, offset + v)
                     for u, v in chosen if edge(u, v) != replaced}
                if replaced in chosen:
                    r.update(cross)
                r.update(e for e in outside
                         if (e[0] * 59 + e[1] * 137 + mask) % 5 < 2)
                rd = degrees(14 * t + 2, r)
                assert all(rd[v] % 2 for v in block)
                assert (cross[0] in r) == (cross[1] in r)
                projected = {edge(u - offset, v - offset) for u, v in r & local}
                if cross[0] in r:
                    projected.add(replaced)
                assert projected == chosen
                checks += 1
        assert checks == 8192
        print('Many blocks: 8192 odd local colorings projected correctly '
              'with independently colored outside edges.')


def enumerate_matchings(vs):
    if not vs:
        yield ()
        return
    a = vs[0]
    for i in range(1, len(vs)):
        b = vs[i]
        for rest in enumerate_matchings(vs[1:i] + vs[i + 1:]):
            yield ((a, b),) + rest


def matching_routes_in_tree(n, es, matching):
    used = set()
    for a, b in matching:
        p = graph_path(n, es, a, b)
        if p is None:
            return False
        pp = set(pedges(p))
        if used & pp:
            return False
        used |= pp
    return True


def exact_routing_for_two_forests(n, es, T):
    """Independent exact-cover DP for H=G-T a forest and T a tree.

    Each H path and each T link is unique once its endpoints are selected.
    The graph is even, so a routed path cover uses every tree edge.  Source
    cycles are impossible because H is a forest.
    """
    H = set(es) - set(T)
    assert tree(n, T) and forest(n, H)
    assert all(d % 2 == 0 for d in degrees(n, es))
    es = sorted(es)
    ix = {e: i for i, e in enumerate(es)}
    hm = sum(1 << ix[e] for e in H)
    tm = sum(1 << ix[e] for e in T)
    inc = [[] for _ in es]
    for a, b in combinations(range(n), 2):
        p = graph_path(n, H, a, b)
        if p is None:
            continue
        q = graph_path(n, T, a, b)
        pp = sum(1 << ix[e] for e in pedges(p))
        qq = sum(1 << ix[e] for e in pedges(q))
        for e in pedges(p):
            inc[ix[e]].append((pp, qq))

    @lru_cache(None)
    def rec(hleft, tleft):
        if not hleft:
            return tleft == 0
        best = None
        for i in range(len(es)):
            if (hleft >> i) & 1:
                opts = [(p, q) for p, q in inc[i]
                        if p & hleft == p and q & tleft == q]
                if not opts:
                    return False
                if best is None or len(opts) < len(best):
                    best = opts
        return any(rec(hleft ^ p, tleft ^ q) for p, q in best)

    return rec(hm, tm)


def t_odd_components(n, H, S):
    blocks = components(n, H)
    which = {v: i for i, block in enumerate(blocks) for v in block}
    counts = [0] * len(blocks)
    for u, v in H:
        if (u in S) != (v in S):
            assert which[u] == which[v]
            counts[which[u]] += 1
    return sum(x % 2 for x in counts)


def cut_size(R, S):
    return sum((u in S) != (v in S) for u, v in R)


def two_tree_checks():
    T = normalize([(0, 3), (1, 5), (1, 6), (1, 7), (2, 5),
                   (3, 4), (3, 6), (5, 8), (6, 9)])
    H = normalize([(0, 5), (1, 2), (2, 4), (2, 9), (3, 9),
                   (4, 7), (4, 8), (5, 6), (5, 9)])
    G, n = T | H, 10
    assert not T & H and tree(n, T) and tree(n, H) and biconnected(n, G)
    assert all(x % 2 for x in degrees(n, T) + degrees(n, H))
    ms = list(enumerate_matchings(tuple(range(n))))
    assert len(ms) == 945
    mt = {M for M in ms if matching_routes_in_tree(n, T, M)}
    mh = {M for M in ms if matching_routes_in_tree(n, H, M)}
    assert len(mt) == len(mh) == 81 and not (mt & mh)
    assert not exact_routing_for_two_forests(n, G, T)
    for mask in range(1 << n):
        S = {v for v in range(n) if (mask >> v) & 1}
        assert t_odd_components(n, H, S) <= cut_size(T, S)
    # An unrestricted three-cycle partition, with a different forest reserve,
    # shows that the fixed-tree obstruction is not a graph obstruction.
    cycles = [(0, 3, 4, 2, 1, 5), (1, 6, 3, 9, 2, 5, 8, 4, 7), (5, 6, 9)]
    reps = [edge(0, 3), edge(1, 6), edge(5, 6)]
    verify_cycle_partition(n, G, cycles)
    assert forest(n, reps) and degrees(n, G)[5] == 6
    paths, links = source_from_single_representatives(n, cycles, reps)
    verify_routing(n, G, set(reps), paths, links)
    print('Two odd trees on 10 vertices: 81 vs 81 terminal matchings, '
          'intersection empty; exact unrestricted routing false; all 1024 '
          'component-cut inequalities hold; alternative optimum 3 cycles.')


def theta_graph(r):
    q, x, y = 2 * r - 1, 0, 1
    uv = [(2 + 2 * i, 3 + 2 * i) for i in range(q)]
    branches = [[edge(x, u), edge(u, v), edge(v, y)] for u, v in uv]
    G = {edge(x, y)} | {e for branch in branches for e in branch}
    assert len(G) == 1 + 3 * q
    return 2 + 2 * q, G, branches


def theta_trees(r):
    n, G, branches = theta_graph(r)
    q = len(branches)
    # spine=-1 means the direct xy branch; otherwise one long branch.
    for spine in range(-1, q):
        broken = [i for i in range(q) if i != spine]
        for gaps in product(range(3), repeat=len(broken)):
            removed = {branches[i][g] for i, g in zip(broken, gaps)}
            if spine != -1:
                removed.add(edge(0, 1))
            T = G - removed
            k = sum(g == 1 for g in gaps)
            a = sum(g == 0 for g in gaps)
            b = sum(g == 2 for g in gaps)
            good = (k == 0 or (k == 1 and
                    (spine != -1 or (a % 2 == 0 and b % 2 == 0))))
            yield n, G, T, spine, k, a, b, good


def theta_exact_checks(full):
    for r in (2, 3, 4, 5):
        q = 2 * r - 1
        total = good = 0
        do_dp = r <= 3 or (full and r == 4)
        for n, G, T, spine, k, a, b, predicted in theta_trees(r):
            total += 1
            good += predicted
            assert len(T) == n - 1 and tree(n, T)
            if do_dp:
                actual = exact_routing_for_two_forests(n, G, T)
                assert actual == predicted, (r, spine, k, a, b)
        assert total == 3 ** (q - 1) * (q + 3)
        assert good == 2 ** (q - 2) * (q * q + 2 * q + 4)
        dp_status = 'passed' if do_dp else 'not run'
        print(f'Theta r={r}, q={q}: good/total={good}/{total}; '
              f'exact path/link DP={dp_status}.')


def walecki_odd(r, root, vertices):
    """The r Hamilton cycles on root plus 2r numbered vertices."""
    assert len(vertices) == 2 * r
    mod = 2 * r
    cycles = []
    for t in range(r):
        inds = [t]
        for j in range(1, r):
            inds.extend(((t - j) % mod, (t + j) % mod))
        inds.append((t - r) % mod)
        cycles.append([root] + [vertices[i] for i in inds])
    complete = {edge(a, b) for a, b in combinations([root] + vertices, 2)}
    verify_cycle_partition(max([root] + vertices) + 1, complete, cycles)
    return cycles


def theta_dense_good(r):
    n0, theta, branches = theta_graph(r)
    # A K_(2r+1) is joined to theta at its vertex 0.
    leaves = list(range(n0, n0 + 2 * r))
    n = n0 + 2 * r
    clique = {edge(a, b) for a, b in combinations([0] + leaves, 2)}
    G = theta | clique
    q = len(branches)
    Ttheta = theta - {b[0] for b in branches}
    reserve = Ttheta | {edge(0, v) for v in leaves}
    assert tree(n, reserve) and len(G) == 2 * r * r + 7 * r - 2
    paths = []
    for i in range(0, q - 1, 2):
        paths.append([branches[i][0][1], 0, branches[i + 1][0][1]])
    paths.append([0, branches[-1][0][1]])
    for c in walecki_odd(r, 0, leaves):
        paths.append(c[1:])
    links = [graph_path(n, reserve, p[0], p[-1]) for p in paths]
    verify_routing(n, G, reserve, paths, links)
    assert len(paths) == 2 * r and degrees(n, G)[0] == 4 * r
    assert len(paths) <= n // 2
    return n, G, reserve


def cut_lipschitz_checks():
    n, G, _ = theta_graph(2)
    es = sorted(G)
    rng = Random(184)
    for _ in range(20000):
        mask = rng.randrange(1 << len(es))
        R = subedges(es, mask)
        S = {v for v in range(n) if rng.randrange(2)}
        before = t_odd_components(n, G - R, S) - cut_size(R, S)
        j = rng.randrange(len(es))
        R2 = subedges(es, mask ^ (1 << j))
        after = t_odd_components(n, G - R2, S) - cut_size(R2, S)
        assert abs(before - after) <= 2
    print('Odd-component cut deficiency: 20000 deterministic one-edge '
          'Lipschitz checks.')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--full', action='store_true')
    args = parser.parse_args()
    interlaced_splitting_checks()
    _, _, _, _, _, base_es, base_masks = base_checks(args.full)
    projection_word_check()
    two_sum_checks(base_es, base_masks)
    many_block_checks(base_es, base_masks)
    two_tree_checks()
    theta_exact_checks(args.full)
    cut_lipschitz_checks()
    for r in (2, 3, 5, 10, 20):
        n, G, R = theta_dense_good(r)
        print(f'Dense theta r={r}: n={n} m={len(G)}, good spanning '
              f'tree |R|={len(R)}, optimal linked cycles={2*r}.')
    print('All checks passed.  Infinite proofs and their limitations are in the note.')


if __name__ == '__main__':
    main()
