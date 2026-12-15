#!/usr/bin/env python3
"""Finite checks for the connected even-source, Hamilton-reservoir obstruction."""
from collections import Counter, deque
from itertools import combinations


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def path_edges(vs):
    assert len(vs) >= 2 and len(set(vs)) == len(vs)
    return {edge(a, b) for a, b in zip(vs, vs[1:])}


def cycle_edges(vs):
    assert len(vs) >= 3
    return path_edges(vs) | {edge(vs[-1], vs[0])}


def degrees(edges, n):
    d = [0] * n
    for u, v in edges:
        d[u] += 1
        d[v] += 1
    return d


def walecki(vertices):
    """Hamilton-cycle edge partition of K_(2r+1)."""
    r = (len(vertices) - 1) // 2
    assert r >= 1 and len(vertices) == 2*r + 1
    hub, ring = vertices[-1], vertices[:-1]
    result = []
    for j in range(r):
        indices = [j]
        for t in range(1, r):
            indices.extend(((j-t) % (2*r), (j+t) % (2*r)))
        indices.append((j-r) % (2*r))
        result.append([hub] + [ring[i] for i in indices])
    return result


def split_cycle_at(cycle, start, end):
    i = cycle.index(start)
    c = cycle[i:] + cycle[:i]
    j = c.index(end)
    return c[:j+1], [start] + c[:j-1:-1]


def is_path_graph(edges, n):
    if not edges:
        return False
    d = degrees(edges, n)
    if max(d) > 2 or sum(x == 1 for x in d) != 2:
        return False
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    start = next(i for i, x in enumerate(d) if x)
    seen, queue = {start}, deque([start])
    while queue:
        for w in adj[queue.popleft()]:
            if w not in seen:
                seen.add(w)
                queue.append(w)
    return len(seen) == sum(x > 0 for x in d)


def fixture(r):
    assert r >= 1
    k = 7
    # x[i] is the articulation joining blocks i and i+1, zero-based.
    x = list(range(k-1))
    nxt, private, blocks = k-1, [], []
    for i in range(k):
        ports = ([x[i-1]] if i else []) + ([x[i]] if i < k-1 else [])
        count = 2*r + 1 - len(ports)
        own = list(range(nxt, nxt+count))
        nxt += count
        private.append(own)
        blocks.append(ports + own)
    n = nxt
    assert n == 14*r + 1
    left, right = private[0], private[-1]
    filler = private[3] + private[4][:1]
    assert len(left) == len(right) == len(filler) == 2*r
    groups = [private[i] + ([x[i]] if i < k-1 else []) for i in range(k)]
    assert sorted(v for group in groups for v in group) == list(range(n))

    H = set()
    local_cycles = []
    for b in blocks:
        H.update(edge(u, v) for u, v in combinations(b, 2))
        local_cycles.append(walecki(b))
    assert len(H) == 7*r*(2*r+1)
    dh = degrees(H, n)
    assert min(dh) == 2*r and all(dh[v] == 4*r for v in x)
    assert all(d % 2 == 0 for d in dh)

    # The initial R arc is left/filler interleaved. Every following pair
    # comes from groups whose indices differ by at least 2, hence is outside H.
    arc = [v for a, b in zip(left, filler) for v in (a, b)]
    used = set(arc)
    remaining = [[v for v in group if v not in used] for group in groups]
    sequence = [2, 4, 6, 3, 1, 5, 7]
    sequence += [v for _ in range(2*r-2) for v in (2, 6, 3, 5, 7)]
    sequence += [2, 6, 3, 7]
    rest = []
    for g in sequence:
        rest.append(remaining[g-1].pop())
    assert all(not a for a in remaining)
    tour = arc + rest
    assert len(tour) == n and len(set(tour)) == n
    R = cycle_edges(tour)
    assert len(R) == n and R.isdisjoint(H)
    S = set(arc)
    assert sum((u in S) != (v in S) for u, v in R) == 2
    assert set(left) <= S and set(right).isdisjoint(S)
    dg = degrees(H | R, n)
    assert min(dg) == 2*r + 2 and all(d % 2 == 0 for d in dg)

    # An optimal balanced partition: split each local Hamilton cycle at
    # consecutive ports, pairing the two arcs across all seven blocks.
    source = []
    for j in range(r):
        pieces = [[], []]
        for i, cs in enumerate(local_cycles):
            u = left[j] if i == 0 else x[i-1]
            v = right[j] if i == k-1 else x[i]
            a, b = split_cycle_at(cs[j], u, v)
            for h, part in enumerate((a, b)):
                assert not pieces[h] or pieces[h][-1] == part[0]
                pieces[h].extend(part if not pieces[h] else part[1:])
        source.extend(pieces)
    assert len(source) == 2*r and len(source) < n/2
    used = set()
    for p in source:
        pe = path_edges(p)
        assert pe <= H and not pe & used
        assert p[0] in S and p[-1] not in S
        assert set(x) <= set(p[1:-1])
        used |= pe
    assert used == H
    endpoint_loads = Counter(v for p in source for v in (p[0], p[-1]))
    assert all(v == 2 for v in endpoint_loads.values())
    assert len(endpoint_loads) == 2*r

    def check_near_partition(paths, cycles, singles=()):
        pieces = ([path_edges(p) for p in paths] + [cycle_edges(c) for c in cycles]
                  + [{edge(u, v)} for u, v in singles])
        t = len(pieces) - 2*r
        assert t >= 0
        owned = set()
        for pe in pieces:
            assert pe <= H and not (pe & owned)
            owned |= pe
        assert owned == H
        for v in x:
            assert sum(2 - sum(v in e for e in pe) for pe in pieces) == 2*t
        doubles = []
        for side in (set(left), set(right)):
            crossings = [sum((u in side) != (v in side) for u, v in pe)
                         for pe in pieces]
            assert max(crossings) <= 2 and sum(crossings) == 2*r
            doubles.append(sum(c == 2 for c in crossings))
            assert all(x[2] not in {u for e in pe for u in e}
                       for pe, c in zip(pieces, crossings) if c == 2)
        assert sum(doubles) <= t
        forced = sum((p[0] in left and p[-1] in right) or
                     (p[-1] in left and p[0] in right) for p in paths)
        nonpaths = len(cycles) + len(singles) + sum(len(p) == 2 for p in paths)
        assert forced >= 2*r-3*t and 2*nonpaths <= 3*t
        # Even the cut-only upper bound on the routable paths is at most 4t+2.
        assert len(paths) - forced + min(2, forced) <= 4*t+2

    check_near_partition(source, [])
    # Split a source path to test a near-minimum partition with changed ends.
    p = source[0]
    midpoint = len(p)//2
    assert 0 < midpoint < len(p)-1
    check_near_partition([p[:midpoint+1], p[midpoint:]] + source[1:], [])
    check_near_partition([p[1:]] + source[1:], [], [(p[0], p[1])])
    # A global switch: repack one label's two long paths as seven cycles.
    check_near_partition(source[2:], [cs[0] for cs in local_cycles])

    if r <= 12:
        path_ds = [degrees(path_edges(p), n) for p in source]
        for a, b in combinations(range(len(source)), 2):
            assert min(dh[v]-path_ds[a][v]-path_ds[b][v]
                       for v in range(n)) >= 2*r-4

    # This graph is easy: Walecki inside every block and R itself.
    union = set()
    cycle_count = 0
    for cycle in [c for cs in local_cycles for c in cs] + [tour]:
        ce = cycle_edges(cycle)
        assert not union & ce
        union |= ce
        cycle_count += 1
    assert union == H | R and cycle_count == 7*r + 1

    if r >= 2:
        # Add a triangle through three distant cliques, avoiding the reserve.
        # Its long chord joins the sides of every original articulation.
        w = private[3][0]
        u = next(v for v in left if edge(v, w) not in R)
        z = next(v for v in right if edge(v, u) not in R and edge(v, w) not in R)
        triangle = [u, z, w]
        fault = cycle_edges(triangle)
        assert len(fault) == 3 and fault.isdisjoint(H | R)
        H2 = H | fault
        d2 = degrees(H2, n)
        assert min(d2) == 2*r and all(d2[v] == 4*r for v in x)
        assert all(d % 2 == 0 for d in d2)
        assert min(degrees(H2 | R, n)) == 2*r+2

        if r <= 5:
            adj = [set() for _ in range(n)]
            for a, b in H2:
                adj[a].add(b)
                adj[b].add(a)
            for deleted in range(n):
                start = next(v for v in range(n) if v != deleted)
                seen, queue = {start}, deque([start])
                while queue:
                    for v in adj[queue.popleft()] - seen - {deleted}:
                        seen.add(v)
                        queue.append(v)
                assert len(seen) == n-1

        def check_fault_partition(paths, cycles, singles=()):
            pes = ([path_edges(p) for p in paths] + [cycle_edges(c) for c in cycles]
                   + [{edge(a, b)} for a, b in singles])
            t = len(pes)-2*r
            f = sum(bool(pe & fault) for pe in pes)
            assert t >= 0 and f <= 3
            acc = set()
            for pe in pes:
                assert pe <= H2 and not pe & acc
                acc |= pe
            assert acc == H2
            for art in x:
                assert sum(2-sum(art in e for e in pe) for pe in pes) == 2*t
            good = [pe for pe in pes if not pe & fault]
            doubled, ones = [], []
            for side in (set(left), set(right)):
                counts = [sum((a in side) != (b in side) for a, b in pe)
                          for pe in good]
                assert max(counts) <= 2
                doubled.append(sum(v == 2 for v in counts))
                ones.append(sum(v == 1 for v in counts))
                assert all(x[2] not in {a for e in pe for a in e}
                           for pe, v in zip(good, counts) if v == 2)
            assert sum(doubled) <= t and sum(ones) >= 4*r-4*f-2*t
            forced = sum(not (path_edges(p) & fault) and
                         ((p[0] in left and p[-1] in right) or
                          (p[-1] in left and p[0] in right)) for p in paths)
            nonpaths = len(cycles) + len(singles) + sum(len(p) == 2 for p in paths)
            assert forced >= 2*r-3*t-3*f and 2*nonpaths <= 3*t+2*f
            assert len(paths)-forced+min(2, forced) <= 4*t+3*f+2

        # Balanced source costs only one piece more than the degree lower bound.
        check_fault_partition(source, [triangle])
        check_fault_partition([p[:midpoint+1], p[midpoint:]] + source[1:], [triangle])
        check_fault_partition(source, [], list(fault))

        # Five old cycles (four clique cycles and the triangle) form a clean
        # Berge ring; its complementary arcs are two actual simple cycles.
        selected = [cs[0] for cs in local_cycles[:4]] + [triangle]
        ends = [(u, x[0]), (x[0], x[1]), (x[1], x[2]),
                (x[2], w), (w, u)]
        joined = [[], []]
        for c, (a, b) in zip(selected, ends):
            parts = split_cycle_at(c, a, b)
            for h, part in enumerate(parts):
                assert not joined[h] or joined[h][-1] == part[0]
                joined[h].extend(part if not joined[h] else part[1:])
        merged = []
        for seq in joined:
            assert seq[0] == seq[-1]
            merged.append(seq[:-1])
            cycle_edges(merged[-1])
        remaining_cycles = [c for i, cs in enumerate(local_cycles)
                            for j, c in enumerate(cs) if not (i < 4 and j == 0)]
        out = remaining_cycles + merged
        assert len(out) == 7*r-2
        check_fault_partition([], out)
        acc = set()
        for c in out + [tour]:
            ce = cycle_edges(c)
            assert not acc & ce
            acc |= ce
        assert acc == H2 | R and len(out) + 1 == 7*r-1
    return n, H, R, S, left, right, x


def enumerate_two_path_optima():
    """r=1: exhaust all candidate first paths of every 2-piece partition."""
    n, H, R, S, left, right, arts = fixture(1)
    adj = [set() for _ in range(n)]
    for a, b in H:
        adj[a].add(b)
        adj[b].add(a)
    candidates, optimal = 0, 0

    # Exhaust every simple path, without assuming the structural degree proof.
    for start in range(n):
        stack = [(start, [start], {start})]
        while stack:
            v, path, seen = stack.pop()
            if len(path) >= 2:
                candidates += 1
                complement = H - path_edges(path)
                if is_path_graph(complement, n):
                    optimal += 1
                    d = degrees(complement, n)
                    ends = [u for u, deg in enumerate(d) if deg == 1]
                    assert set(ends) == {path[0], path[-1]}
                    assert set(arts) <= set(path[1:-1])
                    assert ((path[0] in left and path[-1] in right) or
                            (path[-1] in left and path[0] in right))
                    assert (path[0] in S) != (path[-1] in S)
            for w in adj[v] - seen:
                stack.append((w, path + [w], seen | {w}))
    assert candidates > 0 and optimal > 0
    return candidates, optimal


def main():
    for r in (1, 2, 3, 5, 9, 15, 25, 39):
        n, H, R, _S, *_ = fixture(r)
        scope = 'base + 2-connected augmentation' if r >= 2 else 'base chain'
        print(f'r={r}: n={n}, |H0|={len(H)}, |R|={len(R)}, {scope} OK')
    candidates, optimum = enumerate_two_path_optima()
    print(f'r=1: {candidates} candidate first paths, '
          f'{optimum} with a complementary path; all cross the cut')


if __name__ == '__main__':
    main()
