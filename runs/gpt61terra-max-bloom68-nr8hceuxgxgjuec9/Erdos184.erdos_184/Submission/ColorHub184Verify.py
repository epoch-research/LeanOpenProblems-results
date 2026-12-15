#!/usr/bin/env python3
"""Finite checks for ColorHub184Research.md; not an asymptotic proof.

No project specification is imported or modified.  The mathematical note
contains the proofs for all dimensions and the construction of the finite
Cayley graphs; this checker verifies the finite word action, and literal
incidence and transition partitions for several cubes.
"""
from collections import Counter


def check_hamilton_block(d):
    """Verify the explicit Hamilton decomposition of K_{d,d}."""
    assert d >= 2 and d % 2 == 0
    all_edges = set()
    for i in range(d//2):
        # Follow h_j -- v_{j+2i+1} -- h_{j+1}, with j modulo d.
        walk = [(j, (j+2*i+1) % d) for j in range(d)]
        assert len({j for j, _ in walk}) == d
        assert len({v for _, v in walk}) == d
        edges = set()
        for j, v in walk:
            edges.add((j, v))
            edges.add(((j+1) % d, v))
        claimed = {(j, (j+2*i+a) % d)
                   for j in range(d) for a in (0, 1)}
        assert edges == claimed and len(edges) == 2*d
        assert all_edges.isdisjoint(edges)
        all_edges.update(edges)
    assert len(all_edges) == d*d


def put_transition(t, v, a, b):
    assert a != b and t[v][a] == 255 and t[v][b] == 255
    t[v][a] = b
    t[v][b] = a


def mark_incidence(seen, d, v, color):
    pos = v * d + color
    assert not seen[pos]
    seen[pos] = 1


def projected_lengths(d, transitions):
    """Follow prescribed cube edges with the fixed vertex transitions."""
    n = 1 << d
    seen = bytearray(n * d)
    lengths = Counter()
    for start in range(n):
        for start_color in range(d):
            if start & (1 << start_color):
                continue  # other endpoint of this undirected edge
            if seen[start * d + start_color]:
                continue
            v, color = start, start_color
            vertices = {v}
            length = 0
            while True:
                low = v & ~(1 << color)
                pos = low * d + color
                assert not seen[pos]
                seen[pos] = 1
                length += 1
                v ^= 1 << color
                color = transitions[v][color]
                assert color != 255
                if (v, color) == (start, start_color):
                    break
                assert v not in vertices, "projected circuit is not simple"
                vertices.add(v)
            lengths[length] += 1
    assert sum(length * count for length, count in lengths.items()) == n*d//2
    return lengths


def check_bad(d):
    """Block-circulant B decomposition, then freeze all vertex pairings."""
    assert d >= 4 and d & (d-1) == 0
    n = 1 << d
    assert n % d == 0
    seen = bytearray(n*d)
    transitions = [bytearray([255])*d for _ in range(n)]
    correct = [0]*d
    cycles = 0
    for base in range(0, n, d):
        for i in range(d//2):
            cycles += 1
            for j in range(d):
                a = base + (j + 2*i) % d
                b = base + (j + 2*i + 1) % d
                mark_incidence(seen, d, a, j)
                mark_incidence(seen, d, b, j)
                correct[j] += ((a ^ b) == (1 << j))
            for x in range(d):
                j = (x - 2*i) % d
                put_transition(transitions, base+x, j, (j-1) % d)
    assert cycles == n//2 and all(seen)
    assert correct == [n//2] + [0]*(d-1)
    lengths = projected_lengths(d, transitions)
    expected = Counter({4: n*(d-2)//8, 8: n//8})
    assert lengths == expected, (d, lengths, expected)
    print(f'bad d={d}: B cycles={cycles}; correct hub pairs={sum(correct)}/{n*d//2}; '
          f'after repair G lengths={dict(sorted(lengths.items()))}; '
          f'cycles={sum(lengths.values())}')


def check_good(d):
    """Choose B cycles from all even-start increasing-coordinate paths."""
    assert d >= 4 and d % 2 == 0
    n = 1 << d
    seen = bytearray(n*d)
    transitions = [bytearray([255])*d for _ in range(n)]
    correct = [0]*d
    paths = 0
    for x in range(n):
        if x.bit_count() % 2:
            continue
        paths += 1
        path = [x]
        for j in range(d-1):
            path.append(path[-1] ^ (1 << j))
        assert len(path) == len(set(path)) == d
        assert path[-1].bit_count() % 2 == 1
        for j in range(d-1):
            a, b = path[j], path[j+1]
            mark_incidence(seen, d, a, j)
            mark_incidence(seen, d, b, j)
            correct[j] += ((a ^ b) == (1 << j))
        a, b = path[0], path[-1]
        mark_incidence(seen, d, a, d-1)
        mark_incidence(seen, d, b, d-1)
        correct[-1] += ((a ^ b) == (1 << (d-1)))
        put_transition(transitions, path[0], d-1, 0)
        for j in range(1, d-1):
            put_transition(transitions, path[j], j-1, j)
        put_transition(transitions, path[-1], d-2, d-1)
    assert paths == n//2 and all(seen)
    assert correct == [n//2]*(d-1) + [0]
    lengths = projected_lengths(d, transitions)
    assert lengths == Counter({2*d: n//4}), (d, lengths)
    print(f'good d={d}: B cycles={paths}; wrong hub pairs={n//2}; '
          f'after repair G has {n//4} cycles of length {2*d}')


def check_d_plus_one_coloring(d):
    """Check the missing-color blocks on copies of K_{d+1}, d even."""
    assert d >= 4 and d % 2 == 0
    q = d + 1
    copies = d + 2
    n = copies*q
    inv2 = pow(2, -1, q)
    # In one K_q, edge uv has color (u+v)/2; color u is missing at u.
    incident = [set() for _ in range(q)]
    for u in range(q):
        for v in range(u+1, q):
            color = ((u+v)*inv2) % q
            assert color not in incident[u] and color not in incident[v]
            incident[u].add(color)
            incident[v].add(color)
    assert all(incident[u] == set(range(q)) - {u} for u in range(q))

    seen = bytearray(n*q)
    cycles = 0
    for missing in range(q):
        vertices = [copy*q+missing for copy in range(copies)]
        hubs = [h for h in range(q) if h != missing]
        # One full K_{d,d} block in this group.
        for i in range(d//2):
            cycles += 1
            for j, h in enumerate(hubs):
                mark_incidence(seen, q, vertices[(j+2*i) % d], h)
                mark_incidence(seen, q, vertices[(j+2*i+1) % d], h)
        # Its two remaining vertices and each pair of hubs give one C4.
        a, b = vertices[d:]
        for j in range(0, d, 2):
            cycles += 1
            for v in (a, b):
                mark_incidence(seen, q, v, hubs[j])
                mark_incidence(seen, q, v, hubs[j+1])
    for v in range(n):
        missing = v % q
        for h in range(q):
            assert bool(seen[v*q+h]) == (h != missing)
    assert cycles == d*(d+1) < n
    print(f'd+1 coloring d={d}: {n} vertices, {q} hubs, {cycles} B cycles')


def check_word_action(r, L):
    alphabet = tuple(range(-r, 0)) + tuple(range(1, r+1))
    words, layer = {()}, [()]
    for _ in range(L):
        new = [w+(a,) for w in layer for a in alphabet
               if not w or w[-1] != -a]
        words.update(new)
        layer = new
    d = 2*r
    assert len(words) == 1 + d*sum((d-1)**i for i in range(L))

    def left(a, w):
        return w[1:] if w and w[0] == -a else (a,)+w

    perms = {}
    for a in range(1, r+1):
        p = {w: left(a, w) for w in words if len(left(a, w)) <= L}
        assert len(set(p.values())) == len(p)
        rest_d = sorted(words - p.keys())
        rest_i = sorted(words - set(p.values()))
        assert len(rest_d) == len(rest_i)
        p.update(zip(rest_d, rest_i))
        assert len(p) == len(words) == len(set(p.values()))
        perms[a] = p
        perms[-a] = {v: k for k, v in p.items()}
    for w in words:
        result = ()
        for a in reversed(w):
            result = perms[a][result]
        assert result == w
    print(f'free-word witness r={r}, L={L}: {len(words)} words; '
          'every reduced word acts on the root as itself')


if __name__ == '__main__':
    check_word_action(2, 5)
    check_word_action(3, 7)
    for degree in (2, 4, 6, 8, 16):
        check_hamilton_block(degree)
    print('Hamilton block formulas verified for d=2,4,6,8,16')
    for degree in (4, 6, 8):
        check_d_plus_one_coloring(degree)
    for dim in (4, 8, 16):
        check_bad(dim)
        check_good(dim)
    print('all finite checks passed')
