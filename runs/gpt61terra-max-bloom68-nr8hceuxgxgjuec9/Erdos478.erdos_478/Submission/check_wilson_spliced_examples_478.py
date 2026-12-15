#!/usr/bin/env python3
"""Independently verify two explicit spliced odd-cycle packing certificates.

Uses direct factorials and modular inverses; it does not import the graph
construction or packing code and does not access Spec.lean.
"""
import json
import math
import os


def verify(record):
    p = record['p']
    assert p > 2 and p % 2 and all(p % d for d in range(3, math.isqrt(p) + 1, 2))
    q = p - 1
    m = q // 2
    f = [1]
    for i in range(1, p):
        f.append(f[-1] * i % p)

    def orbit(a):
        b = pow(a, -1, p)
        return min(a, p - a, b, p - b)

    w = [orbit(a) for a in f]
    assert w == w[::-1]
    h = 1
    while (h + 1) ** 6 <= p:
        h += 1
    assert h == record['h0']
    cover = set(w[:m + 1:h + 1]) | {w[m]}
    for i in range(p):
        for j in range(i + 1, min(p, i + h + 1)):
            if w[i] == w[j]:
                cover.add(w[i])
    assert len(cover) == record['cover_size'] and 1000 * len(cover) <= 87 * p
    run = set()
    for v in w:
        if v in cover:
            run.clear()
        else:
            assert v not in run
            run.add(v)
            assert len(run) <= h

    used = set()
    min_switches = None
    max_length = 0
    for entry in record['cycles']:
        vertices = entry['vertices']
        edges = entry['half_edge_indices']
        n = len(vertices)
        assert n == len(edges) and 3 <= n <= 221 and n % 2
        assert len(set(vertices)) == n and len(set(edges)) == n
        assert not (set(vertices) & (cover | used))
        used.update(vertices)
        max_length = max(max_length, n)
        for a, b, i in zip(vertices, vertices[1:] + vertices[:1], edges):
            assert 1 <= i <= m and {a, b} == {w[i - 1], w[i]}

        def endpoint(i, a):
            assert w[i - 1] != w[i] and a in (w[i - 1], w[i])
            return i - 1 if w[i - 1] == a else i

        switches = 0
        for j, a in enumerate(vertices):
            x = endpoint(edges[j - 1], a)
            y = endpoint(edges[j], a)
            if x != y:
                assert abs(x - y) > h
                switches += 1
        assert switches >= 2
        min_switches = switches if min_switches is None else min(min_switches, switches)
    assert 800 * len(record['cycles']) >= p
    return p, len(cover), len(record['cycles']), len(used), max_length, min_switches


def main():
    path = os.path.join(os.path.dirname(__file__), 'wilson_spliced_examples_478.json')
    with open(path) as source:
        records = json.load(source)
    assert {record['p'] for record in records} == {7019, 7901}
    for record in records:
        p, cover, cycles, vertices, length, switches = verify(record)
        print(f'p={p}: cover={cover}, vertex-disjoint odd cycles={cycles}, '
              f'cycle vertices={vertices}, max length={length}, min long switches={switches}')
    print('Independent direct-factorial checks passed; Spec.lean not accessed.')


if __name__ == '__main__':
    main()
