#!/usr/bin/env python3
"""Finite falsification checks; not a proof of any asymptotic theorem."""
from itertools import combinations
from math import comb


def edge(a, b):
    return (a, b) if a < b else (b, a)


def has_biclique(vertices, edges, s, t):
    for A in combinations(vertices, s):
        common = [v for v in vertices if v not in A and all(edge(v,a) in edges for a in A)]
        if len(common) >= t:
            return True
    return False


def check_extremal():
    graphs = tests = 0
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            E = {e for i, e in enumerate(pairs) if (mask >> i) & 1}
            graphs += 1
            for s, t in ((2,2), (2,3), (3,2), (3,3)):
                if has_biclique(tuple(range(n)), E, s, t):
                    continue
                alpha = (t-1)**(1/s)
                for bits in range(1, 1 << n):
                    U = [v for v in range(n) if (bits >> v) & 1]
                    deg = [sum(edge(v,w) in E for w in U if w != v) for v in U]
                    u = len(U)
                    assert sum(comb(d,s) for d in deg if d >= s) <= (t-1)*comb(u,s)
                    assert sum(deg)/u <= s-1 + alpha*u**(1-1/s) + 1e-9
                    tests += 1
    return graphs, tests


def matchings(q):
    # vertices 0..q-1 on left, q..2q-1 on right
    return [{edge(i, q+(i+j)%q) for i in range(q)} for j in range(q)]


def is_cycle(edges, count):
    if len(edges) != count:
        return False
    adj = {}
    for a,b in edges:
        adj.setdefault(a, []).append(b)
        adj.setdefault(b, []).append(a)
    if len(adj) != count or any(len(N) != 2 for N in adj.values()):
        return False
    seen, stack = set(), [next(iter(adj))]
    while stack:
        v=stack.pop()
        if v not in seen:
            seen.add(v); stack.extend(adj[v])
    return len(seen) == count


def check_matching_cycles():
    for s in range(2, 81):
        M = matchings(s)
        assert len(set().union(*M)) == s*s
        for j in range(0, s-1, 2):
            assert not (M[j] & M[j+1])
            assert is_cycle(M[j] | M[j+1], 2*s)
        pieces = [M[j] | M[j+1] for j in range(0, s-1, 2)]
        if s % 2:
            pieces += [{e} for e in M[-1]]
        union=set()
        for p in pieces:
            assert not (p & union)
            union |= p
        assert len(union) == s*s
        assert len(pieces) == (s//2 if s%2==0 else (3*s-1)//2)
    tests=0
    for N in range(4, 61, 2):
        globalpieces=[matchings(N)[j] | matchings(N)[j+1] for j in range(0,N,2)]
        assert all(is_cycle(p,2*N) for p in globalpieces)
        for s in range(2, N+1):
            if N % s:
                continue
            blocks=[]
            for a in range(N//s):
                for b in range(N//s):
                    B={edge(i,N+j) for i in range(a*s,(a+1)*s) for j in range(b*s,(b+1)*s)}
                    blocks.append(B)
            union=set()
            for B in blocks:
                assert len(B)==s*s and not (B & union)
                union |= B
            assert union==set().union(*globalpieces)
            assert len(blocks)==(N//s)**2
            tests += 1
    return tests


if __name__ == '__main__':
    graphs, tests=check_extremal()
    block_tests=check_matching_cycles()
    print(f'OK: {graphs} labelled graphs, {tests} hereditary extremal checks; '
          f'79 cyclic matching decompositions and {block_tests} block packings')
