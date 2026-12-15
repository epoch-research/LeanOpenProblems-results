#!/usr/bin/env python3
"""Finite checks for HigherRootEnergy478.md; not a proof of the estimates.

All genuine examples use numerical factorials and nonwrapping representatives.
The last test is a deliberately non-factorial family of functions, constructed
only to test the stated relaxation/barrier.  No CAS is needed.
"""

from bisect import bisect_right
from collections import Counter, defaultdict
from itertools import combinations, product
from fractions import Fraction
from math import comb, gcd, isqrt


def primes_upto(n):
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[:2] = b"\x00\x00"
    for d in range(2, isqrt(n) + 1):
        if sieve[d]:
            sieve[d*d:n+1:d] = b"\x00" * ((n-d*d)//d + 1)
    return [i for i, flag in enumerate(sieve) if flag]


def factorials(p):
    f = [1] * p
    for n in range(1, p):
        f[n] = f[n-1] * n % p
    return f


def cap3(h, r):
    num = (h-1)*(r-1) - (gcd(h, r)-1)
    assert num >= 0 and num % 2 == 0
    return num//2


def interval_cap(W):
    """Exact optimum for the consecutive-gap multiplicity relaxation."""
    assert W >= 1
    k = 1
    def cost(k):
        return k*(k-1)*(k+1)//3
    while cost(k+1) <= W-1:
        k += 1
    return 1+k*(k-1)//2+(W-1-cost(k))//(k+1)


def forced4_cap(W):
    m = W//2
    return sum(((h-1)//2)*(m-h) for h in range(1, m))


def forced5_cap(W):
    m = W//2
    return sum(min((h-1)//2, (r-1)//2)
               for h in range(1, m) for r in range(1, m-h+1))


def nonzero_fibres(p):
    f = factorials(p)
    inv = [pow(v, p-2, p) for v in f]
    for d in range(1, p):
        buckets = defaultdict(list)
        for x in range(p-d):
            buckets[f[x+d]*inv[x] % p].append(x)
        yield d, buckets


def symmetric(d, row, p):
    return d % 2 == 0 and all(row[i] + row[-1-i] == p-1-d
                                for i in range(len(row)))


def census(p, W):
    triples = Counter()
    sym4 = Counter()
    sym5 = Counter()
    nonsym4 = []
    total4 = total5 = 0
    total_high = Counter()
    for d, buckets in nonzero_fibres(p):
        for a, row in buckets.items():
            for i, x in enumerate(row):
                j = bisect_right(row, x + W)
                tail = row[i+1:j]
                for y, z in combinations(tail, 2):
                    triples[(y-x, z-y)] += 1
                for rest in combinations(tail, 3):
                    tup = (x,) + rest
                    total4 += 1
                    g = tuple(tup[i+1]-tup[i] for i in range(3))
                    if symmetric(d, tup, p):
                        assert g[0] == g[2] and g[1] % 2 == 0
                        assert 2*x+d+(tup[-1]-x)+1 == p
                        assert eval_poly(H(g[0], g[1]//2), d*d) % p == 0
                        sym4[g] += 1
                    else:
                        nonsym4.append((d, a, tup, g))
                for rest in combinations(tail, 4):
                    tup = (x,) + rest
                    total5 += 1
                    g = tuple(tup[i+1]-tup[i] for i in range(4))
                    if symmetric(d, tup, p):
                        assert g[0] == g[3] and g[1] == g[2]
                        assert 2*x+d+(tup[-1]-x)+1 == p
                        assert eval_poly(H(g[0], g[1]), d*d) % p == 0
                        assert eval_poly(H(g[1], 0), d*d) % p == 0
                        sym5[g] += 1
                for order in (6, 7):
                    if len(tail) >= order-1:
                        total_high[order] += comb(len(tail), order-1)
    for (h, r), v in triples.items():
        assert v <= cap3(h, r), (p, W, h, r, v, cap3(h, r))
    assert sum(triples.values()) <= comb(W, 4)//2
    for (h, r, s), v in sym4.items():
        assert h == s and r % 2 == 0 and v <= (h-1)//2
    for (h, r, s, t), v in sym5.items():
        assert h == t and r == s and v <= min((h-1)//2, (r-1)//2)
    assert sum(sym4.values()) <= forced4_cap(W)
    assert sum(sym5.values()) <= forced5_cap(W)
    assert total4 <= 144*W**4
    # Verify the sharpened two-grid inequality (19) with exact rationals.
    S = p*(p-1)//2
    for order, total in ((4, total4), (5, total5),
                         (6, total_high[6]), (7, total_high[7])):
        bound = 2*sum(comb(t-1, order-1) *
                      min(Fraction(S, t), Fraction(1296*W**4, t**5))
                      for t in range(order, interval_cap(2*W)+1))
        assert total <= bound, (p, W, order, total, bound)
    return sum(sym4.values()), nonsym4, total5


def check_small_geometry():
    n = 0
    for p in primes_upto(101):
        if p < 5:
            continue
        census(p, min(25, p-1))
        n += 1
    assert census(19, 8)[0] == forced4_cap(8) == 1
    assert census(103, 10)[0] == forced4_cap(10) == 3
    for p in primes_upto(199):
        if p <= 9:
            continue
        s4, ns, _ = census(p, 9)
        assert s4 <= 1
        if p == 59:
            assert sorted(ns) == [
                (38, 29, (2, 5, 9, 11), (3, 4, 2)),
                (38, 29, (9, 11, 15, 18), (2, 4, 3))]
        else:
            assert not ns, (p, ns)
    print('all-target finite geometry:', n, 'primes through 101;'
          ' span-9 classification through 199; symmetric saturation at 19,103')


def poly_add(a, b):
    n = max(len(a), len(b))
    out = [0]*n
    for i, v in enumerate(a):
        out[i] += v
    for i, v in enumerate(b):
        out[i] += v
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def scale(a, c):
    return [c*x for x in a]


def odd_product(coeffs):
    # Product (T+c_j) = E(Z)+T*O(Z), Z=T^2.
    E, O = [1], [0]
    for c in coeffs:
        E, O = poly_add(scale(E, c), [0]+O), poly_add(E, scale(O, c))
    return O


def D_at_U(n, b, U):
    return odd_product([U+2*(b+j) for j in range(1, n+1)])


def H(n, v):
    return odd_product([-(2*v+2*j-1) for j in range(1, n+1)])


def eval_poly(co, z):
    out = 0
    for c in reversed(co):
        out = out*z+c
    return out


def check_bad_characteristic():
    assert D_at_U(3, 2, -3) == [71, 1]
    assert D_at_U(3, 5, -3) == [359, 1]
    assert D_at_U(4, 5, -3) == [48*139, 48]
    assert pow(14, (17-1)//2, 17) == 16
    assert D_at_U(4, 2, -3) == [24*31, 24]
    assert D_at_U(3, 6, -3) == [503, 1]
    assert D_at_U(3, 0, -9) == [71, 1]
    assert D_at_U(4, 5, -9) == [24*31, 24]
    assert H(3, 11) == [1871, 1]
    B = [29985521895, 10431670821, 453714470,
         3889578, 6435, 1]
    assert H(11, 0) == B
    N = eval_poly(B, -1871)
    assert N == 2**22 * 3**5 * 5**2 * 7 * 17 * 59 * 179
    assert pow(98, (179-1)//2, 179) == 178
    p, f = 59, factorials(59)
    for d, a, roots in ((28, 1, [1, 4, 15, 26, 29]),
                        (38, 29, [2, 5, 9, 11, 15, 18])):
        got = [x for x in range(p-d) if f[x+d] == a*f[x] % p]
        assert got == roots, (d, a, got)
    print('p=59 nonsymmetric quadruples and target-1 symmetric quintuple;'
          ' exact integer/resultant evaluations verified')


def integer_jensen(B, E, j=4, cap=None):
    assert B >= 1 and E >= 0 and j >= 2
    assert cap is None or cap >= 0
    t = j-1
    while B*comb(t+1, j) <= E:
        t += 1
    uncapped = B*t + (E-B*comb(t, j))//comb(t, j-1)
    return uncapped if cap is None else min(B*cap, uncapped)


def check_interval_cap():
    # Knapsack on consecutive-gap counts only; it need not be realizable by P_d.
    Wmax = 120
    dp = [-Wmax]*(Wmax+1)
    dp[0] = 0
    for h in range(2, Wmax+1):
        for _ in range(h-1):
            for cost in range(Wmax, h-1, -1):
                dp[cost] = max(dp[cost], dp[cost-h]+1)
    for W in range(1, Wmax+1):
        assert interval_cap(W) == 1+max(dp[:W]), W
    print('exact consecutive-gap relaxation cap checked by knapsack')


def check_integer_jensen():
    for B in range(1, 5):
        rows = list(product(range(12), repeat=B))
        for j in range(4, 8):
            data = [(sum(row), sum(comb(u, j) for u in row), max(row))
                    for row in rows]
            for E in range(25):
                best = max(total for total, cost, _ in data if cost <= E)
                assert best == integer_jensen(B, E, j), (B, E, j, best)
                for cap in (0, 1, 3, 5, 7):
                    best_cap = max(total for total, cost, peak in data
                                   if cost <= E and peak <= cap)
                    assert best_cap == integer_jensen(B, E, j, cap), (
                        B, E, j, cap, best_cap)
    print('exact capped integer moments j=4..7 checked by exhaustive occupancies')


def target_one_roots(p):
    f = factorials(p)
    by_value = defaultdict(list)
    for n, value in enumerate(f):
        by_value[value].append(n)
    roots = [[] for _ in range(p)]
    for row in by_value.values():
        for x, y in combinations(row, 2):
            roots[y-x].append(x)
    for row in roots:
        row.sort()
    return f, roots


def target_one_stats(p):
    q = p-1
    f, roots = target_one_roots(p)
    W = max(1, round(p**(2/3)))
    W = min(W, q)
    K = max(1, round(p**(1/3)))
    total = sum(map(len, roots))
    boundary = sum(f[d] == 1 for d in range(1, p))
    C2 = total-boundary
    global4 = sum(comb(len(row)-int(bool(row) and row[0] == 0), 4)
                  for row in roots if len(row)-int(bool(row) and row[0] == 0) >= 4)
    sym = nonsym = quint = center = 0
    offset_counts = Counter()
    box_occupancies = Counter()
    for d in range(1, p):
        row = roots[d]
        midpoint = (q-d)//2 if d % 2 == 0 else None
        centerbox = midpoint//W if midpoint is not None else None
        for x in row:
            if midpoint is not None and abs(x-midpoint) < W:
                offset_counts[x-midpoint] += 1
            if midpoint is not None and x//W == centerbox:
                center += 1
            else:
                box_occupancies[(d, x//W)] += 1
        for i, x in enumerate(row):
            tail = row[i+1:bisect_right(row, x+W)]
            for rest in combinations(tail, 3):
                tup = (x,)+rest
                if symmetric(d, tup, p):
                    sym += 1
                else:
                    nonsym += 1
            if len(tail) >= 4:
                quint += comb(len(tail), 4)
    # Every center-free box quadruple must be nonsymmetric and be counted in E.
    box4 = sum(comb(u, 4) for u in box_occupancies.values() if u >= 4)
    assert box4 <= nonsym
    B = sum((p-d+W-1)//W for d in range(1, p))
    A, R = divmod(q, W)
    assert B == W*A*(A+1)//2 + (A+1)*R
    Boff = B-q//2
    cap = interval_cap(W)
    assert center <= q//2*cap
    assert all(u <= cap for u in box_occupancies.values())
    assert total <= center + integer_jensen(Boff, box4, 4, cap)
    assert total <= center + integer_jensen(Boff, nonsym, 4, cap)
    M_num = 2*(K+1)*(1+K*(K+1)) + q
    assert all(v*2*(K+1) <= M_num for v in offset_counts.values())
    assert center*2*(K+1) <= (2*W-1)*M_num
    print('actual:', p, 'W=', W, 'C2=', C2, 'V4=', global4,
          'local sym4=', sym, 'local nonsym4=', nonsym, 'local5=', quint)


def verify_one_model_map(p, d, H0, m, f):
    """Construct one selected odd-d function from the relaxation example."""
    q = p-1
    assert d % 2 and d >= H0 and f[d] not in (1, q)
    t = H0 + d % H0
    v = [0]*(p-d)
    for i in range(m):
        x = 1+i*t
        y = q-d-x
        assert 0 < x < y < q-d and v[x] == v[y] == 0
        v[x], v[y] = 1, q
    assert v[0] == v[q-d] == 0
    v[0], v[q-d] = f[d], (-f[d]) % p
    used = {1, min(f[d], p-f[d])}
    labels = iter(a for a in range(1, (p-1)//2+1) if a not in used)
    for x in range((p-d)//2):
        y = q-d-x
        if v[x] == 0:
            assert v[y] == 0
            z = next(labels)
            v[x], v[y] = z, p-z
        else:
            assert v[y] == (-v[x]) % p
    assert all(v) and v[0] == f[d]
    groups = defaultdict(list)
    for x, a in enumerate(v):
        groups[a].append(x)
    assert max(map(len, groups.values())) == m <= d
    short = Counter()
    for row in groups.values():
        for x, y in combinations(row, 2):
            short[y-x] += 1
    assert all(num <= h-1 for h, num in short.items())


def check_multiscale_windows():
    # Verify the actual resource accounting in (18), not just its large constants.
    for p, W in ((19, 8), (43, 15), (59, 28), (103, 10)):
        rows = [(d, a, row) for d, buckets in nonzero_fibres(p)
                for a, row in buckets.items()]
        triples_by_span = Counter()
        for _, _, row in rows:
            for tup in combinations(row, 3):
                triples_by_span[tup[-1]-tup[0]] += 1
        for shift in (0, W):
            boxes = defaultdict(list)
            for d, a, row in rows:
                for x in row:
                    boxes[(d, a, (x-shift)//(2*W))].append(x)
            maximum = max(map(len, boxes.values()))
            assert maximum <= interval_cap(2*W), (p, W, shift, maximum)
            for t in range(4, maximum+1):
                K = t//3
                ell = (2*W+K-1)//K
                selected = [((d, a, block), xs)
                            for (d, a, block), xs in boxes.items() if len(xs) >= t]
                child_triples = 0
                for (_, _, block), xs in selected:
                    start = shift + block*2*W
                    child = Counter((x-start)//ell for x in xs)
                    child_triples += sum(comb(v, 3) for v in child.values() if v >= 3)
                available = sum(n for span, n in triples_by_span.items() if span < ell)
                assert 3*child_triples >= t*len(selected)
                assert child_triples <= available
                assert len(selected)*t**5 <= 1296*W**4
    print('two-grid, all-scale rich-box accounting checked')


def check_fixed_target_windows():
    for p in (5, 7, 11, 19, 31, 43):
        q = p-1
        data = {d: buckets for d, buckets in nonzero_fibres(p)}
        for a in range(1, p):
            rows = {d: buckets.get(a, []) for d, buckets in data.items()}
            S = sum(map(len, rows.values()))
            for W in sorted({1, 2, min(5, q), max(1, q//2), q}):
                B = sum((p-d+W-1)//W for d in range(1, p))
                center = 0
                offsets = Counter()
                ns = Counter()
                off = Counter()
                for d, row in rows.items():
                    n = (q-d)//2 if d % 2 == 0 else None
                    for x in row:
                        if n is not None and abs(x-n) < W:
                            offsets[x-n] += 1
                        if n is not None and x//W == n//W:
                            center += 1
                        else:
                            off[(d, x//W)] += 1
                    for order in (4, 5, 6):
                        for tup in combinations(row, order):
                            if tup[-1]-tup[0] < W and not symmetric(d, tup, p):
                                ns[order] += 1
                A, R = divmod(q, W)
                assert B == W*A*(A+1)//2 + (A+1)*R
                Boff = B-q//2
                cap = interval_cap(W)
                assert all(v <= cap for v in off.values())
                assert center <= q//2*cap
                for order in (4, 5, 6):
                    moment = sum(comb(v, order) for v in off.values())
                    assert moment <= ns[order]
                    assert S <= center + integer_jensen(Boff, moment, order, cap)
                    assert S <= center + integer_jensen(Boff, ns[order], order, cap)
                for K in (1, max(1, round(p**(1/3)))):
                    numerator = 2*(K+1)*(1+K*(K+1))+q
                    assert all(v*2*(K+1) <= numerator for v in offsets.values())
                    assert center*2*(K+1) <= (2*W-1)*numerator
    print('capped windows and center removal j=4..6 checked for every fixed target')


def model_local(step_counts, m, W, order):
    # Count each tuple by its first index and its span in progression steps.
    return sum(nd*(m-span)*comb(span-1, order-2)
               for t, nd in step_counts.items()
               for span in range(order-1, min(m-1, W//t)+1))


def model_stats(p):
    q = p-1
    H0, f = isqrt(p), factorials(p)
    m = H0//20
    ds = [d for d in range(H0, q//2+1)
          if d % 2 and f[d] not in (1, q)]
    assert m >= 2 and len(ds) > 0
    step_counts = Counter(H0+d % H0 for d in ds)
    assert max(step_counts.values()) <= H0
    counts = Counter()
    W = round(p**(2/3))
    for t, nd in step_counts.items():
        for j in range(1, m):
            assert 2*(m-j) <= j*t-1
            for k in range(1, m-j):
                h, r = j*t, k*t
                if h+r < p:
                    counts[(h, r)] += 2*nd*(m-j-k)
    assert all(num <= cap3(h, r) for (h, r), num in counts.items())
    verify_one_model_map(p, ds[0], H0, m, f)
    for order in (4, 5, 6):
        if m < 2*(order-1) or 2*(order-1)*H0 > q:
            continue
        for width in (2*(order-1)*H0, q//3, q):
            if width < 2*(order-1)*H0:
                continue
            L = min(width//(2*H0), m//2)
            v = model_local(step_counts, m, width, order)
            lower = len(ds)*(m-L)*comb(L, order-1)
            upper = len(ds)*m*comb(width//H0, order-1)
            assert lower <= v <= upper, (p, order, width, lower, v, upper)
    print('relaxed model:', p, 'H=', H0, 'm=', m, 'selected=', len(ds),
          'W=', W, 'target1 mass=', len(ds)*m,
          'nonreflected local4=', model_local(step_counts, m, W, 4),
          'local5=', model_local(step_counts, m, W, 5))


def check_exponents():
    for j in range(4, 25):
        for delta in (Fraction(1, 10), Fraction(1, 2), Fraction(2*j-3, 5)):
            alpha = Fraction(2*j+7, 5)-delta
            w = Fraction(10*(2*j-3), 3*(8*j-12+5*delta))
            center = Fraction(2, 3)+w
            moment = 2-Fraction(2, j)+(alpha-j+1)*w/j
            claimed = Fraction(3, 2)-25*delta/(6*(8*j-12+5*delta))
            assert center == moment == claimed and 2-w <= center
        model_critical = Fraction(4-j, 2)+Fraction(2, 3)*(j-1)
        model_uniform = Fraction(4-j, 2)+Fraction(5, 6)*(j-1)
        assert model_critical == Fraction(j+8, 6)
        assert model_uniform == Fraction(5, 6)*Fraction(2*j+7, 5)
    print('general-j conditional exponents and model thresholds checked exactly')


if __name__ == '__main__':
    check_small_geometry()
    check_bad_characteristic()
    check_interval_cap()
    check_integer_jensen()
    check_multiscale_windows()
    check_fixed_target_windows()
    check_exponents()
    for p in (101, 1009, 10007, 100003, 1000003):
        target_one_stats(p)
    for p in (10007, 40009):
        model_stats(p)
    print('All checks passed. They do not establish any asymptotic conjecture.')
