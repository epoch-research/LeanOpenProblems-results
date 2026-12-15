#!/usr/bin/env python3
"""Finite exact checks of GlobalSparseProcessNoGo.md.

The proof in the note is asymptotic and is not replaced by these tests.  This
script checks the key finite covariance/Stein algebra with rational arithmetic
for random projection and contraction DPP kernels and independent uniform
microcanonical blocks.  It also checks the finite-cell factorial inequality
exhaustively over a specified range and prints deterministic mean/TV bounds for
the explicit all-prefix microcanonical model.

Requires only the Python standard library.
"""
from __future__ import annotations

from fractions import Fraction as F
from itertools import combinations, product
from math import comb, exp, factorial, log, pi, sqrt
from random import Random


def eye(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def transpose(a):
    return [list(x) for x in zip(*a)]


def matmul(a, b):
    bt = transpose(b)
    return [[sum((x * y for x, y in zip(row, col)), F(0)) for col in bt]
            for row in a]


def inv(a):
    n = len(a)
    aug = [list(row) + e for row, e in zip(a, eye(n))]
    for col in range(n):
        piv = next((i for i in range(col, n) if aug[i][col]), None)
        if piv is None:
            raise ValueError("singular")
        aug[col], aug[piv] = aug[piv], aug[col]
        d = aug[col][col]
        aug[col] = [x / d for x in aug[col]]
        for row in range(n):
            if row != col:
                d = aug[row][col]
                if d:
                    aug[row] = [x - d * y for x, y in zip(aug[row], aug[col])]
    return [row[n:] for row in aug]


def determinant(a):
    n = len(a)
    if not n:
        return F(1)
    m = [list(row) for row in a]
    out = F(1)
    for col in range(n):
        piv = next((i for i in range(col, n) if m[i][col]), None)
        if piv is None:
            return F(0)
        if piv != col:
            m[col], m[piv] = m[piv], m[col]
            out = -out
        pivot = m[col][col]
        out *= pivot
        for row in range(col + 1, n):
            if m[row][col]:
                factor = m[row][col] / pivot
                for j in range(col + 1, n):
                    m[row][j] -= factor * m[col][j]
                m[row][col] = F(0)
    return out


def subdet(k, vertices):
    ids = sorted(vertices)
    return determinant([[k[i][j] for j in ids] for i in ids])


def falling_ratio(m, n, k):
    if k > m:
        return F(0)
    return F(comb(m, k), comb(n, k))


def poisson_tv(prob, lam):
    lam = float(lam)
    if lam == 0:
        return 1.0 - float(prob[0])
    weights = [exp(-lam)]
    for k in range(1, len(prob)):
        weights.append(weights[-1] * lam / k)
    tail = max(0.0, 1 - sum(weights))
    return 0.5 * (sum(abs(float(p) - q) for p, q in zip(prob, weights)) + tail)


def check_finite_matching(n, p, gamma, inclusion):
    edges = [(i, n - i) for i in range((n + 1) // 2)]
    q = [inclusion(set(e)) for e in edges]
    for i in range(n + 1):
        assert sum(gamma[i], F(0)) <= p[i], ("row sum", n, i)
    for e, qe in zip(edges, q):
        assert F(0) <= qe <= p[e[0]] * p[e[1]]
    for a, b in combinations(range(len(edges)), 2):
        e, f = edges[a], edges[b]
        diff = q[a] * q[b] - inclusion(set(e + f))
        rhs = 4 * sum((p[n-u] * p[n-v] * gamma[u][v]
                       for u in e for v in f), F(0))
        assert F(0) <= diff <= rhs, ("pair deficit", n, e, f, diff, rhs)
    lam = sum(q, F(0))
    deficit = sum((x*x for x in q), F(0))
    deficit += 2 * sum((q[a]*q[b] - inclusion(set(edges[a] + edges[b]))
                        for a, b in combinations(range(len(edges)), 2)), F(0))
    t = sum((p[i] * p[n-i]**2 for i in range(n + 1)), F(0))
    assert 0 <= deficit <= 5*t, ("variance deficit", n, deficit, t)

    # Exact binomial-moment inversion gives the full distribution of S.
    moments = [F(0)] * (len(edges) + 1)
    for k in range(len(edges) + 1):
        for chosen in combinations(edges, k):
            vertices = {v for edge in chosen for v in edge}
            moments[k] += inclusion(vertices)
    prob = [sum(((-1)**(j-k) * comb(j, k) * moments[j]
                 for j in range(k, len(edges)+1)), F(0))
            for k in range(len(edges)+1)]
    assert all(x >= 0 for x in prob) and sum(prob, F(0)) == 1
    mean = sum((F(i)*x for i, x in enumerate(prob)), F(0))
    var = sum(((F(i)-mean)**2*x for i, x in enumerate(prob)), F(0))
    assert mean == lam and lam-var == deficit
    tv = poisson_tv(prob, lam)
    if lam:
        stein_bound = min(1.0, 1.0/float(lam))*float(deficit)
        assert tv <= stein_bound + 1e-10, ("Stein", n, tv, stein_bound)
    else:
        assert tv == 0
    return tv


def make_kernel(rng, size, rank, projection):
    # Identity in the first rows guarantees full column rank.
    b = [[F(int(i == j) if i < rank else rng.randint(-3, 3))
          for j in range(rank)] for i in range(size)]
    bt = transpose(b)
    if projection:
        return matmul(matmul(b, inv(matmul(bt, b))), bt)
    scale = 1 + sum((x*x for row in b for x in row), F(0))
    return [[v/scale for v in row] for row in matmul(b, bt)]


def check_dpps(rng):
    count = 0
    for n in range(3, 11):
        size = n+1
        for projection in (False, True):
            for _ in range(6):
                rank = rng.randint(1, size-1)
                k = make_kernel(rng, size, rank, projection)
                p = [k[i][i] for i in range(size)]
                gamma = [[k[i][j]**2 for j in range(size)] for i in range(size)]
                if projection:
                    assert matmul(k, k) == k
                check_finite_matching(n, p, gamma, lambda s: subdet(k, s))
                count += 1
    return count


def make_blocks(rng, size):
    points = list(range(size))
    rng.shuffle(points)
    blocks = []
    while points:
        count = rng.randint(1, min(5, len(points)))
        chosen, points = points[:count], points[count:]
        blocks.append((set(chosen), rng.randint(0, count)))
    return blocks


def check_uniform_blocks(rng):
    count = 0
    for n in range(3, 13):
        size = n+1
        for _ in range(30):
            blocks = make_blocks(rng, size)
            p = [F(0)] * size
            gamma = [[F(0)] * size for _ in range(size)]
            for cell, m in blocks:
                N = len(cell)
                q = F(m, N)
                for i in cell:
                    p[i] = q
                    if N > 1:
                        for j in cell:
                            if i != j:
                                gamma[i][j] = q*(1-q)/(N-1)
            def inclusion(s):
                out = F(1)
                for cell, m in blocks:
                    out *= falling_ratio(m, len(cell), len(s & cell))
                return out
            check_finite_matching(n, p, gamma, inclusion)
            count += 1
    return count


def check_falling_factorial_inequality():
    count = 0
    for n in range(2, 101):
        for m in range(n+1):
            p = F(m, n)
            gamma = p*(1-p)/(n-1)
            for u, v in product((1, 2), repeat=2):
                if u+v > n:
                    continue
                d = falling_ratio(m, n, u)*falling_ratio(m, n, v)
                d -= falling_ratio(m, n, u+v)
                upper = 4*u*v*gamma*p**(u+v-2)
                assert F(0) <= d <= upper, (n, m, u, v, d, upper)
                count += 1
    return count


def check_rigid_pairwise_negative():
    # Category counts give exact two- and three-edge probabilities.
    for k in range(1, 21):
        for s in range(2, 31):
            m = k*s*s
            singles = 2*k*(s-1)
            p = F(1, s)
            same_edge_cov = F(k, m)-p*p
            cross_cov = -p*(1-p)/F(2*(m-1))
            eu = p*p+cross_cov  # U=X_a X_b from different pairs
            ev = 2*p-eu        # V=X_a' OR X_b'
            euv = F(k*(k-1+singles), m*(m-1))
            exact = F((s-1)**2, 4*s**4*(m-1)**2)
            assert same_edge_cov == 0 and cross_cov < 0
            assert euv-eu*ev == exact > 0

    # Enumerate all 48 outcomes at k=1,s=2 to check those formulas directly.
    m, k, singles = 4, 1, 2
    states = []
    for full in combinations(range(m), k):
        other = [i for i in range(m) if i not in full]
        for single in combinations(other, singles):
            for directions in product((0, 1), repeat=singles):
                mask = sum(3 << (2*i) for i in full)
                mask += sum(1 << (2*i+side) for i, side in zip(single, directions))
                states.append(mask)
    assert len(states) == 48
    a, ap, b, bp = 0, 1, 2, 3
    mean = lambda pred: F(sum(bool(pred(x)) for x in states), len(states))
    x = lambda state, i: bool(state & (1 << i))
    u = lambda state: x(state, a) and x(state, b)
    v = lambda state: x(state, ap) or x(state, bp)
    assert mean(lambda z: u(z) and v(z))-mean(u)*mean(v) == F(1, 576)
    assert all(sum(x(z, i) for i in range(2*m)) == 4 for z in states)
    assert all(sum(x(z, 2*i) and x(z, 2*i+1) for i in range(m)) == 1
               for z in states)
    return 20*29


def check_exact_mean_interval(horizon=300):
    # Formal linear combinations of log(k), with exact rational coefficients.
    # No numerical logarithms or hidden identities among logarithms are used.
    def plus(*terms):
        out = {}
        for scale, term in terms:
            for k, coefficient in term.items():
                out[k] = out.get(k, F(0)) + scale*coefficient
        return {k: coefficient for k, coefficient in out.items() if coefficient}
    q = [{}, {2: F(1)}]  # c=1, q[1]=log(2)
    for j in range(2, horizon+1):
        increment = {j+1: F(1), j: F(-1)}
        q.append(plus((F(1, 2), q[(j+1)//2]), (F(1, 2), increment)))
    for n in range(2, horizon+1):
        terms = [(F(1), q[max(i, n-i)]) for i in range(1, n)]
        assert plus(*terms) == {n: F(1)}, ("exact interval mean", n)
    # A separate numerical sanity check of survival monotonicity at a larger scale.
    qs = [0.0, log(2)]
    for j in range(2, 100001):
        qs.append((qs[(j+1)//2] + log(1+1/j))/2)
    assert all(qs[j] >= qs[j+1] > 0 for j in range(1, len(qs)-1))
    return horizon-1


def example_at(n, c=1):
    alpha = sqrt(c/pi)
    p = [0.0]*(n+1)
    cell = [0]*(n+1)
    gamma = [0.0]
    j = 1
    while j**4 <= n:
        lo, hi = j**4, (j+1)**4
        size = hi-lo
        m = min(size, int(alpha*size*sqrt(log(lo+2)/(lo+1))))
        q = m/size
        gamma.append(q*(1-q)/(size-1) if size > 1 else 0.0)
        for i in range(lo, min(hi, n+1)):
            p[i] = q
            cell[i] = j
        j += 1
    lam = sum(p[i]*p[n-i]-(gamma[cell[i]] if cell[i] == cell[n-i] else 0)
              for i in range((n+1)//2))
    diag = p[n//2] if n % 2 == 0 else 0.0
    t = sum(p[i]*p[n-i]**2 for i in range(n+1))
    bound = 5*min(1, 1/lam)*t if lam else 0.0
    print(f"  n={n:>7}: mean/log n={(2*lam+diag)/log(n):.6f}, "
          f"TV bound(S,Poisson)={bound:.6f}, diagonal p={diag:.6f}")


def main():
    rng = Random(661924)
    print("exact formal-log interval mean identities:", check_exact_mean_interval())
    print("rigid pairwise-negative covariance cases:", check_rigid_pairwise_negative())
    print("exact hypergeometric factor cases:", check_falling_factorial_inequality())
    print("exact finite DPP kernels:", check_dpps(rng))
    print("exact independent microcanonical block laws:", check_uniform_blocks(rng))
    print("explicit c=1 global model (finite computations only):")
    for n in (10**4, 10**5, 10**6):
        example_at(n)
    print("All exact finite checks passed.  Asymptotics are proved in the note.")


if __name__ == "__main__":
    main()
