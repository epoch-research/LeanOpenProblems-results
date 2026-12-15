#!/usr/bin/env python3
"""Independent checks for WilsonLongCycle478.md; does not access Spec.lean.

Quick check:
    OPENBLAS_NUM_THREADS=1 python3 Submission/check_wilson_long_cycle_478.py
Finite spectral certification (integer verification, multiprocessing):
    OPENBLAS_NUM_THREADS=1 python3 Submission/check_wilson_long_cycle_478.py \
        --spectral --low 101 --high 10007 --workers 24 \
        --csv Submission/wilson_spectral_range_478.csv

Floating point is used only to PROPOSE a nonsingular integer congruence matrix.
The positive-definiteness test is performed with integer matrix multiplication,
explicit overflow bounds, symmetry, and strict diagonal dominance. It does not
rely on an approximate eigenvalue or floating-point Cholesky being correct.
"""
import argparse
import csv
import hashlib
import os
from collections import Counter, defaultdict, deque
from multiprocessing import Pool

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")


def primes_upto(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    if limit >= 0:
        sieve[0] = 0
    if limit >= 1:
        sieve[1] = 0
    for a in range(2, int(limit**0.5) + 1):
        if sieve[a]:
            sieve[a * a:limit + 1:a] = b"\x00" * (((limit - a * a) // a) + 1)
    return [i for i in range(2, limit + 1) if sieve[i]]


def integer_root(n, k):
    x = max(1, int(n ** (1.0 / k)))
    while (x + 1) ** k <= n:
        x += 1
    while x ** k > n:
        x -= 1
    return x


def half_word(p):
    """w_n=min{n!,-n!,1/n!,-1/n!}, 0<=n<=(p-1)/2."""
    m = (p - 1) // 2
    fac = [1] * (m + 1)
    for i in range(1, m + 1):
        fac[i] = fac[i - 1] * i % p
    invfac = fac[m] if m % 2 else p - fac[m]
    assert fac[m] * invfac % p == 1
    w = [0] * (m + 1)
    for i in range(m, -1, -1):
        a = fac[i]
        w[i] = min(a, p - a, invfac, p - invfac)
        if i:
            invfac = invfac * i % p
    assert invfac == 1 and w[0] == 1
    return w


def full_factorials(p):
    f = [1] * p
    for n in range(1, p):
        f[n] = f[n - 1] * n % p
    return f


def orbit_of(a, p):
    b = pow(a, -1, p)
    return min(a, p - a, b, p - b)


def make_core(p, cap):
    """Delete original degree>cap; then take the multigraph 3-core.

    Each loop contributes two to degree. The physical half-edges retain their
    multiplicities.  No component is silently discarded.
    """
    w = half_word(p)
    edges = list(zip(w[:-1], w[1:]))
    original = Counter()
    for a, b in edges:
        original[a] += 1
        original[b] += 1
    banned = {a for a, d in original.items() if d > cap}
    edges = [(a, b) for a, b in edges if a not in banned and b not in banned]
    adj = defaultdict(list)
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)  # a loop is entered twice
    degree = {a: len(nbrs) for a, nbrs in adj.items()}
    active = set(adj)
    todo = deque(a for a in active if degree[a] < 3)
    while todo:
        a = todo.popleft()
        if a not in active or degree[a] >= 3:
            continue
        active.remove(a)
        for b in adj[a]:
            if b in active:
                degree[b] -= 1
                if degree[b] < 3:
                    todo.append(b)
    edges = [(a, b) for a, b in edges if a in active and b in active]
    vertices = sorted({a for edge in edges for a in edge})
    check_degree = Counter()
    for a, b in edges:
        check_degree[a] += 1
        check_degree[b] += 1
    assert all(3 <= d <= cap for d in check_degree.values())
    return vertices, edges


def exact_congruence_certificate(vertices, edges, cap):
    """Certify 8*A+7*D positive definite, for adjacency with loops doubled.

    B is rounded from 2^18 times the inverse transpose of a numerically found
    Cholesky factor; it is only a candidate.  If B is integral nonsingular and
    B^T(8*A+7*D)B is strictly diagonally dominant with positive diagonal,
    Gershgorin gives a completely exact certificate.  Every integer dot product
    and row sum is checked to be within signed 64-bit range before use.
    """
    import numpy as np
    from scipy.linalg import cholesky, solve_triangular

    n = len(vertices)
    if not n:
        return None
    where = {a: i for i, a in enumerate(vertices)}
    indexed = [(where[a], where[b]) for a, b in edges]
    adj = np.zeros((n, n), dtype=np.int64)
    degree = np.zeros(n, dtype=np.int64)
    for i, j in indexed:
        adj[i, j] += 1
        adj[j, i] += 1
        degree[i] += 1
        degree[j] += 1
    assert int(degree.max()) <= cap and int(degree.min()) >= 3
    assert np.array_equal(adj.sum(axis=1), degree)
    K = 8 * adj
    K[np.diag_indices(n)] += 7 * degree
    try:
        L = cholesky(K.astype(float), lower=True, check_finite=False)
        invlt = solve_triangular(L.T, np.eye(n), lower=False, check_finite=False)
    except (ValueError, np.linalg.LinAlgError):
        return None
    if not np.all(np.isfinite(invlt)):
        return None
    scaled = np.rint((1 << 18) * invlt)
    if np.max(np.abs(scaled)) >= 2**40:
        return None
    B = scaled.astype(np.int64)
    if np.any(np.tril(B, -1)) or np.any(np.diag(B) <= 0):
        return None
    bmax = int(np.max(np.abs(B)))
    # K has nonnegative row sums 15*degree. Every intermediate entry in C is
    # therefore bounded in absolute value by 15*cap*bmax.
    if 15 * cap * bmax >= 2**63:
        return None
    C = (7 * degree[:, None]) * B
    for i, j in indexed:
        C[i, :] += 8 * B[j, :]
        C[j, :] += 8 * B[i, :]
    cmax = int(np.max(np.abs(C)))
    # Every partial sum of each integer matrix product is bounded by this.
    if n * bmax * cmax >= 2**63:
        return None
    gram = B.T @ C
    gmax = int(np.max(np.abs(gram)))
    if n * gmax >= 2**63:
        return None
    if not np.array_equal(gram, gram.T):
        return None
    diagonal = np.diag(gram)
    if np.any(diagonal <= 0):
        return None
    row_abs = np.abs(gram).sum(axis=1, dtype=np.int64)
    margin = diagonal - (row_abs - diagonal)
    if np.any(margin <= 0):
        return None
    return n, len(edges), int(np.min(margin)), n * bmax * cmax


def certify_prime(p):
    for cap in (12, 14, 20):
        vertices, edges = make_core(p, cap)
        # The weaker bound is checked for all 101<=p<=10007, the stronger for
        # p>=907. These are comparisons of integers, without floating point.
        if 5 * len(edges) < p or (p >= 907 and 4 * len(edges) < p):
            continue
        cert = exact_congruence_certificate(vertices, edges, cap)
        if cert is not None:
            n, e, margin, dot_bound = cert
            return p, cap, n, e, margin, dot_bound
    raise AssertionError(f"No exact spectral certificate found for p={p}")


def exact_fflu_crosscheck(p):
    """Independent fraction-free LU/Sylvester check for selected small primes."""
    from flint import fmpz_mat

    row = certify_prime(p)
    _, cap, _, _, _, _ = row
    vertices, edges = make_core(p, cap)
    n = len(vertices)
    index = {v: i for i, v in enumerate(vertices)}
    A = fmpz_mat(n, n)
    deg = [0] * n
    for a, b in edges:
        i, j = index[a], index[b]
        A[i, j] += 8
        A[j, i] += 8
        deg[i] += 1
        deg[j] += 1
    for i in range(n):
        A[i, i] += 7 * deg[i]
    P, L, _, _ = A.fflu()
    assert all(P[i, j] == int(i == j) for i in range(n) for j in range(n))
    assert all(L[i, i] > 0 for i in range(n))
    return row


def quick():
    oddprimes = [p for p in primes_upto(299) if p >= 3]
    pair_checks = 0
    for p in oddprimes:
        q, m = p - 1, (p - 1) // 2
        f = full_factorials(p)
        w = [orbit_of(a, p) for a in f]
        assert w[:m + 1] == half_word(p)
        assert w == w[::-1]
        degree = Counter()
        for a, b in zip(w[:m], w[1:m + 1]):
            degree[a] += 1
            degree[b] += 1
        values = Counter(f[1:])
        R = Counter(orbit_of(a, p) for a in f[1:])
        assert degree == R
        special = {orbit_of(1, p), orbit_of(f[m], p)}
        assert len(special) == (1 if p % 4 == 3 else 2)
        D = q - len(values)
        excess = sum(max(0, d - (2 if v in special else 4))
                     for v, d in degree.items())
        assert excess <= D
        assert sum(d for v, d in degree.items() if d > 4) <= 3 * excess
        assert all(d % 2 == 0 for v, d in degree.items() if v not in special)
        kept = sum(degree[a] <= 4 and degree[b] <= 4
                   for a, b in zip(w[:m], w[1:m + 1]))
        assert kept >= m - 3 * D

        # The proof's actual majority coloring, not a lower-bound optimizer.
        parity = defaultdict(lambda: [0, 0])
        for i, v in enumerate(w[:m + 1]):
            parity[v][i % 2] += 1
        color = {v: (0 if counts[0] >= counts[1] else 1)
                 for v, counts in parity.items()}
        uncut = sum(color[a] == color[b] for a, b in zip(w[:m], w[1:m + 1]))
        assert uncut <= 2 * D + 2 * len(special), (p, D, uncut)
        mixed = {v for v, c in parity.items() if c[0] and c[1]} | special
        assert len(mixed) <= D + len(special)
        assert all(a in mixed or b in mixed or color[a] != color[b]
                   for a, b in zip(w[:m], w[1:m + 1]))

        # Uniform reflection-spacing and interval counts.
        L = integer_root(p, 3)
        B = 2 + p // (L + 1) + L * (L + 1)
        for d in range(1, q + 1):
            count = sum(w[i] == w[i + d] for i in range(q + 1 - d))
            assert count <= 2 * d + 2 * B
        if p <= 19:
            for b in range(p):
                for lam in range(1, p):
                    count = sum(f[x] == lam * f[(b - x) % p] % p for x in range(p))
                    assert count <= B
                    pair_checks += 1

        if p >= 67:
            H = integer_root(p, 6)
            cover = set(w[:m + 1:H + 1])
            cover.add(w[m])
            for d in range(1, min(H, q) + 1, 2):
                cover.update(w[i] for i in range(q + 1 - d) if w[i] == w[i + d])
            prefix = [0]
            for v in w:
                prefix.append(prefix[-1] + (v in cover))
            for i in range(q + 1):
                for j in range(i + 1, q + 1, 2):
                    if w[i] == w[j]:
                        assert prefix[j + 1] > prefix[i]
            assert len(cover) ** 6 <= 6 ** 6 * p ** 5

            # Stronger version: kill every contiguous return, even or odd.
            cover_all = set(w[:m + 1:H + 1])
            cover_all.add(w[m])
            for d in range(1, min(H, q) + 1):
                cover_all.update(w[i] for i in range(q + 1 - d) if w[i] == w[i + d])
            assert len(cover_all) ** 6 <= 7 ** 6 * p ** 5
            run = []
            for v in w + [None]:
                if v in cover_all or v is None:
                    assert len(run) <= H and len(run) == len(set(run))
                    run = []
                else:
                    run.append(v)

        if p <= 61:
            for h in range(1, q):
                ratios = [((i + h) * pow(i, -1, p)) % p for i in range(1, q - h + 1)]
                assert len(ratios) == len(set(ratios))
    print(f"actual orbit/degree/majority/cover/Costas checks: {len(oddprimes)} primes <=299")
    print(f"uniform reflected-factorial spacing checks: {pair_checks} (p,b,lambda) cases")
    # An actual spliced odd cycle that survives the all-contiguous-walk cover.
    p = 1009
    half = half_word(p)
    w = half + half[-2::-1]
    H = integer_root(p, 6)
    cover = set(half[::H + 1])
    cover.add(half[-1])
    for d in range(1, H + 1):
        cover.update(w[i] for i in range(p - d) if w[i] == w[i + d])
    prefix = [0]
    for v in w:
        prefix.append(prefix[-1] + (v in cover))
    for i in range(p):
        for j in range(i + 1, p):
            if w[i] == w[j]:
                assert prefix[j + 1] > prefix[i]
    cycle = [404, 273, 145, 50, 307, 267, 156, 65, 104, 236, 66, 338, 119, 404]
    positions = [146, 186, 187, 458, 206, 82, 406, 303, 410, 27, 158, 475, 39]
    assert H == 3 and len(cover) == 99 and len(positions) % 2 == 1
    assert len(set(cycle[:-1])) == len(positions) and not set(cycle) & cover
    for i, a, b in zip(positions, cycle, cycle[1:]):
        assert {half[i - 1], half[i]} == {a, b}
    print("p=1009: all-interval cover has 99 vertices; a spliced 13-cycle survives")
    for p in (101, 197, 331, 619, 1009):
        print("independent FFLU and integer-congruence certificate:", exact_fflu_crosscheck(p))
    # Independently verify explicit integer witnesses that the cap-12 graph
    # does NOT have the proposed 1/8 gap at these two primes.
    import json
    witness_path = os.path.join(os.path.dirname(__file__), "wilson_cap12_negative_478.json")
    with open(witness_path) as f:
        witnesses = json.load(f)
    for item in witnesses:
        p, cap = item["p"], item["cap"]
        vertices, edges = make_core(p, cap)
        assert vertices == item["vertices"] and len(vertices) == len(item["z"])
        where = {v: i for i, v in enumerate(vertices)}
        z = item["z"]
        degree = Counter()
        for a, b in edges:
            degree[a] += 1
            degree[b] += 1
        val = 7 * sum(degree[v] * z[where[v]] ** 2 for v in vertices)
        val += 16 * sum(z[where[a]] * z[where[b]] for a, b in edges)
        assert val == item["exact_zKz"] and val < 0
        print(f"cap-12 failure at p={p}, exact negative quadratic form={val}")
    print("Spec.lean was not accessed.")


def spectral(lo, hi, workers, filename):
    ps = [p for p in primes_upto(hi) if p >= lo and p >= 3]
    assert ps
    with Pool(workers) as pool:
        rows = sorted(pool.imap_unordered(certify_prime, ps, chunksize=1))
    assert [r[0] for r in rows] == ps
    if filename:
        with open(filename, "w", newline="") as f:
            out = csv.writer(f)
            out.writerow(["p", "original_degree_cap", "vertices", "half_edges", "min_exact_Gershgorin_margin", "exact_dot_product_bound"])
            out.writerows(rows)
        digest = hashlib.sha256(open(filename, "rb").read()).hexdigest()
        print(f"wrote {filename}; SHA256={digest}")
    low = min(rows, key=lambda r: r[3] / r[0])
    later = [r for r in rows if r[0] >= 907]
    low_later = min(later, key=lambda r: r[3] / r[0]) if later else None
    print(f"certified {len(rows)} primes from {rows[0][0]} to {rows[-1][0]}")
    print("minimum e/p:", low[3], "/", low[0], "at p=", low[0])
    if low_later:
        print("minimum e/p for p>=907:", low_later[3], "/", low_later[0], "at p=", low_later[0])
    print("degree-cap choices:", sorted(Counter(r[1] for r in rows).items()))
    print("fallbacks:", [(r[0], r[1]) for r in rows if r[1] != 12])
    print("all matrices 8*A+7*D exactly positive definite")
    print("Spec.lean was not accessed.")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--spectral", action="store_true")
    parser.add_argument("--low", type=int, default=101)
    parser.add_argument("--high", type=int, default=10007)
    parser.add_argument("--workers", type=int, default=8)
    parser.add_argument("--csv")
    args = parser.parse_args()
    if args.spectral:
        spectral(args.low, args.high, args.workers, args.csv)
    else:
        quick()


if __name__ == "__main__":
    main()
