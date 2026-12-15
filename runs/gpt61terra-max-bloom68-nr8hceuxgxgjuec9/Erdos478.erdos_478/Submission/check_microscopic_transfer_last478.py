"""Finite, independent checks of conditional identities in MicroscopicTransferLast478.md.

Run: python3 Submission/check_microscopic_transfer_last478.py
This is a sanity check, not a proof of the prime family or any limit.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod
from sympy import Poly, divisors, primerange, primitive_root, resultant, symbols


def subgroup_logs(p):
    q = p - 1
    g = int(primitive_root(p))
    a = 1
    logs = {}
    for k in range(q):
        logs[a] = k
        a = a * g % p
    assert len(logs) == q and a == 1
    return logs


def verify_prime(p):
    q = p - 1
    L = min(5, q - 2)
    J = range(1, q - L + 1)
    Q = len(J)
    f = [1]
    for n in range(1, q + 1):
        f.append(f[-1] * n % p)
    logs = subgroup_logs(p)
    cases = 0
    for m in divisors(q):
        m = int(m)
        if not 2 <= m <= 8:
            continue
        b = q // m
        coset = {a: k % m for a, k in logs.items()}
        for d in range(1, L):
            for e in range(d + 1, L + 1):
                r = e - d
                same = [n for n in J if coset[f[n+d]] == coset[f[n+e]]]
                double = [n for n in J if f[n+d] == f[n+e]]
                assert len(double) <= r
                if r == 1:
                    assert not double
                assert all(n in same for n in double)
                # Enumerate all independent singleton targets U.
                E = A = B = AB = 0
                for n in J:
                    x, y = f[n+d], f[n+e]
                    for u in range(1, p):
                        hit = coset[x] == coset[u] == coset[y]
                        E += hit
                        A += hit and x == u
                        B += hit and y == u
                        AB += hit and x == u and y == u
                assert (E, A, B, AB) == (b*len(same), len(same), len(same), len(double))
                if same:
                    assert Fraction(A, E) == Fraction(1, b)
                    assert Fraction(AB, E) == Fraction(len(double), b*len(same))
                # Relative labels P_d(n), P_e(n), grouped by both cosets.
                for a in range(m):
                    for c in range(m):
                        selected = []
                        for n in J:
                            x = f[n+d] * pow(f[n], -1, p) % p
                            y = f[n+e] * pow(f[n], -1, p) % p
                            if coset[x] == a and coset[y] == c:
                                selected.append(x)
                        if d == 1 and selected:
                            # P_1(n)=n+1 is injective, so TV is exactly 1-N/b.
                            assert len(set(selected)) == len(selected)
                            counts = Counter(selected)
                            tv = sum(abs(Fraction(counts[u], len(selected)) - Fraction(1, b))
                                     for u in range(1, p) if coset[u] == a) / 2
                            assert tv == 1 - Fraction(len(selected), b)
                cases += 1
        # Check the general k-hit exact count, independently of any splitting condition.
        for k in (3, 4):
            for offsets in combinations(range(1, L+1), k):
                common = [n for n in J if len({coset[f[n+j]] for j in offsets}) == 1]
                pair = [n for n in common if f[n+offsets[0]] == f[n+offsets[-1]]]
                triple = [n for n in common if len({f[n+j] for j in offsets[:3]}) == 1]
                E = singles = AB = ABC = 0
                for n in J:
                    for u in range(1, p):
                        hit = all(coset[f[n+j]] == coset[u] for j in offsets)
                        E += hit
                        singles += hit and f[n+offsets[0]] == u
                        AB += hit and f[n+offsets[0]] == u == f[n+offsets[-1]]
                        ABC += hit and all(f[n+j] == u for j in offsets[:3])
                assert (E, singles, AB, ABC) == (b*len(common), len(common), len(pair), len(triple))
                if common:
                    assert Fraction(singles, E) == Fraction(1, b)
                    assert Fraction(AB, E) == Fraction(len(pair), b*len(common))
                cases += 1
    return cases


def check_occupancy_tv_all_words():
    checked = 0
    for q in range(2, 6):
        for word in product(range(q), repeat=q):
            counts = Counter(word)
            for m in divisors(q):
                m = int(m)
                b = q // m
                for c in range(m):
                    labels = [x for x in range(q) if x % m == c]
                    N = sum(counts[x] for x in labels)
                    if not N:
                        continue
                    M = sum(counts[x] > 0 for x in labels)
                    tv = sum(abs(Fraction(counts[x], N) - Fraction(1, b)) for x in labels) / 2
                    empty = 1 - Fraction(M, b)
                    assert 0 <= tv - empty <= Fraction(max(0, N-b), N)
                    if N <= b:
                        assert tv == empty
                    checked += 1
    return checked


def check_fixed_phase_joint_all_words():
    checked = 0
    for q in range(2, 6):
        for word in product(range(q), repeat=q):
            counts = Counter(word)
            for m0 in divisors(q):
                m = int(m0)
                b = q // m
                N = [sum(counts[x] for x in range(q) if x % m == c) for c in range(m)]
                for k in range(2, min(3, q) + 1):
                    Ck = sum(comb(v, k) for v in counts.values())
                    CkH = sum(comb(v, k) for v in N)
                    E = all_hit = 0
                    marginals = [0] * k
                    for idx in combinations(range(q), k):
                        for u in range(q):
                            eligible = all(word[j] % m == u % m for j in idx)
                            E += eligible
                            all_hit += eligible and all(word[j] == u for j in idx)
                            for t, j in enumerate(idx):
                                marginals[t] += eligible and word[j] == u
                    assert E == b*CkH and all_hit == Ck
                    assert all(z == CkH for z in marginals)
                    checked += 1
    return checked


def check_polynomial_geometry():
    X = symbols("X")
    F = {r: prod(X+j for j in range(1, r+1)) - 1 for r in range(2, 8)}
    for r in F:
        assert Poly(F[r], X).is_irreducible
        assert all(F[r].subs(X, t) != 0 for t in range(-20, 21))
    translated = [(r, h) for r in range(2, 5) for h in range(-2, 3)]
    for (r, h), (s, k) in combinations(translated, 2):
        assert resultant(F[r].subs(X, X-h), F[s].subs(X, X-k), X) != 0
    return len(F), comb(len(translated), 2)


def check_marked_gap_law():
    # For the proven family, the pair (d,e) has unnormalized weight e-d,
    # except that adjacent offsets have weight zero. Check the exact grouped
    # gap formulas and the rational integral in the TV limit.
    for m in (3, 4, 8, 16, 32, 64, 128, 256, 1024):
        S2 = sum(r*(m-r) for r in range(2, m))
        assert S2 == m*(m-1)*(m+1)//6 - (m-1)
        c = comb(m, 2)
        actual = [Fraction(0, 1)] + [Fraction(r*(m-r), S2) for r in range(2, m)]
        independent = [Fraction(m-r, c) for r in range(1, m)]
        assert sum(actual) == sum(independent) == 1
        tv = sum(abs(a-b) for a, b in zip(actual, independent))/2
        if m == 3:
            assert tv == Fraction(2, 3)
        if m == 1024:
            assert abs(tv - Fraction(8, 27)) < Fraction(1, m)
    # The integral over the negative part of (1-x)(6x-2) is the TV.
    assert Fraction(2, 3)-Fraction(4, 9)+Fraction(2, 27) == Fraction(8, 27)
    return tv


if __name__ == "__main__":
    primes = list(primerange(5, 83))
    ncases = sum(verify_prime(int(p)) for p in primes)
    print(f"checked {ncases} prime/divisor/offset cases over {len(primes)} primes")
    print(f"checked {check_occupancy_tv_all_words()} abstract word/coset cases")
    print(f"checked {check_fixed_phase_joint_all_words()} fixed-phase word/coset/moment cases")
    nr, ns = check_polynomial_geometry()
    print(f"checked {nr} irreducible polynomials and {ns} shifted resultants")
    tv = check_marked_gap_law()
    print(f"checked marked gap laws; TV at m=1024 is {float(tv):.12f}, limit 8/27")
