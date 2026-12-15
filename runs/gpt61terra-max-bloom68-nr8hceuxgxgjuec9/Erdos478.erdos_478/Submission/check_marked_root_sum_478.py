#!/usr/bin/env python3
"""Finite checks for MarkedRootSum478.md; none proves an asymptotic theorem."""

from collections import Counter, defaultdict
from itertools import combinations
from math import ceil, cos, pi, sin, sqrt
from random import Random

from sympy import isprime, nextprime


def equality_roots(w):
    """Nonwrapping starting positions of every equal-letter gap, including 0."""
    positions = defaultdict(list)
    for i, z in enumerate(w):
        positions[z].append(i)
    out = defaultdict(list)
    for indices in positions.values():
        for i, j in combinations(indices, 2):
            out[j-i].append(i)
    for starts in out.values():
        starts.sort()
    return out


def interval_energy(w):
    return sum(x*x for x in Counter(w).values())


def check_word_lemma():
    rng = Random(478003)
    trials = 0
    for N in range(2, 62):
        for _ in range(25):
            w = [rng.randrange(1, rng.randrange(3, 12)) for _ in range(N)]
            roots = equality_roots(w)
            for H in set((1, rng.randrange(1, N+1), N)):
                L = rng.randrange(1, H+1)
                intervals = [w[j*H:min((j+2)*H, N)]
                             for j in range((N+H-1)//H)]
                short = sum(len(roots.get(d, ())) for d in range(1, L))
                left = L*sum(map(interval_energy, intervals))
                right = 3*H*(2*N+4*short)
                assert left <= right, (N, H, L, left, right)
                total = sum(len(roots.get(d, ())) for d in range(1, H+1))
                assert 2*total <= sum(map(interval_energy, intervals))
                trials += 1
    return trials


def check_autocorrelation_smoothing():
    """Check (6a)-(6b) with exact integer weights, including signed gaps."""
    rng = Random(478229)
    trials = 0
    for N in range(2, 40):
        for _ in range(12):
            size = rng.randrange(2, 9)
            w = [rng.randrange(size) for _ in range(N)]
            perm = list(range(size))
            rng.shuffle(perm)
            H = rng.randrange(1, N)
            L = rng.randrange(2, min(N+5, 14))
            weights = [rng.randrange(5) for _ in range(L)]
            if not any(weights):
                weights[0] = 1
            K = sum(weights)
            # e[d] also includes negative shifts; e_eq is the identity case.
            e = {d: sum(w[n+d] == perm[w[n]]
                        for n in range(N) if 0 <= n+d < N)
                 for d in range(1-N, N)}
            eq = {d: sum(w[n+d] == w[n] for n in range(N-d))
                  for d in range(N)}
            Q = (N*sum(k*k for k in weights)
                 + 2*sum(eq.get(d, 0)
                         * sum(weights[i]*weights[i+d] for i in range(L-d))
                         for d in range(1, L)))
            total = 0
            for D in range(2-L, H+L):
                cross = sum(weights[i]*weights[j]*e.get(D+j-i, 0)
                            for i in range(L) for j in range(L))
                assert 0 <= cross <= Q, (N, H, L, D, cross, Q)
                total += cross
            marked = sum(e[d] for d in range(1, H+1))
            assert K*K*marked <= total <= (H+2*L-2)*Q
            trials += 1
    # The trigonometric kernel identities (6c), checked independently.
    for L in range(2, 100):
        weights = [sin(pi*(i+.5)/L) for i in range(L)]
        K = sum(weights)
        moment = sum(abs(i-j)*weights[i]*weights[j]
                     for i in range(L) for j in range(L))
        assert abs(K-1/sin(pi/(2*L))) < 1e-9
        assert abs(sum(k*k for k in weights)-L/2) < 1e-9
        assert abs(moment-(L/4)*K*K) < 1e-7
    return trials


def factorial_values(p):
    w = [1]
    for n in range(1, p):
        w.append(w[-1]*n % p)
    return w


def check_structured_marked():
    """Check sparse-word and quotient-set bounds, including M(B)=0."""
    rng = Random(478884)
    tests = empty_hits = 0
    for p in (11, 17, 23, 31, 43, 59, 71, 97):
        f = factorial_values(p)
        roots = equality_roots(f)
        samples = [{a} for a in range(1, p)]
        samples += [{a for a in range(1, p) if rng.randrange(4) == 0}
                    for _ in range(18)]
        samples += [set(range(1, p))]
        for B in samples:
            if not B:
                continue
            M = sum(z in B for z in f)
            D = len({x*pow(y, -1, p) % p for x in B for y in B})
            assert M <= 4*p**(2/3)*D**(1/3)+1e-8
            if not M:
                empty_hits += 1
            for H in set((1, rng.randrange(1, p), p-1)):
                S = sum(f[n] in B for d, starts in roots.items()
                        if d <= H for n in starts)
                assert S <= 2.5*H*sqrt(M)+1e-8, (p, B, H, M, S)
                assert S <= 5*H*p**(1/3)*D**(1/6)+1e-8
                if M:
                    smoothed = (H+pi*sqrt(2*M))*(pi*sqrt(M)/(2*sqrt(2))+0.25)
                    assert S <= smoothed+1e-8
                tests += 1
    return tests, empty_hits


def check_factorials():
    rng = Random(478104)
    primes = [p for p in range(3, 103) if isprime(p)]
    count = 0
    for p in primes:
        q = p-1
        f = factorial_values(p)
        roots = equality_roots(f)
        for d in range(1, p):
            r = len(roots.get(d, ()))
            assert r <= d
            positive = sum(n > 0 for n in roots.get(d, ()))
            assert r == positive + int(f[d] == 1)
            # The elementary marked-root spacing inequality.
            spacings = Counter(y-x for x, y in combinations(roots.get(d, ()), 2))
            assert all(v <= h-1 for h, v in spacings.items())
        for H in (1, max(1, ceil(sqrt(p))), max(1, q//2), q):
            S = sum(len(roots.get(d, ())) for d in range(1, H+1))
            assert S <= 6*H*sqrt(p)
        inv = [pow(x, -1, p) for x in f]
        for _ in range(20):
            lam = rng.randrange(1, p)
            target = rng.randrange(1, p)
            H = rng.randrange(1, p)
            degree_target = 1
            count_fixed = count_eq = 0
            for d in range(1, H+1):
                degree_target = degree_target*lam % p
                one = sum(f[n+d]*inv[n] % p == degree_target
                          for n in range(p-d))
                scaled = sum(f[n+d]*inv[n] % p == target*degree_target % p
                             for n in range(p-d))
                assert one <= d and scaled <= d
                count_eq += one
                count_fixed += scaled
            assert count_eq <= 6*H*sqrt(p)
            assert count_fixed <= 12*H*sqrt(p)
            assert count_eq <= 2.5*H*sqrt(p)
            assert count_fixed <= 2.5*H*sqrt(p)
            smoothed = (H+pi*sqrt(2*p))*(pi*sqrt(p)/(2*sqrt(2))+0.25)
            assert count_eq <= smoothed and count_fixed <= smoothed
            count += 1
        # The matrix [rho_|i-j|] is a Gram matrix.  Directly test its
        # cosine quadratic form and the full-splitting necessary condition.
        for H in range(1, min(q, 16)+1):
            n = H+1
            v = [cos(pi*(j+.5)/n) for j in range(n)]
            cc = [p] + [len(roots.get(d, ())) for d in range(1, n)]
            quad = sum(v[i]*v[j]*cc[abs(i-j)]
                       for i in range(n) for j in range(n))
            assert quad > -1e-7
            spectral = 1/(2*sin(pi/(2*n))**2)
            deficit = sum(d-cc[d] for d in range(1, n))
            assert 2*deficit+p+1e-8 >= spectral
            if all(cc[d] == d for d in range(1, n)):
                assert p+1e-9 >= spectral
    return len(primes), count


def check_triple_reductions():
    rng = Random(478881)
    cross_gap = incidence = block_tests = 0
    for p in (11, 17, 23, 31, 43, 59, 71, 97):
        f = factorial_values(p)
        roots = equality_roots(f)
        for H in range(2, min(p-1, 21)+1):
            overlap = sum(len(set(roots.get(d, ())) & set(roots.get(e, ())))
                          for d in range(1, H+1) for e in range(d+1, H+1))
            triples = sum(1 for n in range(p) for h in range(1, H)
                          for r in range(1, H-h+1)
                          if n+h+r < p and f[n] == f[n+h] == f[n+h+r])
            assert triples == overlap
            S = sum(len(roots.get(d, ())) for d in range(1, H+1))
            assert S*S <= p*(S+2*overlap)
            cross_gap += 1
        for _ in range(12):
            B = {z for z in range(1, p) if rng.randrange(3) == 0}
            if not B:
                continue
            K = len(B)
            for h in range(1, min(4, p)):
                for r in range(1, min(4, p-h)):
                    triple_count = sum(f[n] in B and f[n+h] in B and f[n+h+r] in B
                                       for n in range(p-h-r))
                    Rz = Counter()
                    Rbz = Counter()
                    for t in range(p):
                        ft = gt = 1
                        for j in range(1, h+1):
                            ft = ft*(t+j) % p
                        for j in range(h+1, h+r+1):
                            gt = gt*(t+j) % p
                        if not ft or not gt:
                            continue
                        invf = pow(ft, -1, p)
                        for b in B:
                            if b*invf % p in B:
                                z = b*gt % p
                                Rz[z] += 1
                                Rbz[(b, z)] += 1
                    U = sum(Rz[z] for z in B)
                    E = sum(c*c for c in Rz.values())
                    diag = sum(c*c for c in Rbz.values())
                    assert triple_count <= U
                    assert U*U <= K*E
                    assert diag <= h*r*K*K
                    incidence += 1
            M = sum(z in B for z in f)
            if M >= 16:
                J = ceil(8*p/M)
                assert J <= p
                best = max((sum(f[n] in B and f[n+h] in B and f[n+h+r] in B
                                for n in range(p-h-r))
                            for h in range(1, J) for r in range(1, J-h+1)),
                           default=0)
                assert 96*p*p*best >= M**3
                block_tests += 1
    return cross_gap, incidence, block_tests


def auxiliary(ell):
    assert ell >= 5 and isprime(ell)
    B = ell-1
    return [((b+1)*r+b*b) % ell for b in range(B) for r in range(ell)]


def check_auxiliary():
    checked = 0
    for ell in (5, 7, 11, 13, 17, 23, 29, 41):
        u = auxiliary(ell)
        roots = equality_roots(u)
        for d, starts in roots.items():
            assert len(starts) <= min(2*d, 2*ell)
            spacing = Counter(y-x for x, y in combinations(starts, 2))
            assert all(v <= 2*h for h, v in spacing.items())
        B = ell-1
        for T in range(1, B):
            H = min((T+1)*ell, len(u)-1)
            lhs = sum(len(s) for d, s in roots.items() if d <= H)
            rhs = ell*sum(B-t for t in range(1, T+1))
            assert lhs >= rhs
        checked += 1
    return checked


def generic_orbits(p):
    seen = set()
    orbits = []
    for a in range(1, p):
        if a in seen:
            continue
        inv = pow(a, -1, p)
        orb = {a, (-a) % p, inv, (-inv) % p}
        seen.update(orb)
        if len(orb) == 4:
            orbits.append(sorted(orb))
    return orbits


def reflected_model(p, ell):
    assert isprime(p) and isprime(ell) and p >= 400*ell*ell
    q = p-1
    m = q//2
    u = auxiliary(ell)
    N0 = len(u)
    assert 2+10*(N0-1) < m
    orbits = generic_orbits(p)
    selected = [o[0] for o in orbits[:ell]]
    selected[0] = next(a for a in orbits[0] if a != 2)
    remaining = iter(orbits[ell:])
    w = [None]*(p)
    w[0] = w[1] = w[q-1] = 1
    w[q] = p-1
    if m % 2:
        w[m] = p-1
    else:
        nonresidue = next(a for a in range(2, p) if pow(a, q//2, p) == p-1)
        w[m] = pow(nonresidue, q//4, p)
        assert w[m]*w[m] % p == p-1
    occupied = set()
    for i, z in enumerate(u):
        n = 2+10*i
        occupied.add(n)
        a = selected[z]
        w[n] = a
        w[q-n] = -pow(a, -1, p) % p
    for parity in (0, 1):
        places = [n for n in range(2, m) if n not in occupied and n % 2 == parity]
        for off in range(0, len(places), 2):
            orbit = next(remaining)
            a = orbit[0]
            for n, z in zip(places[off:off+2], (a, -a % p)):
                w[n] = z
                w[q-n] = (1 if n % 2 else -1)*pow(z, -1, p) % p
    assert all(z is not None and 0 < z < p for z in w)
    assert all(w[n]*w[q-n] % p == (1 if n % 2 else p-1)
               for n in range(p))
    return w


def check_model():
    records = []
    for ell in (5, 7, 11, 13):
        p = int(nextprime(400*ell*ell))
        w = reflected_model(p, ell)
        roots = equality_roots(w)
        for d, starts in roots.items():
            assert len(starts) <= d, (ell, p, d, len(starts))
            spacing = Counter(y-x for x, y in combinations(starts, 2))
            assert all(v <= h-1 for h, v in spacing.items()), (ell, p, d)
        for alpha in (0.6, 0.75, 0.9):
            H = min(int(p**alpha), p-1)
            S = sum(len(s) for d, s in roots.items() if d <= H)
            T = max(0, min(ell-2, H//(10*ell)-1))
            lower = 2*ell*sum((ell-1)-t for t in range(1, T+1))
            assert S >= lower
            assert S <= 6*H*sqrt(p)
            records.append((ell, p, alpha, H, S, round(S/(H*sqrt(p)), 6)))
        # The induced Q_d cocycle and reflection are checked at sample points.
        rng = Random(ell)
        q = p-1
        for _ in range(200):
            d = rng.randrange(1, q)
            e = rng.randrange(1, q-d+1)
            n = rng.randrange(q-d-e+1)
            Qd = w[n+d]*pow(w[n], -1, p) % p
            Qe = w[n+d+e]*pow(w[n+d], -1, p) % p
            Qde = w[n+d+e]*pow(w[n], -1, p) % p
            assert Qde == Qd*Qe % p
            refl = q-d-n
            qr = w[refl+d]*pow(w[refl], -1, p) % p
            assert qr == ((-1)**d)*Qd % p
        assert w[2] != 2  # Explicitly not the factorial multiplier at n=1.
        assert w[2]*pow(w[1], -1, p) % p != 2
    return records


if __name__ == '__main__':
    print('finite word inequalities:', check_word_lemma())
    print('exact autocorrelation smoothing tests:', check_autocorrelation_smoothing())
    print('factorial primes and twisted target tests:', check_factorials())
    print('structured-value tests, including empty hits:', check_structured_marked())
    print('same-start, incidence-energy, block tests:', check_triple_reductions())
    print('auxiliary prime word instances:', check_auxiliary())
    print('reflected model (ell,p,alpha,H,S,S/(H sqrt(p))):')
    for row in check_model():
        print(' ', row)
    print('All checks passed; finite computations do not prove the asymptotic claims.')
