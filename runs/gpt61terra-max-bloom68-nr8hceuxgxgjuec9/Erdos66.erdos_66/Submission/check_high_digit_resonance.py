#!/usr/bin/env python3
"""Exact finite sanity checks for HighDigitResonance.md (standard library only).

These checks do not prove the asymptotic Fejer/Weil lemma or the existence
of a single all-scale Erdős-66 set.
"""

from cmath import exp, pi
from itertools import product
from math import isqrt
from fractions import Fraction


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def chi(a, p):
    a %= p
    if not a:
        return 0
    z = pow(a, (p - 1) // 2, p)
    assert z in (1, p - 1)
    return 1 if z == 1 else -1


def ep(a, p):
    return exp(2j * pi * (a % p) / p)


def signs_and_c(alpha, s, p):
    f = [chi(alpha + i, p) for i in range(s)]
    c = [0] * (2 * s - 1)
    for i, j in product(range(s), repeat=2):
        c[i + j] += f[i] * f[j]
    return f, c


def collision_values(alpha, s, K, p):
    a = [pow((alpha + i) % p, -1, p) for i in range(s)]
    half = pow(2, -1, p)
    out = set()
    for i, j, k in product(range(s), repeat=3):
        if i == j:
            continue
        den = pow((a[i] - a[j]) % p, -1, p)
        for beta, gamma, delta in product(range(K), repeat=3):
            x2 = (gamma - beta) * den % p
            out.add(((a[i] + a[k]) * x2 + beta + delta) * half % p)
    assert len(out) <= s**3 * K**3
    return out


def find_alpha(p, s):
    choices = []
    for alpha in range(p):
        if any((alpha + i) % p == 0 for i in range(s)):
            continue
        if any((2 * alpha + h) % p == 0 for h in range(2 * s - 1)):
            continue
        f, c = signs_and_c(alpha, s, p)
        choices.append((sum(abs(x) for x in c), alpha, f, c))
    return min(choices)


def check_field_and_carries():
    p, s, K = 101, 5, 3
    assert prime(p)
    norm, alpha, f, C = find_alpha(p, s)
    assert norm <= 2 * s ** 1.5
    ds = [(alpha + i) % p for i in range(s)]
    aa = [pow(x, -1, p) for x in ds]
    H = [(2 * alpha + h) % p for h in range(2 * s - 1)]
    assert all(ds) and all(H)

    R0 = [[0] * p for _ in range(p)]
    R1 = [[0] * p for _ in range(p)]
    Q_direct = [[0] * p for _ in range(p)]
    for i, j in product(range(s), repeat=2):
        for x in range(1, p):
            y = aa[i] * x * x % p
            for xp in range(1, p):
                yp = aa[j] * xp * xp % p
                low = x + xp
                u, carry = low % p, low // p
                v = (y + yp) % p
                (R0 if carry == 0 else R1)[u][v] += 1
                for beta, gamma in product(range(K), repeat=2):
                    by, gy = (y + beta) % p, (yp + gamma) % p
                    cyclic_high = (by + gy + carry) % p
                    Q_direct[u][cyclic_high] += 1

    origin = errors = carry_checks = 0
    for u, v in product(range(p), repeat=2):
        R = R0[u][v] + R1[u][v]
        if u == 0 and v == 0:
            assert R == 0
            origin += 1
        else:
            correction = 0
            if u and v and u * u * pow(v, -1, p) % p in ds:
                correction = 2 * s
            rhs = s * s + sum(C[h] * chi(H[h] * v - u * u, p)
                              for h in range(2 * s - 1)) - correction
            assert R == rhs
            assert abs(R - s * s) <= norm + 2 * s
            errors += 1
        assert R1[u][v] <= 2 * s * s
        Q_formula = sum(
            R0[u][(v - beta - gamma) % p]
            + R1[u][(v - beta - gamma - 1) % p]
            for beta, gamma in product(range(K), repeat=2)
        )
        assert Q_direct[u][v] == Q_formula
        assert abs(Q_formula - K * K * s * s) <= (
            K * K * (norm + 2 * s) + 5 * K * s * s
        )
        carry_checks += 1
    print(f"field: p={p}, s={s}, alpha={alpha}, signs={f}, ||C||_1={norm}; "
          f"checked {errors} nonzero targets and {origin} origin")
    print(f"ordinary cyclic carry: {carry_checks} labeled identities and bounds")

    # Verify the twisted high-coordinate formula (9), including b != 0.
    checks = 0
    for w, b in product((1, 5, 27, 49), (0, 1, 2, 7)):
        v = 2 * w % p
        direct = 0j
        for i, j, x in product(range(s), range(s), range(1, p)):
            y1 = aa[i] * x * x % p
            y2 = aa[j] * x * x % p  # the partner abscissa is -x
            if (y1 + y2) % p == v:
                direct += ep(b * y1, p)
        rhs = 0j
        for i, j in product(range(s), repeat=2):
            h = i + j
            twist = b * (j - i) * w * pow(H[h], -1, p)
            roots = 1 + chi(2 * w, p) * chi(H[h], p) * f[i] * f[j]
            rhs += roots * ep(b * w + twist, p)
        assert abs(direct - rhs) < 1e-8, (w, b, direct, rhs)
        checks += 1
    print(f"high-coordinate Fourier identity: {checks} choices, including b != 0")

    # Evaluate the exact Gauss completion, with the A=0 cases kept separate.
    G1 = sum(ep(x * x, p) for x in range(p))
    assert abs(abs(G1) - p ** 0.5) < 1e-8
    gauss_checks = 0
    for u, v, b in ((0, 2, 1), (0, 11, 3), (7, 19, 1), (12, 8, 5)):
        full = 0j
        for i, j, x in product(range(s), range(s), range(p)):
            y1 = aa[i] * x * x % p
            y2 = aa[j] * (u - x) ** 2 % p
            if (y1 + y2) % p == v:
                full += ep(b * y1, p)
        completed = 0j
        degenerate_q_terms = 0
        for i, j, t in product(range(s), range(s), range(p)):
            A = ((t + b) * aa[i] + t * aa[j]) % p
            B = (-2 * t * u * aa[j]) % p
            phase = t * (u * u * aa[j] - v)
            if A:
                G = chi(A, p) * G1 * ep(-B * B * pow(4 * A, -1, p), p)
            elif B:
                G = 0
            else:
                G = p
                degenerate_q_terms += 1
            completed += ep(phase, p) * G / p
        assert abs(full - completed) < 1e-7, (u, v, b, full, completed)
        assert degenerate_q_terms == (s * s if u == 0 else 0)
        gauss_checks += 1
    print(f"Gauss completion: {gauss_checks} cases, degenerate q terms checked")

    # Initial high-digit fiber: at most two points per graph.
    B = {x + p * ((aa[i] * x * x + beta) % p)
         for i in range(s) for beta in range(K) for x in range(1, p)}
    early = sum(z < p for z in B)
    assert early <= 2 * s * K
    print(f"first high-digit fiber: {early} <= {2*s*K} graph points")

    # Independently compare labeled and deduplicated cyclic convolution.
    actual = [0] * (p*p)
    for x in B:
        for y in B:
            actual[(x+y) % (p*p)] += 1
    for target in range(p*p):
        u, v = target % p, target // p
        assert actual[target] <= Q_direct[u][v]
    target = 5983
    assert len(B) == 1432
    assert Q_direct[target % p][target // p] == 264 and actual[target] == 210
    print(f"collision gap: {s*K*(p-1)} labeled vs {len(B)} distinct points; "
          f"at {target}, cyclic counts are 264 vs 210")


def check_affine_identity_classification():
    # Exact integer-polynomial comparison, not a floating-point sample.
    checked = 0
    for s, K in ((2, 3), (3, 3), (5, 3)):
        labels = list(product(range(s), range(s), range(K), range(K)))
        for pos, (i, j, beta, gamma) in enumerate(labels):
            for ip, jp, bp, gp in labels[pos + 1:]:
                d, dp = j - i, jp - ip
                h, hp = i + j, ip + jp
                slope_identity = (d == dp and d * hp == dp * h)
                a, b = beta - gamma, i * beta - j * gamma
                ap, bp_const = bp - gp, ip * bp - jp * gp
                intercept_identity = (
                    2 * (a - ap) == 0
                    and a * hp + 2*b - ap*h - 2*bp_const == 0
                    and b*hp - bp_const*h == 0
                )
                expected = (i == j and ip == jp and beta - gamma == bp - gp)
                assert (slope_identity and intercept_identity) == expected
                checked += 1
    print(f"affine identity classification: {checked} distinct label pairs")


def check_high_digit_multiplicity():
    # The asymptotic proof may discard a polynomial number of alpha and w
    # values.  Verify the corresponding affine-function claim exactly here.
    p, s, K, alpha = 1000003, 3, 2, 1
    assert prime(p) and p % 4 == 3
    ds = [(alpha + i) % p for i in range(s)]
    aa = [pow(x, -1, p) for x in ds]
    groups = {}
    slopes = {}
    for i, j, beta, gamma in product(range(s), range(s), range(K), range(K)):
        den = pow((ds[i] + ds[j]) % p, -1, p)
        A = 2 * ds[j] * den % p
        B = (ds[i] * beta - ds[j] * gamma) * den % p
        groups.setdefault((A, B), []).append((i, j, beta, gamma))
        if i != j:
            assert slopes.setdefault(A, (i, j)) == (i, j)
    assert max(map(len, groups.values())) <= s * K
    for (A, B), labels in groups.items():
        if len(labels) > 1:
            assert all(i == j for i, j, _, _ in labels)

    bad_w = collision_values(alpha, s, K, p)
    functions = list(groups)
    for k, (A, B) in enumerate(functions):
        for Ap, Bp in functions[k + 1:]:
            if A != Ap:
                bad_w.add((Bp - B) * pow((A - Ap) % p, -1, p) % p)
    w = next(w for w in range(p // 8, p // 8 + 10000) if w not in bad_w)
    by_y = {}
    for (A, B), labels in groups.items():
        y = (A * w + B) % p
        assert y not in by_y
        by_y[y] = len(labels)
    assert max(by_y.values()) <= s * K

    # Check the per-ordinate actual root multiplicity, not only labels.
    roots_by_y, ordinary_by_y = {}, {}
    for i, j, beta, gamma in product(range(s), range(s), range(K), range(K)):
        H = (ds[i] + ds[j]) % p
        x2 = ((2 * w - beta - gamma) * ds[i] * ds[j] * pow(H, -1, p)) % p
        if not x2:
            root_count = 0  # x=0 is excluded
        else:
            root_count = 1 + chi(x2, p)
        y = (beta + ds[j] * (2*w - beta - gamma) * pow(H, -1, p)) % p
        yp = (gamma + ds[i] * (2*w - beta - gamma) * pow(H, -1, p)) % p
        assert y + yp in (2*w, 2*w + p)
        roots_by_y[y] = roots_by_y.get(y, 0) + root_count
        if y + yp == 2*w:
            ordinary_by_y[y] = ordinary_by_y.get(y, 0) + root_count
    assert max(roots_by_y.values()) <= 2 * s * K

    # Exact rational variance of a common Bernoulli high-digit mask.  The
    # unordered high-digit pairs form a matching, even though many different
    # low-coordinate graph points share each high-digit variable.
    prob = lambda y: Fraction(1 + y % 3, 4)
    expectation = variance = fractional = Fraction(0)
    done = set()
    for y, count in ordinary_by_y.items():
        yp = 2*w - y
        assert ordinary_by_y.get(yp, 0) == count
        fractional += count * prob(y) * prob(yp)
        pair = tuple(sorted((y, yp)))
        if pair in done:
            continue
        done.add(pair)
        multiplicity = count if y == yp else count + ordinary_by_y[yp]
        q = prob(y) if y == yp else prob(y) * prob(yp)
        assert multiplicity <= 4*s*K
        expectation += multiplicity * q
        variance += multiplicity * multiplicity * q * (1 - q)
    assert variance <= 4*s*K*expectation
    assert 0 <= expectation - fractional <= 2*s*K
    print(f"high-digit multiplicity: {len(functions)} affine functions, "
          f"w={w}, maximum roots per high digit={max(roots_by_y.values())}")
    print(f"common-mask variance: {len(done)} independent high-digit pairs, "
          f"E={expectation}, variance={variance}")


def check_explicit_interval_example():
    p, s, K, alpha = 1000003, 2, 2, 565255
    assert prime(p) and p % 4 == 3
    f, C = signs_and_c(alpha, s, p)
    assert f == [1, -1] and sum(map(abs, C)) == 4
    ds = [(alpha + i) % p for i in range(s)]
    aa = [pow(x, -1, p) for x in ds]
    H = [(2 * alpha + h) % p for h in range(2 * s - 1)]
    lam = [pow(2 * h, -1, p) for h in H]
    assert lam == [908, 17612, 12662]
    E = collision_values(alpha, s, K, p)
    answers = []
    for w in (134340, 365661):
        assert w not in E
        n = p * (2 * w + 1)
        labeled = {n: [], n + p * p: []}
        interval = {n: [], n + p * p: []}
        for i, j, beta, gamma in product(range(s), range(s), range(K), range(K)):
            x2 = ((2 * w - beta - gamma) * ds[i] * ds[j]
                  * pow(H[i + j], -1, p)) % p
            if not x2:
                roots = [0]
            elif chi(x2, p) == 1:
                root = pow(x2, (p + 1) // 4, p)
                assert root * root % p == x2
                roots = [root, p - root]
            else:
                roots = []
            for x in roots:
                if x == 0:
                    continue
                y1 = (aa[i] * x * x + beta) % p
                y2 = (aa[j] * x * x + gamma) % p
                z1, z2 = x + p * y1, p - x + p * y2
                target = z1 + z2
                assert target in labeled
                if (beta - gamma) % 2 == 0:
                    assert target == n
                else:
                    assert target == n + p * p
                labeled[target].append((z1, z2))
                if p <= 4 * y1 <= 3 * p and p <= 4 * y2 <= 3 * p:
                    interval[target].append((z1, z2))
        for target in labeled:
            # Collision exclusion ensures label enumeration is the actual set count.
            assert len(labeled[target]) == len(set(labeled[target]))
            assert len(interval[target]) == len(set(interval[target]))
        answers.append((n, len(interval[n]), len(labeled[n]), len(labeled[n + p*p])))
    assert [x[1] for x in answers] == [0, 4]
    assert [(x[2], x[3]) for x in answers] == [(8, 4), (4, 12)]
    print("concrete interval mask:", answers,
          "(target, restricted count, equal-parity count, opposite-parity count)")
    print(f"explicit collision-exception set: {len(E)} values, both w avoided")


def check_independent_boolean_sweep():
    # Directly enumerate each low digit, deduplicating the high ordinates.
    # This does not use the quadratic-root or collision-exclusion formulas.
    p, alpha = 1000003, 565255
    ws = (134340, 365661)
    a0, a1 = pow(alpha, -1, p), pow(alpha + 1, -1, p)
    counts = [0, 0]
    for x in range(1, p):
        z = x * x % p
        y0, y1 = a0 * z % p, a1 * z % p
        high = {y0, (y0 + 1) % p, y1, (y1 + 1) % p}
        high = {y for y in high if p <= 4*y <= 3*p}
        for k, w in enumerate(ws):
            counts[k] += sum(2*w - y in high for y in high)
    assert counts == [0, 4]
    print(f"independent Boolean-union sweep: {p-1} low digits, counts={counts}")


if __name__ == '__main__':
    check_field_and_carries()
    check_affine_identity_classification()
    check_high_digit_multiplicity()
    check_explicit_interval_example()
    check_independent_boolean_sweep()
    print("all high-digit resonance sanity checks passed")
