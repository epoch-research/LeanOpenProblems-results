#!/usr/bin/env python3
"""Independent, direct arithmetic audit for the periodic 11/13/17 certificates.

The first-field lists are checked, not re-enumerated: completeness is supplied
by the two separate exact C++ meet-in-the-middle enumerators per exponent.
This script independently exhausts every invisible-row extension for ell=11
and ell=13 and checks local conditions by direct modular powers.
"""
from hashlib import sha256
from math import factorial, gcd, isqrt, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent


def primes(n):
    return tuple(p for p in range(2, n) if all(p % q for q in range(2, isqrt(p)+1)))


def vp(a, p):
    a = abs(a)
    assert a
    e = 0
    while a % p == 0:
        a //= p
        e += 1
    return e


def row(k, ell, p, j):
    if j == -1:
        return (0,) * k
    r = [0 if i == j else vp(i-j, p) % ell for i in range(k)]
    r[j] = -sum(r) % ell
    return tuple(r)


def options(k, ell, p):
    d = {row(k, ell, p, -1): -1}
    for j in range(k):
        d.setdefault(row(k, ell, p, j), j)
    return tuple(d)


def parse_profile(text, k, ell):
    labels = {int(x.split(':')[0]): int(x.split(':')[1]) for x in text.split(',')}
    P = primes(k)
    assert tuple(labels) == P
    result = tuple(row(k, ell, p, labels[p]) for p in P)
    for p, r, j in zip(P, result, labels.values()):
        canonical = next(h for h in range(-1, k) if row(k, ell, p, h) == r)
        assert canonical == j
    return result


def expected_profiles(k, ell):
    P = primes(k)
    return {tuple(row(k, ell, p, j) for p in P) for j in range(-1, k)}


def theta(x, ell):
    q = ell * ell
    assert x % ell
    return pow(x % q, ell-1, q)


def modular_unit_columns(rows, P, place, ell):
    """ell-adic unit characters, omitting the place's prime factor."""
    mod = ell * ell
    roots = [pow(p, ell-1, mod) if p != place else 1 for p in P]
    return [prod(pow(roots[t], rows[t][i], mod) for t in range(len(P))) % mod
            for i in range(len(rows[0]))]


def projected_place13(rows, kind, x, k):
    P = primes(k)
    u = modular_unit_columns(rows, P, 13, 13)
    if kind == 0:
        assert rows[P.index(13)] == row(k, 13, 13, x)
        keep = [i for i in range(k) if (i-x) % 13]
        t = [theta(i-x, 13) for i in keep]
    else:
        assert kind == 1 and 0 <= x < 13
        assert rows[P.index(13)] == (0,)*k
        keep = list(range(k))
        t = [theta(1+13*x*i, 13) for i in keep]
    return all(u[i]*t[0] % 169 == u[keep[0]]*t[n] % 169
               for n, i in enumerate(keep))


def targets(q, ell, k):
    assert q >= k and (q-1) % ell == 0
    result = []
    exp = (q-1)//ell
    for t in range(q+1):
        values = [1]*k if t == q else [pow((t+i)%q, exp, q) for i in range(k)]
        keep = [i for i in range(k) if values[i]]
        result.append((keep, values))
    return result


def field_test(values, qtargets, q):
    for keep, t in qtargets:
        ref = keep[0]
        vref, tref = values[ref], t[ref]
        if all(values[i]*tref % q == vref*t[i] % q for i in keep[1:]):
            return True
    return False


def q23_projection(rows, z, k):
    P = primes(k)
    # The 23-row does not enter the unit coordinates.
    roots = [pow(p % 23, 2, 23) if p != 23 else 1 for p in P]
    u = [prod(pow(roots[t], rows[t][i], 23) for t in range(len(P))) % 23
         for i in range(k)]
    keep = [i for i in range(k) if z == 23 or i % 23 != z]
    v = [1 if z == 23 else pow((i-z)%23, 2, 23) for i in keep]
    return all(u[i]*v[0] % 23 == u[keep[0]]*v[n] % 23
               for n, i in enumerate(keep))


def place11_pinned(rows, j, k):
    if j < 0:
        return all(r == (0,)*k for r in rows)
    P = primes(k)
    r11 = rows[P.index(11)]
    assert r11[j] >= 2
    u = modular_unit_columns(rows, P, 11, 11)
    keep = [i for i in range(k) if (i-j) % 11]
    assert all(r11[i] == 0 for i in keep)
    v = [theta(i-j, 11) for i in keep]
    return all(u[i]*v[0] % 121 == u[keep[0]]*v[n] % 121
               for n, i in enumerate(keep))


def place17(rows, typ, param, k, include_root):
    P = primes(k)
    u = modular_unit_columns(rows, P, 17, 17)
    r17 = rows[P.index(17)]
    if typ == 'INF':
        assert r17 == (0,)*k and 0 <= param < 17
        keep = list(range(k))
        t = [theta(1+17*param*i, 17) for i in keep]
    else:
        assert typ == 'FIN' and r17 == row(k, 17, 17, param)
        assert r17[param] >= 3
        keep = [i for i in range(k) if i != param and
                (include_root or (i-param) % 17)]
        t = []
        for i in keep:
            h = i-param
            e = vp(h, 17)
            assert r17[i] == e
            t.append(theta(h//17**e, 17))
    return all(u[i]*t[0] % 289 == u[keep[0]]*t[n] % 289
               for n, i in enumerate(keep))


def audit11(k):
    ell = 11
    P = primes(k)
    pi = P.index(23)
    text = (HERE / f'Erdos672Periodic11_{k}.txt').read_text().splitlines()
    first, final = [], set()
    for s in text:
        kind, rest = s.split(' ', 1)
        if kind == 'FIRST':
            z, profile = rest.split(':', 1)
            r = parse_profile(profile, k, ell)
            assert r[pi] == (0,)*k and q23_projection(r, int(z), k)
            first.append((int(z), r))
        else:
            assert kind == 'FINAL11'
            final.add(parse_profile(rest, k, ell))
    assert len(first) == k+1 and len(set(first)) == k+1
    assert final == expected_profiles(k, ell) and len(final) == k+1
    qrows = options(k, ell, 23)
    passing, extensions, mixed = set(), 0, 0
    exp = expected_profiles(k, ell)
    for z, profile in first:
        possible = [j for j in range(k) if z == j % 23 and
                    all(p == 23 or profile[t] == row(k, ell, p, j)
                        for t, p in enumerate(P))]
        if z == 23:
            assert not possible and all(not any(r) for r in profile)
            center = -1
        else:
            assert len(possible) == 1
            center = possible[0]
            assert profile[P.index(11)][center] in (8, 9)
        for rr in qrows:
            nonzero = any(rr)
            if z == 23:
                if nonzero:
                    continue
            else:
                if any(e and i % 23 != z for i, e in enumerate(rr)):
                    continue
                if not nonzero and z+23 < k:
                    continue
            extensions += 1
            full = list(profile); full[pi] = rr; full = tuple(full)
            if place11_pinned(full, center, k):
                passing.add(full)
            elif full not in exp:
                mixed += 1
    assert extensions == (60, 63, 66)[k-35]
    assert passing == final and mixed == 2*(k-23)
    print(f'ell=11 k={k}: projected={len(first)} extensions={extensions} '
          f'11-adic rejected mixed={mixed}, final={len(final)}')


def audit13(k):
    ell = 13
    P = primes(k)
    p19, p23 = P.index(19), P.index(23)
    text = (HERE / f'Erdos672Ramified13_{k}.txt').read_text().splitlines()
    first, final = [], set()
    for s in text:
        kind, rest = s.split(' ', 1)
        if kind == 'FIRST':
            case, param, profile = rest.split(':', 2)
            r = parse_profile(profile, k, ell)
            assert r[p19] == r[p23] == (0,)*k
            assert projected_place13(r, int(case), int(param), k)
            first.append((int(case), int(param), r))
        else:
            assert kind == 'FINAL'
            final.add(parse_profile(rest, k, ell))
    assert len(first) == k+1 and len(set(first)) == k+1
    assert final == expected_profiles(k, ell) and len(final) == k+1
    q = 131
    qtar = targets(q, ell, k)
    rt = [pow(p, (q-1)//ell, q) for p in P]
    opts19, opts23 = options(k, ell, 19), options(k, ell, 23)
    u19 = [[pow(rt[p19], e, q) for e in r] for r in opts19]
    u23 = [[pow(rt[p23], e, q) for e in r] for r in opts23]
    passing, count = set(), 0
    for _, _, base in first:
        v0 = [prod(pow(rt[t], base[t][i], q) for t in range(len(P))
                   if t not in (p19, p23)) % q for i in range(k)]
        for a, arr19 in zip(opts19, u19):
            for b, arr23 in zip(opts23, u23):
                count += 1
                vals = [x*y*z % q for x, y, z in zip(v0, arr19, arr23)]
                if field_test(vals, qtar, q):
                    r = list(base); r[p19] = a; r[p23] = b
                    passing.add(tuple(r))
    assert count == (29700, 34965, 40774)[k-35]
    assert passing == final
    print(f'ell=13 k={k}: projected={len(first)} extensions={count} final={len(final)}')


def audit17(k):
    ell = 17
    text = (HERE / f'Erdos672Periodic17_{k}.txt').read_text().splitlines()
    final, rejected = set(), []
    for s in text:
        kind, rest = s.split(' ', 1)
        typ, param, profile = rest.split(':', 2)
        r = parse_profile(profile, k, ell)
        assert place17(r, typ, int(param), k, False)
        if kind == 'RESULT':
            assert place17(r, typ, int(param), k, True)
            final.add(r)
        else:
            assert kind == 'REJECT' and not place17(r, typ, int(param), k, True)
            rejected.append((typ, int(param), r))
    assert final == expected_profiles(k, ell) and len(final) == k+1
    assert len(rejected) == (2 if k == 35 else 0)
    if k == 35:
        assert [r[1] for r in rejected] == [14, 20]
    print(f'ell=17 k={k}: off-root rejected={len(rejected)}, final={len(final)}')


def audit_small_place_family():
    ell = 13
    small = primes(131)
    assert [p for p in small if (p-1) % 13 == 0] == [53, 79]
    assert pow(23, 12, 169) == 1
    assert pow(23, 4, 53) == pow(23, 6, 79) == 1
    assert pow(23, 10, 131) == 112
    unitpowers = {pow(x, 13, 169) for x in range(1, 169) if gcd(x, 13) == 1}
    assert len(unitpowers) == 12 and 23 in unitpowers
    # Uniform identities are proved in the note; these representative
    # lengths independently check both the Q>=k and Q<k cases.
    samples = (35, 36, 37, 53, 54, 79, 100, 131, 132, 200)
    for k in samples:
        P = primes(k)
        rows = tuple(row(k, ell, p, 1 if p == 23 else 0) for p in P)
        other = next(p for p in P if p > k/2 and p != 23)
        assert [h for h in range(k) if row(k, ell, other, h) == rows[P.index(other)]] == [0]
        assert rows[P.index(23)] != row(k, ell, 23, 0)
        assert rows[P.index(23)][24] == 1 and row(k, ell, 23, 0)[24] == 0
        assert all(sum(r) % ell == 0 for r in rows)
        root = prod(p**(sum(r)//ell) for p, r in zip(P, rows))
        a = [prod(p**rows[t][i] for t, p in enumerate(P)) for i in range(k)]
        assert prod(a) == root**ell
        assert (a[2], a[23], a[24]) == (2, 1, 552)
        if k == 35:
            assert root == 2406725881560
        # Exhibit one positive n, d=1, satisfying the fixed-coefficient
        # equations locally at every prime <131. Each congruence preserves
        # both the p-adic valuations and the required local unit classes.
        fact = factorial(k-1)
        c0 = prod(p**((-vp(fact, p)) % ell) for p in P)
        residues = []
        for q in small:
            if q in (13, 53, 79):
                md = max(vp(i, q) for i in range(1, k))
                np = c0 * q**(13*(md+2))
            elif q < k:
                j = 1 if q == 23 else 0
                maxdist = max(vp(i-j, q) for i in range(k) if i != j)
                e = maxdist+2
                rj = rows[P.index(q)][j]
                while e % ell != rj:
                    e += 1
                np = -j + q**e
            else:
                np = q**13
            precision = max(vp(np+i, q) for i in range(k))+3
            residues.append((np, q**precision))
        n, modulus = 0, 1
        for residue, m in residues:
            n += modulus * ((residue-n)*pow(modulus, -1, m) % m)
            modulus *= m
        if n == 0:
            n = modulus
        assert n > 0 and gcd(n, 1) == 1
        for q in small:
            modq2 = q*q
            qr = rows[P.index(q)] if q < k else (0,)*k
            for i in range(k):
                e = vp(n+i, q)
                r = qr[i]
                assert e % ell == r
                numerator = ((n+i)//q**e) % modq2
                denominator = (a[i]//q**r) % modq2
                u = numerator*pow(denominator, -1, modq2) % modq2
                if q == 13:
                    assert pow(u, 12, 169) == 1
                elif q in (53, 79):
                    assert pow(u, (q-1)//13, q) == 1
                else:
                    exponent = pow(13, -1, q*(q-1))
                    root_mod = pow(u, exponent, modq2)
                    assert pow(root_mod, 13, modq2) == u
        if k <= 131:
            q, exp = 131, 10
            assert [pow(a[i], exp, q) for i in (2,23,24)] == [107,1,99]
            def matches(indices):
                ans = []
                for t in range(q+1):
                    vv = [1 if t == q else pow((t+i)%q, exp, q) for i in indices]
                    keep = [(pow(a[i], exp, q), v) for i, v in zip(indices, vv) if v]
                    assert keep
                    if all(x*keep[0][1] % q == keep[0][0]*y % q for x, y in keep):
                        ans.append(t)
                return ans
            assert matches((2,23)) == [2,3,41,52,58,87,89,97,99,108,115,129]
            assert matches((2,23,24)) == []
        else:
            assert rows[P.index(131)][131] == 1
    print('mixed uniform family: explicit CRT witnesses at all primes <131 '
          'and the 131 obstruction verified at representative lengths')


def audit_global_formulas():
    for k in range(22, 110):
        for j in range(k):
            if j >= 4 and k-1-j >= 4:
                pairs = [(-4, 1), (-2, 2), (-1, 4)]
            elif j <= 3:
                pairs = [(9, 10), (6, 15), (5, 18)]
            else:
                pairs = [(-9, -10), (-6, -15), (-5, -18)]
            assert all(0 <= j+a < k and 0 <= j+b < k for a, b in pairs)
            assert len({a*b for a, b in pairs}) == 1
            s = [a+b for a, b in pairs]
            assert s[0] != s[1] and s[0]+s[2] == 2*s[1]
    for ell, q in ((3,7),(5,31),(7,29),(11,23)):
        assert (q-1) % ell == 0 and pow(11, (q-1)//ell, q) != 1
        for k in (35, 36, 37, 53, 80):
            P = primes(k)
            rows = tuple(row(k, ell, p, 1 if p == 11 else 0) for p in P)
            a2 = prod(p**rows[t][2] for t,p in enumerate(P))
            a12 = prod(p**rows[t][12] for t,p in enumerate(P))
            assert (a2, a12) == (2,132)
            assert rows[P.index(q)][q] == 1
    print('grouped-triple identities and the uniform one-shift small-place examples verified')


def main():
    assert sha256((HERE/'Spec.lean').read_bytes()).hexdigest() == \
        '3d21bb22f2f2cfaf822d3184dda937a2f9f5cf26bba25ba79ff3596b5d812832'
    for k in (35, 36, 37):
        audit11(k)
        audit13(k)
        audit17(k)
    audit_small_place_family()
    audit_global_formulas()
    print('all direct audits passed; Spec.lean hash unchanged')


if __name__ == '__main__':
    main()
