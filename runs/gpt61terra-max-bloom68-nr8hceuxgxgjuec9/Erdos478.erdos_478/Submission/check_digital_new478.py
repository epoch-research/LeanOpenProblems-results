#!/usr/bin/env python3
"""Finite, exact checks for DigitalNew478.md.  No asymptotic claim is tested."""
from collections import Counter
from fractions import Fraction
from math import factorial, gcd
from cmath import exp, pi
from itertools import product


def primes_up_to(N):
    sieve = bytearray([1]) * (N + 1)
    sieve[0:2] = b'\0\0'
    for d in range(2, int(N**0.5) + 1):
        if sieve[d]:
            sieve[d*d:N+1:d] = b'\0' * (((N-d*d)//d) + 1)
    return [i for i in range(2, N+1) if sieve[i]]


def digits_for_grid(a, p):
    """d[k]=floor(k*{(k-1)! a/p}); valid for k=2,...,p."""
    d = [0] * (p+1)
    residue = a
    for k in range(2, p+1):
        d[k], residue = divmod(k * residue, p)
    return d


def check_primality_signature():
    prime_set = set(primes_up_to(200))
    for N in range(2,201):
        terminal = factorial(N-1) % N
        assert (terminal == N-1) == (N in prime_set)
        if N not in prime_set and N != 4:
            assert terminal == 0
    print('terminal Wilson digit distinguishes primes for 2 <= N <= 200')


def check_terminal_and_lifts(primes):
    tested = 0
    for p in primes:
        if p < 3:
            continue
        q = p-1
        Q = factorial(q)
        W = (Q+1)//p
        assert Q+1 == p*W
        facmods = [factorial(k) % p for k in range(p+1)]
        invs = [0, 0] + [pow(facmods[k], -1, p) for k in range(2, p)]
        images = set()
        for a in range(1, p):
            d = digits_for_grid(a, p)
            assert d[p] == p-a
            C = sum(d[k]*(Q//factorial(k)) for k in range(2, p))
            assert C == a*W-1
            assert C == (p-d[p])*W-1
            assert sum(d[k]*invs[k] for k in range(2, p)) % p == (1+W*d[p]) % p
            if a < q:
                next_digits = digits_for_grid(a+1,p)
                carry = W
                for k in range(q,1,-1):
                    carry, digit = divmod(d[k]+carry,k)
                    assert digit == next_digits[k]
                assert carry == 0 and next_digits[p] == d[p]-1
            T = 0
            residue = a
            for n in range(1, p):
                assert T == (a*factorial(n)//p) % p
                k = n+1
                assert d[k] == (k*residue)//p
                T = (k*T + d[k]) % p
                residue = (k*residue) % p
            assert T == (a*factorial(p)//p) % p
            images.add(tuple(d[2:]))
        assert len(images) == q
        tested += 1
    print(f'prime-grid rank, Wilson endpoint, p^2 carries: {tested} primes verified')


def check_linear_constraint(primes):
    cases = []
    for p in primes:
        if not 5 <= p <= 43:
            continue
        q = p-1
        W = (factorial(q)+1)//p
        dist = [0]*p
        dist[0] = 1
        for k in range(2, p):
            h = pow(factorial(k) % p, -1, p)
            new = [0]*p
            for x, count in enumerate(dist):
                for d in range(k):
                    new[(x+h*d)%p] += count
            dist = new
        count = sum(dist[(1+W*d)%p] for d in range(p))
        prob = Fraction(count, factorial(p))
        if W % p:
            assert prob == Fraction(1,p)
        else:
            assert Fraction(p-3,(p-2)*(p-1)) <= prob <= Fraction(1,p-1)
            cases.append((p, str(prob)))
        assert count > q
    print('reduced carry congruence checked; Wilson-prime cases:', cases)


def check_block_tv(primes):
    count = 0
    for p in primes:
        if p < 3:
            continue
        q = p-1
        f = 1
        for n in range(1,p):
            f = (f*n) % p
            for width in (1,2,3):
                M = 1
                for k in range(n+1,n+width+1):
                    M *= k
                h = Counter((M*(a*f%p))//p for a in range(1,p))
                u,s = divmod(q,M)
                assert all(v in (u,u+1) for v in h.values())
                assert len(h) <= min(q,M)
                tv = sum((abs(Fraction(v,q)-Fraction(1,M)) for v in h.values()), Fraction())
                tv += Fraction(M-len(h),M)
                tv /= 2
                assert tv == Fraction(s*(M-s),q*M)
                count += 1
    print(f'exact mixed-radix block total-variation formula: {count} cases verified')


def check_upper_phase_formula(primes):
    for p in primes:
        if p < 5:
            continue
        q = p-1
        m = q//2
        f = [1]*(p)
        for n in range(1,p):
            f[n] = f[n-1]*n % p
        Z = {}; Zo = {}; Ze = {}
        for a in range(1,p):
            d = digits_for_grid(a,p)
            hits = [n for n in range(m,q) if d[n+1] == 0]
            assert all(a*f[n] % p == 1 for n in hits)
            assert hits == [n for n in range(m,q) if a*f[n] % p == 1]
            Z[a] = len(hits)
            Zo[a] = sum(n%2 for n in hits)
            Ze[a] = len(hits)-Zo[a]
        S = set(f[1:])
        assert sum(Z.values()) == m
        for a in range(1,p):
            ai = pow(a,-1,p)
            lhs = sum(x == ai for x in f[1:])
            rhs = Z[a]+Zo[ai]+Ze[-ai%p] - int(a*f[m]%p==1) + int(a==q)
            assert lhs == rhs
            support = bool(Z[a] or Zo[ai] or Ze[-ai%p] or a==q)
            assert support == (ai in S)
        for n in range(m,q-1):
            assert not any((a*f[n]%p==1 and a*f[n+1]%p==1) for a in range(1,p))
    print('three-phase support formula and adjacent zero exclusion verified')


def check_adaptive_bias(primes):
    tested = 0
    for p in primes:
        if p < 3:
            continue
        q = p-1
        f = [1]*p
        for n in range(1,p):
            f[n] = f[n-1]*n % p
        B = set()
        t = Fraction(q-1,q)
        weighted = Fraction(0)
        for n in range(1,q+1):
            delta = {(1-f[n]*b)%p for b in B}
            hit = int(0 in delta)
            assert hit == int(pow(f[n],-1,p) in B)
            weighted += t**(q-n)*(Fraction(hit)-Fraction(len(delta),q))
            B.add(pow(f[n],-1,p))
            if n < q:
                next_delta = {(1-f[n+1]*b)%p for b in B}
                expected = {((n+1)*z-n)%p for z in delta} | {(-n)%p}
                assert next_delta == expected
        assert Fraction(q-len(B),q) == t**q+weighted/q
        tested += 1
    print('adaptive signed-bias identity and causal set recurrence:', tested, 'primes verified')


def check_gap_two(primes):
    cases = []
    for p in primes:
        if p <= 5:
            continue
        m = (p-1)//2
        hits = [n for n in range(m,p-3) if ((n+1)*(n+2)-1)%p == 0]
        symbol = 1 if pow(5,(p-1)//2,p) == 1 else -1
        assert len(hits) == (1+symbol)//2
        cases.append((p, symbol, hits))
    print('gap-two upper-half zero constraint verified for',len(cases),'primes')


def check_fixed_gap_deficit(primes):
    gaps = (2,3,5,7)
    tested = skipped = 0
    for p in primes:
        if p <= max(gaps)+1:
            continue
        rootsets = []
        for d in gaps:
            roots = set()
            for n in range(p):
                value = 1
                for j in range(1,d+1):
                    value = value*(n+j) % p
                if value == 1:
                    roots.add(n)
            rootsets.append(roots)
        union = set().union(*rootsets)
        if 0 in union or len(union) != sum(map(len,rootsets)):
            skipped += 1
            continue  # These are among the finitely many exceptional primes for this H.
        f = 1
        support = set()
        for n in range(1,p):
            f = f*n % p
            support.add(f)
        assert all(1 <= n <= p-1-d for d,rs in zip(gaps,rootsets) for n in rs)
        assert sum(map(len,rootsets)) <= (p-1)-len(support)
        tested += 1
    print('fixed-gap root-deficit inequality:',tested,'primes verified;',skipped,'exceptions skipped')


def test_fourier_and_major_arc(primes):
    for p in primes:
        if p < 5:
            continue
        q = p-1
        f = [1]*p
        for n in range(1,p):
            f[n] = n*f[n-1] % p
        for n in range(1,p-3):
            for h in ((1,0),(1,-1),(2,-3),(1,2,-1)):
                relation = sum(h[j]*f[n+j] for j in range(len(h))) % p
                # Exact orthogonality over the *full* numerator grid.
                z = sum(exp(2j*pi*a*relation/p) for a in range(p))/p
                assert abs(z - int(relation==0)) < 1e-10
        m = q//2
        z = 0j
        for a in range(1,p):
            d = digits_for_grid(a,p)
            z += exp(2j*pi*(2*d[m+2]/(m+2)-d[m+1]/(m+1)))
        z /= q
        assert abs(z-1) <= 2*pi*(2/(m+2)+1/(m+1)) + 1e-12
    print('finite Fourier orthogonality and midpoint resonance verified')


def test_nonconsecutive_root_cap():
    offsets = (0,2,5)
    tested = 0
    for p in (7,11,13,17):
        rows = []
        for n in range(p):
            factors = [1]
            for k in range(1,6):
                factors.append(factors[-1]*(n+k)%p)
            rows.append(tuple(factors[d] for d in offsets))
        for h in product(range(p), repeat=len(offsets)):
            if not any(h):
                continue
            roots = sum(sum(x*y for x,y in zip(h,row)) % p == 0 for row in rows)
            assert roots <= max(offsets)
            tested += 1
    print('finite polynomial-frequency root cap:', tested, 'nonzero frequencies verified')


def rectangle_stats(ps):
    print('p, indices, mean |grid-continuum|, midpoint grid, midpoint continuum')
    for p in ps:
        m = (p-1)//2
        errs = []
        midpoint = None
        for n in range((p+3)//4, (3*p)//4+1):
            if n+2 > p:
                continue
            k0, k1 = n+1,n+2
            hits = 0
            for r in range(1,p):
                d0 = k0*r//p
                r1 = k0*r % p
                d1 = k1*r1//p
                hits += (2*d0<k0 and 4*d1<k1)
            grid = hits/(p-1)
            continuum = ((k0+1)//2)/k0 * ((k1+3)//4)/k1
            errs.append(abs(grid-continuum))
            if n == m:
                midpoint = (grid,continuum)
        print(p, len(errs), f'{sum(errs)/len(errs):.6g}',
              f'{midpoint[0]:.6g}', f'{midpoint[1]:.6g}')


def test_AP_wilson(primes):
    # n=5, F=120, s=+1, k=47: p=337 mod 360, and a=(47p+1)/120.
    selected = []
    for p in primes:
        if p % 360 != 337:
            continue
        a = (47*p+1)//120
        assert 120*a == 47*p+1 and a%3 == 0 and Fraction(1,4)<Fraction(a,p)<Fraction(1,2)
        assert factorial(p-1-5)%p == a
        d = digits_for_grid(a,p)
        assert d[2:5] == [0,2,1] and d[p] % 3 == 1
        selected.append((p,a))
    assert selected
    print('concrete Dirichlet family (p,a), first cases:', selected[:6])


def test_simultaneous_AP(primes):
    # First n=3, k=1; then n=4, k=11, retaining the first progression.
    selected = []
    for p in primes:
        if p % 72 != 35:
            continue
        a1 = (p+1)//6
        a2 = (11*p-1)//24
        assert 6*a1 == p+1 and 24*a2 == 11*p-1
        assert a1%2 == 0 and a2%3 == 1
        assert Fraction(1,8) < Fraction(a1,p) < Fraction(1,4)
        assert Fraction(1,3) < Fraction(a2,p) < Fraction(1,2)
        assert factorial(p-4) % p == a1
        assert factorial(p-5) % p == a2
        assert a1 != a2
        selected.append((p,a1,a2))
    assert selected
    print('simultaneous forcing progression, first cases:', selected[:6])


def test_reset_suffix_obstruction(primes):
    # n=4, F=24, s=-1, k=5; p=5 mod 96 forces p,a=1 mod 4.
    selected = []
    for p in primes:
        if p <= 5 or p % 96 != 5:
            continue
        a = (5*p-1)//24
        assert 24*a == 5*p-1 and p % 4 == a % 4 == 1
        assert Fraction(1,8) < Fraction(a,p) < Fraction(1,3)
        assert factorial(p-5) % p == a
        selected.append((p,a))
    assert selected
    print('reset-DFA suffix-forcing family, first cases:', selected[:6])


def test_reset_counting_bound(primes):
    # Toy DFA: accept after seeing one column (input 0, output 0).
    # This is NOT claimed to be factorial membership.
    tested = 0
    for b in (2,3):
        for J in range(2,6):
            mod = b**J
            for p in primes:
                if p <= mod or p % mod != 1:
                    continue
                width = 0
                power = 1
                while power <= p:
                    width += 1
                    power *= b
                count = 0
                for a in range(1,p):
                    hit = any((p//b**j)%b == 0 and (a//b**j)%b == 0
                              for j in range(width))
                    count += hit
                lower = 1-Fraction(b-1,b)**(J-1)-Fraction(mod,p)
                assert Fraction(count,p) >= lower
                tested += 1
    assert tested
    print('toy reset-automaton counting bound:', tested, 'prime/progression cases verified')


def test_automatic_row_count():
    for n in range(1,1000):
        assert sum(1 for a in range(n) if a & ~n == 0) == (1 << n.bit_count())-1
    print('automatic submask-row counterexample checked up to n=999')


def main():
    small = primes_up_to(73)
    check_primality_signature()
    check_terminal_and_lifts(small)
    check_linear_constraint(small)
    check_block_tv(small)
    check_upper_phase_formula(small)
    check_adaptive_bias(small)
    check_gap_two(primes_up_to(1009))
    check_fixed_gap_deficit(primes_up_to(1009))
    test_fourier_and_major_arc(primes_up_to(31))
    test_nonconsecutive_root_cap()
    rectangle_stats([101,503,1009])
    test_AP_wilson(primes_up_to(20000))
    test_simultaneous_AP(primes_up_to(5000))
    test_reset_suffix_obstruction(primes_up_to(20000))
    test_reset_counting_bound(primes_up_to(1000))
    test_automatic_row_count()

if __name__ == '__main__':
    main()
