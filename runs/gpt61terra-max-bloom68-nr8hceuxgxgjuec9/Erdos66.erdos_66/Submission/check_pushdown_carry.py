#!/usr/bin/env python3
"""Finite, reproducible checks for PushdownCarryObstruction.md.

The asymptotic/rank and context-free no-go theorems are proved in the note;
these calculations test carry indexing, finite examples, and small determinant
certificates.  Representations are ordered.  No external CAS is required;
mpmath, when installed, also checks the latent-rate integral.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, isqrt


def direct_r(member, n):
    return sum(int(member(a) and member(n - a)) for a in range(n + 1))


def machine_next(q, digit):
    parity, adjacent, previous = q
    return (parity ^ digit, adjacent | (previous & digit), digit)


def machine_final(q):
    return int(q[0] == q[1])


def machine_state(n, m):
    q = (0, 0, 0)
    for j in range(m):
        q = machine_next(q, (n >> j) & 1)
    return q


def independent_member(n):
    return (n.bit_count() % 2) == int(bool(n & (n >> 1)))


def transfer_binary(n, m, record_first_carry=False):
    """Run pair-state/carry matrices, optionally retaining the first carry."""
    # A dictionary entry is the row vector indexed by two states and a carry.
    # The last component is an audit flag, not part of the mathematical state.
    q0 = (0, 0, 0)
    current = Counter({(q0, q0, 0, -1): 1})
    for j in range(m):
        target = (n >> j) & 1
        nxt = Counter()
        for (q, q2, carry, flag), mult in current.items():
            for d, e in product(range(2), repeat=2):
                value = d + e + carry
                if value % 2 != target:
                    continue
                carry2 = value // 2
                new_flag = carry2 if j == 0 else flag
                nxt[(machine_next(q, d), machine_next(q2, e), carry2,
                     new_flag)] += mult
        current = nxt
    contributions = Counter()
    for (q, q2, carry, flag), mult in current.items():
        if carry == 0 and machine_final(q) and machine_final(q2):
            contributions[flag] += mult
    return contributions if record_first_carry else sum(contributions.values())


def check_binary_machine():
    for n in range(128):
        m = max(1, n.bit_length())
        assert machine_final(machine_state(n, m)) == independent_member(n)
        # Zero padding must preserve acceptance, not necessarily the state.
        assert machine_final(machine_state(n, m + 3)) == independent_member(n)
    for m in range(1, 8):
        for n in range(2**m):
            got = transfer_binary(n, m)
            expected = direct_r(independent_member, n)
            assert got == expected, (m, n, got, expected)

    # Exact reflected-state P, plus the two different top-digit masks.
    for m in range(1, 7):
        M = 2**m
        P = Counter()
        for a in range(M):
            P[(machine_state(a, m), machine_state(M - 1 - a, m))] += 1
        f = machine_final
        g = lambda q: f(machine_next(q, 1))
        first = sum(v * f(q) * f(q2) for (q, q2), v in P.items())
        second = 2 * sum(v * f(q) * g(q2) for (q, q2), v in P.items())
        assert first == direct_r(independent_member, M - 1)
        assert second == direct_r(independent_member, 2 * M - 1)

    assert [n for n in range(16) if independent_member(n)] == [
        0, 5, 7, 9, 10, 11, 13, 14
    ]
    assert [direct_r(independent_member, n) for n in (7, 15, 31)] == [2, 2, 12]
    both = transfer_binary(10, 4, True)
    assert both[0] == 2 and both[1] == 1, both
    print("binary coupled automaton: all targets through 127; endpoints 2,2,12;")
    print("  n=10 has 2 representations with first carry 0, and 1 with first carry 1")


def mixed_member(n):
    return ((n * n + 3 * n + 7) % 11) in {0, 1, 2, 5, 7}


def transfer_trie(radices, n):
    """A genuinely level-coupled trie; both pair coordinates are retained."""
    states = Counter({(0, 0, 0): 1})
    M = 1
    rest = n
    for base in radices:
        target, rest = rest % base, rest // base
        nxt = Counter()
        for (a, b, carry), mult in states.items():
            for d, e in product(range(base), repeat=2):
                s = d + e + carry
                if s % base == target:
                    nxt[(a + d * M, b + e * M, s // base)] += mult
        states = nxt
        M *= base
    assert rest == 0
    return sum(mult for (a, b, carry), mult in states.items()
               if carry == 0 and mixed_member(a) and mixed_member(b))


def check_mixed_radix():
    radices = [3, 2, 4, 2]
    M = 1
    for m, base in enumerate(radices, 1):
        M *= base
        for n in range(M):
            assert transfer_trie(radices[:m], n) == direct_r(mixed_member, n), (m, n)
        # Literal compatibility: a zero high digit gives the same integer.
        for x in range(M):
            assert mixed_member(x + 0 * M) == mixed_member(x)
    print("mixed radix [3,2,4,2]: every target checked at every prefix level")


def integer_root(n, degree):
    if degree == 2:
        return isqrt(n)
    lo, hi = 0, 1 << ((n.bit_length() + degree - 1) // degree)
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid**degree <= n:
            lo = mid
        else:
            hi = mid
    return lo


def rational_power_interval(x, numerator, denominator, decimal_digits):
    """Exact rational enclosure for positive x**(numerator/denominator)."""
    x = Fraction(x)
    scale = 10**decimal_digits
    val = (x.numerator**numerator * scale**denominator) // x.denominator**numerator
    low_int = integer_root(val, denominator)
    return Fraction(low_int, scale), Fraction(low_int + 1, scale)


def interval_det_power_kernel(base, length, power_num=1, power_den=2, digits=100):
    """Enclose det([(u+k^-j)^alpha-u^alpha]) by exact rational arithmetic."""
    us = list(range(base**(length - 1), base**length))
    size = len(us)
    intervals = []
    for u in us:
        row = []
        for j in range(1, size + 1):
            a, b = rational_power_interval(Fraction(u) + Fraction(1, base**j),
                                            power_num, power_den, digits)
            c, d = rational_power_interval(Fraction(u), power_num, power_den, digits)
            lower, upper = a - d, b - c
            assert lower > 0
            row.append((lower, upper))
        intervals.append(row)
    lower = upper = Fraction(0)
    for perm in permutations(range(size)):
        inv = sum(perm[i] > perm[j] for i in range(size) for j in range(i + 1, size))
        prod_lo = prod_hi = Fraction(1)
        for i, j in enumerate(perm):
            a, b = intervals[i][j]
            prod_lo *= a
            prod_hi *= b
        if inv % 2:
            lower -= prod_hi
            upper -= prod_lo
        else:
            lower += prod_lo
            upper += prod_hi
    assert upper < 0 or lower > 0, (base, length, power_num, power_den)
    return size, lower, upper


def check_rank_certificates():
    for base, length, a, b in [(2, 2, 1, 2), (2, 3, 1, 2),
                                (3, 1, 1, 2), (4, 1, 1, 2),
                                (2, 2, 2, 3), (2, 3, 2, 3)]:
        size, lo, hi = interval_det_power_kernel(base, length, a, b)
        sign = "+" if lo > 0 else "-"
        print(f"exact rational determinant certificate: base={base}, length={length}, "
              f"alpha={a}/{b}, size={size}, sign={sign}")


def marked_balanced_words(m):
    # Base-4 digits 0,1 are unmarked, 2,3 are the corresponding marked bits.
    # The projected word has floor(m/2) ones.  The marked position is unique.
    ones = m // 2
    out = set()
    for one_positions in combinations(range(m), ones):
        pos = set(one_positions)
        for marked in range(m):
            digits = [int(i in pos) + 2 * (i == marked) for i in range(m)]
            if digits[0] == 0:
                continue
            x = 0
            for d in digits:
                x = 4 * x + d
            out.add(x)
    return out


def integer_determinant(matrix):
    n = len(matrix)
    total = 0
    for perm in permutations(range(n)):
        term = 1
        for i, j in enumerate(perm):
            term *= matrix[i][j]
        inv = sum(perm[i] > perm[j] for i in range(n) for j in range(i + 1, n))
        total += -term if inv % 2 else term
    return total


def check_square_prefix_ranks():
    # A={j^2}: this is a single Boolean set with A(x)~sqrt(x), not a solution.
    # For the cylinder [lo,hi), count squares by exact integer square roots.
    for base, ell, first_m in [(2, 2, 40), (2, 3, 55), (3, 1, 30)]:
        size = (base - 1) * base**(ell - 1)
        for m in range(first_m, first_m + 31):
            rows = []
            for u in range(base**(ell - 1), base**ell):
                row = []
                for j in range(1, size + 1):
                    lo = u * base**(m - ell)
                    hi = lo + base**(m - ell - j)
                    row.append(isqrt(hi - 1) - isqrt(lo - 1))
                rows.append(row)
            det = integer_determinant(rows)
            assert det != 0, (base, ell, m)
    print("actual Boolean squares: exact full-rank cylinder counts for 93 lengths")


def check_prefix_grammar_recurrence():
    # A proper binary grammar, deliberately ambiguous, tests the recurrence
    # for parse counts (which is valid before specializing to unambiguity).
    binary = {"S": [("S", "S"), ("A", "B"), ("B", "A")],
              "A": [], "B": []}
    terminal = {"S": {"1"}, "A": {"0"}, "B": {"1"}}
    variables = tuple(binary)

    @lru_cache(None)
    def parses(var, word):
        if len(word) == 1:
            return int(word in terminal[var])
        if not word:
            return 0
        return sum(parses(left, word[:i]) * parses(right, word[i:])
                   for left, right in binary[var] for i in range(1, len(word)))

    @lru_cache(None)
    def F(var, n):
        return sum(parses(var, "".join(v)) for v in product("01", repeat=n))

    @lru_cache(None)
    def G(var, prefix, n):
        return sum(parses(var, prefix + "".join(v)) for v in product("01", repeat=n))

    for length in range(1, 4):
        for letters in product("01", repeat=length):
            w = "".join(letters)
            for var in variables:
                for n in range(5):
                    rhs = int(len(w) == 1 and w in terminal[var] and n == 0)
                    for left, right in binary[var]:
                        rhs += sum(G(left, w, j) * F(right, n-j) for j in range(n+1))
                        rhs += sum(parses(left, w[:i]) * G(right, w[i:], n)
                                   for i in range(1, len(w)))
                    assert G(var, w, n) == rhs, (var, w, n)
    print("binary grammar: prefix-remainder recurrence checked through length 7")


def check_context_free_example():
    accumulated = set()
    for m in range(1, 10):
        current = marked_balanced_words(m)
        b = m // 2
        expected_num = comb(m, b) * (m + (m - 1) * b)
        assert expected_num % m == 0
        assert len(current) == expected_num // m
        accumulated |= current
        endpoint = 4**m - 1
        count = sum(int(endpoint - a in accumulated) for a in accumulated if a <= endpoint)
        if m >= 3:
            assert count == 0, (m, count)
        # Leading digits 2 or 3 occur precisely when the unique mark is first.
        high = sum(a >= 2 * 4**(m - 1) for a in current)
        assert high == comb(m, b)
    print("deterministic pushdown example: exact lengths through 9; endpoint holes m=3,...,9")


def check_latent_mixture():
    try:
        import mpmath as mp
    except ImportError:
        print("mpmath not installed; latent-mixture numerical check skipped")
        return
    mp.mp.dps = 55
    # t=s^2 eliminates the integrable t^-1/2 singularity at the origin.
    for base, length, u in [(2, 1, 0), (2, 2, 2), (3, 2, 4), (4, 3, 31)]:
        a, b = mp.mpf(u) / base**length, mp.mpf(u + 1) / base**length
        def integrand(s):
            if s == 0:
                return (b - a) / mp.sqrt(mp.pi)
            return (mp.exp(-a*s*s) * (-mp.expm1(-(b-a)*s*s)) /
                    (mp.sqrt(mp.pi)*s*s))
        value = mp.quad(integrand, [0, 1, mp.inf])
        assert abs(value - (mp.sqrt(b) - mp.sqrt(a))) < mp.mpf("1e-40")
    # Digit-product telescoping at a nontrivial conditional rate.
    base, digs, rate = 3, [2, 0, 1, 2], mp.mpf("3.7")
    pr = mp.mpf(1)
    for j, d in enumerate(digs, 1):
        weights = [mp.exp(-rate * h / base**j) for h in range(base)]
        pr *= weights[d] / sum(weights)
    u = 0
    for d in digs:
        u = base * u + d
    a, b = mp.mpf(u) / base**len(digs), mp.mpf(u + 1) / base**len(digs)
    telescoped = (mp.exp(-rate*a)-mp.exp(-rate*b))/(1-mp.exp(-rate))
    assert abs(pr - telescoped) < mp.mpf("1e-48")
    print("latent-rate mixture: interval integrals and digit-product identity checked")


def main():
    check_binary_machine()
    check_mixed_radix()
    check_rank_certificates()
    check_square_prefix_ranks()
    check_prefix_grammar_recurrence()
    check_context_free_example()
    check_latent_mixture()
    print("all finite checks passed")


if __name__ == "__main__":
    main()
