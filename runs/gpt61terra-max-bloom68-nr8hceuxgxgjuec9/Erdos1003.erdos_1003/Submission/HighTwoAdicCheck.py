#!/usr/bin/env python3
"""Independent exact-integer audit of HighTwoAdic.lean.

Uses the Python standard library only. If PARI/GP is installed, also run its
independent proof-mode isprime, factor, eulerphi, and valuation checks. The
finite divisor searches use failing base-2 Fermat congruences as rigorous
compositeness witnesses; a passing congruence is never used as a primality
proof. No conclusion about other lift types or infinite families follows.
"""

from itertools import product
from math import gcd, isqrt, prod
from shutil import which
from subprocess import run


def check(condition, description):
    if not condition:
        raise AssertionError(description)


def trial_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def value(factors):
    return prod(p ** e for p, e in factors.items())


def totient(factors):
    return prod((p - 1) * p ** (e - 1) for p, e in factors.items())


def v2(n):
    check(n > 0, "valuation input must be positive")
    e = 0
    while n % 2 == 0:
        n //= 2
        e += 1
    return e


def lucas(n, witness, factors, certified_small_primes):
    check(value(factors) == n - 1, f"predecessor factorization for {n}")
    check(set(factors) <= certified_small_primes, f"predecessor primes for {n}")
    check(pow(witness, n - 1, n) == 1, f"Fermat congruence for {n}")
    for r in factors:
        check(pow(witness, (n - 1) // r, n) != 1, f"Lucas order {r} for {n}")


def divisors(factors):
    terms = list(factors.items())
    ds = sorted(
        prod(p ** k for (p, _), k in zip(terms, exponents))
        for exponents in product(*(range(e + 1) for _, e in terms))
    )
    check(len(ds) == len(set(ds)), "divisor enumeration has duplicates")
    check(all(value(factors) % d == 0 for d in ds), "invalid divisor")
    return ds


def gate_search(factors):
    """An exhaustive prime-pair gate filter, not a search over other gates."""
    a = value(factors)
    p_fails = q_fails = 0
    both_pass = []
    eligible = 0
    for g in divisors(factors):
        u = a // g
        if g <= 2 or u <= 1:
            continue
        eligible += 1
        p = 1 + (g - 1) * u
        q = 1 + (g - 1) * a
        check(p > 2 and q > 2, "Fermat witness requires odd primes > 2")
        if pow(2, p - 1, p) != 1:
            p_fails += 1
        elif pow(2, q - 1, q) != 1:
            q_fails += 1
        else:
            both_pass.append((g, u, p, q))
    return eligible, p_fails, q_fails, both_pass


def pari_audit():
    gp = which("gp")
    if gp is None:
        print("PARI/GP unavailable; standard-library audit completed")
        return
    # PARI isprime is a proof-mode test, independently of the Lucas code above.
    source = r'''
A=4293918735; G=286261249; P=4293918721; Q=1229182535891681281;
R=268369921; N=5278009920829282719026380815; T=2639004950581181070232780800;
ck(t,s)=if(!t,error(s));
ps=[2,3,5,7,13,17,257,65521,R,P,Q];
for(i=1,#ps,ck(isprime(ps[i]),Str("prime ",ps[i])));
ck(factor(A)==[3,1;5,1;17,1;257,1;65521,1],"factor A");
ck(factor(A+1)==[2,4;R,1],"factor A+1");
ck(factor(G)==[17,1;257,1;65521,1],"factor G");
ck(factor(G-1)==[2,20;3,1;7,1;13,1],"factor G-1");
ck(factor(65520)==[2,4;3,2;5,1;7,1;13,1],"factor 65520");
ck(factor(R-1)==[2,16;3,2;5,1;7,1;13,1],"factor R-1");
ck(factor(P-1)==[2,20;3,2;5,1;7,1;13,1],"factor P-1");
ck(factor(Q-1)==[2,20;3,2;5,1;7,1;13,1;17,1;257,1;65521,1],"factor Q-1");
ck(factor(N)==[3,1;5,1;17,2;257,2;65521,2;P,1],"factor N");
ck(factor(N+1)==[2,4;R,1;Q,1],"factor N+1");
ck(factor(2146959360)==[2,19;3,2;5,1;7,1;13,1],"factor seed totient");
ck(factor(T)==[2,39;3,4;5,2;7,2;13,2;17,1;257,1;65521,1],"factor T");
ck(eulerphi(A)==2146959360 && eulerphi(A+1)==2146959360,"seed totients");
ck(eulerphi(N)==T && eulerphi(N+1)==T,"output totients");
ck(valuation(T,2)==39 && valuation(2146959360,2)==19,"valuations");
ck(A==15*G && P==1+(G-1)*15 && Q==1+(G-1)*A,"gate inputs");
ck(Q-1==G*(P-1) && N==A*G*P && N+1==(A+1)*Q,"gate identities");
ck(gcd(A*G,P)==1 && gcd(A+1,Q)==1 && gcd(A,G*P)==G,"gcds");
print("PARI/GP proof-mode primes, factorizations, totients, gcds and valuations: OK");
\q
'''
    result = run([gp, "-q"], input=source, text=True, capture_output=True,
                 timeout=90, check=True)
    check(not result.stderr, "PARI/GP reported an error: " + result.stderr)
    check("proof-mode primes" in result.stdout, "PARI/GP did not finish")
    print(result.stdout.strip())


def main():
    a, g, u = 4293918735, 286261249, 15
    p, q, r = 4293918721, 1229182535891681281, 268369921
    n, t, seed_t = 5278009920829282719026380815, 2639004950581181070232780800, 2146959360

    small = {2, 3, 5, 7, 13, 17, 257, 65521}
    check(all(trial_prime(x) for x in small), "small prime trial division")
    # Two further independent primality checks are cheap enough for trial division.
    check(trial_prime(r) and trial_prime(p), "r and p trial division")
    lucas(65521, 17, {2: 4, 3: 2, 5: 1, 7: 1, 13: 1}, small)
    lucas(r, 23, {2: 16, 3: 2, 5: 1, 7: 1, 13: 1}, small)
    lucas(p, 19, {2: 20, 3: 2, 5: 1, 7: 1, 13: 1}, small)
    lucas(q, 31, {2: 20, 3: 2, 5: 1, 7: 1, 13: 1,
                  17: 1, 257: 1, 65521: 1}, small)

    af = {3: 1, 5: 1, 17: 1, 257: 1, 65521: 1}
    bf = {2: 4, r: 1}
    nf = {3: 1, 5: 1, 17: 2, 257: 2, 65521: 2, p: 1}
    n1f = {2: 4, r: 1, q: 1}
    tf = {2: 39, 3: 4, 5: 2, 7: 2, 13: 2, 17: 1, 257: 1, 65521: 1}
    stf = {2: 19, 3: 2, 5: 1, 7: 1, 13: 1}
    check(value(af) == a and value(bf) == a + 1, "seed factorization")
    check(value(nf) == n and value(n1f) == n + 1, "output factorization")
    check(value(tf) == t and value(stf) == seed_t, "totient factorizations")
    check(g == 17 * 257 * 65521 and g - 1 == 2**20 * 3 * 7 * 13,
          "composite g and g-1 factorization")
    check(a == g * u and p == 1 + (g - 1) * u, "a and p identities")
    check(q == 1 + (g - 1) * a and q - 1 == g * (p - 1), "q identities")
    check(n == a * g * p and n + 1 == (a + 1) * q, "determinant identities")
    check(gcd(a * g, p) == 1 and gcd(a + 1, q) == 1, "fresh-prime gcds")
    check(gcd(a, g * p) == g, "non-clean overlap gcd")
    check(totient(af) == totient(bf) == seed_t, "seed totients")
    check(totient(nf) == totient(n1f) == t, "output totients")
    check(t == seed_t * g * (p - 1), "gate common-value formula")
    check(v2(seed_t) == 19 and v2(g - 1) == 20 and v2(t) == 39,
          "2-adic valuations")
    check(t == (2**39) * 4800322041012225 and (t // 2**39) % 2 == 1,
          "exact odd part")

    # Unique possible proper prime-pair gate from the original seed.
    check(len(divisors(af)) == 32, "seed divisor count")
    seed_search = gate_search(af)
    check(seed_search == (30, 24, 5, [(g, u, p, q)]), "seed gate search")
    # Every one of the new collision's proper candidates has an explicit
    # Fermat compositeness witness on at least one of the two candidates.
    check(len(divisors(nf)) == 216, "output divisor count")
    next_search = gate_search(nf)
    check(next_search == (214, 205, 9, []), "next-gate search")

    # A related Fermat-prefix family: k=16, v=4 gives this seed. Its next
    # possible full prefix k=32 yields no prime pair for any 1 <= v < 32.
    x = 2**16
    check(a == (x - 1) * (x + 1 - 2**4), "Fermat-prefix seed")
    check(a + 1 == 2**4 * (2**28 - x + 1) == 2**4 * r,
          "Fermat-prefix even neighbor")
    x = 2**32
    r_fails = s_fails = 0
    for v in range(1, 32):
        rr = x + 1 - 2**v
        ss = 2**(64 - v) - x + 1
        check(rr > 2 and ss > 2, "Fermat-prefix candidates")
        if pow(2, rr - 1, rr) != 1:
            r_fails += 1
        else:
            check(pow(2, ss - 1, ss) != 1, f"unblocked prefix v={v}")
            s_fails += 1
    check((r_fails, s_fails) == (28, 3), "k=32 prefix search")
    check(2**32 + 1 == 641 * 6700417, "sixth Fermat number composite")

    print("Exact identities, complete factorizations, Lucas certificates, totients and v2: OK")
    print("Seed divisor search: 30 proper candidates; 29 Fermat-rejected; one certified prime pair")
    print("New collision: 214 proper candidates; 205 p-rejected and 9 q-rejected")
    print("Fermat-prefix k=32: 31 cases, all rejected; F_5=641*6700417")
    pari_audit()


if __name__ == "__main__":
    main()
