# Erdős 672: independent attack (partial, not a resolution)

Let `F_k(n,d) = ∏_{i=0}^{k-1}(n+id)`. The logical target
`¬(type_of% @Erdos672.erdos_672)` is precisely the assertion that no
`F_k(n,d)=q^l` exists with `k≥4`, `l>1`, `n,d>0`, and `gcd(n,d)=1`.
The original theorem `erdos_672` instead asks for an example. The pre-existing
`ExploreAP.lean` proves these equivalences, without using the two sorry'd
specification declarations. This attack proves neither target.

## Proven obstructions and what they do not prove

* If a prime `p` has `v_p(F_k)=1` then `F_k` is not a nontrivial perfect
  power. If `p≥k` divides a term exactly once, it cannot divide another term,
  because `gcd(n,d)=1`, so it yields this obstruction. More generally, under
  `F_k=q^l`, for every `p≥k` and every `i<k`, the exponent of `p` in
  `n+id` is divisible by `l`. Existence of a prime factor `p≥k` alone is not
  sufficient: its exponent might be a multiple of `l`.
* The singleton obstruction **fails even for k=4**. The primitive progression
  `75, 98, 121, 144` has
  `F_4 = 128066400 = 2^5·3^3·5^2·7^2·11^2 = 6·4620^2`.
  Every prime exponent is at least two, yet the exponent gcd is one. The
  separate Lean file proves this product is `Nat.Powerful`. Another such
  progression is `676, 9747, 18818, 27889`, whose product is
  `6·24006918^2 = 2^3·3^3·13^2·19^2·97^2·167^2`.
* In fact there are infinitely many primitive positive four-term APs with
  squarefull product and no nontrivial perfect power. A proof uses the twist
  `F_4(t,1)=6Y^2`. Under
  `U=36/t`, `V=YU^2/6` (equivalently `t=36/U`, `Y=6V/U^2`),
  it becomes
  `E: V^2=U^3+66U^2+1296U+7776`. The point
  `P=(276/25,22176/125)` maps to `(t,Y)=(75/23,4620/529)`.
  E is nonsingular and P has infinite order by Nagell–Lutz, since its
  U-coordinate is not integral. The group
  `E(R)×E(Q_2)×E(Q_3)` is compact. Hence distinct integer multiples can
  approach P simultaneously in all three topologies. In a sufficiently
  small neighborhood of P, the corresponding rational `t=n/d>0` in lowest
  terms has `d` prime to 6, and `v_2(Y)=2`, `v_3(Y)=1`. Put `q=d^2Y`.
  As `F_4(n,d)=6q^2` is integral and 6 is squarefree, `q` is an integer.
  Therefore its product is squarefull, with exponents 5 at 2 and 3 at 3;
  their gcd is 1. Thus none is a perfect power. The rational projection has
  fibers of size at most two, so infinitely many `(n,d)` occur.
* If d is divisible by every prime below k, the terms are pairwise coprime;
  a power product would force all terms to be l-th powers. Four distinct
  squares cannot be in AP (Fermat), and three distinct p-th powers cannot be
  in AP for odd primes p (Darmon–Merel). Thus this family is excluded. More
  generally, for a counterexample define
  `B=∑_{p prime, p<k, p∤d} ceil(k/p)`. Each term that is not itself an
  l-th power has a prime from that sum, so at most B positions are bad.
  A block of 4 consecutive good positions exists if `B<floor(k/4)`; the
  previous no-AP results rule it out. Therefore a necessary condition is
  `B≥floor(k/4)`. This is a restriction, not a complete proof.

## Unconditional families formalized in Lean

`Submission/Erdos672Attack.lean` proves without `sorryAx`:

* a product with a prime to exponent exactly one is not a nontrivial power;
* the upper-half prime and large-prime-divisor obstructions;
* all exponents for `d=1, n≤k, k≥2`, by Bertrand;
* all exponents for `d=2`, n odd, `n≤2k−1, k≥3`, by Bertrand;
* for fixed positive coprime `n,d`, arbitrarily large prefix lengths `k`
  have a prime as last term and hence are not powers (Dirichlet). This is
  not a theorem for **every** sufficiently large k.

Separately, the prime number theorem for fixed arithmetic progressions gives
an eventual statement. Fix d; for N sufficiently large every reduced residue
class mod d contains a prime in `(N/2,N]`. If `N=n+(k−1)d`, `gcd(n,d)=1`
and `n≤(k−1)d+1`, that prime is an actual term and its square exceeds N.
Hence every such sufficiently long product has a prime of exponent 1. In
particular, for each fixed `n,d`, there is a `K(n,d)` such that no prefix with
`k≥K(n,d)` is a nontrivial power. This does not give a bound uniform in n,d.

## Reflection and twists

For `k=2m` and a square product, set
`X=(2n+(2m−1)d)/d > 2m−1` and `Y=2^m q/d^m`. Then

`Y^2 = ∏_{j=1}^m (X^2−(2j−1)^2)`.

Conversely any rational `(X,Y)` satisfying this equation and `X>2m−1`
gives a primitive positive integer solution after clearing denominators; a
rational square root of an integer is integral. The reflection `X↦−X`
exchanges the positive- and all-negative-term regions, but does not send an
interior point to the positive region. With `U=X^2` the quotient is
`Y^2=∏(U−(2j−1)^2)`; **one must retain the condition that U is a rational
square**. For example, when m=4, `U=73`, `Y=2304` satisfies this quotient
with `U>49`, but 73 is not a rational square, so it does not lift. Already
for m=2, `(U,Y)=(10,3)` has the same issue. For k divisible by 4 the signed
midpoint progression `−(k−1),−(k−3),…,−1,1,…,k−1` (difference 2) has
square product; these are not allowed because n>0.

For general k,l, write `t=n/d` in lowest terms and `k=al+r`, `0≤r<l`.
The exact equation is
`(q/d^a)^l = d^r ∏_{i=0}^{k-1}(t+i)`.
Thus when l does not divide k there is a denominator-dependent twist, not the
single curve `Y^l=∏(t+i)`. E.g. `1·25·49=35^2` has k=3, d=24,
`t=1/24`; the polynomial value is `35^2/24^3`, not a rational square.
When l divides k there is a fixed superelliptic curve; its genus is
`((l−1)(k−1)−(gcd(l,k)−1))/2`. Faltings gives finiteness for each fixed
curve of genus at least two, but neither emptiness nor a uniform proof.

Finally, any finite list of congruence tests on `(n,d,q)` alone is locally
consistent: for a common modulus M choose `n=q=1`, `d=M`, so
`F_k(n,d)≡1=q^l (mod M)` and gcd(n,d)=1. This does not rule out stronger
global uses of congruences.

## Computation

The `Erdos672Search.cpp` exact exponent accounting checked every coprime
`1≤n,d≤10000`, `4≤k≤1000`: 60,612,586,087 triples, no perfect powers.
The independent `Erdos672Coverage.cpp` greedily covers each prefix-length
interval with exponent-one prime witnesses. For all 6,079,301,507 coprime
pairs `1≤n,d≤100000`, it found only two gaps at k=4 (the two examples above)
and **no gaps for k=5..1000**. The exponent gcds in the two gaps are 1, so
there is no perfect power among all 6,061,063,602,479 triples in that box,
for any l. The interval logic was compared with SymPy full factorizations in
random small boxes, and the pair count was independently checked by Euler
totients. These are finite computational checks only, not a proof for
arbitrary parameters.
