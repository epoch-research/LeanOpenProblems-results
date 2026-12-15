# Erdős 672: independent height audit and further square-case reductions

This is **not** a proof or disproof of the unrestricted square case.  Nothing
here assumes a counterexample exists.  No novelty relative to the literature
is claimed.  `Spec.lean` was not changed.  The new calculations below are
reproducible with

```
python3 Submission/Erdos672AuditCheck.py
lake build Submission.Erdos672Audit Submission.Erdos672Grouping
lake env lean Submission/Erdos672Audit.lean
c++ -O3 -std=c++17 Submission/Erdos672AuditSmallSteps.cpp -o /tmp/e672steps
/tmp/e672steps 100     # quick default-sized check
/tmp/e672steps 500     # full check, about 1.6 GB RAM and several minutes
```

The mathematical results whose finite portions use Python or C++ are not
represented as Lean proofs.  The new Lean file kernel-checks, among other
things, a slightly weaker version of the length-110 window bound.  Its
`#print axioms` output lists only `propext`, `Classical.choice` and
`Quot.sound`, not `sorryAx`.

Write `T_i=n+id`, `0<=i<k`, with `n,d>0`, `gcd(n,d)=1`, and
`F=prod T_i`.  Let `T_i=a_i x_i^2`, where `a_i` is its positive squarefree
kernel.

## 1. Audit of the all-k height theorem

**Verdict: the repeated-kernel theorem and the stated strict height bound in
`Erdos672Deletion.md` are correct**, assuming the elementary finite integer
certificates.  Independently, `Erdos672KernelBounds.lean` now kernel-checks
both statements for all `k>=5`; checking its theorem dependencies gives no
`sorryAx`.  Its all-k numerical proof uses a different, exact 32-step
factorial-excess induction, so it does not merely replay the Python test.
The following checks the inequalities in the displayed paper proof itself.

* If a prime divides `d` it divides no term.  A prime `p>=k` can divide
  at most one term, so the square-product hypothesis makes its exponent in
  that term even.  Thus every `a_i` is supported on primes `<k` not dividing
  `d`.  For `p<k`, its frequency `m_p` in the kernels is even and is at most
  `ceil(k/p)`, giving
  `m_p<=2 floor(ceil(k/p)/2)` and `prod a_i<=M(k)`.
* Distinct kernels give `S(k)<=prod a_i`, where `S(k)` is the product of
  the first `k` positive squarefree integers.  A second sieve, using
  multiples of **prime** squares rather than the original script's tests of
  all integer squares, verifies `S(k)>M(k)` for `5<=k<110`, except `8`;
  at lengths at least 4 the only failures in this range are `4,8`.
  The exact values are `S(4)=30`, `M(4)=36`, `S(8)=138600`,
  `M(8)=176400`.
* For the factorial bound, `q=floor(k/p)` and `r=k mod p`, the exponent in
  `M(k)` is at most `q`, except that it may be `q+1` if `q` is odd and
  `r>0`.  For `L=2 floor(k/2)`, then `floor(L/p)=q`, and the first
  Legendre summand in `v_p(binomial(L,L/2))` is 1.  All remaining summands
  are nonnegative.  In particular **p=2 is not omitted**: the exceptional
  case occurs exactly for `k=3 mod 4`.  This proves prime by prime
  `M(k) E(k)<=k! binomial(L,L/2)`.  We also checked it independently at
  every prime and every `2<=k<=1000`.
* The powers retained in `E(k)` really give
  `2^(15k/32-4) 3^(4k/27-2) 5^(k/25-1) 7^(k/49-1)`; the constant is
  `2^4 3^2 5 7=5040`.  The central binomial coefficient is at most `2^k`.
  Every rational-power inequality used to obtain the strict base `9/8` was
  independently checked as an integer inequality.  Multiples of 4 give
  `b_j >= (4j-3)/3 >= 5j/4` for `j>=12`, and hence
  `S(k)/k! >= (5/4)^(k-11)`.  The exact inequality at `k=110`, followed by
  monotonicity of `(10/9)^k`, closes the infinite range.  The certificate
  does not pretend that a finite test alone proves the infinite range.
* At `k=8` the eight smallest **supported** distinct kernels are
  `1,2,3,5,6,7,10,14`; their product is exactly `M(8)`.  The independent
  program enumerates all `C(16,8)` supported sets and confirms that this
  is the only set with product at most the budget.  It has four even
  kernels.  Thus `d` is odd and all four even terms would need even
  kernels.  An odd step permutes the residues modulo 8, so one of these
  terms is `4 mod 8`, with valuation exactly 2 and **odd** kernel: a
  contradiction.  The other multiple of 4 is `0 mod 8`; it is not assumed
  to have any particular parity of valuation.
* If `i<j` repeat kernel `a`, then `h d=a(y^2-x^2)>2ax`, with `h=j-i`,
  `x>=1`, `a>=1`.  Hence
  `4n<=4a x^2<=4a^2 x^2<h^2 d^2<=(k-1)^2 d^2`.
  All inequalities have the displayed directions and the strictness is
  preserved.  The stronger earlier-term version has `n+id` in place of `n`.

The cited Sylvester--Schur consequence is also correctly **conditional on
`n>k`**: a prime `p>k` divides the product, and a square product forces
`p^2` to divide its unique term.  Thus the least prime `P(k)>k` satisfies
`P(k)^2<=n+(k-1)d`; the displayed exclusion (5) in the audited note
follows from the strict upper bound on that last term.  The separate
Bertrand argument for `n<=k` works for `d=1,2`: the prime in the upper half
is an actual term (and for `d=2` it is odd) and occurs to exponent 1.
These statements do not establish anything comparable for arbitrary `d`.

## 2. A general window estimate

For a block of `L` consecutive indices inside the length-`k` progression,
put

```
U_p = 2 floor(ceil(k/p)/2),
C(k,L,b) = 2^pi(b) + sum_{b<p<k, p prime} min(ceil(L/p), U_p).
```

Here `pi(b)` counts primes at most `b`.  Under a square-product hypothesis,
the block contains at most `C(k,L,b)` **distinct** kernels.  Indeed, at
most `2^pi(b)` distinct kernels have all prime factors at most `b`; charge
every other distinct kernel to one larger prime dividing it.  Within the
block, the count for `p` is at most `ceil(L/p)`; globally it is at most
`U_p`.  Multiple charging only increases the upper bound.

If `C(k,L,b)<L`, every block has a repeated kernel.  Choosing the last block
and using the earlier-term spacing lemma gives

```
4 (n+(k-L)d) < (L-1)^2 d^2.                                  (1)
```

`Erdos672Audit.repeated_core_in_window` proves this repeated-core criterion
in Lean, and the same file proves `C(110,81,7)=80` and
`4(n+29d)<6400d^2` with no `sorryAx`.

A sharper **computer-certified mathematical** bound is available at
`k=110`:

```
4(n+37d) < 5184d^2,      equivalently n < 1296d^2-37d.         (2)
```

Proof.  Consider any block of 73 terms.  Of the 16 squarefree divisors of
210, the two kernels 105 and 210 cannot both occur in the block: 105 would
then divide two terms, so, by primitivity, it would divide their nonzero
index difference, which is at most 72.  Hence at most 15 kernels in the
block are supported on `2,3,5,7`.

For primes greater than 7 and less than 110, the sum of the individual
window/global caps is 59.  For the eleven primes

```
Q = 11,13,17,19,23,29,31,59,61,67,71
caps 7, 6, 5, 4, 4, 3, 3, 2, 2, 2, 2        (sum 40),
```

the union of their incidence sets has at most 38 positions, not 40.  Each
incidence set is contained in one residue class modulo its prime; if the
prime divides `d` it is empty.  The program enumerates *all* residue-class
choices, allowing even positions with an even valuation to be counted.  Its
42,458-node exhaustive bit-mask search proves that a loss of zero or one
from the sum 40 is impossible.  It also checks a concrete residue assignment
with loss exactly two, so this particular relaxation cannot yield a larger
loss.  The remaining primes have total cap 19.  Thus at most
`15+38+19=72` distinct kernels occur in the block.  Applying the same
collision-spacing argument as in (1) to the last block yields (2); the
unrefined budget is `C(110,73,7)=75`, not less than 73.  The stronger
73-window estimate itself is **not** claimed as a Lean theorem.

The same counting can exploit divisibility of `d`: omit primes dividing
`d` and replace the first term by the number of divisors of the `b`-primorial
coprime to `d`.  At `k=110`, using `b=7` and conservatively keeping all
larger primes gives the following certified choices, where `r` is the
number of primes in `{2,3,5,7}` dividing `d`:

| `r` | 0 | at least 1 | at least 2 | at least 3 | 4 |
|---:|---:|---:|---:|---:|---:|
| valid `L` | 81 | 57 | 49 | 43 | 41 |
| upper bound on block cores | 80 | 56 | 48 | 42 | 40 |

For `r=0` use the sharper length-73 calculation above.  For example, if
one of `2,3,5,7` divides `d`, (1) gives
`4(n+53d)<3136d^2`.  For `n>110`, Sylvester--Schur and `P(110)=113` give
`4*113^2<=4T_109<3136d^2+224d`.  This is impossible for `d=3,4`; for
`d=4` the upper expression is `51072`, whereas `4*113^2=51076`.  For
`n<=110`, a prime term supplies the obstruction: use 127 or 113 according
to `n mod 3`, and 113 or 127 according to `n mod 4`; the program checks
all the edge cases.  Together with the all-k `d=1,2` argument this gives a
purely mathematical exclusion of `d<=4` at length 110.

## 3. More collisions for all sufficiently large k

If the total product is square and there are `D` distinct kernels, then
`S(D)<=M(k)`.  In particular, whenever `S(k-2r+2)>M(k)`, there are at most
`k-2r+1` distinct kernels.  Every `k-2r+2` consecutive indices then have a
collision, so

```
4(n+(2r-2)d) < (k-2r+1)^2 d^2.                              (3)
```

There are also at least `2r-1` repeated occurrences and at least `r`
**disjoint** equal-kernel pairs: for a class of multiplicity `m`,
`m-1<=2 floor(m/2)`.

The following bounds hold for *all* lengths in the indicated range, not
just the finite ranges checked by the script:

| guaranteed disjoint pairs `r` | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| sufficient `k>=` | 26 | 49 | 75 | 99 | 125 | 135 | 169 | 189 | 225 |
| start of analytic tail | 220 | 354 | 498 | 649 | 806 | 966 | 1131 | 1299 | 1469 |

The script checks `S(k-2r+2)>M(k)` exactly from each sufficient length up
to the indicated tail.  For the infinite tail, first `b_j<=2j`: the union
bound for non-squarefree integers gives at most
`N/4+N sum_{m>=1}1/(2m+1)^2 < N/2`, since
`1/(2m+1)^2 < 1/(4m(m+1))`.  The audited estimates give

```
S(k)/M(k) > (10/9)^k (4/5)^11 / 5040.
```

Thus it suffices that the right side exceed `(2k)^(2r-2)`.  The script
checks the exact integer inequality at each tail.  It persists thereafter:
for `s=2r-2` and `k>10s`,
`(1+1/k)^s < (1-s/k)^(-1) < 10/9`.  This proves the table and (3).
At length 110, a stronger incidence count gives at most 94 distinct kernels:
`16+sum_{7<p<110}U_p=16+78=94`.  It follows that **at least eight disjoint
pairs** have equal kernels.  This global count is also kernel-checked in
`Erdos672Audit.distinct_core_count_110`.

## 4. Exact repeated-pair and curve reduction

The repeated kernel is more constrained than just `a<k`: if
`a_i=a_j=a` and `h=j-i`, then **`a|h`**.  It divides both terms, hence
`h d`, and is coprime to `d`.  This fact is independently kernel-checked.
If the corresponding roots are `x<y` and `g0=gcd(x,y)`, then
`g0^2 | h/a` as well, since `g0` is coprime to `d` and
`(h/a)d=(y-x)(y+x)`.

This gives an exact global reduction rather than an inference from local
valuations.  Take `0<=i<j<k`, `h=j-i`, coprime positive integers `X<Y`,
`H=Y^2-X^2`, and `G=gcd(h,H)`.  Define

```
d = H/G,       n = (j X^2-i Y^2)/G,
B_t = (j-t)X^2+(t-i)Y^2  (0<=t<k).
```

`G` divides every `B_t`, and when `n>0` these formulas give a unique
primitive positive progression with `G T_t=B_t` and equal kernels at
`i,j`.  Conversely, reducing the two roots of **any** equal-kernel pair
recovers exactly these formulas; `gcd(hX^2-iH,H)=gcd(h,H)` because
`gcd(X,Y)=1`.  Since `B_i B_j=(hXY)^2`, the whole product is square if and
only if

```
G^(k mod 2) * prod_{t != i,j} B_t  is a square.                (4)
```

A rational square root of an integer is integral.  The independent checker
verified this equivalence and `a|h` on 1,587 repeated pairs in actual small
primitive APs, including positive examples with `k=3`; for example
`1,25,49` has product `35^2`.  The theorem guarantees a pair for every
hypothetical `k>=5` square product, so (4), with the positivity and gcd
conditions, is an **exact** reduction of the square case.

Writing `z=Y/X`, (4) gives the finite family of curves

```
w^2 = G^(k mod 2) prod_{t != i,j} [(j-t)+(t-i)z^2],           (5)
1<z,  and z^2<j/i if i>0,
G = gcd(j-i,Y^2-X^2) for z=Y/X in lowest positive terms.
```

For odd `k` one must retain this bounded twist and gcd condition; simply
asserting that `prod(t+i)` is a rational square loses the step-dependent
squareclass.  There are at most `sum_h (k-h) tau(h)` triples `(i,j,G)`;
when `k` is even the twist disappears and there are at most `binom(k,2)`
curves.  The roots of the `k-2` displayed quadratics are nonzero and
pairwise disjoint: their squared roots are `(t-j)/(t-i)`.  Consequently
(5) has degree `2(k-2)` and smooth projective genus `k-3`.  Faltings gives
finiteness for each fixed `k>=5`, not emptiness or a uniform bound in `k`.
An independent Sage calculation confirmed the degrees, squarefreeness and
base-curve genera at `k=5,6,8,110`.

At `k=110`, eight disjoint pairs add seven rational-square conditions
`B_v(z)/B_u(z) in Q^2` to (5).  Their squareclasses and that of the full
product are independent: each pair has disjoint branch support and at
least one index remains unpaired.  The resulting geometrically connected
multiquadratic cover has degree `2^8`; all `2(k-2)=216` branch points have
ramification index 2.  Riemann--Hurwitz gives genus
`1+2^7(110-4)=13569`.  If one insists on using a pair of gap at most 72,
it may meet two of the eight pairs; at least six survive, giving seven
pairs including the short one and genus 6785.  These are finite explicit
curve families, not rational-point computations or an assertion that the
large genus makes the curves pointless.

Euler and the eight-factor grouping impose further exact restrictions:
no two equal-kernel pairs can have union a four-term index AP, and no four
can have union a translate/dilate of `{0,3,5,6,9,10,12,15}`.  The
Lean-checked two-squareclasses theorem also requires at least three distinct
kernels on every seven-term index AP.  Under a square-product hypothesis,
the complements of the forbidden four- and eight-term subsets have the same
**nonzero** squareclass as those subsets; they are not automatically square.
The pair and window estimates do not force the forbidden configurations.

## 5. Finite difference exclusion, and why this does not close the problem

Combining the Lean-checked `81`-window bound (not even the sharper (2))
with `Erdos672AuditSmallSteps.cpp` proves the following finite but
unrestricted-in-`n` statement:

> At `k=110`, no primitive positive AP of difference `1<=d<=500` has a
> square product.  The same is true for every even exponent.

The program checks all **40,626,072,635** primitive pairs in the necessary
region `n<=1600d^2-29d-1`.  It uses a prime-power sieve and an exact
sliding XOR for the parity of all 29 primes `<110`.  Every pair has an odd
valuation at one of those primes; there were zero unresolved patterns.
The pair count was independently checked as
`sum_{d<=500}(1600d-29) phi(d)-1`.  A separately implemented SPF-based
sieve gave the same count and zero survivors.  The default run checks
`d<=100`; `500` requires more time and memory.  This is a finite
certificate, not a uniform result in `d` or `k`.

The following boundary and actual examples test the attempted further
implications.

* Let `k=110`, `R=sf(109!)=169343656848598816333026188062305`,
  `a_0=R`, `a_i=sf(i)` for `1<=i<110`.  Their product is a square; there
  are 69 distinct kernels and 27 disjoint equal-kernel pairs.  Exact tests
  show that all 1,962 four-index APs and all 350 translated/dilated
  eight-factor patterns have nonsquare coefficient product, while every
  one of the 954 seven-index APs uses at least three kernels.  For each
  prime independently, choose a sufficiently small `epsilon` in `Q_p` and
  set `n=R epsilon^2`, `d=1-R epsilon^2`.  Then `d` is a unit, and all
  coupled equations `n+id=a_i x_i^2` have nonzero p-adic solutions; at
  infinity, e.g. `n=R,d=R+1` makes all real roots at least 1 and satisfies
  (2).  These are independent local choices, **not** one global integer
  solution.  In particular the model satisfies the kernel support, product
  parity, many pairs, all four/eight tests and real height simultaneously.
  The eight pairs `(1,4),(2,8),(3,12),(5,20),(6,24),(7,28),(10,40),
  (11,44)` also give a rational **boundary** point of the genus-13569
  curve: for the first pair `z=2`, `n=0`, all seven ratios are 4, and
  `w=0`.  Positivity excludes that point.
* There is even an actual primitive AP obeying the sharper height bound,
  a globally equal-kernel pair, all individual fixed-kernel unit equations
  at every prime below 110, and a designated large prime of exponent 2,
  without its full product being square.  Put `s=8*109!`, `m=3 R s^2`,
  `u=192557117`, `x=1+m u`, `y=2x-m`, and
  `n=(4x^2-y^2)/3`, `d=(y^2-x^2)/3`.  Then `n+d=x^2`, `n+4d=y^2`,
  `gcd(n,d)=1`, `4n<9d^2`, and (2) holds.  The program verifies all
  `T_i/a_i` are squares in `Q_p` for `p<110`, that `d` is coprime to
  every such prime, and `v_113(F)=2`; nevertheless `v_127(F)=1`.  Thus a
  designated large prime with the desired exponent, together with these
  fixed-kernel local square tests through any prescribed finite cutoff,
  does not rule out a different large prime with odd exponent.  The example
  is not a counterexample; its `n,d` have 783 and 791 digits respectively.
  The construction generalizes to any finite prime cutoff by including its
  primes in `s` and choosing the two larger primes and `u` by CRT.

The exact unresolved step is therefore global: show that none of the
positive primitive rational/integer systems above exist, uniformly over all
remaining lengths and differences, or exhibit one.  Neither the local
models, Faltings finiteness, nor the verified finite checks settle it.

## Checks and scope

* `python3 Submission/Erdos672DeletionCheck.py`,
  `Erdos672SquareclassesCheck.py`, `Erdos672LocalModels.py`, and
  `Erdos672BoundaryModels.py` all passed.  The first script's non-height
  certificates do not by themselves prove the infinite argument.
* The all-length Lean theorem is
  `Erdos672KernelBounds.height_of_square_product`; its axiom report is
  `[propext, Classical.choice, Quot.sound]`.  The imported grouping theorem
  has the same axiom report.  The 73-window and curve deductions are
  mathematical/computer proofs as described, not additional Lean theorems.
* The full finite d<=500 check was independently run with two different
  prime-parity sieves.  The script also checks its sliding recurrence
  against direct valuations in small examples.
* `Submission/Spec.lean` still has SHA-256
  `3d21bb22f2f2cfaf822d3184dda937a2f9f5cf26bba25ba79ff3596b5d812832`.
