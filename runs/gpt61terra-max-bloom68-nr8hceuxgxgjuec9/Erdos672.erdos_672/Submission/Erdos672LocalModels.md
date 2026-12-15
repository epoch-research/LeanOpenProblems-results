# Erdős 672: kernel reductions and local countermodels

This is unrestricted mathematics, **not** a resolution of the conjecture and
not a proof of either sorry in `Spec.lean`.  Write

\[
 T_i=n+id,\qquad F_k(n,d)=\prod_{i=0}^{k-1}T_i,
 \qquad n,d>0,\quad (n,d)=1.
\]

The conjecture says that `F_k(n,d)` is never an `l`th power when `k>=4`,
`l>1`.  It suffices to consider prime `l`.  The known range `k<=34` is not
extended here.

## What the product-power assumption really gives

Write `T_i=a_i x_i^l`, with `a_i` l-power-free.  If `F_k` is an lth
power, then

1. every prime factor of every `a_i` is less than `k`;
2. the product of all `a_i` is an lth power;
3. `gcd(a_i,a_j) | |i-j|` for `i != j`;
4. the exponent vector of a subproduct is the sum of the corresponding
   exponent vectors of the `a_i`, modulo `l`.

Indeed, a prime at least `k` divides at most one term, because no prime
factor of a term divides `d`, and a common prime divisor of two terms divides
their index difference.  Thus such a prime has exponent divisible by `l` in
its unique term.  These conditions do **not** by themselves impose that the
numbers `a_i x_i^l` form an AP.

A slightly stronger necessary condition is useful.  Put
`M_i=i! (k-1-i)!`.  If `r=v_p(a_i)>0`, then

\[
  \min(r,l-r)\le v_p(M_i).                                    \tag{1}
\]

For the proof, let `e_j=v_p(T_j)`.  The total is divisible by `l`, so
`sum_{j!=i} e_j >= l-r`.  Also
`v_p(j-i) >= min(e_i,e_j)`, giving
`v_p(M_i) >= sum_{j!=i} min(e_i,e_j) >= min(r,l-r)`.  In particular, for
squares, `a_i | M_i`.  For any `l`, `a_i | M_i^(l-1)`.  If
`p>(k-1)/2` and two terms carry nonzero p-kernels, their exponents modulo
`l` are `1` and `l-1`: there are only two p-divisible terms and their
difference has p-valuation exactly one.

A homogeneous-kernel AP is also useful: if three positions in AP have the
same `a_i`, the corresponding `x_i^l` form an AP.  For odd prime `l`, this is
forbidden by the theorem on three powers in AP; for `l=2`, four equal kernels
would give four squares in AP.  The countermodels below rule out deriving such
an AP solely from the valuation constraints above.

## A stronger countermodel, including all individual local unit equations

There is a particularly simple boundary construction that survives *all*
p-adic local conditions on the individual fixed-kernel equations.  Write
`sf(t)` for the squarefree kernel.  For `k>=4` set

\[
 a_0=\operatorname{sf}((k-1)!),\qquad a_i=\operatorname{sf}(i)\ (1\le i<k),
\]

and put `R=a_0`.  Then `prod a_i` is a square.  At the rational boundary
`n=0,d=1`, the equations `n+id=a_i x_i^2` hold with `x_0=0` and
`x_i=sqrt(i/a_i)`, but the first term is zero and is not allowed.

There are local solutions arbitrarily close to this point with **all terms
nonzero** and `(n,d)` locally primitive.  Explicitly, for any prime `p`, let
`nu=max_{1<=i<k} v_p(i)` and take `epsilon_p=p^(nu+3)`,

\[
 n_p=R\epsilon_p^2,\qquad d_p=1-R\epsilon_p^2.
\]

Here `d_p` is a p-adic unit.  For `i>=1`, set
`b_i=sqrt(i/a_i)`, an integer, and observe

\[
 \frac{n_p+i d_p}{a_i}
 =b_i^2\left(1-\frac{(i-1)R}{i}\epsilon_p^2\right).
\]

The parenthesized factor is in `1+p^6 Z_p` and is a p-adic square
(including at 2); choose `x_{i,p}` accordingly, and `x_{0,p}=epsilon_p`.
All the `x_{i,p}` are nonzero.  The product is a nonzero square in every
`Q_p`.  At the real place choose `epsilon=1/(2R)`; then both `n,d` are
positive, as are all the square-root arguments.  Hence this is a genuine
adelic point with the **same** integer coefficients `a_i` at all places,
not merely independent valuation rows.  It does not give a common rational
or integer solution with `n,d>0`.

For `k=6` the coefficient tuple is `[30,1,2,3,1,5]`.  The full product
of coefficients is `30^2`, but its five proper AP subproducts of length at
least four are `180,6,30,180,30`, none a square.  These nonsquare classes
remain obstructed at 2 or 5 in the adelic point.  No three coefficients are
equal, so there is no 4-term equal-kernel AP or four individual squares.
Thus even full local solubility of the fixed-kernel equations does not force
an induction subproduct or a forbidden AP of powers.

For `k=35`, `R=64822395=3*5*11*19*23*29*31`.  The exact finite checker
`Erdos672BoundaryModels.py` verifies that among the 1,089 proper index APs
of length at least four, the **only** square coefficient product comes from
indices `10,15,20,25,30`, with product `22500=150^2`; no four coefficients
at AP indices are equal.  The only possible square terms have indices
`1,4,9,16,25`, with no four in AP.

There is an essential coprimality trap in the exceptional five-term AP.  If
an original primitive `(n,d)` existed, a subprogression with index start
`a` and step `h` would have common gcd

\[
 \gcd(n+ad,hd)=\gcd(n+ad,h)\mid h.
\]

At the selected 5-adic point, the exceptional subprogression has gcd exactly
5: its 5-adic term valuations are `1,1,1,2,1`, and its step is `5d`.
After dividing by 5, the product has 5-adic valuation `6-5=1` and is not a
square.  At the boundary the same phenomenon is the actual identity

\[
 10\cdot15\cdot20\cdot25\cdot30=1500^2,\qquad
 2\cdot3\cdot4\cdot5\cdot6=720.
\]

Thus the sole smaller square product in this `k=35` full fixed-kernel local
model **cannot** give a primitive square-product counterexample at length
5.  More generally, dividing a length-`m` subprogression by its gcd `g`
changes the product by `g^m`; it preserves an lth power automatically only
when `l|m` (or under an extra condition on `g`).  This point matters for any
induction on length.

### The same full-unit obstruction for cubes at k=35

There is an analogous, still stronger `k=35, l=3` model.  Let `c_i` for
`i>=1` be the cube-free kernel of `i`; choose the cube-free number

\[
 c_0=R_3=\prod_{p<35}p^{-v_p(34!)\bmod 3}
 =83568116793575050,
\]

where each exponent is the representative in `{0,1,2}`.  Then
`prod c_i = 60649492215312000^3`.  The checker verifies that **none** of the
1,378 proper index APs of length at least three has a cube product of these
coefficients.  Thus there is neither a smaller cube-product AP nor a
three-term AP of equal cube kernels.  The only unit kernels occur at indices
`1,8,27`, which are not in AP.

This is again an adelic solution of the *full equations* `n+id=c_i x_i^3`.
At a prime `p` put `nu=max_{1<=i<=34}v_p(i)`, choose the even integer
`M=2*(nu+v_p(6)+3)`, set `epsilon=p^M`, `n=R_3 epsilon^3`,
`d=1-n`, and let `b_i^3=i/c_i`.  Then

\[
 \frac{n+id}{c_i}=b_i^3\left(1-\frac{(i-1)R_3}{i}\epsilon^3\right).
\]

The parenthesized factor is a sixth power in `Q_p` by Hensel: its difference
from 1 has valuation greater than `2 v_p(6)`.  Hence the `x_i` exist, are
nonzero, and `d` is a unit.  At the real place take epsilon small and
positive.  The product is a cube in every local field.  Because `M` is even,
`epsilon` is a p-adic square; the exact local squareclasses of the terms are
`[442,sf(1),...,sf(34)]`, since `sf(R_3)=442`.  The checker shows their only
proper square-product AP of length at least four is again indices
`10,15,20,25,30`.  At `p=5` this subprogression has forced gcd 5, and its
normalized product has odd 5-adic valuation.  Consequently this one model
simultaneously blocks the proposed cube reduction, the usable primitive
square reduction, and the three-powers-in-AP route, even allowing all local
unit equations.  It is **not** a global counterexample: the local choices
of epsilon and roots need not be a common rational choice.

## A minimal example with actual positive terms

Take `k=5`, `d=1`, `n=212274`.  For `p=2,3,5` the term valuations are
respectively

```
2:  1 0 2 0 1
3:  3 0 0 1 0
5:  0 2 0 0 0
```

The full product is a square in each of `Q_2`, `Q_3`, and `Q_5`: its
2-adic unit after division by `2^4` is 1 mod 8; its 3-adic unit after
`3^4` is 1 mod 3; and its 5-adic unit after `5^2` is 4 mod 5.  The
small-prime squarefree kernels are `[6,1,1,3,2]`; their product is 36.
Both proper four-term subprogressions have 2-adic product valuation 3,
so neither product is a square.  There are not even three equal kernels.

This is **not** a perfect-square product: 7 divides `n+1` exactly once,
and no other term.  It illustrates how ignoring the large-prime condition
would be a serious error.

### A local model for every exponent, including individual-power APs

For every integer `l>=2` there are independent p-adic starting values
`z_p` such that

\[
 F_5(z_p,1)=p^{2l}\quad\text{in }\mathbb Z_p
\]

for every prime `p`.  Thus the full local product is both a square and an
lth power at every prime.  The valuation patterns can be chosen as follows:

```
              index 0   1      2      3   4
p = 2              1   0   2l-2      0   1
p = 3           2l-1   0      0      1   0
p >= 5            2l   0      0      0   0
```

The formal l-free kernels are therefore

\[
 [\,2\cdot3^{l-1},\ 1,\ 2^{l-2},\ 3,\ 2\,].
\]

At most two of these five kernels coincide.  The two proper four-term
subprogressions both have 2-adic product valuation `2l-1`, so neither is a
square or lth power.  Thus there is no four-term AP of individual lth
powers and, more strongly, no three-term AP of equal l-free kernels in this
model.

The construction is elementary.  For `p=2`, choose distinguished index
`r=2` and `e=2l-2`; for `p=3`, choose `r=0`, `e=2l-1`; for `p>=5`,
choose `r=0`, `e=2l`.  Let `v_j=v_p(j-r)` for `j!=r`, and write
`z=-r+p^e u`.  Then

\[
 F_5(z,1)=p^{e+\sum v_j}\,H(u),\quad
 H(u)=u\prod_{j\ne r}\left((j-r)/p^{v_j}+p^{e-v_j}u\right).
\]

Here `e+sum(v_j)=2l` and `e>max(v_j)`.  Modulo `p`, `H(u)=A u`
with `A` a unit.  Hensel's lemma solves `H(u)=1`, with `u` a p-adic
unit, giving exactly the stated valuations and product.  There is also a
positive real local solution.  The `z_p` are allowed to differ with `p`;
this is not a common positive integer `n`.

## A square/cube model already beyond the known k range

There is a stronger exact certificate at `k=35`, `d=1`.  Let

```
N = 371573161816091176229378128320735345825789452387372027201091103419109352.
```

For every prime `p<35`, the actual product `F_35(N,1)` is a sixth power
in `Q_p`, not merely of valuation divisible by six.  Define `A_i` and
`B_i` by retaining the valuations of `N+i` at `p<35` modulo 3 and 2,
respectively.  Exact values and a completely independent finite check are in
`Erdos672LocalModels.py`, using only Python's standard library.  The check
proves:

* `prod A_i = 6746328388800^3` and
  `prod B_i = 101194925832000^2`;
* all 1,378 proper arithmetic subprogressions of lengths at least 3 have
  non-cube `A`-product;
* all 1,089 proper arithmetic subprogressions of lengths at least 4 have
  non-square `B`-product;
* in particular, there is no 3-term AP of equal `A_i`, and no 4-term AP of
  equal `B_i`; the indices with `A_i=1` are only
  `[5,9,15,23,24,29,32]` and contain no 3-term AP;
* the usual pairwise kernel gcd divisibility holds, since these kernels come
  from the actual progression `N,N+1,...,N+34`.

Again this is **not** a counterexample: `v_37(F_35(N,1))=1`, at index 23.
What it rules out is the proposed inference from the small-prime valuation
structure, even including local realizability as a genuine AP and local
sixth-power solubility for every prime below the length.

In fact these rows give a finite-support **integer valuation model**.  Define
`m_i=prod_{p<35} p^v_p(N+i)`.  These are positive integers, generally not in
AP, and the script verifies the exact identity

\[
 \prod_{i=0}^{34}m_i=1732842634723200^6,
 \qquad \gcd(m_i,m_j)\mid |i-j|.
\]

Their cube/square kernels are exactly the displayed `A_i`/`B_i`, so they have
none of the smaller perfect-power subproducts or equally-kernelled APs above.
Moreover, for **every** prime their entire valuation row is realized by a
primitive p-adic AP whose full product is a sixth power: use `(N,1)` at
`p<35`, and `(1,p)` at `p>=37`.  In the latter case every term is 1 mod p
and the product is a p-adic sixth power by Hensel.  This avoids hiding an
infinite prime support in the valuation model.  The different local pairs
need not come from one global `(n,d)`, and equality of the valuations of the
individual terms is not equality of their p-adic unit classes.

One can extend the local sixth-power solubility to **any finite set of
primes**, without changing the above kernel certificate.  Keep `n` in a
sufficiently small p-adic neighborhood of `N` for all `p<35`.  For each
additional prime `p>=37`, impose

\[
 n\equiv p^6(34!)^{-1}\pmod {p^7}.
\]

All factors except the first are then p-adic units, the product has valuation
6, and its unit is 1 mod p; since `p` does not divide 6, it is a sixth power
in `Q_p`.  CRT gives a positive integer `n` satisfying all these conditions.
Thus no finite selection of tests of local *product* powers plus the listed
valuation/kernel implications can force the two proposed reductions.
Equivalently one can take independent p-adic starts for all primes, with a
positive real start: the full product is locally a sixth power everywhere,
while the exhibited small primes rule out every smaller square/cube product.
There need not be a single diagonal integer start and root.

### Important limit of the countermodel: local unit equations

The fixed integer kernels in a genuine global solution satisfy more than
valuation data: all equations `T_i=a_i x_i^l` must hold **simultaneously**,
including local unit square/cube classes.  The above 35-term kernel patterns
actually fail these stronger equations, so they are not claimed to be local
points on the full fixed-kernel twists:

* The square pattern starts `(14,57,2)`.  If
  `n=14u^2, n+d=57v^2, n+2d=2w^2` with `(n,d)=1`, then `3` does not
  divide `d`, and reduction mod 3 gives both `u^2=d` and `w^2=2d`.
  This would make both a nonzero number and its negative squares mod 3,
  impossible.
* The cube pattern starts `(7,247,2)`.  If
  `n=7u^3, n+d=247v^3, n+2d=2w^3` primitively, then mod 7, `d=w^3` and
  `v^3=4d`.  But 4 is not a cube mod 7.

Thus a proof using these extra coupled local unit conditions, or the global
simultaneous equations, is **not** excluded by our countermodels.  The exact
point of failure is the inference from local product powers/valuation rows to
existence of one globally consistent progression and power factors.

## An unconditional finiteness reduction (not emptiness)

For every fixed `k>=5` and `l>=2`, there are only finitely many primitive
positive pairs `(n,d)` whose length-`k` product is an lth power.  The same
statement holds for `k=4`, `l>=3`.

Proof: the first five l-free kernels `a_0,...,a_4` have support among the
finitely many primes below `k` and exponents in `[0,l-1]`, so only finitely
many coefficient tuples occur.  For each tuple the projective coordinates
`[x_0:...:x_4]` lie on

\[
 a_iX_i^l-2a_{i+1}X_{i+1}^l+a_{i+2}X_{i+2}^l=0
 \quad(i=0,1,2)\subset\mathbb P^4.
\]

This is a smooth complete intersection curve.  To see smoothness, over an
algebraic closure the five `a_i X_i^l` form an AP, so at most one is zero.
A linear dependence of the three gradients would give a nonzero vector
supported only on the zero coordinates and having coefficient sum zero,
which is impossible.  The complete intersection is geometrically connected,
and adjunction gives degree `l^3` and genus

\[
 g=1+\frac{l^3(3l-5)}2\ge5.
\]

Faltings gives finitely many rational points for each coefficient tuple.  A
point determines the ratio `n:d`, and the positive coprime pair with that
ratio is unique.  For `k=4`, the two diagonal degree-`l` equations in
`P^3` form a smooth complete-intersection curve of genus
`1+l^2(l-2)`, at least 10 for `l>=3`, giving the same conclusion.
This argument is ineffective as an emptiness proof, depends on fixed `k,l`,
and does not control the union over all exponents or lengths.
