# Erdős 672: a boundary-free cubic twist and a square-local sieve

`Spec.lean` is unchanged.  The unrestricted conjecture is **not** settled,
and no positive integer counterexample is constructed.  In particular,
local points and a positive real point do not by themselves glue to a
positive rational point.

There are two results here:

* The unqualified statement that every everywhere-locally-soluble permitted
  twist has only boundary rational points is **false**, already for `k=4`,
  `ell=3`.  The example has no rational boundary points at all, but has a
  nonboundary rational point in the wrong real chamber.
* In contrast, a finite character sieve proves boundary-only rationality for
  permitted square twists at each of `35<=k<=41`, and hence also for every
  even exponent in those lengths.  A reciprocal-index identity supplies a
  particularly short global elimination of the endpoint profiles.  This
  does not extend the known range of the square case; it is a check on the
  proposed local/geometric method, not a solution for general `k,ell`.

The cubic tuple and its signed point were already recorded in
`Erdos672LocalRigidity.md`.  The additional boundary-ratio proof below makes
explicit that this twist has **no** rational boundary point.  The reciprocal
identity and the square sieve are included because they clarify what *can*
be salvaged in the first untreated lengths for other exponents.  The square
reciprocal obstruction and the signed cubic identity are kernel-checked in
`Erdos672Reciprocal.lean`; the odd obstruction has the no-three-powers
statement as an explicit hypothesis, not an added Lean axiom.

## 1. The counterexample

For prime `p<k` write

\[
 R_\ell(p,j)_i=\begin{cases}
 v_p(|i-j|)\pmod\ell,&i\ne j,\\
 -\sum_{h\ne j}v_p(|h-j|)\pmod\ell,&i=j.
 \end{cases}
\]

Let

\[
 k=4,\qquad \ell=3,\qquad (a_0,a_1,a_2,a_3)=(9,4,1,6).
\]

The coefficients are positive, cubefree, supported on primes `2,3<4`, and
`prod a_i=216=6^3`.  Their rows are exactly

\[
 (v_2(a_i))_i=(0,2,0,1)=R_3(2,1),\qquad
 (v_3(a_i))_i=(2,0,0,1)=R_3(3,0).
\]

The first row has unique anchor `1`, and the second has unique anchor `0`,
so **no common anchor** is possible, even allowing zero rows.  The pairwise
condition `gcd(a_i,a_j) | |i-j|` also holds.

The associated projective curve is the smooth complete intersection

\[
 9X_0^3-8X_1^3+X_2^3=0,\qquad
 4X_1^3-2X_2^3+6X_3^3=0\quad\subset\mathbb P^3.
\]

It has genus 10.  It has the **rational, nonboundary** point

\[
 [X_0:X_1:X_2:X_3]=[1:1:-1:-1],\quad
 (n,d)=(9,-5),\quad (T_0,T_1,T_2,T_3)=(9,4,-1,-6). \tag{1}
\]

All four `X_i` and `d` are nonzero, `gcd(9,5)=1`, and
`T_i=a_i X_i^3`.  Thus (1) gives a primitive nonboundary point over **every**
`Q_p` at once.  If a `p`-adic unit step is desired, it works for every
`p!=5`; at 5 use `n=d=1` and the roots
`(4,2,2,4) mod 5`.  The derivatives `3a_i X_i^2` are all 5-units, so these
roots lift by Hensel, still with `d` and every `X_i` a unit.

At the real place, use `n=d=1` and positive cube roots of

\[
 (1/9,\ 1/2,\ 3,\ 2/3).
\]

All real terms, roots, and the step are positive.  This is a genuine
nonboundary adelic point on the **same fixed twist**, with a positive real
component.  It is not an Erdős counterexample: the rational point (1) has
negative step and negative final terms, while the positive real point is a
separate local choice.

### There are no rational boundary points

Take the boundary to be `d=0` or some `X_j=0`.  If `d=0`, the equations
would make `a_1/a_2=4` a rational cube, which it is not.  If `X_j=0`, then
`d!=0`, all other coordinates are nonzero, and the numbers
`a_i/(i-j)`, `i!=j`, must have the same rational cube class.  The following
ratios of two such numbers contradict this:

| zero coordinate `j` | chosen `(i,h)` | `(a_i/(i-j))/(a_h/(h-j))` |
|---:|:---:|---:|
| 0 | `(1,3)` | `2` |
| 1 | `(0,2)` | `-9` |
| 2 | `(0,1)` | `9/8` |
| 3 | `(0,1)` | `3/2` |

Each displayed ratio has a 2- or 3-valuation not divisible by 3.  Hence this
particular twist is everywhere locally soluble, is genuinely mixed-anchor,
has **no** rational boundary point, and nevertheless has the nonboundary
rational point (1).  It decisively rules out both universal boundary-only
rationality and universal local-to-common-anchor rigidity.  It does **not**
refute a suitably restricted theorem about positive rational points or the
remaining ranges of `Spec.lean`.

## 2. A reciprocal-index obstruction for full boundary profiles

Suppose every row is the **complete** boundary row `R_ell(p,j)` for the same
anchor `j` (not merely either that row or zero), and all coefficients are
`ell`-power-free and supported on `p<k`.  For any nonzero offset `r` with
`j+r` in range, `a_{j+r}` is exactly the `ell`-power-free kernel of `|r|`.
Thus there are rational `y_r` for which

\[
 \frac{T_{j+r}}{|r|}=y_r^\ell
       =\frac{T_j}{|r|}+\operatorname{sgn}(r)d.                 \tag{2}
\]

On either side of the anchor choose offsets of one sign.  The reciprocal
offsets

\[
 (6,3,2)\quad\text{and}\quad(12,6,4,3)
\]

have reciprocals `(1,2,3)/6` and `(1,2,3,4)/12`.  Consequently, when the
terms are positive, (2) makes respectively three `ell`th powers and four
`ell`th powers in a nonconstant AP, with common difference `T_j/6` or
`T_j/12`.

* If `ell` has an odd prime divisor, the three offsets contradict the
  Darmon--Merel theorem on three nonconstant positive odd-prime powers in AP.
* If `ell` is even, the four offsets contradict Fermat's theorem on four
  nonconstant rational squares in AP.

In particular, for the endpoint profile `j=0`, these are available already
at `k>=7` in the first case and `k>=13` in the second; reflection handles
`j=k-1`.  For **every** anchor they are available at `k>=13` and `k>=25`,
respectively, since one side has length at least 6 or 12.  These bounds
concern complete boundary rows; if some primes have zero rows instead, the
identity `a_{j+r}=ell-free(|r|)` need not hold.  This distinction is
important.  For squares, the mirror argument from `Erdos672LongGrouping.md`
also handles anchors at distance at least 3 from both endpoints, yielding
`k>=15` for all complete boundary rows.

For the square endpoint profile there is a slightly stronger conclusion:
all rational points are actually boundary.  Indeed, with anchor `0`, the
four values in (2) are rational squares in AP with step `n/12`, so Fermat
forces `n=0`, equivalently `X_0=0`.  Reflection forces `X_{k-1}=0` for the
other endpoint.  If all rows are zero then all `a_i=1`, and four rational
squares in AP force `d=0`.

## 3. A complete square-character sieve for `35<=k<=41`

Let `ell=2`, take any squarefree `a_i` supported on `p<k`, and allow at
each prime either the zero row or one of the `R_2(p,j)` rows.  The row sum
is zero, so `prod a_i` is a square.  We find exactly three profiles that
can have points over all completions: the zero array and the two complete
endpoint arrays `R_2(p,0)` and `R_2(p,k-1)` at every `p<k`.

The **necessary** local test at a prime `Q>=k` is as follows.  The `a_i`
are `Q`-units.  Scale a local projective point so all `X_i` are integral and
one is a unit; then `n,d` are integral and not both divisible by `Q`.  If
`Q` does not divide `d`, put `t=n/d mod Q`.  With quadratic character
`chi_Q`, there is one common sign `c` such that

\[
 \chi_Q(a_i)=c\,\chi_Q(t+i)\quad\text{whenever }t+i\ne0.     \tag{3}
\]

At most one index is omitted.  If `Q|d`, all `chi_Q(a_i)` are equal; call
this `t=infinity`.  The choices of `t` at different primes are independent.
The sieve includes both completions of the omitted character, so it cannot
accidentally discard a point reducing to a branch point.

The exact exhaustive computation gives the table below.  "Visible matches"
counts the first-field row choices after omitting primes that are quadratic
residues in that field; "hidden" is the number of options for the omitted
primes.  "Mixed" means that no index can serve as a common anchor, even
allowing zero rows.  All three-field survivors are the **actual full row
arrays** described above, not just their character images.

| `k` | fields | first visible | hidden extensions each | first two fields | mixed among those | all three |
|---:|:---:|---:|---:|---:|---:|---:|
| 35 | 37,41,43 | 1028 | 23760 | 56 | 20 | 3 |
| 36 | 37,41,43 | 1060 | 17024 | 60 | 23 | 3 |
| 37 | 37,41,43 | 790 | 17472 | 56 | 18 | 3 |
| 38 | 41,43,47 | 110 | 200448 | 384 | 339 | 3 |
| 39 | 41,43,47 | 106 | 341496 | 459 | 410 | 3 |
| 40 | 41,43,47 | 98 | 498960 | 540 | 487 | 3 |
| 41 | 41,43,47 | 88 | 950950 | 627 | 570 | 3 |

The Python and C++ programs below exhaust the choices with **different**
meet-in-the-middle splits; both directly recheck every two-field survivor
using the Legendre symbols, including all index-zero and infinity cases.
The finite computation is not a Lean proof.  It is nevertheless an exact
certificate, not a sampling or a floating-point calculation.

All three surviving square profiles really are everywhere locally soluble
with all `X_i` nonzero and a positive real component:

* For the zero profile, use `n=1,d=p^3` over `Q_p`.  Every `1+i p^3` is a
  p-adic square, even for `p=2`, and `n,d` are primitive.
* For the endpoint profile let `A=sf((k-1)!)`, `a_0=A`, and
  `a_i=sf(i)` for `i>0`.  Put `nu=max_{1<=i<k} v_p(i)`,
  `epsilon=p^(nu+3)`, `n=A epsilon^2`, `d=1`.  Writing
  `i/a_i=b_i^2`, the other equations have roots because
  \[
     \frac{n+i}{a_i}=b_i^2\left(1+\frac{A\epsilon^2}{i}\right),
  \]
  and the second factor lies in `1+p^3 Z_p`.  It is a square, including
  at 2.  Reflect indices for the other endpoint.
* At the real place, take `n=d=1` and positive roots in each case.

Together with Section 2 this proves that, for `35<=k<=41`, every
permitted **everywhere-locally-soluble square twist** has only rational
boundary points, and no positive nonboundary rational point.

The same boundary-only conclusion holds for every even `ell` in these
lengths.  Replace `a_i` by its squarefree part `b_i` and write
`a_i=b_i s_i^2`; the map `X_i -> s_i X_i^(ell/2)` carries local and global
points of the original curve to the square curve.  Its rows are the
original rows reduced modulo 2, so the square sieve applies.  A nonboundary
point would map to a nonboundary point.  This assertion does not claim that
all lifts of the three square profiles are locally soluble for exponent
`ell`; it uses only a necessary projection.

## 4. Two auxiliary primes do not settle the square case at `k=110`

The preceding finite sieve must not be extrapolated from `k<=41` without
new work.  At the first unresolved square length `k=110`, take the two
nonzero rows

\[
 R_2(2,107),\qquad R_2(11,10),
\]

and take every other row to be zero.  The 2-row has unique anchor `107`;
the 11-row has anchors `10,21,32,...,109`.  Thus this is a mixed array.
The corresponding squarefree coefficients satisfy

\[
 \prod_i a_i=(2^{19}11^5)^2=84437106688^2,
 \qquad a_0=1,\quad a_1=2.
\]

Both `2` and `11` are squares modulo **each** of `113` and `127`.  Hence all
`a_i` are squares at these primes, and `n=1,d=Q^3` gives nonboundary
primitive local solutions of all individual equations at `Q=113,127`.
This explicit mixed profile therefore defeats those two complete auxiliary
field tests, including unit conditions.

It is **not** an everywhere-local twist.  At 3 all coefficients are units.
If a primitive 3-adic solution had `3` not dividing `d`, two terms with
indices differing by 3 would both be divisible by 3, and at least one would
have valuation exactly 1, impossible for `a_i X_i^2`.  Thus `3|d` and `n`
is a unit; the equations at indices 0 and 1 would then require both `n` and
`n/2` to be squares modulo 3, impossible.  The profile also fails the
necessary `Q=131` character test.  It shows precisely why passing a few
auxiliary primes cannot be confused with all-place solubility.

## 5. Why large finite primes do not provide a uniform rigidity proof

For any fixed `k,ell` and nonzero coefficients, at a good prime
`Q>k`, `Q` not dividing `ell*prod a_i`, the complete-intersection curve is
smooth and geometrically integral.  Its degree and genus are

\[
 \deg C=\ell^{k-2},\qquad
 g=1+\frac{\ell^{k-2}}2\bigl((\ell-1)k-2\ell\bigr).
\]

For smoothness, the `a_i X_i^ell` form an AP, so at most one coordinate
vanishes; a Jacobian relation would have to be supported there and have
coefficient sum zero, hence is trivial.  For geometric integrality, on
`X_0=1` the `ell`th roots of the functions `1+i t` have distinct simple
zeros in the algebraically closed `t`-line, and are independent modulo
`ell`th powers.  This Kummer chart is integral; its complement `X_0=0` is
finite.  Adjunction then gives the genus above.

The possible points with some `X_i=0` number at most
`k ell^(k-2)` geometrically, and those with `d=0` at most `ell^(k-1)`.
Put `B=(k+ell)ell^(k-2)`.  Hasse--Weil therefore gives a nonboundary
`F_Q`-point, hence a `Q`-adic point by Hensel, whenever

\[
 Q+1-2g\sqrt Q>B;
\]

in particular `Q>(2g+B)^2` suffices.  At such a point, `d` and every
`X_i` can be chosen `Q`-adic units.  Thus, for each fixed twist, all
sufficiently large good primes are automatically soluble: a proof of a
uniform common-anchor theorem must exploit the bounded-prime window and
cannot follow merely from arbitrarily many large auxiliary primes.  This
standard Hasse--Weil input is mathematical, not something inferred by
checking finitely many fields.  See also `Erdos672UniformOddSieve.md` for a
sharper character-sum cutoff.

## Reproduction

```
lake env lean Submission/Erdos672Reciprocal.lean
python3 Submission/Erdos672GeometryCheck.py --all
for k in 35 36 37 38 39 40 41; do
  c++ -O3 -std=c++17 -DTEST_K=$k Submission/Erdos672GeometrySquareSieve.cpp -o /tmp/e672geometry
  /tmp/e672geometry
done
sage Submission/Erdos672LocalRigidityAudit.sage
sha256sum Submission/Spec.lean
```

The Sage audit independently verifies that the `k=4,ell=3` curve is smooth,
degree 9, and genus 10, and checks the listed finite reductions.  The hash
of `Spec.lean` remains
`3d21bb22f2f2cfaf822d3184dda937a2f9f5cf26bba25ba79ff3596b5d812832`.
