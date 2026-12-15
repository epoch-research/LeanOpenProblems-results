# Erdős 672: further global groupings and their limits

This is **not** a proof or disproof of the unrestricted statement, and it does
not fill either placeholder in `Spec.lean`.  The declaration `erdos_672`
asserts the existence of a counterexample; its `.disproof` is the universal
nonexistence conjecture.  No counterexample was found.  This note proves two
new global group reductions, eliminates several previously displayed
all-places boundary systems as possible *positive rational* counterexamples,
and gives stronger, explicitly checked barriers to extending the reductions
by support/counting alone.  No novelty relative to the literature is claimed.

Write

\[
 T_i=n+id>0,\qquad F_k=\prod_{i=0}^{k-1}T_i,\qquad (n,d)=1.
\]

The grouping statements below do not need the coprimality or the hypothesis
that `F_k` is a power.  The Lean file

```
lake env lean Submission/Erdos672PairGrouping.lean
```

checks the square-case grouping, the rational boundary exclusion, the
coefficient-sensitive spacing inequality, and the algebraic odd-power
reduction.  The odd-power *nonexistence theorem* is an explicit hypothesis in
Lean, not a new axiom or an unnoticed use of a specification placeholder.  The
finite certificates use only Python's standard library:

```
python3 Submission/Erdos672PairGroupingCheck.py
python3 Submission/Erdos672TwoAnchorsCheck.py
python3 Submission/Erdos672TwoAnchorsIndependent.py
```

## 1. A new eight-index global obstruction

The four products

\[
\begin{array}{ll}
P_0=T_{28}T_{36},&P_1=T_{21}T_{48},\\
P_2=T_{18}T_{56},&P_3=T_{16}T_{63}
\end{array}
\]

are a strictly increasing AP with common difference `5nd`.  Indeed the
products of each pair of indices are all 1008 and the pair sums are
`64,69,74,79`.  By Euler's four-factor square-product theorem, already
proved in `ConcordantDescent.lean`,

\[
\boxed{\prod_{i\in\{16,18,21,28,36,48,56,63\}} T_i
       \text{ is not a square}.} \tag{1}
\]

This also holds for every translated/dilated index set
`{a+hi : i in the displayed set}`, with `a>=0`, `h>0`.  It is different
from the width-15 pattern `{0,3,5,6,9,10,12,15}`: the new set has span 47.
When a putative full product is square, the *complement* of (1) has the same
nonzero squareclass as (1); it need not be square.

The original positive start matters.  If the new pattern is shifted left
by 16, it becomes `{0,2,5,12,20,32,40,47}`; the common difference of its
four grouped products is `5d(x-16d)` when its first term is `x`.  At
`x=16d` it vanishes, and at `d=1` the eight selected terms have product
`1008^4`, a square.  Thus it would be false to assert the shifted pattern
is universally nonsquare without the extra condition.  The Lean theorem
uses the unshifted pattern, for which `n>0` gives the needed strictness.

### A concrete previously open boundary system is globally excluded

For any `ell>=2`, let `a_i` be the `ell`-power-free part of `i`, so that
`i=a_i b_i^ell`.  If rational numbers satisfied

\[
 n+id=a_i x_i^\ell,\qquad n,d>0,
\]

then `n+id=i (x_i/b_i)^ell`.  If `ell` is even, the four products above
are 1008 times four rational squares in a nonconstant AP.  Fermat's
four-squares theorem gives a contradiction.  **Therefore, for every even
exponent and every `k>=64`, the entire fixed boundary-coefficient system
from `Erdos672LocalModels.md` has no positive rational solution.**  This
conclusion is independent of `a_0`, the full-product condition, or gcd.

In particular, the `k=110` boundary tuple of `Erdos672Audit.md` is *not* an
unresolved candidate.  Its coefficients on the eight displayed indices are

```
indices:       16 18 21 28 36 48 56 63
coefficients:   1  2 21  7  1  3 14  7
```

whose product is `294^2`.  It passed all 350 translates/dilates of the
*earlier* width-15 test, as stated in that note, but fails (1).  It still has
the claimed independently chosen local points and real point: the new
argument is a genuine global obstruction, not a claim that those local
points were invalid.

The coefficient-free square result and its version for coefficients
`i=a_i b_i^2` are Lean theorems
`no_positive_rational_square_boundary_pattern` and
`no_positive_rational_squarefree_coefficient_pattern`.

## 2. An odd-power obstruction on only five indices

For every positive `n,d`,

\[
 Q_0=T_{12}^2,\qquad Q_1=T_9T_{16},\qquad Q_2=T_8T_{18}
\]

form an AP with **common difference `nd>0`**, because all three products of
indices are 144 and the sums of the indices are `24,25,26`.  Let
`[u]` denote the `ell`-power class of a positive rational `u`.  If a prime
`ell>=3` is odd, the theorem of Darmon--Merel on three powers in AP implies

\[
\boxed{2[T_{12}],\ [T_9]+[T_{16}],\ [T_8]+[T_{18}]
\text{ cannot all be equal}.} \tag{2}
\]

For a composite odd exponent, pass to any odd prime divisor, so (2) remains
valid.  It also holds after any nonnegative translation and positive
dilation of all five indices.  More generally, any three grouped products
in a nonconstant positive AP cannot all lie in a common `ell`-power class.
The proof is simply to divide their common class and apply the three-powers
theorem to the positive rational roots.

Taking `a_i` to be the `ell`-free part of `i` and using
`n+id=i z_i^ell`, the three grouped products are

\[
 144(z_{12}^2)^\ell,\qquad
 144(z_9z_{16})^\ell,\qquad
 144(z_8z_{18})^\ell.
\]

Consequently **for every odd `ell>=3` and every `k>=19`, no positive
rational point exists on this fixed boundary-coefficient system**, regardless
of `a_0` or product/coprimality conditions.  In particular this resolves the
specific `k=35, ell=7` system with `[R_7,1,2,...,34]` highlighted in
`Erdos672Deletion.md`, and the `ell=5` and `ell=3` boundary systems in the
other notes.  At exponent 3 the `ell`-free coefficients at indices 8 and 16
are 1 and 2, respectively; the root rescaling above accounts for this.
These systems remain soluble over every completion separately, but have no
positive rational point by (2).  This is stronger than merely observing that
the local choices need not glue.

Lean verifies the five-index algebra and the coefficient rescaling as
`five_indices_force_three_power_ap` and
`coefficient_pattern_forces_three_power_ap`.  It also proves
`five_groups_not_one_power_class` with the no-three-powers property as an
**explicit argument**.  The use of the published Darmon--Merel theorem in
the preceding mathematical consequence is not represented as a Lean proof.
For squares, three nonconstant squares in AP do exist, so (2) is not a
square obstruction.

For comparison, the computer certificate exhausts positive integer pair
indices (allowing a diagonal pair).  The least possible maximum index for
three equal-index-product pairs with AP pair sums is 18; a disjoint example
is `(9,10),(6,15),(5,18)`, each with product 90 and sums `19,21,23`.  The
five-index example above is the other minimum.  For four such pairs the
minimum maximum index is 63, achieved by the pairs in Section 1.  This is a
finite minimality statement about this particular kind of grouping, not
about all possible polynomial or nonpolynomial constructions.

### Eliminating the one-anchor gap branch

The grouping also resolves the *entire* one-anchor endpoint branch from
Section 2 of `Erdos672Deletion.md`, not only its explicit boundary example.
Here is a precise global consequence.

**One-anchor theorem.**  Let `ell>=3` have an odd prime divisor, `k>=19`,
`n,d>0`, and `(n,d)=1`.  Suppose `F_k` is an `ell`th power and there is
one index `j` that simultaneously maximizes `v_p(T_i)` over all `i<k` for
every prime `p<k`.  Then

\[
 \boxed{\ell^\ell n^{\ell-1}<((k-1)d)^\ell.}                 \tag{2a}
\]

Thus the large-height region (8) of the deletion note is excluded in this
branch.  The same conclusion holds for **every even** `ell>=2` when
`k>=64`, by the four-square grouping (1), without invoking Darmon--Merel.
This is a mathematical theorem; the deletion/counting part is not
formalized in the new Lean file.

*Proof.* Suppose the displayed strict inequality failed.  Write
`T_i=a_i x_i^ell` with positive `ell`-power-free integer coefficients.
The power-product assumption and primitivity show that every prime in an
`a_i` is `<k`: a larger prime can divide at most one term, hence its
exponent in that term is a multiple of `ell`.  If `a_i=a_r=a` for `i<r`,
then the roots strictly increase and

\[
 (r-i)d=a(x_r^\ell-x_i^\ell)>\ell a x_i^{\ell-1},
\]

which implies `ell^ell n^(ell-1)<((k-1)d)^ell`.  Therefore all `a_i` are
distinct.  For each `i!=j` and each prime `p|a_i`, the maximality at `j`
gives `p^v_p(T_i)|(T_i-T_j)=(i-j)d`; since `p` cannot divide `d`, the
full `p`-part of `a_i` divides `|i-j|`.  Hence

\[
 a_i\mid |i-j|\quad(i\ne j).
\]

The `k-1` surviving coefficients are distinct positive integers, so their
product is at least `(k-1)!`.  Their product also divides
`j! (k-1-j)!`, which is at most `(k-1)!`.  Equality follows throughout:
`j` is an endpoint, and every survivor coefficient equals its distance to
that endpoint.  If `j=0`, the five indices in (2) now give three positive
`ell`th powers in a nonconstant AP, impossible by the three-powers theorem
for an odd prime divisor of `ell`.  If `j=k-1`, reverse the progression;
its base is the positive last term and its step is `-d`, so the same three
grouped powers form a strictly *decreasing* AP.  Reversing their order
again gives the contradiction.  For even `ell` and `k>=64`, the four
index-product pairs in Section 1 instead give four rational squares in a
nonconstant AP, in either direction.  QED.

The Lean lemmas `five_groups_not_one_power_class_either_direction` and
`no_nonzero_rational_square_boundary_pattern` check the direction-sensitive
grouping portions.  The theorem does not assert that every putative power
product has a common anchor.

### A complete two-anchor certificate for the first untreated seventh-power length

At `k=35, ell=7` the one-anchor argument can be sharpened by an exhaustive
but small valuation classification.

**Two-anchor theorem (exact finite certificate).**  If `n,d>0`,
`(n,d)=1`, `F_35(n,d)` is a seventh power, and for each prime `p<35` one
can choose a maximal-valuation index from a set of at most two indices,
then

\[
 \boxed{7^7 n^6<(34d)^7.}                                   \tag{2b}
\]

Thus a counterexample in the complementary large-height region would
require at least **three** distinct maximal-valuation anchors, for every
possible way of selecting maxima.  The statement does not exclude the
low-height region or three-or-more anchors.  It is a rigorous mathematical
consequence of the finite certificate and the three-powers theorem, not a
Lean theorem.  Reproduce the finite part with

```
python3 Submission/Erdos672TwoAnchorsCheck.py
python3 Submission/Erdos672TwoAnchorsIndependent.py
```

The first program encodes exponent vectors in base 8 and enumerates in Gray
code; the independent second program multiplies ordinary integer coefficient
contributions and enumerates masks directly.  Both exhaust the shallow-row
classification and the two-anchor cases, with the same exact counts.

*Proof and completeness of the finite enumeration.*  If (2b) failed, the
35 seventh-power-free coefficients `a_i` would be distinct, as in the
one-anchor proof.  Their supports lie among the 11 primes below 35.  If
`p|d` the entire p-valuation row is zero; otherwise `d` is a p-adic unit
and we may put `z=-n/d in Z_p`, with `v_p(T_i)=v_p(z-i)`.

Let `H` be the first positive integer with `p^H>34`.  Each residue `z mod
p^H` is either equal to at most one index `j` or to none.  In the first
case the j-valuation is at least `H`, strictly greater than every other
valuation, and

\[
 v_p(T_i)=v_p(|i-j|)\ (i\ne j),\qquad
 v_p(T_j)\equiv-\sum_{i\ne j}v_p(|i-j|)\pmod 7.
\]

The latter congruence uses the full-product seventh-power hypothesis.
Thus the **seventh-free** row is uniquely determined by `p,j`.  In the
second, or *shallow*, case all valuations are already determined by
`z mod p^H`.  The script enumerates every such residue and keeps precisely
those for which the row sum is divisible by 7.  For `p>2` there are none.
For `p=2` there are exactly five, with `z mod 64` equal to
`40,42,49,56,58`; their respective unique maxima are at indices
`8,10,17,24,26`.

For any chosen pair of possible anchors, each active deep prime has one of
its two corresponding rows; an absent prime has the zero row.  The script
represents every coefficient by its 11 base-8 exponent digits.  It first
enumerates all `binom(35,2)*2^11` **binary** deep-row choices.  A ternary
choice with absent primes and 35 distinct coefficient vectors can always
be completed to a distinct binary choice, since adding a new prime digit
cannot merge two vectors already distinct.  Consequently it suffices to
delete arbitrary prime digits from the distinct binary completions.  There
are 120 distinct binary completions across the chosen pairs, and exactly
54 distinct 35-coefficient vectors remain after all such deletions.  Each
of the 54 makes the three grouped products in (2) equal in seventh-power
class, either at the left endpoint (27 vectors) or after reflection about
index 34 (27 vectors).  The three-powers theorem gives a contradiction.

Finally, if the 2-adic row is shallow, its unique maximum must be one of
the two anchors.  For each of the five rows and each possible other
anchor, the script holds that row fixed and enumerates both deep choices
at the other ten primes.  There is **no** binary completion with 35
distinct coefficient vectors, hence no completion after deleting primes.
This covers all valuation rows and proves (2b).  No assumption of unique
maxima is made in the theorem: the finite shallow classification happens
to make them unique in this case.  QED.

## 3. More collisions, and a coefficient-sensitive height

The pre-existing global kernel theorem says that a square-product AP of
length `k>=5` has repeated squarefree cores.  The following quantitatively
strengthens the product comparison for large `k`.

**Collision lemma.** Let `D` be the number of distinct squarefree cores of
`T_0,...,T_{k-1}`.  If `F_k` is square and `k>=210`, then

\[
 k-D>\frac{k}{20\log(2k)}.                                    \tag{3}
\]

In particular there are more than `k/(40 log(2k))` disjoint pairs of
indices having equal cores.  Every even-power product has the same
restriction.  This is an all-length bound, not a computer extrapolation.

*Proof.* Let `b_j` be the increasing squarefree numbers,
`S(t)=prod_{j<=t} b_j`, and let `M(k)` be the prime-incidence product in
`Erdos672Deletion.md`.  Distinct cores occur among the `k` cores, so
`S(D)<=M(k)`.  The estimates proved in that note give

\[
 \frac{S(k)}{M(k)}>
 \frac{(10/9)^k}{5040(5/4)^{11}}.
\]

Also `b_j<=2j`: the nonsquarefree integers up to `N` are contained in the
multiples of 4 and of odd squares `(2m+1)^2`, and their number is less than
`N/4+N sum_{m>=1}1/[4m(m+1)]=N/2`.  The exact integer comparison

\[
 5040\,5^{11}9^{105}<4^{11}10^{105}
\]

is checked by the script.  For `k>=210` and
`log(10/9)>1/10`, it follows that

\[
 \frac{S(k)}{M(k)}>(10/9)^{k/2}>e^{k/20}.
\]

On the other hand,
`S(k)/S(D)=prod_{j=D+1}^k b_j <= (2k)^{k-D}`.  Taking logarithms proves
(3).  If a class has multiplicity `m`, it contributes `m-1` to `k-D`
and `floor(m/2)` disjoint pairs; `m-1<=2 floor(m/2)` proves the pair
bound.  QED.

The root spacing can also retain the repeated core instead of discarding
it.  If `i<j`, `h=j-i`, and

\[
 T_i=a x^2,\qquad T_j=a y^2\quad (x,y\in\mathbb Z_{>0}),
\]

then `y>x` and

\[
\boxed{a(2x+1)\le hd,\qquad 4aT_i<h^2d^2.}                    \tag{4}
\]

Under `(n,d)=1`, one also has `a|h` because `a` divides both terms and is
coprime to `d`.  Both inequalities in (4), without any product or gcd
hypothesis, are kernel-checked in Lean as
`repeated_square_coefficient_gap` and
`repeated_square_coefficient_strong_height`.  They are stronger than the
previously recorded `4T_i<h^2d^2` when `a>1`.  They still leave `d`
unbounded and do not by themselves force (1).

## 4. What the enhanced group tests do **not** force

The following calculations distinguish full local unit equations from
valuation-only models.  The latter are intentionally **not** presented as
adversarial fixed-unit adelic points or as global power products.

### 4.1 Full fixed-unit model at k=35, squares

Set `a_0=sf(34!)=64822395` and `a_i=sf(i)` for `1<=i<=34`.  As shown in
`Erdos672LocalModels.md`, `prod a_i` is a square and these same fixed
coefficients admit nonzero primitive solutions of all equations
`n+id=a_i x_i^2` over every `Q_p` separately and a positive real solution.
The script now checks a stronger finite fact: **all 250 distinct masks
coming from every four-term polynomial AP of pair products** at `k=35`
have nonsquare coefficient product.  The 250 comprise 187 four-index masks
and 63 eight-index masks; repetitions of an index in a pair or between
pairs are allowed before cancellation modulo 2.  The only proper
square-product index AP of length at least four remains
`10,15,20,25,30`, with the nonprimitive normalization issue explained in
`Erdos672LocalModels.md`.  Thus even the full-unit model survives *all*
these group tests at this length.  This is not a positive rational point,
and `k=35` is not an untreated square length.

For clarity on the enumeration, a pair `(a,b)` represents
`(n+ad)(n+bd)=n^2+(a+b)nd+ab d^2`.  Four such pair-products are an AP for
every `n,d` exactly when both their index sums and their index products are
APs.  A step positive for **every** `n,d>0` has the two coordinate
increments nonnegative, not both zero.  The checker enumerates all such
pairs, including `a=b`, and XORs repeated occurrences.  It does not claim
to enumerate groupings whose positivity depends on a special `n/d`.

### 4.2 A stronger square valuation model at k=110

There is an exact finite-support squarefree coefficient tuple at `k=110`
with all of the following properties:

* its full coefficient product is a square, all prime supports are below
  110, `gcd(a_i,a_j)|j-i`, and both the standard factorial divisibility and
  maximal-anchor deletion inequalities hold;
* it has 59 distinct classes, **31 disjoint equal-class pairs**, and **21
  three-term index APs of one class**; the largest distinct-class counts in
  windows of lengths 73 and 81 are 45 and 47;
* all 17,407 proper index APs of length at least four have nonsquare
  coefficient products;
* all **6,126** distinct universal polynomial four-pair masks have
  nonsquare coefficient product.  Their weights are 1,962 of size four,
  158 of size six, and 4,006 of size eight.  Thus the certificate includes
  both the old width-15 pattern and the new pattern (1), as well as all
  other groupings of this particular polynomial form.

The coefficient product is exactly `B^2`, where

```
B = 114318599578560377261492145171327447186623040005214519478467072000000000.
```

A concrete way to specify the tuple without listing 110 integers is the
anchor vector

```
84,99,105,74,36,102,8,42,61,74,43,33,42,29,6,
94,66,30,56,66,90,2,86,104,48,40,5,67,25
```

in the order of the 29 primes below 110.  For prime `p` with anchor `j`,
let the p-exponent of `a_i` for `i!=j` be `v_p(|i-j|) mod 2`; choose the
anchor exponent in `{0,1}` so the total row exponent is even.  This is
exactly the tuple used by the script.  In particular `a_1=41`, `a_4=133`,
`a_6=6`.

This tuple has a decisive **local-unit failure**: if
`n+id=a_i x_i^2` were primitive over `Z_3`, the index 6 equation forces
`n=0 mod 3` and hence `d` is a unit.  Indices 1 and 4 both have
`n+id=d mod 3`; their coefficients are 2 and 1 mod 3, respectively.
Since unit squares are 1 mod 3, this is impossible.  Thus this model does
**not** show that all grouped constraints and the full individual local
equations are jointly feasible at `k=110`.

It does show the narrower, rigorous point that support, total-parity,
delete/maximal-anchor conditions, many repeated pairs and triples, all the
specified four/eight group tests, and *independently chosen* local product
squares at every place cannot by themselves imply a contradiction.  Moreover,
the small-prime part has an actual finite-congruence realization, not just a
formal row: the script constructs one positive coprime `n,d` whose small-prime
valuation rows are the ones above and whose product is a square in every `Q_p`
for `p<110`.  It also makes `d` so large that every possible block height
bound and every instance of the stronger coefficient-sensitive inequality (4)
is numerically satisfied by the model.  Nevertheless `v_113(F_110)=1`, so
this same product is *not* a local square at 113 and the AP is **not** a
counterexample; its `n,d` have 168 and 337 decimal digits in the displayed
construction.  Its small-prime kernels are not claimed to be its full global
squareclasses.

### 4.3 A cube valuation model at k=35

For primes below 35 in increasing order, use anchors

```
18,1,11,0,4,3,17,1,7,14,31.
```

The analogous construction with exponent residues modulo 3 gives the
cube-free tuple printed in the checker, whose product is
`418272360105600^3`.  It satisfies the pairwise gcd and deletion
conditions.  All 1,378 proper index APs of length at least three have
noncube coefficient products, and it passes all **12,439** polynomial
three-pair groupings with universally positive step: in none do the three
pair products have the same cube class.  This includes (2) and its
translates/dilates.  The script constructs a primitive positive AP with
these exact small-prime valuation rows and local product cubes at all
`p<35`; again `v_37(F_35)=1`, so it is not a counterexample.

This model too fails fixed-unit solubility: `a_0=51646` is divisible by 7,
`a_2=2`, and `a_3=13`.  A primitive 7-adic solution would have `n=0 mod 7`
and `d` a unit.  Index 2 then makes `d` a cube mod 7, whereas index 3 makes
`4d` a cube.  The nonzero cubes mod 7 are only `{1,6}`, and 4 is not a
cube.  This explicitly prevents confusing the model with the stronger
all-places fixed-coefficient models in the local-model note.

### 4.4 Why the displayed valuation rows have local product powers

This proves the local claim for both anchor certificates, not full-unit
solubility of their fixed coefficients.  Fix `p`, exponent `ell` (2 or 3),
and its anchor `j`.  For `i!=j` the desired exact valuation is
`v_i=v_p(i-j)`.  Choose `E>max v_i` with
`E+sum_{i!=j} v_i=0 mod ell`, and put `h=2v_p(ell)+1`.  Make `E` large
enough that `E-v_i>=h`, and set

\[
 n=-j+p^E u,\qquad d=1,\qquad
 u\equiv\left(\prod_{i\ne j}\frac{i-j}{p^{v_i}}\right)^{-1}\pmod {p^h}.
\]

All factors are nonzero, the non-anchor valuations are exactly `v_i`,
and the anchor valuation is `E`.  The product, after removing its
`p`-power, is 1 mod `p^h`; Hensel's lemma makes it an `ell`th power in
`Q_p`.  At every `p>=k`, independently use `(n,d)=(1,p)`; all terms have
valuation zero and are `ell`th powers locally.  CRT imposes the finitely
many small-prime congruences on a single positive `n`, and an additional
`n=q mod q^2` at `q=113` or `37` creates the displayed exponent-one
witness.  One can choose `d=1 mod n` and congruent to 1 modulo all those
moduli, arbitrarily large, retaining primitivity and the local properties.
The script performs this exact construction.

## 5. A constructive test and the precise remaining gap

The actual primitive progression `44+5i` at `k=110` has

\[
 T_1=7^2,\quad T_{25}=13^2,\quad T_{49}=17^2,
\]

so even a globally realized nonconstant three-term AP of one squareclass
is possible.  Its term at index 19 is the prime 139, which occurs only
once; therefore its full product is not *any* nontrivial power.  Both
facts are kernel-checked in Lean.  No actual positive primitive
counterexample was produced.

The unrestricted problem remains: for every remaining `k,d` and each prime
exponent, either show that the **simultaneous rational/integer equations**
for all permitted kernels are impossible, or exhibit an actual primitive
power product.  For squares a specific unresolved family begins at
`k=110`; for example a putative solution must satisfy the old prime support
and product budget, the new coefficient-sensitive gap, and every instance
of both eight-index obstructions.  The `k=110` valuation certificate
passes these combinatorial tests but fails full-unit solubility at 3, so it
is not a countermodel to an argument using all local equations.  Conversely,
the full-unit boundary tuple at `k=110` fails the new global grouping, so it
is not a countermodel to an argument using (1).  Whether *some other* tuple
satisfies their intersection is not decided here.

For odd exponents, the specific boundary tuples at `k=35` are eliminated
by (2), but arbitrary coefficient tuples need not be boundary tuples.  The
cube valuation certificate passes all three-pair groupings but fails a
fixed-unit equation; the surviving intersection of the global grouped
conditions, all individual local unit equations, and a single rational
positive point remains to be controlled.  The finite subgroup searches,
Faltings finiteness, large-prime-existence results, and relative height
bounds do not supply that missing global step.

## Verification

* `lake env lean Submission/Erdos672PairGrouping.lean` succeeds.  Its
  `#print axioms` reports only `propext`, `Classical.choice`, and
  `Quot.sound`; no `sorryAx`.  The odd no-three-powers theorem is an
  explicit hypothesis of the relevant Lean theorem.
* `python3 Submission/Erdos672PairGroupingCheck.py` checks the finite
  grouping enumerations, anchor tuples, power products, deletion/gcd
  invariants, proper index APs, CRT unit conditions, numerical height
  inequalities, and the two explicit local-unit contradictions in Sections
  1--4 (apart from the separate two-anchor enumeration).
* `python3 Submission/Erdos672TwoAnchorsCheck.py` checks the complete
  valuation-row classification and the two-anchor certificate in Section 2:
  120 distinct binary completions, 54 distinct coefficient profiles after
  allowing absent primes, 27 excluded by each endpoint five-grouping, and
  no distinct completion with a shallow 2-row.  The independent program
  `python3 Submission/Erdos672TwoAnchorsIndependent.py` reproduces all of
  these counts using ordinary integer coefficients and direct enumeration.
  These finite computations and the all-k collision estimate are not Lean
  proofs; the odd-power consequences also use Darmon--Merel externally.
* The earlier local, deletion and grouping certificates were rerun.  The
  SHA-256 of unmodified `Submission/Spec.lean` remains
  `3d21bb22f2f2cfaf822d3184dda937a2f9f5cf26bba25ba79ff3596b5d812832`.
