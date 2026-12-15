# Erdős 672: long groupings, a global obstruction to one-shot groupings, and a k=110 countermodel

**Status.** The unrestricted square case is not proved or disproved here, and
no positive primitive square-product witness is claimed.  `Spec.lean` has not
been changed.  The results below include (i) a new, kernel-checked 12-index
four-grouping, (ii) a uniform common-anchor exclusion, (iii) a
computer-certified mathematical obstruction to *all* single full-product
four-groupings at `k=110`, even with arbitrary rational-function square
multipliers and unbounded exponents, and (iv) an explicit `k=110`
squareclass/valuation **countermodel** to several potential finite reductions.
The obstruction in (iii) and the finite enumerations are not Lean theorems.
No claim of novelty relative to the literature is made.

Write

\[
 T_i=n+id>0,\qquad F_k=\prod_{0\le i<k}T_i,\qquad (n,d)=1.
\]

The product being square forces the odd-valuation primes of every `T_i` to be
less than `k` and forces their total parity to be zero.  It does **not** make
the complement of a forbidden subproduct square: the two complementary
squareclasses are equal.  All assertions using this condition below retain
that distinction.

## 1. A twelve-index identity, and its limits

For `T_i=n+id` define

\[
\begin{array}{ll}
G_0=T_0T_{49}T_{62}, &G_1=T_7T_{44}T_{70},\\
G_2=T_{14}T_{40}T_{77}, &G_3=T_{22}T_{35}T_{84}.
\end{array}
\]

All twelve indices are distinct and direct expansion gives

\[
 G_{r+1}-G_r=10n^2d+840nd^2+21560d^3>0\quad(r=0,1,2).
\]

Euler's four-factor theorem therefore implies

\[
 \boxed{\prod_{i\in\{0,7,14,22,35,40,44,49,62,70,77,84\}}T_i
 \text{ is not a square}.}                                    \tag{1}
\]

The same holds for every translate and positive dilation of this index set.
If the full product is square, its complement has the **same nonzero**
squareclass as (1).  The 12-index obstruction is genuinely different from
the previously checked four- and eight-index masks: it has twelve distinct
indices, and its four cubic block polynomials have no common linear factor.
It does not by itself show that the complement is square.

`Erdos672LongGrouping.lean` proves (1), its translates/dilates, the identity,
and the square-complement criterion, without a specification placeholder.

### Exhaustive cubic test at k=110

The accompanying C++ programs exhaust all four-term arithmetic progressions
of **monic cubic polynomials**

\[
 P(X)=(X+a)(X+b)(X+c),\qquad 0\le a\le b\le c<110,
\]

allowing repeated indices and *all* signs of the coefficients of the common
difference.  There are 227,920 possible cubics and 12,485,076 distinct
ordered four-polynomial APs after orienting the difference lexicographically.
If the first two share a root, then all four share it; canceling that common
linear factor from every block reduces the mask to a quadratic grouping.
There are exactly **76** four-groupings with no common root, all with 12
distinct indices.  They are the translates fitting in `[0,109]` of precisely
these four seeds; no dilation greater than 1 fits:

| Four unordered triples (one per grouped product) | coefficient vector of the common difference | translates |
|---|---:|---:|
| `(0,49,62); (7,44,70); (14,40,77); (22,35,84)` | `(10,840,21560)` | 26 |
| `(0,34,53); (18,40,55); (25,48,66); (27,50,88)` | `(26,2108,39600)` | 22 |
| `(0,38,61); (22,40,63); (33,48,70); (35,54,88)` | `(26,2468,55440)` | 22 |
| `(0,41,88); (8,48,91); (13,56,96); (16,63,104)` | `(18,1872,34944)` | 6 |

The vector `(a,b,c)` represents `a X^2+b X+c`.  Each seed has a strictly
positive difference for `X>0`.  The first program chooses consecutive
polynomials, then checks the other two; the independent program chooses the
endpoints and interpolates the two middle polynomials.  The latter separately
confirms that the above 76 are the complete no-common-root list.  These are
exhaustive **only** for four monic degree-three blocks; they are not an
exhaustion of arbitrary-degree groupings.

Both `k=110` models in Section 3 have nonzero total class on **all
12,485,076** cubic four-groupings, including all with a common factor.  This
test is stronger than the universal obstruction when a mixed-sign difference
happens to vanish at a particular positive rational `n/d`: the models pass
such masks too.  In particular they pass all 76 genuinely cubic identities
and all four/eight-index pair identities.  The short 12-index seed in (1)
has class supported exactly on `3,11,23,37,59` in the first model.

## 2. A uniform common-anchor theorem

A substantial, genuinely global restriction follows from mixing the mirror
four-AP with the equal-index-product eight-grouping.  Write `r_{p,i}` for
`v_p(T_i) mod 2`.

**Theorem.** Suppose `k>=66`, `F_k` is square, and there is an index
`j<k` such that, for every prime `p<k`, *either*

\[
 r_{p,i}=0\ \text{for all }i\ne j,
 \qquad\text{or}\qquad
 r_{p,i}\equiv v_p(|i-j|)\pmod2\ \text{for all }i\ne j.      \tag{2}
\]

Then no such positive primitive AP exists.  Different primes may make
independent choices of the two alternatives; the entry at `j` is unrestricted
by (2).  There is no height or bound on `d`.

*Proof.* The square-product and gcd hypotheses make all `r_{p,i}` zero for
`p>=k`.  If `3<=j<=k-4`, the four indices

\[
 j-3,\ j-1,\ j+1,\ j+3
\]

form a four-term AP.  Equation (2) gives matching squareclasses at the two
outer indices and at the two inner indices, so their four-term product is a
square, contrary to Euler.  The corresponding mirror-pair lemma is proved
in Lean as `no_mirror_pair_squares`.

If `j<=2`, then `j+63<k`.  Use pairs of offsets

\[
 (28,36),\quad(21,48),\quad(18,56),\quad(16,63).
\]

Each pair has offset product 1008 and the sums are `64,69,74,79`.  Hence
the four actual term-products are an AP of positive common difference
`5T_j d`.  The product of the eight offsets is `1008^4`, so (2) makes the
product of the eight terms a square; this is the contradiction in
`Erdos672PairGrouping.lean`.  If `j>=k-3`, reflect the same offsets to the
left and reverse the four grouped products; all terms remain positive.  The
case split covers all indices.  QED.

This eliminates every full boundary-distance profile, and even permits
arbitrary primes to be absent from it.  It does **not** say that every
square-product progression has one common anchor.  For instance, the model
below fails (2) for every anchor `j`; in fact at least 20 prime rows disagree
with it for every `j`.  At `k=110`, the existing all-place boundary model has
`j=0` and is eliminated by the equal-product eight-grouping, exactly as
already observed in `Erdos672PairGrouping.md`.

## 3. A k=110 squareclass/valuation countermodel

Use the 29 primes below 110 in increasing order and the anchor vector

```
84,99,105,74,36,102,8,42,61,74,43,33,42,29,6,
94,66,30,56,66,90,2,86,104,48,40,5,67,25
```

For the prime `p` with anchor `j`, put

\[
 r_{p,i}=v_p(|i-j|)\bmod 2\quad(i\ne j),\qquad
 r_{p,j}=\sum_{i\ne j}r_{p,i}\bmod 2,
 \qquad a_i=\prod_{p<110}p^{r_{p,i}}.                         \tag{3}
\]

This is the previously exhibited local valuation model, retested here against
all the new cubic groupings.  Its exact properties include:

* `prod_i a_i=B^2`, with
  `B=114318599578560377261492145171327447186623040005214519478467072000000000`;
* every prime support is below 110; `gcd(a_i,a_j)` divides `j-i`; the
  factorial divisibilities and the primewise even incidence caps all hold;
* there are 59 distinct classes, 31 disjoint same-class pairs, and 241
  collision pairs; the first number of disjoint pairs exceeds the relevant
  incidence lower bounds;
* every one of the 17,407 proper index APs of length at least four has
  nonsquare coefficient product, and every one of the 12,485,076 cubic
  groupings described above has nonzero total class.

The 31 disjoint pairs also give square coefficient subproducts of every even
size 2 through 62; their complements are square too, by the full-product
condition.  Thus there are many long square subsets, but the forced subsets
are **not** the forbidden groupings.  The model is a counterexample to the
finite assertion that support, gcd/incidence, total parity, many collisions,
and the listed four-, eight-, or twelve-index grouping rules alone force a
contradiction.  It is not a counterexample to the original problem.

The valuation rows also have genuine local realizations, although not a
single global realization.  For `p<110`, write `e_i=v_p(|i-j|)` off the
anchor and choose `E>max e_i`, with `E+sum e_i` even and
`E-e_i>=3` for `p=2`, respectively `>=1` for odd `p`.  Set
`n_p=-j+p^E u`, `d_p=1` and choose the unit `u` so that the unit of the
full product is 1 modulo 8 or modulo `p`, respectively.  The off-anchor
valuations are `e_i`, the anchor valuation is `E`, and the full product is
a nonzero square in `Q_p`.  At `p>=110`, take `(n_p,d_p)=(1,p)`; all
terms are units congruent to 1 mod `p`.  There is a positive real point as
well.  The existing `Erdos672PairGroupingCheck.py` additionally constructs
one positive primitive integer AP with these small-prime valuation rows and
local product squares at all primes below 110, but with
`v_113(F_110)=1`.  It is not a square-product witness.

**Essential limitation.** The fixed coefficients (3) do *not* solve the
coupled individual equations everywhere: `a_1=41`, `a_4=133`, `a_6=6`.
In any primitive `3`-adic solution of `n+id=a_i x_i^2`, the equation at 6
forces `n=0 mod 3` and `d` a unit.  The equations at 1 and 4 then both have
left side `d mod 3`, but their coefficient units are 2 and 1; their roots
are units and all unit squares are 1 mod 3.  This is impossible.  The
countermodel therefore does **not** settle whether full individual local
unit equations, all groupings, and incidence can be satisfied together.

### A second countermodel, now with all coupled 3-adic unit equations

There is also a different explicit anchor choice, in the same prime order:

```
0,0,0,0,0,0,0,95,0,0,93,0,0,0,0,
0,0,61,67,0,73,107,0,0,107,0,103,0,109
```

Define its squarefree coefficients `b_i` by the same rule (3).  This model
has the same support, even incidence, gcd and factorial divisibilities,
the same 17,407 nonsquare proper AP subproducts, and passes **every one of
the 12,485,076** cubic groupings, including all mixed-sign cases.  It has
69 distinct classes, 28 disjoint equal-class pairs and 128 collision pairs.
Its full coefficient product is `B_3^2`, where

```
B_3 = 186412351737365757508203618068201416676673088888302056376303709104183378432000000000.
```

Unlike the first model, **all 110 individual equations**
`n+id=b_i x_i^2` have a simultaneous primitive nonzero solution in `Q_3`:
use `n=4374=2*3^7` and `d=1`.  The script checks, for every `i`, that
`v_3((n+i)/b_i)` is even and the unit part is 1 mod 3, which is exactly the
criterion for a nonzero 3-adic rational square.  This actual positive AP is
still not a square-product witness: `T_33=39*113`, 113 divides no other
term, and `v_113(F_110)=1`.  The per-prime valuation-row construction
above also applies to this second model.  The checker additionally uses
CRT to construct one primitive positive AP with these exact valuation rows
and local product squares at all `p<110`, with all 110 fixed-core equations
soluble at 3, and with `v_113(F_110)=1`.  Its `n,d` have 174 and 348
decimal digits; it too is not a global square-product witness.

The second model fails the *other* coupled unit test: `b_1=b_79=1` and
`b_2=2`.  In a primitive 2-adic solution, the third equation forces `n`
even, so `d` is odd.  The two square terms at indices 1 and 79 are odd and
therefore both 1 mod 8, whereas their difference is `78d`, which is not
divisible by 8.  The natural-integer version of this contradiction is
kernel-checked as `no_primitive_three_index_pattern`; the full 2-adic
statement is the separate argument above.  Thus the first countermodel's
3-adic failure is not an obstruction to all cubic grouping models, but this
second model is still not an all-place fixed-coefficient point.

Conversely, the pre-existing `k=110` full-unit boundary tuple is locally
soluble at every place but fails the newer eight-index grouping.  None of
these three different countermodels is a rational/integer solution, nor is
any one a countermodel to the intersection of *all* their respective
conditions.  One must not silently replace the local product-square model by
simultaneous fixed-coefficient unit equations.

## 4. No one-shot full-product grouping at k=110, of any degree

The preceding finite test only treats degrees at most three.  There is also
an unconditional obstruction for **arbitrary** rational functions, independent
of the choice of exponent polynomials.

**Theorem (Frobenius certificate).** Let

\[
 F(X)=\prod_{i=0}^{109}(X+i)\in\mathbb Q(X).
\]

There are no nonzero `G_0,G_1,G_2,G_3,S` in `Q(X)` and nonzero
`D in Q(X)` with

\[
 G_r=G_0+rD\quad(0\le r\le3),\qquad
 G_0G_1G_2G_3=F(X)S(X)^2.                                   \tag{4}
\]

Thus no single four-factor Euler grouping can have exactly the squareclass
of the *entire* 110-term product as a rational-function identity.  This
covers arbitrarily long blocks, arbitrary nonnegative index exponents,
repetitions, and arbitrary rational square multipliers.  The same conclusion
holds for rational-function identities in both variables `n,d`: specialize
`d` to a generic nonzero rational number, avoiding poles and a vanishing
common difference, and use `110` even to absorb `d^110` into a square.  It
also covers choices made from any infinite family of such polynomial
identities: none of them can satisfy (4).  It does **not** rule out a
grouping whose product only becomes square through additional incidence
relations at a particular `n/d`, or a proof using several groupings together.

*Proof.* Let `C` be the smooth projective curve `Y^2=F(X)`, of genus 54,
and let

\[
 E:\quad Z^2=U(U+1)(U+2)(U+3).
\]

From (4), `U=G_0/D` and `Z=YS/D^2` define a rational map `C -> E`.
The function `U` cannot be constant: if `U=c`, the product of the four
`G_r` is the constant `c(c+1)(c+2)(c+3)` times `D^4`, whereas `F` has a
simple zero at `X=0`, so `F S^2` has odd valuation there.  Thus the map is
nonconstant.  Since both curves have rational points, it induces a nonzero
homomorphism `Jac(C) -> E`; consequently `E` is an isogeny factor of
`Jac(C)` over `Q`.

Both curves have good reduction at `p=113`.  The finite calculation below
contradicts this factorization.  Put

\[
 f(X)=\prod_{i=1}^{109}(1+iX),\quad
 f(X)^{56}=\sum c_mX^m,\quad
 H=(c_{113i-j})_{1\le i,j\le54}\quad\text{over }\mathbb F_{113}.
\]

This odd-degree model is birational to `C` by `X_old=1/X` and
`Y_old=Y/X^55`.  The matrix `H` is its Cartier matrix; its characteristic
polynomial gives the zeta numerator of `C` modulo `113` via
`L_C(T) = det(I-TH) (mod 113)`.  The certificate computes

\[
 \#E(\mathbb F_{113})=96,\quad a_{113}(E)=18,\quad
 \det(H-18I)=98\ne0\pmod {113}.                              \tag{5}
\]

If `E` were an isogeny factor, the elliptic Frobenius polynomial
`1-18T+113T^2` would divide `L_C(T)` over the integers.  Modulo 113,
`1-18T` would divide `det(I-TH)`, so `18` would be an eigenvalue of `H`,
contradicting (5).  This rules out the map and proves the theorem.  The
script also obtains determinant 98 from the original even-degree model and
checks `#C(F_113)=118`, consistent with `tr(H)=109 mod 113`.  QED.

As a simpler parity warning at *odd* `k`, four monic blocks of the same
number of original AP factors contain `4m` factors in total.  Reducing
multiplicities modulo two cannot yield a mask with exactly `k` odd entries.
This observation does not cover inhomogeneous or incidence-dependent
constructions; the genus-54 result above is stronger for `k=110`.

## 5. Verification and unresolved point

Reproduce the exact calculations with

```sh
lake env lean Submission/Erdos672LongGrouping.lean
python3 Submission/Erdos672LongGroupingCheck.py
c++ -O3 -std=c++17 -fopenmp Submission/Erdos672CubicGroups.cpp -o /tmp/cubic672
OMP_NUM_THREADS=16 /tmp/cubic672
OMP_NUM_THREADS=16 /tmp/cubic672 --p3
c++ -O3 -std=c++17 -fopenmp Submission/Erdos672CubicGroupsIndependent.cpp -o /tmp/cubic672b
OMP_NUM_THREADS=16 /tmp/cubic672b
python3 Submission/Erdos672PairGroupingCheck.py
```

For an additional independent Cartier calculation, Sage's **Cartier_matrix**
(not its iterated `Hasse_Witt` method) on the odd-degree model gives 98:

```sh
sage -c "K=GF(113);R=PolynomialRing(K,'x');x=R.gen(); C=HyperellipticCurve(prod(1+i*x for i in range(1,110))); print((C.Cartier_matrix()-18).det())"
```

The first Lean check prints only standard axioms `propext`,
`Classical.choice`, and `Quot.sound`; there is no `sorryAx`.  The Python
script uses exact standard-library integer arithmetic for the two matrix
calculations and the explicit model; the C++ searches use exact integer
arithmetic.  The standard Jacobian/Frobenius and Cartier congruence facts in
Section 4 are mathematical inputs, not formalized here.  The preserved
`Spec.lean` SHA-256 is
`3d21bb22f2f2cfaf822d3184dda937a2f9f5cf26bba25ba79ff3596b5d812832`.

The remaining gap is exactly the general one: a hypothetical positive
primitive AP must satisfy the global squareclass relations and all actual
individual rational equations simultaneously.  The common-anchor theorem
eliminates one structured family but does not force (2); the countermodel
passes all tested finite grouping/incidence rules but fails individual
3-adic units.  The full one-shot grouping impossibility is a limitation on
that proof strategy, **not** a proof that the original product is nonsquare.
