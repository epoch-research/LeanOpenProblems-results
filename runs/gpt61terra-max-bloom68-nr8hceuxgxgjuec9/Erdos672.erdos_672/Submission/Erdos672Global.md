# Erdős 672: global restrictions, not a solution

This note does **not** prove the unrestricted conjecture, produce a
counterexample, or fill either `sorry` in `Spec.lean`.  No claim of novelty
relative to the literature is made.  The new work recorded here is an
explicit, independently checkable **large-prime-exponent exclusion at length
35**, together with global height restrictions.  The exclusion uses major
published theorems on elliptic curves and Galois representations; it is not a
Lean proof.

Set

\[
 F_k(n,d)=\prod_{i=0}^{k-1}(n+id),\qquad n,d>0,\quad (n,d)=1.
\]

As formalized in the existing `ExploreAP.lean`, the `.disproof` statement in
`Spec.lean` is exactly the universal assertion that `F_k(n,d)` is not an
`l`th power for `k>=4`, `l>1`.  The declaration `erdos_672` itself instead
asserts the *existence* of a counterexample.  It suffices to consider prime
exponents `l` in the nonexistence question.

The finite integer calculations below are independently reproducible with

```
python3 Submission/Erdos672GlobalCheck.py
```

The script uses only Python's standard library, not numerical floating-point
calculations.  It checks the polynomial identities, a residue-class witness
table, and the height and exponent estimates used below.

## 1. Exclusion of very large prime exponents when k = 35

**Proposition.**  Suppose `n,d>0`, `(n,d)=1`, and `l` is prime with

\[
 l>2^{200000000000}.
\]

Then `F_35(n,d)` is **not** an `l`th power.

This is an exponent bound for one length, not a proof for all exponents at
that length.  The huge bound is deliberately chosen for transparency, not
sharpness.  The proof proceeds by forcing seven primes into `d`, choosing a
suitable three-term subprogression, and deriving a contradiction between a
CM and a non-CM Galois representation.

### 1.1. A standard modular lemma and its explicit consequence

Let `P=2*3*5*7*11*13*17*19*23*29*31=200560490130`.  We use the following
standard consequence of the Frey curve, modularity, level lowering, the
Deligne bound, and Martin's newform-dimension bound.  Its derivation, including
precisely this normalization at 2, is the argument in the proof of the main
theorem of Bennett--Siksek, *Rational Points on Erdős--Selfridge
Superelliptic Curves*, arXiv:1510.05376, Section 3.  See also their
arXiv:1709.01022, Sections 2--3.

**Modular lemma.**  Let `l>163` be prime and let `A+B+C=0` be a primitive
nonzero integer equation.  Suppose each summand is an `l`th power times a
signed `l`-power-free integer supported on primes at most 31.  Let
`p in {11,13,17,19,23,29,31}` divide exactly one of `A,B,C`, to a positive
multiple of `l`.  Then

\[
 l\le (p+1+2\sqrt p)^{(N_p+1)/12},\qquad
 N_p=16P/p. \tag{1}
\]

For clarity, here is the application of the cited machinery.  Attach
`Y^2=X(X-A)(X+B)` after permuting the summands and reversing all signs, if
necessary, so that the usual minimal 2-adic normalization holds.  It has
full rational 2-torsion and an irreducible mod-`l` representation by Mazur.
For each odd prime outside the indicated coefficient support that divides
the curve's discriminant, its discriminant valuation is a multiple of `l`
and it is removed by level lowering.  The lowered level has the form
`2^r Rad_2(abc)`, where `r<=5` and `a,b,c` are the three power-free
coefficients.  It is therefore at most `N_p`.  At `p` the Frey curve has
multiplicative reduction and is level-lowered.  If `c_p` is the eigenvalue
of the resulting weight-2 newform, a prime over `l` divides `p+1±c_p`.
Every conjugate of `c_p` has absolute value at most `2 sqrt(p)`, and the
newform coefficient field has degree at most `(N_p+1)/12`.  Taking the norm
gives (1).  In particular the norm is nonzero.

For every `p` in the stated set, `N_p<=N_11=291724349280`, and
`p+1+2 sqrt(p)<2^7`.  The exact integer inequality

\[
 7(N_{11}+1)<12\cdot200000000000
\]

makes (1) incompatible with the assumed size of `l`.

### 1.2. Forcing 11, 13, 17, 19, 23, 29, 31 into d

Write `T_i=n+id`, `0<=i<=34`, and suppose
`prod_i T_i=q^l`.  We show that every prime in the modular lemma divides
`d`.  If `p` does not divide `d`, its divisible terms are exactly one
residue class of indices modulo `p`.  Also, if a prime `r>=35` divides a
term, it divides no other term and its exponent in that term is a multiple
of `l`.

If exactly one term is divisible by `p`, take a three-term *consecutive*
index AP containing it.  Its relation `T_a-2T_{a+1}+T_{a+2}=0`, after
removing the gcd of the three summands, satisfies the modular lemma.

If exactly two terms are divisible by `p`, write their indices as `i` and
`i+p`, and set

\[
 P_0=T_iT_{i+p},\quad P_1=T_{i+1}T_{i+p-1},\quad
 P_2=T_{i+2}T_{i+p-2}.
\]

The identity

\[
 (p-3)P_0-2(p-2)P_1+(p-1)P_2=0 \tag{2}
\]

follows from `P_j-P_0=j(p-j)d^2`.  All its coefficients are `p`-units and
are supported on primes at most 31.  The `p`-valuation of `P_0` is the full
`p`-valuation of the 35-term product, a positive multiple of `l`.  The other
two products are `p`-units.  After dividing by the common gcd, every prime
above 31 still has exponent a multiple of `l` in each summand: such a prime
can occur in only one of the three disjoint index groups.  Consequently (2)
satisfies the modular lemma.

For `p>=19` there are at most two `p`-divisible terms; for `p=17,13,11`
there may be more.  The following table supplies identities for every
remaining residue.  For a row, put `Q(I)=prod_{i in I} T_i`; the statement is
`c0 Q(I0)+c1 Q(I1)+c2 Q(I2)=0`.  Here `I0` is the **entire** marked residue
class modulo `p`; the groups are disjoint, and the remaining groups and all
coefficients are `p`-units.  Every group in a row has the same cardinality,
so the identity is homogeneous in `n,d`.

| p | residue(s) r | I0 | I1 | I2 | (c0,c1,c2) |
|---|---|---|---|---|---|
| 11 | 0,1 | `[r,r+11,r+22,r+33]` | `[r+6,r+13,r+20,r+27]` | `[r+7,r+15,r+18,r+26]` | `(1,-7,6)` |
| 11 | 2,3 | `[r,r+11,r+22]` | `[r-2,r+15,r+16]` | `[r+1,r+10,r+24]` | `(3,-1,-2)` |
| 11 | 4 | `[4,15,26]` | `[0,2,17]` | `[5,8,18]` | `(6,7,-13)` |
| 11 | 5,6,7,8,9 | `[r,r+11,r+22]` | `[r-5,r+6,r+12]` | `[r-2,r+9,r+13]` | `(7,13,-20)` |
| 11 | 10 | `[10,21,32]` | `[0,11,17]` | `[5,12,16]` | `(1,6,-7)` |
| 13 | 0,1 | `[r,r+13,r+26]` | `[r+1,r+8,r+10]` | `[r+2,r+4,r+11]` | `(-1,11,-10)` |
| 13 | 2,3 | `[r,r+13,r+26]` | `[r-2,r+11,r+20]` | `[r-1,r+12,r+22]` | `(2,3,-5)` |
| 13 | 4,5 | `[r,r+13,r+26]` | `[r-4,r+9,r+17]` | `[r-1,r+12,r+21]` | `(10,7,-17)` |
| 13 | 6,7 | `[r,r+13,r+26]` | `[r-6,r+7,r+19]` | `[r-2,r+10,r+21]` | `(9,10,-19)` |
| 13 | 8 | `[8,21,34]` | `[0,13,26]` | `[6,17,28]` | `(1,1,-2)` |
| 17 | 0 | `[0,17,34]` | `[1,16,30]` | `[4,12,25]` | `(-3,5,-2)` |

The 21 instantiated rows are exact polynomial identities.  The checker
verifies them coefficient by coefficient, along with the marked and disjoint
group conditions and the coefficient support.  As in (2), dividing the
summands by their common gcd leaves the hypotheses of the modular lemma.
The remaining residues for `p=13` or 17 have only two divisible terms and
are covered by (2).  Thus

\[
 955049953=11\cdot13\cdot17\cdot19\cdot23\cdot29\cdot31\mid d. \tag{3}
\]

The underlying idea of forcing large primes into `d` using Frey curves
already occurs in Bennett--Siksek, arXiv:1709.01022, Section 4; the table
above is the explicit certificate used here for this length.

### 1.3. Three terms avoiding all odd kernel primes

For each `p in {3,5,7}` that does not divide `d`, the indices whose terms are
divisible by `p` form one bad residue class modulo `p`.  If `p|d`, there
are no such indices.  We can choose an index AP of length three in
`0,...,34` avoiding all these classes.  Here is a finite certificate.

Choose `b` in `{0,1}` outside the bad class modulo 3, and consider
`i=b+3j`, `0<=j<=11`.  For the primes 5 and 7, at most one class `u mod 5`
and one class `v mod 7` are forbidden in `j`; if no class is forbidden,
choose an arbitrary one to exclude.  The following entry `a/h` gives
`j=a,a+h,a+2h`, all within `0,...,11`, avoiding the specified `u,v`.

| u mod 5 \ v mod 7 | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
| 0 | 1/1 | 2/1 | 1/3 | 1/3 | 1/1 | 1/1 | 1/1 |
| 1 | 2/1 | 0/2 | 0/4 | 0/2 | 0/5 | 0/2 | 0/2 |
| 2 | 1/2 | 0/3 | 0/3 | 0/4 | 0/3 | 0/3 | 0/4 |
| 3 | 1/4 | 0/2 | 0/5 | 0/1 | 0/1 | 0/1 | 0/1 |
| 4 | 1/1 | 0/3 | 0/3 | 0/1 | 0/1 | 0/1 | 0/1 |

All 35 entries are checked by the script.  Let the corresponding index AP
be `(i,j,h)=(i,i+s,i+2s)`.  The three terms are free of 3,5,7 by
construction, and free of every prime from 11 to 31 by (3).  Thus each odd
prime factor of any of these three terms is at least 37, and its valuation
is a multiple of `l`.

### 1.4. The CM contradiction

Let

\[
 g=\gcd(T_i,2T_j,T_h),\quad
 a=T_i/g,\quad b=-2T_j/g,\quad c=T_h/g.
\]

Then `a+b+c=0`, `a,c>0`, `a<c`, and `a,b,c` are pairwise coprime.  Consider

\[
 E:\quad Y^2=X(X-a)(X+c).
\]

Its discriminant is `16(abc)^2` in this model and its odd reduction is
semistable.  Because `(T_i,T_h)` divides `h-i<35`, no odd prime dividing
`g` is at least 35.  The three selected terms have no smaller odd prime
factors.  Therefore, at every odd prime dividing the discriminant, the
valuation of the minimal discriminant is a multiple of `l`.  Level lowering
removes all such primes.  Consequently the lowered level `M_0` divides `2^8`.
The `2^8` conductor bound and the exact form of this Frey construction are
stated in Bennett--Siksek, arXiv:1709.01022, Lemmas 3.2 and 3.3.

Kraus's theorem, as stated in Section 2 of the same paper, applies.  It says
that if `l>H(M_0)`, the residual representation of `E` is isomorphic to that
of an elliptic curve `G/Q` having full rational 2-torsion and conductor
`M_0`.  Here, with `mu(t)=t prod_{p|t}(1+1/p)` and `g_0^+(t)` the dimension
of the weight-2 newspace,

\[
 H(t)=\max\left\{
   \bigl(\sqrt{\mu(t)/6}+1\bigr)^{2g_0^+(t)},
   \bigl(\sqrt{\mu(\operatorname{lcm}(t,4))/6}+1\bigr)^2
 \right\}.
\]

For `t|2^8`, both `mu` values are at most 384, and Martin's bound
`g_0^+(t)<=(t+1)/12` gives `2g_0^+(t)<=42`.  Hence
`H(t)<=max(9^42,81)<2^134<l`, so such a curve `G` exists.

Because `G` has full rational 2-torsion, it is a quadratic twist of a
Legendre curve `y^2=x(x-1)(x-lambda)` with rational
`lambda notin {0,1}`.  Good reduction at every odd prime implies both
`lambda` and `1-lambda` are odd-prime units.  This also follows immediately
from the Legendre `j` formula

\[
 j=256\frac{(\lambda^2-\lambda+1)^3}
             {\lambda^2(1-\lambda)^2}.
\]

Thus `lambda` and `1-lambda` are signed powers of 2.  Clearing denominators
and canceling the common gcd reduces their sum to a primitive sum of three
positive powers of 2; its only possibility is `1+1=2`.  Hence
`lambda` is one of `-1, 2, 1/2` and `j(G)=1728`.  In particular `G` has
complex multiplication by `Z[i]`.

Consequently the image of `G_Q` on `G[l]` lies in the normalizer of a Cartan
subgroup, and the same is true of `E[l]`.  A theorem of Lemos, building on
Darmon--Merel and Bilu--Parent--Rebolledo, says that for prime `l>37` an
elliptic curve over `Q` with a rational 2-isogeny whose mod-`l` image is in
such a normalizer has CM.  In fact Lemos, arXiv:1702.01985, Theorem 1,
proves the stronger statement that a non-CM curve with a nontrivial rational
cyclic isogeny has surjective mod-`l` representation for `l>37`.  This is
also the application of Lemos made in Bennett--Siksek,
arXiv:1709.01022, at the end of Section 6.  Therefore `E` would have CM.

It does not.  Since `a,c` are distinct positive coprime integers, some odd
prime divides `abc`: otherwise `a,c` would be coprime powers of 2 and
`a+c` a power of 2, forcing `a=c=1`.  At an odd prime `r|abc`, pairwise
coprimality and

\[
 j(E)=2^8\frac{(a^2-bc)^3}{a^2 b^2 c^2}
\]

show that the numerator is an `r`-unit and the denominator is divisible by
`r`; hence `j(E)` is not integral.  A CM `j`-invariant is an algebraic
integer, a contradiction.  This proves the proposition.

## 2. Runge-type height bounds when l divides k

The following restriction uses no coprimality and no modular forms.  If
`k=m*l`, `l>=2`, set

\[
 X=2n+(k-1)d,\qquad
 P_k(X,d)=\prod_{i=0}^{k-1}(X+(2i-k+1)d)=2^kF_k(n,d).
\]

If `F_k(n,d)=q^l`, then `P_k(X,d)=Y^l` with `Y=2^m q`.  By symmetry,
`P_k=X^k B(d^2/X^2)` for an integer polynomial `B(z)` with constant term 1
and distinct roots.  Let `t=floor(m/2)` and let
`a(z)=D+sum_{j=1}^t a_j z^j`, `D>0`, be an integer multiple of the formal
series `B(z)^(1/l)` truncated after degree `t`.  Then

\[
 R(z)=a(z)^l-D^lB(z)
\]

has zero coefficients in degrees at most `t`, but is not the zero
polynomial: `B` has simple roots and therefore is not an `l`th power in
`Q[z]`.  Let `C` be the sum of absolute values of the coefficients of `R`.
There is an effectively computable integer `M`, for example one sufficiently
large in terms of `C,D,sum |a_j|`, such that for `X>=Md` the first nonzero
term of `R(d^2/X^2)` dominates the tail and
`A=X^m a(d^2/X^2)>=(D/2)X^m`.  Here `A` is an integer because `2t<=m`.
Consequently `A` and `DY` are distinct positive integers, and

\[
 (D/2)^{l-1}X^{m(l-1)}
 \le |A^l-(DY)^l|
 = X^{ml}|R(d^2/X^2)|
 \le C X^{ml-2(t+1)}d^{2(t+1)}.
\]

If `X<Md`, the same type of final estimate is immediate since `d>=1`.
Thus there is an effectively computable `C_{k,l}` such that every such power
satisfies

\[
 X\le C_{k,l}d^\nu,\qquad
 \nu=\begin{cases}m/2+1,&m\text{ even},\\m+1,&m\text{ odd}.
 \end{cases} \tag{4}
\]

For the first untreated length, the script verifies the following explicit
instances by exact coefficient and tail estimates:

\[
\begin{aligned}
 F_{35}(n,d)=q^5&\Longrightarrow 2n+34d\le141872558997\,d^8,\\
 F_{35}(n,d)=q^7&\Longrightarrow 2n+34d\le96438529\,d^6.
\end{aligned} \tag{5}
\]

The corresponding integer approximations to the roots are

\[
\begin{aligned}
 A_5&=5X^7-7140X^5d^2+2479008X^3d^4-209916544Xd^6,\\
 A_7&=X^5-1020X^3d^2+146064Xd^4.
\end{aligned}
\]

The first nonzero remainder terms of `A_5^5-5^5 P_35` and `A_7^7-P_35`
are respectively `84333053280000 X^27 d^8` and `89896000 X^29 d^6`.
For `X>=1024d`, the script checks that the remaining tail is at most 1/100
of the leading term and that `A_l >= (99/100)D X^m`.  Comparing with the
gap between distinct integer `l`th powers gives (5); when `X<1024d` the
same bounds are immediate.  In particular
`n<70936279499 d^8` for `l=5` and `n<48219265 d^6` for `l=7`.
These inequalities bound `n` *in terms of `d`*, not `d` itself.

## 3. A geometric automorphism limitation

For even `k>=6`, let `C_k` be the smooth projective curve
`y^2=prod_{i=0}^{k-1}(x+i)`, over `C`.  Its full automorphism group is the
Klein four group generated by

\[
 (x,y)\mapsto(x,-y),\qquad (x,y)\mapsto(-(k-1)-x,y).
\]

Indeed, the genus is `(k-2)/2>=2`, so the hyperelliptic involution is unique
and every automorphism descends to a Möbius permutation of the `k` branch
points.  Such a map is real, and its action on the ordered set of branch
points is cyclic or reverse cyclic.  After replacing the branch set by
`{0,...,k-1}`, give a cyclically consecutive ordered quadruple the cross
ratio `(c-a)(d-b)/((d-a)(c-b))`.  Interior quadruples have value `4/3`;
the three wrapping quadruples have values

\[
 \frac{2(k-2)}{k-3},\quad
 \frac{(k-2)^2}{(k-3)(k-1)},\quad
 \frac{2(k-2)}{k-3}.
\]

For `k>=6` the middle value is unique, so an orientation-preserving cyclic
permutation fixes its position and is the identity.  An orientation-reversing
one is the affine reflection `x -> k-1-x`.  In the original coordinate the
reflection preserves the even-degree polynomial and has precisely two
lifts, yielding the four automorphisms.  Consequently an interior signed
solution cannot be moved to the positive region by an automorphism of this
curve.  The genus-one case `k=4` is not covered.

## 4. What remains

The universal statement remains open here.  At length 35 the proposition
excludes only primes `l>2^200000000000`, while (5) controls `n` only relative
to `d` for `l=5,7`.  Known published results already exclude squares for
`k<110` and cubes for `k<39`; see arXiv:1601.05032, Introduction.  They do
not settle, for instance, a fifth or seventh power at length 35.  A proof
still needs a global obstruction for those simultaneous equations, or a
structured counterexample.  For general `k`, neither the seven-prime forcing
nor the three-term sieve above applies unchanged: the 35-term product being
studied would be only a subproduct, and its prime valuations need not be
multiples of `l`.  Squares at `k>=110` are another precise remaining family.

More precisely, under the hypothesis `F_35(n,d)=q^l` with `l` prime,
write each term uniquely as `T_i=a_i x_i^l`, where `a_i` is
`l`-power-free.  Then every `a_i` is supported on the primes at most 31,
and `prod a_i` must itself be an `l`th power.  Conversely, any positive
coprime `n,d` and positive integers `x_i` satisfying these simultaneous
equations for such a tuple of `a_i` produce a counterexample.  Thus deciding,
for example, whether any of the finitely many systems

\[
 a_i x_i^5=n+id\quad(0\le i\le34),\qquad
 \prod_{i=0}^{34}a_i\in(\mathbb Z_{>0})^5
\tag{6}
\]

has a positive primitive integer solution is an exact remaining global
obstruction, not addressed by (5).

One explicit coefficient tuple in (6) survives even the simultaneous local
unit equations at **every** place.  For `1<=i<=34`, take `a_i` to be the
fifth-power-free part of `i`, so `a_i=i` except `a_32=1`; set

\[
 a_0=\prod_{p\le31}p^{-v_p(34!)\bmod 5}
 =217783386229805523632201659349387000.
\]

The exponent means the representative in `{0,1,2,3,4}`.  The exact identity

\[
 \prod_{i=0}^{34}a_i=288807105787200^5
\]

is checked by the script.  For each prime `p` independently, choose
`epsilon=p^M` with `M` sufficiently large and set

\[
 n=a_0\epsilon^5,\qquad d=1-a_0\epsilon^5.
\]

These are `p`-adic integers with `d` a unit, and `x_0=epsilon`.  For
`i>=1`, write `i=a_i b_i^5`; then

\[
 \frac{n+id}{a_i}=b_i^5\left(1+\frac{(1-i)a_0}{i}\epsilon^5\right).
\]

The parenthesis has a fifth root in `Q_p` by Hensel's lemma when `M` is
large, including at `p=5`; these roots and all `x_i` may be chosen nonzero
and in `Z_p`.  At the real place a sufficiently small positive `epsilon`
gives `n,d,x_i>0`.  Thus (6) with this **fixed tuple** has a primitive
nonzero solution over every `Q_p` and a positive real solution.  The local
values of `epsilon` and the roots need not be a common rational choice, so
this is **not** a global counterexample.  Conversely, a common *positive
rational* solution of this fixed system would be enough: clear denominators
by scaling `n,d` by a fifth power, then divide their common gcd `g`.  Because
`5|35`, the product changes by the fifth power `g^35`, and its rational
fifth root is necessarily integral.  A positive primitive counterexample
would follow.  Thus the precise missing step for this locally soluble tuple
is to decide whether its simultaneous equations have a positive rational
point; the visible boundary point has `n=0` and is excluded.

The same local construction works for any `l>=2`, with `a_i` the `l`-free
kernel of `i` and the exponent defining `a_0` taken modulo `l`; the script
also checks the coefficient identity for `l=7`.

The related local models in `Erdos672LocalModels.md` show further why
small-prime valuation patterns and simply passing to a sub-AP do not close
these gaps.  The 35-term certificate used above cannot be replaced by a
hypothesis that a *subproduct* is already a perfect power.  No search or
finite verification reported here establishes the unrestricted assertion.

## 5. Verification performed

* `python3 Submission/Erdos672GlobalCheck.py` passes all exact checks.
  Independently, the identities copied into the Markdown table, the 35 sieve
  witnesses, and the two leading height remainders were re-expanded with
  SymPy.
* `lake env lean Submission/ExploreAP.lean` succeeds; its printed axioms for
  the formula and `.disproof` equivalences are only `propext`,
  `Classical.choice`, and `Quot.sound`.
* `lake env lean Submission/FourSquaresAlternative.lean` also succeeds; it
  already establishes the length-four square and even-exponent cases, with
  the same standard axioms.  This is existing work, not the present global
  proposition.
* `Submission/Spec.lean` was not edited; its SHA-256 is
  `3d21bb22f2f2cfaf822d3184dda937a2f9f5cf26bba25ba79ff3596b5d812832`.

