# Erdős 672: simultaneous collisions without a bound on ω(d)

**Status.** This is not a proof or a counterexample to the unrestricted square
case.  It gives a stronger, sharp *qualitative* collision theorem, a necessary
compatibility law for split signatures, and actual large-step examples.  The
finiteness theorems below use Faltings and give no computable bound on `d`, no
bound on `k`, and no way to decide the remaining rational points.  No novelty
relative to the literature is claimed.  `Spec.lean` was not edited.

Let

\[
 T_i=n+id=a_i x_i^2,\quad 0\le i<k,\quad n,d>0,\quad(n,d)=1,
 \quad K=k-1,
\]

where each `a_i` is squarefree, and let `P` count **all** pairs of indices
with equal cores.  Put `D=d/gcd(d,4)` and `t=omega(D)` as in
`Erdos672CollisionSplits.md`.

## 1. An ω-independent collision theorem, sharp at six

**Theorem.** For every fixed `k`, only finitely many positive primitive APs
have `P>=7`.  Equivalently, there is a finite, generally ineffective constant
`B(k)` such that `d>B(k)` implies `P<=6`, independently of `omega(d)`.
This theorem does **not** assume the product is square.

For every `k>=5` and every positive integer `M`, there are nevertheless
infinitely many primitive positive APs with `M | d` and `P=6`.  Indeed the
terms at indices `0,1,2,4` can all be individual squares.  Consequently six
is the sharp eventual bound, and the examples can have arbitrarily many
prime factors in `D`; choosing `M>4K^4` also makes `D>K^4`.

The first assertion follows from Faltings; the second is an elliptic-curve
construction in Section 4.  The constant `B(k)` is not an explicit search
bound.  In particular this theorem does **not** give a single bound for all
`k`, nor does it establish that any of the finitely many APs is a square
product.

### Proof of finiteness

A collision graph has the indices as vertices and an edge for each pair of
equal cores.  If `P>=7`, one of these configurations occurs:

* five indices of one core;
* three indices of one core and a disjoint pair of another core;
* three disjoint collision pairs.

Indeed, if the first two alternatives fail, either there is only one
repeated core of multiplicity at most four, contributing at most six pairs,
or all repeated cores have multiplicity two; at least three of those are
then needed for seven pairs.

For any such configuration let `G` be a forest of collision edges on its
`v` vertices, with `r` edges, and let `T=n/d`.  The required conditions are

\[
 y_{ij}^2=\frac{T+j}{T+i}\qquad (ij\in E(G)).                 \tag{1}
\]

The `r` rational functions in (1) are independent squareclasses even over
`C(T)`: their odd-valuation vectors are the vertex-edge incidence columns
of a forest, hence linearly independent over `F_2`.  The corresponding smooth
projective multiquadratic curve has degree `2^r` over the `T`-line.  Its
branch points are exactly the `v` distinct points `T=-i`, each with
ramification index two; infinity is unramified.  Riemann--Hurwitz gives

\[
 g=1+2^{r-2}(v-4).                                             \tag{2}
\]

For the three alternatives `(v,r,g)` are respectively `(5,4,5)`,
`(5,3,3)`, and `(6,3,5)`.  Thus every curve has genus at least two.  By
Faltings it has finitely many rational points.  There are only

\[
 11\binom{k}{5}+15\binom{k}{6}
\]

possible such configurations, an upper bound allowing overlaps.  Each
positive rational `T` determines a unique primitive pair `(n,d)`.  This
proves the theorem.  Nothing about many prime divisors of `d` is assumed.

For the entire collision graph, if its nontrivial components have sizes
`m_j`, the same formula holds with `v=sum m_j` and
`r=sum(m_j-1)`.  For example `P>=18` implies `r>=6` and `v>=7`, hence
`g>=49`.  High genus provides finiteness, not absence of positive points.

## 2. A genus-two reduction in the square case

The audit proves that a square product has three disjoint equal-core pairs
for every `k>=49`; at `k=110` it proves at least eight.  Multiplying the
three pair-products gives a **six-term subproduct** which is a square.
For six distinct indices `i_1,...,i_6`, set `T=n/d`.  Since `d^6` is a
square, this is equivalent to a rational point on

\[
 Y^2=\prod_{j=1}^6(T+i_j).                                    \tag{3}
\]

The six roots are distinct, so the smooth projective curve has genus two.
Faltings therefore gives another ω-independent finiteness proof for each
fixed length: there are at most `binom(k,6)` explicitly specified genus-two
curves to consider.  For `k=110` this is 2,141,851,635 curves.  This is a
necessary condition, not a computation of their rational points or an
absolute bound on `k`.

In particular it would be wrong to rule out (3) merely because the six
terms are in one AP.  The primitive AP `49+120i` has the six squares

\[
 7^2,13^2,17^2,23^2,37^2,43^2
\]

at indices `0,1,2,4,11,15`.  Its full 110-term product is **not** square:
`v_409(F_110)=1`.  Thus the positive point `T=49/120` on the relevant genus-two
curve is genuine but is not a counterexample.

## 3. Split signatures are a binary Sidon structure

For `D>1`, write `p^e || D`.  In one repeated-core class, the roots are
units at every prime dividing `d`.  For two of its roots `x_i,x_j`, define
`epsilon_p(i,j)` by

\[
 x_j\equiv(-1)^{\epsilon_p(i,j)}x_i\pmod{m_p},\qquad
 m_p=\begin{cases}p^e,&p\text{ odd},\\2^{e+1},&p=2.\end{cases}
\]

The sign exists and is unique.  For odd `p` this follows from
`x_j^2=x_i^2 mod p^e`.  When `p=2`, one has `v_2(d)=e+2`, the roots are
odd, and exactly one of `(x_j-x_i)/2,(x_j+x_i)/2` is divisible by `2^e`.
Equivalently, `epsilon_p=0` assigns `p^e` to the normalized difference
factor and `epsilon_p=1` assigns it to the normalized sum factor.  These
statements cover both odd and even `d`; using modulus `2^e` here would not
always determine a sign.

For any three roots of the **same core**,

\[
 \epsilon(i,j)+\epsilon(j,\ell)+\epsilon(i,\ell)=0
 \quad\text{in }\mathbb F_2^t.                                \tag{4}
\]

The unordered split is the image in
`G=F_2^t / <(1,...,1)>`, of order `2^(t-1)`.  Thus the labels of the edges
of each collision clique are differences of vertex labels in `G`.
When `K>=4` and `D>K^4`, the existing per-split lemma says all collision
edges globally have different labels.  Hence the vertex labels of every core occurring at
least three times are distinct and form a binary Sidon set: its unordered
pairwise sums are distinct and nonzero.  In particular multiplicity `m>=3`
requires

\[
 \binom m2\le 2^{t-1}-1.                                      \tag{5}
\]

This improves the raw split count by one for such a class, and (4) rules out
arbitrary edge labels on a triple.  It does not solve the problem.  For
`t=6`, for example, the split group has 32 elements.  Eighteen **disjoint**
formal pair-edges can receive 18 different labels, and there are no graph
cycles on which (4) can act.  This is only a relaxation: it does not assert
that those labels, cores, their gap divisibility, and one common `(n,d)`
can be realized arithmetically.

### An actual large-D countercheck

Take

\[
 n=2893471681,\qquad d=734894160,\qquad k=110.
\]

It is primitive and

\[
 D=183723540=2^2\cdot3\cdot5\cdot7^2\cdot11\cdot13\cdot19\cdot23
 >109^4.
\]

The five square terms at indices `0,35,37,45,52` have respective roots
`53791,169159,173449,189641,202751`.  Their ten collision pairs use ten
distinct normalized coprime splits of `D`, and their triangle signatures
satisfy (4).  An exact scan finds **exactly** these ten pairs among all 110
terms.  The full product is not a square: `v_17(F_110)=7`.  Thus neither
`D>K^4` nor a single common `n` forbids five equal-core terms or ten
collisions.  In particular an attempted universal `P<=6` with the *explicit*
threshold `D>K^4` would be false; any `B(110)` in Section 1 must be at
least 734,894,160.

The smaller positive APs `1,2,...,110` and `1225+79i` for `0<=i<26` have
respectively 111 and 2 collision pairs.  Neither has square full product:
`v_109(110!)=1` and `v_163(F_26)=1`.  These prevent replacing the
conditional/asymptotic statements by blanket collision bans.

## 4. The four-square elliptic family and arbitrary divisors of d

Here is the proof of the second part of Section 1.  Consider

\[
 C:\quad w^2=s^4-12s^3+2s^2+12s+1.                            \tag{6}
\]

It has the rational point `(s,w)=(0,1)`.  With

\[
 X=\frac{2(w+1)+12s}{s^2},\qquad
 Y=\frac{(X^2-4)s-12(X-2)}2,
\]

it is birational to the elliptic curve

\[
 E:\quad Y^2=(X-10)(X-2)(X+14),\qquad
 s=\frac{12(X-2)+2Y}{X^2-4}.                                  \tag{7}
\]

The point `P=(34,192)` corresponds to `s=2/3`.  It has infinite order:
the discriminant is `2^24*3^2`, and its reductions have orders 4 at 5
and 6 at 7.  The standard injectivity of prime-to-the-residue-characteristic
torsion under good reduction makes these orders incompatible with `P`
being torsion: their 2-primary parts have orders 4 and 2.  The exact
point and reduction calculations are checked by the script.

Write any rational `s` from (7), with `0<s<1`, in lowest terms as `v/u`.
Equation (6) makes the last expression below an integer square:

\[
 \begin{aligned}
 R_0&=u^2-2uv-v^2,&R_1&=u^2+v^2,\\
 R_2&=u^2+2uv-v^2,&
 R_4^2&=u^4+12u^3v+2u^2v^2-12uv^3+v^4.
 \end{aligned}
\]

Set `n0=R_0^2` and `d0=R_1^2-R_0^2=4uv(u^2-v^2)>0`.
Also `R_0` is nonzero: `v/u=sqrt(2)-1` is irrational.  Then
`n0+i*d0=R_i^2` at `i=0,1,2,4`.  If
`q=gcd(R_0,R_1)`, then `gcd(n0,d0)=q^2`, and `q` also divides `R_2,R_4`.
Dividing the AP and these roots by `q^2` and `q`, respectively, gives a
primitive AP with the four individual squares.  For every prime `p|v`,
lowest terms give `p∤u` and `R_0≡u^2 (mod p)`, so `p∤q` and
`v_p(d)>=v_p(v)`.

For an arbitrary prescribed `M`, choose a sufficiently small open subgroup
of `E(Q_p)` around the identity for each `p|M`, so that its points have
`v_p(s)>=v_p(M)`.  Such subgroups exist by the elliptic formal group, and
have finite index because `E(Q_p)` is compact.  A positive multiple `mP`
lies in all of them, and so do all its further integer multiples.  Since
`P` is nontorsion, these multiples have a sequence approaching the identity
in the compact real group `E(R)`.  The local parameter `z=-X/Y` gives
`s=-2z+O(z^2)`; replacing a sufficiently small nonzero point by its
negative if necessary gives `0<s<1`.  Hence infinitely many such rational
`s` yield primitive APs with `M|d`.  A nonconstant rational function on
`E` has finite fibers, so the resulting primitive APs are distinct.  Their
steps are unbounded: if the first two terms are `x^2<y^2`, then
`d=y^2-x^2>2x` and `4n=4x^2<d^2`, so only finitely many such primitive
pairs have bounded `d`.  By Section 1 all but finitely many of the APs have
exactly the six forced collisions.  This proves the asserted sharpness even
with arbitrarily many prescribed step primes.

As a concrete check, `3P` yields

\[
 n=4085374755361,\quad d=82153503191760,\quad
 D=20538375797940>109^4,
\]

with `omega(D)=11`; the roots at `0,1,2,4` are
`2021231,9286489,12976609,18240049`.  At length 110 its six forced
collisions are the only ones, and `v_31(F_110)=5`.  It is not a square
product.  The independent check also constructs `-24P`: its primitive
`n,d` each have 648 decimal digits, its `d` is divisible by
`8*9*5*7*11*13`, its length-110 collision count is 6, and its full product
has `v_37=3`.

## 5. An additional quadratic-residue restriction

There is also a finite combinatorial strengthening independent of the
square-product hypothesis:

> Every 33-element sequence in `F_2^2` has a four-term index AP whose four
> entries sum to zero.

The exact certificate below uses 165 four-APs, 1,056 Boolean variables and
4,128 clauses.  RUP and LRAT checkers both verify unsatisfiability.  A
32-element coloring avoiding zero-sum four-APs is also checked; it is just a
formal coloring, not an actual progression.

For an actual positive AP of length at least 33, Euler's four-term theorem
says the product over any four-term index AP is not square.  Therefore the
squareclasses `a_i/a_0` have `F_2`-span of dimension at least three.
Choose three independent classes, represented by squarefree `b_1,b_2,b_3`.
For every odd prime `p|d`, all terms and roots are `p`-units and
`T_i/T_0=1 mod p`; hence

\[
 \left(\frac{b_1}{p}\right)=
 \left(\frac{b_2}{p}\right)=
 \left(\frac{b_3}{p}\right)=1.                                \tag{8}
\]

Equivalently these primes split completely in the degree-eight
multiquadratic field `Q(sqrt(b_1),sqrt(b_2),sqrt(b_3))`.  Under a square
product, all the `b_j` are supported on primes `<k` not dividing `d`.
This is a genuine constraint on every prime factor, but it does not bound
their number: for instance infinitely many primes congruent to 1 modulo
`8` times the product of those small primes satisfy all three conditions.

## 6. Remaining gap and verification

At `k=110` a hypothetical full square product has at least 18 collisions
and, by the preceding certificates in `Erdos672CollisionSplits.md`, must
have `omega(D)>=5`; if `D>109^4`, it must have `omega(D)>=6`.  Sections 1--2
show that the latter steps lie in an **ineffective finite set** for this
fixed length, even when their prime-factor count is unrestricted.  The
five-prime finite range has not been exhausted, the genus-two rational
points have not been determined, and no uniform or explicit bound on `k,d`
has been obtained.  The signature law, character restrictions and common
`n` are compatible in the displayed actual examples; they do not by
themselves force a contradiction.  Faltings is not a rational-point
algorithm and the examples are not counterexamples to Erdős 672.

Reproduce the arithmetic checks and the separate finite SAT certificate by

```
python3 Submission/Erdos672UnrestrictedCollisionsCheck.py --sat
```

The SAT option requires `kissat`, `drat-trim`, and `lrat-check`; it creates
and deletes its temporary proof files.  The collision counts are checked
directly using integer square roots of every term-pair, not inferred from
formal kernel rows.  The Faltings and elliptic-group arguments are ordinary
mathematical proofs, not Lean declarations.  The zero-sum certificate is a
computer proof, not a Lean proof.  `Submission/Spec.lean` retains SHA-256
`3d21bb22f2f2cfaf822d3184dda937a2f9f5cf26bba25ba79ff3596b5d812832`.
