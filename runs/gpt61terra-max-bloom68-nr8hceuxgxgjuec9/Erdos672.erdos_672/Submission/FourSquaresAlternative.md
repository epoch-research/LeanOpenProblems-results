# Four squares: a quartic-factor descent

`FourSquaresAlternative.lean` proves the integer theorem and the `(4,2)`
specification instance without `sorry`.  Its descent is independent of
`ConcordantDescent.lean`: it imports the *normalization* in
`ConcordantNormalization.lean` and replaces the two subsequent Pythagorean
parametrizations and cross-factorization by the quartic argument below.  The
normalization is the primitive-triangle construction of A. J. van der
Poorten, *Fermat's Four Squares Theorem*, arXiv:0712.3850, whose source is in
the corpus.

## Normalization

Call `(A,D)` **admissible** if `A,D>0`, `gcd(A,D)=1`, `A` is even, `D` is
odd, and `D²+4A²` and `D²+16A²` are squares.  Given an increasing,
nonconstant integer-square progression with common difference `t`, the
normalization proves that there are an admissible `(A,D)` and a positive
integer `g` with

```
t = 4 g² A D.                                                   (1)
```

For completeness, here is the construction.  Divide the four roots by the
gcd `g` of the first two; this gcd divides the other two roots because its
square divides their squares.  The reduced roots are odd by reduction modulo
4, and their common difference `4m` is divisible by 8.  Write the reduced
squares as `x−6m, x−2m, x+2m, x+6m`.  If `P` is the product of the roots,
then

```
P² + (16m²)² = (x²−20m²)².                                    (2)
```

The triangle is primitive: the first two roots are coprime, so each root is
coprime to `m`, and all are odd.  Primitive Pythagorean classification gives
`16m²=2uv` and `x²−20m²=u²+v²`, where `u` is even, `v` odd, and `u,v` are
coprime.  As `(u/2)v=4m²`, coprime square factorization yields
`u=8A²`, `v=D²`, and `m=AD`.  Thus `A` is even, `D` is odd, and they are
coprime.  Moreover

```
x² = (D²+4A²)(D²+16A²).
```

The factors are coprime: their gcd divides `12A²`, is coprime to `A`, is
odd, and cannot be divisible by 3, because `D²+A²≡0 (mod 3)` would force
`3` to divide both `A` and `D`.  Hence both factors are squares and (1)
follows.  This is formalized, including arbitrary gcds and either orientation,
in `ConcordantNormalization.from_ascending_progression` and related lemmas.

## A different descent

Assume `(A,D)` is admissible.  Choose positive `C,E` with

```
C² = D²+4A²,     E² = D²+16A².
```

The same gcd argument shows that `C,E` are coprime and odd; also `E>C`.
Set `u=(E+C)/2`, `v=(E−C)/2`.  Then `u,v` are positive and coprime, and

```
u v = 3 A²,     C = u−v,     E = u+v.
```

The factor divisible by 3 is three times a square and the other is a square:
after possibly exchanging `u,v`, write `u=r²`, `v=3s²`.  Consequently

```
A=rs,   r,s>0,   gcd(r,s)=1,   r+s odd,   3 ∤ r.
```

The exchange may change the sign of `u−v`, but not its square, so

```
D² = (r²−3s²)²−4r²s²
   = (r²−s²)(r²−9s²)
   = (r−3s)(r−s)(r+s)(r+3s).                                (3)
```

These four integer factors are pairwise coprime.  Indeed, a prime dividing
both `r+ks` and `r+ls` either divides both `r,s`, or divides `l−k`, one of
`2,4,6`.  The factors are odd, and the only pair whose coefficient difference
is divisible by 3 is `r−3s,r+3s`; neither is divisible by 3.  Since their
product is the square `D²`, each factor is a positive or negative square.
The last factor is positive, so `r+3s=e²`.  If the first were a negative
square, `r−3s=−a²`, then `a²+e²=6s`; reduction modulo 3 gives `3|a,e`, so
`3|r`, a contradiction.  Thus `r−3s` is a positive square.  The two middle
factors are then positive as well.  Therefore the four factors in (3) are
four squares in arithmetic progression with positive difference `2s`.

Apply normalization (1) again to the new progression.  It produces another
admissible `(A',D')` and `g'≥1` with `2s=4g'²A'D'`.  But

```
A'D' ≤ s/2 < s ≤ rsD = AD.
```

This contradicts the least possible value of `AD`.  Therefore no admissible
pair exists, and normalization proves that the original progression was
constant.  There are no remaining mathematical assumptions or proof gaps.

## Lean results and checks

* `FourSquaresAlternative.concordant_descent_quartic` is the descent step;
  `no_concordant` is its strong-induction consequence.
* `fermat_four_squares_int` proves
  `a²+c²=2b² → b²+e²=2c² → a²=b²` over `ℤ`.
  `four_integer_squares_difference_zero` gives the equivalent common-difference
  formulation.  The natural-number version and equality of all four terms are
  also provided.
* `euler_four_square_product` proves that the product of any four positive
  terms in a nonconstant natural AP is not a square, without assuming
  coprimality.  `erdos672_four_two` proves the exact specification instance;
  `erdos672_four_even` proves all even-exponent four-term instances.
* `lake build Submission.FourSquaresAlternative` succeeds.  `#print axioms`
  reports only `propext`, `Classical.choice`, and `Quot.sound` for all the
  named results, and in particular not `sorryAx` or either placeholder in
  `Spec.lean`.  Neither `Spec.lean` nor `EulerFourPartial.lean` was edited.

A corpus/library search found no directly reusable theorem for this AP in
Mathlib.  `not_fermat_42` proves a different genus-one obstruction.  As a
warning against expecting a simple algebraic substitution, the AP curve
`y²=x(x+1)(x+4)` has `j=35152/9`, while the Fermat-42 curve has `j=1728`.
This observation is not used in the Lean proof and alone does not rule out
other arithmetic reductions.
