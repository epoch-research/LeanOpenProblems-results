# Euler's four-term square-product theorem: verified partial work

`EulerFourPartial.lean` does **not** prove the full `(k,l)=(4,2)` case.
It contains no new axioms or proof placeholders, and `#print axioms` for its
principal theorems reports only `propext`, `Classical.choice`, and `Quot.sound`.
The placeholders already present in `Spec.lean` are not used in these proofs.
The compiled file gives the following genuine progress.

* The exact specification instance `Erdos672With 4 2` is equivalent to Fermat's
  four-squares theorem, formulated as
  `a²+c²=2b² ∧ b²+e²=2c² → a²=b²` over naturals. The forward direction also
  removes the specification's coprimality restriction by a proved scaling lemma.
  The reverse direction constructs four integer squares explicitly from any
  supposed square product, proves that they are a nonconstant AP, and takes
  absolute values. Thus the classical four-squares theorem is a precise missing
  lemma, not an assumption hidden in the development.
* The same spec instance is equivalent to the assertion that every rational
  point of `E: y²=x(x+1)(x+4)` has `x≤2`. From a square product the point is
  `x=2+6d/n`, `y=6q/n²`; conversely a point with `x>2` gives positive integer
  `n,d` after reducing `(x−2)/6`, and a rational square root of an integer is
  an integer square root. Both directions are formalized.
* Unconditionally, for positive `n,d`, a square product forces
  `2n(n+3d)+3 ≤ d⁴`. Therefore all even exponents are excluded when
  `d²≤n`, and, after dividing out `g=gcd(n,d)`, whenever `d²≤n g`.
  Independently, the file proves all even exponents for reduced difference
  `d/g≤20`: the finitely many remaining cases below the gap bound are checked
  in the Lean kernel with `norm_num`. No coprimality is assumed.
* Using `not_fermat_42`, `Erdos672With 4 l` is proved unconditionally for all
  `4∣l`, not merely for `l=4`. If the missing four-squares lemma is supplied,
  the file derives the spec instance for **every** even exponent.
* The file also formalizes the 2-isogeny
  `(x,y) ↦ (X,Y)=(x+5+4/x, y(1−4/x²))` from E to
  `E': Y²=X(X−1)(X−9)`, its explicit preimage for nonzero square `X`, and the
  exclusion of squareclass 3 on E'. The latter is proved modulo 9: a primitive
  solution to `z²+10u²v²=3u⁴+3v⁴` would force `3∣u,v`. The file derives
  isogeny surjectivity **conditionally** on the standard squareclass bound
  `X∈(Q*)² ∪ 3(Q*)²`. It also kernel-checks that the reductions of E have
  eight points over each of `F₅` and `F₇` (including infinity).

## An elementary descent that would complete the proof

The following is the descent of A. J. van der Poorten, *Fermat's Four Squares
Theorem*, arXiv:0712.3850, adapted to the already formalized equivalence. This
section is a mathematical roadmap, **not yet a Lean proof**.

1. If four nonconstant integer squares are in AP, divide their square roots by
   their common gcd. Reduction modulo 4 and 3 shows their common difference is
   divisible by 12; after primitivity the squares are all odd, so it is in fact
   divisible by 24. In this primitive progression the roots are pairwise
   coprime. Write the four squares as `x−6m,x−2m,x+2m,x+6m`, where `m>0` is
   divisible by 6. Let `y` be the product of their roots. Then
   `y²+256m⁴=(x²−20m²)²`; the right triangle with even leg `16m²` is primitive.
2. Parametrize this primitive triangle as
   `16m²=4uv`, `x²−20m²=4u²+v²`, with `2u` coprime to odd `v`. Since
   `uv=4m²`, coprime-square factorization gives `u=4A²`, `v=D²`, with
   `A,D>0`, `A` even, `D` odd and `gcd(A,D)=1`; moreover `m=AD`.
   The identity
   `x²=(4u+v)(u+v)=(16A²+D²)(4A²+D²)`
   and coprimality of these two factors show that both are squares. Their gcd
   divides 3, but neither is divisible by 3 because `A²+D²` is 1 or 2 mod 3.
3. Choose such a pair `(A,D)` with minimal `AD`. Parametrize the primitive
   triples with even legs `2A` and `4A`. There are coprime opposite-parity
   parameters `U,V` and `2U',V'` such that
   `A=UV=U'V'`, `D=|U²−V²|=|4U'²−V'²|`; we may take `U,U'` even and
   `V,V'` odd. Both signed differences are `−1 mod 4`, so they are equal.
   Coprime cross-factorization gives pairwise coprime `2a,b,c,d` with
   `U=2ab`, `V=cd`, `U'=2ac`, `V'=bd`. Hence
   `b²(4a²+d²)=c²(16a²+d²)`.
4. The two parenthesized factors have gcd 1: their gcd divides `12a²`, is odd,
   and cannot be divisible by 3 (again `a²+d²` is nonzero mod 3). Since
   `gcd(b,c)=1`, it follows that `4a²+d²=c²` and `16a²+d²=b²`. The first
   equality modulo 8 forces `a` even, while `d` is odd and coprime to `a`.
   Thus `(a,d)` is another admissible pair, but `A=2abcd` implies
   `ad<AD`, contradicting minimality. The file formalizes this final algebraic
   descent as `concordant_descent_of_cross_factor`, including the gcd and parity
   arguments. This supplies Fermat's four-squares
   theorem and hence, by the verified equivalence, Euler's full theorem.

The remaining Lean work is to formalize primitive normalization, the required
Pythagorean parametrizations and coprime-square/cross-factorization steps; the
algebraic step after obtaining the cross factors is already formalized. Mathlib supplies `PythagoreanTriple.coprime_classification'`
and `Int.sq_of_gcd_eq_one`, but the necessary parity, sign, positivity, gcd,
and minimum-management glue is substantial.

## Alternative elliptic-curve route

A standard 2-isogeny descent gives the same missing bound: for E the image of
`α(P)=x(P)` in `Q*/(Q*)²` is `{±1,±2}` (witnessed by torsion points), while
for E' the standard divisor bound leaves only `{1,3}`; the formalized mod-9
obstruction rules out 3. The standard formula
`2^rank(E)=|α(E)||α(E')|/4` then gives rank zero. E has discriminant 2304 and
has good reduction at 5 and 7. The checked point counts are both 8; using
prime-to-p injectivity of torsion into the reductions shows that its torsion
has at most 8 elements. The eight explicit points are `O`, `(0,0)`, `(-1,0)`,
`(-4,0)`, `(-2,±2)`, `(2,±6)`, all with `x≤2`. This is a complete standard
mathematical route, but the 2-descent/rank formula, torsion-reduction argument,
and the required elliptic height or Mordell–Weil theory are not established by
this Lean file. Mathlib's `NumberTheory/Height/EllipticCurve.lean` itself
lists the full naive-height/parallelogram development as TODO.
