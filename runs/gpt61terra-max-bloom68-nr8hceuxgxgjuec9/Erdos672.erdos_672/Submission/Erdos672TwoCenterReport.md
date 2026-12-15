# Erdős 672: mixed-center grouped curves

## Status

**The unrestricted problem is not solved.** Neither a witness nor a proof of
universal nonexistence has been produced, and `Submission/Spec.lean` is
unchanged. In particular, even a complete unrestricted square theorem would
still leave odd prime exponents to settle. The new results below exclude
certain mixed-center configurations, with each prime permitted to choose its
center independently; they do not prove that arbitrary configurations fall
into those cases.

There are two separate levels of justification:

* The cubic statements in §2 are **Lean-checked unconditionally**, including
  the affine family and exponents divisible by 3.
* The square grouping and every algebraic step reducing it to the explicit
  rational-point classification `EllipticXClassification` in §3 are
  **Lean-checked with that classification as a hypothesis**. A paper
  2-isogeny descent establishing the classification, using standard
  Mordell–Weil/2-descent and torsion-reduction theorems, is detailed in §4.
  The individual rational squareclass obstructions on both curves are also
  now Lean-checked, including clearing denominators; the isogeny rank and
  torsion arguments are not. We do not introduce the classification, a rank
  claim, or a certificate as a Lean axiom.

## 1. The nonlocal mechanism

Put `T_i=n+i*d`, with `n,d>0` and `gcd(n,d)=1`, and suppose the entire
length-`k` product is an `l`th power. A prime `p>=k` divides at most one
term unless it divides `d`, in which case it divides none; therefore its
valuation on every term is `0 mod l`. This use of the **actual global
product** is essential.

At each prime `p<k`, suppose the row on selected positions is either zero,
or is a valuation-of-distance row from one of two centers. Different primes
may choose different alternatives. If several selected groups have equal
products of distances from each of the two centers, then at every small
prime their group-product valuations agree modulo `l`; the preceding
large-prime argument supplies the other primes. Since the groups are
positive, unique factorization shows that their ratios are rational `l`th
powers. Polynomial identities between the actual group products can then
produce a forbidden rational-power configuration. No gluing of arbitrary
local row models is assumed.

The formal definitions `AffineSelectedRows` are **weaker** than demanding
that entire rows have one of the two centers: they constrain only the
selected positions. In particular, rows with other centers can be allowed
when their restrictions coincide with one of the alternatives.

## 2. Unconditional cubic family

Use the three triples

```
(228,304,399), (133,152,1368), (76,171,2128).
```

Every triple has product `27655488`, and the product of its distances from
`178` is `1392300`. If `P_j(N,D)` is the product of `N+i*D` over the
`j`th triple, direct expansion gives

\[
 P_1=P_0+722ND(N+178D),\qquad
 P_2=P_0+2\cdot722ND(N+178D).
\]

For any `a>=0`, `h>0`, translate and dilate the selected indices to
`a+h*i`; set `N=n+a*d` and `D=h*d`. The two distance products acquire the
common factor `h^3`. Consequently, if

* `a+2128*h < k`,
* the full product is a cube,
* at the selected positions every small-prime row independently has zero
  model or the distance model from `a` or `a+178*h`,

then the three `P_j` have the same rational cube class and are in a strictly
increasing arithmetic progression. This contradicts the elementary
three-rational-cubes theorem already proved in `Erdos672CubicDescent.lean`.
The identical conclusion holds for any exponent divisible by 3, with rows
stated modulo 3.

The Lean theorem is
`Erdos672TwoCenterCubicAffine.no_multiple_three_of_affine_two_centers`;
`full_rows_imply_affine_selected` explicitly derives its selected-position
hypothesis from full zero-or-two-center rows. The closely related theorem
`no_power_of_affine_two_centers_and_no_three` works for a general exponent
provided the no-three-rational-powers property is supplied as an **explicit
hypothesis**. At exponent 3 that property is discharged in Lean. No general
odd-exponent theorem is claimed formalized.

## 3. Square family, and the exact Lean boundary

Use four triples:

```
(312,450,720), (195,576,900),
(180,585,960), (144,600,1170).
```

All four index products are `101088000`, and all four products of
distances from `620` are `5236000`. For the corresponding `P_j(N,D)`,

\[
 \begin{aligned}
 P_1&=P_0+7\Delta,\\
 P_2&=P_0+9\Delta,\\
 P_3&=P_0+16\Delta,
 \qquad\Delta=27ND(N+620D)>0.
 \end{aligned}
\]

The same translated/dilated construction applies to centers `a` and
`a+620*h`, provided `a+1170*h<k`. Under a full square-product assumption
and the selected two-model row condition, the four positive products have
the same square class. Dividing by `P_0` therefore produces rational
squares in the nonconstant shape `0,7,9,16`.

The missing square-shape assertion in the first Lean module is the explicit
proposition

\[
 9(b^2-a^2)=7(c^2-a^2),\quad
 16(b^2-a^2)=7(e^2-a^2)\quad\Longrightarrow\quad b^2=a^2.
 \tag{S}
\]

The later module proves `(S)` **from**, but does not prove, the following
specific rational-point classification:

\[
 E:\ y^2=x(x+49)(x+81),\qquad
 x\in\{0,-49,-81,63,-63\}\quad\text{for all }(x,y)\in E(\mathbb Q).
 \tag{E}
\]

In Lean this is `Erdos672TwoCenterElliptic.EllipticXClassification`, an
ordinary argument to `noSevenNineSquares_of_ellipticX`, not an axiom. The
full affine even-exponent bridge is
`Erdos672TwoCenterSquareAffine.no_even_power_of_affine_two_centers_and_ellipticX`.
All its hypotheses, including `(E)` and the selected row condition, remain
visible in the theorem type. `full_rows_imply_affine_selected` justifies the
full-row specialization. Thus the paper descent in §4 yields a mathematical
two-center square exclusion, but this is **not an unconditional Lean proof**
of that exclusion.

The conic-to-elliptic reduction is also checked, including exceptional
cases, without assuming a birationality theorem. For a hypothetical
nonconstant normalized solution of `(S)` let

\[
 r=\frac{c-1}{b-1},\quad z=(7r^2-9)e.
\]

Then `r != 0`,

\[
 z^2=(r^2-8r+9)(49r^2-56r+9),\quad
 (7r^2-9)b=7r^2-14r+9. \tag{Q}
\]

Writing

\[
 X=\frac{18(z+9)-576r}{r^2},\quad
 x=\frac{X+126}{4},\quad
 y=\frac{2(X^2-15876)r+1152X+145152}{288},
\]

one has `(x,y) in E(Q)`. If `x=0`, `(Q)` gives `252*r^2=0`; if `x=63`,
it gives `896*r^3=0`; both contradict `r!=0`. For the other listed
x-coordinates, the y-equation and the displayed inverse relation give
`r=1` or `r=9/7`, which force `b=-1` or `b=1`. The `a=0` case of `(S)`
is handled separately using the irrationality of the square root of 7.
The Lean theorems are `quartic_to_elliptic`, `quarticX_relation`,
`quarticY_relation`, `quartic_parameter_of_ellipticX`,
`normalized_configuration_to_quartic`, and
`noSevenNineSquares_of_ellipticX`.

## 4. Paper proof of the needed elliptic classification

This section uses the standard 2-isogeny descent for
`y^2=x(x^2+A*x+B)` and the standard Mordell–Weil and good-reduction torsion
theorems. It does not rely on a computer algebra rank output or an external
checked certificate. The local modular computations and finite point counts
mentioned below have additionally been checked by Lean, but the general
descent theorem and torsion bound have not.

For `E`, take `A=130`, `B=3969=3^4*7^2`. Its 2-isogenous partner is

\[
 E':\ y^2=x(x-4)(x-256)
 =x(x^2-260x+1024).
\]

For the standard descent map `alpha` (`O` maps to 1, `(0,0)` maps to the
squareclass of `B`, and other points map to the squareclass of `x`), the
possible classes on `E` are the signed squarefree divisors
`±1, ±3, ±7, ±21`. If the class is `delta`, clearing coprime denominators
gives integers `u,v,w`, with `gcd(u,v)=1`, satisfying

\[
 w^2=\delta u^4+130u^2v^2+(3969/\delta)v^4. \tag{C}
\]

For `delta=±3,±21`, mixed parity of `u,v` is impossible modulo 16. If
both are odd, the right side is 48 modulo 64 for `delta=3,-21`, and is 20
or 52 modulo 64 for `delta=-3,21`; none is a square. Both even is excluded
by coprimality. The four remaining classes `1,-1,7,-7` occur at `O`,
`(-49,0)`, `(63,1008)`, and `(-63,126)`, respectively. Thus
`|alpha(E(Q))|=4`.

On `E'`, the possible signed squareclasses are `±1,±2`. Real positivity
of `x` excludes the negative ones (apart from `x=0`, whose descent class is
1). Class 2 would give

\[
 w^2=2u^4-260u^2v^2+512v^4
 \equiv2(u^2+v^2)^2\pmod3,
\]

which is `2 mod 3` whenever `u,v` are coprime. Hence
`|alpha(E'(Q))|=1`. The standard 2-isogeny rank formula gives

\[
 2^{\operatorname{rank}E(\mathbb Q)}
 =\frac{|\alpha(E(\mathbb Q))|\,|\alpha(E'(\mathbb Q))|}{4}=1.
\]

Equivalently, the kernel criterion in the same descent says
`alpha_E(P)=1` exactly for `P` in the image of the dual isogeny, while
`alpha_E'` trivial makes the forward isogeny onto `E'(Q)`. Thus the kernel
of `alpha_E` is `2E(Q)`, so `|E(Q)/2E(Q)|=4`. Since all four 2-torsion
points of `E` are rational, Mordell–Weil gives
`|E(Q)/2E(Q)| = 4*2^rank`, yielding the same rank-zero conclusion.

The primes 5 and 11 are of good reduction; the cubic discriminant is
`2^10 * 3^8 * 7^4`. There are 7 affine points modulo each of 5 and 11,
hence 8 including infinity. Prime-to-the-reduction-prime torsion injects
into the reduced group; using both primes therefore bounds all rational
torsion by 8. Since the rank is zero, every rational point is torsion. The
eight rational points

\[
 O,\ (0,0),\ (-49,0),\ (-81,0),\
 (63,\pm1008),\ (-63,\pm126)
\]

are visibly on `E`; they exhaust the bound and prove `(E)`. This completes
the paper proof of `(S)` and of the two-center square exclusion described
in §3, but does not remove the explicit elliptic hypothesis from its Lean
theorem.

The checked fragments include `odd_quartic_mod64`, `mixed_quartic_mod16`,
`forbidden_square_residues64`, `partner_mod_three`,
`elliptic_affine_count_five`, `elliptic_affine_count_eleven`, and
`elliptic_known_affine_points`. More strongly, the rational-to-integral
covering and *both* pointwise squareclass restrictions are now Lean
checked:

* `Erdos672TwoCenterDescent.partner_nonzero_x_is_square`;
* `Erdos672TwoCenterClassDescent.original_nonzero_x_squareclasses`, which
  proves that a nonzero original-curve x-coordinate is of the form
  `t²`, `-t²`, `7t²`, or `-7t²`;
* `rational_quartic_cover` and `original_forbidden_squareclasses`, which
  explicitly clear denominators and exclude the four forbidden classes.

These do **not** prove `(E)`; the remaining formal gaps are the global
isogeny homomorphisms and rank/descent theorem, Mordell–Weil/torsion
reduction and the bound (or a different self-contained descent proving
`(E)`).

## 5. An adjacent-center warning

Another four-group pattern, all with index product `3769920` and
product of distances from `1` equal to `3667950`, is

```
(51,210,352), (55,144,476), (56,136,495), (66,96,595).
```

Its grouped products have shape `0,31,37,72` with positive common scale
`2*n*d*(n+d)`. But that square configuration is **not** impossible:

\[
 3^2+31\cdot136=65^2,\quad
 3^2+37\cdot136=71^2,\quad
 3^2+72\cdot136=99^2.
\]

These identities and the group-product identities are kernel-checked in
`Erdos672TwoCenterObstacles.lean`. The example is **not** an Erdős 672
counterexample, and does not assert that the grouped products themselves
are realized by those particular squares. It shows that merely finding four
aligned groups for a pair of centers does not automatically give a
Fermat-type square contradiction; extra global/curve information is needed.

## 6. Remaining unrestricted gaps and verification

The selected model is not known for arbitrary actual row centers. Even the
full-row two-center specializations require the specific center gaps and
fit conditions above. Actual hypothetical products may have many independent
centers; neither the new grouping nor the previous local classifications
forces them into these families. Removing this obstruction, or producing a
real positive primitive AP counterexample, remains necessary to decide
`Spec.lean`. Odd prime powers beyond cubes also remain unformalized in the
new family.

Reproduction from `/workspace/leanproject`:

```
lake build Submission.Erdos672TwoCenterSquareAffine \
           Submission.Erdos672TwoCenterCubicAffine \
           Submission.Erdos672TwoCenterClassDescent \
           Submission.Erdos672TwoCenterObstacles
sha256sum Submission/Spec.lean
```

The build succeeds. The audited theorems' `#print axioms` reports use only
Lean's standard `[propext, Classical.choice, Quot.sound]` (some use fewer),
with no `sorryAx`; explicit hypotheses are of course still hypotheses.
`Spec.lean` SHA-256 remains
`3d21bb22f2f2cfaf822d3184dda937a2f9f5cf26bba25ba79ff3596b5d812832`.
