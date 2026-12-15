# Erdős 672: an all-places counterexample to universal local rigidity

## Conclusion

The proposed common-anchor conclusion is **false if asserted for all lengths
and exponents**, even if one imposes all of the simultaneous fixed-coefficient
local equations at every prime, and also a positive real solution.  A minimal
example is

\[
 k=4,\qquad \ell=3,\qquad (a_0,a_1,a_2,a_3)=(9,4,1,6),\qquad
 \prod_i a_i=216=6^3.                                      \tag{1}
\]

The coefficients are positive, cube-free and supported only on `2,3<4`.
Their two nonzero valuation rows are

\[
 (v_2(a_i))_i=(0,2,0,1)=R(2,1),\qquad
 (v_3(a_i))_i=(2,0,0,1)=R(3,0).                          \tag{2}
\]

The first has anchor set exactly `{1}` and the second exactly `{0}`.  Hence
there is **no** index `j` for which each row is zero or `R(p,j)`.

At **every finite prime simultaneously**, the exact rational point

\[
 n=9,\quad d=-5,\quad (x_0,x_1,x_2,x_3)=(1,1,-1,-1)   \tag{3}
\]

satisfies `n+i*d=a_i*x_i^3`: its terms are `9,4,-1,-6`.
It is primitive, since `gcd(9,5)=1`, and all four `x_i` are p-adic units at
every prime.  At the real place choose `n=d=1` and positive real cube roots

\[
 (x_0^3,x_1^3,x_2^3,x_3^3)=(1/9,1/2,3,2/3).             \tag{4}
\]

Thus the requested local solutions are all nontrivial, all terms are nonzero,
and the real terms and roots are positive.  For an even stronger certificate,
Section 3 also supplies local solutions with `d` a p-adic unit at **every**
prime.

The finite-place point (3) is **not** a positive progression: `d<0` and the
last two terms are negative.  It is not a counterexample to Erdős 672.  Nor is
this a counterexample to the usual Hasse principle for the underlying
projective curve, which has the rational point (3).  The obstruction is to
combining independent finite-place information and the positive-real
condition into a common positive rational point.

For the character test of `Erdos672Odd35to37.md`, let `Q>3` be any prime
with `Q=1 mod 3`.  Then `Q>=7`, all four terms of (3) are `Q`-units, and

\[
 t\equiv -9/5\pmod Q,\quad c=\chi_Q(-5),\quad
 \chi_Q(a_i)=c\,\chi_Q(t+i) \quad(0\le i<4).             \tag{5}
\]

The equality follows directly from `9-5i=a_i x_i^3`; no zero term has to be
omitted.  Consequently **every** such auxiliary-prime test passes, even if
all auxiliary primes are used.  The same fixed rational `t` gives all of
them; this is not merely a choice of unrelated residues at different primes.

This does **not** contradict the certified `k=35,36,37`, `ell=5,7` character
lemma in that note, and it does not establish or refute a suitably restricted
rigidity theorem for the unresolved ranges such as `k>=35`.  It rules out the
unqualified all-`k`, all-exponent local-rigidity shortcut.  A full proof
would need a range-specific rigidity theorem and/or genuinely global input.

For this particular tuple there is no hidden gcd-normalization loophole: a
**positive rational** solution would give a positive primitive integer
cube-product counterexample at `k=4`.  To see this, multiply `n,d` by a
rational cube to clear all denominators, and let `g=gcd(n,d)`, `N=n/g`,
`D=d/g`.  For every `p>=5`, both `v_p(n)` and `v_p(n+d)` are multiples of 3,
so their minimum `v_p(g)` is a multiple of 3.  At 2, if `N+D` were odd then
`T_1/g` and `T_3/g` would both be units, contradicting their valuation
residues 2 and 1.  Hence `N,D` are both odd and `v_2(g)=v_2(T_0)=0 mod 3`.
At 3, if `N` were a unit then `T_0/g` and `T_3/g` would both be units,
contradicting valuation residues 2 and 1.  Thus `3|N`, `3∤D`, and
`v_3(g)=v_3(T_1)=0 mod 3`.  Therefore `g` is a cube, and dividing by `g`
preserves the cube-product property; a rational cube root of an integer is
an integer.  The known cubic `k=4` exclusion is cited in
`Erdos672Global.md`; it is external background and is **not needed** for the
counterexample or the certificates here.

## 1. Exhaustive row search at k=4

Define `R(p,j)` as in the cited note, and allow the zero row.  For `p=2`, the
first power larger than `k-1` is 4, and every residue is an index.  For
`p=3`, the corresponding power is 9.  The shallow residues `4,5,6,7,8`
have valuation sums `1,1,2,1,1`, respectively.  Thus for exponents `2,3,5`
the only retained shallow case is `p=3, ell=2, z=6`; its row already equals
`R(3,0)=R(3,3)`.  If `p|d`, the row is zero.  Hence the following row
enumeration really does cover all rows from primitive local progressions with
product valuation divisible by `ell`, not just deep residues.

| `ell` | distinct 2-row options | distinct 3-row options | mixed arrays |
|---:|---:|---:|---:|
| 2 | 3 | 2 | 0 |
| 3 | 5 | 3 | 6 |
| 5 | 5 | 3 | 6 |

Here a mixed array has no common anchor even after allowing zero rows.  For
`ell=2`, the nonzero 2-rows have anchor sets `{0,2}` and `{1,3}`; the
nonzero 3-row has anchor set `{0,3}`, so no mixed array is possible.

For cubes, the six mixed arrays are listed below.  If the 3-row is anchored
at `j_3=0`, a primitive 3-adic solution has `3∤d`, `9|n`, and the two
3-unit equations imply

\[
 2a_1/a_2\in\{1,-1\}\pmod9.                              \tag{6}
\]

Indeed `T_2/T_1=2 mod 9` and a 3-adic unit cube is `±1 mod 9`.  For
`j_3=3`, reflection gives the test `2a_2/a_1 in {1,-1} mod 9`.  All the
fractions below are in `(Z/9Z)^*`.

| `j_2` | `j_3` | coefficients | necessary mod-9 residue | result |
|---:|---:|:---|---:|:---|
| 0 | 3 | `(12,1,2,9)` | 4 | impossible at 3 |
| 1 | 0 | `(9,4,1,6)` | 8 | all-place solution (3)–(4) |
| 1 | 3 | `(3,4,1,18)` | 5 | impossible at 3 |
| 2 | 0 | `(18,1,4,3)` | 5 | impossible at 3 |
| 2 | 3 | `(6,1,4,9)` | 8 | reflected all-place solution |
| 3 | 0 | `(9,2,1,12)` | 4 | impossible at 3 |

The reflected signed point is `n=-6,d=5,x=(-1,-1,1,1)`; its positive-real
point again uses `n=d=1`.

For fifth powers the six mixed coefficient tuples are

\[
\begin{gathered}
 (48,1,2,81),\ (81,16,1,6),\ (3,16,1,162),\\
 (162,1,16,3),\ (6,1,16,81),\ (81,2,1,48).
\end{gathered}
\]

All six fail even the following **necessary** 5-adic test.  A fifth power
modulo 25 is either zero (for an argument divisible by 5) or belongs to
`H={1,7,18,24}`.  Exhaust all 600 pairs `(n,d) mod 25` not both divisible
by 5 and require `n+i*d` to belong to `{0} union a_i H` for each `i`.  The
number of witnesses is zero for each tuple.  This is only a small-length
classification, not a claim about fifth powers at larger lengths.

## 2. One common positive integer pair for any finite set of tests

The local obstruction is stronger than merely allowing unrelated local
`n,d`.  Let `S` be **any** finite set of primes and put

\[
 R=\prod_{p\in S\cup\{2,3\}}p^5.
\]

Choose a prime `q>max({5} union S)` and choose a positive `h` with

\[
 h\equiv(q-4)R^{-1}\pmod{q^2};\qquad M=Rh,\quad n=9,\quad d=M-5. \tag{7}
\]

Then `n,d>0` and `gcd(n,d)=1`, since `3|M`.  For the signs `s_i` from
(3),

\[
 \frac{n+id}{a_i}=s_i^3+\frac{iM}{a_i}.                 \tag{8}
\]

For every `p in S` and `i>0`, the perturbation has `p`-valuation at least
3; for `i=0` it is zero.  At `s_i` the derivative of `X^3` is 3, so the
Hensel inequality `v_p(error)>2v_p(3)` holds.  Thus **the same positive
primitive integer pair** in (7) satisfies all four equations over `Q_p`, with
unit roots, for every `p in S`.  The positive real equations are also
soluble.  This works for any finite collection of complete local tests, not
just the particular character tests.

Nevertheless the constructed AP is definitely **not** a global cube-product
counterexample: `n+d=M+4=q mod q^2`, while the other terms are
`9(1-i) mod q` and are `q`-units.  Its full product has `v_q=1`.  At this
new prime the actual cube-free coefficient pattern is not (1); the finite
local tests do not control that prime.  This explicitly exhibits the remaining
global gap.

## 3. Finite-prime certificate and an explicit Weil bound

Point (3) already certifies all finite primes, so a Weil bound is logically
unnecessary.  The following redundant certificate gives the requested
independent large-prime argument, and also ensures `d` is a local unit.

* At `p=2,3`, use the exact point (3); `d=-5` and all `x_i` are units.
* At `p=5`, take `n=d=1`.  The four equations have roots
  `(x_0,x_1,x_2,x_3)=(4,2,2,4) mod 5`.  All are nonzero and all derivatives
  `3a_i x_i^2` are nonzero mod 5; Hensel lifts them to 5-adic unit roots.
* For every prime `7<=p<521`, use (3).  Both `n=9` and `d=-5`, and all
  `x_i`, are p-units.  The checker verifies all 97 primes below 521, including
  these 94 primes and the three bad/small ones.

For every prime `p>=5`, the projective curve `C` over `F_p` is

\[
 9X_0^3-8X_1^3+X_2^3=0,\qquad
 4X_1^3-2X_2^3+6X_3^3=0\quad\subset\mathbb P^3.          \tag{9}
\]

It is a smooth geometrically integral complete intersection of type `(3,3)`.
For smoothness, the four `a_i X_i^3` form an AP; at most one coordinate can
vanish because `0,1,2,3` are distinct mod `p`.  Inspection of the two
gradients then gives rank two.  For geometric integrality, set `X_0=1` and
`t=d/n`; the three Kummer functions `1+t,1+2t,1+3t` have distinct simple
zeros over the algebraic closure, and are independent modulo cubes.  Hence
their compositum has degree `3^3` and this chart is integral.  The complement
`X_0=0` is finite, so it cannot contain another curve component.  Adjunction
gives

\[
 g=1+\tfrac{3\cdot3}{2}(3+3-4)=10,\qquad
 \#C(\mathbb F_p)\ge p+1-20\sqrt p.                      \tag{10}
\]

For each of the four conditions `X_i=0`, the hyperplane section has at most
9 geometric points.  The condition `d=0` has at most `3^3=27` points: then
all `a_i X_i^3` are equal, and after setting `X_0=1` there are at most three
choices for each other coordinate.  Therefore at most `4*9+27=63` points
are excluded.  For `p>=521`,

\[
 p+1-20\sqrt p>63,\qquad
 (521-62)^2-400\cdot521=2281>0,                           \tag{11}
\]

and the corresponding squared inequality is increasing for `p>262`.  Thus
(10) supplies a point with `d` and every `X_i` nonzero.  Pick integer lifts
of `n,d` and lift all four nonzero cube roots separately by Hensel; the
coefficients are p-units and `p!=3`.  This proves primitive p-adic
solubility with `d` and all `x_i` units at every `p>=521`, independent of
(3).  The signed rational witness in fact works there too.

## 4. Scope and reproduction

The proof of the counterexample uses only the displayed identities, elementary
local arguments, and standard Hensel/Weil results.  The finite enumeration and
arithmetic checks use only the Python standard library:

```sh
python3 Submission/Erdos672LocalRigidityCheck.py
# Optional independent Sage audit of the curve and finite reductions:
sage Submission/Erdos672LocalRigidityAudit.sage
```

The Python program verifies all allowable `k=4` row options, the cubic and
fifth-power small-prime exclusions, the explicit counterexample and reflected
example, all 97 finite primes below the Weil cutoff, the cutoff arithmetic,
and two instances of the finite-set construction.  The separate Sage audit
checks smoothness over `Q`, degree 9, Hilbert polynomial `9t-9`, and smooth
reductions with explicit points at all 95 primes `5<=p<521`.  Neither program
claims to prove the Hasse–Weil theorem or the uniform genus and smoothness
claims by checking finitely many primes.  `Spec.lean` was not edited; its
SHA-256 remains
`3d21bb22f2f2cfaf822d3184dda937a2f9f5cf26bba25ba79ff3596b5d812832`.
