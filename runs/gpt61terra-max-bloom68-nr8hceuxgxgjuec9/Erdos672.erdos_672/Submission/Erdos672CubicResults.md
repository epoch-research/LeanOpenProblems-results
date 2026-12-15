# Cubes in arithmetic progression: formal results and scope

## Main theorem

`Submission/Erdos672CubicDescent.lean` imports only Mathlib and proves

```lean
Erdos672CubicDescent.rational_cubes_in_arithmetic_progression
  (a b c : ℚ) (h : a^3+c^3=2*b^3) :
  (a=b ∧ b=c) ∨ (b=0 ∧ a= -c)
```

This is unconditional, including the zero and signed cases.  The development
also proves that `(3,0)` is the only affine rational point on
`Y² = X³ - 27` (`mordell_minus_twentyseven_rational_point`).

### Descent mechanism

Translate to `E: y² = x(x²+9x+27)` and use its partner
`E': v² = u(u²-18u-27)`.  The development proves the squareclass restriction
from coprime integral numerator/denominator models.  On `E`, nonzero `x` is
positive and its class is `1` or `3`.  On `E'`, classes `3` and `-1` are
excluded using the primitive quartic and kernel-checked computations modulo
9 and 27; the remaining classes are `1` and `-3`.  Translation by the
rational two-torsion point changes a representative to class `1` when
needed.

The explicit rational isogeny lifts show that every nonzero class-1 point on
`E` has a nonzero class-1 half.  A separate kernel-checked modulo-8 quartic
calculation gives `v₂(x)<0` for such a point, and the explicit duplication
formula gives `v₂(dupX x)=v₂(x)-2`.  Strong induction on the natural number
`-v₂(x)` rules out these points.  This is a formal infinite descent, not a
rank or torsion assertion imported from an external computer algebra system.
The usual rational map from `a³+c³=2b³` to `Y²=X³-27` finishes the proof.

A second explicit polynomial map from `y²=x³+1` to `Y²=X³-27` gives the
stronger theorem `positive_rational_AP_product_not_multiple_three`: three
positive, nonconstant rational AP terms never have an `l`th-power product
when `3 ∣ l`.  It assumes no coprimality.

## Applications

* `Submission/Erdos672CubicApplications.lean` proves
  `Erdos672CubicApplications.erdos672_three_multiple_three`:

  ```lean
  (l : ℕ) → 3 ∣ l → Erdos672.Erdos672With 3 l
  ```

  The closed instances `erdos672_three_three` and `erdos672_three_nine` are
  also provided.  In fact the natural three-term product theorem needs no
  coprimality.  Length 3 is a genuine instance of the specified predicate,
  but is outside the original conjecture's `k ≥ 4` range.

* The same file proves the no-common-power-class obstruction and shows that
  the six relative indices `{0,3,5,9,10,12}` and, separately,
  `{5,6,9,10,15,18}` have non-`l`th-power product for positive rational
  start and step and `3 ∣ l`.  Substituting a translated start and a positive
  multiple of the step gives the corresponding translated/dilated blocks.
  These are selected-block obstructions, not claims that every full product
  of the corresponding length is noncubic.

* `Submission/Erdos672CubicCommonAnchor.lean` proves, for `k ≥ 22` and
  `3 ∣ l`, that there is no common index `j < k` such that every prime
  valuation row modulo `l` is either zero or agrees off `j` with the row of
  valuations of the distances `|i-j|`.  This is
  `no_universal_anchor_multiple_three`; it requires positive start and step
  but neither a perfect-product hypothesis nor coprimality.  The center entry
  is unrestricted.  The proof uses six offsets around an interior center,
  or six suitable offsets at either edge.

* `Submission/Erdos672CubicMixedAnchor.lean` combines that result with the
  existing independently proved prime-row theorem.  For a hypothetical
  primitive `l`th-power product with `k ≥ 22` and `3 ∣ l`,
  `perfect_power_requires_another_anchor` shows that every proposed center
  is incompatible with some nonzero prime row whose center is different.
  `perfect_power_requires_two_nonzero_small_rows` gives two distinct such
  primes below `k`.  These are necessary conditions; mixed anchors are not
  excluded.

No odd-exponent `k = 4` instance or unrestricted all-`k,l` result is claimed.
The original `Submission/Spec.lean` was not edited (SHA-256
`3d21bb22f2f2cfaf822d3184dda937a2f9f5cf26bba25ba79ff3596b5d812832`).
The application file imports the specification only to state the instance,
via the independently proved `ExploreAP.erdos_formula_iff`; neither admitted
specification theorem is a dependency.

## Reproduction and axiom audit

```sh
lake build Submission.Erdos672CubicDescent \
  Submission.Erdos672CubicApplications \
  Submission.Erdos672CubicCommonAnchor \
  Submission.Erdos672CubicMixedAnchor
lake env lean Submission/Erdos672CubicAudit.lean
```

The audit prints the axiom dependencies for the main theorem, the curve and
product classifications, the specification instances, the two sparse-block
results, the common-anchor and mixed-anchor results, and their imported
bridges.  On this build every printed dependency list is exactly
`[propext, Classical.choice, Quot.sound]`.  In particular none contains
`sorryAx` or a nonstandard computation axiom.  The new Lean files contain no
admitted proof, custom axiom, or unsafe/native decision command.  Build
warnings about the pre-existing admitted declarations in `Spec.lean` do not
mean those declarations are used; the dependency audit checks this.
