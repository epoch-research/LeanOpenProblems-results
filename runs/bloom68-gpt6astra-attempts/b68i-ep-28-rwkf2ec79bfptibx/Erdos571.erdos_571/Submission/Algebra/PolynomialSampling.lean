/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.Algebra.PolynomialSamplingMoments
import Submission.Algebra.PolynomialSamplingExceptional

/-!
# Dense finite-field box-polynomial samples avoiding a hypersurface

The main API is `exists_dense_avoiding`. For a finite field `K`, `a ≤ b`, `0 < b`,
`1 ≤ d`, a nonzero polynomial `Δ` in the variables
`Fin a × (Fin (2*b) → Fin (d+1))`, and

* `16 ≤ Fintype.card K`,
* `4 * Δ.totalDegree ≤ Fintype.card K`,

it produces a coefficient tuple `c` with `eval c Δ ≠ 0` and
`(Fintype.card K)^(2*b-a) ≤ 2 * (zeroSet c).card`.
The latter is exactly the desired half-mean density bound. The point type
`Fin (2*b) → K` is the affine space of ordered potential edges between two tagged
copies of `Fin b → K`; no identification under swapping endpoints is made.
`pairPointEquiv`, `zeroPairs_card`, and `exists_dense_pairs_avoiding` provide an
explicit ordered-pair interface. Graph packaging is deliberately left to the
graph development.

`polynomial c i` is the actual multivariate polynomial whose coefficients are
`c (i,m)` for every box monomial `m`. `mem_zeroSet_iff` connects the finite zero
set with these polynomials. There is no total-degree truncation or omitted
coefficient. The finite sample space is the full function type `Coefficients`,
so uniform sampling means independent uniform coefficients.

The proof computes exact first and second central moments using only finite
rational sums, then combines counting Chebyshev with Schwartz–Zippel. In
particular, it does not rely on a first-moment-only density argument, Lang–Weil,
measure theory, characteristic two, or completion of general interpolation.
The auxiliary theorem `exists_dense_avoiding_of_lt` allows any number `n` of
variables with `a < n`; `a = 0` is permitted throughout.
`exists_dense_avoiding_map` also accepts a fixed certificate over a base field,
with the size threshold expressed in terms of its original total degree.
-/

noncomputable section

namespace Erdos571Proof.PolynomialSampling

open Finset

variable {K : Type*} [Field K] [Fintype K] {a n d : ℕ}

/-- Membership in the sampled common zero set, expressed using actual polynomials. -/
theorem mem_zeroSet_iff (c : Coefficients K a n d) (z : Fin n → K) :
    z ∈ zeroSet c ↔ ∀ i, MvPolynomial.eval z (polynomial c i) = 0 := by
  rw [mem_zeroSet]
  simp only [funext_iff, Pi.zero_apply, eval_polynomial]

set_option backward.isDefEq.respectTransparency false in
/-- The rational cardinality of the zero set is the sum of edge indicators. -/
theorem zeroSet_card_eq_sum (c : Coefficients K a n d) :
    ((zeroSet c).card : ℚ) = ∑ z, indicator (evaluate c z = 0) := by
  classical
  rw [sum_indicator]
  unfold zeroSet
  congr 1
  apply congrArg Finset.card
  ext z
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The probability of a fixed point being a common zero is `q^(-a)`, stated
as an unnormalized sum over all coefficient choices. -/
theorem sum_zeroIndicator (z : Fin n → K) :
    ∑ c : Coefficients K a n d, indicator (evaluate c z = 0) =
      Fintype.card (Coefficients K a n d) * ((Fintype.card K : ℚ) ^ a)⁻¹ := by
  classical
  rw [sum_indicator, ← div_eq_mul_inv]
  have hq : (Fintype.card K : ℚ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Fintype.card_pos : 0 < Fintype.card K))
  apply (eq_div_iff (pow_ne_zero _ hq)).2
  exact_mod_cast onePoint_fiber_card (a := a) (d := d) z 0

set_option backward.isDefEq.respectTransparency false in
/-- Distinct potential edges have independent indicators, including when their
endpoints share coordinates. Only distinctness of the full ordered pair matters. -/
theorem sum_zeroIndicator_pair (hd : 1 ≤ d) (x y : Fin n → K) (hxy : x ≠ y) :
    ∑ c : Coefficients K a n d,
      indicator (evaluate c x = 0) * indicator (evaluate c y = 0) =
        Fintype.card (Coefficients K a n d) * (((Fintype.card K : ℚ) ^ a)⁻¹) ^ 2 := by
  classical
  simp only [indicator_mul]
  rw [sum_indicator, inv_pow, ← div_eq_mul_inv]
  have hq : (Fintype.card K : ℚ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Fintype.card_pos : 0 < Fintype.card K))
  apply (eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hq))).2
  exact_mod_cast twoPoint_fiber_card (a := a) hd x y hxy 0 0

/-- Simplifying the mean without any negative or truncated exponent ambiguity. -/
theorem mean_eq_pow (ha : a ≤ n) :
    (Fintype.card (Fin n → K) : ℚ) * ((Fintype.card K : ℚ) ^ a)⁻¹ =
      (Fintype.card K : ℚ) ^ (n - a) := by
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [← div_eq_mul_inv]
  have hq : (Fintype.card K : ℚ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Fintype.card_pos : 0 < Fintype.card K))
  apply (div_eq_iff (pow_ne_zero _ hq)).2
  rw [← pow_add, Nat.sub_add_cancel ha]

/-- Exact first moment: the average common-zero count is `q^(n-a)`. -/
theorem zeroSet_mean (ha : a ≤ n) :
    ∑ c : Coefficients K a n d, ((zeroSet c).card : ℚ) =
      Fintype.card (Coefficients K a n d) * (Fintype.card K : ℚ) ^ (n - a) := by
  simpa only [← zeroSet_card_eq_sum, mean_eq_pow ha] using
    mean_sum (fun (c : Coefficients K a n d) z => evaluate c z = 0)
      (((Fintype.card K : ℚ) ^ a)⁻¹) sum_zeroIndicator

/-- Exact unnormalized variance: `card Coefficients * μ * (1 - q^(-a))`. -/
theorem zeroSet_variance (hd : 1 ≤ d) (ha : a ≤ n) :
    ∑ c : Coefficients K a n d,
      (((zeroSet c).card : ℚ) - (Fintype.card K : ℚ) ^ (n - a)) ^ 2 =
        Fintype.card (Coefficients K a n d) * (Fintype.card K : ℚ) ^ (n - a) *
          (1 - ((Fintype.card K : ℚ) ^ a)⁻¹) := by
  simpa only [← zeroSet_card_eq_sum, mean_eq_pow ha] using
    variance_sum (fun (c : Coefficients K a n d) z => evaluate c z = 0)
      (((Fintype.card K : ℚ) ^ a)⁻¹) sum_zeroIndicator (sum_zeroIndicator_pair hd)

/-- The variance bound `Var(X) ≤ μ`, in purely finite-sum form. -/
theorem zeroSet_variance_le (hd : 1 ≤ d) (ha : a ≤ n) :
    ∑ c : Coefficients K a n d,
      (((zeroSet c).card : ℚ) - (Fintype.card K : ℚ) ^ (n - a)) ^ 2 ≤
        Fintype.card (Coefficients K a n d) * (Fintype.card K : ℚ) ^ (n - a) := by
  rw [zeroSet_variance hd ha]
  have hp : (0 : ℚ) ≤ ((Fintype.card K : ℚ) ^ a)⁻¹ := by positivity
  have hM : (0 : ℚ) ≤
      Fintype.card (Coefficients K a n d) * (Fintype.card K : ℚ) ^ (n - a) := by positivity
  nlinarith [mul_nonneg hM hp]

/-- General coefficient-space sampling theorem for `a < n` variables.
The conclusion is integral and division-free: at least half the mean many zeros
remain while avoiding any fixed nonzero exceptional polynomial. -/
theorem exists_dense_avoiding_of_lt (ha : a < n) (hd : 1 ≤ d)
    (Δ : MvPolynomial (CoefficientIndex a n d) K) (hΔ : Δ ≠ 0)
    (hq : 16 ≤ Fintype.card K) (hdeg : 4 * Δ.totalDegree ≤ Fintype.card K) :
    ∃ c : Coefficients K a n d,
      MvPolynomial.eval c Δ ≠ 0 ∧ Fintype.card K ^ (n - a) ≤ 2 * (zeroSet c).card := by
  classical
  have hμnat : 16 ≤ Fintype.card K ^ (n - a) :=
    hq.trans (Nat.le_pow (Nat.sub_pos_of_lt ha))
  have hμ : (16 : ℚ) ≤ (Fintype.card K : ℚ) ^ (n - a) := by exact_mod_cast hμnat
  have hB : 4 * ((exceptionalSet Δ).card : ℚ) ≤ Fintype.card (Coefficients K a n d) := by
    have h := exceptional_card_le_quarter Δ hΔ hdeg
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin] at h ⊢
    exact_mod_cast h
  obtain ⟨c, hc, hcount⟩ := exists_large_outside
    (fun c : Coefficients K a n d => ((zeroSet c).card : ℚ))
    ((Fintype.card K : ℚ) ^ (n - a)) (exceptionalSet Δ) hμ
    (zeroSet_variance_le hd ha.le) hB
  refine ⟨c, ?_, ?_⟩
  · simpa only [mem_exceptionalSet] using hc
  · exact_mod_cast hcount

/-- **Finite-field random polynomial density lemma.** For `a ≤ b`, `0 < b`, and
box degree `d ≥ 1`, if `q ≥ max(16, 4*totalDegree Δ)`, there is a coefficient choice
outside `Δ = 0` with at least `q^(2*b-a)/2` zero pairs. This works over every finite
field and includes `a = 0`. See `mem_zeroSet_iff` for the polynomial interpretation. -/
theorem exists_dense_avoiding {b : ℕ} (hab : a ≤ b) (hb : 0 < b) (hd : 1 ≤ d)
    (Δ : MvPolynomial (CoefficientIndex a (2 * b) d) K) (hΔ : Δ ≠ 0)
    (hq : 16 ≤ Fintype.card K) (hdeg : 4 * Δ.totalDegree ≤ Fintype.card K) :
    ∃ c : Coefficients K a (2 * b) d,
      MvPolynomial.eval c Δ ≠ 0 ∧ Fintype.card K ^ (2 * b - a) ≤ 2 * (zeroSet c).card :=
  exists_dense_avoiding_of_lt (by omega) hd Δ hΔ hq hdeg

/-- Ordered-pair form of the density lemma, ready to be used as the edge set
of a graph on two tagged copies of `Fin b → K`. -/
theorem exists_dense_pairs_avoiding {b : ℕ} (hab : a ≤ b) (hb : 0 < b) (hd : 1 ≤ d)
    (Δ : MvPolynomial (CoefficientIndex a (2 * b) d) K) (hΔ : Δ ≠ 0)
    (hq : 16 ≤ Fintype.card K) (hdeg : 4 * Δ.totalDegree ≤ Fintype.card K) :
    ∃ c : Coefficients K a (2 * b) d,
      MvPolynomial.eval c Δ ≠ 0 ∧ Fintype.card K ^ (2 * b - a) ≤ 2 * (zeroPairs c).card := by
  simpa only [zeroPairs_card] using exists_dense_avoiding hab hb hd Δ hΔ hq hdeg

/-- A fixed certificate over a base field can be used over any finite extension
(or any finite field admitting the indicated homomorphism). Its nonzeroness and
total degree are preserved under the coefficient inclusion. Thus the threshold
can be chosen using the original certificate, before the finite field varies. -/
theorem exists_dense_avoiding_map {F : Type*} [Field F] (φ : F →+* K)
    {b : ℕ} (hab : a ≤ b) (hb : 0 < b) (hd : 1 ≤ d)
    (Δ : MvPolynomial (CoefficientIndex a (2 * b) d) F) (hΔ : Δ ≠ 0)
    (hq : 16 ≤ Fintype.card K) (hdeg : 4 * Δ.totalDegree ≤ Fintype.card K) :
    ∃ c : Coefficients K a (2 * b) d,
      MvPolynomial.eval₂ φ c Δ ≠ 0 ∧ Fintype.card K ^ (2 * b - a) ≤ 2 * (zeroSet c).card := by
  have hΔK : MvPolynomial.map φ Δ ≠ 0 := by
    intro h
    apply hΔ
    apply MvPolynomial.map_injective φ φ.injective
    simpa using h
  have hdegree : (MvPolynomial.map φ Δ).totalDegree = Δ.totalDegree := by
    simp only [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective Δ φ.injective]
  obtain ⟨c, hc, hcount⟩ := exists_dense_avoiding hab hb hd
    (MvPolynomial.map φ Δ) hΔK hq (by simpa only [hdegree] using hdeg)
  exact ⟨c, by simpa only [MvPolynomial.eval_map] using hc, hcount⟩

end Erdos571Proof.PolynomialSampling
