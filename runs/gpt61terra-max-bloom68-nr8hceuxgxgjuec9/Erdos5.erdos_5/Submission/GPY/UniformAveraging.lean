import Mathlib

/-!
# Averaging uniform pointwise errors over growing finite sets

A uniform `o(1)` pointwise error remains `o(1)` after summing over a set
whose cardinality is bounded by a fixed multiple of the normalizing scale.
This elementary lemma separates the analytic GPY local evaluations from
their combinatorial aggregation.
-/

open Filter Finset
open scoped Topology BigOperators

namespace GPY.UniformAveraging

/-- Uniform pointwise convergence to zero passes through normalized finite
sums when the number of summands is `O(D)`. -/
theorem tendsto_normalized_uniform_sum {α : Type*} [DecidableEq α]
    (P : ℕ → Finset α) (D : ℕ → ℝ) (f : ℕ → α → ℝ) (C : ℝ)
    (hC : 0 ≤ C)
    (hD : ∀ᶠ X : ℕ in atTop, 0 < D X)
    (hcard : ∀ᶠ X : ℕ in atTop, ((P X).card : ℝ) ≤ C * D X)
    (hpoint : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      ∀ a ∈ P X, |f X a| ≤ ε) :
    Tendsto (fun X : ℕ => (∑ a ∈ P X, f X a) / D X) atTop (𝓝 0) := by
  classical
  apply Metric.tendsto_nhds.2
  intro ε hε
  let e : ℝ := ε / (C + 1)
  have hCp : 0 < C + 1 := by linarith
  have he : 0 < e := by dsimp [e]; positivity
  have heC : C * e < ε := by
    dsimp [e]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hCp).2
    nlinarith
  filter_upwards [hD, hcard, hpoint e he] with X hDX hc hp
  have hsum : |∑ a ∈ P X, f X a| ≤ ((P X).card : ℝ) * e := by
    calc
      _ ≤ ∑ a ∈ P X, |f X a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ P X, e := Finset.sum_le_sum hp
      _ = _ := by simp
  have hbound : |∑ a ∈ P X, f X a| ≤ (C * D X) * e :=
    hsum.trans (mul_le_mul_of_nonneg_right hc he.le)
  have hnorm : |(∑ a ∈ P X, f X a) / D X| ≤ C * e := by
    rw [abs_div, abs_of_pos hDX]
    apply (div_le_iff₀ hDX).2
    nlinarith
  change |(∑ a ∈ P X, f X a) / D X - 0| < ε
  simpa only [sub_zero] using hnorm.trans_lt heC

/-- The same result for the difference of two uniformly close families. -/
theorem tendsto_normalized_uniform_difference {α : Type*} [DecidableEq α]
    (P : ℕ → Finset α) (D : ℕ → ℝ) (f g : ℕ → α → ℝ) (C : ℝ)
    (hC : 0 ≤ C)
    (hD : ∀ᶠ X : ℕ in atTop, 0 < D X)
    (hcard : ∀ᶠ X : ℕ in atTop, ((P X).card : ℝ) ≤ C * D X)
    (hpoint : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      ∀ a ∈ P X, |f X a - g X a| ≤ ε) :
    Tendsto (fun X : ℕ =>
      (∑ a ∈ P X, f X a) / D X - (∑ a ∈ P X, g X a) / D X) atTop (𝓝 0) := by
  have h := tendsto_normalized_uniform_sum P D (fun X a => f X a - g X a) C hC hD hcard hpoint
  simpa only [Finset.sum_sub_distrib, sub_div] using h

#print axioms tendsto_normalized_uniform_sum
#print axioms tendsto_normalized_uniform_difference

end GPY.UniformAveraging
