import Submission.LatinStability713Normalize
import Submission.LatinStability713Concentration

/-! # Finite stability from near-maximum ordered intercalate count

`stability` is the finite epsilon--delta statement for a partial Latin array
of any **positive** order. `near_power` works on any nonempty finite index
type. A sufficient intercalate deficit is explicit; only the exceptional
probability has to shrink, not the metric tolerance in the group correction.

Dependencies (scratch modules only):
* `LatinStability713Exact`: exact regular group and exact order, independent
  of the quantitative argument.
* `LatinStability713Metric`, `LatinStability713Rounding`,
  `LatinStability713Involutions`, `LatinStability713Correction`: the finite
  Hamming metric, corrected quotient, three-quarters lemma and order bounds.
* `LatinStability713Array`, `LatinStability713Normalize`,
  `LatinStability713Concentration`: counts, relabeling and the Markov cut.
-/
noncomputable section
namespace LatinStability713

def stabilityRadius (δ : ℝ) : ℝ := min (δ/2) (1/100)

def stabilityEpsilon (δ : ℝ) : ℝ := (stabilityRadius δ)^2 / 1000000

theorem stabilityEpsilon_pos {δ : ℝ} (hd : 0 < δ) : 0 < stabilityEpsilon δ := by
  have hr : 0 < stabilityRadius δ := lt_min (by positivity) (by norm_num)
  unfold stabilityEpsilon; positivity

/-- From the raw count to the input to the finite group correction. -/
def PartialLatin.goodRows {U : Type*} [Fintype U] [Nonempty U] (A : PartialLatin U)
    {δ : ℝ} (hd : 0 < δ)
    (h : (1-stabilityEpsilon δ)*(Fintype.card U : ℝ)^3 ≤ A.intercalateCount) :
    GoodRows U (stabilityRadius δ) :=
  (A.complete h).normalize.relabel.concentrate (lt_min (by positivity) (by norm_num))
    (min_le_right _ _) le_rfl

/-- Quantitative stability at the count `m³`, in the normalization `m / 2^k`.
`k=0` is allowed. The estimate does not require a lower bound on positive `m`. -/
theorem near_power {U : Type*} [Fintype U] [Nonempty U] (A : PartialLatin U)
    {δ : ℝ} (hd : 0 < δ)
    (h : (1-stabilityEpsilon δ)*(Fintype.card U : ℝ)^3 ≤ A.intercalateCount) :
    ∃ k : ℕ, |(Fintype.card U : ℝ) / (2:ℝ)^k - 1| ≤ δ := by
  let ρ := stabilityRadius δ
  have hr : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hs : ρ ≤ 1/100 := min_le_right _ _
  have ht : ρ ≤ δ/2 := min_le_left _ _
  obtain ⟨k,h₁,h₂⟩ := (A.goodRows hd h).order_bounds hs
  change (1-ρ)*(Fintype.card U : ℝ) ≤ (2:ℝ)^k at h₁
  have hpos : 0 < (2:ℝ)^k := by positivity
  have low : 1-2*ρ ≤ (Fintype.card U : ℝ) / (2:ℝ)^k := (le_div_iff₀ hpos).2 h₂
  have high : (Fintype.card U : ℝ) / (2:ℝ)^k ≤ 1+2*ρ := by
    apply (div_le_iff₀ hpos).2
    apply le_of_mul_le_mul_left (a := 1-ρ) _ (by linarith only [hs])
    apply h₁.trans
    rw [← mul_assoc]
    conv_lhs => rw [← one_mul ((2:ℝ)^k)]
    gcongr; nlinarith only [mul_nonneg hr.le (show 0 ≤ 1-2*ρ by linarith only [hs])]
  exact ⟨k, abs_le.mpr ⟨by linarith only [low,ht], by linarith only [high,ht]⟩⟩

/-- Finite epsilon form, uniformly over all positive orders and all partial
Latin arrays. `intercalateCount` counts nondegenerate ordered triples `(r,s,c)`.
Without `0 < m` the assertion is false for the empty array and `δ < 1`. -/
theorem stability (δ : ℝ) (hd : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ m : ℕ, 0 < m → ∀ A : PartialLatin (Fin m),
      (1-ε)*(m:ℝ)^3 ≤ A.intercalateCount → ∃ k : ℕ, |(m:ℝ)/(2:ℝ)^k - 1| ≤ δ := by
  refine ⟨stabilityEpsilon δ, stabilityEpsilon_pos hd, ?_⟩
  intro m hm A h
  let : NeZero m := ⟨hm.ne'⟩
  simpa only [Fintype.card_fin] using near_power A hd (by simpa only [Fintype.card_fin] using h)

end LatinStability713
#print axioms LatinStability713.exact_order
#print axioms LatinStability713.PartialLatin.goodRows
#print axioms LatinStability713.near_power
#print axioms LatinStability713.stability
