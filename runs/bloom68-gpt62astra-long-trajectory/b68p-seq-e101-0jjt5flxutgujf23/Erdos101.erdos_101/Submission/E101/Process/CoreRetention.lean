import Submission.E101.Process.CorePeel

/-! # A positive-density finite source, without conditioning the base

Use the same two constants at all radii. Row packing pays for the discarded
oversize crops, and each peeled name pays for fewer than `θ*n` further rows.
The bounds use only first moments, including on the failure events.
-/
namespace E101.Process.Core
open MeasureTheory Filter Finset
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code} (D : IsDrawing μ gap X)
include D

theorem integral_charge {B θ : ℝ} (hB : 0 < B) (hθ : 0 ≤ θ) {n : ℕ} (h8 : 8 ≤ θ*n) :
    (4*(n : ℝ)^2) * (∫ z, liveAtZero (X z) ∂μ) ≤ (∫ z, ((crop gap B θ n (X z)).card : ℝ) ∂μ) +
      ((θ + 4/B)*n) * ∫ z, (crossingCount n (X z)).toReal ∂μ := by
  have hW (z : Ω) := card_le_card (filter_subset _ _ : liveRows n (X z) ⊆ square n)
  have hL := integrable_card (μ := μ) ((measurable_liveRows n).comp D.measurable) hW
  have hC := integrable_card (μ := μ) ((measurable_crop gap B θ n).comp D.measurable)
    (fun z => (card_le_card (crop_sub hθ n (X z))).trans (hW z))
  have hN := integrable_crossingCount D n
  simp only [Function.comp_apply] at hL hC
  rw [← integral_liveRows D,← integral_const_mul,← integral_add hC (hN.const_mul _)]
  apply integral_mono_ae hL (hC.add (hN.const_mul _))
  filter_upwards [D.valid,crossingCount_finite D n] with z hx hf using crop_charge hB hθ hx h8 hf

/-- In fact *all sufficiently large* radii retain in expectation at least
half of the original activity times the square's area. -/
theorem exists_dense_crops : ∃ B : ℝ, 0 < B ∧ ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ n : ℕ in atTop,
    (2*(∫ z, liveAtZero (X z) ∂μ)) * (n : ℝ)^2 ≤ ∫ z, ((crop gap B θ n (X z)).card : ℝ) ∂μ := by
  obtain ⟨K,hK,hN⟩ := exists_crossing_budget D
  let ρ := ∫ z, liveAtZero (X z) ∂μ
  have hρ : 0 < ρ := D.active
  let B := 4*K/ρ; let θ := ρ/K
  have hB : 0 < B := div_pos (by positivity) hρ
  have hθ : 0 < θ := div_pos hρ hK
  refine ⟨B,hB,θ,hθ,?_⟩
  have grow : Tendsto (fun n : ℕ => θ*(n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hθ
  filter_upwards [eventually_ge_atTop 1, grow.eventually_ge_atTop 8] with n hn h8
  have h := integral_charge D hB hθ.le h8
  have hm := mul_le_mul_of_nonneg_left (hN n hn) (show 0 ≤ (θ+4/B)*(n : ℝ) by positivity)
  have he : ((θ+4/B)*n)*(K*n) = 2*ρ*(n : ℝ)^2 := by dsimp [θ,B]; field_simp; ring
  rw [he] at hm
  change (4*(n : ℝ)^2)*ρ ≤ _ at h
  linarith only [h,hm]

end
end E101.Process.Core
