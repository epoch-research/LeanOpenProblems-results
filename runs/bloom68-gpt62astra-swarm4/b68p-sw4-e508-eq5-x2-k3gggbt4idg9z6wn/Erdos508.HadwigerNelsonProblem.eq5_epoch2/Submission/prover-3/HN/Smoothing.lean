import Submission.HN.SmoothingShell
import Submission.HN.SmoothingMask

/-! # Uniform energy of the thresholded circular means

`uniform_mask_energy_of_symbol_bound` is the scale-uniform analytic input for
the forest argument. Its only non-elementary hypothesis beyond the input data
is the indicated decay bound for `circleSymbol`.
-/

namespace HN.Smoothing
open Transition MeasureTheory Set Real
open scoped ENNReal

/-- A single explicit constant works for all choices of the five bounded Borel inputs,
centers, radii at most one, and subsets of inks. -/
theorem diskEnergy_of_symbol_estimate {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ R : ℝ, 0 < R → ∀ ξ : Plane, R * ‖ξ‖ * ‖circleSymbol R ξ‖^2 ≤ C)
    (f : Ink → Plane → ℝ) (hm : ∀ i, Measurable (f i)) (hf : ∀ i z, f i z ∈ Icc 0 1)
    (δ : ℝ) (x : Plane) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    DiskEnergy (sumMask (cutWeight (fun i ↦ circ (f i) 1) δ))
      ((25 / δ^2) * (radialConstant * C * (4 * π))) x r := by
  let q : Ink → Plane → ℝ := fun i ↦ circ (f i) 1 ∘ rescale x r
  have hq (i : Ink) : Measurable (q i) := (measurable_circ (hm i) 1).comp (by fun_prop [rescale])
  let B := radialConstant * C * (4 * π)
  have hE (i : Ink) : energy (q i) ≤ ENNReal.ofReal B :=
    energy_circ_rescale_le hC hb (hm i) (hf i) x hr hr'
  intro A
  calc
    _ ≤ ENNReal.ofReal (5 / δ^2) * ∑ i, energy (q i) := energy_mask_le q hq δ A
    _ ≤ ENNReal.ofReal (5 / δ^2) * ∑ _ : Ink, ENNReal.ofReal B := by gcongr with i; exact hE i
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, show Fintype.card Ink = 5 by decide, nsmul_eq_mul, Nat.cast_ofNat,
        ← ENNReal.ofReal_ofNat 5, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp only [B]; ring

/-- Scale-uniform estimate for clipped sums of weights of the radius-one circular means.
Only the symbol bound is assumed; no Fourier rules or density statements are hypotheses. -/
theorem uniform_mask_energy_of_symbol_bound
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ ξ : ℂ, R * ‖ξ‖ * ‖circleSymbol R ξ‖^2 ≤ C)
    (f : Ink → Plane → ℝ) (hm : ∀ i, Measurable (f i)) (hf : ∀ i z, f i z ∈ Icc 0 1)
    {δ : ℝ} (hδ : 0 < δ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (x : Plane) (r : ℝ), 0 < r → r ≤ 1 →
      ∀ A : Finset Ink, energy (sumMask (cutWeight (fun i ↦ circ (f i) 1) δ) A ∘ rescale x r) ≤
        ENNReal.ofReal M := by
  obtain ⟨C, hC, hs⟩ := hb
  have hK := radialConstant_pos
  refine ⟨_, ?_, fun x r hr hr' ↦ diskEnergy_of_symbol_estimate hC.le hs f hm hf δ x hr hr'⟩
  positivity

end HN.Smoothing
