import Submission.E138.FineCommon

/-! # The strong convexity gap on one short chord -/

namespace E138.FineCap
noncomputable section
open Set
open scoped ContDiff

/-- The difference between the affine interpolation of the endpoint values and
`f b` is at least `μ/2 * (b-a) * (e-b)`. The two gaps can be unequal. -/
theorem line_gap {f : ℝ → ℝ} {a b e μ : ℝ} (hf : ContDiff ℝ 2 f) (hab : a < b) (hbe : b < e)
    (hμ : ∀ t ∈ Icc a e, μ ≤ deriv (deriv f) t) :
    μ / 2 * (b-a) * (e-b) ≤ ((e-b)*(f a - f b) + (b-a)*(f e - f b)) / (e-a) := by
  let g (t : ℝ) := f t - μ/2*t*t
  have d₁ := hf.differentiable (by norm_num)
  have d₂ := hf.differentiable_deriv_two
  have hg₁ (t : ℝ) : HasDerivAt g (deriv f t - μ*t) t := by
    apply (d₁ t).hasDerivAt.sub
    apply (((hasDerivAt_id t).const_mul (μ/2)).mul (hasDerivAt_id t)).congr_deriv
    dsimp; ring
  have hg₂ (t : ℝ) : HasDerivAt (fun u => deriv f u - μ*u) (deriv (deriv f) t - μ) t := by
    apply (d₂ t).hasDerivAt.sub
    exact hasDerivAt_const_mul (x := t) μ
  have hconv : ConvexOn ℝ (Icc a e) g := convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc ..)
    (fun t _ => (hg₁ t).continuousAt.continuousWithinAt)
    (fun t _ => (hg₁ t).hasDerivWithinAt) (fun t _ => (hg₂ t).hasDerivWithinAt)
    (fun t ht => sub_nonneg.mpr (hμ t (interior_subset ht)))
  have hae := hab.trans hbe
  have hs := (div_le_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr hbe)).mp
    (hconv.slope_mono_adjacent (left_mem_Icc.mpr hae.le) (right_mem_Icc.mpr hae.le) hab hbe)
  apply (le_div_iff₀ (sub_pos.mpr hae)).mpr
  dsimp only [g] at hs
  linarith only [hs]

private theorem bin_width {Δ u w : ℝ} (hΔ : 0 < Δ) (h : ⌊u/Δ⌋ = ⌊w/Δ⌋) : |u-w| ≤ Δ := by
  have h' := Int.abs_sub_lt_one_of_floor_eq_floor h
  rw [← sub_div, abs_div, abs_of_pos hΔ, div_lt_one hΔ] at h'
  exact h'.le

variable {m : ℕ}

/-- Both occurrences use the *same* frozen coefficient `P.H x`, of either sign. -/
private theorem frozen_sub_le (P : FinePair m) (x u w : Vect m) {Δ : ℝ} (hΔ : 0 < Δ)
    (hF : ⌊P.F u / Δ⌋ = ⌊P.F w / Δ⌋) (hG : ⌊P.G u / Δ⌋ = ⌊P.G w / Δ⌋) :
    (P.G u - P.H x * P.F u) - (P.G w - P.H x * P.F w) ≤ (1 + P.bound)*Δ := by
  calc _ = (P.G u - P.G w) - P.H x * (P.F u - P.F w) := by ring
       _ ≤ |(P.G u - P.G w) - P.H x * (P.F u - P.F w)| := le_abs_self _
       _ ≤ |P.G u - P.G w| + |P.H x * (P.F u - P.F w)| := abs_sub ..
       _ ≤ Δ + P.bound * Δ := by
         rw [abs_mul]
         exact add_le_add (bin_width hΔ hG)
           (mul_le_mul (P.bounded x) (bin_width hΔ hF) (abs_nonneg _) P.bound_nonneg)
       _ = _ := by ring

/-- If the samples at times `0,b,e` are in the same two scalar bins, the
product of the adjacent displacements is small. Curvature is used only on
the chord of radius `P.radius`, with gauge frozen at its initial point `x`. -/
theorem chord_bound (P : FinePair m) (x v : Vect m) {b e Δ : ℝ}
    (hb : 0 < b) (hbe : b < e) (hr : e * ‖v‖ ≤ P.radius) (hΔ : 0 < Δ)
    (hF₀ : ⌊P.F x/Δ⌋ = ⌊P.F (x + b • v)/Δ⌋) (hG₀ : ⌊P.G x/Δ⌋ = ⌊P.G (x + b • v)/Δ⌋)
    (hF₁ : ⌊P.F (x + e • v)/Δ⌋ = ⌊P.F (x + b • v)/Δ⌋)
    (hG₁ : ⌊P.G (x + e • v)/Δ⌋ = ⌊P.G (x + b • v)/Δ⌋) :
    P.bend/2 * (b*‖v‖) * ((e-b)*‖v‖) ≤ (1+P.bound)*Δ := by
  let f (t : ℝ) := P.G (x + t • v) - P.H x * P.F (x + t • v)
  have hl : ContDiff ℝ ∞ (fun t : ℝ => x + t • v) := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hf : ContDiff ℝ ∞ f := (P.smoothG.comp hl).sub (contDiff_const.mul (P.smoothF.comp hl))
  have hcurv (t : ℝ) (ht : t ∈ Icc 0 e) : P.bend * ‖v‖^2 ≤ deriv (deriv f) t := by
    apply P.curved; rw [abs_of_nonneg ht.1]; exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)).trans hr
  have h₀ : f 0 - f b ≤ (1+P.bound)*Δ := by
    simpa [f] using frozen_sub_le P x x (x + b • v) hΔ hF₀ hG₀
  have h₁ : f e - f b ≤ (1+P.bound)*Δ := frozen_sub_le P x _ _ hΔ hF₁ hG₁
  have hgap := line_gap (contDiff_infty.mp hf 2) hb hbe hcurv
  calc P.bend/2 * (b*‖v‖) * ((e-b)*‖v‖) = P.bend*‖v‖^2/2 * (b-0) * (e-b) := by ring
       _ ≤ _ := hgap
       _ ≤ (1+P.bound)*Δ := by
         apply (div_le_iff₀ (sub_pos.mpr (hb.trans hbe))).mpr
         calc _ ≤ (e-b)*((1+P.bound)*Δ) + (b-0)*((1+P.bound)*Δ) := add_le_add
                     (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hbe.le))
                     (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hb.le))
              _ = _ := by ring

end
end E138.FineCap
