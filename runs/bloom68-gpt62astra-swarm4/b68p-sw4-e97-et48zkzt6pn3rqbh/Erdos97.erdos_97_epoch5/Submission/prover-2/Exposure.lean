import Submission.Realize

/-! # Strict comparison of two nearby polar support functions -/

open Filter
open scoped Topology

namespace E97

/-- Dividing the sine of the half-angle by the small parameter gives a finite limit.
Its square dominates the radial displacement of any two different types. -/
theorem comparison : Comparison := by
  intro h k x y f g f0 g0 df dg _ hgap
  let m : ℝ → ℝ := fun e => Real.sin ((g e - f e)/2)
  have dm : HasDerivAt m ((y-x)/2) 0 := by
    simpa [m,g0,f0] using ((dg.sub df).div_const 2).sin
  have m0 : m 0 = 0 := by simp [m,g0,f0]
  have hs : Tendsto (fun e => e⁻¹ * m e) (𝓝[>] 0) (𝓝 ((y-x)/2)) := by
    simpa [m0] using dm.tendsto_slope_zero_right
  have hc : ContinuousAt (radius k) 0 := by unfold radius; fun_prop
  have hr : Tendsto (radius k) (𝓝[>] 0) (𝓝 (1/2 : ℝ)) := by
    simpa [radius] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have less : (k-h)/16 < 1/2 * ((y-x)/2)^2 := by nlinarith [(abs_lt.mp hgap).1]
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0),
    (hr.mul (hs.pow 2)).eventually_const_lt less] with e he lim
  change 0 < e at he
  change (k-h)/16 < radius k e * (e⁻¹ * m e)^2 at lim
  have pos := mul_lt_mul_of_pos_left lim (sq_pos_of_pos he)
  have iden : e^2 * (radius k e * (e⁻¹ * m e)^2) = radius k e * (m e)^2 := by
    field_simp [he.ne']
  rw [iden] at pos
  have hcos : Real.cos (g e - f e) = 1 - 2 * (m e)^2 := by
    convert Real.cos_two_mul_eq_one_sub ((g e - f e)/2) using 2
    ring
  rw [hcos]; unfold radius at *; linarith only [pos]

end E97
