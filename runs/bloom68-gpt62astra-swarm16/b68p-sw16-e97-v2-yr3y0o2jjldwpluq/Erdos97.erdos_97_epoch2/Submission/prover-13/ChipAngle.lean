import FormalConjecturesUtil

/-! Exact unit chords near antipodal points of two concentric circles. -/

open Filter Real
open scoped Topology
namespace E97Angle
noncomputable section

/-- Radius at height `a`. -/
def R (a z : ℝ) : ℝ := 1/2 + z^2*a
/-- First-order phase scale. -/
def k : ℝ := 2 * Real.sqrt 2

private def den (a b z : ℝ) := 4 * R a z * R b z
private def num (a b z : ℝ) := 2*(a+b)+z^2*(a+b)^2
private def q (a b z : ℝ) := z * Real.sqrt (num a b z / den a b z)

/-- Signed angular displacement away from the antipodal direction on a unit edge. -/
def bend (a b z : ℝ) : ℝ := 2*Real.arcsin (q a b z)

@[simp] theorem R_zero (a : ℝ) : R a 0 = 1/2 := by simp [R]
@[simp] theorem bend_zero (a b : ℝ) : bend a b 0 = 0 := by simp [bend,q]

private theorem den_zero (a b : ℝ) : den a b 0 = 1 := by norm_num [den]
private theorem ratio_zero (a b : ℝ) : num a b 0 / den a b 0 = 2*(a+b) := by
  simp [num, den_zero]
private theorem ratio_diff (a b : ℝ) : DifferentiableAt ℝ (fun z ↦ num a b z / den a b z) 0 := by
  apply DifferentiableAt.div
  · unfold num; fun_prop
  · unfold den R; fun_prop
  · simp [den_zero]

/-- The derivative of the edge bend at the degenerate configuration. -/
theorem bend_deriv {a b t : ℝ} (hab : a+b=t^2) (ht : 0<t) :
    HasDerivAt (bend a b) (k*t) 0 := by
  have hz : 0 < 2 * (a+b) := by rw [hab]; positivity
  have hs := (ratio_diff a b).hasDerivAt.sqrt (by simpa only [ratio_zero] using hz.ne')
  have hq : HasDerivAt (q a b) (Real.sqrt 2 * t) 0 := by
    apply ((hasDerivAt_id (0:ℝ)).fun_mul hs).congr_deriv
    simp [ratio_zero,hab,Real.sqrt_mul (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_sq ht.le]
  have ha : HasDerivAt Real.arcsin 1 (q a b 0) := by
    simpa [q] using Real.hasDerivAt_arcsin (x:=0) (by norm_num) (by norm_num)
  apply ((ha.comp 0 hq).const_mul 2).congr_deriv
  unfold k; ring

/-- The exact law of cosines holds for every sufficiently small perturbation. -/
theorem bend_unit {a b : ℝ} (hab : 0 < a+b) :
    ∀ᶠ z in 𝓝 (0:ℝ),
      R a z ^2 + R b z ^2 - 2*R a z*R b z*Real.cos (Real.pi - bend a b z) = 1 := by
  have hd : ContinuousAt (den a b) 0 := by unfold den R; fun_prop
  have hr := (ratio_diff a b).continuousAt
  have hq : ContinuousAt (q a b) 0 := by
    exact continuousAt_id.mul hr.sqrt
  have hqz : q a b 0 = 0 := by simp [q]
  filter_upwards [hd.tendsto.eventually_const_lt (u:=0) (by norm_num [den_zero]),
      hr.tendsto.eventually_const_lt (u:=0) (by simpa only [ratio_zero] using (mul_pos (by norm_num : (0:ℝ)<2) hab)),
      hq.tendsto.eventually_lt_const (u:=1) (by rw [hqz]; norm_num),
      hq.tendsto.eventually_const_lt (u:=(-1)) (by rw [hqz]; norm_num)] with z hdpos hrpos hqhi hqlo
  rw [Real.cos_pi_sub, bend, Real.cos_two_mul_eq_one_sub, Real.sin_arcsin hqlo.le hqhi.le]
  have hqs : q a b z ^ 2 = z^2 * (num a b z / den a b z) := by
    rw [q,mul_pow,Real.sq_sqrt hrpos.le]
  rw [hqs]
  field_simp [hdpos.ne']
  simp only [den,num,R]; ring

end
end E97Angle
