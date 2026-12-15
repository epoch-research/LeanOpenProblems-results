import Submission.GPY.ModelIntegral

/-!
# The GPY pole kernel and its exact leading constants

After replacing the analytic Euler factor by its value at the origin and
zeta by its pole, the remaining double integral is exactly the model beta
kernel.  This file proves that algebraic identification and evaluates the
resulting mass and inside-shift constants.  It does not bound the error from
making those replacements in the actual local integral.
-/

open Complex Real Set Filter MeasureTheory intervalIntegral
open scoped Topology
set_option maxHeartbeats 5000000
namespace GPY.PoleKernel
open GPY.EulerAbsolute GPY.VerticalKernel GPY.MellinLaplace GPY.ModelIntegral
open GPY.BetaConstants GPY.LocalScaling

/-- The rational pole approximation to a two-weight GPY integrand. -/
noncomputable def poleIntegrand (d u v : ℕ) (c L t w : ℝ) : ℂ :=
  kernel (d + u) c (Real.exp (-L)) t * kernel (d + v) c (Real.exp (-L)) w *
    (line c t * line c w / (line c t + line c w)) ^ d

/-- The extra powers introduced by the pole ratio cancel the matching
powers in a vertical logarithmic-weight kernel. -/
theorem kernel_cancel (d u : ℕ) (c x t : ℝ) (hc : 0 < c) :
    kernel (d + u) c x t * (line c t) ^ d = kernel u c x t := by
  have hs : line c t ≠ 0 := Complex.ne_zero_of_re_pos (by simpa using hc)
  unfold kernel
  change (x : ℂ) ^ (-line c t) * (line c t)⁻¹ ^ ((d + u) + 1) *
    (line c t) ^ d = (x : ℂ) ^ (-line c t) * (line c t)⁻¹ ^ (u + 1)
  rw [show d + u + 1 = d + (u + 1) by omega, pow_add]
  have hcancel : (line c t)⁻¹ ^ d * (line c t) ^ d = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hs, one_pow]
  calc
    _ = (x : ℂ) ^ (-line c t) * ((line c t)⁻¹ ^ d * (line c t) ^ d) *
        (line c t)⁻¹ ^ (u + 1) := by ring
    _ = _ := by rw [hcancel]; ring

/-- For positive `d`, the pole approximation is the Laplace model kernel. -/
theorem poleIntegrand_eq_model (d u v : ℕ) (hd : 0 < d)
    (c L t w : ℝ) (hc : 0 < c) :
    poleIntegrand d u v c L t w = modelIntegrand (d - 1) u v c L t w := by
  unfold poleIntegrand modelIntegrand
  simp only [mul_pow, div_eq_mul_inv]
  have hcancel1 := kernel_cancel d u c (Real.exp (-L)) t hc
  have hcancel2 := kernel_cancel d v c (Real.exp (-L)) w hc
  rw [show d - 1 + 1 = d by omega]
  calc
    _ = (kernel (d + u) c (Real.exp (-L)) t * (line c t) ^ d) *
        (kernel (d + v) c (Real.exp (-L)) w * (line c w) ^ d) *
        (line c t + line c w)⁻¹ ^ d := by ring
    _ = _ := by rw [hcancel1, hcancel2]

/-- For positive pole degree, the pole kernel integrates to the exact
binomial/factorial coefficient. -/
theorem pole_integral (d u v : ℕ) (hd : 0 < d) (hu : 0 < u) (hv : 0 < v)
    (c L : ℝ) (hc : 0 < c) (hL : 0 < L) :
    mellinNorm ^ 2 * (∫ t : ℝ, ∫ w : ℝ, poleIntegrand d u v c L t w) =
      (((Nat.choose (u + v) u : ℝ) * L ^ (u + v + d) /
        ((u + v + d).factorial : ℝ) : ℝ) : ℂ) := by
  simp_rw [poleIntegrand_eq_model d u v hd c L _ _ hc]
  simpa only [show u + v + (d - 1) + 1 = u + v + d by omega] using
    double_model_integral (d - 1) u v hu hv c L hc hL

/-- At pole degree zero, the model factors into two independent vertical
integrals. -/
theorem pole_integral_zero (u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (c L : ℝ) (hc : 0 < c) (hL : 0 < L) :
    mellinNorm ^ 2 * (∫ t : ℝ, ∫ w : ℝ, poleIntegrand 0 u v c L t w) =
      (((Nat.choose (u + v) u : ℝ) * L ^ (u + v) /
        ((u + v).factorial : ℝ) : ℝ) : ℂ) := by
  simp only [poleIntegrand, Nat.zero_add, pow_zero, mul_one, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_mul_const]
  have hu' := vertical_exp_integral u hu c hc L 0
  have hv' := vertical_exp_integral v hv c hc L 0
  simp only [zero_sub, sub_zero, if_pos hL.le] at hu' hv'
  have hprod := congrArg₂ (fun x y : ℂ => x * y) hu' hv'
  have hbeta := congrArg Complex.ofReal (beta_gpy_constant_zero u v L)
  push_cast at hbeta hprod ⊢
  unfold mellinNorm
  calc
    _ = (((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, kernel u c (Real.exp (-L)) t)) *
        (((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ w : ℝ, kernel v c (Real.exp (-L)) w)) := by ring
    _ = _ := by
      push_cast
      exact hprod.trans hbeta

/-- A convenient uniform evaluation also covering the zero-degree case. -/
theorem pole_integral_all (d u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (c L : ℝ) (hc : 0 < c) (hL : 0 < L) :
    mellinNorm ^ 2 * (∫ t : ℝ, ∫ w : ℝ, poleIntegrand d u v c L t w) =
      (((Nat.choose (u + v) u : ℝ) * L ^ (u + v + d) /
        ((u + v + d).factorial : ℝ) : ℝ) : ℂ) := by
  cases d with
  | zero => simpa using pole_integral_zero u v hu hv c L hc hL
  | succ d => exact pole_integral (d + 1) u v (by omega) hu hv c L hc hL

/-- In the mass or outside-shift case, the pole model gives precisely the
GPY point-mass constant. -/
theorem mass_pole_integral (k ell : ℕ) (hell : 0 < ell)
    (c L : ℝ) (hc : 0 < c) (hL : 0 < L) :
    mellinNorm ^ 2 * (∫ t : ℝ, ∫ w : ℝ, poleIntegrand k ell ell c L t w) =
      ((pointMassConstant k ell * L ^ (k + 2 * ell) : ℝ) : ℂ) := by
  rw [pole_integral_all k ell ell hell hell c L hc hL]
  unfold pointMassConstant
  push_cast
  have he : ell + ell = 2 * ell := by omega
  rw [he, show 2 * ell + k = k + 2 * ell by omega]
  ring

/-- In the inside-shift case, including `k=1`, the pole model gives the
additional logarithm and precisely the GPY inside constant. -/
theorem inside_pole_integral (k ell : ℕ) (hk : 0 < k)
    (c L : ℝ) (hc : 0 < c) (hL : 0 < L) :
    mellinNorm ^ 2 * (∫ t : ℝ, ∫ w : ℝ,
      poleIntegrand (k - 1) (ell + 1) (ell + 1) c L t w) =
      ((pointInsideConstant k ell * L ^ (k + 2 * ell + 1) : ℝ) : ℂ) := by
  rw [pole_integral_all (k - 1) (ell + 1) (ell + 1) (by omega) (by omega) c L hc hL]
  rw [GPY.LocalConstants.pointInsideConstant_eq_binomial]
  push_cast
  have he : (ell + 1) + (ell + 1) = 2 * ell + 2 := by omega
  rw [he, show 2 * ell + 2 + (k - 1) = k + 2 * ell + 1 by omega]
  ring

#print axioms kernel_cancel
#print axioms poleIntegrand_eq_model
#print axioms pole_integral
#print axioms pole_integral_zero
#print axioms pole_integral_all
#print axioms mass_pole_integral
#print axioms inside_pole_integral
end GPY.PoleKernel
