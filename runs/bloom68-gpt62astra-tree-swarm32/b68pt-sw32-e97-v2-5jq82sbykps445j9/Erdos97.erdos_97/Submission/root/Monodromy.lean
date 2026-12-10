import Submission.Poles
import Submission.TorusData
import Submission.PaletteCayley

/-! Identification of the two exact complex poles with the monodromy polynomial. -/
namespace Torus97
open Polynomial Complex Erdos97Palette
noncomputable section
private lemma cay_pair (t : ℝ) (z : ℂ) :
    (z-cay t)*(z-cay (-t)) = z^2 - 2*(((1-t^2)/(1+t^2):ℝ):ℂ)*z + 1 := by
  have h : ((1+t^2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hh : (1 - I*(t:ℂ))*(1 + I*(t:ℂ)) = ((1+t^2 : ℝ):ℂ) := by
    push_cast
    linear_combination - (t:ℂ)^2 * Complex.I_sq
  have hprod : (1-I*(t:ℂ))*(1+I*(t:ℂ))≠0 := hh.trans_ne h
  have hn := left_ne_zero_of_mul hprod
  have hp := right_ne_zero_of_mul hprod
  have hs : ((1+I*(t:ℂ))^2+(1-I*(t:ℂ))^2) = 2*((1-t^2 : ℝ):ℂ) := by
    push_cast
    linear_combination (2:ℂ)*(t:ℂ)^2*Complex.I_sq
  have eqs : cay t + cay (-t) = 2 * (((1-t^2)/(1+t^2):ℝ):ℂ) := by
    unfold cay; simp only [Complex.ofReal_neg, mul_neg, ←sub_eq_add_neg, sub_neg_eq_add]
    rw [div_add_div _ _ hn hp, hh, Complex.ofReal_div, ← mul_div_assoc, ← hs]; ring
  have eqp : cay t * cay (-t) = 1 := by
    unfold cay; simp only [Complex.ofReal_neg, mul_neg, ←sub_eq_add_neg, sub_neg_eq_add]; field_simp
  linear_combination - z * eqs + eqp

/-- The monodromy polynomial is an explicitly known product of four real quadratics. -/
theorem palette_base (z:ℂ) : (p0 eps vs).eval z =
    TorusPoles.evalQ 1 z * TorusPoles.evalQ 2 z * TorusPoles.evalQ 4 z * TorusPoles.evalQ 8 z := by
  classical
  simp only [p0, eval_prod, eval_mul, eval_sub, eval_X, eval_C, cay_pair]
  simp [Fin.prod_univ_succ, vs, eps,TorusPoles.evalQ,TorusPoles.g]
  norm_num
  ring

private lemma poly_conj (z : ℂ) : TorusPoles.poly.eval (star z) = star (TorusPoles.poly.eval z) := by
  simp [TorusPoles.evalQ]

theorem complex_poles : ∃ z : ℂ, (p0 eps vs).eval z = (p0 eps vs).eval 0 ∧
  (p0 eps vs).eval (star z) = (p0 eps vs).eval 0 ∧
  ‖z - poleApprox 0‖ ≤ 1 / (10:ℝ)^245 ∧ ‖star z - poleApprox 2‖ ≤ 1 / (10:ℝ)^245 := by
  obtain ⟨z,hz,hb⟩ := TorusPoles.pole
  have h1 : (p0 eps vs).eval 0 = 1 := by simp [palette_base,TorusPoles.evalQ]
  have h2 : TorusPoles.poly.eval (star z) = 0 := by rw [poly_conj,hz,star_zero]
  have hb0 : TorusPoles.approx = poleApprox 0 := rfl
  have hb2 : poleApprox 2 = star (poleApprox 0) := by
    apply Complex.ext <;> norm_num [poleApprox,apre,apim,Matrix.cons_val_two]
  rw [hb0, dist_eq_norm] at hb
  refine ⟨z, ?_, ?_, hb, ?_⟩
  · rw [h1, palette_base]
    exact sub_eq_zero.mp (TorusPoles.poly_eval z ▸ hz)
  · rw [h1, palette_base]
    exact sub_eq_zero.mp (TorusPoles.poly_eval (star z) ▸ h2)
  · rw [hb2, ←star_sub, norm_star]; exact hb

end
end Torus97
