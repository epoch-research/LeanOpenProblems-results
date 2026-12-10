import Submission.Geometry.Basic

/-! # Arithmetic of the sixth turns -/
namespace Erdos508.Geometry
open Complex

theorem sixth_re : (sixth : ℂ).re = 1/2 := by
  rw [sixth, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; simp [Real.cos_pi_div_three]
theorem sixth_im : (sixth : ℂ).im = Real.sqrt 3/2 := by
  rw [sixth, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; simp [Real.sin_pi_div_three]
theorem sixth_sq : (sixth : ℂ)^2 = (sixth:ℂ)-1 := by
  apply Complex.ext <;> simp [pow_two, mul_re, mul_im, sixth_re, sixth_im] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
theorem sixth_cube : (sixth : ℂ)^3 = -1 := by linear_combination ((sixth:ℂ)+1)*sixth_sq
theorem sixth_pow_six : sixth^6 = 1 := by
  apply Circle.ext; simp only [Circle.coe_pow, Circle.coe_one, show (6:ℕ)=3*2 by decide, pow_mul, sixth_cube]; norm_num

theorem hex_add (i j : Fin 6) : hex (i+j) = hex i * hex j := by
  simp only [hex, Fin.val_add, ← pow_eq_pow_mod _ sixth_pow_six, pow_add]
@[simp] theorem hex_zero : hex 0 = 1 := by simp [hex]
@[simp] theorem hex_one : hex 1 = sixth := by simp [hex]
theorem hex_two : (hex 2:ℂ) = (sixth:ℂ)-1 := sixth_sq
theorem hex_three : (hex 3:ℂ) = -1 := sixth_cube
theorem hex_four : (hex 4:ℂ) = -(sixth:ℂ) := by
  change (sixth:ℂ)^4 = _; rw [pow_succ,sixth_cube]; ring
theorem hex_five : (hex 5:ℂ) = 1-(sixth:ℂ) := by
  change (sixth:ℂ)^5 = _; linear_combination ((sixth:ℂ)^2)*sixth_cube - sixth_sq

theorem hex_next_sub (i : Fin 6) : (hex (i+1):ℂ) - hex i = hex (i+2) := by
  rw [hex_add,hex_add, Circle.coe_mul,Circle.coe_mul,hex_one,hex_two]; ring
theorem hex_prev_sub (i : Fin 6) : (hex (i+5):ℂ) - hex i = hex (i+4) := by
  rw [hex_add,hex_add, Circle.coe_mul,Circle.coe_mul,hex_five,hex_four]; ring
theorem hex_opp (i : Fin 6) : (hex (i+3):ℂ) = -(hex i:ℂ) := by
  rw [hex_add,Circle.coe_mul,hex_three]; ring
theorem hex_neighbor_sum (i : Fin 6) : (hex (i+5):ℂ) + hex (i+1) = hex i := by
  rw [hex_add,hex_add, Circle.coe_mul,Circle.coe_mul,hex_five,hex_one]; ring

theorem star_coe_mul_self (u : Circle) : star (u:ℂ)*(u:ℂ) = 1 := by
  simp [Complex.conj_mul', Circle.norm_coe]
theorem turn_det (u : Circle) (p q : ℂ) : (star ((u:ℂ)*p)*((u:ℂ)*q)).im = (star p*q).im := by
  rw [star_mul, show star p*star (u:ℂ)*((u:ℂ)*q) = (star (u:ℂ)*(u:ℂ))*(star p*q) by ring,
    star_coe_mul_self, one_mul]

end Erdos508.Geometry
