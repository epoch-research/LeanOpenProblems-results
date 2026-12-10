import Submission.HNWork.MicroSites

/-! # Rounding physical sites to a Gaussian-rational mesh -/

noncomputable section
open Complex
namespace HNWork.Micro
open HNWork.Stationary

def meshR (d : ℕ) : Ω := (d : Ω)⁻¹
def meshI (d : ℕ) : Ω := (⟨I, algClosure_I⟩ : Ω) / d

def digitR (d : ℕ) (a : Ω) : ℤ := round (d * (a:ℂ).re)
def digitI (d : ℕ) (a : Ω) : ℤ := round (d * (a:ℂ).im)

def residual (d : ℕ) (a : Ω) : Ω := a - (digitR d a • meshR d + digitI d a • meshI d)

@[simp] theorem norm_meshR (d : ℕ) : ‖meshR d‖ = 1/(d:ℝ) := by
  change ‖(d:ℂ)⁻¹‖ = _; simp [one_div]
@[simp] theorem norm_meshI (d : ℕ) : ‖meshI d‖ = 1/(d:ℝ) := by
  change ‖I/(d:ℂ)‖ = _; simp

theorem norm_residual (d : ℕ) (hd : 0 < d) (a : Ω) : ‖residual d a‖ ≤ 1/(d:ℝ) := by
  let z : ℂ := (d:ℂ)*a - ((digitR d a:ℂ) + (digitI d a:ℂ)*I)
  have he : (residual d a : ℂ) = z / d := by
    simp [residual, meshR, meshI, zsmul_eq_mul, z]
    field_simp [show (d:ℂ) ≠ 0 by exact_mod_cast hd.ne']
  change ‖(residual d a : ℂ)‖ ≤ _
  rw [he, norm_div, Complex.norm_natCast]
  gcongr
  apply (Complex.norm_le_abs_re_add_abs_im z).trans
  have hr : z.re = d * (a:ℂ).re - digitR d a := by simp [z, Complex.mul_re]
  have hi : z.im = d * (a:ℂ).im - digitI d a := by simp [z, Complex.mul_im]
  rw [hr, hi, digitR, digitI]
  linarith [abs_sub_round (d * (a:ℂ).re), abs_sub_round (d * (a:ℂ).im)]

theorem digits_le (d : ℕ) (a : Ω) : |(digitR d a:ℝ)| + |(digitI d a:ℝ)| ≤ 2*d*‖a‖+1 := by
  have h (x : ℝ) : |(round (d*x):ℝ)| ≤ d*|x|+1/2 := by
    have hh := abs_add_le (d*x) ((round (d*x):ℝ)-d*x)
    rw [add_sub_cancel, abs_sub_comm (round (d*x):ℝ), abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)] at hh
    linarith [abs_sub_round (d*x)]
  change |(round (d*(a:ℂ).re):ℝ)| + |(round (d*(a:ℂ).im):ℝ)| ≤ 2*d*‖(a:ℂ)‖+1
  have hr := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (a:ℂ)) (Nat.cast_nonneg (α := ℝ) d)
  have hi := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm (a:ℂ)) (Nat.cast_nonneg (α := ℝ) d)
  linarith [h (a:ℂ).re, h (a:ℂ).im]

end HNWork.Micro
