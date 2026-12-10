import Submission.Proof.ClassSmooth126Window

/-! # Numerical Fourier weights on the real reciprocal-modulus axis

Unlike a lookup table on `ZMod s`, these factors can also be evaluated at a
rounded owner. All estimates are on the nonaliased half circle, including its
endpoints. No primality, limit transform, or smooth interpolation of digits.
-/
namespace Erdos970.Research.ClassSmooth126
open Finset
noncomputable section

def wave (t : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ))
@[simp] theorem wave_zero : wave 0 = 1 := by simp [wave]
@[simp] theorem norm_wave (t : ℝ) : ‖wave t‖ = 1 := Complex.norm_exp_I_mul_ofReal _
theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  unfold wave; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem wave_nat_mul (i : ℕ) (t : ℝ) : wave (i*t) = wave t ^ i := by
  unfold wave; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem char_int {s : ℕ} [NeZero s] (a : ℤ) : ZMod.stdAddChar (a : ZMod s) = wave ((a:ℝ)/s) := by
  rw [ZMod.stdAddChar_coe, wave]; congr 1; push_cast; ring

theorem wave_sub_le (x y : ℝ) : ‖wave x - wave y‖ ≤ 2 * Real.pi * |x-y| := by
  have he : wave x - wave y = (wave (x-y)-1) * wave y := by
    rw [sub_mul, one_mul, ← wave_add, sub_add_cancel]
  rw [he, norm_mul, norm_wave, mul_one]
  simpa only [wave, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)),
    abs_of_pos Real.pi_pos] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*(x-y)))

/-- Unnormalized long-interval geometric sum. -/
def geom (A : ℕ) (t : ℝ) : ℂ := ∑ i ∈ range A, wave t ^ i
/-- A short box of probability mass one. -/
def box (b : ℕ) (t : ℝ) : ℂ := geom (b+1) t / ((b:ℂ)+1)
/-- Real `u=1/s`, integer signed mode `h`. Only public numbers enter. -/
def numerical (N b k : ℕ) (h : ℤ) (u : ℝ) : ℂ :=
  (u : ℂ) * geom (width N b k) (-(h*u)) * box b (h*u) ^ k

@[simp] theorem geom_zero (A : ℕ) : geom A 0 = A := by simp [geom]
@[simp] theorem box_zero (b : ℕ) : box b 0 = 1 := by
  simp only [box, geom_zero, Nat.cast_add, Nat.cast_one]; apply div_self; exact_mod_cast Nat.succ_ne_zero b
@[simp] theorem numerical_zero (N b k : ℕ) (u : ℝ) : numerical N b k 0 u = (u:ℂ) * width N b k := by simp [numerical]

theorem norm_geom_le (A : ℕ) (t : ℝ) : ‖geom A t‖ ≤ A := calc
  _ ≤ ∑ i ∈ range A, ‖wave t ^ i‖ := norm_sum_le ..
  _ = _ := by simp [norm_pow]

theorem norm_box_le (b : ℕ) (t : ℝ) : ‖box b t‖ ≤ 1 := by
  rw [box, norm_div, ← Nat.cast_one (R := ℂ), ← Nat.cast_add, Complex.norm_natCast,
    div_le_one (by positivity)]
  exact norm_geom_le _ _

theorem chord (t : ℝ) (hh : 2*|t| ≤ 1) : 4*|t| ≤ ‖wave t - 1‖ := by
  rw [wave, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2),
    show 2*Real.pi*t/2 = Real.pi*t by ring]
  have hs := Real.le_sin_mul (x := 2*|t|) (by positivity) hh
  rw [show Real.pi/2*(2*|t|) = Real.pi*|t| by ring] at hs
  have hp : |Real.pi*t| ≤ Real.pi := by rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos,mul_nonneg (sub_nonneg.mpr (by linarith : |t|≤1)) Real.pi_pos.le]
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi hp, abs_mul, abs_of_pos Real.pi_pos]; linarith

/-- One discrete sinc estimate; there is no restriction on the box length. -/
theorem geom_sinc (A : ℕ) {t : ℝ} (ht : 0 < |t|) (hh : 2*|t| ≤ 1) :
    ‖geom A t‖ ≤ 1 / (2*|t|) := by
  have h := mul_le_mul_of_nonneg_left (chord t hh) (norm_nonneg (geom A t))
  rw [← norm_mul, geom, geom_sum_mul] at h
  have hi : ‖wave t ^ A - 1‖ ≤ 2 := by simpa [norm_pow, one_add_one_eq_two] using norm_sub_le (wave t^A) 1
  rw [le_div_iff₀ (by positivity)]
  change ‖∑ i ∈ range A, wave t ^ i‖ * (2*|t|) ≤ 1
  linarith [h.trans hi]

theorem box_sinc (b : ℕ) {t : ℝ} (ht : 0 < |t|) (hh : 2*|t| ≤ 1) :
    ‖box b t‖ ≤ 1 / (2*|t| *((b:ℝ)+1)) := by
  rw [box, norm_div, ← Nat.cast_one (R := ℂ), ← Nat.cast_add, Complex.norm_natCast, Nat.cast_add, Nat.cast_one, ← div_div]
  exact div_le_div_of_nonneg_right (geom_sinc _ ht hh) (by positivity)

/-- BV-sized coefficient with arbitrary extra powers of short-box decay. -/
theorem numerical_decay (N b k : ℕ) {h : ℤ} {u : ℝ} (hu : 0 < u) (hn : h ≠ 0)
    (hh : 2*|(h:ℝ)*u| ≤ 1) :
    ‖numerical N b k h u‖ ≤ 1/(2*|(h:ℝ)|) * (1/(2*|(h:ℝ)*u| *((b:ℝ)+1)))^k := by
  have ht : 0 < |(h:ℝ)*u| := abs_pos.mpr (mul_ne_zero (by exact_mod_cast hn) hu.ne')
  have hg := geom_sinc (width N b k) (t := -((h:ℝ)*u)) (by simpa using ht) (by simpa using hh)
  simp only [abs_neg] at hg
  rw [numerical, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu, norm_pow]
  apply mul_le_mul _ (pow_le_pow_left₀ (norm_nonneg _) (box_sinc _ ht hh) _) (by positivity) (by positivity)
  calc _ ≤ u * (1/(2*|(h:ℝ)*u|)) := mul_le_mul_of_nonneg_left hg hu.le
       _ = _ := by rw [abs_mul, abs_of_pos hu]; field_simp

theorem numerical_bv (N b k : ℕ) {h : ℤ} {u : ℝ} (hu : 0 < u) (hn : h ≠ 0)
    (hh : 2*|(h:ℝ)*u| ≤ 1) : ‖numerical N b k h u‖ ≤ 1/(2*|(h:ℝ)|) := by
  have ht : 0 < |(h:ℝ)*u| := abs_pos.mpr (mul_ne_zero (by exact_mod_cast hn) hu.ne')
  have hg := geom_sinc (width N b k) (t := -((h:ℝ)*u)) (by simpa using ht) (by simpa using hh)
  simp only [abs_neg] at hg
  rw [numerical, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu, norm_pow]
  calc _ ≤ u * (1/(2*|(h:ℝ)*u|)) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hg hu.le)
             (pow_le_one₀ (norm_nonneg _) (norm_box_le ..)) (by positivity) (by positivity)
       _ = _ := by rw [abs_mul, abs_of_pos hu]; field_simp

end
end Erdos970.Research.ClassSmooth126
