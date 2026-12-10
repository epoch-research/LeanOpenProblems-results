import Submission.Coords

/-! Circle arithmetic for the common threefold rotation and the ordinary generator `zz`.
All statements use squared distances (including at scale zero). -/

namespace E97Cert
noncomputable section
open Complex (normSq)

theorem d_sq : d ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem three_halves_lt_d : 3 / 2 < d := Real.lt_sqrt_of_sq_lt (by norm_num)
theorem d_lt_two : d < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

@[simp] theorem star_w : star w = wc := by
  apply Complex.ext <;> simp [w, wc, neg_div]

@[simp] theorem star_wc : star wc = w := by rw [← star_w, star_star]

@[simp] theorem w_mul_w : w * w = wc := by
  apply Complex.ext <;> simp [w, wc, Complex.mul_re, Complex.mul_im] <;> nlinarith only [d_sq]

@[simp] theorem wc_mul_wc : wc * wc = w := by
  simpa only [star_mul, star_w, star_wc] using congrArg star w_mul_w

@[simp] theorem w_mul_wc : w * wc = 1 := by
  apply Complex.ext <;> simp [w, wc, Complex.mul_re, Complex.mul_im] <;> nlinarith only [d_sq]

@[simp] theorem wc_mul_w : wc * w = 1 := by rw [mul_comm, w_mul_wc]

@[simp] theorem normSq_star (z : ℂ) : normSq (star z) = normSq z := Complex.normSq_conj z

@[simp] theorem normSq_w : normSq w = 1 := by
  simp only [Complex.normSq_apply, w]; nlinarith only [d_sq]

@[simp] theorem normSq_wc : normSq wc = 1 := by rw [← star_w, normSq_star, normSq_w]

@[simp] theorem normSq_rot (o : ℕ) : normSq (rot o) = 1 := by
  match o with
  | 0 => exact Complex.normSq_one
  | 1 => exact normSq_w
  | _+2 => exact normSq_wc

/-- Compose label rotations before rescaling a row. -/
theorem rot_mul (o p : ℕ) (ho : o < 3) (hp : p < 3) :
    rot o * rot p = rot ((o+p)%3) := by
  interval_cases o <;> interval_cases p <;> norm_num [rot]

theorem normSq_scaled_sub (c p q : ℂ) :
    normSq (c*p - c*q) = normSq c * normSq (p-q) := by rw [← mul_sub, Complex.normSq_mul]

theorem normSq_rot_sub (o : ℕ) (p q : ℂ) :
    normSq (rot o*p - rot o*q) = normSq (p-q) := by simp [normSq_scaled_sub]

private theorem normSq_one_sub_w : normSq (1-w) = 3 := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, w]; nlinarith only [d_sq]

private theorem normSq_one_sub_wc : normSq (1-wc) = 3 := by
  rw [← star_w, ← star_one (R := ℂ), ← star_sub, normSq_star, normSq_one_sub_w]

/-- The two mates lie at the representative's own squared radius. -/
theorem own_w (p : ℂ) : normSq (p - w*p) = 3*normSq p := by
  rw [show p - w*p = (1-w)*p by ring, Complex.normSq_mul, normSq_one_sub_w]

theorem own_wc (p : ℂ) : normSq (p - wc*p) = 3*normSq p := by
  rw [show p - wc*p = (1-wc)*p by ring, Complex.normSq_mul, normSq_one_sub_wc]

/-- Move a rotation from the target to the source, reversing the chord. -/
theorem normSq_one_sub_w_mul (p : ℂ) : normSq (1-w*p) = normSq (p-wc) := by
  rw [show 1-w*p = -(w*(p-wc)) by rw [mul_sub, w_mul_wc]; ring,
    Complex.normSq_neg, Complex.normSq_mul, normSq_w, one_mul]

theorem normSq_one_sub_wc_mul (p : ℂ) : normSq (1-wc*p) = normSq (p-w) := by
  rw [show 1-wc*p = -(wc*(p-w)) by rw [mul_sub, wc_mul_w]; ring,
    Complex.normSq_neg, Complex.normSq_mul, normSq_wc, one_mul]

private theorem den_zz_ne (v : ℝ) : 1 + v^2 ≠ 0 := by positivity

theorem normSq_zz (v : ℝ) : normSq (zz v) = 1 - d*v/(1+v^2) := by
  simp only [Complex.normSq_apply, zz]
  field_simp [den_zz_ne v]
  ring_nf
  rw [d_sq]; ring

/-- Every ordinary generator, with either sign of parameter, hits `w`. -/
theorem zz_hit_w (v : ℝ) : normSq (zz v - w) = 3*normSq (zz v) := by
  rw [normSq_zz]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, zz, w]
  field_simp [den_zz_ne v]
  ring_nf
  rw [d_sq]; ring

theorem zz_hit_wc (v : ℝ) : normSq (zz v - wc) = 3/(1+v^2) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, zz, wc]
  field_simp [den_zz_ne v]
  ring_nf
  rw [d_sq]; ring

theorem scaled_zz_hit_w (P : ℂ) (v : ℝ) :
    normSq (P*zz v - w*P) = 3*normSq (P*zz v) := by
  rw [mul_comm w P, normSq_scaled_sub, zz_hit_w, Complex.normSq_mul]; ring

/-- `hh` is the small solution of the half-angle rational equation. -/
theorem hh_ratio (c : ℝ) (hc : 0 ≤ 1-4*c^2) : hh c/(1+(hh c)^2) = c := by
  set g := Real.sqrt (1-4*c^2) with hdef
  have hg : g^2 = 1-4*c^2 := Real.sq_sqrt hc
  have hn : 1 + g ≠ 0 := by dsimp [g]; positivity
  apply (div_eq_iff (den_zz_ne (hh c))).2
  unfold hh
  rw [← hdef]
  field_simp [hn]
  linear_combination -c * hg

end
end E97Cert
