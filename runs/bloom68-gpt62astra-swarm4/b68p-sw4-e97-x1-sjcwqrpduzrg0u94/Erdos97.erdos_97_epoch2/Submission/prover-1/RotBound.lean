import Mathlib

/-! # Localizing support on a finite regular rotation orbit

`score h u a k` is the functional with normal `u` evaluated at `a` rotated
through `2*k*h`. The main lemmas are `far_four`, `lt_endpoints_of_phase`,
and `lt_endpoint_of_boundaries`. None uses a table of rotation indices.
-/

namespace E97Core.RotBound
open Real
open scoped ComplexConjugate

/-- Half the angular spacing of the orbit. -/
noncomputable def halfStep (n : ℕ) : ℝ := π / n

/-- This is definitionally `rot (2*k)` when `h` is the angle in CoreData. -/
noncomputable def spin (h : ℝ) (k : ℤ) : ℂ :=
  Complex.exp ((↑((2*k : ℤ) : ℝ) * (h : ℂ)) * Complex.I)

/-- Support in direction `u` on the rotated copy of `a`. -/
noncomputable def score (h : ℝ) (u a : ℂ) (k : ℤ) : ℝ :=
  (conj u * (spin h k * a)).re

@[simp] theorem score_zero (h : ℝ) (u a : ℂ) : score h u a 0 = (conj u * a).re := by
  simp [score, spin]

/-- A slope bounds the (absolute) true angle, not just its tangent. -/
theorem abs_arg_le_slope {z : ℂ} (hr : 0 < z.re) : |z.arg| ≤ |z.im| / z.re := by
  have ht := Real.le_tan (abs_nonneg z.arg) (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hr))
  rcases lt_or_ge z.im 0 with hi | hi
  · have ha := abs_of_neg (Complex.arg_neg_iff.mpr hi)
    simpa only [ha, Real.tan_neg, Complex.tan_arg, abs_of_neg hi, neg_div] using ht
  · have ha := abs_of_nonneg (Complex.arg_nonneg_iff.mpr hi)
    simpa only [ha, Complex.tan_arg, abs_of_nonneg hi] using ht

theorem abs_arg_le_of_cartesian {z : ℂ} {t : ℝ} (hr : 0 < z.re) (hi : |z.im| ≤ t*z.re) :
    |z.arg| ≤ t := (abs_arg_le_slope hr).trans ((div_le_iff₀ hr).mpr hi)

theorem abs_arg_lt_of_cartesian {z : ℂ} {t : ℝ} (hr : 0 < z.re) (hi : |z.im| < t*z.re) :
    |z.arg| < t := (abs_arg_le_slope hr).trans_lt ((div_lt_iff₀ hr).mpr hi)

private noncomputable def wave (h θ : ℝ) (k : ℤ) : ℝ := Real.cos (θ + 2*((k:ℝ)*h))

private lemma spin_exp (h : ℝ) (k : ℤ) :
    spin h k = Complex.exp (↑(2 * ((k:ℝ)*h)) * Complex.I) := by
  unfold spin; push_cast; ring_nf

private lemma score_wave (h : ℝ) (u a : ℂ) (k : ℤ) :
    score h u a k = (‖u‖*‖a‖) * wave h (a.arg-u.arg) k := by
  simp only [score, wave, spin_exp, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_add,
    Real.cos_sub, Real.sin_sub]
  rw [← Complex.norm_mul_cos_arg u, ← Complex.norm_mul_sin_arg u,
    ← Complex.norm_mul_cos_arg a, ← Complex.norm_mul_sin_arg a]
  ring

private lemma score_wave' (h : ℝ) (u a : ℂ) (k : ℤ) :
    score h u a k = ‖conj u * a‖ * wave h (conj u * a).arg k := by
  have eqn : score h u a k = score h 1 (conj u * a) k := by simp [score, mul_left_comm]
  rw [eqn, score_wave]; simp

private lemma step_pos (n : ℕ) [NeZero n] : 0 < halfStep n :=
  div_pos Real.pi_pos (Nat.cast_pos.mpr (NeZero.pos n))

private lemma count_mul_step (n : ℕ) [NeZero n] : (n : ℝ) * halfStep n = π :=
  mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))

theorem score_periodic (n : ℕ) [NeZero n] (u a : ℂ) :
    Function.Periodic (score (halfStep n) u a) (n : ℤ) := by
  intro k
  simp only [score_wave, wave, Int.cast_add, Int.cast_natCast, add_mul, count_mul_step]
  rw [mul_add, ← add_assoc, Real.cos_add_two_pi]

/-- Score at the usual `val` agrees with score at the centered representative. -/
theorem score_centered {n : ℕ} [NeZero n] (u a : ℂ) (k : ZMod n) :
    score (halfStep n) u a k.val = score (halfStep n) u a k.valMinAbs := by
  rw [ZMod.val_eq_ite_valMinAbs]; split_ifs
  · simp
  · exact score_periodic n u a _

/-- A lower bound on centered magnitude means staying away from both ends of
    the ordinary interval of residues. Valid also for even `n`. -/
theorem centered_far_iff {n m : ℕ} [NeZero n] (k : ZMod n) :
    (m : ℤ) ≤ |k.valMinAbs| ↔ m ≤ k.val ∧ k.val+m ≤ n := by
  have hlt := k.val_lt
  rw [ZMod.valMinAbs_def_pos]; split_ifs
  · rw [abs_of_nonneg (Int.natCast_nonneg _)]; omega
  · rw [abs_of_nonpos (show (k.val : ℤ) - (n : ℤ) ≤ 0 by omega)]; omega

private lemma angular_range {n m : ℕ} [NeZero n] (k : ZMod n) (hk : (m : ℤ) ≤ |k.valMinAbs|) :
    (m : ℝ)*halfStep n ≤ (k.val : ℝ)*halfStep n ∧
      (k.val : ℝ)*halfStep n + (m : ℝ)*halfStep n ≤ π := by
  obtain ⟨lo,hi⟩ := (centered_far_iff k).mp hk
  constructor
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast lo) (step_pos n).le
  · rw [← add_mul, ← count_mul_step n]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (step_pos n).le

/-- The two half-angle conditions place `y` further from the positive axis
    than `x`. Fold the upper half of the period back onto `[0,π]`. -/
private lemma cos_lt_of_mid {x y : ℝ} (d₀ : 0 < y-x) (dπ : y-x < 2*π)
    (s₀ : 0 < y+x) (sπ : y+x < 2*π) : Real.cos y < Real.cos x := by
  rw [← Real.cos_abs x]
  by_cases hy : y ≤ π
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hy (abs_lt.mpr ⟨by linarith, by linarith⟩)
  · rw [← Real.cos_two_pi_sub y]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
      (abs_lt.mpr ⟨by linarith, by linarith⟩)

private lemma cos_lt_center {θ t r : ℝ} (hc : |θ| < r) (lo : r ≤ t) (hi : t+r ≤ π) :
    Real.cos (θ+2*t) < Real.cos θ := by
  obtain ⟨hl,hr⟩ := abs_lt.mp hc
  apply cos_lt_of_mid <;> linarith

/-- If the two arguments differ by less than `m` half-steps, every index of
    centered magnitude at least `m` loses strictly to the *unrotated* point. -/
theorem lt_zero_of_phase {n m : ℕ} [NeZero n] {u a : ℂ} (hu : u ≠ 0) (ha : a ≠ 0)
    (hc : |a.arg-u.arg| < (m:ℝ)*halfStep n) (k : ZMod n) (hk : (m:ℤ) ≤ |k.valMinAbs|) :
    score (halfStep n) u a k.val < score (halfStep n) u a 0 := by
  obtain ⟨lo,hi⟩ := angular_range k hk
  simp only [score_wave, wave, Int.cast_natCast, Int.cast_zero, zero_mul, mul_zero, add_zero]
  exact mul_lt_mul_of_pos_left (cos_lt_center hc lo hi)
    (mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr ha))

/-- The two separate open `2h` cones give the requested strict four-step cut. -/
theorem far_four {n : ℕ} [NeZero n] {u a : ℂ} (hu : u ≠ 0) (ha : a ≠ 0)
    (cu : |u.arg| < 2*halfStep n) (ca : |a.arg| < 2*halfStep n)
    (k : ZMod n) (hk : 4 ≤ |k.valMinAbs|) :
    score (halfStep n) u a k.val < (conj u * a).re := by
  rw [← score_zero (halfStep n)]
  apply lt_zero_of_phase (m := 4) hu ha _ k hk
  obtain ⟨ul,ur⟩ := abs_lt.mp cu
  obtain ⟨al,ar⟩ := abs_lt.mp ca
  norm_num only [Nat.cast_ofNat]; exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma cos_lt_ends {θ t s h : ℝ} (hh : 0 < h) (hs : 0 ≤ s) (hc : |θ| < 2*s+h)
    (lo : s+h ≤ t) (hi : t+(s+h) ≤ π) :
    Real.cos (θ+2*t) < Real.cos (θ-2*s) ∨ Real.cos (θ+2*t) < Real.cos (θ+2*s) := by
  obtain ⟨hl,hr⟩ := abs_lt.mp hc
  rcases le_total 0 θ with hθ|hθ
  · left; apply cos_lt_of_mid <;> linarith
  · right; apply cos_lt_of_mid <;> linarith

private lemma wave_lt_ends {n m : ℕ} [NeZero n] {θ : ℝ} (hc : |θ| < (2*(m:ℝ)+1)*halfStep n)
    (k : ZMod n) (hk : ((m:ℤ)+1) ≤ |k.valMinAbs|) :
    wave (halfStep n) θ k.val < wave (halfStep n) θ (-(m:ℤ)) ∨
      wave (halfStep n) θ k.val < wave (halfStep n) θ (m:ℤ) := by
  have hkm : ((m+1:ℕ):ℤ) ≤ |k.valMinAbs| := by exact_mod_cast hk
  obtain ⟨lo,hi⟩ := angular_range k hkm
  simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hc lo hi
  rw [mul_assoc] at hc
  have h := cos_lt_ends (step_pos n) (mul_nonneg (Nat.cast_nonneg m) (step_pos n).le) hc lo hi
  simpa only [wave, Int.cast_neg, Int.cast_natCast, neg_mul, mul_neg, ← sub_eq_add_neg] using h

/-- The sharp endpoint comparison: with phase in the open `(2m+1)h` cone,
    any sector outside `[-m,m]` loses strictly to one of the endpoints. -/
theorem lt_endpoints_of_phase {n m : ℕ} [NeZero n] {u a : ℂ} (hu : u ≠ 0) (ha : a ≠ 0)
    (hc : |a.arg-u.arg| < (2*(m:ℝ)+1)*halfStep n) (k : ZMod n) (hk : (m:ℤ)+1 ≤ |k.valMinAbs|) :
    score (halfStep n) u a k.val < score (halfStep n) u a (-(m:ℤ)) ∨
      score (halfStep n) u a k.val < score (halfStep n) u a (m:ℤ) := by
  simpa only [score_wave, mul_lt_mul_iff_right₀ (mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr ha))]
    using wave_lt_ends hc k hk

/-- Every value is bounded by a value in the finite window `[-m,m]`. -/
theorem reduce_of_phase {n m : ℕ} [NeZero n] {u a : ℂ} (hu : u ≠ 0) (ha : a ≠ 0)
    (hc : |a.arg-u.arg| < (2*(m:ℝ)+1)*halfStep n) (k : ZMod n) :
    ∃ j : ℤ, |j| ≤ (m:ℤ) ∧ score (halfStep n) u a k.val ≤ score (halfStep n) u a j := by
  by_cases hf : (m:ℤ)+1 ≤ |k.valMinAbs|
  · rcases lt_endpoints_of_phase hu ha hc k hf with he|he
    · exact ⟨-(m:ℤ), by simp, he.le⟩
    · exact ⟨m, by simp, he.le⟩
  · exact ⟨k.valMinAbs, by omega, (score_centered u a k).le⟩

/-- Two separate `2h` argument bounds, without any boundary tests, give the
    five sectors `-2,-1,0,1,2`. They would not in general give only three. -/
theorem reduce_five {n : ℕ} [NeZero n] {u a : ℂ} (hu : u ≠ 0) (ha : a ≠ 0)
    (cu : |u.arg| < 2*halfStep n) (ca : |a.arg| < 2*halfStep n) (k : ZMod n) :
    ∃ j : ℤ, |j| ≤ 2 ∧ score (halfStep n) u a k.val ≤ score (halfStep n) u a j := by
  apply reduce_of_phase (m := 2) hu ha _ k
  have hc := (abs_sub a.arg u.arg).trans_lt (add_lt_add ca cu)
  norm_num; linarith only [hc, step_pos n]

/-- Cartesian-only interface. The sum of the two slope envelopes must be
    strictly less than the stated angular budget. -/
theorem reduce_of_cartesian {n m : ℕ} [NeZero n] {u a : ℂ} {tu ta : ℝ}
    (hu : 0 < u.re) (ha : 0 < a.re) (cu : |u.im| ≤ tu*u.re) (ca : |a.im| ≤ ta*a.re)
    (hc : ta+tu < (2*(m:ℝ)+1)*halfStep n) (k : ZMod n) :
    ∃ j : ℤ, |j| ≤ (m:ℤ) ∧ score (halfStep n) u a k.val ≤ score (halfStep n) u a j := by
  apply reduce_of_phase (fun e => hu.ne' (congrArg Complex.re e))
    (fun e => ha.ne' (congrArg Complex.re e)) _ k
  exact (abs_sub a.arg u.arg).trans_lt ((add_le_add (abs_arg_le_of_cartesian ha ca)
    (abs_arg_le_of_cartesian hu cu)).trans_lt hc)

/-- In the million-and-one orbit it is enough for each Cartesian slope to be
    at most `1/250000` in magnitude. No trigonometry remains in these premises. -/
theorem reduce_three_cartesian {u a : ℂ} (hu : 0 < u.re) (ha : 0 < a.re)
    (cu : |u.im| ≤ (1/250000)*u.re) (ca : |a.im| ≤ (1/250000)*a.re) (k : ZMod 1000001) :
    ∃ j : ℤ, |j| ≤ 1 ∧ score (halfStep 1000001) u a k.val ≤ score (halfStep 1000001) u a j := by
  apply reduce_of_cartesian (m := 1) hu ha cu ca _ k
  norm_num [halfStep]; linarith only [Real.pi_gt_three]

/-- The strict comparisons `-2 < -1` and `2 < 1` in *score* imply the needed
    phase cone, even though the two original arguments may be near the cut. -/
private lemma phase_of_boundaries {θ h : ℝ} (hh : 0 < h) (hθ : |θ| ≤ π)
    (hl : wave h θ (-2) < wave h θ (-1)) (hr : wave h θ 2 < wave h θ 1) : |θ| < 3*h := by
  have aux {x : ℝ} (hx : x ≤ π) (hx' : 3*h ≤ x) : Real.cos (x-2*h) ≤ Real.cos (x-4*h) := by
    rw [← Real.cos_abs (x-4*h)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩)
  simp only [wave, Int.cast_neg, Int.cast_ofNat, Int.cast_one, neg_mul, mul_neg, one_mul,
    ← mul_assoc, ← sub_eq_add_neg] at hl hr
  norm_num1 at hl hr
  obtain ⟨hθl,hθr⟩ := abs_le.mp hθ
  apply abs_lt.mpr
  constructor
  · by_contra! he
    have no := aux (x := -θ) (by linarith) (by linarith)
    rw [show -θ-2*h = -(θ+2*h) by ring, show -θ-4*h = -(θ+4*h) by ring, Real.cos_neg,
      Real.cos_neg] at no
    exact hr.not_ge no
  · exact lt_of_not_ge (fun he => hl.not_ge (aux hθr he))

/-- Boundary-test API for the three-sector window. No nonvanishing, coordinate
    or phase hypotheses: the two strict inequalities themselves suffice. -/
theorem lt_endpoint_of_boundaries {n : ℕ} [NeZero n] {u a : ℂ}
    (hl : score (halfStep n) u a (-2) < score (halfStep n) u a (-1))
    (hr : score (halfStep n) u a 2 < score (halfStep n) u a 1)
    (k : ZMod n) (hk : 2 ≤ |k.valMinAbs|) :
    score (halfStep n) u a k.val < score (halfStep n) u a (-1) ∨
      score (halfStep n) u a k.val < score (halfStep n) u a 1 := by
  have hp : 0 < ‖conj u * a‖ := by
    by_contra! he
    have hz := le_antisymm he (norm_nonneg _)
    simp only [score_wave', hz, zero_mul, lt_self_iff_false] at hl
  simp only [score_wave', mul_lt_mul_iff_right₀ hp] at hl hr ⊢
  have cone := phase_of_boundaries (step_pos n) (Complex.abs_arg_le_pi _) hl hr
  apply wave_lt_ends (m := 1) _ k hk
  norm_num; exact cone

/-- Including the near representatives themselves, the maximum is the maximum
    of exactly three displayed evaluations. The boundary tests are on `a` only. -/
theorem le_max_three {n : ℕ} [NeZero n] {u a : ℂ}
    (hl : score (halfStep n) u a (-2) < score (halfStep n) u a (-1))
    (hr : score (halfStep n) u a 2 < score (halfStep n) u a 1) (k : ZMod n) :
    score (halfStep n) u a k.val ≤ max (score (halfStep n) u a (-1))
      (max (score (halfStep n) u a 0) (score (halfStep n) u a 1)) := by
  by_cases hf : 2 ≤ |k.valMinAbs|
  · rcases lt_endpoint_of_boundaries hl hr k hf with he|he
    · exact he.le.trans (le_max_left ..)
    · exact he.le.trans ((le_max_right ..).trans (le_max_right ..))
  · rw [score_centered]
    have hb := abs_lt.mp (lt_of_not_ge hf)
    rcases (show k.valMinAbs = -1 ∨ k.valMinAbs = 0 ∨ k.valMinAbs = 1 by omega) with he|he|he
    · rw [he]; exact le_max_left ..
    · rw [he]; exact (le_max_left ..).trans (le_max_right ..)
    · rw [he]; exact (le_max_right ..).trans (le_max_right ..)

end E97Core.RotBound
