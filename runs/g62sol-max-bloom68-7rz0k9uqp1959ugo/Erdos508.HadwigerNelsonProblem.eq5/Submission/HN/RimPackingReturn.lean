import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # Exact crossing and return of two unit rims

The centers here are `0` and a signed real displacement `d`. The angular lift uses
`arctan` on the right half-plane, so it has no argument branch cut. The estimates in
`hn-open-measure/fixed-rims.md`, §1, are made on this real lift.
-/

open Complex Set
open scoped ComplexConjugate

namespace HN.RimPacking

noncomputable section

local notation "α" => (Real.pi / 3)

private def n (t : ℝ) : ℂ := (Circle.exp t : ℂ)
private def base (d t : ℝ) : ℂ := 1 - (d : ℂ) * n (-t)
private def L (d t : ℝ) : ℝ := 1 - 2 * d * Real.cos t + d ^ 2
private def r (d t : ℝ) : ℝ := Real.sqrt (L d t)
private def w (d t : ℝ) : ℝ := r d t * Real.sqrt (4 - L d t)

/-- The positive-angle branch of the exact unit crossing from the rim of `0`
to the rim of `d`. The defining formula is used only for `|d| ≤ 1/20`. -/
def crossAngle (d t : ℝ) : ℝ :=
  t + Real.arctan (d * Real.sin t / (1 - d * Real.cos t)) + Real.arccos (r d t / 2)

/-- Two crossings, then a shift by `-2π/3` (four positive hexagon steps on the circle). -/
def returnAngle (d t : ℝ) : ℝ := crossAngle (-d) (crossAngle d t) - 2 * α

private theorem n_re (t : ℝ) : (n t).re = Real.cos t := Complex.exp_ofReal_mul_I_re _
private theorem n_im (t : ℝ) : (n t).im = Real.sin t := Complex.exp_ofReal_mul_I_im _
private theorem n_norm (t : ℝ) : ‖n t‖ = 1 := Circle.norm_coe _
private theorem n_sq (t : ℝ) : normSq (n t) = 1 := Circle.normSq_coe _
private theorem n_add (t u : ℝ) : n (t + u) = n t * n u := by
  simp only [n, Circle.exp_add, Circle.coe_mul]
private theorem n_mul_neg (t : ℝ) : n t * n (-t) = 1 := by
  rw [← n_add, add_neg_cancel]
  simp [n]

private theorem base_re (d t : ℝ) : (base d t).re = 1 - d * Real.cos t := by
  simp [base, Complex.mul_re, n_re]

private theorem base_im (d t : ℝ) : (base d t).im = d * Real.sin t := by
  simp [base, Complex.mul_im, n_im]

private theorem re_lower {d : ℝ} (hd : |d| ≤ 1 / 20) (t : ℝ) :
    19 / 20 ≤ 1 - d * Real.cos t := by
  have h : |d * Real.cos t| ≤ 1 / 20 := by
    rw [abs_mul]
    simpa using mul_le_mul hd (Real.abs_cos_le_one t) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 20)
  linarith [(abs_le.mp h).2]

private theorem normSq_base (d t : ℝ) : normSq (base d t) = L d t := by
  rw [Complex.normSq_apply, base_re, base_im, L]
  linear_combination (d ^ 2) * Real.sin_sq_add_cos_sq t

private theorem norm_base (d t : ℝ) : ‖base d t‖ = r d t := by
  rw [r, ← normSq_base, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private theorem r_sq (d t : ℝ) : r d t ^ 2 = L d t := by
  rw [← norm_base, ← Complex.normSq_eq_norm_sq, normSq_base]

private theorem r_delta (d t : ℝ) : |r d t - 1| ≤ |d| := by
  rw [← norm_base, ← (norm_one : ‖(1 : ℂ)‖ = 1)]
  refine (abs_norm_sub_norm_le _ _).trans_eq ?_
  unfold base
  rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_mul, n_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]

private theorem r_bounds {d : ℝ} (hd : |d| ≤ 1 / 20) (t : ℝ) :
    19 / 20 ≤ r d t ∧ r d t ≤ 21 / 20 := by
  have h := abs_le.mp ((r_delta d t).trans hd)
  constructor <;> linarith [h.1, h.2]

private theorem L_bounds {d : ℝ} (hd : |d| ≤ 1 / 20) (t : ℝ) :
    9 / 10 ≤ L d t ∧ L d t ≤ 9 / 8 := by
  obtain ⟨hl, hu⟩ := r_bounds hd t
  rw [← r_sq]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ r d t + 19 / 20 by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ r d t + 21 / 20 by linarith)]

private theorem arg_base {d : ℝ} (hd : |d| ≤ 1 / 20) (t : ℝ) :
    (base d t).arg = Real.arctan (d * Real.sin t / (1 - d * Real.cos t)) := by
  have hre : 0 < (base d t).re := by rw [base_re]; linarith [re_lower hd t]
  have hnorm : 0 < ‖base d t‖ := hre.trans_le (Complex.re_le_norm _)
  have him := Complex.abs_im_lt_norm.mpr hre.ne'
  have hratio : |(base d t).im / ‖base d t‖| < 1 := by
    rw [abs_div, abs_of_pos hnorm, div_lt_one hnorm]
    exact him
  have ha : (base d t).arg ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [Complex.arg_of_re_nonneg hre.le]
    exact ⟨Real.neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp hratio).1,
      Real.arcsin_lt_pi_div_two.mpr (abs_lt.mp hratio).2⟩
  rw [← base_im, ← base_re, ← Complex.tan_arg, Real.arctan_tan ha.1 ha.2]

/-- Each crossing joins two *exact* unit-distance sites, not just first-order sites. -/
theorem crossAngle_unit {d : ℝ} (hd : |d| ≤ 1 / 20) (t : ℝ) :
    dist ((d : ℂ) + (Circle.exp (crossAngle d t) : ℂ)) (Circle.exp t : ℂ) = 1 := by
  change dist ((d : ℂ) + n (crossAngle d t)) (n t) = 1
  let b := base d t
  let u := Real.arccos (r d t / 2)
  obtain ⟨hr, hr'⟩ := r_bounds hd t
  have hcos : Real.cos u = r d t / 2 := Real.cos_arccos (by linarith) (by linarith)
  have ha : (r d t : ℂ) * n b.arg = b := by
    rw [← norm_base]
    exact Complex.norm_mul_exp_arg_mul_I b
  have hq : n t * b = n t - (d : ℂ) := by
    unfold b base
    rw [mul_sub, mul_one, mul_left_comm (n t), n_mul_neg, mul_one]
  have he : n (crossAngle d t) = n t * n b.arg * n u := by
    rw [crossAngle, ← arg_base hd, n_add, n_add]
  have hdif : (d : ℂ) + n (crossAngle d t) - n t =
      (n t * n b.arg) * (n u - (r d t : ℂ)) := by
    rw [he, mul_sub, show n t * n b.arg * (r d t : ℂ) = n t * b by
      rw [show n t * n b.arg * (r d t : ℂ) = n t * ((r d t : ℂ) * n b.arg) by ring, ha], hq]
    abel
  have hn : normSq (n u - (r d t : ℂ)) = 1 := by
    rw [Complex.normSq_sub, n_sq, Complex.normSq_ofReal]
    simp only [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, n_re, hcos]
    ring
  rw [dist_eq_norm, hdif, norm_mul, norm_mul, n_norm, n_norm, one_mul, one_mul]
  rw [Complex.normSq_eq_norm_sq] at hn
  nlinarith [norm_nonneg (n u - (r d t : ℂ))]

private theorem w_lower {d : ℝ} (hd : |d| ≤ 1 / 20) (t : ℝ) : 8 / 5 ≤ w d t := by
  obtain ⟨hL₁, hL₂⟩ := L_bounds hd t
  have hL₃ : 23 / 8 ≤ 4 - L d t := by linarith
  have hw : (9 / 10) * (23 / 8) ≤ L d t * (4 - L d t) :=
    mul_le_mul hL₁ hL₃ (by norm_num) (by linarith)
  rw [w, r, ← Real.sqrt_mul (show 0 ≤ L d t by linarith)]
  apply Real.le_sqrt_of_sq_le
  linarith

private theorem sqrt_three_lower : (17 / 10 : ℝ) ≤ Real.sqrt 3 := by
  apply Real.le_sqrt_of_sq_le
  norm_num

private theorem sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private def offset (d t : ℝ) : ℝ :=
  (Real.cos t - d) / L d t - Real.sin t / w d t

private theorem hasDerivAt_crossAngle {d : ℝ} (hd : |d| ≤ 1 / 20) (t : ℝ) :
    HasDerivAt (crossAngle d) (1 + d * offset d t) t := by
  have hA : 1 - d * Real.cos t ≠ 0 := ne_of_gt (by linarith [re_lower hd t])
  have hL : L d t ≠ 0 := ne_of_gt (by linarith [(L_bounds hd t).1])
  obtain ⟨hr, hr'⟩ := r_bounds hd t
  have hr₀ : r d t ≠ 0 := ne_of_gt (by linarith)
  have hsr : Real.sqrt (1 - (r d t / 2) ^ 2) ≠ 0 :=
    (Real.sqrt_pos_of_pos (by nlinarith [sq_nonneg (r d t - 21 / 20)])).ne'
  have hsin := (Real.hasDerivAt_sin t).const_mul d
  have hcos := ((Real.hasDerivAt_cos t).const_mul d).const_sub 1
  have hangle : HasDerivAt (fun u ↦ Real.arctan (d * Real.sin u / (1 - d * Real.cos u)))
      (d * (Real.cos t - d) / L d t) t := by
    have ha := (Real.hasDerivAt_arctan _).comp t (hsin.div hcos hA)
    convert ha using 1 <;> try rfl
    let c := Real.cos t
    let s := Real.sin t
    change d * (c - d) / L d t = (1 / (1 + (d * s / (1 - d * c)) ^ 2)) *
      ((d * c * (1 - d * c) - d * s * -(d * -s)) / (1 - d * c) ^ 2)
    have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq t
    have hden : 1 + (d * s / (1 - d * c)) ^ 2 = L d t / (1 - d * c) ^ 2 := by
      field_simp [show 1 - d * c ≠ 0 from hA]
      unfold L
      change _ = 1 - 2 * d * c + d ^ 2
      linear_combination d ^ 2 * hsc
    have hnum : d * c * (1 - d * c) - d * s * -(d * -s) = d * (c - d) := by
      linear_combination -(d ^ 2) * hsc
    rw [hden, hnum]
    field_simp [hL, show 1 - d * c ≠ 0 from hA]
  have hL' : HasDerivAt (L d) (2 * d * Real.sin t) t := by
    convert (((Real.hasDerivAt_cos t).const_mul (2 * d)).const_sub 1).add_const (d ^ 2)
      using 1 <;> try rfl
    ring
  have hr'₁ : HasDerivAt (r d) (d * Real.sin t / r d t) t := by
    convert (Real.hasDerivAt_sqrt hL).comp t hL' using 1 <;> try rfl
    change d * Real.sin t / r d t = 1 / (2 * r d t) * (2 * d * Real.sin t)
    field_simp
  have hc' : HasDerivAt (fun u ↦ Real.arccos (r d u / 2))
      (-(d * Real.sin t / w d t)) t := by
    have h := (Real.hasDerivAt_arccos (show r d t / 2 ≠ -1 by linarith)
      (show r d t / 2 ≠ 1 by linarith)).comp t (hr'₁.div_const 2)
    convert h using 1 <;> try rfl
    change -(d * Real.sin t / w d t) =
      -(1 / Real.sqrt (1 - (r d t / 2) ^ 2)) * (d * Real.sin t / r d t / 2)
    have he : 2 * Real.sqrt (1 - (r d t / 2) ^ 2) = Real.sqrt (4 - L d t) := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      congr 1
      rw [← r_sq]
      ring
    rw [w, ← he]
    field_simp
  convert ((hasDerivAt_id' t).fun_add hangle).fun_add hc' using 1 <;> try rfl
  unfold offset
  ring

/-- The lift of an exact crossing is continuous in the angle. -/
theorem continuous_crossAngle {d : ℝ} (hd : |d| ≤ 1 / 20) : Continuous (crossAngle d) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_crossAngle hd t).continuousAt

/-- The two-crossing return lift is continuous in the angle. -/
theorem continuous_returnAngle {d : ℝ} (hd : |d| ≤ 1 / 20) : Continuous (returnAngle d) :=
  ((continuous_crossAngle (by simpa using hd : |-d| ≤ 1 / 20)).comp
    (continuous_crossAngle hd)).sub continuous_const

private theorem abs_L_sub_one {d : ℝ} (hd : |d| ≤ 1 / 20) (t : ℝ) :
    |L d t - 1| ≤ (41 / 20) * |d| := by
  rw [show L d t - 1 = (d - 2 * Real.cos t) * d by unfold L; ring, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith [Real.abs_cos_le_one t]

/-- An algebraic estimate for the radial term: factor the difference of the
squared denominators rather than differentiating their reciprocal. -/
private theorem abs_inv_w_sub {d : ℝ} (hd : |d| ≤ 1 / 20) (t : ℝ) :
    |1 / w d t - 1 / Real.sqrt 3| ≤ |d| / 2 := by
  let x := L d t
  let y := w d t
  let g := Real.sqrt 3
  have ⟨hx, hx'⟩ : 9 / 10 ≤ x ∧ x ≤ 9 / 8 := L_bounds hd t
  have hy : 8 / 5 ≤ y := w_lower hd t
  have hg : 17 / 10 ≤ g := sqrt_three_lower
  have hy₀ : 0 < y := by linarith
  have hg₀ : 0 < g := by linarith
  have hy_sq : y ^ 2 = x * (4 - x) := by
    dsimp [y, w, x]
    rw [mul_pow, r_sq, Real.sq_sqrt (by change 0 ≤ 4 - x; linarith)]
  have he : g ^ 2 - y ^ 2 = -((x - 1) * (3 - x)) := by
    rw [show g ^ 2 = 3 from sqrt_three_sq, hy_sq]
    ring
  have hnum : |(x - 1) * (3 - x)| ≤ (861 / 200) * |d| := by
    have hh : 0 ≤ 3 - x := by linarith
    rw [abs_mul, abs_of_nonneg hh]
    calc
      _ ≤ ((41 / 20) * |d|) * (21 / 10) :=
        mul_le_mul (abs_L_sub_one hd t) (by linarith) hh (by positivity)
      _ = _ := by ring
  have hprod : (8 / 5) * (17 / 10) ≤ y * g := mul_le_mul hy hg (by norm_num) hy₀.le
  have hden : 861 / 100 ≤ (y + g) * (y * g) := by
    calc
      (861 / 100 : ℝ) ≤ (33 / 10) * ((8 / 5) * (17 / 10)) := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) hprod (by norm_num) (by linarith)
  have hden₀ : 0 < (y + g) * (y * g) := by positivity
  change |1 / y - 1 / g| ≤ |d| / 2
  rw [show 1 / y - 1 / g = (g ^ 2 - y ^ 2) / ((y + g) * (y * g)) by
        have hy₁ := hy₀.ne'
        have hg₁ := hg₀.ne'
        have hyhg := (add_pos hy₀ hg₀).ne'
        field_simp
        ring,
    he, abs_div, abs_neg, abs_of_pos hden₀, div_le_iff₀ hden₀]
  calc
    _ ≤ (861 / 200) * |d| := hnum
    _ = (|d| / 2) * (861 / 100) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

private theorem abs_tangential_error {d : ℝ} (hd : |d| ≤ 1 / 20) (t : ℝ) :
    |(Real.cos t - d) / L d t - Real.cos t| ≤ (3 / 2) * |d| := by
  let c := Real.cos t
  have hc : |c| ≤ 1 := Real.abs_cos_le_one t
  have hcsq : c ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one c).mpr hc
  have hterm : |2 * c ^ 2 - 1| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg c], by linarith⟩
  have hdc : |d * c| ≤ |d| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hc
  have hnum : |2 * c ^ 2 - 1 - d * c| ≤ 21 / 20 :=
    (abs_sub _ _).trans (by linarith)
  have hl := (L_bounds hd t).1
  have hl₀ : 0 < L d t := by linarith
  change |(c - d) / L d t - c| ≤ (3 / 2) * |d|
  rw [show (c - d) / L d t - c = d * (2 * c ^ 2 - 1 - d * c) / L d t by
        have hl₁ := hl₀.ne'
        field_simp
        unfold L
        change c - d - c * (1 - 2 * d * c + d ^ 2) = _
        ring,
      abs_div, abs_mul, abs_of_pos hl₀, div_le_iff₀ hl₀]
  calc
    _ ≤ |d| * (21 / 20) := mul_le_mul_of_nonneg_left hnum (abs_nonneg _)
    _ ≤ ((3 / 2) * |d|) * (9 / 10) := by
      nlinarith only [abs_nonneg d]
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

private def variation (t : ℝ) : ℝ := Real.cos t - Real.sin t / Real.sqrt 3

private theorem abs_offset_error {d : ℝ} (hd : |d| ≤ 1 / 20) (t : ℝ) :
    |offset d t - variation t| ≤ 2 * |d| := by
  have hr : |Real.sin t / w d t - Real.sin t / Real.sqrt 3| ≤ |d| / 2 := by
    rw [show Real.sin t / w d t - Real.sin t / Real.sqrt 3 =
      Real.sin t * (1 / w d t - 1 / Real.sqrt 3) by ring, abs_mul]
    simpa only [one_mul] using mul_le_mul (Real.abs_sin_le_one t) (abs_inv_w_sub hd t)
      (abs_nonneg _) (zero_le_one' ℝ)
  rw [show offset d t - variation t = ((Real.cos t - d) / L d t - Real.cos t) -
    (Real.sin t / w d t - Real.sin t / Real.sqrt 3) by unfold offset variation; ring]
  exact (abs_sub _ _).trans (by linarith [abs_tangential_error hd t])

private theorem abs_arctan_le (x : ℝ) : |Real.arctan x| ≤ |x| := by
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := Real.arctan)
    (fun u _ ↦ Real.differentiableAt_arctan u)
    (C := 1) (fun u _ ↦ ?_) (mem_univ (0 : ℝ)) (mem_univ x)
  · simpa only [Real.arctan_zero, sub_zero, Real.norm_eq_abs, one_mul] using h
  · rw [Real.deriv_arctan, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_le_one (by positivity)]
    nlinarith [sq_nonneg u]

private theorem arccos_half : Real.arccos (1 / 2) = α := by
  rw [← Real.cos_pi_div_three, Real.arccos_cos] <;> linarith [Real.pi_pos]

/-- The crossing differs from a hexagon step by at most three displacements. -/
private theorem crossAngle_displacement {d : ℝ} (hd : |d| ≤ 1 / 20) (t : ℝ) :
    |crossAngle d t - (t + α)| ≤ 3 * |d| := by
  let a := d * Real.sin t / (1 - d * Real.cos t)
  have ha : |a| ≤ (3 / 2) * |d| := by
    have hA := re_lower hd t
    have hA₀ : 0 < 1 - d * Real.cos t := by linarith
    dsimp only [a]
    rw [abs_div, abs_of_pos hA₀, div_le_iff₀ hA₀, abs_mul]
    calc
      _ ≤ |d| := mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one t)
      _ ≤ ((3 / 2) * |d|) * (19 / 20) := by nlinarith only [abs_nonneg d]
      _ ≤ _ := mul_le_mul_of_nonneg_left hA (by positivity)
  obtain ⟨hr, hr'⟩ := r_bounds hd t
  let I := Icc (0 : ℝ) (3 / 4)
  have hx : r d t / 2 ∈ I := ⟨by linarith, by linarith⟩
  have hc := (convex_Icc (0 : ℝ) (3 / 4)).norm_image_sub_le_of_norm_deriv_le
    (f := Real.arccos) (C := 2)
    (fun x hx ↦ Real.differentiableAt_arccos.mpr
      ⟨by linarith [hx.1], by linarith [hx.2]⟩) (fun x hx ↦ ?_)
    (show (1 / 2 : ℝ) ∈ I from ⟨by norm_num, by norm_num⟩) hx
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, arccos_half] at hc
    have he : 2 * |r d t / 2 - 1 / 2| = |r d t - 1| := by
      rw [show r d t / 2 - 1 / 2 = (r d t - 1) / 2 by ring, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [he] at hc
    rw [show crossAngle d t - (t + α) = Real.arctan a + (Real.arccos (r d t / 2) - α) by
      unfold crossAngle a; ring]
    apply (abs_add_le _ _).trans
    linarith [(abs_arctan_le a).trans ha, hc.trans (r_delta d t), abs_nonneg d]
  · have hxsq : x ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := (sq_le_sq₀ hx.1 (by norm_num)).2 hx.2
    have hroot : 1 / 2 ≤ Real.sqrt (1 - x ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    have hp : 0 < Real.sqrt (1 - x ^ 2) := by linarith
    rw [Real.deriv_arccos, Real.norm_eq_abs, abs_neg, abs_div, abs_one,
      abs_of_pos hp, div_le_iff₀ hp]
    linarith

private theorem variation_eq (t : ℝ) : variation t = (2 / Real.sqrt 3) * Real.sin (t + 2 * α) := by
  have h : 2 * α = Real.pi - α := by ring
  rw [h, Real.sin_add, Real.sin_pi_sub, Real.cos_pi_sub,
    Real.sin_pi_div_three, Real.cos_pi_div_three, variation]
  have hs : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos_of_pos (by norm_num)).ne'
  field_simp
  ring

private theorem amplitude_le : 2 / Real.sqrt 3 ≤ (6 / 5 : ℝ) := by
  rw [div_le_iff₀ (Real.sqrt_pos_of_pos (by norm_num))]
  linarith [sqrt_three_lower]

private theorem abs_variation (t : ℝ) : |variation t| ≤ 6 / 5 := by
  rw [variation_eq, abs_mul, abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans amplitude_le

private theorem variation_lip (x y : ℝ) : |variation x - variation y| ≤ (6 / 5) * |x - y| := by
  rw [variation_eq x, variation_eq y, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  apply mul_le_mul amplitude_le _ (abs_nonneg _) (by norm_num)
  simpa only [add_sub_add_right_eq_sub] using Real.abs_sin_sub_sin_le (x + 2 * α) (y + 2 * α)

private theorem offset_bound {d : ℝ} (hd : |d| ≤ 1 / 20) (t : ℝ) : |offset d t| ≤ 13 / 10 := by
  have h : |offset d t| ≤ |offset d t - variation t| + |variation t| := by
    simpa only [sub_zero] using abs_sub_le (offset d t) (variation t) 0
  linarith [abs_offset_error hd t, abs_variation t]

private theorem sin_window {u : ℝ} (hl : Real.pi / 6 ≤ u) (hr : u ≤ 5 * Real.pi / 6) :
    1 / 2 ≤ Real.sin u := by
  rw [← Real.sin_pi_div_six]
  by_cases hu : u ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hu hl
  · rw [← Real.sin_pi_sub u]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
      (by linarith)

private theorem variation_gain {t : ℝ} (ht : t ∈ Icc (-α / 2) (-α / 2 + 2 * α)) :
    1 / 2 ≤ variation t - variation (t + α) := by
  have hadd : Real.sin (t + 2 * α) + Real.sin t = Real.sin (t + α) := by
    calc
      _ = Real.sin ((t + α) + α) + Real.sin ((t + α) - α) := by
        rw [add_sub_cancel_right, show t + 2 * α = (t + α) + α by ring]
      _ = _ := by rw [Real.sin_add, Real.sin_sub, Real.cos_pi_div_three]; ring
  rw [variation_eq t, variation_eq (t + α), ← mul_sub,
    show t + α + 2 * α = t + Real.pi by ring, Real.sin_add_pi, sub_neg_eq_add, hadd]
  have hs := sin_window (u := t + α) (by linarith only [ht.1]) (by linarith only [ht.2])
  have hg : Real.sqrt 3 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h : 1 ≤ 2 / Real.sqrt 3 := (le_div_iff₀ (Real.sqrt_pos_of_pos (by norm_num))).mpr (by simpa using hg)
  simpa only [one_mul] using mul_le_mul h hs (by norm_num : (0 : ℝ) ≤ 1 / 2) (by positivity)

private def gain (d t : ℝ) : ℝ :=
  offset d t - offset (-d) (crossAngle d t) - d * offset d t * offset (-d) (crossAngle d t)

private theorem hasDerivAt_return_sub {d : ℝ} (hd : |d| ≤ 1 / 20) (t : ℝ) :
    HasDerivAt (fun t ↦ returnAngle d t - t) (d * gain d t) t := by
  have hf := hasDerivAt_crossAngle hd t
  have hg := hasDerivAt_crossAngle (by simpa using hd : |-d| ≤ 1 / 20) (crossAngle d t)
  convert ((hg.comp t hf).sub_const (2 * α)).fun_sub (hasDerivAt_id' t) using 1 <;> try rfl
  unfold gain
  ring

private theorem gain_pos {d t : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 20)
    (ht : t ∈ Icc (-α / 2) (-α / 2 + 2 * α)) : 0 < gain d t := by
  have hds : |d| ≤ 1 / 20 := by rwa [abs_of_pos hd]
  have hnd : |-d| ≤ 1 / 20 := by simpa using hds
  let u := crossAngle d t
  have he₁ := (abs_le.mp (abs_offset_error hds t)).1
  have he₂ := (abs_le.mp (abs_offset_error hnd u)).2
  have hv : variation u - variation (t + α) ≤ (6 / 5) * (3 * |d|) := by
    exact (le_abs_self _).trans ((variation_lip u (t + α)).trans
      (mul_le_mul_of_nonneg_left (crossAngle_displacement hds t) (by norm_num)))
  have hp : offset d t * offset (-d) u ≤ (169 / 100 : ℝ) := by
    calc
      _ ≤ |offset d t * offset (-d) u| := le_abs_self _
      _ = |offset d t| * |offset (-d) u| := abs_mul _ _
      _ ≤ (13 / 10) * (13 / 10) :=
        mul_le_mul (offset_bound hds t) (offset_bound hnd u) (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hdp := mul_le_mul_of_nonneg_left hp hd.le
  rw [abs_of_pos hd] at he₁ hv
  rw [abs_neg, abs_of_pos hd] at he₂
  unfold gain
  rw [mul_assoc]
  change 0 < offset d t - offset (-d) u - d * (offset d t * offset (-d) u)
  linarith only [he₁, he₂, hv, hdp, hd', variation_gain ht]

/-- The return expands every interval in a sector of width `2π/3` for every
strictly positive displacement up to and including `1/20`. -/
theorem returnAngle_expands {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 20) :
    StrictMonoOn (fun t ↦ returnAngle d t - t) (Icc (-α / 2) (-α / 2 + 2 * α)) := by
  have hds : |d| ≤ 1 / 20 := by rwa [abs_of_pos hd]
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact ((continuous_returnAngle hds).sub continuous_id).continuousOn
  · intro t ht
    rw [(hasDerivAt_return_sub hds t).deriv]
    exact mul_pos hd (gain_pos hd hd' (interior_subset ht))

end
end HN.RimPacking
