import Submission.HN.CollarRadial

/-! # Finite witnesses for the radial strict shadow -/

open Set Metric Topology
open scoped ComplexConjugate

namespace HN.Collar

noncomputable section

/-- Projection of the anchor on the unit direction. -/
def projection (w : ℂ) (a : Circle) : ℝ := (w * conj (a : ℂ)).re

/-- The upper radial root of the unit circle about the anchor. -/
def reach (w : ℂ) (a : Circle) : ℝ :=
  projection w a + √(1 - ‖w‖ ^ 2 + projection w a ^ 2)

@[fun_prop] theorem continuous_reach (w : ℂ) : Continuous (reach w) := by
  unfold reach projection
  fun_prop

@[simp] theorem reach_zero (a : Circle) : reach 0 a = 1 := by simp [reach, projection]

private theorem dist_sq_polar (r : ℝ) (w : ℂ) (a : Circle) :
    dist (polar r a) w ^ 2 = r ^ 2 + ‖w‖ ^ 2 - 2 * r * projection w a := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_sub, polar, Complex.normSq_mul,
    Complex.normSq_ofReal, Circle.normSq_coe, mul_one, Complex.normSq_eq_norm_sq]
  simp [projection, Complex.mul_re, Complex.mul_im]
  ring

/-- The lower quadratic root is nonpositive when the anchor is at most
unit distance from the centre. Consequently the three comparisons with
one are exactly the three radial comparisons with the upper root. -/
theorem reach_spec {w : ℂ} (hw : ‖w‖ ≤ 1) {r : ℝ} (hr : 0 < r) (a : Circle) :
    (dist (polar r a) w < 1 ↔ r < reach w a) ∧
    (1 < dist (polar r a) w ↔ reach w a < r) ∧
    (dist (polar r a) w = 1 ↔ r = reach w a) := by
  let d := projection w a
  let s := √(1 - ‖w‖ ^ 2 + d ^ 2)
  have hn : ‖w‖ ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (by simpa using hw)
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hs : s ^ 2 = 1 - ‖w‖ ^ 2 + d ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg d])
  have hds : |d| ≤ s := (sq_le_sq₀ (abs_nonneg _) hs₀).mp (by rw [sq_abs, hs]; linarith)
  have hlow : 0 < r - (d - s) := by linarith [(abs_le.mp hds).2]
  let t := dist (polar r a) w
  have ht : 0 < t + 1 := by dsimp [t]; positivity
  have hqd : t ^ 2 = r ^ 2 + ‖w‖ ^ 2 - 2 * r * d := dist_sq_polar r w a
  have hfac : (t - 1) * (t + 1) = (r - (d + s)) * (r - (d - s)) := by nlinarith
  change (t < 1 ↔ r < d + s) ∧ (1 < t ↔ d + s < r) ∧ (t = 1 ↔ r = d + s)
  refine ⟨?_, ?_, ?_⟩
  · have h₁ : (t - 1) * (t + 1) < 0 * (t + 1) ↔ t - 1 < 0 := mul_lt_mul_iff_left₀ ht
    have h₂ : (r - (d + s)) * (r - (d - s)) < 0 * (r - (d - s)) ↔ r - (d + s) < 0 :=
      mul_lt_mul_iff_left₀ hlow
    rw [zero_mul, hfac] at h₁
    rw [zero_mul] at h₂
    simpa only [sub_neg] using h₁.symm.trans h₂
  · have h₁ : 0 * (t + 1) < (t - 1) * (t + 1) ↔ 0 < t - 1 := mul_lt_mul_iff_left₀ ht
    have h₂ : 0 * (r - (d - s)) < (r - (d + s)) * (r - (d - s)) ↔ 0 < r - (d + s) :=
      mul_lt_mul_iff_left₀ hlow
    rw [zero_mul, hfac] at h₁
    rw [zero_mul] at h₂
    simpa only [sub_pos] using h₁.symm.trans h₂
  · have hh : (t - 1 = 0) ↔ (r - (d + s) = 0) := by
      constructor <;> intro h
      · rw [h, zero_mul] at hfac
        exact (mul_eq_zero.mp hfac.symm).resolve_right hlow.ne'
      · rw [h, zero_mul] at hfac
        exact (mul_eq_zero.mp hfac).resolve_right ht.ne'
    simpa only [sub_eq_zero] using hh

/-- Three finite sets of anchors, with an anchor of each pair in common. -/
structure Anchors where
  sites : Fin 3 → Finset ℂ
  nonempty : ∀ i, (sites i).Nonempty
  bounded : ∀ i w, w ∈ sites i → ‖w‖ ≤ 1
  common : ∀ i j, ∃ w, w ∈ sites i ∧ w ∈ sites j

namespace Anchors

variable (A : Anchors)

def minReach (i : Fin 3) (a : Circle) : ℝ := (A.sites i).inf' (A.nonempty i) (reach · a)
def maxReach (i : Fin 3) (a : Circle) : ℝ := (A.sites i).sup' (A.nonempty i) (reach · a)

def rawLo (a : Circle) : ℝ := Finset.univ.sup' Finset.univ_nonempty (A.minReach · a)
def rawHi (a : Circle) : ℝ := Finset.univ.inf' Finset.univ_nonempty (A.maxReach · a)

theorem minReach_le (i : Fin 3) {w : ℂ} (hw : w ∈ A.sites i) (a : Circle) :
    A.minReach i a ≤ reach w a := Finset.inf'_le _ hw

theorem le_maxReach (i : Fin 3) {w : ℂ} (hw : w ∈ A.sites i) (a : Circle) :
    reach w a ≤ A.maxReach i a := Finset.le_sup' (reach · a) hw

theorem minReach_le_rawLo (i : Fin 3) (a : Circle) : A.minReach i a ≤ A.rawLo a :=
  Finset.le_sup' (A.minReach · a) (Finset.mem_univ i)

theorem rawHi_le_maxReach (i : Fin 3) (a : Circle) : A.rawHi a ≤ A.maxReach i a :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem raw_order (a : Circle) : A.rawLo a ≤ A.rawHi a := by
  apply Finset.le_inf'
  intro j _
  apply Finset.sup'_le
  intro i _
  obtain ⟨w, hwi, hwj⟩ := A.common i j
  exact (A.minReach_le i hwi a).trans (A.le_maxReach j hwj a)

theorem continuous_rawLo : Continuous A.rawLo :=
  Continuous.finset_sup'_apply _ (fun _ _ =>
    Continuous.finset_inf'_apply _ (fun w _ => continuous_reach w))

theorem continuous_rawHi : Continuous A.rawHi :=
  Continuous.finset_inf'_apply _ (fun _ _ =>
    Continuous.finset_sup'_apply _ (fun w _ => continuous_reach w))

theorem raw_centered (hA : ∀ i, 0 ∈ A.sites i) (a : Circle) : A.rawLo a ≤ 1 ∧ 1 ≤ A.rawHi a := by
  constructor
  · apply Finset.sup'_le
    intro i _
    simpa using A.minReach_le i (hA i) a
  · apply Finset.le_inf'
    intro i _
    simpa using A.le_maxReach i (hA i) a

/-- Intersection of the three radial shadows clipped to the thin annulus. -/
def clip (hclip : ∀ a, max (9 / 10) (A.rawLo a) ≤ min (11 / 10) (A.rawHi a)) : Radial where
  lo a := max (9 / 10) (A.rawLo a)
  hi a := min (11 / 10) (A.rawHi a)
  continuous_lo := continuous_const.max A.continuous_rawLo
  continuous_hi := continuous_const.min A.continuous_rawHi
  lo_bound _ := le_max_left _ _
  hi_bound _ := min_le_left _ _
  ordered := hclip

theorem center_clip_order (hA : ∀ i, 0 ∈ A.sites i) (a : Circle) :
    max (9 / 10) (A.rawLo a) ≤ min (11 / 10) (A.rawHi a) := by
  exact (max_le (by norm_num) (A.raw_centered hA a).1 : _ ≤ (1 : ℝ)).trans
    (le_min (by norm_num) (A.raw_centered hA a).2)

def centeredClip (hA : ∀ i, 0 ∈ A.sites i) : Radial := A.clip (A.center_clip_order hA)

theorem centered_centeredClip (hA : ∀ i, 0 ∈ A.sites i) : (A.centeredClip hA).Centered := by
  intro a
  exact ⟨max_le (by norm_num) (A.raw_centered hA a).1,
    le_min (by norm_num) (A.raw_centered hA a).2⟩

theorem raw_eq_of_centered_pinch (hA : ∀ i, 0 ∈ A.sites i) {a : Circle}
    (ha : a ∈ (A.centeredClip hA).pinches) : A.rawLo a = 1 ∧ A.rawHi a = 1 := by
  let R := A.centeredClip hA
  have he : R.lo a = R.hi a := ha
  have hb := A.centered_centeredClip hA a
  have hl : R.lo a = 1 := by linarith [hb.1, hb.2]
  have hh : R.hi a = 1 := by linarith [hb.1, hb.2]
  change max (9 / 10) (A.rawLo a) = 1 at hl
  change min (11 / 10) (A.rawHi a) = 1 at hh
  rcases max_choice (9/10 : ℝ) (A.rawLo a) with h | h
  · rw [h] at hl; norm_num at hl
  · rw [h] at hl
    rcases min_choice (11/10 : ℝ) (A.rawHi a) with h' | h'
    · rw [h'] at hh; norm_num at hh
    · rw [h'] at hh; exact ⟨hl, hh⟩

/-- At a positive-radius pinch, all the anchors common to some pair are
on the exact unit circle. If the extrema are attained at the same
index, all its anchors lie on that circle and either other index works. -/
theorem pair_on_circle_of_raw_pinch {a : Circle} {r : ℝ} (hr : 0 < r)
    (hl : A.rawLo a = r) (hh : A.rawHi a = r) :
    ∃ i j : Fin 3, i ≠ j ∧ ∀ w ∈ A.sites i, w ∈ A.sites j → dist (polar r a) w = 1 := by
  obtain ⟨i, -, hAi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (A.minReach · a)
  obtain ⟨j, -, hAj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (A.maxReach · a)
  have hi : A.minReach i a = r := hAi.symm.trans hl
  have hj : A.maxReach j a = r := hAj.symm.trans hh
  have hw {w : ℂ} (hwi : w ∈ A.sites i) (hwj : w ∈ A.sites j) : dist (polar r a) w = 1 := by
    have hrw : r = reach w a := le_antisymm
      (hi ▸ A.minReach_le i hwi a) (hj ▸ A.le_maxReach j hwj a)
    exact (reach_spec (A.bounded i w hwi) hr a).2.2.mpr hrw
  by_cases he : i = j
  · obtain ⟨k, hk⟩ : ∃ k : Fin 3, k ≠ i := exists_ne i
    exact ⟨i, k, hk.symm, fun _ hwi _ => hw hwi (he ▸ hwi)⟩
  · exact ⟨i, j, he, fun _ hwi hwj => hw hwi hwj⟩

/-- Every point in the clipped collar strictly straddles each anchor
family, and hence each set containing that family. -/
theorem straddles_of_mem_clip {hclip} {p : ℂ} {K : Fin 3 → Set ℂ}
    (hK : ∀ i w, w ∈ A.sites i → p + w ∈ K i) {x : ℂ} (hx : x ∈ (A.clip hclip).window) :
    ∀ i, p + x ∈ HNOpenTopology.straddling (K i) := by
  let a := direction x
  let r := ‖x‖
  have hr : 0 < r := (by norm_num : (0:ℝ) < 9 / 10).trans_le
    ((A.clip hclip).norm_bounds_of_mem hx).1
  have hpolar : polar r a = x := polar_direction x
  have hl : A.rawLo a < r := (le_max_right _ _).trans_lt hx.1
  have hh : r < A.rawHi a := hx.2.trans_le (min_le_right _ _)
  intro i
  obtain ⟨v, hv, hv'⟩ := Finset.exists_mem_eq_sup' (A.nonempty i) (reach · a)
  obtain ⟨w, hw, hw'⟩ := Finset.exists_mem_eq_inf' (A.nonempty i) (reach · a)
  have hvr : r < reach v a := hh.trans_le ((A.rawHi_le_maxReach i a).trans_eq hv')
  have hwr : reach w a < r := (hw'.symm.trans_le (A.minReach_le_rawLo i a)).trans_lt hl
  refine ⟨p+v, hK i v hv, p+w, hK i w hw, ?_, ?_⟩
  · rw [dist_add_left, ← hpolar]
    exact (reach_spec (A.bounded i v hv) hr a).1.mpr hvr
  · rw [dist_add_left, ← hpolar]
    exact (reach_spec (A.bounded i w hw) hr a).2.1.mpr hwr

end Anchors
end
end HN.Collar
