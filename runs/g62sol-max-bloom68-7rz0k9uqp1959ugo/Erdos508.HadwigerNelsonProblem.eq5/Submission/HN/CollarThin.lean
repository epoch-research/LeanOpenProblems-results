import Submission.HN.CollarAnchors
import Submission.HN.CollarGraph

/-! # The at-most-three-pinch obstruction in a thin annulus -/

open Set Metric
open scoped ComplexConjugate

namespace HN.Collar

noncomputable section

private def dot (z w : ℂ) : ℝ := (z * conj w).re

private def cross (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

private theorem gram_det (z w : ℂ) :
    cross z w ^ 2 = Complex.normSq z * Complex.normSq w - dot z w ^ 2 := by
  simp [cross, dot, Complex.normSq_apply, Complex.mul_re]
  ring

private theorem gram_coordinates (x v w : ℂ) :
    cross v w ^ 2 * Complex.normSq x =
      Complex.normSq w * dot x v ^ 2 + Complex.normSq v * dot x w ^ 2 -
        2 * dot v w * dot x v * dot x w := by
  simp [cross, dot, Complex.normSq_apply, Complex.mul_re]
  ring

/-- The closed thin annulus of radii `9/10` and `11/10` has no unit
triangle. The proof uses the Gram matrix of its two outgoing edges
instead of choosing polar angles. -/
theorem no_unit_triangle_thin {x y z : ℂ}
    (hx : 9 / 10 ≤ ‖x‖ ∧ ‖x‖ ≤ 11 / 10) (hy : 9 / 10 ≤ ‖y‖ ∧ ‖y‖ ≤ 11 / 10)
    (hz : 9 / 10 ≤ ‖z‖ ∧ ‖z‖ ≤ 11 / 10)
    (hxy : dist x y = 1) (hxz : dist x z = 1) (hyz : dist y z = 1) : False := by
  let v := y - x
  let w := z - x
  have hV : Complex.normSq v = 1 := by
    change Complex.normSq (y - x) = 1
    rw [Complex.normSq_eq_norm_sq, ← dist_eq_norm, dist_comm, hxy]; norm_num
  have hW : Complex.normSq w = 1 := by
    change Complex.normSq (z - x) = 1
    rw [Complex.normSq_eq_norm_sq, ← dist_eq_norm, dist_comm, hxz]; norm_num
  have hVW : Complex.normSq (v - w) = 1 := by
    have he : v - w = y - z := by dsimp [v, w]; abel
    rw [he, Complex.normSq_eq_norm_sq, ← dist_eq_norm, hyz]; norm_num
  have hvw : dot v w = 1 / 2 := by
    rw [Complex.normSq_sub, hV, hW] at hVW
    dsimp [dot]; linarith
  have hX (u : ℂ) (hu : 9 / 10 ≤ ‖u‖ ∧ ‖u‖ ≤ 11 / 10) :
      81 / 100 ≤ Complex.normSq u ∧ Complex.normSq u ≤ 121 / 100 := by
    rw [Complex.normSq_eq_norm_sq]
    have h₁ := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 9/10) (norm_nonneg u)).mpr hu.1
    have h₂ := (sq_le_sq₀ (norm_nonneg u) (by norm_num : (0 : ℝ) ≤ 11/10)).mpr hu.2
    constructor <;> nlinarith
  have hxy' : Complex.normSq y = Complex.normSq x + 1 + 2 * dot x v := by
    have he : x + v = y := by dsimp [v]; abel
    rw [← he, Complex.normSq_add, hV]
    rfl
  have hxz' : Complex.normSq z = Complex.normSq x + 1 + 2 * dot x w := by
    have he : x + w = z := by dsimp [w]; abel
    rw [← he, Complex.normSq_add, hW]
    rfl
  let a := dot x v
  let b := dot x w
  have ha : -7 / 10 ≤ a ∧ a ≤ -3 / 10 := by
    dsimp [a]; have hx' := hX x hx; have hy' := hX y hy
    constructor <;> linarith [hx'.1, hx'.2, hy'.1, hy'.2]
  have hb : -7 / 10 ≤ b ∧ b ≤ -3 / 10 := by
    dsimp [b]; have hx' := hX x hx; have hz' := hX z hz
    constructor <;> linarith [hx'.1, hx'.2, hz'.1, hz'.2]
  have hdet : cross v w ^ 2 = 3 / 4 := by rw [gram_det, hV, hW, hvw]; norm_num
  have hgram : (3 / 4) * Complex.normSq x = a ^ 2 + b ^ 2 - a * b := by
    rw [← hdet, gram_coordinates, hV, hW, hvw]
    dsimp [a, b]; ring
  have hsq {t : ℝ} (ht : -7 / 10 ≤ t) (ht' : t ≤ -3 / 10) : t ^ 2 ≤ 49 / 100 := by
    have hp : |t| ≤ 7 / 10 := by rw [abs_of_nonpos (by linarith)]; linarith
    have := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 7/10)).mpr hp
    rw [sq_abs] at this
    nlinarith
  have hbound : a ^ 2 + b ^ 2 - a * b ≤ 49 / 100 := by
    rcases le_total a b with h | h
    · nlinarith [hsq ha.1 ha.2, mul_nonpos_of_nonpos_of_nonneg
        (show b ≤ 0 by linarith [hb.2]) (sub_nonneg.mpr h)]
    · nlinarith [hsq hb.1 hb.2, mul_nonpos_of_nonpos_of_nonneg
        (show a ≤ 0 by linarith [ha.2]) (sub_nonneg.mpr h)]
  nlinarith [(hX x hx).1]

namespace Radial

variable (R : Radial)

theorem sectionPoint_norm_bounds (a : Circle) :
    9 / 10 ≤ ‖R.sectionPoint a‖ ∧ ‖R.sectionPoint a‖ ≤ 11 / 10 := by
  rw [sectionPoint, norm_polar, abs_of_pos (R.mid_pos a)]
  exact R.mid_bounds a

/-- With at most three pinches in the thin annulus, at most one pinch
has two distinct pinch neighbours. -/
theorem subsingleton_branchingPinches_of_ncard_le_three (hE : R.pinches.Finite)
    (hcard : R.pinches.ncard ≤ 3) : R.branchingPinches.Subsingleton := by
  classical
  intro x hx y hy
  by_contra hn
  obtain ⟨hxp, a, hap, b, hbp, hab, hxa, hxb⟩ := hx
  have hax : a ≠ x := by intro h; rw [h, dist_self] at hxa; norm_num at hxa
  have hbx : b ≠ x := by intro h; rw [h, dist_self] at hxb; norm_num at hxb
  let T : Finset Circle := {x,a,b}
  have hT : T.card = 3 := by
    have hnT : x ∉ ({a,b} : Finset Circle) := by simp [hax.symm, hbx.symm]
    change ({x,a,b} : Finset Circle).card = 3
    rw [Finset.card_insert_of_notMem hnT, Finset.card_pair hab]
  have hsub : T ⊆ hE.toFinset := by
    intro t ht
    rw [Set.Finite.mem_toFinset]
    rcases (show t = x ∨ t = a ∨ t = b by simpa [T] using ht) with rfl | rfl | rfl
    · exact hxp
    · exact hap
    · exact hbp
  have hTeq : hE.toFinset = T := (Finset.eq_of_subset_of_card_le hsub (by
    rw [hT]; simpa only [← Set.ncard_eq_toFinset_card _ hE] using hcard)).symm
  have hexhaust {t : Circle} (ht : t ∈ R.pinches) : t = x ∨ t = a ∨ t = b := by
    have ht' := hTeq ▸ hE.mem_toFinset.mpr ht
    simpa [T] using ht'
  obtain ⟨hyp, c, hcp, d, hdp, hcd, hyc, hyd⟩ := hy
  have hother : ∃ e ∈ R.pinches, e ≠ x ∧ dist (R.sectionPoint y) (R.sectionPoint e) = 1 := by
    by_cases hc : c = x
    · exact ⟨d, hdp, fun hd => hcd (hc.trans hd.symm), hyd⟩
    · exact ⟨c, hcp, hc, hyc⟩
  obtain ⟨e, hep, hex, hye⟩ := hother
  have hey : e ≠ y := by intro h; rw [h, dist_self] at hye; norm_num at hye
  have he : dist (R.sectionPoint a) (R.sectionPoint b) = 1 := by
    rcases hexhaust hyp with he | rfl | rfl
    · exact (hn he.symm).elim
    · rcases hexhaust hep with he | he | rfl
      · exact (hex he).elim
      · exact (hey he).elim
      · exact hye
    · rcases hexhaust hep with he | rfl | he
      · exact (hex he).elim
      · rwa [dist_comm]
      · exact (hey he).elim
  exact no_unit_triangle_thin (R.sectionPoint_norm_bounds x) (R.sectionPoint_norm_bounds a)
    (R.sectionPoint_norm_bounds b) hxa hxb he

/-- The general thin collar already contains an odd unit cycle if it
has at most three pinches, with no centring condition on the fibres. -/
theorem odd_cycle_of_ncard_pinches_le_three (hE : R.pinches.Finite) (hcard : R.pinches.ncard ≤ 3) :
    ∃ x : R.window, ∃ w : (unitGraph R.window).Walk x x, w.IsCycle ∧ Odd w.length :=
  R.odd_cycle_of_subsingleton_branchingPinches hE (R.subsingleton_branchingPinches_of_ncard_le_three hE hcard)

end Radial

theorem reach_in_thin_band {w : ℂ} (hw : ‖w‖ ≤ 1 / 10) (a : Circle) :
    9 / 10 ≤ reach w a ∧ reach w a ≤ 11 / 10 := by
  have h₁ : ‖w‖ < 1 := hw.trans_lt (by norm_num)
  let d := projection w a
  let s := √(1 - ‖w‖ ^ 2 + d ^ 2)
  have hsquare : ‖w‖ ^ 2 < 1 := by simpa using (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr h₁
  have hs : s ^ 2 = 1 - ‖w‖ ^ 2 + d ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg d])
  have hds : |d| < s := (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by rw [hs, sq_abs]; linarith)
  have hpos : 0 < reach w a := by change 0 < d + s; linarith [(abs_lt.mp hds).1]
  let x := polar (reach w a) a
  have hx : ‖x‖ = reach w a := by simp [x, abs_of_pos hpos]
  have hdx : ‖x - w‖ = 1 := by rw [← dist_eq_norm]; exact (reach_spec h₁.le hpos a).2.2.mpr rfl
  have htri₁ := norm_sub_le x w
  have htri₂ := norm_add_le (x - w) w
  rw [hdx, hx] at htri₁
  rw [sub_add_cancel, hx, hdx] at htri₂
  constructor <;> linarith

namespace Anchors

variable (A : Anchors)

theorem raw_in_thin_band (hA : ∀ i w, w ∈ A.sites i → ‖w‖ ≤ 1 / 10) (a : Circle) :
    9 / 10 ≤ A.rawLo a ∧ A.rawHi a ≤ 11 / 10 := by
  have h₁ : 9 / 10 ≤ A.minReach 0 a :=
    Finset.le_inf' _ _ (fun w hw => (reach_in_thin_band (hA 0 w hw) a).1)
  have h₂ : A.maxReach 0 a ≤ 11 / 10 :=
    Finset.sup'_le _ _ (fun w hw => (reach_in_thin_band (hA 0 w hw) a).2)
  exact ⟨h₁.trans (A.minReach_le_rawLo 0 a), (A.rawHi_le_maxReach 0 a).trans h₂⟩

theorem small_clip_order (hA : ∀ i w, w ∈ A.sites i → ‖w‖ ≤ 1 / 10) (a : Circle) :
    max (9 / 10) (A.rawLo a) ≤ min (11 / 10) (A.rawHi a) := by
  rw [max_eq_right (A.raw_in_thin_band hA a).1, min_eq_right (A.raw_in_thin_band hA a).2]
  exact A.raw_order a

/-- A small-anchor collar does not need its raw endpoints clipped. -/
def smallClip (hA : ∀ i w, w ∈ A.sites i → ‖w‖ ≤ 1 / 10) : Radial := A.clip (A.small_clip_order hA)

theorem raw_eq_of_small_pinch (hA : ∀ i w, w ∈ A.sites i → ‖w‖ ≤ 1 / 10) {a : Circle}
    (ha : a ∈ (A.smallClip hA).pinches) :
    A.rawLo a = (A.smallClip hA).mid a ∧ A.rawHi a = (A.smallClip hA).mid a := by
  let R := A.smallClip hA
  have he : R.lo a = R.hi a := ha
  have hl : R.lo a = A.rawLo a := max_eq_right (A.raw_in_thin_band hA a).1
  have hh : R.hi a = A.rawHi a := min_eq_right (A.raw_in_thin_band hA a).2
  change A.rawLo a = (R.lo a + R.hi a) / 2 ∧ A.rawHi a = (R.lo a + R.hi a) / 2
  constructor <;> linarith

end Anchors
end
end HN.Collar
