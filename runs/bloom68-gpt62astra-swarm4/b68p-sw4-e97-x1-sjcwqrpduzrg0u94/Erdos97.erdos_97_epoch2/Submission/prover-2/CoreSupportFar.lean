import Submission.CoreSupportBox
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Nonzero half-sector rotations are strictly below the local support line

The clamped normal keeps the tangential projection smaller than `360/10^9`.
For one half-step we use the certified approximations to sine and cosine;
from two steps onwards Jordan's cosine bound suffices, all the way to the antipode.
-/
set_option exponentiation.threshold 2048
namespace E97Core
noncomputable section
open SupportAux
namespace SupportAux

/-- The other coefficient when the support of `rot k * p` is expanded. -/
private def tangent (b : Row) (p : ℂ) : ℝ := supportEta b * p.re - p.im

private theorem rotated (b : Row) (p : ℂ) (k : ℤ) :
    supportEval b (rot k * p) = Real.cos ((k:ℝ)*angle) * supportEval b p +
      Real.sin ((k:ℝ)*angle) * tangent b p := by
  simp only [supportEval, tangent, Complex.mul_re, Complex.mul_im]
  rw [rot, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

private theorem coeffs {z : Row → ℝ} (hx : ∀ i, |z i - x0 i| ≤ 1/(R:ℝ)) (b c : Row) :
    4999/10000 ≤ supportEval b (supportSite z c) ∧
    supportEval b (supportSite z c) - supportEval b (supportSite z b) ≤ 1329/10^15 ∧
    |tangent b (supportSite z c)| ≤ 360/10^9 := by
  obtain ⟨hx1,hx2,hy,_⟩ := sharp hx c
  have hv := (sharp hx b).2.2.2
  have he := supportEta_bound b
  have hm := mul_le_mul he hy (abs_nonneg _) (by norm_num)
  rw [← abs_mul, abs_le] at hm
  have hxa : |(supportSite z c).re| ≤ 5001/10000 := abs_le.mpr ⟨by linarith only [hx1], by linarith only [hx2]⟩
  have ht := mul_le_mul he hxa (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at ht
  refine ⟨?_, ?_, ?_⟩
  · unfold supportEval; linarith only [hm.1,hx1]
  · change (supportSite z c).re + supportEta b * (supportSite z c).im - _ ≤ _
    linarith only [hm.2,hx2,hv]
  · have hv := abs_sub_le (supportEta b * (supportSite z c).re) 0 ((supportSite z c).im)
    simp only [sub_zero, zero_sub, abs_neg] at hv
    unfold tangent
    linarith only [hv,ht,hy]

private theorem unit_step (hc : |Real.cos angle - (C:ℝ)/(D:ℝ)| ≤ 2/(D:ℝ))
    (hs : |Real.sin angle - (S:ℝ)/(D:ℝ)| ≤ 2/(D:ℝ)) (k : ℤ) (hk : k = 1 ∨ k = -1) :
    4933/10^15 ≤ 1 - Real.cos ((k:ℝ)*angle) ∧ |Real.sin ((k:ℝ)*angle)| ≤ 3142/10^9 := by
  have ca : (C:ℝ)/D + 2/(D:ℝ) ≤ 1 - 4933/10^15 := by norm_num [C,D]
  have sa : 2/(D:ℝ) + |(S:ℝ)/D| ≤ 3142/10^9 := by norm_num [S,D]
  have cc : 4933/10^15 ≤ 1 - Real.cos angle := by linarith only [ca,(abs_le.mp hc).2]
  have ss : |Real.sin angle| ≤ 3142/10^9 := by
    have h := abs_add_le (Real.sin angle - (S:ℝ)/D) ((S:ℝ)/D)
    rw [sub_add_cancel] at h
    linarith only [h,hs,sa]
  rcases hk with rfl | rfl <;> simpa using And.intro cc ss

private theorem coarse (k : ℤ) (hk : |k| ≤ (N:ℤ)) :
    (2 / (1000001:ℝ)^2) * |(k:ℝ)|^2 ≤ 1 - Real.cos ((k:ℝ)*angle) ∧
      |Real.sin ((k:ℝ)*angle)| ≤ (32/10^7)*|(k:ℝ)| := by
  have ha : 0 < angle := div_pos Real.pi_pos (by norm_num : 0 < (1000001:ℝ))
  have hk' : |(k:ℝ)| ≤ 1000001 := by exact_mod_cast hk
  have ade : |(k:ℝ)*angle| = |(k:ℝ)| * angle := by rw [abs_mul, abs_of_pos ha]
  have hθ : |(k:ℝ)*angle| ≤ Real.pi := by
    rw [ade]
    calc _ ≤ 1000001*angle := mul_le_mul_of_nonneg_right hk' ha.le
         _ = _ := by unfold angle; ring
  constructor
  · have h := Real.cos_le_one_sub_mul_cos_sq hθ
    have e : 2 / Real.pi^2 * ((k:ℝ)*angle)^2 = (2 / (1000001:ℝ)^2) * |(k:ℝ)|^2 := by
      rw [sq_abs]; unfold angle; field_simp [Real.pi_pos.ne']
    rw [e] at h
    linarith only [h]
  · refine Real.abs_sin_le_abs.trans ?_
    rw [ade, mul_comm]
    exact mul_le_mul_of_nonneg_right (by unfold angle; linarith only [Real.pi_lt_d2]) (abs_nonneg _)

end SupportAux

/-- No parity assumption is required for a nonzero principal rotation. -/
theorem support_nonzero {z : Row → ℝ} (hc : |Real.cos angle - (C:ℝ)/(D:ℝ)| ≤ 2/(D:ℝ))
    (hs : |Real.sin angle - (S:ℝ)/(D:ℝ)| ≤ 2/(D:ℝ)) (hx : ∀ i, |z i - x0 i| ≤ 1/(R:ℝ))
    (b c : Row) (k : ℤ) (hk : |k| ≤ (N:ℤ)) (hn : k ≠ 0) :
    supportEval b (rot k * supportSite z c) < supportEval b (supportSite z b) := by
  obtain ⟨hA,hdel,hB⟩ := coeffs hx b c
  rw [rotated]
  suffices go : ∃ L U : ℝ, L ≤ 1-Real.cos ((k:ℝ)*angle) ∧ |Real.sin ((k:ℝ)*angle)| ≤ U ∧
      1329/10^15 + U*(360/10^9) < L*(4999/10000) by
    obtain ⟨L,U,hL,hU,hgap⟩ := go
    have hd := mul_le_mul hL hA (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))
    have ht := mul_le_mul hU hB (abs_nonneg _) ((abs_nonneg _).trans hU)
    rw [← abs_mul] at ht
    linarith only [hgap,hdel,hd,(le_abs_self _).trans ht]
  by_cases hh : 2 ≤ |k|
  · obtain ⟨h1,h2⟩ := coarse k hk
    refine ⟨_, _, h1, h2, ?_⟩
    have ht : 2 ≤ |(k:ℝ)| := by exact_mod_cast hh
    have hd := mul_nonneg (sub_nonneg.mpr ht) (abs_nonneg (k:ℝ))
    linarith only [ht,hd]
  · have hb := abs_lt.mp (lt_of_not_ge hh)
    obtain ⟨h1,h2⟩ := unit_step hc hs k (by omega)
    exact ⟨_,_,h1,h2,by norm_num⟩

end
end E97Core
