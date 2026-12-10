import FormalConjecturesUtil

/-! Exact support of the three macroscopic sites. -/

open scoped ComplexConjugate
noncomputable section
namespace E97.MacroAux

/-- Representatives of the three macroscopic clusters. -/
def g (R : ℝ) : ℂ := ⟨-1/2, R⟩
def β (a : ℂ) := 1 - a⁻¹

theorem norm_g_sq (R : ℝ) : Complex.normSq (g R) = R^2 + 1/4 := by
  simp [g, Complex.normSq_apply]; ring

lemma g_ne (R : ℝ) : g R ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  norm_num [g] at this

lemma βg_ne (R : ℝ) : β (g R) ≠ 0 := by
  intro h
  have h' : g R = 1 := by
    have : (g R)⁻¹ = 1 := by dsimp [β] at h; linear_combination -h
    simpa using congrArg Inv.inv this
  have := congrArg Complex.re h'
  norm_num [g] at this

/-- The two relevant normals agree: the long-shell normal is m times the other one. -/
theorem scaled_β (R : ℝ) : β ((g R)^(-2:ℤ)) = ((R^2+1/4:ℝ):ℂ) * β (g R) := by
  have hg := g_ne R
  have H : -g R * (g R + 1) = ((R^2+1/4:ℝ):ℂ) := by
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, g] <;> ring
  rw [← H]
  simp only [β, zpow_neg, zpow_ofNat, inv_inv]; field_simp; ring

lemma h_re_neg (R : ℝ) (hR : 1 ≤ R) : ((g R)^(-2:ℤ)).re < 0 := by
  simp only [zpow_neg, zpow_ofNat, Complex.inv_re]
  have hnorm : 0 < Complex.normSq (g R ^ 2) := Complex.normSq_pos.mpr (pow_ne_zero _ (g_ne _))
  have H : (g R ^ 2).re < 0 := by simp [pow_two, Complex.mul_re, g]; nlinarith
  exact mul_neg_of_neg_of_pos H (inv_pos.mpr hnorm)

/-- Macro support, with an unnormalized common normal. -/
theorem macro_support (R : ℝ) (hR : 1 ≤ R) (v : ℂ)
    (hv : v = g R ∨ v = (g R)⁻¹ ∨ v = g R^2 ∨ v = (g R)^(-2:ℤ)) :
    ((starRingEnd ℂ (β (g R))) * (v - 1)).re < 0 := by
  have hg := g_ne R
  have hb := βg_ne R
  have hn : 0 < Complex.normSq (β (g R)) := Complex.normSq_pos.mpr hb
  have hm : 0 < R^2+1/4 := by positivity
  have H := scaled_β R
  have hhg : g R * β (g R) = g R - 1 := by dsimp [β]; field_simp
  have hhr : (g R ^ (-2 : ℤ)) * β ((g R)^(-2:ℤ)) = (g R)^(-2:ℤ) - 1 := by
    dsimp [β]; rw [mul_sub, mul_one, mul_inv_cancel₀ (zpow_ne_zero _ hg)]
  have sn : starRingEnd ℂ (β (g R)) * β (g R) = (Complex.normSq (β (g R)):ℂ) := by
    rw [mul_comm]; exact Complex.mul_conj _
  rcases hv with rfl | rfl | rfl | rfl
  · rw [← hhg, mul_left_comm, sn, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, mul_zero, sub_zero]; change (-1/2:ℝ)*_ < 0; nlinarith
  · have H0 : (g R)⁻¹-1 = -(β (g R)) := by simp [β]
    rw [H0, mul_neg, sn]; simpa using hn
  · have H0 : g R ^2 -1 = -(β ((g R)^(-2:ℤ))) := by
      simp only [β,zpow_neg,zpow_ofNat,inv_inv]; ring
    rw [H0,H,mul_neg,mul_left_comm,sn, ← Complex.ofReal_mul, Complex.neg_re, Complex.ofReal_re]; exact neg_neg_of_pos (mul_pos hm hn)
  · rw [← hhr, H, mul_left_comm (starRingEnd ℂ _) (g R^(-2:ℤ)), mul_left_comm (starRingEnd ℂ _) (_:ℂ) (_:ℂ), sn]
    have hgn := h_re_neg R hR
    rw [← Complex.ofReal_mul,Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, mul_zero, sub_zero]; exact mul_neg_of_neg_of_pos hgn (mul_pos hm hn)

end E97.MacroAux
