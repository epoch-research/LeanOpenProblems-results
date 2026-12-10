import Submission.Core
import Submission.MacroAux

/-! Construction of the macrotriangle for an arbitrarily small upper bound on its first curvature. -/

noncomputable section
open scoped ComplexConjugate

namespace E97
open MacroAux

private theorem beta_data (R M : ℝ) (hM : Complex.normSq (g R) = M) (hp : 0 < M) :
    ‖beta (g R)‖ ^ 2 = (M + 2) / M ∧ (beta (g R)).re = (M + 1 / 2) / M := by
  have hre : (g R).re = -1 / 2 := rfl
  constructor
  · simp only [beta, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, Complex.normSq_inv,
      one_mul, Complex.conj_re, Complex.inv_re, hM, hre]
    field_simp [hp.ne']; ring
  · simp only [beta, Complex.sub_re, Complex.one_re, Complex.inv_re, hM, hre]
    field_simp [hp.ne']; ring

private theorem dg_bounds {M D : ℝ} (hM : 100 ≤ M) (hD : 0 ≤ D)
    (hsq : D ^ 2 = (M + 2) / M) : 1 ≤ D ∧ D ≤ 21 / 20 := by
  have hp : 0 < M := by linarith
  constructor
  · apply (one_le_sq_iff₀ hD).mp
    rw [hsq, le_div_iff₀ hp]
    linarith
  · apply (sq_le_sq₀ hD (by norm_num : (0 : ℝ) ≤ 21 / 20)).mp
    rw [hsq, div_le_iff₀ hp]
    linarith

private theorem base_estimates {d M D c kg kh : ℝ} (hd : 0 < d) (hM : 100 ≤ M)
    (hdM : 1 / d ≤ M) (hD : 1 ≤ D) (hD' : D ≤ 21 / 20)
    (hc : c = (M + 1 / 2) / (M * D)) (hkg : kg = (c - D⁻¹) / 2)
    (hkh : kh = (c - (M * D)⁻¹) / 2) :
    0 < kg ∧ 1 / 4 ≤ kh ∧ kg ≤ d ∧ kh ≤ 1 ∧ 0 < c / 2 - kh ∧ 9 / 10 ≤ c := by
  have hMp : 0 < M := by linarith
  have hDp : 0 < D := by linarith
  have hk₁ : kg = 1 / (4 * M * D) := by
    rw [hkg, hc]; field_simp [hMp.ne', hDp.ne']; ring
  have hk₂ : kh = (M - 1 / 2) / (2 * M * D) := by
    rw [hkh, hc]; field_simp [hMp.ne', hDp.ne']; ring
  have hgap : c / 2 - kh = 1 / (2 * M * D) := by
    rw [hkh]; field_simp [hMp.ne', hDp.ne']; ring
  have hlo : M ≤ M * D := by simpa using mul_le_mul_of_nonneg_left hD hMp.le
  have hhi := mul_le_mul_of_nonneg_left hD' hMp.le
  have hp₂ : 0 < 2 * M * D := by positivity
  have hp₄ : 0 < 4 * M * D := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk₁]; positivity
  · rw [hk₂, le_div_iff₀ hp₂]; linarith
  · rw [hk₁, one_div_le hp₄ hd]; linarith
  · rw [hk₂, div_le_iff₀ hp₂]; linarith
  · rw [hgap]; positivity
  · rw [hc, le_div_iff₀ (mul_pos hMp hDp)]; linarith

private theorem macro_ratios (G : ℂ) (hG : G ≠ 0) (l k : Layer) (hkl : k ≠ l) :
    let v := macroPt G k / macroPt G l
    v = G ∨ v = G⁻¹ ∨ v = G ^ 2 ∨ v = G ^ (-2 : ℤ) := by
  cases l <;> cases k <;>
    simp_all [macroPt, zpow_neg, zpow_ofNat, div_eq_mul_inv, pow_two]

private theorem base_outer (R D : ℝ) (u : ℂ) (hR : 1 ≤ R) (hD : 0 < D)
    (ha : beta (g R) = (D : ℂ) * u) (l k : Layer) (hkl : k ≠ l) :
    normal u (macroPt (g R) k / macroPt (g R) l - 1) < 0 := by
  let v := macroPt (g R) k / macroPt (g R) l
  have H := macro_support R hR v (macro_ratios _ (g_ne R) l k hkl)
  change (conj (beta (g R)) * (v - 1)).re < 0 at H
  rw [ha, map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul] at H
  exact neg_of_mul_neg_right H hD.le

/-- The direction of `beta (g R)` supports all three sites, and increasing `R`
makes the first curvature arbitrarily small without degenerating the second. -/
theorem exists_base (d : ℝ) (hd : 0 < d) : Nonempty (Base d) := by
  let R := 100 + 1 / d
  let M := R ^ 2 + 1 / 4
  let D := ‖beta (g R)‖
  let u := beta (g R) / (D : ℂ)
  have hR : 100 ≤ R := by dsimp [R]; linarith [one_div_pos.mpr hd]
  have hRM : R ≤ M := by dsimp [M]; nlinarith [sq_nonneg (R - 1)]
  have hM := hR.trans hRM
  have hdM : 1 / d ≤ M := le_trans (by dsimp [R]; linarith) hRM
  have hMp : 0 < M := by linarith
  have hR₁ : 1 ≤ R := by linarith
  obtain ⟨hsq, hre⟩ := beta_data R M (norm_g_sq R) hMp
  obtain ⟨hD, hD'⟩ := dg_bounds (D := D) hM (norm_nonneg _) hsq
  have hDp : 0 < D := by linarith
  have hu : ‖u‖ = 1 := by
    change ‖beta (g R) / (D : ℂ)‖ = 1
    rw [norm_div, Complex.norm_of_nonneg hDp.le]
    exact div_self hDp.ne'
  have ha : beta (g R) = (D : ℂ) * u :=
    (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hDp.ne')).symm
  have hc : u.re = (M + 1 / 2) / (M * D) := by
    change (beta (g R) / (D : ℂ)).re = _
    rw [Complex.div_ofReal_re, hre, div_div]
  have hpow : ((g R)⁻¹) ^ 2 = g R ^ (-2 : ℤ) := by
    simp only [inv_pow, zpow_neg, zpow_ofNat]
  have hs : beta (((g R)⁻¹) ^ 2) = (M : ℂ) * beta (g R) := by
    rw [hpow]; exact scaled_β R
  have hnH : ‖beta (((g R)⁻¹) ^ 2)‖ = M * D := by
    rw [hs, norm_mul, Complex.norm_of_nonneg hMp.le]
  have haH : beta (((g R)⁻¹) ^ 2) = (‖beta (((g R)⁻¹) ^ 2)‖ : ℂ) * u := by
    rw [hnH, Complex.ofReal_mul, mul_assoc, ← ha, hs]
  have hkh : kap u (((g R)⁻¹) ^ 2) = (u.re - (M * D)⁻¹) / 2 := by rw [kap, hnH]
  obtain ⟨hkg₀, hkh₀, hkg₁, hkh₁, hgap, hcos⟩ :=
    base_estimates (kg := kap u (g R)) hd hM hdM hD hD' hc rfl hkh
  refine ⟨{ g := g R, u := u, gnz := g_ne R, gone := ?_, hne := ?_, unit := hu,
            alignG := ha, alignH := haH, kGpos := hkg₀, kHpos := hkh₀,
            kGle := hkg₁, kHle := hkh₁, gap := hgap, cosine := hcos,
            outer := base_outer R D u hR₁ hDp ha }⟩
  · intro he
    have := congrArg Complex.re he
    norm_num [g] at this
  · rw [hpow]; intro he
    have hh := h_re_neg R hR₁
    norm_num [he] at hh

end E97
