import Submission.StarWindowScaleElementary
import Submission.StarWindowBernoulliDebt
import Submission.StarWindowPunctureParameters

/-! # Exact consequences of the immutable cutoff data -/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowPreprocess
open StarWindowCutoff
variable {D : ScaleData} (T : Gates D)

lemma p_eq_initial : p = StarWindowPuncture.initialP := rfl
lemma p_eq_cap : p = StarWindowBernoulli.samplingCap := rfl
lemma p_small : p ≤ (2 : ℝ) ^ (-40 : ℤ) := by norm_num [p]
lemma p_le_one : p ≤ 1 := by norm_num [p]
include T
lemma h_pos : 0 < D.h := by linarith [T.h_two]
lemma N_pos : 0 < (D.N : ℝ) := by linarith [T.h_two, T.order_window.1]
lemma Bret_nonneg : 0 ≤ D.Bret := by
  have hp := p_pos.le; have ht := T.t_pos.le; have hs := T.s_pos.le
  unfold ScaleData.Bret
  positivity
lemma d0_le_h : D.d0 ≤ D.h := D.d0_le_h (by linarith [T.h_two])
lemma t_le_h128 : D.t ≤ D.h / 128 := by
  have hm := T.mass
  have hn := (Real.rpow_pos_of_pos (h_pos T) (-1 / 200 : ℝ)).le
  change 4 * D.h ^ (-1 / 200 : ℝ) + 4 * D.h ^ (-1 / 400 : ℝ) ≤ 1 / 32 at hm
  have hr : D.t / D.h ≤ 1 / 128 := by
    rw [ScaleData.t, StarWindow.trimScale_div_h (h_pos T)]
    linarith
  have hx := (div_le_iff₀ (h_pos T)).mp hr
  linarith
lemma t_le_half : D.t ≤ D.h / 2 := by linarith [t_le_h128 T, h_pos T]
lemma initial_scalar : D.s / D.d0 ≤ p / 2 := by
  have hb : 0 ≤ 8 * D.Bret / D.h := by positivity [Bret_nonneg T, h_pos T]
  have hg := T.source_diet
  linear_combination hg / 2 + hb / 2
lemma twice_s_le : 2 * D.s ≤ p * D.h := by
  have hs : 2 * D.s ≤ p * D.d0 := by
    have h := (div_le_iff₀ T.d0_pos).mp (initial_scalar T)
    linarith
  exact hs.trans (mul_le_mul_of_nonneg_left (d0_le_h T) p_pos.le)
lemma reservation_margin : 0 < (1 - 4 * p) * (D.h - D.t) - 2 * D.s - D.t := by
  have ht := t_le_h128 T
  have hs := twice_s_le T
  have hh := h_pos T
  norm_num [p] at *
  nlinarith
omit T in
lemma smoothed_core_jump : 2 / D.gamma + 4 / D.d0 = D.Rsm / 2 := by
  unfold ScaleData.Rsm ScaleData.g
  ring
omit T in
lemma smoothed_reference_jump : 2 / D.lambdaStar + 4 / D.dStar = D.Rsm := by
  unfold ScaleData.Rsm ScaleData.g ScaleData.lambdaStar ScaleData.dStar
  ring
lemma mask_scalar_error : 4 * D.s / D.dStar ≤ 1 / (2 ^ 24 : ℝ) := by
  have hg : 0 ≤ 1 / D.g := by positivity [T.g_pos]
  have hb : 8 * D.s / D.d0 ≤ D.Rsm * D.s := by
    calc
      _ ≤ 8 * D.s / D.d0 + (1 / D.g) * D.s := le_add_of_nonneg_right (mul_nonneg hg T.s_pos.le)
      _ = _ := by unfold ScaleData.Rsm; ring
  change 4 * D.s / (D.d0 / 2) ≤ _
  calc
    _ = 8 * D.s / D.d0 := by ring
    _ ≤ _ := hb.trans T.small_risk
lemma private_column_error : 2 * D.s / D.dStar ≤ 1 / (2 ^ 25 : ℝ) := by
  linear_combination (mask_scalar_error T) / 2
lemma private_column : (5 / 4 : ℝ) * p + 2 * D.s / D.dStar < 1 / 256 := by
  have := private_column_error T
  norm_num [p] at *
  linarith
lemma shared_column : 16 * D.N * D.Bret / ((D.q : ℝ) * D.h) + 8 * D.s / D.h < 1 / 256 := by
  have hs0 := T.s_pos.le
  have hs : 8 * D.s / D.h ≤ 1 / (2 ^ 24 : ℝ) := by
    have hd := d0_le_h T
    have h := div_le_div_of_nonneg_left (by positivity : 0 ≤ 8 * D.s) T.d0_pos hd
    have he : 8 * D.s / D.d0 = 4 * D.s / D.dStar := by unfold ScaleData.dStar; ring
    exact h.trans (by rw [he]; exact mask_scalar_error T)
  have hg : 16 * D.N * D.Bret / ((D.q : ℝ) * D.h) ≤ 16 / (2 ^ 14 : ℝ) := by
    linear_combination 16 * T.weighted_column
  norm_num at hs hg ⊢
  linarith
lemma shared_occurrence_mean :
    (2 / (D.q : ℝ)) * (D.t + 2 * p * D.q + D.s + D.Bret) ≤ 1 / (2 ^ 16 : ℝ) := by
  have hq : (0 : ℝ) < D.q := by exact_mod_cast T.q_pos
  have he : (2 / (D.q : ℝ)) * (D.t + 2 * p * D.q + D.s + D.Bret) =
      2 * ((D.t + D.Bret + D.s) / D.q) + 4 * p := by field_simp; ring
  rw [he]
  have hg := T.shared_palette
  norm_num [p] at *
  linarith
omit T in
lemma private_occurrence_mean : (5 / 8 : ℝ) * p ≤ 1 / (2 ^ 16 : ℝ) := by norm_num [p]
omit T in
lemma mask_spectral_threshold : 2 * (1 / (2 ^ 16 : ℝ)) + 1 / 128 < 1 / 64 := by norm_num
lemma mask_row_threshold : 2 * (1 / (2 ^ 16 : ℝ)) + 4 * D.s / D.dStar < 1 / 64 := by
  have := mask_scalar_error T
  norm_num at *
  linarith
lemma scalar_allowance_nonneg : 0 ≤ D.scalarFailure := by unfold ScaleData.scalarFailure; positivity
lemma scalar_one_block : (D.N : ℝ) * Real.exp (-D.s) ≤ D.scalarFailure / 8 := by
  unfold ScaleData.scalarFailure
  have hQ : 0 ≤ (D.Q : ℝ) := Nat.cast_nonneg _
  have he : 0 ≤ (D.N : ℝ) * Real.exp (-D.s) := by positivity
  nlinarith
lemma return_union : (D.N : ℝ) * Real.exp (-D.s) < 1 := by
  have := scalar_one_block T
  linarith [T.scalar_probability]
end StarWindowPreprocess
