import Submission.StarWindowScaleData

/-!
# Pointwise scale identities, positivity, and explicit ceiling slack

These statements use the actual core definitions and the original order
window. The reservoir tolerance is exactly `xi/4`.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
noncomputable section
namespace StarWindowCutoff

lemma p_pos : 0 < p := by norm_num [p]
lemma beta_pos : 0 < beta := by norm_num [beta]
lemma kappa_pos : 0 < kappa := by norm_num [kappa]
lemma Psi_nonneg {a R tau : ℝ} (ha : 0 ≤ a) : 0 ≤ Psi a R tau := by
  unfold Psi
  positivity

lemma reservoir_survival_pos : 0 < 1 - reservoirXi := by
  simpa only [reservoirXi, sub_sub_cancel] using
    Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(1 : ℝ) / 256)

lemma reservoir_survival_pow : (1 - reservoirXi) ^ 256 = (1 / 2 : ℝ) := by
  rw [reservoirXi, sub_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

lemma reservoirXi_bounds : (1 / 1024 : ℝ) < reservoirXi ∧ reservoirXi < 1 / 256 := by
  constructor
  · by_contra hn
    have hle : (1023 / 1024 : ℝ) ≤ 1 - reservoirXi := by linarith
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1023 / 1024) hle 256
    rw [reservoir_survival_pow] at hpow
    norm_num at hpow
  · by_contra hn
    have hle : 1 - reservoirXi ≤ (255 / 256 : ℝ) := by linarith
    have hpow := pow_le_pow_left₀ reservoir_survival_pos.le hle 256
    rw [reservoir_survival_pow] at hpow
    norm_num at hpow

lemma reservoir_tolerance_pos : 0 < reservoirXi / 4 := by linarith [reservoirXi_bounds.1]

namespace ScaleData
variable (D : ScaleData)

lemma F_ge_one : 1 ≤ D.F := by
  unfold F StarWindow.coreLogFactor
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

lemma F_pos : 0 < D.F := lt_of_lt_of_le (by norm_num) D.F_ge_one

lemma order_pos (hh : 1 ≤ D.h) (hw : Admissible D.N D.h) : 0 < (D.N : ℝ) := by
  have := hw.1
  linarith

lemma order_ge_one (hh : 1 ≤ D.h) (hw : Admissible D.N D.h) : 1 ≤ (D.N : ℝ) := by
  have := hw.1
  linarith

lemma h_pos (hh : 1 ≤ D.h) : 0 < D.h := by linarith
lemma d0_pos (hh : 0 < D.h) : 0 < D.d0 := StarWindow.coreScale_pos hh
lemma t_pos (hh : 0 < D.h) : 0 < D.t := StarWindow.trimScale_pos hh
lemma q0_pos (hh : 0 < D.h) : 0 < D.q0 := StarWindow.exceptionScale_pos hh
lemma dStar_pos (hh : 0 < D.h) : 0 < D.dStar := div_pos (D.d0_pos hh) (by norm_num)

lemma gamma_pos (hh : 0 < D.h) (hN : 0 < (D.N : ℝ)) : 0 < D.gamma := by
  unfold gamma StarWindow.coreGap
  exact div_pos (sq_pos_of_pos (StarWindow.coreCutThreshold_pos hh _ _)) (by positivity)

lemma g_pos (hh : 0 < D.h) (hN : 0 < (D.N : ℝ)) : 0 < D.g := by
  exact div_pos (D.gamma_pos hh hN) (by norm_num)

lemma lambdaStar_pos (hh : 0 < D.h) (hN : 0 < (D.N : ℝ)) : 0 < D.lambdaStar := by
  exact div_pos (D.gamma_pos hh hN) (by norm_num)

lemma q_pos (hh : 0 < D.h) : 0 < D.q := Nat.ceil_pos.mpr (D.q0_pos hh)
lemma q0_le_q : D.q0 ≤ (D.q : ℝ) := Nat.le_ceil _
lemma q_lt_add_one (hh : 0 < D.h) : (D.q : ℝ) < D.q0 + 1 :=
  Nat.ceil_lt_add_one (D.q0_pos hh).le

lemma d0_le_h (hh : 1 ≤ D.h) : D.d0 ≤ D.h := by
  unfold d0 StarWindow.coreScale
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hh
    (by norm_num : (199 / 200 : ℝ) ≤ 1)

lemma q0_le_h (hh : 1 ≤ D.h) : D.q0 ≤ D.h := by
  unfold q0 StarWindow.exceptionScale
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hh
    (by norm_num : (799 / 800 : ℝ) ≤ 1)

lemma q_le_order (hh : 1 ≤ D.h) (hw : Admissible D.N D.h) : D.q ≤ D.N := by
  apply Nat.ceil_le.mpr
  exact (D.q0_le_h hh).trans (by linarith [hw.1])

lemma Q_le_seventeen (hh : 1 ≤ D.h) (hw : Admissible D.N D.h) : D.Q ≤ 17 * D.N := by
  have hq := D.q_le_order hh hw
  unfold Q
  omega

lemma scalar_argument_gt_one (hh : 1 ≤ D.h) (hw : Admissible D.N D.h) :
    1 < 64 * (D.N : ℝ) * ((D.Q : ℝ) + 1) := by
  have hN := D.order_ge_one hh hw
  have hQ : 0 ≤ (D.Q : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma s_pos (hh : 1 ≤ D.h) (hw : Admissible D.N D.h) : 0 < D.s := by
  unfold s
  exact mul_pos (by norm_num) (Real.log_pos (D.scalar_argument_gt_one hh hw))

lemma mix_log_argument_gt_one (hh : 1 ≤ D.h) (hw : Admissible D.N D.h) :
    1 < 64 * (D.N : ℝ) ^ 2 / D.dStar := by
  have hd := D.dStar_pos (D.h_pos hh)
  have hdN : D.dStar ≤ (D.N : ℝ) := by
    unfold dStar
    linarith [D.d0_le_h hh, hw.1, D.d0_pos (D.h_pos hh)]
  have hN := D.order_ge_one hh hw
  apply (lt_div_iff₀ hd).mpr
  nlinarith [sq_nonneg ((D.N : ℝ) - 1)]

lemma mixArgument_pos (hh : 1 ≤ D.h) (hw : Admissible D.N D.h) : 0 < D.mixArgument := by
  have hN := D.order_pos hh hw
  have hg := D.g_pos (D.h_pos hh) hN
  have hl := Real.log_pos (D.mix_log_argument_gt_one hh hw)
  unfold mixArgument
  positivity

lemma kStar_pos (hh : 1 ≤ D.h) (hw : Admissible D.N D.h) : 0 < D.kStar := by
  have hd := D.d0_pos (D.h_pos hh)
  have hN := D.order_pos hh hw
  apply Nat.ceil_pos.mpr
  positivity

lemma kStar_slack (hh : 1 ≤ D.h) (_hw : Admissible D.N D.h) :
    64 * (D.N : ℝ) / D.d0 ≤ (D.kStar : ℝ) ∧
      (D.kStar : ℝ) < 64 * (D.N : ℝ) / D.d0 + 1 := by
  have hd := D.d0_pos (D.h_pos hh)
  exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩

lemma ell_pos : 0 < D.ell := by unfold ell; omega

/-- Both the ceiling and the final odd-length offset are retained. -/
lemma ell_slack (hh : 1 ≤ D.h) (hw : Admissible D.N D.h) :
    (D.ell : ℝ) + 1 < 2 * D.mixArgument + 4 := by
  have hc := Nat.ceil_lt_add_one (D.mixArgument_pos hh hw).le
  unfold ell
  push_cast
  linarith

lemma Rsm_pos (hh : 1 ≤ D.h) (hw : Admissible D.N D.h) : 0 < D.Rsm := by
  have hg := D.g_pos (D.h_pos hh) (D.order_pos hh hw)
  have hd := D.d0_pos (D.h_pos hh)
  unfold Rsm
  positivity

lemma Bret_pos (hh : 1 ≤ D.h) (hw : Admissible D.N D.h) : 0 < D.Bret := by
  have ht := D.t_pos (D.h_pos hh)
  have hs := D.s_pos hh hw
  have hp := p_pos
  unfold Bret
  positivity

/-- Exact retuned numerator exponent; no substitution `N=h` is made. -/
lemma gamma_eq (hh : 0 < D.h) :
    D.gamma = D.h ^ (197 / 100 : ℝ) / (8192 * D.F ^ 2 * D.N) := by
  have hn : (StarWindow.coreScale D.h * D.h ^ (-StarWindow.plannedRetuning)) ^ 2 =
      D.h ^ (197 / 100 : ℝ) := by
    unfold StarWindow.coreScale StarWindow.plannedRetuning
    rw [← Real.rpow_add hh, ← Real.rpow_natCast, ← Real.rpow_mul hh.le]
    norm_num
  unfold gamma StarWindow.coreGap StarWindow.coreCutThreshold
  rw [div_pow, ← hn]
  unfold F
  ring

lemma inv_g_eq (hh : 0 < D.h) :
    1 / D.g = 32768 * D.F ^ 2 * (D.N : ℝ) * D.h ^ (-197 / 100 : ℝ) := by
  rw [g, D.gamma_eq hh]
  rw [show (-197 / 100 : ℝ) = -(197 / 100 : ℝ) by norm_num, Real.rpow_neg hh.le]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

lemma g_eq_half_lambda : D.g = D.lambdaStar / 2 := by unfold g lambdaStar; ring

/-- Equivalent smoothed-star formula in the actual reference degree/gap notation. -/
lemma Rsm_eq_reference_risk : D.Rsm = 2 / D.lambdaStar + 4 / D.dStar := by
  unfold Rsm g lambdaStar dStar
  ring

/-- The routing degree scale agrees with `ceil(32N/d*)`, including its ceiling. -/
lemma kStar_eq_reference_scale : D.kStar = ⌈32 * (D.N : ℝ) / D.dStar⌉₊ := by
  unfold kStar dStar
  congr 1
  ring

lemma local_gap_of_gap_upper (hh : 0 < D.h) (hg : D.gamma ≤ D.d0 / 8192) :
    D.g ≤ min (D.lambdaStar / 2) (D.dStar / 2) := by
  apply le_min
  · exact le_of_eq D.g_eq_half_lambda
  · have hd := D.d0_pos hh
    unfold g dStar
    linarith

lemma P6_nonneg : 0 ≤ D.P6 := mul_nonneg (Nat.cast_nonneg _) (Psi_nonneg (Nat.cast_nonneg _))
lemma C6_nonneg : 0 ≤ D.C6 := by
  unfold C6
  exact add_nonneg
    (mul_nonneg (by positivity) (Psi_nonneg (Nat.cast_nonneg _)))
    (mul_nonneg (by positivity) (Psi_nonneg (by positivity)))
lemma R6_nonneg : 0 ≤ D.R6 := by
  exact mul_nonneg (by positivity) (Psi_nonneg (Nat.cast_nonneg _))
lemma H6_nonneg : 0 ≤ D.H6 := by
  exact mul_nonneg (Nat.cast_nonneg _) (Psi_nonneg (by positivity))
lemma B6_nonneg : 0 ≤ D.B6 := by
  exact add_nonneg (add_nonneg (add_nonneg D.P6_nonneg D.C6_nonneg) D.R6_nonneg) D.H6_nonneg

end ScaleData
end StarWindowCutoff
