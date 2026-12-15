import Submission.Maynard.PiecewiseTest

/-!
# Smooth approximation of the explicit step profile

Each step is replaced by a product of two standard `C∞` transitions,
with transition width tending to zero.  The approximation is uniformly
bounded independently of the smoothing parameter and eventually agrees
with the step profile at every non-endpoint.  This is an analytic
regularization, not an arithmetic sieve assertion.
-/

open Filter Finset Set
open scoped Topology BigOperators

namespace Maynard.SmoothProfile

open Maynard.VariationalStep Maynard.PiecewiseTest

/-- A smooth bump on one of the seven closed step intervals. -/
noncomputable def smoothBlock (n : ℕ) (j : Fin 7) (t : ℝ) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 1) * (t - lower j)) *
    Real.smoothTransition (((n : ℝ) + 1) * (upper j - t))

/-- The finite smooth approximation of the seven-step profile. -/
noncomputable def smoothG (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j : Fin 7, amplitude j * smoothBlock n j t

theorem smoothBlock_contDiff (n : ℕ) (j : Fin 7) (r : ℕ∞) :
    ContDiff ℝ r (smoothBlock n j) := by
  unfold smoothBlock
  fun_prop

theorem smoothG_contDiff (n : ℕ) (r : ℕ∞) : ContDiff ℝ r (smoothG n) := by
  unfold smoothG
  exact ContDiff.sum (fun j hj => contDiff_const.mul (smoothBlock_contDiff n j r))

theorem smoothBlock_bounds (n : ℕ) (j : Fin 7) (t : ℝ) :
    0 ≤ smoothBlock n j t ∧ smoothBlock n j t ≤ 1 := by
  unfold smoothBlock
  constructor
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)

theorem smoothG_bounds (n : ℕ) (t : ℝ) : 0 ≤ smoothG n t ∧ smoothG n t ≤ 7 := by
  unfold smoothG
  constructor
  · exact Finset.sum_nonneg (fun j hj => mul_nonneg (amplitude_nonneg j) (smoothBlock_bounds n j t).1)
  · calc
      _ ≤ ∑ _j : Fin 7, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_one₀ (amplitude_le_one j) (smoothBlock_bounds n j t).1
          (smoothBlock_bounds n j t).2
      _ = 7 := by simp

/-- Outside a block's closed interval, its smooth approximation is exactly
zero for every smoothing parameter (including the endpoints). -/
theorem smoothBlock_zero_of_not_inside (n : ℕ) (j : Fin 7) {t : ℝ}
    (ht : t ≤ lower j ∨ upper j ≤ t) : smoothBlock n j t = 0 := by
  unfold smoothBlock
  rcases ht with ht | ht
  · rw [Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) (sub_nonpos.mpr ht))]
    simp
  · rw [Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) (sub_nonpos.mpr ht))]
    simp


/-- Each smoothed bump is pointwise dominated by the corresponding step;
this holds even at the endpoints, where the smooth bump is zero. -/
theorem smoothBlock_mul_le_indicator (n : ℕ) (j : Fin 7) (t : ℝ) :
    amplitude j * smoothBlock n j t ≤
      (block j).indicator (fun _ => amplitude j) t := by
  by_cases ht : t ∈ block j
  · rw [Set.indicator_of_mem ht]
    have hb := (smoothBlock_bounds n j t).2
    have ha := amplitude_nonneg j
    nlinarith
  · have hor : t ≤ lower j ∨ upper j ≤ t := by
      have ht' : ¬ (lower j < t ∧ t ≤ upper j) := ht
      by_cases hlo : t ≤ lower j
      · exact Or.inl hlo
      · by_cases hhi : t ≤ upper j
        · exact False.elim (ht' ⟨lt_of_not_ge hlo, hhi⟩)
        · exact Or.inr (le_of_lt (lt_of_not_ge hhi))
    rw [smoothBlock_zero_of_not_inside n j hor, Set.indicator_of_notMem ht]
    simp

/-- The smooth profile is nonnegative and dominated by the original profile. -/
theorem smoothG_le_g (n : ℕ) (t : ℝ) : smoothG n t ≤ g t := by
  unfold smoothG g
  exact Finset.sum_le_sum (fun j hj => smoothBlock_mul_le_indicator n j t)

theorem smoothG_le_one (n : ℕ) (t : ℝ) : smoothG n t ≤ 1 :=
  (smoothG_le_g n t).trans (g_le_one t)

/-- A point strictly inside a block is eventually in the flat part of both
smooth transitions. -/
theorem eventually_smoothBlock_eq_one (j : Fin 7) {t : ℝ}
    (hlo : lower j < t) (hhi : t < upper j) :
    ∀ᶠ n : ℕ in atTop, smoothBlock n j t = 1 := by
  have htop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have ha : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (t - lower j)) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos (sub_pos.mpr hlo)).2 htop
  have hb : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (upper j - t)) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos (sub_pos.mpr hhi)).2 htop
  filter_upwards [(tendsto_atTop.1 ha) 1, (tendsto_atTop.1 hb) 1] with n hn hn'
  simp only [smoothBlock, Real.smoothTransition.one_of_one_le hn,
    Real.smoothTransition.one_of_one_le hn', one_mul]

/-- Away from the endpoints the smoothed block eventually coincides exactly
with the corresponding original step indicator. -/
theorem eventually_smoothBlock_eq_indicator (j : Fin 7) {t : ℝ}
    (hlo : t ≠ lower j) (hhi : t ≠ upper j) :
    ∀ᶠ n : ℕ in atTop,
      amplitude j * smoothBlock n j t =
        (block j).indicator (fun _ => amplitude j) t := by
  by_cases hl : lower j < t
  · by_cases hu : t < upper j
    · have ht : t ∈ block j := ⟨hl, hu.le⟩
      filter_upwards [eventually_smoothBlock_eq_one j hl hu] with n hn
      simp [hn, ht]
    · have hu' : upper j ≤ t := le_of_not_gt hu
      have ht : t ∉ block j := by
        intro h
        have he : t = upper j := le_antisymm h.2 hu'
        exact hhi he
      filter_upwards [] with n
      rw [smoothBlock_zero_of_not_inside n j (Or.inr hu')]
      simp [ht]
  · have hl' : t ≤ lower j := le_of_not_gt hl
    have ht : t ∉ block j := by
      intro h
      exact (not_lt_of_ge hl') h.1
    filter_upwards [] with n
    rw [smoothBlock_zero_of_not_inside n j (Or.inl hl')]
    simp [ht]

/-- Finite summation makes the whole smooth profile eventually agree with
`g` at every point outside the finite endpoint set. -/
theorem eventually_smoothG_eq_g {t : ℝ}
    (hlo : ∀ j : Fin 7, t ≠ lower j) (hhi : ∀ j : Fin 7, t ≠ upper j) :
    ∀ᶠ n : ℕ in atTop, smoothG n t = g t := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ j : Fin 7,
      amplitude j * smoothBlock n j t =
        (block j).indicator (fun _ => amplitude j) t :=
    Filter.eventually_all.mpr (fun j => eventually_smoothBlock_eq_indicator j (hlo j) (hhi j))
  filter_upwards [h] with n hn
  unfold smoothG g
  exact Finset.sum_congr rfl (fun j hj => hn j)

/-- The smooth profile vanishes on the nonpositive half-line. -/
theorem smoothG_zero_of_nonpos (n : ℕ) {t : ℝ} (ht : t ≤ 0) : smoothG n t = 0 := by
  unfold smoothG
  apply Finset.sum_eq_zero
  intro j hj
  have hlo : 0 ≤ lower j := by fin_cases j <;> norm_num [lower]
  rw [smoothBlock_zero_of_not_inside n j (Or.inl (ht.trans hlo))]
  simp

#print axioms smoothG_contDiff
#print axioms smoothG_bounds
#print axioms eventually_smoothG_eq_g
#print axioms smoothG_zero_of_nonpos

end Maynard.SmoothProfile
