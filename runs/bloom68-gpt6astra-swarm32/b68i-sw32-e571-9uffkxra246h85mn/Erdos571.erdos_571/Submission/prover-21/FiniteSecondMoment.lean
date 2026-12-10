import FormalConjecturesUtil

/-! Finite weighted first- and second-moment estimates for event counts. -/

namespace Erdos571

section FiniteMoments

variable {Ω E : Type*} [Fintype Ω] [Fintype E]

open scoped Classical in
/-- The mean of a count of equally likely events. -/
theorem indicatorCount_mean (w : Ω → ℝ) (C : Ω → E → Prop) (p : ℝ)
    (hprob : ∀ e, (∑ ω, if C ω e then w ω else 0) = p) :
    (∑ ω, w ω * (∑ e, if C ω e then (1 : ℝ) else 0)) = (Fintype.card E : ℝ) * p := by
  classical
  simp_rw [Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp [hprob]

open scoped Classical in
/-- The exact second moment of a count of pairwise independent equally likely events. -/
theorem indicatorCount_second_moment (w : Ω → ℝ) (C : Ω → E → Prop) (p : ℝ)
    (hjoint : ∀ e f, (∑ ω, if C ω e ∧ C ω f then w ω else 0) =
      if e = f then p else p ^ 2) :
    (∑ ω, w ω * (∑ e, if C ω e then (1 : ℝ) else 0) ^ 2) =
      (Fintype.card E : ℝ) * p +
        (Fintype.card E : ℝ) * ((Fintype.card E : ℝ) - 1) * p ^ 2 := by
  classical
  calc
    _ = ∑ ω : Ω, ∑ e : E, ∑ f : E, if C ω e ∧ C ω f then w ω else 0 := by
      apply Finset.sum_congr rfl
      intro ω _
      simp_rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro f _
      by_cases he : C ω e <;> by_cases hf : C ω f <;> simp [he, hf]
    _ = ∑ e : E, ∑ f : E, ∑ ω : Ω, if C ω e ∧ C ω f then w ω else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_comm]
    _ = ∑ e : E, ∑ f : E, if e = f then p else p ^ 2 := by simp_rw [hjoint]
    _ = _ := by
      have hsum (e : E) : (∑ f : E, if e = f then p else p ^ 2) =
          (Fintype.card E : ℝ) * p ^ 2 + p - p ^ 2 := by
        calc
          _ = ∑ f : E, (p ^ 2 + if e = f then p - p ^ 2 else 0) := by
            apply Finset.sum_congr rfl
            intro f _
            split_ifs <;> ring
          _ = _ := by simp [Finset.sum_add_distrib, add_sub_assoc]
      simp_rw [hsum]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- Expansion of a finite weighted centered second moment. -/
theorem weighted_centered_second_moment (w X : Ω → ℝ) (μ : ℝ) :
    (∑ ω, w ω * (X ω - μ) ^ 2) =
      (∑ ω, w ω * X ω ^ 2) - 2 * μ * (∑ ω, w ω * X ω) + μ ^ 2 * (∑ ω, w ω) := by
  calc
    _ = ∑ ω, (w ω * X ω ^ 2 - (2 * μ) * (w ω * X ω) + μ ^ 2 * w ω) := by
      apply Finset.sum_congr rfl
      intro ω _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

open scoped Classical in
/-- Pairwise independence suffices for the variance of the total event count. -/
theorem indicatorCount_variance (w : Ω → ℝ) (C : Ω → E → Prop) (p : ℝ)
    (hw : ∑ ω, w ω = 1)
    (hprob : ∀ e, (∑ ω, if C ω e then w ω else 0) = p)
    (hjoint : ∀ e f, (∑ ω, if C ω e ∧ C ω f then w ω else 0) =
      if e = f then p else p ^ 2) :
    (∑ ω, w ω * ((∑ e, if C ω e then (1 : ℝ) else 0) -
      (Fintype.card E : ℝ) * p) ^ 2) = (Fintype.card E : ℝ) * p * (1 - p) := by
  rw [weighted_centered_second_moment, indicatorCount_second_moment w C p hjoint,
    indicatorCount_mean w C p hprob, hw]
  ring

open scoped Classical in
/-- A direct finite Chebyshev bound at half the mean; only the displayed centered
second-moment bound is needed. -/
theorem finite_lower_tail (w X : Ω → ℝ) (μ : ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hμ : 0 < μ)
    (hvar : (∑ ω, w ω * (X ω - μ) ^ 2) ≤ μ) :
    (∑ ω, if X ω < μ / 2 then w ω else 0) ≤ 4 / μ := by
  classical
  have hμsq : 0 < μ ^ 2 := sq_pos_of_pos hμ
  calc
    _ ≤ ∑ ω, (4 * (w ω * (X ω - μ) ^ 2)) / μ ^ 2 := by
      apply Finset.sum_le_sum
      intro ω _
      by_cases h : X ω < μ / 2
      · rw [if_pos h]
        apply (le_div_iff₀ hμsq).2
        have hsq : μ ^ 2 ≤ 4 * (X ω - μ) ^ 2 := by
          have hmul : 0 ≤ μ * (μ / 2 - X ω) := mul_nonneg hμ.le (by linarith)
          nlinarith [sq_nonneg (X ω - μ / 2)]
        nlinarith [mul_le_mul_of_nonneg_left hsq (hw ω)]
      · rw [if_neg h]
        exact div_nonneg (mul_nonneg (by norm_num)
          (mul_nonneg (hw ω) (sq_nonneg _))) hμsq.le
    _ = 4 * (∑ ω, w ω * (X ω - μ) ^ 2) / μ ^ 2 := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
    _ ≤ 4 * μ / μ ^ 2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hvar (by norm_num)) hμsq.le
    _ = 4 / μ := by field_simp

open scoped Classical in
/-- A good outcome with at least half the mean exists whenever the weight of
excluded outcomes and the Chebyshev error together are less than one. -/
theorem exists_good_large_of_variance (w X : Ω → ℝ) (μ : ℝ) (Good : Ω → Prop)
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1) (hμ : 0 < μ)
    (hvar : (∑ ω, w ω * (X ω - μ) ^ 2) ≤ μ)
    (hbad : (∑ ω, if ¬Good ω then w ω else 0) + 4 / μ < 1) :
    ∃ ω, Good ω ∧ μ / 2 ≤ X ω := by
  classical
  by_contra h
  push Not at h
  have hpoint (ω : Ω) : w ω ≤
      (if ¬Good ω then w ω else 0) + (if X ω < μ / 2 then w ω else 0) := by
    by_cases hg : Good ω
    · simp [hg, h ω hg]
    · simp only [hg, not_false_eq_true, if_true, le_add_iff_nonneg_right]
      split <;> first | exact hw ω | norm_num
  have hsum := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hpoint ω)
  rw [hwsum, Finset.sum_add_distrib] at hsum
  have htail := finite_lower_tail w X μ hw hμ hvar
  linarith

end FiniteMoments

end Erdos571
