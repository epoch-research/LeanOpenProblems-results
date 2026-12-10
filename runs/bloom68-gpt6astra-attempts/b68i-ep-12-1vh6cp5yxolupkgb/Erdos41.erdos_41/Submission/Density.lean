import Submission.Counting

/-!
The boundedness and order-theoretic reduction of the conjectured lower limit.
The remaining assertion is exactly the absence of an eventual positive lower bound.
-/

namespace Erdos41Aux

open Filter

variable {A : Set ℕ}

noncomputable def normalizedCount (A : Set ℕ) (N : ℕ) : ℝ :=
  (count A N : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)

lemma normalizedCount_bounded_below :
    IsBoundedUnder (· ≥ ·) atTop (normalizedCount A) :=
  isBoundedUnder_of_eventually_ge (Eventually.of_forall normalized_count_nonneg)

lemma normalizedCount_bounded_above (h : UniqueSums A 3) :
    IsBoundedUnder (· ≤ ·) atTop (normalizedCount A) :=
  isBoundedUnder_of_eventually_le (Eventually.of_forall (normalized_count_le_three h))

lemma liminf_normalizedCount_nonneg (h : UniqueSums A 3) :
    0 ≤ atTop.liminf (normalizedCount A) :=
  le_liminf_of_le (normalizedCount_bounded_above h).isCoboundedUnder_ge
    (Eventually.of_forall normalized_count_nonneg)

/-- A precise reduction to arbitrary late prefixes with arbitrarily small normalized count. -/
lemma liminf_eq_zero_iff (h : UniqueSums A 3) :
    atTop.liminf (normalizedCount A) = 0 ↔
      ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ N ≥ M, normalizedCount A N < ε := by
  have hc := (normalizedCount_bounded_above h).isCoboundedUnder_ge
  have hb := normalizedCount_bounded_below (A := A)
  rw [le_antisymm_iff]
  have hn := liminf_normalizedCount_nonneg h
  simp only [hn, and_true]
  rw [Filter.liminf_le_iff hc hb]
  simp only [Filter.frequently_atTop]

/-- Failure of the conjectured zero lower limit is exactly a persistent positive lower bound. -/
lemma liminf_ne_zero_iff (h : UniqueSums A 3) :
    atTop.liminf (normalizedCount A) ≠ 0 ↔
      ∃ ε : ℝ, 0 < ε ∧ ∃ M : ℕ, ∀ N ≥ M, ε ≤ normalizedCount A N := by
  rw [ne_eq, liminf_eq_zero_iff h]
  push Not
  rfl

lemma liminf_ne_zero_iff_count_lower_bound (h : UniqueSums A 3) :
    atTop.liminf (normalizedCount A) ≠ 0 ↔
      ∃ ε : ℝ, 0 < ε ∧ ∃ M : ℕ, ∀ N ≥ M,
        ε * (N : ℝ) ^ (1 / 3 : ℝ) ≤ count A N := by
  rw [liminf_ne_zero_iff h]
  constructor
  · rintro ⟨ε, hε, M, hM⟩
    refine ⟨ε, hε, max M 1, fun N hN => ?_⟩
    have hp : 0 < (N : ℝ) ^ (1 / 3 : ℝ) := by
      apply Real.rpow_pos_of_pos
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right M 1).trans hN))
    exact (le_div_iff₀ hp).mp (hM N ((le_max_left M 1).trans hN))
  · rintro ⟨ε, hε, M, hM⟩
    refine ⟨ε, hε, max M 1, fun N hN => ?_⟩
    have hp : 0 < (N : ℝ) ^ (1 / 3 : ℝ) := by
      apply Real.rpow_pos_of_pos
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right M 1).trans hN))
    exact (le_div_iff₀ hp).mpr (hM N ((le_max_left M 1).trans hN))

end Erdos41Aux
