import Submission.RankTwo.Sharp.FiniteSupport

/-!
# Exact rank-two sunflower thresholds

The graph upper bound and the previously verified extremal constructions
combine to determine the literal `Erdos20.f 2 k` for every `k ≥ 1`.  This is
an exact rank-two result only; it does not assert the general Erdős problem.
-/

namespace Erdos20SharpRankTwo

open Finset Set Erdos20FiniteLemma Erdos20RankTwoAll

/-- A sunflower-free 2-uniform family obeys the sharp graph bound. -/
theorem sunflower_free_card_le_chvatal {α : Type} [DecidableEq α]
    (k : ℕ) (hk : 2 ≤ k) (F : Finset (Finset α))
    (hF : ∀ A ∈ F, A.card = 2)
    (hfree : ¬ ∃ S ⊆ F, S.card = k ∧ FinSunflower S) :
    F.card ≤ chvatalHansonExpr (k - 1) := by
  exact graph_card_le_chvatal F (k - 1) (by omega) hF
    (sunflower_free_degree_le k F hF hfree)
    (sunflower_free_matching_le k F hfree)

/-- The sharp expression plus one is a threshold for the literal spec. -/
theorem threshold_two_chvatal (k : ℕ) (hk : 2 ≤ k) :
    Erdos20Analysis.Threshold 2 k (chvatalHansonExpr (k - 1) + 1) := by
  apply (Erdos20Analysis.finite_threshold_iff (by decide) (by omega)).mpr
  apply finite_threshold_of_finsets
  intro α inst F hF hlarge
  by_contra hfree
  have hle := sunflower_free_card_le_chvatal k hk F hF hfree
  omega

/-- Upper bound for all positive petal counts, including the one-petal case. -/
theorem f_two_le_chvatal (k : ℕ) (hk : 1 ≤ k) :
    Erdos20.f 2 k ≤ chvatalHansonExpr (k - 1) + 1 := by
  by_cases hk1 : k = 1
  · subst k
    norm_num [Erdos20Analysis.f_one_petal, chvatalHansonExpr]
  · have hk2 : 2 ≤ k := by omega
    rw [Erdos20Analysis.f_def]
    exact Nat.sInf_le (threshold_two_chvatal k hk2)

/-- Exact value of the literal rank-two sunflower function for every `k ≥ 1`. -/
theorem f_two_eq_chvatal (k : ℕ) (hk : 1 ≤ k) :
    Erdos20.f 2 k = chvatalHansonExpr (k - 1) + 1 := by
  exact le_antisymm (f_two_le_chvatal k hk) (f_two_ge_chvatal_expression k hk)

/-- The same exact value with every floor division displayed explicitly. -/
theorem f_two_eq_explicit (k : ℕ) (hk : 1 ≤ k) :
    Erdos20.f 2 k = (k - 1)^2 +
      ((k - 1) / 2) * ((k - 1) / (((k - 1) + 1) / 2)) + 1 := by
  simpa [chvatalHansonExpr] using f_two_eq_chvatal k hk

/-- The exact value including the separate zero-petal convention. -/
theorem f_two_all_k (k : ℕ) :
    Erdos20.f 2 k = if k = 0 then 0 else chvatalHansonExpr (k - 1) + 1 := by
  by_cases h : k = 0
  · subst k
    simp [Erdos20Analysis.f_zero_petal]
  · simp only [h, if_false]
    exact f_two_eq_chvatal k (by omega)

/-- Even degree `d = 2t` (and odd petal count `2t+1`). -/
theorem f_two_odd_petals (t : ℕ) (ht : 1 ≤ t) :
    Erdos20.f 2 (2 * t + 1) = (2 * t) * (2 * t + 1) + 1 := by
  have h := f_two_eq_chvatal (2 * t + 1) (by omega)
  have hd : 2 * t + 1 - 1 = 2 * t := by omega
  rw [hd, chvatalHansonExpr_even t ht] at h
  exact h

/-- Odd degree `d = 2t+1` (and even petal count `2t+2`). -/
theorem f_two_even_petals (t : ℕ) :
    Erdos20.f 2 (2 * t + 2) = (2 * t + 1)^2 + t + 1 := by
  have h := f_two_eq_chvatal (2 * t + 2) (by omega)
  have hd : 2 * t + 2 - 1 = 2 * t + 1 := by omega
  rw [hd, chvatalHansonExpr_odd t] at h
  exact h

theorem f_two_four_eq_eleven : Erdos20.f 2 4 = 11 := by
  have h := f_two_even_petals 1
  norm_num at h ⊢
  exact h

theorem f_two_five_eq_twentyone : Erdos20.f 2 5 = 21 := by
  have h := f_two_odd_petals 2 (by decide)
  norm_num at h ⊢
  exact h

end Erdos20SharpRankTwo
