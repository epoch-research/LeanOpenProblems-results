import Submission.ArLevels
import Submission.ArLogs

/-! # The arithmetic score for distinct inputs -/

namespace E126Aux

private lemma sum_initial_levels (cap depth : ℕ) :
    (∑ k ∈ Finset.range cap, if k < depth then (1 : ℝ) else 0) = (min cap depth : ℕ) := by
  have h : (Finset.range cap).filter (· < depth) = Finset.range (min cap depth) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
  rw [Finset.sum_boole, h, Finset.card_range]

/-- All opposite levels are counted, while the equal levels may be truncated from above. -/
theorem off_score {P : Finset ℕ} {K : ℕ → ℕ} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hp : ∀ p ∈ P, Nat.Prime p)
    (hs : (a + b).primeFactors ⊆ P) (hK : ∀ p ∈ P, plusDepth p a b ≤ K p) :
    score P K arCode arOpp a b ≤ 0 := by
  calc
    score P K arCode arOpp a b ≤ ∑ p ∈ P,
        (((redMinus a b).factorization p : ℝ) - ((redPlus a b).factorization p : ℝ)) *
          Real.log p := by
      unfold score
      refine Finset.sum_le_sum fun p hpP ↦ ?_
      rw [← Finset.mul_sum]
      simp only [levScore, arCode_eq_iff (hp p hpP) ha hb hab, arCode_opp_iff (hp p hpP) ha hb,
        Finset.sum_sub_distrib, sum_initial_levels, min_eq_right (hK p hpP)]
      rw [mul_comm (Real.log p), ← trim_diff (hp p hpP) ha hb hab]
      exact mul_le_mul_of_nonneg_right
        (sub_le_sub_right (Nat.cast_le.mpr (Nat.min_le_right _ _)) _) (Real.log_natCast_nonneg p)
    _ ≤ 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      exact sub_nonpos.mpr (sum_fact_red ha hb hab hs)

end E126Aux
