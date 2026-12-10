import Submission.Height
import Submission.FactorLog

/-! A pair far apart in reduced-ratio height has a prime-power level of large
logarithmic weight, even after discarding the first level at `2`. -/

namespace Erdos126

noncomputable def weight (p a b : ℕ) : ℝ :=
  (((redSum a b).factorization p - delta p : ℕ) : ℝ) * Real.log p

/-- The discarded prime powers have total logarithm at most `log 2`. -/
private theorem total_weight (S : Finset ℕ) {a b : ℕ} (hs : (redSum a b).primeFactors ⊆ S)
    (hu : 0 < redSum a b) :
    Real.log (redSum a b) - Real.log 2 ≤ ∑ p ∈ S, weight p a b := by
  have hδ := logFactors_le S (m := 2) (by decide)
  norm_num1 at hδ
  calc
    Real.log (redSum a b) - Real.log 2 ≤
        (∑ p ∈ S, ((redSum a b).factorization p : ℝ) * Real.log p) -
          ∑ p ∈ S, (delta p : ℝ) * Real.log p := by
      rw [logFactors_eq S hu hs]
      exact sub_le_sub_left hδ _
    _ ≤ _ := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro p _
      rw [← sub_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
      have h : (redSum a b).factorization p ≤ (redSum a b).factorization p - delta p + delta p := by omega
      exact sub_le_iff_le_add.mpr (by exact_mod_cast h)

/-- From `D ≤ d²` and `d + 1 ≤ U`, use `4d ≤ (d+1)²` to compare
`log(2D)` with `log(U/2)`. -/
private theorem log_height_le {D d U : ℕ} (hD : 2 ≤ D) (hfar : D ≤ d ^ 2) (hu : d + 1 ≤ U) :
    Real.log ((2 * D : ℕ) : ℝ) ≤ 8 * (Real.log U - Real.log 2) := by
  have hd : 0 < d := by by_contra! h; interval_cases d; omega
  have h1 : (2:ℝ) ≤ D := by exact_mod_cast hD
  have h2 : (D:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast hfar
  have h3 : (d:ℝ)+1 ≤ U := by exact_mod_cast hu
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hU' : (0:ℝ) < U := by linarith
  have h4 : (d:ℝ) ≤ ((U:ℝ)/2)^2 := by
    nlinarith [sq_nonneg ((d:ℝ) - 1), mul_nonneg (sub_nonneg.mpr h3) (show 0 ≤ (U:ℝ) + (d+1) by positivity)]
  have L1 := Real.log_le_log (by norm_num) h1
  have L2 := Real.log_le_log (by positivity) h2
  have L3 := Real.log_le_log hd' h4
  rw [Real.log_pow] at L2
  rw [Real.log_pow, Real.log_div hU'.ne' two_ne_zero] at L3
  push_cast
  rw [Real.log_mul two_ne_zero (by positivity)]
  norm_num1 at L2 L3
  linarith

theorem far_prime (S : Finset ℕ) {a b D : ℕ} (ha : 0 < a) (hb : 0 < b) (hD : 2 ≤ D)
    (hfar : D ≤ height a b ^ 2) (hs : (redSum a b).primeFactors ⊆ S) :
    ∃ p ∈ S, Real.log ((2 * D : ℕ) : ℝ) ≤ 8 * (S.card : ℝ) * weight p a b := by
  have hu := height_succ_le_redSum ha hb
  have hT := (log_height_le hD hfar hu).trans
    (mul_le_mul_of_nonneg_left (total_weight S hs (by omega)) (by norm_num))
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp only [Finset.sum_empty, mul_zero] at hT
    exact False.elim ((Real.log_pos (show 1 < ((2 * D : ℕ) : ℝ) by exact_mod_cast (by omega : 1 < 2 * D))).not_ge hT)
  · obtain ⟨q, hq, hmax⟩ := S.exists_max_image (fun p => weight p a b) hS
    have hsum := Finset.sum_le_sum (s := S) hmax
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum
    refine ⟨q, hq, ?_⟩
    simpa only [mul_assoc] using hT.trans (mul_le_mul_of_nonneg_left hsum (by norm_num))

end Erdos126
