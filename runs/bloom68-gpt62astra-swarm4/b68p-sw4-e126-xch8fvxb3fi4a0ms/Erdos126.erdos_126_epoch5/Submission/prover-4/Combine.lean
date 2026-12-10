import FormalConjecturesUtil

/-! # Converting the two height estimates into a cardinality bound -/

namespace Erdos126

/-- If all but `r` distances in each row have large log height, the total energy
controls the cardinality. -/
theorem combine_height_estimates (A S : Finset ℕ) (H : ℕ)
    (ha0 : 0 < A.card) (hH : 1 < H)
    (energy : (∑ a ∈ A, ∑ b ∈ A, Real.log ((max a b / Nat.gcd a b : ℕ) : ℝ)) ≤
      4 * (A.card : ℝ) * (S.card : ℝ)^2 * Real.log (2 * (H : ℝ)))
    (few : ∀ a ∈ A, (A.filter (fun b => (4*(S.card:ℝ)+4)^3 *
      Real.log ((max a b / a.gcd b : ℕ) : ℝ) < Real.log H)).card ≤ S.card) :
    A.card ≤ 1024 * (S.card+1)^5 := by
  classical
  let c : ℝ := (4 * (S.card : ℝ) + 4)^3
  let ht (a b : ℕ) : ℝ := Real.log ((max a b / Nat.gcd a b : ℕ) : ℝ)
  change (∑ a ∈ A, ∑ b ∈ A, ht a b) ≤ _ at energy
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hl : 0 < Real.log H := Real.log_pos (by exact_mod_cast hH)
  have row (a : ℕ) (ha : a ∈ A) :
      ((A.card : ℝ) - S.card) * Real.log H ≤ c * ∑ b ∈ A, ht a b := by
    let P (b : ℕ) := c * ht a b < Real.log H
    let G := A.filter (fun b => ¬ P b)
    have hsmall : (A.filter P).card ≤ S.card := few a ha
    have hlarge : (A.card : ℝ) - S.card ≤ G.card := by
      have h' : A.card ≤ G.card + S.card := by
        have := Finset.card_filter_add_card_filter_not (s := A) P
        dsimp [G]
        omega
      exact sub_le_iff_le_add.mpr (by exact_mod_cast h')
    calc
      _ ≤ (G.card : ℝ) * Real.log H := mul_le_mul_of_nonneg_right hlarge hl.le
      _ = ∑ _b ∈ G, Real.log H := by simp [nsmul_eq_mul]
      _ ≤ ∑ b ∈ G, c * ht a b := Finset.sum_le_sum fun b hb =>
        not_lt.mp (Finset.mem_filter.mp hb).2
      _ ≤ ∑ b ∈ A, c * ht a b := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun b _ _ => mul_nonneg hc (Real.log_natCast_nonneg _)
      _ = _ := (Finset.mul_sum ..).symm
  have total : (A.card : ℝ) * (((A.card : ℝ) - S.card) * Real.log H) ≤
      c * (∑ a ∈ A, ∑ b ∈ A, ht a b) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] using Finset.sum_le_sum row
  have hlog2H : Real.log (2 * (H : ℝ)) ≤ 2 * Real.log H := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    have : Real.log 2 ≤ Real.log H := Real.log_le_log (by norm_num) (by exact_mod_cast hH)
    linarith
  have upper : (∑ a ∈ A, ∑ b ∈ A, ht a b) ≤
      4 * (A.card : ℝ) * (S.card : ℝ)^2 * (2 * Real.log H) :=
    energy.trans (mul_le_mul_of_nonneg_left hlog2H (by positivity))
  have key : (A.card : ℝ) * (((A.card : ℝ) - S.card) * Real.log H) ≤
      (A.card : ℝ) * ((8 * (S.card : ℝ)^2 * c) * Real.log H) := by
    calc _ ≤ _ := total.trans (mul_le_mul_of_nonneg_left upper hc)
         _ = _ := by ring
  have : (A.card : ℝ) - S.card ≤ 8 * (S.card : ℝ)^2 * c :=
    le_of_mul_le_mul_right (le_of_mul_le_mul_left key (by exact_mod_cast ha0)) hl
  have bound : (A.card : ℝ) ≤ 1024 * ((S.card : ℝ)+1)^5 := by
    calc
      (A.card : ℝ) ≤ 8 * (S.card : ℝ)^2*c + S.card := by linarith
      _ ≤ _ := by
        apply sub_nonneg.mp
        dsimp [c]
        ring_nf
        positivity
  exact_mod_cast bound

end Erdos126
