import Submission.E1Defs

/-!
# Signed binary blocks and their transformed digits

The binary weights strictly dominate the sum of their predecessors. The transformed
weights dominate it weakly, which suffices to preserve the weak sign of a block.
-/

namespace SumDistinctCycle
open Finset

/-- The margin of a digit over the sum of all its predecessors. -/
private theorem digit_gap {M : ℕ} (hM : 2 ≤ M) (i : ℕ) :
    digit M i - (∑ j ∈ range i, digit M j) =
      (i : ℤ) - (if M ≤ i then (M : ℤ) else 0) := by
  induction i with
  | zero => simp [digit, show ¬ M ≤ 0 by omega]
  | succ i ih =>
    rw [sum_range_succ, Nat.cast_succ]
    by_cases hi : M ≤ i
    · have hs : M ≤ i+1 := by omega
      have he : i+1-M = i-M+1 := by omega
      simp only [digit, if_pos hi, if_pos hs, he, pow_succ] at ih ⊢
      linear_combination ih
    · by_cases hs : M ≤ i+1
      · have he : i+1-M = 0 := by omega
        simp only [digit, if_neg hi, if_pos hs, he, pow_succ, pow_zero,
          mul_zero, mul_one, sub_zero] at ih ⊢
        linear_combination ih
      · simp only [digit, if_neg hi, if_neg hs, pow_succ, mul_zero, sub_zero] at ih ⊢
        linear_combination ih

private theorem sum_digits_le_digit {M : ℕ} (hM : 2 ≤ M) (i : ℕ) :
    (∑ j ∈ range i, digit M j) ≤ digit M i := by
  have h := digit_gap hM i
  split at h <;> omega

theorem digit_bounds {M : ℕ} (hM : 2 ≤ M) (i : ℕ) :
    0 ≤ digit M i ∧ digit M i ≤ (2:ℤ)^i := by
  have hpre (k : ℕ) : 0 ≤ ∑ j ∈ range k, digit M j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      exact add_nonneg ih (ih.trans (sum_digits_le_digit hM k))
  refine ⟨(hpre i).trans (sum_digits_le_digit hM i), ?_⟩
  have htail : 0 ≤ (M : ℤ) * (if M ≤ i then (2:ℤ)^(i-M) else 0) := by
    split <;> positivity
  unfold digit
  omega

/-- A bounded signed sum of nonnegative weights is bounded by the unsigned sum. -/
private theorem signed_sum_bound {l : ℕ} (z w : ℕ → ℤ)
    (hz : ∀ i < l, |z i| ≤ 1) (hw : ∀ i < l, 0 ≤ w i) :
    |∑ i ∈ range l, z i * w i| ≤ ∑ i ∈ range l, w i := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  have hil := mem_range.mp hi
  rw [abs_mul, abs_of_nonneg (hw i hil)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hz i hil) (hw i hil)

private theorem sum_powers_lt (l : ℕ) : (∑ i ∈ range l, (2:ℤ)^i) < 2^l := by
  have h := geom_sum_mul (2:ℤ) l
  norm_num at h
  omega

private theorem bin_abs_lt {l : ℕ} (z : ℕ → ℤ) (hz : ∀ i < l, |z i| ≤ 1) :
    |bin l z| < (2:ℤ)^l :=
  (signed_sum_bound z (fun i => (2:ℤ)^i) hz (fun _ _ => by positivity)).trans_lt
    (sum_powers_lt l)

private theorem trans_abs_le_sum {M l : ℕ} (hM : 2 ≤ M) (z : ℕ → ℤ)
    (hz : ∀ i < l, |z i| ≤ 1) : |trans M l z| ≤ ∑ i ∈ range l, digit M i :=
  signed_sum_bound z (digit M) hz (fun i _ => (digit_bounds hM i).1)

theorem block_bounds {M l : ℕ} (hM : 2 ≤ M) (z : ℕ→ℤ) (hz : ∀ i < l, |z i| ≤ 1) :
    |bin l z| < (2:ℤ)^l ∧ |trans M l z| < (2:ℤ)^l := by
  refine ⟨bin_abs_lt z hz, (trans_abs_le_sum hM z hz).trans_lt ?_⟩
  exact (sum_le_sum (fun i _ => (digit_bounds hM i).2)).trans_lt (sum_powers_lt l)

private theorem bin_succ (l : ℕ) (z : ℕ → ℤ) :
    bin (l+1) z = bin l z + z l * (2:ℤ)^l := sum_range_succ _ _

private theorem trans_succ (M l : ℕ) (z : ℕ → ℤ) :
    trans M (l+1) z = trans M l z + z l * digit M l := sum_range_succ _ _

private theorem ternary_cases {a : ℤ} (ha : |a| ≤ 1) : a = -1 ∨ a = 0 ∨ a = 1 := by
  obtain ⟨_, _⟩ := abs_le.mp ha
  omega

theorem block_injective {l : ℕ} (z : ℕ→ℤ) (hz : ∀ i < l, |z i| ≤ 1) (h : bin l z = 0) :
    ∀ i < l, z i = 0 := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hz' : ∀ i < l, |z i| ≤ 1 := fun i hi => hz i (by omega)
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (bin_abs_lt z hz')
    rw [bin_succ] at h
    have hlast : z l = 0 := by
      rcases ternary_cases (hz l (by omega)) with hn | h0 | hp
      · rw [hn, neg_one_mul] at h
        omega
      · exact h0
      · rw [hp, one_mul] at h
        omega
    have hpre : bin l z = 0 := by simpa only [hlast, zero_mul, add_zero] using h
    intro i hi
    by_cases hil : i = l
    · simpa only [hil] using hlast
    · exact ih hz' hpre i (by omega)

theorem block_monotone {M l : ℕ} (hM : 2 ≤ M) (z : ℕ→ℤ) (hz : ∀ i < l, |z i| ≤ 1) :
    (0 ≤ bin l z → 0 ≤ trans M l z) ∧ (bin l z ≤ 0 → trans M l z ≤ 0) := by
  induction l with
  | zero => simp [bin, trans]
  | succ l ih =>
    have hz' : ∀ i < l, |z i| ≤ 1 := fun i hi => hz i (by omega)
    obtain ⟨hbl, hbu⟩ := abs_lt.mp (bin_abs_lt z hz')
    obtain ⟨htl, htu⟩ := abs_le.mp ((trans_abs_le_sum hM z hz').trans (sum_digits_le_digit hM l))
    rw [bin_succ, trans_succ]
    rcases ternary_cases (hz l (by omega)) with hn | h0 | hp
    · rw [hn, neg_one_mul, neg_one_mul]
      constructor <;> intro h <;> omega
    · simpa only [h0, zero_mul, add_zero] using ih hz'
    · rw [hp, one_mul, one_mul]
      constructor <;> intro h <;> omega

/-- Beyond the threshold the error is exactly `-1`; below it the missing
correction has size at most `M`. -/
private theorem digit_error {M : ℕ} (hM : 2 ≤ M) (i : ℕ) :
    |(digit M i : ℝ) - rate M * (2:ℝ)^i| ≤ (M : ℝ)+1 := by
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  by_cases hi : M ≤ i
  · have hp : (2:ℝ)^i = (2:ℝ)^M * (2:ℝ)^(i-M) := by
      rw [← pow_add, show M + (i-M) = i by omega]
    have hc : (M:ℝ) / 2^M * (2:ℝ)^i = M * (2:ℝ)^(i-M) := by
      rw [hp, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    have he : (digit M i : ℝ) - rate M * (2:ℝ)^i = -1 := by
      rw [digit, if_pos hi, rate]
      push_cast
      rw [sub_mul, one_mul, hc]
      ring
    rw [he, abs_neg, abs_one]
    linarith
  · have hp : (2:ℝ)^i ≤ (2:ℝ)^M := pow_le_pow_right₀ (by norm_num) (by omega)
    have hc : (M:ℝ) / 2^M * (2:ℝ)^i ≤ M := calc
      _ ≤ (M:ℝ) / 2^M * (2:ℝ)^M := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = M := div_mul_cancel₀ _ (by positivity)
    have hlo : 0 ≤ (M:ℝ) / 2^M * (2:ℝ)^i := by positivity
    rw [digit, if_neg hi, mul_zero, sub_zero, rate]
    push_cast
    rw [sub_mul, one_mul]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem block_approx {M l : ℕ} (hM : 2 ≤ M) (z : ℕ→ℤ) (hz : ∀ i < l, |z i| ≤ 1) :
    |((trans M l z : ℤ):ℝ) - rate M * (bin l z : ℝ)| ≤ ((M+1)*l : ℕ) := by
  unfold trans bin
  push_cast
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range l, ((M:ℝ)+1) := by
      apply sum_le_sum
      intro i hi
      have hz' : |(z i : ℝ)| ≤ 1 := by exact_mod_cast hz i (mem_range.mp hi)
      rw [show (z i : ℝ) * (digit M i : ℝ) - rate M * ((z i : ℝ) * (2:ℝ)^i) =
            (z i : ℝ) * ((digit M i : ℝ) - rate M * (2:ℝ)^i) by ring, abs_mul]
      calc
        _ ≤ 1 * ((M:ℝ)+1) := mul_le_mul hz' (digit_error hM i) (abs_nonneg _) (by norm_num)
        _ = _ := one_mul _
    _ = _ := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      ring

end SumDistinctCycle
