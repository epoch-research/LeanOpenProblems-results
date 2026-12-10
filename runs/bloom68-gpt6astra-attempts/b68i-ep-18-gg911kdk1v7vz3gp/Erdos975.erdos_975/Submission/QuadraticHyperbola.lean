import Submission.MiddleDivisors

/-!
# A hyperbola estimate allowing overlaps and squares

Complementation gives an exact signed error: total divisors minus twice the
small divisors is the middle count minus the overlap count. Two-sided
quadratic bounds put both exceptional sets in a fixed multiplicative band.
There is no assumption that the polynomial value exceeds the input square.
-/

namespace Erdos975

/-- The hyperbola identity without any square or positivity assumption.
The overlap includes square divisors and both members of any small pair. -/
lemma sigma_zero_sub_two_mul_small_eq (m n : ℕ) :
    (ArithmeticFunction.sigma 0 m : ℝ) -
        2 * ((m.divisors.filter (fun d ↦ d ≤ n)).card : ℝ) =
      ((m.divisors.filter (fun d ↦ n < d ∧ n < m / d)).card : ℝ) -
        ((m.divisors.filter (fun d ↦ d ≤ n ∧ m / d ≤ n)).card : ℝ) := by
  have hsum :
      (∑ d ∈ m.divisors, ((1 : ℝ) - (if d ≤ n then 1 else 0) -
          (if m / d ≤ n then 1 else 0))) =
        ∑ d ∈ m.divisors, ((if n < d ∧ n < m / d then (1 : ℝ) else 0) -
          (if d ≤ n ∧ m / d ≤ n then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : d ≤ n <;> by_cases hc : m / d ≤ n <;>
      simp [hd, hc, ← not_le]
  simp only [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const,
    nsmul_eq_mul, mul_one, card_paired_divisors_eq_small] at hsum
  rw [ArithmeticFunction.sigma_zero_apply]
  linarith

/-- Both the middle and overlapping pairs are in the same fixed band under
`n² ≤ L*m` and `m ≤ U*n²`. This controls the absolute hyperbola error, with
no one-sided assumption about `m` versus `n²`. -/
theorem abs_sigma_zero_sub_two_mul_small_le_band
    (m n L U : ℕ) (hn : 0 < n) (hL : 1 ≤ L) (hU : 1 ≤ U)
    (hlower : n * n ≤ L * m) (hupper : m ≤ U * (n * n)) :
    |(ArithmeticFunction.sigma 0 m : ℝ) -
        2 * ((m.divisors.filter (fun d ↦ d ≤ n)).card : ℝ)| ≤
      ((m.divisors.filter (fun d ↦ n ≤ L * d ∧ d ≤ U * n)).card : ℝ) := by
  have hmiddle :
      (m.divisors.filter (fun d ↦ n < d ∧ n < m / d)).card ≤
        (m.divisors.filter (fun d ↦ n ≤ L * d ∧ d ≤ U * n)).card := by
    apply Finset.card_le_card
    intro d hd
    obtain ⟨hd, hnd, hnc⟩ := Finset.mem_filter.mp hd
    refine Finset.mem_filter.mpr ⟨hd, ?_, ?_⟩
    · calc
        n ≤ d := hnd.le
        _ = 1 * d := by simp
        _ ≤ L * d := Nat.mul_le_mul_right d hL
    · apply Nat.le_of_mul_le_mul_right (c := n) ?_ hn
      calc
        d * n ≤ d * (m / d) := Nat.mul_le_mul_left d hnc.le
        _ = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
        _ ≤ (U * n) * n := by simpa only [Nat.mul_assoc] using hupper
  have hoverlap :
      (m.divisors.filter (fun d ↦ d ≤ n ∧ m / d ≤ n)).card ≤
        (m.divisors.filter (fun d ↦ n ≤ L * d ∧ d ≤ U * n)).card := by
    apply Finset.card_le_card
    intro d hd
    obtain ⟨hd, hdn, hcn⟩ := Finset.mem_filter.mp hd
    refine Finset.mem_filter.mpr ⟨hd, ?_, ?_⟩
    · apply Nat.le_of_mul_le_mul_right (c := n) ?_ hn
      calc
        n * n ≤ L * m := hlower
        _ = L * (d * (m / d)) := by
          rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
        _ ≤ L * (d * n) := Nat.mul_le_mul_left L (Nat.mul_le_mul_left d hcn)
        _ = (L * d) * n := by ring
    · calc
        d ≤ n := hdn
        _ = 1 * n := by simp
        _ ≤ U * n := Nat.mul_le_mul_right n hU
  have hmiddle' :
      ((m.divisors.filter (fun d ↦ n < d ∧ n < m / d)).card : ℝ) ≤
        ((m.divisors.filter (fun d ↦ n ≤ L * d ∧ d ≤ U * n)).card : ℝ) := by
    exact_mod_cast hmiddle
  have hoverlap' :
      ((m.divisors.filter (fun d ↦ d ≤ n ∧ m / d ≤ n)).card : ℝ) ≤
        ((m.divisors.filter (fun d ↦ n ≤ L * d ∧ d ≤ U * n)).card : ℝ) := by
    exact_mod_cast hoverlap
  rw [sigma_zero_sub_two_mul_small_eq]
  apply abs_le.mpr
  constructor
  · linarith [Nat.cast_nonneg (α := ℝ)
      (m.divisors.filter (fun d ↦ n < d ∧ n < m / d)).card]
  · linarith [Nat.cast_nonneg (α := ℝ)
      (m.divisors.filter (fun d ↦ d ≤ n ∧ m / d ≤ n)).card]

end Erdos975
