import Submission.Erdos68Window

/-!
# Finite factorial carries

`C n` is the integer ceiling of the exact rational `n! * A n` from
`Erdos68Window`.  The signed carry at `n` is `C (n+1) - (n+1) * C n`.
All the quantities in this test are finite and decidable.

The equivalences below reduce irrationality of the series to the
existence of infinitely many nonzero carries (equivalently, divisibility
failures).  They do not assert that these failures actually occur infinitely
often, so they are not a proof of Erdős Problem 68.
-/

namespace Erdos68Carry

open Erdos68Window

/-- The ceiling of the factorial-scaled rational partial sum. -/
def C (n : ℕ) : ℤ := ⌈scaledPartial n⌉

/-- The signed failure of the factorial recurrence for consecutive ceilings. -/
def carry (n : ℕ) : ℤ := C (n + 1) - ((n + 1 : ℕ) : ℤ) * C n

lemma deficit_eq_C (n : ℕ) : deficit n = (C n : ℚ) - scaledPartial n := by
  rfl

/-- An integer ceiling is at distance at least zero and strictly less than one. -/
lemma deficit_bounds (n : ℕ) : 0 ≤ deficit n ∧ deficit n < 1 := by
  rw [deficit_eq_C]
  have hlo := Int.le_ceil (scaledPartial n)
  have hhi := Int.ceil_lt_add_one (scaledPartial n)
  change scaledPartial n ≤ (C n : ℚ) at hlo
  change (C n : ℚ) < scaledPartial n + 1 at hhi
  constructor <;> linarith

/-- Extending the exact rational partial sum by one term. -/
lemma A_succ (n : ℕ) (hn : 1 ≤ n) :
    A (n + 1) = A n + 1 / (((n + 1).factorial : ℚ) - 1) := by
  unfold A
  exact Finset.sum_Icc_succ_top (by omega) (fun k => 1 / ((k.factorial : ℚ) - 1))

/-- The corresponding recurrence for factorial-scaled partial sums. -/
lemma scaledPartial_succ (n : ℕ) (hn : 1 ≤ n) :
    scaledPartial (n + 1) = ((n : ℚ) + 1) * scaledPartial n +
      ((n + 1).factorial : ℚ) / (((n + 1).factorial : ℚ) - 1) := by
  unfold scaledPartial
  rw [A_succ n hn, Nat.factorial_succ]
  push_cast
  ring

lemma factorial_ratio_bounds (n : ℕ) (hn : 2 ≤ n) :
    1 < ((n + 1).factorial : ℚ) / (((n + 1).factorial : ℚ) - 1) ∧
      ((n + 1).factorial : ℚ) / (((n + 1).factorial : ℚ) - 1) < 2 := by
  have hF_nat : 2 < (n + 1).factorial := by
    have h := factorial_gt_succ (n + 1) (by omega)
    omega
  have hF : (2 : ℚ) < ((n + 1).factorial : ℚ) := by exact_mod_cast hF_nat
  have hp : (0 : ℚ) < ((n + 1).factorial : ℚ) - 1 := by linarith
  constructor
  · apply (lt_div_iff₀ hp).2
    linarith
  · apply (div_lt_iff₀ hp).2
    linarith

/-- A finite identity for the carry in terms of two ceiling deficits. -/
lemma carry_formula (n : ℕ) (hn : 1 ≤ n) :
    (carry n : ℚ) = deficit (n + 1) - ((n : ℚ) + 1) * deficit n +
      ((n + 1).factorial : ℚ) / (((n + 1).factorial : ℚ) - 1) := by
  rw [deficit_eq_C, deficit_eq_C, scaledPartial_succ n hn]
  simp only [carry, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_one,
    Int.cast_natCast, Nat.cast_add, Nat.cast_one]
  ring

/-- Every carry lies in a short interval that contains no nonzero multiple
of `n+1`.  This bound is purely finite and holds already for `n ≥ 2`. -/
theorem carry_bounds (n : ℕ) (hn : 2 ≤ n) :
    1 - (n : ℤ) ≤ carry n ∧ carry n ≤ 2 := by
  have hd := deficit_bounds n
  have hd' := deficit_bounds (n + 1)
  have hratio := factorial_ratio_bounds n hn
  have hm : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  have hmul0 : 0 ≤ ((n : ℚ) + 1) * deficit n := mul_nonneg hm.le hd.1
  have hmul1 : ((n : ℚ) + 1) * deficit n < (n : ℚ) + 1 := by
    simpa using mul_lt_mul_of_pos_left hd.2 hm
  have hlo : -(n : ℚ) < (carry n : ℚ) := by
    rw [carry_formula n (by omega)]
    linarith
  have hhi : (carry n : ℚ) < 3 := by
    rw [carry_formula n (by omega)]
    linarith
  have hlo' : -(n : ℤ) < carry n := by exact_mod_cast hlo
  have hhi' : carry n < 3 := by exact_mod_cast hhi
  constructor <;> omega

lemma carry_eq_zero_iff_recurrence (n : ℕ) :
    carry n = 0 ↔ C (n + 1) = ((n + 1 : ℕ) : ℤ) * C n := by
  exact sub_eq_zero

/-- At every `n ≥ 2`, divisibility of the next ceiling is exactly the
absence of a carry; the short carry interval rules out the other multiples. -/
theorem carry_eq_zero_iff_dvd (n : ℕ) (hn : 2 ≤ n) :
    carry n = 0 ↔ ((n + 1 : ℕ) : ℤ) ∣ C (n + 1) := by
  constructor
  · intro h
    have hrec := (carry_eq_zero_iff_recurrence n).mp h
    rw [hrec]
    exact dvd_mul_right _ _
  · intro h
    have hd : ((n + 1 : ℕ) : ℤ) ∣ carry n := by
      exact dvd_sub h (dvd_mul_right _ _)
    have hb := carry_bounds n hn
    have habs : |carry n| < ((n + 1 : ℕ) : ℤ) := by
      apply abs_lt.mpr
      constructor <;> omega
    apply abs_eq_zero.mp
    exact Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) habs ((dvd_abs _ _).2 hd)

/-- Pointwise finite equivalence of recurrence and divisibility. -/
theorem recurrence_iff_dvd (n : ℕ) (hn : 2 ≤ n) :
    C (n + 1) = ((n + 1 : ℕ) : ℤ) * C n ↔
      ((n + 1 : ℕ) : ℤ) ∣ C (n + 1) :=
  (carry_eq_zero_iff_recurrence n).symm.trans (carry_eq_zero_iff_dvd n hn)

/-- If a factorial multiple of the series is integral, it is this ceiling. -/
lemma C_eq_scaled_series_of_integer (n : ℕ) (hn : 3 ≤ n) (z : ℤ)
    (hz : (n.factorial : ℝ) * series = z) :
    (C n : ℝ) = (n.factorial : ℝ) * series := by
  have hdef := scaled_tail_eq_deficit_of_integer n hn z hz
  rw [deficit_eq_C] at hdef
  dsimp [scaledPartial, scaledTail] at hdef
  push_cast at hdef
  nlinarith

/-- A rational value with denominator at most the index forces a zero carry. -/
theorem rational_implies_no_carry (q : ℚ) (hq : series = (q : ℝ))
    (n : ℕ) (hn : 3 ≤ n) (hden : q.den ≤ n) : carry n = 0 := by
  obtain ⟨z, hz⟩ := factorial_mul_rat_is_integer q n hden
  rw [← hq] at hz
  obtain ⟨z', hz'⟩ := factorial_mul_rat_is_integer q (n + 1) (by omega)
  rw [← hq] at hz'
  have hc := C_eq_scaled_series_of_integer n hn z hz
  have hc' := C_eq_scaled_series_of_integer (n + 1) (by omega) z' hz'
  apply (carry_eq_zero_iff_recurrence n).2
  have hr : (C (n + 1) : ℝ) = ((((n + 1 : ℕ) : ℤ) * C n : ℤ) : ℝ) := by
    rw [hc', Nat.factorial_succ]
    push_cast
    rw [hc]
    ring
  exact_mod_cast hr

/-- A finite carry provides an explicit denominator exclusion. -/
theorem carry_excludes_small_denominator (n : ℕ) (hn : 3 ≤ n)
    (hcarry : carry n ≠ 0) (q : ℚ) (hq : series = (q : ℝ)) : n < q.den := by
  by_contra h
  exact hcarry (rational_implies_no_carry q hq n hn (Nat.le_of_not_gt h))

/-- The error in approximating the scaled series by the finite ceiling. -/
noncomputable def error (n : ℕ) : ℝ := (C n : ℝ) - (n.factorial : ℝ) * series

lemma error_eq_deficit_sub_tail (n : ℕ) :
    error n = (deficit n : ℝ) - scaledTail n := by
  rw [deficit_eq_C]
  simp only [error, scaledPartial, scaledTail, Rat.cast_sub, Rat.cast_intCast,
    Rat.cast_mul, Rat.cast_natCast]
  ring

/-- The ceiling error is bounded independently of the index. -/
lemma error_abs_lt_one (n : ℕ) (hn : 3 ≤ n) : |error n| < 1 := by
  have hd := deficit_bounds n
  have hd0 : (0 : ℝ) ≤ (deficit n : ℝ) := by exact_mod_cast hd.1
  have hd1 : (deficit n : ℝ) < 1 := by exact_mod_cast hd.2
  have ht := scaled_tail_bounds n hn
  have ht0 : (0 : ℝ) < scaledTail n := by
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact hp.trans ht.1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have ht1 : scaledTail n < 1 := by
    exact ht.2.trans_le ((div_le_one hn0).2 hn1)
  rw [error_eq_deficit_sub_tail, abs_lt]
  constructor <;> linarith

/-- A carry-free step propagates the scaled error by the factorial multiplier. -/
lemma error_succ_of_no_carry (n : ℕ) (h : carry n = 0) :
    error (n + 1) = ((n : ℝ) + 1) * error n := by
  have hrec := (carry_eq_zero_iff_recurrence n).mp h
  unfold error
  rw [hrec, Nat.factorial_succ]
  push_cast
  ring

/-- If all late carries vanish, boundedness of the scaled error and the
factorial recurrence force the series to be rational. -/
theorem rational_of_eventually_no_carries (M : ℕ)
    (h : ∀ n ≥ M, carry n = 0) : ∃ q : ℚ, series = (q : ℝ) := by
  refine rational_of_factorial_approximations series C (max M 3) ?_
  intro n hn
  have hm : M ≤ n := le_trans (le_max_left _ _) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hnext := error_succ_of_no_carry n (h n hm)
  have hnext2 := error_succ_of_no_carry (n + 1) (h (n + 1) (by omega))
  have hbound := error_abs_lt_one (n + 2) (by omega)
  have htwo : |error (n + 2)| =
      (((n : ℝ) + 2) * ((n : ℝ) + 1)) * |error n| := by
    have hindex : n + 2 = n + 1 + 1 := by omega
    rw [hindex, hnext2, hnext, abs_mul, abs_mul]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1 + 1),
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    ring
  rw [htwo] at hbound
  have hnonneg : (0 : ℝ) ≤ (n : ℝ) * (((n : ℝ) + 1) * |error n|) := by positivity
  have hsmall : |error n| < 1 / (2 * ((n : ℝ) + 1)) := by
    apply (lt_div_iff₀ (by positivity)).2
    nlinarith
  simpa only [error] using hsmall

/-- Rationality is equivalent to eventual absence of carries. -/
theorem rational_iff_eventually_no_carries :
    (∃ q : ℚ, series = (q : ℝ)) ↔ ∃ M : ℕ, ∀ n ≥ M, carry n = 0 := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨max 3 q.den, ?_⟩
    intro n hn
    exact rational_implies_no_carry q hq n (le_trans (le_max_left _ _) hn)
      (le_trans (le_max_right _ _) hn)
  · rintro ⟨M, h⟩
    exact rational_of_eventually_no_carries M h

/-- "Infinitely many" expressed as unbounded witnesses, with the lower index
bound made explicit. -/
theorem irrational_iff_unbounded_carries :
    Irrational series ↔ ∀ M : ℕ, ∃ n ≥ M, 3 ≤ n ∧ carry n ≠ 0 := by
  constructor
  · intro hi M
    by_contra hnot
    have hzero : ∀ n ≥ max M 3, carry n = 0 := by
      intro n hn
      by_contra hc
      exact hnot ⟨n, le_trans (le_max_left _ _) hn, le_trans (le_max_right _ _) hn, hc⟩
    obtain ⟨q, hq⟩ := rational_of_eventually_no_carries (max M 3) hzero
    exact hi.ne_rat q hq
  · intro h
    by_contra hi
    obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hi
    obtain ⟨M, hM⟩ := rational_iff_eventually_no_carries.mp ⟨q, hq⟩
    obtain ⟨n, hn, _, hc⟩ := h M
    exact hc (hM n hn)

/-- The requested carry characterization, with actual infinite-set notation. -/
theorem irrational_iff_infinite_carry_changes :
    Irrational series ↔
      {n : ℕ | 3 ≤ n ∧ C (n + 1) ≠ ((n + 1 : ℕ) : ℤ) * C n}.Infinite := by
  constructor
  · intro hi
    apply Set.infinite_of_forall_exists_gt
    intro M
    obtain ⟨n, hn, hn3, hc⟩ := (irrational_iff_unbounded_carries.mp hi) (M + 1)
    refine ⟨n, ⟨hn3, ?_⟩, by omega⟩
    intro hrec
    exact hc ((carry_eq_zero_iff_recurrence n).2 hrec)
  · intro hs
    apply irrational_iff_unbounded_carries.mpr
    intro M
    obtain ⟨n, ⟨hn3, hc⟩, hn⟩ := hs.exists_gt M
    refine ⟨n, le_of_lt hn, hn3, ?_⟩
    intro hzero
    exact hc ((carry_eq_zero_iff_recurrence n).1 hzero)

/-- Equivalently, irrationality is characterized by infinitely many failures
of the finite integer divisibility test. -/
theorem irrational_iff_infinite_divisibility_failures :
    Irrational series ↔
      {n : ℕ | 3 ≤ n ∧ ¬ ((n + 1 : ℕ) : ℤ) ∣ C (n + 1)}.Infinite := by
  have hsets :
      {n : ℕ | 3 ≤ n ∧ C (n + 1) ≠ ((n + 1 : ℕ) : ℤ) * C n} =
        {n : ℕ | 3 ≤ n ∧ ¬ ((n + 1 : ℕ) : ℤ) ∣ C (n + 1)} := by
    ext n
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hn, hc⟩
      exact ⟨hn, fun hd => hc ((recurrence_iff_dvd n (by omega)).2 hd)⟩
    · rintro ⟨hn, hd⟩
      exact ⟨hn, fun hc => hd ((recurrence_iff_dvd n (by omega)).1 hc)⟩
  rw [← hsets]
  exact irrational_iff_infinite_carry_changes

/-- Concrete finite checks; these do not establish infinitely many carries. -/
theorem C_three : C 3 = 8 := by
  norm_num [C, scaledPartial, A, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.factorial]
theorem C_four : C 4 = 30 := by
  norm_num [C, scaledPartial, A, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.factorial]
theorem C_five : C 5 = 151 := by
  norm_num [C, scaledPartial, A, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.factorial]

theorem carries_at_three_and_four : carry 3 = -2 ∧ carry 4 = 1 := by
  norm_num [carry, C_three, C_four, C_five]

end Erdos68Carry

-- Reproducible audit of the two main equivalences.
#print axioms Erdos68Carry.irrational_iff_infinite_carry_changes
#print axioms Erdos68Carry.irrational_iff_infinite_divisibility_failures
