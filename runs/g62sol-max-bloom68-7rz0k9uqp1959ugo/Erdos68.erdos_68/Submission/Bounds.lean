import Submission.Reductions

/-! # Rigorous finite bounds for Erdős Problem 68

These bounds use only the convergent series, not either declaration in `Submission.Spec`.
The prefix of length `n` ends with the term with denominator `(n+1)! - 1`.
-/

namespace Erdos68Reduction

/-- Clearing even the last two individual denominators does not produce an
integer multiplier small enough for the usual positive-tail argument. -/
theorem clear_last_two_tail_gt_one (n M : ℕ) (hn : 5 ≤ n) (hM : 0 < M)
    (ha : n.factorial - 1 ∣ M) (hb : (n + 1).factorial - 1 ∣ M) :
    1 < (M : ℝ) * (series - (finiteSum n : ℝ)) := by
  have hFact : n.factorial ≥ 6 * n * (n - 1) := by
    have hSmall : 6 ≤ (n - 2).factorial := by
      exact (by decide : 6 ≤ (3 : ℕ).factorial).trans (Nat.factorial_le (by omega))
    calc
      n.factorial = n * (n - 1) * (n - 2).factorial := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ]
        rw [show (n - 1).factorial = (n - 1) * (n - 2).factorial by
          conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, Nat.factorial_succ]
          rw [show n - 2 + 1 = n - 1 by omega]]
        rw [show n - 1 + 1 = n by omega]
        ring
      _ ≥ 6 * n * (n - 1) := by
        simpa only [mul_comm 6, mul_assoc] using Nat.mul_le_mul_left (n * (n - 1)) hSmall
  have hn' : (5 : ℤ) ≤ n := by exact_mod_cast hn
  have hFact' : (n.factorial : ℤ) ≥ 6 * n * ((n : ℤ) - 1) := by
    have h : (n.factorial : ℤ) ≥ 6 * n * ((n - 1 : ℕ) : ℤ) := by exact_mod_cast hFact
    rwa [Int.ofNat_sub (show 1 ≤ n by omega)] at h
  have hA' : 2 * (n : ℤ) * ((n : ℤ) + 2) + 1 ≤ n.factorial := by nlinarith
  have hA : 2 * n * (n + 2) ≤ n.factorial - 1 := by
    have hA0 : 2 * n * (n + 2) + 1 ≤ n.factorial := by exact_mod_cast hA'
    omega
  obtain ⟨k, hk⟩ := hb
  have hk0 : 0 < k := by
    by_contra! hk0
    rw [show k = 0 by omega, mul_zero] at hk
    omega
  have hnFac : 1 ≤ n.factorial := Nat.factorial_pos n
  have hstep : (n + 1).factorial - 1 = (n + 1) * (n.factorial - 1) + n := by
    rw [Nat.factorial_succ]
    have h := congrArg ((n + 1) * ·) (Nat.sub_add_cancel hnFac)
    rw [Nat.mul_add, mul_one] at h
    omega
  have hd : n.factorial - 1 ∣ n * k := by
    have h₁ : n.factorial - 1 ∣ ((n + 1) * (n.factorial - 1)) * k := by
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have h₂ : n.factorial - 1 ∣ ((n + 1) * (n.factorial - 1) + n) * k := by
      rwa [← hstep, ← hk]
    simpa [add_mul] using Nat.dvd_sub h₂ h₁
  have hnk : n.factorial - 1 ≤ n * k := Nat.le_of_dvd (mul_pos (by omega) hk0) hd
  have hkB : 2 * (n + 2) ≤ k := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n)
    calc
      n * (2 * (n + 2)) = 2 * n * (n + 2) := by ring
      _ ≤ n.factorial - 1 := hA
      _ ≤ n * k := hnk
  have hB : (n + 1).factorial < ((n + 1).factorial - 1) * 2 := by
    have hB0 : 3 ≤ (n + 1).factorial := by
      exact (by decide : 3 ≤ (3 : ℕ).factorial).trans (Nat.factorial_le (by omega))
    omega
  have hMFac : (n + 2).factorial < M := by
    calc
      (n + 2).factorial = (n + 1).factorial * (n + 2) := by
        rw [show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ, mul_comm]
      _ < (((n + 1).factorial - 1) * 2) * (n + 2) := Nat.mul_lt_mul_of_pos_right hB (by omega)
      _ = ((n + 1).factorial - 1) * (2 * (n + 2)) := by rw [mul_assoc]
      _ ≤ M := by rw [hk]; exact Nat.mul_le_mul_left _ hkB
  have hw : (0 : ℝ) < weight n := by exact_mod_cast Nat.factorial_pos (n + 1)
  have hMf : (weight n : ℝ) * (n + 2 : ℝ) < M := by
    have hf : (n + 2).factorial = weight n * (n + 2) := by
      rw [show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ, weight, mul_comm]
    rw [hf] at hMFac
    exact_mod_cast hMFac
  have htail := (tail_bounds n (by omega)).1
  have hpos : 0 < series - (finiteSum n : ℝ) :=
    pos_of_mul_pos_right ((by positivity : 0 < 1 / (n + 2 : ℝ)).trans htail) hw.le
  calc
    1 = (n + 2 : ℝ) * (1 / (n + 2 : ℝ)) := by field_simp
    _ < (n + 2 : ℝ) * ((weight n : ℝ) * (series - (finiteSum n : ℝ))) :=
      mul_lt_mul_of_pos_left htail (by positivity)
    _ = ((weight n : ℝ) * (n + 2 : ℝ)) * (series - (finiteSum n : ℝ)) := by ring
    _ < (M : ℝ) * (series - (finiteSum n : ℝ)) := mul_lt_mul_of_pos_right hMf hpos

/-- The smallest possible denominator between two neighboring fractions
is at least the sum of the two endpoint denominators. -/
lemma den_ge_of_farey_bracket {a b c d : ℤ} {q : ℚ}
    (hb : 0 < b) (hd : 0 < d) (hdet : b * c - a * d = 1)
    (hL : (a : ℚ) / (b : ℚ) < q) (hU : q < (c : ℚ) / (d : ℚ)) :
    b + d ≤ (q.den : ℤ) := by
  have hqd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  rw [← Rat.num_div_den q] at hL hU
  have hl : a * (q.den : ℤ) < (q.num : ℤ) * b := by
    exact_mod_cast (div_lt_div_iff₀ hb' hqd).1 hL
  have hu : (q.num : ℤ) * d < c * (q.den : ℤ) := by
    exact_mod_cast (div_lt_div_iff₀ hqd hd').1 hU
  have hl' : 1 ≤ b * q.num - a * (q.den : ℤ) := by linarith
  have hu' : 1 ≤ c * (q.den : ℤ) - d * q.num := by linarith
  have hl'' := mul_le_mul_of_nonneg_left hl' hd.le
  have hu'' := mul_le_mul_of_nonneg_left hu' hb.le
  calc
    b + d ≤ b * (c * (q.den : ℤ) - d * q.num) + d * (b * q.num - a * (q.den : ℤ)) := by
      simpa using add_le_add hu'' hl''
    _ = (b * c - a * d) * (q.den : ℤ) := by ring
    _ = q.den := by rw [hdet, one_mul]

lemma prefix_interval (n : ℕ) (hn : 2 ≤ n) :
    ((finiteSum n + 1 / ((weight n : ℚ) * (n + 2 : ℚ)) : ℚ) : ℝ) < series ∧
      series < ((finiteSum n + 1 / ((weight n : ℚ) * (n + 1 : ℚ)) : ℚ) : ℝ) := by
  push_cast
  have hw : (0 : ℝ) < weight n := by exact_mod_cast Nat.factorial_pos (n + 1)
  obtain ⟨hl, hu⟩ := tail_bounds n hn
  have hlo : 1 / (n + 2 : ℝ) / (weight n : ℝ) < series - (finiteSum n : ℝ) := by
    apply (div_lt_iff₀ hw).2
    rw [mul_comm _ (weight n : ℝ)]
    exact hl
  have hhi : series - (finiteSum n : ℝ) < 1 / (n + 1 : ℝ) / (weight n : ℝ) := by
    apply (lt_div_iff₀ hw).2
    rw [mul_comm _ (weight n : ℝ)]
    exact hu
  rw [div_div, mul_comm] at hlo hhi
  constructor <;> linarith only [hlo, hhi]

-- Farey neighbors bracketing the interval from the prefix through `100! - 1`.
-- Computing continued fractions can find them, but only the following
-- determinant and interval comparisons are needed to check the certificate.
private def a100 : ℤ := 206851450142107491404144555452993006888009334594068735637733953207126815858322887
private def b100 : ℤ := 165019270423289475212369473353221119230543246287604686679260760959978767598651015
private def c100 : ℤ := 130047535584708358433848115269656573600216032868699695953240492649531422181940471
private def d100 : ℤ := 103747638354925880075978087146332438218709749663277652692451583098081146391604672

private lemma cert100 :
    (a100 : ℚ) / (b100 : ℚ) ≤ finiteSum 99 + 1 / ((weight 99 : ℚ) * (((99 : ℕ) : ℚ) + 2)) ∧
    finiteSum 99 + 1 / ((weight 99 : ℚ) * (((99 : ℕ) : ℚ) + 1)) ≤ (c100 : ℚ) / (d100 : ℚ) := by
  decide +kernel

/-- A certified finite obstruction, not the irrationality of the series. -/
theorem series_den_ge (q : ℚ) (hq : series = (q : ℝ)) :
    268766908778215355288347560499553557449252995950882339371712344058059913990255687 ≤
      q.den := by
  obtain ⟨hlo, hhi⟩ := prefix_interval 99 (by decide)
  rw [hq] at hlo hhi
  have hl := Rat.cast_lt.mp hlo
  have hu := Rat.cast_lt.mp hhi
  have hd := den_ge_of_farey_bracket (by decide : 0 < b100) (by decide : 0 < d100)
    (show b100 * c100 - a100 * d100 = 1 by decide)
    (lt_of_le_of_lt cert100.1 hl) (lt_of_lt_of_le hu cert100.2)
  have hd' : (268766908778215355288347560499553557449252995950882339371712344058059913990255687 : ℤ)
      ≤ q.den := by
    convert hd using 1
    decide
  exact_mod_cast hd'

/-- The same bound for the exact expression in the problem statement. -/
theorem spec_den_ge (q : ℚ)
    (hq : (∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ)) = (q : ℝ)) :
    268766908778215355288347560499553557449252995950882339371712344058059913990255687 ≤
      q.den := series_den_ge q hq

end Erdos68Reduction
