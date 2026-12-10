import Submission.Height

/-!
# Charging height to prime-factor excesses

The excesses are the prime exponents in the reduced numerator of `(x + b) / (2 * x)`.
Its square bounds the larger of the two reduced entries of `x / b`.
-/

namespace Erdos126

private theorem log_div_gcd_eq_excess_sum {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0)
    {S : Finset ℕ} (hs : n.primeFactors ⊆ S) :
    Real.log ((n / n.gcd m : ℕ) : ℝ) =
      ∑ p ∈ S, ((n.factorization p - m.factorization p : ℕ) : ℝ) * Real.log p := by
  have hd := Nat.gcd_dvd_left n m
  have hs' : (n / n.gcd m).factorization.support ⊆ S :=
    (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) hn).trans hs
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum_of_support_subset _ hs' _ (by simp)]
  simp only [Nat.factorization_div hd, Nat.factorization_gcd hn hm, Finsupp.tsub_apply,
    Finsupp.inf_apply, tsub_min]

/-- Twice the sum of log-weighted excesses for `x + b` over `2 * x` bounds the height of `x / b`. -/
theorem ht_le_excess_sum {x b : ℕ} (hx : 0 < x) (hb : 0 < b) (S : Finset ℕ)
    (hs : (x + b).primeFactors ⊆ S) :
    ht x b ≤ 2 * ∑ p ∈ S,
      ((((x + b).factorization p - (2 * x).factorization p : ℕ) : ℝ) * Real.log p) := by
  let g := x.gcd b
  let d := (x + b).gcd (2 * x)
  let q := (x + b) / d
  let M := max (x / g) (b / g)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b hx
  -- Scaling the first entry to `2 * (x + b)` changes the gcd to `2 * g`.
  have hd : d ∣ 2 * g := by
    simpa only [d, g, Nat.gcd_mul_left, Nat.gcd_self_add_left, Nat.gcd_comm b x] using
      Nat.gcd_dvd_gcd_mul_left_left (x + b) (2 * x) 2
  have hsum : x / g + b / g ≤ 2 * q := by
    apply Nat.le_of_mul_le_mul_right ?_ hg
    calc
      (x / g + b / g) * g = x + b := by
        rw [add_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left x b),
          Nat.div_mul_cancel (Nat.gcd_dvd_right x b)]
      _ = q * d := (Nat.div_mul_cancel (Nat.gcd_dvd_left (x + b) (2 * x))).symm
      _ ≤ q * (2 * g) := Nat.mul_le_mul_left q (Nat.le_of_dvd (Nat.mul_pos (by decide) hg) hd)
      _ = (2 * q) * g := by ac_rfl
  have hx' : 0 < x / g := Nat.div_gcd_pos_of_pos_left b hx
  have hb' : 0 < b / g := Nat.div_gcd_pos_of_pos_right x hb
  -- The smaller reduced entry is at least one, so `M + 1 ≤ 2 * q ≤ q² + 1`.
  have hM : M + 1 ≤ 2 * q := by dsimp only [M]; omega
  have hMR : (M : ℝ) + 1 ≤ 2 * (q : ℝ) := by exact_mod_cast hM
  calc
    ht x b = Real.log M := rfl
    _ ≤ Real.log ((q : ℝ) ^ 2) := by
      apply Real.log_le_log (Nat.cast_pos.mpr (hx'.trans_le (le_max_left _ _)))
      nlinarith only [hMR, sq_nonneg ((q : ℝ) - 1)]
    _ = 2 * Real.log q := by rw [Real.log_pow, Nat.cast_ofNat]
    _ = _ := congrArg (fun t : ℝ ↦ 2 * t)
      (log_div_gcd_eq_excess_sum (m := 2 * x) (by omega) (by omega) hs)

end Erdos126
