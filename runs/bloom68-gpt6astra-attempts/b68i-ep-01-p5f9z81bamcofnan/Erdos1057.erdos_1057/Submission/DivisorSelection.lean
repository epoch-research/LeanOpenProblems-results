import Submission.CarmichaelCriteria

/-!
# Divisor selection for the large-Carmichael-function range

Pointwise bounds for the Carmichael function and a bounded-divisor selection lemma.
These are auxiliary upper-bound tools, not a resolution of the original conjecture.
-/

namespace Erdos1057.Auxiliary

/-- The Carmichael function is at most its argument, including at zero. -/
lemma lambda_le_self (m : ℕ) : ArithmeticFunction.carmichael m ≤ m := by
  by_cases hm : m = 0
  · subst m
    simp
  · exact (Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm))
      (ArithmeticFunction.carmichael_dvd_totient m)).trans (Nat.totient_le m)

/-- A divisor of a squarefree natural is coprime to the complementary divisor. -/
lemma coprime_div_of_squarefree {n d : ℕ} (hsq : Squarefree n) (hd : d ∣ n) :
    Nat.Coprime d (n / d) := by
  apply Nat.coprime_of_squarefree_mul
  simpa only [Nat.mul_div_cancel' hd] using hsq

/-- The ratio of the Carmichael function to its argument can only decrease
when passing from a divisor to a squarefree multiple. -/
lemma lambda_mul_le_of_squarefree {n d : ℕ} (hsq : Squarefree n) (hd : d ∣ n) :
    ArithmeticFunction.carmichael n * d ≤ ArithmeticFunction.carmichael d * n := by
  have hlambda : ArithmeticFunction.carmichael n =
      Nat.lcm (ArithmeticFunction.carmichael d) (ArithmeticFunction.carmichael (n / d)) := by
    simpa only [Nat.mul_div_cancel' hd] using
      ArithmeticFunction.carmichael_mul (coprime_div_of_squarefree hsq hd)
  have hle : ArithmeticFunction.carmichael n ≤ ArithmeticFunction.carmichael d * (n / d) := by
    calc
      ArithmeticFunction.carmichael n =
          Nat.lcm (ArithmeticFunction.carmichael d)
            (ArithmeticFunction.carmichael (n / d)) := hlambda
      _ ≤ ArithmeticFunction.carmichael d * ArithmeticFunction.carmichael (n / d) := by
        rw [Nat.lcm_eq_mul_div]
        exact Nat.div_le_self _ _
      _ ≤ ArithmeticFunction.carmichael d * (n / d) :=
        Nat.mul_le_mul_left _ (lambda_le_self _)
  calc
    ArithmeticFunction.carmichael n * d ≤
        (ArithmeticFunction.carmichael d * (n / d)) * d := Nat.mul_le_mul_right d hle
    _ = ArithmeticFunction.carmichael d * n := by rw [mul_assoc, Nat.div_mul_cancel hd]

/-- The lambda value of every divisor of a Carmichael number divides its predecessor. -/
lemma lambda_dvd_pred_of_dvd_isCarmichael {n d : ℕ} (hn : IsCarmichael n) (hd : d ∣ n) :
    ArithmeticFunction.carmichael d ∣ n - 1 :=
  (ArithmeticFunction.carmichael_dvd hd).trans (isCarmichael_iff_lambda_dvd.mp hn).2.2

/-- Every divisor of a Carmichael number is coprime to its own lambda value. -/
lemma coprime_lambda_of_dvd_isCarmichael {n d : ℕ} (hn : IsCarmichael n) (hd : d ∣ n) :
    Nat.Coprime d (ArithmeticFunction.carmichael d) := by
  have hn1 : 1 ≤ n := (isCarmichael_iff_lambda_dvd.mp hn).1.le
  have hcop : Nat.Coprime n (n - 1) :=
    (Nat.coprime_self_sub_right hn1).mpr (Nat.coprime_one_right n)
  exact Nat.Coprime.of_dvd hd (lambda_dvd_pred_of_dvd_isCarmichael hn hd) hcop

/-- The three divisor properties needed for the large-lambda estimate. -/
theorem isCarmichael_divisor_properties {n d : ℕ} (hn : IsCarmichael n) (hd : d ∣ n) :
    Nat.Coprime d (ArithmeticFunction.carmichael d) ∧
      ArithmeticFunction.carmichael d ∣ n - 1 ∧
      ArithmeticFunction.carmichael n * d ≤ ArithmeticFunction.carmichael d * n := by
  exact ⟨coprime_lambda_of_dvd_isCarmichael hn hd,
    lambda_dvd_pred_of_dvd_isCarmichael hn hd,
    lambda_mul_le_of_squarefree (isCarmichael_iff_korselt.mp hn).2.2.1 hd⟩

private lemma exists_divisor_in_interval_of_prod {A B : ℕ} (hA : 1 ≤ A)
    (l : List ℕ) (hB : ∀ p ∈ l, p ≤ B) (hprod : A < l.prod) :
    ∃ d : ℕ, d ∣ l.prod ∧ A < d ∧ d ≤ A * B := by
  revert hB hprod
  induction l with
  | nil =>
      intro _ hprod
      simp only [List.prod_nil] at hprod
      omega
  | cons p l ih =>
      intro hB hprod
      by_cases htail : A < l.prod
      · obtain ⟨d, hd, hAd, hdB⟩ :=
          ih (fun q hq => hB q (List.mem_cons_of_mem p hq)) htail
        refine ⟨d, ?_, hAd, hdB⟩
        simpa only [List.prod_cons] using hd.trans (dvd_mul_left l.prod p)
      · refine ⟨(p :: l).prod, dvd_rfl, hprod, ?_⟩
        calc
          (p :: l).prod = l.prod * p := by simp only [List.prod_cons, mul_comm]
          _ ≤ A * B := Nat.mul_le_mul (le_of_not_gt htail) (hB p (by simp))

/-- If all prime divisors of `n` are at most `B`, some divisor first crosses
`A` by at most a factor of `B`. No squarefreeness or upper bound on `n` is needed. -/
theorem exists_divisor_in_interval_of_prime_dvd_le {n A B : ℕ} (hA : 1 ≤ A)
    (hAn : A < n) (hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ B) :
    ∃ d : ℕ, d ∣ n ∧ A < d ∧ d ≤ A * B := by
  have hn0 : n ≠ 0 := by omega
  have hprod : A < n.primeFactorsList.prod := by
    simpa only [Nat.prod_primeFactorsList hn0] using hAn
  have hB : ∀ p ∈ n.primeFactorsList, p ≤ B := fun p hp =>
    hprime p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)
  simpa only [Nat.prod_primeFactorsList hn0] using
    exists_divisor_in_interval_of_prod hA n.primeFactorsList hB hprod

/-- The selected divisor in the large-lambda range has the coprimality and
congruence properties needed for counting, as well as a large lambda-to-size ratio. -/
theorem exists_divisor_of_large_lambda {A B n : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hn : IsCarmichael n) (hn_le : n ≤ A * B ^ 2)
    (hB_lambda : B ^ 3 < ArithmeticFunction.carmichael n) (hAn : A < n)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ B) :
    ∃ d : ℕ, d ∣ n ∧ A < d ∧ d ≤ A * B ∧
      Nat.Coprime d (ArithmeticFunction.carmichael d) ∧
      ArithmeticFunction.carmichael d ∣ n - 1 ∧
      B * d < A * ArithmeticFunction.carmichael d := by
  obtain ⟨d, hd, hAd, hdAB⟩ := exists_divisor_in_interval_of_prime_dvd_le hA hAn hprime
  obtain ⟨hcop, hlambda_dvd, hlambda_le⟩ := isCarmichael_divisor_properties hn hd
  refine ⟨d, hd, hAd, hdAB, hcop, hlambda_dvd, ?_⟩
  apply (Nat.mul_lt_mul_right (pow_pos hB 2)).mp
  calc
    (B * d) * B ^ 2 = B ^ 3 * d := by ring
    _ < ArithmeticFunction.carmichael n * d :=
      Nat.mul_lt_mul_of_pos_right hB_lambda (lt_trans hA hAd)
    _ ≤ ArithmeticFunction.carmichael d * n := hlambda_le
    _ ≤ ArithmeticFunction.carmichael d * (A * B ^ 2) := Nat.mul_le_mul_left _ hn_le
    _ = (A * ArithmeticFunction.carmichael d) * B ^ 2 := by ring

end Erdos1057.Auxiliary
