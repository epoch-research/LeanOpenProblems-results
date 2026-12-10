import Submission.DivisorSieveDefs

/-!
# The elementary pointwise subpower bound for the divisor function

Only finitely many small primes require a constant. At every larger prime,
`e + 1 ≤ 2^e ≤ p^(ε e)`. This estimate will control the explicit smooth-divisor
exception in the finite upper-bound sieve; it does not assert a mean value.
-/

open Finset Filter Real

namespace Erdos975.DivisorSieve

private theorem exists_exponent_constant (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ e : ℕ,
      (e + 1 : ℝ) ≤ C * Real.exp (ε * e * Real.log 2) := by
  let q := Real.exp (-ε * Real.log 2)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    apply Real.exp_lt_one_iff.mpr
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    nlinarith
  have hqn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hq0]
  have hs : Summable (fun e : ℕ => ((e : ℝ) + 1) * q ^ e) := by
    simpa only [pow_one, one_mul, add_mul] using
      (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hqn).add
        (summable_geometric_of_lt_one hq0.le hq1)
  let C := max 1 (∑' e : ℕ, ((e : ℝ) + 1) * q ^ e)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro e
  have hterm : ((e : ℝ) + 1) * q ^ e ≤ C :=
    (hs.le_tsum e (fun j _ => by positivity)).trans (le_max_right _ _)
  have hex : q ^ e * Real.exp (ε * e * Real.log 2) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
    simp
  have h := mul_le_mul_of_nonneg_right hterm (Real.exp_pos (ε * e * Real.log 2)).le
  rwa [mul_assoc, hex, mul_one] at h

/-- The divisor function is bounded by every fixed positive real power. -/
theorem divisor_count_subpower (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ,
      (n.divisors.card : ℝ) ≤ D * (n : ℝ) ^ ε := by
  classical
  obtain ⟨C, hC, he⟩ := exists_exponent_constant ε hε
  let P : ℕ := ⌈Real.exp (Real.log 2 / ε)⌉₊
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hlarge (p : ℕ) (hp : P ≤ p) : Real.log 2 ≤ ε * Real.log p := by
    have hpexp : Real.exp (Real.log 2 / ε) ≤ (p : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hp)
    have hp0 : (0 : ℝ) < p := (Real.exp_pos _).trans_le hpexp
    have hh := Real.log_le_log (Real.exp_pos (Real.log 2 / ε)) hpexp
    rw [Real.log_exp] at hh
    exact (div_le_iff₀ hε).mp hh |>.trans_eq (mul_comm _ _)
  have hlocal (p e : ℕ) (hp : p.Prime) :
      (e + 1 : ℝ) ≤ (if p < P then C else 1) * Real.exp (ε * e * Real.log p) := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hlog : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
    have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    by_cases hsmall : p < P
    · rw [if_pos hsmall]
      apply (he e).trans
      apply mul_le_mul_of_nonneg_left _ hC0.le
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (mul_nonneg hε.le he0) (sub_nonneg.mpr hlog)]
    · rw [if_neg hsmall, one_mul]
      have h2 : (e + 1 : ℝ) ≤ (2 : ℝ) ^ e := by
        exact_mod_cast Nat.lt_two_pow_self (n := e)
      apply h2.trans
      rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hl := hlarge p (Nat.le_of_not_gt hsmall)
      nlinarith [mul_nonneg he0 (sub_nonneg.mpr hl)]
  refine ⟨C ^ P, pow_pos hC0 _, ?_⟩
  intro n
  by_cases hn : n = 0
  · simp [hn, Real.zero_rpow hε.ne']
  have hfactor : (n.divisors.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn, Nat.cast_prod]
    simp only [Nat.cast_add, Nat.cast_one]
  have hsum : (∑ p ∈ n.primeFactors, ε * (n.factorization p : ℝ) * Real.log p) =
      ε * Real.log n := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, mul_sum]
    apply sum_congr rfl
    intro p hp
    ring
  have hcard : (n.primeFactors.filter fun p => p < P).card ≤ P := by
    calc
      _ ≤ (range P).card := Finset.card_le_card fun p hp =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      _ = P := Finset.card_range P
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := hfactor
    _ ≤ ∏ p ∈ n.primeFactors,
        ((if p < P then C else 1) * Real.exp (ε * n.factorization p * Real.log p)) := by
      apply Finset.prod_le_prod
      · intro p hp
        positivity
      · intro p hp
        exact hlocal p _ (Nat.prime_of_mem_primeFactors hp)
    _ = (C ^ (n.primeFactors.filter fun p => p < P).card) *
        Real.exp (ε * Real.log n) := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, hsum]
      simp [Finset.prod_ite]
    _ ≤ C ^ P * Real.exp (ε * Real.log n) := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC hcard) (Real.exp_pos _).le
    _ = C ^ P * (n : ℝ) ^ ε := by
      rw [Real.rpow_def_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn)]
      congr 2
      ring

end Erdos975.DivisorSieve
