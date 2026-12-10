import FormalConjecturesUtil

/-!
# From a polynomial cardinality estimate to the Erdős 126 limit

This file contains the analytic and order-theoretic endpoint of the proof. Its
hypotheses are explicit uniform finite-set bounds; it does not use the conjecture.
-/

open Filter

namespace Erdos126Limit

/-- Any polynomial lower bound on a natural-valued function dominates the logarithm. -/
theorem tendsto_div_log_of_polynomial_bound
    (C D d : ℕ) (f : ℕ → ℕ)
    (hpoly : ∀ n, n ≤ C * (f n) ^ d + D) :
    Tendsto (fun n : ℕ => (f n : ℝ) / Real.log n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro K
  let B : ℝ := max K 1
  have hB : 0 < B := lt_of_lt_of_le (by norm_num) (le_max_right K 1)
  have hlogpow : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ d / (n : ℝ))
      atTop (nhds 0) := by
    simpa only [one_mul, add_zero, Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 d (by norm_num)).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hg : Tendsto
      (fun n : ℕ => ((C : ℝ) * (B * Real.log (n : ℝ)) ^ d + D) / (n : ℝ))
      atTop (nhds 0) := by
    have ht := (hlogpow.const_mul ((C : ℝ) * B ^ d)).add
      (tendsto_const_div_atTop_nhds_zero_nat (D : ℝ))
    simpa only [mul_zero, zero_add, mul_pow, add_div, mul_div_assoc, mul_assoc] using ht
  filter_upwards [hg.eventually_lt_const (by norm_num : (0 : ℝ) < 1),
    eventually_ge_atTop (2 : ℕ)] with n hn hn2
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  apply (le_div_iff₀ hlog).mpr
  by_contra hfail
  have hfn : (f n : ℝ) ≤ B * Real.log n := by
    have hlt : (f n : ℝ) < K * Real.log n := lt_of_not_ge hfail
    exact hlt.le.trans (mul_le_mul_of_nonneg_right (le_max_left K 1) hlog.le)
  have hp : (n : ℝ) ≤ (C : ℝ) * (f n : ℝ) ^ d + D := by
    exact_mod_cast hpoly n
  have hbig : (n : ℝ) ≤ (C : ℝ) * (B * Real.log n) ^ d + D := by
    apply hp.trans
    gcongr
  have hsmall : (C : ℝ) * (B * Real.log n) ^ d + D < n :=
    (div_lt_one₀ hnpos).mp hn
  exact (not_lt_of_ge hbig) hsmall

/-- The greatest universal natural lower bound is attained by a finite set. -/
theorem greatest_uniform_attained (score : Finset ℕ → ℕ) (n m : ℕ)
    (hm : IsGreatest {k : ℕ | ∀ A : Finset ℕ, A.card = n → k ≤ score A} m) :
    ∃ A : Finset ℕ, A.card = n ∧ score A = m := by
  let T : Set ℕ := {k | ∃ A : Finset ℕ, A.card = n ∧ score A = k}
  have hT : T.Nonempty :=
    ⟨score (Finset.range n), Finset.range n, Finset.card_range n, rfl⟩
  obtain ⟨A, hA, hscore⟩ := Nat.sInf_mem hT
  have hmin : ∀ B : Finset ℕ, B.card = n → sInf T ≤ score B := by
    intro B hB
    exact Nat.sInf_le ⟨B, hB, rfl⟩
  refine ⟨A, hA, le_antisymm ?_ (hm.1 A hA)⟩
  rw [hscore]
  exact hm.2 hmin

/-- A polynomial uniform cardinality bound settles the logarithmic asymptotic
for the greatest universal lower bound. -/
theorem maximal_ratio_tendsto_of_card_bound
    (score : Finset ℕ → ℕ) (C D d : ℕ)
    (hcard : ∀ A : Finset ℕ, A.card ≤ C * (score A) ^ d + D)
    (f : ℕ → ℕ)
    (hf : ∀ n, IsGreatest
      {m : ℕ | ∀ A : Finset ℕ, A.card = n → m ≤ score A} (f n)) :
    Tendsto (fun n : ℕ => (f n : ℝ) / Real.log n) atTop atTop := by
  apply tendsto_div_log_of_polynomial_bound C D d f
  intro n
  obtain ⟨A, hA, hscore⟩ := greatest_uniform_attained score n (f n) (hf n)
  simpa only [hA, hscore] using hcard A

/-- The same endpoint allows an additive shift of the natural-valued function. -/
theorem tendsto_div_log_of_shifted_polynomial_bound
    (C D E d : ℕ) (f : ℕ → ℕ)
    (hpoly : ∀ n, n ≤ C * (f n + D) ^ d + E) :
    Tendsto (fun n : ℕ => (f n : ℝ) / Real.log n) atTop atTop := by
  apply tendsto_div_log_of_polynomial_bound (C * (D + 1) ^ d) (C * D ^ d + E) d f
  intro n
  have hp : (f n + D) ^ d ≤ (D + 1) ^ d * (f n) ^ d + D ^ d := by
    by_cases hf : f n = 0
    · simp only [hf, zero_add]
      omega
    · have hfpos : 1 ≤ f n := Nat.one_le_iff_ne_zero.mpr hf
      have hshift : f n + D ≤ (D + 1) * f n := by nlinarith
      calc
        (f n + D) ^ d ≤ ((D + 1) * f n) ^ d := Nat.pow_le_pow_left hshift d
        _ = (D + 1) ^ d * (f n) ^ d := mul_pow _ _ _
        _ ≤ (D + 1) ^ d * (f n) ^ d + D ^ d := Nat.le_add_right _ _
  have hmul := Nat.mul_le_mul_left C hp
  nlinarith [hpoly n]

/-- The finite-set endpoint with a shift in the score, convenient for small-cardinality cases. -/
theorem maximal_ratio_tendsto_of_shifted_card_bound
    (score : Finset ℕ → ℕ) (C D E d : ℕ)
    (hcard : ∀ A : Finset ℕ, A.card ≤ C * (score A + D) ^ d + E)
    (f : ℕ → ℕ)
    (hf : ∀ n, IsGreatest
      {m : ℕ | ∀ A : Finset ℕ, A.card = n → m ≤ score A} (f n)) :
    Tendsto (fun n : ℕ => (f n : ℝ) / Real.log n) atTop atTop := by
  apply tendsto_div_log_of_shifted_polynomial_bound C D E d f
  intro n
  obtain ⟨A, hA, hscore⟩ := greatest_uniform_attained score n (f n) (hf n)
  simpa only [hA, hscore] using hcard A

end Erdos126Limit
