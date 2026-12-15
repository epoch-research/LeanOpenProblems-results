import Submission.SelDef

/-! A uniform subpower bound for the divisor function. -/

set_option autoImplicit false

noncomputable section
namespace E970
open Real Finset Filter

namespace MassAux

/-- For large primes the divisor-counting factor is dominated by `p^(a*t)`.
For small primes Bernoulli's inequality gives the same estimate with a constant
which depends on `t`, but not on the multiplicity `a`. -/
private lemma prime_power_bound {t : ℝ} (ht : 0 < t) :
    ∃ (M : ℕ) (K : ℝ), 1 ≤ K ∧ ∀ p : ℕ, p.Prime → ∀ a : ℕ,
      (a:ℝ) + 1 ≤ (if p < M then K else 1) * ((p:ℝ)^a)^t := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ p ≥ M, (2:ℝ) ≤ (p:ℝ)^t :=
    eventually_atTop.mp (((tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 2))
  let δ := (2:ℝ)^t - 1
  have hd : 0 < δ := sub_pos.mpr (one_lt_rpow (by norm_num) ht)
  let K := max 1 (1/δ)
  have hK : 1 ≤ K := le_max_left _ _
  have hKd : 1 ≤ K * δ := (div_le_iff₀ hd).mp (le_max_right _ _)
  refine ⟨M, K, hK, fun p hp a ↦ ?_⟩
  rw [← rpow_natCast_mul (by positivity), mul_comm (a:ℝ) t, rpow_mul_natCast (by positivity)]
  split_ifs with hsmall
  · have h : 1 + δ ≤ (p:ℝ)^t := by
      rw [show 1 + δ = (2:ℝ)^t by unfold δ; ring]
      exact rpow_le_rpow (by norm_num) (by exact_mod_cast hp.two_le) ht.le
    calc
      _ ≤ K * (1 + a * δ) := by
        nlinarith [mul_le_mul_of_nonneg_left hKd (Nat.cast_nonneg (α := ℝ) a)]
      _ ≤ K * (1 + δ)^a :=
        mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith) _) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h a) (by linarith)
  · rw [one_mul]
    have h : (a:ℝ) + 1 ≤ 2^a := by
      exact_mod_cast (show a + 1 ≤ 2^a from Nat.lt_two_pow_self)
    exact h.trans (pow_le_pow_left₀ (by norm_num) (hM p (not_lt.mp hsmall)) _)

private lemma divisor_bound {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → (n.divisors.card:ℝ) ≤ C * (n:ℝ)^t := by
  obtain ⟨M, K, hK, h⟩ := prime_power_bound ht
  refine ⟨K^M, fun n hn ↦ ?_⟩
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  have hpow : (∏ p ∈ n.primeFactors, ((p:ℝ)^n.factorization p)^t) = (n:ℝ)^t := by
    rw [finsetProd_rpow _ _ (fun _ _ ↦ by positivity)]
    have hnat := congrArg Nat.cast (α := ℕ) (β := ℝ) hprod
    simpa only [Nat.cast_prod, Nat.cast_pow] using congrArg (fun x : ℝ ↦ x^t) hnat
  have hconst : (∏ p ∈ n.primeFactors, if p < M then K else 1) ≤ K^M := by
    rw [← prod_filter, prod_const]
    apply pow_le_pow_right₀ hK
    exact (card_le_card (show n.primeFactors.filter (· < M) ⊆ range M from
      fun p hp ↦ mem_range.mpr (mem_filter.mp hp).2)).trans (card_range M).le
  rw [Nat.card_divisors hn, Nat.cast_prod]
  simp_rw [Nat.cast_add, Nat.cast_one]
  refine (prod_le_prod (fun _ _ ↦ by positivity)
    (fun p hp ↦ h p (Nat.prime_of_mem_primeFactors hp) (n.factorization p))).trans ?_
  rw [prod_mul_distrib, hpow]
  exact mul_le_mul_of_nonneg_right hconst (by positivity)

end MassAux

/-- Uniformly in the initial segment, the divisor count grows slower than any power. -/
theorem log_divs : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, ∀ d ∈ seg x,
    (d.divisors.card:ℝ) ≤ x^ε := by
  intro ε hε
  have ht := half_pos hε
  obtain ⟨C, hC⟩ := MassAux.divisor_bound ht
  filter_upwards [eventually_gt_atTop 0, (tendsto_rpow_atTop ht).eventually
    (eventually_ge_atTop C)] with x hx hεx d hd
  obtain ⟨hd0, hdx⟩ := mem_seg.mp hd
  calc
    _ ≤ C * (d:ℝ)^(ε/2) := hC d hd0.ne'
    _ ≤ x^(ε/2) * x^(ε/2) := mul_le_mul hεx (rpow_le_rpow (by positivity) hdx ht.le)
      (by positivity) (by positivity)
    _ = x^ε := by rw [← rpow_add hx, add_halves]

end E970
