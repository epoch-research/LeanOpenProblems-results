import FormalConjecturesUtil

/-!
# Polynomial bounds imply growth faster than the logarithm

An elementary analytic closure lemma for natural-valued functions. The only asymptotic
input is that a fixed natural power of the logarithm is negligible compared with its argument.
-/

namespace Erdos126Limit

open Filter
open scoped Topology

/-- A fixed polynomial upper bound for `n` in terms of `f n` forces `f n / log n`
to tend to positive infinity. No monotonicity assumption on `f` is needed. -/
theorem tendsto_div_log_atTop_of_polynomial_bound
    (f : ℕ → ℕ) (C D E k : ℕ)
    (hbound : ∀ n : ℕ, n ≤ C + D * (f n + E) ^ k) :
    Tendsto (fun n : ℕ => (f n : ℝ) / Real.log n) atTop atTop := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp hcast
  have hsmall : Tendsto (fun n : ℕ => Real.log n ^ k / (n : ℝ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp hcast
  refine tendsto_atTop.2 fun R => ?_
  let b : ℝ := max R 0
  let K : ℝ := (C : ℝ) + (D : ℝ) * (b + (E : ℝ)) ^ k + 1
  have hRb : R ≤ b := le_max_left _ _
  have hsmallK : Tendsto (fun n : ℕ => K * Real.log n ^ k / (n : ℝ))
      atTop (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero] using hsmall.const_mul K
  filter_upwards [hlog.eventually_ge_atTop 1, hcast.eventually_gt_atTop 0,
    hsmallK.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with n hlogn hn hsmalln
  have hlogpos : 0 < Real.log n := by linarith
  have hone : (1 : ℝ) ≤ Real.log n ^ k := one_le_pow₀ hlogn
  have hlt : K * Real.log n ^ k < (n : ℝ) := by
    simpa only [one_mul] using (div_lt_iff₀ hn).mp hsmalln
  by_contra hR
  have hfn : (f n : ℝ) < R * Real.log n :=
    (div_lt_iff₀ hlogpos).mp (lt_of_not_ge hR)
  have hfn' : (f n : ℝ) ≤ b * Real.log n :=
    hfn.le.trans (mul_le_mul_of_nonneg_right hRb hlogpos.le)
  have hE : (E : ℝ) ≤ (E : ℝ) * Real.log n := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hlogn (Nat.cast_nonneg E : (0 : ℝ) ≤ E)
  have hshift : (f n : ℝ) + (E : ℝ) ≤ (b + (E : ℝ)) * Real.log n := by
    calc
      (f n : ℝ) + (E : ℝ) ≤ b * Real.log n + (E : ℝ) * Real.log n :=
        add_le_add hfn' hE
      _ = (b + (E : ℝ)) * Real.log n := by ring
  have hpow : ((f n : ℝ) + (E : ℝ)) ^ k ≤
      (b + (E : ℝ)) ^ k * Real.log n ^ k := by
    simpa only [mul_pow] using
      pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (f n : ℝ) + (E : ℝ)) hshift k
  have hC : (C : ℝ) ≤ (C : ℝ) * Real.log n ^ k := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hone (Nat.cast_nonneg C : (0 : ℝ) ≤ C)
  have hupper : (n : ℝ) ≤ K * Real.log n ^ k := by
    calc
      (n : ℝ) ≤ (C : ℝ) + (D : ℝ) * ((f n : ℝ) + (E : ℝ)) ^ k := by
        exact_mod_cast hbound n
      _ ≤ (C : ℝ) * Real.log n ^ k +
          (D : ℝ) * ((b + (E : ℝ)) ^ k * Real.log n ^ k) :=
        add_le_add hC (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg D))
      _ = ((C : ℝ) + (D : ℝ) * (b + (E : ℝ)) ^ k) * Real.log n ^ k := by ring
      _ ≤ K * Real.log n ^ k :=
        mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (zero_le_one.trans hone)
  exact (not_lt_of_ge hupper) hlt


lemma exists_card_score_eq_of_isGreatest {α : Type*} (score : Finset α → ℕ)
    (f : ℕ → ℕ)
    (hf : ∀ n, IsGreatest {m | ∀ A : Finset α, A.card = n → m ≤ score A} (f n))
    (n : ℕ) :
    ∃ A : Finset α, A.card = n ∧ score A = f n := by
  by_contra h
  push Not at h
  have hs : f n + 1 ≤ f n := (hf n).2 (by
    intro A hA
    have hlower := (hf n).1 A hA
    have hne := h A hA
    omega)
  omega

theorem polynomial_bound_of_isGreatest {α : Type*} (score : Finset α → ℕ)
    (f : ℕ → ℕ)
    (hf : ∀ n, IsGreatest {m | ∀ A : Finset α, A.card = n → m ≤ score A} (f n))
    (C D E k : ℕ) (hbound : ∀ A, A.card ≤ C + D * (score A + E) ^ k) :
    ∀ n, n ≤ C + D * (f n + E) ^ k := by
  intro n
  obtain ⟨A, hA, heq⟩ := exists_card_score_eq_of_isGreatest score f hf n
  simpa only [hA, heq] using hbound A


/-- A uniform polynomial cardinality bound transfers through a greatest universal
lower bound and implies the required logarithmic divergence. -/
theorem ratio_tendsto_of_isGreatest_card_bound {α : Type*}
    (score : Finset α → ℕ) (C D E k : ℕ)
    (hbound : ∀ A, A.card ≤ C + D * (score A + E) ^ k)
    (f : ℕ → ℕ)
    (hf : ∀ n, IsGreatest {m | ∀ A : Finset α, A.card = n → m ≤ score A} (f n)) :
    Tendsto (fun n : ℕ => (f n : ℝ) / Real.log n) atTop atTop :=
  tendsto_div_log_atTop_of_polynomial_bound f C D E k
    (polynomial_bound_of_isGreatest score f hf C D E k hbound)

#print axioms tendsto_div_log_atTop_of_polynomial_bound
#print axioms exists_card_score_eq_of_isGreatest
#print axioms polynomial_bound_of_isGreatest
#print axioms ratio_tendsto_of_isGreatest_card_bound

end Erdos126Limit

