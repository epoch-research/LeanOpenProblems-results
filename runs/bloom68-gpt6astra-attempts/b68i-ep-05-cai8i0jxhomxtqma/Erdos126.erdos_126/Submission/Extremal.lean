import Submission.PrimeSignBound

/-!
# Extremal foundations for Erdős Problem 126

The exact off-diagonal product defines an attained, monotone minimum at every
cardinality. The binary prime-sign bound, after deleting zero, implies that
this minimum tends to infinity and yields a logarithmic lower bound.
Divergence after division by `log n` is proved equivalent to a uniform
superlogarithmic lower bound; neither side of that equivalence is asserted.

This module is independent of `Submission.Spec`; the greatest-value property
is stated directly so that the original definition can use these results.
-/

open Filter

namespace Erdos126Support

/-- The number of distinct prime factors of the exact product in the problem. -/
def value (A : Finset ℕ) : ℕ :=
  (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card

/-- Distinct nonnegative integers have nonzero sum, including when one is zero. -/
lemma sumProd_ne_zero (A : Finset ℕ) :
    (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro x hx
  have hne := (Finset.mem_offDiag.mp hx).2.2
  change x.1 + x.2 ≠ 0
  omega

lemma sumProd_pos (A : Finset ℕ) :
    0 < (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)) :=
  Nat.pos_of_ne_zero (sumProd_ne_zero A)

/-- Exact prime support of the product, with no positivity assumption on `A`. -/
lemma mem_sumProd_primeFactors (A : Finset ℕ) (p : ℕ) :
    p ∈ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors ↔
      p.Prime ∧ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ p ∣ a + b := by
  rw [Nat.mem_primeFactors_of_ne_zero (sumProd_ne_zero A)]
  constructor
  · rintro ⟨hp, hdiv⟩
    obtain ⟨⟨a, b⟩, hab, hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdiv
    rcases Finset.mem_offDiag.mp hab with ⟨ha, hb, hne⟩
    exact ⟨hp, a, ha, b, hb, hne, hd⟩
  · rintro ⟨hp, a, ha, b, hb, hne, hd⟩
    refine ⟨hp, (hp.prime.dvd_finsetProd_iff _).mpr ?_⟩
    exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hne⟩, hd⟩

lemma value_mono {A B : Finset ℕ} (hAB : A ⊆ B) : value A ≤ value B := by
  apply Finset.card_le_card
  apply Nat.primeFactors_mono _ (sumProd_ne_zero B)
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.offDiag_mono hAB)

/-- Delete zero, apply the prime-sign bound using the original product's
prime support, and add back at most one element. -/
theorem card_le_two_pow_value_add_one (A : Finset ℕ) :
    A.card ≤ 2 ^ value A + 1 := by
  have h : (A.erase 0).card ≤ 2 ^ value A := by
    unfold value
    apply PrimeSignBound.card_le_two_pow_card
    · intro a ha
      exact Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1
    · intro a ha b hb hab p hp hdiv
      exact (mem_sumProd_primeFactors A p).mpr
        ⟨hp, a, (Finset.mem_erase.mp ha).2,
          b, (Finset.mem_erase.mp hb).2, hab, hdiv⟩
  have hcard := Finset.pred_card_le_card_erase (s := A) (a := 0)
  omega

/-- Values actually attained by finite sets of cardinality `n`. -/
def attainedValues (n : ℕ) : Set ℕ :=
  {k | ∃ A : Finset ℕ, A.card = n ∧ value A = k}

lemma attainedValues_nonempty (n : ℕ) : (attainedValues n).Nonempty :=
  ⟨value (Finset.range n), Finset.range n, Finset.card_range n, rfl⟩

/-- The least attained value, not a new copy of the original maximality predicate. -/
noncomputable def minimum (n : ℕ) : ℕ := sInf (attainedValues n)

lemma exists_minimizer (n : ℕ) :
    ∃ A : Finset ℕ, A.card = n ∧ value A = minimum n :=
  Nat.sInf_mem (attainedValues_nonempty n)

lemma minimum_le_value (A : Finset ℕ) : minimum A.card ≤ value A :=
  Nat.sInf_le ⟨A, rfl, rfl⟩

/-- The greatest universal lower bound is the attained minimum. -/
theorem minimum_spec (n : ℕ) :
    IsGreatest {m | ∀ A : Finset ℕ, A.card = n → m ≤ value A} (minimum n) := by
  constructor
  · intro A hA
    simpa only [hA] using minimum_le_value A
  · intro m hm
    obtain ⟨A, hA, hv⟩ := exists_minimizer n
    rw [← hv]
    exact hm A hA

/-- Pointwise uniqueness for any function satisfying the original greatest property.
Its hypothesis is definitionally the predicate from `Submission.Spec`. -/
theorem eq_minimum_apply {f : ℕ → ℕ}
    (hf : ∀ n, IsGreatest {m | ∀ A : Finset ℕ, A.card = n → m ≤ value A} (f n))
    (n : ℕ) : f n = minimum n :=
  (hf n).unique (minimum_spec n)

theorem eq_minimum {f : ℕ → ℕ}
    (hf : ∀ n, IsGreatest {m | ∀ A : Finset ℕ, A.card = n → m ≤ value A} (f n)) :
    f = minimum :=
  funext (eq_minimum_apply hf)

theorem minimum_mono : Monotone minimum := by
  intro m n hmn
  apply (minimum_spec n).2
  intro A hA
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (hmn.trans_eq hA.symm)
  have hb : minimum m ≤ value B := by
    simpa only [hB] using minimum_le_value B
  exact hb.trans (value_mono hBA)

/-- The exponential bound specialized to an attained minimizer. -/
theorem le_two_pow_minimum_add_one (n : ℕ) : n ≤ 2 ^ minimum n + 1 := by
  obtain ⟨A, hA, hv⟩ := exists_minimizer n
  simpa only [hA, hv] using card_le_two_pow_value_add_one A

/-- Unbounded growth of the minimum itself; this is not growth faster than `log n`. -/
theorem tendsto_minimum : Tendsto minimum atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro k
  refine ⟨2 ^ k + 2, ?_⟩
  intro n hn
  by_contra hkn
  have hpow : 2 ^ minimum n ≤ 2 ^ k :=
    pow_le_pow_right' (by decide : 1 ≤ (2 : ℕ)) (by omega)
  have hbound := le_two_pow_minimum_add_one n
  omega

/-- The quantitative logarithmic lower bound furnished by the exponential bound. -/
theorem log_sub_one_div_log_two_le_minimum {n : ℕ} (hn : 2 ≤ n) :
    Real.log ((n : ℝ) - 1) / Real.log 2 ≤ (minimum n : ℝ) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hb : (n : ℝ) ≤ (2 : ℝ) ^ minimum n + 1 := by
    exact_mod_cast le_two_pow_minimum_add_one n
  have hlog := Real.log_le_log (by linarith : 0 < (n : ℝ) - 1)
    (by linarith : (n : ℝ) - 1 ≤ (2 : ℝ) ^ minimum n)
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  simpa only [Real.log_pow] using hlog

/-- The requested divergence is equivalent to the missing uniform
superlogarithmic lower bound over all sufficiently large finite sets. -/
theorem minimum_div_log_tendsto_iff :
    Tendsto (fun n : ℕ => (minimum n : ℝ) / Real.log (n : ℝ)) atTop atTop ↔
      ∀ C : ℝ, ∃ N : ℕ, ∀ A : Finset ℕ, N ≤ A.card →
        C * Real.log (A.card : ℝ) ≤ (value A : ℝ) := by
  constructor
  · intro h C
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp h C
    refine ⟨max N 2, ?_⟩
    intro A hA
    have h2 : 2 ≤ A.card := (le_max_right N 2).trans hA
    have hlog : 0 < Real.log (A.card : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < A.card by omega))
    have hb : C * Real.log (A.card : ℝ) ≤ (minimum A.card : ℝ) :=
      (le_div_iff₀ hlog).mp (hN A.card ((le_max_left N 2).trans hA))
    exact hb.trans (by exact_mod_cast minimum_le_value A)
  · intro h
    apply tendsto_atTop_atTop.mpr
    intro C
    obtain ⟨N, hN⟩ := h C
    refine ⟨max N 2, ?_⟩
    intro n hn
    have h2 : 2 ≤ n := (le_max_right N 2).trans hn
    have hlog : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    apply (le_div_iff₀ hlog).mpr
    obtain ⟨A, hA, hv⟩ := exists_minimizer n
    have hb := hN A (by omega)
    simpa only [hA, hv] using hb

/-- A reduction for any function with the greatest property, not a proof of its
additional uniform lower-bound hypothesis. No import of `Spec` is needed. -/
theorem target_of_uniform_lower_bound
    (h : ∀ C : ℝ, ∃ N : ℕ, ∀ A : Finset ℕ, N ≤ A.card →
      C * Real.log (A.card : ℝ) ≤ (value A : ℝ))
    (f : ℕ → ℕ)
    (hf : ∀ n, IsGreatest {m | ∀ A : Finset ℕ, A.card = n → m ≤ value A} (f n)) :
    Tendsto (fun n : ℕ => (f n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
  rw [eq_minimum hf]
  exact minimum_div_log_tendsto_iff.mpr h

end Erdos126Support
