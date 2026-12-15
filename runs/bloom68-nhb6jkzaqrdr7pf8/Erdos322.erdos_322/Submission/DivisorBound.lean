import FormalConjecturesUtil

/-!
# Explicit Divisor Function Sub-Polynomial Growth Bound

This file proves via Bernoulli's inequality (`one_add_mul_le_pow`) and prime factorization
(`Nat.card_divisors`) that for every `c > 0`, there is an explicit constant `C > 0` such that
`(n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ c` for all `n ≥ 1`.
-/

namespace Erdos322

open Finset Real

/-- For any `k : ℕ`, `(k : ℝ) + 1 ≤ (2 : ℝ) ^ k`. -/
lemma nat_add_one_le_two_pow (k : ℕ) : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
  have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) k
  norm_num at h
  linarith

/-- For any `δ > 0` and `k : ℕ`, `(k : ℝ) + 1 ≤ (1 + 1 / δ) * (1 + δ) ^ k`. -/
lemma nat_add_one_le_const_mul_pow {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    (k : ℝ) + 1 ≤ (1 + 1 / δ) * (1 + δ) ^ k := by
  have h1 : 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k :=
    one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) k
  have h2 : 1 ≤ (1 + δ) ^ k := by
    have hk0 : 0 ≤ (k : ℝ) * δ := by positivity
    linarith
  have h3 : (k : ℝ) ≤ (1 / δ) * (1 + δ) ^ k := by
    rw [ one_div_mul_eq_div, le_div_iff₀ hδ ]
    linarith
  calc
    (k : ℝ) + 1 ≤ (1 / δ) * (1 + δ) ^ k + 1 * (1 + δ) ^ k := by linarith
    _ = (1 + 1 / δ) * (1 + δ) ^ k := by ring

/-- For any `c > 0`, there exists `C > 0` such that `#n.divisors ≤ C * n ^ c` for all `n ≥ 1`. -/
theorem card_divisors_le_rpow (c : ℝ) (hc : 0 < c) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ c := by
  let P₀ : ℕ := ⌈(2 : ℝ) ^ (1 / c)⌉₊ + 2
  let δ : ℝ := (2 : ℝ) ^ c - 1
  have h2c : 1 < (2 : ℝ) ^ c := Real.one_lt_rpow (by norm_num) hc
  have hδ : 0 < δ := sub_pos.mpr h2c
  let A : ℝ := 1 + 1 / δ
  have hA1 : 1 ≤ A := by
    dsimp [A]
    have : 0 ≤ 1 / δ := by positivity
    linarith
  refine ⟨A ^ P₀, by positivity, fun n hn ↦ ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hcard : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn0, Nat.cast_prod]
    refine prod_congr rfl fun p _ ↦ ?_
    push_cast
    rfl
  have hn_prod : (n : ℝ) ^ c = ∏ p ∈ n.primeFactors, (((p : ℝ) ^ c) ^ (n.factorization p)) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod,
      ← Real.finsetProd_rpow _ _ (fun p _ ↦ by positivity)]
    refine prod_congr rfl fun p _ ↦ ?_
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
      Real.rpow_mul (by positivity), Real.rpow_natCast]
  rw [hcard, hn_prod]
  let S₁ := n.primeFactors.filter (· < P₀)
  have h_factor_bound : ∀ p ∈ n.primeFactors,
      ((n.factorization p : ℝ) + 1) ≤
        (if p < P₀ then A else 1) * (((p : ℝ) ^ c) ^ (n.factorization p)) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    split_ifs with hlt
    · have h_step := nat_add_one_le_const_mul_pow hδ (n.factorization p)
      have h1d : 1 + δ = (2 : ℝ) ^ c := by dsimp [δ]; ring
      rw [h1d] at h_step
      have h_p_ge : (2 : ℝ) ^ c ≤ (p : ℝ) ^ c :=
        Real.rpow_le_rpow (by norm_num) hp2 hc.le
      have h_pow_ge : ((2 : ℝ) ^ c) ^ (n.factorization p) ≤ ((p : ℝ) ^ c) ^ (n.factorization p) :=
        pow_le_pow_left₀ (by positivity) h_p_ge _
      exact h_step.trans (mul_le_mul_of_nonneg_left h_pow_ge (by positivity))
    · rw [one_mul]
      have hp_ge : P₀ ≤ p := not_lt.mp hlt
      have hp_r : (2 : ℝ) ^ (1 / c) ≤ (p : ℝ) := by
        calc
          (2 : ℝ) ^ (1 / c) ≤ (⌈(2 : ℝ) ^ (1 / c)⌉₊ : ℝ) := Nat.le_ceil _
          _ ≤ (P₀ : ℝ) := by exact_mod_cast Nat.le_add_right _ 2
          _ ≤ (p : ℝ) := by exact_mod_cast hp_ge
      have h_pc_ge_2 : (2 : ℝ) ≤ (p : ℝ) ^ c := by
        calc
          (2 : ℝ) = ((2 : ℝ) ^ (1 / c)) ^ c := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hc.ne', Real.rpow_one]
          _ ≤ (p : ℝ) ^ c := Real.rpow_le_rpow (by positivity) hp_r hc.le
      calc
        (n.factorization p : ℝ) + 1 ≤ (2 : ℝ) ^ (n.factorization p) :=
          nat_add_one_le_two_pow _
        _ ≤ ((p : ℝ) ^ c) ^ (n.factorization p) :=
          pow_le_pow_left₀ (by norm_num) h_pc_ge_2 _
  calc
    ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1)
      ≤ ∏ p ∈ n.primeFactors, ((if p < P₀ then A else 1) * (((p : ℝ) ^ c) ^ (n.factorization p))) :=
        prod_le_prod (fun p _ ↦ by positivity) h_factor_bound
    _ = (∏ p ∈ n.primeFactors, (if p < P₀ then A else 1)) *
        (∏ p ∈ n.primeFactors, (((p : ℝ) ^ c) ^ (n.factorization p))) := prod_mul_distrib
    _ ≤ A ^ P₀ * (∏ p ∈ n.primeFactors, (((p : ℝ) ^ c) ^ (n.factorization p))) := by
        refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun p _ ↦ by positivity)
        rw [prod_ite, prod_const_one, mul_one, prod_const]
        have h_sub : S₁ ⊆ Finset.range P₀ := by
          intro p hp
          rw [mem_range]
          exact (mem_filter.mp hp).2
        have h_card : S₁.card ≤ P₀ := (card_le_card h_sub).trans (by simp)
        exact pow_le_pow_right₀ hA1 h_card

/-- If an arithmetic function `f : ℕ → ℕ` satisfies
`f n ≤ K * ((a * n ^ d).divisors.card) ^ m` for all `n ≥ 1` (with `a, d, m, K ≥ 1`),
then for every `c > 0`, `{n : ℕ | (n : ℝ) ^ c < f n}` is finite. -/
theorem finite_of_le_pow_card_divisors (f : ℕ → ℕ) (K a d m : ℕ)
    (hK : 1 ≤ K) (ha : 1 ≤ a) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hbound : ∀ n : ℕ, 1 ≤ n → f n ≤ K * ((a * n ^ d).divisors.card) ^ m)
    (c : ℝ) (hc : 0 < c) :
    {n : ℕ | (n : ℝ) ^ c < (f n : ℝ)}.Finite := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let ε : ℝ := c / (2 * (m : ℝ) * (d : ℝ))
  have hε : 0 < ε := by positivity
  rcases card_divisors_le_rpow ε hε with ⟨C, hC, hdiv⟩
  let B : ℝ := (K : ℝ) * (C * (a : ℝ) ^ ε) ^ m
  have hB : 0 < B := by positivity
  let N₀ : ℕ := ⌈B ^ (2 / c)⌉₊ + 1
  refine (Set.finite_Iic N₀).subset fun n hn ↦ ?_
  simp only [Set.mem_Iic] at hn ⊢
  change (n : ℝ) ^ c < (f n : ℝ) at hn
  rcases eq_or_ne n 0 with rfl | hn0
  · omega
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have h_and : 1 ≤ a * n ^ d := by
    have : 1 ≤ n ^ d := Nat.one_le_pow d n hn1
    exact Nat.mul_le_mul ha this
  have h_div_n := hdiv (a * n ^ d) h_and
  have h_rpow_and : ((a * n ^ d : ℕ) : ℝ) ^ ε = (a : ℝ) ^ ε * ((n : ℝ) ^ (d : ℝ)) ^ ε := by
    rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity),
      Real.rpow_natCast]
  have h_fn_le : (f n : ℝ) ≤ B * (n : ℝ) ^ (c / 2) := by
    have h1 : (f n : ℝ) ≤ (K : ℝ) * (((a * n ^ d).divisors.card : ℝ) ^ m) := by
      exact_mod_cast hbound n hn1
    have h2 : (((a * n ^ d).divisors.card : ℝ) ^ m) ≤ (C * ((a * n ^ d : ℕ) : ℝ) ^ ε) ^ m :=
      pow_le_pow_left₀ (by positivity) h_div_n m
    have h3 : (C * ((a * n ^ d : ℕ) : ℝ) ^ ε) ^ m = (C * (a : ℝ) ^ ε) ^ m * (n : ℝ) ^ (c / 2) := by
      rw [h_rpow_and, ← mul_assoc, mul_pow, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast ((n : ℝ) ^ ((d : ℝ) * ε)) m, ← Real.rpow_mul (by positivity)]
      congr 1
      have h_exp : (d : ℝ) * ε * (m : ℝ) = c / 2 := by
        dsimp [ε]
        field_simp
      rw [h_exp]
    calc
      (f n : ℝ) ≤ (K : ℝ) * (C * ((a * n ^ d : ℕ) : ℝ) ^ ε) ^ m :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = B * (n : ℝ) ^ (c / 2) := by
        rw [h3]
        dsimp [B]
        ring
  have h_nc : (n : ℝ) ^ c = (n : ℝ) ^ (c / 2) * (n : ℝ) ^ (c / 2) := by
    rw [← Real.rpow_add (by positivity), add_halves]
  have h_lt_B : (n : ℝ) ^ (c / 2) < B := by
    have h_pos_nc2 : 0 < (n : ℝ) ^ (c / 2) := by positivity
    nlinarith
  have h_n_lt : (n : ℝ) < B ^ (2 / c) := by
    have h_exp2 : c / 2 * (2 / c) = 1 := by field_simp
    calc
      (n : ℝ) = ((n : ℝ) ^ (c / 2)) ^ (2 / c) := by
        rw [← Real.rpow_mul (by positivity), h_exp2, Real.rpow_one]
      _ < B ^ (2 / c) := Real.rpow_lt_rpow (by positivity) h_lt_B (by positivity)
  have h_le_ceil : n ≤ ⌈B ^ (2 / c)⌉₊ := by
    exact_mod_cast h_n_lt.le.trans (Nat.le_ceil _)
  omega

/-- Monotonicity-adapted divisor bound: for any `c > 0`, there exists `C > 0` such that
for all `1 ≤ m ≤ n`, `(m.divisors.card : ℝ) ≤ C * (n : ℝ) ^ c`. -/
theorem card_divisors_le_rpow_of_le (c : ℝ) (hc : 0 < c) :
    ∃ C > (0 : ℝ), ∀ m n : ℕ, 1 ≤ m → m ≤ n → (m.divisors.card : ℝ) ≤ C * (n : ℝ) ^ c := by
  rcases card_divisors_le_rpow c hc with ⟨C, hC, hdiv⟩
  refine ⟨C, hC, fun m n hm hmn ↦ ?_⟩
  have h1 := hdiv m hm
  have h2 : (m : ℝ) ^ c ≤ (n : ℝ) ^ c :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hmn) hc.le
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hC.le)

/-- General sub-polynomial growth finiteness criterion:
If `f : ℕ → ℕ` satisfies `f n = O_ε(n^ε)` for every `ε > 0`, then for every `c > 0`,
`{n : ℕ | (n : ℝ) ^ c < f n}` is finite. -/
theorem finite_of_forall_rpow_bound (f : ℕ → ℕ)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → (f n : ℝ) ≤ C * (n : ℝ) ^ ε)
    (c : ℝ) (hc : 0 < c) :
    {n : ℕ | (n : ℝ) ^ c < (f n : ℝ)}.Finite := by
  have hc2 : 0 < c / 2 := by linarith
  rcases hbound (c / 2) hc2 with ⟨B, hB, hB_le⟩
  let N₀ : ℕ := ⌈B ^ (2 / c)⌉₊ + 1
  refine (Set.finite_Iic N₀).subset fun n hn ↦ ?_
  simp only [Set.mem_Iic] at hn ⊢
  change (n : ℝ) ^ c < (f n : ℝ) at hn
  rcases eq_or_ne n 0 with rfl | hn0
  · omega
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have h_fn_le : (f n : ℝ) ≤ B * (n : ℝ) ^ (c / 2) := hB_le n hn1
  have h_nc : (n : ℝ) ^ c = (n : ℝ) ^ (c / 2) * (n : ℝ) ^ (c / 2) := by
    rw [← Real.rpow_add (by positivity), add_halves]
  have h_lt_B : (n : ℝ) ^ (c / 2) < B := by
    have h_pos_nc2 : 0 < (n : ℝ) ^ (c / 2) := by positivity
    nlinarith
  have h_n_lt : (n : ℝ) < B ^ (2 / c) := by
    have h_exp2 : c / 2 * (2 / c) = 1 := by field_simp
    calc
      (n : ℝ) = ((n : ℝ) ^ (c / 2)) ^ (2 / c) := by
        rw [← Real.rpow_mul (by positivity), h_exp2, Real.rpow_one]
      _ < B ^ (2 / c) := Real.rpow_lt_rpow (by positivity) h_lt_B (by positivity)
  have h_le_ceil : n ≤ ⌈B ^ (2 / c)⌉₊ := by
    exact_mod_cast h_n_lt.le.trans (Nat.le_ceil _)
  omega

end Erdos322
