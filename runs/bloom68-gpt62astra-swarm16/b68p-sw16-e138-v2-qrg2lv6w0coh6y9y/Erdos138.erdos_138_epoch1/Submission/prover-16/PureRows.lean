import FormalConjecturesUtil

/-! # Uniform numerical estimates for the two row-goodness tests

A polynomial number of choices from an `exp(O(n^r))`-sized alphabet is absorbed by
`exp(-n^(r+1)/B)`, indeed with error `≤1/(8*n^13)` for any fixed positive `B`.
-/

open Filter

namespace Erdos138.PureRows

private theorem exp_le_fac {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (n : ℝ) ≤ Real.exp ((n : ℝ)^r) ∧ 2 ≤ Real.exp ((n : ℝ)^r) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : (n : ℝ) ≤ (n : ℝ)^r := by simpa using pow_le_pow_right₀ h1 hr
  have hh := Real.add_one_le_exp ((n : ℝ)^r)
  constructor <;> linarith

private theorem const_le_exp {n r : ℕ} (hn : 1 ≤ n) (a : ℕ) :
    (a : ℝ) ≤ Real.exp ((a : ℝ)*(n : ℝ)^r) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h₀ := one_le_pow₀ h1 (n := r)
  have hh := Real.add_one_le_exp ((a : ℝ)*(n : ℝ)^r)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (sub_nonneg.mpr h₀)]

private theorem pow_exp (x : ℝ) (d : ℕ) : Real.exp x ^ d = Real.exp ((d : ℝ)*x) :=
  (Real.exp_nat_mul x d).symm

private theorem var_le_exp {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (n : ℝ)^13+1 ≤ Real.exp (14*(n : ℝ)^r) := by
  have ht := exp_le_fac hn hr
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc
    (n : ℝ)^13+1 ≤ 2*(n : ℝ)^13 := by linarith [one_le_pow₀ h1 (n := 13)]
    _ ≤ Real.exp ((n : ℝ)^r) * Real.exp ((n : ℝ)^r)^13 := by gcongr <;> tauto
    _ = _ := by rw [pow_exp, ← Real.exp_add]; congr 1; norm_num; ring

/-- A fixed exponential coefficient at order `n^r` is absorbed by a decay
of order `exp(-n^(r+1)/B)`. Includes the conditioning loss for `k=n^13`. -/
theorem eventual_exp_tail (r : ℕ) (hr : 1 ≤ r) (C B : ℝ) (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, Real.exp (C*(n : ℝ)^r) * Real.exp (-(n : ℝ)^(r+1)/B)
      ≤ 1/(8*(n : ℝ)^13) := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((C+21)*B)] with n hn hn'
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht := exp_le_fac hn hr
  have hfac : 8*(n : ℝ)^13 ≤ Real.exp (21*(n : ℝ)^r) := calc
    _ ≤ Real.exp ((8 : ℝ)*(n : ℝ)^r)*Real.exp ((n : ℝ)^r)^13 := by
      exact mul_le_mul (const_le_exp hn 8) (pow_le_pow_left₀ (by positivity) ht.1 _) (by positivity) (by positivity)
    _ = _ := by rw [pow_exp, ← Real.exp_add]; congr 1; norm_num; ring
  apply (le_div_iff₀ (by positivity : 0 < 8*(n : ℝ)^13)).mpr
  calc
    _ ≤ Real.exp (C*(n : ℝ)^r) * Real.exp (-(n : ℝ)^(r+1)/B) * Real.exp (21*(n : ℝ)^r) := by gcongr
    _ = Real.exp ((C+21)*(n : ℝ)^r-(n : ℝ)^(r+1)/B) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      apply sub_nonpos.mpr ((le_div_iff₀ hB).mpr _)
      convert! mul_le_mul_of_nonneg_right hn' (show 0 ≤ (n : ℝ)^r by positivity) using 1 <;> ring

/-- Polynomial template counting, uniformly for all integer alphabet sizes `H`
up to `exp(C*n^r)`. Constants `U,V,W,e,d` allow loose counting prefactors. -/
theorem eventual_poly_tail (r : ℕ) (hr : 1 ≤ r) (C B : ℝ) (hC : 0 ≤ C) (hB : 0 < B)
    (U V W e d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, (H : ℝ) ≤ Real.exp (C*(n : ℝ)^r) →
      (U : ℝ) * ((n : ℝ)^13+1)^e * ((V : ℝ)*H+W)^d * Real.exp (-(n : ℝ)^(r+1)/B)
        ≤ 1/(8*(n : ℝ)^13) := by
  let K : ℝ := U + 14*e + ((V+W:ℕ)+C)*d
  filter_upwards [eventually_ge_atTop 1, eventual_exp_tail r hr K B hB] with n hn hn'
  intro H hH
  have h0 : 0 ≤ (n : ℝ)^r := by positivity
  have he : 1 ≤ Real.exp (C*(n : ℝ)^r) := Real.one_le_exp (mul_nonneg hC h0)
  have hsz : (V : ℝ)*H+W ≤ Real.exp ((((V+W:ℕ):ℝ)+C)*(n : ℝ)^r) := calc
    (V : ℝ)*H+W ≤ ((V+W:ℕ):ℝ)*Real.exp (C*(n : ℝ)^r) := by
      push_cast; nlinarith [mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg (α := ℝ) V),
                            mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) W)]
    _ ≤ Real.exp (((V+W:ℕ):ℝ)*(n : ℝ)^r) * Real.exp (C*(n : ℝ)^r) := by
      exact mul_le_mul_of_nonneg_right (const_le_exp hn (V+W)) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, add_mul]
  calc
    _ ≤ (Real.exp ((U : ℝ)*(n : ℝ)^r) * Real.exp (14*(n : ℝ)^r)^e *
      Real.exp ((((V+W:ℕ):ℝ)+C)*(n : ℝ)^r)^d) * Real.exp (-(n : ℝ)^(r+1)/B) := by
        have h₁ := const_le_exp (r := r) hn U
        have h₂ := var_le_exp hn hr
        gcongr
    _ = Real.exp (K*(n : ℝ)^r) * Real.exp (-(n : ℝ)^(r+1)/B) := by
      rw [pow_exp, pow_exp, ← Real.exp_add, ← Real.exp_add]
      congr 2; dsimp [K]; push_cast; ring
    _ ≤ _ := hn'

/-- Bound a double-power prime alphabet in terms of a natural exponential. -/
theorem prime_le_exp {n ell : ℕ} (hell : ell ≤ (2^(n^4))^2) :
    (ell : ℝ) ≤ Real.exp (2*(n : ℝ)^4) := by
  have h₂ : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    (ell : ℝ) ≤ ((2 : ℝ)^(n^4))^2 := by exact_mod_cast hell
    _ ≤ (Real.exp 1^(n^4))^2 := by gcongr
    _ = _ := by rw [pow_exp,pow_exp]; push_cast; ring_nf

/-- Specialized numeric bound matching the conclusion of `LocalQuad.prob_not_GoodH`. -/
theorem eventual_h (L : ℕ) (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop, ∀ ell : ℕ, ell ≤ 2^(2*n^4) →
      (2 * (n^13+1:ℕ) * (ell:ℝ)^3) * Real.exp (-(n^5:ℕ)/(8*(L:ℝ)))
        ≤ 1/(8*((n^13:ℕ):ℝ)) := by
  have h := eventual_poly_tail 4 (by decide) 2 (8*(L:ℝ)) (by norm_num) (by positivity) 2 1 0 1 3
  filter_upwards [h] with n hn ell he
  have he' : ell ≤ (2^(n^4))^2 := by rw [← pow_mul, Nat.mul_comm (n^4) 2]; exact he
  simpa using hn ell (prime_le_exp he')

end Erdos138.PureRows
