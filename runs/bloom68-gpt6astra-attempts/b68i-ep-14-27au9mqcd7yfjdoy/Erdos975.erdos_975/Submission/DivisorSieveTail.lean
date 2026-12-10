import Submission.DivisorSubpower

/-!
# Analytic parameters for the finite divisor sieve

The exponential weight makes the prefix coefficients summable. A logarithmic
cutoff and the elementary divisor subpower bound control the exceptional values.
-/

open Finset

namespace Erdos975.DivisorSieve

/-- A fixed tilt, depending only on the polynomial-growth exponent. -/
noncomputable def sieveTilt (K : ℕ) : ℝ := 8 * ((K : ℝ) + 1)

theorem sieveTilt_pos (K : ℕ) : 0 < sieveTilt K := by
  unfold sieveTilt
  positivity

/-- The prefix-band coefficients have a uniform finite total after tilting. -/
theorem exists_prefix_weight_bound (K : ℕ) :
    ∃ G : ℝ, 0 < G ∧ ∀ R : ℕ,
      (∑ r ∈ Ico 2 R, (2 : ℝ) ^ (K * (r + 1) + 1) *
        Real.exp (-sieveTilt K * r / 4)) ≤ G := by
  let z := Real.exp (-1 : ℝ)
  have hz0 : 0 ≤ z := (Real.exp_pos _).le
  have hz1 : z < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hs : Summable (fun r : ℕ => z ^ r) := summable_geometric_of_lt_one hz0 hz1
  let G := Real.exp ((K : ℝ) + 1) * (∑' r : ℕ, z ^ r) + 1
  refine ⟨G, by dsimp [G]; positivity, fun R => ?_⟩
  have hterm (r : ℕ) : (2 : ℝ) ^ (K * (r + 1) + 1) *
      Real.exp (-sieveTilt K * r / 4) ≤ Real.exp ((K : ℝ) + 1) * z ^ r := by
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hpow : (2 : ℝ) ^ (K * (r + 1) + 1) ≤
        Real.exp ((K : ℝ) * ((r : ℝ) + 1) + 1) := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ (K : ℝ) * ((r : ℝ) + 1) + 1 by positivity)
        (sub_nonneg.mpr hlog2)]
    calc
      _ ≤ Real.exp ((K : ℝ) * ((r : ℝ) + 1) + 1) *
          Real.exp (-sieveTilt K * r / 4) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ ≤ Real.exp ((K : ℝ) + 1) * z ^ r := by
        rw [← Real.exp_add]
        dsimp [z]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        dsimp [sieveTilt]
        nlinarith [Nat.cast_nonneg (α := ℝ) K, Nat.cast_nonneg (α := ℝ) r,
          mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (Nat.cast_nonneg (α := ℝ) r)]
  calc
    _ ≤ ∑ r ∈ Ico 2 R, Real.exp ((K : ℝ) + 1) * z ^ r := sum_le_sum fun r _ => hterm r
    _ = Real.exp ((K : ℝ) + 1) * ∑ r ∈ Ico 2 R, z ^ r := (mul_sum _ _ _).symm
    _ ≤ Real.exp ((K : ℝ) + 1) * ∑' r : ℕ, z ^ r :=
      mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun r _ => pow_nonneg hz0 r)) (Real.exp_pos _).le
    _ ≤ G := by dsimp [G]; linarith

/-- The floor cutoff lies in the Rankin range, and its loss is at most one. -/
theorem sieve_cutoff_bounds (A : ℝ) (hA : 0 < A) (L : ℝ) (hL : 24 * A ≤ L) :
    let R := ⌊L / (8 * A)⌋₊
    2 ≤ R ∧ (∀ r : ℕ, r ≤ R → 4 * A * (r : ℝ) ≤ L) ∧
      L / 64 - A * R / 4 ≤ A / 4 := by
  dsimp only
  have hL0 : 0 ≤ L := by linarith
  have hden : 0 < 8 * A := by positivity
  have hf := Nat.floor_le (div_nonneg hL0 hden.le)
  have hlo := Nat.lt_floor_add_one (L / (8 * A))
  have hfloor2 : 2 ≤ ⌊L / (8 * A)⌋₊ := by
    apply (Nat.le_floor_iff' (by decide : (2 : ℕ) ≠ 0)).mpr
    apply (le_div_iff₀ hden).mpr
    norm_num
    linarith
  have hupper : 8 * A * (⌊L / (8 * A)⌋₊ : ℝ) ≤ L := by
    have := (le_div_iff₀ hden).mp hf
    nlinarith
  have hlower : L < 8 * A * ((⌊L / (8 * A)⌋₊ : ℝ) + 1) := by
    have := (div_lt_iff₀ hden).mp hlo
    nlinarith
  refine ⟨hfloor2, ?_, ?_⟩
  · intro r hr
    have hr' : (r : ℝ) ≤ ⌊L / (8 * A)⌋₊ := by exact_mod_cast hr
    have := mul_le_mul_of_nonneg_left hr' hA.le
    nlinarith [Nat.cast_nonneg (α := ℝ) r]
  · nlinarith

/-- Uniform pointwise bound at the growth scale. Expressing the power through
`exp (log N / 64)` makes its cancellation with the smooth-tail decay explicit. -/
theorem exists_divisor_bound_at_scale (K : ℕ) (hK : 1 ≤ K) :
    ∃ D : ℝ, 0 < D ∧ ∀ N m : ℕ, 2 ≤ N → 0 < m → m ≤ N ^ K →
      (m.divisors.card : ℝ) ≤ D * Real.exp (Real.log N / 64) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  let ε : ℝ := 1 / (64 * (K : ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨D, hD, hbound⟩ := divisor_count_subpower ε hε
  refine ⟨D, hD, fun N m hN hm hmK => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmK' : (m : ℝ) ≤ (N : ℝ) ^ K := by exact_mod_cast hmK
  have hlog := Real.log_le_log hm0 hmK'
  rw [Real.log_pow] at hlog
  have hmul := mul_le_mul_of_nonneg_right hlog hε.le
  have hcancel : (K : ℝ) * Real.log N * ε = Real.log N / 64 := by
    dsimp [ε]
    field_simp
  calc
    _ ≤ D * (m : ℝ) ^ ε := hbound m
    _ = D * Real.exp (Real.log m * ε) := by rw [Real.rpow_def_of_pos hm0]
    _ ≤ D * Real.exp (Real.log N / 64) := by
      apply mul_le_mul_of_nonneg_left _ hD.le
      exact Real.exp_le_exp.mpr (hmul.trans_eq hcancel)

end Erdos975.DivisorSieve
