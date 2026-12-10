import Submission.CubeReduction

/-!
# A sufficient uniform-moment criterion

This file proves only a conditional implication. The uniform moment hypothesis
below has NOT been established for the cube representation count. In particular,
this file does not settle Erdős Problem 829.
-/

open Asymptotics Filter

namespace CubeMomentCriterion

/-- Uniform control of all positive integer moments at the indicated coefficient
scale implies a fixed logarithmic-power bound. The constants must be independent
of both `n` and the moment order `k`. -/
theorem isBigO_log_pow_of_uniform_moments
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (A : ℝ) (hA : 0 ≤ A) (B : ℕ)
    (hm : ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ, 1 ≤ k →
      f n ^ k ≤ A ^ k * (k : ℝ) ^ (B * k) * (n : ℝ)) :
    f =O[atTop] (fun n : ℕ => (Real.log n) ^ B) := by
  apply IsBigO.of_bound (A * Real.exp 1 * (2 : ℝ) ^ B)
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have he : Real.exp 1 ≤ (n : ℝ) := by
    have he' := Real.exp_one_lt_d9
    linarith
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  have hlog0 : 0 ≤ Real.log (n : ℝ) := by linarith
  let k : ℕ := ⌊Real.log (n : ℝ)⌋₊ + 1
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hk0 : k ≠ 0 := by omega
  have hlogk : Real.log (n : ℝ) ≤ (k : ℝ) := by
    have h := Nat.lt_floor_add_one (Real.log (n : ℝ))
    simpa only [k, Nat.cast_add, Nat.cast_one] using h.le
  have hklog : (k : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have h := Nat.floor_le hlog0
    dsimp [k]
    push_cast
    linarith
  have hnexp : (n : ℝ) ≤ (Real.exp 1) ^ k := by
    calc
      (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hnpos).symm
      _ ≤ Real.exp (k : ℝ) := Real.exp_le_exp.mpr hlogk
      _ = (Real.exp 1) ^ k := by rw [← Real.exp_nat_mul, mul_one]
  have hpow : f n ^ k ≤ (A * (k : ℝ) ^ B * Real.exp 1) ^ k := by
    calc
      f n ^ k ≤ A ^ k * (k : ℝ) ^ (B * k) * (n : ℝ) :=
        hm n (by omega) k hk
      _ ≤ A ^ k * (k : ℝ) ^ (B * k) * (Real.exp 1) ^ k :=
        mul_le_mul_of_nonneg_left hnexp (by positivity)
      _ = (A * (k : ℝ) ^ B * Real.exp 1) ^ k := by
        simp only [mul_pow, ← pow_mul]
  have hroot : f n ≤ A * (k : ℝ) ^ B * Real.exp 1 :=
    (pow_le_pow_iff_left₀ (hf n) (by positivity) hk0).mp hpow
  have hbound : f n ≤ (A * Real.exp 1 * (2 : ℝ) ^ B) *
      (Real.log (n : ℝ)) ^ B := by
    calc
      f n ≤ A * (k : ℝ) ^ B * Real.exp 1 := hroot
      _ ≤ A * (2 * Real.log (n : ℝ)) ^ B * Real.exp 1 := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos 1).le
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg k) hklog B) hA
      _ = (A * Real.exp 1 * (2 : ℝ) ^ B) * (Real.log (n : ℝ)) ^ B := by
        rw [mul_pow]
        ring
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hf n),
    abs_of_nonneg (pow_nonneg hlog0 B)] using hbound

/-- Specialization to the ordered nonnegative cube representation count. The
moment estimate remains an explicit hypothesis, not an unconditional result. -/
theorem R_isBigO_log_pow_of_uniform_moments
    (A : ℝ) (hA : 0 ≤ A) (B : ℕ)
    (hm : ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ, 1 ≤ k →
      (CubeReduction.R n : ℝ) ^ k ≤
        A ^ k * (k : ℝ) ^ (B * k) * (n : ℝ)) :
    (fun n : ℕ => (CubeReduction.R n : ℝ)) =O[atTop]
      (fun n : ℕ => (Real.log n) ^ B) := by
  exact isBigO_log_pow_of_uniform_moments
    (fun n => (CubeReduction.R n : ℝ)) (fun _ => by positivity) A hA B hm

#print axioms isBigO_log_pow_of_uniform_moments
#print axioms R_isBigO_log_pow_of_uniform_moments

end CubeMomentCriterion
