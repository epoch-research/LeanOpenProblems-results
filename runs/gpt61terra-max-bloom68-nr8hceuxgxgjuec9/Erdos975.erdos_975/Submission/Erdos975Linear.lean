import Submission.Spec

/-!
# The `f = X` case of Erdős 975

This independently proves the limit with constant `1` in the basic linear case,
without using either admitted theorem in the specification.
-/

open Filter Real Polynomial Finset
open scoped ArithmeticFunction.sigma Topology

namespace Erdos975Linear

/-- The summatory divisor count equals a sum of real floors. -/
theorem sum_X_floor (x : ℝ) :
    Erdos975.Erdos975Sum (X : ℤ[X]) x =
      ∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, (⌊x / (k : ℝ)⌋₊ : ℝ) := by
  calc
    _ = ∑ n ∈ Finset.Iic ⌊x⌋₊, ((σ 0) n : ℝ) := by
      simp [Erdos975.Erdos975Sum]
    _ = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ((σ 0) n : ℝ) := by
      symm
      apply Finset.sum_subset Finset.Ioc_subset_Iic_self
      intro n hn hn'
      have hn0 : n = 0 := by simp only [Finset.mem_Iic, Finset.mem_Ioc, not_and] at *; omega
      subst n
      simp
    _ = ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (σ 0) n : ℕ) : ℝ) := by simp
    _ = ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ⌊x⌋₊ / n : ℕ) : ℝ) := by
      rw [ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div]
    _ = ∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, (⌊x / (k : ℝ)⌋₊ : ℝ) := by
      simp [Nat.floor_div_natCast]

/-- A real cast of a harmonic number, indexed by `Ioc 0 N`. -/
theorem harmonic_eq_Ioc (N : ℕ) :
    ((harmonic N : ℚ) : ℝ) = ∑ k ∈ Finset.Ioc 0 N, (k : ℝ)⁻¹ := by
  rw [harmonic_eq_sum_Icc]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  congr 1

/-- The elementary `O(x)` estimate for the summatory divisor function. -/
theorem sum_X_harmonic_bounds (x : ℝ) (hx : 1 ≤ x) :
    x * ((harmonic ⌊x⌋₊ : ℚ) : ℝ) - x ≤ Erdos975.Erdos975Sum (X : ℤ[X]) x ∧
    Erdos975.Erdos975Sum (X : ℤ[X]) x ≤ x * ((harmonic ⌊x⌋₊ : ℚ) : ℝ) := by
  rw [sum_X_floor]
  have hsum : (∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, x / (k : ℝ)) =
      x * ((harmonic ⌊x⌋₊ : ℚ) : ℝ) := by
    rw [harmonic_eq_Ioc, Finset.mul_sum]
    simp [div_eq_mul_inv]
  have hlower : (∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, (x / (k : ℝ) - 1)) ≤
      ∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, (⌊x / (k : ℝ)⌋₊ : ℝ) := by
    apply Finset.sum_le_sum
    intro k hk
    have h := Nat.lt_floor_add_one (x / (k : ℝ))
    linarith
  have hupper : (∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, (⌊x / (k : ℝ)⌋₊ : ℝ)) ≤
      ∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, x / (k : ℝ) := by
    apply Finset.sum_le_sum
    intro k hk
    exact Nat.floor_le (div_nonneg (by linarith) (Nat.cast_nonneg k))
  have hN : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  rw [Finset.sum_sub_distrib] at hlower
  simp only [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one] at hlower
  rw [hsum] at hlower hupper
  exact ⟨by linarith, hupper⟩

/-- Explicit normalized bounds for `f = X`. -/
theorem sum_X_ratio_bounds (x : ℝ) (hx : 2 ≤ x) :
    1 - 1 / log x ≤ Erdos975.Erdos975Sum (X : ℤ[X]) x / (x * log x) ∧
    Erdos975.Erdos975Sum (X : ℤ[X]) x / (x * log x) ≤ 1 + 1 / log x := by
  have hxpos : 0 < x := by linarith
  have hlpos : 0 < log x := Real.log_pos (by linarith)
  have hden : 0 < x * log x := mul_pos hxpos hlpos
  have hs := sum_X_harmonic_bounds x (by linarith)
  have hh₁ := log_le_harmonic_floor x (by linarith)
  have hh₂ := harmonic_floor_le_one_add_log x (by linarith)
  have hl : x * log x - x ≤ Erdos975.Erdos975Sum (X : ℤ[X]) x := by
    have hm := mul_le_mul_of_nonneg_left hh₁ hxpos.le
    linarith [hs.1]
  have hu : Erdos975.Erdos975Sum (X : ℤ[X]) x ≤ x * log x + x := by
    have hm := mul_le_mul_of_nonneg_left hh₂ hxpos.le
    nlinarith [hs.2]
  have hleft : 1 - 1 / log x = (x * log x - x) / (x * log x) := by
    field_simp
  have hright : 1 + 1 / log x = (x * log x + x) / (x * log x) := by
    field_simp
  rw [hleft, hright]
  exact ⟨div_le_div_of_nonneg_right hl hden.le, div_le_div_of_nonneg_right hu hden.le⟩

/-- The desired limit is true for `X`, with the constant exactly `1`. -/
theorem tendsto_X :
    Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum (X : ℤ[X]) x / (x * log x)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun x : ℝ ↦ 1 / log x) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hl : Tendsto (fun x : ℝ ↦ 1 - 1 / log x) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub hinv)
  have hu : Tendsto (fun x : ℝ ↦ 1 + 1 / log x) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add hinv)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    exact (sum_X_ratio_bounds x hx).1
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    exact (sum_X_ratio_bounds x hx).2

/-- `X` satisfies all assumptions of the original theorem, non-vacuously. -/
theorem X_case :
    (X : ℤ[X]).natDegree ≠ 0 ∧ Irreducible (X : ℤ[X]) ∧
    (∀ᶠ n : ℤ in atTop, 1 ≤ (X : ℤ[X]).eval n) ∧
    ∃ c > (0 : ℝ), Tendsto (fun x ↦ Erdos975.Erdos975Sum (X : ℤ[X]) x /
      (x * log x)) atTop (𝓝 c) := by
  refine ⟨by simp, Polynomial.irreducible_X, ?_, 1, zero_lt_one, tendsto_X⟩
  filter_upwards [eventually_ge_atTop (1 : ℤ)] with n hn
  simpa using hn

#print axioms tendsto_X
#print axioms X_case

end Erdos975Linear
