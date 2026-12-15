import Submission.Erdos975QuadraticCharacterMean

/-!
# A positive linear mean for roots of `X²+1`

We combine the elementary character-divisor mean with the absolutely
summable, positive square-supported Möbius correction.  This file is
independent of `Submission.Spec` and does not assume either admitted
specification declaration.
-/

open Polynomial Filter Finset Topology Nat
open scoped ArithmeticFunction.zeta
namespace Erdos975QuadraticArithmetic

open Erdos975SourceAudit

/-- The alternating-sum squeeze gives a uniform bound, also at `N = 0`. -/
lemma characterDivisorSum_div_bounds (N : ℕ) :
    0 ≤ characterDivisorSum N / (N : ℝ) ∧ characterDivisorSum N / (N : ℝ) ≤ 1 := by
  have hl := (floorWeight_antitone N).alternating_series_le_tendsto
    (floorWeight_alternating_limit N) 0
  have hu := (floorWeight_antitone N).tendsto_le_alternating_series
    (floorWeight_alternating_limit N) 0
  constructor
  · simpa using hl
  · have hu' : characterDivisorSum N / (N : ℝ) ≤ (N : ℝ) / (N : ℝ) := by
      simpa [floorWeight] using hu
    exact hu'.trans (div_self_le_one _)

lemma characterDivisorSum_bounds (N : ℕ) :
    0 ≤ characterDivisorSum N ∧ characterDivisorSum N ≤ N := by
  by_cases hN : N = 0
  · subst N
    simp [characterDivisorSum]
  · have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hb := characterDivisorSum_div_bounds N
    constructor
    · have hh := mul_nonneg hb.1 hNr.le
      simpa [div_mul_cancel₀ _ hNr.ne'] using hh
    · exact (div_le_one hNr).mp hb.2

/-- The normalized summatory function with a real cutoff. -/
noncomputable def characterDivisorRatio (t : ℝ) : ℝ :=
  characterDivisorSum ⌊t⌋₊ / t

lemma characterDivisorRatio_tendsto :
    Tendsto characterDivisorRatio atTop (𝓝 (Real.pi / 4)) := by
  have h₁ := characterDivisor_mean.comp (tendsto_nat_floor_atTop (α := ℝ))
  have h₂ := tendsto_nat_floor_div_atTop (R := ℝ)
  have h : Tendsto (fun t : ℝ ↦
      (characterDivisorSum ⌊t⌋₊ / (⌊t⌋₊ : ℝ)) * ((⌊t⌋₊ : ℝ) / t))
      atTop (𝓝 (Real.pi / 4)) := by simpa using h₁.mul h₂
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have hn : (⌊t⌋₊ : ℝ) ≠ 0 := by
    have hfloor : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
    exact Nat.cast_ne_zero.mpr (by omega)
  dsimp [characterDivisorRatio]
  field_simp

lemma characterDivisorRatio_bounded (t : ℝ) (ht : 1 ≤ t) :
    ‖characterDivisorRatio t‖ ≤ 1 := by
  have hN := characterDivisorSum_bounds ⌊t⌋₊
  have hf := Nat.floor_le (show 0 ≤ t by linarith)
  have htpos : 0 < t := by linarith
  have hnonneg : 0 ≤ characterDivisorRatio t := div_nonneg hN.1 htpos.le
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact (div_le_one htpos).2 (hN.2.trans hf)

/-- An absolutely summable convolution weight transfers the character-divisor
mean.  This is Tannery's theorem together with a finite divisor rearrangement. -/
theorem characterDivisor_convolution_mean (h : ArithmeticFunction ℝ)
    (habs : Summable (fun n : ℕ ↦ ‖h n / (n : ℝ)‖)) :
    Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.Ioc 0 N, (h * characterDivisorCoeff) n) / (N : ℝ)) atTop
      (𝓝 ((∑' n : ℕ, h n / (n : ℝ)) * (Real.pi / 4))) := by
  have htransfer := transferSum_tendsto (fun n : ℕ ↦ h n / (n : ℝ))
    characterDivisorRatio (Real.pi / 4) 1 (by simp) habs
    characterDivisorRatio_tendsto (by norm_num) characterDivisorRatio_bounded
  have ht := htransfer.comp tendsto_natCast_atTop_atTop
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Function.comp_apply, transferSum, Nat.floor_natCast]
  rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_Ioc.mp hn).1.ne'
  unfold characterDivisorRatio characterDivisorSum
  rw [Nat.floor_div_natCast, Nat.floor_natCast]
  field_simp

/-- A concrete positive constant for the quadratic root mean. -/
noncomputable def quadraticRootMean : ℝ :=
  (∑' n : ℕ, squareMoebius n / (n : ℝ)) * (Real.pi / 4)

lemma quadraticRootMean_pos : 0 < quadraticRootMean := by
  exact mul_pos squareMoebius_weight_positive (div_pos Real.pi_pos (by norm_num))

/-- The ordinary mean of the numbers of roots of `x² + 1 ≡ 0 (mod q)`. -/
theorem quadraticRoot_mean :
    Tendsto (fun N : ℕ ↦
      (∑ q ∈ Finset.Icc 1 N, polynomialRootCoeff (X ^ 2 + 1 : ℤ[X]) q) / (N : ℝ))
      atTop (𝓝 quadraticRootMean) := by
  have h := characterDivisor_convolution_mean squareMoebius squareMoebius_weight_summable
  have hset (N : ℕ) : Finset.Ioc 0 N = Finset.Icc 1 N := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  unfold characterDivisorCoeff at h
  rw [← rootCoeff_eq_squareMoebius_mul_chi4_zeta] at h
  simpa only [hset, quadraticRootMean] using h

/-- Existential version matching the requested positive root mean. -/
theorem exists_positive_quadraticRoot_mean :
    ∃ C > (0 : ℝ), Tendsto (fun N : ℕ ↦
      (∑ q ∈ Finset.Icc 1 N, polynomialRootCoeff (X ^ 2 + 1 : ℤ[X]) q) / (N : ℝ))
      atTop (𝓝 C) :=
  ⟨quadraticRootMean, quadraticRootMean_pos, quadraticRoot_mean⟩

#print axioms quadraticRoot_mean
#print axioms exists_positive_quadraticRoot_mean
end Erdos975QuadraticArithmetic
