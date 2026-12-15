import Submission.GPY.PerronUniform

/-!
# Uniform finite-height Perron formula for character sums

The real part of the integration line is `1 + 1/logScale(N+1)` and the
cutoff is `N + 1/2`.  The constant is independent of the character, modulus,
cutoff, and height.  This is a rigorously controlled Perron starting line,
not a contour shift and not a Siegel--Walfisz bound.
-/

open Complex Real Set Filter MeasureTheory intervalIntegral Finset
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 8000000
namespace GPY.CharacterPerron
open GPY.PerronKernel GPY.ArithmeticPerron GPY.PerronError GPY.PerronHalf
open GPY.PerronUniform GPY.PrimePowersCharacters GPY.ScaleBounds

/-- Coefficients dominated by von Mangoldt have an absolutely convergent
Dirichlet series on any line to the right of `1`. -/
theorem summable_of_mangoldt_bound (f : ℕ → ℂ) (c : ℝ) (hc : 1 < c)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ Λ n) : LSeriesSummable f (c : ℂ) := by
  have hΛ := ArithmeticFunction.LSeriesSummable_vonMangoldt
    (s := (c : ℂ)) (by simpa using hc)
  rw [LSeriesSummable, ← summable_norm_iff] at hΛ ⊢
  apply hΛ.of_nonneg_of_le (fun n => norm_nonneg _)
  intro n
  apply LSeries.norm_term_le
  simpa only [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg] using hf n

/-- A uniform finite-height Perron formula for all coefficient sequences
bounded by von Mangoldt, at every natural cutoff and positive height. -/
theorem exists_uniform_arithmetic_perron :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℕ → ℂ) (N : ℕ) (H : ℝ),
      (∀ n : ℕ, ‖f n‖ ≤ Λ n) → 0 < H →
      ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ in (-H)..H,
          LSeries f (verticalLine (1 + (logScale (N + 1))⁻¹) t) *
            perronIntegrand (halfCutoff N) (1 + (logScale (N + 1))⁻¹) t) -
        ∑ n ∈ Finset.Icc 1 N, f n‖ ≤
      K * ((N + 1 : ℕ) : ℝ) * logScale (N + 1) ^ 2 / H := by
  obtain ⟨C, hC, hCbound⟩ := exists_uniform_half_error
  refine ⟨C / Real.pi, div_pos hC Real.pi_pos, ?_⟩
  intro f N H hf hH
  let L := logScale (N + 1)
  let c := 1 + L⁻¹
  have hL : 0 < L := by have := logScale_ge_one (N + 1); linarith
  have hc : 1 < c := by dsimp [c]; have := inv_pos.mpr hL; linarith
  have hsum := summable_of_mangoldt_bound f c hc hf
  have hP := norm_arithmetic_perron_sub_sum_le f (halfCutoff N) c H
    (halfCutoff_pos N) (by linarith) hH (halfCutoff_ne_nat N) hsum
  rw [floor_halfCutoff] at hP
  have hweight := hCbound f N hf
  have hfac : 0 ≤ (Real.pi * H)⁻¹ := inv_nonneg.mpr (mul_nonneg Real.pi_pos.le hH.le)
  calc
    _ ≤ (Real.pi * H)⁻¹ * (∑' n : ℕ, errorWeight f (halfCutoff N) c n) := hP
    _ ≤ (Real.pi * H)⁻¹ *
        (C * ((N + 1 : ℕ) : ℝ) * logScale (N + 1) ^ 2) :=
      mul_le_mul_of_nonneg_left hweight hfac
    _ = _ := by rw [mul_inv_rev]; ring

/-- The character twist is pointwise dominated by von Mangoldt. -/
theorem character_coeff_bound (q : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖χ (n : ZMod q) * (Λ n : ℂ)‖ ≤ Λ n := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hχ := χ.norm_le_one (n : ZMod q)
  have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
  nlinarith

/-- The absolutely convergent character series equals the logarithmic
L-function derivative on the shifted vertical line. -/
theorem character_series_eq_logderiv (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (c t : ℝ) (hc : 1 < c) :
    LSeries (fun n : ℕ => χ (n : ZMod q) * (Λ n : ℂ)) (verticalLine c t) =
      -deriv (DirichletCharacter.LFunction χ) (verticalLine c t) /
        DirichletCharacter.LFunction χ (verticalLine c t) := by
  have hs : 1 < (verticalLine c t).re := by simpa [verticalLine_re] using hc
  have h := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  rw [← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    ← DirichletCharacter.LFunction_eq_LSeries χ hs] at h
  exact h

/-- Uniform Perron formula with an explicit `O((N+1) log²(N+1) / H)`
truncation error for every Dirichlet-character von Mangoldt sum. -/
theorem exists_uniform_character_perron :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (N : ℕ) (H : ℝ), 0 < H →
      ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ in (-H)..H,
          (-deriv (DirichletCharacter.LFunction χ)
              (verticalLine (1 + (logScale (N + 1))⁻¹) t) /
            DirichletCharacter.LFunction χ
              (verticalLine (1 + (logScale (N + 1))⁻¹) t) *
            perronIntegrand (halfCutoff N) (1 + (logScale (N + 1))⁻¹) t)) -
        psiCharacterSum q N χ‖ ≤
      K * ((N + 1 : ℕ) : ℝ) * logScale (N + 1) ^ 2 / H := by
  obtain ⟨K, hK, hperron⟩ := exists_uniform_arithmetic_perron
  refine ⟨K, hK, ?_⟩
  intro q hq χ N H hH
  let f : ℕ → ℂ := fun n => χ (n : ZMod q) * (Λ n : ℂ)
  let c := 1 + (logScale (N + 1))⁻¹
  have hc : 1 < c := by
    have hL : 0 < logScale (N + 1) := by have := logScale_ge_one (N + 1); linarith
    dsimp [c]
    have := inv_pos.mpr hL
    linarith
  have h := hperron f N H (character_coeff_bound q χ) hH
  have hint : (∫ t : ℝ in (-H)..H,
      LSeries f (verticalLine c t) * perronIntegrand (halfCutoff N) c t) =
      ∫ t : ℝ in (-H)..H,
        (-deriv (DirichletCharacter.LFunction χ) (verticalLine c t) /
          DirichletCharacter.LFunction χ (verticalLine c t)) *
            perronIntegrand (halfCutoff N) c t := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [show LSeries f (verticalLine c t) = _ from character_series_eq_logderiv q χ c t hc]
  have hset : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hfinite : (∑ n ∈ Finset.Icc 1 N, f n) = psiCharacterSum q N χ := by
    rw [hset, psiCharacterSum]
    apply Finset.sum_congr rfl
    intro n hn
    dsimp [f]
    ring
  change ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    (∫ t : ℝ in (-H)..H, LSeries f (verticalLine c t) *
      perronIntegrand (halfCutoff N) c t) - (∑ n ∈ Finset.Icc 1 N, f n)‖ ≤ _ at h
  rw [hint, hfinite] at h
  exact h

#print axioms summable_of_mangoldt_bound
#print axioms exists_uniform_arithmetic_perron
#print axioms character_coeff_bound
#print axioms character_series_eq_logderiv
#print axioms exists_uniform_character_perron
end GPY.CharacterPerron
