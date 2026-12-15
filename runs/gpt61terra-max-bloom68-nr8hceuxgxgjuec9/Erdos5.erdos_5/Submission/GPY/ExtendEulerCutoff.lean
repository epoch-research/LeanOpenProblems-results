import Submission.GPY.LocalIntegral

/-!
# Enlarging the finite Euler-product cutoff

The GPY coefficients vanish past the divisor cutoff `R`.  Hence the finite
local quadratic form is unchanged if its squarefree primorial modulus is
increased to `M ≥ R`.  Combining this with the exact finite double Mellin
integral gives mass and prime-conditioned formulas with the larger Euler
cutoff.  No infinite-product interchange or asymptotic estimate is asserted.
-/

open Complex Filter Set MeasureTheory Asymptotics Real Finset
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 4000000
namespace GPY.ExtendEulerCutoff
open GPY.LocalIntegral GPY.SelbergBridge GPY.GenericDiagonal GPY.DivisorExpansion
open GPY.ErrorMultiplicity GPY.Unweighted GPY.RootDensity GPY.FullLocalDiagonal

/-- Primorial divisor sets are nested with their prime cutoff. -/
theorem primorial_divisors_mono {R M : ℕ} (hRM : R ≤ M) :
    (primorial R).divisors ⊆ (primorial M).divisors := by
  intro d hd
  apply Nat.mem_divisors.mpr
  exact ⟨(Nat.dvd_of_mem_divisors hd).trans (primorial_dvd_primorial hRM), (primorial_pos M).ne'⟩

/-- Extra divisors of a larger primorial have zero padded GPY weight. -/
theorem paddedWeight_eq_zero_of_outside {R M d : ℕ} (_hRM : R ≤ M)
    (hd : d ∈ (primorial M).divisors) (hn : d ∉ (primorial R).divisors) (w : ℕ → ℝ) :
    paddedWeight R w d = 0 := by
  have hsq : Squarefree d := (squarefree_primorial M).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
  have hnot : d ∉ Finset.Icc 1 R := by
    intro hm
    exact hn (mem_primorial_divisors_of_squarefree hm hsq)
  simp [paddedWeight, hnot]

/-- Increasing the primorial leaves any padded local quadratic form unchanged. -/
theorem quadratic_primorial_extend (R M : ℕ) (hRM : R ≤ M)
    (ν : ArithmeticFunction ℝ) (w : ℕ → ℝ) :
    localQuadratic (primorial R) ν (paddedWeight R w) =
      localQuadratic (primorial M) ν (paddedWeight R w) := by
  classical
  let D := (primorial R).divisors
  let E := (primorial M).divisors
  have hsub : D ⊆ E := primorial_divisors_mono hRM
  have hpad : ∀ d ∈ E, d ∉ D → paddedWeight R w d = 0 := by
    intro d hd hn
    exact paddedWeight_eq_zero_of_outside hRM hd hn w
  unfold localQuadratic
  calc
    _ = ∑ d ∈ D, ∑ e ∈ E,
        paddedWeight R w d * paddedWeight R w e * ν (Nat.lcm d e) := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_subset hsub
      intro e he hn
      rw [hpad e he hn]
      ring
    _ = _ := by
      apply Finset.sum_subset hsub
      intro d hd hn
      simp [hpad d hd hn]

/-- Exact mass integral with any primorial cutoff at least `R`. -/
theorem mass_eq_double_euler_integral_extended (R M ell : ℕ) (S : Finset ℕ)
    (hR : 0 < R) (hRM : R ≤ M) (hdeg : 0 < S.card + ell) (c : ℝ) (hc : 0 < c) :
    (unweightedMain 1 R S (gpyCoefficient R ell S) : ℂ) =
      (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2) *
        ∫ t : ℝ, ∫ u : ℝ,
          finiteEulerIntegrand R (S.card + ell) c (primorial M) (massDensity S) t u := by
  have hq : unweightedMain 1 R S (gpyCoefficient R ell S) =
      localQuadratic (primorial R) (massDensity S) (paddedWeight R (gpyCoefficient R ell S)) := by
    rw [unweightedMain_eq_primorial R S _ (gpyCoefficient_squarefree_support R ell S)]
    rfl
  rw [hq, quadratic_primorial_extend R M hRM]
  exact quadratic_eq_double_euler_integral_general R ell S hR hdeg c hc
    (primorial M) (squarefree_primorial M) (massDensity S) (massDensity_multiplicative S)

/-- Exact prime-conditioned integral with any primorial cutoff at least `R`. -/
theorem prime_eq_double_euler_integral_extended (R M ell h : ℕ) (S : Finset ℕ)
    (hR : 0 < R) (hRM : R ≤ M) (hdeg : 0 < S.card + ell) (c : ℝ) (hc : 0 < c) :
    (GPY.BVQuantitative.primeLocalMain 1 R ell h S : ℂ) =
      (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2) *
        ∫ t : ℝ, ∫ u : ℝ,
          finiteEulerIntegrand R (S.card + ell) c (primorial M) (primeDensity S h) t u := by
  change (GPY.FinitePrimePositive.primeLocalForm R h S (gpyCoefficient R ell S) : ℂ) = _
  rw [primeLocalForm_eq_primorial R h S _ (gpyCoefficient_squarefree_support R ell S),
    quadratic_primorial_extend R M hRM]
  exact quadratic_eq_double_euler_integral_general R ell S hR hdeg c hc
    (primorial M) (squarefree_primorial M) (primeDensity S h) (primeDensity_multiplicative S h)

#print axioms primorial_divisors_mono
#print axioms quadratic_primorial_extend
#print axioms mass_eq_double_euler_integral_extended
#print axioms prime_eq_double_euler_integral_extended
end GPY.ExtendEulerCutoff
