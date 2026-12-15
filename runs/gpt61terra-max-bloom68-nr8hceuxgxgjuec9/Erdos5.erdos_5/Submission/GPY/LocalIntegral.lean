import Submission.GPY.GpyMellin
import Submission.GPY.LocalEuler
import Submission.GPY.FiniteIntegral

/-!
# Exact double Mellin integrals for the GPY local main terms

For any positive vertical line and positive GPY weight degree, the finite
mass and prime-conditioned lcm forms are exactly iterated integrals of the
corresponding finite Euler products.  The proof establishes absolute
integrability of each kernel and interchanges only finite sums.  No limit of
Euler products, contour shift, or uniform asymptotic estimate is claimed.
-/

open Complex Filter Set MeasureTheory Asymptotics Real Finset
open scoped Topology BigOperators ArithmeticFunction ArithmeticFunction.Moebius
set_option maxHeartbeats 4000000
namespace GPY.LocalIntegral
open GPY.MellinLog GPY.GpyMellin GPY.VerticalKernel GPY.FiniteIntegral
open GPY.LocalEuler GPY.SelbergBridge GPY.DivisorExpansion GPY.ErrorMultiplicity
open GPY.GenericDiagonal GPY.RootDensity GPY.Unweighted GPY.FullLocalDiagonal

/-- Separate the truncation scale from a divisor in the vertical kernel. -/
theorem kernel_nat_ratio (m : ℕ) (c t : ℝ) (R d : ℕ) :
    kernel m c ((d : ℝ) / (R : ℝ)) t =
      (R : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
      (d : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
        (((c : ℂ) + (t : ℂ) * Complex.I)⁻¹) ^ (m + 1) := by
  unfold kernel
  rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg R)]
  simp only [Complex.ofReal_natCast, Complex.cpow_neg, div_inv_eq_mul]
  ring

/-- The padded GPY coefficient equals a convergent vertical integral. -/
theorem paddedCoefficient_eq_integral (R ell : ℕ) (S : Finset ℕ) (d : ℕ)
    (hR : 0 < R) (hd : 0 < d) (hdeg : 0 < S.card + ell) (c : ℝ) (hc : 0 < c) :
    (paddedWeight R (gpyCoefficient R ell S) d : ℂ) =
      ((μ d : ℤ) : ℂ) * ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, kernel (S.card + ell) c ((d : ℝ) / (R : ℝ)) t := by
  classical
  by_cases hdR : d ≤ R
  · have hmem : d ∈ Finset.Icc 1 R := Finset.mem_Icc.mpr ⟨hd, hdR⟩
    rw [paddedWeight, if_pos hmem,
      gpyCoefficient_eq_mellinInv R ell S d hR hd hdR hdeg c hc,
      mellinInv_eq_integral]
    ring
  · have hgt : R < d := lt_of_not_ge hdR
    have hnmem : d ∉ Finset.Icc 1 R := by simp [hdR]
    have hzero : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ t : ℝ, kernel (S.card + ell) c ((d : ℝ) / (R : ℝ)) t) = 0 := by
      rw [← mellinInv_eq_integral]
      exact mellinInv_nat_ratio_gt _ hdeg c hc R d hR hgt
    rw [paddedWeight, if_neg hnmem]
    push_cast at hzero ⊢
    rw [mul_assoc, hzero, mul_zero]

/-- Termwise factorization of the finite kernel sum into Euler factors. -/
theorem kernel_sum_eq_euler (R m : ℕ) (c t u : ℝ) (W : ℕ) (hW : Squarefree W)
    (ν : ArithmeticFunction ℝ) (hν : ν.IsMultiplicative) :
    (∑ d ∈ W.divisors, ∑ e ∈ W.divisors,
      (((μ d : ℤ) : ℂ) * ((μ e : ℤ) : ℂ) * (ν (Nat.lcm d e) : ℂ)) *
        kernel m c ((d : ℝ) / (R : ℝ)) t * kernel m c ((e : ℝ) / (R : ℝ)) u) =
    ((R : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
      (R : ℂ) ^ ((c : ℂ) + (u : ℂ) * Complex.I) *
      (((c : ℂ) + (t : ℂ) * Complex.I)⁻¹) ^ (m + 1) *
      (((c : ℂ) + (u : ℂ) * Complex.I)⁻¹) ^ (m + 1)) *
    ∏ p ∈ W.primeFactors,
      (1 - (ν p : ℂ) * (p : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) -
        (ν p : ℂ) * (p : ℂ) ^ (-((c : ℂ) + (u : ℂ) * Complex.I)) +
        (ν p : ℂ) * (p : ℂ) ^ (-(((c : ℂ) + (t : ℂ) * Complex.I) +
          ((c : ℂ) + (u : ℂ) * Complex.I)))) := by
  rw [← finite_dirichlet_euler W hW ν hν]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro e he
  rw [kernel_nat_ratio, kernel_nat_ratio]
  ring

/-- Finite Euler integrand on two vertical lines. -/
noncomputable def finiteEulerIntegrand (R m : ℕ) (c : ℝ) (W : ℕ)
    (ν : ArithmeticFunction ℝ) (t u : ℝ) : ℂ :=
    ((R : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
      (R : ℂ) ^ ((c : ℂ) + (u : ℂ) * Complex.I) *
      (((c : ℂ) + (t : ℂ) * Complex.I)⁻¹) ^ (m + 1) *
      (((c : ℂ) + (u : ℂ) * Complex.I)⁻¹) ^ (m + 1)) *
    ∏ p ∈ W.primeFactors,
      (1 - (ν p : ℂ) * (p : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) -
        (ν p : ℂ) * (p : ℂ) ^ (-((c : ℂ) + (u : ℂ) * Complex.I)) +
        (ν p : ℂ) * (p : ℂ) ^ (-(((c : ℂ) + (t : ℂ) * Complex.I) +
          ((c : ℂ) + (u : ℂ) * Complex.I))))

/-- Exact double Mellin integral for the GPY lcm quadratic form over any
squarefree modulus, with a finite Euler product inside the integral. -/
theorem quadratic_eq_double_euler_integral_general (R ell : ℕ) (S : Finset ℕ)
    (hR : 0 < R) (hdeg : 0 < S.card + ell) (c : ℝ) (hc : 0 < c)
    (W : ℕ) (hW : Squarefree W) (ν : ArithmeticFunction ℝ) (hν : ν.IsMultiplicative) :
    (localQuadratic W ν (paddedWeight R (gpyCoefficient R ell S)) : ℂ) =
      (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2) *
        ∫ t : ℝ, ∫ u : ℝ,
          finiteEulerIntegrand R (S.card + ell) c W ν t u := by
  classical
  let D := W.divisors
  let A : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  let f : ℕ → ℝ → ℂ := fun d => kernel (S.card + ell) c ((d : ℝ) / (R : ℝ))
  let a : ℕ → ℕ → ℂ := fun d e => ((μ d : ℤ) : ℂ) * ((μ e : ℤ) : ℂ) *
    (ν (Nat.lcm d e) : ℂ)
  have hf : ∀ d ∈ D, Integrable (f d) := by
    intro d hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hratio : 0 < (d : ℝ) / (R : ℝ) := by
      apply div_pos <;> exact_mod_cast (by omega : 0 < _)
    exact kernel_integrable (S.card + ell) hdeg c _ hc hratio
  have hsums := double_finite D D f f a hf hf
  have hquadratic :
      (localQuadratic W ν (paddedWeight R (gpyCoefficient R ell S)) : ℂ) =
      A ^ 2 * ∑ d ∈ D, ∑ e ∈ D, a d e * (∫ t : ℝ, f d t) * (∫ u : ℝ, f e u) := by
    unfold localQuadratic
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hepos : 0 < e := Nat.pos_of_mem_divisors he
    rw [paddedCoefficient_eq_integral R ell S d hR hdpos hdeg c hc,
      paddedCoefficient_eq_integral R ell S e hR hepos hdeg c hc]
    dsimp [A, a, f]
    ring
  calc
    _ = A ^ 2 * ∑ d ∈ D, ∑ e ∈ D, a d e * (∫ t : ℝ, f d t) * (∫ u : ℝ, f e u) :=
      hquadratic
    _ = A ^ 2 * ∫ t : ℝ, ∫ u : ℝ, ∑ d ∈ D, ∑ e ∈ D, a d e * f d t * f e u := by
      rw [hsums]
    _ = _ := by
      congr 1
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with t
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with u
      exact kernel_sum_eq_euler R (S.card + ell) c t u W hW ν hν

/-- Specialization to the sieve primorial at the truncation level. -/
theorem quadratic_eq_double_euler_integral (R ell : ℕ) (S : Finset ℕ)
    (hR : 0 < R) (hdeg : 0 < S.card + ell) (c : ℝ) (hc : 0 < c)
    (ν : ArithmeticFunction ℝ) (hν : ν.IsMultiplicative) :
    (localQuadratic (primorial R) ν (paddedWeight R (gpyCoefficient R ell S)) : ℂ) =
      (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2) *
        ∫ t : ℝ, ∫ u : ℝ,
          finiteEulerIntegrand R (S.card + ell) c (primorial R) ν t u :=
  quadratic_eq_double_euler_integral_general R ell S hR hdeg c hc
    (primorial R) (squarefree_primorial R) ν hν

/-- Exact mass local main term as a finite Euler-product double integral. -/
theorem mass_eq_double_euler_integral (R ell : ℕ) (S : Finset ℕ)
    (hR : 0 < R) (hdeg : 0 < S.card + ell) (c : ℝ) (hc : 0 < c) :
    (unweightedMain 1 R S (gpyCoefficient R ell S) : ℂ) =
      (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2) *
        ∫ t : ℝ, ∫ u : ℝ,
          finiteEulerIntegrand R (S.card + ell) c (primorial R) (massDensity S) t u := by
  have hq : unweightedMain 1 R S (gpyCoefficient R ell S) =
      localQuadratic (primorial R) (massDensity S) (paddedWeight R (gpyCoefficient R ell S)) := by
    rw [unweightedMain_eq_primorial R S _ (gpyCoefficient_squarefree_support R ell S)]
    rfl
  rw [hq]
  exact quadratic_eq_double_euler_integral R ell S hR hdeg c hc (massDensity S)
    (massDensity_multiplicative S)

/-- Exact prime-conditioned local main term as the analogous finite
Euler-product double integral, for inside and outside shifts alike. -/
theorem prime_eq_double_euler_integral (R ell h : ℕ) (S : Finset ℕ)
    (hR : 0 < R) (hdeg : 0 < S.card + ell) (c : ℝ) (hc : 0 < c) :
    (GPY.BVQuantitative.primeLocalMain 1 R ell h S : ℂ) =
      (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2) *
        ∫ t : ℝ, ∫ u : ℝ,
          finiteEulerIntegrand R (S.card + ell) c (primorial R) (primeDensity S h) t u := by
  change (GPY.FinitePrimePositive.primeLocalForm R h S (gpyCoefficient R ell S) : ℂ) = _
  rw [primeLocalForm_eq_primorial R h S _ (gpyCoefficient_squarefree_support R ell S)]
  exact quadratic_eq_double_euler_integral R ell S hR hdeg c hc (primeDensity S h)
    (primeDensity_multiplicative S h)

#print axioms kernel_nat_ratio
#print axioms paddedCoefficient_eq_integral
#print axioms kernel_sum_eq_euler
#print axioms quadratic_eq_double_euler_integral
#print axioms mass_eq_double_euler_integral
#print axioms prime_eq_double_euler_integral
end GPY.LocalIntegral
