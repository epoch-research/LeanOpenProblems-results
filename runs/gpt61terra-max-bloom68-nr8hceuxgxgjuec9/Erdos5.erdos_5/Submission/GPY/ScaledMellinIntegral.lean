import Submission.GPY.RawEulerPolynomialBound
import Submission.GPY.PoleKernel

/-!
# Rescaling the exact GPY double Mellin integral

On the line `Re s = 1/log R`, the change of variables by `log R` turns the
actual local integral into a fixed vertical kernel times the scaled raw
Euler product.  This file proves the exact algebra and the two-dimensional
change of variables; it does not interchange a limit with the integral.
-/

open Complex Real Finset Filter Set MeasureTheory
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 5000000
namespace GPY.ScaledMellinIntegral
open GPY.EulerAbsolute GPY.EulerLimit GPY.VerticalKernel GPY.ScaledEulerPointwise
open GPY.RootDensity GPY.LocalScaling GPY.DivisorExpansion GPY.BVQuantitative
open GPY.Unweighted GPY.PoleKernel GPY.ModelIntegral

/-- The fixed rescaled vertical kernel. -/
noncomputable def unitKernel (m : ℕ) (t : ℝ) : ℂ :=
  kernel m 1 (Real.exp (-1)) t

/-- Rescaled raw-product integrand for pole degree `d`. -/
noncomputable def scaledIntegrand (d m : ℕ) (ν : ArithmeticFunction ℝ) (L t u : ℝ) : ℂ :=
  unitKernel m t * unitKernel m u *
    ((L : ℂ) ^ d * rawProduct ν (1 / L) (t / L) (u / L))

/-- Rescaling both real integration variables produces the expected square
Jacobian.  The Bochner integral scaling identity is valid even without an
integrability assumption. -/
theorem double_integral_scale (F : ℝ → ℝ → ℂ) (L : ℝ) (hL : 0 < L) :
    (∫ t : ℝ, ∫ u : ℝ, F (t / L) (u / L)) =
      (L : ℂ) ^ 2 * (∫ t : ℝ, ∫ u : ℝ, F t u) := by
  have hinner (t : ℝ) : (∫ u : ℝ, F t (u / L)) = (L : ℂ) * ∫ u : ℝ, F t u := by
    have h := Measure.integral_comp_mul_left (fun u : ℝ => F t u) (1 / L)
    have hrec : |(1 / L)⁻¹| = L := by
      rw [one_div, inv_inv, abs_of_pos hL]
    simpa only [one_div_mul_eq_div, hrec, Complex.real_smul, smul_eq_mul] using h
  simp_rw [hinner]
  rw [MeasureTheory.integral_const_mul]
  have houter := Measure.integral_comp_mul_left (fun t : ℝ => ∫ u : ℝ, F t u) (1 / L)
  have hrec : |(1 / L)⁻¹| = L := by rw [one_div, inv_inv, abs_of_pos hL]
  simp only [one_div_mul_eq_div, hrec, Complex.real_smul] at houter
  rw [houter]
  ring

/-- Rescaling a vertical logarithmic-weight kernel at `L = log R`. -/
theorem kernel_scale (R m : ℕ) (hR : 2 ≤ R) (t : ℝ) :
    kernel m (1 / Real.log (R : ℝ)) (1 / (R : ℝ)) (t / Real.log (R : ℝ)) =
      (Real.log (R : ℝ) : ℂ) ^ (m + 1) * unitKernel m t := by
  let L : ℝ := Real.log (R : ℝ)
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hx : (1 / (R : ℝ) : ℝ) = Real.exp (-L) := by
    dsimp [L]
    rw [Real.exp_neg, Real.exp_log hR0]
    ring
  have hbase1 : ((Real.exp (-L) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have hbase2 : ((Real.exp (-1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have hline : line (1 / L) (t / L) = line 1 t / (L : ℂ) := by
    simp only [line, Complex.ofReal_div, Complex.ofReal_one]
    ring
  have hexp : ((Real.exp (-L) : ℝ) : ℂ) ^ (-line (1 / L) (t / L)) =
      ((Real.exp (-1) : ℝ) : ℂ) ^ (-line 1 t) := by
    rw [Complex.cpow_def_of_ne_zero hbase1, Complex.cpow_def_of_ne_zero hbase2,
      ← Complex.ofReal_log (Real.exp_pos _).le, ← Complex.ofReal_log (Real.exp_pos _).le,
      Real.log_exp, Real.log_exp, hline]
    congr 1
    push_cast
    field_simp
  change kernel m (1 / L) (1 / (R : ℝ)) (t / L) = (L : ℂ) ^ (m + 1) * unitKernel m t
  rw [hx]
  unfold kernel unitKernel
  change ((Real.exp (-L) : ℝ) : ℂ) ^ (-line (1 / L) (t / L)) *
      (line (1 / L) (t / L))⁻¹ ^ (m + 1) =
    (L : ℂ) ^ (m + 1) *
      (((Real.exp (-1) : ℝ) : ℂ) ^ (-line 1 t) * (line 1 t)⁻¹ ^ (m + 1))
  rw [hexp, hline, inv_div, div_eq_mul_inv, mul_pow]
  ring

/-- Exact rescaling of the full double integral for any raw density and any
integer pole degree not exceeding twice the weight degree. -/
theorem infinite_integral_rescale (R m d : ℕ) (ν : ArithmeticFunction ℝ)
    (hR : 2 ≤ R) (hd : d ≤ 2 * m) :
    (∫ t : ℝ, ∫ u : ℝ,
      infiniteIntegrand R m (1 / Real.log (R : ℝ)) ν t u) /
        (Real.log (R : ℝ) : ℂ) ^ (2 * m - d) =
      ∫ t : ℝ, ∫ u : ℝ, scaledIntegrand d m ν (Real.log (R : ℝ)) t u := by
  let L : ℝ := Real.log (R : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  let F : ℝ → ℝ → ℂ := infiniteIntegrand R m (1 / L) ν
  have hscale := double_integral_scale F L hL
  have hpoint (t u : ℝ) : F (t / L) (u / L) =
      (L : ℂ) ^ (2 * (m + 1) - d) * scaledIntegrand d m ν L t u := by
    have hkd : d ≤ 2 * (m + 1) := by omega
    have hpow : (L : ℂ) ^ (2 * (m + 1) - d) * (L : ℂ) ^ d =
        (L : ℂ) ^ (2 * (m + 1)) := by rw [← pow_add, Nat.sub_add_cancel hkd]
    dsimp [F, infiniteIntegrand, scaledIntegrand]
    rw [kernel_scale R m hR t, kernel_scale R m hR u]
    have hpow' : (L : ℂ) ^ (2 * (m + 1) - d) * (L : ℂ) ^ d =
        (L : ℂ) ^ (m + 1) * (L : ℂ) ^ (m + 1) := by
      simpa only [show 2 * (m + 1) = (m + 1) + (m + 1) by omega, pow_add] using hpow
    calc
      _ = ((L : ℂ) ^ (m + 1) * (L : ℂ) ^ (m + 1)) *
          (unitKernel m t * unitKernel m u * rawProduct ν (1 / L) (t / L) (u / L)) := by ring
      _ = ((L : ℂ) ^ (2 * (m + 1) - d) * (L : ℂ) ^ d) *
          (unitKernel m t * unitKernel m u * rawProduct ν (1 / L) (t / L) (u / L)) := by rw [hpow']
      _ = _ := by ring
  have hInt : (∫ t : ℝ, ∫ u : ℝ, F (t / L) (u / L)) =
      (L : ℂ) ^ (2 * (m + 1) - d) *
        ∫ t : ℝ, ∫ u : ℝ, scaledIntegrand d m ν L t u := by
    simp_rw [hpoint, MeasureTheory.integral_const_mul]
  rw [hInt] at hscale
  have he : 2 * (m + 1) - d = 2 + (2 * m - d) := by omega
  rw [he, pow_add] at hscale
  have hL2 : (L : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ hL0
  have hscale' : (∫ t : ℝ, ∫ u : ℝ, F t u) =
      (L : ℂ) ^ (2 * m - d) *
        ∫ t : ℝ, ∫ u : ℝ, scaledIntegrand d m ν L t u := by
    apply (mul_left_cancel₀ hL2)
    simpa only [mul_assoc] using hscale.symm
  change (∫ t : ℝ, ∫ u : ℝ, F t u) / (L : ℂ) ^ (2 * m - d) = _
  rw [hscale']
  field_simp
  rfl


/-- The normalized unweighted local sum is exactly a scaled raw-product
integral on the fixed unit vertical line. -/
theorem pointMass_eq_scaled_integral (R k ell : ℕ) (S : Finset ℕ)
    (hR : 2 ≤ R) (hk : S.card = k) (hdeg : 0 < k + ell) :
    (pointMass R k ell S : ℂ) = mellinNorm ^ 2 *
      ∫ t : ℝ, ∫ u : ℝ, scaledIntegrand k (k + ell) (massDensity S)
        (Real.log (R : ℝ)) t u := by
  let L : ℝ := Real.log (R : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hmain := mass_eq_infinite_euler_integral R ell S (by omega) (by omega : 0 < S.card + ell)
    (1 / L) (by positivity)
  rw [hk] at hmain
  have hrescale := infinite_integral_rescale R (k + ell) k (massDensity S) hR (by omega)
  have hexp : 2 * (k + ell) - k = k + 2 * ell := by omega
  rw [hexp] at hrescale
  unfold pointMass
  simp only [Complex.ofReal_div, Complex.ofReal_pow]
  rw [hmain]
  change mellinNorm ^ 2 * (∫ t : ℝ, ∫ u : ℝ,
      infiniteIntegrand R (k + ell) (1 / L) (massDensity S) t u) / (L : ℂ) ^ (k + 2 * ell) = _
  rw [mul_div_assoc, hrescale]

/-- The prime-conditioned local sum normalized by its exact effective pole
degree has the same fixed-line integral representation. -/
theorem primeLocal_eq_scaled_integral (R k ell h : ℕ) (S : Finset ℕ)
    (hR : 2 ≤ R) (hk : S.card = k) (hdeg : 0 < k + ell) :
    ((primeLocalMain 1 R ell h S : ℂ) /
      (Real.log (R : ℝ) : ℂ) ^ (2 * (k + ell) - GPY.PrimeEulerAnalytic.degree S h)) =
      mellinNorm ^ 2 * ∫ t : ℝ, ∫ u : ℝ,
        scaledIntegrand (GPY.PrimeEulerAnalytic.degree S h) (k + ell)
          (primeDensity S h) (Real.log (R : ℝ)) t u := by
  let L : ℝ := Real.log (R : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hmain := prime_eq_infinite_euler_integral R ell h S (by omega) (by omega : 0 < S.card + ell)
    (1 / L) (by positivity)
  rw [hk] at hmain
  have hd : GPY.PrimeEulerAnalytic.degree S h ≤ 2 * (k + ell) := by
    have h := GPY.UniformEulerFactors.prime_degree_le_card S h
    omega
  have hrescale := infinite_integral_rescale R (k + ell) (GPY.PrimeEulerAnalytic.degree S h)
    (primeDensity S h) hR hd
  rw [hmain]
  change mellinNorm ^ 2 * (∫ t : ℝ, ∫ u : ℝ,
      infiniteIntegrand R (k + ell) (1 / L) (primeDensity S h) t u) /
        (L : ℂ) ^ (2 * (k + ell) - GPY.PrimeEulerAnalytic.degree S h) = _
  rw [mul_div_assoc, hrescale]

/-- Inserting an outside shift gives the mass degree and normalization. -/
theorem pointOutside_eq_scaled_integral (R k ell h : ℕ) (S : Finset ℕ)
    (hR : 2 ≤ R) (hk : S.card = k) (hdeg : 0 < k + ell) (hh : h ∉ S) :
    (pointOutside R k ell h S : ℂ) = mellinNorm ^ 2 *
      ∫ t : ℝ, ∫ u : ℝ, scaledIntegrand k (k + ell) (primeDensity S h)
        (Real.log (R : ℝ)) t u := by
  have hd := degree_outside S hh
  rw [hk] at hd
  have h := primeLocal_eq_scaled_integral R k ell h S hR hk hdeg
  rw [hd, show 2 * (k + ell) - k = k + 2 * ell by omega] at h
  unfold pointOutside
  simp only [Complex.ofReal_div, Complex.ofReal_pow]
  exact h

/-- Inserting an inside shift drops the pole degree by one and gives the
extra logarithm in the GPY prime main term. -/
theorem pointInside_eq_scaled_integral (R k ell h : ℕ) (S : Finset ℕ)
    (hR : 2 ≤ R) (hk : S.card = k) (hk0 : 0 < k) (hh : h ∈ S) :
    (pointInside R k ell h S : ℂ) = mellinNorm ^ 2 *
      ∫ t : ℝ, ∫ u : ℝ, scaledIntegrand (k - 1) (k + ell) (primeDensity S h)
        (Real.log (R : ℝ)) t u := by
  have hd := degree_inside S hh
  rw [hk] at hd
  have h := primeLocal_eq_scaled_integral R k ell h S hR hk (by omega)
  rw [hd, show 2 * (k + ell) - (k - 1) = k + 2 * ell + 1 by omega] at h
  unfold pointInside
  simp only [Complex.ofReal_div, Complex.ofReal_pow]
  exact h

#print axioms pointMass_eq_scaled_integral
#print axioms primeLocal_eq_scaled_integral
#print axioms pointOutside_eq_scaled_integral
#print axioms pointInside_eq_scaled_integral

#print axioms double_integral_scale
#print axioms kernel_scale
#print axioms infinite_integral_rescale
end GPY.ScaledMellinIntegral
