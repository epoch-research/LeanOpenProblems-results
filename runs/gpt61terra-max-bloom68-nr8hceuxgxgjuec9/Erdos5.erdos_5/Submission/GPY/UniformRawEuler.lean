import Submission.GPY.UniformScaledEuler

/-!
# Uniform scaled raw Euler products on compact frequency boxes

This specializes the factorized uniform limits to the exact raw Euler
products appearing in the GPY double Mellin integral.  Uniformity includes
all fixed-size tuples and distinguished shifts in a logarithmic window.
The limit remains a compact-frequency statement: the integral tails are not
estimated here.
-/

open Complex Real Finset Filter
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 5000000
namespace GPY.UniformRawEuler
open GPY.UniformScaledEuler GPY.ScaledEulerPointwise GPY.EulerAbsolute GPY.EulerLimit
open GPY.EulerZeta GPY.RootDensity GPY.SingularConvergence

/-- A unit-real-part vertical line has norm at most `1 + |t|`. -/
theorem norm_unit_line_le (t : ℝ) : ‖line 1 t‖ ≤ 1 + |t| := by
  have h := norm_add_le (1 : ℂ) ((t : ℂ) * Complex.I)
  simpa only [line, Complex.ofReal_one, norm_one, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_I, mul_one] using h

/-- Exact factorization of the scaled mass raw product on unit lines. -/
theorem scaled_mass_raw_eq (S : Finset ℕ) (t u L : ℝ) (hL : 0 < L) :
    (L : ℂ) ^ S.card * rawProduct (massDensity S) (1 / L) (t / L) (u / L) =
      (∏' p : ℕ, GPY.MassEulerAnalytic.factor S p
        (scaled (line 1 t) L, scaled (line 1 u) L)) *
          scaledZetaRatio S.card (line 1 t) (line 1 u) L := by
  have hcl : 0 < 1 / L := by positivity
  rw [mass_rawProduct_eq_zeta S (1 / L) (t / L) (u / L) hcl]
  simp only [scaledZetaRatio, scaled_add, scaled_unit_line]
  ring_nf

/-- Exact factorization of the scaled prime-conditioned raw product. -/
theorem scaled_prime_raw_eq (S : Finset ℕ) (h : ℕ) (t u L : ℝ) (hL : 0 < L) :
    (L : ℂ) ^ GPY.PrimeEulerAnalytic.degree S h *
      rawProduct (primeDensity S h) (1 / L) (t / L) (u / L) =
      (∏' p : ℕ, GPY.PrimeEulerAnalytic.factor S h p
        (scaled (line 1 t) L, scaled (line 1 u) L)) *
          scaledZetaRatio (GPY.PrimeEulerAnalytic.degree S h) (line 1 t) (line 1 u) L := by
  have hcl : 0 < 1 / L := by positivity
  rw [prime_rawProduct_eq_zeta S h (1 / L) (t / L) (u / L) hcl]
  simp only [scaledZetaRatio, scaled_add, scaled_unit_line]
  ring_nf

/-- Uniform compact-frequency scaling limit of the actual mass raw product. -/
theorem mass_raw_uniform_on_box (k : ℕ) (A K : ℝ) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (H : ℕ) (S : Finset ℕ),
      (H : ℝ) ≤ A * L → S.card = k → S.sup id ≤ H →
      ∀ t u : ℝ, |t| ≤ K → |u| ≤ K →
        ‖(L : ℂ) ^ k * rawProduct (massDensity S) (1 / L) (t / L) (u / L) -
          (singularSeries S : ℂ) *
            ((line 1 t * line 1 u) / (line 1 t + line 1 u)) ^ k‖ ≤ ε := by
  let B : ℝ := 2 * (1 + K)
  have hB : 0 ≤ B := by dsimp [B]; linarith
  filter_upwards [eventually_gt_atTop 0, mass_factorized_uniform k A B hA hB ε hε]
    with L hL hbox H S hH hk hsup t u ht hu
  have hnorm : ‖line 1 t‖ + ‖line 1 u‖ ≤ B := by
    have h1 := norm_unit_line_le t
    have h2 := norm_unit_line_le u
    dsimp [B]
    linarith
  have h := hbox H S hH hk hsup (line 1 t) (line 1 u) (by simp [line]) (by simp [line]) hnorm
  have heq := scaled_mass_raw_eq S t u L hL
  rw [hk] at heq
  rw [← heq] at h
  exact h

/-- Uniform compact-frequency scaling limit of the actual prime-conditioned
raw product, with its exact effective degree. -/
theorem prime_raw_uniform_on_box (k : ℕ) (A K : ℝ) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (H : ℕ) (S : Finset ℕ) (h : ℕ),
      (H : ℝ) ≤ A * L → S.card = k → S.sup id ≤ H → h ≤ H →
      ∀ t u : ℝ, |t| ≤ K → |u| ≤ K →
        ‖(L : ℂ) ^ GPY.PrimeEulerAnalytic.degree S h *
            rawProduct (primeDensity S h) (1 / L) (t / L) (u / L) -
          (singularSeries (insert h S) : ℂ) *
            ((line 1 t * line 1 u) / (line 1 t + line 1 u)) ^
              GPY.PrimeEulerAnalytic.degree S h‖ ≤ ε := by
  let B : ℝ := 2 * (1 + K)
  have hB : 0 ≤ B := by dsimp [B]; linarith
  filter_upwards [eventually_gt_atTop 0, prime_factorized_uniform k A B hA hB ε hε]
    with L hL hbox H S h hH hk hsup hh t u ht hu
  have hnorm : ‖line 1 t‖ + ‖line 1 u‖ ≤ B := by
    have h1 := norm_unit_line_le t
    have h2 := norm_unit_line_le u
    dsimp [B]
    linarith
  have h' := hbox H S h hH hk hsup hh (line 1 t) (line 1 u) (by simp [line]) (by simp [line]) hnorm
  rw [← scaled_prime_raw_eq S h t u L hL] at h'
  exact h'

#print axioms norm_unit_line_le
#print axioms scaled_mass_raw_eq
#print axioms scaled_prime_raw_eq
#print axioms mass_raw_uniform_on_box
#print axioms prime_raw_uniform_on_box
end GPY.UniformRawEuler
