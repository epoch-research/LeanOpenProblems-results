import Submission.GPY.GenericDiagonal
import Submission.GPY.FinitePrimePositive

/-!
# Division-free Selberg diagonalization of both GPY local forms

The actual unweighted and prime-weighted GPY lcm sums admit explicit finite
Selberg diagonals for every tuple and shift.  Local densities zero or one,
including inadmissible configurations, are permitted.  The coefficients are
only required to be supported on squarefree integers; this includes the
original Möbius GPY coefficients.

These are exact finite identities.  Estimating their diagonals uniformly and
obtaining the GPY singular-series asymptotics remains a separate task.
-/

open Finset
open scoped BigOperators

namespace GPY.FullLocalDiagonal

open GPY.Detector GPY.DivisorExpansion GPY.Progressions GPY.BVQuantitative
open GPY.RootDensity GPY.Unweighted GPY.SelbergBridge GPY.ErrorMultiplicity
open GPY.FinitePrimePositive GPY.GenericDiagonal

/-- The prime local form over the short divisor range equals the quadratic
form over all divisors of the sieve primorial. -/
theorem primeLocalForm_eq_primorial (R h : ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (hsupp : ∀ d, ¬ Squarefree d → w d = 0) :
    primeLocalForm R h S w =
      localQuadratic (primorial R) (primeDensity S h) (paddedWeight R w) := by
  classical
  let D := Finset.Icc 1 R
  let E := (primorial R).divisors
  have hraw : primeLocalForm R h S w =
      ∑ d ∈ D, w d * ∑ e ∈ D, w e * primeDensity S h (Nat.lcm d e) := by
    unfold primeLocalForm
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    simp only [rootMain, primeDensity_apply, Nat.cast_one, one_div, div_eq_mul_inv]
    ring
  have hinner : ∀ d, (∑ e ∈ D, w e * primeDensity S h (Nat.lcm d e)) =
      ∑ e ∈ E, paddedWeight R w e * primeDensity S h (Nat.lcm d e) := by
    intro d
    exact sum_eq_primorial_divisors R w (fun e => primeDensity S h (Nat.lcm d e)) hsupp
  rw [hraw]
  simp_rw [hinner]
  rw [sum_eq_primorial_divisors R w
    (fun d => ∑ e ∈ E, paddedWeight R w e * primeDensity S h (Nat.lcm d e)) hsupp]
  unfold localQuadratic
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  ring

/-- Full finite diagonalization of the unweighted local form, without an
admissibility assumption. -/
theorem unweightedMain_eq_full_diagonal (R : ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (hsupp : ∀ d, ¬ Squarefree d → w d = 0) :
    unweightedMain 1 R S w =
      localDiagonal (primorial R) (massDensity S) (paddedWeight R w) := by
  rw [unweightedMain_eq_primorial R S w hsupp]
  change localQuadratic (primorial R) (massDensity S) (paddedWeight R w) = _
  apply quadratic_eq_diagonal (primorial R) (squarefree_primorial R)
    (massDensity S) (massDensity_multiplicative S)
  intro p hp hd
  exact ⟨massDensity_nonneg S p, massDensity_le_one S p⟩

/-- Full finite diagonalization of the reduced prime local form, including
inside and outside shifts, zero factors, and inadmissible tuples. -/
theorem primeLocalForm_eq_full_diagonal (R h : ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (hsupp : ∀ d, ¬ Squarefree d → w d = 0) :
    primeLocalForm R h S w =
      localDiagonal (primorial R) (primeDensity S h) (paddedWeight R w) := by
  rw [primeLocalForm_eq_primorial R h S w hsupp]
  apply quadratic_eq_diagonal (primorial R) (squarefree_primorial R)
    (primeDensity S h) (primeDensity_multiplicative S h)
  intro p hp hd
  exact ⟨primeDensity_nonneg S h p, primeDensity_le_one S h p⟩

/-- Specialization to the original GPY unweighted coefficients. -/
theorem gpy_mass_eq_full_diagonal (R ell : ℕ) (S : Finset ℕ) :
    unweightedMain 1 R S (gpyCoefficient R ell S) =
      localDiagonal (primorial R) (massDensity S)
        (paddedWeight R (gpyCoefficient R ell S)) :=
  unweightedMain_eq_full_diagonal R S _ (gpyCoefficient_squarefree_support R ell S)

/-- Specialization to the original GPY prime-weighted coefficients. -/
theorem gpy_prime_eq_full_diagonal (R ell h : ℕ) (S : Finset ℕ) :
    primeLocalMain 1 R ell h S =
      localDiagonal (primorial R) (primeDensity S h)
        (paddedWeight R (gpyCoefficient R ell S)) :=
  primeLocalForm_eq_full_diagonal R h S _ (gpyCoefficient_squarefree_support R ell S)

#print axioms primeLocalForm_eq_primorial
#print axioms unweightedMain_eq_full_diagonal
#print axioms primeLocalForm_eq_full_diagonal
#print axioms gpy_mass_eq_full_diagonal
#print axioms gpy_prime_eq_full_diagonal

end GPY.FullLocalDiagonal
