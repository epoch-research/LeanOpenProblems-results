import Submission.Erdos975RootMeanConsequences
import Submission.Erdos975QuadraticTransferLimit
import Submission.Erdos975DegreeOne

/-!
# Degree at most two: the specification via the positive root mean

The existing quadratic hyperbola transfer was conditional on a positive root
mean.  The general theorem established in `Erdos975RootPositiveMean` removes
that condition for irreducible quadratics.  Together with the existing
independent linear case, this proves the degree-at-most-two specialization
of the specification.

This module imports the specification transitively for the definition of
`Erdos975Sum`; the proofs do not use either admitted specification theorem.
It makes no claim about the divisor asymptotic for degree at least three.
-/

open Polynomial Filter Finset Topology
namespace Erdos975LowDegreeFromRoots

open Erdos975SourceAudit Erdos975RootPositiveMean

/-- For an irreducible quadratic, the root mean and the exact specification
sum have limits `C` and `2*C` respectively, with `C > 0`. -/
theorem degree_two_asymptotic_with_root_mean (f : ℤ[X])
    (hdeg : f.natDegree = 2) (hirr : Irreducible f)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ C > (0 : ℝ),
      Tendsto (fun N : ℕ ↦ (∑ q ∈ Ioc 0 N, polynomialRootCoeff f q) / (N : ℝ))
        atTop (𝓝 C) ∧
      Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum f x / (x * Real.log x))
        atTop (𝓝 (2 * C)) := by
  obtain ⟨C, hC, hmean⟩ := rootCoeff_positive_mean_of_irreducible f (by omega) hirr
  have hmean' : Tendsto (fun N : ℕ ↦
      (∑ q ≤ N, polynomialRootCoeff f q) / (N : ℝ)) atTop (𝓝 C) := by
    simpa only [Erdos975QuadraticTransferLimit.root_sum_Iic_eq_Ioc,
      Erdos975QuadraticTransferCounting.rhoSum] using hmean
  exact ⟨C, hC, hmean,
    Erdos975QuadraticTransferLimit.erdos975_degree_two_of_root_mean f hdeg hpos C hmean'⟩

/-- Unconditional degree-two specialization of the specification. -/
theorem erdos_975_degree_two (f : ℤ[X]) (hdeg : f.natDegree = 2)
    (hirr : Irreducible f) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ c > (0 : ℝ), Tendsto (fun x : ℝ ↦
      Erdos975.Erdos975Sum f x / (x * Real.log x)) atTop (𝓝 c) := by
  obtain ⟨C, hC, _, hdiv⟩ := degree_two_asymptotic_with_root_mean f hdeg hirr hpos
  exact ⟨2 * C, mul_pos (by norm_num) hC, hdiv⟩

/-- Combining the independently proved linear case and the quadratic case
settles the specification under the additional hypothesis `natDegree ≤ 2`. -/
theorem erdos_975_degree_le_two (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hdeg : f.natDegree ≤ 2) (hirr : Irreducible f)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ c > (0 : ℝ), Tendsto (fun x : ℝ ↦
      Erdos975.Erdos975Sum f x / (x * Real.log x)) atTop (𝓝 c) := by
  have hcases : f.natDegree = 1 ∨ f.natDegree = 2 := by omega
  rcases hcases with hlinear | hquadratic
  · exact Erdos975DegreeOne.erdos_975_degree_one f hlinear hfdeg hirr hpos
  · exact erdos_975_degree_two f hquadratic hirr hpos

#print axioms degree_two_asymptotic_with_root_mean
#print axioms erdos_975_degree_two
#print axioms erdos_975_degree_le_two

end Erdos975LowDegreeFromRoots
