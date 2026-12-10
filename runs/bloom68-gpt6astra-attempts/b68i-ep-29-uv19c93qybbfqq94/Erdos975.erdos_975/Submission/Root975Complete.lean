import Submission.Root975PrimePowers
import Submission.Root975IdealLocal
import Submission.Root975EulerCriterion
import Submission.Quadratic975Transfer
import Submission.Linear975

/-!
# Positive polynomial root means and the complete degree-at-most-two case

This file closes the root-count input unconditionally, using the independently
proved prime-power bounds and ideal inverse Euler factors. It does not assume
or prove convergence of the balanced contribution in degree at least three.
-/

set_option autoImplicit false

open Filter Polynomial Finset
open scoped Topology ArithmeticFunction.sigma

namespace Root975Complete

open Root975Mean Root975EulerCriterion

/-- The congruence root count has a strictly positive ordinary mean for every
nonconstant irreducible integer polynomial, including nonmonic polynomials. -/
theorem exists_positive_root_mean (f : ℤ[X]) (hf : Irreducible f)
    (hd : 1 ≤ f.natDegree) :
    ∃ A : ℝ, 0 < A ∧ Tendsto
      (fun N : ℕ => (∑ q ∈ Icc 1 N, (Root975Mean.rootCount f q : ℝ)) / (N : ℝ))
      atTop (𝓝 A) := by
  obtain ⟨K, hK, hNK, M, hM, hgood⟩ := exists_goodPrime_model f hf hd
  let : Field K := hK
  let : NumberField K := hNK
  obtain ⟨C, hC⟩ := exists_uniform_prime_pow_rootCount_bound f hf hd
  let a : ArithmeticFunction ℝ := ArithmeticFunction.dirichletInverse
    (idealNormCoeff K) (idealNormCoeffOneInvertible K)
  let d : ℕ := Module.finrank ℚ K
  let B : ℝ := ((d : ℝ) + 1) * (2 : ℝ) ^ d * C
  have hrbound (p : ℕ) (hp : p.Prime) (k : ℕ) :
      |rootCoeff f (p ^ k)| ≤ (C : ℝ) := by
    simpa only [rootCoeff_apply, Nat.abs_cast] using
      (Nat.cast_le.mpr (hC p hp k) : (rootCount f (p ^ k) : ℝ) ≤ C)
  have hrnonneg (p k : ℕ) : 0 ≤ rootCoeff f (p ^ k) := by
    exact Nat.cast_nonneg _
  have hrlocal (p : ℕ) (hp : p.Prime) :
      Summable (fun k : ℕ => |rootCoeff f (p ^ k)| / (p : ℝ) ^ k) :=
    local_abs_summable_of_bound hp (fun k _ => hrbound p hp k)
  have hamult : a.IsMultiplicative :=
    idealNormCoeff_dirichletInverse_isMultiplicative K
  have hbmult : (rootCorrection K f).IsMultiplicative :=
    hamult.mul (rootCoeff_isMultiplicative f)
  have hbound (p : ℕ) (hp : p.Prime) (k : ℕ) (_hk : 1 ≤ k) :
      |rootCorrection K f (p ^ k)| ≤ B := by
    exact abs_convolution_prime_pow_le a (rootCoeff f) hp d
      (fun j hj => idealNormCoeff_dirichletInverse_prime_pow_eq_zero K hp hj)
      (fun j => abs_idealNormCoeff_dirichletInverse_prime_pow_le K hp j)
      (hrbound p hp) k
  have hlocalpos (p : ℕ) (hp : p.Prime) :
      0 < ∑' k : ℕ, rootCorrection K f (p ^ k) / (p : ℝ) ^ k := by
    apply localFactor_convolution_pos a (rootCoeff f) hp
      (idealNormCoeff_dirichletInverse_local_abs_summable K hp) (hrlocal p hp)
    · exact idealNormCoeff_dirichletInverse_local_pos K hp
    · exact localFactor_pos_of_nonneg (by simp [rootCoeff_apply]) p
        (hrnonneg p) (hrlocal p hp)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨hs, hpos⟩ := summable_abs_div_and_pos_of_exceptional_modulus
    hbmult hB hbound hM (fun p hp hpM => (hgood p hp hpM).2) hlocalpos
  apply positive_root_mean_of_correction K f _ hpos
  simpa only [Real.norm_eq_abs] using hs

/-- The positive root-mean theorem in the exact interface of the small-divisor
and quadratic transfer modules. -/
theorem exists_positive_meanRootCount (f : ℤ[X]) (hf : Irreducible f)
    (hd : 1 ≤ f.natDegree) :
    ∃ A : ℝ, 0 < A ∧ Root975Transfer.MeanRootCount f A := by
  exact exists_positive_root_mean f hf hd

/-- The small-divisor contribution is now evaluated without an extra
analytic premise. -/
theorem exists_positive_smallDivisorAsymptotic (f : ℤ[X]) (hf : Irreducible f)
    (hd : 1 ≤ f.natDegree) :
    ∃ A : ℝ, 0 < A ∧ Balanced975Reduction.SmallDivisorAsymptotic f A := by
  obtain ⟨A, hA, hm⟩ := exists_positive_meanRootCount f hf hd
  exact ⟨A, hA, Root975Transfer.smallDivisorAsymptotic_of_meanRootCount f hf.ne_zero A hm⟩

/-- The full original conclusion in degree two, with no unproved root-mean
or harmonic-root-count assumption. -/
theorem erdos975_degree_two (f : ℤ[X]) (hd : f.natDegree = 2)
    (hf : Irreducible f) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ c > (0 : ℝ), Tendsto
      (fun x : ℝ => (∑ n ≤ ⌊x⌋₊, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ)) / (x * Real.log x))
      atTop (𝓝 c) := by
  obtain ⟨A, hA, hm⟩ := exists_positive_meanRootCount f hf (by omega)
  exact Quadratic975Transfer.erdos975_quadratic_of_meanRootCount f hd hpos A hA hm

/-- Erdős 975 for all nonconstant irreducible polynomials of degree at most two.
This is a subcase, not the unrestricted original theorem. -/
theorem erdos975_degree_le_two (f : ℤ[X]) (hd0 : f.natDegree ≠ 0)
    (hd2 : f.natDegree ≤ 2) (hf : Irreducible f)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ c > (0 : ℝ), Tendsto
      (fun x : ℝ => (∑ n ≤ ⌊x⌋₊, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ)) / (x * Real.log x))
      atTop (𝓝 c) := by
  have hd : f.natDegree = 1 ∨ f.natDegree = 2 := by omega
  rcases hd with hd | hd
  · exact Linear975.erdos975_degree_one f hd hf hpos
  · exact erdos975_degree_two f hd hf hpos

/-- The only remaining convergence assertion. This is a definition of a
proposition, not a theorem asserting it. -/
def HigherDegreeBalancedConvergence : Prop :=
  ∀ f : ℤ[X], 3 ≤ f.natDegree → Irreducible f →
    (∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) →
    ∃ r : ℝ, Tendsto
      (fun N : ℕ => Balanced975Reduction.balancedSum f N /
        ((N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 r)

/-- The unrestricted source proposition is equivalent to the displayed
higher-degree balanced-convergence assertion. All small-divisor and lower-degree
inputs to this equivalence have been proved, not assumed. -/
theorem sourceStatement_iff_higherDegreeBalanced :
    Balanced975Reduction.SourceStatement ↔ HigherDegreeBalancedConvergence := by
  constructor
  · intro h f hd hf hpos
    obtain ⟨A, hA, hs⟩ := exists_positive_smallDivisorAsymptotic f hf (by omega)
    exact (Balanced975Reduction.exists_pos_source_limit_iff_exists_balanced_limit
      f hd hpos A hA hs).mp (h f (by omega) hf hpos)
  · intro h f hd0 hf hpos
    by_cases hd2 : f.natDegree ≤ 2
    · exact erdos975_degree_le_two f hd0 hd2 hf hpos
    · have hd3 : 3 ≤ f.natDegree := by omega
      obtain ⟨A, hA, hs⟩ := exists_positive_smallDivisorAsymptotic f hf (by omega)
      exact (Balanced975Reduction.exists_pos_source_limit_iff_exists_balanced_limit
        f hd3 hpos A hA hs).mpr (h f hd3 hf hpos)


end Root975Complete
