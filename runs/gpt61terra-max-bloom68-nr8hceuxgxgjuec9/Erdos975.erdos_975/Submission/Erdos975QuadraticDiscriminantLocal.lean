import Submission.Erdos975DiscriminantRoots
import Submission.Erdos975BadPrimeRoots

/-!
# Quadratic discriminants and local root-series convergence

For an integer quadratic `f = A X²+B X+C`, the derivative resultant is
`-A*(B²-4*A*C)`.  Hence a nonzero discriminant gives a uniformly bounded
root count at each fixed prime and an absolutely convergent local root
series.  Irreducibility implies that the discriminant is nonzero.

This low-level module imports neither the quadratic character proofs nor
any general polynomial root-mean theorem or specification declaration.
-/

open Polynomial Filter Finset Topology Nat
namespace Erdos975QuadraticDiscriminantLocal

open Erdos975SourceAudit Erdos975DiscriminantRoots Erdos975GoodPrimes Erdos975BadPrimeRoots

/-- The derivative resultant of a quadratic is `-A` times the usual
quadratic discriminant. -/
theorem quadratic_derivativeResultant (f : ℤ[X]) (hdeg : f.natDegree = 2) :
    derivativeResultant f = -f.coeff 2 * quadraticDiscriminant f := by
  have hdegree : f.degree = 2 := by
    exact (Polynomial.degree_eq_iff_natDegree_eq_of_pos (by decide : 0 < 2)).mpr hdeg
  have hpos : 0 < f.degree := by rw [hdegree]; norm_num
  have hr := Polynomial.resultant_deriv (f := f) hpos
  have hd := Polynomial.discr_of_degree_eq_two hdegree
  have hlead : f.leadingCoeff = f.coeff 2 := by
    rw [← Polynomial.coeff_natDegree, hdeg]
  unfold derivativeResultant
  rw [Polynomial.natDegree_derivative]
  rw [hr, hdeg, hlead, hd]
  dsimp [quadraticDiscriminant]
  norm_num; ring_nf; simp

/-- Nonzero quadratic discriminant gives a convergent root series at every
prime, by the already-proved resultant estimate. -/
theorem quadratic_local_root_summable (f : ℤ[X]) (hdeg : f.natDegree = 2)
    (hdisc : quadraticDiscriminant f ≠ 0) (p : ℕ) (hp : p.Prime) :
    Summable (fun k : ℕ ↦ ‖polynomialRootCoeff f (p ^ k) / ((p ^ k : ℕ) : ℝ)‖) := by
  let : Fact p.Prime := ⟨hp⟩
  apply root_local_norm_summable_of_resultant_ne_zero p f (by omega)
  rw [quadratic_derivativeResultant f hdeg]
  exact mul_ne_zero (neg_ne_zero.mpr (quadratic_leadingCoeff_ne_zero f hdeg)) hdisc

/-- An irreducible integer quadratic has nonzero discriminant. -/
theorem irreducible_quadratic_discriminant_ne_zero (f : ℤ[X]) (hdeg : f.natDegree = 2)
    (hirr : Irreducible f) : quadraticDiscriminant f ≠ 0 := by
  have hsep := rational_separable_of_primitive_irreducible f
    (hirr.isPrimitive (by omega)) hirr
  have hres := derivativeResultant_ne_zero_of_separable f hsep
  rw [quadratic_derivativeResultant f hdeg] at hres
  intro hzero
  exact hres (by simp [hzero])

#print axioms quadratic_derivativeResultant
#print axioms quadratic_local_root_summable
#print axioms irreducible_quadratic_discriminant_ne_zero
end Erdos975QuadraticDiscriminantLocal
