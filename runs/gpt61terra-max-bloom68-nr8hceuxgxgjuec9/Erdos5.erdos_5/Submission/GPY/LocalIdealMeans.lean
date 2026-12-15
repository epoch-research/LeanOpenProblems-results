import Submission.GPY.LocalUniformInput
import Submission.GPY.GallagherAddShift

/-!
# Exact singular-series ideal means in the GPY normalization

After the pointwise local divisor sums are replaced by their expected
singular-series values, all three aggregate means are evaluated exactly in
terms of the already verified Gallagher mean.  The outside-shift term uses
the enlarged `(k+1)`-set and the distinguished-element identity.
-/

open Filter Real Finset
open scoped Topology BigOperators

namespace GPY.LocalIdealMeans

open GPY.Bridge GPY.TupleShiftSets GPY.LocalScaling GPY.GallagherLower GPY.GallagherAddShift
open GPY.SingularConvergence

/-- The three normalized point-sum means. -/
noncomputable def pointMassMean (H R k ell : ℕ) : ℝ :=
  (∑ S ∈ tupleWindow H k, pointMass R k ell S) / (H : ℝ) ^ k

noncomputable def pointInsideMean (H R k ell : ℕ) : ℝ :=
  (∑ sh ∈ insidePairs H k, pointInside R k ell sh.2 sh.1) / (H : ℝ) ^ k

noncomputable def pointOutsideMean (H R k ell : ℕ) : ℝ :=
  (∑ sh ∈ outsidePairs H k, pointOutside R k ell sh.2 sh.1) / (H : ℝ) ^ (k + 1)

/-- The ideal point-mass sum is a constant times Gallagher's subset mean. -/
theorem mass_ideal_mean_eq (H k ell : ℕ) :
    (∑ S ∈ tupleWindow H k, pointMassConstant k ell * singularSeries S) / (H : ℝ) ^ k =
      pointMassConstant k ell * singularSubsetMean H k := by
  unfold singularSubsetMean tupleWindow
  rw [← Finset.mul_sum]
  ring

/-- Summing an ideal inside-shift contribution adds a factor exactly `k`. -/
theorem inside_ideal_mean_eq (H k ell : ℕ) :
    (∑ sh ∈ insidePairs H k, pointInsideConstant k ell * singularSeries sh.1) / (H : ℝ) ^ k =
      ((k : ℝ) * pointInsideConstant k ell) * singularSubsetMean H k := by
  rw [sum_insidePairs_eq]
  have hsum : (∑ S ∈ tupleWindow H k, ∑ _h ∈ S,
      pointInsideConstant k ell * singularSeries S) =
      ((k : ℝ) * pointInsideConstant k ell) * ∑ S ∈ tupleWindow H k, singularSeries S := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    have hc : S.card = k := (Finset.mem_powersetCard.mp hS).2
    simp [hc, mul_assoc]
  rw [hsum]
  unfold singularSubsetMean tupleWindow
  ring

/-- The ideal outside-shift sum is a constant times the enlarged-set
Gallagher mean. -/
theorem outside_ideal_mean_eq (H k ell : ℕ) :
    (∑ sh ∈ outsidePairs H k,
      pointMassConstant k ell * singularSeries (insert sh.2 sh.1)) / (H : ℝ) ^ (k + 1) =
      pointMassConstant k ell * outsideSingularMean H k := by
  rw [sum_outsidePairs_eq]
  unfold outsideSingularMean tupleWindow
  simp_rw [← Finset.mul_sum]
  ring

#print axioms mass_ideal_mean_eq
#print axioms inside_ideal_mean_eq
#print axioms outside_ideal_mean_eq

end GPY.LocalIdealMeans
