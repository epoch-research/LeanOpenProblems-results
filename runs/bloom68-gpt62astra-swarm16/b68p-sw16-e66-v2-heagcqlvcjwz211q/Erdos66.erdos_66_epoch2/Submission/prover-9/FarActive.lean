import Mathlib.Probability.ProductMeasure

/-! # Finite raw activation events in an infinite product

The activation of `i` observes only coordinate `i`. Its joint law on any
finite set of distinct indices is a product, with no countability assumption
on the full index type. The upper bound is in the form used by
`Erdos66.FarProb.many_hits_exp`.
-/

namespace Erdos66.FarActive

open MeasureTheory
open scoped ENNReal

variable {I : Type*} {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (P : (i : I) → Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    (E : (i : I) → Set (X i)) (hE : ∀ i, MeasurableSet (E i))

include hE

/-- The probability that every index in `s` activates is the product of its marginals. -/
theorem infinitePi_active_eq (s : Finset I) :
    Measure.infinitePi P (⋂ i ∈ s, Function.eval i ⁻¹' E i) = ∏ i ∈ s, P i (E i) := by
  simpa only [Set.pi_def, Finset.mem_coe] using
    Measure.infinitePi_pi P (s := s) (t := E) (fun i _ ↦ hE i)

/-- Marginal upper estimates supply the independence input to the far-pair tail bound. -/
theorem infinitePi_active_le (q : I → ℝ) (hq : ∀ i, P i (E i) ≤ ENNReal.ofReal (q i))
    (s : Finset I) :
    Measure.infinitePi P (⋂ i ∈ s, Function.eval i ⁻¹' E i) ≤
      ∏ i ∈ s, ENNReal.ofReal (q i) := by
  rw [infinitePi_active_eq P E hE]
  exact Finset.prod_le_prod' fun i _ ↦ hq i

/-- Version accepting upper estimates stated using `Measure.real`. -/
theorem infinitePi_active_le_of_real (q : I → ℝ) (hq : ∀ i, (P i).real (E i) ≤ q i) :
    ∀ s : Finset I, Measure.infinitePi P (⋂ i ∈ s, Function.eval i ⁻¹' E i) ≤
      ∏ i ∈ s, ENNReal.ofReal (q i) := by
  apply infinitePi_active_le P E hE q
  intro i
  rw [← ofReal_measureReal (measure_ne_top (P i) (E i))]
  exact ENNReal.ofReal_le_ofReal (hq i)

end Erdos66.FarActive
