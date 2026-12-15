import Submission.Erdos975SparseWeight975
import Mathlib

/-!
Finite identities for successive multiplicative tilts and separation on an
exceptional set.  These are purely algebraic; they do not establish any
number-theoretic moment estimate or the Erdős 975 asymptotic.
-/

namespace Erdos975TiltBridge975

open scoped BigOperators

variable {ι : Type*}

/-- A finite prime-test weight, abstracted to an arbitrary finite index set. -/
noncomputable def testWeight (s : Finset ι) (P : ι → Prop) [DecidablePred P] : ℝ :=
  ∏ i ∈ s, if P i then 2 else 1

/-- Disjoint bands multiply exactly, with no probabilistic assumption. -/
theorem testWeight_union [DecidableEq ι] (s t : Finset ι) (P : ι → Prop) [DecidablePred P]
    (h : Disjoint s t) :
    testWeight (s ∪ t) P = testWeight s P * testWeight t P := by
  unfold testWeight
  exact Finset.prod_union h

/-- A normalized pointwise tilt by an arbitrary real factor. -/
noncomputable def tilt (w u : ι → ℝ) (P : ℝ) (i : ι) : ℝ := w i * u i / P

/-- Successive normalized tilts equal the single tilt by the product. -/
theorem tilt_iterate (w u v : ι → ℝ) (P Q : ℝ) (i : ι) :
    tilt (tilt w u P) v Q i = tilt w (fun j => u j * v j) (P * Q) i := by
  simp only [tilt, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The overlap of two weights is bounded by the second weight on a test set
and the first weight off it.  The statement is finite and needs no positivity. -/
theorem overlap_event_bound (s : Finset ι) (P : ι → Prop) [DecidablePred P]
    (a b : ι → ℝ) :
    (∑ i ∈ s, min (a i) (b i)) ≤
      (∑ i ∈ s.filter P, b i) + (∑ i ∈ s.filter (fun i => ¬ P i), a i) := by
  rw [← Finset.sum_filter_add_sum_filter_not s P (fun i => min (a i) (b i))]
  apply add_le_add
  · exact Finset.sum_le_sum (fun i _ => min_le_right _ _)
  · exact Finset.sum_le_sum (fun i _ => min_le_left _ _)

/-- If each weight is small on the region carrying the other, their finite
absolute discrepancy is almost the sum of their masses. -/
theorem absolute_separation (s : Finset ι) (P : ι → Prop) [DecidablePred P]
    (a b : ι → ℝ) (ea eb : ℝ)
    (ha : (∑ i ∈ s.filter (fun i => ¬ P i), a i) ≤ ea)
    (hb : (∑ i ∈ s.filter P, b i) ≤ eb) :
    (∑ i ∈ s, a i) + (∑ i ∈ s, b i) - 2 * (ea + eb) ≤
      ∑ i ∈ s, |a i - b i| := by
  have ho := overlap_event_bound s P a b
  have hid := Erdos975SparseWeight975.sum_abs_sub_eq s a b
  linarith

#print axioms testWeight_union
#print axioms tilt_iterate
#print axioms overlap_event_bound
#print axioms absolute_separation

end Erdos975TiltBridge975
