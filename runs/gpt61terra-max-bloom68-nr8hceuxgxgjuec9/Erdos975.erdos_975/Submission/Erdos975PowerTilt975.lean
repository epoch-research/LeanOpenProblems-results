import Mathlib

/-!
Finite identities for truncating a prime-band tilt and for the local
primitive cubic factor.  These statements are algebraic.  They do not prove
any lattice estimate, sieve bound, or the Erdős 975 asymptotic.
-/

namespace Erdos975PowerTilt975

open scoped BigOperators

variable {ι : Type*}

/-- A finite Euler product expands as a sum over all subsets. -/
theorem finite_euler_expansion (s : Finset ι) (a : ι → ℝ) :
    (∏ i ∈ s, (1 + a i)) = ∑ t ∈ s.powerset, ∏ i ∈ t, a i := by
  exact Finset.prod_one_add s

/-- Rankin's finite truncation inequality.  The multiplier is abstract:
no unproved analytic estimate is incorporated in this lemma. -/
theorem rankin_filter_bound (s : Finset ι) (w t : ι → ℝ) (R : ℝ)
    [DecidablePred (fun i => R ≤ t i)]
    (hR : 0 < R)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (ht : ∀ i ∈ s, 0 ≤ t i) :
    (∑ i ∈ s.filter (fun i => R ≤ t i), w i) ≤
      (∑ i ∈ s, w i * t i) / R := by
  apply (le_div_iff₀ hR).2
  calc
    (∑ i ∈ s.filter (fun i => R ≤ t i), w i) * R =
        ∑ i ∈ s.filter (fun i => R ≤ t i), w i * R := by
          rw [Finset.sum_mul]
    _ ≤ ∑ i ∈ s.filter (fun i => R ≤ t i), w i * t i := by
      apply Finset.sum_le_sum
      intro i hi
      have hmem := Finset.mem_filter.mp hi
      exact mul_le_mul_of_nonneg_left hmem.2 (hw i hmem.1)
    _ ≤ ∑ i ∈ s, w i * t i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro i hi _
      exact mul_nonneg (hw i hi) (ht i hi)

/-- The primitive cubic local factor written in terms of the inverse prime
`b`, the root-series increment `u`, and the root probability `v`. -/
def primitiveBase (b u : ℝ) : ℝ := (1 - b) * (1 + u) + b * (1 - b)

def primitiveTilt (b u v : ℝ) : ℝ :=
  (1 - b + u) * (1 - b + v) + b * (1 - b) + b * (1 - b + v)

/-- The difference between tilted and untilted local factors is exactly the
root-event factor. -/
theorem primitive_tilt_increment (b u v : ℝ) :
    primitiveTilt b u v = primitiveBase b u + v * (1 + u) := by
  unfold primitiveTilt primitiveBase
  ring

/-- The same factor in the form used for the local Euler product. -/
theorem primitive_tilt_closed_form (b u v : ℝ) :
    primitiveTilt b u v = (1 + v) * (1 + u) - u * b - b ^ 2 := by
  unfold primitiveTilt
  ring

/-- The conditional contribution from the root event simplifies before any
limit or independence argument. -/
theorem primitive_root_event (b u v : ℝ) :
    v * (1 - b + u) + b * v = v * (1 + u) := by
  ring

#print axioms finite_euler_expansion
#print axioms rankin_filter_bound
#print axioms primitive_tilt_increment
#print axioms primitive_tilt_closed_form
#print axioms primitive_root_event

end Erdos975PowerTilt975
