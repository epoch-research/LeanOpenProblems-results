import Mathlib

/-!
Finite charging and absorption steps used in the candidate affine-slice
bootstrap.  These are abstract finite inequalities, not a proof of any
number-field asymptotic or of the original Erdős 975 specification.
-/

namespace Erdos975SliceBootstrap975

open scoped BigOperators

variable {ι κ : Type*} [DecidableEq κ]

/-- Charge each object to a chosen vector.  If each fiber is bounded by a
prescribed multiplicity, the total nonnegative charge is bounded by the
corresponding vector sum.  In the application, the objects are ideals,
the vector is a chosen shortest nonzero lattice vector, and the
multiplicity is bounded by the number of ideal divisors of that vector. -/
theorem weighted_fiber_charge (I : Finset ι) (V : Finset κ)
    (choose : ι → κ) (w : κ → ℝ) (bound : κ → ℝ)
    (hchoose : ∀ i ∈ I, choose i ∈ V)
    (hw : ∀ v ∈ V, 0 ≤ w v)
    (hbound : ∀ v ∈ V, ((I.filter fun i => choose i = v).card : ℝ) ≤ bound v) :
    (∑ i ∈ I, w (choose i)) ≤ ∑ v ∈ V, w v * bound v := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to hchoose (fun i => w (choose i))]
  apply Finset.sum_le_sum
  intro v hv
  calc
    (∑ i ∈ I with choose i = v, w (choose i)) =
        ((I.filter fun i => choose i = v).card : ℝ) * w v := by
      rw [Finset.sum_congr rfl (fun i hi => by
        have h : choose i = v := (Finset.mem_filter.mp hi).2
        rw [h])]
      simp
    _ = w v * ((I.filter fun i => choose i = v).card : ℝ) := by ring
    _ ≤ w v * bound v := mul_le_mul_of_nonneg_left (hbound v hv) (hw v hv)

/-- The exact algebraic absorption step; no limit or analytic bound is
assumed or proved here. -/
theorem absorb_self_bound (A F θ : ℝ) (hθ : θ < 1)
    (h : F ≤ A + θ * F) : F ≤ A / (1 - θ) := by
  apply (le_div_iff₀ (sub_pos.mpr hθ)).2
  nlinarith

#print axioms weighted_fiber_charge
#print axioms absorb_self_bound

end Erdos975SliceBootstrap975
