import Submission.Erdos975CubicSliceResultant975
import Mathlib

/-!
Finite group reindexing behind the unit-conditioned marked cubic local
factor.  These results are exact finite algebra.  The p-adic valuation,
root-count, lattice, sieve, and divisor-mean asymptotics are not asserted.
-/

namespace Erdos975MarkedGroup975

open scoped BigOperators
open Erdos975CubicSliceResultant975

section FiniteGroup

variable {G A : Type*} [Group G] [Fintype G] [CommSemiring A]

/-- In a finite group, inversion followed by a left translation is a
permutation. -/
theorem sum_div_left (n : G) (w : G → A) :
    (∑ c : G, w (n / c)) = ∑ t : G, w t := by
  simpa only [Equiv.divLeft_apply] using (Equiv.divLeft n).sum_comp w

/-- A weight on the first coordinate factors after the group reindexing.
The set `s` can be any event on that coordinate. -/
theorem sum_weighted_div_left (s : Finset G) (h w : G → A) :
    (∑ n ∈ s, ∑ c : G, h n * w (n / c)) =
      (∑ n ∈ s, h n) * (∑ t : G, w t) := by
  calc
    (∑ n ∈ s, ∑ c : G, h n * w (n / c)) =
        ∑ n ∈ s, h n * ∑ c : G, w (n / c) := by
          apply Finset.sum_congr rfl
          intro n hn
          rw [Finset.mul_sum]
    _ = ∑ n ∈ s, h n * ∑ t : G, w t := by
          apply Finset.sum_congr rfl
          intro n hn
          rw [sum_div_left]
    _ = (∑ n ∈ s, h n) * (∑ t : G, w t) := by
          rw [Finset.sum_mul]

end FiniteGroup

section Cubic

variable {R A : Type*} [CommRing R]

/-- On a unit transverse coordinate the cubic binary form is a unit cube
times the original polynomial at the quotient. -/
theorem binary_unit_quotient (n : R) (c : Rˣ) :
    binary n (c : R) = (c : R) ^ 3 * cubic ((↑c⁻¹ : R) * n) := by
  simpa [mul_assoc] using binary_scaled ((↑c⁻¹ : R) * n) (c : R)

/-- Any function invariant under unit multiplication is unchanged by the
unit cube in `binary_unit_quotient`. -/
theorem binary_unit_weight (w : R → A)
    (hw : ∀ (u : Rˣ) (x : R), w ((u : R) * x) = w x)
    (n c : Rˣ) :
    w (binary (n : R) (c : R)) = w (cubic ((n / c : Rˣ) : R)) := by
  rw [binary_unit_quotient]
  have h := hw (c ^ 3) (cubic ((↑c⁻¹ : R) * (n : R)))
  simpa [div_eq_mul_inv, mul_comm] using h

variable [Fintype Rˣ] [CommSemiring A]

/-- The unit part of the local cubic divisor-weight sum is independent of
which unit `n` is selected. -/
theorem sum_binary_units (w : R → A)
    (hw : ∀ (u : Rˣ) (x : R), w ((u : R) * x) = w x)
    (n : Rˣ) :
    (∑ c : Rˣ, w (binary (n : R) (c : R))) =
      ∑ t : Rˣ, w (cubic (t : R)) := by
  calc
    (∑ c : Rˣ, w (binary (n : R) (c : R))) =
        ∑ c : Rˣ, w (cubic ((n / c : Rˣ) : R)) := by
          apply Finset.sum_congr rfl
          intro c hc
          exact binary_unit_weight w hw n c
    _ = ∑ t : Rˣ, w (cubic (t : R)) :=
      sum_div_left n (fun t => w (cubic (t : R)))

/-- Arbitrary finite events and marks on unit `n` factor from the unit part
of the binary-form weight. -/
theorem sum_binary_unit_event (s : Finset Rˣ) (h : Rˣ → A) (w : R → A)
    (hw : ∀ (u : Rˣ) (x : R), w ((u : R) * x) = w x) :
    (∑ n ∈ s, ∑ c : Rˣ, h n * w (binary (n : R) (c : R))) =
      (∑ n ∈ s, h n) * (∑ t : Rˣ, w (cubic (t : R))) := by
  calc
    (∑ n ∈ s, ∑ c : Rˣ, h n * w (binary (n : R) (c : R))) =
        ∑ n ∈ s, h n * ∑ c : Rˣ, w (binary (n : R) (c : R)) := by
          apply Finset.sum_congr rfl
          intro n hn
          rw [Finset.mul_sum]
    _ = ∑ n ∈ s, h n * ∑ t : Rˣ, w (cubic (t : R)) := by
          apply Finset.sum_congr rfl
          intro n hn
          rw [sum_binary_units w hw n]
    _ = (∑ n ∈ s, h n) * (∑ t : Rˣ, w (cubic (t : R))) := by
          rw [Finset.sum_mul]

end Cubic

#print axioms sum_div_left
#print axioms sum_weighted_div_left
#print axioms binary_unit_quotient
#print axioms binary_unit_weight
#print axioms sum_binary_units
#print axioms sum_binary_unit_event

end Erdos975MarkedGroup975
