import Submission.AncestryLog_20261129

/-!
A verified partial result toward Erdős problem 28: the limsup is at least
four.  This does not establish that it is infinite.
-/

open Filter Set AdditiveCombinatorics
open scoped Pointwise

namespace Erdos28Partial

theorem limsup_ge_four (A : Set ℕ) (h : (A + A)ᶜ.Finite) :
    (4 : ℕ∞) ≤ limsup (fun n : ℕ => (sumRep A n : ℕ∞)) atTop := by
  apply le_limsup_of_frequently_le'
  rw [frequently_atTop]
  intro N
  obtain ⟨n, hn, hrep⟩ := Erdos28AncestryLog.cofinite_basis_four_arbitrarily_large A h N
  exact ⟨n, hn, ENat.natCast_le_natCast.mpr hrep⟩

#print axioms limsup_ge_four

end Erdos28Partial
