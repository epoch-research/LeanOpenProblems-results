import Mathlib
namespace E138
open Filter
/-- Coarse cells for an affine word, with scaled start and step (unrestricted). -/
noncomputable def cellWord {m : ℕ} (k M : ℕ) (a d : Fin m → ℝ) : Fin k → (Fin m → ℤ) :=
  fun i j => ⌊a j + (i.val : ℝ)*d j⌋ % (M : ℤ)
def NoShort {α : Type*} {k : ℕ} (R : ℕ) (w : Fin k → α) : Prop :=
  ∀ i j, i.val < j.val → j.val ≤ i.val + R → w i ≠ w j
/-- Lower density of each bit in the trace. -/
def Balanced {k : ℕ} (w : Fin k → Bool) : Prop :=
  ∀ c : Bool, k ≤ 16 * (Finset.univ.filter (fun i => w i = c)).card
end E138
