import FormalConjecturesUtil

/-! Finite Hamming error measures for a nearly Latin permutation system. -/

namespace Erdos713.Latin
open Finset
variable {X : Type*} [Fintype X]

noncomputable def dh (g h : Equiv.Perm X) : ℕ := by
  classical exact hammingDist (g : X → X) h

noncomputable def selfErr (p : X → Equiv.Perm X) : ℕ := ∑ s, dh (p s * p s) 1
noncomputable def commErr (p : X → Equiv.Perm X) : ℕ := ∑ s, ∑ t, dh (p s * p t) (p t * p s)
noncomputable def holes (ok : X → Finset X) : ℕ := by
  classical exact ∑ s, (ok s)ᶜ.card

def Valid (p : X → Equiv.Perm X) (ok : X → Finset X) : Prop :=
  ∀ s t i, i ∈ ok s → i ∈ ok t → p s i = p t i → s = t

end Erdos713.Latin
