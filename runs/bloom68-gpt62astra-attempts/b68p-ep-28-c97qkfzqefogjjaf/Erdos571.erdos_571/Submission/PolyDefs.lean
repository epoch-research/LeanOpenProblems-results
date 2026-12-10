import Submission.Frame

namespace E571
open Finset

/-- `z` coordinates below, `u` output coordinates. Both vertex sides have `z+u` coordinates. -/
abbrev Pt (z u : ℕ) (K : Type) := (Fin z ⊕ Fin u) → K
abbrev CIdx (u h s : ℕ) := Fin u × Fin h × Fin s

/-- Evaluation encodes the arguments `(x, y|z)` at the integer `t`. -/
def proj {z u : ℕ} {K : Type} [CommRing K] (t : ℕ) (x y : Pt z u K) : K :=
   (∑ i : Fin z, x (.inl i) * (t:K)^i.val) +
   (∑ i : Fin u, x (.inr i) * (t:K)^(z+i.val)) +
   (∑ i : Fin z, y (.inl i) * (t:K)^(z+u+i.val))

def PolyRel {z u h s : ℕ} {K : Type} [CommRing K] (c : CIdx u h s → K) (x y : Pt z u K) : Prop :=
  ∀ i : Fin u, y (.inr i) = ∑ t : Fin h, ∑ j : Fin s, c (i,t,j) * (proj t.val x y)^j.val

def PolyGraph {z u h s : ℕ} {K : Type} [CommRing K] (c : CIdx u h s → K) : SimpleGraph (Pt z u K) where
  Adj x y := x ≠ y ∧ (PolyRel c x y ∨ PolyRel c y x)
  symm := ⟨fun _ _ ⟨h,hr⟩ => ⟨h.symm,hr.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A common placement of the roots supporting disjoint copies indexed by `I`. -/
def Placements (P : Template) (I : Type) {W : Type} (G : SimpleGraph W) : Prop :=
  ∃ f : (P.R ⊕ (I × P.U)) ↪ W, ∀ i e, G.Adj (f (P.atCopy i (P.src e))) (f (P.atCopy i (P.dst e)))

end E571
