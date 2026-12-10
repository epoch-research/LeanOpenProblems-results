import Submission.Erdos571.Tile

/-! Index just the new poles that have at least one private attachment. -/
namespace E571Work.Tile
variable {a c r : ℕ}

def Used (P : Tile a c r) := {b : Bool // ∃ i : Fin a, P.tag (.inr i) = b}
instance (P : Tile a c r) : Finite P.Used := inferInstanceAs (Finite (Subtype _))
noncomputable instance (P : Tile a c r) : Fintype P.Used := Fintype.ofFinite _
noncomputable def newRoots (P : Tile a c r) : ℕ := r + Fintype.card P.Used

namespace TwoPole
noncomputable def splitRoot (P : Tile a c r) : Fin P.newRoots ≃ Fin r ⊕ P.Used :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin P.Used).symm)
def colorOf (P : Tile a c r) (i : Fin a) : P.Used := ⟨P.tag (.inr i), i, rfl⟩
end TwoPole
end E571Work.Tile
