import Submission.LowerRooted
import Submission.CKOE

/-! # Connectivity and bipartition roles of a power of a connected rooted graph -/

namespace Erdos571.CK
open SimpleGraph

variable {R I : Type*}

/-- The old coloring read by forgetting the choice of petal. -/
abbrev poweredColor (c : R ⊕ I → Bool) (J : Type*) : R ⊕ J × I → Bool := c ∘ Rooted.fold

theorem poweredColor_proper (T : SimpleGraph (R ⊕ I)) (c : R ⊕ I → Bool) (J : Type*)
    (hc : IsColor T c) : IsColor (Rooted.power T J) (poweredColor c J) := by
  intro u v huv
  exact hc ((Rooted.foldHom T J).map_adj huv)

/-- A union of nonempty connected petals on a common root is connected. -/
theorem power_connected (T : SimpleGraph (R ⊕ I)) (J : Type*) [Nonempty R] [Nonempty J]
    (hT : T.Connected) : (Rooted.power T J).Connected := by
  let r : R := Classical.arbitrary R
  have h : ∀ x, (Rooted.power T J).Reachable (.inl r) x := by
    rintro (s|⟨j,i⟩)
    · exact (hT (.inl r) (.inl s)).map (Rooted.petalCopy T (Classical.arbitrary J)).toHom
    · exact (hT (.inl r) (.inr i)).map (Rooted.petalCopy T j).toHom
  exact ⟨fun x y => (h x).symm.trans (h y)⟩

end Erdos571.CK
