import Submission.Core
/-! Affine polynomial incidence graphs. -/
namespace TurEx
abbrev XY (b a : ℕ) := Fin b ⊕ Fin (b-a)
abbrev Polys (K : Type) [CommSemiring K] (b a : ℕ) := Fin a → MvPolynomial (XY b a) K
abbrev IncV (K : Type) (b a : ℕ) := (Fin b → K) ⊕ ((Fin (b-a) → K) × (Fin a → K))

def incGraph {K : Type} [CommSemiring K] {b a : ℕ} (f : Polys K b a) : SimpleGraph (IncV K b a) where
  Adj
    | .inl x, .inr (z,w) | .inr (z,w), .inl x => ∀ i, w i = MvPolynomial.eval (Sum.elim x z) (f i)
    | _,_ => False
  symm := ⟨by rintro (x|⟨x,y⟩) (z|⟨z,w⟩) <;> exact id⟩
  loopless := ⟨by rintro (_|⟨_,_⟩) <;> exact id⟩

abbrev Over2 := AlgebraicClosure (ZMod 2)
end TurEx
