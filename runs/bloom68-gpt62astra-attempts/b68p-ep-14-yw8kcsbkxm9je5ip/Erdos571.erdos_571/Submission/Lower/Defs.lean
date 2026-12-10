import FormalConjecturesUtil

/-! Coordinate spaces for the polynomial function graph. The vertex dimension is
`v+u`. An edge input is a full left vertex together with the `v` free coordinates
of the right vertex; the remaining `u` coordinates are polynomial outputs. -/

namespace Erdos571.Alg

abbrev Coord (u v : ℕ) := Fin v ⊕ Fin u
abbrev Inp (u v : ℕ) := Coord u v ⊕ Fin v
abbrev CIx (k : Type) (u m : ℕ) := Fin u × k × Fin m
abbrev Vert (K : Type) (u v : ℕ) := (Coord u v → K) ⊕ (Coord u v → K)

def input {K : Type} {u v : ℕ} (x y : Coord u v → K) : Inp u v → K :=
  Sum.elim x (fun j => y (.inl j))

noncomputable def lin {k K : Type} [Field k] [CommSemiring K] [Algebra k K]
    {u v : ℕ} (d : k) (w : Inp u v → K) : K :=
  ∑ j, w j * (algebraMap k K d) ^ (Fintype.equivFin (Inp u v) j).val

noncomputable def value {k K : Type} [Field k] [Fintype k] [CommSemiring K] [Algebra k K]
    {u v m : ℕ} (c : CIx k u m → K) (w : Inp u v → K) (i : Fin u) : K :=
  ∑ d : k, ∑ j : Fin m, c (i,d,j) * (lin d w) ^ j.val

/-- The two tagged copies of the coordinate space as the sides of a function graph. -/
def model {K : Type} {u v : ℕ} (F : (Inp u v → K) → Fin u → K) : SimpleGraph (Vert K u v) where
  Adj
    | .inl x, .inr y | .inr y, .inl x => ∀ i, y (.inr i) = F (input x y) i
    | _, _ => False
  symm.symm a b := by cases a <;> cases b <;> exact id
  loopless.irrefl a := by cases a <;> exact id

end Erdos571.Alg
