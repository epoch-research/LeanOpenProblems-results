import Mathlib

/-! The split rectangle on three concurrent axes. -/
namespace NonFano

def linePts : Fin 7 → Finset (Fin 8) :=
  ![{0,1,2,3}, {0,4,5}, {0,6,7}, {1,4,6}, {2,4,7}, {2,5,6}, {3,5,7}]

def flag (i : Fin 8) (j : Fin 7) : Prop := i ∈ linePts j
instance (i : Fin 8) (j : Fin 7) : Decidable (flag i j) := inferInstanceAs (Decidable (i ∈ linePts j))

def pattern : SimpleGraph (Fin 8 ⊕ Fin 7) where
  Adj
    | .inl i,.inr j | .inr j,.inl i => flag i j
    | _,_ => False
  symm.symm := by rintro (x|x) (y|y) <;> exact id
  loopless.irrefl := by rintro (x|x) <;> exact id

open SimpleGraph in
theorem pattern_contained_iff {V : Type*} (G : SimpleGraph V) : pattern ⊑ G ↔
    ∃ (p : Fin 8 → V) (l : Fin 7 → V), Function.Injective (Sum.elim p l) ∧
      ∀ i j, flag i j → G.Adj (p i) (l j) := by
  constructor
  · rintro ⟨f⟩
    refine ⟨fun i => f (.inl i), fun j => f (.inr j), ?_, ?_⟩
    · rintro (x|x) (y|y) e <;> exact f.injective e
    · intro i j hij; exact f.toHom.map_rel' (a := .inl i) (b := .inr j) hij
  · rintro ⟨p,l,hi,h⟩
    refine ⟨⟨⟨Sum.elim p l, ?_⟩, hi⟩⟩
    rintro (x|x) (y|y) e
    · exact e.elim
    · exact h x y e
    · exact (h y x e).symm
    · exact e.elim

end NonFano
