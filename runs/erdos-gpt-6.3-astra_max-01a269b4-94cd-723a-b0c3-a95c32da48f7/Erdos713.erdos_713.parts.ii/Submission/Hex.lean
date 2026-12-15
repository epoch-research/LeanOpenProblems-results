import Submission.Power

/-! ## The hexagon as the bipartite complement of a matching -/

open SimpleGraph

namespace Erdos713

def hexGraph : SimpleGraph (Fin 3 ⊕ Fin 3) where
  Adj x y := match x, y with
    | .inl i, .inr j => i ≠ j
    | .inr j, .inl i => i ≠ j
    | _, _ => False
  symm := by constructor; rintro (i|i) (j|j) h <;> exact h
  loopless := by constructor; rintro (i|i) h <;> exact h

@[simp] lemma hex_edge (i j : Fin 3) : hexGraph.Adj (.inl i) (.inr j) ↔ i ≠ j := Iff.rfl
@[simp] lemma hex_edge' (i j : Fin 3) : hexGraph.Adj (.inr j) (.inl i) ↔ i ≠ j := Iff.rfl

lemma contains_hex {V : Type*} {G : SimpleGraph V}
    (p q : Fin 3 → V) (hp : Function.Injective p) (hq : Function.Injective q)
    (hpq : ∀ i j, p i ≠ q j) (he : ∀ i j, i ≠ j → G.Adj (p i) (q j)) : hexGraph ⊑ G := by
  let f := Sum.elim p q
  have hi : Function.Injective f := by
    rintro (i|i) (j|j) h
    · exact congrArg _ (hp h)
    · exact (hpq _ _ h).elim
    · exact (hpq _ _ h.symm).elim
    · exact congrArg _ (hq h)
  refine ⟨⟨⟨f,?_⟩,hi⟩⟩
  rintro (i|i) (j|j) h
  · exact False.elim h
  · exact he i j h
  · exact (he j i h).symm
  · exact False.elim h

end Erdos713
