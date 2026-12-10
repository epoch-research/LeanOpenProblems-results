import Submission.CutBounds

/-!
# The cyclic five-class case

Graphs admitting a homomorphism to the five-cycle satisfy the requested bound.
This is a special case, not a proof that all triangle-free graphs admit such a map.
-/

open SimpleGraph

namespace Erdos23CutCriterion

/-- The adjacency relation on the cyclic group of order five. -/
def cyclicAdj (a b : ZMod 5) : Prop := a + 1 = b ∨ b + 1 = a

instance : DecidableRel cyclicAdj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The five rotations of the alternating coloring of a pentagon. -/
def cyclicColor (i : Fin 5) (a : ZMod 5) : Bool :=
  decide ((a + (i.val : ZMod 5)).val % 2 = 0)

private theorem cyclic_no_triangle : ∀ a b c : ZMod 5,
    cyclicAdj a b → cyclicAdj a c → ¬cyclicAdj b c := by
  decide

private theorem cyclic_one_bad_cut : ∀ a b : ZMod 5, cyclicAdj a b →
    (Finset.univ.filter fun i : Fin 5 => cyclicColor i a = cyclicColor i b).card ≤ 1 := by
  decide

/-- Triangle-freeness follows from an adjacency-preserving map to the pentagon. -/
theorem cliqueFree_of_cyclic_map {V : Type*} (G : SimpleGraph V) (f : V → ZMod 5)
    (hf : ∀ u v, G.Adj u v → cyclicAdj (f u) (f v)) : G.CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨u, v, w, huv, huw, hvw, _⟩ := G.is3Clique_iff.mp hs
  exact cyclic_no_triangle (f u) (f v) (f w) (hf u v huv) (hf u w huw) (hf v w hvw)

open scoped Classical in
/-- The conjectured bound holds for every subgraph of any five-cycle blow-up,
including blow-ups with unequal class sizes. -/
theorem bipartization_of_cyclic_map {V : Type*} [Fintype V] (n : ℕ)
    (G : SimpleGraph V) (hcard : Fintype.card V = 5 * n) (f : V → ZMod 5)
    (hf : ∀ u v, G.Adj u v → cyclicAdj (f u) (f v)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2 := by
  apply bipartization_of_five_cuts n G hcard (cliqueFree_of_cyclic_map G f hf)
  refine ⟨fun i v => cyclicColor i (f v), ?_⟩
  intro u v huv
  exact cyclic_one_bad_cut (f u) (f v) (hf u v huv)

end Erdos23CutCriterion
