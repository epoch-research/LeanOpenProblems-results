import Submission.Multiscale
import Submission.Budget

/-!
Passage from the finite multiscale coloring theorem to arbitrary vertex types,
using graph-coloring compactness.  The slow hereditary deletion budget therefore
forces four-colorability.
-/

namespace Erdos74Proof

open SimpleGraph

universe u v

/-- Pull back a finite deletion set along an injective homomorphism. -/
private theorem pullback_deletion {V : Type u} {W : Type v} [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (f : H →g G)
    (hf : Function.Injective f) (L r : ℕ)
    (h : ∃ D : Finset (Sym2 V), D.card ≤ r ∧
      ShortOddFree (G.deleteEdges (D : Set (Sym2 V))) L) :
    ∃ E : Finset (Sym2 W), E.card ≤ r ∧
      ShortOddFree (H.deleteEdges (E : Set (Sym2 W))) L := by
  classical
  obtain ⟨D, hD, hfree⟩ := h
  let E : Finset (Sym2 W) := Finset.univ.filter (fun e => Sym2.map f e ∈ D)
  have hcard : E.card ≤ D.card := by
    apply Finset.card_le_card_of_injOn (Sym2.map f)
    · intro e he
      exact (Finset.mem_filter.mp he).2
    · exact (Sym2.map.injective hf).injOn
  let f' : H.deleteEdges (E : Set (Sym2 W)) →g
      G.deleteEdges (D : Set (Sym2 V)) :=
    { toFun := f
      map_rel' := by
        intro a b hab
        obtain ⟨hab, hn⟩ := deleteEdges_adj.mp hab
        apply deleteEdges_adj.mpr
        refine ⟨f.map_rel hab, ?_⟩
        intro he
        apply hn
        simpa [E] using he }
  refine ⟨E, hcard.trans hD, ?_⟩
  intro w p hp
  have heven := hfree (f w) (p.map f') (by simpa using hp)
  simpa using heven

/-- The same multiscale implication holds without a finite ambient vertex set. -/
theorem colorable_of_deletions {V : Type u} (G : SimpleGraph V)
    (h : ∀ i : ℕ, ∃ D : Finset (Sym2 V), D.card ≤ i ∧
      ShortOddFree (G.deleteEdges (D : Set (Sym2 V))) (scale i)) :
    G.Colorable 4 := by
  classical
  apply SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom
  intro A hA
  letI := hA.fintype
  apply Classical.choice
  apply four_colorable_of_deletions A.coe
  intro i
  exact pullback_deletion G A.coe A.hom Subgraph.hom_injective (scale i) i (h i)

/-- Every graph obeying the fixed slow budget is four-colorable. -/
theorem colorable_of_slowBudget {V : Type u} (G : SimpleGraph V)
    (h : ∀ S : Finset V, Repairable G S (slowBudget S.card)) : G.Colorable 4 :=
  colorable_of_deletions G (deletions_of_slowBudget G h)

end Erdos74Proof
