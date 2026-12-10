import Submission.TreeFamilies

/-! # Cutting a tree at an edge -/

open SimpleGraph

namespace Erdos548.Lists

/-- Deleting an edge of a tree gives two induced trees joined only by that edge. -/
theorem exists_cut_of_adj {U : Type} [Fintype U] {T : SimpleGraph U} (ht : T.IsTree)
    {r t : U} (e : T.Adj r t) :
    ∃ S : Set U, r ∈ S ∧ t ∈ Sᶜ ∧ (T.induce S).IsTree ∧ (T.induce Sᶜ).IsTree ∧
      ∀ (a b : U), a ∈ S → b ∈ Sᶜ → T.Adj a b → a = r ∧ b = t := by
  classical
  let D := T.deleteEdges {s(r, t)}
  let L := D.connectedComponentMk r
  let R := D.connectedComponentMk t
  have hbridge := isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic e
  have hLR : L ≠ R := fun h => isBridge_iff.mp hbridge (ConnectedComponent.exact h)
  -- Each step stays in its component, unless it is the deleted edge itself.
  have cover (u : U) : u ∈ L.supp ∨ u ∈ R.supp := by
    have hw := (T.reachable_iff_reflTransGen r u).mp (ht.connected r u)
    induction hw with
    | refl => exact Or.inl rfl
    | @tail v w _ hvw ih =>
      by_cases he : s(v, w) = s(r, t)
      · rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inr rfl
        · exact Or.inl rfl
      · have hd : D.Adj v w := deleteEdges_adj.mpr ⟨hvw, he⟩
        exact ih.imp (L.mem_supp_congr_adj hd).mp (R.mem_supp_congr_adj hd).mp
  have hcompl : L.suppᶜ = R.supp := by
    ext u
    exact ⟨(cover u).resolve_left, fun hR hL => hLR (ConnectedComponent.eq_of_common_vertex hL hR)⟩
  have componentTree (C : D.ConnectedComponent) : (T.induce C.supp).IsTree := by
    have hle : D.induce C.supp ≤ T.induce C.supp :=
      comap_monotone (Function.Embedding.subtype _) (deleteEdges_le _)
    exact ⟨C.connected_toSimpleGraph.mono hle, ht.isAcyclic.induce _⟩
  refine ⟨L.supp, rfl, ?_, componentTree L, ?_, ?_⟩
  · rw [hcompl]; rfl
  · rw [hcompl]; exact componentTree R
  · intro a b ha hb hab
    have he : s(a, b) = s(r, t) := by
      by_contra h
      have hd : D.Adj a b := deleteEdges_adj.mpr ⟨hab, h⟩
      exact hb (L.mem_supp_of_adj_mem_supp ha hd)
    rcases Sym2.eq_iff.mp he with h | ⟨_, rfl⟩
    · exact h
    · exact (hb rfl).elim

end Erdos548.Lists
