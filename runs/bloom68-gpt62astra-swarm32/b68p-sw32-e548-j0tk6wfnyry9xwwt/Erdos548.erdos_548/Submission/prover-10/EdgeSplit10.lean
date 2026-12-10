import FormalConjecturesUtil

/-! # Cutting and inducting on rooted trees. -/

namespace Erdos548.EdgeSplit10
open SimpleGraph

/-- Splitting a tree at an edge gives two rooted induced subtrees, with the
original edge the only edge between their vertex sets. -/
theorem tree_edge_split {V : Type*} {T : SimpleGraph V} (ht : T.IsTree)
    {a b : V} (hab : T.Adj a b) :
    ∃ S : Set V, a ∈ S ∧ b ∉ S ∧ (T.induce S).IsTree ∧ (T.induce Sᶜ).IsTree ∧
      ∀ {x y : V}, x ∈ S → y ∉ S → T.Adj x y → x = a ∧ y = b := by
  classical
  let H := T.deleteEdges {s(a,b)}
  let A := H.connectedComponentMk a
  let B := H.connectedComponentMk b
  have hne : ¬H.Reachable a b := (isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic hab)
  have hA : a ∈ A.supp := rfl
  have hB : b ∈ B.supp := rfl
  have hne' : b ∉ A.supp := fun h => hne (A.reachable_of_mem_supp hA h)
  have hcross {x y : V} (hxy : T.Adj x y) :
      H.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    by_cases h : s(x,y) = s(a,b)
    · right; exact Sym2.eq_iff.mp h
    · left; exact deleteEdges_adj.mpr ⟨hxy, h⟩
  have hcover (x : V) : x ∈ A.supp ∨ x ∈ B.supp := by
    have p := (reachable_iff_reflTransGen _ _).mp (ht.connected a x)
    induction p with
    | refl => exact Or.inl hA
    | tail _ he ih =>
      rcases hcross he with e | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ih.elim (fun h => Or.inl (A.mem_supp_of_adj_mem_supp h e))
          (fun h => Or.inr (B.mem_supp_of_adj_mem_supp h e))
      · exact Or.inr hB
      · exact Or.inl hA
  have hcomp : A.suppᶜ = B.supp := by
    ext x
    constructor
    · exact fun h => (hcover x).resolve_left h
    · intro hb ha
      exact hne ((A.reachable_of_mem_supp hA ha).trans (B.reachable_of_mem_supp hb hB))
  have conn (C : H.ConnectedComponent) : (T.induce C.supp).Connected :=
    C.connected_toSimpleGraph.mono (fun _ _ h => (T.deleteEdges_le _) h)
  refine ⟨A.supp, hA, hne', ⟨conn A, ht.isAcyclic.induce _⟩, ?_, ?_⟩
  · rw [hcomp]; exact ⟨conn B, ht.isAcyclic.induce _⟩
  · intro x y hx hy hxy
    rcases hcross hxy with e | h | ⟨rfl, rfl⟩
    · exact (hy (A.mem_supp_of_adj_mem_supp hx e)).elim
    · exact h
    · exact (hne' hx).elim

end Erdos548.EdgeSplit10
