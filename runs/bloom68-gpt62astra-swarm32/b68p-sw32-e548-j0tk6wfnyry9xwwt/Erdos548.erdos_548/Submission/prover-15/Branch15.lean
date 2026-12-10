import FormalConjecturesUtil

/-! Cutting any edge of a tree gives two induced trees joined by that one edge. -/
namespace Erdos548.Main15
open SimpleGraph

lemma branch_cut {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {r s : V} (e : T.Adj r s) :
    ∃ S : Set V, r ∈ S ∧ s ∉ S ∧ (T.induce S).IsTree ∧ (T.induce Sᶜ).IsTree ∧
      ∀ a ∈ S, ∀ b ∉ S, T.Adj a b → a = r ∧ b = s := by
  classical
  let H := T.deleteEdges {s(r,s)}
  let C := H.connectedComponentMk r
  let D := H.connectedComponentMk s
  have hnr : ¬H.Reachable r s := isBridge_iff.mp <| isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic e
  have hne : C ≠ D := mt ConnectedComponent.exact hnr
  have hpart (v : V) : v ∈ C.supp ∨ v ∈ D.supp := by
    have ht := (T.reachable_iff_reflTransGen r v).mp (hT.connected r v)
    induction ht with
    | refl => exact Or.inl rfl
    | @tail a b _ hab ih =>
      by_cases eq : s(a,b) = s(r,s)
      · rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr rfl
        · exact Or.inl rfl
      · have hab' : H.Adj a b := deleteEdges_adj.mpr ⟨hab, eq⟩
        exact ih.imp (C.mem_supp_congr_adj hab').mp (D.mem_supp_congr_adj hab').mp
  have hc : C.suppᶜ = D.supp := by
    ext v
    exact ⟨fun hv => (hpart v).resolve_left hv,
      fun hv h => hne (ConnectedComponent.eq_of_common_vertex h hv)⟩
  have hct (E : H.ConnectedComponent) : (T.induce E.supp).IsTree :=
    ⟨E.connected_toSimpleGraph.mono (fun _ _ ha => (show H ≤ T from deleteEdges_le _) (show H.Adj _ _ from ha)), hT.isAcyclic.induce _⟩
  have hs : s ∉ C.supp := fun h => hne h.symm
  refine ⟨C.supp, rfl, hs, hct C, hc ▸ hct D, ?_⟩
  intro x hx y hy hxy
  have hh : s(x,y) = s(r,s) := by
    by_contra hn
    exact hy ((C.mem_supp_congr_adj (deleteEdges_adj.mpr ⟨hxy, hn⟩)).mp hx)
  rcases Sym2.eq_iff.mp hh with h | ⟨rfl, rfl⟩
  · exact h
  · exact (hs hx).elim

end Erdos548.Main15
