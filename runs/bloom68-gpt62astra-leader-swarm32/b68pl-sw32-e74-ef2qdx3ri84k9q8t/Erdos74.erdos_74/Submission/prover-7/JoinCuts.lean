import FormalConjecturesUtil

/-! # Coloring the endpoint set separately from the remaining vertices. -/
namespace Erdos74
open SimpleGraph

theorem colorable_four_of_endpoint_subgraph {V : Type*} (G : SimpleGraph V)
    (S C : Set V) (E : Set (Sym2 V))
    (hend : ∀ e ∈ E, ∀ x ∈ e, x ∈ C)
    (hin : (G.induce (S ∩ C)).IsBipartite)
    (hout : ((G.deleteEdges E).induce S).IsBipartite) : (G.induce S).Colorable 4 := by
  classical
  obtain ⟨a⟩ := hin
  obtain ⟨b⟩ := hout
  let c (x : S) : Fin 2 ⊕ Fin 2 :=
    if h : x.val ∈ C then .inl (a ⟨x.val, x.property, h⟩) else .inr (b x)
  refine ⟨Coloring.mk (fun x ↦ finSumFinEquiv (c x)) ?_⟩
  intro x y hxy heq
  have h := finSumFinEquiv.injective heq
  by_cases hx : x.val ∈ C <;> by_cases hy : y.val ∈ C
  · simp only [c, dif_pos hx, dif_pos hy, Sum.inl.injEq] at h
    exact a.valid (show (G.induce (S ∩ C)).Adj ⟨x.val, x.property, hx⟩
      ⟨y.val, y.property, hy⟩ from hxy) h
  · simp [c, hx, hy] at h
  · simp [c, hx, hy] at h
  · simp only [c, dif_neg hx, dif_neg hy, Sum.inr.injEq] at h
    apply b.valid (v := x) (w := y) ?_ h
    apply SimpleGraph.deleteEdges_adj.mpr
    exact ⟨hxy, fun he ↦ hx (hend _ he _ (Sym2.mem_mk_left x.val y.val))⟩

end Erdos74
