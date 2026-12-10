import Submission.Core
/-! ## Transferring four-colorability from finite graphs to the full graph -/
namespace E74
universe u v
open SimpleGraph

theorem repair_comap_embedding {V : Type u} {V' : Type v} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {W : Finset V'} {k : ℕ} (i : V' ↪ V)
    (hi : ∀ {x y}, G'.Adj x y → G.Adj (i x) (i y))
    (hr : Repair G (W.map i) k) : Repair G' W k := by
  classical
  obtain ⟨D,hD,c,hc⟩ := hr
  let j := i.sym2Map
  refine ⟨D.preimage j j.injective.injOn, ?_, c ∘ i, ?_⟩
  · rw [Finset.card_preimage]
    exact (Finset.card_filter_le _ _).trans hD
  · intro x y hx hy hxy hxe
    exact hc (Finset.mem_map_of_mem i hx) (Finset.mem_map_of_mem i hy) (hi hxy)
      (fun he ↦ hxe (Finset.mem_preimage.2 he))

theorem finite_repair_transfer (f : ℕ → ℕ) (q : ℕ)
    (hfin : ∀ {V' : Type u} [Fintype V'] (G' : SimpleGraph V'),
      (∀ W, Repair G' W (f W.card)) → G'.Colorable q)
    {V : Type u} (G : SimpleGraph V) (hr : ∀ W, Repair G W (f W.card)) : G.Colorable q := by
  classical
  apply SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom
  intro A hA
  letI := hA.fintype
  apply Classical.choice (hfin _ ?_)
  intro W
  let i : A.verts ↪ V := .subtype _
  apply repair_comap_embedding i (A.coe_adj_sub _ _ ·)
  simpa using hr (W.map i)
end E74
