import Submission.DenseDef

/-! # The active part of a sparse-cut partition -/

namespace Erdos184
noncomputable section
open scoped Classical
open Finset
universe u

/-- Passing to the induced graph changes neither shore sizes nor the links across a cut. -/
private theorem sturdy_induce_of_map {V : Type u} {G : SimpleGraph V} {s : ℕ}
    {W : Finset V} {S : Finset W}
    (h : ClusterSturdy G s (S.map (Function.Embedding.subtype _))) :
    ClusterSturdy (G.induce (W : Set V)) s S := by
  classical
  let _ : DecidableEq W := Classical.decEq _
  let e : W ↪ V := Function.Embedding.subtype _
  intro A hA
  have hcut := h (A.map e) (map_subset_map.mpr hA)
  change s * min (A.map e).card (S.map e \ A.map e).card ≤
    (clusterLinks G (A.map e) (S.map e \ A.map e)).card at hcut
  rw [← Finset.map_sdiff] at hcut
  have links (B : Finset W) : clusterLinks G (A.map e) (B.map e) =
      (clusterLinks (G.induce (W : Set V)) A B).map (e.prodMap e) := by
    unfold clusterLinks
    rw [← prodMap_map_product, filter_map]
    rfl
  simpa only [links, card_map] using hcut

/-- Discard the singleton blocks of a sparse-cut partition. Their vertices are paid for by
exceptional ordered links; every surviving fiber retains its expansion in the induced graph. -/
theorem active_partition {V : Type u} [Fintype V] (G : SimpleGraph V) (s d : ℕ)
    (hd : ∀ x, d ≤ G.degree x) :
    ∃ (W : Finset V) (P : Finset (Finset V)) (cl : W → P),
      (s * P.card ≤ Fintype.card V) ∧
      (d * ((Finset.univ : Finset V) \ W).card ≤
        2 * s * (Fintype.card V * (Fintype.card V).log2)) ∧
      (∀ i : P, ClusterSturdy (G.induce (W : Set V)) s (cell cl i)) ∧
      (∀ i : P, 2 ≤ (cell cl i).card) := by
  classical
  obtain ⟨Q, L, H⟩ := sparseCut_partition G s (univ : Finset V)
  let P := Q.filter fun X => 2 ≤ X.card
  let W := P.biUnion id
  have cover (x : W) : ∃ i : P, x.val ∈ i.val := by
    obtain ⟨X, hX, hx⟩ := mem_biUnion.mp x.property
    exact ⟨⟨X, hX⟩, hx⟩
  choose cl hcl using cover
  have inQ (i : P) : i.val ∈ Q := (mem_filter.mp i.property).1
  have fiber (i : P) : (cell cl i).map (Function.Embedding.subtype _) = i.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨w, hw, rfl⟩ := mem_map.mp hx
      have hm := hcl w
      rw [mem_cell.mp hw] at hm
      exact hm
    · intro hx
      have hw : x ∈ W := mem_biUnion.mpr ⟨i.val, i.property, hx⟩
      let w : W := ⟨x, hw⟩
      have he : cl w = i := Subtype.ext (H.unique _ (inQ _) _ (inQ i) x (hcl w) hx)
      exact mem_map.mpr ⟨w, mem_cell.mpr he, rfl⟩
  refine ⟨W, P, cl, ?_, ?_, ?_, ?_⟩
  · simpa only [card_univ] using active_cluster_count H
  · have discarded : (univ \ W) ⊆ univ.filter (fun x => {x} ∈ Q) := by
      intro x hx
      obtain ⟨X, hX, hxX⟩ := H.cover x (mem_univ x)
      have hn : ¬ 2 ≤ X.card := by
        intro h2
        exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨hX, h2⟩, hxX⟩)
      have he : X = {x} := eq_singleton_iff_unique_mem.mpr
        ⟨hxX, fun y hy => card_le_one.mp (by omega : X.card ≤ 1) y hy x hxX⟩
      exact mem_filter.mpr ⟨mem_univ _, he ▸ hX⟩
    have hd' (x : V) (_ : x ∈ (univ : Finset V)) : d ≤ (univ.filter (G.Adj x)).card := by
      simpa only [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter] using hd x
    exact (Nat.mul_le_mul_left d (card_le_card discarded)).trans
      (by simpa only [card_univ] using singleton_cluster_count H hd')
  · intro i
    apply sturdy_induce_of_map
    rw [fiber]
    exact (H.block _ (inQ i)).2.2
  · intro i
    have h2 : 2 ≤ i.val.card := (mem_filter.mp i.property).2
    rwa [← fiber i, card_map] at h2

end
end Erdos184

#print axioms Erdos184.active_partition
