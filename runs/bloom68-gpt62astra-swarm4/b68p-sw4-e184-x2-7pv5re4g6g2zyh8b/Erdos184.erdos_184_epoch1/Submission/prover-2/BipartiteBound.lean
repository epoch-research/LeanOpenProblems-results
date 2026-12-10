import Submission.BipEven
import Submission.Conversion

/-! # A linear cycle-and-edge decomposition of any bipartite graph

An even core uses at most `2 * |V|` pieces by the winding theorem, and its
forest complement contributes at most `|V|` singleton edges.
-/

namespace Erdos184Aux

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every finite bipartite graph has an edge partition into cycles and single
edges with at most `3 * Fintype.card V` pieces. -/
theorem bipartite_decomposition (G : SimpleGraph V) (hb : G.IsBipartite) :
    ∃ D : Finset G.Subgraph, (∀ P ∈ D, Allowed P) ∧
      IsDecomposition G D ∧ D.card ≤ 3 * Fintype.card V := by
  classical
  obtain ⟨H, hHG, he, hr⟩ := even_core G
  obtain ⟨D, hD, hdec, hc⟩ :=
    Erdos184.Turns.even_bipartite_decomposition H (Colorable.mono_left hHG hb) he
  let L : D → G.Subgraph := fun i ↦ grow hHG i.val
  have ha (i : D) : Allowed (L i) := by
    apply grow_allowed
    unfold Allowed
    convert! hD i.val i.property using 3
  have hd : Pairwise fun i j ↦ Disjoint (L i).edgeSet (L j).edgeSet :=
    fun i j hij ↦ hdec.1 i.prop j.prop (fun h ↦ hij (Subtype.ext h))
  have hu : (⋃ i, (L i).edgeSet) = H.edgeSet := by
    change (⋃ i : D, i.val.edgeSet) = H.edgeSet
    simpa only [Set.iUnion_subtype] using hdec.2
  obtain ⟨W, hW, hpart, hsize⟩ := decomposition_of_pack L ha hd
  refine ⟨W, hW, hpart, ?_⟩
  rw [hu, ← edgeSet_sdiff, Fintype.card_coe] at hsize
  simp only [edgeFinset_card, Set.fintypeCard_eq_ncard] at hr
  omega

open scoped Classical in
/-- The same result with the piece predicate unfolded. -/
theorem bipartite_decomposition_raw (G : SimpleGraph V) (hb : G.IsBipartite) :
    ∃ D : Finset G.Subgraph,
      (∀ P ∈ D, (P.coe.Connected ∧ P.coe.IsRegularOfDegree 2) ∨ P.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧ D.card ≤ 3 * Fintype.card V := by
  obtain ⟨D, hD, hdec, hc⟩ := bipartite_decomposition G hb
  refine ⟨D, ?_, hdec, hc⟩
  intro P hP
  convert! hD P hP using 3

end Erdos184Aux
