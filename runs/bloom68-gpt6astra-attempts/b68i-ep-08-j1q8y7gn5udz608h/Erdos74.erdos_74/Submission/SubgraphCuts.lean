import Submission.Cuts

/-! Finite edge deletion bounds on the subgraphs used in the specification. -/

namespace Erdos74Finite
open SimpleGraph
universe u
variable {V : Type u} {G : SimpleGraph V}

lemma subgraph_edge_subset_pairs (A : G.Subgraph) :
    A.edgeSet ⊆ (fun p : V × V => s(p.1, p.2)) '' (A.verts ×ˢ A.verts) := by
  intro e he
  induction e using Sym2.ind with
  | h a b =>
    exact ⟨(a, b), ⟨A.edge_vert he, A.edge_vert he.symm⟩, rfl⟩

lemma subgraph_edges_finite (A : G.Subgraph) (h : A.verts.Finite) : A.edgeSet.Finite :=
  ((h.prod h).image _).subset (subgraph_edge_subset_pairs A)

lemma subgraph_edges_le_square (A : G.Subgraph) (h : A.verts.Finite) :
    A.edgeSet.ncard ≤ A.verts.ncard ^ 2 := by
  calc
    A.edgeSet.ncard ≤ ((fun p : V × V => s(p.1, p.2)) ''
        (A.verts ×ˢ A.verts)).ncard :=
      Set.ncard_le_ncard (subgraph_edge_subset_pairs A) ((h.prod h).image _)
    _ ≤ (A.verts ×ˢ A.verts).ncard := Set.ncard_image_le (h.prod h)
    _ = A.verts.ncard ^ 2 := by rw [Set.ncard_prod, pow_two]

lemma subgraph_delete_all_bipartite (A : G.Subgraph) :
    IsBipartite (A.deleteEdges A.edgeSet).coe := by
  refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩
  intro v w h
  exact (h.2 h.1).elim

lemma subgraph_cuts_of_delete (A : G.Subgraph) [Finite A.verts]
    (E : Set (Sym2 V)) (hE : E ⊆ A.edgeSet)
    (hbip : IsBipartite (A.deleteEdges E).coe) :
    Cuts A.coe E.ncard := by
  classical
  have hfin : E.Finite := (subgraph_edges_finite A (Set.finite_coe_iff.mp inferInstance)).subset hE
  let c : (A.deleteEdges E).coe.Coloring Bool := hbip.toColoring (by simp)
  have hsub : (badEdges A.coe c).image (Sym2.map (Subtype.val : A.verts → V)) ⊆
      hfin.toFinset := by
    intro e he
    obtain ⟨e, he_bad, rfl⟩ := Finset.mem_image.mp he
    induction e using Sym2.ind with
    | h v w =>
      obtain ⟨hvw, hcw⟩ := (mem_badEdges A.coe c v w).mp he_bad
      apply hfin.mem_toFinset.mpr
      change s(v.val, w.val) ∈ E
      by_contra hnot
      exact c.valid ⟨hvw, hnot⟩ hcw
  refine ⟨c, ?_⟩
  calc
    (badEdges A.coe c).card =
        ((badEdges A.coe c).image (Sym2.map (Subtype.val : A.verts → V))).card :=
      (Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
    _ ≤ hfin.toFinset.card := Finset.card_le_card hsub
    _ = E.ncard := (Set.ncard_eq_toFinset_card E hfin).symm

end Erdos74Finite
