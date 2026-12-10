import Submission.Core

/-! # Adding budgets of edge-disjoint spanning graphs -/

open SimpleGraph Finset

namespace EGSolve.Pool

variable {V : Type*} {P Q : SimpleGraph V}

/-- Change only the ambient graph, keeping the actual vertices and edges of each piece. -/
private def inAmbient (h : P ≤ Q) (H : P.Subgraph) : Q.Subgraph where
  verts := H.verts
  Adj := H.Adj
  adj_sub ha := h (H.adj_sub ha)
  edge_vert := H.edge_vert
  symm := H.symm

variable [Fintype V]

open Classical in
private lemma budget_family (h : P ≤ Q) {p : ℕ} (paid : Budget P p) :
    ∃ U : Finset Q.Subgraph, (∀ H ∈ U, EG184Reduction.Piece H.coe) ∧
      (U : Set Q.Subgraph).PairwiseDisjoint (·.edgeSet) ∧
      (⋃ H ∈ U, H.edgeSet) = P.edgeSet ∧ U.card ≤ p := by
  obtain ⟨S, good, dec, bound⟩ := paid
  refine ⟨S.image (inAmbient h), ?_, ?_, ?_, card_image_le.trans bound⟩
  · intro H hH
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hH
    exact good X hX
  · intro H hH K hK hne
    obtain ⟨X, hX, rfl⟩ := mem_image.mp (show H ∈ S.image (inAmbient h) from hH)
    obtain ⟨Y, hY, rfl⟩ := mem_image.mp (show K ∈ S.image (inAmbient h) from hK)
    exact dec.1 hX hY (fun hxy => hne (congrArg (inAmbient h) hxy))
  · rw [set_biUnion_finset_image]
    exact dec.2

/-- Combine two piece decompositions on the same vertex type. Their edges must be
disjoint; there is no disjointness requirement on their vertex sets. -/
theorem budget_sup_of_disjoint {p q : ℕ} (hd : Disjoint P Q) (hp : Budget P p) (hq : Budget Q q) :
    Budget (P ⊔ Q) (p + q) := by
  classical
  obtain ⟨U, gu, du, eu, bu⟩ := budget_family (Q := P ⊔ Q) le_sup_left hp
  obtain ⟨W, gw, dw, ew, bw⟩ := budget_family (Q := P ⊔ Q) le_sup_right hq
  have cross : Disjoint (⋃ H ∈ U, H.edgeSet) (⋃ H ∈ W, H.edgeSet) := by
    rw [eu, ew]; exact disjoint_edgeSet.mpr hd
  refine ⟨U ∪ W, ?_, ⟨?_, ?_⟩, (card_union_le ..).trans (Nat.add_le_add bu bw)⟩
  · intro H hH
    exact (mem_union.mp hH).elim (gu H) (gw H)
  · rw [coe_union, Set.pairwiseDisjoint_union]
    exact ⟨du, dw, fun X hX Y hY _ => cross.mono
      (fun _ he => Set.mem_iUnion₂.mpr ⟨X, hX, he⟩)
      (fun _ he => Set.mem_iUnion₂.mpr ⟨Y, hY, he⟩)⟩
  · rw [set_biUnion_union, eu, ew, edgeSet_sup]

/-- Taking the union of spanning graphs adds at most their maximum degrees. -/
theorem maxDegree_sup_le_add (P Q : SimpleGraph V) [DecidableRel P.Adj] [DecidableRel Q.Adj]
    [dSup : DecidableRel (P ⊔ Q).Adj] : (P ⊔ Q).maxDegree ≤ P.maxDegree + Q.maxDegree := by
  classical
  apply maxDegree_le_of_forall_degree_le
  intro v
  calc (P ⊔ Q).degree v = (P.neighborFinset v ∪ Q.neighborFinset v).card := by
         rw [degree, neighborFinset_sup]
       _ ≤ P.degree v + Q.degree v := card_union_le ..
       _ ≤ P.maxDegree + Q.maxDegree :=
         Nat.add_le_add (P.degree_le_maxDegree v) (Q.degree_le_maxDegree v)

end EGSolve.Pool
