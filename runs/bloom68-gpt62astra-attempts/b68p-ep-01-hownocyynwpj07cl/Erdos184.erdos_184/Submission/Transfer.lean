import Submission.TransferPieces

/-! # Transferring a uniform `Sol` bound to finite simple graphs -/

namespace EG184
open SimpleGraph

namespace TransferProof
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- A partial decomposition still lives in the original graph. Its union covers
precisely the ambient edges whose labels belong to `E`. -/
private structure Family (f : V ↪ ℕ) (E : Edges) (k : ℕ) (D : Finset G.Subgraph) : Prop where
  good : ∀ H ∈ D, Good H
  disj : (D : Set G.Subgraph).PairwiseDisjoint Subgraph.edgeSet
  cover : ∀ e : Sym2 V, (∃ H ∈ D, e ∈ H.edgeSet) ↔ f.sym2Map e ∈ E
  card_le : D.card ≤ k

private lemma single_family {f : V ↪ ℕ} {E : Edges} (H : G.Subgraph) (hg : Good H)
    (ht : ∀ e : Sym2 V, e ∈ H.edgeSet ↔ f.sym2Map e ∈ E) : Family f E 1 {H} :=
  ⟨by simpa using hg, by simp, by simpa using ht, by simp⟩

open scoped Classical in
private lemma union_family {f : V ↪ ℕ} {A B : Edges} {a b : ℕ} {X Y : Finset G.Subgraph}
    (hab : Disjoint A B) (hx : Family f A a X) (hy : Family f B b Y) :
    Family f (A ∪ B) (a + b) (X ∪ Y) := by
  refine ⟨?_, ?_, ?_, (Finset.card_union_le X Y).trans (Nat.add_le_add hx.card_le hy.card_le)⟩
  · intro H hm
    rcases Finset.mem_union.mp hm with h | h
    · exact hx.good H h
    · exact hy.good H h
  · rw [Finset.coe_union]
    apply hx.disj.union hy.disj
    intro H hH K hK _
    apply Set.disjoint_left.mpr
    intro e heH heK
    exact Finset.disjoint_left.mp hab ((hx.cover e).mp ⟨H,hH,heH⟩) ((hy.cover e).mp ⟨K,hK,heK⟩)
  · intro e
    simp only [Finset.mem_union, or_and_right, exists_or, hx.cover, hy.cover]

private lemma family_of_sol (f : V ↪ ℕ) {E : Edges} {k : ℕ} (hs : Sol E k)
    (hE : E ⊆ encoded G f) : ∃ D : Finset G.Subgraph, Family f E k D := by
  classical
  induction hs with
  | empty => exact ⟨∅, ⟨by simp, by simp, by simp, by simp⟩⟩
  | edge x y _ =>
    obtain ⟨H,hg,ht⟩ := edge_piece f (hE (Finset.mem_singleton_self s(x,y)))
    exact ⟨{H}, single_family H hg ht⟩
  | cycle l hd hl =>
    obtain ⟨H,hg,ht⟩ := cycle_piece f l hd hl hE
    exact ⟨{H}, single_family H hg ht⟩
  | join hab _ _ ihA ihB =>
    obtain ⟨X,hx⟩ := ihA (Finset.union_subset_left hE)
    obtain ⟨Y,hy⟩ := ihB (Finset.union_subset_right hE)
    exact ⟨X ∪ Y, union_family hab hx hy⟩
  | mono h _ ih =>
    obtain ⟨D,hD⟩ := ih hE
    exact ⟨D, ⟨hD.good, hD.disj, hD.cover, hD.card_le.trans h⟩⟩

end TransferProof

open TransferProof
open scoped Classical in
/-- A uniform linear bound for the labelled edge-set problem gives the same
bound for decompositions of arbitrary finite simple graphs. -/
theorem transfer {c : ℕ}
    (hc : ∀ (E : Edges) (W : Finset ℕ), On E W → Sol E (c * W.card))
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      SimpleGraph.IsDecomposition G D ∧ D.card ≤ c * Fintype.card V := by
  let f : V ↪ ℕ := (Fintype.equivFin V).toEmbedding.trans Fin.valEmbedding
  obtain ⟨D,hD⟩ := family_of_sol f (hc _ _ (encoded_on G f)) (Finset.Subset.refl _)
  refine ⟨D, hD.good, ⟨hD.disj, ?_⟩, ?_⟩
  · ext e
    simpa only [Set.mem_iUnion₂, exists_prop] using (hD.cover e).trans (mem_encoded f e)
  · simpa using hD.card_le

end EG184
