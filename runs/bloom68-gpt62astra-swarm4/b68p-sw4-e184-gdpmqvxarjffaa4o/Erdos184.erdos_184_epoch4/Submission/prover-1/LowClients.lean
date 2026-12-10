import Submission.PacketCost

/-!
# Paying for low-degree clients

On a cut side `X` with at least as many neighbors outside as inside at each vertex,
remove the internal edges incident to clients of outside degree less than `16`.
Those edges can be paid for individually.
-/

namespace Erdos184

open SimpleGraph

variable {V : Type*}

/-- Restricting to `X` retains exactly the neighbors in `X` of each vertex in `X`. -/
theorem onVerts_neighborFinset [DecidableEq V] (G : SimpleGraph V) {X : Finset V} {x : V}
    [Fintype (G.neighborSet x)] [Fintype ((onVerts G X).neighborSet x)] (hx : x ∈ X) :
    (onVerts G X).neighborFinset x = G.neighborFinset x ∩ X := by
  ext y
  simp only [mem_neighborFinset, Finset.mem_inter, onVerts_adj, hx, true_and]

variable [Fintype V]

/-- Decompose a finite graph into its individual edges, using one piece per edge. -/
theorem costLE_edgeFinset (G : SimpleGraph V) [Fintype G.edgeSet] :
    CostLE G G.edgeFinset.card := by
  classical
  let S (e : Sym2 V) := fromEdgeSet {e}
  have hedge {e : Sym2 V} (he : e ∈ G.edgeFinset) : (S e).edgeSet = {e} := by
    change (fromEdgeSet {e}).edgeSet = {e}
    rw [edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_singleton_left]
    exact G.not_isDiag_of_mem_edgeFinset he
  have hd : (G.edgeFinset : Set (Sym2 V)).PairwiseDisjoint S := by
    intro e he f hf hne
    change Disjoint (S e) (S f)
    rw [← disjoint_edgeSet, hedge he, hedge hf]
    exact Set.disjoint_singleton.mpr hne
  have hc (e : Sym2 V) (he : e ∈ G.edgeFinset) : CostLE (S e) 1 := by
    have hg : Good (S e) := by
      apply Or.inr
      apply Finset.card_eq_one.mpr
      refine ⟨e, Finset.coe_injective ?_⟩
      simpa only [coe_edgeFinset, Finset.coe_singleton] using hedge he
    refine ⟨{⊤}, ?_, by simp [IsDecomposition], by simp⟩
    simpa using hg.of_iso (Subgraph.topIso (G := S e)).symm
  have hsup : G.edgeFinset.sup S = G := by
    simp only [Finset.sup_eq_iSup, S, mem_edgeFinset, biSup_fromEdgeSet_singleton_eq]
  simpa only [hsup, Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_one] using
    CostLE.finset_sup G.edgeFinset hd hc

open scoped Classical in
/-- Every edge internal to `X` but not internal to `A` can be charged to an endpoint in
`X \ A`. Counting all incidences at these endpoints gives an upper bound. -/
theorem card_edgeFinset_onVerts_sdiff_le_sum_degree (G : SimpleGraph V) (X A : Finset V) :
    (onVerts G X \ onVerts G A).edgeFinset.card ≤ ∑ x ∈ X \ A, (onVerts G X).degree x := by
  let H := onVerts G X
  have cover : (H \ onVerts G A).edgeFinset ⊆ (X \ A).biUnion (fun x ↦ H.incidenceFinset x) := by
    intro e
    induction e using Sym2.ind with
    | h u v =>
      intro he
      have huv : (H \ onVerts G A).Adj u v := mem_edgeFinset.mp he
      obtain ⟨hG, huX, hvX⟩ := onVerts_adj.mp huv.1
      apply Finset.mem_biUnion.mpr
      by_cases huA : u ∈ A
      · have hvA : v ∉ A := fun hv ↦ huv.2 (onVerts_adj.mpr ⟨hG, huA, hv⟩)
        exact ⟨v, Finset.mem_sdiff.mpr ⟨hvX, hvA⟩,
          (H.mem_incidenceFinset v _).mpr (H.mk'_mem_incidenceSet_right_iff.mpr huv.1)⟩
      · exact ⟨u, Finset.mem_sdiff.mpr ⟨huX, huA⟩,
          (H.mem_incidenceFinset u _).mpr (H.mk'_mem_incidenceSet_left_iff.mpr huv.1)⟩
  calc
    _ ≤ _ := Finset.card_le_card cover
    _ ≤ ∑ x ∈ X \ A, (H.incidenceFinset x).card := Finset.card_biUnion_le
    _ = _ := by simp only [card_incidenceFinset_eq_degree, H]

open scoped Classical in
/-- Pay for internal edges touching a low client. The graph still to handle is supported
on the high clients, and their outside degrees remain upper bounds on their degrees there. -/
theorem pay_low_clients (G : SimpleGraph V) (X : Finset V)
    (hlocal : ∀ x ∈ X, (G.neighborFinset x ∩ X).card ≤ (G.neighborFinset x \ X).card) :
    let d := fun x : V ↦ (G.neighborFinset x \ X).card
    let A := X.filter fun x ↦ 16 ≤ d x
    let F := onVerts G A
    let lowPart := onVerts G X \ F
    CostLE lowPart (16 * X.card) ∧ F.support ⊆ (A : Set V) ∧ ∀ x ∈ A, F.degree x ≤ d x := by
  intro d A F lowPart
  have hAX : A ⊆ X := Finset.filter_subset ..
  have internal {x : V} (hx : x ∈ X) : (onVerts G X).degree x ≤ d x := by
    rw [← card_neighborFinset_eq_degree, onVerts_neighborFinset G hx]
    exact hlocal x hx
  refine ⟨(costLE_edgeFinset lowPart).mono ?_, support_onVerts_subset G A, ?_⟩
  · calc
      lowPart.edgeFinset.card ≤ ∑ x ∈ X \ A, (onVerts G X).degree x :=
        card_edgeFinset_onVerts_sdiff_le_sum_degree G X A
      _ ≤ (X \ A).card * 16 := by
        apply Finset.sum_le_card_nsmul
        intro x hx
        obtain ⟨hxX, hxA⟩ := Finset.mem_sdiff.mp hx
        have hd : d x < 16 := lt_of_not_ge fun h ↦ hxA (Finset.mem_filter.mpr ⟨hxX, h⟩)
        exact (internal hxX).trans hd.le
      _ ≤ X.card * 16 := Nat.mul_le_mul_right 16 (Finset.card_le_card Finset.sdiff_subset)
      _ = 16 * X.card := Nat.mul_comm ..
  · intro x hx
    change ((onVerts G A).neighborFinset x).card ≤ d x
    rw [onVerts_neighborFinset G hx]
    exact (Finset.card_le_card (Finset.inter_subset_inter_left hAX)).trans (hlocal x (hAX hx))

end Erdos184
