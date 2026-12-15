import Submission.VertexEdgeConflict

/-!
# Extending a locally conflict-free partial embedding

A fixed finite collection of already used vertices and physical edges rules
out only a bounded number of neighbors of any prescribed vertex.  This is
local control: the same vertex or edge may conflict with arbitrarily many
objects elsewhere in the host.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571LocalConflictExtension

open E571EdgeConflict E571VertexEdgeConflict

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)

/-- A local vertex-conflict bound survives passing to a spanning subgraph. -/
theorem locallyVertexBounded_of_le (H : SimpleGraph V) [DecidableRel H.Adj]
    (hle : H ≤ G) (qV : ℕ) (hV : LocallyVertexBounded G RV qV) :
    LocallyVertexBounded H RV qV := by
  classical
  intro z v
  have hsub : ((H.neighborFinset v).filter (RV z)) ⊆
      ((G.neighborFinset v).filter (RV z)) := by
    intro w hw
    obtain ⟨hwN, hwR⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v w).mpr
      (hle ((H.mem_neighborFinset v w).mp hwN)), hwR⟩
  exact (Finset.card_le_card hsub).trans (hV z v)

/-- A jointly clean copy in a spanning subgraph is jointly clean in the
original graph for the same two relations. -/
theorem jointCleanCopy_of_le {U : Type*} (F : SimpleGraph U) (H : SimpleGraph V)
    (hle : H ≤ G) (hcopy : JointCleanCopy H RV RE F) : JointCleanCopy G RV RE F := by
  obtain ⟨f, hv, he⟩ := hcopy
  let i : SimpleGraph.Copy H G := SimpleGraph.Copy.ofLE H G hle
  exact ⟨i.comp f, hv, he⟩

/-- If the degree of `x` exceeds the displayed local-exclusion budget,
there is a neighbor outside `S`, not vertex-conflicting with any member
of `S`, whose new physical edge does not conflict with any edge in `A`.
Every edge of `A` must be a physical edge of the host; no global bound on
its conflicts is used. -/
theorem exists_safe_neighbor (qV qE : ℕ)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (x : V) (S : Finset V) (A : Finset (Sym2 V))
    (hA : ∀ e ∈ A, e ∈ G.edgeSet)
    (hdegree : S.card + S.card*qV + A.card*qE < G.degree x) :
    ∃ y, G.Adj x y ∧ y ∉ S ∧ (∀ z ∈ S, ¬ RV z y) ∧
      (∀ e ∈ A, ¬ RE e s(x,y)) := by
  classical
  let N := G.neighborFinset x
  let Bv (z : V) : Finset V := N.filter (RV z)
  let Be (e : Sym2 V) : Finset V := N.filter (fun y => RE e s(x,y))
  let bad := S ∪ S.biUnion Bv ∪ A.biUnion Be
  have hBv (z : V) : (Bv z).card ≤ qV := hV z x
  have hBe (e : Sym2 V) (he : e ∈ A) : (Be e).card ≤ qE := hE e (hA e he) x
  have hvcard : (S.biUnion Bv).card ≤ S.card*qV :=
    Finset.card_biUnion_le_card_mul S Bv qV (fun z _ => hBv z)
  have hecard : (A.biUnion Be).card ≤ A.card*qE :=
    Finset.card_biUnion_le_card_mul A Be qE (fun e he => hBe e he)
  have hbad : bad.card ≤ S.card + S.card*qV + A.card*qE := by
    have h₁ := Finset.card_union_le S (S.biUnion Bv)
    have h₂ := Finset.card_union_le (S ∪ S.biUnion Bv) (A.biUnion Be)
    dsimp only [bad]
    omega
  have hlt : bad.card < N.card := by
    have hN : N.card = G.degree x := G.card_neighborFinset_eq_degree x
    omega
  have hnot : ¬ N ⊆ bad := fun hsub => (not_lt_of_ge (Finset.card_le_card hsub)) hlt
  obtain ⟨y, hyN, hynot⟩ := Finset.not_subset.mp hnot
  refine ⟨y, (G.mem_neighborFinset x y).mp hyN, ?_, ?_, ?_⟩
  · intro hyS
    apply hynot
    simp [bad, hyS]
  · intro z hz hrel
    apply hynot
    have hyB : y ∈ S.biUnion Bv := Finset.mem_biUnion.mpr
      ⟨z, hz, Finset.mem_filter.mpr ⟨hyN, hrel⟩⟩
    simp [bad, hyB]
  · intro e he hrel
    apply hynot
    have hyB : y ∈ A.biUnion Be := Finset.mem_biUnion.mpr
      ⟨e, he, Finset.mem_filter.mpr ⟨hyN, hrel⟩⟩
    simp [bad, hyB]

end E571LocalConflictExtension
