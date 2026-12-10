import Submission.Lovasz.Forest
import Submission.Lovasz.Absorption
import Submission.Lovasz.Insertion

/-! The all-odd case of Lovász's path-decomposition theorem. -/

open SimpleGraph

namespace Lovasz

private noncomputable local instance (priority := 2000) oddAdjDecidable
    {W : Type*} (G : SimpleGraph W) : DecidableRel G.Adj :=
  fun _ _ => Classical.propDecidable _

namespace AllOddAux

variable {V : Type*} [Fintype V]

lemma degree_sup_of_disjoint {G H : SimpleGraph V} (h : Disjoint G H) (v : V) :
    (G ⊔ H).degree v = G.degree v + H.degree v := by
  classical
  simp only [degree, neighborFinset_sup]
  exact Finset.card_union_of_disjoint (disjoint_neighborFinset_of_disjoint _ _ _ h)

lemma isCycles_even_degree {G : SimpleGraph V} (hG : G.IsCycles) (v : V) :
    Even (G.degree v) := by
  classical
  by_cases h : (G.neighborSet v).Nonempty
  · have hd : G.degree v = 2 := by
      simpa [Set.ncard_eq_toFinset_card', degree, neighborFinset] using hG h
    simp [hd]
  · have hd : G.degree v = 0 := by
      simp only [Set.not_nonempty_iff_eq_empty] at h
      simp [degree, neighborFinset, h]
    simp [hd]

end AllOddAux

open scoped Classical in
/-- A finite graph with all vertex degrees odd has an edge partition into
simple nonempty paths with each vertex appearing as an endpoint exactly once. -/
theorem all_odd_path_decomposition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hodd : ∀ v, Odd (G.degree v)) :
    ∃ k, ∃ P : Fin k → PathPiece V,
      Covers P G.edgeFinset ∧ ∀ v, endpointCount P v = 1 := by
  classical
  have main : ∀ m : ℕ, ∀ G : SimpleGraph V, G.edgeFinset.card = m →
      (∀ v, Odd (G.degree v)) →
      ∃ k, ∃ P : Fin k → PathPiece V,
        Covers P G.edgeFinset ∧ ∀ v, endpointCount P v = 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro G hm hodd
      by_cases hacyc : G.IsAcyclic
      · obtain ⟨k, P, hP, hend⟩ := forest_path_decomposition G hacyc
        refine ⟨k, P, hP, fun v => ?_⟩
        simpa [hodd v] using hend v
      · obtain ⟨v, p, hp⟩ : ∃ v, ∃ p : G.Walk v v, p.IsCycle := by
          simpa only [SimpleGraph.IsAcyclic, not_forall, not_not] using hacyc
        let C : SimpleGraph V := p.toSubgraph.spanningCoe
        have hCG : C ≤ G := p.toSubgraph.spanningCoe_le
        have hC : ∀ w, Even (C.degree w) :=
          AllOddAux.isCycles_even_degree hp.isCycles_spanningCoe_toSubgraph
        have hdisj : Disjoint (G \ C) C := disjoint_sdiff_self_left
        have hGCeq : (G \ C) ⊔ C = G := sdiff_sup_cancel hCG
        have hodd' : ∀ w, Odd ((G \ C).degree w) := by
          intro w
          have hd := AllOddAux.degree_sup_of_disjoint hdisj w
          rw [hGCeq] at hd
          have ho := hodd w
          rw [hd] at ho
          simpa [Nat.odd_add, hC w] using ho
        have hCne : C.edgeFinset.Nonempty := by
          obtain ⟨e, he⟩ := p.edges.exists_mem_of_ne_nil (by simpa using hp.not_nil)
          exact ⟨e, by simpa [C, Subgraph.edgeSet_spanningCoe] using he⟩
        have hlt : (G \ C).edgeFinset.card < m := by
          rw [← hm, edgeFinset_sdiff]
          exact Finset.card_lt_card (Finset.sdiff_ssubset (edgeFinset_mono hCG) hCne)
        obtain ⟨k, P, hP, hend⟩ := ih _ hlt (G \ C) (by
          simp only [SimpleGraph.edgeFinset, Set.toFinset_card, ← Nat.card_eq_fintype_card]) hodd'
        have hP' : Covers P (G \ C).edgeFinset := by
          refine ⟨fun e => ?_, hP.2⟩
          simpa only [SimpleGraph.mem_edgeFinset] using hP.1 e
        have hCed : C.edgeFinset = p.edges.toFinset := by
          ext e
          simp [C, Subgraph.edgeSet_spanningCoe]
        have hd : Disjoint (G \ C).edgeFinset p.edges.toFinset := by
          rw [← hCed, SimpleGraph.disjoint_edgeFinset]
          exact hdisj
        obtain ⟨Q, hQ, hendQ⟩ := absorb_cycle (edgeInsertion V) P hP'
          (by intro x; simp [hend x]) p hp hd
        refine ⟨k, Q, ?_, fun x => (hendQ x).trans (hend x)⟩
        have heq : (G \ C).edgeFinset ∪ p.edges.toFinset = G.edgeFinset := by
          rw [← hCed]
          ext e
          simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset]
          change e ∈ ((G \ C).edgeSet ∪ C.edgeSet) ↔ e ∈ G.edgeSet
          rw [← SimpleGraph.edgeSet_sup, hGCeq]
        rwa [heq] at hQ
  exact main G.edgeFinset.card G rfl hodd

open scoped Classical in
/-- The all-odd path decomposition has the optimal number of paths. -/
theorem all_odd_path_decomposition_exact {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hodd : ∀ v, Odd (G.degree v)) :
    ∃ k, ∃ P : Fin k → PathPiece V,
      Covers P G.edgeFinset ∧ (∀ v, endpointCount P v = 1) ∧
      k = Fintype.card V / 2 := by
  obtain ⟨k, P, hP, hend⟩ := all_odd_path_decomposition G hodd
  exact ⟨k, P, hP, hend, card_eq_half_of_endpoint_once P hend⟩

end Lovasz
