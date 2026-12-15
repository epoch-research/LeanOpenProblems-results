import Submission.Erdos548SparseCore
import Submission.Erdos548Analysis

/-!
The explicit sparse-core embedding principle is equivalent to the universal
Erdős--Sós statement, not proved merely by giving it a new name.
No theorem from Submission.Spec is imported.
-/

open SimpleGraph
open Erdos548CriticalCore
open Erdos548SparseCore

namespace Erdos548CoreEquivalence

/-- Constructing a graph from a loopless selected edge set, then inducing on
    its endpoint set, preserves the exact number of selected edges. -/
theorem selected_core_edge_count {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (W : Finset (Fin n)) (F : Finset (Sym2 (Fin n)))
    (hF : F ⊆ induced G.edgeFinset Sym2.toFinset W) :
    (((SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin n)))).induce
      (W : Set (Fin n))).edgeSet).ncard = F.card := by
  classical
  let H := SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin n)))
  letI : Fintype H.edgeSet := H.fintypeEdgeSet
  have hedge : H.edgeSet = (F : Set (Sym2 (Fin n))) := by
    ext e
    rw [show H.edgeSet = (F : Set (Sym2 (Fin n))) \ Sym2.diagSet by
      exact SimpleGraph.edgeSet_fromEdgeSet _]
    simp only [Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet]
    constructor
    · exact And.left
    · intro he
      have heG : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp ((Finset.mem_filter.mp (hF he)).1)
      exact ⟨he, G.not_isDiag_of_mem_edgeSet heG⟩
  have hfin : H.edgeFinset = F := by
    apply Finset.coe_injective
    simpa using hedge
  have hfilter : induced H.edgeFinset Sym2.toFinset W = F := by
    rw [hfin]
    apply Finset.filter_true_of_mem
    intro e he
    exact (Finset.mem_filter.mp (hF he)).2
  have hcard : (induced H.edgeFinset Sym2.toFinset W).card =
      (H.induce (W : Set (Fin n))).edgeFinset.card := by
    simpa [Erdos548CriticalCore.induced] using
      (card_filter_edgeFinset_toFinset_subset (G := H) W)
  rw [hfilter] at hcard
  have hfinish : (H.induce (W : Set (Fin n))).edgeFinset.card =
      (H.induce (W : Set (Fin n))).edgeSet.ncard := by
    rw [edgeFinset_card, Set.fintypeCard_eq_ncard]
  rw [← hfinish]
  exact hcard.symm

/-- If the universal source statement holds, it holds for any relabelled
    selected core.  Only the positivity and size hypotheses are needed here. -/
theorem original_implies_sparse_core_principle
    (hformal : Erdos548Analysis.FormalStatement) : SparseCoreEmbeddingPrinciple := by
  classical
  intro n k hk G T hT W F hne hsize hF hpos htop hsmall hinc hcuts
  let H := (SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin n)))).induce
    (W : Set (Fin n))
  have hcard : H.edgeSet.ncard = F.card := selected_core_edge_count G W F hF
  let e : ↥(W : Set (Fin n)) ≃ Fin W.card :=
    Fintype.equivFinOfCardEq (by rw [Set.fintypeCard_eq_ncard, Set.ncard_coe_finset])
  let Hfin : SimpleGraph (Fin W.card) := H.map e
  have hiso : H ≃g Hfin := Iso.map e H
  have hcardfin : Hfin.edgeSet.ncard = F.card := by
    have h := Fintype.card_congr hiso.mapEdgeSet
    simp only [Set.fintypeCard_eq_ncard] at h
    exact h.symm.trans hcard
  have hsub : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
    rw [Nat.cast_sub hk]
    norm_num
  have hposQ : ((k - 1 : ℕ) : ℚ) * W.card < 2 * (F.card : ℚ) := by
    exact_mod_cast hpos
  have hdense : ((k : ℚ) - 1) / 2 * W.card < (Hfin.edgeSet.ncard : ℚ) := by
    rw [hcardfin, ← hsub]
    linarith
  have hcopy := Erdos548Analysis.formal_implies_strict hformal W.card k hsize Hfin hdense T hT
  apply (isContained_congr_right hiso).mpr
  exact hcopy

/-- Equivalence only: neither side is asserted as an established theorem. -/
theorem original_iff_sparse_core_principle :
    Erdos548Analysis.FormalStatement ↔ SparseCoreEmbeddingPrinciple := by
  constructor
  · exact original_implies_sparse_core_principle
  · exact sparse_core_principle_implies_original

#print axioms selected_core_edge_count
#print axioms original_implies_sparse_core_principle
#print axioms original_iff_sparse_core_principle

end Erdos548CoreEquivalence
