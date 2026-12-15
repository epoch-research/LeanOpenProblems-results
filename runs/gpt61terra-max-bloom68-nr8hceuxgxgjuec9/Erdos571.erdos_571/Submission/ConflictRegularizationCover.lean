import Submission.ConflictRegularizationBlocks

/-!
# Edge covers by induced patches

For a finite graph, if blocks cover the support, each edge is either
entirely outside a chosen exceptional set or lies in the graph induced by
the exceptional set together with one block.  The resulting edge count
bound is the deterministic counting step used for density regularization.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ConflictRegularization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical edge count, independent of the enumeration of the edge set. -/
noncomputable def edgeCount (G : SimpleGraph V) : ℕ := G.edgeFinset.card

/-- Canonical number of vertices incident with an edge. -/
noncomputable def supportCount (G : SimpleGraph V) : ℕ := Fintype.card G.support

private theorem card_fintype_irrel {α : Type*} (i₁ i₂ : Fintype α) :
    @Fintype.card α i₁ = @Fintype.card α i₂ :=
  @Fintype.card_congr α α i₁ i₂ (Equiv.refl α)

theorem edgeCount_eq_card (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeCount G = G.edgeFinset.card := by
  unfold edgeCount
  congr 1
  ext e
  simp

theorem supportCount_eq_card (G : SimpleGraph V) [DecidableRel G.Adj] :
    supportCount G = Fintype.card G.support := by
  unfold supportCount
  apply card_fintype_irrel

/-- The graph on the original ambient vertex type obtained by retaining
only edges whose endpoints lie in `S`. -/
def restrictGraph (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ S ∧ v ∈ S
  symm := ⟨by rintro u v ⟨h,hu,hv⟩; exact ⟨h.symm,hv,hu⟩⟩
  loopless := ⟨by rintro u ⟨h,_,_⟩; exact G.irrefl h⟩

theorem restrictGraph_le (G : SimpleGraph V) (S : Finset V) : restrictGraph G S ≤ G :=
  fun _ _ h => h.1

theorem restrictGraph_support_subset (G : SimpleGraph V) (S : Finset V) :
    (restrictGraph G S).support ⊆ (S : Set V) := by
  intro v hv
  obtain ⟨w, hw⟩ := ((restrictGraph G S).mem_support).mp hv
  exact hw.2.1

theorem supportCount_restrict_le (G : SimpleGraph V) (S : Finset V) :
    supportCount (restrictGraph G S) ≤ S.card := by
  classical
  have h := Set.card_le_card (restrictGraph_support_subset G S)
  simp only [Finset.coe_sort_coe, Fintype.card_coe] at h
  unfold supportCount
  convert! h using 1

/-- Graph-edge form of the deterministic patch cover. -/
theorem edges_le_complement_add_patches (G : SimpleGraph V) (S A : Finset V)
    (r : ℕ) (B : Fin r → Finset V) (M : ℕ)
    (hsupport : G.support ⊆ (S : Set V))
    (hcover : ∀ v ∈ S, ∃ i, v ∈ B i)
    (hpatch : ∀ i, edgeCount (restrictGraph G (A ∪ B i)) ≤ M) :
    edgeCount G ≤ edgeCount (restrictGraph G (S \ A)) + r*M := by
  classical
  let L := (restrictGraph G (S \ A)).edgeFinset
  let P (i : Fin r) := (restrictGraph G (A ∪ B i)).edgeFinset
  have hsub : G.edgeFinset ⊆ L ∪ (univ.biUnion P) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := (G.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp he)
      have huS : u ∈ S := hsupport huv.mem_support_left
      have hvS : v ∈ S := hsupport huv.mem_support_right
      by_cases huA : u ∈ A
      · obtain ⟨i,hvi⟩ := hcover v hvS
        apply Finset.mem_union.mpr
        right
        apply Finset.mem_biUnion.mpr
        refine ⟨i, Finset.mem_univ _, ?_⟩
        change s(u,v) ∈ (restrictGraph G (A ∪ B i)).edgeFinset
        apply SimpleGraph.mem_edgeFinset.mpr
        apply (restrictGraph G (A ∪ B i)).mem_edgeSet.mpr
        exact ⟨huv, Finset.mem_union_left _ huA, Finset.mem_union_right _ hvi⟩
      · by_cases hvA : v ∈ A
        · obtain ⟨i,hui⟩ := hcover u huS
          apply Finset.mem_union.mpr
          right
          apply Finset.mem_biUnion.mpr
          refine ⟨i, Finset.mem_univ _, ?_⟩
          change s(u,v) ∈ (restrictGraph G (A ∪ B i)).edgeFinset
          apply SimpleGraph.mem_edgeFinset.mpr
          apply (restrictGraph G (A ∪ B i)).mem_edgeSet.mpr
          exact ⟨huv, Finset.mem_union_right _ hui, Finset.mem_union_left _ hvA⟩
        · apply Finset.mem_union.mpr
          left
          change s(u,v) ∈ (restrictGraph G (S \ A)).edgeFinset
          apply SimpleGraph.mem_edgeFinset.mpr
          apply (restrictGraph G (S \ A)).mem_edgeSet.mpr
          exact ⟨huv, Finset.mem_sdiff.mpr ⟨huS,huA⟩, Finset.mem_sdiff.mpr ⟨hvS,hvA⟩⟩
  have hP : ∀ i ∈ (univ : Finset (Fin r)), (P i).card ≤ M := by
    intro i hi
    have h := hpatch i
    simpa only [edgeCount_eq_card] using h
  have hcard := Finset.card_le_card hsub
  have hU := Finset.card_union_le L (univ.biUnion P)
  have hB := Finset.card_biUnion_le_card_mul (univ : Finset (Fin r)) P M hP
  rw [Finset.card_fin] at hB
  have hraw : G.edgeFinset.card ≤ L.card + r*M := by omega
  simpa only [edgeCount_eq_card, L] using hraw

end E571ConflictRegularization
