import Submission.FarDriver18

/-!
# Physical edge ledger of the actual far insertion run

The token source bijection identifies all original middle edges.  The only
additional edges are the precisely consumed owned spokes.  Those spokes avoid
prior consumption, belong to the original banks, and satisfy the all-source
owner-use bound.  Emitted good batches are realized by native cycle subgraphs.
-/

namespace FarInsertion18

open SimpleGraph
open scoped BigOperators

variable {V I : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

namespace SourceData

variable (D : SourceData G I)

/-- Precisely the two owned spokes chosen by each created configuration. -/
noncomputable def consumedSpokes (H : Finset (Config D)) : Finset (Sym2 V) :=
  H.biUnion (fun q => {q.firstSpoke, q.lastSpoke})

@[simp] theorem consumedSpokes_empty : D.consumedSpokes ∅ = ∅ := by
  simp [consumedSpokes]

theorem consumedSpokes_subset_banks (H : Finset (Config D)) :
    D.consumedSpokes H ⊆ D.allBanks := by
  exact Finset.biUnion_subset.mpr (fun q _ => q.spokes_subset_allBanks)

theorem consumedSpokes_subset_resources (H : Finset (Config D)) :
    D.consumedSpokes H ⊆ H.biUnion Config.resources := by
  intro e he
  obtain ⟨q, hq, he⟩ := Finset.mem_biUnion.mp he
  apply Finset.mem_biUnion.mpr ⟨q, hq, ?_⟩
  rw [q.resources_eq]
  exact Finset.mem_union_right _ he

theorem history_resources_disjoint_prior (H : Finset (Config D)) :
    Disjoint (H.biUnion Config.resources) D.prior :=
  (Finset.disjoint_biUnion_left H Config.resources D.prior).mpr
    (fun q _ => q.resources_disjoint_prior)

theorem consumedSpokes_disjoint_prior (H : Finset (Config D)) :
    Disjoint (D.consumedSpokes H) D.prior :=
  (D.history_resources_disjoint_prior H).mono_left (D.consumedSpokes_subset_resources H)

theorem consumedSpokes_disjoint_middles (H : Finset (Config D)) :
    Disjoint (D.consumedSpokes H) D.allMiddles :=
  D.allMiddles_disjoint_allBanks.symm.mono_left (D.consumedSpokes_subset_banks H)

/-- Full source coverage, not a graph-cover premise, gives the exact original
middle-plus-consumed-spoke resource identity. -/
theorem created_resources_eq [DecidableEq I] (H : Finset (Config D))
    (hcoverage : H.image Config.source = D.sourceIds) :
    H.biUnion Config.resources = D.allMiddles ∪ D.consumedSpokes H := by
  exact TokenStore.resource_union_eq D.sourceMiddles
    (fun q : Config D => {q.firstSpoke, q.lastSpoke}) hcoverage (fun q _ => q.resources_eq)

/-- Each physical owner pays at most the number of original sources using it
as an upper head. A terminal occurrence never contributes to this count. -/
theorem consumedSpokes_owner_bound [DecidableEq I] (H : Finset (Config D))
    (hinj : Set.InjOn Config.source (H : Set (Config D))) (v : V) :
    (D.consumedSpokes H ∩ D.bank v).card ≤
      (D.sourceIds.filter (fun i => v = D.left i ∨ v = D.right i)).card := by
  have h := ComparableAbsorption30.used_bank_card_le_source_count H Config.source D.sourceIds
    Config.resources (D.bank v) ∅ (fun i => v = D.left i ∨ v = D.right i)
    hinj (history_source_subset D H) (fun q _ => (q.resources_inter_bank_card v).le)
  simp only [Finset.empty_union, Finset.empty_inter, Finset.card_empty, zero_add] at h
  exact (Finset.card_le_card (Finset.inter_subset_inter_right
    (D.consumedSpokes_subset_resources H))).trans h

/-- The new physical edge set is disjoint from the old prior mask and consists
of actual original graph edges. -/
theorem history_resources_subset_edges [DecidableRel G.Adj] (H : Finset (Config D)) :
    H.biUnion Config.resources ⊆ G.edgeFinset :=
  Finset.biUnion_subset.mpr (fun q _ => q.resources_subset_edgeFinset)

end SourceData

namespace Bounds

variable {D : SourceData G I} {rank : V → ℕ} (hD : Bounds D rank)

include hD

/-- The final permanent mask still fits inside one owner reserve. -/
theorem prior_consumed_bank_bound [DecidableEq I] (H : Finset (Config D))
    (hinj : Set.InjOn Config.source (H : Set (Config D))) (v : V) :
    ((D.prior ∪ D.consumedSpokes H) ∩ D.bank v).card ≤ OwnedBankScales.R (rank v) := by
  apply (Finset.card_le_card ?_).trans (hD.used_bank_card_le_R H hinj v)
  exact Finset.inter_subset_inter_right (Finset.union_subset_union_right
    (D.consumedSpokes_subset_resources H))

end Bounds

open scoped Classical in
/-- Realize the emitted part of a completed far run. The original source edges
and exactly the consumed spokes are partitioned into current token resources
and an edge-disjoint native family of simple cycles. -/
theorem paid_cycles_of_completed_run [DecidableEq I] [DecidableRel G.Adj]
    {D : SourceData G I} {rank : V → ℕ} (s : TokenStore.State (Config D))
    (hv : TokenStore.Valid Config.source Config.key Config.resources D.actualGoodBatch
      (fun q => D.sourceCredit rank q.source) (1 / 128) s)
    (hcoverage : s.created.image Config.source = D.sourceIds)
    (hcost : (s.emitted.card : ℝ) * (1 / 128) ≤
      ∑ i ∈ D.sourceIds, D.sourceCredit rank i) :
    ∃ paid : Finset G.Subgraph,
      (∀ H ∈ paid, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      Set.PairwiseDisjoint (paid : Set G.Subgraph) (fun H => H.edgeSet) ∧
      Disjoint (↑(s.stored.biUnion Config.resources) : Set (Sym2 V))
        (⋃ H ∈ paid, H.edgeSet) ∧
      (↑(D.allMiddles ∪ D.consumedSpokes s.created) : Set (Sym2 V)) =
        (↑(s.stored.biUnion Config.resources) : Set (Sym2 V)) ∪
          (⋃ H ∈ paid, H.edgeSet) ∧
      paid.card ≤ s.emitted.card ∧
      (paid.card : ℝ) * (1 / 128) ≤ ∑ i ∈ D.sourceIds, D.sourceCredit rank i := by
  obtain ⟨paid, hg, hp, hd, he, hc⟩ := TokenGraphStep.exists_paid_cycles_ledger
    D.pathData Config.source (fun q => D.sourceCredit rank q.source) (1 / 128) s hv
  refine ⟨paid, hg, hp, hd, ?_, hc, ?_⟩
  · rw [← D.created_resources_eq s.created hcoverage]
    exact he
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by norm_num)).trans hcost

end FarInsertion18
