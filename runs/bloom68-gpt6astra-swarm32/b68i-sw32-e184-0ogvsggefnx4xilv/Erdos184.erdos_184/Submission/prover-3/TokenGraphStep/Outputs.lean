import Submission.TokenGraphStep.Basic

/-!
# Actual graph outputs of the finite token engine

Good batches carry constructive native subgraph witnesses. Selecting those
witnesses produces one edge-disjoint family of original cycles, with exactly the
spent original resources. No final graph-decomposition premise is required.
-/

-- Witnesses are chosen for all batches, with properties required only for emitted ones.
set_option linter.style.existsImplication false

namespace TokenGraphStep

variable {V T I : Type*} {G : SimpleGraph V} {l : ℕ}

open scoped Classical in
/-- Turn all already-emitted good batches into genuine original cycles. Their
physical edges are exactly the spent resources, independently of current keys. -/
theorem exists_paid_cycles [Fintype V] [DecidableEq V] [DecidableEq T]
    [DecidableRel G.Adj] (D : TokenPath.PathData G T l) (source : T → I)
    (w : T → ℝ) (τ : ℝ) (state : TokenStore.State T)
    (hstate : TokenStore.Valid source D.key D.resources (TokenPath.GoodBatch D) w τ state) :
    ∃ paid : Finset G.Subgraph,
      (∀ H ∈ paid, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      Set.PairwiseDisjoint (paid : Set G.Subgraph) (fun H => H.edgeSet) ∧
      (⋃ H ∈ paid, H.edgeSet) =
        (↑(state.emitted.biUnion (fun batch => batch.biUnion D.resources)) : Set (Sym2 V)) ∧
      paid.card ≤ state.emitted.card ∧
      Disjoint (↑(state.stored.biUnion D.resources) : Set (Sym2 V))
        (⋃ H ∈ paid, H.edgeSet) := by
  classical
  have hchoose : ∀ batch : Finset T, ∃ H : G.Subgraph,
      batch ∈ state.emitted →
        (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
          H.edgeSet = (↑(batch.biUnion D.resources) : Set (Sym2 V)) := by
    intro batch
    by_cases hb : batch ∈ state.emitted
    · obtain ⟨H, hH, he⟩ := (hstate.batches_good batch hb).exists_cycle
      exact ⟨H, fun _ => ⟨hH, he⟩⟩
    · exact ⟨⊥, fun h => (hb h).elim⟩
  choose build hbuild using hchoose
  let paid := state.emitted.image build
  have hcover : (⋃ H ∈ paid, H.edgeSet) =
      (↑(state.emitted.biUnion (fun batch => batch.biUnion D.resources)) : Set (Sym2 V)) := by
    ext e
    simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_biUnion]
    constructor
    · rintro ⟨H, hH, he⟩
      obtain ⟨batch, hb, rfl⟩ := Finset.mem_image.mp hH
      exact ⟨batch, hb, by simpa only [(hbuild batch hb).2, Finset.mem_coe, Finset.mem_biUnion] using he⟩
    · rintro ⟨batch, hb, he⟩
      exact ⟨build batch, Finset.mem_image.mpr ⟨batch, hb, rfl⟩,
        by simpa only [(hbuild batch hb).2, Finset.mem_coe, Finset.mem_biUnion] using he⟩
  refine ⟨paid, ?_, ?_, hcover, Finset.card_image_le, ?_⟩
  · intro H hH
    obtain ⟨batch, hb, rfl⟩ := Finset.mem_image.mp hH
    exact (hbuild batch hb).1
  · intro H hH K hK hne
    obtain ⟨batch, hb, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨batch', hb', rfl⟩ := Finset.mem_image.mp hK
    have hne' : batch ≠ batch' := fun h => hne (congrArg build h)
    change Disjoint (build batch).edgeSet (build batch').edgeSet
    rw [(hbuild batch hb).2, (hbuild batch' hb').2]
    exact Finset.disjoint_coe.mpr (hstate.emitted_resources_pairwise hb hb' hne')
  · rw [hcover]
    exact Finset.disjoint_coe.mpr hstate.stored_resources_disjoint_emitted

open scoped Classical in
/-- The exact output/store ledger as sets of original edges, together with the
number of emitted original cycles. -/
theorem exists_paid_cycles_ledger [Fintype V] [DecidableEq V] [DecidableEq T]
    [DecidableRel G.Adj] (D : TokenPath.PathData G T l) (source : T → I)
    (w : T → ℝ) (τ : ℝ) (state : TokenStore.State T)
    (hstate : TokenStore.Valid source D.key D.resources (TokenPath.GoodBatch D) w τ state) :
    ∃ paid : Finset G.Subgraph,
      (∀ H ∈ paid, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      Set.PairwiseDisjoint (paid : Set G.Subgraph) (fun H => H.edgeSet) ∧
      Disjoint (↑(state.stored.biUnion D.resources) : Set (Sym2 V))
        (⋃ H ∈ paid, H.edgeSet) ∧
      (↑(state.created.biUnion D.resources) : Set (Sym2 V)) =
        (↑(state.stored.biUnion D.resources) : Set (Sym2 V)) ∪
          (⋃ H ∈ paid, H.edgeSet) ∧
      paid.card ≤ state.emitted.card := by
  obtain ⟨paid, hgood, hpair, hcover, hcard, hdisj⟩ :=
    exists_paid_cycles D source w τ state hstate
  refine ⟨paid, hgood, hpair, hdisj, ?_, hcard⟩
  rw [hcover, hstate.resources_partition, Finset.coe_union]

open scoped Classical in
/-- Positive real charges pass from token batches to the concrete cycle family.
The hypothesis is the actual created-token credit budget, not a graph-count oracle. -/
theorem exists_paid_cycles_cost [Fintype V] [DecidableEq V] [DecidableEq T]
    [DecidableRel G.Adj] (D : TokenPath.PathData G T l) (source : T → I)
    (w : T → ℝ) (τ : ℝ) (state : TokenStore.State T)
    (hstate : TokenStore.Valid source D.key D.resources (TokenPath.GoodBatch D) w τ state)
    (hτ : 0 ≤ τ) (hw : ∀ t ∈ state.created, 0 ≤ w t) :
    ∃ paid : Finset G.Subgraph,
      (∀ H ∈ paid, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      Set.PairwiseDisjoint (paid : Set G.Subgraph) (fun H => H.edgeSet) ∧
      (⋃ H ∈ paid, H.edgeSet) =
        (↑(state.emitted.biUnion (fun batch => batch.biUnion D.resources)) : Set (Sym2 V)) ∧
      (paid.card : ℝ) * τ ≤ ∑ t ∈ state.created, w t := by
  obtain ⟨paid, hgood, hpair, hcover, hcard, _⟩ :=
    exists_paid_cycles D source w τ state hstate
  refine ⟨paid, hgood, hpair, hcover, ?_⟩
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hτ).trans (hstate.cost_le hw)

end TokenGraphStep
