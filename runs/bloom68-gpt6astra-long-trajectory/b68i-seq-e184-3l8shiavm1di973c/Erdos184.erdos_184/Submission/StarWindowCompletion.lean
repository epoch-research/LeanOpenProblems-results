import Submission.SelectiveCycleErasure

/-!
# Exact selected-incidence completion

Partition the entire ambient even graph by the elementary theorem, and execute
only the partition cycles meeting the selected vertices. Each executed cycle
uses at least two selected incidences. No other partition cycle is consumed.
For a singleton selected vertex the number of cycles is exactly half its degree.
-/

set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open SimpleGraph PhysicalGraph SelectiveScaffold
open scoped Classical

namespace StarWindowCompletion

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The actual remainder, on all original labels. -/
noncomputable def remainder (G : SimpleGraph V) (D : Finset G.Subgraph) : SimpleGraph V :=
  G \ familyGraph D

lemma remainder_le (D : Finset G.Subgraph) : remainder G D ≤ G := sdiff_le

@[simp] lemma familyGraph_singleton (C : G.Subgraph) :
    familyGraph {C} = C.spanningCoe := by
  ext v w
  simp [familyGraph]

lemma degree_remainder (D : Finset G.Subgraph) (v : V) :
    (remainder G D).degree v = G.degree v - (familyGraph D).degree v := by
  convert degree_sdiff_of_le (familyGraph_le D) v using 1; congr!

lemma degree_remainder_add (D : Finset G.Subgraph) (v : V) :
    (remainder G D).degree v + (familyGraph D).degree v = G.degree v := by
  rw [degree_remainder]
  exact Nat.sub_add_cancel (degree_le_of_le (familyGraph_le D))

lemma remainder_even (he : EvenGraph G) {D : Finset G.Subgraph}
    (hc : ∀ C ∈ D, IsCycle C.coe)
    (hd : Set.PairwiseDisjoint (D : Set G.Subgraph) Subgraph.edgeSet) :
    EvenGraph (remainder G D) := by
  apply (evenGraph_sdiff_iff (familyGraph_le D)).mpr
  exact fun v => ⟨fun _ => familyGraph_even hc hd v, fun _ => he v⟩

lemma degree_cycle (C : G.Subgraph) (hc : IsCycle C.coe) (v : V) :
    C.spanningCoe.degree v = if v ∈ C.verts then 2 else 0 := by
  rw [Subgraph.degree_spanningCoe]
  split_ifs with hv
  · simpa only [Subgraph.coe_degree] using hc.2 ⟨v, hv⟩
  · exact Subgraph.degree_of_notMem_verts hv

/-- Exact incidence sum for an arbitrary edge-disjoint physical family. -/
lemma degree_familyGraph {D : Finset G.Subgraph}
    (hd : Set.PairwiseDisjoint (D : Set G.Subgraph) Subgraph.edgeSet) (v : V) :
    (familyGraph D).degree v = ∑ C ∈ D, C.spanningCoe.degree v := by
  have hn : (familyGraph D).neighborFinset v =
      D.biUnion (fun C => C.spanningCoe.neighborFinset v) := by
    ext w
    rw [mem_neighborFinset]
    change (∃ C ∈ D, C.Adj v w) ↔ _
    simp only [Finset.mem_biUnion, mem_neighborFinset, Subgraph.spanningCoe_adj]
  change ((familyGraph D).neighborFinset v).card = _
  rw [hn, Finset.card_biUnion]
  · rfl
  · intro C hC B hB hne
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    exact Set.disjoint_left.mp (hd hC hB hne)
      (Subgraph.mem_edgeSet.mpr ((mem_neighborFinset _ _ _).mp hw))
      (Subgraph.mem_edgeSet.mpr ((mem_neighborFinset _ _ _).mp hw'))

lemma degree_partition {D : Finset G.Subgraph} (hd : IsDecomposition G D) (v : V) :
    G.degree v = ∑ C ∈ D, C.spanningCoe.degree v := by
  calc
    G.degree v = (familyGraph D).degree v := by
      congr! 1
      exact (familyGraph_eq_of_decomposition hd).symm
    _ = _ := degree_familyGraph hd.1 v

/-- Only cycles with a selected vertex are executed. -/
noncomputable def atVertices (D : Finset G.Subgraph) (S : Finset V) : Finset G.Subgraph :=
  D.filter fun C => ∃ v ∈ S, v ∈ C.verts

@[simp] lemma mem_atVertices (D : Finset G.Subgraph) (S : Finset V) (C : G.Subgraph) :
    C ∈ atVertices D S ↔ C ∈ D ∧ ∃ v ∈ S, v ∈ C.verts := by
  simp [atVertices]

lemma atVertices_subset (D : Finset G.Subgraph) (S : Finset V) : atVertices D S ⊆ D :=
  Finset.filter_subset _ _

lemma atVertices_disjoint {D : Finset G.Subgraph} (hd : IsDecomposition G D) (S : Finset V) :
    Set.PairwiseDisjoint (atVertices D S : Set G.Subgraph) Subgraph.edgeSet :=
  fun _ hC _ hB hne => hd.1 (atVertices_subset D S hC) (atVertices_subset D S hB) hne

/-- Every ORIGINAL ambient star of every selected label is consumed. -/
lemma atVertices_covers {D : Finset G.Subgraph} (hd : IsDecomposition G D)
    (S : Finset V) {v : V} (hv : v ∈ S) {w : V} (he : G.Adj v w) :
    ∃ C ∈ atVertices D S, C.Adj v w := by
  have h : (familyGraph D).Adj v w := (familyGraph_eq_of_decomposition hd).symm ▸ he
  obtain ⟨C, hC, ha⟩ := h
  exact ⟨C, (mem_atVertices D S C).mpr ⟨hC, v, hv, C.edge_vert ha⟩, ha⟩

/-- The factor two is incidence, not marked-edge counting. -/
lemma twice_card_atVertices_le {D : Finset G.Subgraph}
    (hc : ∀ C ∈ D, IsCycle C.coe) (hd : IsDecomposition G D) (S : Finset V) :
    2 * (atVertices D S).card ≤ ∑ v ∈ S, G.degree v := by
  calc
    2 * (atVertices D S).card = ∑ C ∈ atVertices D S, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ C ∈ atVertices D S, ∑ v ∈ S, C.spanningCoe.degree v := by
      apply Finset.sum_le_sum
      intro C hC
      obtain ⟨hCD, v, hv, hvC⟩ := (mem_atVertices D S C).mp hC
      have hdeg : C.spanningCoe.degree v = 2 := by rw [degree_cycle C (hc C hCD), if_pos hvC]
      rw [← hdeg]
      convert Finset.single_le_sum (f := fun w => C.spanningCoe.degree w)
        (fun _ _ => Nat.zero_le _) hv using 1
    _ ≤ ∑ C ∈ D, ∑ v ∈ S, C.spanningCoe.degree v :=
      Finset.sum_le_sum_of_subset (atVertices_subset D S)
    _ = ∑ v ∈ S, G.degree v := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => (degree_partition hd v).symm

/-- Exact bill for a single vertex, not merely an upper bound. -/
lemma twice_card_atVertex {D : Finset G.Subgraph}
    (hc : ∀ C ∈ D, IsCycle C.coe) (hd : IsDecomposition G D) (v : V) :
    2 * (atVertices D {v}).card = G.degree v := by
  rw [degree_partition hd v]
  calc
    2 * (atVertices D {v}).card = ∑ C ∈ atVertices D {v}, 2 := by simp [Nat.mul_comm]
    _ = ∑ C ∈ D, C.spanningCoe.degree v := by
      rw [atVertices, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro C hC
      simp [degree_cycle C (hc C hC)]

/-- Full-star coverage isolates a label in the actual remainder. -/
lemma remainder_degree_zero {D : Finset G.Subgraph} {v : V}
    (hcover : ∀ w, G.Adj v w → ∃ C ∈ D, C.Adj v w) :
    (remainder G D).degree v = 0 := by
  apply (SimpleGraph.degree_eq_zero _ _).mpr
  intro w hw
  exact hw.2 (hcover w hw.1)

/-- No unused elementary partition cycle is erased. -/
lemma atVertices_unselected_remain {D : Finset G.Subgraph} (hd : IsDecomposition G D)
    (S : Finset V) {C : G.Subgraph} (hC : C ∈ D) (hn : C ∉ atVertices D S) :
    C.edgeSet ⊆ (remainder G (atVertices D S)).edgeSet := by
  intro e heC
  rw [remainder, edgeSet_sdiff, familyGraph_edgeSet]
  refine ⟨C.edgeSet_subset heC, ?_⟩
  rintro he
  obtain ⟨B, hB, heB⟩ := Set.mem_iUnion₂.mp he
  exact Set.disjoint_left.mp (hd.1 hC (atVertices_subset D S hB)
    (fun h => hn (h.symm ▸ hB))) heC heB

/-- Unconditional ambient completion, with the sharp selected-incidence bill. -/
theorem selected_incidence_completion (G : SimpleGraph V) (he : EvenGraph G) (S : Finset V) :
    ∃ D : Finset G.Subgraph,
      (∀ C ∈ D, IsCycle C.coe) ∧
      Set.PairwiseDisjoint (D : Set G.Subgraph) Subgraph.edgeSet ∧
      (∀ v ∈ S, ∀ w, G.Adj v w → ∃ C ∈ D, C.Adj v w) ∧
      2 * D.card ≤ ∑ v ∈ S, G.degree v ∧ EvenGraph (remainder G D) := by
  obtain ⟨E, hc, hd⟩ := exists_elementary_cycle_partition G he
  refine ⟨atVertices E S, fun C hC => hc C (atVertices_subset E S hC),
    atVertices_disjoint hd S, fun v hv w hw => atVertices_covers hd S hv hw,
    twice_card_atVertices_le hc hd S, ?_⟩
  exact remainder_even he (fun C hC => hc C (atVertices_subset E S hC))
    (atVertices_disjoint hd S)

/-- Real-valued form for the analytic debt ledger: at most half the selected
incidence, with no assumption that the selected vertices are independent. -/
theorem selected_incidence_completion_real (G : SimpleGraph V) (he : EvenGraph G) (S : Finset V) :
    ∃ D : Finset G.Subgraph,
      (∀ C ∈ D, IsCycle C.coe) ∧
      Set.PairwiseDisjoint (D : Set G.Subgraph) Subgraph.edgeSet ∧
      (∀ v ∈ S, ∀ w, G.Adj v w → ∃ C ∈ D, C.Adj v w) ∧
      (D.card : ℝ) ≤ (1 / 2 : ℝ) * ∑ v ∈ S, (G.degree v : ℝ) ∧
      EvenGraph (remainder G D) := by
  obtain ⟨D, hc, hd, hcover, hb, heR⟩ := selected_incidence_completion G he S
  refine ⟨D, hc, hd, hcover, ?_, heR⟩
  have hr : 2 * (D.card : ℝ) ≤ ∑ v ∈ S, (G.degree v : ℝ) := by exact_mod_cast hb
  linarith

/-- Singleton completion has exactly `degree/2` cycles. -/
theorem single_vertex_completion (G : SimpleGraph V) (he : EvenGraph G) (v : V) :
    ∃ D : Finset G.Subgraph,
      (∀ C ∈ D, IsCycle C.coe) ∧
      Set.PairwiseDisjoint (D : Set G.Subgraph) Subgraph.edgeSet ∧
      (∀ w, G.Adj v w → ∃ C ∈ D, C.Adj v w) ∧
      2 * D.card = G.degree v ∧ EvenGraph (remainder G D) := by
  obtain ⟨E, hc, hd⟩ := exists_elementary_cycle_partition G he
  refine ⟨atVertices E {v}, fun C hC => hc C (atVertices_subset E {v} hC),
    atVertices_disjoint hd {v}, fun w hw => atVertices_covers hd {v} (by simp) hw,
    twice_card_atVertex hc hd v, ?_⟩
  exact remainder_even he (fun C hC => hc C (atVertices_subset E {v} hC))
    (atVertices_disjoint hd {v})

lemma remainder_edges_lt {D : Finset G.Subgraph}
    (hp : ∃ v w, (familyGraph D).Adj v w) :
    (remainder G D).edgeFinset.card < G.edgeFinset.card := by
  obtain ⟨v, w, hvw⟩ := hp
  have hpos : 0 < (familyGraph D).edgeFinset.card :=
    Finset.card_pos.mpr ⟨s(v, w), mem_edgeFinset.mpr hvw⟩
  have hle := Finset.card_le_card (edgeFinset_mono (familyGraph_le D))
  have hcard : (remainder G D).edgeFinset.card =
      G.edgeFinset.card - (familyGraph D).edgeFinset.card := by
    have h : (G \ familyGraph D).edgeFinset.card =
        G.edgeFinset.card - (familyGraph D).edgeFinset.card := by
      rw [edgeFinset_sdiff, Finset.card_sdiff_of_subset (edgeFinset_mono (familyGraph_le D))]
    convert h using 1; congr!
  omega

/-- Exact union with an independently obtained partition of the actual
remainder. Cross-family disjointness is proved, not assumed. -/
theorem assemble_remainder {D : Finset G.Subgraph}
    (hc : ∀ C ∈ D, IsCycle C.coe)
    (hd : Set.PairwiseDisjoint (D : Set G.Subgraph) Subgraph.edgeSet)
    {E : Finset (remainder G D).Subgraph}
    (he : ∀ C ∈ E, IsCycle C.coe) (hE : IsDecomposition (remainder G D) E) :
    ∃ F : Finset G.Subgraph, (∀ C ∈ F, IsCycle C.coe) ∧
      IsDecomposition G F ∧ F.card ≤ D.card + E.card := by
  let hRG := remainder_le D
  let L := liftFamily hRG E
  have hL := lift_decomposition hRG hE
  refine ⟨D ∪ L, ?_, ?_, ?_⟩
  · intro C hC
    rcases Finset.mem_union.mp hC with hC | hC
    · exact hc C hC
    · obtain ⟨B, hB, rfl⟩ := (mem_liftFamily hRG E C).mp hC
      exact he B hB
  · constructor
    · rw [Finset.coe_union]
      refine hd.union hL.1 ?_
      intro C hC B hB _
      obtain ⟨B', hB', rfl⟩ := (mem_liftFamily hRG E B).mp hB
      apply Set.disjoint_left.mpr
      intro e heC heB
      have her := B'.edgeSet_subset heB
      change e ∈ (G \ familyGraph D).edgeSet at her
      rw [edgeSet_sdiff, familyGraph_edgeSet] at her
      exact her.2 (Set.mem_iUnion₂.mpr ⟨C, hC, heC⟩)
    · have hu : (⋃ C ∈ D ∪ L, C.edgeSet) =
          (familyGraph D).edgeSet ∪ (remainder G D).edgeSet := by
        rw [familyGraph_edgeSet, ← hL.2]
        ext e
        simp only [Set.mem_iUnion, Finset.mem_union, Set.mem_union]
        aesop
      rw [hu, remainder, edgeSet_sdiff]
      exact Set.union_sdiff_cancel (edgeSet_mono (familyGraph_le D))
  · simpa only [L, card_liftFamily] using Finset.card_union_le D L

end StarWindowCompletion
