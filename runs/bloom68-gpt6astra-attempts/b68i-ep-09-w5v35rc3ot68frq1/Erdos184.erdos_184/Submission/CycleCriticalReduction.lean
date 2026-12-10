import Submission.EvenGraphEquivalence

/-!
# Reduction to cycle-extendable even graphs

`cp G` is the minimum cardinality of an exact partition into the imported
connected, 2-regular cycle pieces when `G` is even; its value on non-even graphs
is defined to be zero. All uses of its minimum property assume evenness.

Every finite even graph has an even spanning subgraph with exactly the same
minimum cycle-partition number that is critical under all proper even spanning
subgraphs, and hence is cycle-extendable. The selection minimizes the number of
edges among qualifying subgraphs. A uniform linear bound restricted to these
graphs therefore implies the universal even-graph bound and the original
asymptotic target. No such linear bound is asserted here.
-/

open SimpleGraph

namespace Erdos184Reduction

set_option backward.isDefEq.respectTransparency false

universe u

open scoped Classical in
/-- There is an exact pure-cycle partition with precisely `n` pieces. -/
def HasCyclePartitionCard {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ D : Finset G.Subgraph, (∀ K ∈ D, IsCycle K.coe) ∧
    IsDecomposition G D ∧ D.card = n

open scoped Classical in
/-- The imported finite-even decomposition makes the minimum well defined. -/
theorem exists_cycle_partition_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : EvenGraph G) : ∃ n, HasCyclePartitionCard G n := by
  obtain ⟨D, hg, hp, _⟩ := even_cycle_partition_le_edges G hG
  exact ⟨D.card, D, hg, hp, rfl⟩

open scoped Classical in
/-- Minimum exact pure-cycle partition cardinality; zero by convention off even graphs. -/
noncomputable def cp {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  if hG : EvenGraph G then Nat.find (exists_cycle_partition_card G hG) else 0

open scoped Classical in
theorem cp_of_even {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : EvenGraph G) :
    cp G = Nat.find (exists_cycle_partition_card G hG) := by
  unfold cp
  rw [dif_pos hG]

open scoped Classical in
@[simp] theorem cp_of_not_even {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : ¬EvenGraph G) : cp G = 0 := by
  unfold cp
  rw [dif_neg hG]

open scoped Classical in
/-- The minimum is attained by an actual exact cycle partition. -/
theorem cp_spec {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : EvenGraph G) :
    HasCyclePartitionCard G (cp G) := by
  rw [cp_of_even hG]
  exact Nat.find_spec (exists_cycle_partition_card G hG)

open scoped Classical in
/-- Every attainable exact partition cardinality is at least the minimum. -/
theorem cp_le_of_partition_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : EvenGraph G) {n : ℕ} (hn : HasCyclePartitionCard G n) : cp G ≤ n := by
  rw [cp_of_even hG]
  exact Nat.find_min' (exists_cycle_partition_card G hG) hn

open scoped Classical in
/-- Minimum cardinality compared with any particular exact pure-cycle partition. -/
theorem cp_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : EvenGraph G)
    {D : Finset G.Subgraph} (hg : ∀ K ∈ D, IsCycle K.coe) (hp : IsDecomposition G D) :
    cp G ≤ D.card :=
  cp_le_of_partition_card hG ⟨D, hg, hp, rfl⟩

open scoped Classical in
/-- Complete cardinality-bound correspondence for finite even graphs. -/
theorem cp_le_iff {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : EvenGraph G)
    (n : ℕ) : cp G ≤ n ↔
      ∃ D : Finset G.Subgraph, (∀ K ∈ D, IsCycle K.coe) ∧
        IsDecomposition G D ∧ D.card ≤ n := by
  constructor
  · intro h
    obtain ⟨D, hg, hp, hc⟩ := cp_spec hG
    exact ⟨D, hg, hp, hc.trans_le h⟩
  · rintro ⟨D, hg, hp, hc⟩
    exact (cp_le_card hG hg hp).trans hc

open scoped Classical in
/-- `cp` is precisely the least attainable exact partition cardinality. -/
theorem cp_eq_iff {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : EvenGraph G)
    (n : ℕ) : cp G = n ↔ HasCyclePartitionCard G n ∧
      ∀ m, HasCyclePartitionCard G m → n ≤ m := by
  constructor
  · rintro rfl
    exact ⟨cp_spec hG, fun _ hm ↦ cp_le_of_partition_card hG hm⟩
  · rintro ⟨hn, hmin⟩
    exact le_antisymm (cp_le_of_partition_card hG hn) (hmin _ (cp_spec hG))

open scoped Classical in
@[simp] theorem cp_bot {V : Type*} [Fintype V] : cp (⊥ : SimpleGraph V) = 0 := by
  have hb : EvenGraph (⊥ : SimpleGraph V) := by
    intro v
    simp [degree, neighborFinset]
  exact Nat.eq_zero_of_le_zero
    (cp_le_card hb (D := ∅) (by simp) ⟨by simp, by simp⟩)

open scoped Classical in
/-- A useful unconditional-in-order bound, not a linear-in-order bound. -/
theorem cp_le_edgeFinset_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : EvenGraph G) : cp G ≤ G.edgeFinset.card := by
  obtain ⟨D, hg, hp, hc⟩ := even_cycle_partition_le_edges G hG
  exact (cp_le_card hG hg hp).trans hc

open scoped Classical in
/-- Connectedness supplies a vertex, and regularity supplies an edge.
In particular, an empty piece cannot satisfy the cycle predicate. -/
theorem cycle_piece_edgeFinset_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    {K : G.Subgraph} (hK : IsCycle K.coe) : 0 < K.spanningCoe.edgeFinset.card := by
  obtain ⟨v⟩ := hK.1.nonempty
  have hd : 0 < K.coe.degree v := by
    have he := hK.2 v
    simp only [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] at he ⊢
    omega
  obtain ⟨w, hvw⟩ := (K.coe.degree_pos_iff_exists_adj v).mp hd
  rw [Finset.card_pos, edgeFinset_nonempty]
  intro hbot
  have hAdj : K.spanningCoe.Adj v.val w.val := hvw
  simp [hbot] at hAdj

open scoped Classical in
/-- Deleting an actual cycle strictly decreases the edge count. -/
theorem cycle_delete_edgeFinset_card_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    {K : G.Subgraph} (hK : IsCycle K.coe) :
    (G \ K.spanningCoe).edgeFinset.card < G.edgeFinset.card := by
  have hpos := cycle_piece_edgeFinset_pos hK
  have hcount : (G \ K.spanningCoe).edgeFinset.card + K.spanningCoe.edgeFinset.card =
      G.edgeFinset.card := by
    rw [edgeFinset_sdiff]
    exact Finset.card_sdiff_add_card_eq_card (edgeFinset_mono K.spanningCoe_le)
  omega

open scoped Classical in
/-- Actual assembly: lift an exact partition of the remainder and append the
chosen cycle, keeping exact edge disjointness and increasing the count by at most one. -/
theorem cycle_partition_append {V : Type*} [Fintype V] {G : SimpleGraph V}
    (K : G.Subgraph) (hK : IsCycle K.coe)
    (D : Finset (G \ K.spanningCoe).Subgraph)
    (hg : ∀ L ∈ D, IsCycle L.coe) (hp : IsDecomposition (G \ K.spanningCoe) D) :
    ∃ E : Finset G.Subgraph, (∀ L ∈ E, IsCycle L.coe) ∧
      IsDecomposition G E ∧ E.card ≤ D.card + 1 := by
  let D' := D.image (liftPiece (sdiff_le : G \ K.spanningCoe ≤ G))
  have hD' : EdgePartition G (G \ K.spanningCoe).edgeSet D' :=
    edgePartition_lift_image sdiff_le D (fun L hL ↦ Or.inl (hg L hL)) hp
  have hD'good : ∀ L ∈ D', IsCycle L.coe := by
    intro L hL
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hL
    exact hg M hM
  have hsingle : EdgePartition G K.spanningCoe.edgeSet {K} := by
    refine ⟨by simpa using (show IsCycleOrEdge K.coe from Or.inl hK), ?_, ?_⟩
    · simp
    · simp [Subgraph.edgeSet_spanningCoe]
  have hdisj : Disjoint K.spanningCoe.edgeSet (G \ K.spanningCoe).edgeSet := by
    rw [edgeSet_sdiff]
    exact Set.disjoint_sdiff_right
  have hcover : K.spanningCoe.edgeSet ∪ (G \ K.spanningCoe).edgeSet = G.edgeSet := by
    rw [edgeSet_sdiff]
    exact Set.union_sdiff_cancel (edgeSet_mono K.spanningCoe_le)
  have hpart := union_edge_partitions hsingle hD' hdisj
  refine ⟨{K} ∪ D', ?_, ⟨hpart.2.1, hpart.2.2.trans hcover⟩, ?_⟩
  · intro L hL
    rcases Finset.mem_union.mp hL with hL | hL
    · exact Finset.mem_singleton.mp hL ▸ hK
    · exact hD'good L hL
  · have hcard : D'.card ≤ D.card := Finset.card_image_le
    have hu := Finset.card_union_le ({K} : Finset G.Subgraph) D'
    simp only [Finset.card_singleton] at hu
    omega

open scoped Classical in
/-- Appending any chosen cycle to a minimum partition of its remainder bounds `cp G`. -/
theorem cp_le_delete_add_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : EvenGraph G) (K : G.Subgraph) (hK : IsCycle K.coe) :
    cp G ≤ cp (G \ K.spanningCoe) + 1 := by
  have hR := even_sdiff_of_le K.spanningCoe_le hG (even_spanningCoe_of_isCycle hK)
  obtain ⟨D, hg, hp, hc⟩ := cp_spec hR
  obtain ⟨E, hEg, hEp, hEc⟩ := cycle_partition_append K hK D hg hp
  exact (cp_le_card hG hEg hEp).trans (hEc.trans (by omega))

open scoped Classical in
/-- Every actual simple-cycle piece can be the first piece of a minimum partition.
Evenness is a separate explicit hypothesis in the reduction and bound below. -/
def CycleExtendable {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ K : G.Subgraph, IsCycle K.coe → cp (G \ K.spanningCoe) + 1 = cp G

open scoped Classical in
/-- Short spelling of cycle-extendability. -/
abbrev CE {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop := CycleExtendable G

/-- Every proper even spanning subgraph has a strictly smaller minimum partition
number. Evenness of the graph itself is stated separately when needed. -/
def CycleCritical {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ H : SimpleGraph V, H < G → EvenGraph H → cp H < cp G

open scoped Classical in
/-- An actual cycle deletion is a proper spanning subgraph. -/
theorem cycle_delete_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    {K : G.Subgraph} (hK : IsCycle K.coe) : G \ K.spanningCoe < G := by
  apply lt_of_le_of_ne sdiff_le
  intro h
  have hh := cycle_delete_edgeFinset_card_lt hK
  simp only [edgeFinset_card, ← Nat.card_eq_fintype_card] at hh
  rw [h] at hh
  exact (lt_irrefl _ hh)

open scoped Classical in
/-- Full criticality implies optimal extension of each individual cycle. -/
theorem cycleCritical_implies_cycleExtendable {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : EvenGraph G) (hcrit : CycleCritical G) :
    CycleExtendable G := by
  intro K hK
  have hR := even_sdiff_of_le K.spanningCoe_le hG (even_spanningCoe_of_isCycle hK)
  have hlo := hcrit (G \ K.spanningCoe) (cycle_delete_lt hK) hR
  have hup := cp_le_delete_add_one hG K hK
  omega

open scoped Classical in
/-- UNCONDITIONAL exact reduction. Edge-minimality is retained for every proper
 even spanning subgraph, not just for deletions of one cycle. The selected graph
 has exactly the original minimum cycle-partition number, including at zero. -/
theorem exists_cycleCritical_subgraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : EvenGraph G) :
    ∃ H : SimpleGraph V, H ≤ G ∧ EvenGraph H ∧ cp H = cp G ∧ CycleCritical H := by
  have hex : ∃ n : ℕ, ∃ H : SimpleGraph V,
      H ≤ G ∧ EvenGraph H ∧ cp G ≤ cp H ∧ H.edgeFinset.card = n :=
    ⟨G.edgeFinset.card, G, le_rfl, hG, le_rfl, rfl⟩
  obtain ⟨H, hHG, hH, hcp, hcard⟩ := Nat.find_spec hex
  have hlo : ∀ J : SimpleGraph V, J < H → EvenGraph J → cp J < cp G := by
    intro J hJH hJ
    have hsize : J.edgeFinset.card < Nat.find hex := by
      rw [← hcard]
      exact Finset.card_lt_card (edgeFinset_strict_mono hJH)
    by_contra hn
    have hge : cp G ≤ cp J := by omega
    have hmin : Nat.find hex ≤ J.edgeFinset.card := by
      apply Nat.find_min' hex
      refine ⟨J, hJH.le.trans hHG, hJ, hge, ?_⟩
      simp only [edgeFinset_card, ← Nat.card_eq_fintype_card]
    omega
  have heq : cp H = cp G := by
    obtain ⟨D, hg, _, hc⟩ := cp_spec hH
    by_cases hD : D.Nonempty
    · obtain ⟨K, hK⟩ := hD
      have hcyc := hg K hK
      have hR := even_sdiff_of_le K.spanningCoe_le hH
        (even_spanningCoe_of_isCycle hcyc)
      have hlow := hlo (H \ K.spanningCoe) (cycle_delete_lt hcyc) hR
      have hupp := cp_le_delete_add_one hH K hcyc
      omega
    · have hz : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
      simp only [hz, Finset.card_empty] at hc
      omega
  refine ⟨H, hHG, hH, heq, ?_⟩
  intro J hJH hJ
  rw [heq]
  exact hlo J hJH hJ

open scoped Classical in
/-- UNCONDITIONAL cycle-extendable reduction, now obtained from the stronger
exact critical-subgraph selection. -/
theorem exists_cycleExtendable_subgraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : EvenGraph G) :
    ∃ H : SimpleGraph V, H ≤ G ∧ EvenGraph H ∧ cp G ≤ cp H ∧ CycleExtendable H := by
  obtain ⟨H, hHG, hH, heq, hcrit⟩ := exists_cycleCritical_subgraph G hG
  exact ⟨H, hHG, hH, heq.ge, cycleCritical_implies_cycleExtendable hH hcrit⟩

open scoped Classical in
/-- The same linear coefficient bounds `cp` on every finite even cycle-extendable
graph, including disconnected graphs and graphs with isolated vertices. -/
def UniformCycleExtendableBound (C : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    EvenGraph G → CycleExtendable G → cp G ≤ C * Fintype.card V

open scoped Classical in
/-- CONDITIONAL: a bound restricted to cycle-extendable graphs gives the universal
exact pure-cycle partition bound, with the same coefficient. -/
theorem cycleExtendable_bound_implies_even {C : ℕ}
    (hC : UniformCycleExtendableBound.{u} C) : UniformEvenCycleBound.{u} C := by
  intro V _ _ G hG
  obtain ⟨H, _, hH, hcp, hCE⟩ := exists_cycleExtendable_subgraph G hG
  exact (cp_le_iff hG _).mp (hcp.trans (hC H hH hCE))

open scoped Classical in
/-- The converse restriction also preserves the coefficient, by minimality of `cp`. -/
theorem even_bound_implies_cycleExtendable_bound {C : ℕ}
    (hC : UniformEvenCycleBound.{u} C) : UniformCycleExtendableBound.{u} C := by
  intro V _ _ G hG _
  exact (cp_le_iff hG _).mpr (hC G hG)

open scoped Classical in
/-- Exact same-coefficient equivalence of the restricted and universal even bounds. -/
theorem uniform_cycleExtendable_bound_iff_even (C : ℕ) :
    UniformCycleExtendableBound.{u} C ↔ UniformEvenCycleBound.{u} C :=
  ⟨cycleExtendable_bound_implies_even, even_bound_implies_cycleExtendable_bound⟩

open scoped Classical in
/-- The restricted hypothesis can equivalently be stated using actual partitions. -/
theorem uniform_cycleExtendable_bound_iff_partitions (C : ℕ) :
    UniformCycleExtendableBound.{u} C ↔
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        EvenGraph G → CycleExtendable G →
          ∃ D : Finset G.Subgraph, (∀ K ∈ D, IsCycle K.coe) ∧
            IsDecomposition G D ∧ D.card ≤ C * Fintype.card V := by
  constructor
  · intro hC V _ _ G hG hCE
    exact (cp_le_iff hG _).mp (hC G hG hCE)
  · intro hC V _ _ G hG hCE
    exact (cp_le_iff hG _).mpr (hC G hG hCE)

open scoped Classical in
/-- CONDITIONAL bridge to the exact original asymptotic proposition.
The only bound assumption is the displayed restricted uniform bound. -/
theorem cycleExtendable_bound_implies_target {C : ℕ}
    (hC : UniformCycleExtendableBound.{u} C) : FaithfulTarget.{u} :=
  universal_even_bound_implies_target ⟨C, cycleExtendable_bound_implies_even hC⟩

open scoped Classical in
/-- CONDITIONAL EQUIVALENCE: neither side is asserted. This isolates the still-open
linear bound entirely to finite even cycle-extendable graphs. -/
theorem faithful_iff_cycleExtendable_bound :
    FaithfulTarget.{u} ↔ ∃ C : ℕ, UniformCycleExtendableBound.{u} C := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := faithful_implies_universal_even_bound h
    exact ⟨C, even_bound_implies_cycleExtendable_bound hC⟩
  · rintro ⟨C, hC⟩
    exact cycleExtendable_bound_implies_target hC


/-- The still-unproved linear bound restricted to the full critical class. -/
def UniformCycleCriticalBound (C : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    EvenGraph G → CycleCritical G → cp G ≤ C * Fintype.card V

/-- CONDITIONAL: full criticality suffices with the same coefficient. -/
theorem cycleCritical_bound_implies_even {C : ℕ}
    (hC : UniformCycleCriticalBound.{u} C) : UniformEvenCycleBound.{u} C := by
  intro V _ _ G hG
  obtain ⟨H, _, hH, heq, hcrit⟩ := exists_cycleCritical_subgraph G hG
  have hb := hC H hH hcrit
  rw [heq] at hb
  exact (cp_le_iff hG _).mp hb

/-- Restricting a universal bound to the critical class loses no coefficient. -/
theorem even_bound_implies_cycleCritical_bound {C : ℕ}
    (hC : UniformEvenCycleBound.{u} C) : UniformCycleCriticalBound.{u} C := by
  intro V _ _ G hG _
  exact (cp_le_iff hG _).mpr (hC G hG)

/-- Exact same-coefficient equivalence; neither bound is asserted. -/
theorem uniform_cycleCritical_bound_iff_even (C : ℕ) :
    UniformCycleCriticalBound.{u} C ↔ UniformEvenCycleBound.{u} C :=
  ⟨cycleCritical_bound_implies_even, even_bound_implies_cycleCritical_bound⟩

/-- The original asymptotic target reduces to a uniform bound on the smaller
full critical class. The required existence of a coefficient remains unproved. -/
theorem faithful_iff_cycleCritical_bound :
    FaithfulTarget.{u} ↔ ∃ C : ℕ, UniformCycleCriticalBound.{u} C := by
  rw [faithful_iff_universal_even_bound]
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C, even_bound_implies_cycleCritical_bound hC⟩
  · rintro ⟨C, hC⟩
    exact ⟨C, cycleCritical_bound_implies_even hC⟩

end Erdos184Reduction
