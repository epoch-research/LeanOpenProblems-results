import Submission.Spec
import Submission.TwoClonePathLift184

/-!
# A conditional cycle decomposition of a two-clone blowup

If the edges of a finite graph are partitioned by `k` nonempty simple paths,
then its independent two-clone blowup has a decomposition into at most `2*k`
connected 2-regular pieces. This is a conditional reduction, not a proof of
Erdős problem 184.
-/

open SimpleGraph
open Erdos184.TwoClonePathLift

namespace Erdos184.TwoClonePathPartition

open scoped Classical in
/-- A single nonempty simple path yields one or two cycle pieces in the
ambient blowup, partitioning precisely the blowup of the path's edges. -/
theorem path_piece_family {V : Type*} [Fintype V] (G : SimpleGraph V)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hlen : 0 < p.length) :
    ∃ D : Finset (blowup G).Subgraph,
      (∀ H ∈ D, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      (D : Set (blowup G).Subgraph).PairwiseDisjoint (fun H ↦ H.edgeSet) ∧
      (⋃ H ∈ D, H.edgeSet) = (blowup p.toSubgraph.spanningCoe).edgeSet ∧
      D.card ≤ 2 := by
  classical
  by_cases h : p.length = 1
  · obtain ⟨H, hH, he⟩ := simple_path_one_regular_piece G p hp h
    refine ⟨{H}, ?_, ?_, ?_, ?_⟩
    · intro K hK
      have : K = H := Finset.mem_singleton.mp hK
      subst K
      exact hH
    · intro K hK L hL hKL
      have hK' : K = H := Finset.mem_singleton.mp hK
      have hL' : L = H := Finset.mem_singleton.mp hL
      exact (hKL (hK'.trans hL'.symm)).elim
    · ext e
      simp only [Set.mem_iUnion, Finset.mem_singleton]
      constructor
      · rintro ⟨K, rfl, heK⟩
        exact he ▸ heK
      · intro he'
        exact ⟨H, rfl, he.symm ▸ he'⟩
    · simp
  · obtain ⟨H, K, hH, hK, hd, he⟩ :=
      simple_path_two_regular_pieces G p hp (by omega)
    refine ⟨{H, K}, ?_, ?_, ?_, ?_⟩
    · intro J hJ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
      rcases hJ with rfl | rfl
      · exact hH
      · exact hK
    · intro J hJ L hL hJL
      change J ∈ ({H, K} : Finset (blowup G).Subgraph) at hJ
      change L ∈ ({H, K} : Finset (blowup G).Subgraph) at hL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hJ hL
      rcases hJ with rfl | rfl <;> rcases hL with rfl | rfl
      · exact (hJL rfl).elim
      · exact hd
      · exact hd.symm
      · exact (hJL rfl).elim
    · ext e
      rw [← he]
      simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, Set.mem_union]
      constructor
      · rintro ⟨J, hJ, heJ⟩
        rcases hJ with rfl | rfl
        · exact Or.inl heJ
        · exact Or.inr heJ
      · rintro (heH | heK)
        · exact ⟨H, Or.inl rfl, heH⟩
        · exact ⟨K, Or.inr rfl, heK⟩
    · exact Finset.card_le_two

/-- If paths cover the source edge set, their blowups cover all blowup edges. -/
theorem path_blowups_cover {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (u v : Fin k → V) (p : ∀ i, G.Walk (u i) (v i))
    (hcover : (⋃ i, (p i).edgeSet) = G.edgeSet) :
    (⋃ i, (blowup (p i).toSubgraph.spanningCoe).edgeSet) = (blowup G).edgeSet := by
  have hsup : (⨆ i, (p i).toSubgraph.spanningCoe) = G := by
    apply SimpleGraph.edgeSet_inj.mp
    rw [SimpleGraph.edgeSet_iSup]
    simpa only [Subgraph.edgeSet_spanningCoe, Walk.edgeSet_toSubgraph] using hcover
  calc
    (⋃ i, (blowup (p i).toSubgraph.spanningCoe).edgeSet) =
        (⨆ i, blowup (p i).toSubgraph.spanningCoe).edgeSet :=
      SimpleGraph.edgeSet_iSup.symm
    _ = (blowup (⨆ i, (p i).toSubgraph.spanningCoe)).edgeSet := by rw [blowup_iSup]
    _ = (blowup G).edgeSet := by rw [hsup]

open scoped Classical in
/-- **Conditional partition theorem.** A pairwise edge-disjoint covering
family of `k` nonempty simple paths lifts to at most `2*k` connected
2-regular subgraphs, which edge-decompose the independent two-clone blowup.
The paths may share vertices; their endpoints may vary with the index. -/
theorem path_partition_lifts_to_cycle_decomposition
    {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (u v : Fin k → V) (p : ∀ i, G.Walk (u i) (v i))
    (hpath : ∀ i, (p i).IsPath)
    (hnonempty : ∀ i, 0 < (p i).length)
    (hdisjoint : Pairwise (fun i j ↦ Disjoint (p i).edgeSet (p j).edgeSet))
    (hcover : (⋃ i, (p i).edgeSet) = G.edgeSet) :
    ∃ D : Finset (blowup G).Subgraph,
      (∀ H ∈ D, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      IsDecomposition (blowup G) D ∧ D.card ≤ 2 * k := by
  classical
  have hlocal : ∀ i, ∃ D : Finset (blowup G).Subgraph,
      (∀ H ∈ D, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      (D : Set (blowup G).Subgraph).PairwiseDisjoint (fun H ↦ H.edgeSet) ∧
      (⋃ H ∈ D, H.edgeSet) = (blowup (p i).toSubgraph.spanningCoe).edgeSet ∧
      D.card ≤ 2 := by
    intro i
    exact path_piece_family G (p i) (hpath i) (hnonempty i)
  choose F hF using hlocal
  let D : Finset (blowup G).Subgraph := Finset.univ.biUnion F
  refine ⟨D, ?_, ?_, ?_⟩
  · intro H hH
    obtain ⟨i, _, hHi⟩ := Finset.mem_biUnion.mp hH
    exact (hF i).1 H hHi
  · constructor
    · intro H hH K hK hHK
      obtain ⟨i, _, hHi⟩ := Finset.mem_biUnion.mp hH
      obtain ⟨j, _, hKj⟩ := Finset.mem_biUnion.mp hK
      by_cases hij : i = j
      · subst j
        exact (hF i).2.1 hHi hKj hHK
      · have hd := disjoint_walk_blowups G (p i) (p j) (hdisjoint hij)
        apply hd.mono
        · intro e he
          rw [← (hF i).2.2.1]
          exact Set.mem_iUnion.mpr ⟨H, Set.mem_iUnion.mpr ⟨hHi, he⟩⟩
        · intro e he
          rw [← (hF j).2.2.1]
          exact Set.mem_iUnion.mpr ⟨K, Set.mem_iUnion.mpr ⟨hKj, he⟩⟩
    · ext e
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨H, _, he⟩
        exact H.edgeSet_subset he
      · intro he
        have he' : e ∈ ⋃ i, (blowup (p i).toSubgraph.spanningCoe).edgeSet := by
          rw [path_blowups_cover G u v p hcover]
          exact he
        obtain ⟨i, hei⟩ := Set.mem_iUnion.mp he'
        rw [← (hF i).2.2.1] at hei
        obtain ⟨H, hH, heH⟩ := by simpa only [Set.mem_iUnion] using hei
        exact ⟨H, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hH⟩, heH⟩
  · calc
      D.card ≤ ∑ i ∈ (Finset.univ : Finset (Fin k)), (F i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin k)), (2 : ℕ) :=
        Finset.sum_le_sum (fun i _ ↦ (hF i).2.2.2)
      _ = 2 * k := by simp [Nat.mul_comm]

open scoped Classical in
/-- The preceding stronger cycle-only result also has the exact piece predicate
used by the Erdős 184 specification. -/
theorem path_partition_lifts_to_spec_decomposition
    {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (u v : Fin k → V) (p : ∀ i, G.Walk (u i) (v i))
    (hpath : ∀ i, (p i).IsPath)
    (hnonempty : ∀ i, 0 < (p i).length)
    (hdisjoint : Pairwise (fun i j ↦ Disjoint (p i).edgeSet (p j).edgeSet))
    (hcover : (⋃ i, (p i).edgeSet) = G.edgeSet) :
    ∃ D : Finset (blowup G).Subgraph,
      (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
      IsDecomposition (blowup G) D ∧ D.card ≤ 2 * k := by
  obtain ⟨D, hD, hd, hcard⟩ :=
    path_partition_lifts_to_cycle_decomposition G u v p hpath hnonempty hdisjoint hcover
  refine ⟨D, ?_, hd, hcard⟩
  intro H hH
  left
  refine ⟨(hD H hH).1, ?_⟩
  intro x
  -- The specification and the stronger statement can select different finite
  -- neighbor-set instances; `Set.ncard` is independent of that choice.
  have hh := (hD H hH).2 x
  simpa only [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card,
    Set.fintypeCard_eq_ncard] using hh

open scoped Classical in
/-- If the source has at most one path per vertex, then its two-clone blowup
has at most one cycle piece per blowup vertex.  The hypothesis is a path
partition of the source; this does not assert such a representation for an
arbitrary target graph. -/
theorem path_partition_lifts_to_linear_decomposition
    {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (u v : Fin k → V) (p : ∀ i, G.Walk (u i) (v i))
    (hpath : ∀ i, (p i).IsPath)
    (hnonempty : ∀ i, 0 < (p i).length)
    (hdisjoint : Pairwise (fun i j ↦ Disjoint (p i).edgeSet (p j).edgeSet))
    (hcover : (⋃ i, (p i).edgeSet) = G.edgeSet)
    (hk : k ≤ Fintype.card V) :
    ∃ D : Finset (blowup G).Subgraph,
      (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
      IsDecomposition (blowup G) D ∧ D.card ≤ Fintype.card (V × Bool) := by
  obtain ⟨D, hgood, hdecomp, hcard⟩ :=
    path_partition_lifts_to_spec_decomposition G u v p hpath hnonempty hdisjoint hcover
  refine ⟨D, hgood, hdecomp, ?_⟩
  have hsize : Fintype.card (V × Bool) = 2 * Fintype.card V := by
    simp [Nat.mul_comm]
  rw [hsize]
  exact hcard.trans (Nat.mul_le_mul_left 2 hk)

end Erdos184.TwoClonePathPartition

#print axioms Erdos184.TwoClonePathPartition.path_partition_lifts_to_linear_decomposition
#print axioms Erdos184.TwoClonePathPartition.path_piece_family
#print axioms Erdos184.TwoClonePathPartition.path_blowups_cover
#print axioms Erdos184.TwoClonePathPartition.path_partition_lifts_to_cycle_decomposition
#print axioms Erdos184.TwoClonePathPartition.path_partition_lifts_to_spec_decomposition
