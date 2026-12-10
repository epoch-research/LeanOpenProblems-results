import Submission.DFSSeparator

/-!
# Bounded-circumference edge partitions via search forests

A graph with no simple cycle of length at least `L ≥ 3` has an edge partition
into subgraphs of order at most `3 * L`.  The sum of their orders is at most
twice the number of vertices of the original graph.  Consequently the same
bound holds for total vertex-support mass.

This is a standalone auxiliary result, not an Erdős–Gallai decomposition into
cycles and single edges.
-/

namespace DFSPartition

open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

open scoped Classical in
/-- The piece charged to `S`: all currently remaining edges touching `S`.
Edges with both endpoints in the boundary are deliberately excluded. -/
noncomputable def cutPiece (U S : Finset V) : G.Subgraph where
  verts := (↑(S ∪ boundary G U S) : Set V)
  Adj x y := G.Adj x y ∧ x ∈ U ∧ y ∈ U ∧ (x ∈ S ∨ y ∈ S)
  adj_sub := fun h => h.1
  edge_vert := by
    intro x y h
    apply Finset.mem_union.mpr
    by_cases hx : x ∈ S
    · exact Or.inl hx
    · exact Or.inr ((mem_boundary G).mpr ⟨h.2.1, hx, y, h.2.2.2.resolve_left hx, h.1.symm⟩)
  symm.symm x y h := ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩

@[simp] lemma cutPiece_adj {U S : Finset V} {x y : V} :
    (cutPiece G U S).Adj x y ↔ G.Adj x y ∧ x ∈ U ∧ y ∈ U ∧ (x ∈ S ∨ y ∈ S) := Iff.rfl

lemma cutPiece_verts_subset {U S : Finset V} (hS : S ⊆ U) :
    (cutPiece G U S).verts ⊆ (U : Set V) := by
  classical
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · exact hS h
  · exact ((mem_boundary G).mp h).1

lemma cutPiece_order_le (U S : Finset V) :
    (cutPiece G U S).verts.ncard ≤ S.card + (boundary G U S).card := by
  classical
  change (↑(S ∪ boundary G U S) : Set V).ncard ≤ _
  rw [Set.ncard_coe_finset]
  exact Finset.card_union_le _ _

/-- An edge partition of the induced graph on an active set, retaining all
pieces as subgraphs of the original ambient graph. -/
def IsPartitionOn (U : Finset V) (D : Finset G.Subgraph) : Prop :=
  Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H => H.edgeSet) ∧
  ∀ x y, (∃ H ∈ D, H.Adj x y) ↔ G.Adj x y ∧ x ∈ U ∧ y ∈ U

lemma isPartitionOn_empty : IsPartitionOn G ∅ ∅ := by
  simp [IsPartitionOn]

open scoped Classical in
lemma IsPartitionOn.insert_cutPiece {U S : Finset V} {D : Finset G.Subgraph}
    (hD : IsPartitionOn G (U \ S) D) :
    IsPartitionOn G U (insert (cutPiece G U S) D) := by
  classical
  have hdisj : ∀ K ∈ D, Disjoint (cutPiece G U S).edgeSet K.edgeSet := by
    intro K hK
    apply Set.disjoint_left.mpr
    intro e heP heK
    induction e using Sym2.ind with
    | _ x y =>
      have hP := (Subgraph.mem_edgeSet.mp heP)
      have hrest := (hD.2 x y).mp ⟨K, hK, Subgraph.mem_edgeSet.mp heK⟩
      rcases hP.2.2.2 with hx | hy
      · exact (Finset.mem_sdiff.mp hrest.2.1).2 hx
      · exact (Finset.mem_sdiff.mp hrest.2.2).2 hy
  refine ⟨?_, ?_⟩
  · rw [Finset.coe_insert]
    exact hD.1.insert (fun K hK _ => hdisj K hK)
  · intro x y
    constructor
    · rintro ⟨H, hH, hxy⟩
      rcases Finset.mem_insert.mp hH with rfl | hH
      · exact ⟨hxy.1, hxy.2.1, hxy.2.2.1⟩
      · have h := (hD.2 x y).mp ⟨H, hH, hxy⟩
        exact ⟨h.1, (Finset.mem_sdiff.mp h.2.1).1, (Finset.mem_sdiff.mp h.2.2).1⟩
    · rintro ⟨hxy, hxU, hyU⟩
      by_cases ht : x ∈ S ∨ y ∈ S
      · exact ⟨cutPiece G U S, Finset.mem_insert_self _ _, hxy, hxU, hyU, ht⟩
      · have hxS : x ∉ S := fun hx => ht (Or.inl hx)
        have hyS : y ∉ S := fun hy => ht (Or.inr hy)
        obtain ⟨H, hH, hxy'⟩ := (hD.2 x y).mpr
          ⟨hxy, Finset.mem_sdiff.mpr ⟨hxU, hxS⟩, Finset.mem_sdiff.mpr ⟨hyU, hyS⟩⟩
        exact ⟨H, Finset.mem_insert_of_mem hH, hxy'⟩

open scoped Classical in
lemma IsPartitionOn.isDecomposition [Fintype V] {D : Finset G.Subgraph}
    (hD : IsPartitionOn G Finset.univ D) : SimpleGraph.IsDecomposition G D := by
  refine ⟨hD.1, ?_⟩
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Set.mem_iUnion, exists_prop, Subgraph.mem_edgeSet, SimpleGraph.mem_edgeSet]
    simpa only [Finset.mem_univ, and_true] using hD.2 x y

namespace ParentForest

variable {G} (F : ParentForest G)

open scoped Classical in
/-- Abstract recursive partition theorem for a finite search forest with short
ancestor edges.  The sum bound counts all declared vertices, not just supports. -/
theorem exists_partitionOn {L : ℕ} (hL : 0 < L)
    (hcomp : ∀ x y, G.Adj x y → F.Ancestor x y ∨ F.Ancestor y x)
    (hgap : ∀ {a x}, G.Adj a x → F.Ancestor a x → F.depth x - F.depth a < L)
    (U : Finset V) (hU : F.Closed U) :
    ∃ D : Finset G.Subgraph, IsPartitionOn G U D ∧
      (∀ H ∈ D, H.verts ⊆ (U : Set V) ∧ H.verts.ncard ≤ 3 * L) ∧
      (∑ H ∈ D, H.verts.ncard) ≤ 2 * U.card := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hne : U.Nonempty
    · obtain ⟨S, hSU, hS, hdown, hsize, hbound, hcharge⟩ := F.exists_separator hL hcomp hgap hU hne
      obtain ⟨D, hD, horders, hmass⟩ := ih (U \ S) (Finset.sdiff_ssubset hSU hS)
        (F.closed_sdiff hU hdown)
      let P := cutPiece G U S
      have hPsize : P.verts.ncard ≤ 3 * L := by
        have := cutPiece_order_le G U S
        dsimp [P]
        omega
      have hPcharge : P.verts.ncard ≤ 2 * S.card := by
        have := cutPiece_order_le G U S
        dsimp [P]
        omega
      refine ⟨insert P D, hD.insert_cutPiece G, ?_, ?_⟩
      · intro H hH
        rcases Finset.mem_insert.mp hH with rfl | hH
        · exact ⟨cutPiece_verts_subset G hSU, hPsize⟩
        · refine ⟨?_, (horders H hH).2⟩
          intro x hx
          exact (Finset.mem_sdiff.mp ((horders H hH).1 hx)).1
      · have hins : (∑ H ∈ insert P D, H.verts.ncard) ≤ P.verts.ncard + ∑ H ∈ D, H.verts.ncard := by
          by_cases hPD : P ∈ D
          · rw [Finset.insert_eq_of_mem hPD]
            omega
          · rw [Finset.sum_insert hPD]
        have hcards := Finset.card_sdiff_add_card_eq_card hSU
        omega
    · have hzero : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst U
      exact ⟨∅, isPartitionOn_empty G, by simp, by simp⟩

end ParentForest

open scoped Classical in
/-- **Bounded-circumference partition theorem.**  If every simple cycle is
shorter than `L ≥ 3`, edges can be partitioned into subgraphs of order at most
`3L`, and the total of their orders is at most `2|V|`. -/
theorem exists_decomposition_of_no_long_cycle [Fintype V] {L : ℕ} (hL : 3 ≤ L)
    (hno : ∀ (v : V) (p : G.Walk v v), p.IsCycle → p.length < L) :
    ∃ D : Finset G.Subgraph, SimpleGraph.IsDecomposition G D ∧
      (∀ H ∈ D, H.verts.ncard ≤ 3 * L) ∧
      (∑ H ∈ D, H.verts.ncard) ≤ 2 * Fintype.card V := by
  classical
  obtain ⟨F, hcomp⟩ := ParentForest.exists_search_forest (G := G)
  have hgap : ∀ {a x}, G.Adj a x → F.Ancestor a x → F.depth x - F.depth a < L := by
    intro a x ha hax
    have := F.ancestor_gap_le hL hno ha hax
    omega
  obtain ⟨D, hD, horders, hmass⟩ := F.exists_partitionOn (by omega : 0 < L) hcomp hgap
    Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
  exact ⟨D, hD.isDecomposition G, fun H hH => (horders H hH).2, by simpa using hmass⟩

open scoped Classical in
/-- The same partition also has total vertex-support mass at most `2|V|`.
The order bound still counts every declared vertex of each subgraph. -/
theorem exists_decomposition_support_bound [Fintype V] {L : ℕ} (hL : 3 ≤ L)
    (hno : ∀ (v : V) (p : G.Walk v v), p.IsCycle → p.length < L) :
    ∃ D : Finset G.Subgraph, SimpleGraph.IsDecomposition G D ∧
      (∀ H ∈ D, H.verts.ncard ≤ 3 * L) ∧
      (∑ H ∈ D, H.support.ncard) ≤ 2 * Fintype.card V := by
  obtain ⟨D, hD, horders, hmass⟩ := exists_decomposition_of_no_long_cycle G hL hno
  refine ⟨D, hD, horders, le_trans ?_ hmass⟩
  exact Finset.sum_le_sum (fun H _ => Set.ncard_mono H.support_subset_verts)

end DFSPartition
