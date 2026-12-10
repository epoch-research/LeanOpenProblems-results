import Submission.LocalDefs
import Submission.CutPartitionRec

/-!
# Cut decomposition into expanding parts

Use `Weighted184.nonempty_cutPartition R s` to obtain a certificate `D`.
`D.partition` partitions **all** vertices; `D.parts` keeps just its
non-singleton blocks. `D.outside_degree_le` bounds the sum of the ambient
degrees of the omitted vertices, and `D.directed_le` bounds the sum of the
external degrees of *all* vertices. The corresponding undirected edge
bound is `D.crossing_edges_le`. With `b = Fintype.card V`, these bounds are
`2*s*b*Nat.log 2 b` and `s*b*Nat.log 2 b`, respectively.

`Weighted184.exists_expanding_parts` is the finset-only interface. It needs
no decidability hypotheses. For a goal written with different instances of
`DecidableEq` or `DecidableRel`, use `convert! exists_expanding_parts R s`.
-/

namespace Weighted184

variable {V : Type*} {R : SimpleGraph V} {s : ℕ}

/-- Testing expansion on one vertex shows that a non-singleton expanding
block has strictly more than `s` vertices. -/
theorem Expands.lt_card_of_one_lt {C : Finset V} (h : Expands R s C) (hC : 1 < C.card) :
    s < C.card := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
  have hs : {x} ⊆ C := Finset.singleton_subset_iff.mpr hx
  calc
    s ≤ ((C \ {x}).filter (R.Adj x)).card := by
      have half : 2 * ({x} : Finset V).card ≤ C.card := by rw [Finset.card_singleton]; omega
      simpa [cut] using h {x} hs half
    _ ≤ (C \ {x}).card := Finset.card_filter_le ..
    _ < C.card := by rw [Finset.card_sdiff_of_subset hs, Finset.card_singleton]; omega

variable [Fintype V]

open Classical in
/-- A full partition together with expansion of every block and a budget
for edges crossing between them (both orientations counted). -/
structure CutPartition (R : SimpleGraph V) (s : ℕ) where
  partition : Finpartition (Finset.univ : Finset V)
  expands_blocks : ∀ C ∈ partition.parts, Expands R s C
  sum_cut_le : (∑ C ∈ partition.parts, cut R C (Finset.univ \ C)) ≤
    2*s*Fintype.card V*Nat.log 2 (Fintype.card V)

/-- A cut decomposition exists at every threshold, including `s = 0`. -/
theorem nonempty_cutPartition (R : SimpleGraph V) (s : ℕ) : Nonempty (CutPartition R s) := by
  classical
  obtain ⟨P, hP, hc⟩ := CutPartition.exists_finpartition R s (Finset.univ : Finset V)
  exact ⟨⟨P, hP, by simpa only [Finset.card_univ] using hc⟩⟩

namespace CutPartition

variable (D : CutPartition R s)

open Classical in
/-- The non-singleton blocks, for use as routing parts. -/
def parts : Finset (Finset V) := D.partition.parts.filter fun C => 1 < C.card

open Classical in
@[simp] theorem mem_parts {C : Finset V} : C ∈ D.parts ↔ C ∈ D.partition.parts ∧ 1 < C.card :=
  Finset.mem_filter

open Classical in
theorem disjoint : (D.parts : Set (Finset V)).PairwiseDisjoint id :=
  D.partition.disjoint.subset fun _ hC => (D.mem_parts.mp hC).1

theorem expands (C : Finset V) (hC : C ∈ D.parts) : Expands R s C :=
  D.expands_blocks C (D.mem_parts.mp hC).1

theorem lt_card (C : Finset V) (hC : C ∈ D.parts) : s < C.card :=
  (D.expands C hC).lt_card_of_one_lt (D.mem_parts.mp hC).2

theorem sum_card_le : (∑ C ∈ D.parts, C.card) ≤ Fintype.card V := by
  classical
  calc
    _ ≤ ∑ C ∈ D.partition.parts, C.card := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
    _ = _ := D.partition.sum_card_parts.trans Finset.card_univ

theorem card_mul_le : D.parts.card * s ≤ Fintype.card V := by
  calc
    _ = ∑ _C ∈ D.parts, s := by simp
    _ ≤ ∑ C ∈ D.parts, C.card := Finset.sum_le_sum fun C hC => (D.lt_card C hC).le
    _ ≤ _ := D.sum_card_le

open Classical in
/-- Vertices not in any retained part. -/
noncomputable def outside : Finset V := Finset.univ \ D.parts.biUnion id

open Classical in
/-- The discarded vertices are precisely those whose full block is a singleton. -/
theorem mem_outside_iff {x : V} : x ∈ D.outside ↔ D.partition.part x = {x} := by
  have hx : x ∈ D.partition.part x := D.partition.mem_part (Finset.mem_univ x)
  have covered : x ∈ D.parts.biUnion id ↔ 1 < (D.partition.part x).card := by
    constructor
    · intro h
      obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp h
      rw [D.partition.part_eq_of_mem (D.mem_parts.mp hC).1 hxC]
      exact (D.mem_parts.mp hC).2
    · intro h
      have hP := D.partition.part_mem.mpr (Finset.mem_univ x)
      exact Finset.mem_biUnion.mpr ⟨_, D.mem_parts.mpr ⟨hP, h⟩, hx⟩
  simp only [outside, Finset.mem_sdiff, Finset.mem_univ, true_and, covered, not_lt]
  constructor
  · intro h
    exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hx) (by simpa using h)).symm
  · intro h; simp [h]

open Classical in
/-- Count directed crossing edges once at their source, or by the cuts of
all blocks (including singleton blocks). -/
theorem sum_external_eq_sum_cut :
    (∑ x : V, (R.neighborFinset x \ D.partition.part x).card) =
      ∑ C ∈ D.partition.parts, cut R C (Finset.univ \ C) := by
  rw [← sum_by_parts D.partition (fun x => (R.neighborFinset x \ D.partition.part x).card)]
  refine Finset.sum_congr rfl fun C hC => ?_
  unfold cut
  refine Finset.sum_congr rfl fun x hx => congrArg Finset.card ?_
  rw [D.partition.part_eq_of_mem hC hx]
  ext y; simp [and_comm]

open Classical in
/-- Total directed edges leaving their source's block. -/
theorem directed_le : (∑ x : V, (R.neighborFinset x \ D.partition.part x).card) ≤
    2*s*Fintype.card V*Nat.log 2 (Fintype.card V) :=
  D.sum_external_eq_sum_cut.le.trans D.sum_cut_le

open Classical in
/-- Total **ambient** degree of vertices not in the retained parts. A
singleton block contains no edges, so its entire degree is external. -/
theorem outside_degree_le : (∑ x ∈ D.outside, R.degree x) ≤
    2*s*Fintype.card V*Nat.log 2 (Fintype.card V) := by
  calc
    _ = ∑ x ∈ D.outside, (R.neighborFinset x \ D.partition.part x).card := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [D.mem_outside_iff.mp hx, sdiff_eq_left.mpr (R.neighborFinset_disjoint_singleton x),
        R.card_neighborFinset_eq_degree]
    _ ≤ ∑ x : V, (R.neighborFinset x \ D.partition.part x).card :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ _ := D.directed_le

open Classical in
/-- The spanning subgraph of exactly the separated (undirected) edges. -/
def crossingGraph : SimpleGraph V where
  Adj x y := R.Adj x y ∧ D.partition.part x ≠ D.partition.part y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

open Classical in
@[simp] theorem crossingGraph_adj {x y : V} : D.crossingGraph.Adj x y ↔
    R.Adj x y ∧ D.partition.part x ≠ D.partition.part y := Iff.rfl

theorem crossingGraph_le : D.crossingGraph ≤ R := fun _ _ h => h.1

open Classical in
@[simp] theorem crossingGraph_neighborFinset (x : V) :
    D.crossingGraph.neighborFinset x = R.neighborFinset x \ D.partition.part x := by
  ext y
  simp only [SimpleGraph.mem_neighborFinset, crossingGraph_adj, Finset.mem_sdiff]
  rw [D.partition.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ x)]
  exact and_congr_right' ne_comm

open Classical in
/-- With one charge per separated edge the factor of two disappears. -/
theorem crossing_edges_le : D.crossingGraph.edgeFinset.card ≤
    s*Fintype.card V*Nat.log 2 (Fintype.card V) := by
  have h := D.directed_le
  have hdeg : (∑ x : V, D.crossingGraph.degree x) =
      ∑ x : V, (R.neighborFinset x \ D.partition.part x).card := by
    simp only [← SimpleGraph.card_neighborFinset_eq_degree, D.crossingGraph_neighborFinset]
  rw [← hdeg, D.crossingGraph.sum_degrees_eq_twice_card_edges] at h
  have : 2 * D.crossingGraph.edgeFinset.card ≤ 2 * (s*Fintype.card V*Nat.log 2 (Fintype.card V)) := by
    simpa only [Nat.mul_assoc] using h
  omega

end CutPartition

open Classical in
/-- The non-singleton parts interface, without the full partition certificate. -/
theorem exists_expanding_parts (R : SimpleGraph V) (s : ℕ) :
    ∃ parts : Finset (Finset V), (parts : Set (Finset V)).PairwiseDisjoint id ∧
      (∑ C ∈ parts, C.card) ≤ Fintype.card V ∧ (∀ C ∈ parts, Expands R s C) ∧
      (∀ C ∈ parts, s < C.card) ∧ parts.card * s ≤ Fintype.card V ∧
      (∑ x ∈ Finset.univ \ parts.biUnion id, R.degree x) ≤
        2*s*Fintype.card V*Nat.log 2 (Fintype.card V) := by
  obtain ⟨D⟩ := nonempty_cutPartition R s
  exact ⟨D.parts, D.disjoint, D.sum_card_le, D.expands, D.lt_card, D.card_mul_le, D.outside_degree_le⟩

end Weighted184
