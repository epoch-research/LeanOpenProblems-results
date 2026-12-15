import Submission.CutDense

/-!
# Cluster fibres and neighbor lists

All sets are finite and taken inside an explicit ambient set. In particular, a
pool's share of a cluster is `core W cluster i`, whether or not `W` is the
ambient set of graph vertices.
-/

namespace Erdos184.Pool

open CutDense

variable {V I : Type*}

/-- The vertices of a fixed cluster inside a specified finite set. -/
noncomputable def core (s : Finset V) (cluster : V → I) (i : I) : Finset V :=
  open scoped Classical in s.filter (fun v ↦ cluster v = i)

@[simp] theorem mem_core {s : Finset V} {cluster : V → I} {i : I} {v : V} :
    v ∈ core s cluster i ↔ v ∈ s ∧ cluster v = i := by
  classical
  simp [core]

theorem core_subset (s : Finset V) (cluster : V → I) (i : I) : core s cluster i ⊆ s :=
  fun _ hv ↦ (mem_core.mp hv).1

theorem core_mono {s t : Finset V} (h : s ⊆ t) (cluster : V → I) (i : I) :
    core s cluster i ⊆ core t cluster i :=
  fun _ hv ↦ mem_core.mpr ⟨h (mem_core.mp hv).1, (mem_core.mp hv).2⟩
theorem core_eq_self {s : Finset V} {cluster : V → I} {i : I}
    (h : ∀ v ∈ s, cluster v = i) : core s cluster i = s := by
  ext v
  simp only [mem_core]
  exact ⟨And.left, fun hv ↦ ⟨hv, h v hv⟩⟩
theorem core_eq_empty {s : Finset V} {cluster : V → I} {i : I}
    (h : ∀ v ∈ s, cluster v ≠ i) : core s cluster i = ∅ := by
  ext v
  simp only [mem_core, Finset.notMem_empty, iff_false]
  exact fun ⟨hv, he⟩ ↦ h v hv he

@[simp] theorem core_empty (cluster : V → I) (i : I) : core ∅ cluster i = ∅ :=
  core_eq_empty (by simp)

theorem core_union [DecidableEq V] (a b : Finset V) (cluster : V → I) (i : I) :
    core (a ∪ b) cluster i = core a cluster i ∪ core b cluster i := by
  ext v
  simp only [mem_core, Finset.mem_union]
  tauto

theorem disjoint_core_of_ne {s t : Finset V} {cluster : V → I} {i j : I} (h : i ≠ j) :
    Disjoint (core s cluster i) (core t cluster j) :=
  Finset.disjoint_left.mpr fun _ hv hw ↦ h ((mem_core.mp hv).2.symm.trans (mem_core.mp hw).2)

/-- Use `P.part` as the cluster map for a `Finpartition`, with index set
`P.parts`. Its fibres on any finite set are precisely intersections with the
parts. -/
theorem core_finpartition [DecidableEq V] {s : Finset V} (P : Finpartition s)
    {i : Finset V} (hi : i ∈ P.parts) (W : Finset V) :
    core W P.part i = W ∩ i := by
  ext v
  rw [mem_core, Finset.mem_inter, P.part_eq_iff_mem hi]

/-- The ambient fibre of `P.part` is the full partition part. -/
@[simp] theorem core_finpartition_full [DecidableEq V] {s : Finset V} (P : Finpartition s)
    {i : Finset V} (hi : i ∈ P.parts) : core s P.part i = i := by
  rw [core_finpartition P hi, Finset.inter_eq_right.mpr (P.subset hi)]

/-- The neighbors of `v` in a specified finite set (which need not contain `v`). -/
noncomputable def neighbors (G : SimpleGraph V) (s : Finset V) (v : V) : Finset V :=
  open scoped Classical in s.filter (G.Adj v)

@[simp] theorem mem_neighbors {G : SimpleGraph V} {s : Finset V} {v w : V} :
    w ∈ neighbors G s v ↔ w ∈ s ∧ G.Adj v w := by
  classical
  simp [neighbors]

theorem neighbors_subset (G : SimpleGraph V) (s : Finset V) (v : V) :
    neighbors G s v ⊆ s := fun _ hw ↦ (mem_neighbors.mp hw).1

@[simp] theorem card_neighbors (G : SimpleGraph V) (s : Finset V) (v : V) :
    (neighbors G s v).card = degreeIn G s v := rfl

/-- Neighbors of `v` whose rank is strictly below `v`'s rank. -/
noncomputable def earlierNeighbors (G : SimpleGraph V) (s : Finset V)
    (rank : V → ℕ) (v : V) : Finset V :=
  (neighbors G s v).filter (fun w ↦ rank w < rank v)

@[simp] theorem mem_earlierNeighbors {G : SimpleGraph V} {s : Finset V} {rank : V → ℕ}
    {v w : V} : w ∈ earlierNeighbors G s rank v ↔ w ∈ s ∧ G.Adj v w ∧ rank w < rank v := by
  simp only [earlierNeighbors, Finset.mem_filter, mem_neighbors, and_assoc]

theorem earlierNeighbors_subset (G : SimpleGraph V) (s : Finset V) (rank : V → ℕ) (v : V) :
    earlierNeighbors G s rank v ⊆ s := fun _ hw ↦ (mem_earlierNeighbors.mp hw).1

theorem neighbors_inter_core [DecidableEq V] {W s : Finset V} (hW : W ⊆ s)
    (G : SimpleGraph V) (cluster : V → I) (i : I) (v : V) :
    neighbors G (core s cluster i) v ∩ W = neighbors G (core W cluster i) v := by
  ext w
  simp only [Finset.mem_inter, mem_neighbors, mem_core]
  exact ⟨fun ⟨⟨⟨_, hi⟩, ha⟩, hw⟩ ↦ ⟨⟨hw, hi⟩, ha⟩,
    fun ⟨⟨hw, hi⟩, ha⟩ ↦ ⟨⟨⟨hW hw, hi⟩, ha⟩, hw⟩⟩

theorem earlierNeighbors_inter_core [DecidableEq V] {W s : Finset V} (hW : W ⊆ s)
    (G : SimpleGraph V) (cluster : V → I) (i : I) (rank : V → ℕ) (v : V) :
    earlierNeighbors G (core s cluster i) rank v ∩ W =
      earlierNeighbors G (core W cluster i) rank v := by
  ext w
  simp only [Finset.mem_inter, mem_earlierNeighbors, mem_core]
  exact ⟨fun ⟨⟨⟨_, hi⟩, he⟩, hw⟩ ↦ ⟨⟨hw, hi⟩, he⟩,
    fun ⟨⟨hw, hi⟩, he⟩ ↦ ⟨⟨⟨hW hw, hi⟩, he⟩, hw⟩⟩

/-- The edge count is monotone in both finite sets. -/
theorem crossEdges_mono (G : SimpleGraph V) {a a' b b' : Finset V}
    (ha : a ⊆ a') (hb : b ⊆ b') : crossEdges G a b ≤ crossEdges G a' b' := by
  unfold crossEdges
  exact (Finset.sum_le_sum (fun v _ ↦ degreeIn_mono G hb v)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ ↦ Nat.zero_le _))

end Erdos184.Pool
