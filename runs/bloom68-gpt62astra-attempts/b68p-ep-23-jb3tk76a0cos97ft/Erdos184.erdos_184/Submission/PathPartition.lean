import FormalConjecturesUtil
import Submission.PathPartition.Construction

/-!
# A linear path partition of any finite simple graph

`exists_path_partition` gives an edge partition into at most `2 * Fintype.card V`
nonempty **simple paths**. In particular it is a path-or-cycle partition with
absolute constant `2`; no connectedness or parity assumption is needed.

The construction uses an endpoint exchange, with one reserve path and one
finishing slot per vertex. See `RootedPath.augment` and `exists_two_rooted_families`.
-/

namespace ErdosGallaiPathPartition

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A simple path with both endpoints packaged, so that pieces of a single
partition have the same type. -/
structure PathPiece (G : SimpleGraph V) where
  src : V
  dst : V
  walk : G.Walk src dst
  isPath : walk.IsPath

/-- The undirected edges of a piece, in the ambient vertex type. -/
abbrev PathPiece.edgeSet (p : PathPiece G) : Set (Sym2 V) := p.walk.edgeSet

/-- Forget which root slot supplied a path. -/
def RootedPath.toPiece {x : V} (p : RootedPath G x) : PathPiece G :=
  ⟨x, p.dst, p.walk, p.isPath⟩

variable [Fintype V]

/-- Every finite simple graph has a partition of its edges into at most twice
its number of vertices many nonempty simple paths. -/
theorem exists_path_partition (G : SimpleGraph V) :
    ∃ D : Finset (PathPiece G),
      (∀ p ∈ D, p.edgeSet.Nonempty) ∧
      (D : Set (PathPiece G)).PairwiseDisjoint PathPiece.edgeSet ∧
      (⋃ p ∈ D, p.edgeSet) = G.edgeSet ∧
      D.card ≤ 2 * Fintype.card V := by
  classical
  obtain ⟨R, F, hRF⟩ := exists_two_rooted_families G
  let P : V ⊕ V → PathPiece G := Sum.elim (fun x ↦ (R x).toPiece) (fun x ↦ (F x).toPiece)
  let edges (i : V ⊕ V) : Multiset (Sym2 V) := (P i).walk.edges
  have hsum : ∑ i, edges i = G.edgeFinset.val := by
    rw [Fintype.sum_sum_type]; exact hRF
  have hd {i j : V ⊕ V} (hij : i ≠ j) : Disjoint (P i).edgeSet (P j).edgeSet := by
    have hn : (∑ k, edges k).Nodup := hsum.symm ▸ G.edgeFinset.nodup
    rw [← Finset.univ.add_sum_erase edges (Finset.mem_univ i)] at hn
    refine Set.disjoint_left.mpr fun {e} hi hj ↦ ?_
    exact Multiset.disjoint_left.mp (Multiset.disjoint_of_nodup_add hn) hi
      (Multiset.mem_sum.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩, hj⟩)
  let I := Finset.univ.filter fun i ↦ (P i).edgeSet.Nonempty
  refine ⟨I.image P, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp hi).2
  · intro p hp q hq hpq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    exact hd fun h ↦ hpq (congrArg P h)
  · ext e
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨p, _, he⟩
      exact p.walk.edges_subset_edgeSet he
    · intro he
      have hm : e ∈ ∑ i, edges i := hsum.symm ▸ (SimpleGraph.mem_edgeFinset.mpr he)
      obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hm
      exact ⟨P i, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e, hi⟩⟩, rfl⟩, hi⟩
  · calc
      (I.image P).card ≤ I.card := Finset.card_image_le
      _ ≤ Fintype.card (V ⊕ V) := I.card_le_univ
      _ = 2 * Fintype.card V := by rw [Fintype.card_sum, two_mul]

/-- Subgraph interface for `SimpleGraph.IsDecomposition`: each member is
exactly the subgraph traversed by a nonempty simple path of `G`. -/
theorem exists_path_subgraph_partition (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, ∃ p : PathPiece G, p.edgeSet.Nonempty ∧ p.walk.toSubgraph = H) ∧
      G.IsDecomposition D ∧ D.card ≤ 2 * Fintype.card V := by
  classical
  obtain ⟨P, hn, hd, hu, hc⟩ := exists_path_partition G
  let f (p : PathPiece G) := p.walk.toSubgraph
  refine ⟨P.image f, ?_, ⟨?_, ?_⟩, Finset.card_image_le.trans hc⟩
  · intro H hH
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hH
    exact ⟨p, hn p hp, rfl⟩
  · intro H hH K hK hne
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hK
    simpa only [Function.onFun, f, Walk.edgeSet_toSubgraph] using hd hp hq (fun h ↦ hne (congrArg f h))
  · simpa [f, Walk.edgeSet_toSubgraph] using hu

end ErdosGallaiPathPartition
