import Submission.AbundancePin
import Submission.ChainPath

/-! # The finite list of tests on a word

For paths we enumerate the copies on **in-range** coordinates, rather than
`PathIn.atPos` (whose values past the end can be arbitrary). Every `PathIn`
of test length contributes its `copy`. For tiles both indices are bounded by
`W.stop`; the enumeration includes `[W.start, W.stop)` itself.
-/
namespace E571.FindSignal
open Finset SimpleGraph Abundance Chain Chain.Piece
noncomputable section

/-- The two labelled endpoints of the path with `j` edges. -/
def ends (j : ℕ) : Finset (Fin (j+1)) := {0, Fin.last j}

lemma mem_ends {j : ℕ} {i : Fin (j+1)} : i ∈ ends j ↔ i.val = 0 ∨ i.val = j := by
  simp only [ends, mem_insert, mem_singleton, Fin.ext_iff, Fin.val_zero, Fin.val_last]

/-- A path position uses the native `pathGraph` vertex type. -/
def pathPos (W : Word) {j : ℕ} (g : (pathGraph (j+1)).Copy W.graph) : Position W.graph :=
  ⟨Fin (j+1), pathGraph (j+1), pathGraph_connected j, g, ends j⟩

/-- Saturate the interval and include it without changing any role names. -/
def tilePos (W : Word) {l h : ℕ} (ok : W.Valid l h) : Position W.graph :=
  ⟨(W.tile l h).Vertex W.k, W.testGraph l h, (W.tile_tree ok).connected,
    inclusion (W.tile_subset_shape ok) W.k, W.testRoots l h⟩

private abbrev Interval (W : Word) :=
  {z : Fin (W.stop+1) × Fin (W.stop+1) // W.Valid z.1.val z.2.val}

open scoped Classical in
/-- All path and saturated interval positions on the full tree. -/
def positions (W : Word) : Finset (Position.{0,0} W.graph) :=
  ((Icc 2 W.k).biUnion fun j => univ.image (pathPos W (j := j))) ∪
  univ.image (fun z : Interval W => tilePos W z.property)

lemma mem_positions {W : Word} {p : Position.{0,0} W.graph} : p ∈ positions W ↔
    (∃ j, 2 ≤ j ∧ j ≤ W.k ∧ ∃ g : (pathGraph (j+1)).Copy W.graph, pathPos W g = p) ∨
    (∃ l h, ∃ ok : W.Valid l h, tilePos W ok = p) := by
  classical
  simp only [positions, mem_union, mem_biUnion, mem_Icc, mem_image, mem_univ, true_and]
  constructor
  · rintro (⟨j,⟨hj,hk⟩,g,hg⟩ | ⟨z,hz⟩)
    · exact Or.inl ⟨j,hj,hk,g,hg⟩
    · exact Or.inr ⟨_,_,z.property,hz⟩
  · rintro (⟨j,hj,hk,g,hg⟩ | ⟨l,h,ok,hp⟩)
    · exact Or.inl ⟨j,⟨hj,hk⟩,g,hg⟩
    · have ⟨_,hlt,hstop⟩ := ok
      exact Or.inr ⟨⟨(⟨l,by omega⟩,⟨h,by omega⟩),ok⟩,hp⟩

lemma path_mem {W : Word} {j : ℕ} (p : PathIn W.shape W.k j) (ht : p.IsTest) :
    pathPos W p.copy ∈ positions W := mem_positions.mpr (Or.inl ⟨j,ht.1,ht.2,p.copy,rfl⟩)

lemma tile_mem {W : Word} {l h : ℕ} (ok : W.Valid l h) : tilePos W ok ∈ positions W :=
  mem_positions.mpr (Or.inr ⟨l,h,ok,rfl⟩)

lemma path_edges {W : Word} {j : ℕ} (g : (pathGraph (j+1)).Copy W.graph) :
    (pathPos W g).edges = j := by
  classical
  have eqn := ((pathPos W g).isTree W.isTree).card_edgeFinset
  change (pathPos W g).edges + 1 = Fintype.card (Fin (j+1)) at eqn
  simpa using eqn

end
end E571.FindSignal
