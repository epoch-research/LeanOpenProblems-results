import Submission.Slots

/-! # A package of paths inside a target set ready for routing connectors -/
namespace Erdos184.Inner
open SimpleGraph Function
open scoped Classical
variable {V : Type*}

/-- The single paths have both endpoints in the same routable piece. The
paired paths are vertex-disjoint within each pair and aligned according to
the routability relation `rel`. All base-path edges are inside `A` and
collectively partition those edges up to an exception set. -/
structure Prepared (G : SimpleGraph V) (A : Finset V) (rel : V → V → Prop) (Δ : ℕ) where
  s : ℕ
  p : ℕ
  one : Fin s → PackedPath G
  left : Fin p → PackedPath G
  right : Fin p → PackedPath G
  E : Finset (Sym2 V)
  inside : ∀ i, ∀ v ∈ (Gluing.base one left right i).walk.support, v ∈ A
  disj : Pairwise (fun i j ↦ Disjoint (Gluing.base one left right i).walk.edgeSet (Gluing.base one left right j).walk.edgeSet)
  coverage : ∀ u ∈ A, ∀ v ∈ A, G.Adj u v → Sym2.mk u v ∈ E ∨ ∃ i, Sym2.mk u v ∈ (Gluing.base one left right i).walk.edgeSet
  apart : ∀ j, Disjoint (left j).walk.support.toFinset (right j).walk.support.toFinset
  aligned : ∀ i, rel (Gluing.source one left right i) (Gluing.target one left right i)
  one_load : ∀ v, (Finset.univ.filter fun i ↦ (one i).src = v ∨ (one i).dst = v).card ≤ 6
  pair_load : ∀ v, (Finset.univ.filter fun z : Fin p × Bool ↦ v ∈ (Gluing.base one left right (.inr z)).walk.support).card ≤ Δ

end Erdos184.Inner
