import Submission.AbundanceExtension

/-! # Deletion by a finite list of labelled restrictions

The forbidden families may be arbitrary, and lost full rows need not have a
unique forbidden restriction. The upper bound charges one extension fibre
per forbidden row at its own position.
-/
namespace E571.Abundance
open Finset SimpleGraph
noncomputable section

variable {A V : Type*} {T : SimpleGraph A} {G : SimpleGraph V} {D : ℕ}

open scoped Classical in
/-- Remove every row containing *any* listed forbidden test at its position. -/
def avoiding (F : Finset (A → V)) (tests : Finset (Position T))
    (bad : (p : Position T) → Finset (p.Vertex → V)) : Finset (A → V) :=
  F.filter fun f => ∀ p ∈ tests, p.view f ∉ bad p

@[simp] lemma mem_avoiding {f : A → V} {F : Finset (A → V)} {tests : Finset (Position T)}
    {bad : (p : Position T) → Finset (p.Vertex → V)} :
    f ∈ avoiding F tests bad ↔ f ∈ F ∧ ∀ p ∈ tests, p.view f ∉ bad p := by classical simp [avoiding]

open scoped Classical in
/-- Quantitative lower bound on what survives deletion, in subtraction-free form. -/
theorem deletion_bound [Fintype A] [Fintype V] (hT : T.IsTree) (deg : ∀ v, G.degree v ≤ D)
    (F : Finset (A → V)) (hom : MapsEdges T G F) (tests : Finset (Position T))
    (bad : (p : Position T) → Finset (p.Vertex → V)) :
    #F ≤ #(avoiding F tests bad) + ∑ p ∈ tests, #(bad p) * D^(T.edgeFinset.card-p.edges) := by
  classical
  let lost (p : Position T) := F.filter fun f => p.view f ∈ bad p
  have cover : F ⊆ avoiding F tests bad ∪ tests.biUnion lost := by
    intro f hf
    by_cases h : ∀ p ∈ tests, p.view f ∉ bad p
    · exact mem_union_left _ (mem_avoiding.mpr ⟨hf,h⟩)
    · push Not at h; obtain ⟨p,hp,hh⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hf,hh⟩⟩)
  have bound (p : Position T) : #(lost p) ≤ #(bad p) * D^(T.edgeFinset.card - p.edges) := by
    rw [Nat.mul_comm]
    apply card_le_mul_card_image_of_maps_to (f := p.view) (fun f hf => (mem_filter.mp hf).2)
    intro g _
    apply p.card_extensions hT deg
    · intro f hf; exact hom f (mem_filter.mp (mem_filter.mp hf).1).1
    · intro f hf k hk; exact (mem_filter.mp hf).2.trans (mem_filter.mp hk).2.symm
  exact (card_le_card cover).trans (card_union_le .. |>.trans (Nat.add_le_add_left
    (card_biUnion_le.trans (sum_le_sum (fun p _ => bound p))) _))

end
end E571.Abundance
