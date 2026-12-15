import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Logic.Embedding.Basic
import Lean.Elab.Tactic.Omega

/-! The edge/vertex inequality for an arbitrarily overlapping list of rooted copies. -/

namespace Erdos571Rooted

variable {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]

open Finset

/-- An abstract oriented edge set suffices: no graph structure on `β` is needed. -/
theorem balance_overlap_step (R : Finset α) (E : Finset (α × α)) (a b : ℕ)
    (hbal : ∀ S : Finset α, Disjoint S R →
      b * S.card ≤ a * (E.filter (fun e ↦ e.1 ∈ S ∨ e.2 ∈ S)).card)
    (V : Finset β) (U : Finset (β × β))
    (hend : ∀ e ∈ U, e.1 ∈ V ∧ e.2 ∈ V) (f : α ↪ β) (hR : R.map f ⊆ V) :
    b * (univ.map f \ V).card ≤ a * (E.map (f.prodMap f) \ U).card := by
  let S := (univ : Finset α).filter (fun x ↦ f x ∉ V)
  have hS : S.map f = univ.map f \ V := by
    ext x
    simp only [S, mem_map, mem_filter, mem_univ, true_and, mem_sdiff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, rfl⟩, hy⟩
    · rintro ⟨⟨y, rfl⟩, hx⟩
      exact ⟨y, hx, rfl⟩
  have hSR : Disjoint S R := disjoint_left.2 fun x hxS hxR ↦
    (mem_filter.1 hxS).2 (hR (mem_map.2 ⟨x, hxR, rfl⟩))
  have hnew : (E.filter (fun e ↦ e.1 ∈ S ∨ e.2 ∈ S)).map (f.prodMap f) ⊆
      E.map (f.prodMap f) \ U := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := mem_map.1 he
    obtain ⟨hdE, hdS⟩ := mem_filter.1 hd
    refine mem_sdiff.2 ⟨mem_map.2 ⟨d, hdE, rfl⟩, ?_⟩
    intro hU
    obtain ⟨h1, h2⟩ := hend _ hU
    rcases hdS with h | h
    · exact (mem_filter.1 h).2 h1
    · exact (mem_filter.1 h).2 h2
  calc
    _ = b * S.card := by rw [← hS, card_map]
    _ ≤ a * (E.filter (fun e ↦ e.1 ∈ S ∨ e.2 ∈ S)).card := hbal S hSR
    _ = a * ((E.filter (fun e ↦ e.1 ∈ S ∨ e.2 ∈ S)).map (f.prodMap f)).card := by rw [card_map]
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card hnew)

/-- Finite union of the images of the vertices, starting with the specified root set. -/
def overlapVertices (VR : Finset β) (fs : List (α ↪ β)) : Finset β :=
  fs.foldr (fun f V ↦ univ.map f ∪ V) VR

/-- Finite union of the images of the ordered edges. -/
def overlapEdges (E : Finset (α × α)) (fs : List (α ↪ β)) : Finset (β × β) :=
  fs.foldr (fun f U ↦ E.map (f.prodMap f) ∪ U) ∅

omit [DecidableEq α] in
theorem roots_subset_overlapVertices (VR : Finset β) (fs : List (α ↪ β)) :
    VR ⊆ overlapVertices VR fs := by
  induction fs with
  | nil => simp [overlapVertices]
  | cons f fs ih =>
      exact ih.trans subset_union_right

omit [DecidableEq α] in
theorem overlapEdges_endpoints (VR : Finset β) (E : Finset (α × α))
    (fs : List (α ↪ β)) (e : β × β) (he : e ∈ overlapEdges E fs) :
    e.1 ∈ overlapVertices VR fs ∧ e.2 ∈ overlapVertices VR fs := by
  induction fs with
  | nil => simp [overlapEdges] at he
  | cons f fs ih =>
      change e ∈ E.map (f.prodMap f) ∪ overlapEdges E fs at he
      change e.1 ∈ univ.map f ∪ overlapVertices VR fs ∧
        e.2 ∈ univ.map f ∪ overlapVertices VR fs
      rcases mem_union.1 he with he | he
      · obtain ⟨d, -, rfl⟩ := mem_map.1 he
        exact ⟨mem_union_left _ (mem_map.2 ⟨d.1, mem_univ _, rfl⟩),
          mem_union_left _ (mem_map.2 ⟨d.2, mem_univ _, rfl⟩)⟩
      · exact ⟨mem_union_right _ (ih he).1, mem_union_right _ (ih he).2⟩

/-- Every union of injective rooted copies satisfies `b*v ≤ a*e`. The copy
orientations may not identify different edges *within* a copy, as ensured by `map`. -/
theorem balance_under_overlap (R : Finset α) (E : Finset (α × α)) (a b : ℕ)
    (hbal : ∀ S : Finset α, Disjoint S R →
      b * S.card ≤ a * (E.filter (fun e ↦ e.1 ∈ S ∨ e.2 ∈ S)).card)
    (VR : Finset β) (fs : List (α ↪ β)) (hR : ∀ f ∈ fs, R.map f ⊆ VR) :
    b * ((overlapVertices VR fs).card - VR.card) ≤ a * (overlapEdges E fs).card := by
  induction fs with
  | nil => simp [overlapVertices, overlapEdges]
  | cons f fs ih =>
      let V := overlapVertices VR fs
      let U := overlapEdges E fs
      have hVR : VR ⊆ V := roots_subset_overlapVertices VR fs
      have hVc : VR.card ≤ V.card := card_le_card hVR
      have hstep := balance_overlap_step R E a b hbal V U (overlapEdges_endpoints VR E fs) f
        ((hR f (List.mem_cons_self ..)).trans hVR)
      have hprev := ih (fun g hg ↦ hR g (List.mem_cons_of_mem _ hg))
      change b * ((univ.map f ∪ V).card - VR.card) ≤ a * (E.map (f.prodMap f) ∪ U).card
      rw [← card_sdiff_add_card (univ.map f) V, ← card_sdiff_add_card (E.map (f.prodMap f)) U]
      have eq : (univ.map f \ V).card + V.card - VR.card =
          (univ.map f \ V).card + (V.card - VR.card) := by omega
      rw [eq, Nat.mul_add, Nat.mul_add]
      exact Nat.add_le_add hstep hprev

end Erdos571Rooted
