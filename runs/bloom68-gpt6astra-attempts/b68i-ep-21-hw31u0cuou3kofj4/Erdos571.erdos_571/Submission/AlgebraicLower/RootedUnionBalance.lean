import Mathlib

/-!
# Incident-edge balance for unions of rooted copies

This module is independent of any particular rooted-graph representation.
Edges have two endpoints and no repeated ordered endpoint pair. Copies are
injective on vertices, while collisions between different copies are allowed.
All designated roots land in a fixed root set. Adding a copy introduces at
least all edges incident with its new vertices, so incident-edge balance
passes to the entire union. No acyclicity or disjointness across copies is used.
-/

noncomputable section

namespace Erdos571Lower

open Finset

section Definitions

variable {V E U J : Type*} [Fintype V] [Fintype E]

/-- The incident edges of a vertex subset, counted only once. -/
def incidentEdgeSet (src dst : E → V) (S : Finset V) : Finset E := by
  classical
  exact univ.filter (fun e ↦ src e ∈ S ∨ dst e ∈ S)

/-- Vertices of one copy. -/
def copyVertexSet (φ : V → U) : Finset U := by
  classical
  exact univ.image φ

/-- Ordered edges of one copy; images remove cross-copy multiplicities. -/
def copyEdgeSet (src dst : E → V) (φ : V → U) : Finset (U × U) := by
  classical
  exact univ.image (fun e ↦ (φ (src e), φ (dst e)))

/-- The vertex union includes the fixed root set even for zero copies. -/
def copyUnionVertices (roots : Finset U) (φ : J → V → U) (I : Finset J) : Finset U := by
  classical
  exact roots ∪ I.biUnion (fun i ↦ copyVertexSet (φ i))

/-- The edge union has no duplicate ordered edges. -/
def copyUnionEdges (src dst : E → V) (φ : J → V → U) (I : Finset J) : Finset (U × U) := by
  classical
  exact I.biUnion (fun i ↦ copyEdgeSet src dst (φ i))

/-- Every edge of the union has both endpoints among its union vertices. -/
theorem copyUnionEdges_endpoints (src dst : E → V) (roots : Finset U)
    (φ : J → V → U) (I : Finset J) {e : U × U}
    (he : e ∈ copyUnionEdges src dst φ I) :
    e.1 ∈ copyUnionVertices roots φ I ∧ e.2 ∈ copyUnionVertices roots φ I := by
  classical
  obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp he
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hei
  constructor
  · exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi, mem_image.mpr ⟨src e, mem_univ _, rfl⟩⟩)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi, mem_image.mpr ⟨dst e, mem_univ _, rfl⟩⟩)

end Definitions

section Balance

variable {V E U J : Type*} [Fintype V] [Fintype E]

open Classical in
/-- The elementary new-vertex/new-edge step. Every edge incident with a new
vertex must be a new edge; injectivity within the copy preserves the counts. -/
theorem new_copy_balance (src dst : E → V)
    (hedge : Function.Injective (fun e ↦ (src e, dst e)))
    (R : Finset V) (a b : ℕ)
    (hbalance : ∀ S : Finset V, Disjoint S R →
      b * S.card ≤ a * (incidentEdgeSet src dst S).card)
    (φ : V → U) (hφ : Function.Injective φ)
    (oldV : Finset U) (oldE : Finset (U × U))
    (hroots : ∀ v ∈ R, φ v ∈ oldV)
    (hendpoints : ∀ e ∈ oldE, e.1 ∈ oldV ∧ e.2 ∈ oldV) :
    b * (copyVertexSet φ \ oldV).card ≤ a * (copyEdgeSet src dst φ \ oldE).card := by
  classical
  let S := univ.filter (fun v ↦ φ v ∉ oldV)
  have hSR : Disjoint S R := by
    apply disjoint_left.mpr
    intro v hv hR
    exact (mem_filter.mp hv).2 (hroots v hR)
  have hvertices : S.image φ = copyVertexSet φ \ oldV := by
    ext u
    simp only [S, copyVertexSet, mem_image, mem_filter, mem_univ, true_and, mem_sdiff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, rfl⟩, hv⟩
    · rintro ⟨⟨v, rfl⟩, hv⟩
      exact ⟨v, hv, rfl⟩
  have hvcard : (copyVertexSet φ \ oldV).card = S.card := by
    rw [← hvertices, card_image_of_injective _ hφ]
  have hinj : Function.Injective (fun e ↦ (φ (src e), φ (dst e))) := by
    intro e f h
    exact hedge (Prod.ext (hφ (congrArg Prod.fst h)) (hφ (congrArg Prod.snd h)))
  have hecard : (incidentEdgeSet src dst S).card ≤ (copyEdgeSet src dst φ \ oldE).card := by
    apply card_le_card_of_injOn (fun e ↦ (φ (src e), φ (dst e))) _ hinj.injOn
    intro e he
    refine mem_sdiff.mpr ⟨mem_image.mpr ⟨e, mem_univ _, rfl⟩, ?_⟩
    intro hold
    have hold' := hendpoints _ hold
    rcases (mem_filter.mp he).2 with hs | hd
    · exact (mem_filter.mp hs).2 hold'.1
    · exact (mem_filter.mp hd).2 hold'.2
  rw [hvcard]
  exact (hbalance S hSR).trans (Nat.mul_le_mul_left a hecard)

/-- **Union balance.** For any number of possibly overlapping rooted copies,
`b*v ≤ a*e + b*r`. Roots may coincide across copies as prescribed, but every
individual copy is injective. This is the standard Bukh--Conlon union step. -/
theorem rooted_copy_union_balance (src dst : E → V)
    (hedge : Function.Injective (fun e ↦ (src e, dst e)))
    (R : Finset V) (a b : ℕ)
    (hbalance : ∀ S : Finset V, Disjoint S R →
      b * S.card ≤ a * (incidentEdgeSet src dst S).card)
    (roots : Finset U) (φ : J → V → U)
    (hφ : ∀ i, Function.Injective (φ i))
    (hroots : ∀ i v, v ∈ R → φ i v ∈ roots)
    (I : Finset J) :
    b * (copyUnionVertices roots φ I).card ≤
      a * (copyUnionEdges src dst φ I).card + b * roots.card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [copyUnionVertices, copyUnionEdges]
  | @insert i I hi ih =>
      have hstep := new_copy_balance src dst hedge R a b hbalance (φ i) (hφ i)
        (copyUnionVertices roots φ I) (copyUnionEdges src dst φ I)
        (fun v hv ↦ mem_union_left _ (hroots i v hv))
        (fun e he ↦ copyUnionEdges_endpoints src dst roots φ I he)
      have hV : copyUnionVertices roots φ (insert i I) =
          copyVertexSet (φ i) ∪ copyUnionVertices roots φ I := by
        simp only [copyUnionVertices, biUnion_insert]
        ac_rfl
      have hE : copyUnionEdges src dst φ (insert i I) =
          copyEdgeSet src dst (φ i) ∪ copyUnionEdges src dst φ I := by
        simp only [copyUnionEdges, biUnion_insert]
      rw [hV, hE]
      have hv := card_sdiff_add_card (copyVertexSet (φ i)) (copyUnionVertices roots φ I)
      have he := card_sdiff_add_card (copyEdgeSet src dst (φ i)) (copyUnionEdges src dst φ I)
      nlinarith

omit [Fintype V] in
/-- The number of distinct union edges never exceeds the sum of the numbers
in the copies. This is the interpolation degree budget. -/
theorem copyUnionEdges_card_le (src dst : E → V) (φ : J → V → U) (I : Finset J) :
    (copyUnionEdges src dst φ I).card ≤ I.card * Fintype.card E := by
  classical
  apply (Finset.card_biUnion_le).trans
  calc
    ∑ i ∈ I, (copyEdgeSet src dst (φ i)).card ≤ ∑ _i ∈ I, Fintype.card E := by
      apply sum_le_sum
      intro i _
      exact (card_image_le).trans_eq (card_univ)
    _ = _ := by simp

end Balance

end Erdos571Lower
