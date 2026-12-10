import Submission.NonFano.Gadget

/-!
# The quotient by a family of nine-element classes

The vertex type of the quotient is the subtype of the *image* of the surviving
set, so a class appearing as nine different favorite lists is counted only once.
A quotient edge means that its entire block is present, not merely that some
pair of representatives is adjacent.
-/

namespace NonFano.TwinQuotient

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- The distinct lists centered at surviving vertices. -/
abbrev Class (T : Finset V) (S : V → Finset V) := ↥(T.image S)

/-- Uniformity and coherence of the surviving lists. No condition is imposed
on the values of `S` outside `T`. -/
structure NinePartition (T : Finset V) (S : V → Finset V) : Prop where
  mem_block : ∀ w ∈ T, w ∈ S w
  block_card : ∀ w ∈ T, (S w).card = 9
  block_subset : ∀ w ∈ T, S w ⊆ T
  agree : ∀ w ∈ T, ∀ z ∈ S w, S z = S w

/-- Only complete off-diagonal blocks become quotient edges. -/
def quotient (G : SimpleGraph V) (T : Finset V) (S : V → Finset V) : SimpleGraph (Class T S) where
  Adj A B := A ≠ B ∧ ∀ x ∈ A.val, ∀ y ∈ B.val, G.Adj x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun y hy x hx => (h.2 x hx y hy).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp] theorem quotient_adj {G : SimpleGraph V} {T : Finset V} {S : V → Finset V}
    {A B : Class T S} : (quotient G T S).Adj A B ↔
      A ≠ B ∧ ∀ x ∈ A.val, ∀ y ∈ B.val, G.Adj x y := Iff.rfl

instance (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (S : V → Finset V) :
    DecidableRel (quotient G T S).Adj := fun A B =>
  inferInstanceAs (Decidable (A ≠ B ∧ ∀ x ∈ A.val, ∀ y ∈ B.val, G.Adj x y))

namespace NinePartition

variable {T : Finset V} {S : V → Finset V} (p : NinePartition T S)
include p

theorem class_card (A : Class T S) : A.val.card = 9 := by
  obtain ⟨w, hw, he⟩ := mem_image.mp A.property
  exact he ▸ p.block_card w hw

theorem class_subset (A : Class T S) : A.val ⊆ T := by
  obtain ⟨w, hw, he⟩ := mem_image.mp A.property
  exact he ▸ p.block_subset w hw

theorem class_eq (A : Class T S) {x : V} (hx : x ∈ A.val) : S x = A.val := by
  obtain ⟨w, hw, he⟩ := mem_image.mp A.property
  rw [← he] at hx ⊢
  exact p.agree w hw x hx

/-- Number the members of each actual list (no distinguished representatives
or linear order on the ambient vertices are required). -/
noncomputable def enumerate (A : Class T S) : Fin 9 ≃ ↥A.val :=
  (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using p.class_card A)).symm

private noncomputable def vertex (q : Class T S × Fin 9) : ↥T :=
  ⟨p.enumerate q.1 q.2, p.class_subset q.1 (p.enumerate q.1 q.2).property⟩

private theorem vertex_bijective : Function.Bijective p.vertex := by
  constructor
  · rintro ⟨A,i⟩ ⟨B,j⟩ h
    have hv : (p.enumerate A i : V) = (p.enumerate B j : V) := congrArg Subtype.val h
    have hAB : A = B := Subtype.ext <|
      (p.class_eq A (p.enumerate A i).property).symm.trans <|
        (congrArg S hv).trans (p.class_eq B (p.enumerate B j).property)
    subst B
    have hij := (p.enumerate A).injective (Subtype.ext hv)
    rw [hij]
  · intro w
    let A : Class T S := ⟨S w.val, mem_image_of_mem S w.property⟩
    let x : ↥A.val := ⟨w.val, p.mem_block w.val w.property⟩
    refine ⟨(A, (p.enumerate A).symm x), Subtype.ext ?_⟩
    exact congrArg (fun z : ↥A.val => z.val) ((p.enumerate A).apply_symm_apply x)

/-- Balanced labeling: the vertices in each clone fiber are exactly the
members of the corresponding class, and the image is all of `T`. -/
noncomputable def labels : (Class T S × Fin 9) ≃ ↥T :=
  Equiv.ofBijective p.vertex p.vertex_bijective

theorem labels_mem (q : Class T S × Fin 9) : (p.labels q : V) ∈ q.1.val :=
  (p.enumerate q.1 q.2).property

theorem nine_mul_card : 9 * Fintype.card (Class T S) = T.card := by
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.mul_comm] using
    Fintype.card_congr p.labels

/-- The actual (ordinary, not necessarily induced) subgraph copy. -/
noncomputable def copy (G : SimpleGraph V) : Copy (clone (quotient G T S) 9) G where
  toHom := ⟨fun q => (p.labels q : V), fun {a b} h =>
    h.2 _ (p.labels_mem a) _ (p.labels_mem b)⟩
  injective' := Subtype.val_injective.comp p.labels.injective

theorem clone_contained (G : SimpleGraph V) : clone (quotient G T S) 9 ⊑ G := ⟨p.copy G⟩

end NinePartition

end NonFano.TwinQuotient
